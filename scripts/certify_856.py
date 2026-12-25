#!/usr/bin/env python3
r"""
certify_856.py — Exact rational LP-dual Branch-and-Bound certifier for Erdos #856.

Computes exact f_3(N) = max_{A subseteq [1..N], lcm-3-free} sum_{a in A} 1/a
for 1 <= N <= N_max, producing self-certifying exact-rational proof trees
(zero floating-point reliance in the proof certificate!).

At every proof-tree leaf:
  Given forced-deleted set D0 and forced-kept set K0 (after exact unit
  propagation on residual triples T' = T \ K0), any nonnegative rational vector
  y_{T'} = num_{T'} / Q >= 0 gives the UNCONDITIONAL exact lower bound on EVERY
  admissible deletion set D superseteq D0 disjoint from K0:

      sum_{a in D} 1/a  >=  sum_{a in D0} 1/a
                           + sum_{T'} y_{T'}
                           - sum_{a in U} max(0, sum_{T' ni a} y_{T'} - 1/a).

  When this exact rational lower bound is >= W* = sum_{a in D*} 1/a, the leaf
  is mathematically closed with zero dependence on floating-point arithmetic.

Run with Python 3.10+ and highspy installed.
"""
import argparse
import json
import math
import sys
import time
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
import highspy


def get_bad_triples(N):
    """Return sorted list of all bad triples (a, b, c) with 1 <= a < b < c <= N
    and lcm(a,b) == lcm(a,c) == lcm(b,c)."""
    by_L = defaultdict(list)
    for a in range(2, N + 1):
        for b in range(a + 1, N + 1):
            L = a * b // math.gcd(a, b)
            by_L[L].append((a, b))
    triples = []
    for L, edges in by_L.items():
        if len(edges) < 3:
            continue
        adj = defaultdict(set)
        for u, v in edges:
            adj[u].add(v)
            adj[v].add(u)
        verts = sorted(adj.keys())
        for i, a in enumerate(verts):
            na = adj[a]
            for b in verts[i + 1:]:
                if b in na:
                    for c in (na & adj[b]):
                        if c > b:
                            triples.append((a, b, c))
    triples.sort()
    return triples


def exact_cost(S):
    s = Fraction(0)
    for a in S:
        s += Fraction(1, a)
    return s


def solve_milp_highs(N, triples, active_verts):
    """Find candidate optimal deletion set D* using HiGHS MILP."""
    if not triples:
        return []
    v2i = {v: i for i, v in enumerate(active_verts)}
    nv = len(active_verts)
    h = highspy.Highs()
    h.setOptionValue("output_flag", False)
    h.setOptionValue("threads", 1)
    h.setOptionValue("mip_rel_gap", 0.0)
    h.setOptionValue("mip_abs_gap", 0.0)
    h.setOptionValue("mip_feasibility_tolerance", 1e-9)

    for v in active_verts:
        h.addVar(0.0, 1.0)
    for i, v in enumerate(active_verts):
        h.changeColCost(i, 1.0 / v)
        h.changeColIntegrality(i, highspy.HighsVarType.kInteger)

    inf = highspy.kHighsInf
    for (a, b, c) in triples:
        h.addRow(1.0, inf, 3, [v2i[a], v2i[b], v2i[c]], [1.0, 1.0, 1.0])

    h.run()
    sol = h.getSolution()
    D = [active_verts[i] for i in range(nv) if sol.col_value[i] > 0.5]
    return D


def solve_lp_node(active_U, res_triples):
    """Solve LP relaxation on residual uncovered triples.
    Returns (status_ok, lp_val, x_dict, y_list) where y_list has dual >= 0 per residual triple."""
    if not res_triples:
        return True, 0.0, {}, []
    v2i = {v: i for i, v in enumerate(active_U)}
    nv = len(active_U)
    h = highspy.Highs()
    h.setOptionValue("output_flag", False)
    h.setOptionValue("threads", 1)
    h.setOptionValue("primal_feasibility_tolerance", 1e-9)
    h.setOptionValue("dual_feasibility_tolerance", 1e-9)

    for v in active_U:
        h.addVar(0.0, 1.0)
    for i, v in enumerate(active_U):
        h.changeColCost(i, 1.0 / v)

    inf = highspy.kHighsInf
    for (_tidx, t_rem) in res_triples:
        cols = [v2i[v] for v in t_rem]
        vals = [1.0] * len(cols)
        h.addRow(1.0, inf, len(cols), cols, vals)

    h.run()
    st = h.getModelStatus()
    if st != highspy.HighsModelStatus.kOptimal:
        return False, 0.0, {}, []
    info = h.getInfo()
    sol = h.getSolution()
    x_dict = {active_U[i]: sol.col_value[i] for i in range(nv)}
    y_list = [max(0.0, float(d)) for d in sol.row_dual]
    return True, float(info.objective_function_value), x_dict, y_list


def try_exact_dual(D0_cost, W_star, res_triples, y_list, active_U):
    """Try to turn floating LP duals y_list into an exact rational lower bound >= W_star.
    Returns (closed, Q, y_pairs) where y_pairs = [[orig_tidx, num], ...]."""
    inv_a = {a: Fraction(1, a) for a in active_U}
    for Q in (10**6, 10**9, 10**12):
        y_pairs = []
        col_sum = defaultdict(int)
        sum_y_num = 0
        for (orig_tidx, t_rem), yv in zip(res_triples, y_list):
            if yv <= 1e-13:
                continue
            num = int(round(yv * Q))
            if num <= 0:
                continue
            y_pairs.append([orig_tidx, num])
            sum_y_num += num
            for a in t_rem:
                col_sum[a] += num
        # Exact rational bound: sum_y_num / Q - sum_a max(0, col_sum[a]/Q - 1/a)
        bound = D0_cost + Fraction(sum_y_num, Q)
        for a, cnum in col_sum.items():
            excess = Fraction(cnum, Q) - inv_a[a]
            if excess > 0:
                bound -= excess
        if bound >= W_star:
            return True, Q, y_pairs
    return False, 0, []


def propagate(D0, K0, triples):
    """Unit propagation: returns (infeasible_tidx_or_None, D_set, K_set, res_triples)."""
    D = set(D0)
    K = set(K0)
    while True:
        changed = False
        res = []
        for idx, (a, b, c) in enumerate(triples):
            if a in D or b in D or c in D:
                continue
            rem = [x for x in (a, b, c) if x not in K]
            if len(rem) == 0:
                return idx, D, K, []
            if len(rem) == 1:
                D.add(rem[0])
                changed = True
                break
            res.append((idx, rem))
        if not changed:
            return None, D, K, res


def build_proof_tree(N, triples, W_star_ref, D_star_ref, D0, K0, stats, depth=0):
    stats["nodes"] += 1
    if depth > stats["max_depth"]:
        stats["max_depth"] = depth

    inf_idx, D, K, res = propagate(D0, K0, triples)
    if inf_idx is not None:
        stats["leaves"] += 1
        return {"t": "I", "i": inf_idx}

    cD = exact_cost(D)
    if cD >= W_star_ref[0]:
        stats["leaves"] += 1
        return {"t": "C"}

    if not res:
        # Found a strictly better admissible solution! Update incumbent and signal restart!
        W_star_ref[0] = cD
        D_star_ref[0] = sorted(D)
        stats["improved"] = True
        return None

    active_U = sorted({x for (_idx, rem) in res for x in rem})
    ok, lp_val, x_dict, y_list = solve_lp_node(active_U, res)
    if not ok:
        raise RuntimeError(f"LP failed at N={N} depth={depth}")

    # Check if LP bound is close enough to close exactly
    if float(cD) + lp_val >= float(W_star_ref[0]) - 1e-7:
        closed, Q, y_pairs = try_exact_dual(cD, W_star_ref[0], res, y_list, active_U)
        if closed:
            stats["leaves"] += 1
            return {"t": "D", "Q": Q, "y": y_pairs}

    # Check if LP solution is integral -> check exact cost
    is_int = all(xv <= 1e-7 or xv >= 1.0 - 1e-7 for xv in x_dict.values())
    if is_int:
        D_cand = D | {a for a, xv in x_dict.items() if xv >= 0.5}
        c_cand = exact_cost(D_cand)
        if c_cand < W_star_ref[0]:
            W_star_ref[0] = c_cand
            D_star_ref[0] = sorted(D_cand)
            stats["improved"] = True
            return None

    # Choose branching variable: closest to 0.5 (prefer higher degree / smaller a)
    deg = defaultdict(int)
    for (_idx, rem) in res:
        for x in rem:
            deg[x] += 1

    best_var = None
    best_score = -1.0
    for a in active_U:
        xv = x_dict.get(a, 0.0)
        frac = min(xv, 1.0 - xv)
        # Prefer strongly fractional vars; break ties by degree / a
        score = frac * 1000.0 + (deg[a] / float(a))
        if score > best_score:
            best_score = score
            best_var = a

    left = build_proof_tree(N, triples, W_star_ref, D_star_ref, D | {best_var}, K, stats, depth + 1)
    if stats.get("improved"):
        return None
    right = build_proof_tree(N, triples, W_star_ref, D_star_ref, D, K | {best_var}, stats, depth + 1)
    if stats.get("improved"):
        return None
    return {"t": "B", "v": best_var, "d": left, "k": right}


def solve_and_certify_N(N):
    triples = get_bad_triples(N)
    active_verts = sorted({x for t in triples for x in t})
    D_cand = solve_milp_highs(N, triples, active_verts)
    W_star_ref = [exact_cost(D_cand)]
    D_star_ref = [sorted(D_cand)]

    while True:
        stats = {"nodes": 0, "leaves": 0, "max_depth": 0, "improved": False}
        tree = build_proof_tree(N, triples, W_star_ref, D_star_ref, set(), set(), stats, 0)
        if not stats["improved"]:
            break

    D_opt = D_star_ref[0]
    D_set = set(D_opt)
    A_opt = [x for x in range(1, N + 1) if x not in D_set]
    f3 = exact_cost(A_opt)
    return {
        "N": N,
        "num_triples": len(triples),
        "f3_num": str(f3.numerator),
        "f3_den": str(f3.denominator),
        "f3_float": f"{float(f3):.12f}",
        "del_num": str(W_star_ref[0].numerator),
        "del_den": str(W_star_ref[0].denominator),
        "deleted": D_opt,
        "nodes": stats["nodes"],
        "leaves": stats["leaves"],
        "max_depth": stats["max_depth"],
        "proof": tree,
    }


def write_tree_tokens(node, fh):
    t = node["t"]
    if t == "I":
        fh.write(f"I {node['i']}\n")
    elif t == "C":
        fh.write("C\n")
    elif t == "D":
        ys = node["y"]
        fh.write(f"D {node['Q']} {len(ys)}")
        for idx, num in ys:
            fh.write(f" {idx} {num}")
        fh.write("\n")
    elif t == "B":
        fh.write(f"B {node['v']}\n")
        write_tree_tokens(node["d"], fh)
        write_tree_tokens(node["k"], fh)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--start", type=int, default=1)
    ap.add_argument("--end", type=int, required=True)
    ap.add_argument("--workers", type=int, default=2)
    ap.add_argument("--out", required=True)
    ap.add_argument("--cert-txt", default=None)
    args = ap.parse_args()

    t0 = time.time()
    # Identify which N actually add new bad triples; if triples(N) == triples(N-1),
    # the exact same deleted set D*(N-1) and exact same proof tree certify N!
    tri_counts = {}
    need_solve = []
    prev_tc = -1
    for N in range(args.start, args.end + 1):
        tc = len(get_bad_triples(N))
        tri_counts[N] = tc
        if N == args.start or tc != prev_tc:
            need_solve.append(N)
        prev_tc = tc
    print(f"Range [{args.start}, {args.end}]: {len(need_solve)} distinct hypergraphs (reusing {args.end - args.start + 1 - len(need_solve)} prime/isolated steps)", flush=True)

    solved = {}
    # Solve largest N first for optimal 2-core load balancing
    work_order = list(reversed(need_solve))
    with ProcessPoolExecutor(max_workers=args.workers) as ex:
        for rec in ex.map(solve_and_certify_N, work_order):
            N = rec["N"]
            solved[N] = rec
            if N <= 40 or N % 10 == 0 or N == 88 or N >= 170:
                print(f"  certified N={N:3d} triples={rec['num_triples']:4d} f3={rec['f3_float']} "
                      f"del={len(rec['deleted']):3d} leaves={rec['leaves']:4d} depth={rec['max_depth']:2d}", flush=True)

    out = {}
    last_rec = None
    for N in range(args.start, args.end + 1):
        if N in solved:
            rec = solved[N]
            last_rec = rec
        else:
            # Identical bad-triple hypergraph as N-1: D* and proof tree are identical;
            # N itself is isolated and included in A*(N), so f3(N) = f3(N-1) + 1/N.
            prev_f3 = Fraction(int(last_rec["f3_num"]), int(last_rec["f3_den"]))
            f3 = prev_f3 + Fraction(1, N)
            rec = {
                "N": N,
                "num_triples": last_rec["num_triples"],
                "f3_num": str(f3.numerator),
                "f3_den": str(f3.denominator),
                "f3_float": f"{float(f3):.12f}",
                "del_num": last_rec["del_num"],
                "del_den": last_rec["del_den"],
                "deleted": last_rec["deleted"],
                "nodes": last_rec["nodes"],
                "leaves": last_rec["leaves"],
                "max_depth": last_rec["max_depth"],
                "proof": last_rec["proof"],
            }
            last_rec = rec
        out[str(N)] = rec

    with open(args.out, "w", encoding="utf-8") as fh:
        json.dump(out, fh, separators=(",", ":"))
    if args.cert_txt:
        with open(args.cert_txt, "w", encoding="utf-8") as cfh:
            cfh.write(f"{args.start} {args.end}\n")
            for N in range(args.start, args.end + 1):
                rec = out[str(N)]
                d = rec["deleted"]
                cfh.write(f"N {N} {rec['num_triples']} {rec['del_num']} {rec['del_den']} {len(d)}")
                for x in d:
                    cfh.write(f" {x}")
                cfh.write("\n")
                write_tree_tokens(rec["proof"], cfh)
    print(f"DONE [{args.start}, {args.end}] in {time.time() - t0:.2f}s -> {args.out}", flush=True)


if __name__ == "__main__":
    main()
