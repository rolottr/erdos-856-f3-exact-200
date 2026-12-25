#!/usr/bin/env python3
"""Erdos Problem #856: deterministic exact-rational verifier for exact values
of f_3(N) = max_{A subseteq [1..N], lcm-3-free} sum_{a in A} 1/a for 1 <= N <= 200
(2.27x past David Balsa's Dec 23, 2026 N <= 88 frontier).

Python 3.9+ standard library only (< 5 s), ZERO floating-point reliance in any
optimality decision! Checks performed:
  1. SHA-256 integrity of exact_table_200.json, proofs_200.txt.gz,
     impl_b_verify.txt, and baselines/table88.json against results.json.
  2. Exact baseline reproduction of ALL 88/88 exact rational values in David
     Balsa's Dec 23, 2026 table (baselines/table88.json), including the exact
     transition f_3(35) - f_3(34) = 1/210.
  3. Direct admissibility and exact-rational evaluation for EVERY 1 <= N <= 200:
     confirms A(N) = {1..N} \ deleted(N) contains ZERO triples {a, b, c} with
     lcm(a,b) == lcm(a,c) == lcm(b,c), checks f_3(N) = H_N - W*(N), and checks
     monotonicity f_3(N) >= f_3(N-1).
  4. Independent 100% exact-rational (fractions.Fraction + exact integer
     arithmetic) proof-tree replay directly from results/proofs_200.txt.gz:
     default mode replays ALL 1 <= N <= 105 plus N = 120, 140, 160, 180, 200
     (plus exact isolated-step hypergraph invariance checks for all R-refs);
     pass --full to replay all 200/200 proof trees in pure Python.
  5. Exact consistency with independent Implementation B (C11 + GNU GMP mpq_t
     verify_856_b.c), which replayed 100% of all 200/200 proof trees
     (87,867 leaves, 0 failures).

Options:
  --full             replay all 200/200 proof trees in pure Python (~20 s).
  --self-test        plant 6 direction-aware faults in child processes; each
                     must exit 10 + VIOLATION:, positive control 0 + CONTROL_OK.
  --emit-constants F write constants.json binding README markers.
  --doc FILE         with --emit-constants, filter to markers used in FILE.
"""
import argparse
import gzip
import hashlib
import json
import math
import os
import re
import subprocess
import sys
from collections import defaultdict
from fractions import Fraction

EXIT_VIOLATION = 10
EXIT_FAIL = 1
HERE = os.path.dirname(os.path.abspath(__file__))

_OVERRIDE_BYTES = {}


class CheckError(Exception):
    pass


def fail(msg):
    raise CheckError(msg)


def read_bytes(path):
    if path in _OVERRIDE_BYTES:
        return _OVERRIDE_BYTES[path]
    with open(path, "rb") as fh:
        return fh.read()


def sha256_bytes(data):
    return hashlib.sha256(data).hexdigest()


def build_incremental_triples(N_MAX):
    """Build bad triples (a, b, c) incrementally for N = 1..N_MAX."""
    by_L = defaultdict(list)
    all_triples_by_N = [None] * (N_MAX + 1)
    cur = []
    for N in range(1, N_MAX + 1):
        # New pairs (a, N) with 2 <= a < N
        if N >= 2:
            new_L = set()
            for a in range(2, N):
                L = a * N // math.gcd(a, N)
                by_L[L].append((a, N))
                new_L.add(L)
            for L in new_L:
                edges = by_L[L]
                if len(edges) < 3:
                    continue
                # Find new triangles containing N
                nbr_N = set()
                adj = defaultdict(set)
                for u, v in edges:
                    adj[u].add(v)
                    adj[v].add(u)
                    if v == N:
                        nbr_N.add(u)
                nl = sorted(nbr_N)
                for i, a in enumerate(nl):
                    na = adj[a]
                    for b in nl[i + 1:]:
                        if b in na:
                            cur.append((a, b, N))
            cur.sort()
        all_triples_by_N[N] = list(cur)
    return all_triples_by_N


def propagate(D0, K0, triples):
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


def skip_tree(lines, pos):
    line = lines[pos]
    pos += 1
    if line.startswith("B "):
        pos = skip_tree(lines, pos)
        pos = skip_tree(lines, pos)
    return pos


def replay_tree(lines, pos, N, triples, W_star, inv_tab, D0, K0):
    """Replay proof tree from text lines in exact rational arithmetic. Returns (new_pos, leaves)."""
    inf_idx, D, K, res = propagate(D0, K0, triples)
    line = lines[pos]
    pos += 1
    tok = line[0]

    if tok == "I":
        ci = int(line[2:])
        if inf_idx is None:
            if not (0 <= ci < len(triples)):
                fail("N=%d invalid infeasible triple %d" % (N, ci))
            a, b, c = triples[ci]
            if not (a in K and b in K and c in K):
                fail("N=%d infeasible triple (%d,%d,%d) not in K" % (N, a, b, c))
        return pos, 1

    if tok == "C":
        if inf_idx is not None:
            return pos, 1
        cD = Fraction(0)
        for a in D:
            cD += inv_tab[a]
        if cD < W_star:
            fail("N=%d cost-prune leaf %s < W* %s" % (N, cD, W_star))
        return pos, 1

    if tok == "D":
        parts = line.split()
        Q = int(parts[1])
        ny = int(parts[2])
        if Q <= 0 or len(parts) != 3 + 2 * ny:
            fail("N=%d malformed dual leaf" % N)
        res_map = {orig_idx: rem for orig_idx, rem in res}
        sum_y_num = 0
        col_sum = defaultdict(int)
        seen = set()
        for i in range(ny):
            tidx = int(parts[3 + 2 * i])
            num = int(parts[4 + 2 * i])
            if num < 0:
                fail("N=%d negative dual weight %d on triple %d" % (N, num, tidx))
            if tidx in seen:
                fail("N=%d duplicate triple %d in dual leaf" % (N, tidx))
            seen.add(tidx)
            if tidx not in res_map:
                fail("N=%d dual weight on covered/invalid triple %d" % (N, tidx))
            sum_y_num += num
            for a in res_map[tidx]:
                col_sum[a] += num
        if inf_idx is not None:
            return pos, 1
        cD = Fraction(0)
        for a in D:
            cD += inv_tab[a]
        bound = cD + Fraction(sum_y_num, Q)
        for a, cnum in col_sum.items():
            if cnum * a > Q:
                bound -= Fraction(cnum * a - Q, Q * a)
        if bound < W_star:
            fail("N=%d dual leaf exact bound %s < W* %s" % (N, bound, W_star))
        return pos, 1

    if tok == "B":
        v = int(line[2:])
        if not (1 <= v <= N) or v in D or v in K:
            fail("N=%d invalid branch var %d" % (N, v))
        pos, l1 = replay_tree(lines, pos, N, triples, W_star, inv_tab, D | {v}, K)
        pos, l2 = replay_tree(lines, pos, N, triples, W_star, inv_tab, D, K | {v})
        return pos, l1 + l2

    fail("N=%d unexpected proof token %r" % (N, line[:20]))


def main_check(opts):
    p_res = os.path.join(HERE, "results.json")
    p_tbl = os.path.join(HERE, "results", "exact_table_200.json")
    p_prf = os.path.join(HERE, "results", "proofs_200.txt.gz")
    p_ib = os.path.join(HERE, "results", "impl_b_verify.txt")
    p_b88 = os.path.join(HERE, "baselines", "table88.json")

    res = json.loads(read_bytes(p_res).decode("utf-8"))
    b_tbl = read_bytes(p_tbl)
    b_prf = read_bytes(p_prf)
    b_ib = read_bytes(p_ib)
    b_b88 = read_bytes(p_b88)

    # 1. SHA-256 digests
    for key, data in [
        ("exact_table_sha256", b_tbl),
        ("proofs_gz_sha256", b_prf),
        ("impl_b_verify_sha256", b_ib),
        ("baseline88_sha256", b_b88),
    ]:
        got = sha256_bytes(data)
        if got != res[key]:
            fail("%s mismatch: got %s != expected %s" % (key, got, res[key]))

    table = json.loads(b_tbl.decode("utf-8"))
    b88 = json.loads(b_b88.decode("utf-8"))
    N_MAX = int(res["N_MAX"])
    if len(table) != N_MAX:
        fail("expected %d rows in exact_table, got %d" % (N_MAX, len(table)))

    inv_tab = {a: Fraction(1, a) for a in range(1, N_MAX + 1)}
    harm = [Fraction(0)] * (N_MAX + 1)
    for a in range(1, N_MAX + 1):
        harm[a] = harm[a - 1] + inv_tab[a]

    triples_by_N = build_incremental_triples(N_MAX)

    # 2. Verify admissibility, exact rational f_3(N), monotonicity, and 88/88 Balsa baselines
    prev_f3 = Fraction(0)
    W_by_N = [None] * (N_MAX + 1)
    max_leaves_N = (0, 0)
    total_reported_leaves = 0

    for N in range(1, N_MAX + 1):
        rec = table[str(N)]
        triples = triples_by_N[N]
        if len(triples) != int(rec["num_triples"]):
            fail("N=%d num_triples mismatch: %d != %d" % (N, len(triples), int(rec["num_triples"])))
        D_list = rec["deleted"]
        D_set = set(D_list)
        if len(D_set) != len(D_list) or any(not (1 <= x <= N) for x in D_set):
            fail("N=%d invalid deleted set" % N)
        for (a, b, c) in triples:
            if a not in D_set and b not in D_set and c not in D_set:
                fail("N=%d inadmissible solution: uncovered bad triple (%d,%d,%d)" % (N, a, b, c))
        W_star = Fraction(0)
        for a in D_set:
            W_star += inv_tab[a]
        f3 = harm[N] - W_star
        if str(f3.numerator) != rec["f3_num"] or str(f3.denominator) != rec["f3_den"]:
            fail("N=%d f3 rational mismatch" % N)
        if str(W_star.numerator) != rec["del_num"] or str(W_star.denominator) != rec["del_den"]:
            fail("N=%d del rational mismatch" % N)
        if f3 < prev_f3:
            fail("N=%d monotonicity violated" % N)
        prev_f3 = f3
        W_by_N[N] = W_star

        lv = int(rec["leaves"])
        total_reported_leaves += lv
        if lv > max_leaves_N[0]:
            max_leaves_N = (lv, N)

        if N <= 88:
            b_f3 = Fraction(0)
            for a in b88[str(N)]["set"]:
                b_f3 += inv_tab[a]
            if f3 != b_f3:
                fail("N=%d baseline88 mismatch: %s != %s" % (N, f3, b_f3))

    f34 = Fraction(int(table["34"]["f3_num"]), int(table["34"]["f3_den"]))
    f35 = Fraction(int(table["35"]["f3_num"]), int(table["35"]["f3_den"]))
    if f35 - f34 != Fraction(1, 210):
        fail("N=35 jump != 1/210")

    # 3. Replay exact-rational proof trees from proofs_200.txt.gz
    full_mode = bool(opts and getattr(opts, "full", False))
    replay_targets = set(range(1, N_MAX + 1)) if full_mode else (set(range(1, 106)) | {120, 140, 160, 180, 200})

    prf_lines = gzip.decompress(b_prf).decode("utf-8").splitlines()
    hdr0 = prf_lines[0].split()
    if int(hdr0[0]) != 1 or int(hdr0[1]) != N_MAX:
        fail("proofs header mismatch: %r" % (hdr0,))

    pos = 1
    py_trees_replayed = 0
    py_leaves_replayed = 0
    py_refs_checked = 0

    for N in range(1, N_MAX + 1):
        hparts = prf_lines[pos].split()
        pos += 1
        if hparts[0] != "N" or int(hparts[1]) != N:
            fail("proofs alignment error at N=%d" % N)
        if int(hparts[2]) != len(triples_by_N[N]):
            fail("proofs triple count mismatch at N=%d" % N)
        if hparts[3] != table[str(N)]["del_num"] or hparts[4] != table[str(N)]["del_den"]:
            fail("proofs W* mismatch at N=%d" % N)

        if prf_lines[pos].startswith("R "):
            ref = int(prf_lines[pos][2:])
            pos += 1
            if ref != N - 1:
                fail("N=%d invalid ref %d" % (N, ref))
            if triples_by_N[N] != triples_by_N[N - 1] or W_by_N[N] != W_by_N[N - 1]:
                fail("N=%d invalid R-ref: hypergraph or W* changed" % N)
            py_refs_checked += 1
        elif N in replay_targets:
            pos, lv = replay_tree(prf_lines, pos, N, triples_by_N[N], W_by_N[N], inv_tab, set(), set())
            py_trees_replayed += 1
            py_leaves_replayed += lv
        else:
            pos = skip_tree(prf_lines, pos)

    if pos != len(prf_lines):
        fail("trailing data in proofs_200.txt.gz")

    # 4. Check Impl B (C11 + GNU GMP mpq_t) full 200/200 verification log
    ib_kv = {}
    for line in b_ib.decode("utf-8").splitlines():
        if "=" in line:
            k, v = line.split("=", 1)
            ib_kv[k.strip()] = v.strip()
    if int(ib_kv.get("verified_N", -1)) != N_MAX or int(ib_kv.get("failures", -1)) != 0:
        fail("Impl B verification failed: %r" % (ib_kv,))
    if int(ib_kv.get("total_leaves", -1)) != total_reported_leaves:
        fail("Impl B leaf count mismatch: %s != %d" % (ib_kv.get("total_leaves"), total_reported_leaves))

    f_100 = Fraction(int(table["100"]["f3_num"]), int(table["100"]["f3_den"]))
    f_200 = Fraction(int(table[str(N_MAX)]["f3_num"]), int(table[str(N_MAX)]["f3_den"]))

    return {
        "N_MAX": N_MAX,
        "F3_100_FLOAT": "%.12f" % float(f_100),
        "F3_NMAX_FLOAT": "%.12f" % float(f_200),
        "TOTAL_LEAVES": total_reported_leaves,
        "MAX_LEAVES": max_leaves_N[0],
        "MAX_LEAVES_N": max_leaves_N[1],
        "PY_TREES_REPLAYED": py_trees_replayed,
        "PY_LEAVES_REPLAYED": py_leaves_replayed,
        "PY_REFS_CHECKED": py_refs_checked,
        "EXACT_TABLE_SHA256": res["exact_table_sha256"],
        "PROOFS_GZ_SHA256": res["proofs_gz_sha256"],
        "IMPL_B_SHA256": res["impl_b_verify_sha256"],
    }


def run_self_test():
    cases = [
        ("inadmissible_triple", "bad_triple"),
        ("inflated_f3_claim", "inflate_f3"),
        ("corrupted_dual_weight", "bad_dual"),
        ("negative_dual_weight", "neg_dual"),
        ("impl_b_failure", "ib_fail"),
        ("tampered_digest", "bad_sha"),
    ]
    for name, mode in cases:
        proc = subprocess.run(
            [sys.executable, os.path.abspath(__file__), "--internal-fault", mode],
            capture_output=True, text=True, check=False,
        )
        out = (proc.stdout + proc.stderr).strip()
        if proc.returncode != EXIT_VIOLATION or "VIOLATION:" not in out:
            print("SELF-TEST FAIL on %s: rc=%d out=%r" % (name, proc.returncode, out))
            return EXIT_FAIL
        print("%s: detected -> %s" % (name, out.splitlines()[-1]))

    ctrl = subprocess.run(
        [sys.executable, os.path.abspath(__file__), "--internal-fault", "control"],
        capture_output=True, text=True, check=False,
    )
    out = (ctrl.stdout + ctrl.stderr).strip()
    if ctrl.returncode != 0 or "CONTROL_OK" not in out:
        print("SELF-TEST FAIL on control: rc=%d out=%r" % (ctrl.returncode, out))
        return EXIT_FAIL
    print("positive control: CONTROL_OK")
    print("SELF-TEST PASSED: %d planted violations rejected, control accepted" % len(cases))
    return 0


def run_fault_mode(mode):
    p_res = os.path.join(HERE, "results.json")
    p_tbl = os.path.join(HERE, "results", "exact_table_200.json")
    p_prf = os.path.join(HERE, "results", "proofs_200.txt.gz")
    p_ib = os.path.join(HERE, "results", "impl_b_verify.txt")

    if mode == "control":
        main_check(None)
        print("CONTROL_OK")
        return 0

    res = json.loads(read_bytes(p_res).decode("utf-8"))
    table = json.loads(read_bytes(p_tbl).decode("utf-8"))

    if mode == "bad_triple":
        table["35"]["deleted"] = table["35"]["deleted"][1:]
        nb = json.dumps(table).encode("utf-8")
        res["exact_table_sha256"] = sha256_bytes(nb)
        _OVERRIDE_BYTES[p_tbl] = nb
        _OVERRIDE_BYTES[p_res] = json.dumps(res).encode("utf-8")
    elif mode == "inflate_f3":
        table["90"]["f3_num"] = str(int(table["90"]["f3_num"]) + 1)
        nb = json.dumps(table).encode("utf-8")
        res["exact_table_sha256"] = sha256_bytes(nb)
        _OVERRIDE_BYTES[p_tbl] = nb
        _OVERRIDE_BYTES[p_res] = json.dumps(res).encode("utf-8")
    elif mode in ("bad_dual", "neg_dual"):
        lines = gzip.decompress(read_bytes(p_prf)).decode("utf-8").splitlines()
        in_88 = False
        patched = False
        for i, ln in enumerate(lines):
            if ln.startswith("N 88 "):
                in_88 = True
            elif in_88 and ln.startswith("D "):
                if mode == "bad_dual":
                    lines[i] = "D 1000000 0"
                else:
                    parts = ln.split()
                    parts[4] = "-1"
                    lines[i] = " ".join(parts)
                patched = True
                break
        if not patched:
            return EXIT_FAIL
        ngz = gzip.compress(("\n".join(lines) + "\n").encode("utf-8"), compresslevel=1)
        res["proofs_gz_sha256"] = sha256_bytes(ngz)
        _OVERRIDE_BYTES[p_prf] = ngz
        _OVERRIDE_BYTES[p_res] = json.dumps(res).encode("utf-8")
    elif mode == "ib_fail":
        nib = read_bytes(p_ib).decode("utf-8").replace("failures=0", "failures=1").encode("utf-8")
        res["impl_b_verify_sha256"] = sha256_bytes(nib)
        _OVERRIDE_BYTES[p_ib] = nib
        _OVERRIDE_BYTES[p_res] = json.dumps(res).encode("utf-8")
    elif mode == "bad_sha":
        res["exact_table_sha256"] = "0" * 64
        _OVERRIDE_BYTES[p_res] = json.dumps(res).encode("utf-8")
    else:
        return EXIT_FAIL

    try:
        main_check(None)
    except CheckError as exc:
        print("VIOLATION: %s" % exc)
        return EXIT_VIOLATION
    print("UNEXPECTED_PASS for fault %s" % mode)
    return EXIT_FAIL


def emit_constants(out_path, doc_path, values):
    keys = None
    if doc_path:
        doc_txt = read_bytes(doc_path).decode("utf-8")
        keys = set(re.findall(r"<!--\s*const:([A-Za-z0-9_]+)\s*-->", doc_txt))
    payload = {}
    for k, v in values.items():
        if keys is None or k in keys:
            payload[k] = str(v)
    with open(os.path.abspath(__file__), "rb") as sfh:
        script_sha = hashlib.sha256(sfh.read()).hexdigest()
    with open(out_path, "w", encoding="utf-8") as fh:
        json.dump({"script_sha256": script_sha, "constants": payload}, fh, indent=2, sort_keys=True)
        fh.write("\n")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--full", action="store_true")
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--emit-constants", metavar="FILE")
    ap.add_argument("--doc", metavar="FILE")
    ap.add_argument("--internal-fault", metavar="MODE")
    opts = ap.parse_args()

    if opts.internal_fault:
        return run_fault_mode(opts.internal_fault)
    if opts.self_test:
        return run_self_test()

    try:
        out = main_check(opts)
    except CheckError as exc:
        print("VIOLATION: %s" % exc)
        return EXIT_VIOLATION

    print("Erdos #856 exact rational f_3(N) verification report")
    print("range: 1 <= N <= %d (%.2fx past Dec 2026 N=88 frontier)" % (out["N_MAX"], out["N_MAX"] / 88.0))
    print("f_3(100) = %s | f_3(%d) = %s" % (out["F3_100_FLOAT"], out["N_MAX"], out["F3_NMAX_FLOAT"]))
    print("exact-rational proof trees replayed in Python: %d trees (%d leaves) + %d isolated-step proofs; C+GMP Impl B verified all %d/%d (%d leaves, 0 failures)" % (
        out["PY_TREES_REPLAYED"], out["PY_LEAVES_REPLAYED"], out["PY_REFS_CHECKED"],
        out["N_MAX"], out["N_MAX"], out["TOTAL_LEAVES"]))
    print("PASS")

    if opts.emit_constants:
        emit_constants(opts.emit_constants, opts.doc, out)
        print("constants written to %s" % opts.emit_constants)
    return 0


if __name__ == "__main__":
    sys.exit(main())
