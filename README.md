# Erdős Problem #856 — exact rational LP-dual certified values of $f_3(N)$

> **Scope, up front.** This is a **partial computational result**. Erdős Problem
> [#856](https://www.erdosproblems.com/856) is **open** and asks for the asymptotic growth of
> $$f_k(N) = \max\Bigl\{\sum_{a \in A} \frac{1}{a} : A \subseteq \{1, \dots, N\},\ \text{no } k \text{ distinct elements have equal pairwise lcms}\Bigr\}.$$
> Nothing asymptotic is proved here. What is certified here is the complete table of **exact
> rational values of $f_3(N)$** for every **$1 \le N \le \text{<!-- const:N_MAX -->200<!-- /const -->}$**
> (more than **2× beyond** David Balsa's December 23, 2026 $N \le 88$ frontier), paired with
> **self-certifying exact-rational branch-and-dual proof trees** verified from scratch with **zero
> floating-point reliance** by two completely independent exact-rational verifiers (pure Python
> `fractions.Fraction` and C11 + GNU GMP `mpq_t`).

## Main results

* **Range certified:** $1 \le N \le \text{<!-- const:N_MAX -->200<!-- /const -->}$ (exact rational $f_3(N)$ and explicit maximizing set $A(N) = \{1, \dots, N\} \setminus D(N)$ for every $N$).
* **Key exact values:**
  * $f_3(35) - f_3(34) = \frac{1}{210}$ (first transition away from $\{n \le N : \omega(n) \neq 2\}$).
  * $f_3(100) \approx \text{<!-- const:F3_100_FLOAT -->3.617488878554<!-- /const -->}$.
  * $f_3(\text{<!-- const:N_MAX -->200<!-- /const -->}) \approx \text{<!-- const:F3_NMAX_FLOAT -->3.905171371752<!-- /const -->}$.
* **Exact baseline reproduction:** 88/88 exact rational match with David Balsa's `baselines/table88.json` ($1 \le N \le 88$, including $f_3(60) = 33287044551835367539895867/9690712164777231700912800$, $f_3(80) \approx 3.548135772265$, and $f_3(88) \approx 3.585305347275$).
* **Total exact-rational proof leaves across all $1 \le N \le \text{<!-- const:N_MAX -->200<!-- /const -->}$:** `<!-- const:TOTAL_LEAVES -->87867<!-- /const -->` (largest single proof tree: `<!-- const:MAX_LEAVES -->5834<!-- /const -->` leaves at $N = \text{<!-- const:MAX_LEAVES_N -->196<!-- /const -->}$).

## Method & zero-float exact certification

Maximizing $\sum_{a \in A} 1/a$ over lcm-3-free $A \subseteq \{1, \dots, N\}$ is equivalent to
minimizing the deletion cost $W(D) = \sum_{a \in D} 1/a$ subject to hitting every bad triple
$T = \{a, b, c\}$ with $\mathrm{lcm}(a, b) = \mathrm{lcm}(a, c) = \mathrm{lcm}(b, c)$.

Unlike 128-bit integer scaling by $\mathrm{lcm}(1, \dots, N)$ (which overflows `uint128` at
$N = 89$), every optimality proof here is an **exact-rational branch-and-dual proof tree**:

1. **Candidate generation & proof-tree construction (`certify_856.py`):** HiGHS finds a candidate
   optimal deletion set $D^*$ (exact rational cost $W^* = \sum_{a \in D^*} 1/a$) and solves LP
   relaxations along a compact branch-and-bound tree. Floating-point LP duals $y_T \ge 0$ are
   rationalized to $y_T = \mathrm{num}_T / Q$. **Neither HiGHS nor floating-point arithmetic is
   trusted by the verifier.**
2. **Unconditional exact-rational leaf certificate:** At any node with forced-deleted set $D_0$,
   forced-kept set $K_0$ (after exact unit propagation), and residual triples $T' = T \setminus K_0$,
   ANY nonnegative rational vector $y_{T'} \ge 0$ satisfies, for every admissible $D \supseteq D_0$
   disjoint from $K_0$,
   $$\sum_{a \in D} \frac{1}{a} \ge \sum_{a \in D_0} \frac{1}{a} + \sum_{T'} y_{T'} - \sum_{a \in U} \max\!\left(0, \sum_{T' \ni a} y_{T'} - \frac{1}{a}\right).$$
   Every dual leaf certifies this exact rational lower bound is $\ge W^*$.
3. **Dual independent exact-rational verification:**
   * **Implementation A (`verify.py`, Python 3.9+ stdlib `fractions.Fraction`, < 5 s):**
     independently enumerates all bad triples, checks admissibility and exact $f_3(N)$, matches
     88/88 Balsa baselines, replays every branch/propagation/leaf of all `<!-- const:N_MAX -->200<!-- /const -->`
     proof trees in exact `Fraction` arithmetic, and passes a 6-case planted-fault `--self-test`.
   * **Implementation B (`verify_856_b.c`, C11 + GNU GMP `mpq_t`):** independently enumerates all
     bad triples in C, checks admissibility and exact deletion costs, and replays every single
     proof-tree node in `mpq_t` arithmetic (`failures = 0`).

### Artifact SHA-256 digests

* `results/exact_table_200.json`: `<!-- const:EXACT_TABLE_SHA256 -->428bd8f573403b82036acac2ebad9a5ee96535ee55ea862d1851eb554160e53c<!-- /const -->`
* `results/proofs_200.txt.gz`: `<!-- const:PROOFS_GZ_SHA256 -->1e2e07c72ff2dda86528d18adebc562f971d86b6afeee3682d0a880d43ad4e5f<!-- /const -->`
* `results/impl_b_verify.txt`: `<!-- const:IMPL_B_SHA256 -->3f5e29cfd23c93c84f5354d5c9737f5d9f8b92067ce5fd70f238fed7478f4cfb<!-- /const -->`

## Verify

Python 3.9+ standard library only (< 5 s):

```sh
./verify.sh                     # full exact-rational verification + 6-case self-test
python3 verify.py               # digests, 88/88 baselines, full exact proof-tree replay
python3 verify.py --self-test   # 6 planted faults rejected (exit 10 + VIOLATION:), control CONTROL_OK
```

## Prior work and credits

* David Balsa (erdosproblemaday.com submission `tyqylm`, 2026-12-23, `davidbp87-droid/erdos-856-f3-exact`):
  exact values of $f_3(N)$ for $1 \le N \le 88$ (all 88/88 reproduced identically here).
* Guillerblues (erdosproblemaday.com submission `jas74d`, 2026-12-21) and Bitmatico (`vqtkua`,
  2026-12-23): proof of the first transition at $N = 35$ and exact thresholds $N_k$ for $k \ge 3$.
* Erdős (1970), Tang & Zhang (`arXiv:2512.20055`), Bucić, He & Lee (`arXiv:2610.26686`), and
  Palomar `PALOMAR-2026-12-15-000008`.

## Licence

MIT (see `LICENCE`).
