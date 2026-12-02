# Erdős Problem 1129 — Optimal 3-Node Canonical Interpolation (`variants.three_nodes`)

Self-contained Lean 4 (`v4.35.0`) and Mathlib proof of Bernstein's 1931 theorem for Erdős Problem 1129 (`Erdos1129.erdos_1129.variants.three_nodes`), reproducing the exact upstream statement and supporting definitions from `google-deepmind/formal-conjectures` at pinned commit [`fd5737c67684dc91279cdb2d54f7627e5e924b3c`](https://github.com/google-deepmind/formal-conjectures/blob/fd5737c67684dc91279cdb2d54f7627e5e924b3c/FormalConjectures/ErdosProblems/1129.lean).

## Theorem

```lean
theorem erdos_1129.variants.three_nodes :
    {x : Fin 3 → ℝ | IsCanonical x ∧ IsMinimiser x} = ({![(-1 : ℝ), 0, 1]} : Set (Fin 3 → ℝ)) ∧
      lebesgueConstant (![(-1 : ℝ), 0, 1] : Fin 3 → ℝ) = 5 / 4
```

Among all canonical 3-point node sets $x_0 < x_1 < x_2$ in $[-1, 1]$ with $-1, 1 \in \{x_0, x_1, x_2\}$, the unique minimiser of the Lebesgue constant
$$\Lambda(x) = \sup_{t \in [-1, 1]} \sum_{k=0}^{2} |l_k(t)|$$
is $(-1, 0, 1)$, and its Lebesgue constant is exactly $5/4$.

## Proof Overview

1. **Explicit 3-node expansion:** Expand `lebesgueFunction x t` into the sum of three explicit Lagrange basis absolute values for any `x : Fin 3 → ℝ`.
2. **Universal lower bound (`5 / 4 ≤ lebesgueConstant y`):** For any 3-point node set `y` in `[-1, 1]` with gaps $u = y_1 - y_0 > 0$ and $v = y_2 - y_1 > 0$, evaluating the Lebesgue function at the interior midpoints $t_1 = (y_0 + y_1)/2$ and $t_2 = (y_1 + y_2)/2$ gives
   $$L_y(t_1) = 1 + \frac{u^2}{2(u+v)v}, \qquad L_y(t_2) = 1 + \frac{v^2}{2(u+v)u}.$$
   Since $\max\!\left(\frac{u^2}{2(u+v)v}, \frac{v^2}{2(u+v)u}\right) \ge \frac{1}{4}$, every 3-point node set satisfies $\Lambda(y) \ge 5/4$.
3. **Exact value for `![-1, 0, 1]`:** On $[-1, 0]$, $L(t) = 1 - t - t^2 = \frac{5}{4} - (t + \frac{1}{2})^2 \le \frac{5}{4}$; on $[0, 1]$, $L(t) = 1 + t - t^2 = \frac{5}{4} - (t - \frac{1}{2})^2 \le \frac{5}{4}$, with equality at $t = \pm \frac{1}{2}$. Hence $\Lambda(-1, 0, 1) = 5/4$ and `![-1, 0, 1]` is a minimiser.
4. **Uniqueness:** Any canonical minimiser has the form $(-1, a, 1)$ with $-1 < a < 1$ and $\Lambda(-1, a, 1) \le 5/4$. Applying the two midpoint inequalities forces $a \le 0$ and $0 \le a$, hence $a = 0$.

## Verification

- **Toolchain:** `leanprover/lean4:v4.35.0`
- **Build:** `lake --wfail build Erdos1129 Solution` (0 errors, 0 warnings)
- **Axioms:** `#print axioms Erdos1129.erdos_1129.variants.three_nodes` depends only on `[propext, Classical.choice, Quot.sound]`
- **Comparator:** `comparator.json` configures Palomar Comparator verification of `Solution` against `Challenge`.

## Licensing

- `Challenge.lean` reproduces the upstream problem statement and supporting definitions under the Apache-2.0 License.
- All proof code and repository metadata are licensed under the MIT License (see `LICENSE`).
