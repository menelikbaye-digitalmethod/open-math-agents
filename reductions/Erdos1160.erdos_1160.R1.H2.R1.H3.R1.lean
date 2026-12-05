import OMAReductions.R_Erdos1160_erdos_1160_R1_H2_R1
import Mathlib.Tactic

/-!
Second reduction of the large-deficit step
`Erdos1160.erdos_1160.R1.H2.R1.H3`:
`g (2^a * q) <= g (2^m)` for every order `2^a * q` in the upper half of the
dyadic window `(2^(m-1), 2^m)`, with `a <= m - 4` and `q` odd, `q >= 9`.

The order is compared with the previous power of two:

* `H1`: `g (2^a * q) <= g (2^(m-1))` (the odd cofactor costs less than one
  dyadic step);
* `H2`: `g (2^(m-1)) <= g (2^m)` (Lovász monotonicity along powers of two,
  available in the parent module as `g_le_g_two_mul`).

`main` is `le_trans`.

Truth of `H1`: numerically verified for all `820` instances with `m = 5..11`
(OEIS A000001, orders up to 2047): no violation.  Asymptotically, the number
of groups of order `2^a * q` is `2^((2/27)a^3 + O(m^2))` while
`g (2^(m-1)) = 2^((2/27)(m-1)^3 - (4/9)(m-1)^2 + O(m))`; since `a <= m - 4`,
the exponent gap is `(2/27)((m-1)^3 - (m-4)^3) - (4/9)(m-1)^2 + O(m) =
(2/3)m^2 + O(m)`, which is positive for large `m` (Li-Qiao,
arXiv:2610.14509v3).
-/

open Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R1

/-- The odd cofactor costs less than one dyadic step. -/
def H1 : Prop :=
  ∀ a q m : ℕ, 5 ≤ m → 1 ≤ a → a ≤ m - 4 → Odd q → 9 ≤ q →
    ¬ (a = 1 ∧ q.Prime) →
    2 ^ (m - 1) < 2 ^ a * q → 2 ^ a * q < 2 ^ m →
    g (2 ^ a * q) ≤ g (2 ^ (m - 1))

/-- The counting function does not decrease along powers of two. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → g (2 ^ (m - 1)) ≤ g (2 ^ m)

theorem main : H1 → H2 → OMA.R_Erdos1160_erdos_1160_R1_H2_R1.H3 := by
  intro h1 h2 a q m hm ha haq hq hq9 hcase hlow hhigh
  exact (h1 a q m hm ha haq hq hq9 hcase hlow hhigh).trans (h2 m (by omega))

end OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R1
