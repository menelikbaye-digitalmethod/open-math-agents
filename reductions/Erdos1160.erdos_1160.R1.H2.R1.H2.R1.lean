import OMAReductions.R_Erdos1160_erdos_1160_R1_H2_R1
import Mathlib.Tactic

/-!
Second reduction of the deficit-three step
`Erdos1160.erdos_1160.R1.H2.R1.H2`:
`g (5 * 2^(m-3)) <= g (2^m)` and `g (7 * 2^(m-3)) <= g (2^m)` for every `m >= 5`.

Both orders are compared with the previous power of two:

* `H1`: `g (5 * 2^(m-3)) <= g (2^(m-1))` and `g (7 * 2^(m-3)) <= g (2^(m-1))`
  (the odd cofactors `5` and `7` cost less than one dyadic step);
* `H2`: `g (2^(m-1)) <= g (2^m)` (Lovász monotonicity along powers of two).

Unlike the deficit-two step, the comparison `H1` survives the numerical check
at every small value of the range (OEIS A000001):

* `m = 5`: `g 20 = 5 <= 14 = g 16` and `g 28 = 4 <= 14 = g 16`;
* `m = 6`: `g 40 = 14 <= 51 = g 32` and `g 56 = 13 <= 51 = g 32`;
* `m = 7`: `g 80 = 52 <= 267 = g 64` and `g 112 = 43 <= 267 = g 64`.

Asymptotically the gap is quadratic: `(2/27)((m-1)^3 - (m-3)^3) = (4/9)m^2 +
O(m)`, while a fixed odd cofactor contributes only `O(m^2)` classes, so `H1`
holds for large `m` as well (Li-Qiao, arXiv:2610.14509v3).
-/

open Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H2_R1

/-- The odd cofactors `5` and `7` cost less than one dyadic step. -/
def H1 : Prop :=
  ∀ m : ℕ, 5 ≤ m →
    g (5 * 2 ^ (m - 3)) ≤ g (2 ^ (m - 1)) ∧
    g (7 * 2 ^ (m - 3)) ≤ g (2 ^ (m - 1))

/-- The counting function does not decrease along powers of two. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → g (2 ^ (m - 1)) ≤ g (2 ^ m)

theorem main : H1 → H2 → OMA.R_Erdos1160_erdos_1160_R1_H2_R1.H2 := by
  intro h1 h2 m hm
  obtain ⟨h5, h7⟩ := h1 m hm
  exact ⟨h5.trans (h2 m (by omega)), h7.trans (h2 m (by omega))⟩

end OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H2_R1
