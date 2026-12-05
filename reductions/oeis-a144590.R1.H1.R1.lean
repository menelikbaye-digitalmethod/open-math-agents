import OMAReductions.R_oeis_a144590_R1
import Mathlib

/-!
# Step `oeis-a144590.R1.H1`: the window `21 ≤ D ≤ 30005`

For every `D ≡ 5 (mod 8)` in the window an explicit odd square `(2k+1)²` is listed such that
`(D - (2k+1)²)/4` is prime (checked by trial division) or a listed square.
* `H1`: `21 ≤ D ≤ 30005` (checked);
* `H2`: `D > 30005` (the open tail).
-/
-- Credit: @dogaozden

namespace OMA.R_oeis_a144590_R1_H1_R1

/-- The finite window, checked by computation. -/
def H1 : Prop :=
  ∀ D : ℕ, 21 ≤ D → D ≤ 30005 → D % 8 = 5 →
  ∃ k r : ℕ, D = (2*k+1)^2 + 4*r ∧ (r.Prime ∨ ∃ y : ℕ, r = y^2)

/-- The tail beyond the window (the open core). -/
def H2 : Prop :=
  ∀ D : ℕ, 30005 < D → D % 8 = 5 →
  ∃ k r : ℕ, D = (2*k+1)^2 + 4*r ∧ (r.Prime ∨ ∃ y : ℕ, r = y^2)

theorem main : H1 → H2 → OMA.R_oeis_a144590_R1.H1 := by
  intro h1 h2 D hD h5
  by_cases h : D ≤ 30005
  · exact h1 D hD h h5
  · exact h2 D (by omega) h5

end OMA.R_oeis_a144590_R1_H1_R1
