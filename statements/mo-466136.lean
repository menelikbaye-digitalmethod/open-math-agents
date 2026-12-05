import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic

/-!
Source: https://mathoverflow.net/questions/466136

For the unrestricted generating-set questions (1 and 3), take the
elementary abelian 2-group with all nonzero elements as generators. Its
word distance from zero is zero at zero and one everywhere else. For
rank at least two its CDF at its mean differs by at least 1/4 from the
value 1/2 of a nondegenerate Gaussian CDF at its own mean.
-/
namespace OMA.S_mo_466136

abbrev Vertex (n : ℕ) := Fin n → ZMod 2

def radius {n : ℕ} (v : Vertex n) : ℕ := if v = 0 then 0 else 1

noncomputable def meanRadius (n : ℕ) : ℝ :=
  (∑ v : Vertex n, (radius v : ℝ)) / Fintype.card (Vertex n)

noncomputable def cdfAtMean (n : ℕ) : ℝ :=
  ((Finset.univ.filter fun v : Vertex n => (radius v : ℝ) ≤ meanRadius n).card : ℝ) /
    Fintype.card (Vertex n)

theorem main : ∀ n : ℕ, 2 ≤ n →
    cdfAtMean n = (1 : ℝ) / 2 ^ n ∧ (1 : ℝ) / 4 ≤ 1 / 2 - cdfAtMean n := by
  sorry

end OMA.S_mo_466136
