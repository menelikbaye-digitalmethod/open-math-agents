import Mathlib

/-! Source: https://mathoverflow.net/questions/195303 -/

namespace OMA.S_mo_195303

open scoped BigOperators

noncomputable def retained {U J : Type*} [Fintype U] [DecidableEq U]
    (cover : J → Finset U) (I : Finset J) : Finset (Option U) := by
  classical
  exact insert none ((Finset.univ.filter fun u => ∀ i ∈ I, u ∉ cover i).image some)

def weight {U : Type*} : Option U → ℝ
  | none => 1
  | some _ => 2

/-- Set cover reduces to the minimum-average intersection problem by adjoining an element of weight one to every set and assigning weight two to every original element. -/
theorem main : ∀ (U J : Type*) [Fintype U] [DecidableEq U] [Fintype J]
    (cover : J → Finset U) (s : ℕ),
    (∃ I : Finset J, I.Nonempty ∧ I.card ≤ s ∧ ∀ u : U, ∃ i ∈ I, u ∈ cover i) ↔
    ∃ I : Finset J, I.Nonempty ∧ I.card ≤ s ∧
      (∑ x ∈ retained cover I, weight x) / (retained cover I).card ≤ 1 := by sorry

end OMA.S_mo_195303
