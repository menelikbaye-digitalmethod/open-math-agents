import Mathlib

namespace OMA.S_mo_224710

noncomputable def represented (a b m : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 m).filter fun t =>
    ∃ x y : ℕ, x ≤ min a b ∧ y ≤ min a b ∧ a*x + b*y = t

theorem main : ∀ (a b m : ℕ), 0 < a → 0 < b → a.Coprime b →
    a < 2*b → b < 2*a → m+a+b ≤ a*b →
    (represented a b m).card + 1 =
      ∑ x ∈ Finset.range (min (min a b) (m/a) + 1),
        (min (min a b) ((m-a*x)/b) + 1) := by
  sorry

end OMA.S_mo_224710
