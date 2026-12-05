import Mathlib

namespace OMA.S_mo_228740

/-- Can the stated two-variable, two-state minimization be made submodular
on the product lattice, with minimizers decoded in the original labels?
Source: https://mathoverflow.net/questions/228740 -/
theorem main :
    ∀ T : Bool → Bool → ℝ, (∀ i j, 0 ≤ T i j) →
      ∃ e : Equiv.Perm Bool,
        let F : Bool × Bool → ℝ := fun x => T x.1 (e x.2)
        (∀ x y : Bool × Bool, F (x ⊓ y) + F (x ⊔ y) ≤ F x + F y) ∧
        (∀ x : Bool × Bool,
          (∀ y, F x ≤ F y) ↔ ∀ y : Bool × Bool, T x.1 (e x.2) ≤ T y.1 y.2) := by
  sorry

end OMA.S_mo_228740
