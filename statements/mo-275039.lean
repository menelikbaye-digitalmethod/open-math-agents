import Mathlib

/-!
# MathOverflow 275039

Source: https://mathoverflow.net/questions/275039

Is there an open bounded contractible domain `A ⊂ ℝ^{2n}` with smooth boundary
that is not symplectomorphic to a star-shaped domain, with respect to the
standard symplectic structure on `ℝ^{2n}`?

A bounded domain with smooth boundary is given by a regular defining function:
`A` is the negative set of a smooth function whose derivative is non-vanishing
on the zero set, and the closed sublevel set is bounded. A star-shaped domain
is an open star-convex set. A symplectomorphism is a smooth diffeomorphism
whose derivative lies in the symplectic group of the standard form at every
point.
-/

open Matrix Set Bornology Function

namespace OMA.S_mo_275039

/-- The standard coordinate space of even dimension `2n`. -/
abbrev E (n : Type*) := (n ⊕ n) → ℝ

/-- A bounded domain with smooth boundary, cut out by a regular defining function. -/
def IsBoundedSmoothDomain {n : Type*} [Fintype n] (A : Set (E n)) : Prop :=
  ∃ ρ : E n → ℝ,
    ContDiff ℝ ⊤ ρ ∧
      A = {x | ρ x < 0} ∧
        IsBounded {x | ρ x ≤ 0} ∧
          ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0

/-- A diffeomorphism of open sets in `E n` whose derivative preserves the
standard symplectic form. -/
def IsSymplectomorphism {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Set (E n)) (f g : E n → E n) : Prop :=
  ContDiffOn ℝ ⊤ f A ∧
    ContDiffOn ℝ ⊤ g B ∧
      InvOn g f A B ∧
        ∀ x ∈ A,
          LinearMap.toMatrix' (fderiv ℝ f x).toLinearMap ∈ symplecticGroup n ℝ

theorem main :
    ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n) (_ : Nonempty n) (A : Set (E n)),
      IsBoundedSmoothDomain A ∧
        IsOpen A ∧
          ContractibleSpace A ∧
            ∀ (B : Set (E n)) (x : E n) (f g : E n → E n),
              IsOpen B → StarConvex ℝ x B → ¬ IsSymplectomorphism A B f g := by
  sorry

end OMA.S_mo_275039
