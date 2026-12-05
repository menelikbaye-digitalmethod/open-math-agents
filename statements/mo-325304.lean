import Mathlib

/-! # The Zariski Riemann Space, but with Local Rings
https://mathoverflow.net/questions/325304

The two standard affine charts of the projective line induce a cover on valuation rings for each nonzero field element, but need not cover the local subrings. -/
namespace OMA.S_mo_325304
abbrev Loc (K : Type*) [Field K] := {R : Subring K // IsLocalRing R}
def V {K : Type*} [Field K] (a : K) : Set (Loc K) := {R | a ∈ R.val}
def Z {K : Type*} [Field K] (a : K) : Set (ValuationSubring K) := {R | a ∈ R}
theorem main : (∀ (K : Type*) [Field K] (a : K), Z a ∪ Z a⁻¹ = Set.univ) ∧
    V Complex.I ∪ V Complex.I⁻¹ ≠ Set.univ := by sorry
end OMA.S_mo_325304
