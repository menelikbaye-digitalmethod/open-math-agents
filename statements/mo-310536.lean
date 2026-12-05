import Mathlib

/-! # Trying to understand why this local coordinates parametrizes a manifold
https://mathoverflow.net/questions/310536

In a hypersurface chart of an (n+1)-manifold the base coordinates on Q have
length n. A jet records the component derivatives in all ambient directions,
including the normal direction. Group the positive-order Taylor coefficients
with the base coordinates and put the order-zero coefficients last.
-/
namespace OMA.S_mo_310536

abbrev V (m : ℕ) := Fin m → ℝ
abbrev Higher (m r : ℕ) := {a : Fin m → Fin (r+1) //
  0 < ∑ i, (a i).val ∧ ∑ i, (a i).val ≤ r} → V m
abbrev Parameters (n r : ℕ) := V n × Higher (n+1) r
abbrev Jet (n r : ℕ) := Parameters n r × V (n+1)
def Y {n r : ℕ} (i : Fin (n+1)) (j : Jet n r) : ℝ := j.2 i
def singular {n r : ℕ} (j : Jet n r) : Prop := j.2 = 0

/-- Independence everywhere in a jet chart, and smooth slice coordinates
(parametrization and inverse) for the singular locus in every chart domain. -/
theorem main : ∀ (n r : ℕ) (U : Set (Jet n r)), IsOpen U →
    (∀ j ∈ U, LinearIndependent ℝ (fun i => fderiv ℝ (Y (n:=n) (r:=r) i) j)) ∧
    ∃ (p : Parameters n r → Jet n r) (q : Jet n r → Parameters n r),
      ContDiff ℝ ⊤ p ∧ ContDiff ℝ ⊤ q ∧ IsOpen (p ⁻¹' U) ∧
      p '' (p ⁻¹' U) = {j ∈ U | singular j} ∧
      Function.LeftInverse q p ∧ ∀ j ∈ U, singular j → p (q j) = j := by sorry
end OMA.S_mo_310536
