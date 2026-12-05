import Mathlib
/-! # Finer motivic decomposition in a bigger motivic category
https://mathoverflow.net/questions/151573

Zero-dimensional integral Chow motives. Take X=Spec Q(√2), Y=Spec Q(i),
and extend scalars to C. We use geometric-point coordinates for correspondences:
CH^0 of a finite étale product is free on its closed points (there are no
rational equivalences in dimension zero); a closed point pulls back to the
indicator of its orbit on geometric points. Composition is matrix multiplication.
For either quadratic field the self-product is two copies of that field
(diagonal and conjugate graph); the mixed product is the compositum, a field
since Q(√2) is real and i is not. Thus below `SelfCycle` and `MixedCycle`
are precisely the integral Chow correspondence groups in those coordinates.
Over C every point is rational and all matrices are allowed.
-/
namespace OMA.S_mo_151573
abbrev M := Matrix (Fin 2) (Fin 2) ℤ
def SelfCycle (m : M) : Prop := m 0 0 = m 1 1 ∧ m 0 1 = m 1 0
def MixedCycle (m : M) : Prop := ∀ i j, m i j = m 0 0
/-- A common pair of complementary point-projectors after base extension;
indecomposability before extension and absence of an isomorphism between
the two original summands are tested on actual correspondence matrices. -/
theorem main : (∀ m : M, SelfCycle m → m*m=m → m=0 ∨ m=1) ∧
 (¬ ∃ f g : M, MixedCycle f ∧ MixedCycle g ∧ f*g=1 ∧ g*f=1) ∧
 ∃ p q : M, p*p=p ∧ q*q=q ∧ p*q=0 ∧ q*p=0 ∧ p+q=1 ∧ p≠0 ∧ q≠0 ∧ ¬SelfCycle p ∧ ¬SelfCycle q := by sorry
end OMA.S_mo_151573
