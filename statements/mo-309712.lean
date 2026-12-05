import Mathlib
/-! # Valuation with values in a semiring?
https://mathoverflow.net/questions/309712

The common definition uses a zero-reflecting multiplicative map and a triangle
inequality in an ordered semiring. Ordinary nonnegative-real addition recovers
absolute values, and max-addition on any ordered value group with zero recovers
valuations with trivial support. The strict-value equality means unequal values,
not merely unequal ring elements.
-/
namespace OMA.S_mo_309712
universe u w
def IsSemival {R S : Type*} [Ring R] [CommSemiring S] [PartialOrder S] (v : R → S) : Prop :=
 v 1 = 1 ∧ (∀ x y, v (x*y) = v x * v y) ∧ (∀ x, v x = 0 ↔ x = 0) ∧ ∀ x y, v (x+y) ≤ v x + v y

theorem main : (∀ (R : Type u) [Ring R] (v : R → NNReal), IsSemival v ↔ ∃ a : AbsoluteValue R NNReal, a 1 = 1 ∧ ∀ x, a x = v x) ∧
 (∀ (G : Type w) [LinearOrderedCommGroupWithZero G], ∃ s : CommSemiring G, (∀ x y : G, s.add x y = max x y) ∧ (∀ x y : G, s.mul x y = x*y) ∧ s.zero = (0:G) ∧ s.one = (1:G) ∧ @IsOrderedRing G s.toSemiring _ ∧
 ∀ (R : Type u) [Ring R] (v : R → G), (@IsSemival R G _ s _ v ↔ ∃ a : Valuation R G, (∀ x, a x = v x) ∧ ∀ x, a x = 0 ↔ x = 0) ∧ (@IsSemival R G _ s _ v → ∀ x y, v x ≠ v y → v (x+y) = max (v x) (v y))) := by sorry
end OMA.S_mo_309712
