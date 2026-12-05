import Mathlib

/-! # Properties of log smooth schemes
https://mathoverflow.net/questions/302296

Rank-one global charts over the standard log point suffice to test the proposed
implication. For the chart ℕ → ℕ, 1 ↦ e, the toric base change has coordinate
ring k[T]/(T^e): the base parameter pulls back to T^e and is zero at the log
point. The chart criterion for log smoothness asks that e be invertible (the
group map is injective with cyclic cokernel of order e) and that the comparison
algebra be smooth. Both chart monoids are fine, sharp and saturated.
-/
namespace OMA.S_mo_302296

abbrev ChartFiber (k : Type) [Field k] (e : ℕ) := AdjoinRoot ((Polynomial.X : Polynomial k) ^ e)

theorem main : ∀ (k : Type) [Field k] (e : ℕ) (_ : 0 < e) (_ : IsUnit (e : k))
    (A : Type) [CommRing A] [Algebra (ChartFiber k e) A] [Algebra.Smooth (ChartFiber k e) A], IsReduced A := by sorry
end OMA.S_mo_302296
