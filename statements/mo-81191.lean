import Mathlib
/-! # In what sense does the Berezinian generalize the determinant?
https://mathoverflow.net/questions/81191
A graded vector space over a field is a family indexed by ZMod 2; a degree-zero map acts componentwise. The odd block must be invertible for the Berezinian quotient. -/
namespace OMA.S_mo_81191
abbrev Forms (K V : Type*) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] := V [⋀^Fin (Module.finrank K V)]→ₗ[K] K
variable {K : Type*} [Field K] {V : ZMod 2 → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, FiniteDimensional K (V i)]
abbrev BerLine (K : Type*) [Field K] (V : ZMod 2 → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, FiniteDimensional K (V i)] := Forms K (V 0) →ₗ[K] Forms K (V 1)
noncomputable def berezinian (f : ∀ i, V i →ₗ[K] V i) : K := LinearMap.det (f 0) / LinearMap.det (f 1)
theorem main : ∀ (K : Type*) [Field K] (V : ZMod 2 → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, FiniteDimensional K (V i)], Module.finrank K (BerLine K V) = 1 ∧ ∀ (f : ∀ i, V i →ₗ[K] V i) (h : Function.Bijective (f 1)) (L : BerLine K V) (ω : Forms K (V 0)), (L (ω.compLinearMap (f 0))).compLinearMap (LinearEquiv.ofBijective (f 1) h).symm.toLinearMap = berezinian f • L ω := by sorry
end OMA.S_mo_81191
