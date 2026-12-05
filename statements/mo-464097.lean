import Mathlib
/-! # Extensions of F-isocrystals
https://mathoverflow.net/questions/464097

Counterexample at the smooth affine scheme Spec(F₂ × F₂), with b its first point.
On each component an F-isocrystal is a finite-dimensional Q₂-space with a linear
automorphism (Witt Frobenius is the identity). Thus objects and arrows on X are
pairs, and pullback selects component false. We exhibit an extension of the unit
by itself with middle space Q₂² on each component. It splits after pullback but
not on X, so the homomorphism on Yoneda Ext¹ has nonzero kernel.
-/
namespace OMA.S_mo_464097
abbrev K := ℚ_[2]
abbrev V := K × K
structure ExtData where
  frob : V ≃ₗ[K] V
  incl : K →ₗ[K] V
  proj : V →ₗ[K] K
  inj : Function.Injective incl
  surj : Function.Surjective proj
  exact_seq : LinearMap.range incl = LinearMap.ker proj
  incl_equiv : ∀ x, frob (incl x) = incl x
  proj_equiv : ∀ v, proj (frob v) = proj v

def Splits (e : ExtData) : Prop := ∃ s : K →ₗ[K] V, (∀ x, e.proj (s x) = x) ∧ ∀ x, e.frob (s x) = s x

theorem main : ∃ E : Bool → ExtData, Splits (E false) ∧ ¬ (∀ i, Splits (E i)) := by sorry
end OMA.S_mo_464097
