import Mathlib
/-! # Weak assassins and essential morphisms
https://mathoverflow.net/questions/156040

A class of examples consists of local rings with non-finitely generated square-zero maximal ideal (e.g. a field extended by an infinite-dimensional square-zero vector space).
-/
namespace OMA.S_mo_156040
def ann {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L] (x : L) : Ideal R where
  carrier := {r | r • x = 0}
  zero_mem' := zero_smul _ _
  add_mem' := by intro a b ha hb; change (a+b) • x = 0; rw [add_smul, show a • x = 0 from ha, show b • x = 0 from hb, add_zero]
  smul_mem' := by intro a b hb; change (a*b) • x = 0; rw [mul_smul, show b • x = 0 from hb, smul_zero]
def weak (R L : Type*) [CommRing R] [AddCommGroup L] [Module R L] : Set (Ideal R) := {p | ∃ x : L, p ∈ (ann x).minimalPrimes}
theorem main : ∀ (R : Type*) [CommRing R] (m : Ideal R), m.IsMaximal → ¬ m.FG → (∀ a ∈ m, ∀ b ∈ m, a*b = 0) → ¬ IsNoetherianRing R ∧ (∀ (L : Type*) [AddCommGroup L] [Module R L], weak R L = {p | p.IsPrime ∧ ∃ x : L, ann x = p}) ∧ (∀ (M N : Type*) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N), Function.Injective f → (∀ n : N, n ≠ 0 → ∃ r : R, r • n ≠ 0 ∧ r • n ∈ LinearMap.range f) → weak R M = weak R N) := by sorry
end OMA.S_mo_156040
