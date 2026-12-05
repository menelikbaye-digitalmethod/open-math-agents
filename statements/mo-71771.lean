import Mathlib

/-! # Can I recognize the quotient of a group by a closed subgroup?
https://mathoverflow.net/questions/71771 -/

namespace OMA.S_mo_71771

open scoped BigOperators
noncomputable section

abbrev V := Fin 2 → ℂ
abbrev W := Fin 3 → ℂ
def sumMap : W →ₗ[ℂ] ℂ := ∑ i, LinearMap.proj i
abbrev Plane := sumMap.ker

def vertex (i : Fin 3) : Plane :=
  ⟨fun j => (if i = j then 1 else 0) - 1 / 3, by
    change (∑ k, LinearMap.proj k) _ = 0
    simp [LinearMap.sum_apply, Finset.sum_sub_distrib]⟩

def Centered : Submodule ℂ (Fin 3 → V) :=
  LinearMap.ker (∑ i, LinearMap.proj i)

def permPlane (σ : Equiv.Perm (Fin 3)) (x : Plane) : Plane :=
  ⟨fun i => x.1 (σ.symm i), by
    have h := x.2
    change (∑ k, LinearMap.proj k) x.1 = 0 at h
    change (∑ k, LinearMap.proj k) (fun i => x.1 (σ.symm i)) = 0
    simpa only [LinearMap.sum_apply, LinearMap.proj_apply, Equiv.sum_comp] using h⟩

/-- A linear identification on the ambient affine spaces, restricting on the
invertible locus and inducing the orbit identification with unordered triples. -/
theorem main : ∃ E : (Plane →ₗ[ℂ] V) ≃ₗ[ℂ] Centered,
  (∀ (f : Plane →ₗ[ℂ] V) (i : Fin 3), (E f).1 i = f (vertex i)) ∧
  (∀ (f : Plane →ₗ[ℂ] V), Function.Bijective f ↔ Submodule.span ℂ (Set.range (E f).1) = ⊤) ∧
  (∀ (f g : Plane →ₗ[ℂ] V), (∃ σ : Equiv.Perm (Fin 3), ∀ x, g x = f (permPlane σ x)) ↔
    (∃ σ : Equiv.Perm (Fin 3), ∀ i, (E g).1 i = (E f).1 (σ i))) := by sorry

end
end OMA.S_mo_71771
