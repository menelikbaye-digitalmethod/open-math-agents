import Mathlib
/-! # Local polynomials of Frobenius-semisimple Weil representations which are tensor products of an Artin representation and an unramified character
https://mathoverflow.net/questions/318808
-/
namespace OMA.S_mo_318808
/-- Evaluated inverse-Frobenius determinant, using the stable inertia-fixed space. -/
noncomputable def localValue {V : Type*} [AddCommGroup V] [Module ℂ V]
    (S : Submodule ℂ V) (B : V →ₗ[ℂ] V) (h : ∀ v ∈ S, B v ∈ S) (t : ℂ) : ℂ :=
  LinearMap.det (LinearMap.id - t • B.restrict h)

/-- Abstract Weil-group data: degree is the unramified quotient, g is a lift of extension Frobenius of residue degree f, and I is extension inertia. -/
theorem main : ∀ (W V : Type) [Group W] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (A : W →* (V ≃ₗ[ℂ] V)) (hA : Set.Finite (Set.range A))
    (d : W →* Multiplicative ℤ) (μ : ℂˣ) (I : Subgroup W)
    (hI : ∀ i ∈ I, d i = 1) (g : W) (f : ℕ) (hf : 0 < f) (hg : (d g).toAdd = (f : ℤ)),
    let S : Submodule ℂ V := ⨅ i : I, LinearMap.ker ((A i).toLinearMap - LinearMap.id)
    let B := (((μ : ℂ) ^ (d g⁻¹).toAdd) • (A g⁻¹).toLinearMap)
    ∀ (stable : ∀ v ∈ S, B v ∈ S) (t : ℂ), localValue S B stable t = 0 →
      ∃ m : ℕ, 0 < m ∧ (t / (μ : ℂ)^f)^m = 1 := by sorry
end OMA.S_mo_318808
