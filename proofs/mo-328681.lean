import OMAStatements.S_mo_328681
import Mathlib

-- Counterexample: the dual numbers A = ℂ[ε] (ε² = 0, with the l¹ norm), lifted to the
-- universe u, the derivation D(r + mε) = mε and a = ε. Then D a = a, so no iterate of D
-- kills a, while every character φ has φ(ε)² = φ(ε²) = 0, so φ(Dⁿ a) = φ(ε) = 0.

namespace OMA.P328681

open TrivSqZeroExt

abbrev T := TrivSqZeroExt ℂ ℂ

universe u

noncomputable def Dlin : ULift.{u} T →ₗ[ℂ] ULift.{u} T where
  toFun x := ULift.up (inr x.down.snd)
  map_add' x y := by
    apply ULift.ext
    ext <;> simp
  map_smul' c x := by
    apply ULift.ext
    ext <;> simp

noncomputable def D : Derivation ℂ (ULift.{u} T) (ULift.{u} T) :=
  Derivation.mk' Dlin (fun x y => by
    apply ULift.ext
    simp only [Dlin, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, ULift.add_down,
      ULift.mul_down]
    ext
    · simp
    · simp [snd_mul]
      ring)

noncomputable def a : ULift.{u} T := ULift.up (inr 1)

theorem Da : D.{u} a = a := by
  apply ULift.ext
  simp [D, Dlin, a]

theorem a_ne : a.{u} ≠ 0 := by
  intro h
  have := congrArg (fun x : ULift.{u} T => x.down.snd) h
  simp [a] at this

theorem a_sq : a.{u} * a = 0 := by
  apply ULift.ext
  simp [a, inr_mul_inr]

theorem phi_a (φ : ULift.{u} T →ₐ[ℂ] ℂ) : φ a = 0 := by
  have h : φ a * φ a = 0 := by rw [← map_mul, a_sq, map_zero]
  exact mul_self_eq_zero.1 h

end OMA.P328681

open OMA.P328681 in
theorem OMA.solution : type_of% @OMA.S_mo_328681.main := by
  intro h
  have hit : ∀ n : ℕ, ((fun b => D b)^[n]) a = a :=
    fun n => Function.iterate_fixed Da n
  obtain ⟨k, hk⟩ := h (ULift T) D a (fun φ _ => ⟨0, by simpa using phi_a φ⟩)
  rw [hit k] at hk
  exact a_ne hk
