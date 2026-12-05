import OMAStatements.S_mo_198735
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.PowerSeries.Inverse

universe u

namespace OMA.S_mo_198735

open TrivSqZeroExt

private theorem refute_with_square_zero_extension (R K : Type u)
    [CommRing R] [IsLocalRing R] [Field K] [Algebra R K]
    (x : R) (hx : ¬ IsUnit x) (hxK : algebraMap R K x ≠ 0) :
    ¬ (type_of% @main.{u}) := by
  let : Module Rᵐᵒᵖ K := Module.compHom K (RingEquiv.toOpposite R).symm.toRingHom
  have : IsCentralScalar R K := ⟨fun _ _ ↦ rfl⟩
  let A := TrivSqZeroExt R K
  let : CommRing A := inferInstanceAs (CommRing (TrivSqZeroExt R K))
  have hLocal : IsLocalRing A :=
    IsLocalRing.of_isUnit_or_isUnit_one_sub_self (R := A) fun a ↦ by
      rcases IsLocalRing.isUnit_or_isUnit_one_sub_self a.fst with ha | ha
      · exact Or.inl ((isUnit_iff_isUnit_fst (x := a)).mpr ha)
      · exact Or.inr ((isUnit_iff_isUnit_fst (x := (1 - a : A))).mpr ha)
  let m := IsLocalRing.maximalIdeal A
  let e : A := inr (1 : K)
  have he : e ≠ 0 := fun h ↦ one_ne_zero (congrArg snd h : (1 : K) = 0)
  have hxA : (inl x : A) ∈ m := by
    change (inl x : A) ∈ IsLocalRing.maximalIdeal A
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_inl_iff]
    exact hx
  -- The square-zero element e is divisible by every power of (x, 0).
  have he_mem (n : ℕ) : e ∈ m ^ n := by
    let y := (algebraMap R K x ^ n)⁻¹
    have hmul : (inl x : A) ^ n * inr y = e := calc
      (inl x : A) ^ n * inr y = inl (x ^ n) * inr y := by rw [inl_pow]
      _ = inr (x ^ n • y) := inl_mul_inr _ _
      _ = e := by
        rw [Algebra.smul_def, map_pow]
        exact congrArg inr (mul_inv_cancel₀ (pow_ne_zero n hxK))
    rw [← hmul]
    exact (m ^ n).mul_mem_right _ (Ideal.pow_mem_pow hxA n)
  let completionMap := algebraMap A (AdicCompletion m A)
  have he_zero : completionMap e = 0 := by
    apply AdicCompletion.ext_evalₐ
    intro n
    change AdicCompletion.evalₐ m n (algebraMap A (AdicCompletion m A) e) = _
    rw [map_zero, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply,
      AdicCompletion.evalₐ_of, Ideal.Quotient.eq_zero_iff_mem]
    exact he_mem n
  have hNotInj : ¬ Function.Injective completionMap :=
    fun hinj ↦ he (hinj (he_zero.trans (map_zero completionMap).symm))
  have hNotNoeth : ¬ IsNoetherianRing A := by
    intro hNoeth
    apply hNotInj
    intro a b hab
    apply AdicCompletion.of_injective m A
    simpa only [completionMap, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply]
      using hab
  intro h
  exact hNotInj (h A hNotNoeth).injective

end OMA.S_mo_198735

open OMA.S_mo_198735 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_198735.main) := by
  refine refute_with_square_zero_extension (PowerSeries (ULift ℚ))
    (FractionRing (PowerSeries (ULift ℚ))) PowerSeries.X ?_ ?_
  · rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_X]
    exact not_isUnit_zero
  · exact fun h ↦ PowerSeries.X_ne_zero (IsFractionRing.to_map_eq_zero_iff.mp h)
