import OMAStatements.S_mo_168514
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_168514.main := by
  intro p q hp _ h
  let φ := algebraMap ℤ ℚ
  have hinj := Polynomial.map_injective φ (FaithfulSMul.algebraMap_injective ℤ ℚ)
  let S := nonZeroDivisors ℤ
  have hcop : IsCoprime (p.map φ) (q.map φ) := IsRelPrime.isCoprime fun d hP hQ => by
    have hd : d ≠ 0 := fun hz => hp.ne_zero (hinj (by simpa using zero_dvd_iff.mp (hz ▸ hP)))
    let D : ℤ[X] := IsLocalization.integerNormalization S d
    obtain ⟨c, hc, hN⟩ := IsLocalization.integerNormalization_spec S d
    have hD : D.map φ ∣ d := by
      change (IsLocalization.integerNormalization S d).map φ ∣ d
      rw [hN, Algebra.smul_def, Polynomial.algebraMap_apply]
      exact (isUnit_C.mpr (IsUnit.mk0 _ ((map_ne_zero_iff φ (FaithfulSMul.algebraMap_injective ℤ ℚ)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hc)))).mul_left_dvd.mpr dvd_rfl
    have hPr : D.primPart.map φ ∣ d := (map_dvd (mapRingHom φ) D.primPart_dvd).trans hD
    have dvd_int {r : ℤ[X]} (hr : d ∣ r.map φ) : D.primPart ∣ r :=
      (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast D.primPart r D.isPrimitive_primPart).mpr (hPr.trans hr)
    exact isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart hd (h (dvd_int hP) (dvd_int hQ))
  obtain ⟨a, b, hab⟩ := hcop
  let A : ℤ[X] := IsLocalization.integerNormalization S a
  let B : ℤ[X] := IsLocalization.integerNormalization S b
  obtain ⟨ca, hca, ha⟩ := IsLocalization.integerNormalization_spec S a
  obtain ⟨cb, hcb, hb⟩ := IsLocalization.integerNormalization_spec S b
  have he : (cb : ℤ) • A * p + (ca : ℤ) • B * q = C ((ca : ℤ) * cb) := hinj <| by
    have ha' : A.map φ = C (φ ca) * a := by change (IsLocalization.integerNormalization S a).map φ = _; rw [ha, Algebra.smul_def, Polynomial.algebraMap_apply]
    have hb' : B.map φ = C (φ cb) * b := by change (IsLocalization.integerNormalization S b).map φ = _; rw [hb, Algebra.smul_def, Polynomial.algebraMap_apply]
    simp only [Polynomial.map_add, Polynomial.map_mul, Algebra.smul_def,
      Polynomial.algebraMap_apply, Polynomial.map_C, map_mul, ha', hb']
    linear_combination C (φ ca) * C (φ cb) * hab
  have hc0 : (ca : ℤ) * cb ≠ 0 := mul_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp hca) (mem_nonZeroDivisors_iff_ne_zero.mp hcb)
  refine ⟨((ca : ℤ) * cb).natAbs, fun n => Nat.le_of_dvd (Int.natAbs_pos.mpr hc0) ?_⟩
  have hev := congrArg (eval n) he
  simp only [eval_add, eval_mul, eval_smul, smul_eq_mul, eval_C] at hev
  exact Int.natAbs_dvd_natAbs.mpr (hev ▸ dvd_add
    (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _) (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _))
