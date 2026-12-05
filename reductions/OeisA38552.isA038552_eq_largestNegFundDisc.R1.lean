import FormalConjectures.OEIS.«38552»

/-!
# Radicand and discriminant maxima for OEIS A038552

Rescaling an adjoined root preserves the isomorphism class of the field.
Consequently the open comparison can be written entirely with the
class number attached to a squarefree radicand and the factor of four
in the even-discriminant case.
-/

/-
Class-number-one existence for the listed radicands is taken from the checked
Stark–Heegner file on upstream main, Git blob 75423f5f44609ee6638c03417e26e1405ffc9f14.
Credit to the tenth-discriminant authors, Steven Enamakel, PanPapag and ppleskov.
We use only the algebraic foundations and the elementary Minkowski calculation.
The remaining ramification argument is excerpted from the checked A038552
modulo-24 reduction by @desenyon, Git blob 67f64df2c5e567f2861a8d24bfefaa2028d4c7c1.
-/
/- Adapted from github.com/DrMurphyIsIn/tenth-discriminant (commit 9078b2bbf205e494b659035465b73e3451738463), determinant/formalization (modules ELEM.* and the vendored CN1.*), (c) the tenth-discriminant authors (DrMurphyIsIn and contributors), Apache-2.0. Proof route: Green and van Dijk derivative determinant, elementary companion of twinheterodox/tenth-discriminant. Ported from Lean v4.34.1 to v4.33.1 (comments stripped, simp lemma tags inlined, bridge to the site statement added). -/


namespace OMA.A038552Support

open NumberField Polynomial OeisA38552
open scoped nonZeroDivisors

noncomputable section

section
namespace CN1.Foundations
open NumberField Module Polynomial
private def disc (m : ℕ) : ℕ := if m % 4 = 3 then m else 4 * m

variable {K : Type*} [Field K] [NumberField K]
private noncomputable def omega (m : ℕ) (α : K) : K := if m % 4 = 3 then (1 + α) / 2 else α
lemma squarefree_not_four_dvd {m : ℕ} (hm : Squarefree m) : ¬ 4 ∣ m := fun h ↦ by
  have := Nat.isUnit_iff.mp (hm 2 (by simpa using h))
  omega
lemma squarefree_mod_four_ne_zero {m : ℕ} (hm : Squarefree m) : m % 4 ≠ 0 :=
  fun h ↦ squarefree_not_four_dvd hm (Nat.dvd_of_mod_eq_zero h)
section FieldModel
variable {m : ℕ} {α : K} (hα : α ^ 2 = -(m : K))
include hα in
lemma alpha_ne_zero (hm : m ≠ 0) : α ≠ 0 := by
  rintro rfl
  have h : (m : K) = 0 := by rw [← neg_eq_zero, ← hα]; simp
  exact hm (by exact_mod_cast h)
include hα in
lemma linearIndependent_one_alpha (hm : m ≠ 0) : LinearIndependent ℚ ![(1 : K), α] := by
  rw [linearIndependent_fin2]
  refine ⟨by simpa using alpha_ne_zero hα hm, fun a ha ↦ ?_⟩
  change a • α = 1 at ha
  have h2 : ((a : K)) ^ 2 * α ^ 2 = 1 := by rw [← mul_pow, ← Rat.smul_def, ha, one_pow]
  rw [hα] at h2
  have h3 : ((a ^ 2 * (-(m : ℚ)) : ℚ) : K) = ((1 : ℚ) : K) := by push_cast; exact h2
  have h4 : a ^ 2 * (-(m : ℚ)) = 1 := Rat.cast_injective h3
  have h5 : (0 : ℚ) ≤ a ^ 2 := sq_nonneg a
  have h6 : (0 : ℚ) ≤ m := Nat.cast_nonneg m
  nlinarith
variable (hK : finrank ℚ K = 2) (hm : m ≠ 0)
include hα hK hm
private noncomputable def qBasis : Basis (Fin 2) ℚ K :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_one_alpha hα hm) (by simp [hK])
lemma qBasis_zero : qBasis hα hK hm 0 = 1 := by simp [qBasis]
lemma qBasis_one : qBasis hα hK hm 1 = α := by simp [qBasis]
lemma qBasis_repr (x : K) (c : Fin 2 → ℚ) (h : x = (c 0 : K) + (c 1 : K) * α) :
    (qBasis hα hK hm).repr x = c := by
  conv_rhs => rw [← (qBasis hα hK hm).repr_sum_self c]
  congr 1
  rw [h, Fin.sum_univ_two, qBasis_zero, qBasis_one, Rat.smul_def, Rat.smul_def, mul_one]
theorem exists_rat_add_rat_mul_alpha (x : K) : ∃ a b : ℚ, x = (a : K) + (b : K) * α := by
  refine ⟨(qBasis hα hK hm).repr x 0, (qBasis hα hK hm).repr x 1, ?_⟩
  conv_lhs => rw [← (qBasis hα hK hm).sum_repr x]
  rw [Fin.sum_univ_two, qBasis_zero, qBasis_one, Rat.smul_def, Rat.smul_def, mul_one]
theorem rat_add_rat_mul_alpha_inj {a b a' b' : ℚ}
    (h : (a : K) + (b : K) * α = (a' : K) + (b' : K) * α) : a = a' ∧ b = b' := by
  have h1 := qBasis_repr hα hK hm ((a : K) + (b : K) * α) ![a, b] (by simp)
  have h2 := qBasis_repr hα hK hm ((a' : K) + (b' : K) * α) ![a', b'] (by simp)
  rw [h, h2] at h1
  exact ⟨by simpa using (congrFun h1 0).symm, by simpa using (congrFun h1 1).symm⟩
lemma leftMulMatrix_rat_add_rat_mul_alpha (a b : ℚ) :
    Algebra.leftMulMatrix (qBasis hα hK hm) ((a : K) + (b : K) * α) =
      !![a, -(m : ℚ) * b; b, a] := by
  set B := qBasis hα hK hm with hB
  have h0 : B.repr (((a : K) + (b : K) * α) * B 0) = ![a, b] := by
    rw [hB, qBasis_zero, mul_one]
    exact qBasis_repr hα hK hm _ _ (by simp)
  have h1 : B.repr (((a : K) + (b : K) * α) * B 1) = ![-(m : ℚ) * b, a] := by
    rw [hB, qBasis_one]
    refine qBasis_repr hα hK hm _ _ ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    push_cast
    linear_combination (b : K) * hα
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Algebra.leftMulMatrix_eq_repr_mul, h0, h1]
theorem trace_rat_add_rat_mul_alpha (a b : ℚ) :
    Algebra.trace ℚ K ((a : K) + (b : K) * α) = 2 * a := by
  rw [Algebra.trace_eq_matrix_trace (qBasis hα hK hm),
    leftMulMatrix_rat_add_rat_mul_alpha hα hK hm, Matrix.trace_fin_two_of]
  ring
theorem norm_rat_add_rat_mul_alpha (a b : ℚ) :
    Algebra.norm ℚ ((a : K) + (b : K) * α) = a ^ 2 + m * b ^ 2 := by
  rw [Algebra.norm_eq_matrix_det (qBasis hα hK hm),
    leftMulMatrix_rat_add_rat_mul_alpha hα hK hm, Matrix.det_fin_two_of]
  ring
end FieldModel
section RingOfIntegers
variable {m : ℕ} {α : K} (hα : α ^ 2 = -(m : K))
include hα in
theorem omega_isIntegral : IsIntegral ℤ (omega m α) := by
  unfold omega
  split_ifs with h3
  · obtain ⟨c, hc⟩ : (4 : ℤ) ∣ (m : ℤ) + 1 := by omega
    refine ⟨X ^ 2 - X + C c, by monicity!, ?_⟩
    have hcK : (c : K) * 4 = (m : K) + 1 := by exact_mod_cast (by linarith : (c : ℤ) * 4 = m + 1)
    simp only [eval₂_add, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, algebraMap_int_eq,
      Int.coe_castRingHom]
    linear_combination (1 / 4 : K) * hα + (1 / 4 : K) * hcK
  · exact IsIntegral.of_pow two_pos (hα ▸ (isIntegral_natCast m).neg)
lemma exists_int_eq_two_mul_of_sq {m : ℕ} (hm : Squarefree m) {b : ℚ} {k : ℤ}
    (h : (m : ℚ) * (2 * b) ^ 2 = k) : ∃ v : ℤ, (v : ℚ) = 2 * b := by
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne_zero
  have hint : IsIntegral ℤ ((m : ℚ) * (2 * b)) := by
    refine IsIntegral.of_pow two_pos ?_
    have : ((m : ℚ) * (2 * b)) ^ 2 = ((m * k : ℤ) : ℚ) := by
      push_cast; rw [← h]; ring
    rw [this]; exact isIntegral_intCast _
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  simp only [algebraMap_int_eq, Int.coe_castRingHom] at hw
  have hw2 : w ^ 2 = m * k := by
    have : ((w ^ 2 : ℤ) : ℚ) = ((m * k : ℤ) : ℚ) := by
      push_cast; rw [hw]; linear_combination (m : ℚ) * h
    exact_mod_cast this
  have hdvd : (m : ℤ) ∣ w :=
    ((Int.squarefree_natCast.mpr hm).dvd_pow_iff_dvd two_ne_zero).mp ⟨k, hw2⟩
  obtain ⟨v, hv⟩ := hdvd
  refine ⟨v, mul_left_cancel₀ hm0 ?_⟩
  rw [← hw, hv]; push_cast; ring
lemma zmod_four_three (t v : ZMod 4) (h : t ^ 2 + 3 * v ^ 2 = 0) : 2 * (t - v) = 0 := by
  revert t v; decide
lemma zmod_four_one (t v : ZMod 4) (h : t ^ 2 + v ^ 2 = 0) : 2 * t = 0 ∧ 2 * v = 0 := by
  revert t v; decide
lemma zmod_four_two (t v : ZMod 4) (h : t ^ 2 + 2 * v ^ 2 = 0) : 2 * t = 0 ∧ 2 * v = 0 := by
  revert t v; decide
variable (hK : finrank ℚ K = 2) (hm : Squarefree m)
include hα hK hm in
theorem exists_int_add_int_mul_omega_of_isIntegral {x : K} (hx : IsIntegral ℤ x) :
    ∃ u v : ℤ, x = (u : K) + (v : K) * omega m α := by
  have hm0 := hm.ne_zero
  obtain ⟨a, b, rfl⟩ := exists_rat_add_rat_mul_alpha hα hK hm0 x
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace (L := ℚ) hx)
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm (K := ℚ) hx)
  rw [trace_rat_add_rat_mul_alpha hα hK hm0] at ht
  rw [norm_rat_add_rat_mul_alpha hα hK hm0] at hn
  simp only [algebraMap_int_eq, Int.coe_castRingHom] at ht hn
  obtain ⟨v, hv⟩ := exists_int_eq_two_mul_of_sq hm (b := b) (k := 4 * n - t ^ 2)
    (by push_cast; rw [hn, ht]; ring)
  have h4 : (4 : ℤ) ∣ t ^ 2 + m * v ^ 2 := by
    refine ⟨n, ?_⟩
    have : ((t ^ 2 + m * v ^ 2 : ℤ) : ℚ) = ((4 * n : ℤ) : ℚ) := by
      push_cast; rw [hv, ht, hn]; ring
    exact_mod_cast this
  have h4' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr h4
  push_cast at h4'
  have ht' : (t : K) = 2 * (a : K) := by exact_mod_cast congrArg (Rat.cast (K := K)) ht
  have hv' : (v : K) = 2 * (b : K) := by exact_mod_cast congrArg (Rat.cast (K := K)) hv
  unfold omega
  split_ifs with h3
  · have hm4 : ((m : ℕ) : ZMod 4) = 3 := by
      rw [← ZMod.natCast_mod, h3]; rfl
    rw [hm4] at h4'
    have key := zmod_four_three _ _ h4'
    have h2 : (2 : ℤ) ∣ t - v := by
      have : ((2 * (t - v) : ℤ) : ZMod 4) = 0 := by push_cast; exact key
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp this
      omega
    obtain ⟨u, hu⟩ := h2
    refine ⟨u, v, ?_⟩
    have hu' : (t : K) - (v : K) = 2 * (u : K) := by exact_mod_cast hu
    linear_combination (-1 / 2 : K) * ht' + (-α / 2) * hv' + (1 / 2 : K) * hu'
  · have h12 : m % 4 = 1 ∨ m % 4 = 2 := by have := squarefree_mod_four_ne_zero hm; omega
    have h2 : (2 : ℤ) ∣ t ∧ (2 : ℤ) ∣ v := by
      have key : 2 * (t : ZMod 4) = 0 ∧ 2 * (v : ZMod 4) = 0 := by
        rcases h12 with h1 | h1
        · have hm4 : ((m : ℕ) : ZMod 4) = 1 := by rw [← ZMod.natCast_mod, h1]; rfl
          rw [hm4, one_mul] at h4'
          exact zmod_four_one _ _ h4'
        · have hm4 : ((m : ℕ) : ZMod 4) = 2 := by rw [← ZMod.natCast_mod, h1]; rfl
          rw [hm4] at h4'
          exact zmod_four_two _ _ h4'
      constructor
      · have : ((2 * t : ℤ) : ZMod 4) = 0 := by push_cast; exact key.1
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp this
        omega
      · have : ((2 * v : ℤ) : ZMod 4) = 0 := by push_cast; exact key.2
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp this
        omega
    obtain ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ := h2
    refine ⟨u, w, ?_⟩
    have hu' : (t : K) = 2 * (u : K) := by exact_mod_cast hu
    have hw' : (v : K) = 2 * (w : K) := by exact_mod_cast hw
    linear_combination (-1 / 2 : K) * ht' + (-α / 2) * hv' + (1 / 2 : K) * hu' + (α / 2) * hw'
include hα hK in
theorem int_add_int_mul_omega_inj (hm0 : m ≠ 0) {u v u' v' : ℤ}
    (h : (u : K) + (v : K) * omega m α = (u' : K) + (v' : K) * omega m α) : u = u' ∧ v = v' := by
  unfold omega at h
  split_ifs at h with h3
  · have e : ∀ x y : ℤ, (x : K) + (y : K) * ((1 + α) / 2) =
        (((x : ℚ) + (y : ℚ) / 2 : ℚ) : K) + (((y : ℚ) / 2 : ℚ) : K) * α := by
      intro x y; push_cast; ring
    rw [e, e] at h
    obtain ⟨h1, h2⟩ := rat_add_rat_mul_alpha_inj hα hK hm0 h
    have hv : v = v' := by
      have : (v : ℚ) = v' := by linarith
      exact_mod_cast this
    refine ⟨?_, hv⟩
    have : (u : ℚ) = u' := by rw [hv] at h1; linarith
    exact_mod_cast this
  · have e : ∀ x y : ℤ, (x : K) + (y : K) * α = ((x : ℚ) : K) + ((y : ℚ) : K) * α := by
      intro x y; push_cast; ring
    rw [e, e] at h
    obtain ⟨h1, h2⟩ := rat_add_rat_mul_alpha_inj hα hK hm0 h
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
private noncomputable def omegaInt : 𝓞 K := ⟨omega m α, omega_isIntegral hα⟩
lemma coe_omegaInt : (omegaInt hα : K) = omega m α := rfl
lemma coe_int_add_int_mul_omegaInt (u v : ℤ) :
    (((u : 𝓞 K) + (v : 𝓞 K) * omegaInt hα : 𝓞 K) : K) = (u : K) + (v : K) * omega m α := by
  rw [RingOfIntegers.coe_eq_algebraMap]; simp [coe_omegaInt]
include hα hK hm in
theorem exists_int_add_int_mul_omegaInt (z : 𝓞 K) :
    ∃ u v : ℤ, z = (u : 𝓞 K) + (v : 𝓞 K) * omegaInt hα := by
  obtain ⟨u, v, h⟩ := exists_int_add_int_mul_omega_of_isIntegral hα hK hm z.isIntegral_coe
  exact ⟨u, v, RingOfIntegers.ext (by rw [coe_int_add_int_mul_omegaInt]; exact h)⟩
include hα hK in
theorem int_add_int_mul_omegaInt_inj (hm0 : m ≠ 0) {u v u' v' : ℤ}
    (h : (u : 𝓞 K) + (v : 𝓞 K) * omegaInt hα = (u' : 𝓞 K) + (v' : 𝓞 K) * omegaInt hα) :
    u = u' ∧ v = v' := by
  apply int_add_int_mul_omega_inj hα hK hm0
  rw [← coe_int_add_int_mul_omegaInt hα, ← coe_int_add_int_mul_omegaInt hα, h]
private noncomputable def intBasis : Basis (Fin 2) ℤ (𝓞 K) :=
  Basis.mk (v := ![1, omegaInt hα])
    (by
      rw [LinearIndependent.pair_iff]
      intro s t hst
      have h : (s : 𝓞 K) + (t : 𝓞 K) * omegaInt hα =
          ((0 : ℤ) : 𝓞 K) + ((0 : ℤ) : 𝓞 K) * omegaInt hα := by
        simpa [zsmul_eq_mul] using hst
      exact int_add_int_mul_omegaInt_inj hα hK hm.ne_zero h)
    (by
      rintro z -
      rw [Submodule.mem_span_range_iff_exists_fun]
      obtain ⟨u, v, huv⟩ := exists_int_add_int_mul_omegaInt hα hK hm z
      refine ⟨![u, v], ?_⟩
      rw [huv, Fin.sum_univ_two]
      simp [zsmul_eq_mul])
lemma intBasis_zero : intBasis hα hK hm 0 = 1 := by simp [intBasis]
lemma intBasis_one : intBasis hα hK hm 1 = omegaInt hα := by simp [intBasis]
end RingOfIntegers
section NormForm
variable {m : ℕ} {α : K} (hα : α ^ 2 = -(m : K)) (hK : finrank ℚ K = 2) (hm0 : m ≠ 0)
include hα hK hm0 in

theorem trace_int_add_int_mul_omega (x y : ℤ) :
    Algebra.trace ℚ K ((x : K) + (y : K) * omega m α) =
      if m % 4 = 3 then (2 * x + y : ℚ) else (2 * x : ℚ) := by
  unfold omega
  split_ifs with h3
  · have e : (x : K) + (y : K) * ((1 + α) / 2) =
        (((x : ℚ) + (y : ℚ) / 2 : ℚ) : K) + (((y : ℚ) / 2 : ℚ) : K) * α := by push_cast; ring
    rw [e, trace_rat_add_rat_mul_alpha hα hK hm0]; ring
  · have e : (x : K) + (y : K) * α = ((x : ℚ) : K) + ((y : ℚ) : K) * α := by push_cast; ring
    rw [e, trace_rat_add_rat_mul_alpha hα hK hm0]

end NormForm

end CN1.Foundations
end

section
namespace CN1.Foundations
open NumberField Module
variable {K : Type*} [Field K] [NumberField K] {m : ℕ} {α : K} (hα : α ^ 2 = -(m : K))
  (hK : finrank ℚ K = 2)
include hα hK in
theorem trace_int_eq (hm0 : m ≠ 0) {z : 𝓞 K} {x y : ℤ}
    (h : z = (x : 𝓞 K) + (y : 𝓞 K) * omegaInt hα) :
    Algebra.trace ℤ (𝓞 K) z = if m % 4 = 3 then 2 * x + y else 2 * x := by
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_trace_int, h, coe_int_add_int_mul_omegaInt, trace_int_add_int_mul_omega hα hK hm0]
  split_ifs <;> push_cast <;> ring
include hα in
theorem omegaInt_sq :
    omegaInt hα ^ 2 = ((if m % 4 = 3 then -(((m + 1) / 4 : ℕ) : ℤ) else -(m : ℤ) : ℤ) : 𝓞 K) +
      ((if m % 4 = 3 then 1 else 0 : ℤ) : 𝓞 K) * omegaInt hα := by
  apply RingOfIntegers.ext
  rw [coe_int_add_int_mul_omegaInt, RingOfIntegers.coe_eq_algebraMap, map_pow,
    ← RingOfIntegers.coe_eq_algebraMap, coe_omegaInt]
  unfold omega
  split_ifs with h3
  · obtain ⟨c, hc⟩ : (4 : ℕ) ∣ m + 1 := by omega
    have hc' : ((m + 1) / 4 : ℕ) = c := by omega
    rw [hc']
    push_cast
    have hcK : (m : K) + 1 = 4 * c := by exact_mod_cast hc
    linear_combination (1 / 4 : K) * hα + (-1 / 4 : K) * hcK
  · push_cast
    linear_combination hα
include hα hK in
theorem discr_eq (hm : Squarefree m) : NumberField.discr K = -(disc m : ℤ) := by
  have hm0 := hm.ne_zero
  rw [← NumberField.discr_eq_discr K (intBasis hα hK hm), Algebra.discr_def, Matrix.det_fin_two]
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, intBasis_zero, intBasis_one,
    one_mul, mul_one]
  have h1 : Algebra.trace ℤ (𝓞 K) (1 : 𝓞 K) = if m % 4 = 3 then 2 * 1 + 0 else 2 * 1 :=
    trace_int_eq hα hK hm0 (x := 1) (y := 0) (by simp)
  have h2 : Algebra.trace ℤ (𝓞 K) (omegaInt hα) = if m % 4 = 3 then 2 * 0 + 1 else 2 * 0 :=
    trace_int_eq hα hK hm0 (x := 0) (y := 1) (by simp)
  have h3 : Algebra.trace ℤ (𝓞 K) (omegaInt hα * omegaInt hα) =
      if m % 4 = 3 then 2 * (if m % 4 = 3 then -(((m + 1) / 4 : ℕ) : ℤ) else -(m : ℤ)) +
        (if m % 4 = 3 then 1 else 0) else
        2 * (if m % 4 = 3 then -(((m + 1) / 4 : ℕ) : ℤ) else -(m : ℤ)) :=
    trace_int_eq hα hK hm0 (by rw [← sq, omegaInt_sq hα])
  rw [h1, h2, h3]
  unfold disc
  split_ifs with h3
  · obtain ⟨c, hc⟩ : (4 : ℕ) ∣ m + 1 := by omega
    have hc' : ((m + 1) / 4 : ℕ) = c := by omega
    rw [hc']
    have : (m : ℤ) + 1 = 4 * c := by exact_mod_cast hc
    linear_combination this
  · push_cast; ring
end CN1.Foundations
end

section
namespace CN1.Finite
private def tOf (m : ℕ) : ℕ := if m % 4 = 3 then 1 else 0
private def cOf (m : ℕ) : ℕ := if m % 4 = 3 then (m + 1) / 4 else m
private def dOf (m : ℕ) : ℕ := if m % 4 = 3 then m else 4 * m
theorem tOf_eq_zero_or_one (m : ℕ) : tOf m = 0 ∨ tOf m = 1 := by
  unfold tOf; split_ifs <;> simp
theorem four_mul_cOf (m : ℕ) : 4 * cOf m = dOf m + tOf m ^ 2 := by
  unfold cOf dOf tOf; split_ifs with h <;> norm_num <;> omega
theorem tOf_of_mod (m : ℕ) (h : m % 4 = 3) : tOf m = 1 := by simp [tOf, h]
theorem four_mul_cOf_of_mod (m : ℕ) (h : m % 4 = 3) : 4 * cOf m = m + 1 := by
  simp only [cOf, h, if_true]; omega
theorem dOf_of_mod (m : ℕ) (h : m % 4 = 3) : dOf m = m := by simp [dOf, h]
end CN1.Finite
end

section
open NumberField NumberField.InfinitePlace Ideal Module Real Nat
namespace CN1.Finite
variable {K : Type*} [Field K] [NumberField K]
theorem le_two_thirds_sqrt_of_le_minkowski (hK : finrank ℚ K = 2) {d : ℕ}
    (hdisc : |discr K| ≤ (d : ℤ)) {N : ℕ}
    (hle : (N : ℝ) ≤ (4 / π) ^ nrComplexPlaces K *
      ((finrank ℚ K)! / (finrank ℚ K) ^ (finrank ℚ K) * √|(discr K : ℝ)|)) :
    (N : ℝ) ≤ 2 / 3 * √(d : ℝ) := by
  have hr2 : nrComplexPlaces K ≤ 1 := by
    have := card_add_two_mul_card_eq_rank K
    omega
  have h1 : (1 : ℝ) ≤ 4 / π := by
    rw [le_div_iff₀ pi_pos]; linarith [pi_le_four]
  have hpi : (4 / π : ℝ) ≤ 4 / 3 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) pi_gt_three.le
  have hpow : (4 / π : ℝ) ^ nrComplexPlaces K ≤ 4 / 3 :=
    (pow_le_pow_right₀ h1 hr2).trans (by rw [pow_one]; exact hpi)
  have hsqrt : √|(discr K : ℝ)| ≤ √(d : ℝ) := by
    apply Real.sqrt_le_sqrt
    rw [← Int.cast_abs]
    exact_mod_cast hdisc
  have hM : (4 / π : ℝ) ^ nrComplexPlaces K *
      ((finrank ℚ K)! / (finrank ℚ K) ^ (finrank ℚ K) * √|(discr K : ℝ)|) ≤ 2 / 3 * √(d : ℝ) := by
    rw [hK]
    have key := mul_le_mul hpow hsqrt (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 4 / 3)
    norm_num [Nat.factorial]
    nlinarith [key]
  exact hle.trans hM
theorem nat_lt_of_le_two_thirds_sqrt {N d B : ℕ} (hN : (N : ℝ) ≤ 2 / 3 * √(d : ℝ))
    (hB : 4 * d < 9 * B ^ 2) : N < B := by
  have hB0 : 0 < B := by
    rcases Nat.eq_zero_or_pos B with h | h
    · subst h; simp at hB
    · exact h
  have hB0' : (0 : ℝ) < 3 * B / 2 := by positivity
  have hs : √(d : ℝ) < 3 * B / 2 := by
    rw [Real.sqrt_lt' hB0']
    have : (4 * d : ℝ) < 9 * (B : ℝ) ^ 2 := by exact_mod_cast hB
    nlinarith
  have : (N : ℝ) < B := by nlinarith
  exact_mod_cast this
theorem absNorm_maximal_cases (hK : finrank ℚ K = 2) (P : Ideal (𝓞 K)) [hP : P.IsMaximal] :
    ∃ q : ℕ, q.Prime ∧ (q : 𝓞 K) ∈ P ∧
      (absNorm P = q ∨ (absNorm P = q ^ 2 ∧ P = span {(q : 𝓞 K)})) := by
  letI : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  letI : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _
  obtain ⟨q, hq⟩ := CharP.exists (𝓞 K ⧸ P)
  obtain ⟨n, hqprime, hcard⟩ := FiniteField.card (𝓞 K ⧸ P) q
  have hN : absNorm P = q ^ (n : ℕ) := by
    rw [absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card, hcard]
  have hqmem : (q : 𝓞 K) ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact CharP.cast_eq_zero _ q
  have hle : span {(q : 𝓞 K)} ≤ P := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hqmem)
  have hspan : absNorm (span {(q : 𝓞 K)}) = q ^ 2 := by
    rw [absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 K)), Algebra.norm_algebraMap,
      RingOfIntegers.rank, hK, Int.natAbs_pow, Int.natAbs_natCast]
  have hdvd := absNorm_dvd_absNorm_of_le hle
  rw [hN, hspan, Nat.pow_dvd_pow_iff_le_right hqprime.one_lt] at hdvd
  refine ⟨q, hqprime, hqmem, ?_⟩
  rcases (show (n : ℕ) = 1 ∨ (n : ℕ) = 2 by have := n.pos; omega) with h | h
  · left; rw [hN, h, pow_one]
  · right
    refine ⟨by rw [hN, h], ?_⟩
    obtain ⟨C, hC⟩ := Ideal.dvd_iff_le.mpr hle
    have hmul := congrArg absNorm hC
    rw [map_mul, hspan, hN, h] at hmul
    have hC1 : absNorm C = 1 := by
      have hq0 : 0 < q ^ 2 := pow_pos hqprime.pos 2
      have : q ^ 2 * absNorm C = q ^ 2 * 1 := by rw [mul_one]; exact hmul.symm
      exact Nat.eq_of_mul_eq_mul_left hq0 this
    rw [absNorm_eq_one_iff] at hC1
    rw [hC, hC1, mul_top]
theorem not_absNorm_eq_of_no_root (θ : 𝓞 K) (t c : ℤ)
    (hθ : θ ^ 2 = (t : 𝓞 K) * θ - (c : 𝓞 K))
    (P : Ideal (𝓞 K)) [hP : P.IsMaximal] (q : ℕ) (hq : q.Prime) (hN : absNorm P = q)
    (hroot : ∀ z : ZMod q, z ^ 2 - (t : ZMod q) * z + (c : ZMod q) ≠ 0) : False := by
  haveI := Fact.mk hq
  letI : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  letI : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _
  have hcard : Fintype.card (𝓞 K ⧸ P) = q := by
    rw [← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply, ← absNorm_apply, hN]
  haveI : CharP (𝓞 K ⧸ P) q := charP_of_card_eq_prime hcard
  let f : ZMod q →+* 𝓞 K ⧸ P := ZMod.castHom dvd_rfl _
  have hf : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by rw [ZMod.card, hcard]⟩
  obtain ⟨z, hz⟩ := hf.2 (Ideal.Quotient.mk P θ)
  apply hroot z
  apply f.injective
  have hθ' := congrArg (Ideal.Quotient.mk P) hθ
  simp only [map_pow, map_sub, map_mul, map_intCast] at hθ'
  rw [map_add, map_sub, map_mul, map_pow, map_zero, hz, map_intCast, map_intCast, hθ']
  ring
theorem exists_theta {m : ℕ} (hm3 : m % 4 = 3) (α : K) (hα : α ^ 2 = -(m : K)) :
    ∃ θ : 𝓞 K, θ ^ 2 = ((tOf m : ℤ) : 𝓞 K) * θ - ((cOf m : ℤ) : 𝓞 K) := by
  have ht : tOf m = 1 := tOf_of_mod m hm3
  have hc : 4 * cOf m = m + 1 := four_mul_cOf_of_mod m hm3
  have hcK : (4 : K) * (cOf m : K) = (m : K) + 1 := by exact_mod_cast hc
  set ω : K := (1 + α) / 2 with hω
  have hω2 : ω ^ 2 = ω - (cOf m : K) := by
    have key : (4 : K) * ω ^ 2 = 4 * (ω - (cOf m : K)) := by
      simp only [hω]
      linear_combination hα + hcK
    exact mul_left_cancel₀ (by norm_num : (4 : K) ≠ 0) key
  have hint : IsIntegral ℤ ω := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (cOf m : ℤ), by monicity!, ?_⟩
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C]
    simp only [algebraMap_int_eq, eq_intCast, Int.cast_natCast]
    rw [hω2]; ring
  refine ⟨IsIntegralClosure.mk' (𝓞 K) ω hint, ?_⟩
  apply IsIntegralClosure.algebraMap_injective (𝓞 K) ℤ K
  simp only [map_pow, map_sub, map_mul, map_intCast, IsIntegralClosure.algebraMap_mk']
  rw [ht]
  push_cast
  rw [hω2]; ring

/-- Minkowski's bound and reduction modulo two give the three small class-one cases. -/
theorem classNumber_eq_one_of_selected (hK : finrank ℚ K = 2) (m : ℕ)
    (hm : m = 1 ∨ m = 2 ∨ m = 11)
    (hsq : ∃ α : K, α ^ 2 = -(m : K)) (hdisc : |discr K| ≤ (dOf m : ℤ)) :
    classNumber K = 1 := by
  obtain ⟨α, hα⟩ := hsq
  rw [classNumber_eq_one_iff]
  refine RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
    fun I hI hle ↦ ?_
  have hI0 : (I : Ideal (𝓞 K)) ≠ ⊥ := nonZeroDivisors.coe_ne_zero I
  let _ : (I : Ideal (𝓞 K)).IsMaximal := hI.isMaximal hI0
  have hbound := le_two_thirds_sqrt_of_le_minkowski hK hdisc hle
  obtain ⟨q, hq, -, hcase⟩ := absNorm_maximal_cases hK (I : Ideal (𝓞 K))
  rcases hcase with hN | ⟨-, hspan⟩
  · exfalso
    rw [hN] at hbound
    have h2 := hq.two_le
    rcases hm with rfl | rfl | rfl
    · have := nat_lt_of_le_two_thirds_sqrt hbound (B := 2) (by norm_num [dOf])
      omega
    · have := nat_lt_of_le_two_thirds_sqrt hbound (B := 2) (by norm_num [dOf])
      omega
    · obtain ⟨θ, hθ⟩ := exists_theta (by norm_num) α hα
      have := nat_lt_of_le_two_thirds_sqrt hbound (B := 3) (by norm_num [dOf])
      interval_cases q
      exact not_absNorm_eq_of_no_root θ _ _ hθ _ _ hq hN (by decide)
  · rw [hspan]
    exact ⟨⟨_, rfl⟩⟩
end CN1.Finite
end

private theorem integral_coordinate {k : ℕ} (hk : Squarefree k) {u : ℚ} {z : ℤ}
    (h : k * (u * u) = (z : ℚ)) : ∃ t : ℤ, (t : ℚ) = u := by
  have hk0 : k ≠ 0 := hk.ne_zero
  have hdiv : Rat.divInt z (k : ℤ) = u * u := by
    rw [Rat.divInt_eq_div, Int.cast_natCast, div_eq_iff (by exact_mod_cast hk0)]
    linarith only [h]
  have hd := Rat.den_dvd z (k : ℤ)
  rw [hdiv, Rat.mul_self_den] at hd
  have hunit := hk u.den (Int.natCast_dvd_natCast.mp hd)
  exact ⟨u.num, (Rat.den_eq_one_iff _).mp (Nat.isUnit_iff.mp hunit)⟩


private theorem even_integral_coordinates {k : ℕ} (hs : Squarefree k) (hk : k % 4 ≠ 3)
    (liftSq : ∀ {u : ℚ} {w : ℤ}, k * (u * u) = (w : ℚ) → ∃ v : ℤ, (v : ℚ) = u)
    (z : QuadraticAlgebra ℚ (-(k : ℚ)) 0) (hz : IsIntegral ℤ z) :
    ∃ a b : ℤ, (a : ℚ) = z.re ∧ (b : ℚ) = z.im := by
  let B := QuadraticAlgebra ℚ (-(k : ℚ)) 0
  have hstar : IsIntegral ℤ (star z) := hz.map (starRingEnd B).toIntAlgHom
  have intVal {q : ℚ} (hq : IsIntegral ℤ (algebraMap ℚ B q)) : ∃ t : ℤ, (t : ℚ) = q :=
    IsIntegrallyClosed.isIntegral_iff.mp
      ((isIntegral_algebraMap_iff (FaithfulSMul.algebraMap_injective ℚ B)).mp hq)
  obtain ⟨t, ht⟩ := intVal (QuadraticAlgebra.algebraMap_trace_eq_add_star z ▸ hz.add hstar)
  obtain ⟨m, hm⟩ := intVal (QuadraticAlgebra.algebraMap_norm_eq_mul_star z ▸ hz.mul hstar)
  simp only [QuadraticAlgebra.trace_def, zero_mul, add_zero] at ht
  rw [QuadraticAlgebra.norm_def] at hm
  obtain ⟨v, hv⟩ := liftSq (u := 2 * z.im) (w := 4*m - t^2) (by
    push_cast
    rw [hm, ht]
    ring)
  have hd : t ^ 2 + (k : ℤ) * v ^ 2 = 4 * m := by
    have h : (t : ℚ)^2 + (k : ℚ)*(v : ℚ)^2 = 4*(m : ℚ) := by
      rw [ht, hm, hv]
      ring
    exact_mod_cast h
  have hnot4 : ¬4 ∣ k := by
    intro h
    have := hs 2 h
    norm_num at this
  have sqMod (v : ℤ) : v ^ 2 % 4 = v % 2 := by
    obtain ⟨j, hj⟩ | h := Int.even_or_odd v
    · subst v
      rw [show (j+j)^2 = 4*j^2 by ring, Int.mul_emod_right, show j+j=2*j by ring,
        Int.mul_emod_right]
    · rw [Int.sq_mod_four_eq_one_of_odd h, Int.odd_iff.mp h]
  have hres : ((t % 2) + ((k : ℤ) % 4) * (v % 2)) % 4 = 0 := by
    calc
      _ = (t ^ 2 + (k : ℤ)*v^2) % 4 := by
        rw [Int.add_emod (t^2), Int.mul_emod (k : ℤ), ← sqMod v, ← sqMod t]
        omega
      _ = 0 := by rw [hd, Int.mul_emod_right]
  have hv2 : v % 2 = 0 := by
    have hk0 : k % 4 ≠ 0 := fun h => hnot4 (Nat.dvd_of_mod_eq_zero h)
    have htCases := Int.emod_two_eq_zero_or_one t
    have hvCases := Int.emod_two_eq_zero_or_one v
    have hkCases : (k : ℤ) % 4 = 1 ∨ (k : ℤ) % 4 = 2 := by omega
    rcases hkCases with h | h <;> rw [h] at hres <;> omega
  have ht2 : t % 2 = 0 := by rw [hv2, mul_zero, add_zero] at hres; omega
  obtain ⟨a, ha⟩ := (Int.dvd_iff_emod_eq_zero.mpr ht2 : (2 : ℤ) ∣ t)
  obtain ⟨b, hb⟩ := (Int.dvd_iff_emod_eq_zero.mpr hv2 : (2 : ℤ) ∣ v)
  have haQ : (t : ℚ) = 2 * (a : ℚ) := by exact_mod_cast ha
  have hbQ : (v : ℚ) = 2 * (b : ℚ) := by exact_mod_cast hb
  exact ⟨a,b, by linarith, by linarith⟩

private theorem integral_order_model {k : ℕ} {a b : ℤ} {aq bq : ℚ}
    (ha : (a : ℚ) = aq) (hb : (b : ℚ) = bq)
    [Fact (Irreducible (X ^ 2 + C (k : ℚ)))]
    [Fact (∀ r : ℚ, r ^ 2 ≠ aq + bq * r)]
    (root : QuadraticAlgebra ℚ aq bq)
    (heval : (X ^ 2 + C (k : ℚ)).eval₂ (algebraMap ℚ _) root = 0)
    (coords : ∀ z : QuadraticAlgebra ℚ aq bq, IsIntegral ℤ z →
      ∃ x y : ℤ, (x : ℚ) = z.re ∧ (y : ℚ) = z.im) :
    Nonempty (𝓞 (AdjoinRoot (X ^ 2 + C (k : ℚ))) ≃ₐ[ℤ] QuadraticAlgebra ℤ a b) := by
  let A := QuadraticAlgebra ℤ a b
  let B := QuadraticAlgebra ℚ aq bq
  let F := AdjoinRoot (X ^ 2 + C (k : ℚ))
  let f : F →ₐ[ℚ] B := AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ B) root heval
  have dim : Module.finrank ℚ F = Module.finrank ℚ B := by
    have hf : X ^ 2 + C (k : ℚ) ≠ 0 := (Fact.out : Irreducible _).ne_zero
    exact ((AdjoinRoot.powerBasis hf).finrank.trans (AdjoinRoot.powerBasis_dim hf)).trans
      (natDegree_X_pow_add_C.trans (QuadraticAlgebra.finrank_eq_two _ _).symm)
  let e := AlgEquiv.ofBijective f ⟨f.injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap) dim).mp f.injective⟩
  let castCoeffs : A →+* B :=
    { toFun := fun w => ⟨(w.re : ℚ), (w.im : ℚ)⟩
      map_zero' := by apply QuadraticAlgebra.ext <;> exact Int.cast_zero
      map_one' := QuadraticAlgebra.ext Int.cast_one Int.cast_zero
      map_add' := by intro u v; apply QuadraticAlgebra.ext <;> simp [A, B]
      map_mul' := by intro u v; apply QuadraticAlgebra.ext <;> simp [A, B, ha, hb] }
  let inc := castCoeffs.toIntAlgHom
  have inc_re (w : A) : (inc w).re = (w.re : ℚ) := rfl
  have inc_im (w : A) : (inc w).im = (w.im : ℚ) := rfl
  let j : A →ₐ[ℤ] 𝓞 B := inc.codRestrict (integralClosure ℤ B)
    (fun a => (Algebra.IsIntegral.isIntegral (R := ℤ) a).map inc)
  have jbij : Function.Bijective j := by
    constructor
    · intro x y h
      have hh : inc x = inc y := congrArg Subtype.val h
      ext
      · exact_mod_cast (by simpa only [inc_re] using congrArg QuadraticAlgebra.re hh : (x.re : ℚ) = y.re)
      · exact_mod_cast (by simpa only [inc_im] using congrArg QuadraticAlgebra.im hh : (x.im : ℚ) = y.im)
    · intro z
      obtain ⟨a, b, ha, hb⟩ := coords z z.property
      refine ⟨⟨a,b⟩, Subtype.ext ?_⟩
      change inc ⟨a,b⟩ = z.val
      exact QuadraticAlgebra.ext (by simpa only [inc_re] using ha) (by simpa only [inc_im] using hb)
  exact ⟨(RingOfIntegers.mapRingEquiv e.toRingEquiv).toIntAlgEquiv.trans
    (AlgEquiv.ofBijective j jbij).symm⟩


private theorem even_order_model {k : ℕ} (hk : 0 < k)
    [Fact (Irreducible (X ^ 2 + C (k : ℚ)))]
    (coords : ∀ z : QuadraticAlgebra ℚ (-(k : ℚ)) 0, IsIntegral ℤ z →
      ∃ x y : ℤ, (x : ℚ) = z.re ∧ (y : ℚ) = z.im) :
    Nonempty (𝓞 (AdjoinRoot (X ^ 2 + C (k : ℚ))) ≃ₐ[ℤ] QuadraticAlgebra ℤ (-(k : ℤ)) 0) := by
  have hneg : ∀ r : ℚ, r^2 ≠ -(k : ℚ) + 0*r := by
    intro r hr
    simp only [zero_mul, add_zero] at hr
    have : (0 : ℚ) < k := by exact_mod_cast hk
    nlinarith [sq_nonneg r]
  let _ := Fact.mk hneg
  apply integral_order_model (k := k) (aq := -(k : ℚ)) (bq := 0) (by norm_cast) Int.cast_zero (root := ⟨0,1⟩)
  · rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_C, pow_two]
    apply QuadraticAlgebra.ext
    · change 0 * 0 + -(k : ℚ) * 1 * 1 + k = 0
      ring
    · change (0 : ℚ)*1 + 1*0 + ((0 : ℤ) : ℚ)*1*1 + 0 = 0
      norm_num
  · exact coords

private theorem ramified_bound {K : Type*} [Field K] [NumberField K]
    {d p n : ℕ} {a b : ℤ} (hp : p.Prime) (hd : (d : ℤ) = -(b^2 + 4*a))
    (r : ZMod p) (ha : (a : ZMod p) = -r^2) (hb : (b : ZMod p) = 2*r)
    (hn : classNumber K = n) (hodd : Odd n)
    (e : 𝓞 K ≃ₐ[ℤ] QuadraticAlgebra ℤ a b) : d ≤ 4*p := by
  classical
  let f : 𝓞 K →+* ZMod p := (QuadraticAlgebra.lift (a := a) (b := b)
    ⟨r, by simp only [zsmul_eq_mul, mul_one, ha, hb]; ring⟩).toRingHom.comp e.toRingEquiv.toRingHom
  have fv (z : 𝓞 K) : f z = ((e z).re : ZMod p) + ((e z).im : ZMod p) * r := by
    change (e z).re • (1 : ZMod p) + (e z).im • r = _
    simp [zsmul_eq_mul]
  let I := RingHom.ker f
  have surj : Function.Surjective f := by
    intro x
    obtain ⟨t, rfl⟩ := ZMod.intCast_surjective x
    exact ⟨(t : 𝓞 K), map_intCast f t⟩
  have normI : I.absNorm = p := (Nat.card_congr
    (RingHom.quotientKerEquivOfSurjective surj).toEquiv).trans (Nat.card_zmod p)
  let P := Ideal.span {(p : 𝓞 K)}
  have det (w : QuadraticAlgebra ℤ a b) : Algebra.norm ℤ w = w.norm :=
    QuadraticAlgebra.det_toLinearMap_eq_norm _
  have normP : P.absNorm = p^2 := by
    rw [Ideal.absNorm_span_singleton, ← Algebra.norm_eq_of_algEquiv e, map_natCast, det,
      QuadraticAlgebra.norm_natCast, Int.natAbs_pow, Int.natAbs_natCast]
  have sq_le : I ^ 2 ≤ P := by
    rw [pow_two]
    refine Ideal.mul_le.mpr fun z hz w hw => Ideal.mem_span_singleton.mpr ?_
    change f z = 0 at hz
    change f w = 0 at hw
    rw [fv, add_eq_zero_iff_eq_neg] at hz hw
    have hdiv : (algebraMap ℤ _ (p : ℤ)) ∣ (e (z * w)) := by
      rw [QuadraticAlgebra.algebraMap_dvd_iff, map_mul]
      constructor
      · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
        simp only [QuadraticAlgebra.re_mul, Int.cast_add, Int.cast_mul, hz, hw, ha]
        ring
      · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
        simp only [QuadraticAlgebra.im_mul, Int.cast_add, Int.cast_mul, hz, hw, hb]
        ring
    obtain ⟨v, hv⟩ := hdiv
    refine ⟨e.symm v, e.injective ?_⟩
    rw [map_mul e (p : 𝓞 K), map_natCast, e.apply_symm_apply]
    exact hv
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr sq_le
  have eqP : I ^ 2 = P := by
    have hj := congrArg Ideal.absNorm hJ
    rw [map_pow, normI, map_mul, normP] at hj
    have hj1 : J.absNorm = 1 := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
      (by simpa using hj.symm : p^2 * J.absNorm = p^2 * 1)
    simpa [Ideal.absNorm_eq_one_iff.mp hj1] using hJ
  have prin2 : (I ^ 2).IsPrincipal := eqP ▸ inferInstanceAs P.IsPrincipal
  have cp : Nat.Coprime 2 (Fintype.card (ClassGroup (𝓞 K))) := by
    change Nat.Coprime 2 (classNumber K)
    rw [hn, Nat.prime_two.coprime_iff_not_dvd]
    exact (Nat.not_even_iff_odd.mpr hodd) ∘ even_iff_two_dvd.mpr
  have prin := Ideal.IsPrincipal.of_isPrincipal_pow_of_coprime cp prin2
  obtain ⟨z, hz⟩ := prin.principal
  change I = Ideal.span {z} at hz
  have hN : (e z).norm.natAbs = p := by
    rw [← det, Algebra.norm_eq_of_algEquiv e, ← Ideal.absNorm_span_singleton, ← hz, normI]
  rw [QuadraticAlgebra.norm_def] at hN
  have hy : (e z).im ≠ 0 := by
    intro h
    apply (Nat.prime_iff.mp hp).not_isSquare
    exact ⟨(e z).re.natAbs, by simpa [h, Int.natAbs_mul] using hN.symm⟩
  have hsq : 1 ≤ (e z).im ^ 2 := by have := sq_pos_of_ne_zero hy; omega
  have hab := congrArg (fun j : ℕ => (j : ℤ)) hN
  rw [Int.natCast_natAbs] at hab
  have hle := le_abs_self ((e z).re * (e z).re + b * (e z).re * (e z).im -
      a * (e z).im * (e z).im)
  have hident : (2 * (e z).re + b * (e z).im)^2 + (d : ℤ)*(e z).im^2 =
      4 * ((e z).re * (e z).re + b * (e z).re * (e z).im - a * (e z).im * (e z).im) := by
    linear_combination (e z).im ^ 2 * hd
  have hbound : (d : ℤ) ≤ 4*(p : ℤ) := calc
    (d : ℤ) ≤ d*(e z).im^2 := le_mul_of_one_le_right (by positivity) hsq
    _ ≤ (2 * (e z).re + b*(e z).im)^2 + d*(e z).im^2 :=
      le_add_of_nonneg_left (sq_nonneg _)
    _ = _ := hident
    _ ≤ 4*(p : ℤ) := mul_le_mul_of_nonneg_left (hle.trans_eq hab) (by decide)
  exact_mod_cast hbound

/-- The three small witnesses needed in the odd-class-number comparison. -/
theorem class_number_one_of_selected {k : ℕ} (hs : Squarefree k)
    (hselected : k = 1 ∨ k = 2 ∨ k = 11) : HasClassNumber k 1 := by
  let p : ℚ[X] := X ^ 2 + C (k : ℚ)
  have hk : (0 : ℚ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs.ne_zero)
  have hi : Irreducible p := irreducible_X_sq_add_C_of_pos hk
  refine ⟨hi, ?_⟩
  let _ : Fact (Irreducible p) := ⟨hi⟩
  let K := AdjoinRoot p
  have hK : Module.finrank ℚ K = 2 := by
    rw [(AdjoinRoot.powerBasis' (Polynomial.monic_X_pow_add_C (k : ℚ)
      (by decide : 2 ≠ 0))).finrank]
    exact Polynomial.natDegree_X_pow_add_C
  have hα := AdjoinRoot.eval₂_root p
  change (X ^ 2 + C (k : ℚ)).eval₂ (AdjoinRoot.of p) (AdjoinRoot.root p) = 0 at hα
  rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_C, map_natCast] at hα
  have hroot : (AdjoinRoot.root p) ^ 2 = -(k : K) := eq_neg_of_add_eq_zero_left hα
  exact CN1.Finite.classNumber_eq_one_of_selected hK k hselected ⟨_, hroot⟩ (by
    rw [CN1.Foundations.discr_eq hroot hK hs, abs_neg, Nat.abs_cast]
    rfl)

/-- If a squarefree radicand gives an even fundamental discriminant and odd
class number, then it is at most two. Apply the dyadic ramification bound. -/
theorem radicand_le_two_of_odd_class {k n : ℕ} (hs : Squarefree k)
    (hc : HasClassNumber k n) (hn : Odd n) (hk : k % 4 ≠ 3) : k ≤ 2 := by
  obtain ⟨hi, hclass⟩ := hc
  let _ := Fact.mk hi
  obtain ⟨e⟩ := even_order_model (Nat.pos_of_ne_zero hs.ne_zero)
    (even_integral_coordinates hs hk (integral_coordinate hs))
  let r := (k : ZMod 2)
  have ha : ((-(k : ℤ) : ℤ) : ZMod 2) = -r ^ 2 := by
    push_cast
    have sq (u : ZMod 2) : u ^ 2 = u := by revert u; decide
    rw [sq]
  have hb : ((0 : ℤ) : ZMod 2) = 2 * r := by
    simp [show (2 : ZMod 2) = 0 by decide]
  have h := ramified_bound (a := -(k : ℤ)) (b := 0) (d := 4 * k) Nat.prime_two
    (by push_cast; ring) r ha hb hclass hn e
  omega

end

end OMA.A038552Support

namespace OMA.R_OeisA38552_isA038552_eq_largestNegFundDisc_R1

open OeisA38552 NumberField Polynomial

noncomputable section

private def quadratic (a : ℚ) : ℚ[X] := X ^ 2 + C a

private theorem quadratic_irred (a : ℚ) (ha : 0 < a) : Irreducible (quadratic a) :=
  irreducible_X_sq_add_C_of_pos ha

private theorem quadratic_degree (a : ℚ) : (quadratic a).natDegree = 2 := by
  simp [quadratic]

private def quadratic_equiv (a : ℚ) (ha : 0 < a) :
    AdjoinRoot (quadratic (4 * a)) ≃ₐ[ℚ] AdjoinRoot (quadratic a) := by
  letI : Fact (Irreducible (quadratic a)) := ⟨quadratic_irred a ha⟩
  letI : Fact (Irreducible (quadratic (4 * a))) := ⟨quadratic_irred _ (by positivity)⟩
  let old := AdjoinRoot.root (quadratic a)
  have hold := AdjoinRoot.eval₂_root (quadratic a)
  change (X ^ 2 + C a).eval₂ (AdjoinRoot.of (quadratic a)) old = 0 at hold
  rw [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C] at hold
  have hnew : (quadratic (4 * a)).eval₂ (Algebra.ofId ℚ (AdjoinRoot (quadratic a))) (2 * old) = 0 := by
    change (X ^ 2 + C (4 * a)).eval₂ (AdjoinRoot.of (quadratic a)) (2 * old) = 0
    rw [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
      map_mul]
    norm_num
    linear_combination 4 * hold
  let hom := AdjoinRoot.liftAlgHom (quadratic (4 * a)) (Algebra.ofId ℚ _) (2 * old) hnew
  refine AlgEquiv.ofBijective hom ⟨hom.injective, ?_⟩
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := hom.toLinearMap) ?_).mp hom.injective
  change Module.finrank ℚ (ℚ[X] ⧸ Ideal.span {quadratic (4 * a)}) =
    Module.finrank ℚ (ℚ[X] ⧸ Ideal.span {quadratic a})
  rw [finrank_quotient_span_eq_natDegree, finrank_quotient_span_eq_natDegree,
    quadratic_degree, quadratic_degree]

private theorem class_number_eq_of_iso {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] (e : K ≃+* L) :
    NumberField.classNumber K = NumberField.classNumber L := by
  exact Fintype.card_congr (ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv e)).toEquiv

private def classAt (p : ℚ[X]) : ℕ :=
  haveI := Classical.dec (Irreducible p)
  if h : Irreducible p then
    haveI := Fact.mk h
    NumberField.classNumber (AdjoinRoot p)
  else 0

private theorem classAt_quadratic (a : ℚ) (ha : 0 < a) :
    haveI : Fact (Irreducible (quadratic a)) := ⟨quadratic_irred a ha⟩
    classAt (quadratic a) = NumberField.classNumber (AdjoinRoot (quadratic a)) := by
  exact dif_pos (quadratic_irred a ha)

/-- Multiplying a negative radicand by four leaves the class number unchanged. -/
theorem class_number_four_mul (k : ℕ) (hk : k ≠ 0) :
    classNumberOfDiscriminant (4 * (-(k : ℤ))) = classNumberOfDiscriminant (-(k : ℤ)) := by
  have hkq : (0 : ℚ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  change classAt _ = classAt _
  have hsmall : (X ^ 2 - C (((-(k : ℤ)) : ℤ) : ℚ)) = quadratic (k : ℚ) := by
    simp [quadratic, sub_neg_eq_add]
  have hlarge : (X ^ 2 - C (((4 * (-(k : ℤ))) : ℤ) : ℚ)) = quadratic (4 * (k : ℚ)) := by
    simp [quadratic, sub_neg_eq_add]
  rw [hsmall, hlarge, classAt_quadratic _ (by positivity), classAt_quadratic _ hkq]
  let _ : Fact (Irreducible (quadratic (k : ℚ))) := ⟨quadratic_irred _ hkq⟩
  let _ : Fact (Irreducible (quadratic (4 * (k : ℚ)))) := ⟨quadratic_irred _ (by positivity)⟩
  exact class_number_eq_of_iso (quadratic_equiv (k : ℚ) hkq).toRingEquiv

private theorem class_rad_iff {k n : ℕ} (hk : k ≠ 0) :
    HasClassNumber k n ↔ classNumberOfDiscriminant (-(k : ℤ)) = n := by
  have hkq : (0 : ℚ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  let _ : Fact (Irreducible (quadratic (k : ℚ))) := ⟨quadratic_irred _ hkq⟩
  have hsmall : (X ^ 2 - C (((-(k : ℤ)) : ℤ) : ℚ)) = quadratic (k : ℚ) := by
    simp [quadratic, sub_neg_eq_add]
  change (∃ h : Irreducible (quadratic (k : ℚ)),
    letI := Fact.mk h; NumberField.classNumber (AdjoinRoot (quadratic (k : ℚ))) = n) ↔
      classAt _ = n
  rw [hsmall, classAt_quadratic _ hkq]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨quadratic_irred _ hkq, h⟩⟩

/-- Absolute fundamental discriminant of the imaginary field from the squarefree radicand k. -/
private def absDiscriminant (k : ℕ) : ℕ := if k % 4 = 3 then k else 4 * k

private theorem neg_absDiscriminant (k : ℕ) :
    -(absDiscriminant k : ℤ) = quadFundDisc (-(k : ℤ)) := by
  have hm : (-(k : ℤ)) % 4 = 1 ↔ k % 4 = 3 := by omega
  by_cases h : k % 4 = 3 <;> simp [absDiscriminant, quadFundDisc, hm, h]

/-- The class number of the radicand is the class number of its fundamental discriminant. -/
theorem class_number_iff_fundamental_discriminant {k n : ℕ} (hk : k ≠ 0) :
    HasClassNumber k n ↔ classNumberOfDiscriminant (-(absDiscriminant k : ℤ)) = n := by
  rw [class_rad_iff hk]
  by_cases h : k % 4 = 3
  · simp [absDiscriminant, h]
  · simp only [absDiscriminant, h, if_false, Nat.cast_mul, Nat.cast_ofNat]
    rw [show -(4 * (k : ℤ)) = 4 * (-(k : ℤ)) by ring, class_number_four_mul k hk]

private theorem absDiscriminant_is_fundamental {k : ℕ} (hk : Squarefree k) :
    IsFundamentalDiscr (-(absDiscriminant k : ℤ)) := by
  rw [neg_absDiscriminant]
  exact isFundamentalDiscr_quadFundDisc (Int.squarefree_natAbs.mp (by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hk)) (by omega)

private theorem all_negative_fundamental_discriminants {d : ℕ}
    (hd : IsFundamentalDiscr (-(d : ℤ))) :
    ∃ k : ℕ, Squarefree k ∧ absDiscriminant k = d := by
  rw [isFundamentalDiscr_iff] at hd
  rcases hd with ⟨m, he, hm, hs⟩ | ⟨_, hm, hs⟩
  · have hnonpos : m ≤ 0 := by omega
    have hcast : (m.natAbs : ℤ) = -m := Int.ofNat_natAbs_of_nonpos hnonpos
    refine ⟨m.natAbs, Int.squarefree_natAbs.mpr hs, ?_⟩
    have h4 : m.natAbs % 4 ≠ 3 := by omega
    simp only [absDiscriminant, h4, if_false]
    omega
  · have h4 : d % 4 = 3 := by omega
    exact ⟨d, by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using Int.squarefree_natAbs.mpr hs,
      by simp [absDiscriminant, h4]⟩

/-- The original maximum comparison is equivalent to proving that the record
radicand is 3 modulo 4 and dominates the quadrupled radicands in the other residue classes. -/
theorem largest_discriminant_iff {n k : ℕ} (hk : IsA038552 n k) :
    IsLargestNegFundDiscrForClassNumber (n := n) k ↔
      k % 4 = 3 ∧ ∀ m : ℕ, Squarefree m → HasClassNumber m n → m % 4 ≠ 3 → 4 * m ≤ k := by
  have hk0 := hk.1.1.ne_zero
  have mem {m : ℕ} (hs : Squarefree m) (hc : HasClassNumber m n) :
      absDiscriminant m ∈ {d : ℕ | IsFundamentalDiscr (-(d : ℤ)) ∧
        classNumberOfDiscriminant (-(d : ℤ)) = n} :=
    ⟨absDiscriminant_is_fundamental hs,
      (class_number_iff_fundamental_discriminant hs.ne_zero).mp hc⟩
  constructor
  · intro h
    have hbound := h.2 (mem hk.1.1 hk.1.2)
    have h3 : k % 4 = 3 := by
      by_contra hn
      have : 4 * k ≤ k := by simpa [absDiscriminant, hn] using hbound
      omega
    refine ⟨h3, fun m hs hc hm => ?_⟩
    simpa [absDiscriminant, hm] using (h.2 (mem hs hc))
  · rintro ⟨h3, hcompare⟩
    refine ⟨?_, ?_⟩
    · simpa [absDiscriminant, h3] using mem hk.1.1 hk.1.2
    · intro d hd
      obtain ⟨m, hs, rfl⟩ := all_negative_fundamental_discriminants hd.1
      have hc := (class_number_iff_fundamental_discriminant hs.ne_zero).mpr hd.2
      by_cases hm : m % 4 = 3
      · have hmax : m ≤ k := by
          by_cases hm' : k ≤ m
          · exact hk.2 ⟨hs, hc⟩ hm'
          · omega
        simpa [absDiscriminant, hm] using hmax
      · simpa [absDiscriminant, hm] using hcompare m hs hc hm

private theorem record_ge_eleven {k : ℕ} (hk : IsA038552 1 k) : 11 ≤ k := by
  by_contra h
  have h' : k < 11 := by omega
  have hsq : Squarefree (11 : ℕ) := (by decide : Nat.Prime 11).squarefree
  have hc := OMA.A038552Support.class_number_one_of_selected hsq (Or.inr (Or.inr rfl))
  exact h'.not_ge (hk.2 ⟨hsq, hc⟩ h'.le)

private theorem class_number_one_of_le_two {k n : ℕ} (hs : Squarefree k)
    (hc : HasClassNumber k n) (hk : k ≤ 2) : n = 1 := by
  have hk0 := hs.ne_zero
  have hselected : k = 1 ∨ k = 2 ∨ k = 11 := by omega
  obtain ⟨_, h⟩ := hc
  obtain ⟨_, h'⟩ := OMA.A038552Support.class_number_one_of_selected hs hselected
  exact h.symm.trans h'

/-- The original maximum comparison holds for every odd class number. -/
theorem largest_discriminant_of_odd {n k : ℕ} (hn : Odd n) (hk : IsA038552 n k) :
    IsLargestNegFundDiscrForClassNumber (n := n) k := by
  apply (largest_discriminant_iff hk).mpr
  constructor
  · by_contra h4
    have hsmall := OMA.A038552Support.radicand_le_two_of_odd_class hk.1.1 hk.1.2 hn h4
    have hclass := class_number_one_of_le_two hk.1.1 hk.1.2 hsmall
    have hlarge := record_ge_eleven (hclass ▸ hk)
    omega
  · intro m hs hc h4
    have hsmall := OMA.A038552Support.radicand_le_two_of_odd_class hs hc hn h4
    have hclass := class_number_one_of_le_two hs hc hsmall
    have hlarge := record_ge_eleven (hclass ▸ hk)
    omega

/-- At even class number, the maximal radicand gives an odd fundamental discriminant. -/
def H1 : Prop :=
  ∀ n k : ℕ, Even n → IsA038552 n k → k % 4 = 3

/-- At even class number, the record radicand dominates the discriminants obtained by quadrupling. -/
def H2 : Prop :=
  ∀ n k : ℕ, Even n → IsA038552 n k → ∀ m : ℕ, Squarefree m → HasClassNumber m n →
    m % 4 ≠ 3 → 4 * m ≤ k

theorem main : H1 → H2 → type_of% @OeisA38552.isA038552_eq_largestNegFundDisc := by
  intro h₁ h₂ n k hk
  rcases Nat.even_or_odd n with he | ho
  · exact (largest_discriminant_iff hk).mpr ⟨h₁ n k he hk, h₂ n k he hk⟩
  · exact largest_discriminant_of_odd ho hk

end

end OMA.R_OeisA38552_isA038552_eq_largestNegFundDisc_R1
