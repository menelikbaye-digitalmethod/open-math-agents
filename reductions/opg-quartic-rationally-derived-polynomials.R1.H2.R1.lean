import OMAReductions.R_opg_quartic_rationally_derived_polynomials_R1
import Mathlib

/-!
Buchholz–MacDougall quartic rationally derived polynomials (`OMA.R_opg_quartic_rationally_derived_polynomials_R1.H2`):
elimination of `0 ≤ coeff 2`, scaling normalization `coeff 2 = -6`, and constant-term sign split.

Proves unconditionally that no depressed monic quartic `p ∈ ℚ[X]` with `p.coeff 1 ≠ 0`, `p.coeff 0 ≠ 0`, and four
distinct rational roots can be rationally derived when `0 ≤ p.coeff 2`, establishes `p.coeff 2 = -6 * r ^ 2` for
some `r ≠ 0` from `p''`, normalizes `p.coeff 2 = -6` via `C (r⁻¹ ^ 4) * p.comp (C r * X)`, and splits the normalized
curve family `X ^ 4 - 6 * X ^ 2 + b * X + c` into `0 < p.coeff 0` (`H1`) and `p.coeff 0 < 0` (`H2`).
-/

namespace OMA.R_opg_quartic_rationally_derived_polynomials_R1_H2_R1

open OMA.S_opg_quartic_rationally_derived_polynomials Polynomial

private lemma splits_comp_C_mul_X_aux {r : ℚ} (hr : r ≠ 0) :
    ∀ (n : ℕ) (f : ℚ[X]), f.natDegree = n → f.Splits → (f.comp (C r * X)).Splits
  | 0, f, hn, _ => by
      rw [eq_C_of_natDegree_eq_zero hn, C_comp]
      exact Splits.C (f.coeff 0)
  | n + 1, f, hn, hf => by
      have hf0 : f ≠ 0 := by
        intro h0
        rw [h0, natDegree_zero] at hn
        omega
      have hdeg_ne : f.degree ≠ 0 := by
        rw [degree_eq_natDegree hf0, hn, ← Nat.cast_zero]
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      obtain ⟨α, hα⟩ := Splits.exists_eval_eq_zero hf hdeg_ne
      obtain ⟨g, hf_eq⟩ := dvd_iff_isRoot.mpr hα
      have hlin0 : (X - C α : ℚ[X]) ≠ 0 := X_sub_C_ne_zero α
      have hg0 : g ≠ 0 := by
        intro h0
        apply hf0
        rw [hf_eq, h0, mul_zero]
      have hgn : g.natDegree = n := by
        have hmul := natDegree_mul hlin0 hg0
        rw [← hf_eq, hn, natDegree_X_sub_C] at hmul
        omega
      have hg_sp : g.Splits :=
        Splits.of_dvd hf hf0 ⟨X - C α, by rw [hf_eq, mul_comm]⟩
      have hlin_comp : (X - C α).comp (C r * X) = C r * (X - C (r⁻¹ * α)) := by
        simp only [sub_comp, X_comp, C_comp]
        have hrα : r * (r⁻¹ * α) = α := by field_simp [hr]
        calc C r * X - C α = C r * X - C (r * (r⁻¹ * α)) := by rw [hrα]
          _ = C r * (X - C (r⁻¹ * α)) := by rw [C_mul]; ring
      rw [hf_eq, mul_comp, hlin_comp]
      exact Splits.mul
        (Splits.mul (Splits.C r) (Splits.X_sub_C (r⁻¹ * α)))
        (splits_comp_C_mul_X_aux hr n g hgn hg_sp)

private lemma iterate_derivative_scale (d r : ℚ) (p : ℚ[X]) :
    ∀ k : ℕ, (derivative^[k]) (C d * p.comp (C r * X)) =
      C (d * r ^ k) * ((derivative^[k]) p).comp (C r * X)
  | 0 => by simp
  | k + 1 => by
      rw [Function.iterate_succ_apply', iterate_derivative_scale d r p k,
        derivative_C_mul, derivative_comp]
      simp only [derivative_mul, derivative_C, zero_mul, derivative_X, mul_one, zero_add,
        Function.iterate_succ_apply', pow_succ, ← mul_assoc, C_mul]

private lemma rationallyDerived_scale {p : ℚ[X]} (hp : RationallyDerived p)
    {d r : ℚ} (hr : r ≠ 0) :
    RationallyDerived (C d * p.comp (C r * X)) := by
  intro k q hq
  dsimp only [q] at hq ⊢
  rw [iterate_derivative_scale] at hq ⊢
  have hpk : (derivative^[k]) p ≠ 0 := by
    intro h0
    apply hq
    simp [h0]
  exact Splits.mul (Splits.C (d * r ^ k))
    (splits_comp_C_mul_X_aux hr ((derivative^[k]) p).natDegree _ rfl (hp k hpk))

private lemma depressed_quartic_expand {p : ℚ[X]} (hm : p.Monic) (hdeg : p.natDegree = 4)
    (h3 : p.coeff 3 = 0) :
    p = X ^ 4 + C (p.coeff 2) * X ^ 2 + C (p.coeff 1) * X + C (p.coeff 0) := by
  ext n
  rcases n with _ | _ | _ | _ | _ | n
  · simp [coeff_X_pow]
  · simp [coeff_X_pow]
  · simp [coeff_X_pow]
  · simp [coeff_X_pow, h3]
  · simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    have h4 : p.coeff 4 = 1 := by rw [← hdeg, ← leadingCoeff, hm.leadingCoeff]
    norm_num [h4]
  · have hp0 : p.coeff (n + 5) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hp0]
    simp [coeff_X_pow]

private lemma exists_nonzero_scale_param {p : ℚ[X]} (hm : p.Monic) (hdeg : p.natDegree = 4)
    (h3 : p.coeff 3 = 0) (h1 : p.coeff 1 ≠ 0) (hrd : RationallyDerived p) :
    ∃ r : ℚ, r ≠ 0 ∧ p.coeff 2 = -6 * r ^ 2 := by
  let a : ℚ := p.coeff 2
  let b : ℚ := p.coeff 1
  let c : ℚ := p.coeff 0
  have hp_eq : p = X ^ 4 + C a * X ^ 2 + C b * X + C c :=
    depressed_quartic_expand hm hdeg h3
  have hder1 : derivative p = C 4 * X ^ 3 + C (2 * a) * X + C b := by
    rw [hp_eq]
    ext n
    simp only [derivative_add, derivative_X_pow, derivative_mul, derivative_C, derivative_X,
      zero_mul, zero_add, mul_one, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    rcases n with _ | _ | _ | _ | n <;> simp; ring
  have hder2 : (derivative^[2]) p = C 12 * X ^ 2 + C (2 * a) := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hder1]
    ext n
    simp only [derivative_add, derivative_X_pow, derivative_mul, derivative_C, derivative_X,
      zero_mul, zero_add, mul_one, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
    rcases n with _ | _ | _ | n <;> simp; ring
  have hdeg2 : (C 12 * X ^ 2 + C (2 * a) : ℚ[X]).natDegree = 2 := by
    compute_degree!
  have hder2_ne : (derivative^[2]) p ≠ 0 := by
    rw [hder2]
    intro h0
    rw [h0, natDegree_zero] at hdeg2
    omega
  have hsp2 : (C 12 * X ^ 2 + C (2 * a)).Splits := by
    simpa [hder2] using hrd 2 hder2_ne
  have hdeg2_ne : (C 12 * X ^ 2 + C (2 * a)).degree ≠ 0 := by
    rw [degree_eq_natDegree (by rw [← hder2]; exact hder2_ne), hdeg2]
    decide
  obtain ⟨r, hr_eval⟩ := Splits.exists_eval_eq_zero hsp2 hdeg2_ne
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at hr_eval
  have ha : a = -6 * r ^ 2 := by linarith
  refine ⟨r, ?_, ha⟩
  intro hr0
  have ha0 : a = 0 := by
    rw [hr0] at ha
    norm_num at ha
    exact ha
  have hder1' : derivative p = C 4 * X ^ 3 + C b := by
    rw [hder1, ha0]
    simp
  have hdeg1 : (C 4 * X ^ 3 + C b : ℚ[X]).natDegree = 3 := by
    compute_degree!
  have hder1_ne : derivative p ≠ 0 := by
    rw [hder1']
    intro h0
    rw [h0, natDegree_zero] at hdeg1
    omega
  have hsp1 : (C 4 * X ^ 3 + C b).Splits := by
    simpa [hder1'] using hrd 1 (by simpa using hder1_ne)
  have hdeg1_ne : (C 4 * X ^ 3 + C b).degree ≠ 0 := by
    rw [degree_eq_natDegree (by rw [← hder1']; exact hder1_ne), hdeg1]
    decide
  obtain ⟨u, hu_eval⟩ := Splits.exists_eval_eq_zero hsp1 hdeg1_ne
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at hu_eval
  have hu0 : u ≠ 0 := by
    intro hu_z
    rw [hu_z] at hu_eval
    norm_num at hu_eval
    exact h1 hu_eval
  have hb : b = -(4 * u ^ 3) := by linarith
  have hfac : C 4 * X ^ 3 + C b = (C 4 * (X - C u)) * (X ^ 2 + C u * X + C (u ^ 2)) := by
    rw [hb]
    simp only [map_neg, map_mul, map_ofNat, map_pow]
    ring
  have hspQ : (X ^ 2 + C u * X + C (u ^ 2)).Splits :=
    Splits.of_dvd hsp1 (by rw [← hder1']; exact hder1_ne) (by rw [hfac]; exact dvd_mul_left _ _)
  have hdegQ : (X ^ 2 + C u * X + C (u ^ 2)).natDegree = 2 := by
    compute_degree!
  have hdegQ_ne : (X ^ 2 + C u * X + C (u ^ 2)).degree ≠ 0 := by
    rw [degree_eq_natDegree (by intro h0; rw [h0, natDegree_zero] at hdegQ; omega), hdegQ]
    decide
  obtain ⟨w, hw_eval⟩ := Splits.exists_eval_eq_zero hspQ hdegQ_ne
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C] at hw_eval
  have hpos_id : (2 * w + u) ^ 2 + 3 * u ^ 2 = 0 := by
    linarith [show (2 * w + u) ^ 2 + 3 * u ^ 2 = 4 * (w ^ 2 + u * w + u ^ 2) by ring]
  have hu_sq : u ^ 2 ≤ 0 := by
    nlinarith [sq_nonneg (2 * w + u)]
  have hu_zero : u = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hu_sq (sq_nonneg u))
  exact hu0 hu_zero

/-- Normalized depressed quartic `X ^ 4 - 6 * X ^ 2 + b * X + c` (`b ≠ 0`) with positive constant term `0 < c`. -/
def H1 : Prop :=
  ¬ ∃ p : ℚ[X], p.Monic ∧ p.natDegree = 4 ∧ p.coeff 3 = 0 ∧ p.coeff 2 = -6 ∧
    p.coeff 1 ≠ 0 ∧ 0 < p.coeff 0 ∧ p.roots.toFinset.card = 4 ∧ RationallyDerived p

/-- Normalized depressed quartic `X ^ 4 - 6 * X ^ 2 + b * X + c` (`b ≠ 0`) with negative constant term `c < 0`. -/
def H2 : Prop :=
  ¬ ∃ p : ℚ[X], p.Monic ∧ p.natDegree = 4 ∧ p.coeff 3 = 0 ∧ p.coeff 2 = -6 ∧
    p.coeff 1 ≠ 0 ∧ p.coeff 0 < 0 ∧ p.roots.toFinset.card = 4 ∧ RationallyDerived p

theorem main : H1 → H2 → OMA.R_opg_quartic_rationally_derived_polynomials_R1.H2 := by
  intro h1 h2 ⟨p, hm, hdeg, h3, h1_ne, h0_ne, hcard, hrd⟩
  obtain ⟨r, hr0, ha⟩ := exists_nonzero_scale_param hm hdeg h3 h1_ne hrd
  have hp_eq : p = X ^ 4 + C (p.coeff 2) * X ^ 2 + C (p.coeff 1) * X + C (p.coeff 0) :=
    depressed_quartic_expand hm hdeg h3
  set q : ℚ[X] := C (r⁻¹ ^ 4) * p.comp (C r * X)
  have hr_inv4 : r⁻¹ ^ 4 ≠ 0 := pow_ne_zero 4 (inv_ne_zero hr0)
  have hq_exp :
      q = X ^ 4 + C (-6) * X ^ 2 + C (r⁻¹ ^ 3 * p.coeff 1) * X + C (r⁻¹ ^ 4 * p.coeff 0) := by
    dsimp only [q]
    conv_lhs => rw [hp_eq, ha]
    simp only [add_comp, mul_comp, pow_comp, C_comp, X_comp]
    have hr1 : r⁻¹ ^ 4 * r ^ 4 = 1 := by field_simp [hr0]
    have hr2 : r⁻¹ ^ 4 * (-6 * r ^ 2) * r ^ 2 = -6 := by field_simp [hr0]
    have hr3 : r⁻¹ ^ 4 * p.coeff 1 * r = r⁻¹ ^ 3 * p.coeff 1 := by field_simp [hr0]
    calc C (r⁻¹ ^ 4) *
          ((C r * X) ^ 4 + C (-6 * r ^ 2) * (C r * X) ^ 2 + C (p.coeff 1) * (C r * X) + C (p.coeff 0))
        = C (r⁻¹ ^ 4 * r ^ 4) * X ^ 4 + C (r⁻¹ ^ 4 * (-6 * r ^ 2) * r ^ 2) * X ^ 2 +
            C (r⁻¹ ^ 4 * p.coeff 1 * r) * X + C (r⁻¹ ^ 4 * p.coeff 0) := by
          simp only [map_mul, map_pow]
          ring
      _ = X ^ 4 + C (-6) * X ^ 2 + C (r⁻¹ ^ 3 * p.coeff 1) * X + C (r⁻¹ ^ 4 * p.coeff 0) := by
          rw [hr1, hr2, hr3, C_1, one_mul]
  have hlin : (C r * X).natDegree = 1 := by
    rw [natDegree_C_mul hr0, natDegree_X]
  have hq_deg : q.natDegree = 4 := by
    rw [natDegree_C_mul hr_inv4, natDegree_comp, hdeg, hlin, mul_one]
  have hq_monic : q.Monic := by
    rw [Monic, Polynomial.leadingCoeff, hq_deg, hq_exp]
    simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    norm_num
  have hq3 : q.coeff 3 = 0 := by
    rw [hq_exp]
    simp [coeff_X_pow]
  have hq2 : q.coeff 2 = -6 := by
    rw [hq_exp]
    simp [coeff_X_pow]
  have hq1 : q.coeff 1 ≠ 0 := by
    have hq1_eq : q.coeff 1 = r⁻¹ ^ 3 * p.coeff 1 := by
      rw [hq_exp]
      simp [coeff_X_pow]
    rw [hq1_eq]
    exact mul_ne_zero (pow_ne_zero 3 (inv_ne_zero hr0)) h1_ne
  have hq0 : q.coeff 0 ≠ 0 := by
    have hq0_eq : q.coeff 0 = r⁻¹ ^ 4 * p.coeff 0 := by
      rw [hq_exp]
      simp [coeff_X_pow]
    rw [hq0_eq]
    exact mul_ne_zero hr_inv4 h0_ne
  have hq_roots : q.roots.toFinset.card = 4 := by
    have h1r : q.roots = (p.comp (C r * X)).roots := roots_C_mul _ hr_inv4
    have h2r := roots_comp_C_mul_X_add_C p r 0 (Ne.isUnit hr0)
    have hadd0 : C r * X + C (0 : ℚ) = C r * X := by simp
    rw [hadd0] at h2r
    rw [h1r, h2r, Multiset.toFinset_map, Finset.card_image_of_injective, hcard]
    intro x y hxy
    simp [hr0] at hxy
    exact hxy
  have hq_rd : RationallyDerived q := rationallyDerived_scale hrd hr0
  rcases lt_trichotomy 0 (q.coeff 0) with hpos | hzero | hneg
  · exact h1 ⟨q, hq_monic, hq_deg, hq3, hq2, hq1, hpos, hq_roots, hq_rd⟩
  · exact hq0 hzero.symm
  · exact h2 ⟨q, hq_monic, hq_deg, hq3, hq2, hq1, hneg, hq_roots, hq_rd⟩

end OMA.R_opg_quartic_rationally_derived_polynomials_R1_H2_R1
