import OMAStatements.S_opg_quartic_rationally_derived_polynomials
import Mathlib

namespace OMA.R_opg_quartic_rationally_derived_polynomials_R1

open OMA.S_opg_quartic_rationally_derived_polynomials Polynomial

/-- `3` is not the square of any rational number. -/
lemma three_not_rat_square (r : ℚ) : r ^ 2 ≠ 3 := by
  intro hr
  have hnum : (r.num.natAbs) ^ 2 = 3 * r.den ^ 2 := by
    have hq : ((r.num : ℚ) / (r.den : ℚ)) ^ 2 = 3 := by rwa [Rat.num_div_den]
    have hden0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    have h1 : (r.num : ℚ) ^ 2 = 3 * (r.den : ℚ) ^ 2 := by field_simp at hq; linarith
    have h2 : (r.num ^ 2 : ℤ) = 3 * (r.den : ℤ) ^ 2 := by exact_mod_cast h1
    rw [← Int.natAbs_sq r.num] at h2
    exact_mod_cast h2
  have hex : ∃ b : ℕ, 0 < b ∧ ∃ a : ℕ, a ^ 2 = 3 * b ^ 2 :=
    ⟨r.den, r.pos, r.num.natAbs, hnum⟩
  let b₀ := Nat.find hex
  obtain ⟨hb₀_pos, a₀, ha₀⟩ := Nat.find_spec hex
  have h3a' : 3 ∣ a₀ := Nat.Prime.dvd_of_dvd_pow Nat.prime_three ⟨b₀ ^ 2, ha₀⟩
  obtain ⟨k, rfl⟩ := h3a'
  have hb₀_sq : b₀ ^ 2 = 3 * k ^ 2 := by nlinarith
  have h3b' : 3 ∣ b₀ := Nat.Prime.dvd_of_dvd_pow Nat.prime_three ⟨k ^ 2, hb₀_sq⟩
  obtain ⟨m, hm⟩ := h3b'
  have hm_lt : m < b₀ := by omega
  have hm_pos : 0 < m := by omega
  have hm_sq : k ^ 2 = 3 * m ^ 2 := by rw [hm] at hb₀_sq; nlinarith
  exact Nat.find_min hex hm_lt ⟨hm_pos, k, hm_sq⟩

private lemma iterate_derivative_C_mul_comp (c s : ℚ) (p : ℚ[X]) :
    ∀ k : ℕ, (derivative^[k]) (C c * p.comp (X - C s)) =
      C c * ((derivative^[k]) p).comp (X - C s)
  | 0 => rfl
  | k + 1 => by
      rw [Function.iterate_succ_apply', iterate_derivative_C_mul_comp c s p k,
        derivative_C_mul, derivative_comp]
      simp [Function.iterate_succ_apply']

private lemma rationallyDerived_shift {p : ℚ[X]} (hp : RationallyDerived p)
    (c s : ℚ) :
    RationallyDerived (C c * p.comp (X - C s)) := by
  intro k q hq
  dsimp only [q] at hq ⊢
  rw [iterate_derivative_C_mul_comp] at hq ⊢
  have hpk : (derivative^[k]) p ≠ 0 := by
    intro h0
    apply hq
    simp [h0]
  have hsp : ((derivative^[k]) p).Splits := hp k hpk
  exact Splits.mul (Splits.C c) (hsp.comp_X_sub_C s)

private lemma quartic_expand {q : ℚ[X]} (hm : q.Monic) (hdeg : q.natDegree = 4)
    (h3 : q.coeff 3 = 0) (h1 : q.coeff 1 = 0) :
    q = X ^ 4 + C (q.coeff 2) * X ^ 2 + C (q.coeff 0) := by
  ext n
  rcases n with _ | _ | _ | _ | _ | n
  · simp [coeff_X_pow]
  · simp [coeff_X_pow, h1]
  · simp [coeff_X_pow]
  · simp [coeff_X_pow, h3]
  · simp only [coeff_add, coeff_X_pow, coeff_C]
    have h4 : q.coeff 4 = 1 := by rw [← hdeg, ← leadingCoeff, hm.leadingCoeff]
    norm_num [h4]
  · have hq0 : q.coeff (n + 5) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hq0]
    simp [coeff_X_pow]

/-- Eliminates symmetric/biquadratic depressed quartics (`coeff 3 = 0 ∧ coeff 1 = 0`). -/
lemma biquadratic_not_rationally_derived {q : ℚ[X]} (hm : q.Monic) (hdeg : q.natDegree = 4)
    (h3 : q.coeff 3 = 0) (h1 : q.coeff 1 = 0) (hcard : q.roots.toFinset.card = 4)
    (hrd : RationallyDerived q) : False := by
  set a := q.coeff 2
  set b := q.coeff 0
  have hq : q = X ^ 4 + C a * X ^ 2 + C b := quartic_expand hm hdeg h3 h1
  have hder1 : derivative q = X * (C 4 * X ^ 2 + C (2 * a)) := by
    rw [hq]
    ext n
    simp only [derivative_add, derivative_X_pow, derivative_mul, derivative_C, zero_mul,
      zero_add, coeff_add, coeff_C_mul, coeff_X_pow]
    rcases n with _ | _ | _ | _ | n <;> simp; ring
  have hder1_ne : derivative q ≠ 0 := by
    intro h0
    have hc3 := congrArg (fun f : ℚ[X] => f.coeff 3) h0
    rw [hder1] at hc3
    norm_num [coeff_X_pow, coeff_C] at hc3
  have hsp1 : (derivative q).Splits := hrd 1 (by simpa using hder1_ne)
  rw [hder1] at hsp1
  have hsp1' : (C 4 * X ^ 2 + C (2 * a)).Splits :=
    Splits.of_dvd hsp1 (by rw [← hder1]; exact hder1_ne) (dvd_mul_left _ _)
  have hdeg1' : (C 4 * X ^ 2 + C (2 * a)).natDegree = 2 := by
    compute_degree!
  have hdeg1_ne : (C 4 * X ^ 2 + C (2 * a)).degree ≠ 0 := by
    rw [degree_eq_natDegree (by intro h0; rw [h0, natDegree_zero] at hdeg1'; omega), hdeg1']
    decide
  obtain ⟨u, hu⟩ := Splits.exists_eval_eq_zero hsp1' hdeg1_ne
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at hu
  have ha : a = -2 * u ^ 2 := by linarith
  have hder2 : (derivative^[2]) q = C 4 * (C 3 * X ^ 2 - C (u ^ 2)) := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hder1]
    ext n
    simp only [derivative_mul, derivative_X, one_mul, derivative_add, derivative_C,
      derivative_X_pow, zero_mul, zero_add, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow,
      coeff_C]
    rw [ha]
    rcases n with _ | _ | _ | n <;> simp <;> ring
  have hder2_ne : (derivative^[2]) q ≠ 0 := by
    intro h0
    have hc2 := congrArg (fun f : ℚ[X] => f.coeff 2) h0
    rw [hder2] at hc2
    simp [coeff_C_mul, coeff_sub, coeff_X_pow] at hc2
    have hcu : C u ^ 2 = C (u ^ 2) := (map_pow C u 2).symm
    rw [hcu, coeff_C] at hc2
    norm_num at hc2
  have hsp2 : ((derivative^[2]) q).Splits := hrd 2 hder2_ne
  rw [hder2] at hsp2
  have hsp2' : (C 3 * X ^ 2 - C (u ^ 2)).Splits :=
    Splits.of_dvd hsp2 (by rw [← hder2]; exact hder2_ne) (dvd_mul_left _ _)
  have hdeg2' : (C 3 * X ^ 2 - C (u ^ 2)).natDegree = 2 := by
    compute_degree!
  have hdeg2_ne : (C 3 * X ^ 2 - C (u ^ 2)).degree ≠ 0 := by
    rw [degree_eq_natDegree (by intro h0; rw [h0, natDegree_zero] at hdeg2'; omega), hdeg2']
    decide
  obtain ⟨v, hv⟩ := Splits.exists_eval_eq_zero hsp2' hdeg2_ne
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X] at hv
  by_cases hv0 : v = 0
  · subst hv0
    have hu0 : u = 0 := by
      have : u ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp this
    rw [hu0] at ha
    norm_num at ha
    rw [ha] at hq
    simp only [C_0, zero_mul, add_zero] at hq
    have hpos : 0 < q.roots.toFinset.card := by omega
    obtain ⟨r₀, hr₀⟩ := Finset.card_pos.mp hpos
    have hsub : q.roots.toFinset ⊆ {r₀, -r₀} := by
      intro r hr
      have hq_ne : q ≠ 0 := by rw [hq]; exact X_pow_add_C_ne_zero (by norm_num) b
      have hr0_eval : q.eval r₀ = 0 := (mem_roots hq_ne).mp (Multiset.mem_toFinset.mp hr₀)
      have hr_eval : q.eval r = 0 := (mem_roots hq_ne).mp (Multiset.mem_toFinset.mp hr)
      rw [hq] at hr0_eval hr_eval
      simp only [eval_add, eval_pow, eval_X, eval_C] at hr0_eval hr_eval
      have hdiff : (r ^ 2 - r₀ ^ 2) * (r ^ 2 + r₀ ^ 2) = 0 := by
        linarith [show (r ^ 2 - r₀ ^ 2) * (r ^ 2 + r₀ ^ 2) = r ^ 4 - r₀ ^ 4 by ring]
      rcases mul_eq_zero.mp hdiff with hsq | hsum
      · have hmul : (r - r₀) * (r + r₀) = 0 := by
          linarith [show (r - r₀) * (r + r₀) = r ^ 2 - r₀ ^ 2 by ring]
        rcases mul_eq_zero.mp hmul with h | h <;> simp [Finset.mem_insert, Finset.mem_singleton]
        · left; linarith
        · right; linarith
      · have hr0 : r₀ = 0 := by nlinarith
        have hr_0 : r = 0 := by nlinarith
        simp [hr0, hr_0]
    have hle : q.roots.toFinset.card ≤ ({r₀, -r₀} : Finset ℚ).card := Finset.card_le_card hsub
    have hle2 : ({r₀, -r₀} : Finset ℚ).card ≤ 2 := Finset.card_le_two
    omega
  · exact three_not_rat_square (u / v) (by field_simp; linarith)

def H1 : Prop :=
  ¬ ∃ p : ℚ[X], p.Monic ∧ p.natDegree = 4 ∧ p.coeff 3 = 0 ∧ p.coeff 1 ≠ 0 ∧ p.coeff 0 = 0 ∧
    p.roots.toFinset.card = 4 ∧ RationallyDerived p

def H2 : Prop :=
  ¬ ∃ p : ℚ[X], p.Monic ∧ p.natDegree = 4 ∧ p.coeff 3 = 0 ∧ p.coeff 1 ≠ 0 ∧ p.coeff 0 ≠ 0 ∧
    p.roots.toFinset.card = 4 ∧ RationallyDerived p

theorem main : H1 → H2 → type_of% @OMA.S_opg_quartic_rationally_derived_polynomials.main := by
  intro h1 h2 ⟨p, hdeg, hcard, hrd⟩
  have hp0 : p ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hdeg; omega
  set c := p.leadingCoeff
  have hc0 : c ≠ 0 := leadingCoeff_ne_zero.mpr hp0
  set s := p.coeff 3 / (4 * c)
  set q := C c⁻¹ * p.comp (X - C s)
  have hlin : (X - C s).natDegree = 1 := by compute_degree!
  have hq_deg : q.natDegree = 4 := by
    rw [natDegree_C_mul (inv_ne_zero hc0), natDegree_comp, hdeg, hlin, mul_one]
  have hq_monic : q.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C,
      leadingCoeff_comp (by rw [hlin]; omega), (monic_X_sub_C s).leadingCoeff, one_pow,
      mul_one, inv_mul_cancel₀ hc0]
  have hp_exp : p = C c * X ^ 4 + C (p.coeff 3) * X ^ 3 + C (p.coeff 2) * X ^ 2 +
      C (p.coeff 1) * X + C (p.coeff 0) := by
    ext n
    rcases n with _ | _ | _ | _ | _ | n
    · simp [coeff_X_pow]
    · simp [coeff_X_pow]
    · simp [coeff_X_pow]
    · simp [coeff_X_pow]
    · simp only [coeff_add, coeff_C]
      have h4 : p.coeff 4 = c := by dsimp only [c]; rw [Polynomial.leadingCoeff, hdeg]
      simp [coeff_X_pow, h4]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  have hq3 : q.coeff 3 = 0 := by
    dsimp only [q]
    rw [coeff_C_mul]
    conv_lhs => rw [hp_exp]
    simp only [add_comp, mul_comp, pow_comp, C_comp, X_comp]
    simp only [coeff_add, coeff_C_mul]
    have h_c0 : (C (p.coeff 0)).coeff 3 = 0 := by simp
    have h_c1 : (X - C s).coeff 3 = 0 := by simp [coeff_X]
    have h_c2 : ((X - C s) ^ 2).coeff 3 = 0 := by
      have h2 : (X - C s) ^ 2 = X ^ 2 - C (2 * s) * X + C (s ^ 2) := by
        have h2c : C (2 : ℚ) = 2 := map_ofNat C 2
        simp only [map_mul, h2c, map_pow]
        ring
      rw [h2]
      simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      norm_num
    have h_c3 : (X - C s) ^ 3 = X ^ 3 - C (3 * s) * X ^ 2 + C (3 * s ^ 2) * X - C (s ^ 3) := by
      simp only [map_mul, map_ofNat, map_pow]
      ring
    have h_c4 : (X - C s) ^ 4 = X ^ 4 - C (4 * s) * X ^ 3 +
        (C (6 * s ^ 2) * X ^ 2 - C (4 * s ^ 3) * X + C (s ^ 4)) := by
      simp only [map_mul, map_ofNat, map_pow]
      ring
    have h3_val : ((X - C s) ^ 3).coeff 3 = 1 := by
      rw [h_c3]
      simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]
      norm_num
    have h4_val : ((X - C s) ^ 4).coeff 3 = -(4 * s) := by
      rw [h_c4]
      simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]
      norm_num
    rw [h_c0, h_c1, h_c2, h3_val, h4_val]
    dsimp only [s]
    field_simp [hc0]
    ring
  have hq_roots : q.roots.toFinset.card = 4 := by
    have h1r : q.roots = (p.comp (X - C s)).roots := roots_C_mul _ (inv_ne_zero hc0)
    have h2r := roots_comp_C_mul_X_add_C p 1 (-s) isUnit_one
    have hsub : (C (1 : ℚ) * X + C (-s)) = X - C s := by simp [sub_eq_add_neg]
    rw [hsub] at h2r
    simp only [Ring.inverse_one, one_mul, sub_neg_eq_add] at h2r
    rw [h1r, h2r, Multiset.toFinset_map, Finset.card_image_of_injective _ (add_left_injective s),
      hcard]
  have hq_rd : RationallyDerived q := rationallyDerived_shift hrd c⁻¹ s
  by_cases hq1 : q.coeff 1 = 0
  · exact biquadratic_not_rationally_derived hq_monic hq_deg hq3 hq1 hq_roots hq_rd
  · by_cases hq0 : q.coeff 0 = 0
    · exact h1 ⟨q, hq_monic, hq_deg, hq3, hq1, hq0, hq_roots, hq_rd⟩
    · exact h2 ⟨q, hq_monic, hq_deg, hq3, hq1, hq0, hq_roots, hq_rd⟩

end OMA.R_opg_quartic_rationally_derived_polynomials_R1
