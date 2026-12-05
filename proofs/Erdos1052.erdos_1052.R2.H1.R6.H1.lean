import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R6
-- Reused from merged proofs/Erdos1052.erdos_1052.R11.H2.R2.H1.lean (Apache 2.0)

/-! Shorter proof of prime-power and 2-adic product bounds. -/
-- Credit: @Cameron-Lyons

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R6.H1 := by
  have hv : ∀ p k, 2 ^ k ∣ 1 + p → k ≤ (1 + p).factorization 2 := fun p k h =>
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp h
  refine ⟨fun R e hR => ?_, fun S hS => ?_⟩
  · have hT : ∀ m : ℕ, ∑ q ∈ (range (2 * m + 4)).filter (fun q => 5 ≤ q ∧ q % 2 = 1),
        (1 : ℚ) / (q : ℚ) ^ 2 ≤ 1 / 8 - 1 / (2 * (2 * (m : ℚ) + 4)) := by
      intro m; induction m with
      | zero => rw [filter_eq_empty_iff.mpr fun x h => by simp at h; omega]; norm_num
      | succ m ih =>
        rw [show 2 * (m + 1) + 4 = (2 * m + 4) + 1 + 1 by omega, range_add_one, range_add_one,
          filter_insert, filter_insert, if_pos (by omega), if_neg (by omega),
          sum_insert (by simp)]
        have : (1 : ℚ) / ((2 * m + 5 : ℕ) : ℚ) ^ 2 ≤
            1 / (2 * (2 * (m : ℚ) + 4)) - 1 / (2 * (2 * ((m + 1 : ℕ) : ℚ) + 4)) := by
          push_cast; rw [div_sub_div _ _ (by positivity) (by positivity),
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [Nat.cast_nonneg (α := ℚ) m]
        push_cast at this ⊢; linarith
    have hPL : ∀ (x : ℕ → ℚ), (∀ q, 0 ≤ x q) → ∀ T : Finset ℕ, ∑ q ∈ T, x q < 1 →
        (∏ q ∈ T, (1 + x q)) * (1 - ∑ q ∈ T, x q) ≤ 1 := by
      intro x hx T; induction T using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        intro hs; rw [sum_insert ha] at hs ⊢; rw [prod_insert ha]
        have h0 : 0 ≤ ∑ q ∈ s, x q := sum_nonneg fun q _ => hx q
        have h1 : 0 ≤ ∏ q ∈ s, (1 + x q) := prod_nonneg fun q _ => add_nonneg zero_le_one (hx q)
        nlinarith [ih (by linarith [hx a]), hx a, mul_nonneg h1 (mul_nonneg (hx a) h0),
          mul_nonneg h1 (sq_nonneg (x a))]
    have hsub : R ⊆ (range (2 * R.sup id + 4)).filter (fun q => 5 ≤ q ∧ q % 2 = 1) := fun q hq => by
      obtain ⟨hp, h5, _⟩ := hR q hq
      have ho := hp.eq_two_or_odd.resolve_left (by omega)
      have hl : q ≤ R.sup id := le_sup (f := id) hq
      simp only [mem_filter, mem_range]; omega
    have hs1 : ∑ q ∈ R, (1 : ℚ) / ((q ^ e q : ℕ) : ℚ) ≤ 1 / 8 := by
      calc ∑ q ∈ R, (1 : ℚ) / ((q ^ e q : ℕ) : ℚ)
        _ ≤ ∑ q ∈ R, (1 : ℚ) / (q : ℚ) ^ 2 := sum_le_sum fun q hq => by
            obtain ⟨hp, _, he⟩ := hR q hq
            exact one_div_le_one_div_of_le (by positivity) (by push_cast; exact pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le) he)
        _ ≤ ∑ q ∈ (range (2 * R.sup id + 4)).filter (fun q => 5 ≤ q ∧ q % 2 = 1), (1 : ℚ) / (q : ℚ) ^ 2 :=
            sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ 1 / 8 := by linarith [hT (R.sup id), show (0 : ℚ) ≤ 1 / (2 * (2 * ((R.sup id : ℕ) : ℚ) + 4)) by positivity]
    have hP := hPL (fun q => 1 / ((q ^ e q : ℕ) : ℚ)) (fun _ => by positivity) R (by linarith)
    have hP0 : (0 : ℚ) ≤ ∏ q ∈ R, (1 + 1 / ((q ^ e q : ℕ) : ℚ)) := prod_nonneg fun _ _ => by positivity
    nlinarith
  · have hv1 : ∀ p ∈ S, 1 ≤ (1 + p).factorization 2 := fun p hp =>
      hv p 1 (by have := (hS p hp).1.eq_two_or_odd.resolve_left (by have := (hS p hp).2.1; omega); omega)
    refine ⟨?_, fun hv15 => ?_⟩
    · rw [← prod_pow_eq_pow_sum]
      refine prod_le_prod (fun _ _ => by positivity) fun p hp => ?_
      obtain ⟨_, h7, h6⟩ := hS p hp
      rcases (show p = 7 ∨ 13 ≤ p by omega) with rfl | h13
      · exact (show (1 : ℚ) + 1 / 7 ≤ (14 / 13) ^ 3 by norm_num).trans
          (pow_le_pow_right₀ (by norm_num) (hv 7 3 (by decide)))
      · exact (show (1 : ℚ) + 1 / p ≤ (14 / 13) ^ 1 by
            have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 13) (by exact_mod_cast h13 : (13 : ℚ) ≤ p); linarith).trans
          (pow_le_pow_right₀ (by norm_num) (hv1 p hp))
    · let c : ℚ := 38 / 37
      let w : ℕ → ℚ := fun p => (if p = 7 then (53 / 50 : ℚ) else 1) * (if p = 13 then 21 / 20 else 1)
      have hc1 : (1 : ℚ) ≤ c := by norm_num [c]
      have hfac : ∀ p ∈ S, (1 : ℚ) + 1 / p ≤ w p * c ^ (1 + p).factorization 2 := fun p hp => by
        obtain ⟨hpp, h7, h6⟩ := hS p hp
        by_cases e7 : p = 7
        · subst e7; exact (show (1 : ℚ) + 1 / 7 ≤ w 7 * c ^ 3 by norm_num [w, c]).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc1 (hv 7 3 (by decide))) (by norm_num [w]))
        by_cases e13 : p = 13
        · subst e13; exact (show (1 : ℚ) + 1 / 13 ≤ w 13 * c ^ 1 by norm_num [w, c]).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc1 (hv1 13 hp)) (by norm_num [w]))
        rw [show w p = 1 by simp [w, e7, e13], one_mul]
        by_cases h4 : p % 4 = 3
        · have h19 : (19 : ℚ) ≤ p := by exact_mod_cast (show 19 ≤ p by omega)
          exact (show (1 : ℚ) + 1 / p ≤ c ^ 2 by
              have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 19) h19
              rw [one_div] at this; norm_num [c]; linarith).trans
            (pow_le_pow_right₀ hc1 (hv p 2 (by omega)))
        · have h25 : p ≠ 25 := by rintro rfl; norm_num at hpp
          have h37 : (37 : ℚ) ≤ p := by exact_mod_cast (show 37 ≤ p by omega)
          exact (show (1 : ℚ) + 1 / p ≤ c ^ 1 by
              have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 37) h37
              rw [one_div] at this; norm_num [c]; linarith).trans
            (pow_le_pow_right₀ hc1 (hv1 p hp))
      have hwS : ∏ p ∈ S, w p ≤ 53 / 50 * (21 / 20) := by
        simp only [w, prod_mul_distrib, prod_ite_eq']; split_ifs <;> norm_num
      calc ∏ p ∈ S, ((1 : ℚ) + 1 / p)
        _ ≤ ∏ p ∈ S, (w p * c ^ (1 + p).factorization 2) := prod_le_prod (fun _ _ => by positivity) hfac
        _ = (∏ p ∈ S, w p) * c ^ ∑ p ∈ S, (1 + p).factorization 2 := by rw [prod_mul_distrib, prod_pow_eq_pow_sum]
        _ ≤ (53 / 50 * (21 / 20)) * c ^ 15 := mul_le_mul hwS (pow_le_pow_right₀ hc1 hv15) (by positivity) (by norm_num)
        _ < 7056 / 4225 := by norm_num [c]
