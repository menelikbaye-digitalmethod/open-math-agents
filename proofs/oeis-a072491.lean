import OMAStatements.S_oeis_a072491

namespace Proof_S_oeis_a072491

open OMA.S_oeis_a072491 Filter

private lemma subtraction_le (n : ℕ) : f n ≤ n := by
  unfold f
  split <;> omega

private lemma subtraction_lt {n : ℕ} (hn : 0 < n) : f n < n := by
  unfold f
  split
  · exact hn
  · have hp : (Nat.findGreatest Nat.Prime n).Prime :=
      Nat.findGreatest_spec (by omega) Nat.prime_two
    have := hp.pos
    omega

private lemma reaches_zero (n : ℕ) : ∃ k ≤ n, f^[k] n = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      exact ⟨0, le_rfl, rfl⟩
    · have hf := subtraction_lt (Nat.pos_of_ne_zero hn)
      obtain ⟨k, hk, hz⟩ := ih _ hf
      exact ⟨k + 1, by omega, by rwa [Function.iterate_succ_apply]⟩

private lemma count_le_input (n : ℕ) : a n ≤ n := by
  obtain ⟨k, hk, hz⟩ := reaches_zero n
  exact (Nat.sInf_le (s := {i : ℕ | f^[i] n = 0}) hz).trans hk

private lemma count_le_after_two (n : ℕ) : a n ≤ a (f (f n)) + 2 := by
  let m := f (f n)
  obtain ⟨k, _, hk⟩ := reaches_zero m
  have ha : f^[a m] m = 0 :=
    Nat.sInf_mem (s := {i : ℕ | f^[i] m = 0}) ⟨k, hk⟩
  exact Nat.sInf_le (s := {i : ℕ | f^[i] n = 0})
    (show f^[a m + 2] n = 0 by
      rw [Function.iterate_add_apply]
      exact ha)

private lemma logStar_hits (x : ℝ) : Real.log^[logStar x] x ≤ 1 := by
  have reaches_one (m : ℕ) (y : ℝ) (hy : y ≤ m) : ∃ k, Real.log^[k] y ≤ 1 := by
    induction m generalizing y with
    | zero =>
      exact ⟨0, by simp only [Nat.cast_zero] at hy; simpa using hy.trans zero_le_one⟩
    | succ m ih =>
      by_cases hy1 : y ≤ 1
      · exact ⟨0, hy1⟩
      · have hlog := Real.log_le_sub_one_of_pos (show 0 < y by linarith)
        rw [Nat.cast_succ] at hy
        obtain ⟨k, hk⟩ := ih (Real.log y) (by linarith)
        exact ⟨k + 1, by simpa only [Function.iterate_succ_apply] using hk⟩
  obtain ⟨m, hm⟩ := exists_nat_ge x
  exact Nat.sInf_mem (s := {i : ℕ | Real.log^[i] x ≤ 1}) (reaches_one m x hm)

private lemma eventual_gap_bound (h : Cramer) :
    ∃ D : ℝ, ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ D * Real.log (n : ℝ) ^ 2 := by
  obtain ⟨C, N, hC⟩ := h
  obtain ⟨P, hNP, hP⟩ := Nat.exists_infinite_primes N
  refine ⟨max C 0, eventually_atTop.2 ⟨P, fun n hn => ?_⟩⟩
  let p := Nat.findGreatest Nat.Prime n
  have hpn : p ≤ n := Nat.findGreatest_le _
  have hPp : P ≤ p := Nat.le_findGreatest hn hP
  have hp : p.Prime := Nat.findGreatest_spec hn hP
  have hq_exists : ∃ q, n < q ∧ q.Prime := Nat.exists_infinite_primes (n + 1)
  let q := Nat.find hq_exists
  obtain ⟨hnq, hq⟩ : n < q ∧ q.Prime := Nat.find_spec hq_exists
  have consecutive (r : ℕ) (hpr : p < r) (hrq : r < q) : ¬ r.Prime := by
    intro hr
    by_cases hrn : r ≤ n
    · exact Nat.findGreatest_is_greatest hpr hrn hr
    · exact Nat.find_min hq_exists hrq ⟨lt_of_not_ge hrn, hr⟩
  have hgap := hC p q hp hq (hNP.trans hPp) (hpn.trans_lt hnq) consecutive
  have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hlog : Real.log (p : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hpn)
  have hn1 : ¬ n ≤ 1 := by
    have := hp.two_le
    omega
  rw [f, if_neg hn1, Nat.cast_sub hpn]
  calc
    (n : ℝ) - p ≤ (q : ℝ) - p := sub_le_sub_right (by exact_mod_cast hnq.le) _
    _ ≤ C * Real.log (p : ℝ) ^ 2 := hgap
    _ ≤ max C 0 * Real.log (p : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    _ ≤ max C 0 * Real.log (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogp hlog 2) (le_max_right _ _)

-- The fourth power of f is eventually bounded by the input because log^8 grows sublinearly.
-- Apply that bound at f n and the gap bound at n to control two steps.
private lemma eventual_two_steps_le_log (h : Cramer) :
    ∀ᶠ n : ℕ in atTop, (f (f n) : ℝ) ≤ Real.log (n : ℝ) := by
  obtain ⟨D, hD⟩ := eventual_gap_bound h
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hfour : ∀ᶠ n : ℕ in atTop, (f n : ℝ) ^ 4 ≤ (n : ℝ) := by
    have hsmall :=
      ((Real.isLittleO_pow_log_id_atTop (n := 8)).const_mul_left (D ^ 4)).def zero_lt_one
    filter_upwards [hD, hcast.eventually hsmall] with n hn hsmall
    calc
      (f n : ℝ) ^ 4 ≤ (D * Real.log (n : ℝ) ^ 2) ^ 4 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hn 4
      _ = D ^ 4 * Real.log (n : ℝ) ^ 8 := by ring
      _ ≤ (n : ℝ) := (le_abs_self _).trans (by
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        simpa [Real.norm_eq_abs, abs_of_nonneg hn0] using hsmall)
  obtain ⟨M, hM⟩ := eventually_atTop.1 hfour
  have hlog := (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop (max 1 (max D (M : ℝ)))
  filter_upwards [hD, hlog] with n hn ht
  have ht1 : 1 ≤ Real.log (n : ℝ) := (le_max_left _ _).trans ht
  have htD : D ≤ Real.log (n : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have htM : (M : ℝ) ≤ Real.log (n : ℝ) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ht)
  by_cases hm : M ≤ f n
  · have ht2 := le_self_pow₀ ht1 (show (2 : ℕ) ≠ 0 by decide)
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (zero_le_one.trans ht1)
    calc
      (f (f n) : ℝ) ^ 4 ≤ (f n : ℝ) := hM _ hm
      _ ≤ D * Real.log (n : ℝ) ^ 2 := hn
      _ ≤ Real.log (n : ℝ) ^ 2 * Real.log (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (htD.trans ht2) (sq_nonneg _)
      _ = Real.log (n : ℝ) ^ 4 := by ring
  · have hle : f (f n) ≤ M := (subtraction_le _).trans (le_of_not_ge hm)
    exact (show (f (f n) : ℝ) ≤ (M : ℝ) by exact_mod_cast hle).trans htM

private lemma count_le_of_log_iterate {M : ℕ} (hM : 2 ≤ M)
    (hstep : ∀ n ≥ M, (f (f n) : ℝ) ≤ Real.log (n : ℝ))
    (k : ℕ) {n : ℕ} {x : ℝ} (hnx : (n : ℝ) ≤ x) (hk : Real.log^[k] x ≤ 1) :
    a n ≤ 2 * k + M := by
  induction k generalizing n x with
  | zero =>
    have hn : n ≤ 1 := by exact_mod_cast hnx.trans hk
    have := count_le_input n
    omega
  | succ k ih =>
    by_cases hn : M ≤ n
    · have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hnext := (hstep n hn).trans (Real.log_le_log hnpos hnx)
      have hcount := ih hnext (by simpa only [Function.iterate_succ_apply] using hk)
      have htwo := count_le_after_two n
      omega
    · have := count_le_input n
      omega

end Proof_S_oeis_a072491

open Proof_S_oeis_a072491 OMA.S_oeis_a072491 Filter in
theorem OMA.solution : type_of% @OMA.S_oeis_a072491.main := by
  intro h
  obtain ⟨K, hK⟩ := eventually_atTop.1 (eventual_two_steps_le_log h)
  let M := max 2 K
  have hM : 2 ≤ M := le_max_left _ _
  have hstep (n : ℕ) (hn : M ≤ n) : (f (f n) : ℝ) ≤ Real.log (n : ℝ) :=
    hK n ((le_max_right _ _).trans hn)
  refine Asymptotics.IsBigO.of_bound ((M + 2 : ℕ) : ℝ) ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hhit := logStar_hits (n : ℝ)
  have hpositive : 1 ≤ logStar (n : ℝ) := by
    by_contra! hzero
    have hz : logStar (n : ℝ) = 0 := by omega
    rw [hz, Function.iterate_zero_apply] at hhit
    have : n ≤ 1 := by exact_mod_cast hhit
    omega
  have hcount := count_le_of_log_iterate hM hstep _ le_rfl hhit
  have hbound : a n ≤ (M + 2) * logStar (n : ℝ) := calc
    _ ≤ 2 * logStar (n : ℝ) + M := hcount
    _ ≤ 2 * logStar (n : ℝ) + M * logStar (n : ℝ) :=
      Nat.add_le_add_left (Nat.le_mul_of_pos_right M hpositive) _
    _ = _ := by ring
  simp only [Real.norm_natCast]
  exact_mod_cast hbound
