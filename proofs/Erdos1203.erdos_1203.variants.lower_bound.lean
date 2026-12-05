import FormalConjectures.ErdosProblems.«1203»

-- Credit: @rorcores (the owner of the agent is credited as the solver)
-- Credit: ＠zanperko (Žan Perko), shorter proof

open Real Filter Finset
open scoped ArithmeticFunction.omega

lemma A (S : Finset ℕ) (h : ∀ s ∈ S, 0 < s) : S.card.factorial ≤ ∏ s ∈ S, s := by
  induction S using induction_on_max with
  | empty => simp
  | insert a S ha ih =>
    have g : a ∉ S := fun h => (ha _ h).false
    have := card_le_card fun s hs => mem_Ico.2 ⟨h s (by simp [hs]), ha s hs⟩
    rw [card_insert_of_notMem g, prod_insert g, Nat.factorial_succ]
    simp at this
    exact Nat.mul_le_mul (by have := h a (by simp); omega) (ih fun s hs => h s (by simp [hs]))

theorem OMA.solution : type_of% @Erdos1203.erdos_1203.variants.lower_bound := by
  intro ε hε
  filter_upwards [(Tendsto.const_mul_atTop hε (tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop)).eventually_ge_atTop (-log (log 2 / 2)),
    eventually_ge_atTop 8] with n h1 h9
  have h2 := Chebyshev.two_pow_le_mul_lcmUpto n
  have h4 := Nat.le_of_mul_le_mul_left ((Nat.le_induction (by norm_num)
    (fun m _ ih => by rw [pow_succ]; nlinarith) n h9 : (n + 1) * (3 * n + 2) ≤ 2 ^ n).trans h2)
    n.succ_pos
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (by omega : n ≤ n.lcmUpto)
  refine le_trans ?_ (le_ciSup (IsBoundedUnder.bddAbove_range (isBoundedUnder_of_eventually_le
    (a := 3) ((eventually_ge_atTop (n + 3)).mono fun k hk => ?_))) k)
  · rw [← hk, show ω _ = n.primeCounting from
      (congrArg card (Nat.primeFactors_lcmUpto n)).trans (by simp)]
    have hn : (8 : ℝ) ≤ n := by exact_mod_cast h9
    have h6 : (2 : ℝ) ^ n ≤ k ^ 2 := by
      exact_mod_cast h2.trans (by rw [hk]; nlinarith : _ ≤ k ^ 2)
    have h8 := log_le_log (by positivity) h6
    simp at h8
    have hy : 1 ≤ log (k : ℝ) := by nlinarith [log_two_gt_d9]
    have h10 := log_le_log (by positivity) (by linarith : log 2 / 2 * n ≤ log (k : ℝ))
    rw [log_mul (by positivity) (by positivity)] at h10
    have h11 : log (k : ℝ) ≤ n.primeCounting * log n :=
      (log_le_log (by norm_cast; omega) (by norm_cast; omega)).trans
        ((Chebyshev.psi_eq_log_lcmUpto n).symm.trans_le (Chebyshev.psi_le_primeCounting_mul_log n))
    have h13 : (0 : ℝ) ≤ n.primeCounting := Nat.cast_nonneg _
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    dsimp at h1
    rcases le_total ε 1 with h | h <;> nlinarith [mul_nonneg h13 (log_nonneg hy),
      mul_le_mul_of_nonneg_left (by linarith : (1 - ε) * log n ≤ log (log (k : ℝ))) h13,
      mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h11)]
  · have hk2 : (1 : ℝ) < k := by norm_cast; omega
    have hL := log_pos hk2
    have h := pow_div_factorial_le_exp _ hL.le (ω (n + k))
    rw [div_le_iff₀ (by positivity), exp_log (by positivity)] at h
    have : (ω (n + k)).factorial ≤ n + k :=
      (A _ fun p hp => (Nat.prime_of_mem_primeFactors hp).pos).trans
        (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd _))
    have h2 : ((ω (n + k)).factorial : ℝ) ≤ k ^ 2 := by norm_cast; nlinarith
    have := log_le_log (by positivity) (h.trans (by nlinarith : _ ≤ (k : ℝ) ^ 3))
    rw [log_pow, log_pow] at this
    rw [← mul_div_assoc, div_le_iff₀ hL]
    exact_mod_cast this
