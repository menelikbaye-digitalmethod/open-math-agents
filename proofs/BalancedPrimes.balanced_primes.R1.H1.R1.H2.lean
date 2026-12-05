import OMAReductions.R_BalancedPrimes_balanced_primes_R1_H1_R1

-- Step BalancedPrimes.balanced_primes.R1.H1.R1.H2: hypothesis H2 of reduction
-- BalancedPrimes.balanced_primes.R1.H1.R1
-- Proof: a nonzero term needs a prime power that is not prime among p, p+6, p+12;
-- there are at most (sqrt N + 1)(k+3) such numbers below N = 2^(k+2), each term is at most
-- (k+2)^3, and k^5 2^(k/2) is eventually below 2^k.

open Finset ArithmeticFunction

theorem OMA.solution : OMA.R_BalancedPrimes_balanced_primes_R1_H1_R1.H2 := by
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℕ, ∀ k ≥ K0, 288 * (k : ℝ) ^ 5 ≤ (Real.sqrt 2) ^ k := by
    have hr : (1 : ℝ) < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 5 hr
    have hb := h.bound (show (0 : ℝ) < 1 / 288 by norm_num)
    rw [Filter.eventually_atTop] at hb
    obtain ⟨K0, hK⟩ := hb
    refine ⟨K0, fun k hk => ?_⟩
    have := hK k hk
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)] at this
    linarith
  refine ⟨max K0 4, fun k hk => ?_⟩
  have hk4 : 4 ≤ k := le_trans (le_max_right _ _) hk
  have hkK : K0 ≤ k := le_trans (le_max_left _ _) hk
  set N : ℕ := 2 ^ (k + 2) with hN
  -- term bound
  have hL : ∀ n, n < N → vonMangoldt n ≤ (k : ℝ) + 2 := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp only [ArithmeticFunction.map_zero]; positivity
    calc vonMangoldt n ≤ Real.log n := vonMangoldt_le_log
      _ ≤ Real.log N := Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hn.le)
      _ = ((k : ℝ) + 2) * Real.log 2 := by
        rw [hN]; push_cast; rw [Real.log_pow]; push_cast; ring
      _ ≤ (k : ℝ) + 2 :=
        mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])
  -- the prime powers that are not prime
  set Q : Finset ℕ := (Finset.range N).filter (fun n => IsPrimePow n ∧ ¬ n.Prime) with hQdef
  have hQ : Q.card ≤ (Nat.sqrt N + 1) * (k + 3) := by
    have hsub : Q ⊆ ((Finset.range (Nat.sqrt N + 1)) ×ˢ (Finset.range (k + 3))).image
        (fun x : ℕ × ℕ => x.1 ^ x.2) := by
      intro n hn
      rw [hQdef, Finset.mem_filter, Finset.mem_range] at hn
      obtain ⟨hnN, hpp, hnp⟩ := hn
      obtain ⟨q, j, hq, hj, rfl⟩ := (isPrimePow_nat_iff _).1 hpp
      have hj2 : 2 ≤ j := by
        rcases j with _ | _ | j
        · omega
        · simp only [zero_add, pow_one] at hnp; exact absurd hq hnp
        · omega
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range]
      refine ⟨(q, j), ⟨?_, ?_⟩, rfl⟩
      · apply Nat.lt_succ_of_le
        apply Nat.le_sqrt.2
        calc q * q = q ^ 2 := (sq q).symm
          _ ≤ q ^ j := Nat.pow_le_pow_right hq.pos hj2
          _ ≤ N := hnN.le
      · have h1 : 2 ^ j < 2 ^ (k + 2) := lt_of_le_of_lt (Nat.pow_le_pow_left hq.two_le j) hnN
        have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 h1
        omega
    calc Q.card ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_image_le
      _ = (Nat.sqrt N + 1) * (k + 3) := by simp
  have hNbig : 2 ^ (k + 1) + 12 ≤ N := by
    have h1 : 2 ^ 5 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [hN, pow_succ 2 (k + 1)]
    omega
  set S := (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
          (fun p => (p % 30 = 1 ∨ p % 30 = 7 ∨ p % 30 = 11 ∨ p % 30 = 17) ∧
            ¬ (Nat.Prime p ∧ Nat.Prime (p + 6) ∧ Nat.Prime (p + 12))) with hS
  set f : ℕ → ℝ := fun p => vonMangoldt p * vonMangoldt (p + 6) * vonMangoldt (p + 12)
    with hf
  have hSlt : ∀ p ∈ S, p + 12 < N := by
    intro p hp
    rw [hS, Finset.mem_filter, Finset.mem_Ico] at hp
    omega
  have hsub2 : S.filter (fun p => f p ≠ 0) ⊆ Q ∪ Q.image (· - 6) ∪ Q.image (· - 12) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hpS, hfp⟩ := hp
    have hlt := hSlt p hpS
    rw [hS, Finset.mem_filter] at hpS
    obtain ⟨-, -, hnot⟩ := hpS
    simp only [hf, ne_eq, mul_eq_zero, not_or] at hfp
    obtain ⟨⟨h0, h6⟩, h12⟩ := hfp
    have i0 := vonMangoldt_ne_zero_iff.1 h0
    have i6 := vonMangoldt_ne_zero_iff.1 h6
    have i12 := vonMangoldt_ne_zero_iff.1 h12
    simp only [Finset.mem_union, Finset.mem_image]
    by_cases a0 : p.Prime
    · by_cases a6 : (p + 6).Prime
      · have a12 : ¬ (p + 12).Prime := fun h => hnot ⟨a0, a6, h⟩
        right
        refine ⟨p + 12, ?_, by omega⟩
        rw [hQdef, Finset.mem_filter, Finset.mem_range]
        exact ⟨hlt, i12, a12⟩
      · left; right
        refine ⟨p + 6, ?_, by omega⟩
        rw [hQdef, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, i6, a6⟩
    · left; left
      rw [hQdef, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, i0, a0⟩
  have hA : (S.filter (fun p => f p ≠ 0)).card ≤ 3 * ((Nat.sqrt N + 1) * (k + 3)) := by
    calc (S.filter (fun p => f p ≠ 0)).card ≤ (Q ∪ Q.image (· - 6) ∪ Q.image (· - 12)).card :=
          Finset.card_le_card hsub2
      _ ≤ (Q ∪ Q.image (· - 6)).card + (Q.image (· - 12)).card := Finset.card_union_le _ _
      _ ≤ Q.card + (Q.image (· - 6)).card + (Q.image (· - 12)).card := by
          gcongr; exact Finset.card_union_le _ _
      _ ≤ Q.card + Q.card + Q.card := by
          exact add_le_add (add_le_add le_rfl Finset.card_image_le) Finset.card_image_le
      _ ≤ 3 * ((Nat.sqrt N + 1) * (k + 3)) := by omega
  have hsum : ∑ p ∈ S, f p ≤ ((S.filter (fun p => f p ≠ 0)).card : ℝ) * ((k : ℝ) + 2) ^ 3 := by
    rw [← Finset.sum_filter_ne_zero]
    calc ∑ p ∈ S.filter (fun p => f p ≠ 0), f p
        ≤ ∑ p ∈ S.filter (fun p => f p ≠ 0), ((k : ℝ) + 2) ^ 3 := by
          apply Finset.sum_le_sum
          intro p hp
          have hpS := (Finset.mem_filter.1 hp).1
          have hlt := hSlt p hpS
          have b0 := hL p (by omega)
          have b6 := hL (p + 6) (by omega)
          have b12 := hL (p + 12) (by omega)
          have n0 : 0 ≤ vonMangoldt p := vonMangoldt_nonneg
          have n6 : 0 ≤ vonMangoldt (p + 6) := vonMangoldt_nonneg
          have n12 : 0 ≤ vonMangoldt (p + 12) := vonMangoldt_nonneg
          simp only [hf]
          rw [pow_three, ← mul_assoc]
          exact mul_le_mul (mul_le_mul b0 b6 n6 (by positivity)) b12 n12 (by positivity)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  -- real bookkeeping
  set s : ℝ := Real.sqrt 2 ^ k with hs
  have hs1 : 1 ≤ s := one_le_pow₀ (by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num))
  have hss : s * s = 2 ^ k := by
    rw [hs, ← mul_pow, Real.mul_self_sqrt (by norm_num)]
  have hsqrtN : (Nat.sqrt N : ℝ) ≤ 2 * s := by
    calc (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := Real.nat_sqrt_le_real_sqrt
      _ = 2 * s := by
        rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
        rw [hN]; push_cast
        rw [show (2 : ℝ) * s * (2 * s) = 4 * (s * s) by ring, hss]
        ring
  have hAr : ((S.filter (fun p => f p ≠ 0)).card : ℝ) ≤ 3 * (2 * s + 1) * ((k : ℝ) + 3) := by
    have h := hA
    have h' : ((S.filter (fun p => f p ≠ 0)).card : ℝ) ≤
        3 * (((Nat.sqrt N : ℝ) + 1) * ((k : ℝ) + 3)) := by exact_mod_cast h
    calc _ ≤ 3 * (((Nat.sqrt N : ℝ) + 1) * ((k : ℝ) + 3)) := h'
      _ ≤ 3 * ((2 * s + 1) * ((k : ℝ) + 3)) := by gcongr
      _ = _ := by ring
  have hkr : (4 : ℝ) ≤ k := by exact_mod_cast hk4
  have hK := hK0 k hkK
  change (k : ℝ) * ∑ p ∈ S, f p ≤ (2 ^ k : ℝ)
  calc (k : ℝ) * ∑ p ∈ S, f p
      ≤ k * (((S.filter (fun p => f p ≠ 0)).card : ℝ) * ((k : ℝ) + 2) ^ 3) := by gcongr
    _ ≤ k * ((3 * (2 * s + 1) * ((k : ℝ) + 3)) * ((k : ℝ) + 2) ^ 3) := by gcongr
    _ ≤ k * ((3 * (3 * s) * (2 * (k : ℝ))) * (2 * (k : ℝ)) ^ 3) := by
        gcongr <;> linarith
    _ = (144 * (k : ℝ) ^ 5) * s := by ring
    _ ≤ (288 * (k : ℝ) ^ 5) * s := by
        gcongr; linarith [show (0 : ℝ) ≤ (k : ℝ) ^ 5 by positivity]
    _ ≤ s * s := by gcongr
    _ = 2 ^ k := hss
