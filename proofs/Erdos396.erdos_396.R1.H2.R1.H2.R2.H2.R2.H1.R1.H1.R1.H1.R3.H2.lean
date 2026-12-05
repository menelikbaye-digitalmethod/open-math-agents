import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R3

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R2.H1.R1.H1.R1.H1.R3.H2: hypothesis H2 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R2.H1.R1.H1.R1.H1.R3
-- Credit: @muhuuh

/-!
An integer `t < N + 9` with a prime factor `p > N/4` is `0` or `p * q` with `1 ≤ q ≤ 4` and
`p < N + 9` prime, so there are at most `1 + 4 π(N + 9)` of them, and Chebyshev's bound
`π(x) = O(x / log x)` makes this `o(N)`.
-/

open Finset
open scoped Classical

-- uses: the Chebyshev bound `cheb_bound` from PR #73042 (lefttosolve2/open-math-agents) by mijuny
theorem cheb_bound_ev (A : ℕ) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, A * ((range X).filter Nat.Prime).card ≤ X := by
  have h1 : ∀ᶠ x : ℝ in Filter.atTop,
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (Real.log 4 + 1) * x / Real.log x :=
    Chebyshev.eventually_primeCounting_le one_pos
  have h2 : Filter.Tendsto (fun X : ℕ => (A : ℝ) * (Real.log 4 + 1) / Real.log (X : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h1n : ∀ᶠ X : ℕ in Filter.atTop,
      (Nat.primeCounting ⌊(X : ℝ)⌋₊ : ℝ) ≤ (Real.log 4 + 1) * (X : ℝ) / Real.log (X : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually h1
  have h2n : ∀ᶠ X : ℕ in Filter.atTop,
      (A : ℝ) * (Real.log 4 + 1) / Real.log (X : ℝ) < 1 :=
    h2.eventually (gt_mem_nhds one_pos)
  obtain ⟨X₀, hX₀⟩ :=
    Filter.eventually_atTop.mp (h1n.and (h2n.and (Filter.eventually_ge_atTop 2)))
  refine ⟨X₀, fun X hX => ?_⟩
  obtain ⟨hpi, hsmall, hX2⟩ := hX₀ X hX
  rw [Nat.floor_natCast] at hpi
  have hcard_le : ((range X).filter Nat.Prime).card ≤ Nat.primeCounting X := by
    rw [← Nat.count_eq_card_filter_range]
    exact Nat.monotone_primeCounting' (Nat.le_succ X)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hmul1 : (A : ℝ) * (((range X).filter Nat.Prime).card : ℝ) ≤
      (A : ℝ) * ((Real.log 4 + 1) * (X : ℝ) / Real.log (X : ℝ)) := by
    have hc : (((range X).filter Nat.Prime).card : ℝ) ≤ (Nat.primeCounting X : ℝ) := by
      exact_mod_cast hcard_le
    exact mul_le_mul_of_nonneg_left (hc.trans hpi) (Nat.cast_nonneg A)
  have hmul2 : (A : ℝ) * ((Real.log 4 + 1) * (X : ℝ) / Real.log (X : ℝ)) ≤ (X : ℝ) := by
    rw [show (A : ℝ) * ((Real.log 4 + 1) * (X : ℝ) / Real.log (X : ℝ)) =
      ((A : ℝ) * (Real.log 4 + 1) / Real.log (X : ℝ)) * (X : ℝ) by ring]
    nlinarith [hsmall.le]
  exact_mod_cast hmul1.trans hmul2

/-- The integers below `N + 9` with a prime factor above `N/4` are `0` or a prime times `1..4`. -/
theorem big_prime_multiples_card (N : ℕ) (hN : 32 ≤ N) :
    ((range (N + 9)).filter (fun t => ∃ p : ℕ, p.Prime ∧ N < 4 * p ∧ p ∣ t)).card ≤
      1 + 4 * ((range (N + 9)).filter Nat.Prime).card := by
  have hsub : (range (N + 9)).filter (fun t => ∃ p : ℕ, p.Prime ∧ N < 4 * p ∧ p ∣ t) ⊆
      insert 0 (((range (N + 9)).filter Nat.Prime).biUnion
        (fun p => (Icc 1 4).image (fun q => p * q))) := by
    intro t ht
    obtain ⟨htr, p, hp, h4p, q, rfl⟩ := mem_filter.mp ht
    have htN := mem_range.mp htr
    rcases Nat.eq_zero_or_pos q with hq | hq
    · subst hq
      simp
    apply mem_insert_of_mem
    have hp2 := hp.two_le
    have hpq : p ≤ p * q := Nat.le_mul_of_pos_right p hq
    have hq4 : q ≤ 4 := by
      by_contra h
      have : p * 5 ≤ p * q := Nat.mul_le_mul_left p (by omega)
      omega
    rw [mem_biUnion]
    refine ⟨p, mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩, ?_⟩
    rw [mem_image]
    exact ⟨q, mem_Icc.mpr ⟨hq, hq4⟩, rfl⟩
  have hbu : (((range (N + 9)).filter Nat.Prime).biUnion
        (fun p => (Icc 1 4).image (fun q => p * q))).card ≤
      4 * ((range (N + 9)).filter Nat.Prime).card := by
    calc _ ≤ ∑ p ∈ (range (N + 9)).filter Nat.Prime,
          ((Icc 1 4).image (fun q => p * q)).card := card_biUnion_le
      _ ≤ ∑ _p ∈ (range (N + 9)).filter Nat.Prime, 4 :=
          sum_le_sum (fun p _ => card_image_le.trans (by simp))
      _ = 4 * ((range (N + 9)).filter Nat.Prime).card := by
          rw [sum_const, smul_eq_mul, Nat.mul_comm]
  have h1 := card_le_card hsub
  have h2 := card_insert_le 0 (((range (N + 9)).filter Nat.Prime).biUnion
        (fun p => (Icc 1 4).image (fun q => p * q)))
  omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R3.H2 := by
  intro C hC
  obtain ⟨X₀, hX₀⟩ := cheb_bound_ev (8 * C)
  refine ⟨max (max X₀ 32) (2 * C + 9), fun N hN => ?_⟩
  have hA : max X₀ 32 ≤ N := le_trans (le_max_left _ _) hN
  have hNX : X₀ ≤ N + 9 := by have := le_max_left X₀ 32; omega
  have hN32 : 32 ≤ N := by have := le_max_right X₀ 32; omega
  have hNC : 2 * C + 9 ≤ N := le_trans (le_max_right _ _) hN
  have hcard := big_prime_multiples_card N hN32
  have hpi : 8 * C * ((range (N + 9)).filter Nat.Prime).card ≤ N + 9 := hX₀ (N + 9) hNX
  have e1 : C * (1 + 4 * ((range (N + 9)).filter Nat.Prime).card) =
      C + 4 * (C * ((range (N + 9)).filter Nat.Prime).card) := by ring
  have e2 : 8 * C * ((range (N + 9)).filter Nat.Prime).card =
      8 * (C * ((range (N + 9)).filter Nat.Prime).card) := by ring
  have key : C * (1 + 4 * ((range (N + 9)).filter Nat.Prime).card) ≤ N := by omega
  exact le_trans (Nat.mul_le_mul_left C hcard) key
