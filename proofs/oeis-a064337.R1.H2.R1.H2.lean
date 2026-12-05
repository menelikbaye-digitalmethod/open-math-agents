import OMAReductions.R_oeis_a064337_R1_H2_R1

-- A064337: Chebyshev upper bound for the prime sequence.
-- Credit: @Cameron-Lyons. The prime-counting estimates below are by @mucoucah.

open OMA.S_oeis_a064337

private theorem primeAt_eq_nth (i : ℕ) : primeAt i = Nat.nth Nat.Prime i := by
  induction i with
  | zero => exact Nat.nth_prime_zero_eq_two.symm
  | succ i ih =>
    rw [primeAt, ih]
    let p := Nat.nth Nat.Prime i
    let q := Nat.nth Nat.Prime (i + 1)
    change primeAtLeast (p + 1) = q
    have hpq : p < q := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
    apply le_antisymm (Nat.find_min' (Nat.exists_infinite_primes (p + 1))
      ⟨hpq, Nat.prime_nth_prime (i + 1)⟩)
    by_contra! h
    have hs : p + 1 ≤ primeAtLeast (p + 1) ∧ (primeAtLeast (p + 1)).Prime :=
      Nat.find_spec (Nat.exists_infinite_primes (p + 1))
    have hle : primeAtLeast (p + 1) ≤ p := Nat.le_nth_of_lt_nth_succ h hs.2
    omega

-- The following three Chebyshev estimates are from @mucoucah's reduction
-- Erdos5.erdos_5.variants.pintz.R2.
private lemma log_le_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ Real.sqrt x := by
  have h : 0 < Real.sqrt x / 2 := by positivity
  have heq : Real.log (Real.sqrt x / 2) = Real.log x / 2 - Real.log 2 := by
    rw [Real.log_div (by positivity) (by norm_num), Real.log_sqrt hx.le]
  linarith only [Real.log_le_sub_one_of_pos h, heq, Real.log_two_lt_d9]

private lemma primeCounting_lower {x : ℝ} (hx : 256 ≤ x) :
    x / (4 * Real.log x) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  have hx1 : 1 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos hx1
  have hlogx : Real.log (x + 2) ≤ x / 8 := by
    apply (log_le_sqrt (by linarith : 0 < x + 2)).trans
    apply Real.sqrt_le_iff.2
    refine ⟨by linarith, ?_⟩
    nlinarith only [hx, mul_nonneg (show 0 ≤ x - 256 by linarith) (show 0 ≤ x by linarith)]
  have hmul := mul_le_mul_of_nonneg_left
    (show (1 : ℝ) / 2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
    (show 0 ≤ x - 1 by linarith)
  have hnum : x / 4 ≤ (x - 1) * Real.log 2 - Real.log (x + 2) := by
    linarith only [hmul, hlogx, hx]
  calc
    x / (4 * Real.log x) = (x / 4) / Real.log x := by ring
    _ ≤ ((x - 1) * Real.log 2 - Real.log (x + 2)) / Real.log x :=
      div_le_div_of_nonneg_right hnum hL.le
    _ ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := Chebyshev.pi_ge' hx1

private lemma nth_prime_le_mul_log {n : ℕ} (hn : 256 ≤ n) :
    (Nat.nth Nat.Prime n : ℝ) ≤ 16 * (n : ℝ) * Real.log n := by
  have hnR : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlogn : 1 < Real.log n := by
    rw [Real.lt_log_iff_exp_lt hn0]
    linarith [Real.exp_one_lt_d9]
  set x : ℝ := 16 * (n : ℝ) * Real.log n with hxdef
  have hx256 : 256 ≤ x := by rw [hxdef]; nlinarith
  have hx0 : 0 < x := by linarith
  have h16log : 16 * Real.log n ≤ (n : ℝ) := by
    have hs : Real.log n ≤ Real.sqrt n := log_le_sqrt hn0
    have hsq : 16 * Real.sqrt n ≤ n := by
      have : (16 : ℝ) ≤ Real.sqrt n := by
        rw [Real.le_sqrt (by norm_num) hn0.le]; norm_num; linarith
      nlinarith [Real.mul_self_sqrt hn0.le]
    linarith
  have hxsq : x ≤ (n : ℝ) ^ 2 := by rw [hxdef, sq]; nlinarith
  have hlogx : Real.log x ≤ 2 * Real.log n := by
    have h := Real.log_le_log hx0 hxsq
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have hlogx0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hcnt : (n : ℝ) + 1 ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
    refine le_trans ?_ (primeCounting_lower hx256)
    rw [le_div_iff₀ (by positivity)]
    have : ((n : ℝ) + 1) * (4 * Real.log x) ≤ ((n : ℝ) + 1) * (8 * Real.log n) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [hxdef]
    nlinarith
  have hcntN : n + 1 ≤ Nat.primeCounting ⌊x⌋₊ := by exact_mod_cast hcnt
  have hlt : n < Nat.count Nat.Prime (⌊x⌋₊ + 1) := by
    rw [Nat.primeCounting, Nat.primeCounting'] at hcntN
    omega
  have hnth : Nat.nth Nat.Prime n < ⌊x⌋₊ + 1 := Nat.nth_lt_of_lt_count hlt
  have hle : Nat.nth Nat.Prime n ≤ ⌊x⌋₊ := by omega
  calc
    (Nat.nth Nat.Prime n : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hle
    _ ≤ x := Nat.floor_le hx0.le

private theorem chebyshev_nth_prime_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ℕ, (Nat.nth Nat.Prime i : ℝ) ≤
      C * ((i : ℝ) + 2) * Real.log ((i : ℝ) + 2) := by
  let C : ℝ := max 16 (Nat.nth Nat.Prime 256 : ℝ)
  have hC : 16 ≤ C := le_max_left _ _
  refine ⟨C, by linarith, ?_⟩
  intro i
  have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
  have hlog : Real.log 2 ≤ Real.log ((i : ℝ) + 2) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hhalf : 1 / 2 ≤ Real.log ((i : ℝ) + 2) := by
    linarith [Real.log_two_gt_d9]
  by_cases h : 256 ≤ i
  · have hipos : 0 < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
    have hlogi : 0 ≤ Real.log (i : ℝ) := Real.log_nonneg (by
      exact_mod_cast (show 1 ≤ i by omega))
    apply (nth_prime_le_mul_log h).trans
    exact mul_le_mul (mul_le_mul hC (by linarith) hi (by linarith))
      (Real.log_le_log hipos (by linarith)) hlogi (by positivity)
  · have hp : Nat.nth Nat.Prime i ≤ Nat.nth Nat.Prime 256 :=
      Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega)
    have hpc : (Nat.nth Nat.Prime i : ℝ) ≤ C :=
      (show (Nat.nth Nat.Prime i : ℝ) ≤ Nat.nth Nat.Prime 256 by exact_mod_cast hp).trans
        (le_max_right _ _)
    apply hpc.trans
    rw [mul_assoc]
    apply le_mul_of_one_le_right (by linarith)
    calc
      1 = 2 * (1 / 2 : ℝ) := by norm_num
      _ ≤ ((i : ℝ) + 2) * Real.log ((i : ℝ) + 2) :=
        mul_le_mul (by linarith) hhalf (by norm_num) (by positivity)

theorem OMA.solution : OMA.R_oeis_a064337_R1_H2_R1.H2 := by
  simpa only [OMA.R_oeis_a064337_R1_H2_R1.H2, primeAt_eq_nth] using chebyshev_nth_prime_bound
