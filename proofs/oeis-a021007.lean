import OMAStatements.S_oeis_a021007
import Mathlib

namespace OMA.A021007P

open OMA.S_oeis_a021007 Filter Asymptotics

/-- `p` starts a twin-prime pair. -/
def tw (p : ℕ) : Prop := p.Prime ∧ (p + 2).Prime

instance : DecidablePred tw := fun p => inferInstanceAs (Decidable (p.Prime ∧ (p + 2).Prime))

theorem tw_mod6 {p : ℕ} (h : tw p) (h5 : 5 ≤ p) : p % 6 = 5 := by
  obtain ⟨hp, hp2⟩ := h
  have h2 : ¬ 2 ∣ p := fun hd => by
    have := hp.eq_one_or_self_of_dvd 2 hd; omega
  have h3 : ¬ 3 ∣ p := fun hd => by
    have := hp.eq_one_or_self_of_dvd 3 hd; omega
  have h3' : ¬ 3 ∣ p + 2 := fun hd => by
    have := hp2.eq_one_or_self_of_dvd 3 hd; omega
  have m2 : p % 2 ≠ 0 := fun h => h2 (Nat.dvd_of_mod_eq_zero h)
  have m3 : p % 3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
  have m3' : (p + 2) % 3 ≠ 0 := fun h => h3' (Nat.dvd_of_mod_eq_zero h)
  clear h2 h3 h3' hp hp2
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 6 ∧ p = 6 * k + r :=
    ⟨p / 6, p % 6, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod p 6).symm⟩
  interval_cases r <;> omega

theorem tw_gap6 {p q : ℕ} (hp : tw p) (hq : tw q) (h5 : 5 ≤ p) (hpq : p ≤ q) :
    (q - p) % 6 = 0 := by
  have h1 := tw_mod6 hp h5
  have h2 := tw_mod6 hq (by omega)
  omega

theorem idx_mono {q q' : ℕ} (h : q ≤ q') : twinIndex q ≤ twinIndex q' := by
  unfold twinIndex
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
  exact ⟨by omega, hx.2⟩

theorem idx_lt {q q' : ℕ} (hq : tw q) (h : q < q') : twinIndex q < twinIndex q' := by
  unfold twinIndex
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨q, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨h, hq⟩
    · simp
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
    exact ⟨by omega, hx.2⟩

theorem consec {pL p : ℕ} (hpL : tw pL) (hp : tw p) (hidx : twinIndex pL + 1 = twinIndex p) :
    pL < p ∧ ∀ q, tw q → pL < q → q < p → False := by
  constructor
  · by_contra hc
    rcases Nat.lt_or_ge p pL with h | h
    · have := idx_lt hp h; omega
    · have : p = pL := by omega
      subst this; omega
  · intro q hq h1 h2
    have := idx_lt hpL h1
    have := idx_lt hq h2
    omega

/-- Algebraic core of the key inequality, in integers. -/
theorem fail_core (A B Q : ℤ) (hA : 0 ≤ A) (hA2 : A ^ 2 ≤ Q) (hQ : 41 ≤ Q) (hB : A + 6 ≤ B) :
    0 ≤ 2 * ((B - A) * Q - A * B) * Q ^ 2 + ((B - A) * Q - A * B) ^ 2 - 2 * (B - A) * Q
      - A ^ 2 - B ^ 2 := by
  set δ := B - A with hδ
  have hδ6 : 6 ≤ δ := by omega
  have h6A : 6 * A ≤ Q := by nlinarith
  have hD : (B - A) * Q - A * B = δ * (Q - A) - A ^ 2 := by rw [hδ]; ring
  have hD1 : δ * Q ≤ 2 * ((B - A) * Q - A * B) := by
    rw [hD]; nlinarith
  have hD0 : 0 ≤ (B - A) * Q - A * B := by nlinarith
  have hB2 : B ^ 2 ≤ 2 * Q + Q * δ + δ ^ 2 := by
    have : B = A + δ := by rw [hδ]; ring
    rw [this]; nlinarith
  have hQ3 : δ * Q ^ 3 ≤ 2 * ((B - A) * Q - A * B) * Q ^ 2 := by
    have := mul_le_mul_of_nonneg_right hD1 (sq_nonneg Q)
    nlinarith
  have hQ4 : δ ^ 2 * Q ^ 2 ≤ 4 * ((B - A) * Q - A * B) ^ 2 := by
    have h1 : 0 ≤ δ * Q := by nlinarith
    nlinarith
  have hδQ : 0 ≤ δ * Q := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left (show (41:ℤ) ≤ Q from hQ) (show 0 ≤ δ * Q from hδQ),
    mul_le_mul_of_nonneg_left (show (41:ℤ) ≤ Q from hQ) (show 0 ≤ δ * Q * Q by positivity)]

/-- The key inequality: a gap that grows by at least `6` after a small gap breaks the condition. -/
theorem fail_ineq (pL a b : ℕ) (h40 : 40 ≤ pL + a) (ha : a ^ 2 ≤ pL + a) (hb : a + 6 ≤ b) :
    ((pL + a) * (pL + a + 2)) ^ 2 ≤ pL * (pL + 2) * ((pL + a + b) * (pL + a + b + 2)) := by
  have key := fail_core (a : ℤ) (b : ℤ) ((pL : ℤ) + a + 1) (by positivity)
    (by push_cast; exact_mod_cast (show a ^ 2 ≤ pL + a + 1 by omega))
    (by push_cast; omega) (by push_cast; omega)
  have e : ((pL : ℤ) * (pL + 2) * ((pL + a + b) * (pL + a + b + 2))) -
      ((pL + a) * (pL + a + 2)) ^ 2 =
      2 * ((b - a) * (pL + a + 1) - a * b) * (pL + a + 1) ^ 2 + ((b - a) * (pL + a + 1) - a * b) ^ 2
        - 2 * (b - a) * (pL + a + 1) - a ^ 2 - b ^ 2 := by ring
  have : (((pL + a) * (pL + a + 2)) ^ 2 : ℤ) ≤ pL * (pL + 2) * ((pL + a + b) * (pL + a + b + 2)) := by
    linarith
  exact_mod_cast this

/-! ## Analytic input from the Hardy–Littlewood hypothesis -/

theorem tw_three : tw 3 := ⟨Nat.prime_three, by norm_num⟩

theorem count_ge_one (n : ℕ) (hn : 3 ≤ n) : 1 ≤ twinPairCount n := by
  unfold twinPairCount
  apply Finset.card_pos.mpr
  exact ⟨3, by simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, tw_three⟩⟩

theorem liTwo_nonneg (n : ℕ) : 0 ≤ liTwo n := by
  unfold liTwo
  apply intervalIntegral.integral_nonneg (le_max_left _ _)
  intro x _
  positivity

theorem liTwo_lb (n : ℕ) (hn : 3 ≤ n) : ((n : ℝ) - 2) / Real.log n ^ 2 ≤ liTwo n := by
  unfold liTwo
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have hmax : max 2 (n : ℝ) = n := max_eq_right hn2
  rw [hmax]
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hcont : ContinuousOn (fun x : ℝ => 1 / Real.log x ^ 2) (Set.uIcc 2 (n : ℝ)) := by
    apply ContinuousOn.div continuousOn_const
    · apply ContinuousOn.pow
      apply Real.continuousOn_log.mono
      intro x hx
      rw [Set.uIcc_of_le hn2] at hx
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith [hx.1]
    · intro x hx
      rw [Set.uIcc_of_le hn2] at hx
      have : 0 < Real.log x := Real.log_pos (by linarith [hx.1])
      positivity
  calc ((n : ℝ) - 2) / Real.log n ^ 2 = ∫ _ in (2 : ℝ)..n, 1 / Real.log n ^ 2 := by
        rw [intervalIntegral.integral_const]; simp only [smul_eq_mul]; ring
    _ ≤ ∫ x in (2 : ℝ)..n, 1 / Real.log x ^ 2 := by
        apply intervalIntegral.integral_mono_on hn2 intervalIntegrable_const
          (hcont.intervalIntegrable)
        intro x hx
        have hx1 : 1 < x := by linarith [hx.1]
        have hl : 0 < Real.log x := Real.log_pos hx1
        have hle : Real.log x ≤ Real.log n := Real.log_le_log (by linarith) hx.2
        apply one_div_le_one_div_of_le (by positivity)
        exact pow_le_pow_left₀ hl.le hle 2

theorem K_pos (h : HardyLittlewoodTwin) : 0 < 2 * twinPrimeConstant := by
  by_contra hK
  push_neg at hK
  have hev := h.isLittleO.def (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  have hn := hN (max N 3) (le_max_left _ _)
  have hu : (1 : ℝ) ≤ twinPairCount (max N 3) := by
    exact_mod_cast count_ge_one (max N 3) (le_max_right _ _)
  have hv : 2 * twinPrimeConstant * liTwo (max N 3) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hK (liTwo_nonneg _)
  simp only [Real.norm_eq_abs, Pi.sub_apply] at hn
  rw [abs_of_nonpos hv, abs_of_pos (by linarith)] at hn
  linarith

theorem count_lb (h : HardyLittlewoodTwin) :
    ∀ᶠ n : ℕ in atTop, twinPrimeConstant * liTwo n ≤ twinPairCount n := by
  have hK := K_pos h
  filter_upwards [h.isLittleO.def (by norm_num : (0 : ℝ) < 1 / 2)] with n hn
  simp only [Real.norm_eq_abs, Pi.sub_apply] at hn
  have hv : 0 ≤ 2 * twinPrimeConstant * liTwo n := mul_nonneg hK.le (liTwo_nonneg n)
  rw [abs_of_nonneg hv] at hn
  have := (abs_le.mp hn).1
  linarith

/-! ## Counting twin primes when all gaps are large -/

theorem sqrt_step (p p' : ℕ) (hpp : p < p') (hd : p' < (p' - p) ^ 2) :
    Nat.sqrt (4 * p) < Nat.sqrt (4 * p') := by
  set d := p' - p with hd_def
  have hp' : p' = p + d := by omega
  set s := Nat.sqrt (4 * p) with hs
  have hs2 : s ^ 2 ≤ 4 * p := Nat.sqrt_le' (4 * p)
  have hsd : s < 2 * d := by
    by_contra hc
    push_neg at hc
    have : (2 * d) ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left hc 2
    nlinarith
  have : (s + 1) ^ 2 ≤ 4 * p' := by nlinarith
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self s) (Nat.le_sqrt'.mpr this)

theorem count_ub (M : ℕ) (H : ∀ p p', tw p → tw p' → M < p → p < p' → p' < (p' - p) ^ 2)
    (n : ℕ) : twinPairCount n ≤ (M + 1) + (Nat.sqrt (4 * n) + 1) := by
  unfold twinPairCount
  have hsplit : ((Finset.range (n + 1)).filter fun p => p.Prime ∧ (p + 2).Prime) ⊆
      (Finset.range (M + 1)) ∪ ((Finset.range (n + 1)).filter fun p => tw p ∧ M < p) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union] at hp ⊢
    by_cases hpm : p ≤ M
    · left; omega
    · right; exact ⟨hp.1, hp.2, by omega⟩
  have hinj : ((Finset.range (n + 1)).filter fun p => tw p ∧ M < p).card ≤
      (Finset.range (Nat.sqrt (4 * n) + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun p => Nat.sqrt (4 * p))
    · intro p hp
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq, Finset.coe_range,
        Set.mem_Iio] at hp ⊢
      exact Nat.lt_succ_of_le (Nat.sqrt_le_sqrt (by omega))
    · intro p hp p' hp' heq
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hp hp'
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have := sqrt_step p p' hlt (H p p' hp.2.1 hp'.2.1 hp.2.2 hlt)
        simp only at heq; omega
      · have := sqrt_step p' p hlt (H p' p hp'.2.1 hp.2.1 hp'.2.2 hlt)
        simp only at heq; omega
  calc _ ≤ _ := Finset.card_le_card hsplit
    _ ≤ (Finset.range (M + 1)).card +
        ((Finset.range (n + 1)).filter fun p => tw p ∧ M < p).card := Finset.card_union_le _ _
    _ ≤ (M + 1) + (Nat.sqrt (4 * n) + 1) := by
        rw [Finset.card_range]
        rw [Finset.card_range] at hinj
        omega

theorem small_gap (h : HardyLittlewoodTwin) (M : ℕ) :
    ∃ p p', tw p ∧ tw p' ∧ M < p ∧ p < p' ∧ (p' - p) ^ 2 ≤ p' := by
  by_contra hcon
  push_neg at hcon
  have H : ∀ p p', tw p → tw p' → M < p → p < p' → p' < (p' - p) ^ 2 := by
    intro p p' hp hp' h1 h2; exact hcon p p' hp hp' h1 h2
  have hC : 0 < twinPrimeConstant := by have := K_pos h; linarith
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp (count_lb h)
  obtain ⟨N1, hN1⟩ := exists_nat_gt ((256 + 128 * ((M : ℝ) + 2)) / twinPrimeConstant)
  set N := max (max N0 2) N1 with hN
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
  have hNN0 : N0 ≤ N ^ 8 :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (Nat.le_self_pow (by norm_num) N)
  have hNN1 : (N1 : ℝ) ≤ N := by exact_mod_cast le_max_right _ _
  have h1 := hN0 (N ^ 8) hNN0
  have h2 := count_ub M H (N ^ 8)
  have hsq : Nat.sqrt (4 * N ^ 8) = 2 * N ^ 4 := by
    rw [show 4 * N ^ 8 = (2 * N ^ 4) * (2 * N ^ 4) by ring]; exact Nat.sqrt_eq _
  rw [hsq] at h2
  have hN8 : 3 ≤ N ^ 8 := by
    have := Nat.pow_le_pow_left hN2 8; omega
  have h3 := liTwo_lb (N ^ 8) hN8
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hlogN : Real.log N ≤ N := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hlogpos : 0 < Real.log N := Real.log_pos (by linarith)
  have hlog8 : Real.log ((N ^ 8 : ℕ) : ℝ) = 8 * Real.log N := by
    push_cast; rw [Real.log_pow]; ring
  have hlog2 : Real.log ((N ^ 8 : ℕ) : ℝ) ^ 2 ≤ 64 * (N : ℝ) ^ 2 := by
    rw [hlog8]; nlinarith
  have hlogpos8 : 0 < Real.log ((N ^ 8 : ℕ) : ℝ) ^ 2 := by rw [hlog8]; positivity
  have hnum : (0 : ℝ) ≤ ((N ^ 8 : ℕ) : ℝ) - 2 := by
    have : (3 : ℝ) ≤ ((N ^ 8 : ℕ) : ℝ) := by exact_mod_cast hN8
    linarith
  have h4 : (((N ^ 8 : ℕ) : ℝ) - 2) / (64 * (N : ℝ) ^ 2) ≤ liTwo (N ^ 8) :=
    le_trans (div_le_div_of_nonneg_left hnum hlogpos8 hlog2) h3
  have hcnt : (twinPairCount (N ^ 8) : ℝ) ≤ (M : ℝ) + 1 + (2 * (N : ℝ) ^ 4 + 1) := by
    exact_mod_cast h2
  have h5 : twinPrimeConstant * ((((N ^ 8 : ℕ) : ℝ) - 2) / (64 * (N : ℝ) ^ 2)) ≤
      (M : ℝ) + 2 + 2 * (N : ℝ) ^ 4 := by
    have := mul_le_mul_of_nonneg_left h4 hC.le
    linarith
  have hpos64 : (0 : ℝ) < 64 * (N : ℝ) ^ 2 := by positivity
  rw [mul_div_assoc', div_le_iff₀ hpos64] at h5
  push_cast at h5
  have hCN : 256 + 128 * ((M : ℝ) + 2) < twinPrimeConstant * N := by
    have := (div_lt_iff₀ hC).mp hN1
    nlinarith
  have hN7 : (N : ℝ) ^ 6 ≤ (N : ℝ) ^ 7 := by
    have : (1 : ℝ) ≤ N := by linarith
    exact pow_le_pow_right₀ this (by norm_num)
  have hN2' : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 7 := by
    have : (1 : ℝ) ≤ N := by linarith
    exact pow_le_pow_right₀ this (by norm_num)
  have hN8r : (2 : ℝ) * 2 ≤ (N : ℝ) ^ 8 := by
    have : (2 : ℝ) ^ 8 ≤ (N : ℝ) ^ 8 := pow_le_pow_left₀ (by norm_num) hNr 8
    linarith
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hN7pos : (0 : ℝ) ≤ (N : ℝ) ^ 7 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hCN.le hN7pos]

/-- The twin-prime neighbours at distance one given by `IsA021007`. -/
theorem neighbours {p : ℕ} (hp : tw p) (h5 : 5 ≤ p) (hA : IsA021007 (p + 2)) :
    ∃ pL pR, tw pL ∧ tw pR ∧ pL < p ∧ p < pR ∧ (∀ q, tw q → pL < q → q < p → False) ∧
      (∀ q, tw q → p < q → q < pR → False) ∧
      pL * (pL + 2) * (pR * (pR + 2)) < (p * (p + 2)) ^ 2 := by
  obtain ⟨p1, hp1, hp12, heq, hall⟩ := hA
  have hp1p : p1 = p := by omega
  subst hp1p
  have hidx : 1 ≤ twinIndex p1 := by
    have := idx_lt tw_three (show 3 < p1 by omega); omega
  obtain ⟨pL, pR, hL1, hL2, hLi, hR1, hR2, hRi, hineq⟩ := hall 1 (by norm_num) hidx
  have hL : tw pL := ⟨hL1, hL2⟩
  have hR : tw pR := ⟨hR1, hR2⟩
  obtain ⟨h1, h2⟩ := consec hL ⟨hp1, hp12⟩ (by omega)
  obtain ⟨h3, h4⟩ := consec ⟨hp1, hp12⟩ hR (by omega)
  exact ⟨pL, pR, hL, hR, h1, h3, h2, h4, hineq⟩

theorem step {M0 : ℕ} (hgood : ∀ p, tw p → M0 < p → IsA021007 (p + 2))
    {p W : ℕ} (hp : tw p) (hW : tw W) (hWp : W < p) (hM : max M0 40 < p)
    (hsq : (p - W) ^ 2 ≤ p) :
    ∃ pR, tw pR ∧ p < pR ∧ (∀ q, tw q → p < q → q < pR → False) ∧ pR - p ≤ p - W := by
  obtain ⟨pL, pR, hL, hR, hLp, hpR, hbL, hbR, hineq⟩ :=
    neighbours hp (by omega) (hgood p hp (by omega))
  refine ⟨pR, hR, hpR, hbR, ?_⟩
  have hWL : W ≤ pL := by
    by_contra hc
    push_neg at hc
    exact hbL W hW hc hWp
  have ha : (p - pL) ^ 2 ≤ p := le_trans (Nat.pow_le_pow_left (by omega) 2) hsq
  have hpL5 : 5 ≤ pL := by
    by_contra hc
    push_neg at hc
    have h1 : p - 4 ≤ p - pL := by omega
    have h2 : (p - 4) ^ 2 ≤ p := le_trans (Nat.pow_le_pow_left h1 2) ha
    obtain ⟨x, hx⟩ : ∃ x, p = x + 4 := ⟨p - 4, by omega⟩
    rw [hx, Nat.add_sub_cancel] at h2
    have h3 : 37 ≤ x := by omega
    nlinarith
  by_contra hc
  push_neg at hc
  have g1 := tw_gap6 hL hp hpL5 hLp.le
  have g2 := tw_gap6 hp hR (by omega) hpR.le
  have hb : (p - pL) + 6 ≤ pR - p := by omega
  have key := fail_ineq pL (p - pL) (pR - p) (by omega) (by rw [show pL + (p - pL) = p by omega]; exact ha) hb
  rw [show pL + (p - pL) = p by omega, show p + (pR - p) = pR by omega] at key
  omega

theorem solved : HardyLittlewoodTwin →
    {p : ℕ | p.Prime ∧ (p + 2).Prime ∧ ¬ IsA021007 (p + 2)}.Infinite := by
  intro h
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨M0, hM0⟩ := hfin.bddAbove
  have hgood : ∀ p, tw p → M0 < p → IsA021007 (p + 2) := by
    intro p hp hpM
    by_contra hn
    have := hM0 (show p ∈ {p : ℕ | p.Prime ∧ (p + 2).Prime ∧ ¬ IsA021007 (p + 2)} from
      ⟨hp.1, hp.2, hn⟩)
    omega
  obtain ⟨q0, p0, hq0, hp0, hMq, hqp, hgap⟩ := small_gap h (max M0 40)
  -- the next twin prime
  have hnext : ∀ p W, tw p → tw W → W < p → max M0 40 < p → (p - W) ^ 2 ≤ p →
      ∃ q, p < q ∧ tw q := by
    intro p W hp hW hWp hM hsq
    obtain ⟨pR, hR, hpR, _, _⟩ := step hgood hp hW hWp hM hsq
    exact ⟨pR, hpR, hR⟩
  classical
  let nxt : ℕ → ℕ := fun p => if hh : ∃ q, p < q ∧ tw q then Nat.find hh else p
  have hnxt : ∀ p W, tw p → tw W → W < p → max M0 40 < p → (p - W) ^ 2 ≤ p →
      tw (nxt p) ∧ p < nxt p ∧ (∀ q, tw q → p < q → q < nxt p → False) ∧ nxt p - p ≤ p - W := by
    intro p W hp hW hWp hM hsq
    obtain ⟨pR, hR, hpR, hbR, hle⟩ := step hgood hp hW hWp hM hsq
    have hh : ∃ q, p < q ∧ tw q := ⟨pR, hpR, hR⟩
    have hval : nxt p = Nat.find hh := by simp only [nxt, dif_pos hh]
    have hspec := Nat.find_spec hh
    have hmin : Nat.find hh ≤ pR := Nat.find_min' hh ⟨hpR, hR⟩
    have heq : Nat.find hh = pR := by
      by_contra hne
      exact hbR (Nat.find hh) hspec.2 hspec.1 (lt_of_le_of_ne hmin hne)
    rw [hval, heq]
    exact ⟨hR, hpR, hbR, hle⟩
  set P : ℕ → ℕ := fun k => nxt^[k] p0 with hP
  have hPs : ∀ k, P (k + 1) = nxt (P k) := by
    intro k; simp only [hP]; rw [Function.iterate_succ_apply']
  -- invariant
  have inv : ∀ k, tw (P k) ∧ max M0 40 < P k ∧ ∃ W, tw W ∧ W < P k ∧ (P k - W) ^ 2 ≤ P k := by
    intro k
    induction k with
    | zero => exact ⟨hp0, by simp [hP]; omega, q0, hq0, hqp, hgap⟩
    | succ k ih =>
      obtain ⟨hk, hkM, W, hW, hWk, hsq⟩ := ih
      obtain ⟨h1, h2, _, h4⟩ := hnxt (P k) W hk hW hWk hkM hsq
      rw [hPs]
      refine ⟨h1, by omega, P k, hk, h2, ?_⟩
      have : (nxt (P k) - P k) ^ 2 ≤ (P k - W) ^ 2 := Nat.pow_le_pow_left h4 2
      omega
  -- gaps are non-increasing
  have hlt : ∀ k, P k < P (k + 1) := by
    intro k
    obtain ⟨hk, hkM, W, hW, hWk, hsq⟩ := inv k
    rw [hPs]; exact (hnxt (P k) W hk hW hWk hkM hsq).2.1
  have hanti : ∀ k, P (k + 2) - P (k + 1) ≤ P (k + 1) - P k := by
    intro k
    obtain ⟨hk1, hk1M, -, -, -, -⟩ := inv (k + 1)
    obtain ⟨hk, hkM, W, hW, hWk, hsq⟩ := inv k
    have hsq1 : (P (k + 1) - P k) ^ 2 ≤ P (k + 1) := by
      have h4 := (hnxt (P k) W hk hW hWk hkM hsq).2.2.2
      rw [← hPs] at h4
      have : (P (k + 1) - P k) ^ 2 ≤ (P k - W) ^ 2 := Nat.pow_le_pow_left h4 2
      have := hlt k
      omega
    have := (hnxt (P (k + 1)) (P k) hk1 hk (hlt k) hk1M hsq1).2.2.2
    rw [← hPs] at this
    exact this
  -- the gaps stabilise
  set g : ℕ → ℕ := fun k => P (k + 1) - P k with hg
  have hgex : ∃ v, ∃ k, g k = v := ⟨g 0, 0, rfl⟩
  obtain ⟨K, hK⟩ := Nat.find_spec hgex
  have hanti' : ∀ k, g (k + 1) ≤ g k := fun k => hanti k
  have hganti : ∀ j, g (K + j) ≤ g K := by
    intro j
    induction j with
    | zero => simp
    | succ j ihj => exact le_trans (hanti' (K + j)) ihj
  have hgconst : ∀ j, g (K + j) = g K := by
    intro j
    apply le_antisymm (hganti j)
    rw [hK]
    exact Nat.find_min' hgex ⟨K + j, rfl⟩
  have hAP : ∀ j, P (K + j) = P K + j * g K := by
    intro j
    induction j with
    | zero => simp
    | succ j ihj =>
      have h1 : P (K + j + 1) - P (K + j) = g K := hgconst j
      have h2 := hlt (K + j)
      show P (K + j + 1) = P K + (j + 1) * g K
      rw [Nat.add_mul, one_mul, ← add_assoc, ← ihj]
      omega
  -- a term of the progression is composite
  obtain ⟨hKt, hKM, -⟩ := inv (K + P K)
  have hcomp := hAP (P K)
  have hv : 1 ≤ g K := by simp only [hg]; have := hlt K; omega
  have hPK : 2 ≤ P K := by have := (inv K).2.1; omega
  rw [show P K + P K * g K = P K * (1 + g K) by ring] at hcomp
  rw [hcomp] at hKt
  exact Nat.not_prime_mul (by omega) (by omega) hKt.1

end OMA.A021007P

theorem OMA.solution : type_of% @OMA.S_oeis_a021007.main := OMA.A021007P.solved
