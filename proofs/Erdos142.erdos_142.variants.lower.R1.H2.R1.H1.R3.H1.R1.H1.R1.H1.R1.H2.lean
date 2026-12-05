import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R1_H1_R1_H1_R1
import Mathlib

namespace OMA.Loc
open Finset Real
open scoped NNReal BigOperators

/-- integer points strictly between two reals -/
theorem count_interval (N : ℕ) (a b : ℝ) (hab : a ≤ b) :
    (((univ : Finset (Fin N)).filter (fun i => a < (i.val : ℝ) ∧ (i.val : ℝ) < b)).card : ℝ) ≤
      b - a + 1 := by
  classical
  have hinj : ((univ : Finset (Fin N)).filter (fun i => a < (i.val : ℝ) ∧ (i.val : ℝ) < b)).card ≤
      (Finset.Ioo ⌊a⌋ ⌈b⌉).card := by
    refine card_le_card_of_injOn (fun i => (i.val : ℤ)) ?_ ?_
    · intro i hi
      obtain ⟨h1, h2⟩ := (mem_filter.mp (mem_coe.mp hi)).2
      refine mem_coe.mpr (Finset.mem_Ioo.mpr ⟨?_, ?_⟩)
      · rw [Int.floor_lt]; exact_mod_cast h1
      · rw [Int.lt_ceil]; exact_mod_cast h2
    · intro i _ j _ h
      simp only at h
      exact Fin.ext (by exact_mod_cast h)
  have hfl : a - 1 < (⌊a⌋ : ℝ) := Int.sub_one_lt_floor a
  have hce : (⌈b⌉ : ℝ) < b + 1 := Int.ceil_lt_add_one b
  have hcard : ((Finset.Ioo ⌊a⌋ ⌈b⌉).card : ℝ) ≤ b - a + 1 := by
    rw [Int.card_Ioo]
    rcases le_or_gt (⌈b⌉ - ⌊a⌋ - 1) 0 with h | h
    · rw [Int.toNat_of_nonpos h]
      simp
      linarith
    · have e : (((⌈b⌉ - ⌊a⌋ - 1).toNat : ℕ) : ℝ) = ((⌈b⌉ - ⌊a⌋ - 1 : ℤ) : ℝ) := by
        have := Int.toNat_of_nonneg h.le
        exact_mod_cast this
      rw [e]
      push_cast
      linarith
  exact le_trans (by exact_mod_cast hinj) hcard

/-- trapezoid bump on `(0,1/2)` -/
noncomputable def bump (ε : ℝ) (t : ℝ) : ℝ := max 0 (min 1 (min (t / ε) ((1 / 2 - t) / ε)))

theorem bump_nonneg (ε t : ℝ) : 0 ≤ bump ε t := le_max_left _ _

theorem bump_le_one (ε t : ℝ) : bump ε t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem bump_zero_left {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : t ≤ 0) : bump ε t = 0 := by
  unfold bump
  apply max_eq_left
  refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
  exact div_nonpos_of_nonpos_of_nonneg ht hε.le

theorem bump_zero_right {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : 1 / 2 ≤ t) : bump ε t = 0 := by
  unfold bump
  apply max_eq_left
  refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le

theorem bump_one {ε : ℝ} (hε : 0 < ε) {t : ℝ} (h1 : ε ≤ t) (h2 : t ≤ 1 / 2 - ε) : bump ε t = 1 := by
  unfold bump
  have a1 : 1 ≤ t / ε := by rw [le_div_iff₀ hε]; linarith
  have a2 : 1 ≤ (1 / 2 - t) / ε := by rw [le_div_iff₀ hε]; linarith
  rw [min_eq_left (le_min a1 a2)]
  exact max_eq_right zero_le_one

theorem bump_lip {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith ⟨1 / ε, by positivity⟩ (bump ε) := by
  have h1 : LipschitzWith ⟨1 / ε, by positivity⟩ (fun t : ℝ => t / ε) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hε]
    show |s - t| / ε ≤ 1 / ε * |s - t|
    rw [div_eq_mul_inv, one_div, mul_comm]
  have h2 : LipschitzWith ⟨1 / ε, by positivity⟩ (fun t : ℝ => (1 / 2 - t) / ε) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hε]
    show |1 / 2 - s - (1 / 2 - t)| / ε ≤ 1 / ε * |s - t|
    have e : 1 / 2 - s - (1 / 2 - t) = -(s - t) := by ring
    rw [e, abs_neg, div_eq_mul_inv, one_div, mul_comm]
  have h12 : LipschitzWith ⟨1 / ε, by positivity⟩ (fun x : ℝ => min (x / ε) ((1 / 2 - x) / ε)) :=
    (h1.min h2).weaken (max_le le_rfl le_rfl)
  have h3 := h12.const_min 1
  have h4 := h3.const_max 0
  exact h4

set_option maxHeartbeats 1600000 in
theorem localize (N : ℕ) (z : Fin N → ℝ) (q M σ : ℝ) (hN : 0 < N) (hq : 0 ≤ q) (hM : 0 < M)
    (hMq : M ≤ exp q) (hσ : exp (-q) ≤ σ) (hz : ∀ i, |z i| ≤ M) (hmean : σ ≤ 𝔼 i, z i)
    (hNσ : 1 / (N : ℝ) ≤ σ / (100 * M)) :
    ∃ v : ℝ → ℝ, (∃ (c : ℝ) (L : ℝ≥0), (∀ t, 0 ≤ v t ∧ v t ≤ 1) ∧
      (∀ t, v t ≠ 0 → 0 < t ∧ t < 1 ∧ |t - c| < 1 / 4) ∧
      LipschitzWith L v ∧ (L : ℝ) + 2 ≤ exp ((q + 2) ^ 2)) ∧
      exp (-((q + 2) ^ 2)) ≤ 𝔼 i : Fin N, z i * v ((i.val : ℝ) / N) := by
  classical
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hσpos : 0 < σ := lt_of_lt_of_le (exp_pos _) hσ
  -- sums instead of expectations
  have hexp : ∀ g : Fin N → ℝ, (𝔼 i, g i) = (∑ i, g i) / N := by
    intro g
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fin]
  rw [hexp, le_div_iff₀ hNr] at hmean
  have hσM : σ ≤ M := by
    have h1 : ∑ i, z i ≤ ∑ _i : Fin N, M := sum_le_sum fun i _ => (le_abs_self _).trans (hz i)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have : σ * N ≤ N * M := hmean.trans h1
    nlinarith
  set ε := σ / (16 * M) with hε
  have hεpos : 0 < ε := by rw [hε]; positivity
  have hε16 : ε ≤ 1 / 16 := by
    rw [hε, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hεM : ε * M = σ / 16 := by rw [hε]; field_simp
  have hMN : M ≤ σ * N / 100 := by
    rw [div_le_div_iff₀ hNr (by positivity)] at hNσ
    linarith
  -- the two windows
  set v₁ : ℝ → ℝ := bump ε with hv₁
  set v₂ : ℝ → ℝ := fun t => bump ε (t - 1 / 2) with hv₂
  set s : Fin N → ℝ := fun i => v₁ ((i.val : ℝ) / N) + v₂ ((i.val : ℝ) / N) with hs
  have ht01 : ∀ i : Fin N, 0 ≤ (i.val : ℝ) / N ∧ (i.val : ℝ) / N < 1 := by
    intro i
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one hNr]
    exact_mod_cast i.isLt
  have hs01 : ∀ i, 0 ≤ s i ∧ s i ≤ 1 := by
    intro i
    refine ⟨add_nonneg (bump_nonneg _ _) (bump_nonneg _ _), ?_⟩
    simp only [hs, hv₁, hv₂]
    by_cases h : (i.val : ℝ) / N < 1 / 2
    · rw [bump_zero_left hεpos (by linarith : (i.val : ℝ) / N - 1 / 2 ≤ 0), add_zero]
      exact bump_le_one _ _
    · rw [bump_zero_right hεpos (by linarith : 1 / 2 ≤ (i.val : ℝ) / N), zero_add]
      exact bump_le_one _ _
  -- bad indices
  set Z1 := (univ : Finset (Fin N)).filter (fun i => (-1 / 2 : ℝ) < (i.val : ℝ) ∧ (i.val : ℝ) < ε * N)
    with hZ1
  set Z2 := (univ : Finset (Fin N)).filter
    (fun i => (1 / 2 - ε) * N < (i.val : ℝ) ∧ (i.val : ℝ) < (1 / 2 + ε) * N) with hZ2
  set Z3 := (univ : Finset (Fin N)).filter (fun i => (1 - ε) * N < (i.val : ℝ) ∧ (i.val : ℝ) < N)
    with hZ3
  have hgood : ∀ i : Fin N, i ∉ Z1 ∪ (Z2 ∪ Z3) → s i = 1 := by
    intro i hi
    simp only [mem_union, not_or, hZ1, hZ2, hZ3, mem_filter, mem_univ, true_and, not_and, not_lt] at hi
    obtain ⟨h1, h2, h3⟩ := hi
    have hi0 : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
    have hiN : (i.val : ℝ) < N := by exact_mod_cast i.isLt
    have a1 : ε * N ≤ (i.val : ℝ) := h1 (by linarith)
    have a3 : (i.val : ℝ) ≤ (1 - ε) * N := by
      by_contra hcon
      push_neg at hcon
      exact absurd (h3 hcon) (not_le.mpr hiN)
    have b1 : ε ≤ (i.val : ℝ) / N := by rw [le_div_iff₀ hNr]; exact a1
    have b3 : (i.val : ℝ) / N ≤ 1 - ε := by rw [div_le_iff₀ hNr]; exact a3
    simp only [hs, hv₁, hv₂]
    by_cases hc : (i.val : ℝ) ≤ (1 / 2 - ε) * N
    · have b2 : (i.val : ℝ) / N ≤ 1 / 2 - ε := by rw [div_le_iff₀ hNr]; exact hc
      rw [bump_one hεpos b1 b2, bump_zero_left hεpos (by linarith)]
      norm_num
    · push_neg at hc
      have a2 := h2 hc
      have b2 : 1 / 2 + ε ≤ (i.val : ℝ) / N := by rw [le_div_iff₀ hNr]; exact a2
      rw [bump_zero_right hεpos (by linarith : 1 / 2 ≤ (i.val : ℝ) / N),
        bump_one hεpos (by linarith) (by linarith)]
      norm_num
  have hZcard : (((Z1 ∪ (Z2 ∪ Z3)).card : ℕ) : ℝ) ≤ 4 * ε * N + 7 / 2 := by
    have c1 := count_interval N (-1 / 2) (ε * N) (by nlinarith)
    have c2 := count_interval N ((1 / 2 - ε) * N) ((1 / 2 + ε) * N) (by nlinarith)
    have c3 := count_interval N ((1 - ε) * N) N (by nlinarith)
    have u1 : ((Z1 ∪ (Z2 ∪ Z3)).card : ℝ) ≤ (Z1.card : ℝ) + ((Z2.card : ℝ) + (Z3.card : ℝ)) := by
      have h1 := card_union_le Z1 (Z2 ∪ Z3)
      have h2 := card_union_le Z2 Z3
      exact_mod_cast h1.trans (Nat.add_le_add_left h2 _)
    rw [← hZ1] at c1
    rw [← hZ2] at c2
    rw [← hZ3] at c3
    nlinarith
  -- loss estimate
  have hpt : ∀ i : Fin N, z i - M * (if i ∈ Z1 ∪ (Z2 ∪ Z3) then 1 else 0) ≤ z i * s i := by
    intro i
    by_cases hi : i ∈ Z1 ∪ (Z2 ∪ Z3)
    · rw [if_pos hi, mul_one]
      have hz' := abs_le.mp (hz i)
      have hsi := hs01 i
      nlinarith
    · rw [if_neg hi, mul_zero, sub_zero, hgood i hi, mul_one]
  have hsum : σ * N / 2 ≤ ∑ i : Fin N, z i * s i := by
    have h1 : ∑ i : Fin N, (z i - M * (if i ∈ Z1 ∪ (Z2 ∪ Z3) then 1 else 0)) ≤ ∑ i : Fin N, z i * s i :=
      sum_le_sum fun i _ => hpt i
    rw [sum_sub_distrib, ← mul_sum, sum_boole] at h1
    have h2 : (((univ : Finset (Fin N)).filter (fun i => i ∈ Z1 ∪ (Z2 ∪ Z3))).card : ℝ) ≤
        4 * ε * N + 7 / 2 := by
      have e : (univ : Finset (Fin N)).filter (fun i => i ∈ Z1 ∪ (Z2 ∪ Z3)) = Z1 ∪ (Z2 ∪ Z3) := by
        ext i; simp
      rw [e]; exact hZcard
    have h3 : M * (4 * ε * N + 7 / 2) ≤ σ * N / 2 := by
      have : M * (4 * ε * N) = (ε * M) * (4 * N) := by ring
      rw [mul_add, this, hεM]
      nlinarith
    have h4 := mul_le_mul_of_nonneg_left h2 hM.le
    linarith
  have hsplit : ∑ i : Fin N, z i * s i = ∑ i : Fin N, z i * v₁ ((i.val : ℝ) / N) +
      ∑ i : Fin N, z i * v₂ ((i.val : ℝ) / N) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by simp only [hs]; ring
  -- constants
  have hL : (1 / ε : ℝ) + 2 ≤ exp ((q + 2) ^ 2) := by
    have h1 : 1 / ε = 16 * M / σ := by rw [hε]; field_simp
    have h2 : 16 * M / σ ≤ 16 * (exp q * exp q) := by
      rw [div_le_iff₀ hσpos]
      have h3 : exp q * σ ≥ 1 := by
        have : exp q * exp (-q) = 1 := by rw [← exp_add]; simp
        nlinarith [exp_pos q]
      nlinarith [exp_pos q]
    have h4 : exp q * exp q = exp (2 * q) := by rw [← exp_add]; ring_nf
    have h5 : (1 : ℝ) ≤ exp (2 * q) := Real.one_le_exp (by linarith)
    have h6 : (18 : ℝ) ≤ exp 4 := by
      have h7 : (2.5 : ℝ) ≤ exp 1 := by have := Real.exp_one_gt_d9; linarith
      have h8 : exp 4 = exp 1 ^ 4 := by rw [← exp_nat_mul]; norm_num
      rw [h8]
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.5) h7 4
      norm_num at this
      linarith
    have h9 : exp 4 * exp (2 * q) ≤ exp ((q + 2) ^ 2) := by
      rw [← exp_add]
      exact exp_le_exp.mpr (by nlinarith)
    rw [h1]
    nlinarith
  have hsmall : exp (-((q + 2) ^ 2)) ≤ σ / 4 := by
    have h1 : exp (-((q + 2) ^ 2)) ≤ exp (-q - 2) := exp_le_exp.mpr (by nlinarith)
    have h2 : exp (-q - 2) = exp (-q) * exp (-2) := by rw [← exp_add]; ring_nf
    have h3 : exp (-2) ≤ 1 / 4 := by
      rw [exp_neg, one_div]
      apply inv_anti₀ (by norm_num)
      have h7 : (2 : ℝ) ≤ exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
      have h8 : exp 2 = exp 1 ^ 2 := by rw [← exp_nat_mul]; norm_num
      rw [h8]
      nlinarith
    rw [h2] at h1
    nlinarith [exp_pos (-q)]
  -- pick the better window
  by_cases hcase : σ * N / 4 ≤ ∑ i : Fin N, z i * v₁ ((i.val : ℝ) / N)
  · refine ⟨v₁, ⟨1 / 4, ⟨1 / ε, by positivity⟩, fun t => ⟨bump_nonneg _ _, bump_le_one _ _⟩, ?_,
      bump_lip hεpos, hL⟩, ?_⟩
    · intro t ht
      have h1 : 0 < t := by
        by_contra hcon
        exact ht (bump_zero_left hεpos (not_lt.mp hcon))
      have h2 : t < 1 / 2 := by
        by_contra hcon
        exact ht (bump_zero_right hεpos (not_lt.mp hcon))
      refine ⟨h1, by linarith, ?_⟩
      rw [abs_lt]
      constructor <;> linarith
    · rw [hexp, le_div_iff₀ hNr]
      nlinarith
  · push_neg at hcase
    have hcase2 : σ * N / 4 ≤ ∑ i : Fin N, z i * v₂ ((i.val : ℝ) / N) := by linarith
    refine ⟨v₂, ⟨3 / 4, ⟨1 / ε, by positivity⟩, fun t => ⟨bump_nonneg _ _, bump_le_one _ _⟩, ?_, ?_,
      hL⟩, ?_⟩
    · intro t ht
      have h1 : 0 < t - 1 / 2 := by
        by_contra hcon
        exact ht (bump_zero_left hεpos (not_lt.mp hcon))
      have h2 : t - 1 / 2 < 1 / 2 := by
        by_contra hcon
        exact ht (bump_zero_right hεpos (not_lt.mp hcon))
      refine ⟨by linarith, by linarith, ?_⟩
      rw [abs_lt]
      constructor <;> linarith
    · apply LipschitzWith.of_dist_le_mul
      intro a b
      have := (bump_lip hεpos).dist_le_mul (a - 1 / 2) (b - 1 / 2)
      rwa [dist_sub_right] at this
    · rw [hexp, le_div_iff₀ hNr]
      nlinarith

end OMA.Loc

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R1_H1_R1_H1_R1.H2
  intro window
  refine ⟨2, le_rfl, ?_⟩
  intro N z q M σ hN hq hM hMq hσ hz hmean hNσ
  exact OMA.Loc.localize N z q M σ hN hq hM hMq hσ hz hmean hNσ
