import OMAReductions.R_Erdos101_erdos_101_R8_H2_R2
import Mathlib

/-! Proof of `OMA.R_Erdos101_erdos_101_R8_H2_R2.H1`. -/

namespace OMA.E101_R8_H2_R2_H1

open EuclideanGeometry Finset
open scoped Classical

private def onCirc (u q : ℝ²) : Prop :=
  q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1

private lemma unique_circ_of_two_pts {u₁ u₂ q₁ q₂ : ℝ²}
    (hq1 : q₁ ≠ 0) (hq2 : q₂ ≠ 0) (hne : q₁ ≠ q₂)
    (h11 : onCirc u₁ q₁) (h12 : onCirc u₁ q₂)
    (h21 : onCirc u₂ q₁) (h22 : onCirc u₂ q₂) : u₁ = u₂ := by
  have hq1_sq : 0 < q₁ 0 ^ 2 + q₁ 1 ^ 2 := by
    by_contra h
    have h0 : q₁ 0 ^ 2 + q₁ 1 ^ 2 = 0 := by nlinarith [sq_nonneg (q₁ 0), sq_nonneg (q₁ 1)]
    have hx : q₁ 0 = 0 := by nlinarith [sq_nonneg (q₁ 0), sq_nonneg (q₁ 1)]
    have hy : q₁ 1 = 0 := by nlinarith [sq_nonneg (q₁ 0), sq_nonneg (q₁ 1)]
    apply hq1; ext i; fin_cases i <;> assumption
  have hdet : q₁ 0 * q₂ 1 - q₁ 1 * q₂ 0 ≠ 0 := by
    intro hdet0
    -- q₂ is a scalar multiple of q₁
    set t := (q₁ 0 * q₂ 0 + q₁ 1 * q₂ 1) / (q₁ 0 ^ 2 + q₁ 1 ^ 2)
    have hq2_0 : q₂ 0 = t * q₁ 0 := by
      dsimp only [t]; field_simp [hq1_sq.ne']; linear_combination -q₁ 1 * hdet0
    have hq2_1 : q₂ 1 = t * q₁ 1 := by
      dsimp only [t]; field_simp [hq1_sq.ne']; linear_combination q₁ 0 * hdet0
    have ht_eq : (t ^ 2 - t) * (q₁ 0 ^ 2 + q₁ 1 ^ 2) = 0 := by
      unfold onCirc at h11 h12
      rw [hq2_0, hq2_1] at h12
      linear_combination h12 - t * h11
    have ht01 : t = 0 ∨ t = 1 := by
      have : t ^ 2 - t = 0 := (mul_eq_zero.mp ht_eq).resolve_right hq1_sq.ne'
      rcases mul_eq_zero.mp (show t * (t - 1) = 0 by linarith) with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    rcases ht01 with ht0 | ht1
    · apply hq2; ext i; fin_cases i <;> simp [hq2_0, hq2_1, ht0]
    · apply hne; ext i; fin_cases i <;> simp [hq2_0, hq2_1, ht1]
  have hd1 : (u₁ 0 - u₂ 0) * q₁ 0 + (u₁ 1 - u₂ 1) * q₁ 1 = 0 := by
    unfold onCirc at h11 h21; linarith
  have hd2 : (u₁ 0 - u₂ 0) * q₂ 0 + (u₁ 1 - u₂ 1) * q₂ 1 = 0 := by
    unfold onCirc at h12 h22; linarith
  have hdu0 : (u₁ 0 - u₂ 0) * (q₁ 0 * q₂ 1 - q₁ 1 * q₂ 0) = 0 := by
    linear_combination q₂ 1 * hd1 - q₁ 1 * hd2
  have hdu1 : (u₁ 1 - u₂ 1) * (q₁ 0 * q₂ 1 - q₁ 1 * q₂ 0) = 0 := by
    linear_combination -q₂ 0 * hd1 + q₁ 0 * hd2
  have h0 : u₁ 0 = u₂ 0 := sub_eq_zero.mp ((mul_eq_zero.mp hdu0).resolve_right hdet)
  have h1 : u₁ 1 = u₂ 1 := sub_eq_zero.mp ((mul_eq_zero.mp hdu1).resolve_right hdet)
  ext i; fin_cases i <;> assumption

theorem check_H1 :
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
      ∀ Sstar U : Finset ℝ², N ≤ Sstar.card → (0 : ℝ²) ∉ Sstar →
        (∀ u ∈ U, u ≠ 0 ∧
          (Sstar.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 4) →
        ε * (Sstar.card : ℝ) ^ 2 < (U.card : ℝ) →
        ∃ W : Finset ℝ², ∃ D : ℕ,
          W ⊆ Sstar ∧ c * (Sstar.card : ℝ) ≤ (W.card : ℝ) ∧
          c * (Sstar.card : ℝ) ≤ (D : ℝ) ∧ 3 * D ≤ Sstar.card ∧
          c * (Sstar.card : ℝ) ^ 2 ≤ (W.card : ℝ) * (D : ℝ) ∧
          ∀ q ∈ W,
            D ≤ (U.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card ∧
            (U.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card < 2 * D := by
  intro ε hε
  set K : ℕ := Nat.clog 2 (⌈1 / ε⌉₊ + 2) + 2
  have hK_pos : 0 < K := by dsimp only [K]; omega
  have hK_posR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  set c : ℝ := min (ε / 2) (ε / (K : ℝ))
  have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
  set N : ℕ := ⌈2 / ε⌉₊ + 4
  refine ⟨c, hc_pos, N, fun Sstar U hN h0 hU4 hUcard => ?_⟩
  set deg : ℝ² → ℕ := fun q => (U.filter (fun u => onCirc u q)).card
  have hdeg_ub : ∀ q ∈ Sstar, 3 * deg q ≤ Sstar.card := by
    intro q hq
    have hq0 : q ≠ 0 := fun heq => h0 (heq ▸ hq)
    let Uq := U.filter (fun u => onCirc u q)
    let f : ℝ² → Finset ℝ² := fun u => (Sstar.filter (fun q' => onCirc u q')).erase q
    have hsub : Uq.biUnion f ⊆ Sstar := by
      intro q' hq'
      obtain ⟨u, _, hmem⟩ := Finset.mem_biUnion.mp hq'
      exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase hmem)).1
    have hdisj : (Uq : Set ℝ²).PairwiseDisjoint f := by
      intro u₁ hu₁ u₂ hu₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro q' h1 h2
      have hq'ne : q' ≠ q := (Finset.mem_erase.mp h1).1
      have hq'S : q' ∈ Sstar := (Finset.mem_filter.mp (Finset.mem_of_mem_erase h1)).1
      have hq'0 : q' ≠ 0 := fun heq => h0 (heq ▸ hq'S)
      exact hne (unique_circ_of_two_pts hq0 hq'0 hq'ne.symm
        (Finset.mem_filter.mp hu₁).2 (Finset.mem_filter.mp (Finset.mem_of_mem_erase h1)).2
        (Finset.mem_filter.mp hu₂).2 (Finset.mem_filter.mp (Finset.mem_of_mem_erase h2)).2)
    have hcard_f : ∀ u ∈ Uq, (f u).card = 3 := by
      intro u hu
      have huU : u ∈ U := (Finset.mem_filter.mp hu).1
      have huq : onCirc u q := (Finset.mem_filter.mp hu).2
      have hmem : q ∈ Sstar.filter (fun q' => onCirc u q') := Finset.mem_filter.mpr ⟨hq, huq⟩
      have h1 := Finset.card_erase_add_one hmem
      have h4 : (Sstar.filter (fun q' => onCirc u q')).card = 4 := (hU4 u huU).2
      dsimp only [f]; omega
    have hsum : ∑ u ∈ Uq, (f u).card ≤ Sstar.card := by
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_card hsub
    have hsum3 : ∑ u ∈ Uq, (f u).card = 3 * deg q := by
      rw [Finset.sum_congr rfl hcard_f, Finset.sum_const, smul_eq_mul]
      dsimp only [deg, Uq]; ring
    omega
  have hdouble : ∑ q ∈ Sstar, deg q = 4 * U.card := by
    have h1 : ∑ q ∈ Sstar, deg q = ∑ u ∈ U, (Sstar.filter (fun q => onCirc u q)).card := by
      simp_rw [deg, Finset.card_filter]
      exact Finset.sum_comm
    have h4 : ∀ u ∈ U, (Sstar.filter (fun q => onCirc u q)).card = 4 := fun u hu => (hU4 u hu).2
    rw [h1, Finset.sum_congr rfl h4, Finset.sum_const, smul_eq_mul]
    ring
  set D0 : ℕ := ⌊ε * (Sstar.card : ℝ)⌋₊
  have hSpos : (0 : ℝ) < (Sstar.card : ℝ) := by
    have : 4 ≤ Sstar.card := le_trans (by dsimp only [N]; omega) hN
    exact_mod_cast (by omega : 0 < Sstar.card)
  have hεS_ge2 : (2 : ℝ) ≤ ε * (Sstar.card : ℝ) := by
    have hceil : 2 / ε ≤ (⌈2 / ε⌉₊ : ℝ) := Nat.le_ceil (2 / ε)
    have hle : (⌈2 / ε⌉₊ : ℝ) ≤ (Sstar.card : ℝ) := by
      exact_mod_cast (le_trans (by dsimp only [N]; omega) hN)
    have h1 : 2 / ε ≤ (Sstar.card : ℝ) := le_trans hceil hle
    have h2 := (div_le_iff₀ hε).mp h1
    linarith
  have hD0_ge1 : 1 ≤ D0 := by
    have : ((1 : ℕ) : ℝ) ≤ ε * (Sstar.card : ℝ) := by norm_num; linarith
    exact Nat.le_floor this
  have hD0_lo : (ε / 2) * (Sstar.card : ℝ) ≤ (D0 : ℝ) := by
    have h1 : ε * (Sstar.card : ℝ) - 1 < (D0 : ℝ) := Nat.sub_one_lt_floor _
    linarith
  have hD0_hi : (D0 : ℝ) ≤ ε * (Sstar.card : ℝ) := Nat.floor_le (by positivity)
  let B : ℕ → Finset ℝ² := fun j =>
    Sstar.filter (fun q => 2 ^ j * D0 ≤ deg q ∧ deg q < 2 * (2 ^ j * D0))
  let High : Finset ℝ² := Sstar.filter (fun q => D0 ≤ deg q)
  have hHigh_sum : (2 : ℝ) * ε * (Sstar.card : ℝ) ^ 2 ≤ ((∑ q ∈ High, deg q : ℕ) : ℝ) := by
    let Low := Sstar.filter (fun q => ¬ (D0 ≤ deg q))
    have hsplit : ∑ q ∈ High, deg q + ∑ q ∈ Low, deg q = ∑ q ∈ Sstar, deg q := by
      simpa [High, Low] using Finset.sum_filter_add_sum_filter_not Sstar (fun q => D0 ≤ deg q) deg
    have hLow_le : ∑ q ∈ Low, deg q ≤ Sstar.card * D0 := by
      calc ∑ q ∈ Low, deg q ≤ ∑ _q ∈ Low, D0 := Finset.sum_le_sum fun q hq => by
            have := (Finset.mem_filter.mp hq).2; omega
        _ = Low.card * D0 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ Sstar.card * D0 := Nat.mul_le_mul_right D0 (Finset.card_filter_le _ _)
    have hLowR : ((∑ q ∈ Low, deg q : ℕ) : ℝ) ≤ ε * (Sstar.card : ℝ) ^ 2 := by
      have h1 : ((∑ q ∈ Low, deg q : ℕ) : ℝ) ≤ (Sstar.card : ℝ) * (D0 : ℝ) := by exact_mod_cast hLow_le
      nlinarith
    have htotR : ((∑ q ∈ Sstar, deg q : ℕ) : ℝ) = 4 * (U.card : ℝ) := by exact_mod_cast hdouble
    have hsplitR : ((∑ q ∈ High, deg q : ℕ) : ℝ) + ((∑ q ∈ Low, deg q : ℕ) : ℝ) =
        ((∑ q ∈ Sstar, deg q : ℕ) : ℝ) := by exact_mod_cast hsplit
    nlinarith
  have hcover : High ⊆ (Finset.range K).biUnion B := by
    intro q hq
    obtain ⟨hqS, hqD0⟩ := Finset.mem_filter.mp hq
    have hdeg_le : deg q ≤ Sstar.card := by have := hdeg_ub q hqS; omega
    have h2K_gt : Sstar.card < 2 ^ K * D0 := by
      have hclog : ⌈1 / ε⌉₊ + 2 ≤ 2 ^ Nat.clog 2 (⌈1 / ε⌉₊ + 2) := Nat.le_pow_clog (by norm_num) _
      have h2pow : 2 ^ K = 4 * 2 ^ Nat.clog 2 (⌈1 / ε⌉₊ + 2) := by
        dsimp only [K]; rw [pow_add]; ring
      have hceil1 : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil (1 / ε)
      have h1 : (2 : ℝ) / ε < (2 ^ K : ℝ) := by
        have hclogR : ((⌈1 / ε⌉₊ : ℝ) + 2) ≤ (2 ^ Nat.clog 2 (⌈1 / ε⌉₊ + 2) : ℝ) := by
          exact_mod_cast hclog
        have h2powR : (2 ^ K : ℝ) = 4 * (2 ^ Nat.clog 2 (⌈1 / ε⌉₊ + 2) : ℝ) := by exact_mod_cast h2pow
        have h2div : (2 : ℝ) / ε = 2 * (1 / ε) := by ring
        linarith
      have h2 : (Sstar.card : ℝ) < (2 ^ K : ℝ) * (D0 : ℝ) := by
        have hpos_half : (0 : ℝ) < (ε / 2) * (Sstar.card : ℝ) := by positivity
        have hmul : (2 / ε) * ((ε / 2) * (Sstar.card : ℝ)) = (Sstar.card : ℝ) := by
          field_simp [hε.ne']
        calc (Sstar.card : ℝ) = (2 / ε) * ((ε / 2) * (Sstar.card : ℝ)) := hmul.symm
          _ < (2 ^ K : ℝ) * ((ε / 2) * (Sstar.card : ℝ)) := mul_lt_mul_of_pos_right h1 hpos_half
          _ ≤ (2 ^ K : ℝ) * (D0 : ℝ) := mul_le_mul_of_nonneg_left hD0_lo (by positivity)
      exact_mod_cast h2
    -- find j = Nat.log 2 (deg q / D0)
    set j := Nat.log 2 (deg q / D0)
    have hqdiv_pos : 0 < deg q / D0 := Nat.div_pos hqD0 (by omega)
    have hj_lo : 2 ^ j ≤ deg q / D0 := Nat.pow_log_le_self 2 hqdiv_pos.ne'
    have hj_hi : deg q / D0 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have hlo_mul : 2 ^ j * D0 ≤ deg q := by
      have := Nat.mul_le_mul_right D0 hj_lo
      exact le_trans this (Nat.div_mul_le_self (deg q) D0)
    have hhi_mul : deg q < 2 * (2 ^ j * D0) := by
      have hdiv_lt : deg q / D0 < 2 * 2 ^ j := by simpa [pow_succ, mul_comm] using hj_hi
      have h1 := (Nat.div_lt_iff_lt_mul (by omega : 0 < D0)).mp hdiv_lt
      linarith
    have hj_lt_K : j < K := by
      by_contra hge
      push Not at hge
      have hpow_le : 2 ^ K ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hge
      have hmul_le : 2 ^ K * D0 ≤ 2 ^ j * D0 := Nat.mul_le_mul_right D0 hpow_le
      omega
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt_K,
      Finset.mem_filter.mpr ⟨hqS, hlo_mul, hhi_mul⟩⟩
  have hdisj_B : ((Finset.range K : Finset ℕ) : Set ℕ).PairwiseDisjoint B := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro q h1 h2
    have ⟨_, hl1, hu1⟩ := Finset.mem_filter.mp h1
    have ⟨_, hl2, hu2⟩ := Finset.mem_filter.mp h2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hp : 2 * 2 ^ j₁ ≤ 2 ^ j₂ := by
        rw [mul_comm, ← pow_succ]
        exact Nat.pow_le_pow_right (by norm_num) hlt
      have : 2 * (2 ^ j₁ * D0) ≤ 2 ^ j₂ * D0 := by
        calc 2 * (2 ^ j₁ * D0) = (2 * 2 ^ j₁) * D0 := by ring
          _ ≤ 2 ^ j₂ * D0 := Nat.mul_le_mul_right D0 hp
      omega
    · have hp : 2 * 2 ^ j₂ ≤ 2 ^ j₁ := by
        rw [mul_comm, ← pow_succ]
        exact Nat.pow_le_pow_right (by norm_num) hlt
      have : 2 * (2 ^ j₂ * D0) ≤ 2 ^ j₁ * D0 := by
        calc 2 * (2 ^ j₂ * D0) = (2 * 2 ^ j₂) * D0 := by ring
          _ ≤ 2 ^ j₁ * D0 := Nat.mul_le_mul_right D0 hp
      omega
  have hsum_le_bi : ∑ q ∈ High, deg q ≤ ∑ j ∈ Finset.range K, ∑ q ∈ B j, deg q := by
    rw [← Finset.sum_biUnion hdisj_B]
    exact Finset.sum_le_sum_of_subset hcover
  have hex_j : ∃ j ∈ Finset.range K,
      (2 : ℝ) * ε / (K : ℝ) * (Sstar.card : ℝ) ^ 2 ≤ ((∑ q ∈ B j, deg q : ℕ) : ℝ) := by
    by_contra hall
    push Not at hall
    have hr_ne : (Finset.range K).Nonempty := ⟨0, Finset.mem_range.mpr hK_pos⟩
    have hlt : ∑ j ∈ Finset.range K, ((∑ q ∈ B j, deg q : ℕ) : ℝ) <
        ∑ _j ∈ Finset.range K, ((2 : ℝ) * ε / (K : ℝ) * (Sstar.card : ℝ) ^ 2) :=
      Finset.sum_lt_sum_of_nonempty hr_ne hall
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
    have hcancel : (K : ℝ) * ((2 : ℝ) * ε / (K : ℝ) * (Sstar.card : ℝ) ^ 2) =
        2 * ε * (Sstar.card : ℝ) ^ 2 := by field_simp [hK_posR.ne']
    rw [hcancel] at hlt
    have hsumR : ((∑ q ∈ High, deg q : ℕ) : ℝ) ≤
        ∑ j ∈ Finset.range K, ((∑ q ∈ B j, deg q : ℕ) : ℝ) := by
      exact_mod_cast hsum_le_bi
    linarith
  obtain ⟨j, _, hj_sum⟩ := hex_j
  set W := B j
  set D := 2 ^ j * D0
  have hW_ne : W.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : ((∑ q ∈ W, deg q : ℕ) : ℝ) = 0 := by simp [hemp]
    have hpos : (0 : ℝ) < (2 : ℝ) * ε / (K : ℝ) * (Sstar.card : ℝ) ^ 2 := by positivity
    linarith
  have h3D : 3 * D ≤ Sstar.card := by
    obtain ⟨q, hq⟩ := hW_ne
    obtain ⟨hqS, hqD, _⟩ := Finset.mem_filter.mp hq
    have := hdeg_ub q hqS
    omega
  have hsum_ub : ∑ q ∈ W, deg q ≤ W.card * (2 * D) := by
    calc ∑ q ∈ W, deg q ≤ ∑ _q ∈ W, (2 * D) := Finset.sum_le_sum fun q hq =>
          le_of_lt (Finset.mem_filter.mp hq).2.2
      _ = W.card * (2 * D) := by rw [Finset.sum_const, smul_eq_mul]
  have hWD : (ε / (K : ℝ)) * (Sstar.card : ℝ) ^ 2 ≤ (W.card : ℝ) * (D : ℝ) := by
    have h1 : ((∑ q ∈ W, deg q : ℕ) : ℝ) ≤ (W.card : ℝ) * (2 * (D : ℝ)) := by exact_mod_cast hsum_ub
    have h2 : (2 : ℝ) * ε / (K : ℝ) = 2 * (ε / (K : ℝ)) := by ring
    nlinarith
  have hc_le1 : c ≤ ε / 2 := min_le_left _ _
  have hc_le2 : c ≤ ε / (K : ℝ) := min_le_right _ _
  refine ⟨W, D, Finset.filter_subset _ _, ?_, ?_, h3D, ?_, fun q hq => (Finset.mem_filter.mp hq).2⟩
  · have hDle : (D : ℝ) ≤ (Sstar.card : ℝ) := by exact_mod_cast (by omega : D ≤ Sstar.card)
    have hW_ge : c * (Sstar.card : ℝ) ^ 2 ≤ (W.card : ℝ) * (Sstar.card : ℝ) := by
      calc c * (Sstar.card : ℝ) ^ 2 ≤ (ε / (K : ℝ)) * (Sstar.card : ℝ) ^ 2 := by
            nlinarith [sq_nonneg (Sstar.card : ℝ)]
        _ ≤ (W.card : ℝ) * (D : ℝ) := hWD
        _ ≤ (W.card : ℝ) * (Sstar.card : ℝ) := by nlinarith
    nlinarith
  · have hD0leD : (D0 : ℝ) ≤ (D : ℝ) := by
      have : D0 ≤ 2 ^ j * D0 := Nat.le_mul_of_pos_left D0 (pow_pos (by norm_num) j)
      exact_mod_cast this
    nlinarith
  · nlinarith [sq_nonneg (Sstar.card : ℝ)]

end OMA.E101_R8_H2_R2_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R8_H2_R2.H1 :=
  OMA.E101_R8_H2_R2_H1.check_H1
