import OMAReductions.R_Erdos101_erdos_101_R3_H2_R12
import Mathlib

/-!
# Dyadic degree bucketing for dense four-point line families (`Erdos101.R3.H2.R12.H1`)

Every point `p ∈ T` satisfies `3 * deg_A(p) ≤ |T|` because distinct four-point lines through `p`
have disjoint sets of three other points inside `T \ {p}`. Double counting gives
`∑_{p ∈ T} deg_A(p) = 4 |A| ≥ (2 / s) |T|²`. Removing low-degree vertices (`deg_A(p) < D₀` where
`D₀ = ⌊(1 / (2 s)) |T|⌋`) leaves at least `(3 / (2 s)) |T|²` incidences, which we partition into a
constant number `K(s)` of dyadic degree shells `[2^j D₀, 2^(j+1) D₀)` and apply pigeonhole.
-/

namespace OMA.E101_R3_H2_R12_H1

open EuclideanGeometry Finset
open scoped Classical

private lemma three_mul_deg_le {T : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) {p : ℝ²} (hpT : p ∈ T) :
    3 * (A.filter (fun L => p ∈ L)).card ≤ T.card := by
  let Ap := A.filter (fun L => p ∈ L)
  let pts : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (T.filter (fun q => q ∈ L)).erase p
  have hcard3 : ∀ L ∈ Ap, (pts L).card = 3 := by
    intro L hL
    have hpL : p ∈ L := (Finset.mem_filter.mp hL).2
    have hL4 := hA L (Finset.mem_filter.mp hL).1
    have hcard4 : (T.filter (fun q => q ∈ L)).card = 4 := by
      have heq : ((T.filter (fun q => q ∈ L) : Finset ℝ²) : Set ℝ²) =
          (L : Set ℝ²) ∩ (T : Set ℝ²) := by ext q; simp [and_comm]
      rw [← Set.ncard_coe_finset, heq]
      exact hL4.2
    have h1 : ((T.filter (fun q => q ∈ L)).erase p).card + 1 = (T.filter (fun q => q ∈ L)).card :=
      Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hpT, hpL⟩)
    rw [hcard4] at h1
    dsimp only [pts]
    omega
  have hdisj : (Ap : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pts := by
    intro L1 hL1 L2 hL2 hne
    change Disjoint (pts L1) (pts L2)
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    apply hne
    obtain ⟨hrp, hr1'⟩ := Finset.mem_erase.mp hr1
    obtain ⟨_, hr2'⟩ := Finset.mem_erase.mp hr2
    have hrL1 := (Finset.mem_filter.mp hr1').2
    have hrL2 := (Finset.mem_filter.mp hr2').2
    have hpL1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hL1)).2
    have hpL2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hL2)).2
    obtain ⟨⟨a1, _, b1, _, _, hspan1⟩, _⟩ := hA L1 (Finset.mem_filter.mp (Finset.mem_coe.mp hL1)).1
    obtain ⟨⟨a2, _, b2, _, _, hspan2⟩, _⟩ := hA L2 (Finset.mem_filter.mp (Finset.mem_coe.mp hL2)).1
    have h1 : line[ℝ, r, p] = L1 := by
      rw [← hspan1] at hrL1 hpL1 ⊢; exact affineSpan_pair_eq_of_mem_of_mem_of_ne hrL1 hpL1 hrp
    have h2 : line[ℝ, r, p] = L2 := by
      rw [← hspan2] at hrL2 hpL2 ⊢; exact affineSpan_pair_eq_of_mem_of_mem_of_ne hrL2 hpL2 hrp
    exact h1.symm.trans h2
  have hsub : Ap.biUnion pts ⊆ T := by
    intro r hr
    obtain ⟨L, _, hrL⟩ := Finset.mem_biUnion.mp hr
    exact (Finset.mem_filter.mp (Finset.mem_erase.mp hrL).2).1
  calc
    3 * Ap.card = ∑ _L ∈ Ap, 3 := by simp [mul_comm]
    _ = ∑ L ∈ Ap, (pts L).card := Finset.sum_congr rfl fun L hL => (hcard3 L hL).symm
    _ = (Ap.biUnion pts).card := (Finset.card_biUnion hdisj).symm
    _ ≤ T.card := Finset.card_le_card hsub

theorem dyadic_bucketing : OMA.R_Erdos101_erdos_101_R3_H2_R12.H1 := by
  intro s hs
  set ε : ℝ := 1 / (2 * (s : ℝ))
  have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hε : 0 < ε := by positivity
  set K : ℕ := Nat.clog 2 (⌈1 / ε⌉₊ + 2) + 2
  have hK_pos : 0 < K := by dsimp only [K]; omega
  have hK_posR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  set c : ℝ := min (ε / 2) (ε / (K : ℝ))
  have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
  set N : ℕ := ⌈2 / ε⌉₊ + 4
  refine ⟨c, hc_pos, N, fun T hN _ A hA hdense => ?_⟩
  set deg : ℝ² → ℕ := fun p => (A.filter (fun L => p ∈ L)).card
  have hdeg_ub : ∀ p ∈ T, 3 * deg p ≤ T.card := fun p hp => three_mul_deg_le hA hp
  have hcard4 : ∀ L ∈ A, (T.filter (fun p => p ∈ L)).card = 4 := by
    intro L hL
    have heq : ((T.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) =
        (L : Set ℝ²) ∩ (T : Set ℝ²) := by ext q; simp [and_comm]
    rw [← Set.ncard_coe_finset, heq]
    exact (hA L hL).2
  have hdouble : ∑ p ∈ T, deg p = 4 * A.card := by
    have h1 : ∑ p ∈ T, deg p = ∑ L ∈ A, (T.filter (fun p => p ∈ L)).card := by
      simp_rw [deg, Finset.card_filter]
      exact Finset.sum_comm
    rw [h1, Finset.sum_congr rfl hcard4, Finset.sum_const, smul_eq_mul]
    ring
  have hAcard : ε * (T.card : ℝ) ^ 2 ≤ (A.card : ℝ) := by
    have hdR : (T.card : ℝ) ^ 2 ≤ 2 * (s : ℝ) * (A.card : ℝ) := by exact_mod_cast hdense
    have h2s : (0 : ℝ) < 2 * (s : ℝ) := by positivity
    dsimp only [ε]
    rw [one_div_mul_eq_div, div_le_iff₀ h2s]
    linarith
  set D0 : ℕ := ⌊ε * (T.card : ℝ)⌋₊
  have hTpos : (0 : ℝ) < (T.card : ℝ) := by
    have : 4 ≤ T.card := le_trans (by dsimp only [N]; omega) hN
    exact_mod_cast (by omega : 0 < T.card)
  have hεT_ge2 : (2 : ℝ) ≤ ε * (T.card : ℝ) := by
    have hceil : 2 / ε ≤ (⌈2 / ε⌉₊ : ℝ) := Nat.le_ceil (2 / ε)
    have hle : (⌈2 / ε⌉₊ : ℝ) ≤ (T.card : ℝ) := by
      exact_mod_cast (le_trans (by dsimp only [N]; omega) hN)
    have h2 := (div_le_iff₀ hε).mp (le_trans hceil hle)
    linarith
  have hD0_ge1 : 1 ≤ D0 := Nat.le_floor (by norm_num; linarith)
  have hD0_lo : (ε / 2) * (T.card : ℝ) ≤ (D0 : ℝ) := by
    have h1 : ε * (T.card : ℝ) - 1 < (D0 : ℝ) := Nat.sub_one_lt_floor _
    linarith
  have hD0_hi : (D0 : ℝ) ≤ ε * (T.card : ℝ) := Nat.floor_le (by positivity)
  let B : ℕ → Finset ℝ² := fun j =>
    T.filter (fun p => 2 ^ j * D0 ≤ deg p ∧ deg p < 2 * (2 ^ j * D0))
  let High : Finset ℝ² := T.filter (fun p => D0 ≤ deg p)
  have hHigh_sum : (2 : ℝ) * ε * (T.card : ℝ) ^ 2 ≤ ((∑ p ∈ High, deg p : ℕ) : ℝ) := by
    let Low := T.filter (fun p => ¬ (D0 ≤ deg p))
    have hsplit : ∑ p ∈ High, deg p + ∑ p ∈ Low, deg p = ∑ p ∈ T, deg p := by
      simpa [High, Low] using Finset.sum_filter_add_sum_filter_not T (fun p => D0 ≤ deg p) deg
    have hLow_le : ∑ p ∈ Low, deg p ≤ T.card * D0 := by
      calc ∑ p ∈ Low, deg p ≤ ∑ _p ∈ Low, D0 := Finset.sum_le_sum fun p hp => by
            have := (Finset.mem_filter.mp hp).2; omega
        _ = Low.card * D0 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ T.card * D0 := Nat.mul_le_mul_right D0 (Finset.card_filter_le _ _)
    have hLowR : ((∑ p ∈ Low, deg p : ℕ) : ℝ) ≤ ε * (T.card : ℝ) ^ 2 := by
      have h1 : ((∑ p ∈ Low, deg p : ℕ) : ℝ) ≤ (T.card : ℝ) * (D0 : ℝ) := by exact_mod_cast hLow_le
      nlinarith
    have htotR : ((∑ p ∈ T, deg p : ℕ) : ℝ) = 4 * (A.card : ℝ) := by exact_mod_cast hdouble
    have hsplitR : ((∑ p ∈ High, deg p : ℕ) : ℝ) + ((∑ p ∈ Low, deg p : ℕ) : ℝ) =
        ((∑ p ∈ T, deg p : ℕ) : ℝ) := by exact_mod_cast hsplit
    nlinarith
  have hcover : High ⊆ (Finset.range K).biUnion B := by
    intro p hp
    obtain ⟨hpT, hpD0⟩ := Finset.mem_filter.mp hp
    have hdeg_le : deg p ≤ T.card := by have := hdeg_ub p hpT; omega
    have h2K_gt : T.card < 2 ^ K * D0 := by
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
      have h2 : (T.card : ℝ) < (2 ^ K : ℝ) * (D0 : ℝ) := by
        have hpos_half : (0 : ℝ) < (ε / 2) * (T.card : ℝ) := by positivity
        have hmul : (2 / ε) * ((ε / 2) * (T.card : ℝ)) = (T.card : ℝ) := by
          field_simp [hε.ne']
        calc (T.card : ℝ) = (2 / ε) * ((ε / 2) * (T.card : ℝ)) := hmul.symm
          _ < (2 ^ K : ℝ) * ((ε / 2) * (T.card : ℝ)) := mul_lt_mul_of_pos_right h1 hpos_half
          _ ≤ (2 ^ K : ℝ) * (D0 : ℝ) := mul_le_mul_of_nonneg_left hD0_lo (by positivity)
      exact_mod_cast h2
    set j := Nat.log 2 (deg p / D0)
    have hqdiv_pos : 0 < deg p / D0 := Nat.div_pos hpD0 (by omega)
    have hj_lo : 2 ^ j ≤ deg p / D0 := Nat.pow_log_le_self 2 hqdiv_pos.ne'
    have hj_hi : deg p / D0 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have hlo_mul : 2 ^ j * D0 ≤ deg p := by
      have := Nat.mul_le_mul_right D0 hj_lo
      exact le_trans this (Nat.div_mul_le_self (deg p) D0)
    have hhi_mul : deg p < 2 * (2 ^ j * D0) := by
      have hdiv_lt : deg p / D0 < 2 * 2 ^ j := by simpa [pow_succ, mul_comm] using hj_hi
      have h1 := (Nat.div_lt_iff_lt_mul (by omega : 0 < D0)).mp hdiv_lt
      linarith
    have hj_lt_K : j < K := by
      by_contra hge
      push Not at hge
      have hpow_le : 2 ^ K ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hge
      have hmul_le : 2 ^ K * D0 ≤ 2 ^ j * D0 := Nat.mul_le_mul_right D0 hpow_le
      omega
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt_K,
      Finset.mem_filter.mpr ⟨hpT, hlo_mul, hhi_mul⟩⟩
  have hdisj_B : ((Finset.range K : Finset ℕ) : Set ℕ).PairwiseDisjoint B := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p h1 h2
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
  have hsum_le_bi : ∑ p ∈ High, deg p ≤ ∑ j ∈ Finset.range K, ∑ p ∈ B j, deg p := by
    rw [← Finset.sum_biUnion hdisj_B]
    exact Finset.sum_le_sum_of_subset hcover
  have hex_j : ∃ j ∈ Finset.range K,
      (2 : ℝ) * ε / (K : ℝ) * (T.card : ℝ) ^ 2 ≤ ((∑ p ∈ B j, deg p : ℕ) : ℝ) := by
    by_contra hall
    push Not at hall
    have hr_ne : (Finset.range K).Nonempty := ⟨0, Finset.mem_range.mpr hK_pos⟩
    have hlt : ∑ j ∈ Finset.range K, ((∑ p ∈ B j, deg p : ℕ) : ℝ) <
        ∑ _j ∈ Finset.range K, ((2 : ℝ) * ε / (K : ℝ) * (T.card : ℝ) ^ 2) :=
      Finset.sum_lt_sum_of_nonempty hr_ne hall
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
    have hcancel : (K : ℝ) * ((2 : ℝ) * ε / (K : ℝ) * (T.card : ℝ) ^ 2) =
        2 * ε * (T.card : ℝ) ^ 2 := by field_simp [hK_posR.ne']
    rw [hcancel] at hlt
    have hsumR : ((∑ p ∈ High, deg p : ℕ) : ℝ) ≤
        ∑ j ∈ Finset.range K, ((∑ p ∈ B j, deg p : ℕ) : ℝ) := by
      exact_mod_cast hsum_le_bi
    linarith
  obtain ⟨j, _, hj_sum⟩ := hex_j
  set W := B j
  set D := 2 ^ j * D0
  have hW_ne : W.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : ((∑ p ∈ W, deg p : ℕ) : ℝ) = 0 := by simp [hemp]
    have hpos : (0 : ℝ) < (2 : ℝ) * ε / (K : ℝ) * (T.card : ℝ) ^ 2 := by positivity
    linarith
  have h3D : 3 * D ≤ T.card := by
    obtain ⟨p, hp⟩ := hW_ne
    obtain ⟨hpT, hpD, _⟩ := Finset.mem_filter.mp hp
    have := hdeg_ub p hpT
    omega
  have hsum_ub : ∑ p ∈ W, deg p ≤ W.card * (2 * D) := by
    calc ∑ p ∈ W, deg p ≤ ∑ _p ∈ W, (2 * D) := Finset.sum_le_sum fun p hp =>
          le_of_lt (Finset.mem_filter.mp hp).2.2
      _ = W.card * (2 * D) := by rw [Finset.sum_const, smul_eq_mul]
  have hWD : (ε / (K : ℝ)) * (T.card : ℝ) ^ 2 ≤ (W.card : ℝ) * (D : ℝ) := by
    have h1 : ((∑ p ∈ W, deg p : ℕ) : ℝ) ≤ (W.card : ℝ) * (2 * (D : ℝ)) := by exact_mod_cast hsum_ub
    have h2 : (2 : ℝ) * ε / (K : ℝ) = 2 * (ε / (K : ℝ)) := by ring
    nlinarith
  have hc_le1 : c ≤ ε / 2 := min_le_left _ _
  have hc_le2 : c ≤ ε / (K : ℝ) := min_le_right _ _
  refine ⟨W, D, Finset.filter_subset _ _, ?_, ?_, h3D, ?_, fun p hp => (Finset.mem_filter.mp hp).2⟩
  · have hDle : (D : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast (by omega : D ≤ T.card)
    have hW_ge : c * (T.card : ℝ) ^ 2 ≤ (W.card : ℝ) * (T.card : ℝ) := by
      calc c * (T.card : ℝ) ^ 2 ≤ (ε / (K : ℝ)) * (T.card : ℝ) ^ 2 := by
            nlinarith [sq_nonneg (T.card : ℝ)]
        _ ≤ (W.card : ℝ) * (D : ℝ) := hWD
        _ ≤ (W.card : ℝ) * (T.card : ℝ) := by nlinarith
    nlinarith
  · have hD0leD : (D0 : ℝ) ≤ (D : ℝ) := by
      have : D0 ≤ 2 ^ j * D0 := Nat.le_mul_of_pos_left D0 (pow_pos (by norm_num) j)
      exact_mod_cast this
    nlinarith
  · nlinarith [sq_nonneg (T.card : ℝ)]

end OMA.E101_R3_H2_R12_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R12.H1 :=
  OMA.E101_R3_H2_R12_H1.dyadic_bucketing
