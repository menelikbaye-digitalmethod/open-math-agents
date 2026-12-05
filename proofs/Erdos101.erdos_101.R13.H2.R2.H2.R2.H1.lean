import OMAReductions.R_Erdos101_erdos_101_R13_H2_R2_H2_R2
import Mathlib

/-!
# Dyadic Point-Degree Bucketing on Minimum-Degree Polar Systems (`R13.H2.R2.H2.R2.H1`)

Given `ρ > 0` and a finite planar polar incidence system `(U, Q)` with `1 ≤ |U|`,
`ρ * |U| ≤ deg(p)`, and `3 * deg(p) ≤ |U| - 1` for all `p ∈ U`, we partition `U` into a
constant number `K = K(ρ)` of dyadic degree shells `[2^j D0, 2^(j+1) D0)` starting at
`D0 = ⌈ρ * |U|⌉` and apply the pigeonhole principle to extract a linear-size dyadic shell `W ⊆ U`.
-/

open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R13_H2_R2_H2_R2.H1 := by
  intro ρ hρ
  obtain ⟨K0, hK0⟩ := exists_nat_gt (1 / (3 * ρ))
  let K : ℕ := K0 + 1
  have hK_pos : 0 < K := Nat.succ_pos K0
  have hK_posR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  have hK_pow : 1 / (3 * ρ) < (2 : ℝ) ^ K := by
    have hlt : K0 < 2 ^ K :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K0))
    exact hK0.trans (by exact_mod_cast hlt)
  refine ⟨1 / (K : ℝ), by positivity, 1, ?_⟩
  intro U Q hU deg hcap hmin
  have hUpos : 0 < U.card := by omega
  have hUposR : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast hUpos
  have hρUpos : 0 < ρ * (U.card : ℝ) := mul_pos hρ hUposR
  let D0 : ℕ := Nat.ceil (ρ * (U.card : ℝ))
  have hD0_ge : ρ * (U.card : ℝ) ≤ (D0 : ℝ) := Nat.le_ceil _
  have hD0_pos : 0 < D0 := Nat.ceil_pos.mpr hρUpos
  have hD0_le : ∀ p ∈ U, D0 ≤ deg p := fun p hp => Nat.ceil_le.mpr (hmin p hp)
  have hdeg_lt : ∀ p ∈ U, deg p < 2 ^ K * D0 := by
    intro p hp
    have h1 : 1 < (2 : ℝ) ^ K * (3 * ρ) := (div_lt_iff₀ (by positivity : 0 < 3 * ρ)).mp hK_pow
    have h2 : (3 * deg p : ℝ) ≤ (U.card : ℝ) := by
      have hle : 3 * deg p ≤ U.card := (hcap p hp).trans (Nat.sub_le _ _)
      exact_mod_cast hle
    have h3 : (2 : ℝ) ^ K * (ρ * (U.card : ℝ)) ≤ (2 : ℝ) ^ K * (D0 : ℝ) :=
      mul_le_mul_of_nonneg_left hD0_ge (by positivity)
    have h4 : (deg p : ℝ) < (2 : ℝ) ^ K * (D0 : ℝ) := by nlinarith
    exact_mod_cast h4
  let W : ℕ → Finset (EuclideanSpace ℝ (Fin 2)) :=
    fun j => U.filter (fun p => 2 ^ j * D0 ≤ deg p ∧ deg p < 2 ^ (j + 1) * D0)
  have hcov : U ⊆ (Finset.range K).biUnion W := by
    intro p hp
    let q : ℕ := deg p / D0
    have hq_pos : 0 < q := Nat.div_pos (hD0_le p hp) hD0_pos
    let j : ℕ := Nat.log 2 q
    have hlo_q : 2 ^ j ≤ q := Nat.pow_log_le_self 2 (by omega)
    have hhi_q : q < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
    have hlo : 2 ^ j * D0 ≤ deg p :=
      (Nat.mul_le_mul_right D0 hlo_q).trans (Nat.div_mul_le_self (deg p) D0)
    have hhi : deg p < 2 ^ (j + 1) * D0 := by
      have hdm := Nat.div_add_mod (deg p) D0
      have hml := Nat.mod_lt (deg p) hD0_pos
      have hq1 : q + 1 ≤ 2 ^ (j + 1) := hhi_q
      have hmul : (q + 1) * D0 ≤ 2 ^ (j + 1) * D0 := Nat.mul_le_mul_right D0 hq1
      change D0 * q + deg p % D0 = deg p at hdm
      nlinarith
    have hjK : j < K := by
      have hlt_pow : 2 ^ j < 2 ^ K := by
        have hlt_d := hdeg_lt p hp
        nlinarith
      exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt_pow
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjK,
      Finset.mem_filter.mpr ⟨hp, hlo, hhi⟩⟩
  have hsum : U.card ≤ ∑ j ∈ Finset.range K, (W j).card :=
    (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have hex : ∃ j ∈ Finset.range K, U.card ≤ K * (W j).card := by
    by_contra hnone
    push Not at hnone
    have hlt_sum :
        ∑ j ∈ Finset.range K, K * (W j).card < ∑ _j ∈ Finset.range K, U.card :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hnone
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_range, smul_eq_mul] at hlt_sum
    have hge_sum : K * U.card ≤ K * ∑ j ∈ Finset.range K, (W j).card :=
      Nat.mul_le_mul_left K hsum
    omega
  obtain ⟨j, _hj, hjcard⟩ := hex
  let D : ℕ := 2 ^ j * D0
  have hWsub : W j ⊆ U := Finset.filter_subset _ _
  have hWcardR : 1 / (K : ℝ) * (U.card : ℝ) ≤ ((W j).card : ℝ) := by
    have hcardR : (U.card : ℝ) ≤ (K : ℝ) * ((W j).card : ℝ) := by exact_mod_cast hjcard
    rw [one_div_mul_eq_div, div_le_iff₀ hK_posR]
    linarith
  have hDgeR : ρ * (U.card : ℝ) ≤ (D : ℝ) := by
    have hD0_le_D : D0 ≤ D := Nat.le_mul_of_pos_left D0 (Nat.two_pow_pos j)
    exact hD0_ge.trans (by exact_mod_cast hD0_le_D)
  have hWpos : 0 < (W j).card := by
    by_contra h0
    have hz : (W j).card = 0 := by omega
    rw [hz, mul_zero] at hjcard
    omega
  obtain ⟨p0, hp0⟩ := Finset.card_pos.mp hWpos
  have hp0U : p0 ∈ U := (Finset.mem_filter.mp hp0).1
  have hDle_deg0 : D ≤ deg p0 := (Finset.mem_filter.mp hp0).2.1
  have h3D : 3 * D ≤ U.card - 1 := (Nat.mul_le_mul_left 3 hDle_deg0).trans (hcap p0 hp0U)
  have hWD : 1 / (K : ℝ) * ρ * (U.card : ℝ) ^ 2 ≤ ((W j).card : ℝ) * (D : ℝ) := by
    have hmul := mul_le_mul hWcardR hDgeR (by positivity) (by positivity)
    linarith
  refine ⟨W j, D, hWsub, hWcardR, hDgeR, h3D, hWD, ?_⟩
  intro p hp
  have hmem := (Finset.mem_filter.mp hp).2
  refine ⟨hmem.1, ?_⟩
  have hpow : 2 ^ (j + 1) * D0 = 2 * D := by dsimp [D]; ring
  linarith [hmem.2]
