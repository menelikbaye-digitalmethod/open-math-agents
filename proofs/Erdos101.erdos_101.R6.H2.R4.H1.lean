import OMAReductions.R_Erdos101_erdos_101_R6_H2_R4
import Mathlib

-- Step Erdos101.erdos_101.R6.H2.R4.H1: hypothesis H1 of reduction Erdos101.erdos_101.R6.H2.R4
-- Credit: @futurum-dev
-- Uses dual_star_degree_bound of the reduction file.

/-! Dyadic pigeonhole on the degrees deg(a) = |{q in Q : a incident to q}|. With n = |A| and m = ceil(eta n) every
degree lies in [m, n / 3], hence in a dyadic window [m 2^j, m 2^(j+1)) with 2^j <= 1 / (3 eta), so j <= K = ceil(1 / eta).
One of the K + 1 windows contains at least n / (K + 1) points of A (integer division), which is at least
n / (2 (K + 1)) once n >= K + 1. Take B that window, D = m 2^j and c = min(1, eta) / (2 (K + 1)). -/

open EuclideanGeometry in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R4.H1 := by
  intro η hη
  have hk1 : (0 : ℝ) < 2 * ((⌈1 / η⌉₊ : ℝ) + 1) := by positivity
  refine ⟨min 1 η / (2 * ((⌈1 / η⌉₊ : ℝ) + 1)), div_pos (lt_min one_pos hη) hk1, ⌈1 / η⌉₊ + 1, ?_⟩
  intro A Q hN h4 hQ4 hdeg hQ
  have hnpos : 0 < A.card := by omega
  have hnposR : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hnpos
  have hm1 : η * (A.card : ℝ) ≤ (⌈η * (A.card : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  have hmpos : 0 < ⌈η * (A.card : ℝ)⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hlow : ∀ a ∈ A, ⌈η * (A.card : ℝ)⌉₊ ≤ (Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card :=
    fun a ha => Nat.ceil_le.mpr (hdeg a ha)
  have hup : ∀ a ∈ A, 3 * (Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card ≤ A.card - 1 :=
    fun a ha => OMA.R_Erdos101_erdos_101_R6_H2_R4.dual_star_degree_bound hQ4 ha
  -- the dyadic window of a point
  have hwin : ∀ a ∈ A,
      ⌈η * (A.card : ℝ)⌉₊ * 2 ^ Nat.log 2 ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card /
          ⌈η * (A.card : ℝ)⌉₊) ≤ (Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card ∧
      (Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card <
        2 * (⌈η * (A.card : ℝ)⌉₊ * 2 ^ Nat.log 2 ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card /
          ⌈η * (A.card : ℝ)⌉₊)) := by
    intro a ha
    have ht : (Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card / ⌈η * (A.card : ℝ)⌉₊ ≠ 0 :=
      (Nat.div_pos (hlow a ha) hmpos).ne'
    have e1 := Nat.pow_log_le_self 2 ht
    have e2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2)
      ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card / ⌈η * (A.card : ℝ)⌉₊)
    have e3 := Nat.div_mul_le_self (Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card
      ⌈η * (A.card : ℝ)⌉₊
    have e4 := Nat.lt_mul_div_succ (Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card hmpos
    constructor
    · calc ⌈η * (A.card : ℝ)⌉₊ * 2 ^ Nat.log 2 ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card /
            ⌈η * (A.card : ℝ)⌉₊)
          ≤ ⌈η * (A.card : ℝ)⌉₊ * ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card /
            ⌈η * (A.card : ℝ)⌉₊) := Nat.mul_le_mul_left _ e1
        _ ≤ _ := by rw [mul_comm]; exact e3
    · calc (Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card
          < ⌈η * (A.card : ℝ)⌉₊ * ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card /
            ⌈η * (A.card : ℝ)⌉₊ + 1) := e4
        _ ≤ ⌈η * (A.card : ℝ)⌉₊ * 2 ^ (Nat.log 2 ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card /
            ⌈η * (A.card : ℝ)⌉₊) + 1) := Nat.mul_le_mul_left _ e2
        _ = _ := by rw [pow_succ]; ring
  have hmaps : ∀ a ∈ A, Nat.log 2 ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card /
      ⌈η * (A.card : ℝ)⌉₊) ∈ Finset.range (⌈1 / η⌉₊ + 1) := by
    intro a ha
    have w := (hwin a ha).1
    have u := hup a ha
    have wR : (⌈η * (A.card : ℝ)⌉₊ : ℝ) * (2 : ℝ) ^ Nat.log 2
        ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card / ⌈η * (A.card : ℝ)⌉₊) ≤
        ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card : ℝ) := by exact_mod_cast w
    have uR : ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card : ℝ) ≤ (A.card : ℝ) := by
      have : (Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card ≤ A.card := by omega
      exact_mod_cast this
    have hp : (0 : ℝ) ≤ (2 : ℝ) ^ Nat.log 2
        ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card / ⌈η * (A.card : ℝ)⌉₊) := by positivity
    have h1 : (2 : ℝ) ^ Nat.log 2 ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card /
        ⌈η * (A.card : ℝ)⌉₊) * η * (A.card : ℝ) ≤ 1 * (A.card : ℝ) := by
      have := mul_le_mul_of_nonneg_right hm1 hp
      nlinarith
    have h2 : (2 : ℝ) ^ Nat.log 2 ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card /
        ⌈η * (A.card : ℝ)⌉₊) * η ≤ 1 := le_of_mul_le_mul_right h1 hnposR
    have h3 : (2 : ℝ) ^ Nat.log 2 ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card /
        ⌈η * (A.card : ℝ)⌉₊) ≤ 1 / η := (le_div_iff₀ hη).mpr h2
    have h4' : (2 : ℝ) ^ Nat.log 2 ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card /
        ⌈η * (A.card : ℝ)⌉₊) ≤ (⌈1 / η⌉₊ : ℝ) := h3.trans (Nat.le_ceil _)
    have h5 : 2 ^ Nat.log 2 ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card /
        ⌈η * (A.card : ℝ)⌉₊) ≤ ⌈1 / η⌉₊ := by exact_mod_cast h4'
    have h6 := Nat.lt_two_pow_self (n := Nat.log 2
      ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card / ⌈η * (A.card : ℝ)⌉₊))
    exact Finset.mem_range.mpr (by omega)
  obtain ⟨j0, -, hB⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to hmaps
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    (n := A.card / (⌈1 / η⌉₊ + 1)) (by rw [Finset.card_range]; exact Nat.mul_div_le _ _)
  have hq1 : 1 ≤ A.card / (⌈1 / η⌉₊ + 1) := Nat.div_pos hN (Nat.succ_pos _)
  have hlt := Nat.lt_mul_div_succ A.card (Nat.succ_pos ⌈1 / η⌉₊)
  have hBR : (A.card : ℝ) / (2 * ((⌈1 / η⌉₊ : ℝ) + 1)) ≤
      ((A.filter (fun a => Nat.log 2 ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card /
        ⌈η * (A.card : ℝ)⌉₊) = j0)).card : ℝ) := by
    have hq1R : (1 : ℝ) ≤ ((A.card / (⌈1 / η⌉₊ + 1) : ℕ) : ℝ) := by exact_mod_cast hq1
    have hltR : (A.card : ℝ) < ((⌈1 / η⌉₊ : ℝ) + 1) * (((A.card / (⌈1 / η⌉₊ + 1) : ℕ) : ℝ) + 1) := by
      exact_mod_cast hlt
    have hBR' : ((A.card / (⌈1 / η⌉₊ + 1) : ℕ) : ℝ) ≤
        ((A.filter (fun a => Nat.log 2 ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card /
          ⌈η * (A.card : ℝ)⌉₊) = j0)).card : ℝ) := by exact_mod_cast hB
    rw [div_le_iff₀ hk1]
    have hK : (0 : ℝ) ≤ (⌈1 / η⌉₊ : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hBpos : 0 < (A.filter (fun a => Nat.log 2 ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card /
        ⌈η * (A.card : ℝ)⌉₊) = j0)).card := lt_of_lt_of_le hq1 hB
  have hDR : η * (A.card : ℝ) ≤ ((⌈η * (A.card : ℝ)⌉₊ * 2 ^ j0 : ℕ) : ℝ) := by
    have : ⌈η * (A.card : ℝ)⌉₊ ≤ ⌈η * (A.card : ℝ)⌉₊ * 2 ^ j0 :=
      Nat.le_mul_of_pos_right _ (by positivity)
    have hR : (⌈η * (A.card : ℝ)⌉₊ : ℝ) ≤ ((⌈η * (A.card : ℝ)⌉₊ * 2 ^ j0 : ℕ) : ℝ) := by
      exact_mod_cast this
    linarith
  have hc1 : min 1 η / (2 * ((⌈1 / η⌉₊ : ℝ) + 1)) ≤ 1 / (2 * ((⌈1 / η⌉₊ : ℝ) + 1)) :=
    div_le_div_of_nonneg_right (min_le_left _ _) hk1.le
  have hc2 : min 1 η / (2 * ((⌈1 / η⌉₊ : ℝ) + 1)) ≤ η / (2 * ((⌈1 / η⌉₊ : ℝ) + 1)) :=
    div_le_div_of_nonneg_right (min_le_right _ _) hk1.le
  refine ⟨A.filter (fun a => Nat.log 2 ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card /
        ⌈η * (A.card : ℝ)⌉₊) = j0), ⌈η * (A.card : ℝ)⌉₊ * 2 ^ j0, Finset.filter_subset _ _, ?_, hDR,
    ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right hc1 hnposR.le
    have e : 1 / (2 * ((⌈1 / η⌉₊ : ℝ) + 1)) * (A.card : ℝ) =
        (A.card : ℝ) / (2 * ((⌈1 / η⌉₊ : ℝ) + 1)) := by ring
    linarith
  · obtain ⟨a, ha⟩ := Finset.card_pos.mp hBpos
    obtain ⟨haA, hj⟩ := Finset.mem_filter.mp ha
    have w := (hwin a haA).1
    rw [hj] at w
    have u := hup a haA
    omega
  · have h1 := mul_le_mul_of_nonneg_right hc2 (sq_nonneg (A.card : ℝ))
    have e : η / (2 * ((⌈1 / η⌉₊ : ℝ) + 1)) * (A.card : ℝ) ^ 2 =
        (A.card : ℝ) / (2 * ((⌈1 / η⌉₊ : ℝ) + 1)) * (η * (A.card : ℝ)) := by ring
    have h2 := mul_le_mul hBR hDR (by positivity) (Nat.cast_nonneg _)
    linarith
  · intro a ha
    obtain ⟨haA, hj⟩ := Finset.mem_filter.mp ha
    have w := hwin a haA
    rw [hj] at w
    exact w
