import OMAReductions.R_Erdos101_erdos_101_R1_H1_R8
import Mathlib

-- Step Erdos101.erdos_101.R1.H1.R8.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R8
-- Credit: @futurum-dev
-- Uses exists_coord_median of the reduction file and pencil_bound of the reduction Erdos101.erdos_101.R1;
-- zero_collinear is adapted from homog_plane_collinear of the reduction Erdos101.erdos_101.R9.

/-! Take medians x0, y0 of the two coordinates of S (lemma of the reduction). At most 4 + 4 points of S lie on the
cross x = x0 or y = y0 (no five collinear points), so T1 = T minus the cross has at least tau |S| - 8 points. With
n = |S| and m = ceil(tau n), every p in T has degree deg(p) (four-point lines through p) in [m, n / 3], hence in a
dyadic window [m 2^j, m 2^(j+1)) with j <= K = ceil(1 / tau). One of the K + 1 windows contains at least
|T1| / (K + 1) points of T1: this is T', with D = m 2^j. For n >= (K + 17) / tau this is at least
tau n / (4 (K + 1)) = eta n. -/

namespace OMA101Dy

open EuclideanGeometry
open scoped Classical

lemma zero_collinear (w0 w1 w2 : ℝ) (hne : w0 ≠ 0 ∨ w1 ≠ 0) :
    Collinear ℝ {p : ℝ² | w0 * p 0 + w1 * p 1 + w2 = 0} := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  rcases hne with hw0 | hw1
  · refine ⟨(-w2 / w0) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²),
      (-w1 / w0) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
      (EuclideanSpace.single 1 (1 : ℝ) : ℝ²), ?_⟩
    intro p hp
    have hp' : w0 * p 0 + w1 * p 1 + w2 = 0 := hp
    refine ⟨p 1, ?_⟩
    ext i
    fin_cases i
    · simp; field_simp [hw0]; linarith
    · simp
  · refine ⟨(-w2 / w1) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²),
      (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
      (-w0 / w1) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²), ?_⟩
    intro p hp
    have hp' : w0 * p 0 + w1 * p 1 + w2 = 0 := hp
    refine ⟨p 0, ?_⟩
    ext i
    fin_cases i
    · simp
    · simp; field_simp [hw1]; linarith

lemma five_free {S : Finset ℝ²} (hnc : NonCollinearFor 5 (S : Set ℝ²)) (w0 w1 w2 : ℝ)
    (hne : w0 ≠ 0 ∨ w1 ≠ 0) :
    (S.filter (fun p => w0 * p 0 + w1 * p 1 + w2 = 0)).card ≤ 4 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨Z, hZsub, hZ5⟩ := Finset.exists_subset_card_eq
    (by omega : 5 ≤ (S.filter (fun p => w0 * p 0 + w1 * p 1 + w2 = 0)).card)
  have hZS : (Z : Set ℝ²) ⊆ (S : Set ℝ²) :=
    Finset.coe_subset.mpr (hZsub.trans (Finset.filter_subset _ S))
  have hZcol : Collinear ℝ (Z : Set ℝ²) :=
    (zero_collinear w0 w1 w2 hne).subset (fun p hp => (Finset.mem_filter.mp (hZsub hp)).2)
  exact hnc (Z : Set ℝ²) hZS Z.finite_toSet (by rw [Set.ncard_coe_finset]; exact hZ5) hZcol

lemma dyadic (T1 : Finset ℝ²) (deg : ℝ² → ℕ) (m K : ℕ) (hm : 0 < m)
    (hlow : ∀ a ∈ T1, m ≤ deg a) (hK : ∀ a ∈ T1, ∀ j : ℕ, m * 2 ^ j ≤ deg a → j ≤ K) :
    ∃ (j0 : ℕ) (T' : Finset ℝ²), T' ⊆ T1 ∧ T1.card / (K + 1) ≤ T'.card ∧
      ∀ a ∈ T', m * 2 ^ j0 ≤ deg a ∧ deg a < 2 * (m * 2 ^ j0) := by
  have hwin : ∀ a ∈ T1, m * 2 ^ Nat.log 2 (deg a / m) ≤ deg a ∧
      deg a < 2 * (m * 2 ^ Nat.log 2 (deg a / m)) := by
    intro a ha
    have ht : deg a / m ≠ 0 := (Nat.div_pos (hlow a ha) hm).ne'
    have e1 := Nat.pow_log_le_self 2 ht
    have e2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (deg a / m)
    have e3 := Nat.div_mul_le_self (deg a) m
    have e4 := Nat.lt_mul_div_succ (deg a) hm
    constructor
    · calc m * 2 ^ Nat.log 2 (deg a / m) ≤ m * (deg a / m) := Nat.mul_le_mul_left _ e1
        _ ≤ deg a := by rw [mul_comm]; exact e3
    · calc deg a < m * (deg a / m + 1) := e4
        _ ≤ m * 2 ^ (Nat.log 2 (deg a / m) + 1) := Nat.mul_le_mul_left _ e2
        _ = 2 * (m * 2 ^ Nat.log 2 (deg a / m)) := by rw [pow_succ]; ring
  have hmaps : ∀ a ∈ T1, Nat.log 2 (deg a / m) ∈ Finset.range (K + 1) := fun a ha =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hK a ha _ (hwin a ha).1))
  obtain ⟨j0, -, hB⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to hmaps
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    (n := T1.card / (K + 1)) (by rw [Finset.card_range]; exact Nat.mul_div_le _ _)
  refine ⟨j0, T1.filter (fun a => Nat.log 2 (deg a / m) = j0), Finset.filter_subset _ _, hB, ?_⟩
  intro a ha
  obtain ⟨haT, hj⟩ := Finset.mem_filter.mp ha
  have w := hwin a haT
  rw [hj] at w
  exact w

end OMA101Dy

open EuclideanGeometry OMA101Dy in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R8.H1 := by
  intro τ hτ
  have hk1 : (0 : ℝ) < 4 * ((⌈1 / τ⌉₊ : ℝ) + 1) := by positivity
  refine ⟨τ / (4 * ((⌈1 / τ⌉₊ : ℝ) + 1)), div_pos hτ hk1, ⌈((⌈1 / τ⌉₊ : ℝ) + 17) / τ⌉₊ + 1, ?_⟩
  intro S T hN hTS hnc hTcard hT
  have hnpos : 0 < S.card := by omega
  have hnposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hnpos
  have hbig : (⌈1 / τ⌉₊ : ℝ) + 17 ≤ τ * (S.card : ℝ) := by
    have ha : ((⌈1 / τ⌉₊ : ℝ) + 17) / τ ≤ (⌈((⌈1 / τ⌉₊ : ℝ) + 17) / τ⌉₊ : ℝ) := Nat.le_ceil _
    have hb : ((⌈((⌈1 / τ⌉₊ : ℝ) + 17) / τ⌉₊ + 1 : ℕ) : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hN
    push_cast at hb
    have hd : ((⌈1 / τ⌉₊ : ℝ) + 17) / τ ≤ (S.card : ℝ) := by linarith
    rw [div_le_iff₀ hτ] at hd
    linarith
  have hK0 : (0 : ℝ) ≤ (⌈1 / τ⌉₊ : ℝ) := Nat.cast_nonneg _
  obtain ⟨x0, hx1, hx2⟩ := OMA.R_Erdos101_erdos_101_R1_H1_R8.exists_coord_median S (fun p => p 0)
  obtain ⟨y0, hy1, hy2⟩ := OMA.R_Erdos101_erdos_101_R1_H1_R8.exists_coord_median S (fun p => p 1)
  have hF : ∀ L ∈ (OMA.R_Erdos101_erdos_101_R1.four_lines_finite S).toFinset,
      L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
    fun L hL => (OMA.R_Erdos101_erdos_101_R1.four_lines_finite S).mem_toFinset.mp hL
  have hm1 : τ * (S.card : ℝ) ≤ (⌈τ * (S.card : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  have hmpos : 0 < ⌈τ * (S.card : ℝ)⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hup : ∀ p ∈ S, 3 * ((OMA.R_Erdos101_erdos_101_R1.four_lines_finite S).toFinset.filter
      (fun L => p ∈ L)).card ≤ S.card - 1 :=
    fun p hp => OMA.R_Erdos101_erdos_101_R1.pencil_bound hF hp
  have hlow : ∀ p ∈ T, ⌈τ * (S.card : ℝ)⌉₊ ≤
      ((OMA.R_Erdos101_erdos_101_R1.four_lines_finite S).toFinset.filter (fun L => p ∈ L)).card := by
    intro p hp
    obtain ⟨A, hA, hAL⟩ := hT p hp
    have hsub : A ⊆ (OMA.R_Erdos101_erdos_101_R1.four_lines_finite S).toFinset.filter
        (fun L => p ∈ L) := fun L hL => Finset.mem_filter.mpr
      ⟨(OMA.R_Erdos101_erdos_101_R1.four_lines_finite S).mem_toFinset.mpr (hAL L hL).2, (hAL L hL).1⟩
    have hle : (A.card : ℝ) ≤ (((OMA.R_Erdos101_erdos_101_R1.four_lines_finite S).toFinset.filter
        (fun L => p ∈ L)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    exact Nat.ceil_le.mpr (hA.trans hle)
  have hKb : ∀ p ∈ T.filter (fun p => p 0 ≠ x0 ∧ p 1 ≠ y0), ∀ j : ℕ,
      ⌈τ * (S.card : ℝ)⌉₊ * 2 ^ j ≤
        ((OMA.R_Erdos101_erdos_101_R1.four_lines_finite S).toFinset.filter (fun L => p ∈ L)).card →
      j ≤ ⌈1 / τ⌉₊ := by
    intro p hp j w
    have hpS := hTS (Finset.mem_filter.mp hp).1
    have u := hup p hpS
    have wR : (⌈τ * (S.card : ℝ)⌉₊ : ℝ) * (2 : ℝ) ^ j ≤
        (((OMA.R_Erdos101_erdos_101_R1.four_lines_finite S).toFinset.filter
          (fun L => p ∈ L)).card : ℝ) := by exact_mod_cast w
    have uR : (((OMA.R_Erdos101_erdos_101_R1.four_lines_finite S).toFinset.filter
        (fun L => p ∈ L)).card : ℝ) ≤ (S.card : ℝ) := by
      have : ((OMA.R_Erdos101_erdos_101_R1.four_lines_finite S).toFinset.filter
          (fun L => p ∈ L)).card ≤ S.card := by omega
      exact_mod_cast this
    have hp2 : (0 : ℝ) ≤ (2 : ℝ) ^ j := by positivity
    have h1 : (2 : ℝ) ^ j * τ * (S.card : ℝ) ≤ 1 * (S.card : ℝ) := by
      have := mul_le_mul_of_nonneg_right hm1 hp2
      nlinarith
    have h2 : (2 : ℝ) ^ j * τ ≤ 1 := le_of_mul_le_mul_right h1 hnposR
    have h3 : (2 : ℝ) ^ j ≤ 1 / τ := (le_div_iff₀ hτ).mpr h2
    have h4' : (2 : ℝ) ^ j ≤ (⌈1 / τ⌉₊ : ℝ) := h3.trans (Nat.le_ceil _)
    have h5 : 2 ^ j ≤ ⌈1 / τ⌉₊ := by exact_mod_cast h4'
    have h6 := Nat.lt_two_pow_self (n := j)
    omega
  obtain ⟨j0, T', hT'sub, hT'card, hT'deg⟩ := dyadic (T.filter (fun p => p 0 ≠ x0 ∧ p 1 ≠ y0))
    (fun p => ((OMA.R_Erdos101_erdos_101_R1.four_lines_finite S).toFinset.filter
      (fun L => p ∈ L)).card) ⌈τ * (S.card : ℝ)⌉₊ ⌈1 / τ⌉₊ hmpos
    (fun p hp => hlow p (Finset.mem_filter.mp hp).1) hKb
  -- size of T1
  have hT1 : T.card ≤ (T.filter (fun p => p 0 ≠ x0 ∧ p 1 ≠ y0)).card + 8 := by
    have hsub : T ⊆ T.filter (fun p => p 0 ≠ x0 ∧ p 1 ≠ y0) ∪
        (S.filter (fun p => 1 * p 0 + 0 * p 1 + (-x0) = 0) ∪
          S.filter (fun p => 0 * p 0 + 1 * p 1 + (-y0) = 0)) := by
      intro p hp
      by_cases g1 : p 0 = x0
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hTS hp, by rw [g1]; ring⟩))
      · by_cases g2 : p 1 = y0
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hTS hp, by rw [g2]; ring⟩))
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, g1, g2⟩)
    have e1 := Finset.card_le_card hsub
    have e2 := Finset.card_union_le (T.filter (fun p => p 0 ≠ x0 ∧ p 1 ≠ y0))
        (S.filter (fun p => 1 * p 0 + 0 * p 1 + (-x0) = 0) ∪
          S.filter (fun p => 0 * p 0 + 1 * p 1 + (-y0) = 0))
    have e3 := Finset.card_union_le (S.filter (fun p => 1 * p 0 + 0 * p 1 + (-x0) = 0))
        (S.filter (fun p => 0 * p 0 + 1 * p 1 + (-y0) = 0))
    have f1 := five_free hnc 1 0 (-x0) (Or.inl one_ne_zero)
    have f2 := five_free hnc 0 1 (-y0) (Or.inr one_ne_zero)
    omega
  have hT1R : (T.card : ℝ) ≤ ((T.filter (fun p => p 0 ≠ x0 ∧ p 1 ≠ y0)).card : ℝ) + 8 := by
    exact_mod_cast hT1
  have hT1big : (⌈1 / τ⌉₊ : ℝ) + 1 ≤ ((T.filter (fun p => p 0 ≠ x0 ∧ p 1 ≠ y0)).card : ℝ) := by
    linarith
  have hT1big' : ⌈1 / τ⌉₊ + 1 ≤ (T.filter (fun p => p 0 ≠ x0 ∧ p 1 ≠ y0)).card := by
    exact_mod_cast hT1big
  have hq1 : 1 ≤ (T.filter (fun p => p 0 ≠ x0 ∧ p 1 ≠ y0)).card / (⌈1 / τ⌉₊ + 1) :=
    Nat.div_pos hT1big' (Nat.succ_pos _)
  have hlt := Nat.lt_mul_div_succ (T.filter (fun p => p 0 ≠ x0 ∧ p 1 ≠ y0)).card
    (Nat.succ_pos ⌈1 / τ⌉₊)
  have hT'R : ((T.filter (fun p => p 0 ≠ x0 ∧ p 1 ≠ y0)).card : ℝ) ≤
      2 * ((⌈1 / τ⌉₊ : ℝ) + 1) * (T'.card : ℝ) := by
    have hq1R : (1 : ℝ) ≤ (((T.filter (fun p => p 0 ≠ x0 ∧ p 1 ≠ y0)).card /
        (⌈1 / τ⌉₊ + 1) : ℕ) : ℝ) := by exact_mod_cast hq1
    have hltR : ((T.filter (fun p => p 0 ≠ x0 ∧ p 1 ≠ y0)).card : ℝ) < ((⌈1 / τ⌉₊ : ℝ) + 1) *
        ((((T.filter (fun p => p 0 ≠ x0 ∧ p 1 ≠ y0)).card / (⌈1 / τ⌉₊ + 1) : ℕ) : ℝ) + 1) := by
      exact_mod_cast hlt
    have hBR' : (((T.filter (fun p => p 0 ≠ x0 ∧ p 1 ≠ y0)).card / (⌈1 / τ⌉₊ + 1) : ℕ) : ℝ) ≤
        (T'.card : ℝ) := by exact_mod_cast hT'card
    nlinarith
  have hT'pos : 0 < T'.card := lt_of_lt_of_le hq1 hT'card
  refine ⟨x0, y0, T', ⌈τ * (S.card : ℝ)⌉₊ * 2 ^ j0,
    hT'sub.trans (Finset.filter_subset _ _), hx1, hx2, hy1, hy2,
    fun p hp => (Finset.mem_filter.mp (hT'sub hp)).2, ?_, ?_, ?_, hT'deg⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ hk1]
    nlinarith
  · have : ⌈τ * (S.card : ℝ)⌉₊ ≤ ⌈τ * (S.card : ℝ)⌉₊ * 2 ^ j0 :=
      Nat.le_mul_of_pos_right _ (by positivity)
    have hR : (⌈τ * (S.card : ℝ)⌉₊ : ℝ) ≤ ((⌈τ * (S.card : ℝ)⌉₊ * 2 ^ j0 : ℕ) : ℝ) := by
      exact_mod_cast this
    linarith
  · obtain ⟨p, hp⟩ := Finset.card_pos.mp hT'pos
    have w := (hT'deg p hp).1
    have u := hup p (hTS (Finset.mem_filter.mp (hT'sub hp)).1)
    omega
