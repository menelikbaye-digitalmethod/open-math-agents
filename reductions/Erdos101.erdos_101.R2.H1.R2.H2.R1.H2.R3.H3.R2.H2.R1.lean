import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R1_H2_R3_H3_R2

-- Reduction Erdos101.erdos_101.R2.H1.R2.H2.R1.H2.R3.H3.R2.H2.R1 of step Erdos101.erdos_101.R2.H1.R2.H2.R1.H2.R3.H3.R2.H2
-- Credit: @jannces
-- For a line L of A' with its unique points a0 in V0, a1 in V1, a2 in V2, let s(L) be the
-- parameter with a2 = (1 - s) a0 + s a1. In the target, t1 = s(L1), t2 = s(L2), t3 = s(L3),
-- so the ratio is a fixed function of three s-values. Hence it suffices to find a dense
-- subfamily whose s-values lie in a bounded finite set (main proves this, k = m^3).
-- main also settles outright the case where one level set of s is dense (K = 1 only).
-- The residue (all level sets sparse) is split by whether a2 lies strictly between a0 and a1:
-- H1 handles families where it always does, H2 families where it never does.

open EuclideanGeometry
open scoped Classical

namespace OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R1_H2_R3_H3_R2_H2_R1

def H1 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∀ c : ℝ, 0 < c → ∃ m : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
  ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
  ∀ V0 V1 V2 V3 : Finset ℝ²,
  V0 ⊆ S → V1 ⊆ S → V2 ⊆ S → V3 ⊆ S →
  Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V0 V3 →
  Disjoint V1 V2 → Disjoint V1 V3 → Disjoint V2 V3 →
  ∀ A' : Finset (AffineSubspace ℝ ℝ²), ρ * (S.card : ℝ) ^ 2 ≤ A'.card →
  (∀ L ∈ A', L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
  (V0.filter (fun p => p ∈ L)).card = 1 ∧
  (V1.filter (fun p => p ∈ L)).card = 1 ∧
  (V2.filter (fun p => p ∈ L)).card = 1 ∧
  (V3.filter (fun p => p ∈ L)).card = 1) →
  (∀ L ∈ A', ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) →
  (∀ s0 : ℝ, ((A'.filter (fun L => ∃ a0 ∈ V0, ∃ a1 ∈ V1, ∃ a2 ∈ V2,
      a0 ∈ L ∧ a1 ∈ L ∧ a2 ∈ L ∧ a2 = (1 - s0) • a0 + s0 • a1)).card : ℝ) <
      c * (S.card : ℝ) ^ 2) →
  (∀ L ∈ A', ∃ a0 ∈ V0, ∃ a1 ∈ V1, ∃ a2 ∈ V2, a0 ∈ L ∧ a1 ∈ L ∧ a2 ∈ L ∧
      ∃ s : ℝ, 0 < s ∧ s < 1 ∧ a2 = (1 - s) • a0 + s • a1) →
  ∃ B ⊆ A', η * (S.card : ℝ) ^ 2 ≤ B.card ∧
  ∃ Sg : Finset ℝ, Sg.card ≤ m ∧
  ∀ L ∈ B, ∀ a0 ∈ V0, ∀ a1 ∈ V1, ∀ a2 ∈ V2, a0 ∈ L → a1 ∈ L → a2 ∈ L →
    ∀ s : ℝ, a2 = (1 - s) • a0 + s • a1 → s ∈ Sg

def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∀ c : ℝ, 0 < c → ∃ m : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
  ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
  ∀ V0 V1 V2 V3 : Finset ℝ²,
  V0 ⊆ S → V1 ⊆ S → V2 ⊆ S → V3 ⊆ S →
  Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V0 V3 →
  Disjoint V1 V2 → Disjoint V1 V3 → Disjoint V2 V3 →
  ∀ A' : Finset (AffineSubspace ℝ ℝ²), ρ * (S.card : ℝ) ^ 2 ≤ A'.card →
  (∀ L ∈ A', L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
  (V0.filter (fun p => p ∈ L)).card = 1 ∧
  (V1.filter (fun p => p ∈ L)).card = 1 ∧
  (V2.filter (fun p => p ∈ L)).card = 1 ∧
  (V3.filter (fun p => p ∈ L)).card = 1) →
  (∀ L ∈ A', ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) →
  (∀ s0 : ℝ, ((A'.filter (fun L => ∃ a0 ∈ V0, ∃ a1 ∈ V1, ∃ a2 ∈ V2,
      a0 ∈ L ∧ a1 ∈ L ∧ a2 ∈ L ∧ a2 = (1 - s0) • a0 + s0 • a1)).card : ℝ) <
      c * (S.card : ℝ) ^ 2) →
  (∀ L ∈ A', ∀ a0 ∈ V0, ∀ a1 ∈ V1, ∀ a2 ∈ V2, a0 ∈ L → a1 ∈ L → a2 ∈ L →
      ∀ s : ℝ, a2 = (1 - s) • a0 + s • a1 → ¬ (0 < s ∧ s < 1)) →
  ∃ B ⊆ A', η * (S.card : ℝ) ^ 2 ≤ B.card ∧
  ∃ Sg : Finset ℝ, Sg.card ≤ m ∧
  ∀ L ∈ B, ∀ a0 ∈ V0, ∀ a1 ∈ V1, ∀ a2 ∈ V2, a0 ∈ L → a1 ∈ L → a2 ∈ L →
    ∀ s : ℝ, a2 = (1 - s) • a0 + s • a1 → s ∈ Sg

lemma finishK (V0 V1 V2 : Finset ℝ²) (_h01 : Disjoint V0 V1) (h02 : Disjoint V0 V2)
    (h12 : Disjoint V1 V2) (B : Finset (AffineSubspace ℝ ℝ²)) (Sg : Finset ℝ)
    (hS : ∀ L ∈ B, ∀ a0 ∈ V0, ∀ a1 ∈ V1, ∀ a2 ∈ V2, a0 ∈ L → a1 ∈ L → a2 ∈ L →
      ∀ s : ℝ, a2 = (1 - s) • a0 + s • a1 → s ∈ Sg) :
    ∃ K : Finset ℝˣ, K.card ≤ Sg.card ^ 3 ∧
  ∀ L1 ∈ B, ∀ L2 ∈ B, ∀ L3 ∈ B,
  ∀ x ∈ V0, ∀ y ∈ V1, ∀ z ∈ V2, ∀ w1 ∈ V2, ∀ w2 ∈ V1, ∀ w3 ∈ V0,
  x ∈ L1 → y ∈ L1 → w1 ∈ L1 →
  x ∈ L2 → w2 ∈ L2 → z ∈ L2 →
  w3 ∈ L3 → y ∈ L3 → z ∈ L3 →
  ∀ t1 t2 t3 : ℝ,
  w1 = (1 - t1) • x + t1 • y →
  z = (1 - t2) • x + t2 • w2 →
  z = (1 - t3) • w3 + t3 • y →
  ∃ u ∈ K, (u : ℝ) = (1 - t2) * (t1 / (1 - t1)) / t3 := by
  let r : ℝ × ℝ × ℝ → ℝ := fun p => (1 - p.2.1) * (p.1 / (1 - p.1)) / p.2.2
  let f : ℝ × ℝ × ℝ → ℝˣ := fun p => if h : r p ≠ 0 then Units.mk0 (r p) h else 1
  refine ⟨(Sg ×ˢ Sg ×ˢ Sg).image f, ?_, ?_⟩
  · calc _ ≤ (Sg ×ˢ Sg ×ˢ Sg).card := Finset.card_image_le
      _ = Sg.card ^ 3 := by simp [Finset.card_product]; ring
  intro L1 hL1 L2 hL2 L3 hL3 x hx y hy z hz w1 hw1 w2 hw2 w3 hw3 hxL1 hyL1 hw1L1 hxL2 hw2L2 hzL2
    hw3L3 hyL3 hzL3 t1 t2 t3 e1 e2 e3
  have m1 := hS L1 hL1 x hx y hy w1 hw1 hxL1 hyL1 hw1L1 t1 e1
  have m2 := hS L2 hL2 x hx w2 hw2 z hz hxL2 hw2L2 hzL2 t2 e2
  have m3 := hS L3 hL3 w3 hw3 y hy z hz hw3L3 hyL3 hzL3 t3 e3
  have n10 : t1 ≠ 0 := by
    rintro rfl
    simp at e1
    exact Finset.disjoint_left.mp h02 hx (e1 ▸ hw1)
  have n11 : t1 ≠ 1 := by
    rintro rfl
    simp at e1
    exact Finset.disjoint_left.mp h12 hy (e1 ▸ hw1)
  have n21 : t2 ≠ 1 := by
    rintro rfl
    simp at e2
    exact Finset.disjoint_left.mp h12 hw2 (e2 ▸ hz)
  have n30 : t3 ≠ 0 := by
    rintro rfl
    simp at e3
    exact Finset.disjoint_left.mp h02 hw3 (e3 ▸ hz)
  have hr : r (t1, t2, t3) ≠ 0 := by
    simp only [r]
    have : 1 - t1 ≠ 0 := sub_ne_zero.mpr (Ne.symm n11)
    have : 1 - t2 ≠ 0 := sub_ne_zero.mpr (Ne.symm n21)
    positivity
  refine ⟨f (t1, t2, t3), Finset.mem_image_of_mem _ (by simp [m1, m2, m3]), ?_⟩
  simp only [f, dif_pos hr, Units.val_mk0, r]

lemma uniq_pt (V : Finset ℝ²) (L : AffineSubspace ℝ ℝ²)
    (h : (V.filter (fun p => p ∈ L)).card = 1) {a b : ℝ²} (ha : a ∈ V) (hb : b ∈ V)
    (haL : a ∈ L) (hbL : b ∈ L) : a = b := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h
  have h1 : a ∈ V.filter (fun p => p ∈ L) := Finset.mem_filter.mpr ⟨ha, haL⟩
  have h2 : b ∈ V.filter (fun p => p ∈ L) := Finset.mem_filter.mpr ⟨hb, hbL⟩
  rw [hc, Finset.mem_singleton] at h1 h2
  rw [h1, h2]

lemma s_uniq {a0 a1 : ℝ²} (hne : a0 ≠ a1) {s s0 : ℝ}
    (h : (1 - s) • a0 + s • a1 = (1 - s0) • a0 + s0 • a1) : s = s0 := by
  have e : (s - s0) • (a1 - a0) = ((1 - s) • a0 + s • a1) - ((1 - s0) • a0 + s0 • a1) := by
    module
  rw [h, sub_self] at e
  rcases smul_eq_zero.mp e with h1 | h1
  · linarith
  · exact absurd (sub_eq_zero.mp h1).symm hne

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R1_H2_R3_H3_R2.H2 := by
  unfold OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R1_H2_R3_H3_R2.H2
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  intro _ _ ρ hρ
  obtain ⟨m1, η1, hη1, N1, G1⟩ := h1 (ρ / 2) (by positivity) ρ hρ
  obtain ⟨m2, η2, hη2, N2, G2⟩ := h2 (ρ / 2) (by positivity) ρ hρ
  refine ⟨(max m1 m2 + 1) ^ 3, min (min η1 η2) ρ, by positivity, max N1 N2, ?_⟩
  intro S hN hNC h5 V0 V1 V2 V3 hV0 hV1 hV2 hV3 d01 d02 d03 d12 d13 d23 A' hA' hL hX
  suffices hB : ∃ B ⊆ A', min (min η1 η2) ρ * (S.card : ℝ) ^ 2 ≤ B.card ∧
      ∃ Sg : Finset ℝ, Sg.card ≤ max m1 m2 + 1 ∧
      ∀ L ∈ B, ∀ a0 ∈ V0, ∀ a1 ∈ V1, ∀ a2 ∈ V2, a0 ∈ L → a1 ∈ L → a2 ∈ L →
        ∀ s : ℝ, a2 = (1 - s) • a0 + s • a1 → s ∈ Sg by
    obtain ⟨B, hBA, hBc, Sg, hSg, hS⟩ := hB
    obtain ⟨K, hK, hKp⟩ := finishK V0 V1 V2 d01 d02 d12 B Sg hS
    exact ⟨B, hBA, hBc, K, hK.trans (Nat.pow_le_pow_left hSg 3), hKp⟩
  have hL' : ∀ L ∈ A', L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      (V0.filter (fun p => p ∈ L)).card = 1 ∧
      (V1.filter (fun p => p ∈ L)).card = 1 ∧
      (V2.filter (fun p => p ∈ L)).card = 1 ∧
      (V3.filter (fun p => p ∈ L)).card = 1 := by
    intro L hLA
    convert hL L hLA
  have hn : (0:ℝ) ≤ (S.card : ℝ) ^ 2 := by positivity
  by_cases hlev : ∃ s0 : ℝ, ρ * (S.card : ℝ) ^ 2 ≤ ((A'.filter (fun L => ∃ a0 ∈ V0, ∃ a1 ∈ V1,
      ∃ a2 ∈ V2, a0 ∈ L ∧ a1 ∈ L ∧ a2 ∈ L ∧ a2 = (1 - s0) • a0 + s0 • a1)).card : ℝ)
  · obtain ⟨s0, hs0⟩ := hlev
    refine ⟨_, Finset.filter_subset _ _,
      le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hn) hs0, {s0}, by simp, ?_⟩
    intro L hLB b0 hb0 b1 hb1 b2 hb2 hb0L hb1L hb2L s hs
    obtain ⟨hLA, a0, ha0, a1, ha1, a2, ha2, ha0L, ha1L, ha2L, he⟩ := Finset.mem_filter.mp hLB
    obtain ⟨_, c0, c1, c2, _⟩ := hL' L hLA
    have e0 := uniq_pt V0 L c0 hb0 ha0 hb0L ha0L
    have e1 := uniq_pt V1 L c1 hb1 ha1 hb1L ha1L
    have e2 := uniq_pt V2 L c2 hb2 ha2 hb2L ha2L
    subst e0 e1 e2
    have hne : b0 ≠ b1 := fun h => Finset.disjoint_left.mp d01 hb0 (h ▸ hb1)
    rw [Finset.mem_singleton]
    exact s_uniq hne (hs.symm.trans he)
  push_neg at hlev
  set Ain := A'.filter (fun L => ∃ a0 ∈ V0, ∃ a1 ∈ V1, ∃ a2 ∈ V2, a0 ∈ L ∧ a1 ∈ L ∧ a2 ∈ L ∧
      ∃ s : ℝ, 0 < s ∧ s < 1 ∧ a2 = (1 - s) • a0 + s • a1) with hAin
  set Aout := A'.filter (fun L => ¬ ∃ a0 ∈ V0, ∃ a1 ∈ V1, ∃ a2 ∈ V2, a0 ∈ L ∧ a1 ∈ L ∧ a2 ∈ L ∧
      ∃ s : ℝ, 0 < s ∧ s < 1 ∧ a2 = (1 - s) • a0 + s • a1) with hAout
  have hsum : Ain.card + Aout.card = A'.card := Finset.card_filter_add_card_filter_not _
  have hsumR : (Ain.card : ℝ) + Aout.card = A'.card := by exact_mod_cast hsum
  by_cases hin : ρ / 2 * (S.card : ℝ) ^ 2 ≤ Ain.card
  · obtain ⟨B, hBA, hBc, Sg, hSg, hS⟩ := G1 S (le_trans (le_max_left _ _) hN) hNC h5
      V0 V1 V2 V3 hV0 hV1 hV2 hV3 d01 d02 d03 d12 d13 d23 Ain hin
      (fun L hLA => hL' L (Finset.filter_subset _ _ hLA))
      (fun L hLA => hX L (Finset.filter_subset _ _ hLA))
      (fun s0 => lt_of_le_of_lt (Nat.cast_le.mpr (Finset.card_le_card
        (Finset.filter_subset_filter _ (Finset.filter_subset _ _)))) (hlev s0))
      (fun L hLA => (Finset.mem_filter.mp hLA).2)
    exact ⟨B, hBA.trans (Finset.filter_subset _ _), le_trans (mul_le_mul_of_nonneg_right
      ((min_le_left _ _).trans (min_le_left _ _)) hn) hBc, Sg, hSg.trans (by omega), hS⟩
  · have hout : ρ / 2 * (S.card : ℝ) ^ 2 ≤ Aout.card := by linarith
    obtain ⟨B, hBA, hBc, Sg, hSg, hS⟩ := G2 S (le_trans (le_max_right _ _) hN) hNC h5
      V0 V1 V2 V3 hV0 hV1 hV2 hV3 d01 d02 d03 d12 d13 d23 Aout hout
      (fun L hLA => hL' L (Finset.filter_subset _ _ hLA))
      (fun L hLA => hX L (Finset.filter_subset _ _ hLA))
      (fun s0 => lt_of_le_of_lt (Nat.cast_le.mpr (Finset.card_le_card
        (Finset.filter_subset_filter _ (Finset.filter_subset _ _)))) (hlev s0))
      (by
        intro L hLA a0 ha0 a1 ha1 a2 ha2 ha0L ha1L ha2L s hs hs01
        exact (Finset.mem_filter.mp hLA).2
          ⟨a0, ha0, a1, ha1, a2, ha2, ha0L, ha1L, ha2L, s, hs01.1, hs01.2, hs⟩)
    exact ⟨B, hBA.trans (Finset.filter_subset _ _), le_trans (mul_le_mul_of_nonneg_right
      ((min_le_left _ _).trans (min_le_right _ _)) hn) hBc, Sg, hSg.trans (by omega), hS⟩

end OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R1_H2_R3_H3_R2_H2_R1
