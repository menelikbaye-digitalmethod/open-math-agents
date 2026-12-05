import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2

/-!
# Focal-pencil density ceiling and heavy-ray pigeonhole split

We reduce `Erdos101.erdos_101.R1.H1.R3.H2.R2.H4` by proving unconditionally that:
1. Combining `η * S.card ≤ P1.card` and `3 * P1.card ≤ S.card - 1` yields
   `3 * η * S.card ≤ S.card - 1`, closing every `η ≥ 1 / 3` vacuously (with `N = 1`).
2. Whenever `2 * P1.card < W.card`, pigeonhole on `p ↦ line[ℝ, q1, p]` produces a focal ray
   `L ∈ P1` carrying at least 3 points of `W` (`3 ≤ (W.filter (fun p => p ∈ L)).card`).

This splits the surviving range `0 < η < 1 / 3` into:
- `H1`: `W.card ≤ 2 * P1.card` (light focal fibers, average `≤ 2`).
- `H2`: `2 * P1.card < W.card` with a guaranteed 3-point `W`-saturated focal ray `L ∈ P1`.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2

open EuclideanGeometry MvPolynomial Finset
open scoped Classical

/-- If `2 * P1.card < W.card`, some ray `L ∈ P1` contains at least 3 points of `W`. -/
lemma exists_heavy_ray {W : Finset ℝ²} {q1 : ℝ²}
    (hgt : 2 * (W.image (fun p => line[ℝ, q1, p])).card < W.card) :
    ∃ L ∈ W.image (fun p => line[ℝ, q1, p]), 3 ≤ (W.filter (fun p => p ∈ L)).card := by
  let f : ℝ² → AffineSubspace ℝ ℝ² := fun p => line[ℝ, q1, p]
  have hmaps : ∀ p ∈ W, f p ∈ W.image f := fun p hp => Finset.mem_image_of_mem f hp
  have hmul : (W.image f).card * 2 < W.card := by dsimp only [f]; omega
  obtain ⟨L, hLP, hfib⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hmul
  refine ⟨L, hLP, ?_⟩
  have hsub : W.filter (fun p => f p = L) ⊆ W.filter (fun p => p ∈ L) := by
    intro p hp
    obtain ⟨hpW, hfp⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨hpW, ?_⟩
    rw [← hfp]
    exact right_mem_affineSpan_pair ℝ q1 p
  have hle := Finset.card_le_card hsub
  omega

/-- Branch 1: `0 < η < 1 / 3` with light focal fibers `W.card ≤ 2 * P1.card`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 3 → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S W : Finset ℝ², N ≤ S.card → W ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
      η * S.card ≤ W.card →
      ∀ q1 q2 q3 : ℝ², q1 ∈ S → q2 ∈ S → q3 ∈ S → ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) →
        (∀ p ∈ W, p ∉ line[ℝ, q1, q2] ∧ p ∉ line[ℝ, q2, q3] ∧ p ∉ line[ℝ, q3, q1] ∧
          line[ℝ, q1, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, q2, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, q3, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        (∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * S.card ≤ A.card ∧
          ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        let P1 := W.image (fun p => line[ℝ, q1, p])
        let P2 := W.image (fun p => line[ℝ, q2, p])
        let P3 := W.image (fun p => line[ℝ, q3, p])
        Disjoint P1 P2 → Disjoint P2 P3 → Disjoint P3 P1 →
        η * S.card ≤ P1.card → η * S.card ≤ P2.card → η * S.card ≤ P3.card →
        3 * P1.card ≤ S.card - 1 → 3 * P2.card ≤ S.card - 1 → 3 * P3.card ≤ S.card - 1 →
        W.card ≤ P1.card * P2.card → W.card ≤ P2.card * P3.card → W.card ≤ P3.card * P1.card →
        W.card ≤ 2 * P1.card →
        ∀ A0 : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ A0, q1 ∉ L ∧ q2 ∉ L ∧ q3 ∉ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
          (η * (S.card : ℝ) - 3) * (W.card : ℝ) ≤ 4 * (A0.card : ℝ) →
        ∀ t : ℝ, (∀ p ∈ S, ∀ q ∈ S, p 0 + t * p 1 = q 0 + t * q 1 → p = q) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * S.card ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

/-- Branch 2: `0 < η < 1 / 3` with heavy focal fibers `2 * P1.card < W.card` and a guaranteed
3-point `W`-saturated focal ray `L ∈ P1`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 3 → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S W : Finset ℝ², N ≤ S.card → W ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
      η * S.card ≤ W.card →
      ∀ q1 q2 q3 : ℝ², q1 ∈ S → q2 ∈ S → q3 ∈ S → ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) →
        (∀ p ∈ W, p ∉ line[ℝ, q1, q2] ∧ p ∉ line[ℝ, q2, q3] ∧ p ∉ line[ℝ, q3, q1] ∧
          line[ℝ, q1, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, q2, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, q3, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        (∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * S.card ≤ A.card ∧
          ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        let P1 := W.image (fun p => line[ℝ, q1, p])
        let P2 := W.image (fun p => line[ℝ, q2, p])
        let P3 := W.image (fun p => line[ℝ, q3, p])
        Disjoint P1 P2 → Disjoint P2 P3 → Disjoint P3 P1 →
        η * S.card ≤ P1.card → η * S.card ≤ P2.card → η * S.card ≤ P3.card →
        3 * P1.card ≤ S.card - 1 → 3 * P2.card ≤ S.card - 1 → 3 * P3.card ≤ S.card - 1 →
        W.card ≤ P1.card * P2.card → W.card ≤ P2.card * P3.card → W.card ≤ P3.card * P1.card →
        2 * P1.card < W.card → (∃ L ∈ P1, 3 ≤ (W.filter (fun p => p ∈ L)).card) →
        ∀ A0 : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ A0, q1 ∉ L ∧ q2 ∉ L ∧ q3 ∉ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
          (η * (S.card : ℝ) - 3) * (W.card : ℝ) ≤ 4 * (A0.card : ℝ) →
        ∀ t : ℝ, (∀ p ∈ S, ∀ q ∈ S, p 0 + t * p 1 = q 0 + t * q 1 → p = q) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * S.card ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2.H4 := by
  intro h1 h2 η hη
  by_cases hη_lt : η < 1 / 3
  · obtain ⟨d1, c1, hc1, N1, hN1⟩ := h1 η hη hη_lt
    obtain ⟨d2, c2, hc2, N2, hN2⟩ := h2 η hη hη_lt
    refine ⟨max d1 d2, min c1 c2, lt_min hc1 hc2, max N1 N2, ?_⟩
    intro S W hN hWS hNC hW q1 q2 q3 hq1 hq2 hq3 hnc hweb hstars P1 P2 P3
      hd12 hd23 hd31 hP1 hP2 hP3 hu1 hu2 hu3 hp12 hp23 hp31 A0 hA0 hA0card t ht
    by_cases hlight : W.card ≤ 2 * P1.card
    · obtain ⟨F, hFne, hFdeg, hFcap⟩ :=
        hN1 S W ((le_max_left N1 N2).trans hN) hWS hNC hW q1 q2 q3 hq1 hq2 hq3 hnc hweb hstars
          hd12 hd23 hd31 hP1 hP2 hP3 hu1 hu2 hu3 hp12 hp23 hp31 hlight A0 hA0 hA0card t ht
      refine ⟨F, hFne, hFdeg.trans (le_max_left d1 d2), ?_⟩
      have hcmin : min c1 c2 * (S.card : ℝ) ≤ c1 * (S.card : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_left c1 c2) (Nat.cast_nonneg _)
      exact hcmin.trans hFcap
    · have hheavy : 2 * P1.card < W.card := by omega
      have hray : ∃ L ∈ P1, 3 ≤ (W.filter (fun p => p ∈ L)).card := exists_heavy_ray hheavy
      obtain ⟨F, hFne, hFdeg, hFcap⟩ :=
        hN2 S W ((le_max_right N1 N2).trans hN) hWS hNC hW q1 q2 q3 hq1 hq2 hq3 hnc hweb hstars
          hd12 hd23 hd31 hP1 hP2 hP3 hu1 hu2 hu3 hp12 hp23 hp31 hheavy hray A0 hA0 hA0card t ht
      refine ⟨F, hFne, hFdeg.trans (le_max_right d1 d2), ?_⟩
      have hcmin : min c1 c2 * (S.card : ℝ) ≤ c2 * (S.card : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_right c1 c2) (Nat.cast_nonneg _)
      exact hcmin.trans hFcap
  · refine ⟨1, 1, by norm_num, 1, ?_⟩
    intro S W hN _ _ _ q1 q2 q3 _ _ _ _ _ _ P1 P2 P3 _ _ _ hP1 _ _ hu1 _ _ _ _ _ _ _ _ _ _
    have hη_ge : (1 : ℝ) / 3 ≤ η := not_lt.mp hη_lt
    have h3P1 : (3 * P1.card : ℕ) + 1 ≤ S.card := by omega
    have h3P1R : (3 : ℝ) * (P1.card : ℝ) + 1 ≤ (S.card : ℝ) := by exact_mod_cast h3P1
    have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
    nlinarith

end OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2
