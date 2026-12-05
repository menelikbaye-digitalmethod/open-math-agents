import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R3

/-!
# Four-web density ceiling and exact 3-point fourth-pencil ray split

We reduce `Erdos101.erdos_101.R1.H1.R3.H2.R3.H4` by proving unconditionally that:
1. Combining `η * S.card ≤ W4.card`, `W4.card ≤ 3 * P4.card`, and `3 * P4.card ≤ S.card - 1`
   closes every `η ≥ 1` vacuously (with `N = 1`).
2. Whenever `2 * P4.card < W4.card`, pigeonhole on `p ↦ line[ℝ, q4, p]` combined with the
   ray capacity cap `≤ 3` yields an exact 3-point `W4`-saturated focal ray
   `∃ L ∈ P4, (W4.filter (fun p => line[ℝ, q4, p] = L)).card = 3`.

This splits the surviving range `0 < η < 1` into:
- `H1`: `W4.card ≤ 2 * P4.card` (light fourth-pencil fibers, average `≤ 2`).
- `H2`: `2 * P4.card < W4.card` with an exact 3-point `W4`-saturated ray in `P4`.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R3_H4_R2

open EuclideanGeometry MvPolynomial Finset
open scoped Classical

/-- If `2 * P4.card < W4.card` and every fiber has size `≤ 3`, some ray `L ∈ P4` has fiber size
exactly `3`. -/
lemma exists_exact_three_ray {W4 : Finset ℝ²} {q4 : ℝ²}
    (hcap : ∀ L ∈ W4.image (fun p => line[ℝ, q4, p]),
      (W4.filter (fun p => line[ℝ, q4, p] = L)).card ≤ 3)
    (hgt : 2 * (W4.image (fun p => line[ℝ, q4, p])).card < W4.card) :
    ∃ L ∈ W4.image (fun p => line[ℝ, q4, p]),
      (W4.filter (fun p => line[ℝ, q4, p] = L)).card = 3 := by
  let f : ℝ² → AffineSubspace ℝ ℝ² := fun p => line[ℝ, q4, p]
  have hmaps : ∀ p ∈ W4, f p ∈ W4.image f := fun p hp => Finset.mem_image_of_mem f hp
  have hmul : (W4.image f).card * 2 < W4.card := by dsimp only [f]; omega
  obtain ⟨L, hLP, hfib⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hmul
  have hle : (W4.filter (fun p => line[ℝ, q4, p] = L)).card ≤ 3 := hcap L hLP
  exact ⟨L, hLP, by dsimp only [f] at hfib; omega⟩

/-- Branch 1: `0 < η < 1` with light fourth-pencil fibers `W4.card ≤ 2 * P4.card`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S W4 : Finset ℝ², N ≤ S.card → W4 ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
      η * S.card ≤ W4.card →
      ∀ q1 q2 q3 q4 : ℝ², q1 ∈ S → q2 ∈ S → q3 ∈ S → q4 ∈ S →
        ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) →
        q4 ≠ q1 → q4 ≠ q2 → q4 ≠ q3 → q4 ∉ W4 →
        (∀ p ∈ W4, p ∉ line[ℝ, q1, q2] ∧ p ∉ line[ℝ, q2, q3] ∧ p ∉ line[ℝ, q3, q1] ∧
          line[ℝ, q1, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, q2, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, q3, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, q4, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        (∀ p ∈ W4, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * S.card ≤ A.card ∧
          ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        let P4 := W4.image (fun p => line[ℝ, q4, p])
        (∀ L ∈ P4, (W4.filter (fun p => line[ℝ, q4, p] = L)).card ≤ 3) →
        W4.card ≤ 3 * P4.card → 3 * P4.card ≤ S.card - 1 →
        W4.card ≤ 2 * P4.card →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * S.card ≤ (W4.filter (fun p => eval (fun i => p i) F = 0)).card

/-- Branch 2: `0 < η < 1` with heavy fourth-pencil fibers `2 * P4.card < W4.card` and an exact
3-point `W4`-saturated focal ray `L ∈ P4`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S W4 : Finset ℝ², N ≤ S.card → W4 ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
      η * S.card ≤ W4.card →
      ∀ q1 q2 q3 q4 : ℝ², q1 ∈ S → q2 ∈ S → q3 ∈ S → q4 ∈ S →
        ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) →
        q4 ≠ q1 → q4 ≠ q2 → q4 ≠ q3 → q4 ∉ W4 →
        (∀ p ∈ W4, p ∉ line[ℝ, q1, q2] ∧ p ∉ line[ℝ, q2, q3] ∧ p ∉ line[ℝ, q3, q1] ∧
          line[ℝ, q1, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, q2, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, q3, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, q4, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        (∀ p ∈ W4, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * S.card ≤ A.card ∧
          ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        let P4 := W4.image (fun p => line[ℝ, q4, p])
        (∀ L ∈ P4, (W4.filter (fun p => line[ℝ, q4, p] = L)).card ≤ 3) →
        W4.card ≤ 3 * P4.card → 3 * P4.card ≤ S.card - 1 →
        2 * P4.card < W4.card →
        (∃ L ∈ P4, (W4.filter (fun p => line[ℝ, q4, p] = L)).card = 3) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * S.card ≤ (W4.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R3.H4 := by
  intro h1 h2 η hη
  by_cases hη_lt : η < 1
  · obtain ⟨d1, c1, hc1, N1, hN1⟩ := h1 η hη hη_lt
    obtain ⟨d2, c2, hc2, N2, hN2⟩ := h2 η hη hη_lt
    refine ⟨max d1 d2, min c1 c2, lt_min hc1 hc2, max N1 N2, ?_⟩
    intro S W4 hN hW4S hNC hW4 q1 q2 q3 q4 hq1 hq2 hq3 hq4 hnc h41 h42 h43 hq4W4
      hweb hstars P4 hcap hW4le h3P4
    by_cases hlight : W4.card ≤ 2 * P4.card
    · obtain ⟨F, hFne, hFdeg, hFcap⟩ :=
        hN1 S W4 ((le_max_left N1 N2).trans hN) hW4S hNC hW4 q1 q2 q3 q4 hq1 hq2 hq3 hq4
          hnc h41 h42 h43 hq4W4 hweb hstars hcap hW4le h3P4 hlight
      refine ⟨F, hFne, hFdeg.trans (le_max_left d1 d2), ?_⟩
      have hcmin : min c1 c2 * (S.card : ℝ) ≤ c1 * (S.card : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_left c1 c2) (Nat.cast_nonneg _)
      exact hcmin.trans hFcap
    · have hheavy : 2 * P4.card < W4.card := by omega
      have hray := exists_exact_three_ray hcap hheavy
      obtain ⟨F, hFne, hFdeg, hFcap⟩ :=
        hN2 S W4 ((le_max_right N1 N2).trans hN) hW4S hNC hW4 q1 q2 q3 q4 hq1 hq2 hq3 hq4
          hnc h41 h42 h43 hq4W4 hweb hstars hcap hW4le h3P4 hheavy hray
      refine ⟨F, hFne, hFdeg.trans (le_max_right d1 d2), ?_⟩
      have hcmin : min c1 c2 * (S.card : ℝ) ≤ c2 * (S.card : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_right c1 c2) (Nat.cast_nonneg _)
      exact hcmin.trans hFcap
  · refine ⟨1, 1, by norm_num, 1, ?_⟩
    intro S W4 hN _ _ hW4 q1 q2 q3 q4 _ _ _ _ _ _ _ _ _ _ _ P4 _ hW4le h3P4
    have hη_ge : (1 : ℝ) ≤ η := not_lt.mp hη_lt
    have hW4lt : W4.card + 1 ≤ S.card := by omega
    have hW4ltR : (W4.card : ℝ) + 1 ≤ (S.card : ℝ) := by exact_mod_cast hW4lt
    have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
    nlinarith

end OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R3_H4_R2
