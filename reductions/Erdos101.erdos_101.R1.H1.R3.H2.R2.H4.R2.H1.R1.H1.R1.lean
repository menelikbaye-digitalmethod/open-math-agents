import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H1_R1

/-!
# Third-pencil occupancy dichotomy and companion-point count identity

We reduce the two-pencil low-occupancy branch into three steps:
1. `H1`: For any four-rich line pencil `P` centered at `q ∈ S \ W` spanning `W ⊆ S`,
   the companion non-`W` points `X` on the rays of `P` satisfy the exact partition
   identity `X.card + W.card = 3 * P.card`, and either `W.card ≤ 2 * P.card` or some
   ray `L ∈ P` is `W`-saturated with `(W.filter (fun p => p ∈ L)).card = 3`.
2. `H2`: The narrowed branch where all three pencils `P1`, `P2`, and `P3` have average
   `W`-occupancy at most 2, equipped with the exact companion-point counts `X1`, `X2`, `X3`.
3. `H3`: The complementary branch carrying an exact 3-point `W`-saturated ray in `P3`
   together with the exact companion-point counts `X1`, `X2`, `X3`.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H1_R1_H1_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Exact companion-point partition identity and low-occupancy vs. saturated-ray dichotomy
for a four-rich pencil centered at `q ∈ S \ W`. -/
def H1 : Prop :=
  ∀ (S W : Finset ℝ²) (q : ℝ²),
    W ⊆ S → q ∈ S → q ∉ W →
    (∀ p ∈ W, line[ℝ, q, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    let P := W.image (fun p => line[ℝ, q, p])
    let X := (S \ W).filter (fun s => s ≠ q ∧ line[ℝ, q, s] ∈ P)
    X.card + W.card = 3 * P.card ∧
    (W.card ≤ 2 * P.card ∨ ∃ L ∈ P, (W.filter (fun p => p ∈ L)).card = 3)

/-- All-three-pencils low-occupancy branch with exact companion-point counts. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 3 → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ S W : Finset ℝ², N ≤ S.card → W ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
  η * S.card ≤ W.card → 3 * W.card ≤ 2 * (S.card - 1) →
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
  W.card ≤ 2 * P1.card → W.card ≤ 2 * P2.card → W.card ≤ 2 * P3.card →
  let X1 := (S \ W).filter (fun s => s ≠ q1 ∧ line[ℝ, q1, s] ∈ P1)
  let X2 := (S \ W).filter (fun s => s ≠ q2 ∧ line[ℝ, q2, s] ∈ P2)
  let X3 := (S \ W).filter (fun s => s ≠ q3 ∧ line[ℝ, q3, s] ∈ P3)
  X1.card + W.card = 3 * P1.card → X2.card + W.card = 3 * P2.card →
  X3.card + W.card = 3 * P3.card →
  ∀ A0 : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ A0, q1 ∉ L ∧ q2 ∉ L ∧ q3 ∉ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    (η * (S.card : ℝ) - 3) * (W.card : ℝ) ≤ 4 * (A0.card : ℝ) →
  ∀ t : ℝ, (∀ p ∈ S, ∀ q ∈ S, p 0 + t * p 1 = q 0 + t * q 1 → p = q) →
  ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
    c * S.card ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

/-- Third-pencil saturated-ray branch with exact companion-point counts. -/
def H3 : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 3 → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ S W : Finset ℝ², N ≤ S.card → W ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
  η * S.card ≤ W.card → 3 * W.card ≤ 2 * (S.card - 1) →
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
  W.card ≤ 2 * P1.card → W.card ≤ 2 * P2.card →
  (∃ L ∈ P3, (W.filter (fun p => p ∈ L)).card = 3) →
  let X1 := (S \ W).filter (fun s => s ≠ q1 ∧ line[ℝ, q1, s] ∈ P1)
  let X2 := (S \ W).filter (fun s => s ≠ q2 ∧ line[ℝ, q2, s] ∈ P2)
  let X3 := (S \ W).filter (fun s => s ≠ q3 ∧ line[ℝ, q3, s] ∈ P3)
  X1.card + W.card = 3 * P1.card → X2.card + W.card = 3 * P2.card →
  X3.card + W.card = 3 * P3.card →
  ∀ A0 : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ A0, q1 ∉ L ∧ q2 ∉ L ∧ q3 ∉ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    (η * (S.card : ℝ) - 3) * (W.card : ℝ) ≤ 4 * (A0.card : ℝ) →
  ∀ t : ℝ, (∀ p ∈ S, ∀ q ∈ S, p 0 + t * p 1 = q 0 + t * q 1 → p = q) →
  ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
    c * S.card ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H1_R1.H1 := by
  intro h1 h2 h3 η hη hηlt
  obtain ⟨d2, c2, hc2, N2, hH2⟩ := h2 η hη hηlt
  obtain ⟨d3, c3, hc3, N3, hH3⟩ := h3 η hη hηlt
  refine ⟨max d2 d3, min c2 c3, lt_min hc2 hc3, max N2 N3, ?_⟩
  intro S W hS hWS hNC hWcard h3W q1 q2 q3 hq1 hq2 hq3 hncol hW hdeg
  dsimp only
  intro hd12 hd23 hd31 hP1 hP2 hP3 h3P1 h3P2 h3P3 hW12 hW23 hW31 hW2P1 hW2P2 A0 hA0 hA0card t ht
  have hq1nW : q1 ∉ W := fun h => (hW q1 h).1 (left_mem_affineSpan_pair ℝ q1 q2)
  have hq2nW : q2 ∉ W := fun h => (hW q2 h).1 (right_mem_affineSpan_pair ℝ q1 q2)
  have hq3nW : q3 ∉ W := fun h => (hW q3 h).2.1 (right_mem_affineSpan_pair ℝ q2 q3)
  have hX1 := (h1 S W q1 hWS hq1 hq1nW (fun p hp => (hW p hp).2.2.2.1)).1
  have hX2 := (h1 S W q2 hWS hq2 hq2nW (fun p hp => (hW p hp).2.2.2.2.1)).1
  obtain ⟨hX3, hP3dich⟩ := h1 S W q3 hWS hq3 hq3nW (fun p hp => (hW p hp).2.2.2.2.2)
  rcases hP3dich with hW2P3 | hsat3
  · obtain ⟨F, hFne, hFdeg, hFcard⟩ :=
      hH2 S W (le_trans (le_max_left N2 N3) hS) hWS hNC hWcard h3W q1 q2 q3 hq1 hq2 hq3 hncol
        hW hdeg hd12 hd23 hd31 hP1 hP2 hP3 h3P1 h3P2 h3P3 hW12 hW23 hW31 hW2P1 hW2P2 hW2P3
        hX1 hX2 hX3 A0 hA0 hA0card t ht
    refine ⟨F, hFne, le_trans hFdeg (le_max_left d2 d3), ?_⟩
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_left c2 c3) (Nat.cast_nonneg S.card)) hFcard
  · obtain ⟨F, hFne, hFdeg, hFcard⟩ :=
      hH3 S W (le_trans (le_max_right N2 N3) hS) hWS hNC hWcard h3W q1 q2 q3 hq1 hq2 hq3 hncol
        hW hdeg hd12 hd23 hd31 hP1 hP2 hP3 h3P1 h3P2 h3P3 hW12 hW23 hW31 hW2P1 hW2P2 hsat3
        hX1 hX2 hX3 A0 hA0 hA0card t ht
    refine ⟨F, hFne, le_trans hFdeg (le_max_right d2 d3), ?_⟩
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_right c2 c3) (Nat.cast_nonneg S.card)) hFcard

end OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H1_R1_H1_R1
