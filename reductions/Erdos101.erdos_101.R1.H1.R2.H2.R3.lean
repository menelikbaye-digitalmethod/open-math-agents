import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2

/-!
# Four-Part Saturation, Perspective Apex Bijection, and Cherry Energy for `Erdos101.R1.H1.R2.H2`

We decompose the four-partite rainbow regularized curve-capture goal
`OMA.R_Erdos101_erdos_101_R1_H1_R2.H2` into three unconditional structural
theorems (`H1`, `H2`, `H3`) and a focused algebraic-geometry core (`H4`):

1. `H1` (four-part saturation): because every line `L ∈ B` lies in
   `linesWithPointsFor 4 S` and meets the four pairwise disjoint parts
   `W0, W1, W2, W3 ⊆ S` in one point each, `L` carries no points of `S` outside
   `W0 ∪ W1 ∪ W2 ∪ W3`.
2. `H2` (perspective apex pencil bijection): first-moment averaging over `W3`
   selects an apex `r₀ ∈ W3` incident to at least `η |S|` lines of `B` whose
   pencil `B_{r₀}` induces exact cardinality-preserving perspective shadows in
   both `W0` and `W1`.
3. `H3` (dual middle-part cubic cherry energy): Cauchy–Schwarz on `W1`- and
   `W2`-incidences yields `η² |S|³` lower bounds on both second-moment degree
   sums.
4. `H4` (saturated perspective-anchored rainbow curve capture): given all three
   structural invariants, a bounded-degree nonzero polynomial captures linearly
   many points of `W0`.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3

open EuclideanGeometry MvPolynomial Finset
open scoped BigOperators Classical

/-- Four-part saturation: every four-point rainbow line of `B` meets `S`
exclusively inside `W0 ∪ W1 ∪ W2 ∪ W3`. -/
def H1 : Prop :=
  ∀ (S W0 W1 W2 W3 : Finset ℝ²),
    W0 ⊆ S → W1 ⊆ S → W2 ⊆ S → W3 ⊆ S →
    Disjoint W0 W1 → Disjoint W0 W2 → Disjoint W0 W3 →
    Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
    ∀ B : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        (W0.filter (fun p => p ∈ L)).card = 1 ∧
        (W1.filter (fun p => p ∈ L)).card = 1 ∧
        (W2.filter (fun p => p ∈ L)).card = 1 ∧
        (W3.filter (fun p => p ∈ L)).card = 1) →
      ∀ L ∈ B, ∀ x ∈ S, x ∈ L → x ∈ W0 ∪ W1 ∪ W2 ∪ W3

/-- Perspective apex pencil bijection: some `r₀ ∈ W3` lies on at least `η |S|`
lines of `B` whose perspective shadows on `W0` and `W1` match the star size. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η →
    ∀ (S W0 W1 W3 : Finset ℝ²),
      1 ≤ S.card → W0 ⊆ S → W1 ⊆ S → W3 ⊆ S →
      Disjoint W0 W3 → Disjoint W1 W3 →
      ∀ B : Finset (AffineSubspace ℝ ℝ²),
        η * (S.card : ℝ) ^ 2 ≤ B.card →
        (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (W0.filter (fun p => p ∈ L)).card = 1 ∧
          (W1.filter (fun p => p ∈ L)).card = 1 ∧
          (W3.filter (fun p => p ∈ L)).card = 1) →
        ∃ r₀ ∈ W3,
          η * S.card ≤ (B.filter (fun L => r₀ ∈ L)).card ∧
          (W0.filter (fun p => ∃ L ∈ B, r₀ ∈ L ∧ p ∈ L)).card =
            (B.filter (fun L => r₀ ∈ L)).card ∧
          (W1.filter (fun q => ∃ L ∈ B, r₀ ∈ L ∧ q ∈ L)).card =
            (B.filter (fun L => r₀ ∈ L)).card

/-- Dual middle-part cherry energy: both `W1` and `W2` carry at least `η² |S|³`
squared rainbow line degrees. -/
def H3 : Prop :=
  ∀ η : ℝ, 0 < η →
    ∀ (S W1 W2 : Finset ℝ²),
      W1 ⊆ S → W2 ⊆ S →
      ∀ B : Finset (AffineSubspace ℝ ℝ²),
        η * (S.card : ℝ) ^ 2 ≤ B.card →
        (∀ L ∈ B, (W1.filter (fun p => p ∈ L)).card = 1 ∧
          (W2.filter (fun p => p ∈ L)).card = 1) →
        η ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ p ∈ W1, ((B.filter (fun L => p ∈ L)).card : ℝ) ^ 2 ∧
        η ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ q ∈ W2, ((B.filter (fun L => q ∈ L)).card : ℝ) ^ 2

/-- Saturated perspective-anchored rainbow curve capture. -/
def H4 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S W0 W1 W2 W3 : Finset ℝ², N ≤ S.card →
      W0 ⊆ S → W1 ⊆ S → W2 ⊆ S → W3 ⊆ S →
      Disjoint W0 W1 → Disjoint W0 W2 → Disjoint W0 W3 →
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      NonCollinearFor 5 (S : Set ℝ²) →
      η * S.card ≤ W0.card → η * S.card ≤ W1.card →
      η * S.card ≤ W2.card → η * S.card ≤ W3.card →
      ∀ B : Finset (AffineSubspace ℝ ℝ²), η * (S.card : ℝ) ^ 2 ≤ B.card →
        (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (W0.filter (fun p => p ∈ L)).card = 1 ∧
          (W1.filter (fun p => p ∈ L)).card = 1 ∧
          (W2.filter (fun p => p ∈ L)).card = 1 ∧
          (W3.filter (fun p => p ∈ L)).card = 1) →
        (∀ p ∈ W0 ∪ W1 ∪ W2 ∪ W3, η * S.card ≤ (B.filter (fun L => p ∈ L)).card) →
        (∀ L ∈ B, ∀ x ∈ S, x ∈ L → x ∈ W0 ∪ W1 ∪ W2 ∪ W3) →
        (∃ r₀ ∈ W3,
          η * S.card ≤ (B.filter (fun L => r₀ ∈ L)).card ∧
          (W0.filter (fun p => ∃ L ∈ B, r₀ ∈ L ∧ p ∈ L)).card =
            (B.filter (fun L => r₀ ∈ L)).card ∧
          (W1.filter (fun q => ∃ L ∈ B, r₀ ∈ L ∧ q ∈ L)).card =
            (B.filter (fun L => r₀ ∈ L)).card) →
        η ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ p ∈ W1, ((B.filter (fun L => p ∈ L)).card : ℝ) ^ 2 →
        η ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ q ∈ W2, ((B.filter (fun L => q ∈ L)).card : ℝ) ^ 2 →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * S.card ≤ (W0.filter (fun p => eval (fun i => p i) F = 0)).card

lemma threshold_pos_one (N : ℕ) : 1 ≤ max 1 N := le_max_left 1 N

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H1_R2.H2 := by
  intro h1 h2 h3 h4 η hη
  obtain ⟨d, c, hc, N₀, hN₀⟩ := h4 η hη
  refine ⟨d, c, hc, max 1 N₀, ?_⟩
  intro S W0 W1 W2 W3 hN s0 s1 s2 s3 d01 d02 d03 d12 d13 d23 hNC c0 c1 c2 c3 B hBcard hBr hdeg
  have hS1 : 1 ≤ S.card := (threshold_pos_one N₀).trans hN
  have hSN₀ : N₀ ≤ S.card := (le_max_right 1 N₀).trans hN
  have hsat := h1 S W0 W1 W2 W3 s0 s1 s2 s3 d01 d02 d03 d12 d13 d23 B hBr
  have hapex := h2 η hη S W0 W1 W3 hS1 s0 s1 s3 d03 d13 B hBcard
    (fun L hL => ⟨(hBr L hL).1, (hBr L hL).2.1, (hBr L hL).2.2.1, (hBr L hL).2.2.2.2⟩)
  obtain ⟨hch1, hch2⟩ := h3 η hη S W1 W2 s1 s2 B hBcard
    (fun L hL => ⟨(hBr L hL).2.2.1, (hBr L hL).2.2.2.1⟩)
  exact hN₀ S W0 W1 W2 W3 hSN₀ s0 s1 s2 s3 d01 d02 d03 d12 d13 d23 hNC
    c0 c1 c2 c3 B hBcard hBr hdeg hsat hapex hch1 hch2

end OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3
