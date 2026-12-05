import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3

/-!
# Focal-triangle three-web non-focal line abundance and general-position shear reduction

We reduce `Erdos101.erdos_101.R1.H1.R3.H2` into four steps:
- `H1`: each focal pencil satisfies the upper bound `3 * |P_i| ≤ |S| - 1`, and every point
  `p ∈ W` lies on at least `η * |S| - 3` four-point lines of `S` avoiding all three focal
  vertices `q1, q2, q3`.
- `H2`: planar three-web transversality bounds `|W|` by each pairwise product `|P_i| * |P_j|`,
  and incidence double counting produces a global family `A0` of four-point lines avoiding
  `{q1, q2, q3}` with `(η * |S| - 3) * |W| ≤ 4 * |A0|`.
- `H3`: general-position horizontal shear projection `p ↦ p 0 + t * p 1` injective on `S`.
- `H4`: bounded-degree algebraic curve capture on a focal-triangle three-web equipped with
  these focal pencil upper bounds, dense non-focal four-point line family `A0`, and
  injective shear coordinate `t`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Upper bounds on all three focal pencils together with non-focal four-point line stars
at every point of `W`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ S W : Finset ℝ², W ⊆ S →
    ∀ q1 q2 q3 : ℝ², q1 ∈ S → q2 ∈ S → q3 ∈ S →
      ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) →
      (∀ p ∈ W, p ∉ line[ℝ, q1, q2] ∧ p ∉ line[ℝ, q2, q3] ∧ p ∉ line[ℝ, q3, q1] ∧
        line[ℝ, q1, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, q2, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, q3, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      (∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * S.card ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      3 * (W.image (fun p => line[ℝ, q1, p])).card ≤ S.card - 1 ∧
      3 * (W.image (fun p => line[ℝ, q2, p])).card ≤ S.card - 1 ∧
      3 * (W.image (fun p => line[ℝ, q3, p])).card ≤ S.card - 1 ∧
      ∀ p ∈ W, ∃ A' : Finset (AffineSubspace ℝ ℝ²), η * S.card - 3 ≤ A'.card ∧
        ∀ L ∈ A', p ∈ L ∧ q1 ∉ L ∧ q2 ∉ L ∧ q3 ∉ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)

/-- Pairwise focal-pencil product bounds from three-web transversality together with a
global dense family `A0` of four-point lines avoiding `{q1, q2, q3}`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ S W : Finset ℝ², W ⊆ S →
    ∀ q1 q2 q3 : ℝ², ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) →
      (∀ p ∈ W, p ∉ line[ℝ, q1, q2] ∧ p ∉ line[ℝ, q2, q3] ∧ p ∉ line[ℝ, q3, q1]) →
      (∀ p ∈ W, ∃ A' : Finset (AffineSubspace ℝ ℝ²), η * S.card - 3 ≤ A'.card ∧
        ∀ L ∈ A', p ∈ L ∧ q1 ∉ L ∧ q2 ∉ L ∧ q3 ∉ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      W.card ≤ (W.image (fun p => line[ℝ, q1, p])).card * (W.image (fun p => line[ℝ, q2, p])).card ∧
      W.card ≤ (W.image (fun p => line[ℝ, q2, p])).card * (W.image (fun p => line[ℝ, q3, p])).card ∧
      W.card ≤ (W.image (fun p => line[ℝ, q3, p])).card * (W.image (fun p => line[ℝ, q1, p])).card ∧
      ∃ A0 : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ A0, q1 ∉ L ∧ q2 ∉ L ∧ q3 ∉ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
        (η * (S.card : ℝ) - 3) * (W.card : ℝ) ≤ 4 * (A0.card : ℝ)

/-- General-position horizontal shear projection separating every pair of points in `S`. -/
def H3 : Prop :=
  ∀ S : Finset ℝ², ∃ t : ℝ, ∀ p ∈ S, ∀ q ∈ S, p 0 + t * p 1 = q 0 + t * q 1 → p = q

/-- Bounded-degree algebraic curve capture on a focal-triangle three-web equipped with
focal-pencil upper bounds, pairwise product bounds, a dense non-focal line family `A0`,
and an injective shear coordinate `t`. -/
def H4 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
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
        ∀ A0 : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ A0, q1 ∉ L ∧ q2 ∉ L ∧ q3 ∉ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
          (η * (S.card : ℝ) - 3) * (W.card : ℝ) ≤ 4 * (A0.card : ℝ) →
        ∀ t : ℝ, (∀ p ∈ S, ∀ q ∈ S, p 0 + t * p 1 = q 0 + t * q 1 → p = q) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * S.card ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H1_R3.H2 := by
  intro h1 h2 h3 h4 η hη
  obtain ⟨d, c, hc, N, hcap⟩ := h4 η hη
  refine ⟨d, c, hc, N, ?_⟩
  intro S W hN hWS hS hW q1 q2 q3 hq1 hq2 hq3 hnc hweb hstars
  dsimp only
  intro hd12 hd23 hd31 hP1 hP2 hP3 _ _ _
  obtain ⟨hu1, hu2, hu3, hstars'⟩ := h1 η hη S W hWS q1 q2 q3 hq1 hq2 hq3 hnc hweb hstars
  obtain ⟨hp12, hp23, hp31, A0, hA0, hA0card⟩ :=
    h2 η hη S W hWS q1 q2 q3 hnc (fun p hp => ⟨(hweb p hp).1, (hweb p hp).2.1, (hweb p hp).2.2.1⟩) hstars'
  obtain ⟨t, ht⟩ := h3 S
  exact hcap S W hN hWS hS hW q1 q2 q3 hq1 hq2 hq3 hnc hweb hstars
    hd12 hd23 hd31 hP1 hP2 hP3 hu1 hu2 hu3 hp12 hp23 hp31 A0 hA0 hA0card t ht

end OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2
