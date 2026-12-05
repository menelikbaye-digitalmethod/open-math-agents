import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R1_H2_R1
import Mathlib

/-!
# Lines spanned by two point classes (`R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1`)

`H1` is a counting lemma: if every line of a family `B` is spanned by a point of `X` and a point
of `Y`, then `B` lies in the image of `X ×ˢ Y` under `(x, y) ↦ line[ℝ, x, y]`, so
`B.card ≤ X.card * Y.card`.

`H2` is the step `R1.H2.R1.H2.R3.H2.R1.H2.R1.H2` with the statement of `H1` as an additional leading premise; this is the
counting fact the step's line and point families need. `main` applies `H2` to the proof of `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Lines spanned by a point of `X` and a point of `Y` number at most `X.card * Y.card`. -/
def H1 : Prop :=
  ∀ (X Y : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ B, ∃ x ∈ X, ∃ y ∈ Y, L = line[ℝ, x, y]) →
    B.card ≤ X.card * Y.card

/-- The step with the counting fact of `H1` as a leading premise. -/
def H2 : Prop :=
  (∀ (X Y : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
      (∀ L ∈ B, ∃ x ∈ X, ∃ y ∈ Y, L = line[ℝ, x, y]) →
      B.card ≤ X.card * Y.card) →
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ F G H : MvPolynomial (Fin 2) ℝ,
      Irreducible (map (algebraMap ℝ ℂ) F) → Irreducible (map (algebraMap ℝ ℂ) G) →
      Irreducible (map (algebraMap ℝ ℂ) H) → ¬ Associated F G →
      2 ≤ F.totalDegree → 2 ≤ G.totalDegree → 2 ≤ H.totalDegree →
      F.totalDegree ≤ d → G.totalDegree ≤ d → H.totalDegree ≤ d →
      ∀ U V W : Finset ℝ², U.card ≤ n → V.card ≤ n → W.card ≤ n → Disjoint U V →
        (∀ u ∈ U, eval (fun i => u i) F = 0) →
        (∀ v ∈ V, eval (fun i => v i) G = 0) →
        (∀ z ∈ W, eval (fun i => z i) H = 0) →
        ((∑ z ∈ W, ((U ×ˢ V).filter (fun p =>
          z ≠ p.1 ∧ z ≠ p.2 ∧ z ∈ line[ℝ, p.1, p.2])).card : ℕ) : ℝ) ≤ ε * (n : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2
  unfold H2 at h2
  unfold OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R1_H2_R1.H2
  exact h2 h1

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1
