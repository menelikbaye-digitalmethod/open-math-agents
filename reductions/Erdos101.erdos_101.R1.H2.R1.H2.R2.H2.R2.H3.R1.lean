import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R2
import Mathlib

/-!
# Counting lines spanned by two point classes (`R1.H2.R1.H2.R2.H2.R2.H3.R1`)

`H1` is a counting lemma: every line of a family `B` spanned by a point of `X` and a point
of `Y` is the image of a pair in `X ×ˢ Y`, so `B.card ≤ X.card * Y.card`.

`H2` is the step with this bound for its triple-line family `B` as an additional premise.
The glue discharges the premise from `H1`, forgetting the third point of each line.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R2_H3_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Lines spanned by a point of `X` and a point of `Y` number at most `X.card * Y.card`. -/
def H1 : Prop :=
  ∀ (X Y : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ B, ∃ x ∈ X, ∃ y ∈ Y, line[ℝ, x, y] = L) →
    B.card ≤ X.card * Y.card

/-- The step with the counting bound as a premise. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S X Y Z : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
      X ⊆ S → Y ⊆ S → Z ⊆ S →
      η * (n : ℝ) ≤ X.card → η * (n : ℝ) ≤ Y.card → η * (n : ℝ) ≤ Z.card →
      ∀ F G H : MvPolynomial (Fin 2) ℝ,
        Irreducible F → Irreducible G → Irreducible H →
        ¬ Associated F G → ¬ Associated F H → ¬ Associated G H →
        2 ≤ F.totalDegree → 2 ≤ G.totalDegree → 2 ≤ H.totalDegree →
        F.totalDegree ≤ d → G.totalDegree ≤ d → H.totalDegree ≤ d →
        (∀ p ∈ X, eval (fun i => p i) F = 0) →
        (∀ p ∈ Y, eval (fun i => p i) G = 0) →
        (∀ p ∈ Z, eval (fun i => p i) H = 0) →
        ∀ B : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ B, ∃ x ∈ X, ∃ y ∈ Y, ∃ z ∈ Z,
            x ≠ y ∧ z ≠ x ∧ z ≠ y ∧ line[ℝ, x, y] = L ∧ z ∈ L) →
            B.card ≤ X.card * Y.card →
          (∀ p ∈ X, η * (n : ℝ) ≤ (B.filter (fun L => p ∈ L)).card) →
          (∀ p ∈ Y, η * (n : ℝ) ≤ (B.filter (fun L => p ∈ L)).card) →
          (∀ p ∈ Z, η * (n : ℝ) ≤ (B.filter (fun L => p ∈ L)).card) →
          (∀ p ∈ S, 2 * (B.filter (fun L => p ∈ L)).card ≤ S.card - 1) →
          6 * B.card ≤ S.card * (S.card - 1) →
          ∀ t : ℝ, (∀ p ∈ S, ∀ q ∈ S, p 0 + t * p 1 = q 0 + t * q 1 → p = q) →
          (B.card : ℝ) ≤ η * (n : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R2.H3 := by
  intro h1 h2 d δ hδ
  obtain ⟨N, hN⟩ := h2 d δ hδ
  exact ⟨N, fun n hn S X Y Z hSn h5 hX hY hZ hXc hYc hZc F G H hF hG hH hFG hFH hGH hF2 hG2 hH2 hFd hGd hHd hFX hGY hHZ B hB hpX hpY hpZ hpS h6 t ht =>
    hN n hn S X Y Z hSn h5 hX hY hZ hXc hYc hZc F G H hF hG hH hFG hFH hGH hF2 hG2 hH2 hFd hGd hHd hFX hGY hHZ B hB (h1 X Y B (fun L hL => by obtain ⟨x, hx, y, hy, z, hz, -, -, -, he, -⟩ := hB L hL; exact ⟨x, hx, y, hy, he⟩)) hpX hpY hpZ hpS h6 t ht⟩

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R2_H3_R1
