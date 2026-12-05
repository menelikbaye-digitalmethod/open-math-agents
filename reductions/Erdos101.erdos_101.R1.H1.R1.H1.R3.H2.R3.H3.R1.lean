import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R3
import Mathlib

/-!
# Counting lines spanned by two point classes (`R1.H1.R1.H1.R3.H2.R3.H3.R1`)

`H1` is a counting lemma: every line of a family `B` spanned by a point of `X` and a point
of `Y` is the image of a pair in `X ×ˢ Y`, so `B.card ≤ X.card * Y.card`.

`H2` is the step with this bound for its line family `A` (each line is spanned by two points
of `W \ B`) as an additional premise, `A.card ≤ (W \ B).card ^ 2`. The glue discharges the
premise from `H1` with `X = Y = W \ B`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R3_H3_R1

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

/-- Lines spanned by a point of `X` and a point of `Y` number at most `X.card * Y.card`. -/
def H1 : Prop :=
  ∀ (X Y : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ B, ∃ x ∈ X, ∃ y ∈ Y, line[ℝ, x, y] = L) →
    B.card ≤ X.card * Y.card

/-- The step with the counting bound as a premise. -/
def H2 : Prop :=
  ∀ C : ℕ, ∀ ρ : ℝ, 0 < ρ → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ W B Uhi : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
    B ⊆ W → (B.card : ℝ) ^ 2 ≤ (C : ℝ) * W.card → Uhi ⊆ W \ B →
    ∀ χ : ℝ² → Fin 12,
    ∀ A Ahi : Finset (AffineSubspace ℝ ℝ²), Ahi ⊆ A →
      ρ * (W.card : ℝ) ^ 2 ≤ (A.card : ℝ) →
      (2 * ρ / 3) * (W.card : ℝ) ^ 2 ≤ (Ahi.card : ℝ) →
      (9 * ρ ^ 2) * (W.card : ℝ) ^ 3 ≤
        ∑ p ∈ W \ B, ((A.filter (fun L => p ∈ L)).card : ℝ) ^ 2 →
      (∀ p ∈ Uhi, ρ * (W.card : ℝ) ≤ ((A.filter (fun L => p ∈ L)).card : ℝ)) →
      (∀ L ∈ Ahi, ∃ p ∈ Uhi, p ∈ L) →
      (∀ L ∈ A, (∀ q ∈ B, q ∉ L) ∧
        ∃ p₁ ∈ W \ B, ∃ p₂ ∈ W \ B, ∃ p₃ ∈ W \ B,
          p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ L = line[ℝ, p₁, p₂] ∧ p₃ ∈ L ∧
          ∃ w : Fin 12 → ℝ², Function.Injective w ∧ (∀ i, w i ∈ B ∧ χ (w i) = i) ∧
            line[ℝ, w 0, w 1] ≠ line[ℝ, w 2, w 3] ∧ p₁ ∈ line[ℝ, w 0, w 1] ∧ p₁ ∈ line[ℝ, w 2, w 3] ∧
            line[ℝ, w 4, w 5] ≠ line[ℝ, w 6, w 7] ∧ p₂ ∈ line[ℝ, w 4, w 5] ∧ p₂ ∈ line[ℝ, w 6, w 7] ∧
            line[ℝ, w 8, w 9] ≠ line[ℝ, w 10, w 11] ∧ p₃ ∈ line[ℝ, w 8, w 9] ∧ p₃ ∈ line[ℝ, w 10, w 11]) →
      A.card ≤ (W \ B).card * (W \ B).card →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c * (W.card : ℝ) ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R3.H3 := by
  intro h1 h2 C ρ hρ
  obtain ⟨d, c, hc, N, hN⟩ := h2 C ρ hρ
  exact ⟨d, c, hc, N, fun W B Uhi hW h5 hB hBc hU χ A Ahi hAA hA1 hA2 hsum hUhi hAhi hA =>
    hN W B Uhi hW h5 hB hBc hU χ A Ahi hAA hA1 hA2 hsum hUhi hAhi hA (h1 (W \ B) (W \ B) A (fun L hL => by
      obtain ⟨-, p₁, h₁, p₂, h₂, -, -, -, -, -, he, -⟩ := hA L hL
      exact ⟨p₁, h₁, p₂, h₂, he.symm⟩))⟩

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R3_H3_R1
