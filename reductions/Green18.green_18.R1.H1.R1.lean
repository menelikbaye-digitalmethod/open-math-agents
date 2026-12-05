import OMAReductions.R_Green18_green_18_R1

/-!
# Reduction Green18.green_18.R1.H1.R1: even vs odd order non-abelian groups

The parent is Austin's counting lower bound on naive corners in every
sufficiently large finite non-abelian group. That family splits into
even-order groups (H1) and odd-order groups (H2). A common density
constant and size threshold are recovered by taking the min and max.
-/

-- Credit: @josephabickel

open Finset

namespace OMA.R_Green18_green_18_R1_H1_R1

def H1 : Prop :=
  ∀ α > (0 : ℝ), ∃ c > (0 : ℝ), ∃ m₀ : ℕ,
    ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (A : Finset (G × G)),
      (∃ a b : G, a * b ≠ b * a) →
      Even (Fintype.card G) →
      Fintype.card G ≥ m₀ →
      (A.card : ℝ) ≥ α * (Fintype.card G) ^ 2 →
      (Green18.numNaiveCorners A : ℝ) ≥ c * (Fintype.card G) ^ 3

def H2 : Prop :=
  ∀ α > (0 : ℝ), ∃ c > (0 : ℝ), ∃ m₀ : ℕ,
    ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (A : Finset (G × G)),
      (∃ a b : G, a * b ≠ b * a) →
      Odd (Fintype.card G) →
      Fintype.card G ≥ m₀ →
      (A.card : ℝ) ≥ α * (Fintype.card G) ^ 2 →
      (Green18.numNaiveCorners A : ℝ) ≥ c * (Fintype.card G) ^ 3

theorem main : H1 → H2 → OMA.R_Green18_green_18_R1.H1 := by
  intro heven hodd α hα
  obtain ⟨c1, hc1, m1, k1⟩ := heven α hα
  obtain ⟨c2, hc2, m2, k2⟩ := hodd α hα
  refine ⟨min c1 c2, lt_min hc1 hc2, max m1 m2, ?_⟩
  intro G _ _ _ A hna hcard hA
  have hm : max m1 m2 ≤ Fintype.card G := hcard
  have hnn : 0 ≤ (Fintype.card G : ℝ) ^ 3 := by positivity
  rcases Nat.even_or_odd (Fintype.card G) with hpar | hpar
  · have hbound := k1 G A hna hpar (le_trans (le_max_left m1 m2) hm) hA
    have hle : (min c1 c2 : ℝ) ≤ c1 := min_le_left _ _
    nlinarith
  · have hbound := k2 G A hna hpar (le_trans (le_max_right m1 m2) hm) hA
    have hle : (min c1 c2 : ℝ) ≤ c2 := min_le_right _ _
    nlinarith

end OMA.R_Green18_green_18_R1_H1_R1
