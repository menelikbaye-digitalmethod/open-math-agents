import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2
import Mathlib

/-!
# Anchor-Meeting Rich-Line Elimination Reduction for `Erdos101.R3.H2.R2.H2.R3`

Every anchor `b ∈ B` meets at most `|T|` four-point lines of `T`, so at most `|B| * |T|`
four-point lines of `T` contain any point of `B`. When `|B|^2 ≤ C * |T|` and `|T|` is large,
any counterexample `|T|^2 ≤ s * ncard(L_4(T))` yields a quadratic-density subfamily `A` of
four-point lines of `T` completely disjoint from `B`, forcing every `p ∈ T \ B` to lie on
lines through four pairwise distinct anchors of `B`.
-/

-- Credit: @DPS0340

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3

open EuclideanGeometry Finset
open scoped Classical

/-- Upper bound on the number of four-point lines of `T` meeting an anchor subset `B`. -/
def H1 : Prop :=
  ∀ (T B : Finset ℝ²) (L4 : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ L4, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
    (L4.filter (fun L => ∃ b ∈ B, b ∈ L)).card ≤ B.card * T.card

/-- Clean-anchor deletion sparsity under anchor-disjoint quadratic rich-line density. -/
def H2 : Prop :=
  ∀ s C : ℕ, 0 < s → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    (∀ G ⊆ B,
      let U := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d])
      (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
        3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
        ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ, a, b] = L) →
      T.card ^ 2 ≤ s * U.card ^ 2) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ ∀ b ∈ B, b ∉ L) →
      2 * s * A.card < T.card ^ 2

lemma four_finite (T : Finset ℝ²) :
    (linesWithPointsFor 4 (T : Set ℝ²)).Finite := by
  apply (T.finite_toSet.image2 (fun p q => line[ℝ, p, q]) T.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R2.H2 := by
  intro h1 h2 s C hs
  obtain ⟨N0, hN0⟩ := h2 s C hs
  refine ⟨max N0 (4 * C * s ^ 2 + 1), fun T B hNT hcol hBT hB2 hgen hclean => ?_⟩
  by_contra! hge
  have hN0_le : N0 ≤ T.card := (le_max_left _ _).trans hNT
  have hlarge : 4 * C * s ^ 2 + 1 ≤ T.card := (le_max_right _ _).trans hNT
  let L4 : Finset (AffineSubspace ℝ ℝ²) := (four_finite T).toFinset
  have hL4_mem : ∀ L ∈ L4, L ∈ linesWithPointsFor 4 (T : Set ℝ²) :=
    fun L hL => (four_finite T).mem_toFinset.mp hL
  have hncard : (linesWithPointsFor 4 (T : Set ℝ²)).ncard = L4.card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext L
    simp [L4]
  rw [hncard] at hge
  let A := L4.filter (fun L => ¬ ∃ b ∈ B, b ∈ L)
  have hpart : (L4.filter (fun L => ∃ b ∈ B, b ∈ L)).card + A.card = L4.card :=
    Finset.card_filter_add_card_filter_not (p := fun L => ∃ b ∈ B, b ∈ L) (s := L4)
  have hmeet : (L4.filter (fun L => ∃ b ∈ B, b ∈ L)).card ≤ B.card * T.card :=
    h1 T B L4 hL4_mem
  have hBT_sq : (2 * s * (B.card * T.card)) ^ 2 < (T.card ^ 2) ^ 2 := by
    have h1_sq : (2 * s * (B.card * T.card)) ^ 2 = 4 * s ^ 2 * B.card ^ 2 * T.card ^ 2 := by ring
    have h2_le : 4 * s ^ 2 * B.card ^ 2 * T.card ^ 2 ≤ 4 * C * s ^ 2 * T.card * T.card ^ 2 := by
      have := Nat.mul_le_mul_left (4 * s ^ 2) hB2
      have := Nat.mul_le_mul_right (T.card ^ 2) this
      linarith
    have hTpos : 0 < T.card ^ 2 := by nlinarith
    have h3_lt : 4 * C * s ^ 2 * T.card * T.card ^ 2 < T.card * T.card * T.card ^ 2 := by
      have hlt1 : 4 * C * s ^ 2 < T.card := by omega
      have hlt2 : 4 * C * s ^ 2 * T.card < T.card * T.card :=
        Nat.mul_lt_mul_of_pos_right hlt1 (by omega)
      exact Nat.mul_lt_mul_of_pos_right hlt2 hTpos
    nlinarith
  have hBT_lt : 2 * s * (B.card * T.card) < T.card ^ 2 := by
    by_contra! hle
    have := Nat.pow_le_pow_left hle 2
    omega
  have hA_clean : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ ∀ b ∈ B, b ∉ L := by
    intro L hL
    dsimp only [A] at hL
    rw [Finset.mem_filter] at hL
    exact ⟨hL4_mem L hL.1, fun b hb hbL => hL.2 ⟨b, hb, hbL⟩⟩
  have hA_small := hN0 T B hN0_le hcol hBT hB2 hgen hclean A hA_clean
  nlinarith

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3
