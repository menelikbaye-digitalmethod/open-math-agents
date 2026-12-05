import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R2

/-!
# Triple-line pencil/pair counting and general-position shear for R1.H2.R1.H2.R2.H2

We reduce `Erdos101.erdos_101.R1.H2.R1.H2.R2.H2` (three-distinct-component heavy-core triple-line
bound) into three steps:
- `H1`: every point `p ∈ S` satisfies `2 * (B.filter (p ∈ ·)).card ≤ S.card - 1`, and global
  double counting yields `6 * B.card ≤ S.card * (S.card - 1)`.
- `H2`: general-position horizontal shear projection injective on `S`.
- `H3`: three-component heavy-core triple-line bound equipped with these pencil/pair bounds
  and injective shear coordinate `t`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R2

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Triple-line pencil bound at every point of `S` and global pair bound `6 * |B| ≤ |S|*(|S|-1)`. -/
def H1 : Prop :=
  ∀ S X Y Z : Finset ℝ², X ⊆ S → Y ⊆ S → Z ⊆ S →
    ∀ B : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ B, ∃ x ∈ X, ∃ y ∈ Y, ∃ z ∈ Z,
        x ≠ y ∧ z ≠ x ∧ z ≠ y ∧ line[ℝ, x, y] = L ∧ z ∈ L) →
      (∀ p ∈ S, 2 * (B.filter (fun L => p ∈ L)).card ≤ S.card - 1) ∧
      6 * B.card ≤ S.card * (S.card - 1)

/-- General-position horizontal shear projection separating every pair of points in `S`. -/
def H2 : Prop :=
  ∀ S : Finset ℝ², ∃ t : ℝ, ∀ p ∈ S, ∀ q ∈ S, p 0 + t * p 1 = q 0 + t * q 1 → p = q

/-- Three-component heavy-core triple-line bound equipped with pencil/pair bounds and shear `t`. -/
def H3 : Prop :=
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
          (∀ p ∈ X, η * (n : ℝ) ≤ (B.filter (fun L => p ∈ L)).card) →
          (∀ p ∈ Y, η * (n : ℝ) ≤ (B.filter (fun L => p ∈ L)).card) →
          (∀ p ∈ Z, η * (n : ℝ) ≤ (B.filter (fun L => p ∈ L)).card) →
          (∀ p ∈ S, 2 * (B.filter (fun L => p ∈ L)).card ≤ S.card - 1) →
          6 * B.card ≤ S.card * (S.card - 1) →
          ∀ t : ℝ, (∀ p ∈ S, ∀ q ∈ S, p 0 + t * p 1 = q 0 + t * q 1 → p = q) →
          (B.card : ℝ) ≤ η * (n : ℝ) ^ 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2 h3 d η hη
  obtain ⟨N, hN⟩ := h3 d η hη
  refine ⟨N, fun n hn S X Y Z hS hNC hXS hYS hZS hX hY hZ F G H hF hG hH hFG hFH hGH hdF hdG hdH hFd hGd hHd hXF hYG hZH B hB hBX hBY hBZ => ?_⟩
  obtain ⟨hpencil, hpair⟩ := h1 S X Y Z hXS hYS hZS B hB
  obtain ⟨t, ht⟩ := h2 S
  exact hN n hn S X Y Z hS hNC hXS hYS hZS hX hY hZ F G H hF hG hH hFG hFH hGH hdF hdG hdH hFd hGd hHd hXF hYG hZH B hB hBX hBY hBZ hpencil hpair t ht

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R2
