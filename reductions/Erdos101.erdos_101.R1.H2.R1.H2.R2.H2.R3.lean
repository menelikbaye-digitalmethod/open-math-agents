import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R2

/-!
# Bipartite degree sums and heavy-star point extraction for R1.H2.R1.H2.R2.H2

We reduce `Erdos101.erdos_101.R1.H2.R1.H2.R2.H2` (three-component heavy-core triple-line bound)
via incidence sums over `X`, `Y`, `Z` and heavy focal extraction:
- `H1`: bipartite double counting bounds `B.card` by each degree sum over `X`, `Y`, and `Z`.
- `H2`: if `η * n ^ 2 < B.card`, averaging yields heavy vertices `x₀ ∈ X`, `y₀ ∈ Y`, `z₀ ∈ Z`
  each incident to strictly more than `η * n` lines of `B`.
- `H3`: ruling out `η * n ^ 2 < B.card` with these three heavy focal stars.

Credit: @DPS0340
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R3

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Lower bounds on total `B`-degree sums over each of `X`, `Y`, and `Z`. -/
def H1 : Prop :=
  ∀ X Y Z : Finset ℝ², ∀ B : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ B, ∃ x ∈ X, ∃ y ∈ Y, ∃ z ∈ Z,
      x ≠ y ∧ z ≠ x ∧ z ≠ y ∧ line[ℝ, x, y] = L ∧ z ∈ L) →
    B.card ≤ ∑ x ∈ X, (B.filter (fun L => x ∈ L)).card ∧
    B.card ≤ ∑ y ∈ Y, (B.filter (fun L => y ∈ L)).card ∧
    B.card ≤ ∑ z ∈ Z, (B.filter (fun L => z ∈ L)).card

/-- Heavy focal star extraction in each of `X`, `Y`, `Z` whenever `η * n ^ 2 < B.card`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ n : ℕ, ∀ S X Y Z : Finset ℝ²,
    S.card ≤ n → X ⊆ S → Y ⊆ S → Z ⊆ S →
    ∀ B : Finset (AffineSubspace ℝ ℝ²),
      B.card ≤ ∑ x ∈ X, (B.filter (fun L => x ∈ L)).card →
      B.card ≤ ∑ y ∈ Y, (B.filter (fun L => y ∈ L)).card →
      B.card ≤ ∑ z ∈ Z, (B.filter (fun L => z ∈ L)).card →
      η * (n : ℝ) ^ 2 < (B.card : ℝ) →
      (∃ x₀ ∈ X, η * (n : ℝ) < ((B.filter (fun L => x₀ ∈ L)).card : ℝ) ∧
        B.card ≤ (B.filter (fun L => x₀ ∈ L)).card * X.card) ∧
      (∃ y₀ ∈ Y, η * (n : ℝ) < ((B.filter (fun L => y₀ ∈ L)).card : ℝ) ∧
        B.card ≤ (B.filter (fun L => y₀ ∈ L)).card * Y.card) ∧
      (∃ z₀ ∈ Z, η * (n : ℝ) < ((B.filter (fun L => z₀ ∈ L)).card : ℝ) ∧
        B.card ≤ (B.filter (fun L => z₀ ∈ L)).card * Z.card)

/-- Ruling out `η * n ^ 2 < B.card` with heavy focal vertices `x₀ ∈ X`, `y₀ ∈ Y`, `z₀ ∈ Z`. -/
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
          η * (n : ℝ) ^ 2 < (B.card : ℝ) →
          (∃ x₀ ∈ X, η * (n : ℝ) < ((B.filter (fun L => x₀ ∈ L)).card : ℝ)) →
          (∃ y₀ ∈ Y, η * (n : ℝ) < ((B.filter (fun L => y₀ ∈ L)).card : ℝ)) →
          (∃ z₀ ∈ Z, η * (n : ℝ) < ((B.filter (fun L => z₀ ∈ L)).card : ℝ)) →
          False

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2 h3 d η hη
  obtain ⟨N, hN⟩ := h3 d η hη
  refine ⟨N, fun n hn S X Y Z hS hNC hXS hYS hZS hX hY hZ F G H hF hG hH hFG hFH hGH hdF hdG hdH hFd hGd hHd hXF hYG hZH B hB hBX hBY hBZ => ?_⟩
  by_contra hnot
  have hgt := lt_of_not_ge hnot
  obtain ⟨hSX, hSY, hSZ⟩ := h1 X Y Z B hB
  obtain ⟨⟨x₀, hx₀, hxgt, _⟩, ⟨y₀, hy₀, hygt, _⟩, ⟨z₀, hz₀, hzgt, _⟩⟩ :=
    h2 η hη n S X Y Z hS hXS hYS hZS B hSX hSY hSZ hgt
  exact hN n hn S X Y Z hS hNC hXS hYS hZS hX hY hZ F G H hF hG hH hFG hFH hGH hdF hdG hdH hFd hGd hHd hXF hYG hZH B hB hBX hBY hBZ hgt
    ⟨x₀, hx₀, hxgt⟩ ⟨y₀, hy₀, hygt⟩ ⟨z₀, hz₀, hzgt⟩

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R3
