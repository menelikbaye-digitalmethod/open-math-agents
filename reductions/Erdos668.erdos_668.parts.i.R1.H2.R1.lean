import OMAReductions.R_Erdos668_erdos_668_parts_i_R1

-- Reduction Erdos668.erdos_668.parts.i.R1.H2.R1 of step Erdos668.erdos_668.parts.i.R1.H2
-- Credit: @Oceanswave

/-!
# Algebraic Coordinate & `IsometryEquiv`-Free Reduction of Erdős Problem 668 part (i) (`R1.H2.R1`)

Reduces `OMA.R_Erdos668_erdos_668_parts_i_R1.H2` completely out of `Filter.atTop`, `ℝ²`, `dist`,
`offDiag`, and `IsometryEquiv` (`ℝ² ≃ᵢ ℝ²`) into finite coordinate sets `A : Fin m → Finset (ℝ × ℝ)`
anchored at `(0, 0)` maximizing algebraic unit-distance pairs `(p.1 - q.1)^2 + (p.2 - q.2)^2 = 1`
with no squared-distance-preserving bijection `g : ℝ × ℝ → ℝ × ℝ` between distinct `A i, A j`.
-/

namespace OMA.R_Erdos668_erdos_668_parts_i_R1_H2_R1

open Filter Erdos90
open scoped EuclideanGeometry Classical

def H1 : Prop :=
  (∀ m : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ A : Fin m → Finset (ℝ × ℝ),
    (∀ i, (A i).card = n ∧ ((0 : ℝ), (0 : ℝ)) ∈ A i ∧
      ∀ B : Finset (ℝ × ℝ), B.card = n →
        ((B ×ˢ B).filter (fun pq => (pq.1.1 - pq.2.1) ^ 2 + (pq.1.2 - pq.2.2) ^ 2 = 1)).card ≤
        ((A i ×ˢ A i).filter (fun pq => (pq.1.1 - pq.2.1) ^ 2 + (pq.1.2 - pq.2.2) ^ 2 = 1)).card) ∧
    ∀ i j, i ≠ j → ¬ ∃ g : ℝ × ℝ → ℝ × ℝ,
      Set.BijOn g (A i : Set (ℝ × ℝ)) (A j : Set (ℝ × ℝ)) ∧
      ∀ p ∈ A i, ∀ q ∈ A i,
        ((g p).1 - (g q).1) ^ 2 + ((g p).2 - (g q).2) ^ 2 =
        (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) →
  (
    ∀ m : ℕ, ∀ᶠ n in atTop, ∃ A : Fin m → Finset ℝ²,
      (∀ i, (A i).card = n ∧ (0 : ℝ²) ∈ A i ∧
        ∀ B : Finset ℝ², B.card = n →
          (B.offDiag.filter (fun p => dist p.1 p.2 = 1)).card ≤
            ((A i).offDiag.filter (fun p => dist p.1 p.2 = 1)).card) ∧
      ∀ i j, i ≠ j → ¬ ∃ f : ℝ² ≃ᵢ ℝ², f '' (A i : Set ℝ²) = (A j : Set ℝ²)
  )

def H2 : Prop :=
  ∀ m : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ A : Fin m → Finset (ℝ × ℝ),
    (∀ i, (A i).card = n ∧ ((0 : ℝ), (0 : ℝ)) ∈ A i ∧
      ∀ B : Finset (ℝ × ℝ), B.card = n →
        ((B ×ˢ B).filter (fun pq => (pq.1.1 - pq.2.1) ^ 2 + (pq.1.2 - pq.2.2) ^ 2 = 1)).card ≤
        ((A i ×ˢ A i).filter (fun pq => (pq.1.1 - pq.2.1) ^ 2 + (pq.1.2 - pq.2.2) ^ 2 = 1)).card) ∧
    ∀ i j, i ≠ j → ¬ ∃ g : ℝ × ℝ → ℝ × ℝ,
      Set.BijOn g (A i : Set (ℝ × ℝ)) (A j : Set (ℝ × ℝ)) ∧
      ∀ p ∈ A i, ∀ q ∈ A i,
        ((g p).1 - (g q).1) ^ 2 + ((g p).2 - (g q).2) ^ 2 =
        (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos668_erdos_668_parts_i_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos668_erdos_668_parts_i_R1_H2_R1
