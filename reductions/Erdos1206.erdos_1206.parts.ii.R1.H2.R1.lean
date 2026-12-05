import OMAReductions.R_Erdos1206_erdos_1206_parts_ii_R1

namespace OMA.R_Erdos1206_erdos_1206_parts_ii_R1_H2_R1

open scoped Classical

/--
Reduces the Pure-`ℕ` Linear-Count Cube-Sidon Core `OMA.R_Erdos1206_erdos_1206_parts_ii_R1.H2` by:
1. replacing the set `A : Set ℕ` and filtered range counts with a strictly increasing sequence
   `f : ℕ → ℕ` (`StrictMono f`) of linear upper growth `∃ K K₀, 1 ≤ K ∧ ∀ k ≥ K₀, f k ≤ K * k`;
2. symmetry-breaking the 4-variable Sidon condition into strictly ordered index collisions
   `i < k → k ≤ l → l < j → (f i) ^ 3 + (f j) ^ 3 ≠ (f k) ^ 3 + (f l) ^ 3`.
-/
def H1 : Prop :=
  (∃ f : ℕ → ℕ, StrictMono f ∧
    (∀ i j k l : ℕ, i < k → k ≤ l → l < j → (f i) ^ 3 + (f j) ^ 3 ≠ (f k) ^ 3 + (f l) ^ 3) ∧
    ∃ K K₀ : ℕ, 1 ≤ K ∧ ∀ k : ℕ, K₀ ≤ k → f k ≤ K * k) →
  (
    ∃ A : Set ℕ,
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
        a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3 → (a = c ∧ b = d) ∨ (a = d ∧ b = c)) ∧
      ∃ K N0 : ℕ, 1 ≤ K ∧ ∀ N : ℕ, N0 ≤ N →
        N ≤ K * ((Finset.range N).filter (· ∈ A)).card
  )

def H2 : Prop :=
  ∃ f : ℕ → ℕ, StrictMono f ∧
    (∀ i j k l : ℕ, i < k → k ≤ l → l < j → (f i) ^ 3 + (f j) ^ 3 ≠ (f k) ^ 3 + (f l) ^ 3) ∧
    ∃ K K₀ : ℕ, 1 ≤ K ∧ ∀ k : ℕ, K₀ ≤ k → f k ≤ K * k

theorem main : H1 → H2 → OMA.R_Erdos1206_erdos_1206_parts_ii_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1206_erdos_1206_parts_ii_R1_H2_R1
