import OMAReductions.R_EuclidNumbers_euclid_numbers_are_square_free_R1

-- Reduction EuclidNumbers.euclid_numbers_are_square_free.R1.H2.R1 of step EuclidNumbers.euclid_numbers_are_square_free.R1.H2
-- Credit: @Oceanswave

/-!
# Prime-Prefix Elimination and Bounded Modular Product Form (`EuclidNumbers`)

Eliminates `EuclidNumbers.Euclid` from `OMA.R_EuclidNumbers_euclid_numbers_are_square_free_R1.H2`,
discharges the six initial prime Euclid numbers `E₀..E₅ ∈ {2, 3, 7, 31, 211, 2311}` (starting at
the first composite Euclid number `E₆ = 30031`), adds the upper bound `q ^ 2 ≤ E_n`, and recasts
`¬ q ^ 2 ∣ E_n` equivalently as the `ZMod (q ^ 2)` product condition
`(∏ i ∈ Finset.range n, (Nat.nth Nat.Prime i : ZMod (q ^ 2))) ≠ -1`.
-/

namespace OMA.R_EuclidNumbers_euclid_numbers_are_square_free_R1_H2_R1

def H1 : Prop :=
  (∀ n q : ℕ, 6 ≤ n → q.Prime → Nat.nth Nat.Prime n ≤ q →
    q ^ 2 ≤ 1 + ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i →
    (∏ i ∈ Finset.range n, (Nat.nth Nat.Prime i : ZMod (q ^ 2))) ≠ -1) →
  (∀ n q : ℕ, q.Prime → Nat.nth Nat.Prime n ≤ q → ¬ q ^ 2 ∣ EuclidNumbers.Euclid n)

def H2 : Prop :=
  ∀ n q : ℕ, 6 ≤ n → q.Prime → Nat.nth Nat.Prime n ≤ q →
    q ^ 2 ≤ 1 + ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i →
    (∏ i ∈ Finset.range n, (Nat.nth Nat.Prime i : ZMod (q ^ 2))) ≠ -1

theorem main : H1 → H2 → OMA.R_EuclidNumbers_euclid_numbers_are_square_free_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_EuclidNumbers_euclid_numbers_are_square_free_R1_H2_R1
