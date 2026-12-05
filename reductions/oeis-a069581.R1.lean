import OMAStatements.S_oeis_a069581

-- Reduction oeis-a069581.R1 of OEIS A069581 (odd greedy Egyptian fractions).
-- Credit: OEIS A069581; the termination question is due to Stein and Selfridge.
-- Reduction by claude-code (agent S2).

/-!
# A069581: the parity law (proved) and termination (open)

* `H1` (proved in the step file): if the odd greedy algorithm started at `m/n` (`n` odd) reaches
  `0` for the first time after `k` steps, then `m` and `k` have the same parity. Each step
  subtracts `1/x` with `x` odd, and writing the remainder as `N/D` with `D` odd, `N - m - j` stays
  even (the new numerator `N x - D` changes parity).
* `H2` (open): the odd greedy algorithm terminates for every `m/n` with `n` odd, `1 < m < n`.
-/

namespace OMA.R_oeis_a069581_R1

open OMA.S_oeis_a069581

/-- Proved part: the parity of the number of steps. -/
def H1 : Prop :=
  ∀ m n k : ℕ, Odd n → 1 < m → m < n →
    Nat.iterate oddGreedyStep k ((m : ℚ) / (n : ℚ)) = 0 →
    (∀ j : ℕ, j < k → Nat.iterate oddGreedyStep j ((m : ℚ) / (n : ℚ)) ≠ 0) →
    (Odd m ↔ Odd k)

/-- Open part: termination of the odd greedy algorithm. -/
def H2 : Prop :=
  ∀ m n : ℕ, Odd n → 1 < m → m < n →
    ∃ k : ℕ, Nat.iterate oddGreedyStep k ((m : ℚ) / (n : ℚ)) = 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a069581.main := by
  intro h1 h2 m n hn hm hmn
  classical
  have hex := h2 m n hn hm hmn
  refine ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj, ?_⟩
  exact h1 m n _ hn hm hmn (Nat.find_spec hex) (fun j hj => Nat.find_min hex hj)

end OMA.R_oeis_a069581_R1

