import Mathlib

/-!
# OEIS A370630: greedy sequence with exactly one common Zeckendorf term

Source: https://oeis.org/A370630
Credit: @max-otc

Claim: the sequence is a permutation of the positive integers, i.e. it is injective on n ≥ 1 and every positive integer occurs.
Conventions: offset 1, a(1) = 1. Each later term is the least unused positive integer whose Zeckendorf expansion shares exactly one Fibonacci term with that of the previous term. The expansions are compared via the index lists from `Nat.zeckendorf`.
Not stated here: the greedy step is taken as the definition, so the sequence is assumed never to get stuck.
-/

namespace OMA.S_oeis_a370630

/-- Number of Fibonacci terms common to the Zeckendorf expansions of `x` and `y`. -/
def common (x y : ℕ) : ℕ :=
  ((Nat.zeckendorf x).toFinset ∩ (Nat.zeckendorf y).toFinset).card

/-- `f n` is the list of the first `n+1` terms of the greedy sequence. -/
noncomputable def f : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => f n ++ [sInf {m : ℕ | 0 < m ∧ m ∉ f n ∧ common ((f n).getD n 0) m = 1}]

/-- The sequence with OEIS offset 1: `a 1 = 1`. -/
noncomputable def a (n : ℕ) : ℕ := (f (n - 1)).getD (n - 1) 0

theorem main :
    (∀ i j : ℕ, 1 ≤ i → 1 ≤ j → a i = a j → i = j) ∧
    (∀ m : ℕ, 0 < m → ∃ n : ℕ, 1 ≤ n ∧ a n = m) := by
  sorry

end OMA.S_oeis_a370630
