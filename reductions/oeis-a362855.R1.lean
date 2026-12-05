import OMAStatements.S_oeis_a362855

-- Reduction oeis-a362855.R1 of A362855: a(n) = n for n <= 3; for n > 3, a(n) is the least novel multiple of k, the product of all distinct prime factors of a(n-2) that do
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Split the three conjectures of the entry into the part that holds by construction and the two
open parts. The first conjunct (every prime occurs) follows from surjectivity.

* `H1` (provable): `a` is injective on `n ≥ 1`. Each new term is a novel multiple of `kOf ≥ 1`;
  `kOf * (L.sum + 1)` shows the `sInf` set is nonempty, so the new term is not among the earlier
  ones. The table only grows at the end, so `a n` is a fixed entry of every later table.
* `H2` (open): every positive integer occurs (the permutation conjecture).
* `H3` (open): the smallest missing number is always a prime or a powerful number.
-/

namespace OMA.R_oeis_a362855_R1

open OMA.S_oeis_a362855

/-- The sequence never repeats a value. -/
def H1 : Prop := ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → a i = a j → i = j

/-- Every positive integer occurs. -/
def H2 : Prop := ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m

/-- The smallest missing number is a prime or a powerful number. -/
def H3 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (sInf {m : ℕ | 0 < m ∧ ∀ i : ℕ, 1 ≤ i → i ≤ n → a i ≠ m}).Prime ∨
      Powerful (sInf {m : ℕ | 0 < m ∧ ∀ i : ℕ, 1 ≤ i → i ≤ n → a i ≠ m})

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a362855.main :=
  fun h1 h2 h3 => ⟨fun p hp => h2 p hp.one_lt.le, ⟨h2, h1⟩, h3⟩

end OMA.R_oeis_a362855_R1
