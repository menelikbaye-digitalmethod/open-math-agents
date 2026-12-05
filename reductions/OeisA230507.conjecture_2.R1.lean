import FormalConjectures.OEIS.«230507»

-- Reduction OeisA230507.conjecture_2.R1 of Triples summing to n with 2m+1 and 2m^3+1 prime — conjecture 2
-- Credit: @johnbeard
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The range Sun verified, and the tail

Part (ii) of the entry's conjecture says that every `n > 8` is a sum of three
positive integers `x`, `y`, `z` with `2 x + 1`, `2 y + 1`, `2 z - 1` and
`2 x ^ 4 - 1`, `2 y ^ 4 - 1`, `2 z ^ 4 - 1` all prime.

The OEIS entry A230507 records that both parts of the conjecture were verified for
`n` up to `10 ^ 6`, and notes that either part is stronger than Goldbach's weak
conjecture, which Helfgott proved in 2013. So a finite range is known and the tail
is open.

* `H1`: the statement for `8 < n ≤ 1000000`, the verified range. A finite check:
  each `n` needs one triple, and the six primality conditions are decidable on
  the exhibited numbers.
* `H2`: the statement for `n > 1000000`. The tail, which carries the content: the
  entry notes the claim is stronger than a theorem, so it cannot follow from a
  counting argument about primes in short intervals.

Neither hypothesis mentions the other, the target, or `main`; `main` is the case
split at `1000000`.
-/

namespace OMA.R_OeisA230507_conjecture_2_R1

/-- The verified range: both parts verified for `n` up to `10 ^ 6`. -/
def H1 : Prop :=
  ∀ n : ℕ, 8 < n → n ≤ 1000000 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z - 1).Prime ∧
      (2 * x ^ 4 - 1).Prime ∧ (2 * y ^ 4 - 1).Prime ∧ (2 * z ^ 4 - 1).Prime

/-- The open tail past the verified range. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000000 < n →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z - 1).Prime ∧
      (2 * x ^ 4 - 1).Prime ∧ (2 * y ^ 4 - 1).Prime ∧ (2 * z ^ 4 - 1).Prime

theorem main : H1 → H2 → type_of% @OeisA230507.conjecture_2 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 1000000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_OeisA230507_conjecture_2_R1
