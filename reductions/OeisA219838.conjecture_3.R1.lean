import FormalConjectures.OEIS.«219838»

-- Reduction OeisA219838.conjecture_3.R1 of Partitions of n into x + y with (xy)^2 + xy + 1 prime — conjecture 3
-- Credit: @alpofreely
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Sun's conjecture is stated for every prime `p`. The case `p = 2` is a different problem in
-- substance: there `((xy)^p - 1)/(xy - 1)` is just `xy + 1`, and only the parity of `xy` matters,
-- whereas for odd `p` the quotient is the repunit-like `(xy)^p - 1)/(xy - 1) = 1 + xy + ... + (xy)^(p-1)`.
-- We split the primes into these two classes.

namespace OMA.R_OeisA219838_conjecture_3_R1

/-- The case `p = 2`: every large `n` splits as `x + y` with `x * y + 1` prime. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      Nat.Prime (((x * y) ^ 2 - 1) / (x * y - 1))

/-- The case of an odd prime `p`: every large `n` splits as `x + y` with
`1 + x*y + (x*y)^2 + ... + (x*y)^(p-1)` prime. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      Nat.Prime (((x * y) ^ p - 1) / (x * y - 1))

theorem main : H1 → H2 → type_of% @OeisA219838.conjecture_3 := by
  intro h1 h2 p hp
  by_cases h : p = 2
  · subst h
    exact h1
  · exact h2 p hp h

end OMA.R_OeisA219838_conjecture_3_R1
