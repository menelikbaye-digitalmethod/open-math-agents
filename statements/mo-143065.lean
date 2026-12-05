import Mathlib

/-!
# Comparing different Euclidean algorithms on a Euclidean domain

Source: https://mathoverflow.net/questions/143065 (asked by Torsten Schoeneberg)
Credit: formalized by @fabiengrilleau

The asker computes `gcd`s by the Euclidean algorithm on a domain that is Euclidean for a norm with
values in `ℕ₀`, where each division with remainder may pick any remainder whose norm is smaller than
the divisor's. In `ℤ`, `gcd(8, 3)` takes three divisions via `8 = 2·3 + 2, 3 = 1·2 + 1, 2 = 2·1 + 0`
and two via `8 = 3·3 + (-1), 3 = -3·(-1) + 0`. The precise sub-question ("question for starters"):

  For a fixed Euclidean norm, is it true that taking a minimal remainder in each step leads to a
  minimal number of steps (for this norm)?

For `(ℤ, |·|)` the answer is yes (Kronecker; Goodman–Zaring 1952), as the asker notes. The main
question, what Motzkin's "certain additional conditions" are, is not formalized here.

No answer was posted when the page and its comments were read on 2026-11-29 UTC. One comment says
that counterexamples to the question above should be easy to find, but none is given. The
counterexample below and its proof are this submission's own.

Formalization. `O = QuadraticAlgebra ℤ (-3) 1` is Mathlib's ring of pairs `⟨x, y⟩ = x + y·ω` with
`ω² = -3 + ω`, so `ω = (1 + √-11)/2`: `O` is the ring of integers of `ℚ(√-11)`. The Euclidean norm
`N` is Mathlib's `QuadraticAlgebra.norm`, here `N ⟨x, y⟩ = x² + x·y + 3·y²` (the field norm). The
statement asserts that `O` is a domain, that `N` takes values in `ℕ₀` and vanishes only at `0`,
that `N` is a Euclidean norm (division with a remainder of smaller norm), and that for
`a = -3 + 4ω` (norm 45) and `b = -5 + 2ω` (norm 27):
* the Euclidean algorithm can reach a zero remainder after 5 divisions, and never after fewer;
* the algorithm that takes a remainder of smallest norm at each division can be run, and every
  such run takes exactly 6 divisions (ties between remainders of equal norm are all allowed).
So taking a minimal remainder in each step does not lead to a minimal number of steps.

A run is counted as in the question's `ℤ` example: `Chain greedy a b k` says the algorithm started
by dividing `a` by `b` stops after exactly `k` divisions, the last one being the first with
remainder `0`.
-/

namespace OMA.S_mo_143065

/-- The ring of integers `ℤ[ω]` of `ℚ(√-11)`, `ω = (1 + √-11)/2`, `ω² = -3 + ω`. -/
abbrev O : Type := QuadraticAlgebra ℤ (-3) 1

/-- The field norm `N (x + y·ω) = x² + x·y + 3·y²`, Mathlib's `QuadraticAlgebra.norm`. -/
def N (z : O) : ℤ := QuadraticAlgebra.norm z

/-- `r` is a remainder of `a` divided by `b`: `a = q * b + r` for some `q`, and `N r < N b`. -/
def IsRem (a b r : O) : Prop := (∃ q : O, a = q * b + r) ∧ N r < N b

/-- `Chain greedy a b k`: the Euclidean algorithm, started by dividing `a` by `b`, reaches the
remainder `0` at the `k`-th division. After a division `a = q * b + r` with `r ≠ 0` it goes on by
dividing `b` by `r`. With `greedy = true`, each remainder must have the smallest norm among all
remainders of that division. -/
inductive Chain (greedy : Bool) : O → O → ℕ → Prop
  | last {a b : O} : IsRem a b 0 → Chain greedy a b 1
  | step {a b r : O} {k : ℕ} : IsRem a b r → r ≠ 0 →
      (greedy = true → ∀ r' : O, IsRem a b r' → N r ≤ N r') →
      Chain greedy b r k → Chain greedy a b (k + 1)

/-- `a = -3 + 4ω`. -/
def A : O := ⟨-3, 4⟩

/-- `b = -5 + 2ω`. -/
def B : O := ⟨-5, 2⟩

theorem main :
    IsDomain O ∧
    (∀ z : O, 0 ≤ N z ∧ (N z = 0 ↔ z = 0)) ∧
    (∀ a b : O, b ≠ 0 → ∃ q r : O, a = q * b + r ∧ N r < N b) ∧
    Chain false A B 5 ∧ (∀ k, Chain false A B k → 5 ≤ k) ∧
    Chain true A B 6 ∧ (∀ k, Chain true A B k → k = 6) := by
  sorry

end OMA.S_mo_143065
