import Mathlib

/-!
# A351723: Numbers of the form x^2 + y^2 + z^2 + x*y*z with x, y, z nonnegative integers.

Source: https://oeis.org/A351723
Credit: @Liggi

The entry (Zhi-Wei Sun, Feb 17 2022; data 0, 1, 2, 4, 5, 8, 9, 10, 13, ..., offset 1) records two
conjectures, verified there for nonnegative integers up to 10^6. `main` states both, as a
conjunction, in the order the source gives them.

Conjecture 1. a(n) < 2n for all n > 0, and a(n)/n has a limit as n tends to infinity. Also,
a(n) <= a(n-1) + a(n-2) for all n > 4.

Conjecture 2. Let S = {x^2 + y^2 + z^2 + x*y*z : x, y, z = 0, 1, 2, ...}.
(i) 7 and 487 are the only nonnegative integers which cannot be written as w^2 + s, where w is a
nonnegative integer and s is an element of S. Also, 7, 87 and 267 are the only nonnegative integers
which cannot be written as w^3 + s, where w is a nonnegative integer and s is an element of S.
(ii) Let k be 2 or 3. Then each nonnegative integer not congruent to 3 modulo 4 can be written as
4*w^k + s, where w is a nonnegative integer and s is an element of S.

Reading of the source:
* `S` is the set of values; the sequence lists it in increasing order with offset 1, so
  a(n) = `Nat.nth (· ∈ S) (n - 1)` and a(1) = 0 (x = y = z = 0). `S` is infinite (it contains
  every square), so every a(n) is defined.
* a(n)/n is taken in the reals, and has a limit means it converges to a finite real number.
* the only nonnegative integers which cannot be written is read as an equivalence: m has no such
  representation exactly when m is one of the listed numbers (so those numbers have none).
* w and all of x, y, z range over the natural numbers, zero included.
A direct computation (S up to 2 * 10^5) confirms the three parts of Conjecture 1 for every index
in range, and both parts of Conjecture 2 for m < 5 * 10^4.
-/

namespace OMA.S_oeis_a351723

open Filter Topology

/-- The set `S = {x^2 + y^2 + z^2 + x*y*z : x, y, z ∈ ℕ}`. -/
def S : Set ℕ := {m | ∃ x y z : ℕ, m = x ^ 2 + y ^ 2 + z ^ 2 + x * y * z}

/-- `a n` is the `n`-th element of `S` in increasing order, 1-indexed, so `a 1 = 0`. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (· ∈ S) (n - 1)

theorem main :
    -- Conjecture 1: a(n) < 2n for n > 0.
    (∀ n : ℕ, 0 < n → a n < 2 * n) ∧
    -- Conjecture 1: a(n)/n converges.
    (∃ L : ℝ, Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 L)) ∧
    -- Conjecture 1: a(n) ≤ a(n-1) + a(n-2) for n > 4.
    (∀ n : ℕ, 4 < n → a n ≤ a (n - 1) + a (n - 2)) ∧
    -- Conjecture 2 (i): the exceptions for w^2 + s are exactly 7 and 487.
    (∀ m : ℕ, (¬ ∃ w s : ℕ, s ∈ S ∧ m = w ^ 2 + s) ↔ (m = 7 ∨ m = 487)) ∧
    -- Conjecture 2 (i): the exceptions for w^3 + s are exactly 7, 87 and 267.
    (∀ m : ℕ, (¬ ∃ w s : ℕ, s ∈ S ∧ m = w ^ 3 + s) ↔ (m = 7 ∨ m = 87 ∨ m = 267)) ∧
    -- Conjecture 2 (ii): for k = 2, 3, every m ≢ 3 (mod 4) is 4 w^k + s.
    (∀ k : ℕ, (k = 2 ∨ k = 3) → ∀ m : ℕ, m % 4 ≠ 3 →
      ∃ w s : ℕ, s ∈ S ∧ m = 4 * w ^ k + s) := by
  sorry

end OMA.S_oeis_a351723
