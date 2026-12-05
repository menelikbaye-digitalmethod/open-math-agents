import Mathlib

/-!
# A340985: weakly connected components of the Collatz digraph of order n

Source: https://oeis.org/A340985
Collatz function: https://oeis.org/A014682
Row lengths: https://oeis.org/A008615

The comments of the entry (by Sebastian Karlsson, Feb 01 2021) state: "Assuming the Collatz
conjecture to be true, the length of each row for n > 1 is A008615(n+7)." The entry sketches
the argument: one component contains the cycle 1 -> 2 -> 1, and there is one more component for
every odd k with 1 < k <= n and (3k+1)/2 > n.

Formalization notes.
* A014682: `T m = m/2` if `m` is even, `(3m+1)/2` otherwise.
* "The Collatz digraph of order n is the directed graph with the vertex set V = {1, 2, ..., n}
  and the arrow set A = {m -> A014682(m) | m and A014682(m) are elements of V}." Its weakly
  connected components are the connected components of the underlying undirected graph
  `SimpleGraph.fromRel`, which joins `u ≠ v` when `T u = v` or `T v = u` (there are no loops:
  `T m ≠ m` for `m ≥ 1`).
* Row `n` lists the orders of all these components, so its length is the number of
  components, `Nat.card (G n).ConnectedComponent`.
* The Collatz conjecture, for the function A014682: every `m ≥ 1` reaches 1 under iteration of
  `T`. This is equivalent to the usual form with `3m+1`.
* A008615: `a(n) = floor(n/2) - floor(n/3)`.
-/

namespace OMA.S_oeis_a340985

/-- A014682, the Collatz function. -/
def T (m : ℕ) : ℕ := if m % 2 = 0 then m / 2 else (3 * m + 1) / 2

/-- The vertex set `{1, ..., n}`. -/
abbrev V (n : ℕ) := {v : ℕ // 1 ≤ v ∧ v ≤ n}

/-- The underlying undirected graph of the Collatz digraph of order `n`. -/
def G (n : ℕ) : SimpleGraph (V n) := SimpleGraph.fromRel fun u v => T u.1 = v.1

/-- A008615. -/
def A008615 (n : ℕ) : ℕ := n / 2 - n / 3

theorem main :
    (∀ m : ℕ, 1 ≤ m → ∃ k : ℕ, T^[k] m = 1) →
      ∀ n : ℕ, 1 < n → Nat.card (G n).ConnectedComponent = A008615 (n + 7) := by
  sorry

end OMA.S_oeis_a340985
