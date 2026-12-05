import Mathlib

/-!
# A216152: A205957(n) where n is a nonprime number

Source: https://oeis.org/A216152
Related: https://oeis.org/A205957, https://oeis.org/A018252,
https://oeis.org/A097942 (highly totient numbers), https://oeis.org/A058295
(products of distinct factorials).

Conjecture (from the entry, by the author of the sequence, Peter Luschny, Sep 02 2012):
"a(1),...,a(10) are highly totient numbers (A097942) and products of distinct
factorials (A058295). The author conjectures that this is true in general."

Formalization notes.
* Offset 1. `a n = A205957 (A018252 n)` as in the entry's formula.
* `A018252 n` is the n-th nonprime positive integer (1 together with the composite
  numbers), i.e. `Nat.nth` of the predicate `0 < k ∧ ¬ k.Prime` at index `n - 1`.
* `A205957 m` is written with the formula of Ridouane Oudra from that entry,
  `Product_{p prime, p <= m} floor(m/p)!`, which equals the defining expression
  `exp(-Sum_{k=1..m} Sum_{d|k, d prime} moebius(d) log(k/d))` (for prime d,
  moebius(d) = -1, and summing log(k/p) over the multiples k of p up to m gives
  log(floor(m/p)!)).
* A097942: k is highly totient when it has more solutions of phi(x) = k than every
  smaller positive j has of phi(x) = j. Solutions are counted among positive x
  (they form a finite set, so `Set.ncard` is the true count).
* A058295: products of distinct factorials, i.e. `∏ k ∈ S, k !` for a finite set S
  of naturals (the empty product 1 is included, as in the entry).
-/

namespace OMA.S_oeis_a216152

open Nat

/-- A205957(m) = Product over primes p <= m of floor(m/p)!. -/
def A205957 (m : ℕ) : ℕ := ∏ p ∈ (Finset.range (m + 1)).filter Nat.Prime, (m / p)!

/-- A018252(n), n >= 1: the n-th nonprime positive integer (1, 4, 6, 8, 9, ...). -/
noncomputable def A018252 (n : ℕ) : ℕ := Nat.nth (fun k => 0 < k ∧ ¬ k.Prime) (n - 1)

/-- A216152(n) = A205957(A018252(n)), offset 1. -/
noncomputable def a (n : ℕ) : ℕ := A205957 (A018252 n)

/-- A097942: highly totient numbers. -/
def IsHighlyTotient (k : ℕ) : Prop :=
  0 < k ∧ ∀ j, 0 < j → j < k →
    Set.ncard {x : ℕ | 0 < x ∧ Nat.totient x = j} < Set.ncard {x : ℕ | 0 < x ∧ Nat.totient x = k}

/-- A058295: products of distinct factorials. -/
def IsProdDistinctFactorials (m : ℕ) : Prop :=
  ∃ S : Finset ℕ, ∏ k ∈ S, k ! = m

theorem main : ∀ n : ℕ, 1 ≤ n → IsHighlyTotient (a n) ∧ IsProdDistinctFactorials (a n) := by
  sorry

end OMA.S_oeis_a216152
