import Mathlib

/-!
# A038701: Prime powers q for which f(g(m(q))) = m(q), where f = A051703, g = A008475 and m = A003418.

Source: https://oeis.org/A038701
Credit: @jsnider3

Formalizes the conjecture recorded in A038701: the sequence is finite, i.e., f(g(m(q))) > m(q) for
sufficiently great prime powers q.

Conventions:
* As in the entry: g(x) = Sum p_j^k_j where x = Product p_j^k_j is the prime factorization of x
  (A008475, with g(1) = 0); f(n) = max{x : g(x) = n} (A051703); m(n) = lcm(1, 2, ..., n) (A003418).
* For n >= 2 the set {x : g(x) = n} is finite (every prime power p^k dividing such an x is at most
  n) and nonempty whenever n = g(m(q)), so `sSup` is its maximum. (In Lean `Nat.factorization 0 = 0`,
  so g(0) = 0; this only affects n = 0, which does not occur here.)
* Prime powers are `IsPrimePow` (p^k with p prime and k >= 1). Since m(q) itself satisfies
  g(x) = g(m(q)), always f(g(m(q))) >= m(q), so the conjecture says equality holds for only finitely
  many prime powers q. A separate computation (a knapsack over prime powers) reproduced the 32 listed
  terms 2, 3, 4, 5, 7, 8, ..., 109, 113 and found no other prime power q <= 260.
-/

namespace OMA.S_oeis_a038701

/-- A008475: the sum of the prime-power parts of x. -/
def g (x : ℕ) : ℕ := x.factorization.sum (fun p k => p ^ k)

/-- A051703: the largest x with g(x) = n. -/
noncomputable def f (n : ℕ) : ℕ := sSup {x : ℕ | g x = n}

/-- A003418: lcm(1, 2, ..., n). -/
def m (n : ℕ) : ℕ := (Finset.Icc 1 n).lcm id

/-- q is a term of A038701. -/
def IsTerm (q : ℕ) : Prop := IsPrimePow q ∧ f (g (m q)) = m q

/-- The conjecture recorded in A038701: the sequence is finite. -/
theorem main : {q : ℕ | IsTerm q}.Finite := by
  sorry

end OMA.S_oeis_a038701
