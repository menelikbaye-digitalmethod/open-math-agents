import Mathlib

/-!
# OEIS A163846: Sun's two-tree conjecture for the graph p -- g(p)

Source: https://oeis.org/A163846
Credit: Sudharsan Rajendiran

A163846 starts from `a(1) = 5`, and `a(n+1)` is the smallest prime `> a(n)` such that
`2 a(n) - a(n+1)` is also prime. Zhi-Wei Sun (Feb 25 2013) defines, for a prime `p > 3`, `g(p)` as
the least prime `q > p` such that `2p - q` is also prime, and the simple undirected graph `G` whose
vertex set is the set of all primes greater than `3`, with an edge between `p` and `q > p` if and
only if `g(p) = q`. Conjecture: `G` consists of exactly two trees, one containing `7` and all odd
primes congruent to `2` modulo `3`, and another one containing all primes congruent to `1` modulo
`3` except `7`.

We state this as: for all primes `p, q > 3`, `p` and `q` are connected in `G` if and only if they
lie in the same one of the two classes `C = {7} ∪ {p : p ≡ 2 (mod 3)}` and its complement. Both
classes are nonempty, so this says that `G` has exactly these two connected components. That each
component is a tree (has no cycle) needs no conjecture: every edge joins `p` to `g(p) > p`, so at
the smallest vertex of a would-be cycle both cycle edges would have to be its single edge to `g`.

Conventions: `g p` is taken as `sInf` of the admissible `q` (the admissible set is nonempty for
every prime `p > 3`, which is itself part of what makes `G` well defined; were it empty, `g p`
would be `0`, which is not a vertex, and the edge would be absent). Primality of `2p - q` is in `ℕ`
with `q < 2p` required explicitly. Connectivity is `Relation.ReflTransGen` of the symmetric
adjacency relation on primes `> 3`.
-/

namespace OMA.S_oeis_a163846

/-- `g(p)`: the least prime `q > p` such that `2p - q` is also prime. -/
noncomputable def g (p : ℕ) : ℕ := sInf {q : ℕ | q.Prime ∧ p < q ∧ q < 2 * p ∧ (2 * p - q).Prime}

/-- Adjacency in Sun's graph `G` on the primes greater than `3`. -/
def Adj (p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ 3 < p ∧ 3 < q ∧ (g p = q ∨ g q = p)

/-- The class of `7` and the primes congruent to `2` modulo `3`. -/
def C (p : ℕ) : Prop := p = 7 ∨ p % 3 = 2

/-- Conjecture: `G` has exactly two components, `C` and the remaining primes `> 3`. -/
theorem main :
    ∀ p q : ℕ, p.Prime → q.Prime → 3 < p → 3 < q →
      (Relation.ReflTransGen Adj p q ↔ (C p ↔ C q)) := by
  sorry

end OMA.S_oeis_a163846
