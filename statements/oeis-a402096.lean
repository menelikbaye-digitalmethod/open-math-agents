import Mathlib

/-!
# OEIS A402096: the Z[sqrt(2)] moat problem

Source: https://oeis.org/A402096
Credit: Sudharsan Rajendiran

The element a + b sqrt(2) of Z[sqrt(2)] is identified with the lattice point (a, b), with the
Euclidean distance; a + b sqrt(2) is prime iff |a^2 - 2 b^2| is a rational prime or the square of a
rational prime congruent to 3 or 5 mod 8. The vertices of a graph are 0 and all primes, two
vertices being joined if they are at most sqrt(k) apart, k = A001481(n). A402096(n) is the number of
primes in the connected component of 0.

Li et al. conjecture that there is no walk to infinity on the primes of Z[sqrt(2)] with steps of
bounded length, i.e. that every a(n) is finite. We state: for every k, the connected component of
0 in the graph with squared step length at most k is a finite set. (Squared distances between
lattice points are sums of two squares, so the graph for any k equals the graph for the largest
term of A001481 not exceeding k; the statement is equivalent to finiteness of every a(n).)

Conventions: points are pairs (a, b) of integers; the component is the set of points reachable
from (0, 0) by the reflexive-transitive closure of the adjacency relation.
-/

namespace OMA.S_oeis_a402096

/-- a + b sqrt(2) is a prime of Z[sqrt(2)]. -/
def IsPrimeZ2 (z : ℤ × ℤ) : Prop :=
  (z.1 ^ 2 - 2 * z.2 ^ 2).natAbs.Prime ∨
    ∃ p : ℕ, p.Prime ∧ (p % 8 = 3 ∨ p % 8 = 5) ∧ (z.1 ^ 2 - 2 * z.2 ^ 2).natAbs = p ^ 2

/-- The vertices: 0 and the primes. -/
def IsVertex (z : ℤ × ℤ) : Prop :=
  z = (0, 0) ∨ IsPrimeZ2 z

/-- Two vertices at squared Euclidean distance at most k are adjacent. -/
def Adj (k : ℕ) (x y : ℤ × ℤ) : Prop :=
  IsVertex x ∧ IsVertex y ∧ (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 ≤ k

theorem main : ∀ k : ℕ, Set.Finite {z : ℤ × ℤ | Relation.ReflTransGen (Adj k) (0, 0) z} := by
  sorry

end OMA.S_oeis_a402096
