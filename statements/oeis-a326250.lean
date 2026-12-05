import Mathlib

/-!
# A326250: Number of weakly nesting simple graphs with vertices {1..n}.

Source: https://oeis.org/A326250
Credit: @xor2k

Formula section of A326250 (unsigned; the entry is by Gus Wiseman, 2019):
  Conjecture: A006125(n) = a(n) + A000108(n).

Status: the entry now carries a comment (signed Vladeta Jovovic, Nov 15 2026) with the argument:
graphs with no weakly nesting pair of edges are the sets of intervals [i,j], 1 <= i < j <= n, in
which no interval contains another, and these are counted by the Catalan number. The comment is
not a separate claim; the sentence formalized is the conjectured formula, for every n >= 0.

Definitions, each from the name or comment of its own entry:
* A326250 comment: two edges {a,b}, {c,d} are weakly nesting if a <= c < d <= b or
  c <= a < b <= d. A graph is weakly nesting if it has two (distinct) edges that are weakly nesting.
* Review flag: a simple graph with vertices {1..n} is represented by its edge set, a finite set of
  pairs (i, j) with 1 <= i < j <= n (the edge {i,j} written with its smaller vertex first), exactly
  as in the Mathematica program of the entry (subsets of the 2-subsets of {1..n}); it is not
  Mathlib's SimpleGraph type.
* Review flag: the two edges are read as distinct, as in the Mathematica program (two different
  positions of a set) and as forced by the DATA (a(2) = 0, so a single edge does not nest itself).
* A006125 (offset 0): a(n) = 2^(n*(n-1)/2).
* A000108 (offset 0): Catalan numbers C(n) = binomial(2n,n)/(n+1).
* a has offset 0; a(0) counts subsets of the empty edge set.

Numerical check: a Python copy of the definition (brute force over all edge sets up to n = 7,
independent-set search beyond) gives
0, 0, 0, 3, 50, 982, 32636, 2096723, 268434026, 68719471874, ... for n = 0, 1, 2, ...;
compared with DATA: identical for all 8 terms of the entry.
-/

namespace OMA.S_oeis_a326250

/-- The possible edges on the vertices {1..n}: pairs (i, j) with 1 ≤ i < j ≤ n. -/
def edges (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun e => e.1 < e.2)

/-- Two edges {a,b}, {c,d} (a < b, c < d) are weakly nesting if a ≤ c < d ≤ b or c ≤ a < b ≤ d. -/
abbrev WeaklyNestingPair (e f : ℕ × ℕ) : Prop :=
  (e.1 ≤ f.1 ∧ f.1 < f.2 ∧ f.2 ≤ e.2) ∨ (f.1 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ f.2)

/-- A graph (given by its edge set) is weakly nesting if two distinct edges of it are weakly
nesting. -/
abbrev WeaklyNesting (G : Finset (ℕ × ℕ)) : Prop :=
  ∃ e ∈ G, ∃ f ∈ G, e ≠ f ∧ WeaklyNestingPair e f

/-- A326250 (offset 0): the number of weakly nesting simple graphs with vertices {1..n}. -/
def a (n : ℕ) : ℕ := ((edges n).powerset.filter (fun G => WeaklyNesting G)).card

/-- A006125 (offset 0): 2^(n*(n-1)/2). -/
def A006125 (n : ℕ) : ℕ := 2 ^ (n * (n - 1) / 2)

/-- A000108 (offset 0): the Catalan numbers binomial(2n,n)/(n+1). -/
def A000108 (n : ℕ) : ℕ := Nat.choose (2 * n) n / (n + 1)

/-- The conjectured formula: A006125(n) = a(n) + A000108(n) for every n ≥ 0. -/
theorem main : ∀ n : ℕ, A006125 n = a n + A000108 n := by
  sorry

end OMA.S_oeis_a326250
