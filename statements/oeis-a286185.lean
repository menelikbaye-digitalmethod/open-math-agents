import Mathlib

/-!
# A286185: Number of connected induced (non-null) subgraphs of the Möbius ladder graph with 2n nodes.

Source: https://oeis.org/A286185

The conjectures formalized here (all marked "conjectured" in the entry):
* a(n) = 6*a(n-1) - 11*a(n-2) + 4*a(n-3) + 5*a(n-4) - 2*a(n-5) - a(n-6), for n>6.
* a(n) = 1/4*((1-sqrt(2))^n*(4-3*sqrt(2)*n) + (1+sqrt(2))^n*(4+3*sqrt(2)*n)) - 1 - n (Eric W.
  Weisstein, May 08 2017).
* a(n) = Lucas(n, 2) + 3*n*Fibonacci(n, 2) - n - 1, where Lucas(n, 2) = A002203(n) and
  Fibonacci(n, 2) = A000129(n) (Eric W. Weisstein, May 08 2017).
* G.f. (subject to the above conjectures; Robert Israel, May 08 2017):
  (3*x-3*x^2-2*x^3-4*x^4+3*x^5-x^6)/(1-3*x+x^2+x^3)^2.

A000129 (Pell numbers): a(0) = 0, a(1) = 1, a(n) = 2*a(n-1) + a(n-2).
A002203 (companion Pell numbers): a(0) = 2, a(1) = 2, a(n) = 2*a(n-1) + a(n-2).

Conventions:
* The Möbius ladder graph with 2n nodes is the cycle on the vertices 0, 1, ..., 2n-1 (vertices of
  Fin (2n), consecutive vertices adjacent, 2n-1 adjacent to 0) together with the n rungs joining
  i and i + n (indices modulo 2n). For n = 1 and n = 2 this gives an edge and the complete graph on
  4 vertices, whose values 3 and 15 are the first terms of the entry.
* A connected induced subgraph is given by its vertex set S, a finite set of vertices whose induced
  subgraph is connected; connectedness includes non-emptiness, so the empty (null) subgraph is
  not counted. a(n) is the number of such sets S (offset 1).
* The recurrence is stated in the integers for every n > 6, the closed forms for every n >= 1 (the
  first in the reals), and the g.f. for the series Sum_{n >= 1} a(n) x^n (constant coefficient 0)
  as A(x) * D(x) = N(x) in the ring of formal power series over the rationals, D(x) =
  (1 - 3x + x^2 + x^3)^2 having constant coefficient 1.

Numerical check: a brute-force enumeration of the definition gives a(1..9) = 3, 15, 55, 173, 511,
1451, 4019, 10937, 29371, the DATA of the entry.
-/

namespace OMA.S_oeis_a286185

open PowerSeries

/-- The Möbius ladder graph with 2n nodes. -/
def mobius (n : ℕ) : SimpleGraph (Fin (2 * n)) where
  Adj p q := p ≠ q ∧ ((q : ℕ) = ((p : ℕ) + 1) % (2 * n) ∨ (p : ℕ) = ((q : ℕ) + 1) % (2 * n) ∨
    (q : ℕ) = ((p : ℕ) + n) % (2 * n) ∨ (p : ℕ) = ((q : ℕ) + n) % (2 * n))
  symm := by
    constructor
    intro p q h
    obtain ⟨h1, h2⟩ := h
    refine ⟨Ne.symm h1, ?_⟩
    rcases h2 with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
  loopless := by
    constructor
    intro p h
    exact h.1 rfl

/-- A286185(n): the number of connected induced (non-null) subgraphs of the Möbius ladder graph
with 2n nodes. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {S : Finset (Fin (2 * n)) // ((mobius n).induce (S : Set (Fin (2 * n)))).Connected}

/-- A000129: the Pell numbers. -/
def pell : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * pell (n + 1) + pell n

/-- A002203: the companion Pell numbers. -/
def qpell : ℕ → ℤ
  | 0 => 2
  | 1 => 2
  | n + 2 => 2 * qpell (n + 1) + qpell n

/-- The four conjectures of the entry. -/
theorem main :
    (∀ n : ℕ, 6 < n → (a n : ℤ) = 6 * a (n - 1) - 11 * a (n - 2) + 4 * a (n - 3) + 5 * a (n - 4) -
      2 * a (n - 5) - a (n - 6)) ∧
    (∀ n : ℕ, 1 ≤ n → (a n : ℝ) = 1 / 4 * ((1 - Real.sqrt 2) ^ n * (4 - 3 * Real.sqrt 2 * n) +
      (1 + Real.sqrt 2) ^ n * (4 + 3 * Real.sqrt 2 * n)) - 1 - n) ∧
    (∀ n : ℕ, 1 ≤ n → (a n : ℤ) = qpell n + 3 * n * pell n - n - 1) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * ((1 - 3 * X + X ^ 2 + X ^ 3) ^ 2) =
      3 * X - 3 * X ^ 2 - 2 * X ^ 3 - 4 * X ^ 4 + 3 * X ^ 5 - X ^ 6 := by
  sorry

end OMA.S_oeis_a286185
