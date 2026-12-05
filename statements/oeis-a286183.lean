import Mathlib

/-!
# A286183: Number of connected induced (non-null) subgraphs of the antiprism graph with 2n nodes.

Source: https://oeis.org/A286183

The conjectures formalized here (all marked "conjectured" in the entry):
* a(n) = 8*a(n-1) - 24*a(n-2) + 34*a(n-3) - 24*a(n-4) + 8*a(n-5) - a(n-6), for n > 6.
* a(n) = A005248(n) - 2*n + 2*n*A001906(n) (Eric W. Weisstein, May 08 2017).
* G.f.: x*(3 - 9*x + 12*x^2 - 15*x^3 + 9*x^4 - 2*x^5) / ((1 - x)^2*(1 - 3*x + x^2)^2) (Colin
  Barker, May 30 2017).

A001906: F(2n), the bisection of the Fibonacci numbers: a(0) = 0, a(1) = 1, a(n) = 3*a(n-1) - a(n-2).
A005248: Lucas(2n), the bisection of the Lucas numbers: a(0) = 2, a(1) = 3, a(n) = 3*a(n-1) - a(n-2).

Conventions:
* The antiprism graph with 2n nodes has an outer n-cycle and an inner n-cycle: its vertices are the
  pairs (i, s) with i in Fin n and s in Fin 2 (s = 0 outer, s = 1 inner); two distinct vertices on
  the same cycle (s = t) are adjacent when j = i + 1 or i = j + 1 modulo n, and the outer vertex
  (i, 0) is adjacent to the inner vertices (i, 1) and (i + 1, 1) (indices modulo n). For n = 1 and
  n = 2 this gives an edge and the complete graph on 4 vertices, whose values 3 and 15 are the
  first terms of the entry.
* A connected induced subgraph is given by its vertex set S, a finite set of vertices whose induced
  subgraph is connected; connectedness includes non-emptiness, so the empty (null) subgraph is
  not counted. a(n) is the number of such sets S (offset 1).
* The recurrence is stated in the integers for every n > 6, the closed form for every n >= 1, and
  the g.f. for the series Sum_{n >= 1} a(n) x^n (constant coefficient 0) as A(x) * D(x) = N(x) in
  the ring of formal power series over the rationals, D(x) = (1 - x)^2 (1 - 3x + x^2)^2 having
  constant coefficient 1.

Numerical check: a brute-force enumeration of the definition gives a(1..9) = 3, 15, 60, 207, 663,
2038, 6107, 17983, 52272, the DATA of the entry.
-/

namespace OMA.S_oeis_a286183

open PowerSeries

/-- The antiprism graph with 2n nodes. -/
def antiprism (n : ℕ) : SimpleGraph (Fin n × Fin 2) where
  Adj p q := p ≠ q ∧
    ((p.2 = q.2 ∧ ((q.1 : ℕ) = ((p.1 : ℕ) + 1) % n ∨ (p.1 : ℕ) = ((q.1 : ℕ) + 1) % n)) ∨
      (p.2 = 0 ∧ q.2 = 1 ∧ ((q.1 : ℕ) = p.1 ∨ (q.1 : ℕ) = ((p.1 : ℕ) + 1) % n)) ∨
      (q.2 = 0 ∧ p.2 = 1 ∧ ((p.1 : ℕ) = q.1 ∨ (p.1 : ℕ) = ((q.1 : ℕ) + 1) % n)))
  symm := by
    constructor
    intro p q h
    obtain ⟨h1, h2⟩ := h
    refine ⟨Ne.symm h1, ?_⟩
    rcases h2 with ⟨h, h' | h'⟩ | h | h
    · exact Or.inl ⟨h.symm, Or.inr h'⟩
    · exact Or.inl ⟨h.symm, Or.inl h'⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  loopless := by
    constructor
    intro p h
    exact h.1 rfl

/-- A286183(n): the number of connected induced (non-null) subgraphs of the antiprism graph with
2n nodes. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {S : Finset (Fin n × Fin 2) // ((antiprism n).induce (S : Set (Fin n × Fin 2))).Connected}

/-- A001906: F(2n). -/
def fib2 : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => 3 * fib2 (n + 1) - fib2 n

/-- A005248: Lucas(2n). -/
def luc2 : ℕ → ℤ
  | 0 => 2
  | 1 => 3
  | n + 2 => 3 * luc2 (n + 1) - luc2 n

/-- The three conjectures of the entry. -/
theorem main :
    (∀ n : ℕ, 6 < n → (a n : ℤ) = 8 * a (n - 1) - 24 * a (n - 2) + 34 * a (n - 3) - 24 * a (n - 4) +
      8 * a (n - 5) - a (n - 6)) ∧
    (∀ n : ℕ, 1 ≤ n → (a n : ℤ) = luc2 n - 2 * n + 2 * n * fib2 n) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        ((1 - X) ^ 2 * (1 - 3 * X + X ^ 2) ^ 2) =
      X * (3 - 9 * X + 12 * X ^ 2 - 15 * X ^ 3 + 9 * X ^ 4 - 2 * X ^ 5) := by
  sorry

end OMA.S_oeis_a286183
