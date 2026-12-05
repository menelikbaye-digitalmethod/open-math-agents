import Mathlib

/-!
# A286182: Number of connected induced (non-null) subgraphs of the prism graph with 2n nodes.

Source: https://oeis.org/A286182

The conjectures formalized here (all marked "conjectured" in the entry):
* a(n) = 6*a(n-1) - 11*a(n-2) + 4*a(n-3) + 5*a(n-4) - 2*a(n-5) - a(n-6), for n > 6.
* a(n) = A002203(n) + 3*n*A000129(n) - 3*n + 1 (Eric W. Weisstein, May 08 2017).
* G.f.: x*(3 - 5*x + 6*x^2 - 8*x^3 - 5*x^4 - 3*x^5) / ((1 - x)^2*(1 - 2*x - x^2)^2) (Colin Barker,
  May 31 2017).

A000129 (Pell numbers): a(0) = 0, a(1) = 1, a(n) = 2*a(n-1) + a(n-2).
A002203 (companion Pell numbers): a(0) = 2, a(1) = 2, a(n) = 2*a(n-1) + a(n-2).

Conventions:
* The prism graph with 2n nodes is the Cartesian product of the cycle on n vertices with an edge:
  its vertices are the pairs (i, s) with i in Fin n and s in Fin 2, two distinct vertices (i, s)
  and (j, t) being adjacent when i = j (a rung), or when s = t and j = i + 1 or i = j + 1 modulo n
  (a cycle edge). For n = 1 and n = 2 this gives the degenerate cases mentioned in the entry
  (an edge and the 4-cycle), whose values 3 and 13 fit the formulas.
* A connected induced subgraph is given by its vertex set S, a finite set of vertices whose induced
  subgraph is connected; connectedness includes non-emptiness, so the empty (null) subgraph is
  not counted. a(n) is the number of such sets S (offset 1).
* The recurrence is stated in the integers for every n > 6, the closed form for every n >= 1, and
  the g.f. for the series Sum_{n >= 1} a(n) x^n (constant coefficient 0) as A(x) * D(x) = N(x) in
  the ring of formal power series over the rationals, D(x) = (1 - x)^2 (1 - 2x - x^2)^2 having
  constant coefficient 1.

Numerical check: a brute-force enumeration of the definition gives a(1..9) = 3, 13, 51, 167, 503,
1441, 4007, 10923, 29355, the DATA of the entry.
-/

namespace OMA.S_oeis_a286182

open PowerSeries

/-- The prism graph with 2n nodes. -/
def prism (n : ℕ) : SimpleGraph (Fin n × Fin 2) where
  Adj p q := p ≠ q ∧ (p.1 = q.1 ∨
    (p.2 = q.2 ∧ ((q.1 : ℕ) = ((p.1 : ℕ) + 1) % n ∨ (p.1 : ℕ) = ((q.1 : ℕ) + 1) % n)))
  symm := by
    constructor
    intro p q h
    obtain ⟨h1, h2⟩ := h
    refine ⟨Ne.symm h1, ?_⟩
    rcases h2 with h | ⟨h, h'⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨h.symm, h'.symm⟩
  loopless := by
    constructor
    intro p h
    exact h.1 rfl

/-- A286182(n): the number of connected induced (non-null) subgraphs of the prism graph with 2n
nodes. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {S : Finset (Fin n × Fin 2) // ((prism n).induce (S : Set (Fin n × Fin 2))).Connected}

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

/-- The three conjectures of the entry. -/
theorem main :
    (∀ n : ℕ, 6 < n → (a n : ℤ) = 6 * a (n - 1) - 11 * a (n - 2) + 4 * a (n - 3) + 5 * a (n - 4) -
      2 * a (n - 5) - a (n - 6)) ∧
    (∀ n : ℕ, 1 ≤ n → (a n : ℤ) = qpell n + 3 * n * pell n - 3 * n + 1) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        ((1 - X) ^ 2 * (1 - 2 * X - X ^ 2) ^ 2) =
      X * (3 - 5 * X + 6 * X ^ 2 - 8 * X ^ 3 - 5 * X ^ 4 - 3 * X ^ 5) := by
  sorry

end OMA.S_oeis_a286182
