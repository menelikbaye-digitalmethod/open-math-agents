import Mathlib

/-!
Source: https://mathoverflow.net/questions/366383

A digraph on the vertex set `Fin n` is a Mathlib `Digraph`, so there is at most one arc from `a`
to `b` (two parallel arcs could always be swapped to give a second tour, so allowing them would not
change the count). Following the question (Stanley), an Eulerian tour is a listing
`e₀, …, e_{q-1}` of all arcs, each exactly once, such that the head of `eᵢ` is the tail of
`e_{i+1}` with indices taken modulo `q`, and tours that differ by a cyclic shift are identified.
We count the loopless digraphs without isolated vertices having exactly one tour, for every
`n ≥ 2`, and state both closed forms given in the question.
-/

open Nat

namespace OMA.S_mo_366383

/-- The arcs of a digraph on `Fin n`. -/
abbrev Arc {n : ℕ} (G : Digraph (Fin n)) := {p : Fin n × Fin n // G.Adj p.1 p.2}

/-- `t` lists every arc exactly once, and the head of each arc is the tail of the next one,
cyclically. -/
def IsEulerianTour {n q : ℕ} (G : Digraph (Fin n)) (t : Fin q ≃ Arc G) : Prop :=
  ∀ i : Fin q, (t i).1.2 = (t (finRotate q i)).1.1

/-- `G` has an Eulerian tour, and every Eulerian tour is a cyclic shift of it. -/
def HasUniqueEulerianTour {n : ℕ} (G : Digraph (Fin n)) : Prop :=
  ∃ q : ℕ, ∃ t : Fin q ≃ Arc G, IsEulerianTour G t ∧
    ∀ t' : Fin q ≃ Arc G, IsEulerianTour G t' → ∃ k : ℕ, ∀ i, t' i = t ((finRotate q ^ k) i)

/-- Loopless digraphs on `Fin n` with no isolated vertex and exactly one Eulerian tour. -/
def Counted (n : ℕ) : Set (Digraph (Fin n)) :=
  {G | (∀ v, ¬ G.Adj v v) ∧ (∀ v, ∃ w, G.Adj v w ∨ G.Adj w v) ∧ HasUniqueEulerianTour G}

theorem main : ∀ n : ℕ, 2 ≤ n →
    Nat.card (Counted n) = (n - 1)! * catalan n / 2 ∧
      Nat.card (Counted n) = (2 * n - 1).descFactorial (n - 2) := by sorry

end OMA.S_mo_366383
