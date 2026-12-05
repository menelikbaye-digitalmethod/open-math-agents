import Mathlib

namespace OMA.S_arxiv_2611_29726

open scoped BigOperators

/-- Each undirected edge gets exactly one direction, and each vertex is balanced. -/
def IsEulerianOrientation {V : Type} (G : SimpleGraph V) (D : V → V → Bool) : Prop :=
  (∀ v w, D v w = true ↔ G.Adj v w ∧ D w v = false) ∧
  ∀ v, Nat.card {w // D v w = true} = Nat.card {w // D w v = true}

noncomputable def orientationCount {V : Type} (G : SimpleGraph V) : ℕ :=
  Nat.card { D : V → V → Bool // IsEulerianOrientation G D }

noncomputable def degree {V : Type} (G : SimpleGraph V) (v : V) : ℕ :=
  Nat.card (G.neighborSet v)

/-- Schrijver's upper-bound conjecture for Eulerian orientations of simple graphs,
Conjecture B in Srimani, Verstraëte and Yang. -/
theorem main :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (∀ v, Even (degree G v)) →
        (orientationCount G : ℝ) ≤
          ∏ v, (orientationCount (⊤ : SimpleGraph (Fin (degree G v + 1))) : ℝ) ^
            (1 / ((degree G v : ℝ) + 1)) := by
  sorry

end OMA.S_arxiv_2611_29726
