import Mathlib

namespace OMA.S_arxiv_2008_00561

def localComplement {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    SimpleGraph (Fin n) := by
  classical
  exact SimpleGraph.fromRel fun x y =>
    if G.Adj v x ∧ G.Adj v y then ¬ G.Adj x y else G.Adj x y

def IsPivot {n : ℕ} (G H : SimpleGraph (Fin n)) : Prop :=
  ∃ u v : Fin n, G.Adj u v ∧
    H = localComplement (localComplement (localComplement G u) v) u

/-- A path pivot-minor is an induced path in a graph obtainable by edge pivots. -/
def HasPathPivotMinor {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∃ H : SimpleGraph (Fin n), Relation.ReflTransGen IsPivot G H ∧
    ∃ v : Fin k ↪ Fin n, ∀ i j : Fin k,
      H.Adj (v i) (v j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val

/-- Keeping zeros outside the cut block allows its rank to be taken
inside a matrix indexed by the entire vertex set. -/
noncomputable def cutRank {n : ℕ} (G : SimpleGraph (Fin n))
    (order : Equiv.Perm (Fin n)) (k : ℕ) : ℕ := by
  classical
  exact (Matrix.of fun i j : Fin n =>
    if i.val < k ∧ k ≤ j.val ∧ G.Adj (order i) (order j) then (1 : ZMod 2) else 0).rank

/-- The path formulation of Conjecture 3, equivalent to the caterpillar
formulation by the pivot-minor result cited in the paper.
Source: https://arxiv.org/html/2008.00561 -/
theorem main :
    ∀ k : ℕ, 0 < k → ∃ bound : ℕ,
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), ¬ HasPathPivotMinor G k →
        ∃ order : Equiv.Perm (Fin n), ∀ j ≤ n, cutRank G order j ≤ bound := by
  sorry

end OMA.S_arxiv_2008_00561
