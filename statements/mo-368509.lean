import Mathlib

/-! # Does Barvinok's algorithm apply to convex integer program?
Source: https://mathoverflow.net/questions/368509

Here the constraints are accessed by exact membership queries. The bounding
box is known in advance, and its endpoint bit lengths are linear in `b`.
An adaptive deterministic algorithm is represented by its binary query tree;
queries are even allowed to be arbitrary real points.
-/

namespace OMA.S_mo_368509

inductive QueryTree where
  | answer (n : ℕ)
  | query (p : ℝ × ℝ) (yes no : QueryTree)

def QueryTree.depth : QueryTree → ℕ
  | .answer _ => 0
  | .query _ yes no => max yes.depth no.depth + 1

noncomputable def QueryTree.run (K : Set (ℝ × ℝ)) : QueryTree → ℕ := by
  classical
  exact fun t => QueryTree.rec (motive := fun _ => ℕ) (fun n => n)
    (fun p _ _ y n => if p ∈ K then y else n) t

def lattice (K : Set (ℝ × ℝ)) : Set (ℤ × ℤ) :=
  {z | ((z.1 : ℝ), (z.2 : ℝ)) ∈ K}

def box (b : ℕ) : Set (ℝ × ℝ) :=
  Set.Icc (0, 0) ((2 : ℝ)^b, ((2 : ℝ)^b)^2 + 1)

/-- Any algorithm correct for all bounded closed convex feasibility sets in
this oracle model needs exponentially many queries in the worst case. -/
theorem main : ∀ (b : ℕ) (t : QueryTree),
    (∀ K : Set (ℝ × ℝ), IsClosed K → Convex ℝ K → K ⊆ box b →
      t.run K = (lattice K).ncard) → 2^b ≤ t.depth := by
  sorry

end OMA.S_mo_368509
