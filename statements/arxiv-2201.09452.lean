import Mathlib

/-!
# Rothe columns characterize fireworks permutations

Source: https://arxiv.org/abs/2201.09452, Proposition 3.9 of
*On the support of Grothendieck polynomials*, by Karola Mészáros, Linus Setiabrata,
and Avery St. Dizier.

A permutation is fireworks if the initial entries of its maximal decreasing
runs increase. This holds exactly when each nonempty Rothe column indexed by
`w j` has bottommost row `j - 1`. The Lean indices are zero-based.
-/

namespace OMA.S_arxiv_2201_09452

/-- A position begins a maximal decreasing run when there is an ascent from
its immediate predecessor, or it is the first position. -/
def RunStart {n : ℕ} (w : Equiv.Perm (Fin n)) (j : Fin n) : Prop :=
  ∀ i : Fin n, i.val + 1 = j.val → w i < w j

def Fireworks {n : ℕ} (w : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j, i < j → RunStart w i → RunStart w j → w i < w j

def rotheColumn {n : ℕ} (w : Equiv.Perm (Fin n)) (c : Fin n) : Set (Fin n) :=
  {i | i < w.symm c ∧ c < w i}

theorem main : ∀ (n : ℕ) (w : Equiv.Perm (Fin n)),
    Fireworks w ↔ ∀ j : Fin n, (rotheColumn w (w j)).Nonempty →
      ∃ i, IsGreatest (rotheColumn w (w j)) i ∧ i.val + 1 = j.val := by
  sorry

end OMA.S_arxiv_2201_09452
