import Mathlib

/-!
# Counting black-cell arrangements with a top-to-bottom path

Source: https://mathoverflow.net/questions/461340

For each grid size, form the family of inclusion-minimal sets of cells that
contain a top-to-bottom path. Inclusion-exclusion over this family gives an
exact formula for every number of black cells. Adjacency includes diagonals.
-/

namespace OMA.S_mo_461340

open Finset

abbrev Cell (n : ℕ) := Fin n × Fin n

def occupiedGraph {n : ℕ} (s : Finset (Cell n)) : SimpleGraph (Cell n) where
  Adj a b := a ∈ s ∧ b ∈ s ∧ a ≠ b ∧
    Nat.dist a.1.val b.1.val ≤ 1 ∧ Nat.dist a.2.val b.2.val ≤ 1
  symm := ⟨fun a b ⟨ha, hb, hab, hr, hc⟩ =>
    ⟨hb, ha, hab.symm, by rwa [Nat.dist_comm], by rwa [Nat.dist_comm]⟩⟩
  loopless := ⟨fun _ h => h.2.2.1 rfl⟩

def crosses {n : ℕ} (s : Finset (Cell n)) : Prop :=
  ∃ a ∈ s, ∃ b ∈ s, a.1.val = 0 ∧ b.1.val + 1 = n ∧ (occupiedGraph s).Reachable a b

noncomputable def minimalCrossings (n : ℕ) : Finset (Finset (Cell n)) := by
  classical
  exact univ.powerset.filter fun s => crosses s ∧ ∀ t ⊂ s, ¬ crosses t

noncomputable def arrangements (n k : ℕ) : Finset (Finset (Cell n)) := by
  classical
  exact (univ.powersetCard k).filter crosses

noncomputable def completions (n k : ℕ) (required : Finset (Cell n)) : ℕ :=
  if required.card ≤ k then (n * n - required.card).choose (k - required.card) else 0

theorem main : ∀ n k : ℕ,
    ((arrangements n k).card : ℤ) =
      ∑ family ∈ (minimalCrossings n).powerset.filter (·.Nonempty),
        (-1 : ℤ) ^ (family.card + 1) * completions n k (family.biUnion id) := by
  sorry

end OMA.S_mo_461340
