import OMAStatements.S_mo_378708
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_378708.main := by
  intro p q r u α β s hs
  have hc (v : ℤ × ℤ) (hv : v ∈ s) : (-v.1, -v.2) ∈ s := by
    apply (hs _).2
    simpa using (hs v).1 hv
  have he : (∑ v ∈ s, (α * v.1 + β * v.2)) = ∑ v ∈ s, -(α * v.1 + β * v.2) := by
    apply Finset.sum_bij' (fun v _ => (-v.1, -v.2)) (fun v _ => (-v.1, -v.2)) hc hc
    · intro v _; simp
    · intro v _; simp
    · intro v _; dsimp; ring
  rw [Finset.sum_neg_distrib] at he
  omega