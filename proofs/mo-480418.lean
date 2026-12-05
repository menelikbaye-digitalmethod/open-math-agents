import OMAStatements.S_mo_480418
import Mathlib

namespace OMA.W287_480418

def DSub (n : ℕ) : Sublattice (Fin n → Fin n) where
  carrier := {f | f ∈ OMA.S_mo_480418.Dset n}
  supClosed' := by
    intro f hf g hg
    simp only [Set.mem_setOf_eq, OMA.S_mo_480418.Dset, Finset.mem_filter, Finset.mem_univ,
      true_and] at hf hg ⊢
    refine ⟨fun i => le_trans (hf.1 i) (le_sup_left), ?_⟩
    intro i j hij hj
    simp only [Pi.sup_apply] at hj ⊢
    rcases le_total (f i) (g i) with h | h
    · rw [sup_eq_right.mpr h] at hj ⊢
      exact le_trans (hg.2 i j hij hj) le_sup_right
    · rw [sup_eq_left.mpr h] at hj ⊢
      exact le_trans (hf.2 i j hij hj) le_sup_left
  infClosed' := by
    intro f hf g hg
    simp only [Set.mem_setOf_eq, OMA.S_mo_480418.Dset, Finset.mem_filter, Finset.mem_univ,
      true_and] at hf hg ⊢
    refine ⟨fun i => le_inf (hf.1 i) (hg.1 i), ?_⟩
    intro i j hij hj
    simp only [Pi.inf_apply] at hj ⊢
    have hjf : j ≤ f i := le_trans hj inf_le_left
    have hjg : j ≤ g i := le_trans hj inf_le_right
    exact le_inf (le_trans inf_le_left (hf.2 i j hij hjf)) (le_trans inf_le_right (hg.2 i j hij hjg))

end OMA.W287_480418

theorem OMA.solution : type_of% @OMA.S_mo_480418.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    interval_cases n <;> decide +kernel
  · intro n
    refine ⟨(inferInstance : DistribLattice (OMA.W287_480418.DSub n)), ?_⟩
    intro f g
    exact Iff.rfl
