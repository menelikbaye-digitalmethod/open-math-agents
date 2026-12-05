import OMAStatements.S_arxiv_2609_01496
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_01496.main := by
  intro k n _ labels ⟨sec, h⟩
  have hE : Even (∑ i, ((labels i).val + (sec ((finRotate n).symm i)).val + (sec i).val)) :=
    Finset.even_sum _ (fun i _ => (h i).2.2)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    Equiv.sum_comp (finRotate n).symm (fun j => (sec j).val)] at hE
  have h2 : Even (∑ i, (sec i).val + ∑ i, (sec i).val) := ⟨_, rfl⟩
  rw [add_assoc] at hE
  exact (Nat.even_add.mp hE).mpr h2
