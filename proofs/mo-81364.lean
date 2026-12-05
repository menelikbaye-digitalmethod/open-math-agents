import OMAStatements.S_mo_81364
import Mathlib
open OMA.S_mo_81364 Finset
theorem OMA.solution : type_of% @OMA.S_mo_81364.main := by
  intro K _ m n u a
  classical
  let e (j : ℕ) : Atom u a j ≃ Face u a j :=
    { toFun := forget
      invFun := fun s => ⟨(s.1, a - wt u s.1), s.2.1, tsub_add_cancel_of_le s.2.2⟩
      left_inv := fun p => by
        apply Subtype.ext
        change (p.1.1, a - wt u p.1.1) = p.1
        apply Prod.ext
        · rfl
        · exact (eq_tsub_of_add_eq p.2.2).symm
      right_inv := fun s => by rfl }
  refine ⟨e, fun _ _ => rfl, ?_⟩
  intro j x q
  unfold kd bd
  rw [← Equiv.sum_comp (e (j+1))]
  apply sum_congr rfl
  intro p _
  change (∑ i ∈ p.1.1, _) = ∑ i ∈ p.1.1, _
  apply sum_congr rfl
  intro i hi
  have hh (h : p.1.1.erase i = q.1.1) : p.1.2 + u i = q.1.2 := by
    apply add_right_cancel (b := wt u q.1.1)
    calc
      p.1.2 + u i + wt u q.1.1 = p.1.2 + (u i + wt u (p.1.1.erase i)) := by rw [h, add_assoc]
      _ = p.1.2 + wt u p.1.1 := by rw [wt, wt, add_sum_erase _ _ hi]
      _ = a := p.2.2
      _ = q.1.2 + wt u q.1.1 := q.2.2.symm
  change (if _ then _ else _) = if p.1.1.erase i = q.1.1 then sign K p.1.1 i * x ((e (j+1)).symm (e (j+1) p)) else 0
  by_cases h : p.1.1.erase i = q.1.1
  · simp [h, hh h]
  · simp [h]
