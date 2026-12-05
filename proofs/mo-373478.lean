import OMAStatements.S_mo_373478

open OMA.S_mo_373478

private theorem double {n : ℕ} (x : Fin n → Plane) (p : Equiv.Perm (Fin n)) :
    (∑ v, (dist (x v) (x (p v)) + dist (x v) (x (p.symm v)))) = cost x p + cost x p := by
  rw [Finset.sum_add_distrib]
  unfold cost
  congr 1
  calc
    _ = ∑ v, dist (x (p.symm v)) (x (p (p.symm v))) := by simp [dist_comm]
    _ = _ := Equiv.sum_comp p.symm (fun v => dist (x v) (x (p v)))

theorem OMA.solution : type_of% @OMA.S_mo_373478.main := by
  intro n x p q _ hp hq
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hp v (q v) (q.symm v)
    (hq v).1 (hq v).2.1 (hq v).2.2)
  rw [double, double] at hb
  linarith
