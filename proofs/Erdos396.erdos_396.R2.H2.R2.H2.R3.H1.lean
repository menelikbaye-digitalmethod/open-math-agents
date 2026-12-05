import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R3

-- Among the inspected indices, only the residue of n can contribute.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R3.H1 := by
  intro k n p m _ hkn hkp bound
  calc
    _ ≤ ∑ i ∈ Finset.range (k + 1), if i = n % p then m else 0 := by
      refine Finset.sum_le_sum fun i hi => ?_
      have lt := Finset.mem_range.mp hi
      split_ifs with same
      · exact bound i (by omega)
      · rw [padicValNat.eq_zero_of_not_dvd]
        intro divides
        exact same ((Nat.mod_eq_of_lt (lt.trans hkp)).symm.trans
          (Nat.modEq_of_dvd' (by omega) divides))
    _ ≤ _ := by rw [Finset.sum_ite_eq']; split <;> omega
