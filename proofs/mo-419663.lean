import OMAStatements.S_mo_419663
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_419663.main := by
  intro B T _ _ _ _ m n a c u v p evB evT hev hlo htop hrel hv0 hv i hi
  have H (s : ℕ) : p (c^(2*n+s)) = v s := by
    induction s using Nat.strong_induction_on with
    | h s ih =>
      cases s with
      | zero => simpa [hv0] using htop
      | succ k =>
        rw [show 2*n+(k+1) = (2*n+1)+k by omega, pow_add, hrel, Finset.sum_mul, map_sum, hv]
        apply Finset.sum_congr rfl
        intro j hj
        have hj' := Finset.mem_range.mp hj
        rw [smul_mul_assoc, ← pow_add, map_smul, smul_eq_mul]
        congr 1
        split_ifs with h
        · rw [show 2*n-j+k = 2*n+(k-j) by omega]
          exact ih _ (by omega)
        · exact hlo _ (by omega)
  rw [hev, ← Algebra.smul_def, map_smul, smul_eq_mul, H]
