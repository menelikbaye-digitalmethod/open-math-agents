import OMAReductions.R_oeis_a397621_R1
import Mathlib

open Polynomial OMA.S_oeis_a397621 in
theorem OMA.solution : OMA.R_oeis_a397621_R1.H1 := by
  intro n hn
  have hlt : n < 2^(n.log2+1) := Nat.lt_log2_self
  refine ⟨(1+X)^(2^(n.log2+1)-n), ?_, ?_, ?_⟩
  · rw [coeff_zero_eq_eval_zero]; simp
  · refine (natDegree_pow_le).trans ?_
    have : (1+X : Polynomial (ZMod 2)).natDegree ≤ 1 := by compute_degree
    nlinarith
  · intro j hj hjn
    rw [← pow_add, Nat.sub_add_cancel hlt.le]
    have h : ((1:Polynomial (ZMod 2))+X)^(2^(n.log2+1)) = 1 + X^(2^(n.log2+1)) := by
      have := add_pow_char_pow (1:Polynomial (ZMod 2)) X 2 (n.log2+1)
      simpa using this
    rw [h]
    have h1 : j ≠ 0 := by omega
    have h2 : j ≠ 2^(n.log2+1) := by omega
    simp [coeff_one, coeff_X_pow, h1, h2]
