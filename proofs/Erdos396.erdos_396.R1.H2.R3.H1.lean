import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3

/-! A prime above the width can divide only the factor at offset n mod p. -/

open Finset in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3.H1 := by
  intro k n fit small large
  have h : k + 1 ≤ n := by omega
  rw [← Nat.factorization_le_iff_dvd (Nat.descFactorial_pos.mpr h).ne'
    (Nat.centralBinom_ne_zero n)]
  intro p
  by_cases hp : p.Prime
  · have carr := Nat.factorization_choose' (n := n) (k := n) hp
      ((Nat.log_le_self p (n+n)).trans_lt (Nat.lt_succ_self _))
    have eq : n.centralBinom.factorization p =
        ((Ico 1 (2*n+1)).filter fun j => p^j ≤ 2*(n%p^j)).card := by
      simpa only [Nat.centralBinom_eq_two_mul_choose, ← two_mul] using carr
    rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod_apply (fun i hi => by
      have := mem_range.mp hi
      omega), eq]
    simp_rw [Nat.factorization_def _ hp]
    by_cases pk : p ≤ k
    · exact small p hp pk
    have unique (i : ℕ) (hi : i ∈ range (k+1)) (hd : p ∣ n-i) : i = n%p := by
      have ik := mem_range.mp hi
      have mod : i%p = n%p := Nat.modEq_of_dvd' (by omega) hd
      rwa [Nat.mod_eq_of_lt (by omega : i < p)] at mod
    by_cases exist : ∃ i ∈ range (k+1), p ∣ n-i
    · obtain ⟨i, hi, di⟩ := exist
      rw [sum_eq_single_of_mem i hi]
      · exact large p hp (by omega) i (by have := mem_range.mp hi; omega) di
      · intro j hj ji
        exact padicValNat.eq_zero_of_not_dvd (fun d => ji ((unique j hj d).trans (unique i hi di).symm))
    · rw [sum_eq_zero (fun i hi => padicValNat.eq_zero_of_not_dvd (fun d => exist ⟨i,hi,d⟩))]
      exact Nat.zero_le _
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
