import OMAStatements.S_mo_254162
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_254162.main := by
  intro Q _ _ H c q n N hdim hN hunit hneg hformula
  have hp : ∀ k : ℕ, k < N → c^k ∈ H (2*(k:ℤ)) := by
    intro k
    induction k with
    | zero => simp [hunit]
    | succ k ih =>
      intro hk
      obtain ⟨a,s,v,ha,hv,he⟩ := hformula _ _ (ih (by omega))
      have hz : ∑ m ∈ s, q^m * v m = 0 := by
        apply Finset.sum_eq_zero
        intro m hm
        obtain ⟨hmpos, hvm⟩ := hv m hm
        have hm1 : (1:ℤ) ≤ (m:ℤ) := by omega
        have hb := mul_le_mul_of_nonneg_right hm1 (show (0:ℤ) ≤ (N:ℤ) by positivity)
        have hd : 2*(k:ℤ)+2-2*(m:ℤ)*(N:ℤ) < 0 := by nlinarith [show (k:ℤ)+1 < (N:ℤ) by omega]
        rw [hneg _ hd, Submodule.mem_bot] at hvm
        rw [hvm, mul_zero]
      rw [pow_succ, he, hz, add_zero]
      convert ha using 1 <;> push_cast <;> ring_nf
  exact ⟨(n+1)/2, le_rfl, by omega, hp _ hN⟩
