import OMAStatements.S_oeis_a089588

namespace OMA_A089588_Proof

open OMA.S_oeis_a089588

theorem mem7 : 7 ∈ {k : ℕ | 0 < k ∧ k < 9 ∧ ∀ j : ℕ, 0 < j → j < 9 → descCount 9 j ≤ descCount 9 k} := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro j hj1 hj2
  interval_cases j <;> decide

theorem refute : ¬ (type_of% @main) := by
  intro h
  have h1 : A089587 9 = 2 := h 1
  unfold A089587 at h1
  rw [if_neg (by norm_num), if_neg (by norm_num)] at h1
  have mem := Nat.sInf_mem ⟨7, mem7⟩
  rw [h1] at mem
  have := mem.2.2 7 (by norm_num) (by norm_num)
  revert this
  decide

end OMA_A089588_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a089588.main) := OMA_A089588_Proof.refute
