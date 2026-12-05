import OMAStatements.S_mo_283324

open OMA.S_mo_283324
open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_283324.main := by
  intro G _ _ _ S n m
  let A := insert (1 : G) (S ∪ S⁻¹)
  change (A ^ (n + m)).card ≤ (A ^ n).card * (A ^ m).card ∧
    ((A ^ n).card = (A ^ (n + 1)).card → A ^ (n + m) = A ^ n)
  constructor
  · rw [pow_add]
    exact Finset.card_mul_le
  · intro hc
    have sub : A ^ n ⊆ A ^ (n + 1) := by
      rw [pow_succ]
      intro x hx
      exact Finset.mem_mul.mpr ⟨x, hx, 1, Finset.mem_insert_self .., mul_one x⟩
    have stable : A ^ n * A = A ^ n := by
      rw [← pow_succ]
      exact (Finset.eq_of_subset_of_card_le sub hc.ge).symm
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.add_succ, pow_succ, ih, stable]
