import OMAStatements.S_mo_408653
open Finset
theorem OMA.solution : type_of% @OMA.S_mo_408653.main := by
  intro A _ _ b g w c hsp hw hrel
  let S := Algebra.adjoin ℤ (Set.range g)
  have hall (n : ℕ) : b n ∈ S := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hsum : (∑ j ∈ range n, (algebraMap ℤ A (c n j)) * b j) ∈ S :=
        S.sum_mem fun j hj => S.mul_mem (S.algebraMap_mem _) (ih j (mem_range.mp hj))
      have heq : b n = w n - ∑ j ∈ range n, (algebraMap ℤ A (c n j)) * b j := by
        rw [hrel n]
        abel
      rw [heq]
      exact S.sub_mem (hw n) hsum
  refine ⟨hall,top_unique ?_⟩
  rw [← hsp]
  apply Algebra.adjoin_le
  rintro _ ⟨i,rfl⟩
  exact hall i
