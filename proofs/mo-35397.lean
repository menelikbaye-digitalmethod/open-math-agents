import OMAStatements.S_mo_35397

open scoped Pointwise commutatorElement

theorem OMA.solution : type_of% @OMA.S_mo_35397.main := by
  classical
  intro ι G inst x
  rw [commutator_eq_closure]
  constructor
  · intro hx
    induction hx using Subgroup.closure_induction_left with
    | one =>
      exact ⟨0, fun i => by simp⟩
    | mul_left z hz y _ ih =>
      obtain ⟨a, b, rfl⟩ := hz
      obtain ⟨c, hc⟩ := ih
      refine ⟨c + 1, fun i => ?_⟩
      rw [pow_succ']
      exact Set.mul_mem_mul (commutator_mem_commutatorSet (g₁ := a i) (g₂ := b i)) (hc i)
    | inv_mul_cancel z hz y _ ih =>
      obtain ⟨a, b, rfl⟩ := hz
      obtain ⟨c, hc⟩ := ih
      refine ⟨c + 1, fun i => ?_⟩
      rw [pow_succ', commutatorElement_inv]
      exact Set.mul_mem_mul (commutator_mem_commutatorSet (g₁ := b i) (g₂ := a i)) (hc i)
  · rintro ⟨c, hc⟩
    induction c generalizing x with
    | zero =>
      have hx : x = 1 := funext fun i => by simpa using hc i
      rw [hx]
      exact Subgroup.one_mem _
    | succ c ih =>
      have h (i : ι) : ∃ a b y : G i, y ∈ (commutatorSet (G i)) ^ c ∧
          ⁅a, b⁆ * y = x i := by
        obtain ⟨z, hz, y, hy, he⟩ := Set.mem_mul.mp (pow_succ' (commutatorSet (G i)) c ▸ hc i)
        obtain ⟨a, b, rfl⟩ := hz
        exact ⟨a, b, y, hy, he⟩
      choose a b y hy he using h
      have hx : ⁅a, b⁆ * y = x := funext he
      rw [← hx]
      exact Subgroup.mul_mem _ (Subgroup.subset_closure (commutator_mem_commutatorSet a b)) (ih y hy)
