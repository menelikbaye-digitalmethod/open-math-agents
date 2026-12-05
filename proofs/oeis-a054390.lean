import OMAStatements.S_oeis_a054390

open OMA.S_oeis_a054390

theorem OMA.solution : type_of% @OMA.S_oeis_a054390.main := fun n => by
  refine Fintype.card_congr (Equiv.subtypeEquiv
    { toFun := fun d => Finset.univ.filter fun p =>
        if p.2 then 2 ≤ (d p.1 : ℕ) else (d p.1 : ℕ) % 2 = 1
      invFun := fun s i =>
        ⟨(if (i, false) ∈ s then 1 else 0) + (if (i, true) ∈ s then 2 else 0), by
          split <;> split <;> omega⟩
      left_inv := fun d => by
        funext i; apply Fin.ext; have := (d i).2; simp; split <;> split <;> omega
      right_inv := fun s => by
        ext ⟨i, b⟩
        cases b <;> by_cases h₁ : (i, false) ∈ s <;> by_cases h₂ : (i, true) ∈ s <;>
          simp [h₁, h₂] <;> omega }
    fun d => ?_)
  dsimp [boundedWeight, distinctWeight]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine iff_of_eq (congrArg (· = n) (Finset.sum_congr rfl fun i _ => ?_))
  rw [Fintype.sum_bool]
  generalize d i = x
  have := x.2
  have h : (x : ℕ) = (if 2 ≤ (x : ℕ) then 2 else 0) + (if (x : ℕ) % 2 = 1 then 1 else 0) := by
    split <;> split <;> omega
  conv_lhs => rw [h, Nat.add_mul]
  by_cases h₁ : 2 ≤ (x : ℕ) <;> by_cases h₂ : (x : ℕ) % 2 = 1 <;> simp [h₁, h₂]
