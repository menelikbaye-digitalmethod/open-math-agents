import OMAStatements.S_mo_288605
import Mathlib

open Matrix OMA.S_mo_288605

theorem OMA.solution : type_of% @OMA.S_mo_288605.main := by
  classical
  constructor
  · intro m n A hA k
    let B : Matrix (Fin (m+1) × Fin (2*k+1)) (Fin (n+1) × Fin (2*k+1)) ℝ :=
      A.submatrix Prod.fst Prod.fst
    have left : B.rank ≤ A.rank := A.rank_submatrix_le _ _
    have right := B.rank_submatrix_le (fun i ↦ (i,0)) (fun j ↦ (j,0))
    refine ⟨B, fun i j ↦ hA i.1 j.1, le_antisymm left right, ?_, ?_⟩
    · ext t
      constructor
      · rintro (rfl | ⟨s,r,c,rfl⟩)
        · exact Set.mem_insert _ _
        · let f := Prod.fst ∘ r
          let g := Prod.fst ∘ c
          by_cases hf : Function.Injective f
          · by_cases hg : Function.Injective g
            · exact Or.inr ⟨s,⟨f,hf⟩,⟨g,hg⟩,rfl⟩
            · obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hg
              apply Or.inl
              apply Matrix.det_zero_of_column_eq hne
              intro x; exact congrArg (A (r x).1) hij
          · obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hf
            apply Or.inl
            apply Matrix.det_zero_of_row_eq hne
            funext x; exact congrArg (fun z ↦ A z (c x).1) hij
      · rintro (rfl | ⟨s,r,c,rfl⟩)
        · exact Set.mem_insert _ _
        · exact Or.inr ⟨s,⟨fun i ↦ (r i,0),fun i j h ↦ r.injective (congrArg Prod.fst h)⟩,
            ⟨fun i ↦ (c i,0),fun i j h ↦ c.injective (congrArg Prod.fst h)⟩,rfl⟩
    · refine ⟨⟨fun i ↦ (0,i.castSucc),fun i j h ↦ Fin.castSucc_injective _ (congrArg Prod.snd h)⟩,
          ⟨fun i ↦ (0,i.castSucc),fun i j h ↦ Fin.castSucc_injective _ (congrArg Prod.snd h)⟩,?_⟩
      change (∑ _σ : Equiv.Perm (Fin (2*k)), ∏ _i : Fin (2*k), A 0 0) = _
      rcases hA 0 0 with h|h <;> simp [h,Fintype.card_perm,pow_mul]
  · intro s A hA
    let w (σ : Equiv.Perm (Fin s)) : ℝ := ∏ i, A (σ i) i
    have signs (σ) : w σ = 1 ∨ w σ = -1 := by
      apply sq_eq_one_iff.mp
      change (∏ i, A (σ i) i)^2 = 1
      rw [← Finset.prod_pow]; apply Finset.prod_eq_one; intro i _
      rcases hA (σ i) i with h|h <;> norm_num [h]
    have vals (σ) : w σ = 2*(if w σ = 1 then 1 else 0) - 1 := by
      rcases signs σ with h|h <;> norm_num [h]
    change (∑ σ, w σ) = _
    calc
      _ = ∑ σ, (2*(if w σ = 1 then (1:ℝ) else 0)-1) := Finset.sum_congr rfl fun σ _ ↦ vals σ
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; simp [Finset.sum_boole,Fintype.card_perm,w]
