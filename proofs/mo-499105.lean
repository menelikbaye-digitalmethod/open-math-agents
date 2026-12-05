import OMAStatements.S_mo_499105
import Mathlib
open OMA.S_mo_499105 Polynomial
private theorem sp (F : Type) [Field F] [Fintype F] (m n : ℕ) (r : ℝ) : Submodule.span (LaurentSeries F) (bounded F m r) ≤ Submodule.span (LaurentSeries F) (bounded F n r) := by
  apply Submodule.span_le.mpr
  rintro v ⟨p,h,b⟩
  have hs : 1 ≤ Real.sqrt (Fintype.card F) := by
    apply Real.one_le_sqrt.mpr
    exact_mod_cast Fintype.card_pos (α := F)
  classical
  let e (j : Fin 3) : V F := Pi.single j (flow F j)
  have he (j : Fin 3) (hj : p j ≠ 0) : e j ∈ bounded F n r := by
    refine ⟨Pi.single j 1, ?_, ?_⟩
    · intro k
      by_cases hk : k = j
      · subst k; simp [e]
      · simp [e, Pi.single_eq_of_ne hk]
    · intro k hk
      by_cases hkj : k = j
      · subst k
        simp only [Pi.single_eq_same, natDegree_one, mul_zero, pow_zero, mul_one]
        apply le_trans _ (b j hj)
        apply le_mul_of_one_le_right _ (one_le_pow₀ hs)
        unfold weight
        split <;> positivity
      · simp [Pi.single_eq_of_ne hkj] at hk
  have eqv : v = ∑ j, (aeval ((u F)^m) (p j)) • e j := by
    ext k
    simp [e, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, h, mul_comm]
  rw [eqv]
  apply Submodule.sum_mem
  intro j _
  by_cases hj : p j = 0
  · simp [hj]
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (he j hj))
theorem OMA.solution : type_of% @OMA.S_mo_499105.main := by
  intro F _ _ i _ _
  unfold minimum
  congr 1
  ext r
  simp only [Set.mem_setOf_eq]
  rw [le_antisymm (sp F 1 2 r) (sp F 2 1 r)]
