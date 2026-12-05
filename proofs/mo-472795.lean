import OMAStatements.S_mo_472795
import Mathlib

open OMA.S_mo_472795

private def smallDim (V : Vec) := Module.Finite ℝ V ∧ Module.finrank ℝ V ≤ 1

private def twoTerms : ChainComplex Vec ℕ where
  X n := if n ≤ 1 then ModuleCat.of ℝ ℝ else ModuleCat.of ℝ (Fin 0 → ℝ)
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' := by simp

 theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472795.main) := by
  intro h
  have hr : ∀ V W : Vec, smallDim V → Nonempty (V ≃ₗ[ℝ] W) → smallDim W := by
    rintro V W ⟨hfin, hdim⟩ ⟨e⟩
    exact ⟨Module.Finite.equiv e, e.finrank_eq ▸ hdim⟩
  have hu : smallDim (ModuleCat.of ℝ ℝ) := by
    change Module.Finite ℝ ℝ ∧ Module.finrank ℝ ℝ ≤ 1
    exact ⟨inferInstance, by simp⟩
  have ht : ∀ V W : Vec, smallDim V → smallDim W → smallDim (ModuleCat.of ℝ (TensorProduct ℝ V W)) := by
    rintro V W ⟨fv, hv⟩ ⟨fw, hw⟩
    change Module.Finite ℝ (TensorProduct ℝ V W) ∧ Module.finrank ℝ (TensorProduct ℝ V W) ≤ 1
    exact ⟨inferInstance, by rw [Module.finrank_tensorProduct]; simpa using Nat.mul_le_mul hv hw⟩
  obtain ⟨T, law⟩ := h smallDim hr hu ht
  let A : Cx smallDim := ⟨twoTerms, by
    intro n
    change smallDim (if n ≤ 1 then _ else _)
    split
    · exact hu
    · change Module.Finite ℝ (Fin 0 → ℝ) ∧ Module.finrank ℝ (Fin 0 → ℝ) ≤ 1
      exact ⟨inferInstance, by simp⟩⟩
  obtain ⟨e⟩ := law A A 1
  have eqD := e.finrank_eq
  have bound := ((T A A).2 1).2
  rw [eqD] at bound
  have hf (i : Fin (1+1)) : Module.finrank ℝ (TensorProduct ℝ (A.val.X i.val) (A.val.X (1-i.val))) = 1 := by
    fin_cases i <;> change Module.finrank ℝ (TensorProduct ℝ ℝ ℝ) = 1 <;> simp [Module.finrank_tensorProduct]
  have inst (i : Fin (1+1)) : Module.Finite ℝ (TensorProduct ℝ (A.val.X i.val) (A.val.X (1-i.val))) := by
    fin_cases i <;> change Module.Finite ℝ (TensorProduct ℝ ℝ ℝ) <;> infer_instance
  rw [Module.finrank_pi_fintype] at bound
  simp_rw [hf] at bound
  norm_num at bound
