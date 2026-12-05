import OMAStatements.S_mo_461948
import Mathlib
open Matrix OMA.S_mo_461948
 theorem OMA.solution : type_of% @OMA.S_mo_461948.main := by
  intro a b c F G h A B C ha hb hc P Q hp hq r hr
  have hpq : P * Q = 0 := by
    have e : A * (P * Q) = 0 := calc
      _ = F.transpose * (B * Q) := by rw [← Matrix.mul_assoc, hp, Matrix.mul_assoc]
      _ = (G * F).transpose * C := by rw [hq, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 0 := by simp [h]
    have inv := congrArg (fun T : M a c => A⁻¹ * T) e
    simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp ha.isUnit)] using inv
  have vanish {n : ℕ} (v : Fin n → ℝ) (hv : v ≠ 0) : (0 : Fin n → ℝ) ≠ r • v := by
    intro e
    exact hv ((smul_eq_zero.mp e.symm).resolve_left hr)
  constructor
  · rintro ⟨v,hv,ev⟩
    by_cases ep : P *ᵥ v = 0
    · right
      have ne : G *ᵥ v ≠ 0 := by
        intro eg
        exact vanish v hv (by simpa [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ep, eg] using ev)
      refine ⟨_,ne, ?_⟩
      have eq := congrArg (fun w => G *ᵥ w) ev
      simpa [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ep, Matrix.mulVec_smul] using eq
    · left
      refine ⟨_,ep, ?_⟩
      have eq := congrArg (fun w => P *ᵥ w) ev
      simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul] at eq ⊢
      rw [Matrix.mulVec_mulVec _ P Q, hpq, Matrix.zero_mulVec, add_zero] at eq
      exact eq
  · rintro (⟨v,hv,ev⟩ | ⟨v,hv,ev⟩)
    · rw [← Matrix.mulVec_mulVec] at ev
      refine ⟨F *ᵥ v, ?_, ?_⟩
      · intro e
        exact vanish v hv (by simpa [e] using ev)
      · simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ev, Matrix.mulVec_smul]
        rw [Matrix.mulVec_mulVec _ G F, h]; simp
    · rw [← Matrix.mulVec_mulVec] at ev
      refine ⟨Q *ᵥ v, ?_, ?_⟩
      · intro e
        exact vanish v hv (by simpa [e] using ev)
      · simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ev, Matrix.mulVec_smul]
        rw [Matrix.mulVec_mulVec _ P Q, hpq]; simp
