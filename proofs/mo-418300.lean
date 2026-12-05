import OMAStatements.S_mo_418300
import Mathlib
open TensorProduct
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_418300.main := by
  intro R _ I lower hl Q _ _ f g hf he hg
  refine ⟨?_, ?_, ?_⟩
  · let e := TensorProduct.lid R I
    have h (x : R ⊗[R] I) : e (f.rTensor I x) = f 1 • e x := by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        have ha : f a = a * f 1 := by simpa using f.map_smul a (1 : R)
        simp only [e, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, ha, mul_smul]
        exact smul_comm _ _ _
      | add x y hx hy => simp [hx, hy, smul_add]
    intro x y hxy
    apply e.injective
    apply Subtype.ext
    apply hf
    have hh := congrArg (fun z => (e z : R)) hxy
    change (e (f.rTensor I x) : R) = (e (f.rTensor I y) : R) at hh
    rw [h, h] at hh
    have ha (a : R) : f a = f 1 * a := by simpa [mul_comm] using f.map_smul a (1 : R)
    rw [ha (e x), ha (e y)]
    exact hh
  · exact rTensor_exact I he hg
  · exact LinearMap.rTensor_surjective I hg
