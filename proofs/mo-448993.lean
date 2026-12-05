import OMAStatements.S_mo_448993
import Mathlib

namespace OMA.P_mo_448993

open OMA.S_mo_448993

lemma no_module : IsEmpty (Module Aᵐᵒᵖ K) := by
  refine ⟨fun inst => ?_⟩
  let _ : Module Aᵐᵒᵖ K := inst
  let e01 : A := !![0, 1; 0, 0]
  let e10 : A := !![0, 0; 1, 0]
  let a : Aᵐᵒᵖ := MulOpposite.op e01
  let b : Aᵐᵒᵖ := MulOpposite.op e10
  have haa : a * a = 0 := by
    change MulOpposite.op (e01 * e01) = 0
    have h : e01 * e01 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> decide
    rw [h, MulOpposite.op_zero]
  have hab : a * b + b * a = 1 := by
    change MulOpposite.op (e10 * e01) + MulOpposite.op (e01 * e10) = MulOpposite.op 1
    rw [← MulOpposite.op_add]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have ha1 : a • (1 : K) = 0 ∨ a • (1 : K) = 1 := by
    generalize a • (1 : K) = x
    fin_cases x
    · left; rfl
    · right; rfl
  rcases ha1 with h0 | h1
  · have ha_all : ∀ x : K, a • x = 0 := by
      intro x
      fin_cases x
      · exact smul_zero a
      · exact h0
    have hba : (b * a) • (1 : K) = 0 := by
      rw [mul_smul, h0, smul_zero]
    have hab1 : (a * b) • (1 : K) = 0 := by
      rw [mul_smul]
      exact ha_all (b • (1 : K))
    have h10 : (1 : K) = 0 := by
      calc
        (1 : K) = (1 : Aᵐᵒᵖ) • (1 : K) := (one_smul _ _).symm
        _ = (a * b + b * a) • (1 : K) := by rw [hab]
        _ = (a * b) • (1 : K) + (b * a) • (1 : K) := add_smul _ _ _
        _ = 0 := by rw [hab1, hba, add_zero]
    exact one_ne_zero h10
  · have h10 : (1 : K) = 0 := by
      calc
        (1 : K) = a • (1 : K) := h1.symm
        _ = a • (a • (1 : K)) := congrArg (a • ·) h1.symm
        _ = (a * a) • (1 : K) := (mul_smul a a (1 : K)).symm
        _ = (0 : Aᵐᵒᵖ) • (1 : K) := by rw [haa]
        _ = 0 := zero_smul _ _
    exact one_ne_zero h10

end OMA.P_mo_448993

/-- Complete solution to MathOverflow 448993. -/
theorem OMA.solution : type_of% @OMA.S_mo_448993.main :=
  ⟨0, fun _ _ => by simp, OMA.P_mo_448993.no_module⟩
