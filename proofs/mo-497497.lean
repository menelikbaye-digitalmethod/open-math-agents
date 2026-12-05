import OMAStatements.S_mo_497497
import Mathlib

open OMA.S_mo_497497 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_497497.main := by
  classical
  let a : G := ⟨-1, by change (-1 : ℚ_[3]ˣ)^2 = 1; norm_num⟩
  have ha : a ≠ 1 := by
    intro h
    have h' := congrArg (fun t : G => ((t.val : ℚ_[3]ˣ) : ℚ_[3])) h
    change (-1 : ℚ_[3]) = 1 at h'
    norm_num at h'
  let b : G → ℂ := fun x => if x = 1 then 1 else 0
  refine ⟨fun x => b x - b (a * x), 1, ?_, ?_, ?_, one_ne_zero, ?_⟩
  · exact IsLocallyConstant.of_discrete _
  · exact (Set.toFinite _).isCompact
  · intro he
    have := congrFun he 1
    simp [b, ha] at this
  · intro μ _ F _ hF
    have hc (x : G) : F x = F 1 := by simpa using hF x 1
    simp only [hc, sub_mul]
    let d : G → ℂ := fun x => b x * (F 1) 1
    change ∫ x, d x - d (a*x) ∂μ = 0
    rw [integral_sub, integral_mul_left_eq_self, sub_self]
    · exact Integrable.of_finite
    · exact Integrable.of_finite
