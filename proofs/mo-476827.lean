import OMAStatements.S_mo_476827
import Mathlib
open OMA.S_mo_476827
 theorem OMA.solution : type_of% @OMA.S_mo_476827.main := by
  constructor
  · refine ⟨Complex.I, 1/2, by simp, fun x y => mul_add _ _ _, ?_⟩
    rintro ⟨b, hb, he⟩
    have h := congrArg (PowerSeries.coeff (R := ℂ) 1) he
    simp [series, PowerSeries.coeff_C_mul] at h
    subst b
    obtain ⟨m,n,hm⟩ := hb 1 ⟨1,0,by simp⟩
    have hr := congrArg Complex.re hm
    norm_num [Complex.mul_re] at hr
    have : (2:ℝ) * (m:ℝ) = 1 := by linarith
    have hh : (2:ℤ) * m = 1 := by exact_mod_cast this
    omega
  · intro P Q p q _ _ _ _ r s
    constructor
    · intro f g he
      have ht (x : r.ker) : f x ∈ s.ker := by
        change s (f x) = 0
        have h := DFunLike.congr_fun he (x : P)
        change s (f x) = g (r x) at h
        simpa [show r x = 0 from x.property] using h
      exact ⟨(f.comp r.ker.subtype).codRestrict s.ker ht, fun _ => rfl⟩
    · exact ⟨0,0,0,rfl,rfl, by ext; simp, fun _ => rfl⟩
