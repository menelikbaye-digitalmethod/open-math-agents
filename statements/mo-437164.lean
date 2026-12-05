import Mathlib

/-!
The question asks whether the Jordan decomposition of a matrix can be computed in a backward stable
way. This file states the decomposition itself, in Jordan-Chevalley form over ℂ: every linear map
f of ℂⁿ is f = N + S with N nilpotent and S semisimple, both polynomials in f.

Source: https://mathoverflow.net/questions/437164
-/

namespace OMA.S_mo_437164

/-- Jordan-Chevalley decomposition of a linear map of ℂⁿ. -/
theorem main : ∀ (n : ℕ) (f : Module.End ℂ (Fin n → ℂ)),
    ∃ N ∈ Algebra.adjoin ℂ {f}, ∃ S ∈ Algebra.adjoin ℂ {f},
      IsNilpotent N ∧ S.IsSemisimple ∧ f = N + S := by
  sorry

end OMA.S_mo_437164
