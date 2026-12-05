import Mathlib

/-!
The question asks about the abstract Jordan decomposition in a simple Lie algebra. This file states
the linear-algebra Jordan-Chevalley decomposition it is modelled on: over a perfect field, every
endomorphism f of a finite-dimensional space is f = N + S with N nilpotent and S semisimple, both
polynomials in f.

Source: https://mathoverflow.net/questions/387200
-/

namespace OMA.S_mo_387200

/-- Jordan-Chevalley decomposition over a perfect field. -/
theorem main : ∀ (K V : Type) [Field K] [PerfectField K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : Module.End K V),
    ∃ N ∈ Algebra.adjoin K {f}, ∃ S ∈ Algebra.adjoin K {f},
      IsNilpotent N ∧ S.IsSemisimple ∧ f = N + S := by
  sorry

end OMA.S_mo_387200
