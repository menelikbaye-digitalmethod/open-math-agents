import Mathlib

/-!
# Homeomorphism between C[0, 1] and C[0, 1] \ {0}

Question: construct a homeomorphism between the Banach space `C[0, 1]` of continuous
real-valued functions on `[0, 1]` with the supremum norm and the punctured space
`C[0, 1] \ {0}`, where `0` denotes the identically zero function.

Formalized here: the existence of a homeomorphism between `C(Set.Icc (0 : ℝ) 1, ℝ)`
(equipped with the compact-open topology, which coincides with the supremum-norm
topology since `[0, 1]` is compact) and `{f : C(Set.Icc (0 : ℝ) 1, ℝ) // f ≠ 0}`.

Source: https://mathoverflow.net/questions/133837
-/

namespace OMA.S_mo_133837

/-- There exists a homeomorphism between `C([0, 1], ℝ)` and `C([0, 1], ℝ) \ {0}`. -/
theorem main :
    Nonempty (C(Set.Icc (0 : ℝ) 1, ℝ) ≃ₜ {f : C(Set.Icc (0 : ℝ) 1, ℝ) // f ≠ 0}) := by
  sorry

end OMA.S_mo_133837
