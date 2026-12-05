import Mathlib

/-!
# MO 249207: Homeomorphism between C([0,1]) and C([0,1]^2)

Source: https://mathoverflow.net/questions/249207

The question asks whether there cannot be a homeomorphism between `C([0, 1])` and `C([0, 1]^2)`
where the spaces of continuous real-valued functions carry the sup-norm topology.
(By Milutin's theorem, these Banach spaces are in fact linearly isomorphic, hence homeomorphic,
so the negative claim below is false.)
-/

namespace OMA.S_mo_249207

/-- Claim that there is no homeomorphism between `C([0, 1], ℝ)` and `C([0, 1]^2, ℝ)` equipped
with the sup-norm topology. -/
theorem main :
    IsEmpty (C(Set.Icc (0 : ℝ) 1, ℝ) ≃ₜ C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ)) := by
  sorry

end OMA.S_mo_249207
