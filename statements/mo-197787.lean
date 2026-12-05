import Mathlib

/-! Vanishing theorems involving symmetric powers of Kahler differential
https://mathoverflow.net/questions/197787 -/

namespace OMA.S_mo_197787

/-- Laurent polynomials on the overlap of the standard two affine charts of
`ℙ¹_ℂ`, in the coordinate `z` on the first chart. -/
abbrev Overlap := ℤ →₀ ℂ

/-- The image of the Čech coboundary for a line bundle with second frame
`z ^ m` times the first. The two chart contributions are `ℂ[z]` and
`z ^ m ℂ[z⁻¹]`. -/
noncomputable def boundaries (m : ℤ) : Submodule ℂ Overlap :=
  Submodule.span ℂ
    ({Finsupp.single (n : ℤ) (1 : ℂ) | n : ℕ} ∪
     {Finsupp.single (m - (n : ℤ)) (1 : ℂ) | n : ℕ})

/-- The proposed vanishing bound, restricted to the smooth projective line
with the ample bundle `𝒪(1)`. In the coordinate `w = z⁻¹` the differential
is `dw = -z⁻² dz`; taking its `k`-th symmetric power and twisting `t`
times by `𝒪(1)` gives the transition exponent `t - 2*k` (the constant
sign is absorbed in the second frame). The quotient computes `H¹` since
the two charts and their intersection are affine. Here `d = 1`. -/
theorem main : ∀ k t : ℕ, 1 ≤ k → k + 1 ≤ t →
    Subsingleton (Overlap ⧸ boundaries ((t : ℤ) - 2 * (k : ℤ))) := by
  sorry

end OMA.S_mo_197787
