import Mathlib

namespace OMA.S_mo_196114

/-- Points `p = (x, y, z, w) = (p 0, p 1, p 2, p 3)` of `ℂ⁴`. -/
abbrev C4 := Fin 4 → ℂ

/-- The defining polynomial `g = x ^ 2 + y ^ 4 + z ^ 4 + w ^ 3` of the hypersurface
`X = {g = 0} ⊆ ℂ⁴`. -/
def g (p : C4) : ℂ := p 0 ^ 2 + p 1 ^ 4 + p 2 ^ 4 + p 3 ^ 3

/-- The projection `h : ℂ⁴ → ℂ` to the last coordinate `w`. -/
def h (p : C4) : ℂ := p 3

/-- The Zariski tangent space of the hypersurface `X = {g = 0}` at `p`,
namely the kernel of the differential `dg(p)`. -/
def zariskiTangent (p : C4) : Set C4 :=
  {v | fderiv ℂ g p v = 0}

/-- `f` is a local holomorphic section of `h` restricted to `X`, through the origin:
`f` is holomorphic near `0`, `f 0 = 0`, and for all `ζ` near `0` the point `f ζ`
lies on `X` and `h (f ζ) = ζ`. -/
def IsLocalHolSectionAtZero (f : ℂ → C4) : Prop :=
  AnalyticAt ℂ f 0 ∧ f 0 = 0 ∧ ∀ᶠ ζ in nhds (0 : ℂ), g (f ζ) = 0 ∧ h (f ζ) = ζ

/-- Answer: no. Submersivity of `h` on the Zariski tangent space at a mild singular
point does not give a local holomorphic section. The hypersurface
`x ^ 2 + y ^ 4 + z ^ 4 + w ^ 3 = 0` in `ℂ⁴` passes through `0`, is singular exactly at `0`
(an isolated singularity), the projection `h` to `w` maps the Zariski tangent space at `0`
onto `ℂ`, and yet `h|X` has no local holomorphic section through `0`. -/
theorem main :
    g 0 = 0 ∧
    fderiv ℂ g 0 = 0 ∧
    (∀ p : C4, g p = 0 → fderiv ℂ g p = 0 → p = 0) ∧
    (∀ t : ℂ, ∃ v ∈ zariskiTangent 0, h v = t) ∧
    ¬ ∃ f : ℂ → C4, IsLocalHolSectionAtZero f := by
  sorry

end OMA.S_mo_196114
