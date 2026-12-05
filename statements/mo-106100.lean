import Mathlib

namespace OMA.S_mo_106100

/-- Title: The real group orbits on the flag variety always contains the holomorphic directions?
Source: https://mathoverflow.stackexchange.com/questions/106100

The rank-one instance of the proposed inclusion: take `G = SL₂(ℝ)` and
identify the Borel variety of `sl₂(ℂ)` with the complex lines in `ℂ²`, by
sending a line to its stabilizer Lie algebra. Conjugation then corresponds
to the action on lines. The chart consists of lines `ℂ(1,z)`; the base flag is
`z = 0`. Its orbit in the chart consists of the slopes of the first columns
of the real determinant-one matrices with nonzero first entry. In
holomorphic/antiholomorphic coordinates, a real tangent vector `v` embeds as
`(v, conj v)`. The assertion below is precisely the proposed inclusion for
this orbit and chart. -/
theorem main :
    let orbit : Set ℂ := {z | ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ≠ 0 ∧
      z = ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) /
        ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ)}
    let velocities : Set (ℂ × ℂ) := {p | ∃ c : ℝ → ℂ, ∃ v : ℂ,
      c 0 = 0 ∧ (∀ᶠ t in nhds (0 : ℝ), c t ∈ orbit) ∧
      HasDerivAt c v 0 ∧ p = (v, star v)}
    ({p : ℂ × ℂ | p.2 = 0} : Set (ℂ × ℂ)) ⊆ (Submodule.span ℂ velocities : Set (ℂ × ℂ)) := by
  sorry

end OMA.S_mo_106100
