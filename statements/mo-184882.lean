import Mathlib
/-! # Properties of solutions of Parabolic type equations
Source: https://mathoverflow.net/questions/184882

Necessary special case of the proposed assertion: dimension one, both potentials
identically zero. All functions below are in the unitary spatial Fourier
representation. `free f` is the mild solution with initial transform `f`;
`smoothed` applies the Fourier multiplier of the heat semigroup. Continuity
in L² is expressed by convergence of squared L² distances. The conclusions
bound the essential supremum of the L² norm and the time integral of the
squared H¹ norm (Plancherel).
-/
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace OMA.S_mo_184882
noncomputable def freq (x : ℝ) : ℝ := 4 * Real.pi ^ 2 * x ^ 2
noncomputable def free (f : ℝ → ℂ) (t x : ℝ) : ℂ :=
  Complex.exp (-(t * freq x : ℝ) * Complex.I) * f x
noncomputable def smoothed (f : ℝ → ℂ) (ε t x : ℝ) : ℂ :=
  (Real.exp (-ε * t * freq x) : ℂ) * free f t x

theorem main : ∀ (f : ℝ → ℂ), (∀ t : ℝ, MemLp (free f t) 2 volume) →
    (∀ s : ℝ, Tendsto (fun t : ℝ => ∫ x : ℝ, ‖free f t x - free f s x‖ ^ 2) (𝓝 s) (𝓝 0)) →
    ∀ ε ∈ Icc (0 : ℝ) 1,
      essSup (fun t => eLpNorm (smoothed f ε t) 2 volume) (volume.restrict (Icc (0 : ℝ) 1)) < ∞ ∧
      (∫⁻ t in Icc (0 : ℝ) 1, ∫⁻ x : ℝ,
        ENNReal.ofReal ((1 + freq x) * ‖smoothed f ε t x‖ ^ 2)) < ∞ := by sorry
end OMA.S_mo_184882
