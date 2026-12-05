import Mathlib

/-!
# Improving equi-integrability for a family F in L^1(Omega)

Source: https://mathoverflow.net/questions/307803
Credit: @pankajarm

What is stated: For any measure space (Omega, mu) and any uniformly integrable family f of
real-valued functions in L^1(Omega, mu), there exists a C^1, convex, strictly increasing,
superlinear function Phi : R -> R (nonnegative on [0, infinity)) such that the composed family
{Phi(|u|) : u in F} is also uniformly integrable in L^1(Omega, mu) (in particular, bounded in
L^1(Omega, mu) and equi-integrable).

Reading choices: The question starts from a weakly compact subset F of L^1(Omega), notes that
Dunford-Pettis gives uniform integrability, and asks whether a de la Vallee-Poussin function Phi
can be chosen so that {Phi(u) : u in F} is equi-integrable (and ideally C^1). We state the
stronger result starting directly from MeasureTheory.UniformIntegrable f 1 mu on an arbitrary
measure space, applying Phi to |f i omega| (matching the nonnegative reduction in the answers)
and concluding both C^1 regularity and MeasureTheory.UniformIntegrable (which bundles
a.e. strong measurability, L^1 boundedness, and equi-integrability).

Asks left out: None; both the main equi-integrability question and the ideal C^1 regularity are
included.

How it is settled: Proved affirmatively by constructing an explicit strictly increasing sequence
of thresholds from uniform integrability, a continuous piecewise-linear weight theta with
Phi_0(t) = integral_0^t theta(s) ds uniformly L^1-bounded on F, and setting
Phi(t) = integral_0^t sqrt(theta(s)) ds so that Phi(t) / Phi_0(t) -> 0 as t -> infinity.
-/

namespace OMA.S_mo_307803

theorem main :
    ∀ (Ω ι : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
      (f : ι → Ω → ℝ),
      MeasureTheory.UniformIntegrable f 1 μ →
      ∃ Φ : ℝ → ℝ,
        (∀ t, 0 ≤ t → 0 ≤ Φ t) ∧
        StrictMonoOn Φ (Set.Ici 0) ∧
        ConvexOn ℝ (Set.Ici 0) Φ ∧
        ContDiff ℝ 1 Φ ∧
        Filter.Tendsto (fun t => Φ t / t) Filter.atTop Filter.atTop ∧
        MeasureTheory.UniformIntegrable (fun i ω => Φ |f i ω|) 1 μ := by
  sorry

end OMA.S_mo_307803
