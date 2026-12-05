import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Uniform convergence of greedy polynomial interpolation

Source: alext87, https://mathoverflow.net/questions/149431 (CC BY-SA 3.0).
This is the continuous-function question. If the residual vanishes identically, a fresh node may be chosen arbitrarily and all subsequent interpolants remain exact.
-/

namespace OMA.S_mo_149431

abbrev I := Set.Icc (-1 : ℝ) 1

theorem main : ∀ f : C(I, ℝ), ∀ x : ℕ → I, ∀ p : ℕ → Polynomial ℝ,
    Function.Injective x →
    (∀ t : I, |f t| ≤ |f (x 0)|) →
    (∀ k, (p k).natDegree ≤ k ∧ ∀ j ≤ k, (p k).eval (x j : ℝ) = f (x j)) →
    (∀ (k : ℕ) (t : I), |f t - (p k).eval (t : ℝ)| ≤
      |f (x (k + 1)) - (p k).eval (x (k + 1) : ℝ)|) →
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N, ∀ t : I,
      |f t - (p k).eval (t : ℝ)| < ε := by
  sorry

end OMA.S_mo_149431
