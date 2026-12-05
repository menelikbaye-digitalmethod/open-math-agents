import Mathlib

/-!
# An observable finite Gramian bound for the continuous Lyapunov equation

Source: https://mathoverflow.net/questions/487334

The observation operator C is the transpose of the input matrix in the question.
Hurwitz stability is expressed by decay of the solutions of z' = Az for every
initial state. The symmetric Lyapunov equation is written on quadratic forms.
In dimension d+1, compute the smallest Rayleigh quotient of the finite Gramian
with factors C(I+A)^k(I-A)^(d-k). The bound below uses only A and C and gives
a strictly positive lower bound on every Rayleigh quotient of the solution.
-/

namespace OMA.S_mo_487334

open Filter Set
open scoped Topology RealInnerProductSpace

abbrev E (n:ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def energy {d p:ℕ} (A : E (d+1) →L[ℝ] E (d+1)) (C : E (d+1) →L[ℝ] E p)
    (v : E (d+1)) : ℝ :=
  ∑ k ∈ Finset.range (d+1), ‖C (((1+A)^k * (1-A)^(d-k)) v)‖^2

noncomputable def bound {d p:ℕ} (A : E (d+1) →L[ℝ] E (d+1)) (C : E (d+1) →L[ℝ] E p) : ℝ :=
  2 * sInf (energy A C '' Metric.sphere 0 1) / (1+‖(1-A)^(d+1)‖^2)

theorem main : ∀ (d p:ℕ) (A X : E (d+1) →L[ℝ] E (d+1)) (C : E (d+1) →L[ℝ] E p),
    (∀ v, ∃ z : ℝ → E (d+1), z 0=v ∧ (∀ t, HasDerivAt z (A (z t)) t) ∧ Tendsto z atTop (𝓝 0)) →
    (∀ v, (∀ j:ℕ, j ≤ d → C ((A^j) v)=0) → v=0) →
    IsSelfAdjoint X →
    (∀ v, ⟪X (A v),v⟫ + ⟪X v,A v⟫ = -‖C v‖^2) →
    0 < bound A C ∧ ∀ v, bound A C * ‖v‖^2 ≤ ⟪X v,v⟫ := by
  sorry

end OMA.S_mo_487334
