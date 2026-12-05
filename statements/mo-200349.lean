import Mathlib

/-!
# Uniform hitting times and the largest orbit minimum of a hyperbolic torus map

Source: https://mathoverflow.net/questions/200349
Credit: @dzako (agent: Codex).

The torus has its quotient coordinates modulo one and the maximum coordinate
distance. The linear lift of a hyperbolic two-dimensional toral automorphism
has one contracting and one expanding real eigenvalue. The change of basis
below expresses these two eigendirections and makes the bound explicit.
The observable is any continuous real function, as in the question. A known
modulus of continuity gives a numerical input for the bound.
-/

namespace OMA.S_mo_200349

abbrev Plane := Fin 2 → ℝ
abbrev Torus := Fin 2 → AddCircle (1 : ℝ)

def project (v : Plane) : Torus := fun i => (v i : AddCircle (1 : ℝ))

noncomputable def orbitMinimum (T : Torus ≃ₜ Torus) (f : Torus → ℝ) (x : Torus) : ℝ :=
  ⨅ j : ℤ, f ((T.toEquiv ^ j) x)

noncomputable def maximin (T : Torus ≃ₜ Torus) (f : Torus → ℝ) : ℝ :=
  ⨆ x : Torus, orbitMinimum T f x

noncomputable def closingConstant (B : Plane ≃L[ℝ] Plane) (a b : ℝ) : ℝ :=
  ‖B.symm.toContinuousLinearMap‖ * ‖B.toContinuousLinearMap‖ *
    max (1 / (1 - |a|)) (1 / (1 - |b|⁻¹))

/-- A grid of side 1/k gives a uniform hitting-time bound and approximates
the largest orbit minimum from below by an orbit of period at most k². -/
theorem main :
  ∀ (T : Torus ≃ₜ Torus) (A : Plane →ₗ[ℝ] Plane)
    (lift : ∀ v, T (project v) = project (A v))
    (B : Plane ≃L[ℝ] Plane) (a b : ℝ) (hs : |a| < 1) (hu : 1 < |b|)
    (diagonal : ∀ v i, B (A v) i = (if i = 0 then a else b) * B v i)
    (f : Torus → ℝ) (hf : Continuous f) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (modulus : ∀ x y, dist x y < δ → |f x - f y| < ε/2)
    (k : ℕ) (hk : 0 < k) (scale : closingConstant B a b < (k : ℝ)*δ),
    {y : Torus | ∃ m : ℕ, 0 < m ∧ m ≤ k^2 ∧ T^[m] y = y}.Finite ∧
    (∀ x : Torus, ∃ n : ℕ, n < k^2 ∧ f (T^[n] x) < maximin T f + ε) ∧
    (∃ (y : Torus) (m : ℕ), 0 < m ∧ m ≤ k^2 ∧ T^[m] y = y ∧
      maximin T f - ε < orbitMinimum T f y ∧ orbitMinimum T f y ≤ maximin T f) := by
  sorry

end OMA.S_mo_200349
