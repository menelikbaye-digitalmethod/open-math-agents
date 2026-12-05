import Mathlib
/-! # Non-zero, divergence-free vector fields on 2-torus
Source: https://mathoverflow.net/questions/111494

Counterexample for constant scalar rescaling. In the standard trivialization
of the tangent bundle of R²/Z², a smooth vector field is a smooth Z²-periodic
map from R² to R². The partial derivatives below express divergence and
`i_X μ = dH + 2 dζ`. We use the flow criterion for conjugacy: a change of
coordinates carrying X to a constant v must carry every projected integral
curve to the translation curve with the same time parameter. Even an
arbitrary bijection cannot do this for the shear below.
-/
namespace OMA.S_mo_111494
abbrev Torus := AddCircle (1 : ℝ) × AddCircle (1 : ℝ)
def project (p : ℝ × ℝ) : Torus := (p.1, p.2)
noncomputable def X (p : ℝ × ℝ) : ℝ × ℝ := (2 + Real.cos (2 * Real.pi * p.2), 0)
noncomputable def H (p : ℝ × ℝ) : ℝ := Real.sin (2 * Real.pi * p.2) / (2 * Real.pi)
noncomputable def F (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + t * (2 + Real.cos (2 * Real.pi * p.2)), p.2)
theorem main :
    ContDiff ℝ (⊤ : ℕ∞) X ∧
    (∀ (p : ℝ × ℝ) (m n : ℤ), X (p.1 + m, p.2 + n) = X p) ∧
    (∀ p, X p ≠ 0) ∧
    (∀ p : ℝ × ℝ,
      deriv (fun x => (X (x, p.2)).1) p.1 +
      deriv (fun y => (X (p.1, y)).2) p.2 = 0) ∧
    ContDiff ℝ (⊤ : ℕ∞) H ∧
    (∀ (p : ℝ × ℝ) (m n : ℤ), H (p.1 + m, p.2 + n) = H p) ∧
    (∀ p : ℝ × ℝ,
      -(X p).2 = deriv (fun x => H (x, p.2)) p.1 + 0 ∧
       (X p).1 = deriv (fun y => H (p.1, y)) p.2 + 2) ∧
    (∀ p, F 0 p = p) ∧
    (∀ p t, HasDerivAt (fun s => F s p) (X (F t p)) t) ∧
    ¬ ∃ (φ : Torus ≃ Torus) (v : ℝ × ℝ),
      ∀ (t : ℝ) (p : ℝ × ℝ),
        φ (project (F t p)) = φ (project p) + project (t * v.1, t * v.2) := by
  sorry
end OMA.S_mo_111494
