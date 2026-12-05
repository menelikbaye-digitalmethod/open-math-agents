import Mathlib

/-! # Dissipative Hamiltonian System with a Periodic Force
Source: https://mathoverflow.net/questions/78698

The proposed universal implication is tested on the standard symplectic plane.
In its global coordinates, covectors are specified by their two coefficients.
We use the convention in which the sharp of `(a,b)` is `(b,-a)`;
thus the Hamiltonian vector field is `(H_p,-H_q)`.
The source deduces stability from the strict dissipation condition rather than
assuming it independently; we even require the point to be an equilibrium.
-/
namespace OMA.S_mo_78698

abbrev Plane := ℝ × ℝ

def sharp (a : Plane) : Plane := (a.2, -a.1)

noncomputable def hamiltonianField (H : Plane → ℝ) (x : Plane) : Plane :=
  (fderiv ℝ H x (0, 1), -fderiv ℝ H x (1, 0))

theorem main :
    ∀ (H : Plane → ℝ) (F : Plane → Plane) (f : ℝ → Plane → Plane)
      (x₀ : Plane) (T : ℝ),
      ContDiff ℝ ⊤ H → ContDiff ℝ ⊤ F →
      ContDiff ℝ ⊤ (fun z : ℝ × Plane => f z.1 z.2) →
      0 < T → (∀ x, Function.Periodic (fun t => f t x) T) →
      hamiltonianField H x₀ + sharp (F x₀) = 0 →
      (∀ x ≠ x₀, fderiv ℝ H x (sharp (F x)) < 0) →
      ∀ U : Set Plane, U ∈ nhds x₀ →
      ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
        ∃ (γ : ℝ → Plane) (S : ℝ), 0 < S ∧ Function.Periodic γ S ∧
          (∀ t, γ t ∈ U) ∧
          ∀ t, HasDerivAt γ
            (hamiltonianField H (γ t) + sharp (F (γ t) + ε • f t (γ t))) t := by
  sorry

end OMA.S_mo_78698
