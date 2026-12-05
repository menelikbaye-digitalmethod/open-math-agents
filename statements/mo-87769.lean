import Mathlib
/-! # Variational Formulation of Boundary Value Problems With Unknown on the boundary
https://mathoverflow.net/questions/87769

Green-form version for regular solutions. H and B are the bulk and active-boundary
mass spaces; j includes regular functions into the bulk, r and d are the two
traces, N is the outward flux, C acts by the Robin coefficient. Interior tests
and admissible traces are assumed to separate bulk and boundary data respectively.
-/
namespace OMA.S_mo_87769

theorem main :
  ∀ {V H B D : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [AddCommGroup D] [Module ℝ D]
    (j : V →ₗ[ℝ] H) (r : V →ₗ[ℝ] B) (d : V →ₗ[ℝ] D)
    (L : V →ₗ[ℝ] H) (N : V →ₗ[ℝ] B) (C : B →ₗ[ℝ] B)
    (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (green : ∀ z v, d v = 0 → inner ℝ (L z) (j v) = -a z v + inner ℝ (N z) (r v))
    (interior : ∀ h : H, (∀ v, d v = 0 → r v = 0 → inner ℝ h (j v) = 0) → h = 0)
    (traces : ∀ b : B, (∀ v, d v = 0 → inner ℝ b (r v) = 0) → b = 0)
    (T : ℝ) (u : ℝ → V) (w : ℝ → B) (u0 : H) (g : ℝ → D)
    (hu : DifferentiableOn ℝ (fun t => j (u t)) (Set.Ioo 0 T))
    (hw : DifferentiableOn ℝ w (Set.Ioo 0 T)),
    let p := deriv (fun t => j (u t)); let q := deriv w
    (j (u 0) = u0 ∧ (∀ t ∈ Set.Icc 0 T, d (u t) = g t) ∧
      ∀ t ∈ Set.Ioo 0 T, p t = L (u t) ∧ q t = N (u t) ∧
        N (u t) = C (r (u t)) + w t) ↔
    (j (u 0) = u0 ∧ (∀ t ∈ Set.Icc 0 T, d (u t) = g t) ∧
      ∀ t ∈ Set.Ioo 0 T, ∀ v, d v = 0 → ∀ b : B,
        inner ℝ (p t) (j v) + a (u t) v + inner ℝ (q t) b =
          inner ℝ (C (r (u t)) + w t) (r v) + inner ℝ (C (r (u t)) + w t) b) := by
  sorry
end OMA.S_mo_87769
