import Mathlib

/-!
# Dual lower estimates and a counterexample for time differentiation

Source: https://mathoverflow.net/questions/414927

A lower bound for a surjective linear map gives the corresponding bound
for a dual functional in terms of its pullback. Without surjectivity the
time-dependent implication can fail even in a Hilbert space: differentiation
on paths vanishing at both endpoints has the asserted primal estimate, while
its adjoint in the integral pairing kills every constant path.
-/

open Set
open scoped InnerProductSpace

namespace OMA.S_mo_414927

structure DirichletCurve {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (u du : ℝ → H) : Prop where
  zero_left : u 0 = 0
  zero_right : u 1 = 0
  derivative : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt u (du t) t
  continuous_derivative : Continuous du

def AdjointPair {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v g : ℝ → H) : Prop :=
  ∀ (u du : ℝ → H), DirichletCurve u du →
    (∫ t in (0 : ℝ)..1, ⟪v t, du t⟫_ℝ) = ∫ t in (0 : ℝ)..1, ⟪g t, u t⟫_ℝ

theorem main :
    (∀ (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →ₗ[ℝ] F) (C : ℝ),
      0 ≤ C → Function.Surjective T → (∀ u, ‖u‖ ≤ C * ‖T u‖) →
      ∀ (v : F →L[ℝ] ℝ) (g : E →L[ℝ] ℝ), (∀ u, v (T u) = g u) → ‖v‖ ≤ C * ‖g‖) ∧
    (∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [Nontrivial H],
      (∀ (u du : ℝ → H), DirichletCurve u du → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖u t‖ ≤ ∫ s in (0 : ℝ)..1, ‖du s‖) ∧
      (∃ (v g : ℝ → H), Continuous v ∧ Continuous g ∧ AdjointPair v g ∧
        ∃ t ∈ Icc (0 : ℝ) 1, (∫ s in (0 : ℝ)..1, ‖g s‖) < ‖v t‖)) := by
  sorry

end OMA.S_mo_414927
