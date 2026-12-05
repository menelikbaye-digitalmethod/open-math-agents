import Mathlib

/-! # When is a level set an immersed submanifold?
Source: https://mathoverflow.net/questions/429281

Counterexample to uniqueness even over a regular value: the same fiber admits
immersions from smooth manifolds of every positive finite cardinality.
Immersion is expressed by smoothness and pointwise injectivity of the differential.
-/
namespace OMA.S_mo_429281
open scoped Manifold ContDiff
abbrev Z := Fin 0 → ℝ
noncomputable instance charts (n : ℕ) : ChartedSpace Z (Fin n) := ChartedSpace.ofDiscreteTopology

theorem main :
    let f : ℝ → ℝ := id
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f ∧
    (∀ x, f x = 0 → Function.Surjective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f x)) ∧
    Module.finrank ℝ Z < Module.finrank ℝ ℝ ∧
    (∀ n : ℕ, IsManifold 𝓘(ℝ, Z) ∞ (Fin (n+1)) ∧ ∃ Φ : Fin (n+1) → ℝ,
      ContMDiff 𝓘(ℝ, Z) 𝓘(ℝ, ℝ) ∞ Φ ∧
      (∀ x, Function.Injective (mfderiv 𝓘(ℝ, Z) 𝓘(ℝ, ℝ) Φ x)) ∧
      Set.range Φ = f ⁻¹' {0}) ∧
    (∀ m n : ℕ, m ≠ n → ¬ Nonempty (Diffeomorph 𝓘(ℝ, Z) 𝓘(ℝ, Z) (Fin (m+1)) (Fin (n+1)) ∞)) := by
  sorry
end OMA.S_mo_429281
