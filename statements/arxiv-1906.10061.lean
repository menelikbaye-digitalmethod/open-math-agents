import Mathlib

/-!
# Isoperimetric bounds on the count of low Neumann eigenvalues

Source: https://arxiv.org/abs/1906.10061, Conjectures 1 and 2.

The general statement includes the planar case. We use the variational
characterization of the eigenvalues, with compactly supported smooth
Dirichlet tests and finite-dimensional spaces of smooth Neumann tests.
Restrictions of the latter spaces must have the same dimension as the
original spaces. Smooth restrictions form a dense core for the Neumann
quadratic form on bounded Lipschitz domains.
-/

namespace OMA.S_arxiv_1906_10061

open MeasureTheory
open scoped NNReal ContDiff

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def LipschitzDomain {d : ℕ} (Ω : Set (Space (d + 1))) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧
    ∀ x ∈ frontier Ω,
      ∃ (e : Space (d + 1) ≃ᵃⁱ[ℝ] Space (d + 1)) (r : ℝ)
        (K : ℝ≥0) (g : Space d → ℝ),
        0 < r ∧ LipschitzWith K g ∧
          ∀ y ∈ Metric.ball x r,
            y ∈ Ω ↔ g (WithLp.toLp 2 (fun i => (e y) i.castSucc)) < (e y) (Fin.last d)

noncomputable def rayleigh {d : ℕ} (Ω : Set (Space d)) (u : Space d → ℝ) : ℝ :=
  (∫ x in Ω, ‖fderiv ℝ u x‖ ^ 2) / (∫ x in Ω, (u x) ^ 2)

noncomputable def firstDirichlet {d : ℕ} (Ω : Set (Space d)) : ℝ :=
  sInf {a | ∃ u : Space d → ℝ, ContDiff ℝ ∞ u ∧
    HasCompactSupport u ∧ tsupport u ⊆ Ω ∧ u ≠ 0 ∧ a = rayleigh Ω u}

noncomputable def neumann {d : ℕ} (Ω : Set (Space d)) (k : ℕ) : ℝ :=
  sInf {a | ∃ W : Submodule ℝ (Space d → ℝ),
    Module.Finite ℝ W ∧ Module.finrank ℝ W = k + 1 ∧
    (∀ u ∈ W, ContDiff ℝ ∞ u) ∧
    Function.Injective (fun u : W => Ω.domRestrict u.val) ∧
    a = sSup {b | ∃ u : W, u ≠ 0 ∧ b = rayleigh Ω u.val}}

noncomputable def eigenvalueCount {d : ℕ} (Ω : Set (Space d)) : ℕ :=
  Nat.card {k : ℕ // neumann Ω k ≤ firstDirichlet Ω}

noncomputable def isoperimetricRatio {d : ℕ} (Ω : Set (Space (d + 1))) : ℝ :=
  ((μH[(d : ℝ)] (frontier Ω)).toReal ^ (d + 1)) / ((volume Ω).toReal ^ d)

theorem main : ∀ d : ℕ, 1 ≤ d →
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ Ω : Set (Space (d + 1)), LipschitzDomain Ω →
        c₁ * isoperimetricRatio Ω ≤ (eigenvalueCount Ω : ℝ) ∧
          (eigenvalueCount Ω : ℝ) ≤ c₂ * isoperimetricRatio Ω := by
  sorry

end OMA.S_arxiv_1906_10061
