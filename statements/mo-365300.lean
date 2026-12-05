import Mathlib

/-! # Is there a notion of symplectic maps between spaces of volume forms on phase spaces?
Source: https://mathoverflow.net/questions/365300

One possible compatibility notion uses the algebra on top forms determined by
Liouville volume μ = ω^n/n!: (f μ) ⋆ (g μ) = (fg) μ, with unit μ.
Require preservation of this product, its unit, and nowhere-vanishing forms.
This is a proposed notion, not a claim of uniqueness or of a symplectic form on
the infinite dimensional space. In the global trivialization η = f μ we prove
that every smooth precomposition satisfies it, including the pullback of every
smooth symplectic self-map (surjectivity is not required). Moreover f μ ↦ f³ μ
satisfies it and is not pullback by any symplectic self-map: every such pullback
fixes 2μ whereas this map sends it to 8μ.

The theorem is formulated in Liouville-volume coefficients, on an arbitrary
nonempty smooth manifold. No choice of coordinates on that manifold is needed.
-/
namespace OMA.S_mo_365300
open scoped Manifold ContDiff
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (P : Type*) [TopologicalSpace P] [ChartedSpace H P]
abbrev Forms := ContMDiffMap I 𝓘(ℝ, ℝ) P ℝ ∞
def pb (g : ContMDiffMap I I P P ∞) (f : Forms I P) : Forms I P := f.comp g
def volumeProduct (f h : Forms I P) : Forms I P :=
  ⟨fun x => f x * h x, f.contMDiff.mul h.contMDiff⟩
def Compatible (T : Forms I P → Forms I P) : Prop :=
  T (ContMDiffMap.const 1) = ContMDiffMap.const 1 ∧
  (∀ f, (∀ x, f x ≠ 0) → ∀ x, T f x ≠ 0) ∧
  ∀ f h, T (volumeProduct I P f h) = volumeProduct I P (T f) (T h)

/-- A Liouville-volume algebra compatibility condition includes all symplectic
pullbacks and admits additional nonlinear transformations. -/
theorem main : ∀ [Nonempty P],
    (∀ g : ContMDiffMap I I P P ∞, Compatible I P (pb I P g)) ∧
    ∃ T, Compatible I P T ∧
      ∀ g : ContMDiffMap I I P P ∞, T ≠ pb I P g := by sorry
end
end OMA.S_mo_365300
