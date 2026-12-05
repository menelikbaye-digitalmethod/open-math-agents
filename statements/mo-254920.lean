import Mathlib
/-! # The relation of the local principal representations of U(2) and GL(2)
https://mathoverflow.net/questions/254920
-/
namespace OMA.S_mo_254920
open Matrix
abbrev G (K : Type*) [Field K] := GL (Fin 2) K
/-- For the hyperbolic Hermitian form with antidiagonal matrix J, the second
component of a split isometry is J (g⁻¹)ᵗ J. -/
noncomputable def dual {K : Type*} [Field K] : G K ≃* G K :=
  ((Units.mapEquiv (Matrix.transposeRingEquiv (Fin 2) K).toMulEquiv).trans
    (Units.opEquiv.trans (MulEquiv.inv' (G K)).symm)).trans
      (Units.mapEquiv (Matrix.reindexAlgEquiv K K (Equiv.swap (0 : Fin 2) 1)).toMulEquiv)
/-- Split points written as a pair of matrices (conjugation exchanges factors). -/
noncomputable def U (K : Type*) [Field K] : Subgroup (G K × G K) where
  carrier := {p | dual p.1 = p.2}
  one_mem' := map_one _
  mul_mem' := by intro a b ha hb; exact (dual.map_mul a.1 b.1).trans (congrArg₂ (· * ·) ha hb)
  inv_mem' := by intro a ha; exact (map_inv dual a.1).trans (congrArg Inv.inv ha)

def entry {K : Type*} [Field K] (g : G K) (i j : Fin 2) : K := g.val i j
/-- Normalized induction in the locally constant function model; characters
are extended by zero at zero. The field norm is taken with local normalization. -/
def glSeries {K : Type*} [NormedField K] (c d : K →*₀ ℂ) (f : G K → ℂ) : Prop :=
  IsLocallyConstant f ∧ ∀ b : G K, entry b 1 0 = 0 → ∀ x,
    f (b*x) = (Real.sqrt ‖entry b 0 0 / entry b 1 1‖ : ℂ) * c (entry b 0 0) * (d (entry b 1 1))⁻¹ * f x
/-- On the unitary Borel the torus parameter α is the pair of upper-left
entries, and the root modulus is |N(α)|. -/
noncomputable def uSeries {K : Type*} [NormedField K] (c d : K →*₀ ℂ) (f : U K → ℂ) : Prop :=
  IsLocallyConstant f ∧ ∀ b : U K, entry b.val.1 1 0 = 0 → entry b.val.2 1 0 = 0 → ∀ x,
    f (b*x) = (Real.sqrt ‖entry b.val.1 0 0 * entry b.val.2 0 0‖ : ℂ) * c (entry b.val.1 0 0) * d (entry b.val.2 0 0) * f x

/-- First projection identifies the groups and identifies the full normalized
induced spaces by pullback, intertwining their right translations. -/
theorem main : ∀ (K : Type*) [NontriviallyNormedField K] [LocallyCompactSpace K] [IsUltrametricDist K]
    (c d : K →*₀ ℂ), (∀ x : K, ‖x‖ = 1 → c x = 1 ∧ d x = 1) →
    (∀ x : K, x ≠ 0 → ‖c x‖ = 1 ∧ ‖d x‖ = 1) →
    ∃ e : U K ≃* G K, (∀ g, e g = g.val.1) ∧ Continuous e ∧ Continuous e.symm ∧
    (∀ f, glSeries c d f ↔ uSeries c d (f ∘ e)) ∧
    ∀ (f : G K → ℂ) (g x : U K), (f ∘ e) (x*g) = f (e x * e g) := by sorry
end OMA.S_mo_254920
