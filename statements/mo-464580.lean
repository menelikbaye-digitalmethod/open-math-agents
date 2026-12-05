import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.MvPowerSeries.GaussNorm
import Mathlib.RingTheory.MvPowerSeries.Restricted
import Mathlib.Topology.Maps.Basic

/-!
# Kernel of a map of Tate algebras

Source: https://mathoverflow.net/questions/464580 (MathOverflow #464580)

Let $A$ and $B$ be a pair of noetherian Tate algebras over $\mathbb{Q}_p$, and assume
$\dim_{\mathrm{Krull}}(B) > \dim_{\mathrm{Krull}}(A)$. Is it true that any morphism
$B \to A$ must have a non-trivial kernel?

We formalize "noetherian Tate algebra over $\mathbb{Q}_p$" as an affinoid $\mathbb{Q}_p$-algebra:
a Noetherian topological $\mathbb{Q}_p$-algebra admitting a continuous surjective
$\mathbb{Q}_p$-algebra quotient map from a free Tate algebra $T_n = \mathbb{Q}_p\langle X_1, \dots, X_n \rangle$
equipped with the Gauss norm topology, and morphisms as continuous $\mathbb{Q}_p$-algebra
homomorphisms.
-/

namespace OMA.S_mo_464580

open Filter
open scoped Topology

section TateAlgebra

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

/-- The free Tate algebra `T_n = ℚ_[p]⟨X₁, ..., Xₙ⟩` as the subalgebra of restricted
multivariate power series over `ℚ_[p]` with radius tuple `(1, ..., 1)`. -/
noncomputable def tateSubalgebra (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Subalgebra ℚ_[p] (MvPowerSeries (Fin n) ℚ_[p]) where
  __ := MvPowerSeries.IsRestricted.subring (R := ℚ_[p]) (σ := Fin n) (fun _ => 1)
  algebraMap_mem' a := MvPowerSeries.isRestricted_C (R := ℚ_[p]) (σ := Fin n) (fun _ => 1) a

/-- The free `n`-variable Tate algebra over `ℚ_[p]`. -/
abbrev TateAlgebra (p : ℕ) [Fact p.Prime] (n : ℕ) : Type := tateSubalgebra p n

private def hasGaussNorm (f : TateAlgebra p n) :
    MvPowerSeries.HasGaussNorm (fun x : ℚ_[p] => ‖x‖) (fun _ : Fin n => (1 : ℝ)) f.1 := by
  have hf : Tendsto (fun t : Fin n →₀ ℕ => ‖MvPowerSeries.coeff t f.1‖) cofinite (𝓝 0) := by
    have h : Tendsto (fun t : Fin n →₀ ℕ => ‖MvPowerSeries.coeff t f.1‖ * t.prod fun _ m => (1 : ℝ) ^ m)
        cofinite (𝓝 0) := f.2
    have hprod : ∀ t : Fin n →₀ ℕ, (t.prod fun _ m => (1 : ℝ) ^ m) = 1 := fun t => by
      simp [Finsupp.prod]
    simpa [hprod] using h
  have hfin : {t : Fin n →₀ ℕ | (1 : ℝ) ≤ ‖MvPowerSeries.coeff t f.1‖}.Finite := by
    have hev : ∀ᶠ t : Fin n →₀ ℕ in cofinite, ‖MvPowerSeries.coeff t f.1‖ < 1 := by
      filter_upwards [Metric.tendsto_nhds.mp hf 1 one_pos] with t ht
      simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using ht
    exact (Filter.eventually_cofinite.mp hev).subset fun t ht => not_lt.mpr ht
  obtain ⟨M, hM⟩ := (hfin.image (fun t : Fin n →₀ ℕ => ‖MvPowerSeries.coeff t f.1‖)).bddAbove
  refine ⟨max 1 M, ?_⟩
  rintro _ ⟨t, rfl⟩
  simp only [Finsupp.prod, one_pow, Finset.prod_const_one, mul_one]
  by_cases ht : (1 : ℝ) ≤ ‖MvPowerSeries.coeff t f.1‖
  · exact le_trans (hM ⟨t, ht, rfl⟩) (le_max_right _ _)
  · exact le_trans (le_of_not_ge ht) (le_max_left _ _)

noncomputable instance : Dist (TateAlgebra p n) where
  dist f g := MvPowerSeries.gaussNorm (fun x : ℚ_[p] => ‖x‖) (fun _ : Fin n => (1 : ℝ)) (f.1 - g.1)

noncomputable instance : MetricSpace (TateAlgebra p n) where
  dist_self f := by
    change MvPowerSeries.gaussNorm _ _ (f.1 - f.1) = 0
    rw [sub_self, MvPowerSeries.gaussNorm_zero _ _ norm_zero]
  dist_comm f g := by
    change MvPowerSeries.gaussNorm _ _ (f.1 - g.1) = MvPowerSeries.gaussNorm _ _ (g.1 - f.1)
    rw [← neg_sub f.1 g.1, MvPowerSeries.gaussNorm_neg _ _ norm_neg]
  dist_triangle f g h := by
    change MvPowerSeries.gaussNorm _ _ (f.1 - h.1) ≤
      MvPowerSeries.gaussNorm _ _ (f.1 - g.1) + MvPowerSeries.gaussNorm _ _ (g.1 - h.1)
    have hsub : f.1 - h.1 = (f.1 - g.1) + (g.1 - h.1) := by abel
    rw [hsub]
    have hadd := MvPowerSeries.gaussNorm_add_le_max (fun x : ℚ_[p] => ‖x‖)
      (fun _ : Fin n => (1 : ℝ)) (f.1 - g.1) (g.1 - h.1)
      (fun _ => zero_le_one) (fun _ => norm_nonneg _)
      (fun a b => IsUltrametricDist.norm_add_le_max a b)
      (hasGaussNorm (f - g)) (hasGaussNorm (g - h))
    exact hadd.trans (max_le
      (le_add_of_nonneg_right (MvPowerSeries.gaussNorm_nonneg _ _ _ (fun _ => norm_nonneg _)))
      (le_add_of_nonneg_left (MvPowerSeries.gaussNorm_nonneg _ _ _ (fun _ => norm_nonneg _))))
  eq_of_dist_eq_zero {f g} hfg := by
    change MvPowerSeries.gaussNorm (fun x : ℚ_[p] => ‖x‖) (fun _ : Fin n => (1 : ℝ))
      (f.1 - g.1) = 0 at hfg
    rw [MvPowerSeries.gaussNorm_eq_zero_iff (fun x : ℚ_[p] => ‖x‖) (fun _ : Fin n => (1 : ℝ))
      (f.1 - g.1) norm_zero (fun _ => norm_nonneg _)
      (fun _ hx => norm_eq_zero.mp hx) (fun _ => one_pos) (hasGaussNorm (f - g)),
      sub_eq_zero] at hfg
    exact Subtype.ext hfg

end TateAlgebra

/-- An affinoid `ℚ_[p]`-algebra: a Noetherian topological `ℚ_[p]`-algebra admitting a
continuous surjective quotient map from a free Tate algebra `TateAlgebra p n`. -/
def IsAffinoidAlgebra (p : ℕ) [Fact p.Prime] (A : Type*)
    [CommRing A] [TopologicalSpace A] [Algebra ℚ_[p] A] : Prop :=
  IsNoetherianRing A ∧ IsTopologicalRing A ∧ ContinuousSMul ℚ_[p] A ∧
  ∃ (n : ℕ) (π : TateAlgebra p n →ₐ[ℚ_[p]] A),
    Function.Surjective π ∧ Topology.IsQuotientMap π

/-- MathOverflow #464580: If `A` and `B` are Noetherian Tate algebras (affinoid algebras) over
`ℚ_[p]` with `dim_Krull(B) > dim_Krull(A)`, must every continuous `ℚ_[p]`-algebra morphism
`B → A` have a non-trivial kernel? -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (A B : Type)
      [CommRing A] [TopologicalSpace A] [Algebra ℚ_[p] A]
      [CommRing B] [TopologicalSpace B] [Algebra ℚ_[p] B],
      IsAffinoidAlgebra p A → IsAffinoidAlgebra p B →
      ringKrullDim A < ringKrullDim B →
      ∀ (f : B →ₐ[ℚ_[p]] A), Continuous f → RingHom.ker f ≠ ⊥ := by
  sorry

end OMA.S_mo_464580
