import Mathlib

/-!
# Isometry approximation on a bounded Euclidean domain
Source: https://mathoverflow.net/questions/512850

The index set σ parametrizes an arbitrary subset of a finite-dimensional
Euclidean space injectively. o is the point representing its origin. D is
the (positive) diameter. The question asks whether any choice of relative
distortion and a fraction strictly below one works uniformly over dimension,
domain and map. The approximating isometry may translate the origin.
-/
namespace OMA.S_mo_512850

noncomputable def distE {ι : Type} [Fintype ι] (x y : ι → ℝ) : ℝ :=
  Real.sqrt (∑ j, (x j - y j)^2)

theorem main : ∃ ε c : ℝ, 0 < ε ∧ ε < 1 ∧ 0 ≤ c ∧ c < 1 ∧
    ∀ (ι σ : Type) [Fintype ι] (o : σ) (x f : σ → ι → ℝ) (D : ℝ),
      Function.Injective x → x o = 0 → f o = 0 → 0 < D →
      IsLUB {d : ℝ | ∃ u v, distE (x u) (x v) = d} D →
      (∀ u v, |distE (f u) (f v) - distE (x u) (x v)| ≤ ε * D) →
      ∃ g : σ → ι → ℝ, (∀ u v, distE (g u) (g v) = distE (x u) (x v)) ∧
        ∀ u, distE (f u) (g u) ≤ c * D := by
  sorry

end OMA.S_mo_512850
