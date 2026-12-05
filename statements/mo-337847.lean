import Mathlib

namespace OMA.S_mo_337847

/-- A Banach measure on `ℝ²` is a finitely additive, isometry-invariant function on all subsets
of `ℝ²` taking values in `[0, ∞]` that agrees with Lebesgue measure on all Lebesgue measurable
sets. -/
def IsBanachMeasure (μ : Set (EuclideanSpace ℝ (Fin 2)) → ENNReal) : Prop :=
  μ ∅ = 0 ∧
  (∀ A B, Disjoint A B → μ (A ∪ B) = μ A + μ B) ∧
  (∀ (g : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)) A, μ (g '' A) = μ A) ∧
  (∀ A, MeasureTheory.NullMeasurableSet A MeasureTheory.volume → μ A = MeasureTheory.volume A)

/-- The `μ`-density of `A` at `x` is `d` if `μ (B_ε(x) ∩ A) / μ (B_ε(x)) → d` as `ε → 0⁺`. -/
def HasDensity (μ : Set (EuclideanSpace ℝ (Fin 2)) → ENNReal)
    (A : Set (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) (d : ENNReal) : Prop :=
  Filter.Tendsto
    (fun ε : ℝ => μ (Metric.ball x ε ∩ A) / μ (Metric.ball x ε))
    (nhdsWithin 0 (Set.Ioi 0)) (nhds d)

/-- Problem from MathOverflow 337847: Does Lebesgue's density theorem hold for every Banach
measure `μ` on `ℝ²`, i.e., for every subset `A ⊆ ℝ²` does `μ (B_ε(x) ∩ A) / μ (B_ε(x))`
converge to `0` or `1` as `ε → 0⁺` for `μ`-almost every `x ∈ ℝ²`? -/
theorem main :
    ∀ μ : Set (EuclideanSpace ℝ (Fin 2)) → ENNReal,
      IsBanachMeasure μ →
      ∀ A : Set (EuclideanSpace ℝ (Fin 2)),
        μ {x | ¬ (HasDensity μ A x 0 ∨ HasDensity μ A x 1)} = 0 := by
  sorry

end OMA.S_mo_337847
