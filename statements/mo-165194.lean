import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Continuous translation-invariant length metrics on Euclidean space

Source: https://mathoverflow.net/questions/165194 (alvarezpaiva, 5 May 2014).

Every continuous translation-invariant length metric on `ℝ^n` comes from a norm.
-/

namespace OMA.S_mo_165194

/-- A continuous translation-invariant length metric on `Fin n → ℝ` comes from a norm. -/
theorem main :
    ∀ (n : ℕ) (M : MetricSpace (Fin n → ℝ)),
      Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) => @dist _ M.toDist p.1 p.2) →
      (∀ x y z : Fin n → ℝ, @dist _ M.toDist (x + z) (y + z) = @dist _ M.toDist x y) →
      (∀ x y : Fin n → ℝ,
        ENNReal.ofReal (@dist _ M.toDist x y) =
          ⨅ (γ : Path x y),
            @eVariationOn unitInterval inferInstance (Fin n → ℝ) M.toPseudoEMetricSpace γ
              Set.univ) →
      ∃ norm : (Fin n → ℝ) → ℝ,
        (∀ x, 0 ≤ norm x) ∧
        (∀ x, norm x = 0 ↔ x = 0) ∧
        (∀ (c : ℝ) (x : Fin n → ℝ), norm (c • x) = |c| * norm x) ∧
        (∀ x y, norm (x + y) ≤ norm x + norm y) ∧
        (∀ x y, @dist _ M.toDist x y = norm (x - y)) := by
  sorry

end OMA.S_mo_165194
