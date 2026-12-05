import Mathlib
/-! # Poisson process subordinated by a gamma process
https://mathoverflow.net/questions/474968

Fix any simple nonexplosive realization of the original Poisson process, with count `N` and arrival epochs `T`. The equivalence is pathwise. In the usual independent subordination model one may sample the gamma clock on its own probability space with this realization held fixed. Only the one-time gamma laws of that clock are needed: in fact every count, including `n`, then has positive probability. Real-time functions below are only used at nonnegative times.
-/
namespace OMA.S_mo_474968
open MeasureTheory ProbabilityTheory

theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : ℝ → ℕ) (T : ℕ → ℝ) (G : ℝ → Ω → ℝ) (α β : ℝ),
    T 0 = 0 → StrictMono T → Filter.Tendsto T Filter.atTop Filter.atTop →
    (∀ j s, 0 ≤ s → (T j ≤ s ↔ j ≤ N s)) →
    (∀ ω, G 0 ω = 0) → (∀ ω, MonotoneOn (fun t => G t ω) (Set.Ici 0)) →
    0 < α → 0 < β → (∀ t, 0 < t → HasLaw (G t) (gammaMeasure (α*t) β) P) →
    ∀ n : ℕ, 0 < n → ∀ k : ℕ,
    (∀ ω, N (G (T n) ω) = k ↔ T k ≤ G (T n) ω ∧ G (T n) ω < T (k+1)) ∧
    0 < P {ω | N (G (T n) ω) = k} := by sorry
end OMA.S_mo_474968
