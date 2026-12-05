import Mathlib

/-!
# Limsup of P(T^{v_k} A) for a stochastic subsequence of a stationary ergodic sequence

Source: https://mathoverflow.net/questions/245214
-- Credit: @max-otc

Let `(X_k)` be a stationary ergodic sequence on a probability space `(Ω, F, P)` with shift `T`.
Let `v_k` be random variables in `ℕ` such that `v_k` is a function of `X_1, …, X_{v_k - 1}`
and `v_k > v_{k-1}`. Let `A` be an event with `P(A) > 0`.
The asker hopes that `limsup_{k→∞} P(T^{v_k} A) > 0` with no extra assumptions.
The answer and comments give counterexamples (for example, an irrational rotation).

Conventions:
* The shift `T : Ω → Ω` is measure preserving and ergodic, and `X (k+1) = X k ∘ T`.
* `T^{v_k} A` is the event `{ω | T^[v_k ω] ω ∈ A}`.
* "`v_k` is a function of `X_1, …, X_{v_k - 1}`" means: if `ω'` agrees with `ω` on the
  coordinates `X_i`, `1 ≤ i < v_k ω`, then `v_k ω' = v_k ω`.
* The `v_k` take values in `ℕ = {1, 2, …}` and are strictly increasing in `k`.
* The limsup is taken in `ℝ≥0∞`.
-/

open MeasureTheory

namespace OMA.S_mo_245214

theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (T : Ω → Ω) (E : Type) [MeasurableSpace E] (X : ℕ → Ω → E) (v : ℕ → Ω → ℕ)
      (A : Set Ω),
      Ergodic T P →
      (∀ k, Measurable (X k)) →
      (∀ k ω, X (k + 1) ω = X k (T ω)) →
      (∀ k, Measurable (v k)) →
      (∀ k ω, 1 ≤ v k ω) →
      (∀ k ω, v k ω < v (k + 1) ω) →
      (∀ k ω ω', (∀ i, 1 ≤ i → i < v k ω → X i ω = X i ω') → v k ω' = v k ω) →
      MeasurableSet A →
      0 < P A →
      0 < Filter.limsup (fun k => P {ω | T^[v k ω] ω ∈ A}) Filter.atTop := by
  sorry

end OMA.S_mo_245214
