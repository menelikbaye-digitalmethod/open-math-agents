import Mathlib

/-!
# Relative growth of occupancy-time quantiles for ergodic transformations

Source: https://mathoverflow.net/questions/483648
Credit: Sudharsan Rajendiran

Let `T` be an ergodic measure-preserving transformation of a measure space `(X, F, μ)` such that
every set `A` of positive measure satisfies `μ(A ∩ T^(-k) A) > 0` for some `k ≥ 1`. For `A` with
`0 < μ(A) < ∞`, `α ∈ (0,1)` and `n ≥ 1` let
`θ_n(A, α) = sup {t ≥ 0 : μ_A({x : ∑_{k=1}^n χ_A(T^k x) ≥ t}) ≥ α}`, where
`μ_A(B) = μ(A ∩ B) / μ(A)`. The asker wants to show that for sets `A, B` of positive finite measure
and `0 < α < β < 1`,
`liminf_{n → ∞} θ_n(A, α) / θ_n(B, β) ≥ μ(A) / μ(B)`
(a commenter also expects this to hold). We state this claim.

Formalization conventions:
* Ergodicity is Mathlib's `Ergodic T μ` (which includes that `T` is measure preserving).
* `μ_A(S) ≥ α` is written as `ofReal α * μ A ≤ μ (A ∩ S)`.
* `liminf ≥ L` is stated as: for every `c < L`, eventually `θ_n(A, α) / θ_n(B, β) ≥ c`
  (this avoids junk values of `liminf` in `ℝ`).
-/

namespace OMA.S_mo_483648

open MeasureTheory

/-- The occupancy time `∑_{k=1}^n χ_A(T^k x)`. -/
noncomputable def occ {X : Type} (T : X → X) (A : Set X) (n : ℕ) (x : X) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, A.indicator (fun _ => (1 : ℝ)) (T^[k] x)

/-- The quantile `θ_n(A, α)`. -/
noncomputable def theta {X : Type} [MeasurableSpace X] (μ : Measure X) (T : X → X)
    (A : Set X) (α : ℝ) (n : ℕ) : ℝ :=
  sSup {t : ℝ | 0 ≤ t ∧
    ENNReal.ofReal α * μ A ≤ μ (A ∩ {x | t ≤ occ T A n x})}

theorem main :
    ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) (T : X → X), Ergodic T μ →
      (∀ A : Set X, MeasurableSet A → 0 < μ A →
        ∃ k : ℕ, 1 ≤ k ∧ 0 < μ (A ∩ T^[k] ⁻¹' A)) →
      ∀ (A B : Set X), MeasurableSet A → MeasurableSet B →
        0 < μ A → μ A < ⊤ → 0 < μ B → μ B < ⊤ →
        ∀ α β : ℝ, 0 < α → α < β → β < 1 →
          ∀ c : ℝ, c < (μ A).toReal / (μ B).toReal →
            ∀ᶠ n in Filter.atTop, c ≤ theta μ T A α n / theta μ T B β n := by
  sorry

end OMA.S_mo_483648
