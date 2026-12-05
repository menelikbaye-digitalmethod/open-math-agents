import Mathlib

/-!
# Prove or disprove that u = 0 a.e. on ℝ^d

Source: https://mathoverflow.net/questions/428672
Credit: @Andyi955

Let `Ω ⊆ ℝ^d` be an open set, and let `k : ℝ^d → [0, ∞)` be measurable with `0 ∈ supp k`,
where `supp k` is the essential support
`ℝ^d \ ⋃ {O | O is open and k = 0 a.e. on O}`,
and `Ω_k = Ω + supp k`. Let `u : ℝ^d → ℝ` be measurable, and assume that:
* `k` is symmetric (`k x = k (-x)` for all `x`),
* `k x > 0` for all `x ∈ supp k`,
* `u = 0` a.e. on `ℝ^d \ Ω_k` and `u = 0` a.e. on `Ω`,
* `∬_{Ω × Ω_k} |u(y)|^2 k(x - y) dy dx = 0`.

The question asks to prove or disprove that `u = 0` a.e. on `ℝ^d`.

Conventions:
* `ℝ^d` is modeled as `Fin d → ℝ` equipped with product topology and Lebesgue measure `volume`.
* Since the integrand `|u(y)|^2 k(x - y)` is nonnegative and measurable (with no separate
  integrability hypothesis on `u` or `k`), the double integral is the extended nonnegative
  Lebesgue integral (`lintegral` via `ENNReal.ofReal`), matching the question's unrestricted
  application of Tonelli's theorem.
-/

namespace OMA.S_mo_428672

open MeasureTheory
open scoped Pointwise

/-- Essential support of `k : (Fin d → ℝ) → ℝ`: the complement of the union of all open sets
on which `k = 0` almost everywhere with respect to Lebesgue measure. -/
def essSupp {d : ℕ} (k : (Fin d → ℝ) → ℝ) : Set (Fin d → ℝ) :=
  (⋃₀ {O : Set (Fin d → ℝ) | IsOpen O ∧ k =ᵐ[volume.restrict O] 0})ᶜ

theorem main :
    ∀ (d : ℕ) (Ω : Set (Fin d → ℝ)) (k u : (Fin d → ℝ) → ℝ),
      IsOpen Ω →
      (∀ x, 0 ≤ k x) →
      Measurable k →
      (0 : Fin d → ℝ) ∈ essSupp k →
      Measurable u →
      (∀ x, k x = k (-x)) →
      (∀ x ∈ essSupp k, 0 < k x) →
      u =ᵐ[volume.restrict (Ω + essSupp k)ᶜ] 0 →
      u =ᵐ[volume.restrict Ω] 0 →
      (∫⁻ x in Ω, ∫⁻ y in (Ω + essSupp k),
        ENNReal.ofReal (|u y| ^ 2 * k (x - y))) = 0 →
      u =ᵐ[volume] 0 := by
  sorry

end OMA.S_mo_428672
