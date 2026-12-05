import Mathlib

/-!
# Tauberian theorem converse (MathOverflow 376176)

We formalize Korevaar's Tauberian converse to the Wiener-Ikehara theorem and the
oscillatory counterexample when only positive liminf and finite limsup hold:

1. If `s : StieltjesFunction ℝ` satisfies `s(v) / v → A` as `v → ∞`, then in
   every Stolz sector `{z : ℂ | 1 < z.re ∧ |Complex.arg (z - 1)| ≤ θ₀}`
   (`0 ≤ θ₀ < π / 2`), the Mellin-Stieltjes transform satisfies
   `(z - 1) * ∫ v in [1, ∞), v ^ (-z) ds(v) → A` as `z → 1`.
2. If `0 < c ≤ s(v) / v ≤ C` eventually as `v → ∞`, then along the real ray
   `x → 1⁺`, every epsilon-neighborhood `[c - ε, C + ε]` eventually contains
   `(x - 1) * ∫ v in [1, ∞), v ^ (-x) ds(v)`.
3. However, `0 < liminf (s(v) / v) < limsup (s(v) / v) < ∞` does not force
   pole-type behavior at `z = 1`: there exists `s : StieltjesFunction ℝ` with
   `0 < c ≤ s(v) / v ≤ C` eventually and `liminf (s(v) / v) < limsup (s(v) / v)`
   for which `(x - 1) * ∫ v in [1, ∞), v ^ (-x) ds(v)` has no limit as `x → 1⁺`.
-/

namespace OMA.S_mo_376176

open Filter MeasureTheory Topology

/-- Korevaar's Tauberian converse in Stolz sectors, together with bounded
oscillation bounds and a counterexample showing `0 < liminf < limsup < ∞` does
not imply pole-type behavior at `z = 1`. -/
theorem main :
    (∀ (s : StieltjesFunction ℝ) (A : ℝ),
      Tendsto (fun v : ℝ => s v / v) atTop (𝓝 A) →
      ∀ θ₀ : ℝ, 0 ≤ θ₀ → θ₀ < Real.pi / 2 →
        Tendsto (fun z : ℂ => (z - 1) * ∫ v in Set.Ici (1 : ℝ), (v : ℂ) ^ (-z) ∂s.measure)
          (𝓝[{z : ℂ | 1 < z.re ∧ |Complex.arg (z - 1)| ≤ θ₀}] 1) (𝓝 (A : ℂ))) ∧
    (∀ (s : StieltjesFunction ℝ) (c C : ℝ), 0 < c →
      (∀ᶠ v in atTop, c ≤ s v / v ∧ s v / v ≤ C) →
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ x in 𝓝[>] (1 : ℝ),
          c - ε ≤ (x - 1) * ∫ v in Set.Ici (1 : ℝ), v ^ (-x) ∂s.measure ∧
            (x - 1) * ∫ v in Set.Ici (1 : ℝ), v ^ (-x) ∂s.measure ≤ C + ε) ∧
    (∃ (s : StieltjesFunction ℝ) (c C : ℝ),
      0 < c ∧
      (∀ᶠ v in atTop, c ≤ s v / v ∧ s v / v ≤ C) ∧
      liminf (fun v : ℝ => s v / v) atTop < limsup (fun v : ℝ => s v / v) atTop ∧
      ¬ ∃ L : ℂ,
        Tendsto (fun x : ℝ => ((x : ℂ) - 1) * ∫ v in Set.Ici (1 : ℝ), (v : ℂ) ^ (-(x : ℂ)) ∂s.measure)
          (𝓝[>] (1 : ℝ)) (𝓝 L)) := by
  sorry

end OMA.S_mo_376176
