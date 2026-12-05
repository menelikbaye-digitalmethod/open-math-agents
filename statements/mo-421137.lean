import Mathlib

/-!
# Karamata's Abelian/Tauberian theorem in the complex plane

Source: https://mathoverflow.net/questions/421137
Credit: @Gagar

Question (MathOverflow 421137, 2022). Fix `c, ρ > 0`. Let `(a_n)` be nonnegative reals such that
`A(s) = ∑ a_n s^n` converges for `s ∈ [0, 1)`. By Karamata's Tauberian theorem (Bingham, Goldie and
Teugels, Corollary 1.7.3) the following are equivalent:

* (i) `∑_{k=0}^{n} a_k ∼ c n^ρ / Γ(1 + ρ)` as `n → ∞`;
* (ii) `A(s) ∼ c / (1 - s)^ρ` as `s ↑ 1`.

Assume (i) and (ii). Is it true that `A(z) ∼ c / (1 - z)^ρ` as `z → 1` with `z ∈ ℂ`, `|z| < 1`,
i.e. also along tangential approaches, not only inside Stolz angles?

`main` states that the answer is no: there are `c, ρ > 0` and a nonnegative sequence satisfying
the convergence hypothesis, (i) and (ii), for which `A(z) ∼ c / (1 - z)^ρ` fails as `z → 1` inside
the open unit disc.

Conventions:
* `∼` is `Asymptotics.IsEquivalent`; `s ↑ 1` is the filter `𝓝[<] 1` on `ℝ`, and `z → 1` with
  `|z| < 1` is the filter `𝓝[Metric.ball 0 1] 1` on `ℂ`.
* `n^ρ` and `(1 - s)^ρ` are real powers; `(1 - z)^ρ` is the principal complex power, which is the
  natural branch since `Re (1 - z) > 0` on the disc.
* The question is the first one in the post. Its later edit (Question') asks the same thing under
  the stronger hypothesis `a_n ∼ c' n^(ρ - 1)`; that variant is not part of `main`.
-/

namespace OMA.S_mo_421137

open Filter Topology Asymptotics

/-- The asymptotics `A(z) ∼ c / (1 - z)^ρ` do not extend from radial (or Stolz-angle) approach to
unrestricted approach `z → 1` inside the unit disc. -/
theorem main : ¬ ∀ (c ρ : ℝ), 0 < c → 0 < ρ → ∀ a : ℕ → ℝ, (∀ n, 0 ≤ a n) →
    (∀ s : ℝ, 0 ≤ s → s < 1 → Summable fun n => a n * s ^ n) →
    (fun n : ℕ => ∑ k ∈ Finset.range (n + 1), a k) ~[atTop]
      (fun n : ℕ => c * (n : ℝ) ^ ρ / Real.Gamma (1 + ρ)) →
    (fun s : ℝ => ∑' n, a n * s ^ n) ~[𝓝[<] 1] (fun s : ℝ => c / (1 - s) ^ ρ) →
    (fun z : ℂ => ∑' n, (a n : ℂ) * z ^ n) ~[𝓝[Metric.ball 0 1] 1]
      (fun z : ℂ => (c : ℂ) / (1 - z) ^ (ρ : ℂ)) := by
  sorry

end OMA.S_mo_421137
