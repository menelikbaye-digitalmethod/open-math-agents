import Mathlib

/-!
# Multivariate extensions of Ledoux--Talagrand contraction principle

Source: https://mathoverflow.net/questions/392342
Credit: @yhay81

The Ledoux--Talagrand contraction principle: for independent Rademacher signs `ε_i`, contractions
`φ_i : ℝ → ℝ` with `φ_i(0) = 0`, a nonnegative nondecreasing convex `F : [0, ∞) → ℝ` and a bounded
`T ⊆ ℝⁿ`,
`E F(½ sup_{t ∈ T} |∑ ε_i φ_i(t_i)|) ≤ E F(|sup_{t ∈ T} ∑ ε_i t_i|)`.
The first (minor) question asks whether the assumption `φ_i(0) = 0` is necessary for general `F`.
A comment answers that it is, with `T = {0}` and constant `φ_i`.

Stated here: the inequality fails in general once `φ_i(0) = 0` is dropped. The expectation over
the signs is the average over `ε : Fin n → Bool`, the sign of `ε i` being `1` when `ε i` is true
and `-1` otherwise; `T` is a nonempty bounded set and the suprema are `⨆ t : T`. Each `φ i` is
`1`-Lipschitz, and `F` is nonnegative, monotone and convex on `[0, ∞)`.

Not stated here: the main question about multivariate extensions with `φ_i : ℝ^d → ℝ`.
-/

namespace OMA.S_mo_392342

/-- Without `φ_i(0) = 0` the Ledoux--Talagrand contraction inequality can fail. -/
theorem main :
    ¬ ∀ (n : ℕ) (T : Set (Fin n → ℝ)), Bornology.IsBounded T → T.Nonempty →
      ∀ φ : Fin n → ℝ → ℝ, (∀ i, LipschitzWith 1 (φ i)) →
      ∀ F : ℝ → ℝ, (∀ x, 0 ≤ x → 0 ≤ F x) → MonotoneOn F (Set.Ici 0) →
        ConvexOn ℝ (Set.Ici 0) F →
        (∑ ε : Fin n → Bool,
            F ((1 / 2) * ⨆ t : T, |∑ i, (if ε i then (1 : ℝ) else -1) * φ i ((t : Fin n → ℝ) i)|))
            / 2 ^ n ≤
          (∑ ε : Fin n → Bool,
            F |⨆ t : T, ∑ i, (if ε i then (1 : ℝ) else -1) * (t : Fin n → ℝ) i|) / 2 ^ n := by
  sorry

end OMA.S_mo_392342
