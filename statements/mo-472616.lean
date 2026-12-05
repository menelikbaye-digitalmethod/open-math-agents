import Mathlib

/-!
# Gamma-weighted integral of the confluent hypergeometric function

Source: https://mathoverflow.net/questions/472616
Credit: Sudharsan Rajendiran

The asker wants to prove that for `a, b, c > 0`, `0 < x < 1` and `y > 0`,
`(1 / Γ(b)) ∫₀^∞ s^(b-1) e^(-s) ₁F₁(a; c; x s + y) ds = Φ₁(a, b, c, x, y)`,
where `Φ₁` is the first Humbert (confluent Appell) series, and is particularly interested in the
case `c < a`, where the usual Euler integral representation of `₁F₁` is not available. We state
the identity for all such parameters.

Formalization conventions:
* `(q)_n` is the rising factorial `(ascPochhammer ℝ n).eval q`.
* `₁F₁(a; c; z) = ∑_n (a)_n / (c)_n · z^n / n!` and
  `Φ₁(a, b, c, x, y) = ∑_{m,n} (a)_{m+n} (b)_m / ((c)_{m+n} m! n!) · x^m y^n`, both as `tsum`s
  (the series converge absolutely for the parameters considered; all terms are positive).
* The integral is the Lebesgue integral over `(0, ∞)`, and `Γ` is `Real.Gamma`.
-/

namespace OMA.S_mo_472616

/-- The rising factorial `(q)_n`. -/
noncomputable def poch (q : ℝ) (n : ℕ) : ℝ := (ascPochhammer ℝ n).eval q

/-- Kummer's confluent hypergeometric function `₁F₁(a; c; z)`. -/
noncomputable def hyp1F1 (a c z : ℝ) : ℝ :=
  ∑' n : ℕ, poch a n / poch c n * z ^ n / (Nat.factorial n : ℝ)

/-- The first Humbert series `Φ₁(a, b, c, x, y)`. -/
noncomputable def humbertPhi1 (a b c x y : ℝ) : ℝ :=
  ∑' p : ℕ × ℕ, poch a (p.1 + p.2) * poch b p.1 /
      (poch c (p.1 + p.2) * (Nat.factorial p.1 : ℝ) * (Nat.factorial p.2 : ℝ)) *
    x ^ p.1 * y ^ p.2

theorem main :
    ∀ a b c x y : ℝ, 0 < a → 0 < b → 0 < c → 0 < x → x < 1 → 0 < y →
      (1 / Real.Gamma b) *
          ∫ s in Set.Ioi (0 : ℝ), s ^ (b - 1) * Real.exp (-s) * hyp1F1 a c (x * s + y) =
        humbertPhi1 a b c x y := by
  sorry

end OMA.S_mo_472616
