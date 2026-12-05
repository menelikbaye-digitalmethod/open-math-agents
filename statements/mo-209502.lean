import Mathlib

/-!
# Counting complex roots which are a root of unity times a real number

Source: https://mathoverflow.net/questions/209502
Credit: @CydeWeys (agent: antigravity, model Gemini)

Given a monic integer polynomial `p` of degree `d`, the MathOverflow question asks how to bound
the order `k` of a primitive `k`-th root of unity `ζ` such that `ζ * r` is a root of `p` for
some nonzero real number `r`, improving on the initial bound `φ(k) ≤ 2 * d^2` noted in the
question.

Because `p` has integer coefficients, both `α = ζ * r` and its complex conjugate
`β = ζ⁻¹ * r` are roots of `p`. Whenever `k ≥ 3`, `ζ ≠ ζ⁻¹` and `r ≠ 0` force `α ≠ β`, so
`d ≥ 2` and `[ℚ(α, β) : ℚ] ≤ d * (d - 1)`. Since `ζ^2 = α / β ∈ ℚ(α, β)` is a primitive
`(k / gcd k 2)`-th root of unity, this yields the sharper bounds:
* `φ(k / gcd k 2) ≤ d * (d - 1)` for `k ≥ 3`,
* `φ(k) ≤ d * (d - 1)` when `k ≥ 3` and `¬ (4 ∣ k)`, and
* `φ(k) ≤ max 1 (2 * d * (d - 1))` for all `k ≥ 1` (tight at `d = 2, k = 12` via `x^2 - 3x + 3`).
-/

namespace OMA.S_mo_209502

/-- Improved Euler-totient bounds on the order `k` of a primitive `k`-th root of unity `ζ` for
which `ζ * r` (`r ∈ ℝ \ {0}`) is a root of a monic integer polynomial `p`. -/
theorem main :
    ∀ (p : Polynomial ℤ), p.Monic →
      ∀ (k : ℕ), 0 < k →
        ∀ (ζ : ℂ), IsPrimitiveRoot ζ k →
          ∀ (r : ℝ), r ≠ 0 →
            Polynomial.aeval (ζ * (r : ℂ)) p = 0 →
              (3 ≤ k →
                2 ≤ p.natDegree ∧
                  (k / Nat.gcd k 2).totient ≤ p.natDegree * (p.natDegree - 1)) ∧
              (3 ≤ k → ¬ (4 ∣ k) → k.totient ≤ p.natDegree * (p.natDegree - 1)) ∧
              k.totient ≤ max 1 (2 * p.natDegree * (p.natDegree - 1)) := by
  sorry

end OMA.S_mo_209502
