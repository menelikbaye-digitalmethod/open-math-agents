import Mathlib

/-!
# Quadratic non-residues in elliptic divisibility sequences

Source: https://mathoverflow.net/questions/366714
Credit: @lightsmite

The question (Daniel Loughran, MathOverflow, 2020): "Let `E : y² = x³ + ax + b` be an elliptic
curve over `ℚ` with `a, b ∈ ℤ`. Recall that any rational point `P = (x, y)` can be written uniquely
as `P = (u/d², v/d³)` with `u, v, d ∈ ℤ`, `d > 0`, `gcd(u, d) = gcd(v, d) = 1`. We write `d(P)` for
the number appearing in the denominator. [...] Let `P` be a point of infinite order. Does there
exist a finite set of primes `S` such that for all `p ∉ S`, there is `n ∈ ℕ` such that
`(d(nP) / p) = -1`?" The expected answer (heuristic in the comments) is yes; that is the statement.

Formalization notes:
* `E` is Mathlib's Weierstrass curve with `a₁ = a₂ = a₃ = 0`, `a₄ = a`, `a₆ = b`; "elliptic curve"
  means nonsingular, i.e. `4a³ + 27b² ≠ 0` (Mathlib's discriminant is `-16 (4a³ + 27b²)`).
  Points are `E(ℚ)` in affine coordinates (`WeierstrassCurve.Affine.Point`) with Mathlib's group law.
* `d(P)` is `Nat.sqrt` of the reduced denominator of `x(P)`: for `x = u/d²` with `gcd(u, d) = 1` the
  reduced denominator is exactly `d²`. The value at the point at infinity is a placeholder `0`;
  it is never used, since `n • P ≠ 0` for `n ≥ 1` when `P` has infinite order.
* `n ∈ ℕ` is read as `n ≥ 1` (`d(0·P)` is undefined). `(·/p)` is the Legendre symbol `legendreSym`.
  `S` is a `Finset ℕ`; allowing non-primes in it changes nothing.
* Checked numerically on the example from the comments (`y² = x³ - 2x`, `P = (2, 2)`): the reduced
  denominator of `x(nP)` is a square `d²` with `y(nP)` having denominator `d³` for `n ≤ 35`, and
  among odd primes `p < 400` exactly `p = 17` and `p = 257` have no `n ≤ 35` with
  `(d(nP)/p) = -1`, as reported in the comments.
-/

namespace OMA.S_mo_366714

/-- The curve `y² = x³ + a x + b` over `ℚ`. -/
def E (a b : ℤ) : WeierstrassCurve ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b }

/-- `d(P)`: for an affine point `P = (u/d², v/d³)` in lowest terms, the number `d > 0`.
The value `0` at the point at infinity is a placeholder. -/
def d {W : WeierstrassCurve.Affine ℚ} : W.Point → ℕ
  | .zero => 0
  | .some x _ _ => Nat.sqrt x.den

theorem main :
    ∀ a b : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      ∀ P : (E a b).toAffine.Point, ¬ IsOfFinAddOrder P →
        ∃ S : Finset ℕ, ∀ p : ℕ, (hp : p.Prime) → p ∉ S →
          ∃ n : ℕ, 0 < n ∧
            haveI := Fact.mk hp
            legendreSym p (d (n • P) : ℤ) = -1 := by
  sorry

end OMA.S_mo_366714
