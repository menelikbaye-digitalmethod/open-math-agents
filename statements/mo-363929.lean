import Mathlib

/-!
# Integral points on elliptic curve and the Lee norm

Source: https://mathoverflow.net/questions/363929
Credit: @xor2k

The question defines, for an elliptic curve `E` with coefficients in `ℤ` and a prime `p`, the
Lee norm `|x|_p = min(x mod (p), p - x mod (p))` and the set
  S_p := {(|x|_p, |y|_p) | (x,y) ∈ E(F_p)}.
In its edit it states:
  If we have two primes p_1<p_2 such that:
    S_{p_1} ∩ S_{p_2} = ∅
  then each potential integral point must satisfy:
    2|x| > p_1

What is stated: exactly this claim, for every curve `y^2 = x^3 + a x + b` with `a b : ℤ` and
nonzero discriminant `4 a^3 + 27 b^2`, and every pair of primes `p₁ < p₂`.

Reading choices.
* The curve is taken in short Weierstrass form; this is a special case of an elliptic curve
  with integer coefficients, so a counterexample here is a counterexample to the general claim.
* The edit does not ask for good or large primes; the hypotheses `5 ≤ p₁` and that neither
  prime divides `4 a^3 + 27 b^2` (good reduction) are added anyway. They only weaken `main`.
* `E(F_p)` is read as the set of affine solutions in `ZMod p` (the point at infinity has no
  coordinates); the Lee norm of `r : ZMod p` is `min r.val (p - r.val)`, where `r.val` is the
  representative of `r` in `[0, p)`.
* An integral point is a pair of integers `(x, y)` with `y^2 = x^3 + a x + b`.
The rest of the post (the heuristic for consecutive large primes and the request for a
practical criterion) is not a precise claim and is not stated.
-/

namespace OMA.S_mo_363929

/-- The Lee norm of a residue modulo `p`: `min (r mod p) (p - r mod p)`. -/
def leeNorm {p : ℕ} (r : ZMod p) : ℕ :=
  min r.val (p - r.val)

/-- `S_p`: the Lee norms of the coordinates of the affine points of `y^2 = x^3 + a x + b`
over `ZMod p`. -/
def S (a b : ℤ) (p : ℕ) : Set (ℕ × ℕ) :=
  {v | ∃ x y : ZMod p, y ^ 2 = x ^ 3 + (a : ZMod p) * x + (b : ZMod p) ∧
    v = (leeNorm x, leeNorm y)}

/-- If `S_{p₁}` and `S_{p₂}` are disjoint for primes `p₁ < p₂` (of good reduction), then every
integral point `(x, y)` satisfies `2 |x| > p₁`. -/
theorem main :
    ∀ a b : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      ∀ p₁ p₂ : ℕ, p₁.Prime → p₂.Prime → 5 ≤ p₁ → p₁ < p₂ →
        ¬ ((p₁ : ℤ) ∣ 4 * a ^ 3 + 27 * b ^ 2) → ¬ ((p₂ : ℤ) ∣ 4 * a ^ 3 + 27 * b ^ 2) →
        Disjoint (S a b p₁) (S a b p₂) →
        ∀ x y : ℤ, y ^ 2 = x ^ 3 + a * x + b → (p₁ : ℤ) < 2 * |x| := by
  sorry

end OMA.S_mo_363929
