import Mathlib

/-!
# The group structure of y² = x³ - x over 𝔽_p when p = a² + 1

Source: https://mathoverflow.net/questions/275852

Credit: Sudharsan Rajendiran

Let `E : y² = x³ - x` and let `p ≡ 1 (mod 8)` be a prime with `p = a² + 1`. The asker proves
`#E(𝔽_p) = a²` and observes (in MAGMA, for all examples tried) that `E(𝔽_p) ≅ ℤ/a × ℤ/a` as an
abstract group, asking for a proof. We state this observation.

Formalization conventions.
* `E p` is the Weierstrass curve over `ZMod p` with `a₁ = a₂ = a₃ = a₆ = 0` and `a₄ = -1`;
  `E(𝔽_p)` is Mathlib's group `(E p).toAffine.Point` of nonsingular affine points together with
  the point at infinity (the curve is nonsingular for odd `p`).
* The isomorphism is an isomorphism of additive groups with `ZMod a × ZMod a`.
* Checked numerically for `p = 17, 257, 401, 577, 1297, 1601, 3137` (all cases with `a < 60`):
  there are `a²` points and each is killed by `a`.
-/

namespace OMA.S_mo_275852

/-- The curve `y² = x³ - x` over `ZMod p`. -/
def E (p : ℕ) : WeierstrassCurve (ZMod p) :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1, a₆ := 0 }

theorem main :
    ∀ (p a : ℕ) [Fact p.Prime], p % 8 = 1 → p = a ^ 2 + 1 →
      Nonempty ((E p).toAffine.Point ≃+ (ZMod a × ZMod a)) := by
  sorry

end OMA.S_mo_275852
