import Mathlib

/-!
# A165242: The larger member of the n-th twin prime pair, modulo 8.

Source: https://oeis.org/A165242
Credit: @givanse

The OEIS entry relates this sequence to the rank of some elliptic curves by the conjecture on
page 2 of [Hatley] (a conjecture of Jason Beers):

> Let `E_p` be the elliptic curve defined by `y^2 = x(x-p)(x-2)` where `p` and `p-2` are twin
> primes. Then `Rank(E_p) = 0` if `p ≡ 7 (mod 8)`, `1` if `p ≡ 3,5 (mod 8)`, `2` if `p ≡ 1 (mod 8)`.

[Hatley] J. Hatley, *On the Rank of the Elliptic Curve y^2=x(x-p)(x-2)*, arXiv:0909.1614 (2009).

## Translation choices

* The quantifier is over every natural number `p` with `p` and `p - 2` prime, exactly as the source
  says. Nothing is excluded: `p = 5` (the twin pair `(3, 5)`) is included, since neither OEIS nor the
  statement of the conjecture in [Hatley] excludes it (Hatley's *proofs* of the cases he settles
  assume `p ≥ 7`). Natural subtraction is harmless here: `p - 2` prime forces `p ≥ 4`, so `p ≥ 5`.
* `E_p` is the Weierstrass curve over `ℚ` obtained by expanding
  `x(x-p)(x-2) = x^3 - (p+2) x^2 + 2p x`, i.e. `a₁ = a₃ = a₆ = 0`, `a₂ = -(p+2)`, `a₄ = 2p`.
  Its roots `0, 2, p` are distinct for `p ≥ 5`, so it is an elliptic curve; the statement does not
  need an `IsElliptic` instance because Mathlib's group law on `W.toAffine.Point` is defined for
  every Weierstrass curve over a field.
* `rank E_p(ℚ)` is `Module.rank ℤ E_p(ℚ)`, a cardinal: the maximal size of a `ℤ`-linearly
  independent family of rational points, i.e. the rank of the abelian group `E_p(ℚ)` in the usual
  sense. Mordell–Weil (not in Mathlib) says `E_p(ℚ) ≅ ℤ^r ⊕ torsion`, and then this cardinal is
  `r`; it also equals `Module.finrank ℚ (ℚ ⊗[ℤ] E_p(ℚ))`, and `Module.finrank ℤ E_p(ℚ)` (the
  convention of formal-conjectures' `EllipticCurveRank`/`BSD` files). We use the cardinal rank
  rather than `finrank` so that the statement does not silently rely on Mordell–Weil: `finrank`
  is `0` for a module of infinite rank, which would make the `p ≡ 7 (mod 8)` case weaker in Lean
  than in the source.

## Status: expected to be FALSE

This file states the conjecture faithfully, as the source does. It is known to be false in the case
`p ≡ 1 (mod 8)`: K. Joshi, *On the analytic rank of the twin prime elliptic curve
y^2=x(x-2)(x-p)*, arXiv:2508.12340 (2025), Proposition 5.2.1(1): for `p = 73` (`71` prime,
`73 ≡ 1 (mod 8)`) the curve `E_73` (Cremona 165856c1) has rank `0`, not `2`. (PARI/GP `ellrank`
gives the unconditional bounds `0 ≤ rank ≤ 0`, and `L(E_73, 1) ≈ 1.481 ≠ 0`.) Joshi's corrected
Conjecture 5.3.1 says "zero or two" in that case. The case `p ≡ 7 (mod 8)` is Theorem 1(a) of
[Hatley].
-/

namespace OMA.S_oeis_a165242

/-- The Weierstrass curve `E_p : y^2 = x(x-p)(x-2) = x^3 - (p+2) x^2 + 2p x` over `ℚ`. -/
def E (p : ℕ) : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := -((p : ℚ) + 2)
  a₃ := 0
  a₄ := 2 * (p : ℚ)
  a₆ := 0

/-- The rank of `E_p(ℚ)`: the rank (as a cardinal) of the abelian group of rational points,
i.e. of the `ℤ`-module `(E p).toAffine.Point`. See the module docstring for why this is the
faithful notion. -/
noncomputable def rank (p : ℕ) : Cardinal := Module.rank ℤ (E p).toAffine.Point

/-- Beers' conjecture as stated on page 2 of [Hatley] and in OEIS A165242: for twin primes
`p - 2`, `p`, the rank of `E_p(ℚ)` is `0` if `p ≡ 7 (mod 8)`, `1` if `p ≡ 3, 5 (mod 8)` and `2` if
`p ≡ 1 (mod 8)`. Known to be false (`p = 73`, see the module docstring). -/
theorem main : ∀ p : ℕ, p.Prime → (p - 2).Prime →
    (p % 8 = 7 → rank p = 0) ∧
    (p % 8 = 3 ∨ p % 8 = 5 → rank p = 1) ∧
    (p % 8 = 1 → rank p = 2) := by
  sorry

end OMA.S_oeis_a165242
