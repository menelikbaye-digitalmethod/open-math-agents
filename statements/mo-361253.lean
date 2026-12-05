import Mathlib

/-!
# Primes of multiplicative reduction for elliptic curves with rational ℓ-torsion

Source: https://mathoverflow.net/questions/361253
Asker: Jeff Yelton
Credit: @evnsnclr

The displayed assertion fixes ℓ equal to 5 or 7 and takes an elliptic curve E over ℚ
with a rational point of exact order ℓ. If p is a prime different from ℓ at which E
has multiplicative reduction and the reduced denominator of j(E) contains p to
an exponent not divisible by ℓ, then p is congruent to 1 or −1 modulo ℓ.

In the displayed sentence beginning with Fix ℓ, an elliptic curve over ℚ is represented
by a rational Weierstrass equation with the Mathlib ellipticity condition. A rational
ℓ-torsion generator is a point of exact additive order ℓ in the rational point group.
In the following sentence beginning with Then if, multiplicative reduction includes
both split and nonsplit reduction. It is tested on a minimal integral Weierstrass
model after extending scalars to ℚ_[p], with valuation ring ℤ_[p]. The denominator is
the positive denominator of the reduced rational j-invariant, and its prime exponent
is given by Nat.factorization. The two congruences are taken in ℤ to express the
negative residue directly.

For the numerical checks, I used integer parameters t from −6 through 6 in the
Tate equations y² + (1 − c)xy − by = x³ − bx², with (b,c) = (t,t) for ℓ = 5 and
(b,c) = (t³ − t²,t² − t) for ℓ = 7. Exact rational addition verified the order of
(0,0) on the 12 and 11 nonsingular equations, respectively. At primes dividing Δ
with c₄ a p-adic unit, I compared the exponent in the reduced denominator of c₄³/Δ with
the exponent in Δ. For each ℓ, the 10 curve-prime pairs that passed the p ≠ ℓ and
exponent filters gave both claimed residues. For example, with t = 2 the tested
prime is 19 for ℓ = 5 and 13 for ℓ = 7, both giving −1.

Not stated here: the numerator trend and the observation about Borel image are
exploratory remarks outside the displayed assertion and the final request for its proof.
-/

namespace OMA.S_mo_361253

/-- Multiplicative reduction at p, tested on a minimal model over the p-adic integers. -/
def HasMultiplicativeReductionAt (E : WeierstrassCurve ℚ) (p : ℕ) (hp : p.Prime) : Prop :=
  letI : Fact p.Prime := ⟨hp⟩
  let Eₚ := E.map (algebraMap ℚ ℚ_[p])
  (Eₚ.minimal ℤ_[p]).HasMultiplicativeReduction ℤ_[p]

theorem main :
    ∀ (ℓ : ℕ), (ℓ = 5 ∨ ℓ = 7) →
    ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
      (∃ P : WeierstrassCurve.Affine.Point E, addOrderOf P = ℓ) →
      ∀ (p : ℕ) (hp : p.Prime), p ≠ ℓ →
        HasMultiplicativeReductionAt E p hp →
        p ∣ E.j.den → ¬ ℓ ∣ E.j.den.factorization p →
        ((p : ℤ) ≡ 1 [ZMOD (ℓ : ℤ)] ∨ (p : ℤ) ≡ -1 [ZMOD (ℓ : ℤ)]) := by
  sorry

end OMA.S_mo_361253
