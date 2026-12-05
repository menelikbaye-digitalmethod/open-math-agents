import Mathlib

/-!
# Local units in a family of $S_4$-extensions

Source: https://mathoverflow.net/questions/469657 (Pol van Hoften, 2024-04-21; CC BY-SA).
Credit: @Toolbloxindex

For an integer $a$ with $X^4+aX+1$ irreducible and discriminant $4^4-27a^4=-p$ for a prime $p$, let $L$ be the splitting field. The question “Is this map injective?” refers to the map from the global units modulo their $p$th powers to the product of the local units modulo their $p$th powers at the primes of $L$ above $p$.

Conventions: The polynomial and its splitting field are over $\mathbb Q$. The prime $p$ is a natural number and the discriminant equality is in $\mathbb Z$. The global integers are Mathlib's number field ring of integers. The product is indexed by the height-one prime ideals of that ring containing $p$. Each local ring is Mathlib's valuation subring of the completion of $L$ at the corresponding prime, as in the local-unit setting for Mazur's neatness condition. The quotients are multiplicative quotient groups by the ranges of the $p$th-power homomorphisms on the respective unit groups. The map uses the canonical algebra maps on integers and evaluates the induced map on a quotient class using a representative.

Not stated here: the reported injectivity computations for $a=5,21,25$, the reduction to a quartic root field, the claims about the Galois group and ramification, the associated representation and its neatness motivation, and the class group computation mentioned in a comment.
-/

namespace OMA.S_mo_469657

open scoped NumberField

/-- The quartic with coefficient $a$ on the linear term, viewed over $\mathbb Q$. -/
noncomputable def quartic (a : ℤ) : Polynomial ℚ :=
  Polynomial.X ^ 4 + Polynomial.C (a : ℚ) * Polynomial.X + 1

/-- The signed integer discriminant of the quartic, in the form given in the question. -/
def discriminant (a : ℤ) : ℤ :=
  4 ^ 4 - 27 * a ^ 4

/-- The nonzero prime ideals of the ring of integers of $L$ containing $p$. -/
def primesOver (L : Type*) [Field L] [NumberField L] (p : ℕ) :=
  {v : IsDedekindDomain.HeightOneSpectrum (𝓞 L) // (p : 𝓞 L) ∈ v.asIdeal}

/-- The subgroup of $p$th powers in a commutative group. -/
def powerSubgroup (G : Type*) [CommGroup G] (p : ℕ) : Subgroup G :=
  (powMonoidHom p : G →* G).range

/-- The product of the local unit classes induced by a global unit class. The unit maps
preserve $p$th powers, so the resulting local classes are independent of the representative. -/
noncomputable def localUnitMap (L : Type*) [Field L] [NumberField L] (p : ℕ)
    (u : (𝓞 L)ˣ ⧸ powerSubgroup _ p) (v : primesOver L p) :
    (v.val.adicCompletionIntegers L)ˣ ⧸ powerSubgroup _ p :=
  QuotientGroup.mk
    (Units.map (algebraMap (𝓞 L) (v.val.adicCompletionIntegers L)) (Quotient.out u))

theorem main : ∀ a : ℤ,
    (Irreducible (quartic a) →
      ∀ p : ℕ, (p.Prime → (discriminant a = -(p : ℤ) →
        let L := (quartic a).SplittingField
        letI : NumberField L := NumberField.mk
        Function.Injective (localUnitMap L p)))) := by
  sorry

end OMA.S_mo_469657
