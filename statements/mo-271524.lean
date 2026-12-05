import Mathlib

/-!
# Correspondence between finite abelian extensions and congruence subgroups

Source https://mathoverflow.net/questions/271524, asked by user110832.
Credit @evnsnclr

For a fixed modulus of a number field, if two finite abelian extensions admit that modulus
and the first is contained in the second, the second Artin kernel is contained in the first.

The sentence about an inclusion-reversing bijection uses the usual modulus with a finite
part given by prime exponents and an infinite part given by a set of real places. We model
inclusion by an intermediate field of the larger extension. The Artin homomorphisms have
the same domain, the group of nonzero fractional ideals prime to the finite part, written
as formal integer exponents on the primes outside it. They send each prime generator to
its arithmetic Frobenius.

The sentence defining admission requires every ramified finite or infinite prime to divide
the modulus. A congruence subgroup contains the principal ray subgroup, consisting of
ideals of nonzero elements congruent to one at each prime power in the finite part and
positive at each real place in the infinite part.

Not stated here: Surjectivity is granted by Takagi existence in the question. Injectivity
is the other part of the question. This statement concerns the forward inclusion reversal
proved in the first argument of the answer at https://mathoverflow.net/a/272788.

Control: For the modulus with finite part 8 and the real place of ℚ, checked the odd
residue classes modulo 8 for ℚ ⊆ ℚ(i) ⊆ ℚ(ζ₈). Compared the Frobenius exponents on
ζ₈ and on i = ζ₈². The identity classes were respectively all four classes, 1 and 5,
and 1, giving the required reverse inclusions.
-/

namespace OMA.S_mo_271524

open NumberField IsDedekindDomain
open scoped NumberField nonZeroDivisors IsMulCommutative

abbrev FinitePrime (K : Type*) [Field K] [NumberField K] :=
  HeightOneSpectrum (𝓞 K)

structure Modulus (K : Type*) [Field K] [NumberField K] where
  finite : FinitePrime K →₀ ℕ
  real : Finset {w : InfinitePlace K // w.IsReal}

variable {K : Type*} [Field K] [NumberField K]

abbrev PrimeTo (m : Modulus K) := {p : FinitePrime K // m.finite p = 0}

abbrev IdealGroup (m : Modulus K) := Multiplicative (PrimeTo m →₀ ℤ)

noncomputable def principalExponent (p : FinitePrime K) (x : K) : ℤ :=
  FractionalIdeal.count K p (FractionalIdeal.spanSingleton (𝓞 K)⁰ x)

def rayPrincipal (m : Modulus K) : Set (IdealGroup m) :=
  {a | ∃ x : K, x ≠ 0 ∧
    (∀ p, m.finite p ≠ 0 → x = 1 ∨ (m.finite p : ℤ) ≤ principalExponent p (x - 1)) ∧
    (∀ w ∈ m.real, 0 < InfinitePlace.embedding_of_isReal w.property x) ∧
    (∀ p : PrimeTo m, (Multiplicative.toAdd a) p = principalExponent p.val x)}

def IsCongruence (m : Modulus K) (H : Subgroup (IdealGroup m)) : Prop :=
  rayPrincipal m ⊆ (H : Set (IdealGroup m))

variable (L : Type*) [Field L] [NumberField L] [Algebra K L] [IsAbelianGalois K L]

noncomputable def frobenius (p : FinitePrime K) : Gal(L/K) := by
  let Q : Ideal.primesOver p.asIdeal (𝓞 L) := Classical.choice inferInstance
  letI : Q.val.IsPrime := Q.property.1
  letI : Q.val.LiesOver p.asIdeal := Q.property.2
  letI : Finite ((𝓞 L) ⧸ Q.val) :=
    (Ideal.absNorm_ne_zero_iff Q.val).mp
      (fun h => Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot Q.val
        (Ideal.absNorm_eq_zero_iff.mp h))
  let e := galRestrict (𝓞 K) K L (𝓞 L)
  letI : Finite ((𝓞 L) ≃ₐ[𝓞 K] (𝓞 L)) := Finite.of_equiv _ e.toEquiv
  letI := Algebra.isInvariant_of_isGalois' (𝓞 K) K L (𝓞 L)
  exact e.symm (arithFrobAt (𝓞 K) ((𝓞 L) ≃ₐ[𝓞 K] (𝓞 L)) Q.val)

noncomputable def artinMap (m : Modulus K) : IdealGroup m →* Gal(L/K) :=
  AddMonoidHom.toMultiplicativeLeft (Finsupp.liftAddHom (fun p : PrimeTo m =>
    MonoidHom.toAdditiveRight (zpowersHom Gal(L/K) (frobenius L p.val))))

def Admits (m : Modulus K) : Prop :=
  (∀ p : FinitePrime K, m.finite p = 0 → Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal) ∧
  (∀ w : InfinitePlace K, (∀ v ∈ m.real, v.val ≠ w) → w.IsUnramifiedIn L) ∧
  IsCongruence m (artinMap L m).ker

theorem main :
    ∀ (m : Modulus K) (E : Type*) [Field E] [NumberField E] [Algebra K E]
      [IsAbelianGalois K E] (L : IntermediateField K E),
      Admits E m → Admits L m → (artinMap E m).ker ≤ (artinMap L m).ker := by
  sorry

end OMA.S_mo_271524

