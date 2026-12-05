import Mathlib

/-!
# Failure of Stickelberger annihilation over number fields

Source: https://mathoverflow.net/questions/278866 (Cindy Tsang, 2017-08-16; CC BY-SA).
Credit: @Toolbloxindex

The source asks, “For a fixed $K\neq\mathbb{Q}$, is there always at least one prime $p$ such at Cl$(K(\zeta_p))$ is not annihilated by $J_p$?”
Here $p$ must satisfy the preceding hypothesis $[K(\zeta_p):K]=p-1$.

Conventions: A number field is a Mathlib `NumberField`, and $K\neq\mathbb Q$ means
$[K:\mathbb Q]>1$. The prime and degrees are natural numbers, with the full-degree condition
written as $[K(\zeta_p):K]+1=p$. Mathlib's `CyclotomicField` supplies $K(\zeta_p)$ and
`IsCyclotomicExtension.zeta` supplies a primitive root. In full degree the exponent
of the action on that root identifies the Galois group with $(\mathbb Z/p\mathbb Z)^\times$.
The coefficient of $\sigma_a^{-1}$ in the rational Stickelberger element is $a/p$, with
$1\le a\le p-1$. The Stickelberger ideal consists of the integral group-ring elements
that are integral group-ring multiples of this rational element. The class group is
Mathlib's `ClassGroup` of `RingOfIntegers`. Nonzero integral ideals represent its classes.
An automorphism acts by mapping the ideal, and an integral group-ring element acts by the
product of the resulting classes raised to its integer coefficients. The identity class
is written multiplicatively as $1$.

Not stated here: The introductory assertions about annihilation over $\mathbb Q$ and
failure over general base fields, the proposed sufficiency criterion involving a prime
divisor of a minus class group, and the connection to Galois module structure.
-/

namespace OMA.S_mo_278866

open NumberField
open scoped nonZeroDivisors

universe u

/-- The automorphism group of the cyclotomic field over its base number field. -/
abbrev CyclotomicAut (K : Type u) [Field K] (p : ℕ) :=
  CyclotomicField p K ≃ₐ[K] CyclotomicField p K

/-- The least-residue weight of an inverse basis element in the Stickelberger sum. -/
def stickelbergerWeight {p : ℕ} [NeZero p] (a : (ZMod p)ˣ) : ℚ :=
  (((a : ZMod p).val : ℚ) / (p : ℚ))

/-- The rational Stickelberger element, expressed in the basis of Galois automorphisms. -/
noncomputable def stickelbergerElement
    (K : Type u) [Field K] [NumberField K] (p : ℕ) [NeZero p] :
    MonoidAlgebra ℚ (CyclotomicAut K p) :=
  let exponent := IsPrimitiveRoot.autToPow K
    (IsCyclotomicExtension.zeta_spec p K (CyclotomicField p K))
  MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm
    (fun σ : CyclotomicAut K p => stickelbergerWeight (exponent σ⁻¹)))

/-- The Stickelberger ideal, as its subset of the integral group ring. -/
def stickelbergerIdeal (K : Type u) [Field K] [NumberField K] (p : ℕ) [NeZero p] :
    Set (MonoidAlgebra ℤ (CyclotomicAut K p)) :=
  let ι := MonoidAlgebra.mapRingHom (CyclotomicAut K p) (Int.castRingHom ℚ)
  {j | ∃ r : MonoidAlgebra ℤ (CyclotomicAut K p),
    ι j = ι r * stickelbergerElement K p}

/-- The class of the image of a nonzero integral ideal under a Galois automorphism. -/
noncomputable def conjugateIdealClass
    (K : Type u) [Field K] [NumberField K] (p : ℕ)
    (σ : CyclotomicAut K p) (I : (Ideal (RingOfIntegers (CyclotomicField p K)))⁰) :
    ClassGroup (RingOfIntegers (CyclotomicField p K)) :=
  let e := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  ClassGroup.mk0 ⟨Ideal.map e I.val, mem_nonZeroDivisors_iff_ne_zero.mpr
    (fun h => nonZeroDivisors.ne_zero I.property
      ((Ideal.map_eq_bot_iff_of_injective e.injective).mp h))⟩

/-- The group-ring action on the class represented by a nonzero integral ideal. -/
noncomputable def actOnIdealClass
    (K : Type u) [Field K] [NumberField K] (p : ℕ)
    (j : MonoidAlgebra ℤ (CyclotomicAut K p))
    (I : (Ideal (RingOfIntegers (CyclotomicField p K)))⁰) :
    ClassGroup (RingOfIntegers (CyclotomicField p K)) :=
  j.coeff.prod fun σ n => (conjugateIdealClass K p σ I) ^ n

theorem main :
    ∀ (K : Type u) [Field K] [NumberField K],
      (1 < Module.finrank ℚ K) →
        (∃ (p : ℕ) (hp : p.Prime),
          letI : NeZero p := ⟨hp.ne_zero⟩
          Module.finrank K (CyclotomicField p K) + 1 = p ∧
            ¬ (∀ j ∈ stickelbergerIdeal K p, ∀ I, actOnIdealClass K p j I = 1)) := by
  sorry

end OMA.S_mo_278866
