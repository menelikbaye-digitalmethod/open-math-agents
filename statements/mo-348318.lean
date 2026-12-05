import Mathlib

/-!
# Unboundedness of p-torsion in the specified cyclotomic extensions

Source: https://mathoverflow.net/questions/348318 (kdt, 2019-12-14; CC BY-SA).
Credit: @Toolbloxindex

For each fixed odd prime $p$, the question asks whether the size of the $p$-torsion
of the ideal class group of the specified degree $p$ extension $K$ is unbounded as
the prime $\ell \equiv 1 \pmod{p}$ varies. “Is it possible that the $p$-torsion of the class group of $K$ becomes arbitrarily large or is there an upper bound (depending on $\ell$ maybe)?”

Conventions: The primes and size thresholds are natural numbers, and congruence
is `Nat.ModEq`. The ambient compositum is Mathlib's `CyclotomicField (p * ℓ) ℚ`.
Adjoining the $\ell$th power of its chosen primitive $(p\ell)$th root of unity to
$\mathbb{Q}$ gives the copy of $\mathbb{Q}(\zeta_p)$ inside that compositum.
The unique field $K$ specified in the question is selected as an intermediate
field of relative degree $p$, measured by `Module.finrank`. The $p$-torsion is
the kernel of the $p$th power map on `ClassGroup (𝓞 K)`. Its size is the
natural cardinality of this finite subgroup. Unboundedness requires a size
strictly above every natural threshold for the fixed $p$.

Not stated here: The background assertions on splitting of $\ell$, uniqueness
of the degree $p$ extension and nontriviality of its $p$-torsion. The broader
dependence on $\ell$, possible $\ell$-dependent estimates and the numerical
observations and conditional bound in the answer are outside the unboundedness
assertion.
-/

namespace OMA.S_mo_348318

open scoped NumberField

/-- The subfield generated over the rationals by the primitive pth root obtained
from the chosen primitive root of order p times ℓ. -/
noncomputable def baseField (p ℓ : ℕ) [NeZero (p * ℓ)] :
    IntermediateField ℚ (CyclotomicField (p * ℓ) ℚ) :=
  let ζ := @IsCyclotomicExtension.zeta (p * ℓ) _ ℚ (CyclotomicField (p * ℓ) ℚ) _ _ _
    (CyclotomicField.isCyclotomicExtension (p * ℓ) ℚ)
  IntermediateField.adjoin ℚ {ζ ^ ℓ}

/-- The order of the subgroup of the ideal class group killed by p. -/
noncomputable def torsionCard (p : ℕ) (K : Type*) [Field K] [NumberField K] : ℕ :=
  Nat.card (powMonoidHom (α := ClassGroup (𝓞 K)) p).ker

theorem main :
    ∀ (p : ℕ) (hp : p.Prime), (Odd p →
      ∀ B : ℕ, ∃ (ℓ : ℕ) (hℓ : ℓ.Prime),
        ℓ ≠ p ∧ Nat.ModEq p ℓ 1 ∧
          (letI : NeZero (p * ℓ) := ⟨Nat.mul_ne_zero hp.ne_zero hℓ.ne_zero⟩
           ∃ K : IntermediateField (baseField p ℓ) (CyclotomicField (p * ℓ) ℚ),
             Module.finrank (baseField p ℓ) K = p ∧ B < torsionCard p K)) := by
  sorry

end OMA.S_mo_348318
