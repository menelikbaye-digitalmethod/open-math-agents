import Mathlib

/-!
# A conjectural classification of fields by divisibility modulo torsion

Source: https://mathoverflow.net/questions/511709
Crosspost: https://math.stackexchange.com/questions/5137664
Credit: @matteson

We state the author's complete explicit conjecture: conditions 1 and 2 agree, and
precisely the algebraically closed fields, real closed fields, and algebraic extensions
of finite fields satisfy them. Only finite extensions need be quantified, as in the source.
The largest divisible subgroup is the supremum of all divisible subgroups. Divisibility
of a multiplicative group is expressed using Mathlib RootableBy by positive natural powers.
Being algebraic over a finite field is equivalent to being a subfield of its algebraic closure.
The crosspost proves only the direction 2 implies 1 and partial structural results.
-/

universe u

namespace OMA.S_mo_511709

/-- The maximal divisible subgroup of a commutative group. -/
noncomputable def divisiblePart (G : Type u) [CommGroup G] : Subgroup G :=
  sSup {D : Subgroup G | Nonempty (RootableBy D ℕ)}

/-- Condition 1: every finite extension has divisible multiplicative group modulo torsion. -/
def DivisibleModuloTorsion (K : Type u) [Field K] : Prop :=
  ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L],
    Nonempty (RootableBy (Lˣ ⧸ CommGroup.torsion Lˣ) ℕ)

/-- Condition 2: quotienting each finite extension's units by its maximal divisible
subgroup leaves a torsion group. -/
def TorsionModuloDivisible (K : Type u) [Field K] : Prop :=
  ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L],
    IsMulTorsion (Lˣ ⧸ divisiblePart Lˣ)

/-- Algebraic extensions of arbitrary finite fields, with no finiteness assumption
on the extension. The finite base field can always be replaced by its prime subfield. -/
def AlgebraicOverFiniteField (K : Type u) [Field K] : Prop :=
  ∃ (F : Type u) (hF : Field F), letI := hF;
    ∃ (_ : Finite F) (hAlg : Algebra F K), letI := hAlg;
      Algebra.IsAlgebraic F K

def ListedClass (K : Type u) [Field K] : Prop :=
  IsAlgClosed K ∨ IsRealClosed K ∨ AlgebraicOverFiniteField K

theorem main : ∀ (K : Type u) [Field K],
    (DivisibleModuloTorsion K ↔ TorsionModuloDivisible K) ∧
      (DivisibleModuloTorsion K ↔ ListedClass K) := by
  sorry

end OMA.S_mo_511709
