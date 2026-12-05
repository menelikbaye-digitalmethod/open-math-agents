import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.SInteger

namespace OMA.S_arxiv_2609_16392

open IsDedekindDomain
open scoped BigOperators

universe u

/-- Integer powers are taken in the units so that negative indices remain
in the same ring of S-integers. -/
def recurrence {R : Type u} [CommRing R] {d : ℕ}
    (coeff : Fin d → R) (base : Fin d → Rˣ) (n : ℤ) : R :=
  ∑ i, coeff i * ((base i ^ n : Rˣ) : R)

def HasTwistedRationalZero {K : Type u} [Field K] {d : ℕ}
    (coeff base : Fin d → K) : Prop :=
  ∃ (a : ℤ) (b : ℕ), 0 < b ∧
    ∃ root twist : Fin d → AlgebraicClosure K,
      (∀ i, root i ^ b = algebraMap K (AlgebraicClosure K) (base i ^ a)) ∧
      (∀ i, ∃ m : ℕ, 0 < m ∧ twist i ^ m = 1) ∧
      (∑ i, twist i * algebraMap K (AlgebraicClosure K) (coeff i) * root i) = 0

def HasZeroAtEveryPrime {R : Type u} [CommRing R] (seq : ℤ → R) : Prop :=
  ∀ p : Ideal R, p.IsPrime → p ≠ ⊥ → ∃ n : ℤ, seq n ∈ p

def HasZeroAtEveryPrimePower {R : Type u} [CommRing R] (seq : ℤ → R) : Prop :=
  ∀ p : Ideal R, p.IsPrime → p ≠ ⊥ → ∀ k : ℕ, 0 < k → ∃ n : ℤ, seq n ∈ p ^ k

/-- Bacik's Conjectures 29 and 30 for simple recurrences over number fields. -/
theorem main :
    ∀ (K : Type u) [Field K] [NumberField K]
      (S : Set (HeightOneSpectrum (NumberField.RingOfIntegers K))), S.Finite →
      ∀ d : ℕ, 0 < d →
      ∀ (coeff : Fin d → S.integer K) (base : Fin d → (S.integer K)ˣ),
        (∀ i, coeff i ≠ 0) → Function.Injective base →
        let seq := recurrence coeff base
        let hasTRZ := HasTwistedRationalZero (fun i => (coeff i : K))
          (fun i => ((base i).val : K))
        (HasZeroAtEveryPrime seq → hasTRZ) ∧ (HasZeroAtEveryPrimePower seq → hasTRZ) := by
  sorry

end OMA.S_arxiv_2609_16392
