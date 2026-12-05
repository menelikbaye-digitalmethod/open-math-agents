import Mathlib

/-!
# Maximal entropy from pairwise marginals on three binary variables

Source: https://mathoverflow.net/questions/453801
Credit: @harryxo

Given three pairwise probability distributions, the question asks how to decide whether
they are the marginals of a joint distribution and how to compute the maximum-entropy
joint distribution when one exists. The question explicitly allows all three sets to have
size two. The answer describes a parity perturbation and an equation for its parameter.

Formalization notes:
* Each variable has values `false` and `true`. A law is a nonnegative real array of total
  mass one. Pairwise marginalization sums over the two values of the missing variable.
* The signed table fixes its all-false entry to zero and solves seven of the marginal
  equations. It need not be nonnegative. Testing its remaining marginal equations and
  the parity shift interval decides feasibility.
* A parity shift adds the parameter on triples with an even number of true values and
  subtracts it on the other triples. Nonnegativity bounds the parameter in a closed
  interval. The balance equation equates the products of the even and odd entries.
* Entropy uses natural logarithms and takes the zero-entry contribution to be zero.
  Changing to another logarithm base greater than one preserves the maximizer.
-/

namespace OMA.S_mo_453801

abbrev PairTable := Bool → Bool → ℝ
abbrev Table := Bool → Bool → Bool → ℝ

def IsPairLaw (p : PairTable) : Prop :=
  (∀ x y, 0 ≤ p x y) ∧ p false false + p false true + p true false + p true true = 1

def HasMarginals (f : Table) (p q r : PairTable) : Prop :=
  (∀ x y, f x y false + f x y true = p x y) ∧
  (∀ x z, f x false z + f x true z = q x z) ∧
  (∀ y z, f false y z + f true y z = r y z)

def IsJointLaw (f : Table) : Prop :=
  (∀ x y z, 0 ≤ f x y z) ∧
  ((f false false false + f false false true) + (f false true false + f false true true) +
    (f true false false + f true false true) + (f true true false + f true true true)) = 1

def signed (p q r : PairTable) : Table
  | false, false, false => 0
  | false, false, true => p false false
  | false, true, false => q false false
  | false, true, true => p false true - q false false
  | true, false, false => r false false
  | true, false, true => p true false - r false false
  | true, true, false => q true false - r false false
  | true, true, true => p true true - q true false + r false false

noncomputable def shift (f : Table) (t : ℝ) : Table := fun x y z =>
  f x y z + if xor (xor x y) z then -t else t

def lower (f : Table) : ℝ :=
  max (max (-f false false false) (-f false true true))
    (max (-f true false true) (-f true true false))

def upper (f : Table) : ℝ :=
  min (min (f false false true) (f false true false))
    (min (f true false false) (f true true true))

def evenProduct (f : Table) : ℝ :=
  f false false false * f false true true * f true false true * f true true false

def oddProduct (f : Table) : ℝ :=
  f false false true * f false true false * f true false false * f true true true

noncomputable def entropy (f : Table) : ℝ :=
  Real.negMulLog (f false false false) + Real.negMulLog (f false true true) +
    Real.negMulLog (f true false true) + Real.negMulLog (f true true false) +
    Real.negMulLog (f false false true) + Real.negMulLog (f false true false) +
    Real.negMulLog (f true false false) + Real.negMulLog (f true true true)

theorem main : ∀ p q r : PairTable, IsPairLaw p → IsPairLaw q → IsPairLaw r →
    let f := signed p q r
    ((∃ g : Table, IsJointLaw g ∧ HasMarginals g p q r) ↔
      HasMarginals f p q r ∧ lower f ≤ upper f) ∧
    (HasMarginals f p q r → lower f ≤ upper f →
      ∃ t : ℝ, t ∈ Set.Icc (lower f) (upper f) ∧
        evenProduct (shift f t) = oddProduct (shift f t) ∧
        (∀ s ∈ Set.Icc (lower f) (upper f),
          evenProduct (shift f s) = oddProduct (shift f s) → s = t) ∧
        IsJointLaw (shift f t) ∧ HasMarginals (shift f t) p q r ∧
        ∀ g : Table, IsJointLaw g → HasMarginals g p q r →
          g ≠ shift f t → entropy g < entropy (shift f t)) := by
  sorry

end OMA.S_mo_453801
