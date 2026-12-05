import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic

/-!
# Can we express the degree 10 and degree 15 Galois resolvents of sextic binary forms in terms of its basic invariants?

Source: https://mathoverflow.net/questions/238683

A binary sextic is given by its seven complex coefficients in the basis
`x^i y^(6-i)`. A root presentation lists the six roots of its dehomogenization
with multiplicity when the coefficient of `x^6` is nonzero. The usual monic
resolvents in this chart are Hagedorn's degree 10 resolvent from unordered
partitions into two triples and degree 15 resolvent from perfect matchings.

The sought coefficients are polynomial invariants on the whole space of binary
sextics for integral determinant-one substitutions. For each form in the
resolvent's chart the output must be monic with roots obtained from the original
resolvent roots by a common affine change, as in the quartic example in the
post. Its scale and shift may depend on the sextic, and its scale is nonzero.
-/

namespace OMA.S_mo_238683

open Polynomial

abbrev BinarySextic := Fin 7 → ℂ

noncomputable def binaryEval (F : BinarySextic) (x y : ℂ) : ℂ :=
  ∑ i : Fin 7, F i * x ^ i.val * y ^ (6 - i.val)

def HasRoots (F : BinarySextic) (r : Fin 6 → ℂ) : Prop :=
  F 6 ≠ 0 ∧ ∀ x y : ℂ, binaryEval F x y = F 6 * ∏ i : Fin 6, (x - r i * y)

/-- Each triple on the left contains index zero, so each unordered partition occurs once. -/
noncomputable def resolvent10Roots (r : Fin 6 → ℂ) : Multiset ℂ :=
  let s (i j k : Fin 6) := r i + r j + r k
  ([s 0 1 2 * s 3 4 5, s 0 1 3 * s 2 4 5, s 0 1 4 * s 2 3 5, s 0 1 5 * s 2 3 4,
    s 0 2 3 * s 1 4 5, s 0 2 4 * s 1 3 5, s 0 2 5 * s 1 3 4,
    s 0 3 4 * s 1 2 5, s 0 3 5 * s 1 2 4, s 0 4 5 * s 1 2 3] : List ℂ)

/-- For each partner of index zero there are three matchings of the four other indices. -/
noncomputable def resolvent15Roots (r : Fin 6 → ℂ) : Multiset ℂ :=
  let p (i j : Fin 6) := r i * r j
  ([p 0 1 + p 2 3 + p 4 5, p 0 1 + p 2 4 + p 3 5, p 0 1 + p 2 5 + p 3 4,
    p 0 2 + p 1 3 + p 4 5, p 0 2 + p 1 4 + p 3 5, p 0 2 + p 1 5 + p 3 4,
    p 0 3 + p 1 2 + p 4 5, p 0 3 + p 1 4 + p 2 5, p 0 3 + p 1 5 + p 2 4,
    p 0 4 + p 1 2 + p 3 5, p 0 4 + p 1 3 + p 2 5, p 0 4 + p 1 5 + p 2 3,
    p 0 5 + p 1 2 + p 3 4, p 0 5 + p 1 3 + p 2 4, p 0 5 + p 1 4 + p 2 3] : List ℂ)

def IsInvariant (I : MvPolynomial (Fin 7) ℂ) : Prop :=
  ∀ (a b c d : ℤ), a * d - b * c = 1 →
    ∀ F G : BinarySextic,
      (∀ x y : ℂ, binaryEval G x y = binaryEval F (a * x + b * y) (c * x + d * y)) →
      MvPolynomial.eval F I = MvPolynomial.eval G I

noncomputable def monicFromCoeffs {n : ℕ}
    (I : Fin n → MvPolynomial (Fin 7) ℂ) (F : BinarySextic) : Polynomial ℂ :=
  X ^ n + ∑ i : Fin n, C (MvPolynomial.eval F (I i)) * X ^ i.val

def HasInvariantTranslate (n : ℕ) (R : (Fin 6 → ℂ) → Multiset ℂ) : Prop :=
  ∃ I : Fin n → MvPolynomial (Fin 7) ℂ, (∀ i, IsInvariant (I i)) ∧
    ∃ scale shift : BinarySextic → ℂ,
      ∀ F r, HasRoots F r →
        scale F ≠ 0 ∧
        monicFromCoeffs I F = ((R r).map (fun z => X - C (scale F * z + shift F))).prod

theorem main :
    HasInvariantTranslate 10 resolvent10Roots ∧ HasInvariantTranslate 15 resolvent15Roots := by sorry

end OMA.S_mo_238683
