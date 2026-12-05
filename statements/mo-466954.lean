import Mathlib

/-!
# Is the extension field by zeros of $x^{2m}-p^{2(m-1)}=0$ over $\mathbb Q_p$ totally ramified?

Source: https://mathoverflow.net/questions/466954
Credit: @xor2k

The question (MathOverflow 466954, text of the public data dump of April 2024; later edits and
answers were not seen, and the page had no answer in the dump) reads:
  Let $m \geq 2$ be an integer. Consider the polynomial
  $f(x)=x^{2m}-p^{2(m-1)} \in \mathbb{Q}_p[x]$.
  I want to study the field extension by the zeros of $f(x)$ over $\mathbb{Q}_p$.
  What is the degree extension? Is it totally ramified?
The asker then treats the case m = 2, where f = (x^2 + p)(x^2 - p), and concludes:
  Since the uniformizers are equal, the compositum is also totally ramified, I think. That is,
  the zeros of $f(x)$ give a degree-two totally ramified extension.
and ends the general case with:
  I am unable to say anything about the ramification of $\mathbb{Q}_p(f(x)=0)$.

What is stated: the question of the title and of the sentence 'Is it totally ramified?', as the
affirmative claim for every prime p and every integer m >= 2: the field generated over Q_p by the
zeros of f is totally ramified over Q_p. The case m = 2 of `main` is the ramification part of the
conclusion that the asker draws for m = 2 (for every p).

What is not stated: the question 'What is the degree extension?' has no single candidate in the
post (the asker says degree two for m = 2 and degree m in general), and `main` says nothing about
the degree.

Reading choices:
* p is a prime number (the post does not say so, the notation Q_p does); all primes are allowed,
  p = 2 included, and m ranges over all integers m >= 2 as in the post.
* 'The field extension by the zeros of f(x) over Q_p' is the field generated over Q_p by all zeros
  of f, that is the splitting field of f over Q_p (`Polynomial.SplittingField`). The asker's own
  treatment of m = 2 takes the compositum of the fields of x^2 + p and x^2 - p, which is this
  field.
* Totally ramified is formalized as: the residue field extension is trivial (residue degree
  f = 1). Precisely, the ring of integers O of L is the integral closure of Z_p in L
  (`integralClosure ℤ_[p] L`), and L is called totally ramified over Q_p if O has a maximal ideal
  P such that every residue class of O modulo P contains an element of Z_p, that is, the residue
  field O/P is not larger than the residue field F_p of Z_p. For a finite extension L of Q_p of
  degree n the ring O is a discrete valuation ring (so it has exactly one maximal ideal, and
  'has a maximal ideal such that' and 'for every maximal ideal' say the same) and n = e f with e
  the ramification index and f the residue degree; hence this condition f = 1 is equivalent to
  the other usual definition e = n. The form with 'there is a maximal ideal' is the weakest one,
  so that a refutation shows that the residue field is larger than F_p at every maximal ideal.
  Mathlib has no definition of a totally ramified extension of Q_p; this definition avoids
  ramification indices and inertia degrees with their default values.
* The polynomial is written X^(2m) - C(p^(2(m-1))) in ℚ_[p][X]; m - 1 is a subtraction of natural
  numbers, harmless because m >= 2.

Numerical check done before formalizing (PARI/GP, ramification index e and residue degree f of p
in the splitting field of f over Q, a Galois number field whose completions at p are the splitting
field over Q_p): for m = 2, (e, f) = (4, 1) for p = 2, (2, 2) for p = 3, 7, 11 and (2, 1) for
p = 5, 13; for m = 3, f = 2 for p = 2, 5, 11 and f = 1 for p = 3, 7, 13; for m = 4, f = 2 for
p = 3, 5, 7, 11, 13 and f = 1 for p = 2. So `main` is expected to be false, already for m = 2 and
p = 3, where the field contains square roots of 3 and of -3, hence a square root of -1, which
does not exist in F_3.
-/

namespace OMA.S_mo_466954

open Polynomial

/-- `L` is totally ramified over `ℚ_[p]`: the residue field extension is trivial. The ring of
integers of `L` is `integralClosure ℤ_[p] L`, the ring of the elements of `L` that are integral
over `ℤ_[p]` (`L` is a `ℤ_[p]`-algebra through `ℤ_[p] → ℚ_[p] → L`), and the condition says that
it has a maximal ideal `P` such that every residue class modulo `P` contains an element of
`ℤ_[p]`. (For a finite extension `L` of `ℚ_[p]` the maximal ideal is unique.) -/
def IsTotallyRamified (p : ℕ) [Fact p.Prime] (L : Type*) [Field L] [Algebra ℚ_[p] L] : Prop :=
  letI : Algebra ℤ_[p] L := ((algebraMap ℚ_[p] L).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra
  ∃ P : Ideal (integralClosure ℤ_[p] L), P.IsMaximal ∧
    Function.Surjective fun x : ℤ_[p] =>
      Ideal.Quotient.mk P (algebraMap ℤ_[p] (integralClosure ℤ_[p] L) x)

/-- For every prime `p` and every integer `m ≥ 2`, the splitting field of
`x^(2m) - p^(2(m-1))` over `ℚ_[p]` is totally ramified over `ℚ_[p]`. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (m : ℕ), 2 ≤ m →
      IsTotallyRamified p
        (X ^ (2 * m) - C ((p : ℚ_[p]) ^ (2 * (m - 1))) : ℚ_[p][X]).SplittingField := by
  sorry

end OMA.S_mo_466954
