import Mathlib

/-!
# Relations P1–P4 in the (2,n)-quandle of `L_k = T_{2,k} ∪ C`, `k` odd (Lemma 7.2)

Source: arXiv:2012.15478, Blake Mellor and Riley Smith, "N-quandles of links", Lemma 7.2
(Section 7.1, "Lk with k odd").

This file formalizes a PROVEN result of the paper (Lemma 7.2), not the catalogue's open
conjecture. The catalogue sentence is: "We conjecture a classification of the links with finite
$N$-quandles for some $N$, and we prove one direction of the classification."

Conventions of the paper (verbatim, Section 2). "A quandle is a set Q equipped with two binary
operations B and B−1 that satisfy the following three axioms: A1. x B x = x for all x ∈ Q.
A2. (x B y) B−1 y = x = (x B−1 y) B y for all x, y ∈ Q. A3. (x B y) B z = (x B z) B (y B z) for
all x, y, z ∈ Q." [Here `B` is the extraction of the triangle symbol `▷`.] "we adopt the
exponential notation introduced by Fenn and Rourke in [11] and denote x B y as x^y and x B−1 y as
x^ȳ. With this notation, x^{yz} will be taken to mean (x^y)^z = (x B y) B z whereas x^{y^z} will
mean x B (y B z)." "If n is a natural number, a quandle Q is an n-quandle if x^{y^n} = x for all
x, y ∈ Q, where by y^n we mean y repeated n times."
"Definition. Given a quandle Q with k ordered components, labeled from 1 to k, and a k-tuple of
natural numbers N = (n1, . . . , nk), we say Q is an N-quandle if x^{y^{ni}} = x whenever x ∈ Q and
y is in the ith component of Q."
"Remark 3.1. It is worth observing that if x^{y^{ni}} = x_i for every generator x_i of a quandle,
then x^{y^{ni}} = x for every element x of the quandle."

Setting (verbatim, Section 7.1). "If k = 2t + 1 is odd, then the quandle Q(2,n)(Lk) has the
following presentation (this can be seen through an easy inductive argument), where x can be any
of the generators a, b, c:
Q(2,n)(Lk) = ⟨a, b, c | c^{ab} = c, a^{(ba)^t bc} = b, b^{(ab)^t c} = a, x^{a²} = x^{b²} = x^{cⁿ} = x⟩.
We will denote the relations R1, R2, R3 and Jxy (where Jxy is the relation x^{y^{ny}} = x, for
x, y ∈ {a, b, c})."

Lemma 7.2 (verbatim). "The following relations hold in Q(2,n)(Lk).
1. P1 : a^{c̄(ba)^t} = b.
2. P2 : a^{(ba)^t c̄} = b.
3. P3 : a^{cac} = a.
4. P4 : b^{cbc} = b."

Translation choices:
* Mathlib's `Quandle` writes its operation as `Shelf.act x y` (`x ◃ y`) with self-distributivity
  `x ◃ (y ◃ z) = (x ◃ y) ◃ (x ◃ z)`, idempotency `x ◃ x = x`, and inverse `Rack.invAct x y`
  (`x ◃⁻¹ y`) with `x ◃ (x ◃⁻¹ y) = y = x ◃⁻¹ (x ◃ y)`. So the paper's `x B y = x^y` is
  `Shelf.act y x` (the acting element is on the LEFT in Mathlib) and the paper's `x B−1 y = x^ȳ`
  is `Rack.invAct y x`; with this dictionary A1–A3 are exactly Mathlib's axioms
  (A3: `(x^y)^z = z ◃ (y ◃ x) = (z ◃ y) ◃ (z ◃ x) = (x^z)^{(y^z)}`). Below `ex x y` is the
  paper's `x^y`, `exInv x y` is `x^ȳ`, and words in the exponent act left to right:
  `x^{yz} = (x^y)^z` is `ex (ex x y) z`.
* `x^{(ba)^t}` (t-fold repetition of the word `ba`) is `exIter b a t x`, i.e. `t` iterations of
  `z ↦ (z^b)^a`. "k = 2t + 1" with the paper's standing assumption "we will assume k > 0" gives
  `t : ℕ`; the statement is for every `t : ℕ`.
* "relations hold in Q(2,n)(Lk)": stated for EVERY quandle `Q` and elements `a b c : Q`
  satisfying R1, R2, R3 and the 2-relations for `a` and `b` (`x^{aa} = x`, `x^{bb} = x` for all
  `x ∈ Q`). The quandle `Q(2,n)(Lk)` itself satisfies these hypotheses (its generators do by
  Jxa, Jxb, and then every element does by Remark 3.1, quoted above), and conversely the
  universal property of the presentation makes the general statement equivalent to the
  statement about `Q(2,n)(Lk)`. The relations `x^{cⁿ} = x` (and the value of `n`) are not
  needed and are dropped; this only strengthens the statement.
-/

namespace OMA.S_arxiv_2012_15478

/-- The paper's exponential notation `x^y = x ▷ y`, i.e. Mathlib's `y ◃ x`. -/
def ex {Q : Type} [Rack Q] (x y : Q) : Q := Shelf.act y x

/-- The paper's `x^ȳ = x ▷⁻¹ y`, i.e. Mathlib's `y ◃⁻¹ x`. -/
def exInv {Q : Type} [Rack Q] (x y : Q) : Q := Rack.invAct y x

/-- `x^{(uv)^t}`: the word `uv` repeated `t` times in the exponent. -/
def exIter {Q : Type} [Rack Q] (u v : Q) (t : ℕ) (x : Q) : Q :=
  (fun z => ex (ex z u) v)^[t] x

/-- Lemma 7.2 of arXiv:2012.15478. -/
theorem main : ∀ (Q : Type) [Quandle Q] (a b c : Q) (t : ℕ),
    (∀ x : Q, ex (ex x a) a = x) → (∀ x : Q, ex (ex x b) b = x) →
    ex (ex c a) b = c →
    ex (ex (exIter b a t a) b) c = b →
    ex (exIter a b t b) c = a →
    exIter b a t (exInv a c) = b ∧ exInv (exIter b a t a) c = b ∧
      ex (ex (ex a c) a) c = a ∧ ex (ex (ex b c) b) c = b := by
  sorry

end OMA.S_arxiv_2012_15478
