import Mathlib

/-!
# Leading coefficient of polynomial growth of a finitely generated group

Source: https://mathoverflow.net/questions/390903
Credit: @xor2k

The question (MathOverflow 390903, 'Is it possible for a finitely generated group to have
polynomial growth rate with leading coefficient less than 1?') fixes a group $G$ with a finite
set $S$ of generators and lets $c_n(G)$ be the number of group elements representable as a
product of less than or equal to $n$ elements of $S$; for polynomial growth $c_n(G)/n^d$ tends
to a constant $K$, the leading coefficient. The posing sentences read:
  Question: Is anything known about leading coefficients when $c_n(G)$ grows polynomially?
  In particular, must they always be at least 1?
The first sentence is an open-ended request and is not a precise claim; only the second one
(the yes/no question) is stated here, as the positive claim 'yes, always at least 1'.

What is stated: for every group G, every finite set S generating G as a group, every natural
number d and every real K > 0: if c_n / n^d tends to K then K >= 1.

Reading choices:
* c_n is the number of elements of G that are the product of a list of at most n elements of
  S, exactly as in the post (the empty product 1 counts, so c_0 = 1). S is not required to be
  symmetric and inverses are not added: this is the literal reading of the post. For a
  symmetric S (the usual word-metric ball) this is the same count, so the stated claim
  specialises to the symmetric reading, and a counterexample with symmetric S refutes both.
* 'finite set of generators': a Finset S whose subgroup closure is all of G.
* degree and leading coefficient: an integer (natural number) d and a real constant K with
  c_n / n^d tending to K as n tends to infinity (n : ℕ, the term n = 0 is irrelevant for the
  limit). The post calls K the leading coefficient (its text says 'let's call d the leading
  coefficient', an evident slip for K). K > 0 is required, since d is meant to be the degree,
  for which the limit is a positive constant; without it K = 0 for any too large d would make
  the claim trivially false.
* G ranges over groups in Type (universe 0).

Disclosure: the dump of the page (ending April 2024) contains no answers; later answers were
not available.
-/

namespace OMA.S_mo_390903

/-- The elements of `G` that are a product of at most `n` elements of `S`. -/
def ball {G : Type} [Group G] (S : Finset G) (n : ℕ) : Set G :=
  {g | ∃ l : List G, l.length ≤ n ∧ (∀ x ∈ l, x ∈ S) ∧ l.prod = g}

/-- The positive claim: the leading coefficient of polynomial growth is always at least 1. -/
theorem main : ∀ (G : Type) [Group G] (S : Finset G), Subgroup.closure (S : Set G) = ⊤ →
    ∀ (d : ℕ) (K : ℝ), 0 < K →
      Filter.Tendsto (fun n : ℕ => (Nat.card (ball S n) : ℝ) / (n : ℝ) ^ d) Filter.atTop
        (nhds K) → 1 ≤ K := by
  sorry

end OMA.S_mo_390903
