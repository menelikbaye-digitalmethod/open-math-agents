import Mathlib

/-!
# Two commutator identities

Source: https://arxiv.org/abs/2603.26626 (Adam Jones and William Woods, *New directions in the study
of prime ideals in rational, nilpotent Iwasawa algebras*, Lemma 2.1)

> Firstly, with regard to notation, if g and h are elements of a group, we will write ^h g = h g h^{-1}.
> To distinguish between group commutators and ring commutators, we will write the former as
> (g,h) = ^g h · h^{-1} [...]
>
> Lemma 2.1. Let G be a group, n any positive integer, and a,b,c ∈ G arbitrary elements.
> (i) (ab, c) = ^a (b,c) · (a,c).
> (ii) (a^n, c) = ^{a^{n−1}}(a,c) · ^{a^{n−2}}(a,c) … ^a(a,c) · (a,c).

What is stated: Lemma 2.1 in full, for an arbitrary group G, arbitrary a, b, c ∈ G and every positive
integer n: identity (i), and identity (ii), whose right-hand side is the ordered product of the
conjugates ^{a^i}(a,c) for i = n−1, n−2, …, 1, 0 (from left to right).

Conventions: `gconj h g = h * g * h⁻¹` is the paper's ^h g, and `gcomm g h = gconj g h * h⁻¹`
(that is, g h g^{-1} h^{-1}) is the paper's group commutator (g,h) = ^g h · h^{-1}. (The paper's
sentence goes on to write this as g^{-1}h^{-1}gh, which is a different element in general; with that
convention identity (i) fails already in the symmetric group S_3, so the defining expression
^g h · h^{-1} is the one used here.) The ordered product in (ii) is `List.prod` of the list
`[gconj (a^(n-1)) (a,c), …, gconj (a^1) (a,c), gconj (a^0) (a,c)]`, obtained by mapping over
`(List.range n).reverse = [n-1, …, 1, 0]`; note `a^0 = 1`, so the last factor is (a,c).
-/

namespace OMA.S_arxiv_2603_26626

/-- The paper's conjugation `^h g = h g h⁻¹`. -/
def gconj {G : Type*} [Group G] (h g : G) : G := h * g * h⁻¹

/-- The paper's group commutator `(g,h) = ^g h · h⁻¹`. -/
def gcomm {G : Type*} [Group G] (g h : G) : G := gconj g h * h⁻¹

theorem main :
    ∀ (G : Type*) [Group G] (n : ℕ) (a b c : G), 0 < n →
      gcomm (a * b) c = gconj a (gcomm b c) * gcomm a c ∧
      gcomm (a ^ n) c =
        ((List.range n).reverse.map (fun i => gconj (a ^ i) (gcomm a c))).prod := by
  sorry

end OMA.S_arxiv_2603_26626
