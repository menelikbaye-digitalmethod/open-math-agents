import Mathlib

/-!
# Quotients of ∆ in which a generator lies in ⟨acb, bac, cba⟩ are abelian (Lemma 6.9)

Source: arXiv:2609.31907, Lucas Buzaglo and Daniel Rogalski, "Dual reflection groups for
three-dimensional Artin–Schelter regular algebras", Lemma 6.9.

This file formalizes a PROVEN result of the paper (Lemma 6.9), not the catalogue's open
conjecture. The catalogue sentence is: "However, we conjecture that the relations must be binomial
when $A_e$ contains no elements of degree $1$, and we prove this for nonabelian gradings in
dimension $3$."

Setting of the paper (verbatim). "∆ := ⟨a, b, c | bc = a², ca = b², ab = c²⟩" and, in Lemma 6.4,
"Let H := ⟨acb, bac, cba⟩ as a subgroup of ∆."

Lemma 6.9 (verbatim). "Let G be a quotient of ∆ and denote by δ̄ the image of an element δ ∈ ∆ in
the quotient group G. Write H̄ := ⟨ācb̄, b̄āc̄, c̄b̄ā⟩ for the image of H in G. If one of ā, b̄, c̄
lies in H̄, then G is abelian."

Translation choices:
* "G is a quotient of ∆" with images `ā, b̄, c̄`: `G` is a group with elements `a b c : G`
  satisfying the defining relations `b c = a²`, `c a = b²`, `a b = c²` of `∆` and generating `G`
  (`Subgroup.closure {a, b, c} = ⊤`). By the universal property of the presentation this is
  exactly the same as a surjective homomorphism from `∆` onto `G` (von Dyck's theorem).
* `H̄` is `Subgroup.closure {a * c * b, b * a * c, c * b * a}`.
* "G is abelian": `∀ x y : G, x * y = y * x`.
-/

namespace OMA.S_arxiv_2609_31907

/-- Lemma 6.9 of arXiv:2609.31907. -/
theorem main : ∀ (G : Type) [Group G] (a b c : G),
    b * c = a ^ 2 → c * a = b ^ 2 → a * b = c ^ 2 →
    Subgroup.closure ({a, b, c} : Set G) = ⊤ →
    (a ∈ Subgroup.closure ({a * c * b, b * a * c, c * b * a} : Set G) ∨
      b ∈ Subgroup.closure ({a * c * b, b * a * c, c * b * a} : Set G) ∨
      c ∈ Subgroup.closure ({a * c * b, b * a * c, c * b * a} : Set G)) →
    ∀ x y : G, x * y = y * x := by
  sorry

end OMA.S_arxiv_2609_31907
