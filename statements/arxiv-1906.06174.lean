import Mathlib

/-!
# Palindromes, antipalindromes and the Thue-Morse morphism

Source: https://arxiv.org/abs/1906.06174 (Petr Ambrož, Zuzana Masáková and Edita Pelantová,
Morphisms generating antipalindromic words), Section 2.1, Observation 1.

The abstract conjectures that two classes of binary morphisms contain all morphisms (up to
conjugation) generating infinite words with infinitely many antipalindromes. This file
formalizes only Observation 1 of the paper, the list of basic properties used throughout it.

Setting. Words over `{0, 1}` are lists of booleans (`false` for `0`, `true` for `1`). The mirror
image map `R` reverses a word. The exchange map `E` is the antimorphism with `E(0) = 1` and
`E(1) = 0`, that is `E(w₁ ⋯ wₙ) = E(wₙ) ⋯ E(w₁)`. A word `w` is a palindrome if `R(w) = w` and an
antipalindrome if `E(w) = w`. The Thue-Morse morphism is `Θ(0) = 01`, `Θ(1) = 10`.

Observation 1. For every `w ∈ {0, 1}*`:
i) `w` is a palindrome iff `E(w)` is a palindrome;
ii) `w` is an antipalindrome iff `E(w)` is an antipalindrome;
iii) `ΘR = EΘ`;
iv) `Θ(w)` is a palindrome iff `w` is an antipalindrome;
v) `Θ(w)` is an antipalindrome iff `w` is a palindrome.
-/

namespace OMA.S_arxiv_1906_06174

/-- The mirror image map `R`. -/
def mirror (w : List Bool) : List Bool := w.reverse

/-- The exchange antimorphism `E`. -/
def exch (w : List Bool) : List Bool := (w.map not).reverse

/-- The Thue-Morse morphism `Θ`: `0 ↦ 01`, `1 ↦ 10`. -/
def thue (w : List Bool) : List Bool := w.flatMap fun a => [a, !a]

/-- `w` is a palindrome. -/
def IsPal (w : List Bool) : Prop := mirror w = w

/-- `w` is an antipalindrome. -/
def IsAntipal (w : List Bool) : Prop := exch w = w

/-- Observation 1, parts i) to v). -/
theorem main :
    (∀ w, IsPal w ↔ IsPal (exch w)) ∧
    (∀ w, IsAntipal w ↔ IsAntipal (exch w)) ∧
    (∀ w, thue (mirror w) = exch (thue w)) ∧
    (∀ w, IsPal (thue w) ↔ IsAntipal w) ∧
    (∀ w, IsAntipal (thue w) ↔ IsPal w) := by
  sorry

end OMA.S_arxiv_1906_06174
