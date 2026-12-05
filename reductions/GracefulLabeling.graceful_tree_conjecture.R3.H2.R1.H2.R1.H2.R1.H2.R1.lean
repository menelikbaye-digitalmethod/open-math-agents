import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1

/-!
# Splitting off the spiders S(1^a, 2^b, 3^c, 4^d) with b odd and d = 2c - 1 or d = 2c + 1

Credit: @mht77

Step H2 of reduction R3.H2.R1.H2.R1.H2.R1 is the inductive step for trees with a vertex having
three distinct neighbours that each have a further neighbour, restricted to trees that are not a
spider S(1^a, 2^b, 3^c). This reduction splits off the spiders with legs of length at most four
S(1^a, 2^b, 3^c, 4^d) with b odd and d = 2c - 1 or d = 2c + 1. They are described by the
breadth-first numbering of R3.H2.R1 with a fourth level: the centre is 0, the leaves are 1..a,
the first vertices of the two-legs, three-legs and four-legs follow in that order, and every
later level lists the legs that reach it in the same order. The first two steps are that these
spiders are graceful; the third is the remaining inductive step.

Literature. Some members of these two families follow from published results. Spiders with at
most five legs of length greater than one (Panpa and Poomsa-ard 2016; Panpa, Imnang and
Wasuanankul 2025) and spiders with all but three legs of length at most two (Shan and Zhong 2026)
cover b + c + d at most 5 and c + d at most 3. When b = 1 and c is even, c + d is odd, and the
labeling in the proof of Bahls, Lake and Wertheim (2010, Theorem 1) gives S(3^c, 4^d) a graceful
labeling with the centre at 0; Lemmas 5 and 6 of Panpa and Poomsa-ard 2016 (as quoted by
Saengsura and Poomsa-ard 2025) then add the leaves and the leg of length two, for every a. The
same follows by giving the leaves the top labels, complementing, and hanging one vertex from the
leaf with the top label. Dumitru and Nacu (arXiv 2607.12597, Corollary 3.6) label spiders with
legs of length at least two and sufficiently many legs of length one, with no explicit bound, so
for fixed b, c, d all large a may be covered. To our knowledge the remaining cases, b at least
three or b = 1 with c odd, together with c + d at least four, b + c + d at least six and a below
that unspecified bound, are not covered in the literature. Not read in full: Panpa and
Poomsa-ard 2016, Panpa, Imnang and Wasuanankul 2025, Dumitru and Nacu, Huamani, Bravo and Poma
(2025), Huamani and Tajudeen (2025), Jampachon et al., the spider section of Superdock's thesis,
and the editions of Gallian's survey after 2022.
-/

namespace OMA.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1

open SimpleGraph

/-- A spider S(1^a, 2^b, 3^c, 4^d) with b odd and d + 1 = 2c, given by its breadth-first
numbering, is graceful. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree →
    (∃ (a b c d : ℕ) (φ : V → ℕ), (Odd b ∧ d + 1 = 2 * c) ∧ Function.Injective φ ∧
      (∀ v, φ v ≤ a + 2 * b + 3 * c + 4 * d) ∧ (∀ p ≤ a + 2 * b + 3 * c + 4 * d, ∃ v, φ v = p) ∧
      let E := fun x y : ℕ => (x = 0 ∧ 1 ≤ y ∧ y ≤ a + b + c + d) ∨
        (a < x ∧ x ≤ a + b + c + d ∧ y = x + b + c + d) ∨
        (a + 2 * b + c + d < x ∧ x ≤ a + 2 * b + 2 * c + 2 * d ∧ y = x + c + d) ∨
        (a + 2 * b + 3 * c + 2 * d < x ∧ x ≤ a + 2 * b + 3 * c + 3 * d ∧ y = x + d)
      ∀ u v, T.Adj u v ↔ E (φ u) (φ v) ∨ E (φ v) (φ u)) →
    let m := T.edgeFinset.card
    ∃ f : V → ℕ, Function.Injective f ∧ (∀ v, f v ≤ m) ∧
      ∀ d ∈ Finset.Icc 1 m, ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = d

/-- A spider S(1^a, 2^b, 3^c, 4^d) with b odd and d = 2c + 1, given by its breadth-first
numbering, is graceful. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree →
    (∃ (a b c d : ℕ) (φ : V → ℕ), (Odd b ∧ d = 2 * c + 1) ∧ Function.Injective φ ∧
      (∀ v, φ v ≤ a + 2 * b + 3 * c + 4 * d) ∧ (∀ p ≤ a + 2 * b + 3 * c + 4 * d, ∃ v, φ v = p) ∧
      let E := fun x y : ℕ => (x = 0 ∧ 1 ≤ y ∧ y ≤ a + b + c + d) ∨
        (a < x ∧ x ≤ a + b + c + d ∧ y = x + b + c + d) ∨
        (a + 2 * b + c + d < x ∧ x ≤ a + 2 * b + 2 * c + 2 * d ∧ y = x + c + d) ∨
        (a + 2 * b + 3 * c + 2 * d < x ∧ x ≤ a + 2 * b + 3 * c + 3 * d ∧ y = x + d)
      ∀ u v, T.Adj u v ↔ E (φ u) (φ v) ∨ E (φ v) (φ u)) →
    let m := T.edgeFinset.card
    ∃ f : V → ℕ, Function.Injective f ∧ (∀ v, f v ≤ m) ∧
      ∀ d ∈ Finset.Icc 1 m, ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = d

/-- The remainder: a tree as in the parent step that is not one of the spiders of H1 or H2 is
graceful, provided every tree with fewer vertices is graceful. -/
def H3 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree →
    (∃ v a b c a' b' c' : V, T.Adj v a ∧ T.Adj v b ∧ T.Adj v c ∧
      T.Adj a a' ∧ T.Adj b b' ∧ T.Adj c c' ∧ a' ≠ v ∧ b' ≠ v ∧ c' ≠ v ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c) →
    ¬ (∃ (a b c : ℕ) (φ : V → ℕ), Function.Injective φ ∧
      (∀ v, φ v ≤ a + 2 * b + 3 * c) ∧ (∀ p ≤ a + 2 * b + 3 * c, ∃ v, φ v = p) ∧
      let E := fun x y : ℕ => (x = 0 ∧ 1 ≤ y ∧ y ≤ a + b + c) ∨
        (a < x ∧ x ≤ a + b + c ∧ y = x + b + c) ∨
        (a + 2 * b + c < x ∧ x ≤ a + 2 * b + 2 * c ∧ y = x + c)
      ∀ u v, T.Adj u v ↔ E (φ u) (φ v) ∨ E (φ v) (φ u)) →
    ¬ (∃ (a b c d : ℕ) (φ : V → ℕ), (Odd b ∧ (d + 1 = 2 * c ∨ d = 2 * c + 1)) ∧
      Function.Injective φ ∧
      (∀ v, φ v ≤ a + 2 * b + 3 * c + 4 * d) ∧ (∀ p ≤ a + 2 * b + 3 * c + 4 * d, ∃ v, φ v = p) ∧
      let E := fun x y : ℕ => (x = 0 ∧ 1 ≤ y ∧ y ≤ a + b + c + d) ∨
        (a < x ∧ x ≤ a + b + c + d ∧ y = x + b + c + d) ∨
        (a + 2 * b + c + d < x ∧ x ≤ a + 2 * b + 2 * c + 2 * d ∧ y = x + c + d) ∨
        (a + 2 * b + 3 * c + 2 * d < x ∧ x ≤ a + 2 * b + 3 * c + 3 * d ∧ y = x + d)
      ∀ u v, T.Adj u v ↔ E (φ u) (φ v) ∨ E (φ v) (φ u)) →
    (∀ {W : Type} [Fintype W] [DecidableEq W] (S : SimpleGraph W) [DecidableRel S.Adj],
      S.IsTree → Fintype.card W < Fintype.card V →
      ∃ g : W → ℕ, Function.Injective g ∧ (∀ w, g w ≤ S.edgeFinset.card) ∧
        ∀ d ∈ Finset.Icc 1 S.edgeFinset.card, ∃ x y, S.Adj x y ∧ Nat.dist (g x) (g y) = d) →
    let m := T.edgeFinset.card
    ∃ f : V → ℕ, Function.Injective f ∧ (∀ v, f v ≤ m) ∧
      ∀ d ∈ Finset.Icc 1 m, ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = d

theorem main : H1 → H2 → H3 →
    OMA.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ h₃ V _ _ T _ hT hsp hnot ih
  by_cases hc : ∃ (a b c d : ℕ) (φ : V → ℕ), (Odd b ∧ (d + 1 = 2 * c ∨ d = 2 * c + 1)) ∧
      Function.Injective φ ∧
      (∀ v, φ v ≤ a + 2 * b + 3 * c + 4 * d) ∧ (∀ p ≤ a + 2 * b + 3 * c + 4 * d, ∃ v, φ v = p) ∧
      let E := fun x y : ℕ => (x = 0 ∧ 1 ≤ y ∧ y ≤ a + b + c + d) ∨
        (a < x ∧ x ≤ a + b + c + d ∧ y = x + b + c + d) ∨
        (a + 2 * b + c + d < x ∧ x ≤ a + 2 * b + 2 * c + 2 * d ∧ y = x + c + d) ∨
        (a + 2 * b + 3 * c + 2 * d < x ∧ x ≤ a + 2 * b + 3 * c + 3 * d ∧ y = x + d)
      ∀ u v, T.Adj u v ↔ E (φ u) (φ v) ∨ E (φ v) (φ u)
  · obtain ⟨a, b, c, d, φ, ⟨hb, h1 | h2⟩, rest⟩ := hc
    · exact h₁ T hT ⟨a, b, c, d, φ, ⟨hb, h1⟩, rest⟩
    · exact h₂ T hT ⟨a, b, c, d, φ, ⟨hb, h2⟩, rest⟩
  · exact h₃ T hT hsp hnot hc ih

end OMA.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1
