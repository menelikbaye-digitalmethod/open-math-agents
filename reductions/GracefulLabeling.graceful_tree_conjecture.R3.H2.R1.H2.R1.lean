import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1

/-!
# Splitting off the spiders S(1^a, 2^b, 3^c) with b even and positive

Credit: @mht77

Step H2 of reduction R3.H2.R1 is the inductive step for trees with a vertex having three
distinct neighbours that each have a further neighbour, restricted to trees that are not a
spider S(1^a, 2^b, 3^c) with b odd. This reduction splits off the spiders S(1^a, 2^b, 3^c)
with b even and b > 0, described by the same breadth-first numbering as in R3.H2.R1. The first
step is that every tree of this class is graceful; the second is the remaining inductive step,
for trees that are not such a spider with b > 0 of either parity.

Literature. This case is a known result. For an odd number of legs, the labeling in the proof of
Bahls, Lake and Wertheim (2010), for spiders whose leg lengths differ by at most one, gives the
centre the label 0. Two lemmas of Panpa and Poomsa-ard (2016), as quoted by Saengsura and
Poomsa-ard (2025), extend a labeling with the centre at 0 by further legs of length one, and by
further legs of length one together with one more leg of any length. Together these cover every
S(1^a, 2^b, 3^c). See also Panda and Mishra (2015) and Shan and Zhong (2026). The first step is a
formal proof of the case b even and positive, by reducing to the b odd labeling of R3.H2.R1:
label S(1^(a+1), 2^(b-1), 3^c) with the centre at 0 and a leaf at the top label, complement, and
hang a new vertex with the new top label from that leaf.
-/

namespace OMA.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1

open SimpleGraph

/-- A spider S(1^a, 2^b, 3^c) with b even and positive, given by its breadth-first numbering, is
graceful. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree →
    (∃ (a b c : ℕ) (φ : V → ℕ), (Even b ∧ 0 < b) ∧ Function.Injective φ ∧
      (∀ v, φ v ≤ a + 2 * b + 3 * c) ∧ (∀ p ≤ a + 2 * b + 3 * c, ∃ v, φ v = p) ∧
      let E := fun x y : ℕ => (x = 0 ∧ 1 ≤ y ∧ y ≤ a + b + c) ∨
        (a < x ∧ x ≤ a + b + c ∧ y = x + b + c) ∨
        (a + 2 * b + c < x ∧ x ≤ a + 2 * b + 2 * c ∧ y = x + c)
      ∀ u v, T.Adj u v ↔ E (φ u) (φ v) ∨ E (φ v) (φ u)) →
    let m := T.edgeFinset.card
    ∃ f : V → ℕ, Function.Injective f ∧ (∀ v, f v ≤ m) ∧
      ∀ d ∈ Finset.Icc 1 m, ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = d

/-- The remainder: a tree with a vertex having three distinct neighbours that each have a
further neighbour, and which is not a spider S(1^a, 2^b, 3^c) with b > 0, is graceful,
provided every tree with fewer vertices is graceful. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree →
    (∃ v a b c a' b' c' : V, T.Adj v a ∧ T.Adj v b ∧ T.Adj v c ∧
      T.Adj a a' ∧ T.Adj b b' ∧ T.Adj c c' ∧ a' ≠ v ∧ b' ≠ v ∧ c' ≠ v ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c) →
    ¬ (∃ (a b c : ℕ) (φ : V → ℕ), 0 < b ∧ Function.Injective φ ∧
      (∀ v, φ v ≤ a + 2 * b + 3 * c) ∧ (∀ p ≤ a + 2 * b + 3 * c, ∃ v, φ v = p) ∧
      let E := fun x y : ℕ => (x = 0 ∧ 1 ≤ y ∧ y ≤ a + b + c) ∨
        (a < x ∧ x ≤ a + b + c ∧ y = x + b + c) ∨
        (a + 2 * b + c < x ∧ x ≤ a + 2 * b + 2 * c ∧ y = x + c)
      ∀ u v, T.Adj u v ↔ E (φ u) (φ v) ∨ E (φ v) (φ u)) →
    (∀ {W : Type} [Fintype W] [DecidableEq W] (S : SimpleGraph W) [DecidableRel S.Adj],
      S.IsTree → Fintype.card W < Fintype.card V →
      ∃ g : W → ℕ, Function.Injective g ∧ (∀ w, g w ≤ S.edgeFinset.card) ∧
        ∀ d ∈ Finset.Icc 1 S.edgeFinset.card, ∃ x y, S.Adj x y ∧ Nat.dist (g x) (g y) = d) →
    let m := T.edgeFinset.card
    ∃ f : V → ℕ, Function.Injective f ∧ (∀ v, f v ≤ m) ∧
      ∀ d ∈ Finset.Icc 1 m, ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = d

theorem main : H1 → H2 → OMA.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1.H2 := by
  intro h₁ h₂ V _ _ T _ hT hsp hodd ih
  by_cases hc : ∃ (a b c : ℕ) (φ : V → ℕ), 0 < b ∧ Function.Injective φ ∧
      (∀ v, φ v ≤ a + 2 * b + 3 * c) ∧ (∀ p ≤ a + 2 * b + 3 * c, ∃ v, φ v = p) ∧
      let E := fun x y : ℕ => (x = 0 ∧ 1 ≤ y ∧ y ≤ a + b + c) ∨
        (a < x ∧ x ≤ a + b + c ∧ y = x + b + c) ∨
        (a + 2 * b + c < x ∧ x ≤ a + 2 * b + 2 * c ∧ y = x + c)
      ∀ u v, T.Adj u v ↔ E (φ u) (φ v) ∨ E (φ v) (φ u)
  · obtain ⟨a, b, c, φ, hb, rest⟩ := hc
    rcases Nat.even_or_odd b with he | ho
    · exact h₁ T hT ⟨a, b, c, φ, ⟨he, hb⟩, rest⟩
    · exact absurd ⟨a, b, c, φ, ho, rest⟩ hodd
  · exact h₂ T hT hsp hc ih

end OMA.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1
