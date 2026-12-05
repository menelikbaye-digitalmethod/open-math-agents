import Mathlib

/-!
# The triangle bound for even affine pseudoline arrangements

Source: https://arxiv.org/html/2611.03096, Conjecture 5.1.

Sections 3.1 and 3.3 use a sweep to encode an affine arrangement as a
word of consecutive block reversals. A block is increasing just before
its reversal, so no wire pair crosses twice. The reversed final order
ensures that every pair crosses. This representation retains bounded
faces and allows simultaneous crossings of several pseudolines.

A bounded triangle between adjacent slots opens and closes at consecutive
crossings containing both slots, with exactly one intervening crossing at
one of its boundary slots.
-/

namespace OMA.S_arxiv_2611_03096

structure Crossing where
  startSlot : ℕ
  width : ℕ

def reverseBlock (order : List ℕ) (c : Crossing) : List ℕ :=
  order.take c.startSlot ++ ((order.drop c.startSlot).take c.width).reverse ++
    order.drop (c.startSlot + c.width)

def Complete (n : ℕ) (word : List Crossing) : Prop :=
  (∀ j : Fin word.length,
    let c := word.get j
    let order := (word.take j.val).foldl reverseBlock (List.range n)
    2 ≤ c.width ∧ c.startSlot + c.width ≤ n ∧
      ∀ a b : ℕ, c.startSlot ≤ a → a < b → b < c.startSlot + c.width →
        order.getD a 0 < order.getD b 0) ∧
  word.foldl reverseBlock (List.range n) = (List.range n).reverse

def ClosesFace (c : Crossing) (gap : ℕ) : Prop :=
  c.startSlot ≤ gap ∧ gap + 1 < c.startSlot + c.width

def TouchesFace (c : Crossing) (gap : ℕ) : Prop :=
  c.startSlot = gap + 1 ∨ c.startSlot + c.width = gap + 1

def Triangle (word : List Crossing) (gap : ℕ) (first last : Fin word.length) : Prop :=
  first < last ∧ ClosesFace (word.get first) gap ∧ ClosesFace (word.get last) gap ∧
    (∀ j : Fin word.length, first < j → j < last → ¬ ClosesFace (word.get j) gap) ∧
    ∃! j : Fin word.length, first < j ∧ j < last ∧ TouchesFace (word.get j) gap

noncomputable def triangleCount (n : ℕ) (word : List Crossing) : ℕ :=
  {t : Fin (n - 1) × Fin word.length × Fin word.length |
    Triangle word t.1.val t.2.1 t.2.2}.ncard

theorem main :
    ∀ (n : ℕ) (word : List Crossing), Even n → Complete n word →
      triangleCount n word ≤ n * (n - 2) / 3 - n / 6 := by
  sorry

end OMA.S_arxiv_2611_03096
