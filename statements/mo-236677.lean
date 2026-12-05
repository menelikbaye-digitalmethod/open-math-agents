import Mathlib

/-!
# More about self-complementary block designs

Source: https://mathoverflow.net/questions/236677/more-about-self-complementary-block-designs
Credit: @xor2k

The question reads:
  For what odd integers n >= 3 does there exist a self-complementary
  (2n, 8n-4, 4n-2, n, 2n-2) balanced incomplete block design?
  By 'self-complementary' I mean that the complement of each block is a block itself. A
  (trivial) example of such a design is given by the set of all twenty 3-element subsets of a
  set of size 6 (n=3).
  [...] here I am asking whether, by doubling the number of games played, one can get around
  the parity obstacle and obtain a design of the desired kind.

What is stated: the existence of such a design for n = 5, the smallest odd n after the trivial
case n = 3 given in the question. This answers the closing yes-or-no question (the parity
obstacle can be circumvented) for n = 5. The full question (for which odd n) asks for a
classification and is not stated.

Conventions:
* The parameters (v, b, r, k, lambda) = (2n, 8n-4, 4n-2, n, 2n-2) are, as usual, the numbers of
  points, of blocks, of blocks through each point, of points on each block, and of blocks
  through each pair of distinct points.
* Points are the elements of Fin (2 * n); the design is a set (Finset) of blocks, so the
  8n - 4 blocks are pairwise distinct.
* Self-complementary: the complement of every block is again a block.
-/

namespace OMA.S_mo_236677

/-- A self-complementary `(2n, 8n-4, 4n-2, n, 2n-2)` balanced incomplete block design on the
points `Fin (2 * n)` with block set `B`. -/
def IsSelfComplementaryDesign (n : ℕ) (B : Finset (Finset (Fin (2 * n)))) : Prop :=
  B.card = 8 * n - 4 ∧
  (∀ b ∈ B, b.card = n) ∧
  (∀ x : Fin (2 * n), (B.filter fun b => x ∈ b).card = 4 * n - 2) ∧
  (∀ x y : Fin (2 * n), x ≠ y → (B.filter fun b => x ∈ b ∧ y ∈ b).card = 2 * n - 2) ∧
  (∀ b ∈ B, bᶜ ∈ B)

/-- For `n = 5` there is a self-complementary `(10, 36, 18, 5, 8)` design. -/
theorem main : ∃ B : Finset (Finset (Fin (2 * 5))), IsSelfComplementaryDesign 5 B := by
  sorry

end OMA.S_mo_236677
