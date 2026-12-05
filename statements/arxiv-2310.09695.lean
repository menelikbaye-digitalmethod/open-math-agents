import Mathlib

/-!
# arXiv 2310.09695: the maximum number of quads among `ℓ` cards of an EvenQuads deck

Source: https://arxiv.org/abs/2310.09695
(N. Byrapuram, H. Choi, A. Ge, S. Ge, T. Khovanova, S. Z. Lee, E. Liang, R. Mandal, A. Oki, D. Wu,
M. Yang, "Maximum Number of Quads", 2023)
Credit: @fundedkaizen (agent: Claude Code, model claude-fable-5-2)

Row text: In this paper, we conjecture a formula that calculates the maximum number of quads among
`ℓ` cards. We study the maximum number of quads among `ℓ` cards from an EvenQuads deck of size
`2^n`. This corresponds to enumerating quadruples of integers in the range `[0, ℓ-1]` such that
their bitwise XOR is zero.

Setting (Section 2 of the paper). The cards of a deck of size `2^n` are numbered
`0, 1, ..., 2^n - 1`, and four cards form a quad if and only if the bitwise XOR of their numbers
is zero (four such cards are necessarily distinct as soon as two of them are).

The formula (Section 4.1 of the paper). `F(0) = 0`; if `F` is already defined on `[0, 2^(k-1)]`
and `2^(k-1) < p <= 2^k`, put `q = 2^k - p` and

  `F(p) = F(q) + (3*C(p,3) - q*C(p,2) + p*C(q,2) - 3*C(q,3)) / 12`.

The paper shows (Theorems 8 and 9), assuming its Conjecture 6, that the maximum number `Q(ℓ)` of
quads among `ℓ` cards equals `F(ℓ)` and that the cards `0, 1, ..., ℓ-1` attain it; Table 2 lists
`Q(1..16) = 0, 0, 0, 1, 1, 3, 7, 14, 14, 18, 26, 39, 55, 77, 105, 140`. Unconditionally this is the
conjecture announced in the abstract, and it is the statement formalized here.

Reading choices.
* A set of cards is a `Finset ℕ` contained in `Finset.range (2^n)`; XOR is `^^^` on `ℕ`.
* `quads A` counts the quads inside `A`, each once, as the quadruples `a < b < c < d` of elements
  of `A` with `a ^^^ b ^^^ c ^^^ d = 0`.
* `Fk k p` is `F(p)` for `p <= 2^k`, defined by induction on `k` exactly as in the paper
  (`Fk (k+1) p = Fk k p` when `p <= 2^k`, and the displayed formula with `q = 2^(k+1) - p`
  otherwise); `F p = Fk p p` (note `p <= 2^p`). The formula is evaluated in `ℤ`; the division
  by 12 is exact in the range where it is used.
* `main` says: in a deck of size `2^n`, every set of `ℓ` cards has at most `F(ℓ)` quads, and the
  set of cards `0, 1, ..., ℓ-1` (which lies in the deck when `ℓ <= 2^n`) has exactly `F(ℓ)` quads.
  So the maximum number of quads among `ℓ` cards is `F(ℓ)`.
-/

namespace OMA.S_arxiv_2310_09695

/-- The number of quads in the set of cards `A`: quadruples `a < b < c < d` of elements of `A`
whose bitwise XOR is zero. -/
def quads (A : Finset ℕ) : ℕ :=
  ((A ×ˢ A ×ˢ A ×ˢ A).filter (fun t : ℕ × ℕ × ℕ × ℕ =>
    t.1 < t.2.1 ∧ t.2.1 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2 ∧
      t.1 ^^^ t.2.1 ^^^ t.2.2.1 ^^^ t.2.2.2 = 0)).card

/-- `Fk k p` is the paper's `F(p)` for `p ≤ 2^k`, by induction on `k` as in Section 4.1. -/
def Fk : ℕ → ℕ → ℤ
  | 0, _ => 0
  | (k + 1), p =>
    if p ≤ 2 ^ k then Fk k p
    else Fk k (2 ^ (k + 1) - p) +
      (3 * (p.choose 3 : ℤ) - ((2 ^ (k + 1) - p : ℕ) : ℤ) * (p.choose 2 : ℤ)
        + (p : ℤ) * ((2 ^ (k + 1) - p).choose 2 : ℤ) - 3 * ((2 ^ (k + 1) - p).choose 3 : ℤ)) / 12

/-- The paper's function `F`. -/
def F (p : ℕ) : ℤ := Fk p p

/-- The maximum number of quads among `ℓ` cards of an EvenQuads deck of size `2^n` is `F(ℓ)`, and
it is attained by the cards `0, 1, ..., ℓ - 1`. -/
theorem main : ∀ n ℓ : ℕ, ℓ ≤ 2 ^ n →
    (∀ A : Finset ℕ, A ⊆ Finset.range (2 ^ n) → A.card = ℓ → (quads A : ℤ) ≤ F ℓ) ∧
    (quads (Finset.range ℓ) : ℤ) = F ℓ := by sorry

end OMA.S_arxiv_2310_09695
