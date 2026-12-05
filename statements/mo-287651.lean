import Mathlib

/-!
# Questions about interlacing polynomials (first question)

Source: https://mathoverflow.net/questions/287651

Formalisation notes.
The question defines: if g = prod_i (x - alpha_i) and f = prod_i (x - beta_i) are two real-rooted
polynomials of degree n, then g interlaces f if
beta_1 <= alpha_1 <= beta_2 <= alpha_2 <= ... <= beta_n <= alpha_n,
and a set {f_1, ..., f_k} of real-rooted polynomials of degree n has a common interlacing g
(another real-rooted polynomial of degree n) if g interlaces each f_i.
The first question asks: if any two polynomials of a finite set of real-rooted polynomials of the
same degree have a common interlacing, does the whole set have a common interlacing?
We state the answer yes.

* A real-rooted polynomial p of degree n is written p = C c * prod_{i : Fin n} (X - C (r i)) with
  c nonzero and r : Fin n -> R monotone, i.e. r lists the roots of p in increasing order, with
  multiplicity (`RootList n p r`). The question writes monic products; interlacing depends only on
  the roots, so any nonzero leading coefficient is allowed.
* `Interlaces n g f` is the question's definition with alpha, beta indexed from 0: beta i <= alpha i
  for every i, and alpha i <= beta (i + 1) whenever i + 1 < n. The chain forces both root lists to
  be sorted, so asking them to be monotone only fixes the order in which the roots are listed.
* The finite set is a family f : Fin k -> R[X]; every member is real-rooted of degree n, and every
  two members with distinct indices have a common interlacing.
* The second question asks whether Lemma 4.2 of arXiv 1304.4132 survives under the pairwise
  hypothesis, assuming the answer to the first question is no. Since the answer to the first
  question is yes, the second one is moot and is left out.
-/

namespace OMA.S_mo_287651

open Polynomial

/-- `p` is a real-rooted polynomial of degree `n` whose roots, in increasing order and with
multiplicity, are `r 0 ≤ r 1 ≤ ... ≤ r (n - 1)`. -/
def RootList (n : ℕ) (p : ℝ[X]) (r : Fin n → ℝ) : Prop :=
  Monotone r ∧ ∃ c : ℝ, c ≠ 0 ∧ p = C c * ∏ i, (X - C (r i))

/-- `g` interlaces `f`: `β 0 ≤ α 0 ≤ β 1 ≤ α 1 ≤ ... ≤ β (n - 1) ≤ α (n - 1)`, where `α` and `β`
are the sorted roots of `g` and `f`. -/
def Interlaces (n : ℕ) (g f : ℝ[X]) : Prop :=
  ∃ α β : Fin n → ℝ, RootList n g α ∧ RootList n f β ∧
    (∀ i, β i ≤ α i) ∧ (∀ i j : Fin n, j.val = i.val + 1 → α i ≤ β j)

theorem main : ∀ (n k : ℕ) (f : Fin k → ℝ[X]),
    (∀ j, ∃ r : Fin n → ℝ, RootList n (f j) r) →
    (∀ p q, p ≠ q → ∃ g, Interlaces n g (f p) ∧ Interlaces n g (f q)) →
    ∃ g, ∀ j, Interlaces n g (f j) := by
  sorry

end OMA.S_mo_287651
