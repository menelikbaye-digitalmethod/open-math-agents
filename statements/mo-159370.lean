import Mathlib

/-!
# Complete classification of complexity classes / infinite approaching sequences

Source: https://mathoverflow.net/questions/159370

Question (quoted): "consider the collection of all infinite approaching integer sequences,
let me denote any sequence $a_n$ by a single letter $A$, define $A \le B$ if
$O(A) \le O(B)$, then we get an ordered set of equivalence classes of sequences.
The question is: how does this set look like? A dictionary ordered version of some
power of $R$?"

Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

Reading choices:
* "infinite approaching integer sequences" are sequences `a : ℕ → ℕ` with `a n → ∞`.
* `A ≤ B` iff `O(A) ≤ O(B)`, i.e. `A = O(B)` as `n → ∞` (big-O over `atTop`, values cast to `ℝ`).
* "a dictionary ordered version of some power of R" is read as the lexicographic product
  `Lex (ι → ℝ)` over a well-ordered index type `ι` (the setting where the dictionary order on
  `ℝ^ι` is a linear order); `ι = Fin k` covers the finite powers `ℝ^k`.
* "the ordered set of equivalence classes looks like" it is stated without forming the
  quotient: a surjection `φ` from sequences onto `ℝ^ι` that reflects and preserves the
  preorder is exactly an order isomorphism of the quotient poset with `ℝ^ι`.
* The reading of "power" as "power set" (used in the MO answer) is not formalized; it is
  excluded on cardinality grounds (there are at most `𝔠` classes, while `2^𝔠 > 𝔠`).
-/

open Filter Asymptotics

namespace OMA.S_mo_159370

/-- Integer (natural-number) sequences tending to infinity. -/
def Seq : Type := {a : ℕ → ℕ // Tendsto a atTop atTop}

/-- The asker's order: `A ≤ B` iff `O(A) ≤ O(B)`, i.e. `A = O(B)`. -/
def leO (a b : Seq) : Prop :=
  (fun n => (a.1 n : ℝ)) =O[atTop] (fun n => (b.1 n : ℝ))

/-- The asker's guess: the poset of `O`-classes of sequences is order-isomorphic to a
lexicographically (dictionary) ordered power `ℝ^ι` for some well-ordered index type `ι`. -/
theorem main : ∃ (ι : Type) (_ : LinearOrder ι) (_ : WellFoundedLT ι) (φ : Seq → Lex (ι → ℝ)),
    Function.Surjective φ ∧ ∀ a b, (leO a b ↔ φ a ≤ φ b) := by sorry

end OMA.S_mo_159370
