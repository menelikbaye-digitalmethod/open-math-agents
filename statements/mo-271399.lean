import Mathlib

/-!
# Arithmetic progressions inside non meager sets

Source: https://mathoverflow.net/questions/271399 (George, 4 June 2017)
Credit: @sobrien032

Question (MathOverflow 271399).

> More concretely, for a given $n \geq 3$, do the length-n arithmetic progression free non-meager sets live inside every non meager set?

`main` states the affirmative answer.

Conventions
* "Live inside every non meager set" means that each nonmeager set `A` contains
  some nonmeager subset `B`. Both are arbitrary subsets of the real line, with
  nonmeagerness expressed by Mathlib's `¬ IsMeagre` in the usual topology on ℝ.
* For each natural number `n ≥ 3`, a progression of length `n` has terms
  `a + i * d` for the `n` indices `i : Fin n`, interpreted in ℝ. Its starting
  point `a` is arbitrary and its common difference `d` is nonzero, so the
  terms are distinct. Either sign is allowed since reversing the order gives
  another progression with the same terms.
* The opening facts about Borel sets and the existence of nonmeager 3-term
  progression-free sets motivate the question. The final sentence specifies
  the claim, with no Borel or Baire-property hypothesis.
-/

namespace OMA.S_mo_271399

/-- Every nonmeager subset of ℝ contains a nonmeager subset free of `n`-term progressions. -/
theorem main : ∀ n : ℕ, 3 ≤ n → ∀ A : Set ℝ, ¬ IsMeagre A →
    ∃ B : Set ℝ, B ⊆ A ∧ ¬ IsMeagre B ∧
      ¬ ∃ a d : ℝ, d ≠ 0 ∧ ∀ i : Fin n, a + (i.val : ℝ) * d ∈ B := by
  sorry

end OMA.S_mo_271399
