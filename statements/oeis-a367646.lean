import Mathlib

namespace OMA.S_oeis_a367646

/-- Digits from most to least significant, with zero represented by `[0]`. -/
def decimal (n : ℕ) : List ℕ :=
  if n = 0 then [0] else (Nat.digits 10 n).reverse

/-- Form a step by taking a nonempty suffix and a nonempty prefix on
the two sides of the comma. -/
def CommaStep (a b k : ℕ) : Prop :=
  ∃ i j : ℕ, i < (decimal a).length ∧ 0 < j ∧ j ≤ (decimal b).length ∧
    k = Nat.ofDigits 10 (((decimal a).drop i ++ (decimal b).take j).reverse)

noncomputable def nextTerm (a b : ℕ) (seen : Set ℕ) : ℕ := by
  classical
  let eligible := {k : ℕ | CommaStep a b k ∧ k ≤ b ∧ b - k ∉ seen}
  exact if eligible.Nonempty then b - sSup eligible
    else b + (10 * (a % 10) + (decimal b).headD 0)

/-- The surjectivity conjecture for the generalized comma recurrence.
Source: https://oeis.org/A367646 -/
theorem main :
    ∀ a : ℕ → ℕ, a 0 = 0 → a 1 = 1 →
      (∀ i : ℕ, a (i + 2) =
        nextTerm (a i) (a (i + 1)) {v | ∃ j < i + 2, a j = v}) →
      Function.Surjective a := by
  sorry

end OMA.S_oeis_a367646
