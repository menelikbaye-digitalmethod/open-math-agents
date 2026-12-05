import Mathlib

/-!
# Lower bounds on the number of monotone-gap subsets

Source: MathOverflow question 414211 (https://mathoverflow.net/questions/414211).
There are at least a constant times n⁴ monotone four-element subsets in
every sufficiently large n-element set, for either convention on strictness.
The inequalities below give explicit binomial bounds with thresholds 7 and
79. Four-element subsets alone therefore improve the cubic lower bound.
-/

namespace OMA.S_mo_414211

open Finset

def increasing (strict : Bool) (a b : ℝ) : Prop :=
  if strict then a < b else a ≤ b

def monotoneFour (strict : Bool) (S : Finset ℝ) : Prop :=
  ∃ a b c d : ℝ, a < b ∧ b < c ∧ c < d ∧ S = {a,b,c,d} ∧
    ((increasing strict (b-a) (c-b) ∧ increasing strict (c-b) (d-c)) ∨
     (increasing strict (d-c) (c-b) ∧ increasing strict (c-b) (b-a)))

open Classical in
noncomputable def countFour (strict : Bool) (A : Finset ℝ) : ℕ :=
  ((A.powersetCard 4).filter (monotoneFour strict)).card

theorem main :
    ∀ A : Finset ℝ,
      A.card.choose 7 ≤ countFour false A * A.card.choose 3 ∧
      A.card.choose 79 ≤ countFour true A * A.card.choose 75 := by
  sorry

end OMA.S_mo_414211
