import Mathlib

/-!
# An integer decomposing into four particular Pythagorean triplets

Source: https://mathoverflow.net/questions/375295
Credit: @jarrettbranch

The question: *I'm looking for a non-zero integer, say c which is written as
c^2 = a_1^2+b_1^2 = a_2^2+b_2^2 = a_3^2+b_3^2 = a_4^2+b_4^2 (the couples (a_i,b_i) being ordered in
ascending order, distinct and of strictly positive integers) and where couples verify two
equalities. Let us assume a_1b_1 ≤ a_2b_2 ≤ a_3b_3 ≤ a_4b_4. The equalities are:
a_1b_1 = a_3b_3 - a_2b_2, a_4b_4 = a_3b_3 + a_2b_2.* (The asker found no solution with `c^2` having
exactly four such decompositions up to `2·10^6`.)

Conventions:
* `c` is taken positive (only `c^2` matters). Each couple is "in ascending order", `a_i < b_i` (they
  cannot be equal, since `2 a^2` is not a square), with `a_i > 0`, and the four couples are pairwise
  distinct.
* The question asks whether such a `c` exists. `main` states existence. A disproof (the
  negation) would show that none exists.
-/

namespace OMA.S_mo_375295

/-- `(a, b)` is an ascending couple of positive integers with `a^2 + b^2 = c^2`. -/
def IsCouple (c a b : ℕ) : Prop := 0 < a ∧ a < b ∧ a ^ 2 + b ^ 2 = c ^ 2

/-- The question of mo-375295, stated as existence: some `c` has four distinct couples satisfying
the ordering and the two equalities. -/
theorem main : ∃ c a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℕ, 0 < c ∧
    IsCouple c a₁ b₁ ∧ IsCouple c a₂ b₂ ∧ IsCouple c a₃ b₃ ∧ IsCouple c a₄ b₄ ∧
    [(a₁, b₁), (a₂, b₂), (a₃, b₃), (a₄, b₄)].Nodup ∧
    a₁ * b₁ ≤ a₂ * b₂ ∧ a₂ * b₂ ≤ a₃ * b₃ ∧ a₃ * b₃ ≤ a₄ * b₄ ∧
    a₁ * b₁ + a₂ * b₂ = a₃ * b₃ ∧ a₄ * b₄ = a₃ * b₃ + a₂ * b₂ := by
  sorry

end OMA.S_mo_375295
