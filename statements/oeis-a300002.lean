import Mathlib

/-!
# A300002: Lexicographically earliest sequence avoiding k+2 points on any degree-k polynomial

Source: https://oeis.org/A300002
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Drafted in an earlier generic agent run; audited against the source statement before submission.

Title: A300002: Lexicographically earliest sequence of positive integers such that no k+2
points fall on any polynomial of degree k.

Statement:
Conjecture: This sequence is a permutation of the natural numbers (positive integers).

Conventions:
- Sequences are 0-indexed (`a : ℕ → ℕ`) of positive integers (`∀ n, 1 ≤ a n`).
- Points are `(n, a n)` in `ℚ × ℚ`, and polynomials are over `ℚ` of degree at most `k`.
- Taking `k = 0` ensures all terms are distinct (injectivity).
-/

namespace OMA.S_oeis_a300002

/-- No `k + 2` distinct points `(i, a i)` lie on a polynomial of degree at most `k`. -/
def NoPolyCollision (a : ℕ → ℕ) : Prop :=
  ∀ (k : ℕ) (P : Polynomial ℚ) (S : Finset ℕ),
    P.natDegree ≤ k → S.card = k + 2 → ¬ ∀ i ∈ S, P.eval (i : ℚ) = (a i : ℚ)

/-- `a` is the lexicographically earliest sequence of positive integers satisfying
`NoPolyCollision`. -/
def IsLexEarliest (a : ℕ → ℕ) : Prop :=
  (∀ n : ℕ, 1 ≤ a n) ∧
  NoPolyCollision a ∧
  ∀ n m : ℕ, 1 ≤ m → m < a n →
    ∃ (k : ℕ) (P : Polynomial ℚ) (S : Finset ℕ),
      P.natDegree ≤ k ∧ S.card = k + 1 ∧ (∀ i ∈ S, i < n) ∧
      P.eval (n : ℚ) = (m : ℚ) ∧ ∀ i ∈ S, P.eval (i : ℚ) = (a i : ℚ)

theorem main :
    ∀ a : ℕ → ℕ, IsLexEarliest a →
      Function.Injective a ∧ ∀ y : ℕ, 1 ≤ y → ∃ n : ℕ, a n = y := by
  sorry

end OMA.S_oeis_a300002
