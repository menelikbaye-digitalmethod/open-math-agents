import Mathlib

/-!
# A358798: Nontermination of the greedy prime sequence implies Goldbach

Source: https://oeis.org/A358798

The sequence begins with 2 and 3. Each step uses the least even number at least 4
missing from the sums of two terms and appends the least prime that makes this sum
available. The entry states that nontermination would prove Goldbach's conjecture.

Formalization notes

* The sequence starts at index 1. Stage `n` has `n+2` terms and appends term `n+3`.
* Both indices in a sum may coincide. Since the target was missing before the step,
  a new representation uses the appended prime twice or uses it with an old term.
* A nonterminating sequence is a function on the natural numbers satisfying the
  two seeds and both least-element rules at every stage.
* Goldbach's conjecture is stated for every even natural number at least 4.
* A bounded computation of the greedy rule checked the displayed initial terms,
  including the use of `541 + 541` at step 106.
-/

namespace OMA.S_oeis_a358798

/-- The first `n` terms already represent `e` as a sum of two terms. -/
def Covered (a : ℕ → ℕ) (n e : ℕ) : Prop :=
  ∃ i j : ℕ, 1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n ∧ a i + a j = e

/-- The even numbers in the Goldbach range missing from the prefix sums. -/
def missing (a : ℕ → ℕ) (n : ℕ) : Set ℕ :=
  {e | 4 ≤ e ∧ Even e ∧ ¬ Covered a n e}

/-- Appending the prime `p` introduces a representation of the missing sum `e`. -/
def CanAppend (a : ℕ → ℕ) (n e p : ℕ) : Prop :=
  p.Prime ∧ (p + p = e ∨ ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ a i + p = e)

/-- An infinite run obeying the greedy rules of A358798. -/
def Runs (a : ℕ → ℕ) : Prop :=
  a 1 = 2 ∧ a 2 = 3 ∧ ∀ n : ℕ, ∃ e : ℕ,
    IsLeast (missing a (n + 2)) e ∧
    IsLeast {p | CanAppend a (n + 2) e p} (a (n + 3))

theorem main :
    (∃ a : ℕ → ℕ, Runs a) →
    ∀ e : ℕ, 4 ≤ e → Even e → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = e := by
  sorry

end OMA.S_oeis_a358798
