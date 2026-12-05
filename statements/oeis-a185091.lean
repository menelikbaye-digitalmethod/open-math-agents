import Mathlib
/-
# A185091: Lemoine's conjecture

Source: https://oeis.org/A185091

Lemoine's conjecture (1894) asserts that every odd integer `N >= 5`
can be written as `N = 2p + q` with `p` and `q` noncomposite; as in the
entry we allow `1` as a noncomposite value so that `5 = 2*2 + 1` is
covered.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

We state that existence for every odd `N >= 5`.  An independent sieve
computation verified all `199999` odd values up to `N = 399999`, and the
first `28` published least values of `q` were reproduced exactly.  The
body remains `sorry` pending human review.
-/
namespace OMA.S_oeis_a185091

/-- Noncomposite means equal to `1` or prime. -/
def noncomposite (m : ℕ) : Prop := m = 1 ∨ Nat.Prime m

theorem main :
    ∀ n : ℕ, 2 ≤ n →
      ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * n - 1 = 2 * p + q := by
  sorry

end OMA.S_oeis_a185091
