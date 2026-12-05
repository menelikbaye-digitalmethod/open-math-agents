import Mathlib
/-
# A306400: a twin prime pair around `p + q ^ 2`

Source: https://oeis.org/A306400

For `p` running through the primes of the form `6k - 1`, `a(n)` is
the first prime `q` such that `p + q ^ 2 - 1` and `p + q ^ 2 + 1` form a
twin prime pair.  The OEIS entry notes that proving this sequence
infinite would prove the twin prime conjecture, and that it is believed
that for each such `p` there are infinitely many suitable `q`.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

We state the underlying existence claim: for every prime `p` with
`p % 6 = 5` there is a prime `q` whose square shifts `p` into the
middle of a twin prime pair.  The first 29 published terms were
reproduced exactly, and the claim was checked for 5000 further primes
`p` of this form (up to `104561`), always finding such a `q`.  The body
remains `sorry` pending human review.
-/
namespace OMA.S_oeis_a306400

theorem main :
    ∀ p : ℕ, Nat.Prime p → p % 6 = 5 →
      ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (p + q ^ 2 - 1) ∧
        Nat.Prime (p + q ^ 2 + 1) := by
  sorry

end OMA.S_oeis_a306400
