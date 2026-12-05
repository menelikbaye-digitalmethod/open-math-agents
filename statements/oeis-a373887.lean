import Mathlib
/-
# A373887: arithmetic progressions of semiprimes

Source: https://oeis.org/A373887

The sequence `a(n)` is the length of the longest arithmetic progression
of semiprimes ending in the `n`-th semiprime (`A001358`).  It is
conjectured that `a(n) >= 3` for every `n >= 16`.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

We formalize that conjecture.  The rank of a semiprime is its position
in `A001358`, so the conjecture says that every semiprime of rank at
least `16` closes an arithmetic progression of three semiprimes.  An
independent computation reproduced the published values for `n` up to
`3000` and found no exception to the conjecture.  The body remains
`sorry` pending human review.
-/
namespace OMA.S_oeis_a373887

/-- `m` is a semiprime: a product of two primes. -/
def isSemiprime (m : ℕ) : Prop :=
  ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ m = p * q

/-- The number of semiprimes at most `s`, i.e. the position of `s` in
the semiprime sequence when `s` itself is a semiprime. -/
noncomputable def semiprimeRank (s : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 s).filter (fun m => isSemiprime m)).card

/-- Conjecture: every semiprime whose rank is at least `16` is the last
term of a three-term arithmetic progression of semiprimes. -/
theorem main :
    ∀ s : ℕ, isSemiprime s → 16 ≤ semiprimeRank s →
      ∃ a d : ℕ, 0 < d ∧ a + 2 * d = s ∧ isSemiprime a ∧
        isSemiprime (a + d) := by
  sorry

end OMA.S_oeis_a373887
