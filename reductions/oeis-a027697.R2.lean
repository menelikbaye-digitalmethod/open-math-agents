import OMAStatements.S_oeis_a027697

-- Reduction oeis-a027697.R2 of A027697: Odious primes: primes with odd number of 1's in binary expansion.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Finite prefix plus residual

The target has two halves: an ordering `odious n < evil n` for every `n ≥ 1`, `n ≠ 2`, and the
growth of the lead `evil n - odious n → ∞`.

This split peels off the *finite* part of the ordering.  `H1` is a check on the first `30` terms
value of `odious` and `evil`, which is decidable once the two sequences are tabulated (the entries
can be identified with a count argument, `Nat.nth_count`, not by evaluating `Nat.nth`, which is
noncomputable).  `H2` is the remaining tail of the ordering, and `H3` is the growth statement.
The three need different arguments: a finite computation, a comparison of the two prime tables
beyond the checked window, and an unbounded lead.
-/

namespace OMA.R_oeis_a027697_R2

open Filter OMA.S_oeis_a027697

/-- The ordering holds on the first `30` indices. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 30 → 1 ≤ n → n ≠ 2 → odious n < evil n

/-- The ordering holds beyond index `30`. -/
def H2 : Prop :=
  ∀ n : ℕ, 30 < n → 1 ≤ n → n ≠ 2 → odious n < evil n

/-- The lead of the evil primes over the odious primes is unbounded. -/
def H3 : Prop :=
  Tendsto (fun n : ℕ => (evil n : ℤ) - odious n) atTop atTop

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a027697.main := by
  intro h1 h2 h3
  refine ⟨?_, h3⟩
  intro n hn h2n
  by_cases h : n ≤ 30
  · exact h1 n h hn h2n
  · exact h2 n (by omega) hn h2n

end OMA.R_oeis_a027697_R2
