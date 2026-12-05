import Mathlib

/-!
# A268495: "Late birds" (a(n)<a(k) for all k>n) in A268630 (= a(n)^2+a(n+1) is prime).

Source: https://oeis.org/A268495
Credit: @sobrien032

Conjecture (M. F. Hasler, 2016):
"Assuming that A268630 is a permutation of the nonnegative integers N (as conjectured),
the characterization given in the name is equivalent to say that a(n) equals the least
number not occurring earlier. The sequence defined that way is finite if and only if
A268630 is not a permutation of N."

A268630 (Eric Angelini and M. F. Hasler, 2016; OEIS offset line 0,2) is the
lexicographically earliest duplicate-free sequence of nonnegative integers satisfying the
stated prime condition.
Its term at index 0 is 0. At each step, choose the least previously unused natural
number whose sum with the square of the current term is prime. A sufficiently large
prime gives an eligible successor outside the finite set of used terms, so each greedy
choice extends to an infinite sequence. In the code, `sInf` is the minimum of each
nonempty candidate set. `earlier n` contains precisely the terms at indices strictly below
`n`, and `mex n` is the least nonnegative integer absent from that finite prefix.

A268495 (OEIS offset line 0,3) lists the values of A268630 at the selected source positions,
in increasing order of source position, starting with 0 at output index 0. The variable
`n` in `main` is a source index: the title compares the value at `n` with the values at
all source indices `k > n`. The alternative rule retains the value when it equals `mex n`.
Each source value occurs at most once, so finiteness of the alternative list is finiteness
of its set of values, without assuming that the list has a term at every output index.
The secondary offsets 2 and 3 count from 1 to the first term greater than 1 in each entry.

A permutation of the nonnegative integers means a bijection `ℕ → ℕ`. Bijectivity is the
hypothesis of the first assertion and its negation is one side of the second assertion.
The separate conjecture that A268630 actually is a permutation is outside this statement.
-/

namespace OMA.S_oeis_a268495

/-- The current A268630 term and the finite set of terms strictly before it. -/
noncomputable def greedyState : ℕ → ℕ × Finset ℕ
  | 0 => (0, ∅)
  | n + 1 =>
    let state := greedyState n
    let used := insert state.1 state.2
    (sInf {m : ℕ | m ∉ used ∧ (state.1 ^ 2 + m).Prime}, used)

/-- The term of A268630 at source index `n`. -/
noncomputable def a268630 (n : ℕ) : ℕ := (greedyState n).1

/-- The values at source indices strictly below `n`. -/
noncomputable def earlier (n : ℕ) : Finset ℕ := (greedyState n).2

/-- The least nonnegative integer absent from the earlier source terms. -/
noncomputable def mex (n : ℕ) : ℕ := sInf {m : ℕ | m ∉ earlier n}

/-- The name's criterion for a late bird at source index `n`. -/
def LateBird (n : ℕ) : Prop := ∀ k : ℕ, n < k → a268630 n < a268630 k

/-- The values selected by the alternative least-unused-value rule. -/
def mexValues : Set ℕ := a268630 '' {n : ℕ | a268630 n = mex n}

/-- The conditional agreement of the rules and the finiteness criterion for the alternative. -/
theorem main :
    (Function.Bijective a268630 → ∀ n : ℕ, LateBird n ↔ a268630 n = mex n) ∧
    (mexValues.Finite ↔ ¬ Function.Bijective a268630) := by
  sorry

end OMA.S_oeis_a268495
