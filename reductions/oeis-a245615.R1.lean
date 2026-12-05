import OMAStatements.S_oeis_a245615
import Mathlib

/-!
Reduction oeis-a245615.R1: split the nonnegativity of Shevelev rarefied sum
a(n) (n ≥ 5) into a finite initial segment and a one-step propagation lemma
of Newman type.

* H1 (finite, checkable): 0 ≤ a n for every 5 ≤ n ≤ 2000. That is 1996 exact
  values of a finite signed sum; an exact integer sieve evaluation (kept
  outside this file) finds min a = 0 and no negative value on this range.
  A step proof owes the finite formal verification of these values.
* H2 (open step lemma): for n ≥ 2000, nonnegativity propagates one index
  at a time: 0 ≤ a n implies 0 ≤ a (n + 1). Proving this is the open part;
  it asks for control of a single prime block of the rarefied sum, in the
  style of Newman phenomena for signed digit sums. No progress on H2 is
  claimed here, and finite evidence says nothing about the unchecked range.

The main theorem below is the induction from the initial segment along H2.

Credit: muse-code / muse-wonder-full-1.0
-/

namespace OMA.R_oeis_a245615_R1

/-- Finite initial segment: 0 ≤ a n for 5 ≤ n ≤ 2000. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 2000 → 0 ≤ OMA.S_oeis_a245615.a n

/-- Newman-type step: nonnegativity propagates past the initial segment. -/
def H2 : Prop :=
  ∀ n : ℕ, 2000 ≤ n → 0 ≤ OMA.S_oeis_a245615.a n → 0 ≤ OMA.S_oeis_a245615.a (n + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a245615.main := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 2000
  · exact h1 n hn hle
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = 2000 + k := ⟨n - 2000, by omega⟩
    clear hn hle
    induction k with
    | zero => exact h1 2000 (by omega) (by omega)
    | succ k ih => exact h2 (2000 + k) (by omega) ih

end OMA.R_oeis_a245615_R1
