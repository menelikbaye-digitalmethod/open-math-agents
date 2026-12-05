import Mathlib

/-!
# A259614: Numbers congruent to {17,29} mod 36.

Source: https://oeis.org/A259614
Credit: @sobrien032

"If the Collatz conjecture is true (i.e., all C terminate at 1), then all C(T) contain T(z) after
which all subsequent odd terms decrease and are congruent to {1,5} mod 12 that are not congruent
to {17,29} mod 36. The first few T(z) are {17, 53, 341, 1109, 1205, ...}. So, for example,
the trajectory of odd terms in C with initial term 950 is [475, 713, 535, 803, 1205, 113, 85, 1],
where T(1) = 713 and T(2) = T(z) = 1205. In this example, P2 = 803 because 803 == 11 mod 24."

Bob Selcoe's sequence has OEIS offset 1,1. Its first term is 17, and its membership predicate
`isT` tests for the two given residues modulo 36. The sequence order is increasing numerical
order. A Collatz trajectory C starts at a positive integer, halves even terms and sends odd
terms to 3n+1. If it reaches 1, it stops at the first 1 and includes that term. The hypothesis
says that every positive start reaches 1.

Step indices start at zero. C(T) consists of trajectories with at least one term in T. The
notation T(i) instead counts those occurrences from 1, in trajectory order, and T(z) is the
last one. Subsequent odd terms are strictly after that occurrence and form a strictly decreasing
list. The five displayed values are the smallest distinct possible values of T(z), expressed by
classifying every value through 1205 inclusive. In the example P2 is the immediately preceding
odd term of the indicated hit and has one of the source's second-type residues, 11 or 19 modulo 24.

The earlier claims about trajectories without T and the general preimage residue patterns for
T(i), i ≥ 2, lie outside the quoted board conjecture.
-/

namespace OMA.S_oeis_a259614

/-- Membership in A259614. -/
def isT (n : ℕ) : Bool :=
  n % 36 == 17 || n % 36 == 29

/-- One ordinary Collatz step. -/
def collatzStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- The value after `i` steps from `n`, with `n` at step zero. -/
def orbit (n : ℕ) : ℕ → ℕ
  | 0 => n
  | i + 1 => collatzStep (orbit n i)

/-- The standard Collatz conjecture for positive starts. -/
def Collatz : Prop :=
  ∀ n : ℕ, 0 < n → ∃ stop, orbit n stop = 1

/-- The trajectory ends at its first visit to 1. -/
def FirstOne (n stop : ℕ) : Prop :=
  orbit n stop = 1 ∧ ∀ i : Fin stop, orbit n i ≠ 1

/-- The final occurrence of T is at step `i` of the trajectory ending at `stop`. -/
def LastHit (n stop i : ℕ) : Prop :=
  i ≤ stop ∧ isT (orbit n i) ∧ ∀ j, i < j → j ≤ stop → ¬ isT (orbit n j)

/-- A value that occurs as T(z) for some positive start. -/
def PossibleLast (t : ℕ) : Prop :=
  ∃ n stop i, 0 < n ∧ FirstOne n stop ∧ LastHit n stop i ∧ orbit n i = t

/-- The odd terms of C in their original order, through the final 1. -/
def oddTrajectory (n stop : ℕ) : List ℕ :=
  ((List.range (stop + 1)).map (orbit n)).filter (fun t => t % 2 == 1)

/-- A second-type odd preimage precedes its hit in the odd trajectory. -/
def SecondTypePreimage (odds : List ℕ) (preimage hit : ℕ) : Prop :=
  (preimage % 24 = 11 ∨ preimage % 24 = 19) ∧
    ∃ i : ℕ, odds[i]? = some preimage ∧ odds[i + 1]? = some hit

theorem main :
    Collatz →
      (∀ n : ℕ, 0 < n → ∀ stop, FirstOne n stop →
        (∃ i, i ≤ stop ∧ isT (orbit n i)) →
        ∃ z, LastHit n stop z ∧
          (∀ i, z < i → i ≤ stop → (orbit n i) % 2 = 1 →
            ((orbit n i) % 12 = 1 ∨ (orbit n i) % 12 = 5) ∧ ¬ isT (orbit n i)) ∧
          (∀ i j, z < i → i < j → j ≤ stop → (orbit n i) % 2 = 1 →
            (orbit n j) % 2 = 1 → orbit n j < orbit n i)) ∧
      (∀ t : ℕ, t ≤ 1205 → (PossibleLast t ↔ t ∈ [17, 53, 341, 1109, 1205])) ∧
      (∃ stop, FirstOne 950 stop ∧
        oddTrajectory 950 stop = [475, 713, 535, 803, 1205, 113, 85, 1] ∧
        (oddTrajectory 950 stop).filter isT = [713, 1205] ∧
        803 % 24 = 11 ∧ SecondTypePreimage (oddTrajectory 950 stop) 803 1205) := by
  sorry

end OMA.S_oeis_a259614
