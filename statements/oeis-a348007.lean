import Mathlib

/-!
# A348007: Starting value of the longest run of halving steps in the trajectory from n to 1 in the Collatz map (or 3x+1 problem), or -1 if no such trajectory exists.

Source: https://oeis.org/A348007
Credit: @sobrien032

Definition (Paolo Xausa, 2021, OEIS revision 30): apply the ordinary Collatz map
to positive integers, using x/2 at even x and 3x+1 at odd x. Count the initial
value n at step zero and end the trajectory at its first visit to 1. A halving
run has positive length and consists of consecutive steps taken at even values,
with the last step allowed to land on 1. Choose the longest such run and take
the greatest starting value among ties. For example, the length-four runs from
112 and 16 in the trajectory of 37 give a(37) = 112. Use the integer -1 when
the trajectory never reaches 1.

The OEIS offset 2,1 indexes the first term at n = 2, with a(2) = 2. The second
offset component gives the position of the first term of absolute value greater
than 1. The Lean definition is total, with a(0) = -1 and a(1) = 0 outside the
sequence's indexed range. The zero defaults for empty maxima apply to the
zero-step path from 1, and firstHit has fallback zero when there is no hit.

The conjecture:
"If the Collatz conjecture (i.e., all trajectories reach 1) is true then, except for n = 2, 4 and 8, a(n) mod 16 = 0, since all trajectories contain (at least) 4 consecutive halvings."

The Collatz hypothesis ranges over all positive starting values. Both the
divisibility assertion and the four-halving reason range over n ≥ 2 other than
2, 4 and 8. Four steps may be part of a longer run. The entry separately lists
the formulas a(2^k) = 2^k for k ≥ 1 and a(n) mod 2^A347409(n) = 0.
-/

namespace OMA.S_oeis_a348007

/-- The ordinary, unaccelerated Collatz step. -/
def step (x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else 3 * x + 1

/-- The value after i steps from n. -/
def orbit (n i : ℕ) : ℕ := step^[i] n

/-- The trajectory from n reaches 1 at some step. -/
def ReachesOne (n : ℕ) : Prop := ∃ i, orbit n i = 1

/-- The Collatz conjecture for positive starting values. -/
def Collatz : Prop := ∀ n : ℕ, 0 < n → ReachesOne n

open Classical in
/-- Index of the first visit to 1, with a default of zero if there is no visit. -/
noncomputable def firstHit (n : ℕ) : ℕ :=
  if h : ReachesOne n then Nat.find h else 0

/-- A run of k successive halvings from index i, within the path ending at t. -/
def HalvingRun (n t i k : ℕ) : Prop :=
  0 < k ∧ i + k ≤ t ∧ ∀ j < k, orbit n (i + j) % 2 = 0

open Classical in
/-- Candidate pairs of starting index and run length on the path ending at t. -/
noncomputable def runs (n t : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range t).product (Finset.range (t + 1))).filter
    (fun p => HalvingRun n t p.1 p.2)

/-- Maximum run length, with zero as the empty maximum. -/
noncomputable def longest (n t : ℕ) : ℕ :=
  (runs n t).sup Prod.snd

/-- Greatest starting value among the runs of maximum length. -/
noncomputable def bestStart (n t : ℕ) : ℕ :=
  ((runs n t).filter (fun p => p.2 = longest n t)).sup (fun p => orbit n p.1)

open Classical in
/-- A348007(n) at the OEIS index n. -/
noncomputable def a (n : ℕ) : ℤ :=
  if ReachesOne n then (bestStart n (firstHit n) : ℤ) else -1

/-- The modulus-16 assertion and its four-halving justification. -/
theorem main : Collatz → ∀ n : ℕ, 2 ≤ n → n ≠ 2 → n ≠ 4 → n ≠ 8 →
    a n % 16 = 0 ∧ ∃ i, HalvingRun n (firstHit n) i 4 := by
  sorry

end OMA.S_oeis_a348007
