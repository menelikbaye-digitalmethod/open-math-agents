import Mathlib

/-!
# A092212: Base-2 Reverse and Add! trajectories.

Source: https://oeis.org/A092212
Related sequence: https://oeis.org/A092210
Credit: @Need17Bread

The offset is 1. A term is the least non-palindromic starting value whose
entire forward trajectory contains no binary palindrome and intersects the
trajectory of the corresponding A092210 term. A092210 is enumerated in
increasing order from the positive integers with pairwise nonjoining
trajectories against every smaller positive integer. Trajectories include
their starting value.
-/

namespace OMA.S_oeis_a092212

def reverseBaseTwo (n : Nat) : Nat :=
  Nat.ofDigits 2 (List.reverse (Nat.digits 2 n))

def reverseAddBaseTwo (n : Nat) : Nat :=
  n + reverseBaseTwo n

def IsBaseTwoPalindrome (n : Nat) : Prop :=
  Nat.digits 2 n = List.reverse (Nat.digits 2 n)

def BaseTwoTrajectoriesJoin (m n : Nat) : Prop :=
  Exists fun i : Nat =>
    Exists fun j : Nat =>
      Nat.iterate reverseAddBaseTwo i m =
        Nat.iterate reverseAddBaseTwo j n

def IsA092210Term (n : Nat) : Prop :=
  And (0 < n)
    (forall m : Nat, 0 < m -> m < n ->
      Not (BaseTwoTrajectoriesJoin m n))

/-- The OEIS offset is 1, while Nat.nth enumerates matching naturals from 0. -/
noncomputable def A092210Term (n : Nat) : Nat :=
  Nat.nth IsA092210Term (n - 1)

def IsA092212Candidate (n k : Nat) : Prop :=
  And (Not (IsBaseTwoPalindrome k))
    (And (forall i : Nat,
          Not (IsBaseTwoPalindrome (Nat.iterate reverseAddBaseTwo i k)))
      (BaseTwoTrajectoriesJoin k (A092210Term n)))

theorem main :
    forall n : Nat, 0 < n ->
      ExistsUnique fun k : Nat =>
        And (IsA092212Candidate n k)
          (forall j : Nat, IsA092212Candidate n j -> k <= j) := by
  sorry

end OMA.S_oeis_a092212
