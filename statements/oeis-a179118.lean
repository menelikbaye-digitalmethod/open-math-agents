import Mathlib.Init

/-!
# OEIS A179118: longest run through index 39999

Source: https://oeis.org/A179118 (OEIS Foundation, CC BY-SA 4.0).
Attribution: Dmitry Kamenetsky's comment of September 30, 2016.
Credit: @NoahWLono

The record concerns the prefix with indices 0 through 39999.
Count ordinary Collatz steps, so that an odd step sends n to 3n + 1
without combining it with the next halving. The specified hitting time
is the first visit to 1; no global termination hypothesis is assumed.
-/

namespace OMA.S_oeis_a179118

def collatzStep (x : Nat) : Nat :=
  if x % 2 = 0 then x / 2 else 3 * x + 1

def repeatCollatz : Nat → Nat → Nat
  | 0, x => x
  | k+1, x => repeatCollatz k (collatzStep x)

def hasHeight (n height : Nat) : Prop :=
  (repeatCollatz height) (2 ^ n + 1) = 1 ∧
    ∀ earlier < height, (repeatCollatz earlier) (2 ^ n + 1) ≠ 1

def isRun (start length height : Nat) : Prop :=
  0 < length ∧ start + length ≤ 40000 ∧
    ∀ offset < length, hasHeight (start + offset) (height + offset)

theorem main :
    isRun 33237 1030 244868 ∧ hasHeight 34266 245897 ∧
      ∀ start length height : Nat, isRun start length height → length ≤ 1030 := by
  sorry

end OMA.S_oeis_a179118
