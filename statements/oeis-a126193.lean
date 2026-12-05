import Mathlib

/-!
# A126193: Twin primes linked by quadratic and quartic forms.

Source: https://oeis.org/A126193
Credit: @Need17Bread

The offset is 1. We read the listed sequence as the increasing enumeration
of all p satisfying the entry's description. The parameter s is nonnegative,
so Nat is the natural type for k, s, p, and q.
-/

namespace OMA.S_oeis_a126193

def IsLesserTwinPrime (p : Nat) : Prop :=
  And (Nat.Prime p) (Nat.Prime (p + 2))

def IsA126193Term (p : Nat) : Prop :=
  Exists fun k : Nat =>
    Exists fun s : Nat =>
      And (p = k ^ 2 + s)
        (And (IsLesserTwinPrime p)
          (And (p < k ^ 4 + s)
            (IsLesserTwinPrime (k ^ 4 + s))))

theorem main :
    forall n : Nat, 0 < n ->
      IsA126193Term (Nat.nth IsA126193Term (n - 1)) := by
  sorry

end OMA.S_oeis_a126193
