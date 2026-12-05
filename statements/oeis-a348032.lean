import Mathlib.Init

/-!
# A348032. A containment question for multiply-perfect numbers

Source: https://oeis.org/A348032 and https://oeis.org/A323653.
Credit: @darad124. Both sequences are increasing, so subsequence
containment is equivalent to containment of their positive terms.
-/

namespace OMA.S_oeis_a348032

def sigma (m : Nat) : Nat :=
  (((List.range m).map Nat.succ).filter fun d => m % d == 0).sum

def multiperfect (m : Nat) : Prop := 0 < m ∧ m ∣ sigma m

def inA323653 (m : Nat) : Prop := multiperfect m ∧ multiperfect (sigma m)

def inA348032 (m : Nat) : Prop :=
  multiperfect m ∧ ¬ ∃ d : Nat, d ∣ m ∧ sigma d * d = m

theorem main : ∀ m : Nat, inA323653 m → inA348032 m := by
  sorry

end OMA.S_oeis_a348032
