import Mathlib

/-!
# A277623: Occurrence of admissible odd terms

Sources: https://oeis.org/A277623 and https://oeis.org/A277694
-/

namespace OMA.S_oeis_a277623

/-- When `need` is zero an odd entry is due. Otherwise an even entry is due.
The same rule is used for whole terms and for individual digits. -/
def consume (need entry : ℕ) : Option ℕ :=
  if need = 0 then
    if Odd entry then some entry else none
  else if Even entry then some (need - 1) else none

def consumeDigits (need n : ℕ) : Option ℕ :=
  (Nat.digits 10 n).reverse.foldl (fun state digit => state.bind (consume · digit)) (some need)

structure Prefix where
  used : Finset ℕ
  evenTermsDue : ℕ
  evenDigitsDue : ℕ

/-- The state after the first `n + 1` terms of the greedy sequence. -/
noncomputable def greedyState : ℕ → Prefix
  | 0 => ⟨{1}, 1, 1⟩
  | n + 1 =>
    let current := greedyState n
    let next := sInf {k : ℕ | 0 < k ∧ k ∉ current.used ∧
      (consume current.evenTermsDue k).isSome = true ∧
      (consumeDigits current.evenDigitsDue k).isSome = true}
    { used := insert next current.used
      evenTermsDue := (consume current.evenTermsDue next).getD 0
      evenDigitsDue := (consumeDigits current.evenDigitsDue next).getD 0 }

/-- Every odd integer whose digits fit at least one possible incoming digit
state eventually occurs. The digit state can be any count from zero to nine. -/
theorem main :
    ∀ k : ℕ, Odd k →
      (∃ need : ℕ, need ≤ 9 ∧ (consumeDigits need k).isSome = true) →
      ∃ n : ℕ, k ∈ (greedyState n).used := by
  sorry

end OMA.S_oeis_a277623
