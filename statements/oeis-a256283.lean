import Mathlib

namespace OMA.S_oeis_a256283

/-- Rule 3 records the visited terms and the used differences. The history
sets are represented by bitsets, with the sign of each difference stored
by the choice of bitset. Zero is reserved for the initial difference. -/
structure History where
  current : ℕ
  visited : ℕ
  downSteps : ℕ
  upSteps : ℕ

def remember (bits x : ℕ) : ℕ := bits ||| (1 <<< x)

/-- Iterate Rule 3 of A257905. In the upward case it is the reflected
value x - d that must be unused, even if x + d was already visited. -/
def next (s : History) : History :=
  let x := s.current
  let down := (List.range' 2 (x - 2)).find? fun y =>
    !(s.visited.testBit y) && !(s.downSteps.testBit (x - y))
  match down with
  | some y =>
    ⟨y, remember s.visited y, remember s.downSteps (x - y), s.upSteps⟩
  | none =>
    -- A larger index than the bitset itself is certainly unused.
    let cap := x + s.upSteps.log2 + 1
    let up := (List.range' 1 cap).find? fun d =>
      !(s.upSteps.testBit d) && (x < d || !(s.visited.testBit (x - d)))
    let d := up.getD cap
    ⟨x + d, remember s.visited (x + d), s.downSteps, remember s.upSteps d⟩

def advance : ℕ → History → History
  | 0, s => s
  | i + 1, s => next (advance i s)

def history (i : ℕ) : History := advance i ⟨0, 1, 1, 1⟩

/-- The terms of A257905 with indices shifted down by one. -/
def term (i : ℕ) : ℕ := (history i).current

/-- A256283 is conjectured to be the inverse of A257905.
Its values are shifted down by one here, just like the input to `term`. -/
theorem main : ∃ first : ℕ → ℕ, (∀ m, term (first m) = m) ∧
    ∀ i, first (term i) = i := by
  sorry

end OMA.S_oeis_a256283
