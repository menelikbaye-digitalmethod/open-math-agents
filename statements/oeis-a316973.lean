import Mathlib

/-!
# Exact tabulated occurrence counts for the sequence A316774

Source: https://oeis.org/A316973
Credit: @romechenko

The largest last-occurrence index tabulated by A316984 for the values
0 through 5000 is 126980869. Computing A316774 through that index
reproduces all 5001 counts in the b-file of A316973. Thus the conjecture
that those counts are final asks whether every subsequent term exceeds
5000.
-/

namespace OMA.S_oeis_a316973

structure FrequencyState where
  previous : ℕ
  current : ℕ
  counts : Std.HashMap ℕ ℕ

private def advance : ℕ → FrequencyState → FrequencyState
  | 0, state => state
  | n + 1, state =>
    let next := state.counts.getD state.previous 0 + state.counts.getD state.current 0
    let updated := state.counts.insert next (state.counts.getD next 0 + 1)
    advance n ⟨state.current, next, updated⟩

/-- At step `n` the pair is `(a(n), a(n+1))` and the counts include both terms. -/
def devilsSequence (n : ℕ) : ℕ :=
  let counts : Std.HashMap ℕ ℕ := (∅ : Std.HashMap ℕ ℕ).insert 0 1 |>.insert 1 1
  (advance n ⟨0, 1, counts⟩).previous

theorem main : ∀ n : ℕ, 126980869 < n → 5000 < devilsSequence n := by
  sorry

end OMA.S_oeis_a316973
