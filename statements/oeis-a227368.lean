import Mathlib

/-!
# A227368: Index k where A227183(k) first takes the value n

Source: https://oeis.org/A227368
Credit: @marcusbuffett

Conjecture recorded in A227368: A000267(n) seems to give the binary width of a(n+1).

The definitions below follow the companion entry https://oeis.org/A000267, where the same
conjecture is recorded.

Source: https://oeis.org/A000267

Antti Karttunen's conjecture concerns the binary length (A070939) of the
least code in A227368 for a partition of size `n + 1`. The partition-size
decoder is defined by A227183.
-/

namespace OMA.S_oeis_a227368

/-- Read runs from the low bits upward, then sum the partial sums of the
run lengths after decrementing each run length beyond the first. -/
def partitionWeight (code : ℕ) : ℕ :=
  if code = 0 then 0 else
    let bits := (List.range (code.log2 + 1)).map code.testBit
    match (bits.splitBy (· == ·)).map List.length with
    | [] => 0
    | first :: rest => (rest.scanl (fun part run => part + (run - 1)) first).sum

theorem main : ∀ n : ℕ,
    ∃ code : ℕ, partitionWeight code = n + 1 ∧
      (∀ k < code, partitionWeight k ≠ n + 1) ∧
      code.log2 + 1 = Nat.sqrt (4 * n + 1) := by
  sorry

end OMA.S_oeis_a227368
