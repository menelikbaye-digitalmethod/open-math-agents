import Mathlib

/-!
# A365436: a(2^k) = 2^k for all k >= 0. let 2^r be the smallest power of 2 which exceeds n, then a(n) = the least novel m*a(k), where k = 2^r-n, and m is not a prior term.

Source: https://oeis.org/A365436
Credit: @sobrien032

Definition (David James Sycamore, 2023). The offset line is `1,2`. The first
term is `a(1) = 1`, and the second term is the first with magnitude greater
than one. For every natural exponent `k`, set `a(2^k) = 2^k`. At any other positive index `n`, take the least power
of two strictly greater than `n`, namely `2^(Nat.log2 n + 1)`. Subtract
`n` from that power to obtain the earlier positive index `k`. The value
`a(n)` is `m * a(k)` for the least positive `m` for which both `m` and
`m * a(k)` are absent from the terms at indices `1, ..., n-1`. Choosing
the least multiplier also chooses the least eligible product because
`a(k)` is positive. The least-element operator on naturals returns zero
on an empty set. Admissible multipliers exist at every such index, since
a multiplier above all earlier values has a product above them too.
The value `a(0) = 0` extends the function to naturals and is excluded
from the recursion's novelty test and from the conjecture.

The entry also comments on block sizes and common multipliers.
The conjecture is "Conjectured to be a permutation of the positive integers."
Here `Set.BijOn` says that every positive index has a positive value and
that every positive integer occurs at exactly one positive index.
-/

namespace OMA.S_oeis_a365436

/-- A value is absent from the prefix at positive indices. -/
def unused {n : ℕ} (prev : Fin n → ℕ) (t : ℕ) : Prop :=
  ∀ i : Fin n, 0 < i.val → prev i ≠ t

/-- The positive multipliers permitted for a given earlier factor. -/
def admissible {n : ℕ} (prev : Fin n → ℕ) (factor m : ℕ) : Prop :=
  0 < m ∧ unused prev m ∧ unused prev (m * factor)

/-- The least admissible multiplier. -/
noncomputable def multiplier {n : ℕ} (prev : Fin n → ℕ) (factor : ℕ) : ℕ :=
  sInf {m | admissible prev factor m}

/-- The least power of two strictly above an index. -/
def blockEnd (n : ℕ) : ℕ := 2 ^ (n.log2 + 1)

/-- One step of the recursion, using only terms at strictly smaller indices. -/
noncomputable def nextTerm (n : ℕ) (prev : Fin n → ℕ) : ℕ :=
  if hn : n = 0 then 0
  else if hp : n = 2 ^ n.log2 then n
  else
    let k := blockEnd n - n
    have hk : k < n := by
      have hl := Nat.log2_self_le hn
      unfold k blockEnd
      rw [pow_succ]
      omega
    let factor := prev ⟨k, hk⟩
    multiplier prev factor * factor

/-- A365436, indexed by the positive naturals. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.strongRecOn n fun i prev => nextTerm i fun j => prev j.val j.isLt

theorem main : Set.BijOn a (Set.Ioi 0) (Set.Ioi 0) := by
  sorry

end OMA.S_oeis_a365436
