import Mathlib

/-!
# A355240: step counts until the Collatz orbit of `k > 4` returns to `k ± 1`

Source: https://oeis.org/A355240
Credit: @gaudinfrederic

Definition (OEIS): `a(n)` lists the numbers `L` of steps until the
Collatz iteration `x ↦ x/2` (`x` even), `x ↦ 3x+1` (`x` odd), started
at some `k > 4`, returns to either `k - 1` or `k + 1`; a start `k`
whose orbit reaches `1` before first hitting `k ± 1` contributes
nothing.

Conjecture (verbatim in the comments of A355240): it is conjectured
that no further terms exist — the set of all such step counts is
`{3, 8, 13, 44, 75, 88, 101, 119}`.

## Encoding

* `hitAdj k` is the first `t ≥ 1` with `f^t k ∈ {k-1, k+1}` (`0` if
  none); `hitOne k` is the first `t ≥ 1` with `f^t k = 1` (`0` if none,
  since `sInf ∅ = 0`).
* `k` contributes `L` iff `1 ≤ L = hitAdj k` and the orbit does not
  reach `1` strictly earlier (`hitAdj k < hitOne k` or `hitOne k = 0`).
-/

namespace OMA.S_oeis_a355240

/-- The Collatz map: `x ↦ x/2` for even `x`, `x ↦ 3x+1` for odd `x`. -/
def collatz (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else 3 * x + 1

/-- First time `t ≥ 1` at which the orbit of `k` hits `k - 1` or
`k + 1` (`0` when it never does). -/
noncomputable def hitAdj (k : ℕ) : ℕ :=
  sInf {t : ℕ | 1 ≤ t ∧
    (Nat.iterate collatz t k = k - 1 ∨ Nat.iterate collatz t k = k + 1)}

/-- First time `t ≥ 1` at which the orbit of `k` hits `1`
(`0` when it never does). -/
noncomputable def hitOne (k : ℕ) : ℕ :=
  sInf {t : ℕ | 1 ≤ t ∧ Nat.iterate collatz t k = 1}

/-- `k > 4` contributes the step count `L` to A355240. -/
def Counted (k L : ℕ) : Prop :=
  5 ≤ k ∧ 1 ≤ hitAdj k ∧ (hitAdj k < hitOne k ∨ hitOne k = 0) ∧
    L = hitAdj k

/-- The conjecture of A355240: the set of all contributed step counts
is exactly `{3, 8, 13, 44, 75, 88, 101, 119}` — no further terms
exist. -/
theorem main :
    {L : ℕ | ∃ k : ℕ, Counted k L} =
      ({3, 8, 13, 44, 75, 88, 101, 119} : Set ℕ) := by
  sorry

end OMA.S_oeis_a355240
