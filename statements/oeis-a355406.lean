import Mathlib

/-!
# A355406: non-powers of `2` whose Collatz trajectory's greatest power
of `2` is not `2^4`

Source: https://oeis.org/A355406
Credit: @gaudinfrederic

Definition (OEIS): positive integers that are not powers of `2` and
whose Collatz trajectory has maximum power of `2` different from
`2^4 = 16`.

Conjecture (verbatim in the comments of A355406): it is conjectured
that `15/16` (93.75%) of the positive integers that are not powers of
`2` have `2^4` as the maximum power of `2` in their Collatz trajectory;
`{a(n)}` lists the remaining ones, and consequently the sequence has
`lim a(n)/n = 1/16` in the author's notation — i.e. natural density
`1/16` for the enumerated set (equivalently `n / a(n) → 1/16`, since
`a(n) ~ 16n`).

## Encoding

* `collatz`, `powHit`, `maxPow2` as in A355187: once the orbit hits a
  power of `2` it descends to `1`, so the first power of `2` in the
  orbit is the greatest one.
* `S = {k | ¬ ∃ e, k = 2^e ∧ maxPow2 k ≠ 16}` is the enumerated set;
  the conjecture is stated as its natural density being `1/16`.
-/

namespace OMA.S_oeis_a355406

/-- The Collatz map: `x ↦ x/2` for even `x`, `x ↦ 3x+1` for odd `x`. -/
def collatz (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else 3 * x + 1

/-- The first time the orbit of `k` is a power of `2`
(`sInf ∅ = 0` when none exists). -/
noncomputable def powHit (k : ℕ) : ℕ :=
  sInf {t : ℕ | ∃ e : ℕ, Nat.iterate collatz t k = 2 ^ e}

/-- The first power of `2` appearing in the orbit of `k`; since the
orbit then descends through powers of `2`, this is also the greatest
power of `2` in the orbit. -/
noncomputable def maxPow2 (k : ℕ) : ℕ := Nat.iterate collatz (powHit k) k

/-- The conjecture of A355406: the set of positive integers which are
not powers of `2` and whose Collatz trajectory's greatest power of `2`
differs from `16` has natural density `1/16`. -/
theorem main :
    Filter.Tendsto
      (fun N : ℕ =>
        ((Set.ncard ((Set.Icc 1 N) ∩ {k : ℕ | (¬ ∃ e : ℕ, k = 2 ^ e) ∧ maxPow2 k ≠ 16}) : ℝ))
          / (N : ℝ))
      Filter.atTop (nhds (1 / 16 : ℝ)) := by
  sorry

end OMA.S_oeis_a355406
