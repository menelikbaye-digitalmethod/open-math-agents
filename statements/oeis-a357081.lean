import Mathlib

/-!
# OEIS A357081: Leader at step n of the THROWBACK procedure

Source: https://oeis.org/A357081
Credit: Sudharsan Rajendiran

The THROWBACK procedure starts with the infinite sequence `3, 4, 5, 6, 7, ...`. The first term at
any step is the leader; at each step the leader is moved back in the sequence by a number of places
equal to its value. A357081(n) (offset 0) is the leader at step `n`. The OEIS entry conjectures that
every number `m ≥ 3` appears infinitely often in this sequence, and that `a(n) = A087165(n+1) + 2`,
where A087165 (offset 1) is given by `A087165(n) = 1` when `n ≡ 1 (mod 4)` and otherwise
`A087165(n) = A087165(n - ceiling(n/4)) + 1`. We state both conjectures as a conjunction.

Conventions: a state of the procedure is `s : ℕ → ℕ` (the term at position `i`, positions from `0`).
Moving the leader `L = s 0` back by `L` places gives the state whose positions `0, ..., L-1` hold the
old terms at positions `1, ..., L`, whose position `L` holds `L`, and whose later positions are
unchanged. `ceiling(n/4)` is `(n + 3) / 4` in `ℕ`; the value of `b 0` is a junk value (offset 1).
-/

namespace OMA.S_oeis_a357081

/-- One step of the THROWBACK procedure: the leader `s 0` is moved back `s 0` places. -/
def step (s : ℕ → ℕ) : ℕ → ℕ := fun i =>
  if i < s 0 then s (i + 1) else if i = s 0 then s 0 else s i

/-- The state of the THROWBACK procedure after `n` steps, starting from `3, 4, 5, ...`. -/
def state (n : ℕ) : ℕ → ℕ := step^[n] (fun i => i + 3)

/-- A357081(n): the leader at step `n` of the THROWBACK procedure. -/
def a (n : ℕ) : ℕ := state n 0

/-- A087165(n) (offset 1): `1` when `n ≡ 1 (mod 4)`, otherwise `A087165(n - ceiling(n/4)) + 1`. -/
def b (n : ℕ) : ℕ :=
  if h : n ≤ 1 then 1 else if n % 4 = 1 then 1 else b (n - (n + 3) / 4) + 1
decreasing_by omega

theorem main :
    (∀ m : ℕ, 3 ≤ m → Set.Infinite {n : ℕ | a n = m}) ∧ ∀ n : ℕ, a n = b (n + 1) + 2 := by
  sorry

end OMA.S_oeis_a357081
