import Mathlib

/-!
# OEIS A192822: 4-Ramanujan primes

Source: https://oeis.org/A192822
Credit: Sudharsan Rajendiran

A192822(n) (n >= 1) is the least `m` such that the interval `(x/2, x]` contains at least `n`
3-Ramanujan primes for every `x >= m` (so the property fails at `x = a(n) - 1`). T. D. Noe
conjectured (Aug 2011) that `primepi(a(n)) < 22*n` for large `n`. Jonathan Sondow notes that the
sequence itself is only conjectural (no upper bound on a(n) is proved), so we state the conjecture
with the existence of `a(n)` made explicit: for all sufficiently large `n`, the set of valid
thresholds has a least element `m` (this is `a(n)`), and `primepi m < 22 * n`.

Conventions: for a predicate `S` on ℕ, `thr S n` is the least `m` such that `(x/2, x]` contains at
least `n` elements satisfying `S` for every natural `x >= m` (it suffices to quantify over natural
`x`, with `x / 2` the floor division, since counts of integers in `(x/2, x]` only depend on
`floor x`). Level 1: `R1 = thr Nat.Prime` are the Ramanujan primes A104272; level `j + 1` uses
the values `R_j k` (`k >= 1`) as the set `S` (2-Ramanujan primes A192820, 3-Ramanujan primes
A192821, ...). The junk value `sInf ∅ = 0` never lies in an interval `(x/2, x]`, so it cannot be
counted.
-/

namespace OMA.S_oeis_a192822

open Classical in
/-- The number of `y` in `(x/2, x]` satisfying `S`. -/
noncomputable def cnt (S : ℕ → Prop) (x : ℕ) : ℕ := ((Finset.Ioc (x / 2) x).filter S).card

/-- The thresholds `m` such that `(x/2, x]` contains at least `n` elements of `S` for all `x >= m`. -/
def Thresholds (S : ℕ → Prop) (n : ℕ) : Set ℕ := {m : ℕ | ∀ x, m ≤ x → n ≤ cnt S x}

/-- The least threshold (junk value 0 if none exists). -/
noncomputable def thr (S : ℕ → Prop) (n : ℕ) : ℕ := sInf (Thresholds S n)

/-- `p` is a value `f k` with `k >= 1`. -/
def IsValue (f : ℕ → ℕ) (p : ℕ) : Prop := ∃ k, 1 ≤ k ∧ f k = p

/-- Ramanujan primes A104272. -/
noncomputable def R1 : ℕ → ℕ := thr Nat.Prime

/-- 2-Ramanujan primes A192820. -/
noncomputable def R2 : ℕ → ℕ := thr (IsValue R1)

/-- 3-Ramanujan primes A192821. -/
noncomputable def R3 : ℕ → ℕ := thr (IsValue R2)

theorem main : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ m : ℕ, IsLeast (Thresholds (IsValue R3) n) m ∧ Nat.primeCounting m < 22 * n := by
  sorry

end OMA.S_oeis_a192822
