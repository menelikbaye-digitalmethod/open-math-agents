import Mathlib

/-!
# OEIS A192820: 2-Ramanujan primes

Source: https://oeis.org/A192820
Credit: Sudharsan Rajendiran

A192820(n) (n >= 1) is the least `m` such that the interval `(x/2, x]` contains at least `n`
Ramanujan primes for every `x >= m` (so the property fails at `x = a(n) - 1`). T. D. Noe
conjectured (Aug 2011) that `primepi(a(n)) <= 7*n` for all `n`.

Conventions: the `k`-th Ramanujan prime (A104272, `k >= 1`) is `R k`, the least `m` such that
`k <= primepi(x) - primepi(x/2)` for all `x >= m`; since `primepi` is constant between integers and
`floor(x/2) = floor(floor(x)/2)`, it suffices to quantify over natural `x` with `x / 2` the floor
division. A Ramanujan prime is a value `R k` with `k >= 1`. We state the conjecture with the
existence of `a(n)` made explicit: for each `n >= 1` the set of valid thresholds has a least element
`m` (this is `a(n)`), and `primepi m <= 7 * n`.
-/

namespace OMA.S_oeis_a192820

/-- The number of primes in `(x/2, x]`, namely `primepi(x) - primepi(floor(x/2))`. -/
def halfCount (x : ℕ) : ℕ := Nat.primeCounting x - Nat.primeCounting (x / 2)

/-- The `k`-th Ramanujan prime (A104272): the least `m` with `k <= halfCount x` for all `x >= m`. -/
noncomputable def R (k : ℕ) : ℕ := sInf {m : ℕ | ∀ x, m ≤ x → k ≤ halfCount x}

/-- `p` is a Ramanujan prime: `p = R k` for some `k >= 1`. -/
def IsRamanujanPrime (p : ℕ) : Prop := ∃ k, 1 ≤ k ∧ R k = p

open Classical in
/-- The number of Ramanujan primes in the interval `(x/2, x]`. -/
noncomputable def ramCount (x : ℕ) : ℕ :=
  ((Finset.Ioc (x / 2) x).filter IsRamanujanPrime).card

/-- The thresholds `m` such that `(x/2, x]` holds at least `n` Ramanujan primes for all `x >= m`;
A192820(n) is the least element of this set. -/
def Thresholds (n : ℕ) : Set ℕ := {m : ℕ | ∀ x, m ≤ x → n ≤ ramCount x}

theorem main : ∀ n : ℕ, 1 ≤ n →
    ∃ m : ℕ, IsLeast (Thresholds n) m ∧ Nat.primeCounting m ≤ 7 * n := by
  sorry

end OMA.S_oeis_a192820
