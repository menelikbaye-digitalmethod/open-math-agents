import Mathlib

/-!
# OEIS A235923: least base k > 1 turning the n-th Ramanujan prime into a Ramanujan prime

Source: https://oeis.org/A235923
Credit: Sudharsan Rajendiran

A235923(n) (offset 1) is the minimal `k > 1` such that the base-`k` representation of the `n`-th Ramanujan
prime (A104272), read in decimal, is also a Ramanujan prime. Since `k = 10` always works, `a(n) ≤ 10`.
Vladimir Shevelev conjectured (Jan 2014):
1. every number `2, ..., 10` occurs infinitely many times in the sequence;
2. the limit of the averages `(a(1) + ... + a(n))/n` exists.
We state both, as a conjunction; the limit is a real number.

Conventions: the `n`-th Ramanujan prime `R(n)` (`n ≥ 1`) is the least `m` such that
`π(x) - π(x/2) ≥ n` for all `x ≥ m`; it suffices to take natural `x` with `x/2` the floor division,
since `π(y)` only depends on `⌊y⌋` and `⌊x/2⌋ = ⌊⌊x⌋/2⌋`. A Ramanujan prime is a value `R(n)` with `n ≥ 1`.
Reading the base-`k` digits of `p` in decimal is `Nat.ofDigits 10 (Nat.digits k p)`.
-/

namespace OMA.S_oeis_a235923

/-- The `n`-th Ramanujan prime A104272(n): least `m` with `π(x) - π(x/2) ≥ n` for all `x ≥ m`. -/
noncomputable def R (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∀ x : ℕ, m ≤ x → n ≤ Nat.primeCounting x - Nat.primeCounting (x / 2)}

/-- `q` is a Ramanujan prime. -/
def IsRamanujanPrime (q : ℕ) : Prop := ∃ n : ℕ, 1 ≤ n ∧ R n = q

/-- A235923(n): the least `k > 1` such that the base-`k` digits of `R(n)`, read in decimal,
form a Ramanujan prime. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 1 < k ∧ IsRamanujanPrime (Nat.ofDigits 10 (Nat.digits k (R n)))}

theorem main :
    (∀ k : ℕ, 2 ≤ k → k ≤ 10 → Set.Infinite {n : ℕ | 1 ≤ n ∧ a n = k}) ∧
    (∃ L : ℝ, Filter.Tendsto (fun n : ℕ => (∑ i ∈ Finset.Icc 1 n, (a i : ℝ)) / n)
      Filter.atTop (nhds L)) := by
  sorry

end OMA.S_oeis_a235923
