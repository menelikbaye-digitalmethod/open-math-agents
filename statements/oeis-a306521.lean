import Mathlib

/-!
# OEIS A306521: least N > 2 with pi(N) at most the number of base-n zero-containing numbers up to N

Source: https://oeis.org/A306521
Credit: Sudharsan Rajendiran

A306521(n) (offset 2) is the least integer `N > 2` such that the number of primes `≤ N` is at most
the number of base-`n` zero-containing numbers `≤ N`. The companion sequence A306526(n) is the
greatest integer `N` such that the number of primes `≤ N` is at least the number of base-`n`
zero-containing numbers `≤ N`. Hieronymus Fischer (2019) notes that `a(n) ≤ A306526(n)` with
equality exactly for `n = 2, 14, ..., 52` among `n ≤ 82`, and, with `e(n)` the number of bases
`2 ≤ m ≤ n` with `A306521(m) = A306526(m)`, conjectures that `lim e(n)/n = 1/4`.
We state this limit conjecture.

Conventions: `0` counts as a zero-containing number (it is written `0` in every base, as in the
entry's examples); a positive `k` contains a zero in base `n` iff `0 ∈ Nat.digits n k`.
`A306521` is an `sInf` and `A306526` an `sSup` over `ℕ`; the entry explains that both sets are
nonempty and the second is bounded for every `n ≥ 2`.
-/

namespace OMA.S_oeis_a306521

/-- `k` contains the digit zero in base `n` (`0` itself counts). -/
def HasZero (n k : ℕ) : Prop := k = 0 ∨ 0 ∈ Nat.digits n k

/-- The number of base-`n` zero-containing numbers `k ≤ N`. -/
noncomputable def zeroCount (n N : ℕ) : ℕ := by
  classical
  exact ((Finset.range (N + 1)).filter (fun k => HasZero n k)).card

/-- A306521(n): least `N > 2` with `pi(N) ≤ zeroCount n N`. -/
noncomputable def a (n : ℕ) : ℕ := sInf {N | 2 < N ∧ Nat.primeCounting N ≤ zeroCount n N}

/-- A306526(n): greatest `N` with `zeroCount n N ≤ pi(N)`. -/
noncomputable def b (n : ℕ) : ℕ := sSup {N | zeroCount n N ≤ Nat.primeCounting N}

/-- `e(n)`: the number of bases `2 ≤ m ≤ n` with `A306521(m) = A306526(m)`. -/
noncomputable def e (n : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 2 n).filter (fun m => a m = b m)).card

theorem main :
    Filter.Tendsto (fun n : ℕ => (e n : ℝ) / n) Filter.atTop (nhds (1 / 4)) := by
  sorry

end OMA.S_oeis_a306521
