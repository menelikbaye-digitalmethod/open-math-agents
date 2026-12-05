import Mathlib

/-!
# A400983: first coincidence time of the Collatz orbits of `m` and `m+1`

Source: https://oeis.org/A400983
Credit: @gaudinfrederic

Definition (OEIS): with `f(x) = x/2` for even `x` and `f(x) = 3x+1` for
odd `x` (A006370), `a(n)` is the least `k` such that
`f^k(m) = f^k(m+1)`, where `m = A078417(n)`; such a `k` exists and
`a(n) ≤ A006577(m)` since `m` and `m+1` reach `1` after the same number
of steps.

Conjecture (verbatim in the comments of A400983): in the form recorded
by Lagarias, Gao's conjecture (see A400486) states that the numbers `m`
with `f^k(m) = f^k(m+1)` for some `k ≤ log_2(m)` have natural density
`1`.

## Encoding

* `collatz` is the A006370 map.
* `GaoSet` is the set of `m ≥ 1` whose orbit meets the orbit of `m + 1`
  within `⌊log_2 m⌋` steps (`Nat.log 2 m` is `⌊log_2 m⌋`; the bound
  `k ≤ Nat.log 2 m` forces `m ≥ 2`).
* Natural density `1` of a set `S ⊆ ℕ`: the proportion of elements
  `≤ N` tends to `1`, written with `Set.ncard` (the counted set is
  bounded, hence finite, so `ncard` is exact).
-/

namespace OMA.S_oeis_a400983

/-- The Collatz map A006370: `x ↦ x/2` for even `x`, `x ↦ 3x+1` for odd
`x`. -/
def collatz (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else 3 * x + 1

/-- The set of `m ≥ 1` for which `f^k m = f^k (m+1)` for some
`k ≤ log_2 m` (Gao/Lagarias form). -/
def GaoSet : Set ℕ :=
  {m : ℕ | 1 ≤ m ∧ ∃ k : ℕ, 1 ≤ k ∧ k ≤ Nat.log 2 m ∧
    Nat.iterate collatz k m = Nat.iterate collatz k (m + 1)}

/-- Gao's conjecture in the form recorded by Lagarias (comment of
A400983): `GaoSet` has natural density `1`. -/
theorem main :
    Filter.Tendsto
      (fun N : ℕ => ((Set.ncard (GaoSet ∩ Set.Icc 1 N) : ℕ) : ℝ) / N)
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a400983
