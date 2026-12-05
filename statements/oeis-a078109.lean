import Mathlib

/-!
# OEIS A078109: eventual square-root law for the maximum of u(k) = |u(k-1) - u(k-2) - u(k-3)|

Source: https://oeis.org/A078109
Credit: Sudharsan Rajendiran

Let `u(1) = u(2) = 1`, `u(3) = 2n`, `u(k) = |u(k-1) - u(k-2) - u(k-3)|`, and
`M(k) = max_{1 ≤ i ≤ k} u(i)`. Then A078109(n) (offset 1) is the least index such that for every
`k ≥ a(n)`, `M(k) = floor(sqrt(k + A078108(n)))`. Benoit Cloitre conjectured (Dec 2002): `a(n)`
always exists and `a(n)/n^2` is bounded; and if the initial conditions are `u(1) = u(2) = 1`,
`u(3) = 2n + 1`, then `u(k)` reaches a 2-cycle for all `k` large enough.

We state the conjunction of:
(1) there is a constant `C` such that for every `n ≥ 1` there are an integer `c` (the value
A078108(n)) and an index `K ≤ C n^2` with `M(k) = floor(sqrt(k + c))` for all `k ≥ K`; since `a(n)`
is the least such `K`, this says that `a(n)` exists for every `n` and `a(n)/n^2` is bounded (the
shift `c` is unique when it exists, as different shifts give different floors infinitely often);
(2) for every `n ≥ 1`, with `u(3) = 2n + 1`, there is `m` with `u(k + 2) = u(k)` for all `k ≥ m`.

Conventions: `u s k` is the sequence with third term `s`, indexed from `k = 1` (`u s 0 = 0` is an
unused placeholder); `M s k = max (u s 1, ..., u s k)`; `floor(sqrt(x))` for an integer `x` is
`Nat.sqrt x.toNat` (only large `k` matter, where `k + c > 0`).
-/

namespace OMA.S_oeis_a078109

/-- `u(1) = u(2) = 1`, `u(3) = s`, `u(k) = |u(k-1) - u(k-2) - u(k-3)|` (`u 0` unused). -/
def u (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => s
  | k + 4 => Int.natAbs ((u s (k + 3) : ℤ) - u s (k + 2) - u s (k + 1))

/-- `M(k) = max_{1 ≤ i ≤ k} u(i)`. -/
def M (s k : ℕ) : ℕ := (Finset.Icc 1 k).sup (u s)

theorem main :
    (∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∃ c : ℤ, ∃ K : ℕ, K ≤ C * n ^ 2 ∧
      ∀ k : ℕ, K ≤ k → M (2 * n) k = Nat.sqrt ((k : ℤ) + c).toNat) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, ∀ k : ℕ, m ≤ k → u (2 * n + 1) (k + 2) = u (2 * n + 1) k) := by
  sorry

end OMA.S_oeis_a078109
