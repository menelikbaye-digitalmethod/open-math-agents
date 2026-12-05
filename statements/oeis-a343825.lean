import Mathlib

/-!
# A343825: T(p, k) = A071537(k) for large primes p

Source: https://oeis.org/A343825
Credit: @marcusbuffett

`T(n, k)` (A343825) is the least `m` such that there exists a sequence
`k = b_1 ≤ b_2 ≤ ... ≤ b_t = m` in which no term appears `n` or more times and whose product is
of the form `c^n` for an integer `c`. A071537(k) is the least integer `m ≥ k` such that there
exist integers `e_k, ..., e_m` with `e_k ≠ 0` and `k^(e_k) * (k+1)^(e_(k+1)) * ... * m^(e_m) = 1`.

Conjecture (entry comment): `T(p, k) = A071537(k)` for fixed `k` and sufficiently large prime
`p`. A071537 is indexed from `k = 1`.
-/

namespace OMA.S_oeis_a343825

/-- A sequence `k = b_1 <= b_2 <= ... <= b_t = m` (as a list) such that no term appears `n` or more
times and the product of the sequence is of the form `c^n`, where `c` is an integer. -/
def Valid (n k m : ℕ) (b : List ℕ) : Prop :=
  b.head? = some k ∧ b.getLast? = some m ∧ b.Pairwise (· ≤ ·) ∧ (∀ x ∈ b, b.count x < n) ∧
    ∃ c : ℤ, ((b.prod : ℕ) : ℤ) = c ^ n

open Classical in
/-- A343825: `T(n, k)` is the least `m` such that there exists such a sequence (`0` if there is
none). -/
noncomputable def T (n k : ℕ) : ℕ := if h : ∃ m b, Valid n k m b then Nat.find h else 0

/-- `n^(k_n) * (n+1)^(k_(n+1)) * ... * m^(k_m) = 1` for integers `k_n, ..., k_m` with `k_n` nonzero
(here with `k` in place of `n`). -/
def Relation (k m : ℕ) : Prop :=
  ∃ e : ℕ → ℤ, e k ≠ 0 ∧ ∏ j ∈ Finset.Icc k m, ((j : ℚ) ^ e j) = 1

open Classical in
/-- A071537: the least integer `m >= n` such that there exist integers `k_n, ..., k_m` with nonzero
`k_n` for which `n^(k_n) * (n+1)^(k_(n+1)) * ... * m^(k_m) = 1` (`0` if there is none). -/
noncomputable def A071537 (k : ℕ) : ℕ := if h : ∃ m, k ≤ m ∧ Relation k m then Nat.find h else 0

theorem main : ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ p : ℕ, p.Prime → N ≤ p → T p k = A071537 k := by
  sorry

end OMA.S_oeis_a343825
