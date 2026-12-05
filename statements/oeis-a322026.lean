import Mathlib

/-!
# A322026: Restricted growth sequence of `(v_2(n), v_3(n))` and its Dirichlet inverse

Source: https://oeis.org/A322026

`1, 2, 3, 4, 1, 5, 1, 6, 7, 2, 1, 8, 1, 2, 3, 9, 1, 10, 1, 4, …` (offset `1`): the
lexicographically earliest infinite sequence of positive integers such that
`a(i) = a(j) → v_2(i) = v_2(j) ∧ v_3(i) = v_3(j)` for all `i, j ≥ 1`.
Conjecture (Antti Karttunen / Sequence Machine, Sep 08 2024): `a(n) = A323884(25 * n)` for all
`n ≥ 1`, where `A323884(n) = a(n) + A323883(n)` is the sum of `a` and its Dirichlet inverse
`A323883`.

## Encoding

* `key n` is the pair `(v_2(n), v_3(n))` of 2-adic and 3-adic valuations (`padicValNat`).
* `a` (offset `1`, with `a 0 = 0`) is the restricted growth sequence transform of `key`:
  at `n ≥ 1`, if `key n` has already appeared at some `1 ≤ j < n`, then `a n` equals `a j` for
  the least such `j`; otherwise `a n` is the next unused positive integer.
* `dirichletInv` is the Dirichlet inverse `A323883` of `a` (over `ℤ`), defined by
  `dirichletInv 1 = 1` and `dirichletInv n = - ∑_{d | n, d < n} a(n / d) * dirichletInv d`
  for `n ≥ 2`.
* `a323884 n = (a n : ℤ) + dirichletInv n`.
* `main` states `(a n : ℤ) = a323884 (25 * n)` for all `n ≥ 1`.
-/

namespace OMA.S_oeis_a322026

/-- Pair of 2-adic and 3-adic valuations `(A007814(n), A007949(n))`. -/
def key (n : ℕ) : ℕ × ℕ :=
  (padicValNat 2 n, padicValNat 3 n)

/-- A322026 (offset `1`, with `a 0 = 0`): restricted growth sequence of `key`. -/
def a : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    if h : ((Finset.Icc 1 n).filter (fun j => key j = key (n + 1))).Nonempty then
      a (((Finset.Icc 1 n).filter (fun j => key j = key (n + 1))).min' h)
    else
      ((Finset.Icc 1 n).image key).card + 1
termination_by n => n
decreasing_by
  have hmem := (Finset.mem_filter.mp (Finset.min'_mem _ h)).1
  exact Nat.lt_succ_of_le (Finset.mem_Icc.mp hmem).2

/-- A323883 (offset `1`, with `dirichletInv 0 = 0`): Dirichlet inverse of A322026. -/
def dirichletInv : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    - ∑ d ∈ (n + 2).properDivisors.attach,
        (a ((n + 2) / d.1) : ℤ) * dirichletInv d.1
termination_by n => n
decreasing_by
  exact (Nat.mem_properDivisors.mp d.2).2

/-- A323884 (offset `1`): sum of A322026 and its Dirichlet inverse A323883. -/
def a323884 (n : ℕ) : ℤ :=
  (a n : ℤ) + dirichletInv n

theorem main : ∀ n : ℕ, 1 ≤ n → (a n : ℤ) = a323884 (25 * n) := by
  sorry

end OMA.S_oeis_a322026
