import Mathlib

/-!
# OEIS A109852: least multiples of mirrored earlier terms in dyadic blocks

Source: https://oeis.org/A109852
Credit: Sudharsan Rajendiran

A109852: `a(1) = 1`, `a(2) = 2`; for `n ≥ 1` and `1 ≤ k < 2^n`, `a(2^n + k)` is the least multiple of
`a(2^n - k)` not included earlier, and `a(2^n)` is the least number not included earlier (offset 1).
The entry states two conjectures:
(1) `a(2^n)` is prime if `n` is not 0 nor 2;
(2) (Bill McEachen, May 2014) for `n > 2`, every odd prime `> 4` is encountered in order at
`a(2^n - 1), a(2^n)`. We read (2), in agreement with the data (`a(7), a(8) = 5, 7`;
`a(15), a(16) = 11, 13`; `a(31), a(32) = 17, 19`; `a(63), a(64) = 23, 29`), as: for `n ≥ 3`,
`a(2^n - 1)` and `a(2^n)` are the `(2n-3)`-th and `(2n-2)`-th primes (1-indexed). With the 0-indexed
`Nat.nth Nat.Prime` this is `a(2^n - 1) = nth (2n - 4)` and `a(2^n) = nth (2n - 3)`.

Conventions: `terms j` is the list `[a(1), ..., a(j+2)]`, built by appending `next L` to the list `L`
of the earlier terms. For the new index `N = L.length + 1 ≥ 3`, write `N = 2^m + k` with
`2^m ≤ N < 2^(m+1)` (so `0 ≤ k < 2^m`); the new term is the least positive multiple of `t` not in `L`,
where `t = 1` if `k = 0` and `t = a(2^m - k)` (list index `2^m - k - 1`) otherwise. Positive multiples
of 1 are all positive integers, which gives the `a(2^n)` rule. `a 0` is junk.
-/

namespace OMA.S_oeis_a109852

/-- The next term after the list `L = [a(1), ..., a(N-1)]`, where `N = L.length + 1`. -/
noncomputable def next (L : List ℕ) : ℕ :=
  let N := L.length + 1
  let p := 2 ^ Nat.log 2 N
  let k := N - p
  let t := if k = 0 then 1 else L.getD (p - k - 1) 0
  sInf {x : ℕ | 0 < x ∧ t ∣ x ∧ x ∉ L}

/-- `terms j = [a(1), ..., a(j+2)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1, 2]
  | j + 1 => terms j ++ [next (terms j)]

/-- A109852(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ :=
  (terms n).getD (n - 1) 0

theorem main :
    (∀ n : ℕ, n ≠ 0 → n ≠ 2 → (a (2 ^ n)).Prime) ∧
      (∀ n : ℕ, 3 ≤ n →
        a (2 ^ n - 1) = Nat.nth Nat.Prime (2 * n - 4) ∧ a (2 ^ n) = Nat.nth Nat.Prime (2 * n - 3)) := by
  sorry

end OMA.S_oeis_a109852
