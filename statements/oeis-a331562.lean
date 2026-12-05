import Mathlib

/-!
# OEIS A331562: sequences with k copies of 1..n and adjacent differences at most one

Source: https://oeis.org/A331562
Credit: Sudharsan Rajendiran

A331562 is the square array `A(n,k)`, `n, k ≥ 0`, giving the number of sequences with `k` copies each
of `1, 2, ..., n` avoiding absolute differences between adjacent elements larger than one (row 2 is
`1, 2, 6, 20, 70, 252, ...`, row 3 is `1, 2, 12, 92, 780, 7002, ...`). Row 2 (A000984) satisfies the
supercongruences `u(m p^r) ≡ u(m p^(r-1)) (mod p^(3r))` for all primes `p ≥ 5` and all positive
integers `m` and `r`, and this is known for rows 3 and 4. Peter Bala conjectures (Oct 2024) that each
row sequence of the table satisfies the same congruences. We state this for every row `n`.

Conventions: a sequence is a word `w : Fin (n * k) → Fin n` (values `0..n-1` standing for `1..n`)
in which every value occurs exactly `k` times and consecutive entries differ by at most 1 (as
integers). Congruences are `Int.ModEq`.
-/

namespace OMA.S_oeis_a331562

/-- Every value occurs exactly `k` times. -/
abbrev Balanced (n k : ℕ) (w : Fin (n * k) → Fin n) : Prop :=
  ∀ v : Fin n, (Finset.univ.filter fun i => w i = v).card = k

/-- Consecutive entries differ by at most one. -/
abbrev Smooth (n k : ℕ) (w : Fin (n * k) → Fin n) : Prop :=
  ∀ i j : Fin (n * k), j.val = i.val + 1 → |((w i : ℕ) : ℤ) - ((w j : ℕ) : ℤ)| ≤ 1

/-- A331562: `A(n,k)`. -/
noncomputable def A (n k : ℕ) : ℕ :=
  (((Finset.univ : Finset (Fin (n * k) → Fin n)).filter (Balanced n k)).filter (Smooth n k)).card

theorem main : ∀ n : ℕ, ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ m r : ℕ, 1 ≤ m → 1 ≤ r →
    (A n (m * p ^ r) : ℤ) ≡ (A n (m * p ^ (r - 1)) : ℤ) [ZMOD (p : ℤ) ^ (3 * r)] := by
  sorry

end OMA.S_oeis_a331562
