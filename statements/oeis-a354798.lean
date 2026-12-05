import Mathlib

/-!
# OEIS A354798: Indices of terms in A354169 that are not powers of 2

Source: https://oeis.org/A354798

The binary two-up sequence `A = A354169` starts `0, 1, 2, 4, 8, 3, 16, 32, 64, 12, ...`, where for
each `n ≥ 0`, `A(n)` is the least nonnegative integer not among `A(0), ..., A(n - 1)` whose
binary representation has no 1-bits in common with `A(k)` for `⌈n / 2⌉ ≤ k < n`.
`A354798` (`n ≥ 1`) lists in increasing order the indices `k ≥ 0` where `A(k)` is not a power of 2:
`0, 5, 9, 13, 15, 19, 21, 25, 29, 31, 33, 37, 41, ...`.

We formalize N. J. A. Sloane's conjectured explicit formula (Jul 15 2022) from the OEIS entry:
- For `1 ≤ n ≤ 12`, `a(n)` is the `n`-th term (1-indexed) of `[0, 5, 9, 13, 15, 19, 21, 25, 29, 31, 33, 37]`.
- Define fence posts `F(0) = 1`, `F(2i + 1) = 2^(i + 4) - 3` (`i ≥ 0`), `F(2i) = 3 * 2^(i + 2) - 3` (`i ≥ 1`),
  and `V(0) = 0`, `V(i) = 3 * F(i) + 2` (`i ≥ 1`).
- Define `f(0..3) = [0, 2, 4, 8]`, and for `j ≥ 4`, `f(j) = 3 * j` if `j` is even and `3 * j - 1` if odd.
- For all `n ≥ F(1) = 13`, writing `n = F(i) + j` with `F(i) ≤ n < F(i + 1)`, we have `a(n) = V(i) + f(j)`.
-/

namespace OMA.S_oeis_a354798

/-- `A` satisfies the defining property of OEIS A354169 (the binary two-up sequence). -/
def IsA354169 (A : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, IsLeast
    {m : ℕ | (∀ k < n, m ≠ A k) ∧ ∀ k, (n + 1) / 2 ≤ k → k < n → m &&& A k = 0}
    (A n)

/-- The binary two-up sequence OEIS A354169, defined by strong recursion. -/
noncomputable def a354169 : ℕ → ℕ :=
  WellFounded.fix Nat.lt_wfRel.wf fun n rec =>
    sInf {m : ℕ | (∀ k (hk : k < n), m ≠ rec k hk) ∧
      ∀ k (hk : k < n), (n + 1) / 2 ≤ k → m &&& rec k hk = 0}

/-- `a(n)` (`n ≥ 1`): `n`-th index `k` (1-indexed) where `a354169 k` is not a power of `2`. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.nth (fun k => ¬ ∃ r : ℕ, a354169 k = 2 ^ r) (n - 1)

/-- Fence posts `F(i)`: `F(0) = 1`, `F(2i + 1) = 2^(i + 4) - 3`, `F(2i) = 3 * 2^(i + 2) - 3`. -/
def F : ℕ → ℕ
  | 0 => 1
  | i + 1 => if (i + 1) % 2 = 1 then 2 ^ (i / 2 + 4) - 3 else 3 * 2 ^ ((i + 1) / 2 + 2) - 3

/-- Fence-post values `V(0) = 0`, `V(i) = 3 * F(i) + 2` for `i ≥ 1`. -/
def V : ℕ → ℕ
  | 0 => 0
  | i + 1 => 3 * F (i + 1) + 2

/-- Offset sequence `f(j)`: `0, 2, 4, 8` for `j ≤ 3`, then `3 * j` (even) or `3 * j - 1` (odd). -/
def f (j : ℕ) : ℕ :=
  if j ≤ 3 then [0, 2, 4, 8].getD j 0
  else if Even j then 3 * j else 3 * j - 1

/-- Sloane's conjectured explicit formula for OEIS A354798. -/
theorem main :
    (∀ n, 1 ≤ n → n ≤ 12 → a n = [0, 5, 9, 13, 15, 19, 21, 25, 29, 31, 33, 37].getD (n - 1) 0) ∧
    (∀ n i j : ℕ, 13 ≤ n → F i ≤ n → n < F (i + 1) → n = F i + j →
      a n = V i + f j) := by
  sorry

end OMA.S_oeis_a354798
