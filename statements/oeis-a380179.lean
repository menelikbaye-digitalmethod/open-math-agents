import Mathlib

/-!
# A380179: row sums of T(n,k) and A347420

Source: https://oeis.org/A380179, https://oeis.org/A347420 (OEIS Foundation, CC BY-SA 4.0).
Credit: @mbilenko03

A380179 is the triangle
`T(n,k) = -binomial(n+1,k) + Sum_{i=0..k} Sum_{j=0..i+1} (i+1)^(n-i+j) (-1)^(k-i) / (j! (k-i)!)`
for `0 ≤ k ≤ n`. Data (by rows) `1; 1, 1; 1, 5, 1; 1, 14, 14, 1; 1, 33, 68, 30, 1; ...`.

A347420 is the number of partitions of `[n]` where the first `k` elements are marked
(`0 ≤ k ≤ n`) and at least `k` blocks contain their own index. Offset `0`, data
`1, 2, 5, 14, 45, 164, 667, 2986, 14551, ...`.

Conjecture (A380179): `A347420(n) = 2^n + Sum_{k=1..n-1} T(n-1, k)` for `n ≥ 0`.

Conventions. A set partition of `[n] = {0, ..., n-1}` is encoded by its restricted growth string:
number the blocks `0, 1, 2, ...` in order of their smallest element and let `f i` be the number of
the block containing `i`; these are exactly the `f : Fin n → ℕ` with
`f i ≤ max_{j < i} (f j + 1)` (so `f 0 = 0`), and all values are `< n`. Block `i` contains its own
index `i` iff `f i = i`. With the first `k` elements marked, the marked elements `i < k` each lie in
the block with their own index exactly when `f i = i` for all `i < k`; so A347420(n) counts the
pairs `(k, f)` with `k ≤ n` and `f i = i` for `i < k`. (This matches the formula
`A347420(n) = Sum_{k=0..n} A108087(n-k, k)` given in the entry.) `T` is defined over `ℚ`.
-/

namespace OMA.S_oeis_a380179

/-- Restricted growth strings of length `n` (set partitions of `Fin n`). -/
def rgs (n : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ => Finset.range n).filter fun f =>
    ∀ i, f i ≤ (Finset.univ.filter fun j => j < i).sup fun j => f j + 1

/-- A347420: partitions of `[n]` with the first `k` elements marked, each marked element `i`
lying in block number `i`. -/
def A347420 (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), ((rgs n).filter fun f => ∀ i : Fin n, (i : ℕ) < k → f i = (i : ℕ)).card

/-- The triangle A380179. -/
def T (n k : ℕ) : ℚ :=
  -(Nat.choose (n + 1) k : ℚ) + ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (i + 2),
    ((i + 1 : ℚ) ^ (n - i + j) * (-1) ^ (k - i) / ((Nat.factorial j : ℚ) * (Nat.factorial (k - i) : ℚ)))

/-- The A380179 conjecture. -/
theorem main : ∀ n : ℕ,
    (A347420 n : ℚ) = 2 ^ n + ∑ k ∈ Finset.Ico 1 n, T (n - 1) k := by
  sorry

end OMA.S_oeis_a380179
