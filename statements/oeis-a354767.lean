import Mathlib

/-!
# OEIS A354767: Indices of Hamming weight 1 terms in the binary two-up sequence A354169

Source: https://oeis.org/A354767

Let `a` be the binary two-up sequence OEIS A354169 defined by `a(0) = 0`, `a(1) = 1`, `a(2) = 2`,
and for `n ≥ 3`, `a(n)` is the smallest nonnegative integer not among `a(0), ..., a(n - 1)` that is
bitwise disjoint (`m &&& a(i) = 0`) from each of the previous `⌊n / 2⌋` terms
`a(⌈n / 2⌉), ..., a(n - 1)`.

OEIS A354767 (`offset = 1`) lists the indices `k` where `a(k)` has Hamming weight `1` (sum of
binary digits equals `1`, i.e., `a(k)` is a power of `2`): `1, 2, 3, 4, 6, 7, 8, 10, 11, ...`.

N. J. A. Sloane (2022) conjectured and De Vlieger et al. (2022) proved the exact closed-form
fence-post formula `A354767(n) = b(n) + n` for all `n ≥ 1`, where:
* `F(0) = 1`, `F(2i + 1) = 2^(i + 5) - 3` (`i ≥ 0`), `F(2i) = 3 * 2^(i + 3) - 3` (`i ≥ 1`),
* `V(0) = 0` and `V(i) = (F(i) - 7) / 2` for `i ≥ 1`,
* `b(n)` for `1 ≤ n ≤ 28` is `[0,0,0,0,1,1,1,2,2,2,3,4,4,4,5,6,6,6,7,7,7,8,9,10,10,10,11,11]`,
* for `n ≥ 29` with `F(i) ≤ n < F(i + 1)` and `j = n - F(i)`, `b(n) = V(i) + f(j)` where
  `f(0..5) = [0, 1, 2, 3, 3, 3]` and `f(j) = 2 + 2 * ⌊(j - 2) / 4⌋ + [j ≡ 1 (mod 4)]` (`j ≥ 6`).
-/

namespace OMA.S_oeis_a354767

/-- `UsedBefore a n m` holds when `m` appears among `a(0), ..., a(n - 1)`. -/
def UsedBefore (a : ℕ → ℕ) (n m : ℕ) : Prop :=
  ∃ i, i < n ∧ a i = m

/-- `IsBinaryTwoUp a` expresses that `a` is the binary two-up sequence OEIS A354169. -/
def IsBinaryTwoUp (a : ℕ → ℕ) : Prop :=
  a 0 = 0 ∧ a 1 = 1 ∧ a 2 = 2 ∧
  ∀ n, 3 ≤ n →
    IsLeast
      {m : ℕ | ¬ UsedBefore a n m ∧ ∀ i, (n + 1) / 2 ≤ i → i < n → m &&& a i = 0}
      (a n)

/-- Binary Hamming weight: the sum of the base-2 digits of `n`. -/
def hammingWeight (n : ℕ) : ℕ :=
  (Nat.digits 2 n).sum

/-- Sloane's fence-post sequence `F(i)`: `1, 29, 45, 61, 93, 125, 189, 253, ...`. -/
def fenceF : ℕ → ℕ
  | 0 => 1
  | i + 1 =>
      if (i + 1) % 2 = 1 then 2 ^ (i / 2 + 5) - 3
      else 3 * 2 ^ ((i + 1) / 2 + 3) - 3

/-- Value `V(i)` of `b(F(i))`: `V(0) = 0`, `V(i) = (F(i) - 7) / 2` for `i ≥ 1`. -/
def fenceV (i : ℕ) : ℕ :=
  if i = 0 then 0 else (fenceF i - 7) / 2

/-- Initial `28` values of Sloane's offset sequence `b(n)` for `1 ≤ n ≤ 28`. -/
def sloaneBInit : List ℕ :=
  [0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 4, 4, 4, 5, 6, 6, 6, 7, 7, 7, 8, 9, 10, 10, 10, 11, 11]

/-- Offset increment sequence `f(j)` (OEIS A354779): `0, 1, 2, 3, 3, 3, 4, 4, 4, 5, 6, 6, 6, ...`. -/
def sloaneF (j : ℕ) : ℕ :=
  if j < 6 then [0, 1, 2, 3, 3, 3].getD j 0
  else 2 + 2 * ((j - 2) / 4) + if j % 4 = 1 then 1 else 0

/-- Largest index `i` such that `F(i) ≤ n`. -/
noncomputable def fenceIdx (n : ℕ) : ℕ :=
  sSup {i : ℕ | fenceF i ≤ n}

/-- Sloane's auxiliary sequence `b(n)` for `n ≥ 1`. -/
noncomputable def sloaneB (n : ℕ) : ℕ :=
  if n ≤ 28 then sloaneBInit.getD (n - 1) 0
  else
    let i := fenceIdx n
    fenceV i + sloaneF (n - fenceF i)

/-- Main theorem (OEIS A354767): for every `n ≥ 1`, the `n`-th index (1-based) where the
binary two-up sequence A354169 has Hamming weight `1` equals `b(n) + n`. -/
theorem main : ∀ a : ℕ → ℕ, IsBinaryTwoUp a → ∀ n : ℕ, 1 ≤ n →
    Nat.nth (fun k => hammingWeight (a k) = 1) (n - 1) = sloaneB n + n := by
  sorry

end OMA.S_oeis_a354767
