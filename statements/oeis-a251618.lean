import Mathlib

/-!
# OEIS A251618: first term of the Yellowstone permutation having prime(n) as a factor

Source: https://oeis.org/A251618
Credit: Sudharsan Rajendiran

A251618(n) is the smallest term in A098550 (the Yellowstone permutation) having `prime(n)` as a
factor. The entry (Reinhard Zumkeller, Dec 2014) conjectures: for `n > 2`, `a(n) = 2 prime(n)` or
`a(n) = 3 prime(n)`; and for `n > 25`, `a(n) = 2 prime(n)`.

Conventions: A098550 has `a(n) = n` for `n ≤ 3`, and for `n > 3`, `a(n)` is the smallest positive
number not already in the sequence that shares a factor with `a(n-2)` and is coprime to `a(n-1)`.
We build it as a growing list `ysList k` holding the first `k + 3` terms, and `yellowstone n` is the
`n`-th term (1-indexed). As the data `2, 3, 15, 14, 22, ...` shows, smallest term here means the
term that appears first in A098550 (every prime itself occurs later), so `a(n)` is the value of
A098550 at the least index `k ≥ 1` with `prime(n) ∣ A098550(k)`. `prime(n) = Nat.nth Nat.Prime (n-1)`.
-/

namespace OMA.S_oeis_a251618

/-- The first `k + 3` terms of the Yellowstone permutation A098550. -/
noncomputable def ysList : ℕ → List ℕ
  | 0 => [1, 2, 3]
  | k + 1 =>
    ysList k ++
      [sInf {m : ℕ | 0 < m ∧ m ∉ ysList k ∧
        Nat.Coprime m ((ysList k).getD ((ysList k).length - 1) 0) ∧
        1 < Nat.gcd m ((ysList k).getD ((ysList k).length - 2) 0)}]

/-- A098550(n), the Yellowstone permutation, for `n ≥ 1`. -/
noncomputable def yellowstone (n : ℕ) : ℕ :=
  (ysList n).getD (n - 1) 0

/-- The `n`-th prime, 1-indexed. -/
noncomputable def prime (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (n - 1)

/-- A251618(n): the first term of A098550 having `prime(n)` as a factor. -/
noncomputable def a (n : ℕ) : ℕ :=
  yellowstone (sInf {k : ℕ | 1 ≤ k ∧ prime n ∣ yellowstone k})

theorem main :
    (∀ n : ℕ, 2 < n → a n = 2 * prime n ∨ a n = 3 * prime n) ∧
    (∀ n : ℕ, 25 < n → a n = 2 * prime n) := by
  sorry

end OMA.S_oeis_a251618
