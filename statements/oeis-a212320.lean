import Mathlib

/-!
# A212320: Irregular triangle: T(n, k) = k! modulo prime(n), 1<k<prime(n), 1<n.

Source: https://oeis.org/A212320
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A212320 (Michel Marcus, Oct 25 2013): It is conjectured
that only first and second row have all terms distinct.

Conventions:
* The sequence has offset 2 (data 2, 2, 1, 4, 2, 6, 3, 1, 6, 2, 6, 2, ...).
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k).
* Row n (n >= 2, the offset) consists of k! mod prime(n) for 1 < k < prime(n); the first and
  second rows are n = 2 and n = 3. The conjecture says that for every n >= 4 the map k -> k! mod
  prime(n) is not injective on 1 < k < prime(n) (`Set.InjOn` on `Set.Ioo 1 (pr n)`).
-/

namespace OMA.S_oeis_a212320

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- The conjecture recorded in A212320. -/
theorem main : ∀ n : ℕ, 4 ≤ n →
    ¬ Set.InjOn (fun k : ℕ => k.factorial % pr n) (Set.Ioo 1 (pr n)) := by
  sorry

end OMA.S_oeis_a212320
