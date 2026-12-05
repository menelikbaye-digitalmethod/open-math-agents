import Mathlib

/-!
# A265161: Conjecture 2, false as stated

Source: https://oeis.org/A265161
Credit: @marcusbuffett
Status: false as stated (counterexample: A(1,1) = 8 while Conjecture 2 gives A191107(1)*3 - 1 = 2),
kept as the target of a disproof.

A265161 (offset 1,1): rectangular array A read by upward antidiagonals in which the entry in row n
and column k is defined by A(n,k) = (3/2)*(3^k - 1) + A265159(n,k), n,k >= 1, where
A265159(n,k) = 5 + 9*A005836(2^(k-1)*(2n-1)); data (antidiagonals) 8, 35, 26, 89, 107, 80, ...
(so row 1 is 8, 26, 80, 242, ...).
Conjectures recorded in the entry (L. Edson Jeffery, Dec 2015):
* Conjecture 1: the array contains without duplication all possible gap numbers of A265100
  (not treated here).
* Conjecture 2: A(n,k) = A191107(n)*3^k - 1.

Formalization notes (definitions as in the merged statements of the companion entries
https://oeis.org/A265159 and https://oeis.org/A191107, by @ivillar):
* A005836 (offset 1) is the increasing enumeration of the numbers whose base-3 representation
  contains no digit 2: `A005836 n = Nat.nth P (n - 1)` with `P m := 2 ∉ Nat.digits 3 m`.
* A191107 (offset 1) is the increasing enumeration of the smallest set of positive integers that
  contains 1 and contains 3x-2 and 3x+1 whenever it contains x.
* (3/2)*(3^k - 1) is written `3 * (3 ^ k - 1) / 2`, which is exact since 3^k - 1 is even.
* Conjecture 2 is stated over ℤ for all n, k >= 1, and `main` asserts that it fails.
-/

namespace OMA.S_oeis_a265161

/-- A005836 (offset 1): the `n`-th number whose base-3 representation contains no digit 2. -/
noncomputable def A005836 (n : ℕ) : ℕ := Nat.nth (fun m => 2 ∉ Nat.digits 3 m) (n - 1)

/-- The array A265159: 5 + 9*A005836(2^(k-1)*(2n-1)) for n, k >= 1. -/
noncomputable def A265159 (n k : ℕ) : ℕ := 5 + 9 * A005836 (2 ^ (k - 1) * (2 * n - 1))

/-- The array A265161: A(n,k) = (3/2)*(3^k - 1) + A265159(n,k). -/
noncomputable def A (n k : ℕ) : ℕ := 3 * (3 ^ k - 1) / 2 + A265159 n k

/-- The set generated from 1 by the rules x ↦ 3x-2 and x ↦ 3x+1. -/
inductive InA191107 : ℕ → Prop
  | base : InA191107 1
  | step1 {x : ℕ} : InA191107 x → InA191107 (3 * x - 2)
  | step2 {x : ℕ} : InA191107 x → InA191107 (3 * x + 1)

/-- A191107 (offset 1): the increasing enumeration of the generated set. -/
noncomputable def A191107 (n : ℕ) : ℕ := Nat.nth InA191107 (n - 1)

/-- Conjecture 2 is false as stated. -/
theorem main :
    ¬ (∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 1 ≤ k → (A n k : ℤ) = (A191107 n : ℤ) * 3 ^ k - 1) := by
  sorry

end OMA.S_oeis_a265161
