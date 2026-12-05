/-
OEIS A277056:
Least k such that any sufficiently long repunit multiplied by k is a pandigital
number in numerical base n.
Offset: 2,1
Data: 2,5,7,34,195,727,3724,9124,92115,338161,2780514,6871290,99000993

Conjecture (OEIS A277056, Formula):
Conjecture: for even n>4, a(n) = (n-2)*n^(n/2-1) + n^(n/2-2) + (n^(n/2)-1)/(n-1) + n/2 - 1.
-/
import Mathlib

namespace OMA.S_oeis_a277056

/-- The length-`L` repunit in base `n`: `1 + n + n^2 + ... + n^(L-1)`. -/
def repunit (n L : ℕ) : ℕ :=
  ∑ i ∈ Finset.range L, n ^ i

/-- `m` is pandigital in base `n` if every digit `0 <= d < n` occurs in its base-`n` expansion. -/
def IsPandigital (n m : ℕ) : Prop :=
  ∀ d : ℕ, d < n → d ∈ Nat.digits n m

/-- `A277056(n)`: least `k` such that `k * repunit n L` is base-`n` pandigital for all sufficiently large `L`. -/
noncomputable def a277056 (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ L0 : ℕ, ∀ L : ℕ, L0 ≤ L → IsPandigital n (k * repunit n L)}

theorem main :
    ∀ n : ℕ, Even n → 4 < n →
      a277056 n = (n - 2) * n ^ (n / 2 - 1) + n ^ (n / 2 - 2) +
        (n ^ (n / 2) - 1) / (n - 1) + n / 2 - 1 := by
  sorry

end OMA.S_oeis_a277056
