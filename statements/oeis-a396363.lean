import Mathlib

/-!
# Record lengths of matching terminal digits in different bases

Source: https://oeis.org/A396363
Conjecture: Charles L. Hohn

Nat.digits lists digits from right to left, so equal prefixes of the
lists give equal terminal digit blocks. A pair witnesses the record
when it attains the maximum at that integer, exceeding every earlier
positive integer's maximum. We order the two bases by size.
-/

namespace OMA.S_oeis_a396363

def SharesDigits (n b c k : ℕ) : Prop :=
  2 ≤ b ∧ b < c ∧ k ≤ (Nat.digits b n).length ∧
    k ≤ (Nat.digits c n).length ∧ (Nat.digits b n).take k = (Nat.digits c n).take k

def OtherBaseRecord (n : ℕ) : Prop :=
  0 < n ∧ ∃ b c k : ℕ, SharesDigits n b c k ∧ (b ≠ 2 ∨ c ≠ 3) ∧
    (∀ u v l : ℕ, SharesDigits n u v l → l ≤ k) ∧
    (∀ m : ℕ, 0 < m → m < n → ∀ u v l : ℕ, SharesDigits m u v l → l < k)

theorem main :
    IsGreatest {n : ℕ | OtherBaseRecord n} 65664 := by
  sorry

end OMA.S_oeis_a396363
