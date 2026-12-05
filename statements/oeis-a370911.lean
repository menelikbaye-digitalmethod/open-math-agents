import Mathlib

namespace OMA.S_oeis_a370911

/-- Decimal digits, least significant first. Reversing both words preserves the subsequence test. -/
abbrev digits (n : ℕ) := Nat.digits 10 n

/-- Huber's cancellation test: the numerator leaves one 1, the denominator
leaves the original digits of n in order, and the removed digit multisets agree. -/
def Admissible (n k : ℕ) : Prop :=
  0 < k ∧ (∀ e : ℕ, k ≠ 10^e) ∧ 1 ∈ digits k ∧
    (digits n).Sublist (digits (n*k)) ∧ ((1 :: digits (n*k)).Perm (digits k ++ digits n))

/-- The least admissible multiplier, with default 0 if there is no witness. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k | Admissible n k}

theorem main :
    (∀ (j : ℕ), (1 ≤ j) → a (10^j-1)=10^(2*j+1)+5*10^j-5) ∧
    (∀ (j : ℕ), (2 ≤ j) → a (10^j-9)=10^(2*j)+(10^j-1)/9) ∧
    (∀ j : ℕ, 6 ≤ j → let n := 4*(10^(j+1)+10^j-1)
      0 < a n ∧ a n ≤ 107725*10^(j-5)+6 ∧ 107725*10^(j-5)+6 < 10^(j+1)+1) ∧
    ¬ (∀ (j i : ℕ), (0 < j) → (1 ≤ i) → (i ≤ 9) → a (i*(10^(j+1)+10^j-1))=10^(j+1)+1) := by
  sorry

end OMA.S_oeis_a370911
