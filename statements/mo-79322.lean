import Mathlib

/-!
# Nearest factors on either side of a threshold

Source: https://mathoverflow.net/questions/79322
Credit: @marcusbuffett
-/

namespace OMA.S_mo_79322

/-- Test the positive integers through the square root. For each successful
test, retain both the divisor and its complementary divisor. -/
def pairedDivisors (n : ℕ) : Finset ℕ :=
  let small := (Finset.Icc 1 n.sqrt).filter (fun d => d ∣ n)
  small ∪ small.image (n / ·)

theorem main : ∀ (n m : ℕ), 0 < n →
    (∀ d, d ∈ pairedDivisors n ↔ d ∣ n) ∧
    (∀ h : ((pairedDivisors n).filter (· < m)).Nonempty,
      IsGreatest {d : ℕ | d ∣ n ∧ d < m} (((pairedDivisors n).filter (· < m)).max' h)) ∧
    (∀ h : ((pairedDivisors n).filter (m < ·)).Nonempty,
      IsLeast {d : ℕ | d ∣ n ∧ m < d} (((pairedDivisors n).filter (m < ·)).min' h)) := by
  sorry

end OMA.S_mo_79322
