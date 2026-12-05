import OMAReductions.R_OeisA232194_conjecture_5_R1
import Mathlib.Algebra.IsPrimePow
import Mathlib.Algebra.Ring.Parity
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

-- Reduction OeisA232194.conjecture_5.R1.H2.R1 of step OeisA232194.conjecture_5.R1.H2
-- Credit: @Alewawa

namespace OMA.R_OeisA232194_conjecture_5_R1_H2_R1

private def quartic (n x : ℕ) : ℕ :=
  x ^ 4 + n * (n - x)

private def upperHalf (n : ℕ) : Finset ℕ :=
  Finset.Ico ((n + 1) / 2) n

private def primePowerArgs (n : ℕ) : Finset ℕ :=
  (upperHalf n).filter fun x => IsPrimePow (quartic n x)

private noncomputable def oddPowerArgs (n : ℕ) : Finset ℕ := by
  classical
  exact (upperHalf n).filter fun x =>
    ∃ a k : ℕ, 3 ≤ k ∧ Odd k ∧ a ^ k = quartic n x

/-- At least three arguments in the upper half give powers of primes. -/
def H1 : Prop :=
  ∀ n : ℕ, 1000 < n → 2 < (primePowerArgs n).card

/-- At most two arguments in the upper half give proper odd powers. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n → (oddPowerArgs n).card ≤ 2

private theorem quartic_ne_square {n x : ℕ} (hx : x ∈ upperHalf n) (a : ℕ) :
    quartic n x ≠ a ^ 2 := by
  have hxRange := Finset.mem_Ico.mp hx
  have hy : 0 < n - x := by omega
  have hxy : n - x ≤ x := by omega
  have hn : n ≤ 2 * x := by omega
  have hmul : n * (n - x) ≤ 2 * x * x := Nat.mul_le_mul hn hxy
  have hlower : (x ^ 2) ^ 2 < quartic n x := by
    have hpos : 0 < n * (n - x) := Nat.mul_pos (by omega) hy
    rw [quartic, ← pow_mul]
    change x ^ 4 < x ^ 4 + n * (n - x)
    omega
  have hupper : quartic n x < (x ^ 2 + 1) ^ 2 := by
    calc
      quartic n x ≤ x ^ 4 + 2 * x * x := Nat.add_le_add_left hmul _
      _ < (x ^ 2 + 1) ^ 2 := by
        ring_nf
        omega
  intro he
  by_cases h : a ≤ x ^ 2
  · have hsq := Nat.pow_le_pow_left h 2
    omega
  · have ha : x ^ 2 + 1 ≤ a := by omega
    have hsq := Nat.pow_le_pow_left ha 2
    omega

theorem main : H1 → H2 → OMA.R_OeisA232194_conjecture_5_R1.H2 := by
  classical
  intro h1 h2 n hn
  have hcard : (oddPowerArgs n).card < (primePowerArgs n).card :=
    lt_of_le_of_lt (h2 n hn) (h1 n hn)
  obtain ⟨x, hx, hxNotOdd⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hxData : x ∈ upperHalf n ∧ IsPrimePow (quartic n x) := Finset.mem_filter.mp hx
  obtain ⟨p, k, hp, hk, hpow⟩ := (isPrimePow_nat_iff _).mp hxData.2
  have hprime : (quartic n x).Prime := by
    by_cases hk1 : k = 1
    · simpa [hk1, ← hpow] using hp
    have hkOdd : Odd k := Nat.not_even_iff_odd.mp fun he => by
      rcases he with ⟨j, hj⟩
      have hs : quartic n x = (p ^ j) ^ 2 := by
        rw [← hpow, hj, pow_two, pow_add]
      exact quartic_ne_square hxData.1 _ hs
    have hkThree : 3 ≤ k := by
      obtain ⟨j, hj⟩ := hkOdd
      omega
    exact (hxNotOdd (Finset.mem_filter.mpr ⟨hxData.1, p, k, hkThree, hkOdd, hpow⟩)).elim
  have hxRange := Finset.mem_Ico.mp hxData.1
  refine ⟨x, n - x, by omega, by omega, by omega, hprime⟩

end OMA.R_OeisA232194_conjecture_5_R1_H2_R1
