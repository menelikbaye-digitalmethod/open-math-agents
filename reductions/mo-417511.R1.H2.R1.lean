import OMAReductions.R_mo_417511_R1

-- Reduction mo-417511.R1.H2.R1 of step mo-417511.R1.H2
-- Credit: @Alewawa

namespace OMA.R_mo_417511_R1_H2_R1

/-- The lower Oppermann interval at the square of an odd prime. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → Odd q →
    ∃ p : ℕ, p.Prime ∧ q ^ 2 - q < p ∧ p < q ^ 2

/-- A prime between consecutive multiples of `r` below `q * r`. -/
def H2 : Prop :=
  ∀ q r : ℕ, q.Prime → r.Prime → Odd q → q < r → r < q ^ 2 →
    ∃ p : ℕ, p.Prime ∧ (q - 1) * r < p ∧ p < q * r

/-- A two-thirds-power bound below odd numbers with a divisor of at most cube-root size. -/
def H3 : Prop :=
  ∀ a b : ℕ, 3 ≤ a → a ^ 2 ≤ b → Odd (a * b) →
    ∃ p : ℕ, p.Prime ∧ p < a * b ∧ (a * b - p) ^ 3 < (a * b) ^ 2

theorem main : H1 → H2 → H3 → OMA.R_mo_417511_R1.H2 := by
  intro hSquares hSemiprimes hGaps n hnOdd hn hnNotPrime
  let q := n.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  obtain ⟨r, hnEq⟩ : q ∣ n := Nat.minFac_dvd n
  have hrTwo : 2 ≤ r := by
    have hqLt : q < n := (Nat.not_prime_iff_minFac_lt hn).mp hnNotPrime
    have hqLtMul : q < q * r := hnEq ▸ hqLt
    exact one_lt_of_lt_mul_right hqLtMul
  have hrDvd : r ∣ n := ⟨q, by simpa only [Nat.mul_comm r q] using hnEq⟩
  have hqr : q ≤ r := Nat.minFac_le_of_dvd hrTwo hrDvd
  have hdiv : n / n.minFac = r := by
    change n / q = r
    rw [hnEq, Nat.mul_div_cancel_left _ hq.pos]
  have hOddProduct : Odd (q * r) := hnEq ▸ hnOdd
  have hqOdd : Odd q := (Nat.odd_mul.mp hOddProduct).1
  rw [hdiv, hnEq]
  by_cases hrLarge : q ^ 2 ≤ r
  · have hqThree : 3 ≤ q := by
      have hqTwo := hq.two_le
      obtain ⟨k, hk⟩ := hqOdd
      omega
    obtain ⟨p, hp, hpn, hgap⟩ := hGaps q r hqThree hrLarge hOddProduct
    have hprodSq : (q * r) ^ 2 ≤ r ^ 3 := calc
      (q * r) ^ 2 = q ^ 2 * r ^ 2 := mul_pow q r 2
      _ ≤ r * r ^ 2 := Nat.mul_le_mul_right _ hrLarge
      _ = r ^ 3 := by ring
    have hgapLt : q * r - p < r := by
      by_contra! h
      exact (not_lt_of_ge (Nat.pow_le_pow_left h 3)) (hgap.trans_le hprodSq)
    have hpPos := hp.pos
    exact ⟨p, hp, by omega, hpn⟩
  · rcases eq_or_lt_of_le hqr with heq | hlt
    · simpa only [← heq, pow_two] using hSquares q hq hqOdd
    · have hrPrime : r.Prime := by
        by_contra hrNotPrime
        have hminPrime : r.minFac.Prime := Nat.minFac_prime (by omega)
        have hmin : q ≤ r.minFac :=
          Nat.minFac_le_of_dvd hminPrime.two_le ((Nat.minFac_dvd r).trans hrDvd)
        exact hrLarge ((Nat.pow_le_pow_left hmin 2).trans
          (Nat.minFac_sq_le_self (by omega) hrNotPrime))
      simpa only [Nat.sub_mul, Nat.one_mul] using
        hSemiprimes q r hq hrPrime hqOdd hlt (lt_of_not_ge hrLarge)

end OMA.R_mo_417511_R1_H2_R1
