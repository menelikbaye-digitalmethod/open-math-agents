import OMAReductions.R_oeis_a159804_R1

-- Reduction oeis-a159804.R1.H2.R1 of step oeis-a159804.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a159804_R1_H2_R1

/-- A lower bound on the count of integers with no prime factor at most `m / 2`. -/
def H1 : Prop :=
  ∀ m : ℕ, 2001 ≤ m → Odd m →
    m / (3 * m.log2) <
      ((Finset.Ioc (m ^ 2) (m ^ 2 + m)).filter
        (fun q => m / 2 < q.minFac)).card

/-- An upper bound on the count of semiprimes with both factors above `m / 2`. -/
def H2 : Prop :=
  ∀ m : ℕ, 2001 ≤ m → Odd m →
    ((Finset.Ioc (m ^ 2) (m ^ 2 + m)).filter
      (fun q => m / 2 < q.minFac ∧ (q / q.minFac).Prime)).card ≤
        m / (3 * m.log2)

theorem main : H1 → H2 → OMA.R_oeis_a159804_R1.H2 := by
  intro h1 h2 n hn
  let m := 2 * n - 1
  have hm : 2001 ≤ m := by dsimp [m]; omega
  have hodd : Odd m := ⟨n - 1, by dsimp [m]; omega⟩
  obtain ⟨q, hq, hqNotSemiprime⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card ((h2 m hm hodd).trans_lt (h1 m hm hodd))
  obtain ⟨hqInterval, hqRough⟩ := Finset.mem_filter.mp hq
  obtain ⟨hqLower, hqUpper⟩ := Finset.mem_Ioc.mp hqInterval
  have hPrime : q.Prime := by
    by_contra hComposite
    let p := q.minFac
    let r := q / p
    have hmSq : m ≤ m ^ 2 := by simpa [pow_two] using Nat.le_mul_self m
    have hqPos : 0 < q := by omega
    have hpPrime : p.Prime := Nat.minFac_prime (by omega)
    have hpLeR : p ≤ r := Nat.minFac_le_div hqPos hComposite
    have hrPos : 0 < r := hpPrime.pos.trans_le hpLeR
    have hrp : r * p = q := Nat.div_mul_cancel (Nat.minFac_dvd q)
    have hrPrime : r.Prime := by
      by_contra hrComposite
      have hrDvd : r ∣ q := ⟨p, hrp.symm⟩
      have hpLeMin : p ≤ r.minFac :=
        Nat.minFac_le_of_dvd (Nat.minFac_prime (by have := hpPrime.two_le; omega)).two_le
          ((Nat.minFac_dvd r).trans hrDvd)
      have hpSq : p ^ 2 ≤ r :=
        (Nat.pow_le_pow_left hpLeMin 2).trans (Nat.minFac_sq_le_self hrPos hrComposite)
      have hpLarge : m + 1 ≤ 2 * p := by change m / 2 < p at hqRough; omega
      have hpBound : 2 * (m + 1) ≤ p ^ 2 := by
        nlinarith [Nat.mul_le_mul_right p (show 4 ≤ p by omega)]
      have hCube : m ^ 2 + m < p * p ^ 2 := by
        calc
          m ^ 2 + m < (m + 1) * (m + 1) := by nlinarith
          _ ≤ (2 * p) * (m + 1) := Nat.mul_le_mul_right _ hpLarge
          _ ≤ p * p ^ 2 := by nlinarith [Nat.mul_le_mul_left p hpBound]
      have hCubeLe : p * p ^ 2 ≤ q := by
        rw [← hrp, mul_comm p (p ^ 2)]
        exact Nat.mul_le_mul_right p hpSq
      exact (not_lt_of_ge (hCubeLe.trans hqUpper)) hCube
    exact hqNotSemiprime (Finset.mem_filter.mpr ⟨hqInterval, hqRough, hrPrime⟩)
  have hSucc : 2 * n = m + 1 := by dsimp [m]; omega
  refine ⟨q, hPrime, hqLower, ?_⟩
  change q + m < (2 * n) ^ 2
  rw [hSucc]
  nlinarith

end OMA.R_oeis_a159804_R1_H2_R1
