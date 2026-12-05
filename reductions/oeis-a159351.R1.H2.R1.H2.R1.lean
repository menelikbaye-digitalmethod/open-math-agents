import OMAReductions.R_oeis_a159351_R1_H2_R1

-- Reduction oeis-a159351.R1.H2.R1.H2.R1 of step oeis-a159351.R1.H2.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a159351_R1_H2_R1_H2_R1

private def norm (n a : ℕ) : ℕ :=
  a ^ 2 + (2 * n + 1 - a) ^ 2

private def countBound (n : ℕ) : ℕ :=
  n / (2 * (Nat.log 2 n + 1))

/-- A lower bound for the number of norms with no prime factor at most `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2000 < n →
    countBound n ≤
      ((Finset.Icc 1 n).filter fun a => n < (norm n a).minFac).card

/-- An upper bound for the number of those norms that are products of two primes. -/
def H2 : Prop :=
  ∀ n : ℕ, 2000 < n →
    ((Finset.Icc 1 n).filter fun a =>
      n < (norm n a).minFac ∧
        ((norm n a) / (norm n a).minFac).Prime).card < countBound n

private theorem prime_of_large_minFac {n m : ℕ} (hn : 2000 < n)
    (hm : 0 < m) (hbound : m ≤ (2 * n + 1) ^ 2) (hp : n < m.minFac)
    (hq : ¬ (m / m.minFac).Prime) : m.Prime := by
  by_contra hmprime
  let p := m.minFac
  let q := m / p
  have hnp : n < p := hp
  have hpq : p ≤ q := Nat.minFac_le_div hm hmprime
  have hmul : p * q = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  have hqdvd : q ∣ m := ⟨p, by simpa [mul_comm] using hmul.symm⟩
  have hqNe : q ≠ 1 := by omega
  have hmin : p ≤ q.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime hqNe).two_le
      ((Nat.minFac_dvd q).trans hqdvd)
  have hsq : q.minFac ^ 2 ≤ q := Nat.minFac_sq_le_self (by omega) hq
  have hlower : (n + 1) ^ 3 ≤ m := calc
    (n + 1) ^ 3 = (n + 1) * (n + 1) ^ 2 := by ring
    _ ≤ p * q := Nat.mul_le_mul (by omega)
      ((Nat.pow_le_pow_left (show n + 1 ≤ q.minFac by omega) 2).trans hsq)
    _ = m := hmul
  have hcomparison : (2 * n + 1) ^ 2 < (n + 1) ^ 3 := calc
    (2 * n + 1) ^ 2 ≤ (2 * (n + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ = 4 * (n + 1) ^ 2 := by ring
    _ < (n + 1) * (n + 1) ^ 2 :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = (n + 1) ^ 3 := by ring
  omega

theorem main : H1 → H2 → OMA.R_oeis_a159351_R1_H2_R1.H2 := by
  intro h1 h2 n _ _ hn
  obtain ⟨a, ha, ha'⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (lt_of_lt_of_le (h2 n hn) (h1 n hn))
  obtain ⟨haRange, hp⟩ := Finset.mem_filter.mp ha
  obtain ⟨haPos, haLe⟩ := Finset.mem_Icc.mp haRange
  have hq : ¬ ((norm n a) / (norm n a).minFac).Prime :=
    fun h => ha' (Finset.mem_filter.mpr ⟨haRange, hp, h⟩)
  let b := 2 * n + 1 - a
  have hab : a + b = 2 * n + 1 := by dsimp [b]; omega
  have hablt : a < b := by omega
  refine ⟨a, b, by omega, hablt, hab, ?_⟩
  change (norm n a).Prime
  apply prime_of_large_minFac hn _ _ hp hq
  · change 0 < a ^ 2 + b ^ 2
    have ha0 : 0 < a := by omega
    positivity
  · change a ^ 2 + b ^ 2 ≤ (2 * n + 1) ^ 2
    rw [← hab]
    nlinarith

end OMA.R_oeis_a159351_R1_H2_R1_H2_R1
