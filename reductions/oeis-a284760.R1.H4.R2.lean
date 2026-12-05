import OMAReductions.R_oeis_a284760_R1

-- Reduction oeis-a284760.R1.H4.R2 of step oeis-a284760.R1.H4
-- Credit: @Alewawa

namespace OMA.R_oeis_a284760_R1_H4_R2

/-- Reflection of the odd power sum modulo p⁴. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p →
    (p : ℤ) ^ 4 ∣
      2 * (∑ i ∈ Finset.Ico 1 p, (i : ℤ) ^ (p - 2)) -
        ((p : ℤ) - 2) * (p : ℤ) * (∑ i ∈ Finset.Ico 1 p, (i : ℤ) ^ (p - 3))

/-- The even power sum modulo p³ after clearing the Bernoulli denominator. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p →
    (p : ℤ) ^ 3 ∣
      (bernoulli (p - 3)).den * (∑ i ∈ Finset.Ico 1 p, (i : ℤ) ^ (p - 3)) -
        (p : ℤ) * (bernoulli (p - 3)).num

/-- If p divides this Bernoulli numerator, it does so to the first power. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p →
    (p : ℤ) ∣ (bernoulli (p - 3)).num →
    ¬ (p : ℤ) ^ 2 ∣ (bernoulli (p - 3)).num

theorem main : H1 → H2 → H3 → OMA.R_oeis_a284760_R1.H4 := by
  intro h1 h2 h3 p hp hodd
  have hp2 : 2 ≤ p := hp.two_le
  obtain ⟨k, hk⟩ := hodd
  rcases (show p = 3 ∨ p = 5 ∨ 7 ≤ p by omega) with rfl | rfl | hp7
  · decide
  · decide
  intro hzero
  let evenSum : ℤ := ∑ i ∈ Finset.Ico 1 p, (i : ℤ) ^ (p - 3)
  have hpInt : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hsum : (p : ℤ) ^ 4 ∣ ∑ i ∈ Finset.Ico 1 p, (i : ℤ) ^ (p - 2) := by
    exact_mod_cast Nat.dvd_of_mod_eq_zero hzero
  have hweighted : (p : ℤ) ^ 4 ∣ ((p : ℤ) - 2) * (p : ℤ) * evenSum := by
    simpa only [sub_sub_cancel] using dvd_sub (dvd_mul_of_dvd_right hsum 2) (h1 p hp hp7)
  have hcancel : (p : ℤ) ^ 3 ∣ ((p : ℤ) - 2) * evenSum := by
    apply Int.dvd_of_mul_dvd_mul_left hpInt
    simpa only [← pow_succ', ← mul_assoc, mul_comm (p : ℤ) ((p : ℤ) - 2)] using hweighted
  have hcop : p.Coprime (p - 2) := hp.coprime_iff_not_dvd.mpr fun hd =>
    (not_le_of_gt (show p - 2 < p by omega)) (Nat.le_of_dvd (by omega) hd)
  have hcopInt : IsCoprime ((p : ℤ) ^ 3) ((p : ℤ) - 2) := by
    rw [Int.isCoprime_iff_nat_coprime, ← Nat.cast_ofNat (R := ℤ), ← Nat.cast_sub hp2]
    simpa using hcop.pow_left 3
  have heven := hcopInt.dvd_of_dvd_mul_left hcancel
  have hscaled := dvd_mul_of_dvd_right heven ((bernoulli (p - 3)).den : ℤ)
  have hmul : (p : ℤ) ^ 3 ∣ (p : ℤ) * (bernoulli (p - 3)).num := by
    simpa only [evenSum, sub_sub_cancel] using dvd_sub hscaled (h2 p hp hp7)
  have hnum : (p : ℤ) ^ 2 ∣ (bernoulli (p - 3)).num := by
    apply Int.dvd_of_mul_dvd_mul_left hpInt
    simpa only [← pow_succ'] using hmul
  exact h3 p hp hp7 ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hnum) hnum

end OMA.R_oeis_a284760_R1_H4_R2
