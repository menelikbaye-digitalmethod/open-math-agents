import OMAReductions.R_oeis_a174341_R1

-- Reduction oeis-a174341.R1.H2.R1 of step oeis-a174341.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a174341_R1_H2_R1

open OMA.S_oeis_a174341

/-- Prime divisors of a positive even-index Bernoulli denominator satisfy the
von Staudt–Clausen index condition. -/
def H1 : Prop :=
  ∀ n p : ℕ, 0 < n → Even n → p.Prime → p ∣ (bernoulli' n).den → (p - 1) ∣ n

/-- The local Bernoulli numerator congruence at a prime dividing the denominator. -/
def H2 : Prop :=
  ∀ n p : ℕ, 0 < n → Even n → p.Prime → ∀ d : ℤ,
    ((bernoulli' n).den : ℤ) = (p : ℤ) * d → (p : ℤ) ∣ (bernoulli' n).num + d

/-- The Korselt and Giuga divisibility conditions are incompatible for a
squarefree composite. -/
def H3 : Prop :=
  ∀ m : ℕ, 1 < m → ¬ m.Prime → Squarefree m →
    (∀ p : ℕ, p.Prime → p ∣ m → (p - 1) ∣ (m - 1)) →
    (∀ p : ℕ, p.Prime → p ∣ m → p ∣ (m / p - 1)) → False

private theorem integral_data (n : ℕ) (h : (q n).den = 1) :
    ∃ d : ℤ, ((bernoulli' n).den : ℤ) = ((n : ℤ) + 1) * d ∧
      ((n : ℤ) + 1) ∣ (bernoulli' n).num + d := by
  have hq := (Rat.den_eq_one_iff (q n)).mp h
  have hm : (n : ℚ) + 1 ≠ 0 := by positivity
  have hEqQ : ((n : ℚ) + 1) * ((bernoulli' n).num : ℚ) + ((bernoulli' n).den : ℚ) =
      ((n : ℚ) + 1) ^ 2 * ((q n).num : ℚ) := by
    rw [hq]
    unfold q
    field_simp
  have hEq : ((n : ℤ) + 1) * (bernoulli' n).num + ((bernoulli' n).den : ℤ) =
      ((n : ℤ) + 1) ^ 2 * (q n).num := by
    exact_mod_cast hEqQ
  refine ⟨((n : ℤ) + 1) * (q n).num - (bernoulli' n).num, ?_, ?_⟩
  · linear_combination hEq
  · exact ⟨(q n).num, by ring⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a174341_R1.H2 := by
  intro h1 h2 h3 n hn ho hnp hsq hq
  have he : Even n := by
    rcases Nat.even_or_odd n with he | hnOdd
    · exact he
    · exact ((Nat.not_even_iff_odd.mpr ho) hnOdd.add_one).elim
  obtain ⟨d, hden, hsum⟩ := integral_data n hq
  have hmD : n + 1 ∣ (bernoulli' n).den := by
    exact_mod_cast (show ((n : ℤ) + 1) ∣ ((bernoulli' n).den : ℤ) from ⟨d, hden⟩)
  apply h3 (n + 1) (by omega) hnp hsq
  · intro p hp hpm
    simpa using h1 n p hn he hp (hpm.trans hmD)
  · intro p hp hpm
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hpD : (p : ℤ) ∣ ((bernoulli' n).den : ℤ) :=
      Int.natCast_dvd_natCast.mpr (hpm.trans hmD)
    have hpmZ : (p : ℤ) ∣ (n : ℤ) + 1 := by exact_mod_cast hpm
    have hpSum := hpmZ.trans hsum
    have hfactor : ((n : ℤ) + 1) = (p : ℤ) * (((n + 1) / p : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_mul_cancel hpm).symm.trans (mul_comm _ _)
    have hlocal := h2 n p hn he hp ((((n + 1) / p : ℕ) : ℤ) * d) (by
      rw [hden, hfactor, mul_assoc])
    have hproduct : (p : ℤ) ∣ ((((n + 1) / p : ℕ) : ℤ) - 1) * d := by
      rw [sub_mul, one_mul]
      simpa only [add_sub_add_left_eq_sub] using dvd_sub hlocal hpSum
    have hpd : ¬ (p : ℤ) ∣ d := by
      intro hpd
      have hpN : (p : ℤ) ∣ (bernoulli' n).num := by simpa using dvd_sub hpSum hpd
      have hg := Int.dvd_gcd hpN hpD
      change p ∣ (bernoulli' n).num.natAbs.gcd (bernoulli' n).den at hg
      rw [(bernoulli' n).reduced.gcd_eq_one] at hg
      exact hp.prime.not_dvd_one hg
    have hgiuga := (hpZ.dvd_or_dvd hproduct).resolve_right hpd
    have hquot : 1 ≤ (n + 1) / p :=
      Nat.div_pos (Nat.le_of_dvd (by omega) hpm) hp.pos
    rw [← Int.ofNat_one, ← Int.ofNat_sub hquot] at hgiuga
    exact Int.natCast_dvd_natCast.mp hgiuga

end OMA.R_oeis_a174341_R1_H2_R1
