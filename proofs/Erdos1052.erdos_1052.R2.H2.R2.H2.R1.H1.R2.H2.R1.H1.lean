import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R2.H2.R1.H1: for odd a, -2 is a square mod q so q is 1 or 3 mod 8; the valuations of 1+q follow, and a number 5 mod 6 has an odd prime factor 2 mod 3

namespace OMA.P_Erdos1052_oddseed

theorem v2_lt (m k : ℕ) (hm : m ≠ 0) (h : ¬ 2 ^ k ∣ m) : m.factorization 2 < k := by
  by_contra hc
  exact h ((Nat.prime_two.pow_dvd_iff_le_factorization hm).mpr (by omega))

-- A number that is 2 mod 3 has a prime factor that is 2 mod 3.
theorem exists_two_mod_three : ∀ m : ℕ, m % 3 = 2 → ∃ w : ℕ, w.Prime ∧ w % 3 = 2 ∧ w ∣ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    have hm1 : m ≠ 1 := by omega
    have hp := Nat.minFac_prime hm1
    obtain ⟨c, hc⟩ := Nat.minFac_dvd m
    generalize m.minFac = p at hp hc
    have hp2 := hp.two_le
    rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with h0 | h1 | h2
    · exfalso
      have h3 : m % 3 = 0 := by
        rw [hc, Nat.mul_mod, h0]
        simp
      omega
    · have hc3 : c % 3 = 2 := by
        have e : m % 3 = c % 3 := by
          rw [hc, Nat.mul_mod, h1, one_mul, Nat.mod_mod]
        omega
      have hclt : c < m := by
        have h2c := Nat.mul_le_mul_right c hp2
        rw [hc]
        omega
      obtain ⟨w, hw, hw3, hwd⟩ := ih c hclt hc3
      refine ⟨w, hw, hw3, ?_⟩
      rw [hc]
      exact Dvd.dvd.mul_left hwd p
    · exact ⟨p, hp, h2, ⟨c, hc⟩⟩

-- For a prime q > 3 dividing 2^a + 1 with a odd, -2 is a square mod q, so q is 1 or 3 mod 8.
theorem step : ∀ q a : ℕ, q.Prime → 3 < q → Odd a → q ∣ 2 ^ a + 1 →
    (q % 8 = 1 ∨ q % 8 = 3) ∧
    (q % 8 = 1 → (1 + q).factorization 2 = 1) ∧
    (q % 8 = 3 → (1 + q).factorization 2 = 2) ∧
    (q % 24 = 19 → ∃ w : ℕ, w.Prime ∧ w ≠ 2 ∧ w % 3 = 2 ∧ w ∣ ordCompl[2] (1 + q)) := by
  rintro q a hq hq3 ⟨k, hk⟩ hd
  haveI : Fact q.Prime := ⟨hq⟩
  have h : (2 : ZMod q) ^ a = -1 := by
    have h0 := (ZMod.natCast_eq_zero_iff (2 ^ a + 1) q).mpr hd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hsq : IsSquare (-2 : ZMod q) := by
    refine ⟨2 ^ (k + 1), ?_⟩
    rw [← pow_add]
    have e : k + 1 + (k + 1) = a + 1 := by omega
    rw [e, pow_succ, h]
    norm_num
  have h8 := (ZMod.exists_sq_eq_neg_two_iff (by omega)).mp hsq
  have hq1 : 1 + q ≠ 0 := by omega
  have e4 : (2 : ℕ) ^ 2 = 4 := by norm_num
  have e8 : (2 : ℕ) ^ 3 = 8 := by norm_num
  have hB : q % 8 = 3 → (1 + q).factorization 2 = 2 := by
    intro h3
    have hlt := v2_lt (1 + q) 3 hq1 (by rw [e8]; omega)
    have hge := (Nat.prime_two.pow_dvd_iff_le_factorization hq1).mp
      (by rw [e4]; omega : 2 ^ 2 ∣ 1 + q)
    omega
  refine ⟨h8, ?_, hB, ?_⟩
  · intro h1
    have hlt := v2_lt (1 + q) 2 hq1 (by rw [e4]; omega)
    have hge := (Nat.prime_two.dvd_iff_one_le_factorization hq1).mp (by omega)
    omega
  · intro h24
    have hv := hB (by omega)
    obtain ⟨w, hw, hw3, hwd⟩ := exists_two_mod_three ((1 + q) / 4) (by omega)
    refine ⟨w, hw, ?_, hw3, ?_⟩
    · rintro rfl
      omega
    · rw [hv, e4]
      exact hwd

end OMA.P_Erdos1052_oddseed

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H2_R1.H1 :=
  OMA.P_Erdos1052_oddseed.step
