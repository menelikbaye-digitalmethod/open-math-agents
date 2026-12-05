import OMAReductions.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R1

-- Reduction Erdos11.erdos_11.variants.not_four_dvd.R1.H2.R1.H2.R1 of step Erdos11.erdos_11.variants.not_four_dvd.R1.H2.R1.H2
-- Credit: @Alewawa

namespace OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 500 < m → m % 2 = 1 → 3 ∣ m →
    ¬ Squarefree (2 * m - 1) →
    ∃ j : ℕ, 0 < j ∧ 2 ^ j < m ∧
      ∀ p : ℕ, p.Prime → 5 ≤ p → ¬ p * p ∣ m - 2 ^ j

def H2 : Prop :=
  ∀ m : ℕ, 500 < m → m % 2 = 1 → ¬ 3 ∣ m →
    ¬ Squarefree (2 * m - 1) →
    ∃ j : ℕ, 0 < j ∧ 2 ^ j < m ∧ m % 9 ≠ (2 : ℕ) ^ (j % 6) % 9 ∧
      ∀ p : ℕ, p.Prime → 5 ≤ p → ¬ p * p ∣ m - 2 ^ j

private theorem pow_two_mod_nine (j : ℕ) :
    (2 : ℕ) ^ j ≡ 2 ^ (j % 6) [MOD 9] := by
  have hcycle : (2 : ℕ) ^ 6 ≡ 1 [MOD 9] := by decide
  calc
    (2 : ℕ) ^ j = 2 ^ (j % 6) * (2 ^ 6) ^ (j / 6) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ 2 ^ (j % 6) * 1 ^ (j / 6) [MOD 9] :=
      (hcycle.pow (j / 6)).mul_left _
    _ = _ := by simp

private theorem lift_squarefree_difference {m j : ℕ} (hm : m % 2 = 1)
    (hj : 0 < j) (hlt : 2 ^ j < m) (h9 : ¬ 9 ∣ m - 2 ^ j)
    (hlarge : ∀ p : ℕ, p.Prime → 5 ≤ p → ¬ p * p ∣ m - 2 ^ j) :
    ∃ k l : ℕ, Squarefree k ∧ 2 * m = k + 2 ^ l := by
  have hsum : m - 2 ^ j + 2 ^ j = m := Nat.sub_add_cancel hlt.le
  have heven : 2 ∣ (2 : ℕ) ^ j := dvd_pow_self 2 hj.ne'
  have hodd : ¬ 2 ∣ m - 2 ^ j := by
    intro hd
    have hmEven : 2 ∣ m := hsum ▸ dvd_add hd heven
    have hmMod := Nat.mod_eq_zero_of_dvd hmEven
    omega
  have hs : Squarefree (m - 2 ^ j) := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp
    rcases hp.eq_two_or_odd with rfl | hpOdd
    · exact fun hd => hodd (dvd_of_mul_right_dvd hd)
    by_cases hp3 : p = 3
    · subst p
      exact h9
    have hpLower := hp.two_le
    exact hlarge p hp (by omega)
  refine ⟨2 * (m - 2 ^ j), j + 1, ?_, ?_⟩
  · exact Nat.squarefree_mul_iff.mpr
      ⟨Nat.prime_two.coprime_iff_not_dvd.mpr hodd, Nat.prime_two.squarefree, hs⟩
  · rw [pow_succ', ← Nat.mul_add, hsum]

theorem main : H1 → H2 → OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R1.H2 := by
  intro hDiv3 hNotDiv3 n hn hbig
  let m := n / 2
  have hnm : n = 2 * m := by
    dsimp [m]
    omega
  have hm : m % 2 = 1 := by omega
  have hmBig : 500 < m := by omega
  rw [hnm]
  by_cases h0 : Squarefree (2 * m - 1)
  · refine ⟨2 * m - 1, 0, h0, ?_⟩
    simp only [pow_zero]
    omega
  by_cases h3 : 3 ∣ m
  · obtain ⟨j, hj, hlt, hlarge⟩ := hDiv3 m hmBig hm h3 h0
    refine lift_squarefree_difference hm hj hlt ?_ hlarge
    intro h9
    have hd : 3 ∣ m - 2 ^ j := dvd_trans (by decide : 3 ∣ 9) h9
    have hsum : 3 ∣ m - 2 ^ j + 2 ^ j := by
      rwa [Nat.sub_add_cancel hlt.le]
    have hpow : 3 ∣ (2 : ℕ) ^ j := (Nat.dvd_add_iff_right hd).mpr hsum
    exact (by decide : ¬ 3 ∣ (2 : ℕ)) (Nat.prime_three.dvd_of_dvd_pow hpow)
  · obtain ⟨j, hj, hlt, hres, hlarge⟩ := hNotDiv3 m hmBig hm h3 h0
    refine lift_squarefree_difference hm hj hlt ?_ hlarge
    intro h9
    have hmod := (Nat.modEq_iff_dvd' hlt.le).mpr h9
    exact hres (hmod.symm.trans (pow_two_mod_nine j))

end OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R1_H2_R1
