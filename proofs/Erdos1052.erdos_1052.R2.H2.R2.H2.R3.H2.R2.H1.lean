import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R2

-- Step Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H2.R2
-- Credit: @alecsadl3r-eng
-- H1 := ∀ Y : ℕ, ∀ t : ℕ,     ordCompl[2] (1 + t) ≠ 1 →     (¬ ∃ v ∈ Finset.Icc 3 Y, v.Prime ∧ v ∣ 1 + t) →     ((ordCompl[2] (1 + t)).Prime ∧ Y < ordCompl[2] (1 + t)) ∨     (∃ v w : ℕ, v.Prime ∧ w.Prime ∧ Y < v ∧ Y < w ∧ v * w ∣ ordCompl[2] (1 + t))

theorem E1052_odd_part_prime_or_two_large (Y t : ℕ)
    (hne : (1 + t) / 2 ^ (1 + t).factorization 2 ≠ 1)
    (hno : ¬ ∃ v ∈ Finset.Icc 3 Y, v.Prime ∧ v ∣ 1 + t) :
    (((1 + t) / 2 ^ (1 + t).factorization 2).Prime ∧
        Y < (1 + t) / 2 ^ (1 + t).factorization 2) ∨
    (∃ v w : ℕ, v.Prime ∧ w.Prime ∧ Y < v ∧ Y < w ∧
        v * w ∣ (1 + t) / 2 ^ (1 + t).factorization 2) := by
  have hpos : 1 + t ≠ 0 := by omega
  have hmd : (1 + t) / 2 ^ (1 + t).factorization 2 ∣ 1 + t := Nat.ordCompl_dvd (1 + t) 2
  have hm2 : ¬ 2 ∣ (1 + t) / 2 ^ (1 + t).factorization 2 :=
    Nat.not_dvd_ordCompl Nat.prime_two hpos
  generalize (1 + t) / 2 ^ (1 + t).factorization 2 = m at hne hmd hm2 ⊢
  have key : ∀ v : ℕ, v.Prime → v ∣ m → Y < v := by
    intro v hv hvm
    by_contra hle
    have hv2 : v ≠ 2 := by
      rintro rfl
      exact hm2 hvm
    have h2 : 2 ≤ v := hv.two_le
    exact hno ⟨v, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hv, hvm.trans hmd⟩
  have hv : m.minFac.Prime := Nat.minFac_prime hne
  obtain ⟨k, hk⟩ := Nat.minFac_dvd m
  by_cases hk1 : k = 1
  · left
    have hmm : m = m.minFac := by
      rw [hk1, mul_one] at hk
      exact hk
    have hmp : m.Prime := by
      rw [hmm]
      exact hv
    exact ⟨hmp, key m hmp dvd_rfl⟩
  · right
    have hw : k.minFac.Prime := Nat.minFac_prime hk1
    have hkm : k ∣ m := Dvd.intro_left _ hk.symm
    have hd : m.minFac * k.minFac ∣ m.minFac * k := Nat.mul_dvd_mul_left _ (Nat.minFac_dvd k)
    exact ⟨m.minFac, k.minFac, hv, hw, key _ hv (Nat.minFac_dvd m),
      key _ hw ((Nat.minFac_dvd k).trans hkm), hd.trans (dvd_of_eq hk.symm)⟩

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R2.H1 := by
  intro Y t hne hno
  exact E1052_odd_part_prime_or_two_large Y t hne hno
