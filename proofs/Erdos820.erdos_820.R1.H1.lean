import OMAReductions.R_Erdos820_erdos_820_R1

/-! Proof of H1 for Erdos820.erdos_820.R1. -/

private lemma pow_sub_one_dvd_iff_mod {a n p : ℕ} (ha : 1 ≤ a) (hp : 2 ≤ p) :
    p ∣ a ^ n - 1 ↔ a ^ n % p = 1 := by
  have h1 : 1 ≤ a ^ n := Nat.one_le_pow n a ha
  constructor
  · intro ⟨q, hq⟩
    have ha_eq : a ^ n = p * q + 1 := by omega
    rw [ha_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  · intro hmod
    have hdiv := Nat.div_add_mod (a ^ n) p
    refine ⟨a ^ n / p, by omega⟩

theorem OMA.solution : OMA.R_Erdos820_erdos_820_R1.H1 := by
  intro h2
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨n, hnN, hn1, hcop⟩ := h2 (N + 1)
  refine ⟨n, ?_, by omega⟩
  have hcop_nat : Nat.Coprime (2 ^ n - 1) (3 ^ n - 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    let p := (Nat.gcd (2 ^ n - 1) (3 ^ n - 1)).minFac
    have hp : p.Prime := Nat.minFac_prime hne
    have hp_dvd : p ∣ Nat.gcd (2 ^ n - 1) (3 ^ n - 1) := Nat.minFac_dvd _
    have hp2 : p ∣ 2 ^ n - 1 := dvd_trans hp_dvd (Nat.gcd_dvd_left _ _)
    have hp3 : p ∣ 3 ^ n - 1 := dvd_trans hp_dvd (Nat.gcd_dvd_right _ _)
    have hm2 : 2 ^ n % p = 1 := (pow_sub_one_dvd_iff_mod (by omega) hp.two_le).mp hp2
    have hm3 : 3 ^ n % p = 1 := (pow_sub_one_dvd_iff_mod (by omega) hp.two_le).mp hp3
    have hne2 : p ≠ 2 := by
      intro hp_eq
      rw [hp_eq] at hm2
      have h2dvd : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
      have : 2 ^ n % 2 = 0 := Nat.mod_eq_zero_of_dvd h2dvd
      omega
    have hne3 : p ≠ 3 := by
      intro hp_eq
      rw [hp_eq] at hm3
      have h3dvd : 3 ∣ 3 ^ n := dvd_pow_self 3 (by omega)
      have : 3 ^ n % 3 = 0 := Nat.mod_eq_zero_of_dvd h3dvd
      omega
    have hp5 : 5 ≤ p := by
      have hp2le := hp.two_le
      have hne4 : p ≠ 4 := fun h => by rw [h] at hp; exact absurd hp (by decide)
      omega
    rcases hcop p hp hp5 with h1 | h2'
    · exact h1 hm2
    · exact h2' hm3
  show Erdos820.H n = 3
  unfold Erdos820.H
  apply le_antisymm
  · exact Nat.sInf_le (s := {l : ℕ | ∃ k : ℕ, 2 ≤ k ∧ k < l ∧ Nat.Coprime (k ^ n - 1) (l ^ n - 1)}) ⟨2, le_rfl, by omega, hcop_nat⟩
  · apply le_csInf (⟨3, 2, le_rfl, by omega, hcop_nat⟩ :
      {l : ℕ | ∃ k : ℕ, 2 ≤ k ∧ k < l ∧ Nat.Coprime (k ^ n - 1) (l ^ n - 1)}.Nonempty)
    rintro l ⟨k, hk2, hkl, -⟩
    omega
