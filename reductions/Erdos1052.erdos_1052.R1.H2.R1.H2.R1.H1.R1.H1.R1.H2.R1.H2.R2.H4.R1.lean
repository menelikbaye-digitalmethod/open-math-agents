import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2
import Mathlib.Algebra.Ring.GeomSum

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H4_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 256 ≤ padicValNat 2 n → 256 ∣ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → ¬ 7933 ^ 2 ∣ n →
    (∃ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 1536 = 1025) →
    padicValNat 2 n % 512 = 256 →
    2 ^ 256 + 1 ∣ 2 ^ padicValNat 2 n + 1 →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 256 ≤ padicValNat 2 n → 256 ∣ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → ¬ 7933 ^ 2 ∣ n →
    (∃ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 1536 = 1025) →
    padicValNat 2 n % 1024 = 512 →
    2 ^ 512 + 1 ∣ 2 ^ padicValNat 2 n + 1 →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 256 ≤ padicValNat 2 n → 256 ∣ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → ¬ 7933 ^ 2 ∣ n →
    (∃ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 1536 = 1025) →
    padicValNat 2 n % 2048 = 1024 →
    2 ^ 1024 + 1 ∣ 2 ^ padicValNat 2 n + 1 →
    padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 256 ≤ padicValNat 2 n → 256 ∣ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → ¬ 7933 ^ 2 ∣ n →
    (∃ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 1536 = 1025) →
    padicValNat 2 n % 2048 = 0 →
    ¬ 2 ^ 256 + 1 ∣ 2 ^ padicValNat 2 n + 1 →
    ¬ 2 ^ 512 + 1 ∣ 2 ^ padicValNat 2 n + 1 →
    ¬ 2 ^ 1024 + 1 ∣ 2 ^ padicValNat 2 n + 1 →
    padicValNat 2 n ≤ A

lemma split_of_dvd_256 {a : ℕ} (h : 256 ∣ a) :
    a % 512 = 256 ∨ a % 1024 = 512 ∨ a % 2048 = 1024 ∨ a % 2048 = 0 := by
  have hmod : a % 2048 % 256 = a % 256 := Nat.mod_mod_of_dvd a (by decide : 256 ∣ 2048)
  have h0 : a % 256 = 0 := (Nat.dvd_iff_mod_eq_zero).1 h
  have hlt : a % 2048 < 2048 := Nat.mod_lt a (by decide)
  omega

lemma facts_mod_512 {a : ℕ} (h : a % 512 = 256) : 256 ∣ a ∧ Odd (a / 256) := by
  refine ⟨?_, Nat.odd_iff.mpr ?_⟩ <;> omega

lemma facts_mod_1024 {a : ℕ} (h : a % 1024 = 512) : 512 ∣ a ∧ Odd (a / 512) := by
  refine ⟨?_, Nat.odd_iff.mpr ?_⟩ <;> omega

lemma facts_mod_2048 {a : ℕ} (h : a % 2048 = 1024) : 1024 ∣ a ∧ Odd (a / 1024) := by
  refine ⟨?_, Nat.odd_iff.mpr ?_⟩ <;> omega

lemma seed_dvd {d a : ℕ} (hd : d ∣ a) (hodd : Odd (a / d)) : 2 ^ d + 1 ∣ 2 ^ a + 1 := by
  have hdiv := hodd.nat_add_dvd_pow_add_pow (2 ^ d) 1
  have hpow : (2 ^ d) ^ (a / d) = 2 ^ a := by
    rw [← pow_mul]
    congr 1
    exact Nat.mul_div_cancel' hd
  simpa [hpow, one_pow] using hdiv

lemma sq_succ_pred (a : ℕ) (ha : 1 ≤ a) : (a + 1) * (a - 1) + 1 = a ^ 2 := by
  have hcancel : a - 1 + 1 = a := Nat.sub_add_cancel ha
  calc
    (a + 1) * (a - 1) + 1 = a * (a - 1) + (a - 1) + 1 := by
      rw [Nat.add_mul, Nat.one_mul]
    _ = a * (a - 1) + a := by omega
    _ = a * (a - 1) + a * 1 := by rw [Nat.mul_one]
    _ = a * (a - 1 + 1) := by rw [← Nat.mul_add]
    _ = a * a := by rw [hcancel]
    _ = a ^ 2 := by rw [Nat.pow_two]

lemma not_seed_dvd_of_even {d k : ℕ} (hd : 0 < d) (hk : 2 ∣ k) :
    ¬ 2 ^ d + 1 ∣ 2 ^ (d * k) + 1 := by
  obtain ⟨t, rfl⟩ := hk
  rw [Nat.dvd_iff_mod_eq_zero]
  have htwo : 2 ≤ 2 ^ d := by
    simpa using Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) hd
  have hm : 2 < 2 ^ d + 1 := by omega
  have hone : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  have hsq : (2 ^ d) ^ 2 % (2 ^ d + 1) = 1 := by
    rw [← sq_succ_pred (2 ^ d) hone]
    have hmul : ((2 ^ d + 1) * (2 ^ d - 1)) % (2 ^ d + 1) = 0 :=
      Nat.mod_eq_zero_of_dvd ⟨2 ^ d - 1, rfl⟩
    rw [Nat.add_mod, hmul, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  have hpow_eq : 2 ^ (d * (2 * t)) = ((2 ^ d) ^ 2) ^ t := by
    calc
      2 ^ (d * (2 * t)) = 2 ^ (d * 2 * t) := by
        congr 1
        exact (mul_assoc d 2 t).symm
      _ = (2 ^ (d * 2)) ^ t := by rw [pow_mul]
      _ = ((2 ^ d) ^ 2) ^ t := by rw [pow_mul]
  have hmod : 2 ^ (d * (2 * t)) % (2 ^ d + 1) = 1 := by
    rw [hpow_eq, Nat.pow_mod, hsq, Nat.one_pow]
    exact Nat.mod_eq_of_lt (by omega)
  rw [Nat.add_mod, hmod]
  have h1 : 1 % (2 ^ d + 1) = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1]
  have htwoMod : (1 + 1) % (2 ^ d + 1) = 2 := Nat.mod_eq_of_lt hm
  rw [htwoMod]
  decide

lemma not_256_of_mod_2048 {a : ℕ} (h : a % 2048 = 0) : ¬ 2 ^ 256 + 1 ∣ 2 ^ a + 1 := by
  have hd : 256 ∣ a := by omega
  have hk : 2 ∣ a / 256 := by omega
  simpa [Nat.mul_div_cancel' hd] using not_seed_dvd_of_even (by decide : 0 < 256) hk

lemma not_512_of_mod_2048 {a : ℕ} (h : a % 2048 = 0) : ¬ 2 ^ 512 + 1 ∣ 2 ^ a + 1 := by
  have hd : 512 ∣ a := by omega
  have hk : 2 ∣ a / 512 := by omega
  simpa [Nat.mul_div_cancel' hd] using not_seed_dvd_of_even (by decide : 0 < 512) hk

lemma not_1024_of_mod_2048 {a : ℕ} (h : a % 2048 = 0) : ¬ 2 ^ 1024 + 1 ∣ 2 ^ a + 1 := by
  have hd : 1024 ∣ a := by omega
  have hk : 2 ∣ a / 1024 := by omega
  simpa [Nat.mul_div_cancel' hd] using not_seed_dvd_of_even (by decide : 0 < 1024) hk

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2.H4 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max A1 (max A2 (max A3 A4)), ?_⟩
  intro n hup hsq S hS hsmall hprod h4d h3n h5n h7n h19n hres h16 h64 h31 hq
    h223 h607 h3967 h256le h256dvd hthin hge hn8191 h7933 hnosq hker
  have hK1 : A1 ≤ max A1 (max A2 (max A3 A4)) := Nat.le_max_left _ _
  have hK2 : A2 ≤ max A1 (max A2 (max A3 A4)) :=
    (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
  have hK3 : A3 ≤ max A1 (max A2 (max A3 A4)) :=
    (Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))
  have hK4 : A4 ≤ max A1 (max A2 (max A3 A4)) :=
    (Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))
  rcases split_of_dvd_256 h256dvd with hcong | hcong | hcong | hcong
  · obtain ⟨hd, hodd⟩ := facts_mod_512 hcong
    exact (h1 n hup hsq S hS hsmall hprod h4d h3n h5n h7n h19n hres h16 h64 h31 hq
      h223 h607 h3967 h256le h256dvd hthin hge hn8191 h7933 hnosq hker hcong
      (seed_dvd hd hodd)).trans hK1
  · obtain ⟨hd, hodd⟩ := facts_mod_1024 hcong
    exact (h2 n hup hsq S hS hsmall hprod h4d h3n h5n h7n h19n hres h16 h64 h31 hq
      h223 h607 h3967 h256le h256dvd hthin hge hn8191 h7933 hnosq hker hcong
      (seed_dvd hd hodd)).trans hK2
  · obtain ⟨hd, hodd⟩ := facts_mod_2048 hcong
    exact (h3 n hup hsq S hS hsmall hprod h4d h3n h5n h7n h19n hres h16 h64 h31 hq
      h223 h607 h3967 h256le h256dvd hthin hge hn8191 h7933 hnosq hker hcong
      (seed_dvd hd hodd)).trans hK3
  · exact (h4 n hup hsq S hS hsmall hprod h4d h3n h5n h7n h19n hres h16 h64 h31 hq
      h223 h607 h3967 h256le h256dvd hthin hge hn8191 h7933 hnosq hker hcong
      (not_256_of_mod_2048 hcong) (not_512_of_mod_2048 hcong)
      (not_1024_of_mod_2048 hcong)).trans hK4

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H4_R1
