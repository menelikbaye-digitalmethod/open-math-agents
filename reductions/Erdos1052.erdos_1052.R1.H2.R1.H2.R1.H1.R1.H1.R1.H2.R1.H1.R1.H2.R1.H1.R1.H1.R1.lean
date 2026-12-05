import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

-- A compulsory factor of 65537^16+1 has only two low valuation classes.
-- In the high branch, the additional local obstructions 13313 and 12289
-- exclude valuations nine and eleven of its exponent.
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.Erdos1052H2H1

set_option maxHeartbeats 1600000 in
theorem forced_donor_sieve : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 65537 ∣ n → n.factorization 65537 % 32 = 16 →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 40422 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
      q = 8191 ∨ q = 19423) →
    4365089 ∣ n ∧ ((n.factorization 4365089 % 4 = 2 ∨ n.factorization 4365089 % 8 = 4) ∨ (64 ∣ n.factorization 4365089 ∧ n.factorization 4365089 % 256 ≠ 128 ∧
      n.factorization 4365089 % 1024 ≠ 512 ∧ n.factorization 4365089 % 4096 ≠ 2048)) := by
  intro n hn hd he hall
  have hp : Nat.Prime 4365089 := by norm_num
  have hnq : 4365089 ∣ n := component_dvd hn (by norm_num : Nat.Prime 65537) hd hp (by decide)
    (lift_odd_dvd (d := 16) he (by decide))
  have exclude (d q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hlt : q < 40422)
      (hbad : ¬ (q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨
        q = 3967 ∨ q = 8191 ∨ q = 19423)) (hseed : q ∣ 4365089 ^ d + 1) :
      n.factorization 4365089 % (2*d) ≠ d := by
    intro hmod
    exact hbad (hall q hq (component_dvd hn hp hnq hq hq2 (lift_odd_dvd hmod hseed)) hlt)
  have h1 := exclude 1 17 (by norm_num) (by decide) (by decide) (by decide)
    (dvd_pow_add_one_bits (p := 17) (b := 4365089) (a := 1) (by decide)
      [true] (by decide) (by decide))
  have h8 := exclude 8 97 (by norm_num) (by decide) (by decide) (by decide)
    (dvd_pow_add_one_bits (p := 97) (b := 4365089) (a := 8) (by decide)
      [true, false, false, false] (by decide) (by decide))
  have h16 := exclude 16 193 (by norm_num) (by decide) (by decide) (by decide)
    (dvd_pow_add_one_bits (p := 193) (b := 4365089) (a := 16) (by decide)
      [true, false, false, false, false] (by decide) (by decide))
  have h32 := exclude 32 769 (by norm_num) (by decide) (by decide) (by decide)
    (dvd_pow_add_one_bits (p := 769) (b := 4365089) (a := 32) (by decide)
      [true, false, false, false, false, false] (by decide) (by decide))
  have h128 := exclude 128 257 (by norm_num) (by decide) (by decide) (by decide)
    (dvd_pow_add_one_bits (p := 257) (b := 4365089) (a := 128) (by decide)
      [true, false, false, false, false, false, false, false] (by decide) (by decide))
  have h512 := exclude 512 13313 (by norm_num) (by decide) (by decide) (by decide)
    (dvd_pow_add_one_bits (p := 13313) (b := 4365089) (a := 512) (by decide)
      [true, false, false, false, false, false, false, false, false, false] (by decide) (by decide))
  have h2048 := exclude 2048 12289 (by norm_num) (by decide) (by decide) (by decide)
    (dvd_pow_add_one_bits (p := 12289) (b := 4365089) (a := 2048) (by decide)
      [true, false, false, false, false, false, false, false, false, false, false, false] (by decide) (by decide))
  refine ⟨hnq, ?_⟩
  omega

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
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 80 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, z = 65537 ∨ 40422 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 40422 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    ¬ (126943 ∣ n ∧ ¬ 126943 ^ 2 ∣ n ∧ 131071 ∣ n ∧ ¬ 131071 ^ 2 ∣ n ∧
       155383 ∣ n ∧ ¬ 155383 ^ 2 ∣ n ∧ 262111 ∣ n ∧ ¬ 262111 ^ 2 ∣ n) →
    padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    (∀ d ∈ ({3, 7, 17, 31, 41, 43, 73, 83, 109} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    n.factorization 65537 % 32 = 16 →
    (∀ d ∈ ({3, 11, 13, 29, 43, 53, 61, 83, 101} : Finset ℕ), ¬ d ∣ n.factorization 65537) →
    4365089 ∣ n → (n.factorization 4365089 % 4 = 2 ∨ n.factorization 4365089 % 8 = 4) → padicValNat 2 n ≤ A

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
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 80 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, z = 65537 ∨ 40422 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 40422 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    ¬ (126943 ∣ n ∧ ¬ 126943 ^ 2 ∣ n ∧ 131071 ∣ n ∧ ¬ 131071 ^ 2 ∣ n ∧
       155383 ∣ n ∧ ¬ 155383 ^ 2 ∣ n ∧ 262111 ∣ n ∧ ¬ 262111 ^ 2 ∣ n) →
    padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    (∀ d ∈ ({3, 7, 17, 31, 41, 43, 73, 83, 109} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    n.factorization 65537 % 32 = 16 →
    (∀ d ∈ ({3, 11, 13, 29, 43, 53, 61, 83, 101} : Finset ℕ), ¬ d ∣ n.factorization 65537) →
    4365089 ∣ n → (64 ∣ n.factorization 4365089 ∧ n.factorization 4365089 % 256 ≠ 128 ∧
      n.factorization 4365089 % 1024 ≠ 512 ∧ n.factorization 4365089 % 4096 ≠ 2048) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro ⟨A, low⟩ ⟨B, high⟩
  refine ⟨max A B, ?_⟩
  intro n hn hsq S hS hsize hprod h4 h3 h5 h7 h19 hN h16 h64 h31 h223 h607 h3967 h80 hY h40 h8191 hx hy h19423 hall hsimple hnot ha hmem hda he hde
  have hd65 : 65537 ∣ n := (by decide : 65537 ∣ (65537 : ℕ)^2).trans ((hS _).mp hmem).2.2
  obtain ⟨hd, hc | hc⟩ := forced_donor_sieve n hn hd65 he hall
  · exact (low n hn hsq S hS hsize hprod h4 h3 h5 h7 h19 hN h16 h64 h31 h223 h607 h3967 h80 hY h40 h8191 hx hy h19423 hall hsimple hnot ha hmem hda he hde hd hc).trans (le_max_left ..)
  · exact (high n hn hsq S hS hsize hprod h4 h3 h5 h7 h19 hN h16 h64 h31 h223 h607 h3967 h80 hY h40 h8191 hx hy h19423 hall hsimple hnot ha hmem hda he hde hd hc).trans (le_max_right ..)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
