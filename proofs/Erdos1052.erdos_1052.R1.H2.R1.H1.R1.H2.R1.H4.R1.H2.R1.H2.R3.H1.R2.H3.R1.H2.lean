import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R2_H3_R1
/- References:
usjpin, sibling reduction and elementary factorization lemmas (2026). https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R3.H1.R2.H1.R2.lean
adammcarter, ancestor reduction and seed divisibility lemmas (2026). https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.lean
-/

/-! The residue class 10 modulo 16 forces two distinct contributions to the 3-adic valuation. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (exists_prime_mod3 five_dvd_two_pow_add_one)

private theorem aurif_identity (v : ℕ) :
    4 * (v + 1) ^ 4 + 1 = (2 * v * v + 2 * v + 1) * (2 * v * v + 6 * v + 5) := by
  ring

private theorem not_eleven_dvd_plus (v : ℕ) : ¬ 11 ∣ 2 * v * v + 6 * v + 5 := by
  intro h
  have hz : ((2 * v * v + 6 * v + 5 : ℕ) : ZMod 11) = 0 := by
    rwa [ZMod.natCast_eq_zero_iff]
  push_cast at hz
  generalize (v : ZMod 11) = x at hz
  revert x
  decide

private theorem two_pow_mod_fifteen (k : ℕ) (hk : k % 4 = 2) : 2 ^ k % 15 = 4 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = 4 * j + 2 := ⟨k / 4, by omega⟩
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

private theorem plus_mod_fifteen (v : ℕ) (hv : v % 15 = 3) :
    (2 * v * v + 6 * v + 5) % 15 = 11 := by
  obtain ⟨t, rfl⟩ : ∃ t, v = 15 * t + 3 := ⟨v / 15, by omega⟩
  have e : 2 * (15 * t + 3) * (15 * t + 3) + 6 * (15 * t + 3) + 5
      = 11 + 15 * (30 * t * t + 18 * t + 2) := by ring
  rw [e, Nat.add_mul_mod_self_left]

private theorem exists_second_prime {a : ℕ} (ha : a % 16 = 10) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧ p ≠ 11 ∧ p ∣ 2 ^ a + 1 ∧ p % 3 = 2 := by
  let k := a / 4
  have hak : a = 4 * k + 2 := by dsimp [k]; omega
  have hk : k % 4 = 2 := by omega
  have hpow := two_pow_mod_fifteen k hk
  have hpos : 0 < (2 : ℕ) ^ k := by positivity
  obtain ⟨v, hv⟩ : ∃ v : ℕ, 2 ^ k = v + 1 := ⟨2 ^ k - 1, by omega⟩
  let F := 2 * v * v + 6 * v + 5
  have hF15 : F % 15 = 11 := plus_mod_fifteen v (by omega)
  have heq : 2 ^ a + 1 = (2 * v * v + 2 * v + 1) * F := by
    have hp : (2 : ℕ) ^ (4 * k + 2) = 4 * (2 ^ k) ^ 4 := by ring
    rw [hak, hp, hv, aurif_identity]
  have hF : F ∣ 2 ^ a + 1 := by rw [heq]; exact dvd_mul_left _ _
  obtain ⟨p, hp, hpF, hp3⟩ := exists_prime_mod3 F (by omega)
  have hpSeed := hpF.trans hF
  have hp2 : p ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    omega
  have hp5 : p ≠ 5 := by
    rintro rfl
    omega
  have hp11 : p ≠ 11 := by
    rintro rfl
    exact not_eleven_dvd_plus v hpF
  exact ⟨p, hp, hp2, hp5, hp11, hpSeed, hp3⟩

private theorem impossible {n : ℕ} (hn : 0 < n)
    (hprod : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n)
    (hRepeated : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 11)
    (ha4 : padicValNat 2 n % 4 = 2) (ha16 : padicValNat 2 n % 16 = 10) : False := by
  have hn0 : n ≠ 0 := hn.ne'
  have htwo : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2n : 2 ∣ n := by
    have hle : 1 ≤ n.factorization 2 := by
      clear * - htwo ha4
      omega
    have h : 2 ^ 1 ∣ n := (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mpr hle
    simpa using h
  let f (q : ℕ) := 1 + q ^ n.factorization q
  change ∏ q ∈ n.primeFactors, f q = 2 * n at hprod
  have h2mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩
  have hseed : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
    rw [← hprod, ← htwo, add_comm]
    exact Finset.dvd_prod_of_mem f h2mem
  have simple (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq11 : q ≠ 11) (hqn : q ∣ n) :
      n.factorization q = 1 := by
    have hpos := hq.factorization_pos_of_dvd hn0 hqn
    have hlt : ¬ 2 ≤ n.factorization q := by
      intro h
      exact hq11 ((hRepeated q).mp ⟨hq, hq2, (hq.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    clear * - hpos hlt
    omega
  have seed_dvd (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2)
      (hqd : q ∣ 2 ^ padicValNat 2 n + 1) : q ∣ n := by
    rcases hq.dvd_mul.mp (hqd.trans hseed) with hd | hd
    · exact (hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)).elim
    · exact hd
  obtain ⟨p, hp, hp2, hp5, hp11, hpSeed, hp3⟩ := exists_second_prime ha16
  have hpn := seed_dvd p hp hp2 hpSeed
  have h5n := seed_dvd 5 (by decide) (by decide) (five_dvd_two_pow_add_one ha4)
  have hpmem := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩
  have h5mem := Nat.mem_primeFactors.mpr ⟨by decide, h5n, hn0⟩
  have h3fp : 3 ∣ f p := by
    dsimp [f]
    rw [simple p hp hp2 hp11 hpn, pow_one]
    clear * - hp3
    omega
  have h3f5 : 3 ∣ f 5 := by
    dsimp [f]
    rw [simple 5 (by decide) (by decide) (by decide) h5n]
    decide
  have h3tail : 3 ∣ ∏ q ∈ n.primeFactors.erase 5, f q :=
    h3fp.trans (Finset.dvd_prod_of_mem f (Finset.mem_erase.mpr ⟨hp5, hpmem⟩))
  have h9 : (3 : ℕ) ^ 2 ∣ 2 * n := by
    rw [← hprod, ← Finset.mul_prod_erase _ f h5mem, pow_two]
    exact mul_dvd_mul h3f5 h3tail
  have hval := (Nat.prime_three.pow_dvd_iff_le_factorization (by positivity : 2 * n ≠ 0)).mp h9
  have hzero : (2 : ℕ).factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by decide)
  rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn0, Finsupp.add_apply, hzero, zero_add] at hval
  exact (by decide : (3 : ℕ) ≠ 11) ((hRepeated 3).mp
    ⟨Nat.prime_three, by decide, (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mpr hval⟩)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R2_H3_R1.H2 := by
  use 0
  intro n ⟨hn, hprod⟩ hRepeated _ _ ha4 _ _ _ _ _ _ _ _ ha16 _
  exact (impossible hn hprod hRepeated ha4 ha16).elim
