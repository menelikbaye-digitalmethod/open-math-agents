import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H4_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R3.H2.R1.H4.R1.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R3.H2.R1.H4.R1.H3
-- Credit: @muhuuh

/-!
In the stratum `a % 1024 = 512` (where `a = v_2(n)`), `a / 512` is odd, so the Fermat number
`F9 = 2 ^ 512 + 1` divides `2 * n` (`H1`, the unitary factor layer for the prime 2). The prime
`2424833` divides `F9`, hence divides `n`. Write `e = n.factorization 2424833`. If
`e % (2 * d) = d`, then `2424833 ^ d + 1` divides `2 * n` (`H1` again), so its odd prime factors
divide `n`. The only primes below 2100 dividing `n` are 2, 3, 5, 7, 19, 31, 223, 607, and the
small factors 107, 13, 97, 257 of `2424833 ^ d + 1` for d = 1, 2, 8, 128 exclude these classes.
So `e % 4 = 0`, `e % 16 ≠ 8`, `e % 256 ≠ 128` and `e ≥ 4`: `2424833` is a repeated prime of `n`,
i.e. `2424833 ∈ S`. `H2` is the step with these extra facts for that stratum.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H4_R1_H3_R1

/-- The unitary factor layer: if `e % (2 * d) = d` then `z ^ d + 1 ∣ 2 * n`. -/
def H1 : Prop :=
  ∀ n z d : ℕ, Erdos1052.IsUnitaryPerfect n → z.Prime → z ∣ n →
    n.factorization z % (2 * d) = d → z ^ d + 1 ∣ 2 * n

/-- The step with the forced repeated prime `2424833` in the stratum `a % 1024 = 512`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    48 ≤ padicValNat 2 n → 128 ∣ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    3 ≤ S.card → S.card ≤ 44 →
    ∀ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 → z % 768 = 257 → Even (n.factorization z) →
    25000 ≤ z → z < 25005 * S.card →
    (padicValNat 2 (padicValNat 2 n) = 8 ∨ padicValNat 2 (padicValNat 2 n) = 9) →
    (padicValNat 2 n % 512 = 256 ∨ padicValNat 2 n % 1024 = 512) →
    z ∈ ({37889, 80897, 83969, 87041, 120833, 133121, 151553, 228353, 249857, 345089, 357377, 428033, 455681, 464897, 514049, 575489, 649217, 658433, 673793, 695297, 747521, 765953, 772097, 793601, 796673, 808961, 812033, 833537, 836609, 858113, 879617, 904193, 959489, 1017857, 1070081, 1079297, 1094657} : Finset ℕ) →
    (padicValNat 2 n % 1024 = 512 → 2424833 ∈ S ∧ n.factorization 2424833 % 4 = 0 ∧
      n.factorization 2424833 % 16 ≠ 8 ∧ n.factorization 2424833 % 256 ≠ 128) →
    padicValNat 2 n ≤ A

/-- Reduce `c ∣ w ^ d + 1` to a small modular computation. -/
theorem dvd_of_pow_mod {c w d : ℕ} (h : ((w % c) ^ d % c + 1 % c) % c = 0) : c ∣ w ^ d + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod]
  exact h

/-- An odd prime factor of `w ^ d + 1` divides `n` when `e % (2 * d) = d`. -/
theorem key (L : H1) {n w d c : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hwp : w.Prime)
    (hwn : w ∣ n) (hc : c.Prime) (hc2 : c ≠ 2) (hcd : c ∣ w ^ d + 1)
    (hl : n.factorization w % (2 * d) = d) : c ∣ n := by
  have h2n : c ∣ 2 * n := hcd.trans (L n w d hn hwp hwn hl)
  have hcop : Nat.Coprime c 2 := (Nat.coprime_primes hc Nat.prime_two).mpr hc2
  exact hcop.dvd_of_dvd_mul_left h2n

/-- A small prime factor of `w ^ d + 1` outside the list excludes `e % (2 * d) = d`. -/
theorem excl (L : H1) {n w : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (hwp : w.Prime) (hwn : w ∣ n) {d c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcd : c ∣ w ^ d + 1)
    (hlt : c < 2100) (hne : c ≠ 3 ∧ c ≠ 5 ∧ c ≠ 7 ∧ c ≠ 19 ∧ c ≠ 31 ∧ c ≠ 223 ∧ c ≠ 607) :
    n.factorization w % (2 * d) ≠ d := by
  intro hl
  obtain ⟨b, e, f, g, i, j, k⟩ := hne
  rcases hsmall c hc (key L hn hwp hwn hc hc2 hcd hl) hlt with h | h | h | h | h | h | h | h <;>
    contradiction

theorem w_prime : Nat.Prime 2424833 := by norm_num

theorem w_dvd_F9 : 2424833 ∣ 2 ^ 512 + 1 := by
  have h : 2424833 ∣ (2 ^ 32) ^ 16 + 1 := dvd_of_pow_mod (by norm_num)
  rw [← pow_mul] at h
  exact h

theorem c1 : 107 ∣ 2424833 ^ 1 + 1 := dvd_of_pow_mod (by norm_num)
theorem c2 : 13 ∣ 2424833 ^ 2 + 1 := dvd_of_pow_mod (by norm_num)
theorem c8 : 97 ∣ 2424833 ^ 8 + 1 := dvd_of_pow_mod (by norm_num)
theorem c128 : 257 ∣ 2424833 ^ 128 + 1 := dvd_of_pow_mod (by norm_num)

/-- `F9` divides `2 * n`, so its prime factor `2424833` divides `n`. -/
theorem w_dvd (L : H1) {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hmod : padicValNat 2 n % 1024 = 512) : 2424833 ∣ n := by
  have hf : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2l : n.factorization 2 % (2 * 512) = 512 := by rw [hf]; omega
  have h2n : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have hF : 2 ^ 512 + 1 ∣ 2 * n := L n 2 512 hn Nat.prime_two h2n h2l
  have hw : 2424833 ∣ 2 * n := w_dvd_F9.trans hF
  have hcop : Nat.Coprime 2424833 2 := by norm_num
  exact hcop.dvd_of_dvd_mul_left hw

theorem facts (L : H1) {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (hmod : padicValNat 2 n % 1024 = 512) :
    2424833 ∈ S ∧ n.factorization 2424833 % 4 = 0 ∧
      n.factorization 2424833 % 16 ≠ 8 ∧ n.factorization 2424833 % 256 ≠ 128 := by
  have hwp := w_prime
  have hwn : 2424833 ∣ n := w_dvd L hn hmod
  have hn0 : n ≠ 0 := hn.2.ne'
  have hpos : 0 < n.factorization 2424833 := hwp.factorization_pos_of_dvd hn0 hwn
  have e1 := excl L hn hsmall hwp hwn (d := 1) (c := 107) (by norm_num) (by norm_num)
    c1 (by norm_num) (by norm_num)
  have e2 := excl L hn hsmall hwp hwn (d := 2) (c := 13) (by norm_num) (by norm_num)
    c2 (by norm_num) (by norm_num)
  have e8 := excl L hn hsmall hwp hwn (d := 8) (c := 97) (by norm_num) (by norm_num)
    c8 (by norm_num) (by norm_num)
  have e128 := excl L hn hsmall hwp hwn (d := 128) (c := 257) (by norm_num) (by norm_num)
    c128 (by norm_num) (by norm_num)
  have h4 : n.factorization 2424833 % 4 = 0 := by omega
  have h16 : n.factorization 2424833 % 16 ≠ 8 := by omega
  have h256 : n.factorization 2424833 % 256 ≠ 128 := by omega
  have hsq : 2424833 ^ 2 ∣ n := (hwp.pow_dvd_iff_le_factorization hn0).mpr (by omega)
  exact ⟨(hS 2424833).2 ⟨hwp, by norm_num, hsq⟩, h4, h16, h256⟩

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H4_R1.H3 := by
  intro L H
  obtain ⟨A, hA⟩ := H
  refine ⟨A, ?_⟩
  intro n hn hsq S hS hmin hprod h3n h5 h7 h19 h31 h223 h607 hN hsmall h48 h128 hthick
    hc3 hc44 z hzS hzdvd hzmod heven hzlo hzhi hk89 hmod hzm
  exact hA n hn hsq S hS hmin hprod h3n h5 h7 h19 h31 h223 h607 hN hsmall h48 h128 hthick
    hc3 hc44 z hzS hzdvd hzmod heven hzlo hzhi hk89 hmod hzm (facts L hn hS hsmall)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H4_R1_H3_R1
