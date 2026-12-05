import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H4_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R3.H2.R1.H4.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R3.H2.R1.H4.R1.H2
-- Credit: @muhuuh

/-!
Here `a = v_2(n)` has `a % 2048 = 1024`, so `a / 1024` is odd and the Fermat number
`F10 = 2 ^ 1024 + 1` divides `2 * n` (`H1`, the unitary factor layer for the prime 2). The prime
`45592577` divides `F10`, hence divides `n`. Write `e = n.factorization 45592577`. If
`e % (2 * d) = d`, then `45592577 ^ d + 1` divides `2 * n` (`H1` again), so its odd prime factors
divide `n`. The only primes below 2100 dividing `n` are 2, 3, 5, 7, 19, 31, 223, 607, and
the small factors 23, 113, 41, 17, 97, 577, 257 of `45592577 ^ d + 1` for
d = 1, 2, 4, 8, 16, 32, 128 exclude these classes. So `e % 64 = 0`, `e % 256 ≠ 128`, and
`e ≥ 64`: `45592577` is a repeated prime of `n`, i.e. `45592577 ∈ S`.
`H2` is the step with these extra facts.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H4_R1_H2_R1

/-- The unitary factor layer: if `e % (2 * d) = d` then `z ^ d + 1 ∣ 2 * n`. -/
def H1 : Prop :=
  ∀ n z d : ℕ, Erdos1052.IsUnitaryPerfect n → z.Prime → z ∣ n →
    n.factorization z % (2 * d) = d → z ^ d + 1 ∣ 2 * n

/-- The step with the forced repeated prime `45592577` and its exponent classes. -/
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
    padicValNat 2 (padicValNat 2 n) = 10 → padicValNat 2 n % 2048 = 1024 →
    z ∈ ({40961, 471041, 520193, 557057, 643073, 667649, 925697, 962561, 1073153, 1097729} : Finset ℕ) →
    45592577 ∈ S → n.factorization 45592577 % 64 = 0 → n.factorization 45592577 % 256 ≠ 128 →
    padicValNat 2 n ≤ A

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

theorem w_prime : Nat.Prime 45592577 := by norm_num

/-- Reduce `c ∣ w ^ d + 1` to a small modular computation. -/
theorem dvd_of_pow_mod {c w d : ℕ} (h : ((w % c) ^ d % c + 1 % c) % c = 0) : c ∣ w ^ d + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod]
  exact h

theorem w_dvd_F10 : 45592577 ∣ 2 ^ 1024 + 1 := by
  have h : 45592577 ∣ (2 ^ 32) ^ 32 + 1 := dvd_of_pow_mod (by norm_num)
  rw [← pow_mul] at h
  first
  | exact h
  | (norm_num at h; exact h)

/-- `F10` divides `2 * n`, so its prime factor `45592577` divides `n`. -/
theorem w_dvd (L : H1) {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hmod : padicValNat 2 n % 2048 = 1024) : 45592577 ∣ n := by
  have hf : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2l : n.factorization 2 % (2 * 1024) = 1024 := by rw [hf]; omega
  have h2n : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have hF : 2 ^ 1024 + 1 ∣ 2 * n := L n 2 1024 hn Nat.prime_two h2n h2l
  have hw : 45592577 ∣ 2 * n := w_dvd_F10.trans hF
  have hcop : Nat.Coprime 45592577 2 := by norm_num
  exact hcop.dvd_of_dvd_mul_left hw

theorem facts (L : H1) {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (hmod : padicValNat 2 n % 2048 = 1024) :
    45592577 ∈ S ∧ n.factorization 45592577 % 64 = 0 ∧ n.factorization 45592577 % 256 ≠ 128 := by
  have hwp := w_prime
  have hwn : 45592577 ∣ n := w_dvd L hn hmod
  have hn0 : n ≠ 0 := hn.2.ne'
  have hpos : 0 < n.factorization 45592577 := hwp.factorization_pos_of_dvd hn0 hwn
  have e1 := excl L hn hsmall hwp hwn (d := 1) (c := 23) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have e2 := excl L hn hsmall hwp hwn (d := 2) (c := 113) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have e4 := excl L hn hsmall hwp hwn (d := 4) (c := 41) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have e8 := excl L hn hsmall hwp hwn (d := 8) (c := 17) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have e16 := excl L hn hsmall hwp hwn (d := 16) (c := 97) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have e32 := excl L hn hsmall hwp hwn (d := 32) (c := 577) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have e128 := excl L hn hsmall hwp hwn (d := 128) (c := 257) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h64 : n.factorization 45592577 % 64 = 0 := by omega
  have h256 : n.factorization 45592577 % 256 ≠ 128 := by omega
  have hsq : 45592577 ^ 2 ∣ n := (hwp.pow_dvd_iff_le_factorization hn0).mpr (by omega)
  exact ⟨(hS 45592577).2 ⟨hwp, by norm_num, hsq⟩, h64, h256⟩

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H4_R1.H2 := by
  intro L H
  obtain ⟨A, hA⟩ := H
  refine ⟨A, ?_⟩
  intro n hn hsq S hS hmin hprod h3n h5 h7 h19 h31 h223 h607 hN hsmall h48 h128 hthick
    hc3 hc44 z hzS hzdvd hzmod heven hzlo hzhi hk10 hmod hzm
  obtain ⟨hwS, h64, h256⟩ := facts L hn hS hsmall hmod
  exact hA n hn hsq S hS hmin hprod h3n h5 h7 h19 h31 h223 h607 hN hsmall h48 h128 hthick
    hc3 hc44 z hzS hzdvd hzmod heven hzlo hzhi hk10 hmod hzm hwS h64 h256

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H4_R1_H2_R1
