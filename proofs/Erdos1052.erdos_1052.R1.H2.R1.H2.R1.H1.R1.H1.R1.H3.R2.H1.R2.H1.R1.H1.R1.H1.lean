import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H1_R1_H1_R1

/-!
Exponent constraints on the 65537-adic valuation `e` of a unitary perfect number `n`.

Since `1 + 65537 ^ e` is one factor of the unitary divisor sum `2 * n`, every odd prime `q`
dividing `65537 ^ e + 1` divides `n`. For each excluded residue class of `e` there is a prime
`q < 1899` outside the allowed list that divides `65537 ^ e + 1`: 17 (e = 4 mod 8),
257 (e = 8 mod 16), 1409 (e = 32 mod 64), 641 (e = 64 mod 128), 193 (e = 48 mod 96),
1249 (e = 208 mod 416), 929 (e = 464 mod 928) and 1697 (e = 848 mod 1696).
For e = 2 mod 4, 5 divides `65537 ^ e + 1` and also `1 + 19 = 20`, so 25 divides `2 * n`,
contradicting that 5 divides `n` exactly once.
-/

namespace E65537Exponent

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

theorem dvd_of_period (q P r e : ℕ) (hP : 65537 ^ P ≡ 1 [MOD q])
    (hr : 65537 ^ r + 1 ≡ 0 [MOD q]) (he : e % P = r) : q ∣ 65537 ^ e + 1 := by
  have hsplit : 65537 ^ e = (65537 ^ P) ^ (e / P) * 65537 ^ r := by
    rw [← pow_mul, ← pow_add, ← he, Nat.div_add_mod]
  have h1 : (65537 ^ P) ^ (e / P) * 65537 ^ r + 1 ≡ 1 ^ (e / P) * 65537 ^ r + 1 [MOD q] :=
    Nat.ModEq.add_right 1 (Nat.ModEq.mul_right _ (Nat.ModEq.pow _ hP))
  rw [one_pow, one_mul] at h1
  rw [hsplit]
  exact (Nat.modEq_zero_iff_dvd).mp (h1.trans hr)

theorem main_step (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (h65 : 65537 ^ 2 ∣ n) (_h5 : 5 ∣ n) (h19 : 19 ∣ n) (hn5 : ¬ 5 ^ 2 ∣ n)
    (hn19 : ¬ 19 ^ 2 ∣ n)
    (hl : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) :
    let e := n.factorization 65537
    ¬ e % 4 = 2 ∧ ¬ e % 8 = 4 ∧ ¬ e % 16 = 8 ∧ ¬ e % 64 = 32 ∧ ¬ e % 128 = 64 ∧
      ¬ e % 96 = 48 ∧ ¬ e % 416 = 208 ∧ ¬ e % 928 = 464 ∧ ¬ e % 1696 = 848 := by
  intro e
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod := prod_eq_two_mul hn
  have hp65 : Nat.Prime 65537 := by norm_num
  have h65mem : 65537 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp65, dvd_trans (dvd_pow_self 65537 two_ne_zero) h65, hn0⟩
  have h19mem : 19 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h19, hn0⟩
  have hA : 65537 ^ e + 1 ∣ 2 * n := by
    rw [← hprod, add_comm]
    exact Finset.dvd_prod_of_mem _ h65mem
  -- an odd prime below 1899 outside the list cannot divide 65537 ^ e + 1
  have hbad : ∀ q : ℕ, q.Prime → q < 1899 → q ≠ 2 →
      ¬ (q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
      ¬ q ∣ 65537 ^ e + 1 := by
    intro q hq hlt h2 hnot hdvd
    have hq2 : q ∣ 2 * n := dvd_trans hdvd hA
    have hcop : Nat.Coprime q 2 := (Nat.coprime_primes hq Nat.prime_two).mpr h2
    exact hnot (hl q hq (hcop.dvd_of_dvd_mul_left hq2) hlt)
  -- 19 divides n exactly once
  have hf19 : n.factorization 19 = 1 := by
    have hp19 : Nat.Prime 19 := by norm_num
    have h1 : 1 ≤ n.factorization 19 := (hp19.dvd_iff_one_le_factorization hn0).mp h19
    have h2 : ¬ 2 ≤ n.factorization 19 := fun h =>
      hn19 ((hp19.pow_dvd_iff_le_factorization hn0).mpr h)
    clear * - h1 h2
    omega
  have h4 : ¬ e % 4 = 2 := by
    intro he
    have h5d : 5 ∣ 65537 ^ e + 1 := dvd_of_period 5 4 2 e (by decide) (by decide) he
    have hsub : ({65537, 19} : Finset ℕ) ⊆ n.primeFactors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h65mem
      · exact h19mem
    have hpair : (1 + 65537 ^ e) * (1 + 19 ^ n.factorization 19) ∣ 2 * n := by
      rw [← hprod]
      have := Finset.prod_dvd_prod_of_subset _ _
        (fun p => 1 + p ^ n.factorization p) hsub
      rw [Finset.prod_pair (by norm_num)] at this
      exact this
    rw [hf19] at hpair
    have h25 : 25 ∣ 2 * n := by
      have h5' : 5 ∣ 1 + 65537 ^ e := by rw [add_comm]; exact h5d
      have : 5 * 5 ∣ (1 + 65537 ^ e) * (1 + 19 ^ 1) :=
        Nat.mul_dvd_mul h5' (by norm_num)
      exact dvd_trans this hpair
    have hcop : Nat.Coprime 25 2 := by norm_num
    exact hn5 (by simpa using hcop.dvd_of_dvd_mul_left h25)
  refine ⟨h4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro he
    exact hbad 17 (by norm_num) (by norm_num) (by norm_num) (by decide)
      (dvd_of_period 17 8 4 e (by decide +kernel) (by decide +kernel) he)
  · intro he
    exact hbad 257 (by norm_num) (by norm_num) (by norm_num) (by decide)
      (dvd_of_period 257 16 8 e (by decide +kernel) (by decide +kernel) he)
  · intro he
    exact hbad 1409 (by norm_num) (by norm_num) (by norm_num) (by decide)
      (dvd_of_period 1409 64 32 e (by decide +kernel) (by decide +kernel) he)
  · intro he
    exact hbad 641 (by norm_num) (by norm_num) (by norm_num) (by decide)
      (dvd_of_period 641 128 64 e (by decide +kernel) (by decide +kernel) he)
  · intro he
    exact hbad 193 (by norm_num) (by norm_num) (by norm_num) (by decide)
      (dvd_of_period 193 96 48 e (by decide +kernel) (by decide +kernel) he)
  · intro he
    exact hbad 1249 (by norm_num) (by norm_num) (by norm_num) (by decide)
      (dvd_of_period 1249 416 208 e (by decide +kernel) (by decide +kernel) he)
  · intro he
    exact hbad 929 (by norm_num) (by norm_num) (by norm_num) (by decide)
      (dvd_of_period 929 928 464 e (by decide +kernel) (by decide +kernel) he)
  · intro he
    exact hbad 1697 (by norm_num) (by norm_num) (by norm_num) (by decide)
      (dvd_of_period 1697 1696 848 e (by decide +kernel) (by decide +kernel) he)

end E65537Exponent

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H1_R1_H1_R1.H1 := by
  intro n hn h65 heven h5 h19 hn5 hn19 hl
  obtain ⟨h4, h8, h16, h64, h128, h96, h416, h928, h1696⟩ :=
    E65537Exponent.main_step n hn h65 h5 h19 hn5 hn19 hl
  obtain ⟨k, hk⟩ := heven
  generalize n.factorization 65537 = e at *
  clear hn hl h65 h5 h19 hn5 hn19
  refine ⟨?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · intro h32
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
