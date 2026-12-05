import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1

/-!
# Divisibility-by-16, 5-parent CRT lock, and 7-source dichotomy in the non-19 core

Reduction of `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H2` (the residue family with `5, 7 ∣ n` and
`¬ 19 ∣ n`) via:
1. Uniqueness of `5` as the sole simple odd prime of `n` congruent to `2 (mod 3)`.
2. Unconditional proof of `16 ∣ padicValNat 2 n` and `16 ≤ padicValNat 2 n` (ruling out
   `a % 8 = 4` via `17 ∣ 2^a + 1` and `a % 16 = 8` via `257 ∣ 2^a + 1` with `257 ∉ S`).
3. Unconditional extraction of the unique simple parent `p` of `5` (`p ∉ S`, `n.factorization p = 1`,
   `5 ∣ 1 + p`) satisfying the CRT lock `p % 30 = 19` and `79 ≤ p` (since `¬ 19 ∣ n` and `49` is
   composite), plus the inadmissibility obstruction if `128 ≤ p`.
4. Proof that `¬ 7 ∣ 1 + 2^a` for all `a`, yielding a clean dichotomy on the unique source of `7`:
   - `H1`: `7` divides `1 + z ^ n.factorization z` for some repeated prime `z ∈ S`.
   - `H2`: `7` divides `1 + q` for a unique simple odd prime `q` with CRT lock `q % 42 = 13`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H2_R2

open scoped Classical

/-- Repeated-core 7-source branch: `7` divides `1 + z ^ e_z` for some `z ∈ S`, with `16 ≤ a`,
`16 ∣ a`, unique simple parent `p` of `5` satisfying `p % 30 = 19` and `79 ≤ p`. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 19 ∣ n →
    (∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → r ≠ 5 → r ∉ S → r % 3 = 1) →
    (∃ p ∈ n.primeFactors, p ∉ S ∧ n.factorization p = 1 ∧ 79 ≤ p ∧ p % 30 = 19 ∧ 5 ∣ 1 + p ∧
      ∀ r ∈ n.primeFactors.erase p, ¬ 5 ∣ 1 + r ^ n.factorization r) →
    (∃ z ∈ S, 7 ∣ 1 + z ^ n.factorization z) →
    padicValNat 2 n ≤ A

/-- Simple-parent 7-source branch: both `5` and `7` have unique simple odd prime parents `p`
(`p % 30 = 19`, `79 ≤ p`) and `q` (`q % 42 = 13`, `13 ≤ q`). -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 19 ∣ n →
    (∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → r ≠ 5 → r ∉ S → r % 3 = 1) →
    (∃ p ∈ n.primeFactors, p ∉ S ∧ n.factorization p = 1 ∧ 79 ≤ p ∧ p % 30 = 19 ∧ 5 ∣ 1 + p ∧
      ∀ r ∈ n.primeFactors.erase p, ¬ 5 ∣ 1 + r ^ n.factorization r) →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧ 13 ≤ q ∧ q % 42 = 13 ∧ 7 ∣ 1 + q ∧
      ∀ r ∈ n.primeFactors.erase q, ¬ 7 ∣ 1 + r ^ n.factorization r) →
    padicValNat 2 n ≤ A

lemma prod_eq_two_mul_up {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.sum_udiv_of_isUnitaryPerfect hn
  rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1.sum_udiv_eq_prod hpos.ne']
  exact hs

lemma four_le_two_val {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h4 : 4 ∣ padicValNat 2 n) (h3 : 3 ∣ n) (h5 : 5 ∣ n) :
    4 ≤ padicValNat 2 n := by
  by_contra hlt
  have hv0 : padicValNat 2 n = 0 := by obtain ⟨k, hk⟩ := h4; omega
  have hpos : 0 < n := hn.2
  have h2not : ¬ 2 ∣ n := by
    intro h2
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h2pow : 2 ^ 1 ∣ n := by simpa using h2
    have := (padicValNat_dvd_iff_le hpos.ne').mp h2pow
    omega
  have hbal := prod_eq_two_mul_up hn
  have hsub : ({3, 5} : Finset ℕ) ⊆ n.primeFactors := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hpos.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_five, h5, hpos.ne'⟩
  have h4dvd : 4 ∣ 2 * n := by
    rw [← hbal]
    have hprod := Finset.prod_dvd_prod_of_subset ({3, 5} : Finset ℕ) n.primeFactors
      (fun p => 1 + p ^ n.factorization p) hsub
    rw [Finset.prod_pair (by decide : (3 : ℕ) ≠ 5)] at hprod
    have hd3 : 2 ∣ 1 + 3 ^ n.factorization 3 := by
      rw [add_comm, ← even_iff_two_dvd]
      exact (Nat.prime_three.odd_of_ne_two (by decide)).pow.add_one
    have hd5 : 2 ∣ 1 + 5 ^ n.factorization 5 := by
      rw [add_comm, ← even_iff_two_dvd]
      exact (Nat.prime_five.odd_of_ne_two (by decide)).pow.add_one
    exact (show (4 : ℕ) = 2 * 2 by decide) ▸ (mul_dvd_mul hd3 hd5).trans hprod
  exact h2not (by omega)

lemma factorization_eq_one_of_notMem {n p : ℕ} {S : Finset ℕ} (hpos : 0 < n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ n) (hnot : p ∉ S) :
    n.factorization p = 1 := by
  have hge1 : 1 ≤ n.factorization p := hp.factorization_pos_of_dvd hpos.ne' hd
  by_contra hne
  have hp2d : p ^ 2 ∣ n := (hp.pow_dvd_iff_le_factorization hpos.ne').mpr (by omega)
  exact hnot ((hS p).mpr ⟨hp, hp2, hp2d⟩)

lemma two_five_seven_notMem_admissible {S : Finset ℕ}
    (hSz : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hSprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    257 ∉ S := by
  intro h257
  have hge1 : ∀ z ∈ S, (1 : ℚ) ≤ ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) := by
    intro z hz
    have hden : (0 : ℚ) < (z : ℚ) - 2 - (S.card : ℚ) := by
      have : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast (hSz z hz).2
      linarith
    rw [one_le_div hden]
    have : (0 : ℚ) ≤ (S.card : ℚ) := Nat.cast_nonneg _
    linarith
  have hsingle : ((257 : ℚ) + 1) / ((257 : ℚ) - 2 - (S.card : ℚ)) ≤
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
    rw [← Finset.mul_prod_erase S _ h257]
    exact le_mul_of_one_le_right (by linarith [hge1 257 h257])
      (Finset.one_le_prod fun z hz => hge1 z (Finset.mem_of_mem_erase hz))
  have hcard1 : (1 : ℚ) ≤ (S.card : ℚ) := by
    exact_mod_cast Finset.one_le_card.mpr ⟨257, h257⟩
  have hden257 : (0 : ℚ) < (257 : ℚ) - 2 - (S.card : ℚ) := by
    have : (S.card : ℚ) + 3 ≤ 257 := by exact_mod_cast (hSz 257 h257).2
    linarith
  have h258 : ((257 : ℚ) + 1) / 254 ≤ ((257 : ℚ) + 1) / ((257 : ℚ) - 2 - (S.card : ℚ)) :=
    div_le_div_of_nonneg_left (by norm_num) hden257 (by linarith)
  have hbad : ((257 : ℚ) + 1) / 254 ≤ 2101 / 2097 := h258.trans (hsingle.trans hSprod)
  norm_num at hbad

lemma sixteen_dvd_of_only_five {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hSz : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hSprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h4 : 4 ∣ padicValNat 2 n) (ha4 : 4 ≤ padicValNat 2 n)
    (honly5 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) :
    16 ∣ padicValNat 2 n := by
  have hpos : 0 < n := hn.2
  have h2fac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hbal := prod_eq_two_mul_up hn
  have hseed : 1 + 2 ^ padicValNat 2 n ∣ 2 * n := by
    rw [← hbal, ← h2fac]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  have h8 : 8 ∣ padicValNat 2 n := by
    by_contra hnot8
    obtain ⟨k, hk⟩ := h4
    have hk_odd : Odd k := by rw [Nat.odd_iff]; omega
    obtain ⟨j, rfl⟩ := hk_odd
    have h17 : 17 ∣ 1 + 2 ^ padicValNat 2 n := by
      rw [hk, pow_mul, add_comm, show (2 ^ 4 : ℕ) = 16 by decide]
      simpa using Odd.nat_add_dvd_pow_add_pow 16 1 ⟨j, rfl⟩
    have h17n : 17 ∣ n := ((by decide : Nat.Prime 17).dvd_mul.mp (h17.trans hseed)).resolve_left (by decide)
    have h17mem : 17 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h17n, hpos.ne'⟩
    have h17notS : 17 ∉ S := fun hm => by have := (hSz 17 hm).1; omega
    have hmod := honly5 17 h17mem (by decide) (by decide) (by decide) h17notS
    omega
  by_contra hnot16
  obtain ⟨k, hk⟩ := h8
  have hk_odd : Odd k := by rw [Nat.odd_iff]; omega
  obtain ⟨j, rfl⟩ := hk_odd
  have h257 : 257 ∣ 1 + 2 ^ padicValNat 2 n := by
    rw [hk, pow_mul, add_comm, show (2 ^ 8 : ℕ) = 256 by decide]
    simpa using Odd.nat_add_dvd_pow_add_pow 256 1 ⟨j, rfl⟩
  have h257p : Nat.Prime 257 := by norm_num
  have h257n : 257 ∣ n := (h257p.dvd_mul.mp (h257.trans hseed)).resolve_left (by decide)
  have h257mem : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨h257p, h257n, hpos.ne'⟩
  have h257notS : 257 ∉ S := two_five_seven_notMem_admissible hSz hSprod
  have hmod := honly5 257 h257mem (by decide) (by decide) (by decide) h257notS
  omega

lemma not_seven_dvd_two_pow_add_one (a : ℕ) : ¬ 7 ∣ 1 + 2 ^ a := by
  intro hd
  have h0 : (1 + 2 ^ a) % 7 = 0 := Nat.mod_eq_zero_of_dvd hd
  have hmod : (2 ^ a) % 7 = 1 ∨ (2 ^ a) % 7 = 2 ∨ (2 ^ a) % 7 = 4 := by
    have hdiv : a = 3 * (a / 3) + a % 3 := (Nat.div_add_mod a 3).symm
    have h8 : (2 ^ 3) % 7 = 1 := by decide
    have hpow : (2 ^ a) % 7 = (2 ^ (a % 3)) % 7 := by
      conv_lhs => rw [hdiv]
      rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (2 ^ 3), h8, one_pow]
      simp only [Nat.one_mod, one_mul, Nat.mod_mod]
    rw [hpow]
    have hr : a % 3 < 3 := Nat.mod_lt a (by decide)
    interval_cases (a % 3) <;> decide
  omega

lemma unique_factor_of_simple_prime {n c : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hc : c.Prime) (hc2 : c ≠ 2) (hcfac : n.factorization c = 1) :
    ∃ r ∈ n.primeFactors, c ∣ 1 + r ^ n.factorization r ∧
      ∀ r' ∈ n.primeFactors.erase r, ¬ c ∣ 1 + r' ^ n.factorization r' := by
  have hpos : 0 < n := hn.2
  have hbal := prod_eq_two_mul_up hn
  have hcdvd : c ∣ 2 * n := dvd_mul_of_dvd_right
    ((hc.dvd_iff_one_le_factorization hpos.ne').mpr (by omega)) 2
  rw [← hbal] at hcdvd
  obtain ⟨r, hr, hcr⟩ := (hc.prime.dvd_finsetProd_iff _).mp hcdvd
  refine ⟨r, hr, hcr, fun r' hr' hcr' => ?_⟩
  obtain ⟨hne, hr'm⟩ := Finset.mem_erase.mp hr'
  have hsub : ({r, r'} : Finset ℕ) ⊆ n.primeFactors := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact hr
    · exact hr'm
  have hpair : (1 + r ^ n.factorization r) * (1 + r' ^ n.factorization r') ∣ 2 * n := by
    rw [← hbal]
    have hp := Finset.prod_dvd_prod_of_subset ({r, r'} : Finset ℕ) n.primeFactors
      (fun q => 1 + q ^ n.factorization q) hsub
    rwa [Finset.prod_pair hne.symm] at hp
  have hc2d : c ^ 2 ∣ 2 * n := by
    rw [pow_two]
    exact (mul_dvd_mul hcr hcr').trans hpair
  have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hc.ne_zero)
    (by omega : 2 * n ≠ 0)).mpr hc2d c
  rw [hc.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization, Finsupp.single_eq_of_ne hc2, zero_add, hcfac] at hle
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1.H2 := by
  rintro ⟨A₁, hA₁⟩ ⟨A₂, hA₂⟩
  refine ⟨max A₁ A₂, ?_⟩
  intro n hn hnsq S hS hSz hSprod h4 h3 h5 h7 hnot19 hN
  have hpos : 0 < n := hn.2
  have ha4 : 4 ≤ padicValNat 2 n := four_le_two_val hn h4 h3 h5
  have hnotS : ∀ p : ℕ, p < 128 → p ∉ S := fun p hp hm => by have := (hSz p hm).1; omega
  have f3 := factorization_eq_one_of_notMem hpos hS Nat.prime_three (by decide) h3 (hnotS 3 (by decide))
  have f5 := factorization_eq_one_of_notMem hpos hS Nat.prime_five (by decide) h5 (hnotS 5 (by decide))
  have f7 := factorization_eq_one_of_notMem hpos hS (by decide) (by decide) h7 (hnotS 7 (by decide))
  have hbal := prod_eq_two_mul_up hn
  have h5mem : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_five, h5, hpos.ne'⟩
  have honly5 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1 := by
    intro p hp hp2 hp3 hp5 hpnotS
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp0 : p % 3 ≠ 0 := fun h0 =>
      hp3 ((hpp.dvd_iff_eq (by decide)).mp (Nat.dvd_of_mod_eq_zero h0))
    by_contra hne1
    have hp_mod2 : p % 3 = 2 := by
      have : p % 3 < 3 := Nat.mod_lt p (by decide)
      omega
    have hpfac := factorization_eq_one_of_notMem hpos hS hpp hp2
      (Nat.dvd_of_mem_primeFactors hp) hpnotS
    have hsub : ({5, p} : Finset ℕ) ⊆ n.primeFactors := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact h5mem
      · exact hp
    have hpair : (1 + 5) * (1 + p) ∣ 2 * n := by
      rw [← hbal]
      have hpr := Finset.prod_dvd_prod_of_subset ({5, p} : Finset ℕ) n.primeFactors
        (fun q => 1 + q ^ n.factorization q) hsub
      rw [Finset.prod_pair hp5.symm, f5, hpfac, pow_one, pow_one] at hpr
      exact hpr
    have h3p : 3 ∣ 1 + p := Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hp_mod2])
    have h9n : 3 ^ 2 ∣ 2 * n := by
      rw [pow_two]
      exact (mul_dvd_mul (by decide : 3 ∣ 1 + 5) h3p).trans hpair
    have hle := (Nat.factorization_le_iff_dvd (by decide : 3 ^ 2 ≠ 0)
      (Nat.mul_ne_zero (by decide) hpos.ne')).mpr h9n 3
    rw [Nat.prime_three.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization, Finsupp.single_eq_of_ne (by decide : (3 : ℕ) ≠ 2),
      zero_add, f3] at hle
    exact absurd hle (by decide)
  have h16 : 16 ∣ padicValNat 2 n := sixteen_dvd_of_only_five hn hSz hSprod h4 ha4 honly5
  have ha16 : 16 ≤ padicValNat 2 n := by obtain ⟨k, hk⟩ := h16; omega
  have h2fac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hSres := hN S Finset.Subset.rfl
    (fun z hz => ⟨((hS z).mp hz).1, (hSz z hz).1, (hSz z hz).2⟩) hSprod
  obtain ⟨p0, hp0_prime, hp0_dvd, hp0_notS, h5p0⟩ := hSres.2.2
  have hp0_mem : p0 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp0_prime, hp0_dvd, hpos.ne'⟩
  have hp0_2 : p0 ≠ 2 := by rintro rfl; norm_num at h5p0
  have hp0_fac := factorization_eq_one_of_notMem hpos hS hp0_prime hp0_2 hp0_dvd hp0_notS
  obtain ⟨p, hp_mem, h5p, h5uniq⟩ := unique_factor_of_simple_prime hn Nat.prime_five (by decide) f5
  have hpeq : p = p0 := by
    by_contra hne
    have h := h5uniq p0 (Finset.mem_erase.mpr ⟨Ne.symm hne, hp0_mem⟩)
    rw [hp0_fac, pow_one, add_comm] at h
    exact h h5p0
  subst hpeq
  rw [hp0_fac, pow_one] at h5p
  have hp3 : p ≠ 3 := by rintro rfl; norm_num at h5p
  have hp5 : p ≠ 5 := by rintro rfl; norm_num at h5p
  have hp_mod3 : p % 3 = 1 := honly5 p hp0_mem hp0_2 hp3 hp5 hp0_notS
  have hp_odd : p % 2 = 1 := by
    rcases hp0_prime.eq_two_or_odd with h | h
    · exact absurd h hp0_2
    · exact h
  have hp_mod30 : p % 30 = 19 := by
    have := Nat.mod_eq_zero_of_dvd h5p
    omega
  have hp_ge79 : 79 ≤ p := by
    by_contra hlt
    have hcases : p = 19 ∨ p = 49 := by omega
    rcases hcases with rfl | rfl
    · exact hnot19 hp0_dvd
    · norm_num at hp0_prime
  have h5_wit : ∃ p ∈ n.primeFactors, p ∉ S ∧ n.factorization p = 1 ∧ 79 ≤ p ∧ p % 30 = 19 ∧
      5 ∣ 1 + p ∧ ∀ r ∈ n.primeFactors.erase p, ¬ 5 ∣ 1 + r ^ n.factorization r :=
    ⟨p, hp0_mem, hp0_notS, hp0_fac, hp_ge79, hp_mod30, h5p, h5uniq⟩
  obtain ⟨q, hq_mem, h7q, h7uniq⟩ := unique_factor_of_simple_prime hn (by decide) (by decide) f7
  by_cases h7core : ∃ z ∈ S, 7 ∣ 1 + z ^ n.factorization z
  · exact (hA₁ n hn hnsq S hS hSz hSprod ha16 h16 h3 h5 h7 hnot19 honly5 h5_wit h7core).trans
      (le_max_left _ _)
  · push Not at h7core
    have hqnotS : q ∉ S := fun hm => h7core q hm h7q
    have hq2 : q ≠ 2 := by
      rintro rfl
      rw [h2fac] at h7q
      exact not_seven_dvd_two_pow_add_one _ h7q
    have hq_prime := Nat.prime_of_mem_primeFactors hq_mem
    have hqfac := factorization_eq_one_of_notMem hpos hS hq_prime hq2
      (Nat.dvd_of_mem_primeFactors hq_mem) hqnotS
    rw [hqfac, pow_one] at h7q
    have hq3 : q ≠ 3 := by rintro rfl; norm_num at h7q
    have hq5 : q ≠ 5 := by rintro rfl; norm_num at h7q
    have hq_mod3 : q % 3 = 1 := honly5 q hq_mem hq2 hq3 hq5 hqnotS
    have hq_odd : q % 2 = 1 := by
      rcases hq_prime.eq_two_or_odd with h | h
      · exact absurd h hq2
      · exact h
    have hq_mod42 : q % 42 = 13 := by
      have := Nat.mod_eq_zero_of_dvd h7q
      omega
    have hq_ge13 : 13 ≤ q := by omega
    exact (hA₂ n hn hnsq S hS hSz hSprod ha16 h16 h3 h5 h7 hnot19 honly5 h5_wit
      ⟨q, hq_mem, hqnotS, hqfac, hq_ge13, hq_mod42, h7q, h7uniq⟩).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H2_R2
