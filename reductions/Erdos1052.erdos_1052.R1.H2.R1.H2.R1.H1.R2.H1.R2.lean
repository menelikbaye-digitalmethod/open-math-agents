import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R2.H1.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R2.H1
-- Credit: @tsik2011-dev

/-!
# Repeated-Core 7/19 Source Refinement (`2113 <= z`, `z % 6 = 1`, `Odd e_z`, `1 + z | 2n`)

Refines `OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2.H1` by establishing unconditionally:
1. Every repeated prime `w ∈ S` satisfies `2100 ≤ w` and `¬ 3 ∣ 1 + w ^ n.factorization w`.
2. Any repeated prime `z ∈ S` supplying `7` or `19` has odd exponent `n.factorization z`,
   whence `3 ≤ n.factorization z`, `(1 + z) ∣ 2 * n`, `z % 6 = 1`, and `2113 ≤ z`.
3. By simplicity of `7` and `19`, the repeated supplier `z` is unique in `n.primeFactors`,
   splitting `H1` (repeated supplier of `7`) and `H2` (simple `7`-parent + repeated supplier of `19`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R2

open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2
  (prod_eq_two_mul_up factorization_eq_one_of_notMem not_seven_dvd_two_pow_add_one
   unique_factor_of_simple_prime crt_mod_42 ge_55_of_mod_42_ne_13)

private lemma admissible_ge_2100 {S : Finset ℕ}
    (hSz : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hSprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    {w : ℕ} (hw : w ∈ S) : 2100 ≤ w := by
  have hge1 : ∀ z ∈ S, (1 : ℚ) ≤ ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) := by
    intro z hz
    have hden : (0 : ℚ) < (z : ℚ) - 2 - (S.card : ℚ) := by
      have : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast (hSz z hz).2
      linarith
    rw [one_le_div hden]
    have : (0 : ℚ) ≤ (S.card : ℚ) := Nat.cast_nonneg _
    linarith
  have hsingle : ((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ)) ≤
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
    rw [← Finset.mul_prod_erase S _ hw]
    exact le_mul_of_one_le_right (by linarith [hge1 w hw])
      (Finset.one_le_prod fun z hz => hge1 z (Finset.mem_of_mem_erase hz))
  have hcard1 : (1 : ℚ) ≤ (S.card : ℚ) := by
    exact_mod_cast Finset.one_le_card.mpr ⟨w, hw⟩
  have hdenw : (0 : ℚ) < (w : ℚ) - 2 - (S.card : ℚ) := by
    have : (S.card : ℚ) + 3 ≤ (w : ℚ) := by exact_mod_cast (hSz w hw).2
    linarith
  have hw128 : (128 : ℚ) ≤ (w : ℚ) := by exact_mod_cast (hSz w hw).1
  have hdiv : ((w : ℚ) + 1) / ((w : ℚ) - 3) ≤
      ((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ)) :=
    div_le_div_of_nonneg_left (by linarith) hdenw (by linarith)
  have hbound : ((w : ℚ) + 1) / ((w : ℚ) - 3) ≤ 2101 / 2097 :=
    hdiv.trans (hsingle.trans hSprod)
  have hmul : (w : ℚ) + 1 ≤ (2101 / 2097 : ℚ) * ((w : ℚ) - 3) :=
    (div_le_iff₀ (by linarith)).mp hbound
  have hwq : (2100 : ℚ) ≤ (w : ℚ) := by linarith
  exact_mod_cast hwq

private lemma not_three_dvd_core_shift {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hSz : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) {w : ℕ} (hw : w ∈ S) :
    ¬ 3 ∣ 1 + w ^ n.factorization w := by
  intro h3w
  have hpos : 0 < n := hn.2
  have hnotS : ∀ p : ℕ, p < 128 → p ∉ S := fun p hp hm => by have := (hSz p hm).1; omega
  have f3 := factorization_eq_one_of_notMem hpos hS Nat.prime_three (by decide) h3 (hnotS 3 (by decide))
  have f5 := factorization_eq_one_of_notMem hpos hS Nat.prime_five (by decide) h5 (hnotS 5 (by decide))
  obtain ⟨hwp, -, hwsq⟩ := (hS w).mp hw
  have hwd : w ∣ n := (dvd_pow_self w (by decide : 2 ≠ 0)).trans hwsq
  have hw128 : 128 ≤ w := (hSz w hw).1
  have hw5 : w ≠ 5 := by omega
  have h5mem : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_five, h5, hpos.ne'⟩
  have hwmem : w ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hwp, hwd, hpos.ne'⟩
  have hsub : ({5, w} : Finset ℕ) ⊆ n.primeFactors := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact h5mem
    · exact hwmem
  have hbal := prod_eq_two_mul_up hn
  have hpair : (1 + 5) * (1 + w ^ n.factorization w) ∣ 2 * n := by
    rw [← hbal]
    have hpr := Finset.prod_dvd_prod_of_subset ({5, w} : Finset ℕ) n.primeFactors
      (fun q => 1 + q ^ n.factorization q) hsub
    rw [Finset.prod_pair hw5.symm, f5, pow_one] at hpr
    exact hpr
  have h9n : 3 ^ 2 ∣ 2 * n := by
    rw [pow_two]
    exact (mul_dvd_mul (by decide : 3 ∣ 1 + 5) h3w).trans hpair
  have hle := (Nat.factorization_le_iff_dvd (by decide : 3 ^ 2 ≠ 0)
    (Nat.mul_ne_zero (by decide) hpos.ne')).mpr h9n 3
  rw [Nat.prime_three.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization, Finsupp.single_eq_of_ne (by decide : (3 : ℕ) ≠ 2),
    zero_add, f3] at hle
  exact absurd hle (by decide)

private lemma odd_of_seven_dvd_one_add_pow {z e : ℕ} (hd : 7 ∣ 1 + z ^ e) : Odd e := by
  by_contra hno
  obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hno
  have h0 : (1 + (z ^ k) ^ 2) % 7 = 0 := by
    rw [← pow_mul, show k * 2 = k + k by omega, ← hk]
    exact Nat.mod_eq_zero_of_dvd hd
  rw [Nat.add_mod, Nat.pow_mod] at h0
  have hr : z ^ k % 7 < 7 := Nat.mod_lt _ (by decide)
  interval_cases (z ^ k % 7) <;> norm_num at h0

private lemma odd_of_nineteen_dvd_one_add_pow {z e : ℕ} (hd : 19 ∣ 1 + z ^ e) : Odd e := by
  by_contra hno
  obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hno
  have h0 : (1 + (z ^ k) ^ 2) % 19 = 0 := by
    rw [← pow_mul, show k * 2 = k + k by omega, ← hk]
    exact Nat.mod_eq_zero_of_dvd hd
  rw [Nat.add_mod, Nat.pow_mod] at h0
  have hr : z ^ k % 19 < 19 := Nat.mod_lt _ (by decide)
  interval_cases (z ^ k % 19) <;> norm_num at h0

private lemma core_odd_exp_props {n z : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hSz : ∀ w ∈ S, 128 ≤ w ∧ S.card + 3 ≤ w)
    (hSprod : ∏ w ∈ S, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (hz : z ∈ S) (hodd : Odd (n.factorization z)) :
    2113 ≤ z ∧ z % 6 = 1 ∧ 3 ≤ n.factorization z ∧ (1 + z) ∣ 2 * n := by
  obtain ⟨hzp, hz2, hzsq⟩ := (hS z).mp hz
  have hge2 : 2 ≤ n.factorization z :=
    (hzp.pow_dvd_iff_le_factorization hn.2.ne').mp hzsq
  obtain ⟨k, hk⟩ := hodd
  have hge3 : 3 ≤ n.factorization z := by omega
  have hzdvd_pow : 1 + z ∣ 1 + z ^ n.factorization z := by
    have hd := Odd.nat_add_dvd_pow_add_pow z 1 ⟨k, hk⟩
    simpa [add_comm, one_pow] using hd
  have hzd : z ∣ n := (dvd_pow_self z (by decide : 2 ≠ 0)).trans hzsq
  have hzmem : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hzp, hzd, hn.2.ne'⟩
  have hpow2n : 1 + z ^ n.factorization z ∣ 2 * n := by
    rw [← prod_eq_two_mul_up hn]
    exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hzmem
  have h1z2n : 1 + z ∣ 2 * n := hzdvd_pow.trans hpow2n
  have hnot3shift : ¬ 3 ∣ 1 + z ^ n.factorization z :=
    not_three_dvd_core_shift hn hS hSz h3 h5 hz
  have hnot3z : ¬ 3 ∣ 1 + z := fun h => hnot3shift (h.trans hzdvd_pow)
  have hz2100 : 2100 ≤ z := admissible_ge_2100 hSz hSprod hz
  have hzodd : z % 2 = 1 := by
    rcases hzp.eq_two_or_odd with h | h
    · exact absurd h hz2
    · exact h
  have hz3ne0 : z % 3 ≠ 0 := fun h0 => by
    have : z = 3 := (hzp.dvd_iff_eq (by decide)).mp (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hz3ne2 : z % 3 ≠ 2 := fun h2 =>
    hnot3z (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h2]))
  have hzmod6 : z % 6 = 1 := by omega
  have hz2113 : 2113 ≤ z := by
    by_contra hlt
    have hcases : z = 2101 ∨ z = 2107 := by omega
    rcases hcases with rfl | rfl <;> norm_num at hzp
  exact ⟨hz2113, hzmod6, hge3, h1z2n⟩

/-- Repeated `7`-supplier branch: a unique repeated prime `z ∈ S` with `2113 ≤ z`, `z % 6 = 1`,
odd exponent `e_z ≥ 3`, and `(1 + z) ∣ 2 * n` supplies `7`. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    (∀ w ∈ S, 2100 ≤ w ∧ ¬ 3 ∣ 1 + w ^ n.factorization w) →
    (∃ z ∈ S, 2113 ≤ z ∧ z % 6 = 1 ∧ 3 ≤ n.factorization z ∧ Odd (n.factorization z) ∧
      1 + z ∣ 2 * n ∧ 7 ∣ 1 + z ^ n.factorization z ∧
      ∀ r ∈ n.primeFactors.erase z, ¬ 7 ∣ 1 + r ^ n.factorization r) →
    padicValNat 2 n ≤ A

/-- Simple `7`-parent and repeated `19`-supplier branch: `7` has a unique simple parent
`q % 42 = 13` (`55 ≤ q`), and a unique repeated prime `z ∈ S` (`2113 ≤ z`, `z % 6 = 1`, odd
exponent `e_z ≥ 3`, `(1 + z) ∣ 2 * n`) supplies `19`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    (∀ w ∈ S, 2100 ≤ w ∧ ¬ 3 ∣ 1 + w ^ n.factorization w) →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧ 55 ≤ q ∧ q % 42 = 13 ∧ 7 ∣ 1 + q ∧
      ∀ r ∈ n.primeFactors.erase q, ¬ 7 ∣ 1 + r ^ n.factorization r) →
    (∃ z ∈ S, 2113 ≤ z ∧ z % 6 = 1 ∧ 3 ≤ n.factorization z ∧ Odd (n.factorization z) ∧
      1 + z ∣ 2 * n ∧ 19 ∣ 1 + z ^ n.factorization z ∧
      ∀ r ∈ n.primeFactors.erase z, ¬ 19 ∣ 1 + r ^ n.factorization r) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2.H1 := by
  rintro ⟨A₁, hA₁⟩ ⟨A₂, hA₂⟩
  refine ⟨max A₁ A₂, ?_⟩
  intro n hn hnsq S hS hSz hSprod ha16 h16 h3 h5 h7 h19 hnot13 honly5 hcore
  have hpos : 0 < n := hn.2
  have hnotS : ∀ p : ℕ, p < 128 → p ∉ S := fun p hp hm => by have := (hSz p hm).1; omega
  have hwAll : ∀ w ∈ S, 2100 ≤ w ∧ ¬ 3 ∣ 1 + w ^ n.factorization w := fun w hw =>
    ⟨admissible_ge_2100 hSz hSprod hw, not_three_dvd_core_shift hn hS hSz h3 h5 hw⟩
  have f7 := factorization_eq_one_of_notMem hpos hS (by decide) (by decide) h7 (hnotS 7 (by decide))
  have f19 := factorization_eq_one_of_notMem hpos hS (by decide) (by decide) h19 (hnotS 19 (by decide))
  obtain ⟨q, hq_mem, h7q, h7uniq⟩ := unique_factor_of_simple_prime hn (by decide) (by decide) f7
  by_cases h7core : ∃ z ∈ S, 7 ∣ 1 + z ^ n.factorization z
  · obtain ⟨z, hzS, h7z⟩ := h7core
    obtain ⟨hzp, -, hzsq⟩ := (hS z).mp hzS
    have hzd : z ∣ n := (dvd_pow_self z (by decide : 2 ≠ 0)).trans hzsq
    have hzmem : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hzp, hzd, hpos.ne'⟩
    have hzq : z = q := by
      by_contra hne
      exact h7uniq z (Finset.mem_erase.mpr ⟨hne, hzmem⟩) h7z
    have hodd := odd_of_seven_dvd_one_add_pow h7z
    obtain ⟨hz2113, hzmod6, hze3, h1z2n⟩ :=
      core_odd_exp_props hn hS hSz hSprod h3 h5 hzS hodd
    have h7uniq_z : ∀ r ∈ n.primeFactors.erase z, ¬ 7 ∣ 1 + r ^ n.factorization r := by
      rw [hzq]
      exact h7uniq
    exact (hA₁ n hn hnsq S hS hSz hSprod ha16 h16 h3 h5 h7 h19 hnot13 honly5 hwAll
      ⟨z, hzS, hz2113, hzmod6, hze3, hodd, h1z2n, h7z, h7uniq_z⟩).trans (le_max_left _ _)
  · have hqnotS : q ∉ S := fun hm => h7core ⟨q, hm, h7q⟩
    have h2fac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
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
    have hq_mod42 : q % 42 = 13 := crt_mod_42 hq_odd hq_mod3 h7q
    have hq_ge55 : 55 ≤ q := ge_55_of_mod_42_ne_13 hq_mod42 (by
      rintro rfl; exact hnot13 (Nat.dvd_of_mem_primeFactors hq_mem))
    obtain ⟨z, hzS, h19z⟩ := hcore.resolve_left h7core
    obtain ⟨p, -, h19p, h19uniq⟩ := unique_factor_of_simple_prime hn (by decide) (by decide) f19
    obtain ⟨hzp, -, hzsq⟩ := (hS z).mp hzS
    have hzd : z ∣ n := (dvd_pow_self z (by decide : 2 ≠ 0)).trans hzsq
    have hzmem : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hzp, hzd, hpos.ne'⟩
    have hzp_eq : z = p := by
      by_contra hne
      exact h19uniq z (Finset.mem_erase.mpr ⟨hne, hzmem⟩) h19z
    have hodd := odd_of_nineteen_dvd_one_add_pow h19z
    obtain ⟨hz2113, hzmod6, hze3, h1z2n⟩ :=
      core_odd_exp_props hn hS hSz hSprod h3 h5 hzS hodd
    have h19uniq_z : ∀ r ∈ n.primeFactors.erase z, ¬ 19 ∣ 1 + r ^ n.factorization r := by
      rw [hzp_eq]
      exact h19uniq
    exact (hA₂ n hn hnsq S hS hSz hSprod ha16 h16 h3 h5 h7 h19 hnot13 honly5 hwAll
      ⟨q, hq_mem, hqnotS, hqfac, hq_ge55, hq_mod42, h7q, h7uniq⟩
      ⟨z, hzS, hz2113, hzmod6, hze3, hodd, h1z2n, h19z, h19uniq_z⟩).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R2
