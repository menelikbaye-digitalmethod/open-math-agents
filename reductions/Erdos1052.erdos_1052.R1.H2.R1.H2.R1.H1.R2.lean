import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1

/-!
# Divisibility-by-16, 13-exclusion, and 7/19 parent-source dichotomy in the 19-core

Reduction of `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1` (the residue family with `5, 7, 19 ∣ n`)
via:
1. Unconditional exclusion of `13 ∣ n` from the unitary abundancy bound
   `(4/3) * (6/5) * (8/7) * (20/19) * (14/13) = 53760 / 25935 > 2`.
2. Uniqueness of `5` as the sole simple odd prime of `n` congruent to `2 (mod 3)` (all other
   simple odd primes `p ≠ 3, 5` satisfy `p % 3 = 1`).
3. Unconditional proof of `16 ∣ padicValNat 2 n` and `16 ≤ padicValNat 2 n` (ruling out
   `a % 8 = 4` via `17 ∣ 2^a + 1` and `a % 16 = 8` via `257 ∣ 2^a + 1` together with
   `257 ∉ S` from admissibility `(257 + 1) / (257 - 2 - 1) > 2101 / 2097`).
4. Proof that neither `7` nor `19` divides `2^a + 1` (since `Even a`), forcing both `7` and `19`
   to divide `1 + q ^ e_q` for some odd prime `q ∣ n`.
5. Clean dichotomy:
   - `H1`: At least one of `7` or `19` is supplied by a repeated-core shift `1 + z ^ e_z` (`z ∈ S`).
   - `H2`: Both `7` and `19` have unique simple odd prime parents `q` (`q % 42 = 13`, `55 ≤ q`)
     and `p` (`p % 114 = 37`, `37 ≤ p`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2

open scoped Classical

/-- Repeated-core source branch: at least one of `7` or `19` divides `1 + z ^ e_z` for some
repeated prime `z ∈ S`, with `16 ≤ a`, `16 ∣ a`, `¬ 13 ∣ n`, and every simple prime `≠ 2, 3, 5`
congruent to `1 (mod 3)`. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    ((∃ z ∈ S, 7 ∣ 1 + z ^ n.factorization z) ∨ (∃ z ∈ S, 19 ∣ 1 + z ^ n.factorization z)) →
    padicValNat 2 n ≤ A

/-- Simple-parent branch: both `7` and `19` are supplied by unique simple odd primes `q` and `p`
satisfying the CRT locks `q % 42 = 13` (`55 ≤ q`) and `p % 114 = 37` (`37 ≤ p`). -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧ 55 ≤ q ∧ q % 42 = 13 ∧ 7 ∣ 1 + q ∧
      ∀ r ∈ n.primeFactors.erase q, ¬ 7 ∣ 1 + r ^ n.factorization r) →
    (∃ p ∈ n.primeFactors, p ∉ S ∧ n.factorization p = 1 ∧ 37 ≤ p ∧ p % 114 = 37 ∧ 19 ∣ 1 + p ∧
      ∀ r ∈ n.primeFactors.erase p, ¬ 19 ∣ 1 + r ^ n.factorization r) →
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
  have h2notm : 2 ∉ n.primeFactors := fun hm => h2not (Nat.dvd_of_mem_primeFactors hm)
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
  have hge2 : 2 ≤ n.factorization p := by omega
  have hp2d : p ^ 2 ∣ n := (hp.pow_dvd_iff_le_factorization hpos.ne').mpr hge2
  exact hnot ((hS p).mpr ⟨hp, hp2, hp2d⟩)

lemma not_thirteen_dvd {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hSz : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) : ¬ 13 ∣ n := by
  intro h13
  have hpos : 0 < n := hn.2
  have hnotS : ∀ p : ℕ, p < 128 → p ∉ S := fun p hp hm => by have := (hSz p hm).1; omega
  have f3 := factorization_eq_one_of_notMem hpos hS Nat.prime_three (by decide) h3 (hnotS 3 (by decide))
  have f5 := factorization_eq_one_of_notMem hpos hS Nat.prime_five (by decide) h5 (hnotS 5 (by decide))
  have f7 := factorization_eq_one_of_notMem hpos hS (by decide) (by decide) h7 (hnotS 7 (by decide))
  have f13 := factorization_eq_one_of_notMem hpos hS (by decide) (by decide) h13 (hnotS 13 (by decide))
  have f19 := factorization_eq_one_of_notMem hpos hS (by decide) (by decide) h19 (hnotS 19 (by decide))
  let T : Finset ℕ := {3, 5, 7, 13, 19}
  have hTn : T ⊆ n.primeFactors := by
    intro q hq
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hpos.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_five, h5, hpos.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨by decide, h7, hpos.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨by decide, h13, hpos.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨by decide, h19, hpos.ne'⟩
  have hbal := prod_eq_two_mul_up hn
  have hself := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_primeFactors_pow_self hpos.ne'
  have hrest_le : (∏ p ∈ n.primeFactors \ T, p ^ n.factorization p) ≤
      ∏ p ∈ n.primeFactors \ T, (1 + p ^ n.factorization p) :=
    Finset.prod_le_prod' fun _ _ => Nat.le_add_left _ 1
  have hsplit_num : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
      (∏ p ∈ T, (1 + p ^ n.factorization p)) * ∏ p ∈ n.primeFactors \ T, (1 + p ^ n.factorization p) := by
    rw [mul_comm, Finset.prod_sdiff hTn]
  have hsplit_den : ∏ p ∈ n.primeFactors, p ^ n.factorization p =
      (∏ p ∈ T, p ^ n.factorization p) * ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p := by
    rw [mul_comm, Finset.prod_sdiff hTn]
  have hTnum : ∏ p ∈ T, (1 + p ^ n.factorization p) = 53760 := by
    simp [T, f3, f5, f7, f13, f19]
  have hTden : ∏ p ∈ T, p ^ n.factorization p = 25935 := by
    simp [T, f3, f5, f7, f13, f19]
  have hrest_pos : 0 < ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p :=
    Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).pos _
  have hineq : 53760 * (∏ p ∈ n.primeFactors \ T, p ^ n.factorization p) ≤
      2 * (25935 * ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p) := by
    calc
      53760 * (∏ p ∈ n.primeFactors \ T, p ^ n.factorization p)
          ≤ 53760 * (∏ p ∈ n.primeFactors \ T, (1 + p ^ n.factorization p)) :=
            Nat.mul_le_mul_left 53760 hrest_le
      _ = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by rw [hsplit_num, hTnum]
      _ = 2 * n := hbal
      _ = 2 * (∏ p ∈ n.primeFactors, p ^ n.factorization p) := by rw [hself]
      _ = 2 * (25935 * ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p) := by rw [hsplit_den, hTden]
  omega

lemma two_five_seven_notMem_admissible {S : Finset ℕ}
    (hSz : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hSprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    257 ∉ S := by
  intro h257
  have hge1 : ∀ z ∈ S, (1 : ℚ) ≤ ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) := by
    intro z hz
    have h1 := (hSz z hz).2
    have hden : (0 : ℚ) < (z : ℚ) - 2 - (S.card : ℚ) := by
      have : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast h1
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
  have h258 : ((257 : ℚ) + 1) / 254 ≤ ((257 : ℚ) + 1) / ((257 : ℚ) - 2 - (S.card : ℚ)) := by
    exact div_le_div_of_nonneg_left (by norm_num) hden257 (by linarith)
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
    have hk_odd : Odd k := by
      rw [Nat.odd_iff]
      omega
    obtain ⟨j, rfl⟩ := hk_odd
    have h17 : 17 ∣ 1 + 2 ^ padicValNat 2 n := by
      rw [hk, show 4 * (2 * j + 1) = 4 * (2 * j + 1) by rfl, pow_mul, add_comm]
      have h16 : (2 ^ 4 : ℕ) = 16 := by decide
      rw [h16]
      have hd : (16 + 1 : ℕ) ∣ 16 ^ (2 * j + 1) + 1 ^ (2 * j + 1) :=
        Odd.nat_add_dvd_pow_add_pow 16 1 ⟨j, rfl⟩
      simpa using hd
    have h17n : 17 ∣ n := by
      have := h17.trans hseed
      exact ((by decide : Nat.Prime 17).dvd_mul.mp this).resolve_left (by decide)
    have h17mem : 17 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h17n, hpos.ne'⟩
    have h17notS : 17 ∉ S := fun hm => by have := (hSz 17 hm).1; omega
    have hmod := honly5 17 h17mem (by decide) (by decide) (by decide) h17notS
    omega
  by_contra hnot16
  obtain ⟨k, hk⟩ := h8
  have hk_odd : Odd k := by
    rw [Nat.odd_iff]
    omega
  obtain ⟨j, rfl⟩ := hk_odd
  have h257 : 257 ∣ 1 + 2 ^ padicValNat 2 n := by
    rw [hk, pow_mul, add_comm]
    have h256 : (2 ^ 8 : ℕ) = 256 := by decide
    rw [h256]
    have hd : (256 + 1 : ℕ) ∣ 256 ^ (2 * j + 1) + 1 ^ (2 * j + 1) :=
      Odd.nat_add_dvd_pow_add_pow 256 1 ⟨j, rfl⟩
    simpa using hd
  have h257p : Nat.Prime 257 := by norm_num
  have h257n : 257 ∣ n := by
    have := h257.trans hseed
    exact (h257p.dvd_mul.mp this).resolve_left (by decide)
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

lemma not_nineteen_dvd_two_pow_even_add_one {a : ℕ} (ha : Even a) : ¬ 19 ∣ 1 + 2 ^ a := by
  intro hd
  have h0 : (1 + 2 ^ a) % 19 = 0 := Nat.mod_eq_zero_of_dvd hd
  obtain ⟨k, rfl⟩ := ha
  have hdiv : k = 9 * (k / 9) + k % 9 := (Nat.div_add_mod k 9).symm
  have h49 : (4 ^ 9) % 19 = 1 := by decide
  have hpow : (2 ^ (k + k)) % 19 = (4 ^ (k % 9)) % 19 := by
    rw [show k + k = 2 * k by omega, pow_mul, show (2 ^ 2 : ℕ) = 4 by decide]
    conv_lhs => rw [hdiv]
    rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (4 ^ 9), h49, one_pow]
    simp only [Nat.one_mod, one_mul, Nat.mod_mod]
  have hr : k % 9 < 9 := Nat.mod_lt k (by decide)
  rw [Nat.add_mod, hpow] at h0
  interval_cases (k % 9) <;> norm_num at h0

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

lemma crt_mod_42 {q : ℕ} (h2 : q % 2 = 1) (h3 : q % 3 = 1) (h7 : 7 ∣ 1 + q) : q % 42 = 13 := by
  have := Nat.mod_eq_zero_of_dvd h7
  omega

lemma crt_mod_114 {p : ℕ} (h2 : p % 2 = 1) (h3 : p % 3 = 1) (h19 : 19 ∣ 1 + p) : p % 114 = 37 := by
  have := Nat.mod_eq_zero_of_dvd h19
  omega

lemma ge_55_of_mod_42_ne_13 {q : ℕ} (h42 : q % 42 = 13) (hne : q ≠ 13) : 55 ≤ q := by omega

lemma ge_37_of_mod_114 {p : ℕ} (h114 : p % 114 = 37) : 37 ≤ p := by omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨A₁, hA₁⟩ ⟨A₂, hA₂⟩
  refine ⟨max A₁ A₂, ?_⟩
  intro n hn hnsq S hS hSz hSprod h4 h3 h5 h7 h19 hN
  have hpos : 0 < n := hn.2
  have ha4 : 4 ≤ padicValNat 2 n := four_le_two_val hn h4 h3 h5
  have hnotS : ∀ p : ℕ, p < 128 → p ∉ S := fun p hp hm => by have := (hSz p hm).1; omega
  have f3 := factorization_eq_one_of_notMem hpos hS Nat.prime_three (by decide) h3 (hnotS 3 (by decide))
  have f5 := factorization_eq_one_of_notMem hpos hS Nat.prime_five (by decide) h5 (hnotS 5 (by decide))
  have f7 := factorization_eq_one_of_notMem hpos hS (by decide) (by decide) h7 (hnotS 7 (by decide))
  have f19 := factorization_eq_one_of_notMem hpos hS (by decide) (by decide) h19 (hnotS 19 (by decide))
  have hnot13 : ¬ 13 ∣ n := not_thirteen_dvd hn hS hSz h3 h5 h7 h19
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
  obtain ⟨q, hq_mem, h7q, h7uniq⟩ := unique_factor_of_simple_prime hn (by decide) (by decide) f7
  obtain ⟨p, hp_mem, h19p, h19uniq⟩ := unique_factor_of_simple_prime hn (by decide) (by decide) f19
  by_cases hcore : (∃ z ∈ S, 7 ∣ 1 + z ^ n.factorization z) ∨
      (∃ z ∈ S, 19 ∣ 1 + z ^ n.factorization z)
  · exact (hA₁ n hn hnsq S hS hSz hSprod ha16 h16 h3 h5 h7 h19 hnot13 honly5 hcore).trans
      (le_max_left _ _)
  · push Not at hcore
    have hqnotS : q ∉ S := fun hm => hcore.1 q hm h7q
    have hpnotS : p ∉ S := fun hm => hcore.2 p hm h19p
    have hq2 : q ≠ 2 := by
      rintro rfl
      rw [h2fac] at h7q
      exact not_seven_dvd_two_pow_add_one _ h7q
    have hp2 : p ≠ 2 := by
      rintro rfl
      rw [h2fac] at h19p
      exact not_nineteen_dvd_two_pow_even_add_one (by obtain ⟨k, hk⟩ := h16; exact ⟨8 * k, by omega⟩) h19p
    have hq_prime := Nat.prime_of_mem_primeFactors hq_mem
    have hp_prime := Nat.prime_of_mem_primeFactors hp_mem
    have hqfac := factorization_eq_one_of_notMem hpos hS hq_prime hq2
      (Nat.dvd_of_mem_primeFactors hq_mem) hqnotS
    have hpfac := factorization_eq_one_of_notMem hpos hS hp_prime hp2
      (Nat.dvd_of_mem_primeFactors hp_mem) hpnotS
    rw [hqfac, pow_one] at h7q
    rw [hpfac, pow_one] at h19p
    have hq3 : q ≠ 3 := by rintro rfl; norm_num at h7q
    have hq5 : q ≠ 5 := by rintro rfl; norm_num at h7q
    have hp3 : p ≠ 3 := by rintro rfl; norm_num at h19p
    have hp5 : p ≠ 5 := by rintro rfl; norm_num at h19p
    have hq_mod3 : q % 3 = 1 := honly5 q hq_mem hq2 hq3 hq5 hqnotS
    have hp_mod3 : p % 3 = 1 := honly5 p hp_mem hp2 hp3 hp5 hpnotS
    have hq_odd : q % 2 = 1 := by
      rcases hq_prime.eq_two_or_odd with h | h
      · exact absurd h hq2
      · exact h
    have hp_odd : p % 2 = 1 := by
      rcases hp_prime.eq_two_or_odd with h | h
      · exact absurd h hp2
      · exact h
    have hq_mod42 : q % 42 = 13 := crt_mod_42 hq_odd hq_mod3 h7q
    have hq_ge55 : 55 ≤ q := ge_55_of_mod_42_ne_13 hq_mod42 (by
      rintro rfl; exact hnot13 (Nat.dvd_of_mem_primeFactors hq_mem))
    have hp_mod114 : p % 114 = 37 := crt_mod_114 hp_odd hp_mod3 h19p
    have hp_ge37 : 37 ≤ p := ge_37_of_mod_114 hp_mod114
    refine (hA₂ n hn hnsq S hS hSz hSprod ha16 h16 h3 h5 h7 h19 hnot13 honly5
      ⟨q, hq_mem, hqnotS, hqfac, hq_ge55, hq_mod42, h7q, h7uniq⟩
      ⟨p, hp_mem, hpnotS, hpfac, hp_ge37, hp_mod114, h19p, h19uniq⟩).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2
