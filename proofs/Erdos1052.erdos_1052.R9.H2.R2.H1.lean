import OMAReductions.R_Erdos1052_erdos_1052_R9_H2_R2
import Mathlib

/-! Subbarao-Warren `v₂(n) ≠ 5` obstruction via the exponential 2-adic weight `(14 / 13) ^ v₂`. -/

open Finset OMA.R_Erdos1052_erdos_1052_R9
open scoped BigOperators

private lemma padicValNat_two_prod {s : Finset ℕ} {f : ℕ → ℕ} (hf : ∀ x ∈ s, f x ≠ 0) :
    padicValNat 2 (∏ x ∈ s, f x) = ∑ x ∈ s, padicValNat 2 (f x) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hfs : ∏ x ∈ s, f x ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun x hx => hf x (Finset.mem_insert_of_mem hx)
    rw [padicValNat.mul hfa hfs, ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))]

private lemma one_le_padicValNat_two_of_odd_prime {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    1 ≤ padicValNat 2 (1 + p ^ e) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hdvd : 2 ∣ 1 + p ^ e := by
    rw [add_comm, ← even_iff_two_dvd]
    exact hodd.pow.add_one
  exact one_le_padicValNat_of_dvd (by positivity) hdvd

private lemma sum_padicValNat_two_eq {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha1 : 1 ≤ padicValNat 2 n) :
    ∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) =
      padicValNat 2 n + 1 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpos : 0 < n := hn.2
  have h2dvd : 2 ∣ n := dvd_of_one_le_padicValNat ha1
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hpos.ne'⟩
  have hbal := prod_eq_two_mul hn
  rw [← Finset.mul_prod_erase _ _ h2mem] at hbal
  have hne1 : 1 + 2 ^ n.factorization 2 ≠ 0 := by positivity
  have hne2 : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hval := congrArg (padicValNat 2) hbal
  rw [padicValNat.mul hne1 hne2, padicValNat.mul (by norm_num) hpos.ne', padicValNat_self] at hval
  have hodd2 : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
    have he : 1 ≤ n.factorization 2 := by
      rw [Nat.factorization_def n Nat.prime_two]; exact ha1
    have h2pow : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    intro hdiv
    have := (Nat.dvd_add_left h2pow).mp hdiv
    norm_num at this
  have hzero : padicValNat 2 (1 + 2 ^ n.factorization 2) = 0 :=
    padicValNat.eq_zero_of_not_dvd hodd2
  rw [hzero, zero_add, padicValNat_two_prod (fun _ _ => by positivity)] at hval
  omega

private lemma two_pow_add_one_dvd_odd_part {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha1 : 1 ≤ padicValNat 2 n) :
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpos : 0 < n := hn.2
  have h2dvd : 2 ∣ n := dvd_of_one_le_padicValNat ha1
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hpos.ne'⟩
  have hbal := prod_eq_two_mul hn
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hdiv2n : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
    rw [← hbal, ← Finset.mul_prod_erase _ _ h2mem, hfac2, add_comm 1 (2 ^ padicValNat 2 n)]
    exact dvd_mul_right _ _
  have hpow_dvd : 2 ^ padicValNat 2 n ∣ n := pow_padicValNat_dvd
  have h2n_eq : 2 * n = 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) := by
    rw [pow_succ', mul_assoc, Nat.mul_div_cancel' hpow_dvd]
  rw [h2n_eq] at hdiv2n
  have hodd : ¬ 2 ∣ 2 ^ padicValNat 2 n + 1 := by
    have h2p : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
    intro hdiv
    have := (Nat.dvd_add_right h2p).mp hdiv
    norm_num at this
  have hcop : Nat.Coprime (2 ^ padicValNat 2 n + 1) (2 ^ (padicValNat 2 n + 1)) :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr hodd).symm).pow_right _
  exact hcop.dvd_of_dvd_mul_left hdiv2n

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R9_H2_R2.H1 := by
  intro n hn _ ha5
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpos : 0 < n := hn.2
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_of_one_le_padicValNat (by omega), hpos.ne'⟩
  have hfac2 : n.factorization 2 = 5 := by rw [Nat.factorization_def n Nat.prime_two, ha5]
  let S := n.primeFactors.erase 2
  have h33 : 33 ∣ n := by
    have hd := (two_pow_add_one_dvd_odd_part hn (by omega)).trans (Nat.div_dvd_of_dvd pow_padicValNat_dvd)
    rwa [ha5] at hd
  have h3S : 3 ∈ S := Finset.mem_erase.mpr
    ⟨by omega, Nat.mem_primeFactors.mpr ⟨Nat.prime_three, dvd_trans (by decide : 3 ∣ 33) h33, hpos.ne'⟩⟩
  have h11S : 11 ∈ S := Finset.mem_erase.mpr
    ⟨by omega, Nat.mem_primeFactors.mpr ⟨by norm_num, dvd_trans (by decide : 11 ∣ 33) h33, hpos.ne'⟩⟩
  let r : ℚ := 14 / 13
  let f (p : ℕ) : ℚ := (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p
  let v (p : ℕ) : ℕ := padicValNat 2 (1 + p ^ n.factorization p)
  have hf_pos (p : ℕ) (hp : p ∈ S) : 0 ≤ f p := by
    have := (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2).pos
    dsimp only [f]
    positivity
  have hprod : ∏ p ∈ S, f p = 64 / 33 := by
    have hbal := prod_eq_two_mul hn
    have hself := prod_primeFactors_pow_self hpos.ne'
    rw [← Finset.mul_prod_erase _ _ h2mem, hfac2] at hbal hself
    have hbalQ : (33 : ℚ) * ∏ p ∈ S, (1 + (p : ℚ) ^ n.factorization p) = 2 * (n : ℚ) := by
      have hq : ((1 + 2 ^ 5) * ∏ p ∈ S, (1 + p ^ n.factorization p) : ℚ) = ((2 * n : ℕ) : ℚ) := by
        exact_mod_cast hbal
      push_cast at hq
      linarith
    have hselfQ : (32 : ℚ) * ∏ p ∈ S, (p : ℚ) ^ n.factorization p = (n : ℚ) := by
      have hq : (2 ^ 5 * ∏ p ∈ S, p ^ n.factorization p : ℚ) = (n : ℚ) := by
        exact_mod_cast hself
      push_cast at hq
      linarith
    have hden_pos : (0 : ℚ) < ∏ p ∈ S, (p : ℚ) ^ n.factorization p := by
      refine Finset.prod_pos fun p hp => ?_
      have := (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2).pos
      positivity
    dsimp only [f]
    rw [Finset.prod_div_distrib, div_eq_div_iff hden_pos.ne' (by norm_num)]
    linarith
  have hvsum : ∑ p ∈ S, v p = 6 := by
    have h := sum_padicValNat_two_eq hn (by omega)
    rw [ha5] at h
    exact h
  have hfrac_le {a b : ℕ} (hb : 0 < b) (hab : b ≤ a) :
      ((1 + (a : ℚ)) / (a : ℚ)) ≤ (1 + (b : ℚ)) / (b : ℚ) := by
    have haQ : (0 : ℚ) < a := by exact_mod_cast (lt_of_lt_of_le hb hab)
    have hbQ : (0 : ℚ) < b := by exact_mod_cast hb
    have habQ : (b : ℚ) ≤ a := by exact_mod_cast hab
    rw [div_le_div_iff₀ haQ hbQ]
    linarith
  have hr1 : (1 : ℚ) ≤ r := by norm_num [r]
  have hb3 : r ^ 2 * f 3 ≤ (4 / 3 : ℚ) * r ^ v 3 := by
    have he : 1 ≤ n.factorization 3 :=
      (Nat.prime_three.dvd_iff_one_le_factorization hpos.ne').mp
        (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp h3S).2)
    rcases eq_or_lt_of_le he with he1 | he2
    · have hv3 : v 3 = 2 := by
        dsimp only [v]
        rw [← he1, show (1 + 3 ^ 1 : ℕ) = 2 ^ 2 by norm_num, padicValNat.prime_pow]
      have hf3 : f 3 = 4 / 3 := by dsimp only [f]; rw [← he1]; norm_num
      rw [hv3, hf3]; ring_nf; exact le_rfl
    · have h9 : 9 ≤ 3 ^ n.factorization 3 :=
        (show (9 : ℕ) = 3 ^ 2 by norm_num) ▸ Nat.pow_le_pow_right (by decide) he2
      have hf3 : f 3 ≤ 10 / 9 := by
        have := hfrac_le (a := 3 ^ n.factorization 3) (b := 9) (by decide) h9
        simpa [f] using this.trans (by norm_num)
      have hv1 : 1 ≤ v 3 := one_le_padicValNat_two_of_odd_prime Nat.prime_three (by omega)
      have hrp : r ^ 1 ≤ r ^ v 3 := pow_le_pow_right₀ hr1 hv1
      have hnum : r ^ 2 * (10 / 9 : ℚ) ≤ (4 / 3 : ℚ) * r ^ 1 := by norm_num [r]
      calc r ^ 2 * f 3
          ≤ r ^ 2 * (10 / 9 : ℚ) := mul_le_mul_of_nonneg_left hf3 (by positivity)
        _ ≤ (4 / 3 : ℚ) * r ^ 1 := hnum
        _ ≤ (4 / 3 : ℚ) * r ^ v 3 := mul_le_mul_of_nonneg_left hrp (by norm_num)
  have hb11 : r ^ 2 * f 11 ≤ (12 / 11 : ℚ) * r ^ v 11 := by
    have h11p : Nat.Prime 11 := by norm_num
    have he : 1 ≤ n.factorization 11 :=
      (h11p.dvd_iff_one_le_factorization hpos.ne').mp
        (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp h11S).2)
    rcases eq_or_lt_of_le he with he1 | he2
    · have hv11 : v 11 = 2 := by
        dsimp only [v]
        rw [← he1, show (1 + 11 ^ 1 : ℕ) = 2 ^ 2 * 3 by norm_num,
          padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
          padicValNat.eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)]
      have hf11 : f 11 = 12 / 11 := by dsimp only [f]; rw [← he1]; norm_num
      rw [hv11, hf11]; ring_nf; exact le_rfl
    · have h121 : 121 ≤ 11 ^ n.factorization 11 :=
        (show (121 : ℕ) = 11 ^ 2 by norm_num) ▸ Nat.pow_le_pow_right (by decide) he2
      have hf11 : f 11 ≤ 122 / 121 := by
        have := hfrac_le (a := 11 ^ n.factorization 11) (b := 121) (by decide) h121
        simpa [f] using this.trans (by norm_num)
      have hv1 : 1 ≤ v 11 := one_le_padicValNat_two_of_odd_prime h11p (by omega)
      have hrp : r ^ 1 ≤ r ^ v 11 := pow_le_pow_right₀ hr1 hv1
      have hnum : r ^ 2 * (122 / 121 : ℚ) ≤ (12 / 11 : ℚ) * r ^ 1 := by norm_num [r]
      calc r ^ 2 * f 11
          ≤ r ^ 2 * (122 / 121 : ℚ) := mul_le_mul_of_nonneg_left hf11 (by positivity)
        _ ≤ (12 / 11 : ℚ) * r ^ 1 := hnum
        _ ≤ (12 / 11 : ℚ) * r ^ v 11 := mul_le_mul_of_nonneg_left hrp (by norm_num)
  let S' := (S.erase 3).erase 11
  have hother (p : ℕ) (hp : p ∈ S') (hp5 : p ≠ 5) : f p ≤ r ^ v p := by
    have hp11 : p ≠ 11 := (Finset.mem_erase.mp hp).1
    have hp3 : p ≠ 3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
    have hpS : p ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2
    have hp2 : p ≠ 2 := (Finset.mem_erase.mp hpS).1
    have hpm : p ∈ n.primeFactors := (Finset.mem_erase.mp hpS).2
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpm
    have he1 : 1 ≤ n.factorization p :=
      (hpp.dvd_iff_one_le_factorization hpos.ne').mp (Nat.dvd_of_mem_primeFactors hpm)
    have hv1 : 1 ≤ v p := one_le_padicValNat_two_of_odd_prime hpp hp2
    by_cases h7 : p = 7 ∧ n.factorization 7 = 1
    · rcases h7 with ⟨rfl, he7⟩
      have hv7 : v 7 = 3 := by
        dsimp only [v]
        rw [he7, show (1 + 7 ^ 1 : ℕ) = 2 ^ 3 by norm_num, padicValNat.prime_pow]
      have hf7 : f 7 = 8 / 7 := by dsimp only [f]; rw [he7]; norm_num
      rw [hv7, hf7]; norm_num [r]
    · have h13 : 13 ≤ p ^ n.factorization p := by
        by_cases hp7 : p = 7
        · subst hp7
          have he2 : 2 ≤ n.factorization 7 := by omega
          exact le_trans (by norm_num : 13 ≤ 7 ^ 2) (Nat.pow_le_pow_right (by decide) he2)
        · have hp13 : 13 ≤ p := by
            by_contra hlt
            have hcases : p = 0 ∨ p = 1 ∨ p = 4 ∨ p = 6 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 12 := by omega
            rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hpp
          exact le_trans hp13 (Nat.le_self_pow (by omega) p)
      have hfr : f p ≤ r := by
        have := hfrac_le (a := p ^ n.factorization p) (b := 13) (by decide) h13
        simpa [f, r] using this.trans (by norm_num)
      exact hfr.trans (by simpa using pow_le_pow_right₀ hr1 hv1)
  have hS'_bound : r * ∏ p ∈ S', f p ≤ (6 / 5 : ℚ) * r ^ ∑ p ∈ S', v p := by
    by_cases h5 : 5 ∈ S'
    · rw [← Finset.mul_prod_erase _ _ h5, ← Finset.add_sum_erase _ _ h5, pow_add]
      have h5p : Nat.Prime 5 := by norm_num
      have h5S : 5 ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp h5).2).2
      have he5 : 1 ≤ n.factorization 5 :=
        (h5p.dvd_iff_one_le_factorization hpos.ne').mp
          (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp h5S).2)
      have hf5 : f 5 ≤ 6 / 5 := by
        have := hfrac_le (a := 5 ^ n.factorization 5) (b := 5) (by decide)
          (Nat.le_self_pow (by omega) 5)
        simpa [f] using this.trans (by norm_num)
      have hv5 : 1 ≤ v 5 := one_le_padicValNat_two_of_odd_prime h5p (by omega)
      have hb5 : r * f 5 ≤ (6 / 5 : ℚ) * r ^ v 5 := by
        have hrp : r ^ 1 ≤ r ^ v 5 := pow_le_pow_right₀ hr1 hv5
        calc r * f 5
            ≤ r * (6 / 5 : ℚ) := mul_le_mul_of_nonneg_left hf5 (by norm_num [r])
          _ = (6 / 5 : ℚ) * r ^ 1 := by ring
          _ ≤ (6 / 5 : ℚ) * r ^ v 5 := mul_le_mul_of_nonneg_left hrp (by norm_num)
      have hrest : ∏ p ∈ S'.erase 5, f p ≤ r ^ ∑ p ∈ S'.erase 5, v p := by
        rw [← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_le_prod (fun p hp => hf_pos p
          ((Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2))
          (fun p hp => hother p (Finset.mem_erase.mp hp).2 (Finset.mem_erase.mp hp).1)
      have hrest_nn : 0 ≤ ∏ p ∈ S'.erase 5, f p :=
        Finset.prod_nonneg fun p hp => hf_pos p
          ((Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2)
      calc r * (f 5 * ∏ p ∈ S'.erase 5, f p)
          = (r * f 5) * ∏ p ∈ S'.erase 5, f p := by ring
        _ ≤ ((6 / 5 : ℚ) * r ^ v 5) * r ^ ∑ p ∈ S'.erase 5, v p :=
            mul_le_mul hb5 hrest hrest_nn (by positivity)
        _ = (6 / 5 : ℚ) * (r ^ v 5 * r ^ ∑ p ∈ S'.erase 5, v p) := by ring
    · have hrest : ∏ p ∈ S', f p ≤ r ^ ∑ p ∈ S', v p := by
        rw [← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_le_prod (fun p hp => hf_pos p
          ((Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2))
          (fun p hp => hother p hp (fun h => h5 (h ▸ hp)))
      have hrest_nn : 0 ≤ ∏ p ∈ S', f p :=
        Finset.prod_nonneg fun p hp => hf_pos p ((Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2)
      exact mul_le_mul (by norm_num [r] : r ≤ 6 / 5) hrest hrest_nn (by norm_num)
  have h11S' : 11 ∈ S.erase 3 := Finset.mem_erase.mpr ⟨by omega, h11S⟩
  have hprod_split : ∏ p ∈ S, f p = f 3 * (f 11 * ∏ p ∈ S', f p) := by
    rw [← Finset.mul_prod_erase S f h3S, ← Finset.mul_prod_erase (S.erase 3) f h11S']
  have hvsum_split : ∑ p ∈ S, v p = v 3 + (v 11 + ∑ p ∈ S', v p) := by
    rw [← Finset.add_sum_erase S v h3S, ← Finset.add_sum_erase (S.erase 3) v h11S']
  have hcomb : r ^ 5 * ∏ p ∈ S, f p ≤ (4 / 3 : ℚ) * (12 / 11) * (6 / 5) * r ^ 6 := by
    have hnn1 : 0 ≤ r ^ 2 * f 11 := mul_nonneg (by positivity) (hf_pos 11 h11S)
    have hnn2 : 0 ≤ r * ∏ p ∈ S', f p :=
      mul_nonneg (by norm_num [r]) (Finset.prod_nonneg fun p hp =>
        hf_pos p ((Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2))
    have hmul12 : (r ^ 2 * f 3) * (r ^ 2 * f 11) ≤ ((4 / 3 : ℚ) * r ^ v 3) * ((12 / 11) * r ^ v 11) :=
      mul_le_mul hb3 hb11 hnn1 (by positivity)
    have hmul123 : ((r ^ 2 * f 3) * (r ^ 2 * f 11)) * (r * ∏ p ∈ S', f p) ≤
        (((4 / 3 : ℚ) * r ^ v 3) * ((12 / 11) * r ^ v 11)) * ((6 / 5) * r ^ ∑ p ∈ S', v p) :=
      mul_le_mul hmul12 hS'_bound hnn2 (by positivity)
    calc r ^ 5 * ∏ p ∈ S, f p
        = ((r ^ 2 * f 3) * (r ^ 2 * f 11)) * (r * ∏ p ∈ S', f p) := by rw [hprod_split]; ring
      _ ≤ (((4 / 3 : ℚ) * r ^ v 3) * ((12 / 11) * r ^ v 11)) * ((6 / 5) * r ^ ∑ p ∈ S', v p) := hmul123
      _ = (4 / 3 : ℚ) * (12 / 11) * (6 / 5) * (r ^ v 3 * (r ^ v 11 * r ^ ∑ p ∈ S', v p)) := by ring
      _ = (4 / 3 : ℚ) * (12 / 11) * (6 / 5) * r ^ (v 3 + (v 11 + ∑ p ∈ S', v p)) := by
          rw [← pow_add, ← pow_add]
      _ = (4 / 3 : ℚ) * (12 / 11) * (6 / 5) * r ^ 6 := by rw [← hvsum_split, hvsum]
  rw [hprod] at hcomb
  norm_num [r] at hcomb
