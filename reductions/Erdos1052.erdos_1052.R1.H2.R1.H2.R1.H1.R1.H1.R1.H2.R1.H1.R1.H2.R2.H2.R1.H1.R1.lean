import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R2.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R2.H2.R1.H1
-- Credit: @mfmiami
-- uses note #242506

/-!
# Odd-Exponent Elimination and 4-Way Even-Exponent Split for `Erdos1052...R2.H2.R1.H1`

Eliminates `Odd (n.factorization z)` completely for all `w : Fin 63472`:
- If `Odd (n.factorization z)`, then `z + 1 ∣ 1 + z ^ n.factorization z ∣ 2 * n`.
- Every odd prime factor `t ∣ z + 1` satisfies `t ≤ (z + 1) / 2 ≤ 31736 < 41348`.
- `t ∉ S` because `(1 + 5 / z) * (1 + 5 / t) > 5001 / 5000` for `z < 63472, t ≤ 31736`.
- `t ∉ {3, 5, 7, 19, 31, 607}` because each is already supplied by `1 + s` for a distinct
  simple prime `s ∈ {5, 19, 223, 607, 3967, 19423}` dividing `n`, which would force `t ^ 2 ∣ n`.
- Squarefreeness of the odd part `m = ordCompl[2] (z + 1)` and `223 * 3967 > 63472` force
  `z + 1 = 2^k * m` with `k < 16` and `m ∈ {1, 223, 3967, 8191, 19423}`.
- The only four values in `[25000, 63472)` congruent to `1 mod 3` are `32767, 28543, 31735, 38845`,
  all composite.

Hence `Even (n.factorization z)` holds unconditionally, and we split the surviving even-exponent
problem by `(n.factorization z % 4 = 2 ∨ 4 ∣ n.factorization z)` and `(padicValNat 2 n % 32 = 16 ∨ 64 ∣ padicValNat 2 n)`.
-/

namespace Erdos1052R2H2R1H1R1Helpers

lemma pair_cost_absurd {S : Finset ℕ} {z t : ℕ} (hz : z ∈ S) (ht : t ∈ S) (hne : t ≠ z)
    (hzpos : 0 < z) (hzlt : z < 63472) (htpos : 0 < t) (htle : t ≤ 31736)
    (hbudget : ∏ x ∈ S, (1 + 5 / (x : ℚ)) ≤ 5001 / 5000) : False := by
  have sub : ({t, z} : Finset ℕ) ⊆ S :=
    Finset.insert_subset ht (Finset.singleton_subset_iff.mpr hz)
  have hle := Finset.prod_le_prod_of_subset_of_one_le (f := fun x : ℕ => 1 + 5 / (x : ℚ)) sub
    (fun x _ => by positivity) (fun x _ _ => le_add_of_nonneg_right (by positivity))
  have hh := hle.trans hbudget
  simp [hne] at hh
  have hz' : (0 : ℚ) < z := by exact_mod_cast hzpos
  have ht' : (0 : ℚ) < t := by exact_mod_cast htpos
  have h1 : (5 : ℚ) / 63472 ≤ 5 / (z : ℚ) :=
    div_le_div_of_nonneg_left (by norm_num) hz' (by exact_mod_cast hzlt.le)
  have h2 : (5 : ℚ) / 31736 ≤ 5 / (t : ℚ) :=
    div_le_div_of_nonneg_left (by norm_num) ht' (by exact_mod_cast htle)
  nlinarith

lemma not_dvd_of_simple_src {n z s t : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hS25k : ∀ x ∈ S, 25000 ≤ x)
    (hzS : z ∈ S)
    (hs_prime : s.Prime) (hs_ne2 : s ≠ 2) (hs_lt : s < 25000) (hsn : s ∣ n)
    (ht_prime : t.Prime) (ht_ne2 : t ≠ 2) (ht_lt : t < 25000) (hts : t ∣ 1 + s) :
    ¬ t ∣ 1 + z ^ n.factorization z := by
  intro htz
  have hn0 : n ≠ 0 := hn.2.ne'
  have hz_ge : 25000 ≤ z := hS25k z hzS
  have hsz : s ≠ z := by omega
  have hsp : s ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hs_prime, hsn, hn0⟩
  have hzp : z ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨((hS z).mp hzS).1, (dvd_pow_self z (by decide : 2 ≠ 0)).trans ((hS z).mp hzS).2.2, hn0⟩
  have hs_notS : s ∉ S := fun h => by have := hS25k s h; omega
  have hs_nsq : ¬ s ^ 2 ∣ n := fun hsq => hs_notS ((hS s).mpr ⟨hs_prime, hs_ne2, hsq⟩)
  have hs_exp : n.factorization s = 1 := by
    have hge1 : 1 ≤ n.factorization s := (hs_prime.dvd_iff_one_le_factorization hn0).mp hsn
    have hlt2 : ¬ 2 ≤ n.factorization s := fun h2 => hs_nsq ((hs_prime.pow_dvd_iff_le_factorization hn0).mpr h2)
    omega
  have hsub : ({s, z} : Finset ℕ) ⊆ n.primeFactors :=
    Finset.insert_subset hsp (Finset.singleton_subset_iff.mpr hzp)
  have hpdvd : (∏ p ∈ ({s, z} : Finset ℕ), (1 + p ^ n.factorization p)) ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  rw [Finset.prod_pair hsz, hs_exp, pow_one] at hpdvd
  have ht2_2n : t ^ 2 ∣ 2 * n := by
    rw [sq]
    exact (mul_dvd_mul hts htz).trans hpdvd
  have hcop : Nat.Coprime (t ^ 2) 2 :=
    (ht_prime.coprime_iff_not_dvd.mpr fun h2 => ht_ne2 ((Nat.prime_dvd_prime_iff_eq ht_prime Nat.prime_two).mp h2)).pow_left 2
  have ht2_n : t ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left ht2_2n
  have htS : t ∈ S := (hS t).mpr ⟨ht_prime, ht_ne2, ht2_n⟩
  have := hS25k t htS
  omega

lemma no_odd_candidate {k m z : ℕ} (hk : k < 16)
    (hm : m = 1 ∨ m = 223 ∨ m = 3967 ∨ m = 8191 ∨ m = 19423)
    (hz1 : z + 1 = 2 ^ k * m) (hzlo : 25000 ≤ z) (hzhi : z < 63472)
    (hz3 : z % 3 = 1) (hzp : z.Prime) : False := by
  have hfour : z = 32767 ∨ z = 28543 ∨ z = 31735 ∨ z = 38845 := by
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> (interval_cases k <;> omega)
  rcases hfour with rfl | rfl | rfl | rfl
  · exact (by norm_num : ¬ Nat.Prime 32767) hzp
  · exact (by norm_num : ¬ Nat.Prime 28543) hzp
  · exact (by norm_num : ¬ Nat.Prime 31735) hzp
  · exact (by norm_num : ¬ Nat.Prime 38845) hzp

lemma even_factorization_z {n z : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n) (h607 : 607 ∣ n)
    (h3967 : 3967 ∣ n) (h19423 : 19423 ∣ n)
    (hbudget : ∏ x ∈ S, (1 + 5 / (x : ℚ)) ≤ 5001 / 5000)
    (hS25k : ∀ x ∈ S, 25000 ≤ x)
    (hq41348 : ∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423)
    (hzS : z ∈ S) (hzlt : z < 63472) (hz3 : z % 3 = 1) :
    Even (n.factorization z) := by
  by_contra hnot
  have hodd : Odd (n.factorization z) := Nat.not_even_iff_odd.mp hnot
  have hn0 : n ≠ 0 := hn.2.ne'
  have hzp : z.Prime := ((hS z).mp hzS).1
  have hzne2 : z ≠ 2 := ((hS z).mp hzS).2.1
  have hzge : 25000 ≤ z := hS25k z hzS
  have hzmem : z ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hzp, (dvd_pow_self z (by decide : 2 ≠ 0)).trans ((hS z).mp hzS).2.2, hn0⟩
  have hsrc : 1 + z ^ n.factorization z ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hzmem
  have hz1_dvd_src : z + 1 ∣ 1 + z ^ n.factorization z := by
    have h := hodd.nat_add_dvd_pow_add_pow z 1
    simpa only [one_pow, add_comm] using h
  have hz1_dvd_2n : z + 1 ∣ 2 * n := hz1_dvd_src.trans hsrc
  have hnot3 : ¬ 3 ∣ 1 + z ^ n.factorization z :=
    not_dvd_of_simple_src hn hS hS25k hzS (by norm_num) (by decide) (by decide) h5
      (by norm_num) (by decide) (by decide) (by decide)
  have hnot5 : ¬ 5 ∣ 1 + z ^ n.factorization z :=
    not_dvd_of_simple_src hn hS hS25k hzS (by norm_num) (by decide) (by decide) h19
      (by norm_num) (by decide) (by decide) (by decide)
  have hnot7 : ¬ 7 ∣ 1 + z ^ n.factorization z :=
    not_dvd_of_simple_src hn hS hS25k hzS (by norm_num) (by decide) (by decide) h223
      (by norm_num) (by decide) (by decide) (by decide)
  have hnot19 : ¬ 19 ∣ 1 + z ^ n.factorization z :=
    not_dvd_of_simple_src hn hS hS25k hzS (by norm_num) (by decide) (by decide) h607
      (by norm_num) (by decide) (by decide) (by decide)
  have hnot31 : ¬ 31 ∣ 1 + z ^ n.factorization z :=
    not_dvd_of_simple_src hn hS hS25k hzS (by norm_num) (by decide) (by decide) h3967
      (by norm_num) (by decide) (by decide) (by decide)
  have hnot607 : ¬ 607 ∣ 1 + z ^ n.factorization z :=
    not_dvd_of_simple_src hn hS hS25k hzS (by norm_num) (by decide) (by decide) h19423
      (by norm_num) (by decide) (by decide) (by decide)
  clear h5 h19 h223 h607 h3967 h19423
  let k := (z + 1).factorization 2
  let m := ordCompl[2] (z + 1)
  have hz1_eq : z + 1 = 2 ^ k * m := by
    dsimp [k, m]
    exact (Nat.ordProj_mul_ordCompl_eq_self (z + 1) 2).symm
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hz1_eq
    exact Nat.succ_ne_zero z hz1_eq
  have hm_ne2 : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero z)
  have hz_odd : Odd z := hzp.odd_of_ne_two hzne2
  have h2dvd_z1 : 2 ∣ z + 1 := by obtain ⟨r, hr⟩ := hz_odd; exact ⟨r + 1, by rw [hr]; ring⟩
  have hk_pos : 1 ≤ k := (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero z)).mp h2dvd_z1
  have hm_le : m ≤ 31736 := by
    have h2k : 2 ≤ 2 ^ k := by
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk_pos
      simpa using this
    clear hnot3 hnot5 hnot7 hnot19 hnot31 hnot607 hbudget hq41348 hS25k hS hn hsrc hz1_dvd_src hz1_dvd_2n
    nlinarith
  have hm_pf : ∀ t ∈ m.primeFactors,
      (t = 223 ∨ t = 3967 ∨ t = 8191 ∨ t = 19423) ∧ m.factorization t = 1 := by
    intro t ht
    have htp : t.Prime := Nat.prime_of_mem_primeFactors ht
    have htdm : t ∣ m := Nat.dvd_of_mem_primeFactors ht
    have htne2 : t ≠ 2 := by rintro rfl; exact hm_ne2 htdm
    have htdz1 : t ∣ z + 1 := htdm.trans ⟨2 ^ k, by rw [hz1_eq]; ring⟩
    have htdsrc : t ∣ 1 + z ^ n.factorization z := htdz1.trans hz1_dvd_src
    have htd2n : t ∣ 2 * n := htdz1.trans hz1_dvd_2n
    have hcop2 : Nat.Coprime t 2 :=
      htp.coprime_iff_not_dvd.mpr fun h2 => htne2 ((Nat.prime_dvd_prime_iff_eq htp Nat.prime_two).mp h2)
    have htdn : t ∣ n := hcop2.dvd_of_dvd_mul_left htd2n
    have htle : t ≤ 31736 := (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) htdm).trans hm_le
    have htnez : t ≠ z := by
      intro heq; subst heq
      have : t ∣ 1 := (Nat.dvd_add_right dvd_rfl).mp htdz1
      exact htp.not_dvd_one this
    have ht_nsq : ¬ t ^ 2 ∣ n := fun hsq =>
      pair_cost_absurd hzS ((hS t).mpr ⟨htp, htne2, hsq⟩) htnez (Nat.lt_of_lt_of_le (by decide) hzge) hzlt htp.pos htle hbudget
    have hcases := hq41348 t htp htdn ht_nsq (Nat.lt_of_le_of_lt htle (by decide))
    have hallow : t = 223 ∨ t = 3967 ∨ t = 8191 ∨ t = 19423 := by
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl htne2
      · exact absurd htdsrc hnot3
      · exact absurd htdsrc hnot5
      · exact absurd htdsrc hnot7
      · exact absurd htdsrc hnot19
      · exact absurd htdsrc hnot31
      · exact Or.inl rfl
      · exact absurd htdsrc hnot607
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    have hme1 : m.factorization t = 1 := by
      have hge1 : 1 ≤ m.factorization t := (htp.dvd_iff_one_le_factorization hm0).mp htdm
      have hlt2 : ¬ 2 ≤ m.factorization t := by
        intro h2
        have ht2m : t ^ 2 ∣ m := (htp.pow_dvd_iff_le_factorization hm0).mpr h2
        have ht2_2n : t ^ 2 ∣ 2 * n := (ht2m.trans ⟨2 ^ k, by rw [hz1_eq]; ring⟩).trans hz1_dvd_2n
        exact ht_nsq ((hcop2.pow_left 2).dvd_of_dvd_mul_left ht2_2n)
      clear hnot3 hnot5 hnot7 hnot19 hnot31 hnot607 hbudget hq41348 hS25k hS hn hsrc hz1_dvd_src hz1_dvd_2n htdsrc htd2n htdz1
      omega
    exact ⟨hallow, hme1⟩
  clear hnot3 hnot5 hnot7 hnot19 hnot31 hnot607 hbudget hq41348 hS25k hS hn hsrc hz1_dvd_src hz1_dvd_2n hzmem hodd hnot
  have hm_card : m.primeFactors.card ≤ 1 := by
    by_contra hgt
    have h2 : 1 < m.primeFactors.card := by omega
    obtain ⟨t1, ht1, t2, ht2, hne⟩ := Finset.one_lt_card.mp h2
    have hp1 := Nat.prime_of_mem_primeFactors ht1
    have hp2 := Nat.prime_of_mem_primeFactors ht2
    have hc1 := (hm_pf t1 ht1).1
    have hc2 := (hm_pf t2 ht2).1
    have hcop : Nat.Coprime t1 t2 := (Nat.coprime_primes hp1 hp2).mpr hne
    have hmul : t1 * t2 ∣ m :=
      hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors ht1) (Nat.dvd_of_mem_primeFactors ht2)
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hmul
    have ht1_ge : 223 ≤ t1 := by rcases hc1 with rfl | rfl | rfl | rfl <;> decide
    have ht2_ge : 223 ≤ t2 := by rcases hc2 with rfl | rfl | rfl | rfl <;> decide
    have hprod_gt : 31736 < t1 * t2 := by nlinarith
    exact absurd (hle.trans hm_le) (not_le_of_gt hprod_gt)
  have hm_val : m = 1 ∨ m = 223 ∨ m = 3967 ∨ m = 8191 ∨ m = 19423 := by
    have hprod : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
      rw [← Nat.support_factorization]
      exact Nat.factorization_prod_pow_eq_self hm0
    by_cases hemp : m.primeFactors = ∅
    · rw [hemp, Finset.prod_empty] at hprod
      exact Or.inl hprod.symm
    · have hcard1 : m.primeFactors.card = 1 := by
        have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hemp)
        omega
      obtain ⟨t, hts⟩ := Finset.card_eq_one.mp hcard1
      have ht : t ∈ m.primeFactors := by rw [hts]; exact Finset.mem_singleton_self t
      obtain ⟨hallow, hme1⟩ := hm_pf t ht
      rw [hts, Finset.prod_singleton, hme1, pow_one] at hprod
      rw [← hprod]
      exact Or.inr hallow
  have hk16 : k < 16 := by
    by_contra hge
    have h16 : 16 ≤ k := by omega
    have hpow : 2 ^ 16 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) h16
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have h16eq : (2 : ℕ) ^ 16 = 65536 := by norm_num
    nlinarith
  exact no_odd_candidate hk16 hm_val hz1_eq hzge hzlt hz3 hzp

lemma sq_add_one_dvd_of_mod4 {z e : ℕ} (hmod : e % 4 = 2) :
    z ^ 2 + 1 ∣ 1 + z ^ e := by
  have he : e = 2 * (2 * (e / 4) + 1) := by omega
  have hodd : Odd (2 * (e / 4) + 1) := ⟨e / 4, rfl⟩
  have h := hodd.nat_add_dvd_pow_add_pow (z ^ 2) 1
  rw [one_pow, ← pow_mul, ← he] at h
  rwa [add_comm 1 (z ^ e)]

end Erdos1052R2H2R1H1R1Helpers

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H2_R1_H1_R1

def H1 : Prop :=
  ∀ w : Fin 63472, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 32 = 16 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    let z : ℕ := w.val
    let q := 2 * z - 1
    z ∈ S → 40422 ≤ z → z % 3 = 1 → S.card ≤ 117 →
    n.factorization z % 4 = 2 → z ^ 2 + 1 ∣ 1 + z ^ n.factorization z →
    (19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n) →
    (∀ r, (19423 < r ∧ r.Prime ∧ r ∣ n ∧ ¬ r ^ 2 ∣ n) ∧ r < 126943 → r = q) →
    (n.primeFactors.filter (fun p => 126943 ≤ p ∧ ¬ p ^ 2 ∣ n)).card ≤ K

def H2 : Prop :=
  ∀ w : Fin 63472, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    64 ∣ padicValNat 2 n →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    let z : ℕ := w.val
    let q := 2 * z - 1
    z ∈ S → z % 3 = 1 → S.card ≤ 117 →
    n.factorization z % 4 = 2 → z ^ 2 + 1 ∣ 1 + z ^ n.factorization z →
    (19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n) →
    (∀ r, (19423 < r ∧ r.Prime ∧ r ∣ n ∧ ¬ r ^ 2 ∣ n) ∧ r < 126943 → r = q) →
    (n.primeFactors.filter (fun p => 126943 ≤ p ∧ ¬ p ^ 2 ∣ n)).card ≤ K

def H3 : Prop :=
  ∀ w : Fin 63472, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 32 = 16 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    let z : ℕ := w.val
    let q := 2 * z - 1
    z ∈ S → 40422 ≤ z → z % 3 = 1 → S.card ≤ 117 →
    4 ∣ n.factorization z → 4 ≤ n.factorization z →
    (19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n) →
    (∀ r, (19423 < r ∧ r.Prime ∧ r ∣ n ∧ ¬ r ^ 2 ∣ n) ∧ r < 126943 → r = q) →
    (n.primeFactors.filter (fun p => 126943 ≤ p ∧ ¬ p ^ 2 ∣ n)).card ≤ K

def H4 : Prop :=
  ∀ w : Fin 63472, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    64 ∣ padicValNat 2 n →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    let z : ℕ := w.val
    let q := 2 * z - 1
    z ∈ S → z % 3 = 1 → S.card ≤ 117 →
    4 ∣ n.factorization z → 4 ≤ n.factorization z →
    (19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n) →
    (∀ r, (19423 < r ∧ r.Prime ∧ r ∣ n ∧ ¬ r ^ 2 ∣ n) ∧ r < 126943 → r = q) →
    (n.primeFactors.filter (fun p => 126943 ≤ p ∧ ¬ p ^ 2 ∣ n)).card ≤ K

lemma split_a_mod {a : ℕ} (h16 : 16 ∣ a) (h64 : a % 64 ≠ 32) : a % 32 = 16 ∨ 64 ∣ a := by
  by_cases hm : a % 32 = 16
  · exact Or.inl hm
  · exact Or.inr (Nat.dvd_of_mod_eq_zero (by omega))

lemma split_ez {e : ℕ} (hev : Even e) (hge2 : 2 ≤ e) : e % 4 = 2 ∨ (4 ∣ e ∧ 4 ≤ e) := by
  obtain ⟨r, rfl⟩ := hev
  by_cases hr : r % 2 = 1
  · exact Or.inl (by omega)
  · exact Or.inr ⟨Nat.dvd_of_mod_eq_zero (by omega), by omega⟩

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H2_R1.H1 := by
  intro f1 f2 f3 f4 w
  obtain ⟨K1, hK1⟩ := f1 w
  obtain ⟨K2, hK2⟩ := f2 w
  obtain ⟨K3, hK3⟩ := f3 w
  obtain ⟨K4, hK4⟩ := f4 w
  dsimp only at hK1 hK2 hK3 hK4
  refine ⟨max (max K1 K2) (max K3 K4), ?_⟩
  intro n hn hnsf S hS hS128 hSprod ha4 h3 h5 h7 h19 hN ha16 ha64
    h31 h223 h607 h3967 ha48 h5001 hS25k h8191 hnot7933 hnot16381 h19423 hq41348
  dsimp only
  intro hzS hz3 hS117 hq huniq hlow
  have hev : Even (n.factorization w.val) :=
    Erdos1052R2H2R1H1R1Helpers.even_factorization_z hn hS h5 h19 h223 h607 h3967 h19423
      h5001 hS25k hq41348 hzS w.isLt hz3
  have hge2 : 2 ≤ n.factorization w.val :=
    (((hS w.val).mp hzS).1.pow_dvd_iff_le_factorization hn.2.ne').mp ((hS w.val).mp hzS).2.2
  rcases split_ez hev hge2 with hez2 | ⟨hez4, hez4le⟩
  · have hsqdvd : w.val ^ 2 + 1 ∣ 1 + w.val ^ n.factorization w.val :=
      Erdos1052R2H2R1H1R1Helpers.sq_add_one_dvd_of_mod4 hez2
    rcases split_a_mod ha16 ha64 with hm32 | h64
    · exact (hK1 n hn hnsf S hS hS128 hSprod ha4 h3 h5 h7 h19 hN ha16 hm32
        h31 h223 h607 h3967 ha48 h5001 hS25k h8191 hnot7933 hnot16381 h19423 hq41348
        hzS (hlow hm32) hz3 hS117 hez2 hsqdvd hq huniq).trans
        ((le_max_left K1 K2).trans (le_max_left _ _))
    · exact (hK2 n hn hnsf S hS hS128 hSprod ha4 h3 h5 h7 h19 hN h64
        h31 h223 h607 h3967 ha48 h5001 hS25k h8191 hnot7933 hnot16381 h19423 hq41348
        hzS hz3 hS117 hez2 hsqdvd hq huniq).trans
        ((le_max_right K1 K2).trans (le_max_left _ _))
  · rcases split_a_mod ha16 ha64 with hm32 | h64
    · exact (hK3 n hn hnsf S hS hS128 hSprod ha4 h3 h5 h7 h19 hN ha16 hm32
        h31 h223 h607 h3967 ha48 h5001 hS25k h8191 hnot7933 hnot16381 h19423 hq41348
        hzS (hlow hm32) hz3 hS117 hez4 hez4le hq huniq).trans
        ((le_max_left K3 K4).trans (le_max_right _ _))
    · exact (hK4 n hn hnsf S hS hS128 hSprod ha4 h3 h5 h7 h19 hN h64
        h31 h223 h607 h3967 ha48 h5001 hS25k h8191 hnot7933 hnot16381 h19423 hq41348
        hzS hz3 hS117 hez4 hez4le hq huniq).trans
        ((le_max_right K3 K4).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H2_R1_H1_R1
