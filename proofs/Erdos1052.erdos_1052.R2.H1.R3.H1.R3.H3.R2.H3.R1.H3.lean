import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R2_H3_R1

-- Step Erdos1052.erdos_1052.R2.H1.R3.H1.R3.H3.R2.H3.R1.H3: the hypothesis is the same as that of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R2.H1.R3.H3; its proof, adapted.

namespace OMA.SWMaster_RUa153f594
open Finset

private theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔
      d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

private theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

private theorem proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n =
      (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

private theorem factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

private theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

private theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

private theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

private theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈
      Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

private theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  have hn : n ≠ 0 := hpos.ne'
  have hsum : ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
    rw [proper_eq_erase] at hs
    have hadd := Finset.sum_erase_add (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors)
      (fun d => d) (self_mem_udiv hn)
    omega
  rw [← hsum, Finset.prod_one_add]
  symm
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

theorem odd_prime_two_dvd {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    2 ∣ 1 + p ^ e := by
  have ho : Odd (p ^ e) := (hp.odd_of_ne_two hp2).pow
  obtain ⟨k, hk⟩ := ho
  exact ⟨k + 1, by omega⟩

theorem two_mem_pf {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) : 2 ∈ n.primeFactors := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hprod := prod_eq_two_mul h
  by_contra h2
  have hne1 : n ≠ 1 := by
    rintro rfl
    have h1 := h.1
    simp [Erdos1052.properUnitaryDivisors] at h1
  have hne : n.primeFactors.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have := Nat.prod_primeFactors_pow_factorization hn0
    rw [hemp, Finset.prod_empty] at this
    exact hne1 this
  have h2pow : 2 ^ n.primeFactors.card ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hp2 : p ≠ 2 := fun heq => h2 (heq ▸ hp)
    exact odd_prime_two_dvd (Nat.prime_of_mem_primeFactors hp) hp2
  rw [hprod] at h2pow
  have hndvd2 : ¬ 2 ∣ n := fun hd => h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hn0⟩)
  have hcard1 : n.primeFactors.card = 1 := by
    by_contra hne_one
    have hge2 : 2 ≤ n.primeFactors.card := by
      have := hne.card_pos; omega
    have h4 : 4 ∣ 2 * n := (Nat.pow_dvd_pow 2 hge2).trans h2pow
    obtain ⟨m, hm⟩ := h4
    exact hndvd2 ⟨m, by omega⟩
  obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard1
  have hn_eq : n = p ^ n.factorization p := by
    have := Nat.prod_primeFactors_pow_factorization hn0
    rw [hp_eq, Finset.prod_singleton] at this
    exact this
  rw [hp_eq, Finset.prod_singleton] at hprod
  have hp_mem : p ∈ n.primeFactors := by rw [hp_eq]; exact Finset.mem_singleton_self p
  have hp_gt : 1 < p ^ n.factorization p := by
    have hpp := Nat.prime_of_mem_primeFactors hp_mem
    have hpe : 0 < n.factorization p :=
      hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp_mem)
    exact one_lt_pow₀ hpp.one_lt hpe.ne'
  have : 1 + p ^ n.factorization p = 2 * p ^ n.factorization p := hprod.trans (congrArg (2 * ·) hn_eq)
  omega

theorem padic_eq_fac2 {n : ℕ} : n.factorization 2 = padicValNat 2 n :=
  Nat.factorization_def n Nat.prime_two

theorem two_pow_add_one_dvd {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n := by
  have hn0 : n ≠ 0 := h.2.ne'
  have h2 := two_mem_pf h
  have hprod := prod_eq_two_mul h
  rw [← Finset.mul_prod_erase _ _ h2, padic_eq_fac2] at hprod
  have h2a_dvd : 2 ^ padicValNat 2 n ∣ n := by
    rw [← padic_eq_fac2]
    exact Nat.ordProj_dvd n 2
  have hmul : 2 * n = 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) := by
    rw [pow_succ', mul_assoc, Nat.mul_div_cancel' h2a_dvd]
  rw [hmul] at hprod
  have hdvd : 2 ^ padicValNat 2 n + 1 ∣ 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) :=
    ⟨∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p), by linarith only [hprod]⟩
  have ha_pos : 0 < padicValNat 2 n := by
    rw [← padic_eq_fac2]
    exact Nat.prime_two.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors h2)
  have hodd : Odd (2 ^ padicValNat 2 n + 1) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ha_pos
    refine ⟨2 ^ k, ?_⟩
    rw [hk, pow_add, pow_one]
  have hcop : Nat.Coprime (2 ^ padicValNat 2 n + 1) (2 ^ (padicValNat 2 n + 1)) :=
    hodd.coprime_two_left.symm.pow_right _
  exact hcop.dvd_of_dvd_mul_left hdvd

theorem sum_val2_odd {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      padicValNat 2 n + 1 := by
  have hn0 : n ≠ 0 := h.2.ne'
  have h2 := two_mem_pf h
  have hprod := prod_eq_two_mul h
  rw [← Finset.mul_prod_erase _ _ h2] at hprod
  have ha_pos : 0 < n.factorization 2 :=
    Nat.prime_two.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors h2)
  have h2ne : 1 + 2 ^ n.factorization 2 ≠ 0 := by positivity
  have hprod_ne : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hfac := congrArg (fun x => x.factorization 2) hprod
  rw [Nat.factorization_mul h2ne hprod_ne, Nat.factorization_mul (by decide) hn0,
    Nat.factorization_prod (fun _ _ => by positivity)] at hfac
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_finsetSum, Finset.sum_apply,
    Nat.Prime.factorization_self Nat.prime_two] at hfac
  have h2odd : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ha_pos
    rw [hk, pow_add, pow_one]
    intro ⟨m, hm⟩; omega
  rw [Nat.factorization_eq_zero_of_not_dvd h2odd, zero_add, padic_eq_fac2] at hfac
  omega

theorem card_odd_le {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 := by
  have hsum := sum_val2_odd h
  have hle : (n.primeFactors.erase 2).card ≤
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
    calc (n.primeFactors.erase 2).card = ∑ _p ∈ n.primeFactors.erase 2, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun p hp => by
        have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
        have hp2 := (Finset.mem_erase.mp hp).1
        exact Nat.prime_two.factorization_pos_of_dvd (by positivity) (odd_prime_two_dvd hpp hp2)
  omega

theorem odd_prod_eq_rat {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors.erase 2,
      (((p ^ n.factorization p : ℕ) : ℚ) + 1) / (p ^ n.factorization p : ℕ) =
    (2 * (2 ^ padicValNat 2 n : ℚ)) / ((2 ^ padicValNat 2 n : ℚ) + 1) := by
  have hn0 : n ≠ 0 := h.2.ne'
  have h2 := two_mem_pf h
  have hprod := prod_eq_two_mul h
  have hn_eq : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    (Nat.prod_primeFactors_pow_factorization hn0).symm
  have hrat_all : ∏ p ∈ n.primeFactors,
      (((p ^ n.factorization p : ℕ) : ℚ) + 1) / (p ^ n.factorization p : ℕ) = 2 := by
    rw [Finset.prod_div_distrib]
    have hnum : ∏ p ∈ n.primeFactors, (((p ^ n.factorization p : ℕ) : ℚ) + 1) = (2 * n : ℚ) := by
      have h' : ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) = 2 * n := by
        simpa [add_comm] using hprod
      exact_mod_cast h'
    have hden : ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ) = (n : ℚ) := by
      exact_mod_cast hn_eq
    rw [hnum, hden]
    have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn0
    field_simp
  rw [← Finset.mul_prod_erase _ _ h2, padic_eq_fac2] at hrat_all
  have hpow_pos : (0 : ℚ) < (2 ^ padicValNat 2 n : ℚ) := by positivity
  have hden_ne : ((2 ^ padicValNat 2 n : ℚ) + 1) ≠ 0 := by linarith
  have hpow_ne : (2 ^ padicValNat 2 n : ℚ) ≠ 0 := hpow_pos.ne'
  have hcast : (((2 ^ padicValNat 2 n : ℕ) : ℚ) + 1) / ((2 ^ padicValNat 2 n : ℕ) : ℚ) =
      ((2 ^ padicValNat 2 n : ℚ) + 1) / (2 ^ padicValNat 2 n : ℚ) := by push_cast; rfl
  rw [hcast] at hrat_all
  field_simp at hrat_all ⊢
  linarith

private theorem factor_le {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    ((b : ℚ) + 1) / b ≤ ((a : ℚ) + 1) / a := by
  have haQ : (0 : ℚ) < a := by exact_mod_cast ha
  have hbQ : (0 : ℚ) < b := by exact_mod_cast lt_of_lt_of_le ha hab
  have habQ : (a : ℚ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ hbQ haQ]
  nlinarith

private theorem weight_prod_bound {S A : Finset ℕ} {f g : ℕ → ℚ} {c : ℚ}
    (hc : 0 < c) (hf0 : ∀ p ∈ S, 0 ≤ f p)
    (hg : ∀ p ∈ A, c ≤ g p)
    (hfb : ∀ p ∈ S, (p ∈ A → f p ≤ g p) ∧ (p ∉ A → f p ≤ c)) :
    ∏ p ∈ S, f p ≤ (∏ p ∈ A, (g p / c)) * c ^ S.card := by
  classical
  let w : ℕ → ℚ := fun p => if p ∈ A then g p / c else 1
  have hw1 : ∀ p, 1 ≤ w p := by
    intro p
    dsimp only [w]
    split_ifs with hp
    · exact (one_le_div hc).mpr (hg p hp)
    · exact le_rfl
  have hstep : ∏ p ∈ S, f p ≤ ∏ p ∈ S, (w p * c) := by
    apply Finset.prod_le_prod hf0
    intro p hp
    dsimp only [w]
    split_ifs with hpA
    · rw [div_mul_cancel₀ _ hc.ne']
      exact (hfb p hp).1 hpA
    · rw [one_mul]
      exact (hfb p hp).2 hpA
  rw [Finset.prod_mul_distrib, Finset.prod_const] at hstep
  have hw_le : ∏ p ∈ S, w p ≤ ∏ p ∈ A, (g p / c) := by
    have hsplit : ∏ p ∈ S, w p = (∏ p ∈ S ∩ A, w p) * (∏ p ∈ S \ A, w p) := by
      rw [mul_comm, ← Finset.prod_union (Finset.disjoint_sdiff_inter S A), Finset.sdiff_union_inter]
    have hsdiff : ∏ p ∈ S \ A, w p = 1 :=
      Finset.prod_eq_one fun p hp => by simp [w, (Finset.mem_sdiff.mp hp).2]
    rw [hsplit, hsdiff, mul_one]
    have hsub : S ∩ A ⊆ A := Finset.inter_subset_right
    have hle1 := Finset.prod_le_prod_of_subset_of_one_le hsub
      (fun p _ => le_trans zero_le_one (hw1 p))
      (fun p _ _ => hw1 p)
    refine hle1.trans_eq ?_
    exact Finset.prod_congr rfl fun p hp => by simp [w, hp]
  exact hstep.trans (mul_le_mul_of_nonneg_right hw_le (pow_nonneg hc.le _))

private theorem val2_eq_one_mod4 {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hv : (1 + p ^ e).factorization 2 = 1) : p ^ e % 4 = 1 := by
  have hodd : Odd (p ^ e) := (hp.odd_of_ne_two hp2).pow
  obtain ⟨k, hk⟩ := hodd
  by_contra hne
  have hmod3 : p ^ e % 4 = 3 := by omega
  have h4 : 2 ^ 2 ∣ 1 + p ^ e := by omega
  have hge2 : 2 ≤ (1 + p ^ e).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp h4
  omega

private theorem two_pow_ratio_ge {a b : ℕ} (hab : a ≤ b) :
    (2 * (2 ^ a : ℚ)) / ((2 ^ a : ℚ) + 1) ≤ (2 * (2 ^ b : ℚ)) / ((2 ^ b : ℚ) + 1) := by
  have h1 : (0 : ℚ) < (2 ^ a : ℚ) + 1 := by positivity
  have h2 : (0 : ℚ) < (2 ^ b : ℚ) + 1 := by positivity
  rw [div_le_div_iff₀ h1 h2]
  have hpow : (2 ^ a : ℚ) ≤ (2 ^ b : ℚ) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hab
  nlinarith

private theorem pow_ge_self_of_mem {n p : ℕ} (hn0 : n ≠ 0) (hp : p ∈ n.primeFactors) :
    p ≤ p ^ n.factorization p := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpe : 1 ≤ n.factorization p :=
    hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
  exact le_trans (by simp) (Nat.pow_le_pow_right hpp.pos hpe)

private theorem factor_nonneg (x : ℕ) : 0 ≤ ((x : ℚ) + 1) / x := by positivity


/-- Theorem 5: Subbarao–Warren `3`-free exponent and prime-factor-count lower bounds. -/
theorem sw_not_dvd_three {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hge4 : 4 ≤ padicValNat 2 n) (hndvd3 : ¬ 3 ∣ n) :
    12 ≤ padicValNat 2 n ∧ Even (padicValNat 2 n) ∧ 12 ≤ (n.primeFactors.erase 2).card := by
  classical
  have hn0 : n ≠ 0 := h.2.ne'
  have h2 := two_mem_pf h
  let S := n.primeFactors.erase 2
  have heven : Even (padicValNat 2 n) := by
    by_contra hnot
    have hodd : Odd (padicValNat 2 n) := Nat.not_even_iff_odd.mp hnot
    have h3dvd : 3 ∣ 2 ^ padicValNat 2 n + 1 := by
      obtain ⟨k, hk⟩ := hodd
      rw [hk]
      have hmod : (2 ^ (2 * k + 1) + 1) % 3 = 0 := by
        rw [Nat.add_mod, pow_succ, pow_mul, show 2 ^ 2 = 4 by decide, Nat.mul_mod, Nat.pow_mod]
        norm_num
      exact Nat.dvd_of_mod_eq_zero hmod
    have h2a_dvd : 2 ^ padicValNat 2 n ∣ n := by
      rw [← padic_eq_fac2]; exact Nat.ordProj_dvd n 2
    exact hndvd3 ((h3dvd.trans (two_pow_add_one_dvd h)).trans (Nat.div_dvd_of_dvd h2a_dvd))
  have hmod3 : ∀ p ∈ S, p ^ n.factorization p % 3 = 1 := by
    intro p hp
    have hp_pf := Finset.mem_of_mem_erase hp
    have hpp := Nat.prime_of_mem_primeFactors hp_pf
    have hp3 : p ≠ 3 := fun heq => hndvd3 (heq ▸ Nat.dvd_of_mem_primeFactors hp_pf)
    have hnot0 : p ^ n.factorization p % 3 ≠ 0 := by
      intro h0
      have h3p : 3 ∣ p := Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h0)
      exact hp3 ((Nat.dvd_prime hpp).mp h3p |>.resolve_left (by decide)).symm
    by_contra hne1
    have hm2 : p ^ n.factorization p % 3 = 2 := by omega
    have h3fac : 3 ∣ 1 + p ^ n.factorization p := by omega
    have hprod := prod_eq_two_mul h
    have h3_2n : 3 ∣ 2 * n := h3fac.trans ((Finset.dvd_prod_of_mem _ hp_pf).trans (by rw [hprod]))
    exact hndvd3 ((by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left h3_2n)
  have hSge12 : 12 ≤ S.card := by
    by_contra! hlt12
    have hSc : S.card ≤ 11 := by omega
    let f : ℕ → ℚ := fun p => (((p ^ n.factorization p : ℕ) : ℚ) + 1) / (p ^ n.factorization p : ℕ)
    let g : ℕ → ℚ := fun p => ((p : ℚ) + 1) / p
    have hub := weight_prod_bound (S := S) (A := ({7, 13, 19} : Finset ℕ)) (f := f) (g := g) (c := 26 / 25)
      (by norm_num) (fun _ _ => factor_nonneg _)
      (fun p hp => by simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> norm_num [g])
      (fun p hp => by
        have hpS := hp
        have hp2 := (Finset.mem_erase.mp hpS).1
        have hp_pf := Finset.mem_of_mem_erase hpS
        have hpp := Nat.prime_of_mem_primeFactors hp_pf
        have hp3 : p ≠ 3 := fun heq => hndvd3 (heq ▸ Nat.dvd_of_mem_primeFactors hp_pf)
        have hpe := pow_ge_self_of_mem hn0 hp_pf
        have he1 : 1 ≤ n.factorization p := hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp_pf)
        have hm1 := hmod3 p hp
        constructor
        · intro _; exact factor_le hpp.pos hpe
        · intro hnot
          have hp7 : p ≠ 7 := fun h' => hnot (by simp [h'])
          have hp13 : p ≠ 13 := fun h' => hnot (by simp [h'])
          have hp19 : p ≠ 19 := fun h' => hnot (by simp [h'])
          have h25 : 25 ≤ p ^ n.factorization p := by
            by_cases hlt25 : p < 25
            · have hcases : p = 5 ∨ p = 11 ∨ p = 17 ∨ p = 23 := by
                have := hpp.two_le
                by_contra! hne
                have : p = 4 ∨ p = 6 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 12 ∨ p = 14 ∨ p = 15 ∨
                    p = 16 ∨ p = 18 ∨ p = 20 ∨ p = 21 ∨ p = 22 ∨ p = 24 := by omega
                rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl <;> exact absurd hpp (by decide)
              have he2 : 2 ≤ n.factorization p := by
                by_contra! hlt2
                have heq1 : n.factorization p = 1 := by omega
                rw [heq1, pow_one] at hm1
                rcases hcases with rfl | rfl | rfl | rfl <;> omega
              rcases hcases with rfl | rfl | rfl | rfl <;>
                (have := Nat.pow_le_pow_right hpp.pos he2; omega)
            · omega
          dsimp only [f]; exact (factor_le (by decide : 0 < 25) h25).trans_eq (by norm_num))
    have hpow : (26 / 25 : ℚ) ^ S.card ≤ (26 / 25 : ℚ) ^ 11 := pow_le_pow_right₀ (by norm_num) hSc
    have hA0 : 0 ≤ ∏ p ∈ ({7, 13, 19} : Finset ℕ), (g p / (26 / 25)) :=
      Finset.prod_nonneg fun p hp => by simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> norm_num [g]
    have hcalc : (∏ p ∈ ({7, 13, 19} : Finset ℕ), (g p / (26 / 25))) * (26 / 25) ^ 11 < 32 / 17 := by
      simp [g]; norm_num
    have hrat := odd_prod_eq_rat h
    have hlo : (32 / 17 : ℚ) ≤ ∏ p ∈ S, f p := by
      rw [hrat]
      have := two_pow_ratio_ge hge4
      norm_num at this
      exact this
    have := hub.trans (mul_le_mul_of_nonneg_left hpow hA0)
    linarith
  have hle : S.card ≤ padicValNat 2 n + 1 := card_odd_le h
  obtain ⟨k, hk⟩ := heven
  exact ⟨by omega, ⟨k, hk⟩, hSge12⟩

end OMA.SWMaster_RUa153f594


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R2_H3_R1.H3 := by
  intro n hn hge4 hndvd3
  exact OMA.SWMaster_RUa153f594.sw_not_dvd_three hn hge4 hndvd3
