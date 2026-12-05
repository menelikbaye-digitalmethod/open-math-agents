import OMAReductions.R_Erdos1052_erdos_1052_R9_H2_R2

/-! Subbarao–Warren `3`-free exponent and prime-factor lower bounds for `5 ≤ v_2(n)`. -/

namespace OMA.E1052R9H2R2H2

private lemma mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔
      d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

private lemma prod_eq_two_mul_and_self {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n ∧
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  obtain ⟨hs, hpos⟩ := h
  have hn : n ≠ 0 := hpos.ne'
  have hself_mem : n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
    rw [mem_udiv, Nat.div_self hpos]; exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩
  have hprop : Erdos1052.properUnitaryDivisors n =
      (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
    ext d
    simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
      Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, h2⟩, hd, hc⟩; exact ⟨h2.ne, ⟨hd, hn⟩, hc⟩
    · rintro ⟨hne, ⟨hd, _⟩, hc⟩
      have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
      exact ⟨⟨Nat.pos_of_ne_zero hd0, lt_of_le_of_ne (Nat.le_of_dvd hpos hd) hne⟩, hd, hc⟩
  have hsum : ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
    rw [← Finset.sum_erase_add _ _ hself_mem, ← hprop, hs]; ring
  have hpp0 : ∀ S ⊆ n.primeFactors, ∏ p ∈ S, p ^ n.factorization p ≠ 0 := fun S hS =>
    Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero
  have hfac_pp : ∀ S ⊆ n.primeFactors, ∀ q,
      (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
    intro S hS q
    rw [Nat.factorization_prod (fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero),
      Finsupp.finsetSum_apply, Finset.sum_congr rfl (fun p hp => by
        rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply]),
      Finset.sum_ite_eq']
  have hpf_pp : ∀ S ⊆ n.primeFactors, (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
    intro S hS; ext q
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hfac_pp S hS]
    split_ifs with hq
    · simp only [hq, iff_true]
      exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS hq)
    · simp [hq]
  have hmem_pp : ∀ S ⊆ n.primeFactors,
      (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
    intro S hS
    have h0 := hpp0 S hS
    have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
      rw [← Nat.factorization_le_iff_dvd h0 hn]; intro q; rw [hfac_pp S hS]; split_ifs <;> simp
    refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
    have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd hpos hdvd) (Nat.pos_of_ne_zero h0)).ne'
    have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
    have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
    rw [hfac_pp S hS] at e1
    rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, hfac_pp S hS] at e2
    split_ifs at e1 e2 <;> omega
  have heq_pp : ∀ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors,
      d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
    intro d hd
    obtain ⟨hdn, _, hc⟩ := mem_udiv.mp hd
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hdn)
    have hsub := Nat.primeFactors_mono hdn hn
    refine Nat.eq_of_factorization_eq hd0 (hpp0 _ hsub) fun q => ?_
    rw [hfac_pp _ hsub]
    split_ifs with hq
    · have hqp := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      have hnd : ¬ q ∣ n / d := fun h' => hqp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hqd h')
      have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hpos hdn) (Nat.pos_of_ne_zero hd0)).ne'
      conv_rhs => rw [← Nat.mul_div_cancel' hdn]
      rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
    · by_contra h'; exact hq (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')
  refine ⟨?_, (heq_pp n hself_mem).symm⟩
  rw [← hsum, Finset.prod_one_add]
  exact (Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => hmem_pp S (Finset.mem_powerset.mp hS))
    (fun d hd => (heq_pp d hd).symm)
    (fun S hS => hpf_pp S (Finset.mem_powerset.mp hS))
    (fun d hd => heq_pp d hd)).symm

private lemma card_odd_primeFactors_le {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 := by
  have hpos : 0 < n := h.2
  have h1 := (prod_eq_two_mul_and_self h).1
  have hev : ∀ p ∈ n.primeFactors.erase 2, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    obtain ⟨hp2, hp1⟩ := Finset.mem_erase.mp hp
    have hpo : Odd p := (Nat.prime_of_mem_primeFactors hp1).odd_of_ne_two hp2
    rw [add_comm, ← even_iff_two_dvd]
    exact hpo.pow.add_one
  have hdvd : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
    rw [← h1, ← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ hev).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _))
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle := (padicValNat_dvd_iff_le (by omega : 2 * n ≠ 0)).mp hdvd
  rw [padicValNat.mul (by norm_num) hpos.ne', padicValNat_self] at hle
  omega

private lemma two_pow_add_one_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha1 : 1 ≤ padicValNat 2 n) : 2 ^ padicValNat 2 n + 1 ∣ n := by
  have hpos : 0 < n := hn.2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2dvd : 2 ∣ n := dvd_of_one_le_padicValNat ha1
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hpos.ne'⟩
  have hbal := (prod_eq_two_mul_and_self hn).1
  rw [← Finset.mul_prod_erase _ _ h2mem, Nat.factorization_def n Nat.prime_two] at hbal
  have hdvd : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
    rw [← hbal, add_comm]
    exact dvd_mul_right _ _
  have hodd : Odd (2 ^ padicValNat 2 n + 1) :=
    Even.add_one ((Nat.even_pow' (by omega)).mpr even_two)
  exact (Nat.Coprime.symm (Nat.coprime_two_left.mpr hodd)).dvd_of_dvd_mul_left hdvd

private lemma two_pow_mod_three_of_odd {a : ℕ} (h : Odd a) : 2 ^ a % 3 = 2 := by
  obtain ⟨k, rfl⟩ := h
  have h4 : (2 ^ 2) ^ k % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  rw [pow_succ, pow_mul, Nat.mul_mod, h4]

private lemma prod_le_prod_range (T : Finset ℕ) (hT : ∀ q ∈ T, q % 6 = 1 ∧ 7 ≤ q) :
    ∏ q ∈ T, (1 + 1 / (q : ℚ)) ≤
      ∏ i ∈ Finset.range T.card, (1 + 1 / ((6 * i + 7 : ℕ) : ℚ)) := by
  induction T using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have ha_notin : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hs : ∀ q ∈ s, q % 6 = 1 ∧ 7 ≤ q := fun q hq => hT q (Finset.mem_insert_of_mem hq)
    obtain ⟨ha6, ha7⟩ := hT a (Finset.mem_insert_self a s)
    have hcard : s.card ≤ (Finset.range ((a - 7) / 6)).card := by
      apply Finset.card_le_card_of_injOn (fun q => (q - 7) / 6)
      · intro q hq
        have hq' := hs q hq
        have hqa := hlt q hq
        simp only [Finset.coe_range, Set.mem_Iio, Finset.mem_range]
        omega
      · intro q hq q' hq' heq
        have h1 := hs q hq
        have h2 := hs q' hq'
        have heq' : (q - 7) / 6 = (q' - 7) / 6 := heq
        omega
    rw [Finset.card_range] at hcard
    have hale : 6 * s.card + 7 ≤ a := by omega
    rw [Finset.prod_insert ha_notin, Finset.card_insert_of_notMem ha_notin,
      Finset.prod_range_succ]
    have h1 : (1 : ℚ) + 1 / (a : ℚ) ≤ 1 + 1 / ((6 * s.card + 7 : ℕ) : ℚ) := by
      have hpos : (0 : ℚ) < ((6 * s.card + 7 : ℕ) : ℚ) := by positivity
      have hle : ((6 * s.card + 7 : ℕ) : ℚ) ≤ (a : ℚ) := by exact_mod_cast hale
      linarith [one_div_le_one_div_of_le hpos hle]
    have h0 : (0 : ℚ) ≤ ∏ q ∈ s, (1 + 1 / (q : ℚ)) :=
      Finset.prod_nonneg fun _ _ => by positivity
    calc (1 + 1 / (a : ℚ)) * ∏ q ∈ s, (1 + 1 / (q : ℚ))
        ≤ (1 + 1 / ((6 * s.card + 7 : ℕ) : ℚ)) *
            ∏ i ∈ Finset.range s.card, (1 + 1 / ((6 * i + 7 : ℕ) : ℚ)) :=
          mul_le_mul h1 (ih hs) h0 (by positivity)
      _ = _ := mul_comm _ _

private lemma prod_range_mono {k K : ℕ} (h : k ≤ K) :
    ∏ i ∈ Finset.range k, (1 + 1 / ((6 * i + 7 : ℕ) : ℚ)) ≤
      ∏ i ∈ Finset.range K, (1 + 1 / ((6 * i + 7 : ℕ) : ℚ)) := by
  apply Finset.prod_le_prod_of_subset_of_one_le (Finset.range_mono h)
  · intro _ _; positivity
  · intro i _ _
    have : (0 : ℚ) ≤ 1 / ((6 * i + 7 : ℕ) : ℚ) := by positivity
    linarith

private lemma prod_twelve :
    ∏ i ∈ Finset.range 12, (1 + 1 / ((6 * i + 7 : ℕ) : ℚ)) < 8 / 5 := by
  simp only [Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num

private lemma odd_abundancy {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha1 : 1 ≤ padicValNat 2 n) :
    ∏ p ∈ n.primeFactors.erase 2, (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) =
      2 * (2 : ℚ) ^ padicValNat 2 n / (1 + (2 : ℚ) ^ padicValNat 2 n) := by
  have hpos : 0 < n := hn.2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2dvd : 2 ∣ n := dvd_of_one_le_padicValNat ha1
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hpos.ne'⟩
  obtain ⟨hbal, hself⟩ := prod_eq_two_mul_and_self hn
  rw [← Finset.mul_prod_erase _ _ h2mem, Nat.factorization_def n Nat.prime_two] at hbal hself
  have hB : (0 : ℚ) < ((∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p : ℕ) : ℚ) := by
    have : 0 < ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p :=
      Finset.prod_pos fun p hp =>
        pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).pos _
    exact_mod_cast this
  have hterm : ∀ p ∈ n.primeFactors.erase 2, (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) =
      (((1 + p ^ n.factorization p : ℕ)) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ) := by
    intro p hp
    have hp0 : (0 : ℚ) < ((p ^ n.factorization p : ℕ) : ℚ) := by
      have : 0 < p ^ n.factorization p :=
        pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).pos _
      exact_mod_cast this
    rw [Nat.cast_add, Nat.cast_one, add_div, div_self hp0.ne', add_comm]
  rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod]
  have hx : (0 : ℚ) < 1 + (2 : ℚ) ^ padicValNat 2 n := by positivity
  rw [div_eq_div_iff hB.ne' hx.ne']
  have e1 : ((1 + 2 ^ padicValNat 2 n : ℕ) : ℚ) *
      ((∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) : ℕ) : ℚ) = 2 * (n : ℚ) := by
    exact_mod_cast hbal
  have e2 : ((2 ^ padicValNat 2 n : ℕ) : ℚ) *
      ((∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p : ℕ) : ℚ) = (n : ℚ) := by
    exact_mod_cast hself
  push_cast at e1 e2 ⊢
  linear_combination e1 - 2 * e2

end OMA.E1052R9H2R2H2

open OMA.E1052R9H2R2H2 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R9_H2_R2.H2 := by
  intro n hn ha5 h3
  have hpos : 0 < n := hn.2
  have ha1 : 1 ≤ padicValNat 2 n := by omega
  have hbal := (prod_eq_two_mul_and_self hn).1
  have hseed := two_pow_add_one_dvd hn ha1
  have heven : Even (padicValNat 2 n) := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    have h := two_pow_mod_three_of_odd hodd
    exact h3 ((Nat.dvd_of_mod_eq_zero (by omega)).trans hseed)
  have h3n : ¬ 3 ∣ 2 * n := by
    intro h
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h with h | h
    · omega
    · exact h3 h
  have hcomp : ∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1 := by
    intro p hp hp2
    have hdvd : 1 + p ^ n.factorization p ∣ 2 * n := by
      rw [← hbal]
      exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
    rcases (show p ^ n.factorization p % 3 = 0 ∨ p ^ n.factorization p % 3 = 1 ∨
        p ^ n.factorization p % 3 = 2 by omega) with h | h | h
    · exfalso
      have h3p : 3 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_three (Nat.dvd_of_mod_eq_zero h)
      exact h3 (h3p.trans (Nat.dvd_of_mem_primeFactors hp))
    · exact h
    · exfalso
      exact h3n ((Nat.dvd_of_mod_eq_zero (by omega)).trans hdvd)
  have hcard13 : 13 ≤ (n.primeFactors.erase 2).card := by
    by_contra hlt
    have hle12 : (n.primeFactors.erase 2).card ≤ 12 := by omega
    have hinj : Set.InjOn (fun p => p ^ n.factorization p) (n.primeFactors.erase 2 : Finset ℕ) := by
      intro p hp p' hp' heq
      have hpm := Finset.mem_of_mem_erase (Finset.mem_coe.mp hp)
      have hpm' := Finset.mem_of_mem_erase (Finset.mem_coe.mp hp')
      have hpp := Nat.prime_of_mem_primeFactors hpm
      have hpp' := Nat.prime_of_mem_primeFactors hpm'
      have he : n.factorization p ≠ 0 :=
        (hpp.factorization_pos_of_dvd hpos.ne' (Nat.dvd_of_mem_primeFactors hpm)).ne'
      have hd : p ∣ p' ^ n.factorization p' := by
        have h : p ∣ p ^ n.factorization p := dvd_pow_self p he
        have heq' : p ^ n.factorization p = p' ^ n.factorization p' := heq
        rwa [heq'] at h
      exact (Nat.prime_dvd_prime_iff_eq hpp hpp').mp (hpp.dvd_of_dvd_pow hd)
    have hT : ∀ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p),
        q % 6 = 1 ∧ 7 ≤ q := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hp2, hpm⟩ := Finset.mem_erase.mp hp
      have hpp := Nat.prime_of_mem_primeFactors hpm
      have hmod3 := hcomp p hpm hp2
      have hodd : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two hp2).pow
      obtain ⟨j, hj⟩ := hodd
      have hge : 2 ≤ p ^ n.factorization p := by
        have he : n.factorization p ≠ 0 :=
          (hpp.factorization_pos_of_dvd hpos.ne' (Nat.dvd_of_mem_primeFactors hpm)).ne'
        calc 2 ≤ p := hpp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right hpp.pos (by omega)
      show p ^ n.factorization p % 6 = 1 ∧ 7 ≤ p ^ n.factorization p
      constructor <;> omega
    have hcardT : ((n.primeFactors.erase 2).image (fun p => p ^ n.factorization p)).card ≤ 12 := by
      rw [Finset.card_image_of_injOn hinj]
      exact hle12
    have hprodT : ∏ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p),
        (1 + 1 / (q : ℚ)) =
        2 * (2 : ℚ) ^ padicValNat 2 n / (1 + (2 : ℚ) ^ padicValNat 2 n) := by
      rw [Finset.prod_image hinj]
      exact odd_abundancy hn ha1
    have hbound := prod_le_prod_range _ hT
    rw [hprodT] at hbound
    have h12 := (prod_range_mono hcardT).trans_lt prod_twelve
    have hx : (0 : ℚ) < 1 + (2 : ℚ) ^ padicValNat 2 n := by positivity
    have hx4 : (4 : ℚ) ≤ (2 : ℚ) ^ padicValNat 2 n :=
      calc (4 : ℚ) = 2 ^ 2 := by norm_num
        _ ≤ (2 : ℚ) ^ padicValNat 2 n := pow_le_pow_right₀ (by norm_num) (by omega)
    have hlow : (8 : ℚ) / 5 ≤ 2 * (2 : ℚ) ^ padicValNat 2 n / (1 + (2 : ℚ) ^ padicValNat 2 n) := by
      rw [div_le_div_iff₀ (by norm_num) hx]
      nlinarith
    linarith
  have hle_val := card_odd_primeFactors_le hn
  exact ⟨by omega, heven, by omega⟩
