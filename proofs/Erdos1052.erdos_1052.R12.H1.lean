import OMAReductions.R_Erdos1052_erdos_1052_R12

namespace OMA.P_Erdos1052_erdos_1052_R12_H1

open scoped BigOperators Classical
open Finset

private lemma prod_unitary_eq_two_mul {n : ℕ} (hup : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) = 2 * n := by
  have hn_pos : 0 < n := hup.2
  have hn0 : n ≠ 0 := hn_pos.ne'
  let U : Finset ℕ := n.divisors.filter (fun d => d.Coprime (n / d))
  have hU_sum : ∑ d ∈ U, d = 2 * n := by
    have hprop_eq : Erdos1052.properUnitaryDivisors n = U.erase n := by
      ext d
      simp only [Erdos1052.properUnitaryDivisors, U, Finset.mem_filter, Finset.mem_Ico,
        Finset.mem_erase, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨_, hdn⟩, hdvd, hcop⟩
        exact ⟨hdn.ne, ⟨hdvd, hn0⟩, hcop⟩
      · rintro ⟨hdne, ⟨hdvd, _⟩, hcop⟩
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn_pos
        have hd_le : d ≤ n := Nat.le_of_dvd hn_pos hdvd
        exact ⟨⟨hd_pos, lt_of_le_of_ne hd_le hdne⟩, hdvd, hcop⟩
    have hn_mem : n ∈ U := by
      simp only [U, Finset.mem_filter, Nat.mem_divisors, dvd_refl, hn0, ne_eq, not_false_eq_true,
        and_self, Nat.div_self hn_pos, Nat.coprime_one_right_eq_true]
    have h1 := hup.1
    rw [hprop_eq] at h1
    have h2 := Finset.sum_erase_add U (fun d => d) hn_mem
    omega
  let f : Finset ℕ → ℕ := fun S => ∏ p ∈ S, p ^ n.factorization p
  have hf_dvd_compl : ∀ S ∈ n.primeFactors.powerset, f S * f (n.primeFactors \ S) = n := by
    intro S hS
    have hsub : S ⊆ n.primeFactors := Finset.mem_powerset.mp hS
    simp only [f]
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
    exact (Nat.prod_primeFactors_pow_factorization hn0).symm
  have hf_cop : ∀ S ∈ n.primeFactors.powerset, (f S).Coprime (f (n.primeFactors \ S)) := by
    intro S hS
    have hsub : S ⊆ n.primeFactors := Finset.mem_powerset.mp hS
    refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (hsub hp)
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1
    have hpq : p ≠ q := fun h => (Finset.mem_sdiff.mp hq).2 (h ▸ hp)
    exact ((Nat.coprime_primes hp_prime hq_prime).mpr hpq).pow _ _
  have hf_mem_U : ∀ S ∈ n.primeFactors.powerset, f S ∈ U := by
    intro S hS
    have hmul := hf_dvd_compl S hS
    have hcop := hf_cop S hS
    have hpos : 0 < f S := Nat.pos_of_ne_zero fun h0 => hn0 (by rw [← hmul, h0, zero_mul])
    have hdiv : n / f S = f (n.primeFactors \ S) := by
      calc n / f S = (f S * f (n.primeFactors \ S)) / f S := by rw [hmul]
        _ = f (n.primeFactors \ S) := Nat.mul_div_cancel_left _ hpos
    simp only [U, Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨⟨f (n.primeFactors \ S), hmul.symm⟩, hn0⟩, hdiv ▸ hcop⟩
  have hf_inj : Set.InjOn f (n.primeFactors.powerset : Set (Finset ℕ)) := by
    intro S1 hS1 S2 hS2 hfeq
    have hsub1 : S1 ⊆ n.primeFactors := Finset.mem_powerset.mp (Finset.mem_coe.mp hS1)
    have hsub2 : S2 ⊆ n.primeFactors := Finset.mem_powerset.mp (Finset.mem_coe.mp hS2)
    have hp_mem : ∀ S ⊆ n.primeFactors, ∀ p ∈ n.primeFactors, p ∣ f S ↔ p ∈ S := by
      intro S hsub p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      constructor
      · intro hdvd
        rw [hp_prime.prime.dvd_finsetProd_iff] at hdvd
        obtain ⟨q, hqS, hq⟩ := hdvd
        have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (hsub hqS)
        have hd : p ∣ q := hp_prime.dvd_of_dvd_pow hq
        have heq : p = q := (hq_prime.eq_one_or_self_of_dvd p hd).resolve_left hp_prime.ne_one
        exact heq ▸ hqS
      · intro hpS
        have he : 1 ≤ n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by
          rw [Nat.support_factorization]; exact hp))
        exact dvd_trans (dvd_pow_self p (by omega)) (Finset.dvd_prod_of_mem _ hpS)
    ext p
    by_cases hp : p ∈ n.primeFactors
    · rw [← hp_mem S1 hsub1 p hp, ← hp_mem S2 hsub2 p hp, hfeq]
    · exact ⟨fun h => absurd (hsub1 h) hp, fun h => absurd (hsub2 h) hp⟩
  have hf_surj : ∀ d ∈ U, ∃ S ∈ n.primeFactors.powerset, f S = d := by
    intro d hd
    simp only [U, Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdvd, _⟩, hcop⟩ := hd
    have hd0 : d ≠ 0 := fun h0 => hn0 (by rw [h0] at hdvd; exact zero_dvd_iff.mp hdvd)
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hdvd hn0), ?_⟩
    have hfac_eq : ∀ p ∈ d.primeFactors, n.factorization p = d.factorization p := by
      intro p hp
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
      have hnd0 : n / d ≠ 0 := fun h0 => hn0 (by rw [← hmul, h0, mul_zero])
      rw [← hmul, Nat.factorization_mul hd0 hnd0, Finsupp.add_apply]
      have hp_nd : ¬ p ∣ n / d := by
        intro hdiv
        have hp_d : p ∣ d := Nat.dvd_of_mem_primeFactors hp
        have hp1 : p ∣ Nat.gcd d (n / d) := Nat.dvd_gcd hp_d hdiv
        rw [hcop.gcd_eq_one] at hp1
        exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one hp1
      have h0 : (n / d).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hp_nd
      omega
    calc f d.primeFactors
        = ∏ p ∈ d.primeFactors, p ^ d.factorization p :=
            Finset.prod_congr rfl fun p hp => by rw [hfac_eq p hp]
      _ = d := (Nat.prod_primeFactors_pow_factorization hd0).symm
  rw [Finset.prod_add]
  have hterm : ∀ S ∈ n.primeFactors.powerset,
      (∏ p ∈ S, p ^ n.factorization p) * (∏ _p ∈ n.primeFactors \ S, (1 : ℕ)) = f S := by
    intro S _; simp [f]
  rw [Finset.sum_congr rfl hterm]
  have hsum_img : ∑ d ∈ n.primeFactors.powerset.image f, d = ∑ S ∈ n.primeFactors.powerset, f S :=
    Finset.sum_image (f := id) hf_inj
  have himg : n.primeFactors.powerset.image f = U := by
    ext d; simp only [Finset.mem_image]
    exact ⟨by rintro ⟨S, hS, rfl⟩; exact hf_mem_U S hS, hf_surj d⟩
  rw [← hsum_img, himg, hU_sum]

private lemma prod_one_add_inv_eq_two {n : ℕ} (hup : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + ((p ^ n.factorization p : ℕ) : ℚ)⁻¹) = 2 := by
  have hn0 : n ≠ 0 := hup.2.ne'
  have hprod_nat := prod_unitary_eq_two_mul hup
  have hn_prod : ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ) = (n : ℚ) := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn0).symm
  have hQ_prod : ∏ p ∈ n.primeFactors, (((p ^ n.factorization p : ℕ) : ℚ) + 1) = 2 * (n : ℚ) := by
    exact_mod_cast hprod_nat
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have htermQ : ∀ p ∈ n.primeFactors,
      (1 + ((p ^ n.factorization p : ℕ) : ℚ)⁻¹) * ((p ^ n.factorization p : ℕ) : ℚ) =
      ((p ^ n.factorization p : ℕ) : ℚ) + 1 := by
    intro p hp
    have hp0 : ((p ^ n.factorization p : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
    field_simp [hp0]
  have hmul : (∏ p ∈ n.primeFactors, (1 + ((p ^ n.factorization p : ℕ) : ℚ)⁻¹)) * (n : ℚ) = 2 * (n : ℚ) := by
    calc (∏ p ∈ n.primeFactors, (1 + ((p ^ n.factorization p : ℕ) : ℚ)⁻¹)) * (n : ℚ)
        = (∏ p ∈ n.primeFactors, (1 + ((p ^ n.factorization p : ℕ) : ℚ)⁻¹)) *
            (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ)) := by rw [hn_prod]
      _ = ∏ p ∈ n.primeFactors, ((1 + ((p ^ n.factorization p : ℕ) : ℚ)⁻¹) *
            ((p ^ n.factorization p : ℕ) : ℚ)) := Finset.prod_mul_distrib.symm
      _ = ∏ p ∈ n.primeFactors, (((p ^ n.factorization p : ℕ) : ℚ) + 1) :=
            Finset.prod_congr rfl htermQ
      _ = 2 * (n : ℚ) := hQ_prod
  exact mul_right_cancel₀ hnQ hmul

private lemma v2_sum_odd_eq {n : ℕ} (hup : Erdos1052.IsUnitaryPerfect n) :
    ∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (p ^ n.factorization p + 1) = padicValNat 2 n + 1 := by
  have hn0 : n ≠ 0 := hup.2.ne'
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hprod_nat := prod_unitary_eq_two_mul hup
  have h2n_val : padicValNat 2 (2 * n) = padicValNat 2 n + 1 := by
    rw [padicValNat.mul (by norm_num) hn0, padicValNat.self (by norm_num)]; omega
  have hprod_val : ∀ s : Finset ℕ, (∀ p ∈ s, p ^ n.factorization p + 1 ≠ 0) →
      padicValNat 2 (∏ p ∈ s, (p ^ n.factorization p + 1)) =
      ∑ p ∈ s, padicValNat 2 (p ^ n.factorization p + 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hne
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have ha0 := hne a (Finset.mem_insert_self a s)
      have hs0 : ∏ p ∈ s, (p ^ n.factorization p + 1) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun p hp => hne p (Finset.mem_insert_of_mem hp)
      rw [padicValNat.mul ha0 hs0, ih (fun p hp => hne p (Finset.mem_insert_of_mem hp))]
  have hfull : ∑ p ∈ n.primeFactors, padicValNat 2 (p ^ n.factorization p + 1) = padicValNat 2 n + 1 := by
    rw [← hprod_val _ (fun _ _ => Nat.succ_ne_zero _), hprod_nat, h2n_val]
  by_cases h2 : 2 ∈ n.primeFactors
  · rw [← Finset.add_sum_erase n.primeFactors _ h2] at hfull
    have he2 : 1 ≤ n.factorization 2 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by
      rw [Nat.support_factorization]; exact h2))
    have hodd : ¬ 2 ∣ 2 ^ n.factorization 2 + 1 := by
      have hd : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
      intro h; have := (Nat.dvd_add_right hd).mp h; norm_num at this
    have hz : padicValNat 2 (2 ^ n.factorization 2 + 1) = 0 :=
      padicValNat.eq_zero_of_not_dvd hodd
    omega
  · rw [Finset.erase_eq_of_notMem h2]; exact hfull

private lemma odd_v2_ge_one {n p : ℕ} (hp : p ∈ n.primeFactors.erase 2) :
    1 ≤ padicValNat 2 (p ^ n.factorization p + 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
  have hodd : Odd (p ^ n.factorization p) := (hpr.odd_of_ne_two hne2).pow
  have h2 : 2 ∣ p ^ n.factorization p + 1 := by rcases hodd with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
  exact one_le_padicValNat_of_dvd (Nat.succ_ne_zero _) h2

private lemma v2_three_pow_add_one_odd {b : ℕ} (hb : Odd b) :
    2 ≤ padicValNat 2 (3 ^ b + 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmod : (3 ^ b) % 4 = 3 := by
    rcases hb with ⟨k, rfl⟩
    rw [pow_add, pow_one, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have h4 : 2 ^ 2 ∣ 3 ^ b + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  exact (padicValNat_dvd_iff_le (Nat.succ_ne_zero _)).mp h4

private lemma prod_primes_ge5_le (R : Finset ℕ) (hR : ∀ q ∈ R, q.Prime ∧ 5 ≤ q)
    (e : ℕ → ℕ) (he : ∀ q ∈ R, 1 ≤ e q) (hcard : R.card ≤ 3) :
    ∏ q ∈ R, (1 + ((q ^ e q : ℕ) : ℚ)⁻¹) ≤ (6 / 5 : ℚ) * (8 / 7) * (12 / 11) := by
  have hstep1 : ∏ q ∈ R, (1 + ((q ^ e q : ℕ) : ℚ)⁻¹) ≤ ∏ q ∈ R, (1 + (q : ℚ)⁻¹) := by
    refine Finset.prod_le_prod (fun _ _ => by positivity) (fun q hq => ?_)
    have hq5 : (5 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (hR q hq).2
    have hqle : (q : ℚ) ≤ ((q ^ e q : ℕ) : ℚ) := by
      exact_mod_cast Nat.le_self_pow (by have := he q hq; omega) q
    linarith [inv_anti₀ (by linarith : (0 : ℚ) < (q : ℚ)) hqle]
  -- Order elements of R: since all are prime ≥ 5, the 0th ≥ 5, 1st ≥ 7, 2nd ≥ 11!
  have hord : ∏ q ∈ R, (1 + (q : ℚ)⁻¹) ≤ (6 / 5 : ℚ) * (8 / 7) * (12 / 11) := by
    let emb := R.orderEmbOfFin rfl
    have hprod_emb : ∏ q ∈ R, (1 + (q : ℚ)⁻¹) = ∏ i : Fin R.card, (1 + (emb i : ℚ)⁻¹) := by
      symm
      refine Finset.prod_bij (fun (i : Fin R.card) _ => emb i) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.orderEmbOfFin_mem R rfl i
      · intro i1 _ i2 _ h; exact emb.injective h
      · intro q hq
        have : q ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hq
        obtain ⟨i, hi⟩ := this; exact ⟨i, Finset.mem_univ _, hi⟩
      · intro _ _; rfl
    rw [hprod_emb]
    have hprime_ge : ∀ q : ℕ, q.Prime → 5 ≤ q → q ≠ 5 → 7 ≤ q := fun q hq h5 hne5 => by
      have : q ≠ 6 := fun h => by rw [h] at hq; norm_num at hq
      omega
    have hprime_ge11 : ∀ q : ℕ, q.Prime → 7 ≤ q → q ≠ 7 → 11 ≤ q := fun q hq h7 hne7 => by
      have : q ≠ 8 := fun h => by rw [h] at hq; norm_num at hq
      have : q ≠ 9 := fun h => by rw [h] at hq; norm_num at hq
      have : q ≠ 10 := fun h => by rw [h] at hq; norm_num at hq
      omega
    have hcard_cases : R.card = 0 ∨ R.card = 1 ∨ R.card = 2 ∨ R.card = 3 := by omega
    rcases hcard_cases with hc | hc | hc | hc
    · rw [Finset.prod_eq_one (fun i _ => by have := i.2; omega)]; norm_num
    · have h0 : 5 ≤ emb ⟨0, by omega⟩ := (hR _ (Finset.orderEmbOfFin_mem R rfl ⟨0, by omega⟩)).2
      have h0Q : (5 : ℚ) ≤ (emb ⟨0, by omega⟩ : ℚ) := by exact_mod_cast h0
      have h1 : 1 + (emb ⟨0, by omega⟩ : ℚ)⁻¹ ≤ 6 / 5 := by
        have := inv_anti₀ (by norm_num : (0 : ℚ) < 5) h0Q; linarith
      have heq : ∏ i : Fin R.card, (1 + (emb i : ℚ)⁻¹) = 1 + (emb ⟨0, by omega⟩ : ℚ)⁻¹ := by
        have hsing : (Finset.univ : Finset (Fin R.card)) = {⟨0, by omega⟩} := by
          ext ⟨j, hj⟩; simp only [Finset.mem_univ, Finset.mem_singleton, Fin.mk.injEq, true_iff]; omega
        rw [hsing, Finset.prod_singleton]
      rw [heq]; linarith
    · have h0m := hR _ (Finset.orderEmbOfFin_mem R rfl ⟨0, by omega⟩)
      have h1m := hR _ (Finset.orderEmbOfFin_mem R rfl ⟨1, by omega⟩)
      have hlt01 : emb ⟨0, by omega⟩ < emb ⟨1, by omega⟩ := emb.strictMono (by simp [Fin.lt_def])
      have h0ge : 5 ≤ emb ⟨0, by omega⟩ := h0m.2
      have h1ge : 7 ≤ emb ⟨1, by omega⟩ := hprime_ge _ h1m.1 h1m.2 (by omega)
      have hb0 : 1 + (emb ⟨0, by omega⟩ : ℚ)⁻¹ ≤ 6 / 5 := by
        have : (5 : ℚ) ≤ (emb ⟨0, by omega⟩ : ℚ) := by exact_mod_cast h0ge
        linarith [inv_anti₀ (by norm_num : (0 : ℚ) < 5) this]
      have hb1 : 1 + (emb ⟨1, by omega⟩ : ℚ)⁻¹ ≤ 8 / 7 := by
        have : (7 : ℚ) ≤ (emb ⟨1, by omega⟩ : ℚ) := by exact_mod_cast h1ge
        linarith [inv_anti₀ (by norm_num : (0 : ℚ) < 7) this]
      have heq : ∏ i : Fin R.card, (1 + (emb i : ℚ)⁻¹) =
          (1 + (emb ⟨0, by omega⟩ : ℚ)⁻¹) * (1 + (emb ⟨1, by omega⟩ : ℚ)⁻¹) := by
        have hpair : (Finset.univ : Finset (Fin R.card)) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
          ext ⟨j, hj⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq, true_iff]; omega
        rw [hpair, Finset.prod_pair (by simp [Fin.ext_iff])]
      rw [heq]
      have hnn0 : (0 : ℚ) ≤ 1 + (emb ⟨0, by omega⟩ : ℚ)⁻¹ := by positivity
      have hnn1 : (0 : ℚ) ≤ 1 + (emb ⟨1, by omega⟩ : ℚ)⁻¹ := by positivity
      nlinarith
    · have h0m := hR _ (Finset.orderEmbOfFin_mem R rfl ⟨0, by omega⟩)
      have h1m := hR _ (Finset.orderEmbOfFin_mem R rfl ⟨1, by omega⟩)
      have h2m := hR _ (Finset.orderEmbOfFin_mem R rfl ⟨2, by omega⟩)
      have hlt01 : emb ⟨0, by omega⟩ < emb ⟨1, by omega⟩ := emb.strictMono (by simp [Fin.lt_def])
      have hlt12 : emb ⟨1, by omega⟩ < emb ⟨2, by omega⟩ := emb.strictMono (by simp [Fin.lt_def])
      have h0ge : 5 ≤ emb ⟨0, by omega⟩ := h0m.2
      have h1ge : 7 ≤ emb ⟨1, by omega⟩ := hprime_ge _ h1m.1 h1m.2 (by omega)
      have h2ge : 11 ≤ emb ⟨2, by omega⟩ := hprime_ge11 _ h2m.1 (by omega) (by omega)
      have hb0 : 1 + (emb ⟨0, by omega⟩ : ℚ)⁻¹ ≤ 6 / 5 := by
        have : (5 : ℚ) ≤ (emb ⟨0, by omega⟩ : ℚ) := by exact_mod_cast h0ge
        linarith [inv_anti₀ (by norm_num : (0 : ℚ) < 5) this]
      have hb1 : 1 + (emb ⟨1, by omega⟩ : ℚ)⁻¹ ≤ 8 / 7 := by
        have : (7 : ℚ) ≤ (emb ⟨1, by omega⟩ : ℚ) := by exact_mod_cast h1ge
        linarith [inv_anti₀ (by norm_num : (0 : ℚ) < 7) this]
      have hb2 : 1 + (emb ⟨2, by omega⟩ : ℚ)⁻¹ ≤ 12 / 11 := by
        have : (11 : ℚ) ≤ (emb ⟨2, by omega⟩ : ℚ) := by exact_mod_cast h2ge
        linarith [inv_anti₀ (by norm_num : (0 : ℚ) < 11) this]
      have heq : ∏ i : Fin R.card, (1 + (emb i : ℚ)⁻¹) =
          (1 + (emb ⟨0, by omega⟩ : ℚ)⁻¹) * (1 + (emb ⟨1, by omega⟩ : ℚ)⁻¹) *
          (1 + (emb ⟨2, by omega⟩ : ℚ)⁻¹) := by
        have htri : (Finset.univ : Finset (Fin R.card)) = {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
          ext ⟨j, hj⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq, true_iff]; omega
        rw [htri, Finset.prod_insert (by simp [Fin.ext_iff]), Finset.prod_pair (by simp [Fin.ext_iff])]; ring
      rw [heq]
      have hnn0 : (0 : ℚ) ≤ 1 + (emb ⟨0, by omega⟩ : ℚ)⁻¹ := by positivity
      have hnn1 : (0 : ℚ) ≤ 1 + (emb ⟨1, by omega⟩ : ℚ)⁻¹ := by positivity
      have hnn2 : (0 : ℚ) ≤ 1 + (emb ⟨2, by omega⟩ : ℚ)⁻¹ := by positivity
      have h01 : (1 + (emb ⟨0, by omega⟩ : ℚ)⁻¹) * (1 + (emb ⟨1, by omega⟩ : ℚ)⁻¹) ≤ (6 / 5 : ℚ) * (8 / 7) := by
        nlinarith
      nlinarith
  exact hstep1.trans hord

private theorem h1_85907 :
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ∣ n → padicValNat 2 n ≤ 3 →
      n = 6 ∨ n = 60 ∨ n = 90 := by
  intro n hup h3 ha3
  have hn_pos : 0 < n := hup.2
  have hn0 : n ≠ 0 := hn_pos.ne'
  set a := padicValNat 2 n
  set b := n.factorization 3
  have h3_mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hn0⟩
  have h3_odd : 3 ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨by norm_num, h3_mem⟩
  have hb1 : 1 ≤ b := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact h3_mem))
  have hprod_nat := prod_unitary_eq_two_mul hup
  have hprod_Q := prod_one_add_inv_eq_two hup
  have hv2_sum := v2_sum_odd_eq hup
  let R : Finset ℕ := (n.primeFactors.erase 2).erase 3
  have hR_props : ∀ q ∈ R, q.Prime ∧ 5 ≤ q ∧ 1 ≤ n.factorization q := by
    intro q hq
    have hq3 : q ≠ 3 := (Finset.mem_erase.mp hq).1
    have hq2 : q ≠ 2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
    have hqpf : q ∈ n.primeFactors := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).2
    have hqpr : q.Prime := Nat.prime_of_mem_primeFactors hqpf
    have hqge5 : 5 ≤ q := by
      have := hqpr.two_le
      have : q ≠ 4 := fun h => by rw [h] at hqpr; norm_num at hqpr
      omega
    have he1 : 1 ≤ n.factorization q := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by
      rw [Nat.support_factorization]; exact hqpf))
    exact ⟨hqpr, hqge5, he1⟩
  have hbudget : padicValNat 2 (3 ^ b + 1) + R.card ≤ a + 1 := by
    rw [← Finset.add_sum_erase (n.primeFactors.erase 2) _ h3_odd] at hv2_sum
    change padicValNat 2 (3 ^ b + 1) + ∑ q ∈ R, padicValNat 2 (q ^ n.factorization q + 1) = a + 1 at hv2_sum
    have hRle : R.card ≤ ∑ q ∈ R, padicValNat 2 (q ^ n.factorization q + 1) := by
      calc R.card = ∑ _q ∈ R, 1 := by simp
        _ ≤ ∑ q ∈ R, padicValNat 2 (q ^ n.factorization q + 1) :=
            Finset.sum_le_sum fun q hq => odd_v2_ge_one (Finset.mem_erase.mp hq).2
    omega
  -- Eliminate a = 0!
  have ha1 : 1 ≤ a := by
    by_contra ha0
    have ha_eq : a = 0 := by omega
    have h2not : 2 ∉ n.primeFactors := by
      intro h2
      have h2dvd : 2 ∣ n := Nat.dvd_of_mem_primeFactors h2
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have := one_le_padicValNat_of_dvd hn0 h2dvd
      omega
    have hv3 : 1 ≤ padicValNat 2 (3 ^ b + 1) := odd_v2_ge_one h3_odd
    have hR0 : R.card = 0 := by omega
    have hRemp : R = ∅ := Finset.card_eq_zero.mp hR0
    have hpf_eq : n.primeFactors = {3} := by
      ext p; constructor
      · intro hp
        have hp2 : p ≠ 2 := fun h => h2not (h ▸ hp)
        by_cases hp3 : p = 3
        · exact Finset.mem_singleton.mpr hp3
        · exfalso
          have : p ∈ R := Finset.mem_erase.mpr ⟨hp3, Finset.mem_erase.mpr ⟨hp2, hp⟩⟩
          rw [hRemp] at this; exact Finset.notMem_empty p this
      · intro hp; rw [Finset.mem_singleton.mp hp]; exact h3_mem
    have hn_eq : n = 3 ^ b := by
      have := Nat.prod_primeFactors_pow_factorization hn0
      rw [hpf_eq, Finset.prod_singleton] at this; exact this
    rw [hpf_eq, Finset.prod_singleton] at hprod_nat
    change 3 ^ b + 1 = 2 * n at hprod_nat
    have h3b_ge : 3 ≤ 3 ^ b := le_trans (by norm_num) (Nat.le_self_pow (by omega) 3)
    omega
  -- Now 1 ≤ a ≤ 3, so 2 ∈ n.primeFactors and n.factorization 2 = a!
  have h2_mem : 2 ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    refine ⟨Nat.prime_two, ?_, hn0⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact dvd_of_one_le_padicValNat (by omega)
  have hfac2 : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  -- Split off 2 and 3 from prod_Q!
  have hprod_split : (1 + ((2 ^ a : ℕ) : ℚ)⁻¹) * (1 + ((3 ^ b : ℕ) : ℚ)⁻¹) *
      ∏ q ∈ R, (1 + ((q ^ n.factorization q : ℕ) : ℚ)⁻¹) = 2 := by
    rw [← Finset.mul_prod_erase n.primeFactors _ h2_mem, hfac2,
        ← Finset.mul_prod_erase (n.primeFactors.erase 2) _ h3_odd] at hprod_Q
    linarith [hprod_Q]
  -- Case split: a = 1, a = 2, or a = 3!
  have ha_cases : a = 1 ∨ a = 2 ∨ a = 3 := by omega
  rcases ha_cases with ha | ha | ha
  · -- Case a = 1: (1 + 1/3^b) * ∏_R (1 + 1/q^e) = 4/3, budget ≤ 2
    rw [ha] at hprod_split hbudget
    have hR_prod : (1 + ((3 ^ b : ℕ) : ℚ)⁻¹) * ∏ q ∈ R, (1 + ((q ^ n.factorization q : ℕ) : ℚ)⁻¹) = 4 / 3 := by
      have h2v : (1 + ((2 ^ 1 : ℕ) : ℚ)⁻¹) = 3 / 2 := by norm_num
      rw [h2v] at hprod_split; linarith
    have hv3 : 1 ≤ padicValNat 2 (3 ^ b + 1) := odd_v2_ge_one h3_odd
    have hRcard : R.card = 0 ∨ R.card = 1 := by omega
    rcases hRcard with hR0 | hR1
    · have hRemp : R = ∅ := Finset.card_eq_zero.mp hR0
      rw [hRemp, Finset.prod_empty, mul_one] at hR_prod
      have h3b : ((3 ^ b : ℕ) : ℚ) = 3 := by
        have hpos : ((3 ^ b : ℕ) : ℚ) ≠ 0 := by positivity
        field_simp [hpos] at hR_prod; linarith
      have h3b_nat : 3 ^ b = 3 := by exact_mod_cast h3b
      have hpf : n.primeFactors = {2, 3} := by
        ext p; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hp
          by_cases h2 : p = 2; · exact Or.inl h2
          by_cases h3' : p = 3; · exact Or.inr h3'
          exfalso; have : p ∈ R := Finset.mem_erase.mpr ⟨h3', Finset.mem_erase.mpr ⟨h2, hp⟩⟩
          rw [hRemp] at this; exact Finset.notMem_empty p this
        · rintro (rfl | rfl); exact h2_mem; exact h3_mem
      have hn_eq : n = 6 := by
        have := Nat.prod_primeFactors_pow_factorization hn0
        rw [hpf, Finset.prod_pair (by norm_num), hfac2, ha] at this
        change n = 2 ^ 1 * 3 ^ b at this; rw [h3b_nat] at this; norm_num at this; exact this
      exact Or.inl hn_eq
    · -- R = {q}, so padicValNat 2 (3^b + 1) = 1 → b is even → b ≥ 2 → 3^b ≥ 9!
      have hb_even : Even b := by
        rcases Nat.even_or_odd b with hev | hodd
        · exact hev
        · have := v2_three_pow_add_one_odd hodd; omega
      have hb2 : 2 ≤ b := by rcases hb_even with ⟨k, hk⟩; omega
      obtain ⟨q, hRq⟩ := Finset.card_eq_one.mp hR1
      have hqmem : q ∈ R := by rw [hRq]; exact Finset.mem_singleton_self q
      obtain ⟨hqpr, hq5, hqe1⟩ := hR_props q hqmem
      rw [hRq, Finset.prod_singleton] at hR_prod
      have h3b9 : 9 ≤ 3 ^ b := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hb2)
      have hqe5 : 5 ≤ q ^ n.factorization q := le_trans hq5 (Nat.le_self_pow (by omega) q)
      have h3b_ub : 1 + ((3 ^ b : ℕ) : ℚ)⁻¹ ≤ 10 / 9 := by
        have h9 : (9 : ℚ) ≤ ((3 ^ b : ℕ) : ℚ) := by exact_mod_cast h3b9
        linarith [inv_anti₀ (by norm_num : (0 : ℚ) < 9) h9]
      have hq_ub : 1 + ((q ^ n.factorization q : ℕ) : ℚ)⁻¹ ≤ 6 / 5 := by
        have h5 : (5 : ℚ) ≤ ((q ^ n.factorization q : ℕ) : ℚ) := by exact_mod_cast hqe5
        linarith [inv_anti₀ (by norm_num : (0 : ℚ) < 5) h5]
      have hnn3 : (0 : ℚ) < 1 + ((3 ^ b : ℕ) : ℚ)⁻¹ := by positivity
      have hnnq : (0 : ℚ) < 1 + ((q ^ n.factorization q : ℕ) : ℚ)⁻¹ := by positivity
      have h3b_eq : 1 + ((3 ^ b : ℕ) : ℚ)⁻¹ = 10 / 9 := by nlinarith
      have hq_eq : 1 + ((q ^ n.factorization q : ℕ) : ℚ)⁻¹ = 6 / 5 := by nlinarith
      have h3b_nat : 3 ^ b = 9 := by
        have hpos : ((3 ^ b : ℕ) : ℚ) ≠ 0 := by positivity
        have : ((3 ^ b : ℕ) : ℚ) = 9 := by field_simp [hpos] at h3b_eq; linarith
        exact_mod_cast this
      have hq_nat : q ^ n.factorization q = 5 := by
        have hpos : ((q ^ n.factorization q : ℕ) : ℚ) ≠ 0 := by positivity
        have : ((q ^ n.factorization q : ℕ) : ℚ) = 5 := by field_simp [hpos] at hq_eq; linarith
        exact_mod_cast this
      have hpf : n.primeFactors = {2, 3, q} := by
        ext p; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hp
          by_cases h2 : p = 2; · exact Or.inl h2
          by_cases h3' : p = 3; · exact Or.inr (Or.inl h3')
          have : p ∈ R := Finset.mem_erase.mpr ⟨h3', Finset.mem_erase.mpr ⟨h2, hp⟩⟩
          rw [hRq, Finset.mem_singleton] at this; exact Or.inr (Or.inr this)
        · rintro (rfl | rfl | rfl)
          · exact h2_mem
          · exact h3_mem
          · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hqmem).2).2
      have hqne2 : q ≠ 2 := by omega
      have hqne3 : q ≠ 3 := by omega
      have hn_eq : n = 90 := by
        have := Nat.prod_primeFactors_pow_factorization hn0
        rw [hpf, Finset.prod_insert (by simp [hqne2.symm]),
            Finset.prod_pair hqne3.symm, hfac2, ha] at this
        change n = 2 ^ 1 * (3 ^ b * q ^ n.factorization q) at this
        rw [h3b_nat, hq_nat] at this; norm_num at this; exact this
      exact Or.inr (Or.inr hn_eq)
  · -- Case a = 2: 2^2 + 1 = 5 ∣ 2*n → 5 ∈ R; budget ≤ 3 → |R| ∈ {1, 2}
    rw [ha] at hprod_split hbudget
    have hR_prod : (1 + ((3 ^ b : ℕ) : ℚ)⁻¹) * ∏ q ∈ R, (1 + ((q ^ n.factorization q : ℕ) : ℚ)⁻¹) = 8 / 5 := by
      have h2v : (1 + ((2 ^ 2 : ℕ) : ℚ)⁻¹) = 5 / 4 := by norm_num
      rw [h2v] at hprod_split; linarith
    have h5_dvd_2n : 5 ∣ 2 * n := by
      have h1 : 2 ^ n.factorization 2 + 1 ∣ 2 * n := hprod_nat ▸ Finset.dvd_prod_of_mem _ h2_mem
      rw [hfac2, ha] at h1; norm_num at h1; exact h1
    have h5_dvd_n : 5 ∣ n := (Nat.Prime.dvd_mul (by norm_num)).mp h5_dvd_2n |>.resolve_left (by norm_num)
    have h5_mem : 5 ∈ R := Finset.mem_erase.mpr ⟨by norm_num, Finset.mem_erase.mpr ⟨by norm_num,
      Nat.mem_primeFactors.mpr ⟨by norm_num, h5_dvd_n, hn0⟩⟩⟩
    have hv3 : 1 ≤ padicValNat 2 (3 ^ b + 1) := odd_v2_ge_one h3_odd
    have hRge1 : 1 ≤ R.card := Finset.one_le_card.mpr ⟨5, h5_mem⟩
    have hRcases : R.card = 1 ∨ R.card = 2 := by omega
    rcases hRcases with hR1 | hR2
    · have hReq : R = {5} := Finset.eq_singleton_iff_unique_mem.mpr ⟨h5_mem, fun q hq => by
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hR1
        have h1 := Finset.mem_singleton.mp (hx ▸ h5_mem)
        have h2 := Finset.mem_singleton.mp (hx ▸ hq)
        omega⟩
      rw [hReq, Finset.prod_singleton] at hR_prod
      have h3b3 : 3 ≤ 3 ^ b := le_trans (by norm_num) (Nat.le_self_pow (by omega) 3)
      have h5c1 : 1 ≤ n.factorization 5 := (hR_props 5 h5_mem).2.2
      have h5c5 : 5 ≤ 5 ^ n.factorization 5 := le_trans (by norm_num) (Nat.le_self_pow (by omega) 5)
      have h3_ub : 1 + ((3 ^ b : ℕ) : ℚ)⁻¹ ≤ 4 / 3 := by
        have h3Q : (3 : ℚ) ≤ ((3 ^ b : ℕ) : ℚ) := by exact_mod_cast h3b3
        linarith [inv_anti₀ (by norm_num : (0 : ℚ) < 3) h3Q]
      have h5_ub : 1 + ((5 ^ n.factorization 5 : ℕ) : ℚ)⁻¹ ≤ 6 / 5 := by
        have h5Q : (5 : ℚ) ≤ ((5 ^ n.factorization 5 : ℕ) : ℚ) := by exact_mod_cast h5c5
        linarith [inv_anti₀ (by norm_num : (0 : ℚ) < 5) h5Q]
      have hnn3 : (0 : ℚ) < 1 + ((3 ^ b : ℕ) : ℚ)⁻¹ := by positivity
      have hnn5 : (0 : ℚ) < 1 + ((5 ^ n.factorization 5 : ℕ) : ℚ)⁻¹ := by positivity
      have h3_eq : 1 + ((3 ^ b : ℕ) : ℚ)⁻¹ = 4 / 3 := by nlinarith
      have h5_eq : 1 + ((5 ^ n.factorization 5 : ℕ) : ℚ)⁻¹ = 6 / 5 := by nlinarith
      have h3b_nat : 3 ^ b = 3 := by
        have hpos : ((3 ^ b : ℕ) : ℚ) ≠ 0 := by positivity
        have : ((3 ^ b : ℕ) : ℚ) = 3 := by field_simp [hpos] at h3_eq; linarith
        exact_mod_cast this
      have h5c_nat : 5 ^ n.factorization 5 = 5 := by
        have hpos : ((5 ^ n.factorization 5 : ℕ) : ℚ) ≠ 0 := by positivity
        have : ((5 ^ n.factorization 5 : ℕ) : ℚ) = 5 := by field_simp [hpos] at h5_eq; linarith
        exact_mod_cast this
      have hpf : n.primeFactors = {2, 3, 5} := by
        ext p; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hp
          by_cases h2 : p = 2; · exact Or.inl h2
          by_cases h3' : p = 3; · exact Or.inr (Or.inl h3')
          have : p ∈ R := Finset.mem_erase.mpr ⟨h3', Finset.mem_erase.mpr ⟨h2, hp⟩⟩
          rw [hReq, Finset.mem_singleton] at this; exact Or.inr (Or.inr this)
        · rintro (rfl | rfl | rfl)
          · exact h2_mem
          · exact h3_mem
          · exact (Finset.mem_erase.mp (Finset.mem_erase.mp h5_mem).2).2
      have hn_eq : n = 60 := by
        have := Nat.prod_primeFactors_pow_factorization hn0
        rw [hpf, Finset.prod_insert (by simp), Finset.prod_pair (by norm_num), hfac2, ha] at this
        change n = 2 ^ 2 * (3 ^ b * 5 ^ n.factorization 5) at this
        rw [h3b_nat, h5c_nat] at this; norm_num at this; exact this
      exact Or.inr (Or.inl hn_eq)
    · -- |R| = 2 → v₂(3^b + 1) = 1 → b even → b ≥ 2 → 3^b ≥ 9!
      -- Max product with 3^b ≥ 9 and 2 primes ≥ 5, 7 is (10/9)*(6/5)*(8/7) = 32/21 < 8/5!
      have hb_even : Even b := by
        rcases Nat.even_or_odd b with hev | hodd
        · exact hev
        · have := v2_three_pow_add_one_odd hodd; omega
      have hb2 : 2 ≤ b := by rcases hb_even with ⟨k, hk⟩; omega
      have h3b9 : 9 ≤ 3 ^ b := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hb2)
      have h3_ub : 1 + ((3 ^ b : ℕ) : ℚ)⁻¹ ≤ 10 / 9 := by
        have h9Q : (9 : ℚ) ≤ ((3 ^ b : ℕ) : ℚ) := by exact_mod_cast h3b9
        linarith [inv_anti₀ (by norm_num : (0 : ℚ) < 9) h9Q]
      have hR_ub : ∏ q ∈ R, (1 + ((q ^ n.factorization q : ℕ) : ℚ)⁻¹) ≤ (6 / 5 : ℚ) * (8 / 7) := by
        have h5er : (R.erase 5).card = 1 := by rw [Finset.card_erase_of_mem h5_mem, hR2]
        obtain ⟨q, hqeq⟩ := Finset.card_eq_one.mp h5er
        have hqmem : q ∈ R.erase 5 := by rw [hqeq]; exact Finset.mem_singleton_self q
        have hqne5 : q ≠ 5 := (Finset.mem_erase.mp hqmem).1
        have hqR : q ∈ R := (Finset.mem_erase.mp hqmem).2
        obtain ⟨hqpr, hq5, hqe1⟩ := hR_props q hqR
        have hq7 : 7 ≤ q := by
          have : q ≠ 6 := fun h => by rw [h] at hqpr; norm_num at hqpr
          omega
        have h5c1 : 1 ≤ n.factorization 5 := (hR_props 5 h5_mem).2.2
        have h5ub : 1 + ((5 ^ n.factorization 5 : ℕ) : ℚ)⁻¹ ≤ 6 / 5 := by
          have h5le : (5 : ℚ) ≤ ((5 ^ n.factorization 5 : ℕ) : ℚ) := by
            exact_mod_cast le_trans (by norm_num) (Nat.le_self_pow (by omega) 5)
          linarith [inv_anti₀ (by norm_num : (0 : ℚ) < 5) h5le]
        have hqub : 1 + ((q ^ n.factorization q : ℕ) : ℚ)⁻¹ ≤ 8 / 7 := by
          have h7le : (7 : ℚ) ≤ ((q ^ n.factorization q : ℕ) : ℚ) := by
            exact_mod_cast le_trans hq7 (Nat.le_self_pow (by omega) q)
          linarith [inv_anti₀ (by norm_num : (0 : ℚ) < 7) h7le]
        rw [← Finset.mul_prod_erase R _ h5_mem, hqeq, Finset.prod_singleton]
        have hnn1 : (0 : ℚ) ≤ 1 + ((5 ^ n.factorization 5 : ℕ) : ℚ)⁻¹ := by positivity
        have hnn2 : (0 : ℚ) ≤ 1 + ((q ^ n.factorization q : ℕ) : ℚ)⁻¹ := by positivity
        nlinarith
      have hnnR : (0 : ℚ) ≤ ∏ q ∈ R, (1 + ((q ^ n.factorization q : ℕ) : ℚ)⁻¹) :=
        Finset.prod_nonneg fun _ _ => by positivity
      have hnn3 : (0 : ℚ) ≤ 1 + ((3 ^ b : ℕ) : ℚ)⁻¹ := by positivity
      exfalso; nlinarith
  · -- Case a = 3: 2^3 + 1 = 9 ∣ 2*n → 9 ∣ n → b ≥ 2 → 3^b ≥ 9, and |R| ≤ 3!
    -- Max product ≤ (10/9) * (6/5) * (8/7) * (12/11) = 128/77 < 16/9!
    rw [ha] at hprod_split hbudget
    have hR_prod : (1 + ((3 ^ b : ℕ) : ℚ)⁻¹) * ∏ q ∈ R, (1 + ((q ^ n.factorization q : ℕ) : ℚ)⁻¹) = 16 / 9 := by
      have h2v : (1 + ((2 ^ 3 : ℕ) : ℚ)⁻¹) = 9 / 8 := by norm_num
      rw [h2v] at hprod_split; linarith
    have h9_dvd_2n : 9 ∣ 2 * n := by
      have h1 : 2 ^ n.factorization 2 + 1 ∣ 2 * n := hprod_nat ▸ Finset.dvd_prod_of_mem _ h2_mem
      rw [hfac2, ha] at h1; norm_num at h1; exact h1
    have h9_dvd_n : 9 ∣ n := (Nat.Coprime.dvd_of_dvd_mul_left (by norm_num : Nat.Coprime 9 2) h9_dvd_2n)
    have hb2 : 2 ≤ b := by
      have h32 : 3 ^ 2 ∣ n := by norm_num; exact h9_dvd_n
      have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hn0).mp h32
      exact this
    have h3b9 : 9 ≤ 3 ^ b := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hb2)
    have h3_ub : 1 + ((3 ^ b : ℕ) : ℚ)⁻¹ ≤ 10 / 9 := by
      have h9Q : (9 : ℚ) ≤ ((3 ^ b : ℕ) : ℚ) := by exact_mod_cast h3b9
      linarith [inv_anti₀ (by norm_num : (0 : ℚ) < 9) h9Q]
    have hv3 : 1 ≤ padicValNat 2 (3 ^ b + 1) := odd_v2_ge_one h3_odd
    have hR_ub := prod_primes_ge5_le R (fun q hq => ⟨(hR_props q hq).1, (hR_props q hq).2.1⟩)
      (fun q => n.factorization q) (fun q hq => (hR_props q hq).2.2) (by omega)
    have hnnR : (0 : ℚ) ≤ ∏ q ∈ R, (1 + ((q ^ n.factorization q : ℕ) : ℚ)⁻¹) :=
      Finset.prod_nonneg fun _ _ => by positivity
    have hnn3 : (0 : ℚ) ≤ 1 + ((3 ^ b : ℕ) : ℚ)⁻¹ := by positivity
    exfalso; nlinarith

end OMA.P_Erdos1052_erdos_1052_R12_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R12.H1 :=
  OMA.P_Erdos1052_erdos_1052_R12_H1.h1_85907
