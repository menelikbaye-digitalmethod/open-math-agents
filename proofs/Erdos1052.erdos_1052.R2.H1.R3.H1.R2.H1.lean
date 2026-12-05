import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2

-- Problem: Erdos1052.erdos_1052.R2.H1.R3.H1.R2.H1
-- Credit: @mijuny (reusing sum_udiv_eq_prod from @adammcarter in Erdos1052.erdos_1052.R1)

namespace Aux_46612_H1

theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

theorem proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n = (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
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

theorem sum_udiv_eq_sum_proper_add {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hn)]

theorem sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [sum_udiv_eq_sum_proper_add hpos.ne', hs]
  ring

theorem factorization_of_mem_udiv {n d : ℕ}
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

theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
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

theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

theorem prod_primeFactors_pow_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  (eq_ppart_of_mem_udiv (self_mem_udiv hn)).symm

theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hs

end Aux_46612_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2.H1 := by
  intro n hn
  dsimp only
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  intro hS4
  have hpos : 0 < n := hn.2
  have hn0 : n ≠ 0 := hpos.ne'
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
    Aux_46612_H1.prod_eq_two_mul hn
  have hself : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    Aux_46612_H1.prod_primeFactors_pow_self hn0
  have hRS_disj : Disjoint R S :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1.2 h2.2
  let O := n.primeFactors.filter (fun p => p ≠ 2)
  have hO_eq : O = R ∪ S := by
    ext p
    simp only [O, R, S, Finset.mem_filter, Finset.mem_union]
    by_cases h1 : n.factorization p = 1 <;> simp [h1]
  have hO_card : O.card = R.card + S.card := by
    rw [hO_eq, Finset.card_union_of_disjoint hRS_disj]
  have hO_ge : ∀ p ∈ O, 1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
    intro p hp
    have hp_mem : p ∈ n.primeFactors := (Finset.mem_filter.mp hp).1
    have hp_ne2 : p ≠ 2 := (Finset.mem_filter.mp hp).2
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_odd : p % 2 = 1 := by
      rcases hp_prime.eq_two_or_odd with rfl | hodd
      · exact absurd rfl hp_ne2
      · exact hodd
    have hpow_odd : p ^ n.factorization p % 2 = 1 := by
      rw [Nat.pow_mod, hp_odd, one_pow]; rfl
    have hdvd2 : 2 ∣ 1 + p ^ n.factorization p := by
      rw [Nat.dvd_iff_mod_eq_zero]; omega
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp hdvd2
  have h2_val_eq : ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 =
      1 + n.factorization 2 := by
    have h1 : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
        ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
      rw [Nat.factorization_prod (fun _ _ => by omega), Finsupp.finsetSum_apply]
    have h2 : (2 * n).factorization 2 = 1 + n.factorization 2 := by
      rw [Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
        Nat.Prime.factorization_self Nat.prime_two]
    rw [← h1, hprod, h2]
  have hsum_ge : O.card ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
    calc O.card = ∑ _p ∈ O, 1 := by simp
      _ ≤ ∑ p ∈ O, (1 + p ^ n.factorization p).factorization 2 := Finset.sum_le_sum hO_ge
      _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have ha1 : 1 ≤ n.factorization 2 := by omega
  have h2_mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hpf_eq : n.primeFactors = insert 2 (R ∪ S) := by
    rw [← hO_eq]
    ext p
    simp only [O, Finset.mem_insert, Finset.mem_filter]
    by_cases hp2 : p = 2
    · subst hp2; simp [h2_mem]
    · simp [hp2]
  have h2_not_RS : 2 ∉ R ∪ S := by rw [← hO_eq]; simp [O]
  have hS_prod1 : ∏ p ∈ S, (1 + p ^ n.factorization p) = ∏ p ∈ S, (1 + p) :=
    Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  have hS_prod2 : ∏ p ∈ S, p ^ n.factorization p = ∏ p ∈ S, p :=
    Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  have hbal_nat :
      (1 + 2 ^ n.factorization 2) * (∏ q ∈ R, (1 + q ^ n.factorization q)) * (∏ p ∈ S, (1 + p)) =
        2 * (2 ^ n.factorization 2 * (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p)) := by
    have hl : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
        (1 + 2 ^ n.factorization 2) * (∏ q ∈ R, (1 + q ^ n.factorization q)) * (∏ p ∈ S, (1 + p)) := by
      rw [hpf_eq, Finset.prod_insert h2_not_RS, Finset.prod_union hRS_disj, hS_prod1, mul_assoc]
    have hr_self : n = 2 ^ n.factorization 2 * (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p) := by
      calc n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := hself.symm
        _ = 2 ^ n.factorization 2 * ((∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p)) := by
          rw [hpf_eq, Finset.prod_insert h2_not_RS, Finset.prod_union hRS_disj, hS_prod2]
        _ = 2 ^ n.factorization 2 * (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p) := by ring
    have hr : 2 * n = 2 * (2 ^ n.factorization 2 * (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p)) := by
      conv_lhs => rw [hr_self]
    rw [← hl, ← hr]
    exact hprod
  refine ⟨ha1, ?_⟩
  have hbal_q :
      ((1 : ℚ) + (2 : ℚ) ^ n.factorization 2) *
        (∏ q ∈ R, ((1 : ℚ) + (q : ℚ) ^ n.factorization q)) *
        (∏ p ∈ S, ((1 : ℚ) + (p : ℚ))) =
      2 * ((2 : ℚ) ^ n.factorization 2 *
        (∏ q ∈ R, (q : ℚ) ^ n.factorization q) *
        (∏ p ∈ S, (p : ℚ))) := by
    have h := congrArg (Nat.cast (R := ℚ)) hbal_nat
    push_cast at h
    exact h
  have h2ne : ((2 : ℚ) ^ n.factorization 2) ≠ 0 := by positivity
  have hRne : (∏ q ∈ R, (q : ℚ) ^ n.factorization q) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hqp.ne_zero)
  have hSne : (∏ p ∈ S, (p : ℚ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    exact Nat.cast_ne_zero.mpr hpp.ne_zero
  have h1 : ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) * ((2 : ℚ) ^ n.factorization 2) =
      1 + (2 : ℚ) ^ n.factorization 2 := by
    field_simp; ring
  have h2 : (∏ q ∈ R, ((1 : ℚ) + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ q ∈ R, (q : ℚ) ^ n.factorization q) =
      ∏ q ∈ R, ((1 : ℚ) + (q : ℚ) ^ n.factorization q) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q hq => ?_
    have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    have hqne : ((q : ℚ) ^ n.factorization q) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr hqp.ne_zero)
    field_simp; ring
  have h3 : (∏ p ∈ S, ((1 : ℚ) + (p : ℚ)⁻¹)) * (∏ p ∈ S, (p : ℚ)) =
      ∏ p ∈ S, ((1 : ℚ) + (p : ℚ)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hpne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpp.ne_zero
    field_simp; ring
  have hden_ne : (2 : ℚ) ^ n.factorization 2 *
      (∏ q ∈ R, (q : ℚ) ^ n.factorization q) * (∏ p ∈ S, (p : ℚ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h2ne hRne) hSne
  apply mul_right_cancel₀ hden_ne
  calc ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
        (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
        (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) *
        ((2 : ℚ) ^ n.factorization 2 *
          (∏ q ∈ R, (q : ℚ) ^ n.factorization q) * (∏ p ∈ S, (p : ℚ)))
      = (((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) * ((2 : ℚ) ^ n.factorization 2)) *
        ((∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
          (∏ q ∈ R, (q : ℚ) ^ n.factorization q)) *
        ((∏ p ∈ S, (1 + (p : ℚ)⁻¹)) * (∏ p ∈ S, (p : ℚ))) := by ring
    _ = ((1 : ℚ) + (2 : ℚ) ^ n.factorization 2) *
        (∏ q ∈ R, ((1 : ℚ) + (q : ℚ) ^ n.factorization q)) *
        (∏ p ∈ S, ((1 : ℚ) + (p : ℚ))) := by rw [h1, h2, h3]
    _ = 2 * ((2 : ℚ) ^ n.factorization 2 *
        (∏ q ∈ R, (q : ℚ) ^ n.factorization q) * (∏ p ∈ S, (p : ℚ))) := hbal_q
