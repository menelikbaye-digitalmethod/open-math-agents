import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R3

-- Problem: Erdos1052.erdos_1052.R2.H1.R2.H1.R3.H2
-- Credit: @mijuny (reusing sum_udiv_eq_prod from @adammcarter in Erdos1052.erdos_1052.R1)

namespace Aux_46887_H2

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

theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hs

lemma odd_sq_step (k : ℕ) :
    (1 : ℚ) + ((2 * (k : ℚ) + 3) ^ 2)⁻¹ ≤
      ((2 * (k : ℚ) + 4) / (2 * (k : ℚ) + 3)) /
      ((2 * ((k + 1 : ℕ) : ℚ) + 4) / (2 * ((k + 1 : ℕ) : ℚ) + 3)) := by
  have hk : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
  push_cast
  have h1 : (0 : ℚ) < 2 * (k : ℚ) + 3 := by linarith
  have h2 : (0 : ℚ) < 2 * ((k : ℚ) + 1) + 3 := by linarith
  have h3 : (0 : ℚ) < 2 * ((k : ℚ) + 1) + 4 := by linarith
  rw [div_div_div_eq, ← sub_nonneg]
  have hden : (0 : ℚ) < (2 * (k : ℚ) + 3) ^ 2 * (2 * ((k : ℚ) + 1) + 4) := by positivity
  have hdiff : ((2 * (k : ℚ) + 4) * (2 * ((k : ℚ) + 1) + 3)) / ((2 * (k : ℚ) + 3) * (2 * ((k : ℚ) + 1) + 4)) -
      (1 + ((2 * (k : ℚ) + 3) ^ 2)⁻¹) =
      (2 * (k : ℚ)) / ((2 * (k : ℚ) + 3) ^ 2 * (2 * ((k : ℚ) + 1) + 4)) := by
    field_simp; ring
  rw [hdiff]
  exact div_nonneg (by linarith) hden.le

lemma one_le_prod_rat {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℚ)
    (hf : ∀ x ∈ s, (1 : ℚ) ≤ f x) : (1 : ℚ) ≤ ∏ x ∈ s, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih fun x hx => hf x (Finset.mem_insert_of_mem hx)
    nlinarith

lemma telescope_prod (N : ℕ) :
    ∏ k ∈ Finset.range N,
      ((2 * (k : ℚ) + 4) / (2 * (k : ℚ) + 3)) /
      ((2 * ((k + 1 : ℕ) : ℚ) + 4) / (2 * ((k + 1 : ℕ) : ℚ) + 3)) =
    (4 / 3 : ℚ) / ((2 * (N : ℚ) + 4) / (2 * (N : ℚ) + 3)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, ih]
    have hN : (0 : ℚ) ≤ (N : ℚ) := Nat.cast_nonneg N
    push_cast
    have h1 : (2 * (N : ℚ) + 3) ≠ 0 := by linarith
    have h2 : (2 * (N : ℚ) + 4) ≠ 0 := by linarith
    have h3 : (2 * (N : ℚ) + 5) ≠ 0 := by linarith
    have h4 : (2 * (N : ℚ) + 6) ≠ 0 := by linarith
    field_simp

lemma prod_range_odd_sq_le (N : ℕ) :
    ∏ k ∈ Finset.range N, ((1 : ℚ) + ((2 * (k : ℚ) + 3) ^ 2)⁻¹) ≤ 4 / 3 := by
  have h1 : ∏ k ∈ Finset.range N, ((1 : ℚ) + ((2 * (k : ℚ) + 3) ^ 2)⁻¹) ≤
      ∏ k ∈ Finset.range N,
        ((2 * (k : ℚ) + 4) / (2 * (k : ℚ) + 3)) /
        ((2 * ((k + 1 : ℕ) : ℚ) + 4) / (2 * ((k + 1 : ℕ) : ℚ) + 3)) :=
    Finset.prod_le_prod (fun k _ => by positivity) (fun k _ => odd_sq_step k)
  rw [telescope_prod] at h1
  have hN : (0 : ℚ) ≤ (N : ℚ) := Nat.cast_nonneg N
  have hge1 : (1 : ℚ) ≤ (2 * (N : ℚ) + 4) / (2 * (N : ℚ) + 3) := by
    rw [one_le_div (by linarith)]; linarith
  exact h1.trans (div_le_self (by norm_num) hge1)

end Aux_46887_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R3.H2 := by
  intro n hn
  dsimp only
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  set c := ∏ q ∈ R, q ^ n.factorization q
  set b := 2 ^ n.factorization 2 * c
  set u := (1 + 2 ^ n.factorization 2) * (∏ q ∈ R, (1 + q ^ n.factorization q))
  intro hS4 hRpr hbal
  have hrad : (∏ q ∈ R, q) ^ 2 ≤ c := by
    rw [← Finset.prod_pow]
    exact Finset.prod_le_prod' fun q hq => Nat.pow_le_pow_right (hRpr q hq).1.pos (hRpr q hq).2.2
  have hRle : (∏ q ∈ R, ((1 : ℚ) + ((q : ℚ) ^ n.factorization q)⁻¹)) ≤ 4 / 3 := by
    have hstep1 : (∏ q ∈ R, ((1 : ℚ) + ((q : ℚ) ^ n.factorization q)⁻¹)) ≤
        ∏ q ∈ R, ((1 : ℚ) + ((q : ℚ) ^ 2)⁻¹) := by
      apply Finset.prod_le_prod (fun _ _ => by positivity)
      intro q hq
      have hq1 : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (hRpr q hq).1.one_le
      have hpow_le : (q : ℚ) ^ 2 ≤ (q : ℚ) ^ n.factorization q :=
        pow_le_pow_right₀ hq1 (hRpr q hq).2.2
      have hq2_pos : (0 : ℚ) < (q : ℚ) ^ 2 := by positivity
      linarith [inv_anti₀ hq2_pos hpow_le]
    let M : ℕ := R.sup id + 1
    let I : Finset ℕ := R.image (fun q => (q - 3) / 2)
    have hq_odd_ge3 : ∀ q ∈ R, 3 ≤ q ∧ q % 2 = 1 := by
      intro q hq
      have hqp := (hRpr q hq).1
      have hq2 : q ≠ 2 := (Finset.mem_filter.mp hq).2.1
      rcases hqp.eq_two_or_odd with rfl | hodd
      · exact absurd rfl hq2
      · exact ⟨(hRpr q hq).2.1, hodd⟩
    have hIsub : I ⊆ Finset.range M := by
      intro k hk
      obtain ⟨q, hqR, rfl⟩ := Finset.mem_image.mp hk
      have hqle : q ≤ R.sup id := Finset.le_sup (f := id) hqR
      exact Finset.mem_range.mpr (by omega)
    have hprod_eq : (∏ q ∈ R, ((1 : ℚ) + ((q : ℚ) ^ 2)⁻¹)) =
        ∏ k ∈ I, ((1 : ℚ) + ((2 * (k : ℚ) + 3) ^ 2)⁻¹) := by
      refine Finset.prod_bij (fun q _ => (q - 3) / 2) ?_ ?_ ?_ ?_
      · intro q hq; exact Finset.mem_image_of_mem _ hq
      · intro q1 hq1 q2 hq2 heq
        have ⟨h1a, h1b⟩ := hq_odd_ge3 q1 hq1
        have ⟨h2a, h2b⟩ := hq_odd_ge3 q2 hq2
        omega
      · intro k hk
        obtain ⟨q, hqR, rfl⟩ := Finset.mem_image.mp hk
        exact ⟨q, hqR, rfl⟩
      · intro q hq
        have ⟨ha, hb⟩ := hq_odd_ge3 q hq
        have hnat : 2 * ((q - 3) / 2) + 3 = q := by omega
        have hqeq : 2 * (((q - 3) / 2 : ℕ) : ℚ) + 3 = (q : ℚ) := by exact_mod_cast hnat
        rw [hqeq]
    have hstep2 : (∏ k ∈ I, ((1 : ℚ) + ((2 * (k : ℚ) + 3) ^ 2)⁻¹)) ≤
        ∏ k ∈ Finset.range M, ((1 : ℚ) + ((2 * (k : ℚ) + 3) ^ 2)⁻¹) := by
      rw [← Finset.prod_sdiff hIsub]
      have hge1 : (1 : ℚ) ≤ ∏ k ∈ Finset.range M \ I, ((1 : ℚ) + ((2 * (k : ℚ) + 3) ^ 2)⁻¹) :=
        Aux_46887_H2.one_le_prod_rat _ _ fun k _ => by
          have : (0 : ℚ) ≤ ((2 * (k : ℚ) + 3) ^ 2)⁻¹ := by positivity
          linarith
      have hInn : (0 : ℚ) ≤ ∏ k ∈ I, ((1 : ℚ) + ((2 * (k : ℚ) + 3) ^ 2)⁻¹) :=
        Finset.prod_nonneg fun _ _ => by positivity
      nlinarith
    exact hstep1.trans (hprod_eq ▸ (hstep2.trans (Aux_46887_H2.prod_range_odd_sq_le M)))
  have hupos_nat : 0 < u := Nat.mul_pos (by positivity) (Finset.prod_pos fun _ _ => by positivity)
  have hu_ne : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hupos_nat.ne'
  have hSne : (∏ p ∈ S, (p : ℚ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    exact Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero
  have hratio : (2 * (b : ℚ)) / (u : ℚ) = ∏ p ∈ S, ((1 : ℚ) + (p : ℚ)⁻¹) := by
    have hbal_q : (u : ℚ) * (∏ p ∈ S, ((1 : ℚ) + (p : ℚ))) =
        (2 * (b : ℚ)) * (∏ p ∈ S, (p : ℚ)) := by
      have h := congrArg (Nat.cast (R := ℚ)) hbal
      push_cast at h
      exact h
    have h3 : (∏ p ∈ S, ((1 : ℚ) + (p : ℚ)⁻¹)) * (∏ p ∈ S, (p : ℚ)) =
        ∏ p ∈ S, ((1 : ℚ) + (p : ℚ)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpne : (p : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero
      field_simp; ring
    rw [div_eq_iff hu_ne]
    apply mul_right_cancel₀ hSne
    calc (2 * (b : ℚ)) * (∏ p ∈ S, (p : ℚ))
        = (u : ℚ) * (∏ p ∈ S, ((1 : ℚ) + (p : ℚ))) := hbal_q.symm
      _ = (u : ℚ) * ((∏ p ∈ S, ((1 : ℚ) + (p : ℚ)⁻¹)) * (∏ p ∈ S, (p : ℚ))) := by rw [h3]
      _ = (∏ p ∈ S, ((1 : ℚ) + (p : ℚ)⁻¹)) * (u : ℚ) * (∏ p ∈ S, (p : ℚ)) := by ring
  have hpos : 0 < n := hn.2
  have hn0 : n ≠ 0 := hpos.ne'
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
    Aux_46887_H2.prod_eq_two_mul hn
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
  have ha3 : 3 ≤ n.factorization 2 := by omega
  have hge43 : (4 / 3 : ℚ) ≤ (2 * (b : ℚ)) / (u : ℚ) := by
    have hu_fac : (u : ℚ) = ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
        (∏ q ∈ R, ((1 : ℚ) + ((q : ℚ) ^ n.factorization q)⁻¹)) * (b : ℚ) := by
      have h1 : ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) * ((2 : ℚ) ^ n.factorization 2) =
          1 + (2 : ℚ) ^ n.factorization 2 := by
        have : ((2 : ℚ) ^ n.factorization 2) ≠ 0 := by positivity
        field_simp; ring
      have h2 : (∏ q ∈ R, ((1 : ℚ) + ((q : ℚ) ^ n.factorization q)⁻¹)) *
          (∏ q ∈ R, (q : ℚ) ^ n.factorization q) =
          ∏ q ∈ R, ((1 : ℚ) + (q : ℚ) ^ n.factorization q) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun q hq => ?_
        have hqne : ((q : ℚ) ^ n.factorization q) ≠ 0 :=
          pow_ne_zero _ (Nat.cast_ne_zero.mpr (hRpr q hq).1.ne_zero)
        field_simp; ring
      have hu_q : (u : ℚ) = ((1 : ℚ) + (2 : ℚ) ^ n.factorization 2) *
          (∏ q ∈ R, ((1 : ℚ) + (q : ℚ) ^ n.factorization q)) := by
        dsimp only [u]; push_cast; rfl
      have hb_q : (b : ℚ) = (2 : ℚ) ^ n.factorization 2 *
          (∏ q ∈ R, (q : ℚ) ^ n.factorization q) := by
        dsimp only [b, c]; push_cast; rfl
      rw [hu_q, hb_q]
      calc ((1 : ℚ) + (2 : ℚ) ^ n.factorization 2) *
            (∏ q ∈ R, ((1 : ℚ) + (q : ℚ) ^ n.factorization q))
          = (((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) * ((2 : ℚ) ^ n.factorization 2)) *
            ((∏ q ∈ R, ((1 : ℚ) + ((q : ℚ) ^ n.factorization q)⁻¹)) *
              (∏ q ∈ R, (q : ℚ) ^ n.factorization q)) := by rw [h1, h2]
        _ = ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
            (∏ q ∈ R, ((1 : ℚ) + ((q : ℚ) ^ n.factorization q)⁻¹)) *
            ((2 : ℚ) ^ n.factorization 2 * (∏ q ∈ R, (q : ℚ) ^ n.factorization q)) := by ring
    have h2pow : (8 : ℚ) ≤ (2 : ℚ) ^ n.factorization 2 := by
      have : (2 : ℚ) ^ 3 ≤ (2 : ℚ) ^ n.factorization 2 := pow_le_pow_right₀ (by norm_num) ha3
      linarith [show (2 : ℚ) ^ 3 = 8 by norm_num]
    have h2fac : (1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹ ≤ 9 / 8 := by
      linarith [inv_anti₀ (by norm_num : (0 : ℚ) < 8) h2pow]
    have hRnn : (0 : ℚ) ≤ ∏ q ∈ R, ((1 : ℚ) + ((q : ℚ) ^ n.factorization q)⁻¹) :=
      Finset.prod_nonneg fun _ _ => by positivity
    have hmul : ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
        (∏ q ∈ R, ((1 : ℚ) + ((q : ℚ) ^ n.factorization q)⁻¹)) ≤ (9 / 8 : ℚ) * (4 / 3) :=
      mul_le_mul h2fac hRle hRnn (by norm_num)
    have hb_pos : (0 : ℚ) < (b : ℚ) := by
      have hcpos : 0 < c := Finset.prod_pos fun q hq => pow_pos (hRpr q hq).1.pos _
      have hbpos : 0 < b := Nat.mul_pos (by positivity) hcpos
      exact_mod_cast hbpos
    have hu_pos : (0 : ℚ) < (u : ℚ) := by exact_mod_cast hupos_nat
    rw [le_div_iff₀ hu_pos, hu_fac]
    nlinarith
  exact ⟨hrad, hRle, hratio, hge43⟩
