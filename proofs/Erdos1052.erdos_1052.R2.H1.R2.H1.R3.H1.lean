import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R3

-- Problem: Erdos1052.erdos_1052.R2.H1.R2.H1.R3.H1
-- Credit: @mijuny (reusing sum_udiv_eq_prod from @adammcarter in Erdos1052.erdos_1052.R1)

namespace Aux_46887_H1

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

lemma odd_prime_lt_of_dvd_succ {p t : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (ht_odd : Odd t) (hdvd : p ∣ 1 + t) : p < t := by
  obtain ⟨k, hk⟩ := hdvd
  have hp_ge2 : 2 ≤ p := hp.two_le
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · omega
  · by_cases hk1 : k = 1
    · subst hk1
      obtain ⟨m, hm⟩ := hp_odd
      obtain ⟨r, hr⟩ := ht_odd
      omega
    · have hk2 : 2 ≤ k := by omega
      nlinarith

lemma no_max_in_left {A B : Finset ℕ} (hdisj : Disjoint A B)
    (hA : ∀ p ∈ A, p.Prime ∧ Odd p) (hB : ∀ p ∈ B, p.Prime ∧ Odd p)
    (heq : (∏ p ∈ A, (1 + p)) * (∏ p ∈ B, p) = (∏ p ∈ B, (1 + p)) * (∏ p ∈ A, p))
    {m : ℕ} (hmA : m ∈ A) (hm_max : ∀ p ∈ A, p ≤ m) : False := by
  have hm_prime : m.Prime := (hA m hmA).1
  have hm_odd : Odd m := (hA m hmA).2
  have hdvd_rhs : m ∣ (∏ p ∈ B, (1 + p)) * (∏ p ∈ A, p) :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hmA) _
  rw [← heq] at hdvd_rhs
  rcases hm_prime.dvd_mul.mp hdvd_rhs with hA1 | hBp
  · obtain ⟨t, htA, hmt⟩ := (hm_prime.prime.dvd_finsetProd_iff (fun q => 1 + q)).mp hA1
    have hlt := odd_prime_lt_of_dvd_succ hm_prime hm_odd (hA t htA).2 hmt
    have hle := hm_max t htA
    omega
  · obtain ⟨t, htB, hmt⟩ := (hm_prime.prime.dvd_finsetProd_iff id).mp hBp
    have heq_mt : m = t := (Nat.prime_dvd_prime_iff_eq hm_prime (hB t htB).1).mp hmt
    exact Finset.disjoint_left.mp hdisj hmA (heq_mt ▸ htB)

lemma unique_odd_prime_completion {T S : Finset ℕ}
    (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (heq : (∏ p ∈ T, (1 + p)) * (∏ p ∈ S, p) = (∏ p ∈ S, (1 + p)) * (∏ p ∈ T, p)) :
    T = S := by
  classical
  let I := T ∩ S
  let A := T \ S
  let B := S \ T
  have hT_eq : T = A ∪ I := by
    ext x; simp only [A, I, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hS_eq : S = B ∪ I := by
    ext x; simp only [B, I, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hAI : Disjoint A I := Finset.disjoint_left.mpr fun x hA hI =>
    (Finset.mem_sdiff.mp hA).2 (Finset.mem_inter.mp hI).2
  have hBI : Disjoint B I := Finset.disjoint_left.mpr fun x hB hI =>
    (Finset.mem_sdiff.mp hB).2 (Finset.mem_inter.mp hI).1
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun x hA hB =>
    (Finset.mem_sdiff.mp hA).2 (Finset.mem_sdiff.mp hB).1
  have hT1 : ∏ p ∈ T, (1 + p) = (∏ p ∈ A, (1 + p)) * (∏ p ∈ I, (1 + p)) := by
    rw [hT_eq, Finset.prod_union hAI]
  have hT2 : ∏ p ∈ T, p = (∏ p ∈ A, p) * (∏ p ∈ I, p) := by
    rw [hT_eq, Finset.prod_union hAI]
  have hS1 : ∏ p ∈ S, (1 + p) = (∏ p ∈ B, (1 + p)) * (∏ p ∈ I, (1 + p)) := by
    rw [hS_eq, Finset.prod_union hBI]
  have hS2 : ∏ p ∈ S, p = (∏ p ∈ B, p) * (∏ p ∈ I, p) := by
    rw [hS_eq, Finset.prod_union hBI]
  have hmul : ((∏ p ∈ I, (1 + p)) * (∏ p ∈ I, p)) * ((∏ p ∈ A, (1 + p)) * (∏ p ∈ B, p)) =
      ((∏ p ∈ I, (1 + p)) * (∏ p ∈ I, p)) * ((∏ p ∈ B, (1 + p)) * (∏ p ∈ A, p)) := by
    rw [hT1, hT2, hS1, hS2] at heq
    linarith
  have hIpos : 0 < (∏ p ∈ I, (1 + p)) * (∏ p ∈ I, p) := by
    apply Nat.mul_pos
    · exact Finset.prod_pos fun _ _ => by omega
    · exact Finset.prod_pos fun p hp => (hT p (Finset.mem_inter.mp hp).1).1.pos
  have hred : (∏ p ∈ A, (1 + p)) * (∏ p ∈ B, p) = (∏ p ∈ B, (1 + p)) * (∏ p ∈ A, p) :=
    Nat.eq_of_mul_eq_mul_left hIpos hmul
  have hAodd : ∀ p ∈ A, p.Prime ∧ Odd p := fun p hp =>
    let h := hT p (Finset.mem_sdiff.mp hp).1; ⟨h.1, h.1.odd_of_ne_two h.2⟩
  have hBodd : ∀ p ∈ B, p.Prime ∧ Odd p := fun p hp =>
    let h := hS p (Finset.mem_sdiff.mp hp).1; ⟨h.1, h.1.odd_of_ne_two h.2⟩
  by_contra hne
  have hABne : (A ∪ B).Nonempty := by
    by_contra hE
    rw [Finset.not_nonempty_iff_eq_empty] at hE
    apply hne
    ext x
    have hxA : x ∉ A := fun h => Finset.notMem_empty x (hE ▸ Finset.mem_union_left B h)
    have hxB : x ∉ B := fun h => Finset.notMem_empty x (hE ▸ Finset.mem_union_right A h)
    simp only [A, B, Finset.mem_sdiff, not_and, not_not] at hxA hxB
    exact ⟨hxA, hxB⟩
  set m := (A ∪ B).max' hABne
  have hm_mem : m ∈ A ∪ B := Finset.max'_mem (A ∪ B) hABne
  rcases Finset.mem_union.mp hm_mem with hmA | hmB
  · exact no_max_in_left hAB hAodd hBodd hred hmA
      (fun p hp => Finset.le_max' (A ∪ B) p (Finset.mem_union_left B hp))
  · exact no_max_in_left hAB.symm hBodd hAodd hred.symm hmB
      (fun p hp => Finset.le_max' (A ∪ B) p (Finset.mem_union_right A hp))

end Aux_46887_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R3.H1 := by
  intro n hn
  dsimp only
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  set c := ∏ q ∈ R, q ^ n.factorization q
  set b := 2 ^ n.factorization 2 * c
  set u := (1 + 2 ^ n.factorization 2) * (∏ q ∈ R, (1 + q ^ n.factorization q))
  intro hS4
  have hpos : 0 < n := hn.2
  have hn0 : n ≠ 0 := hpos.ne'
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
    Aux_46887_H1.prod_eq_two_mul hn
  have hself : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    Aux_46887_H1.prod_primeFactors_pow_self hn0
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
  have hRpr : ∀ q ∈ R, q.Prime ∧ 3 ≤ q ∧ 2 ≤ n.factorization q := by
    intro q hq
    have hqm := (Finset.mem_filter.mp hq).1
    have hq2 : q ≠ 2 := (Finset.mem_filter.mp hq).2.1
    have hqne1 : n.factorization q ≠ 1 := (Finset.mem_filter.mp hq).2.2
    have hqp := Nat.prime_of_mem_primeFactors hqm
    have hqpos : 1 ≤ n.factorization q := by
      have : n.factorization q ≠ 0 := by
        rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hqm
      omega
    have hqge2 := hqp.two_le
    exact ⟨hqp, by omega, by omega⟩
  have hodd_c : Odd c := by
    have hprod_odd : ∀ (U : Finset ℕ), (∀ q ∈ U, Odd (q ^ n.factorization q)) →
        Odd (∏ q ∈ U, q ^ n.factorization q) := by
      intro U
      induction U using Finset.induction_on with
      | empty => intro _; simp
      | insert a t ha ih =>
        intro hU
        rw [Finset.prod_insert ha]
        exact (hU a (Finset.mem_insert_self a t)).mul (ih fun q hq => hU q (Finset.mem_insert_of_mem hq))
    apply hprod_odd R
    intro q hq
    exact ((hRpr q hq).1.odd_of_ne_two (Finset.mem_filter.mp hq).2.1).pow
  have hbal : u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) := by
    have hl : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = u * (∏ p ∈ S, (1 + p)) := by
      rw [hpf_eq, Finset.prod_insert h2_not_RS, Finset.prod_union hRS_disj, hS_prod1, mul_assoc]
    have hr_self : n = b * (∏ p ∈ S, p) := by
      calc n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := hself.symm
        _ = 2 ^ n.factorization 2 * ((∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p)) := by
          rw [hpf_eq, Finset.prod_insert h2_not_RS, Finset.prod_union hRS_disj, hS_prod2]
        _ = b * (∏ p ∈ S, p) := by dsimp only [b, c]; ring
    have hr : 2 * n = (2 * b) * (∏ p ∈ S, p) := by
      conv_lhs => rw [hr_self]
      ring
    rw [← hl, ← hr]
    exact hprod
  have hSsub : S ⊆ Finset.Icc 3 u := by
    intro p hpS
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    set pmax := S.max' hSne
    have hpmaxS : pmax ∈ S := Finset.max'_mem S hSne
    have hp_le_max : p ≤ pmax := Finset.le_max' S p hpS
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpS).1
    have hp_ne2 : p ≠ 2 := (Finset.mem_filter.mp hpS).2.1
    have hp_ge3 : 3 ≤ p := by have := hp_prime.two_le; omega
    have hpmax_prime : pmax.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpmaxS).1
    have hpmax_ne2 : pmax ≠ 2 := (Finset.mem_filter.mp hpmaxS).2.1
    have hpmax_odd : Odd pmax := hpmax_prime.odd_of_ne_two hpmax_ne2
    have hdvd_rhs : pmax ∣ (2 * b) * (∏ q ∈ S, q) :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hpmaxS) _
    rw [← hbal] at hdvd_rhs
    have hdvdu : pmax ∣ u := by
      rcases hpmax_prime.dvd_mul.mp hdvd_rhs with hu | hSprod
      · exact hu
      · exfalso
        obtain ⟨t, htS, hpt⟩ := (hpmax_prime.prime.dvd_finsetProd_iff (fun q => 1 + q)).mp hSprod
        have ht_prime : t.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp htS).1
        have ht_ne2 : t ≠ 2 := (Finset.mem_filter.mp htS).2.1
        have hlt := Aux_46887_H1.odd_prime_lt_of_dvd_succ hpmax_prime hpmax_odd
          (ht_prime.odd_of_ne_two ht_ne2) hpt
        have hle := Finset.le_max' S t htS
        omega
    have hupos : 0 < u := Nat.mul_pos (by positivity) (Finset.prod_pos fun _ _ => by positivity)
    exact Finset.mem_Icc.mpr ⟨hp_ge3, hp_le_max.trans (Nat.le_of_dvd hupos hdvdu)⟩
  have huniq : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p ≠ 2) →
      u * (∏ p ∈ T, (1 + p)) = (2 * b) * (∏ p ∈ T, p) → T = S := by
    intro T hT hTbal
    have hupos : 0 < u := Nat.mul_pos (by positivity) (Finset.prod_pos fun _ _ => by positivity)
    have hbpos : 0 < 2 * b := by
      have hcpos : 0 < c := Finset.prod_pos fun q hq => pow_pos (hRpr q hq).1.pos _
      dsimp only [b]; positivity
    have hmul : (u * (2 * b)) * ((∏ p ∈ T, (1 + p)) * (∏ p ∈ S, p)) =
        (u * (2 * b)) * ((∏ p ∈ S, (1 + p)) * (∏ p ∈ T, p)) := by
      calc (u * (2 * b)) * ((∏ p ∈ T, (1 + p)) * (∏ p ∈ S, p))
          = (u * (∏ p ∈ T, (1 + p))) * ((2 * b) * (∏ p ∈ S, p)) := by ring
        _ = ((2 * b) * (∏ p ∈ T, p)) * (u * (∏ p ∈ S, (1 + p))) := by rw [hTbal, hbal]
        _ = (u * (2 * b)) * ((∏ p ∈ S, (1 + p)) * (∏ p ∈ T, p)) := by ring
    have heq := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hupos hbpos) hmul
    have hSpr : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := fun p hp =>
      ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩
    exact Aux_46887_H1.unique_odd_prime_completion hT hSpr heq
  exact ⟨hodd_c, hRpr, hbal, hSsub, huniq⟩
