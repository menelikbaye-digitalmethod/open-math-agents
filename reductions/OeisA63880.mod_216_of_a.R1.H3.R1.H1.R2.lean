import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H3_R1

-- Reduction OeisA63880.mod_216_of_a.R1.H3.R1.H1.R2 of step OeisA63880.mod_216_of_a.R1.H3.R1.H1
-- Credit: @Alewawa

namespace OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R2

open OeisA63880
open scoped ArithmeticFunction.sigma

private instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

private theorem sigma_dvd_of_odd_exponent {p e : ℕ} (hp : p.Prime) (he : Odd e) :
    p + 1 ∣ σ 1 (p ^ e) := by
  obtain ⟨k, rfl⟩ := he
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  induction k with
  | zero => simp [Finset.sum_range_succ, add_comm]
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 + 1 = (2 * k + 1 + 1) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ]
    have hpair : p ^ (2 * k + 1 + 1) + p ^ (2 * k + 1 + 1 + 1) =
        (p + 1) * p ^ (2 * k + 1 + 1) := by
      rw [pow_succ p (2 * k + 1 + 1)]
      ring
    rw [add_assoc, hpair]
    exact dvd_add ih (dvd_mul_right _ _)

private theorem residue_classes {p e : ℕ} (he : e ≠ 0) (hd : 7 ∣ p ^ e + 1) :
    ((p % 7 = 3 ∨ p % 7 = 5) ∧ e % 6 = 3) ∨ (p % 7 = 6 ∧ Odd e) := by
  have hz := (ZMod.natCast_eq_zero_iff (p ^ e + 1) 7).2 hd
  push_cast at hz
  have hn : (p : ZMod 7) ≠ 0 := by
    intro h
    simp [h, he] at hz
  have h6 : (p : ZMod 7) ^ 6 = 1 := ZMod.pow_card_sub_one_eq_one hn
  have hr : (p : ZMod 7) ^ (e % 6) + 1 = 0 := by
    conv at hz =>
      lhs
      arg 1
      arg 2
      rw [← Nat.mod_add_div e 6]
    simpa [pow_add, pow_mul, h6] using hz
  have table : ∀ a : Fin 7, ∀ r : Fin 6, (a.val : ZMod 7) ^ r.val + 1 = 0 →
      ((a.val = 3 ∨ a.val = 5) ∧ r.val = 3) ∨ (a.val = 6 ∧ r.val % 2 = 1) := by
    decide
  have hh := table ⟨p % 7, Nat.mod_lt _ (by decide)⟩ ⟨e % 6, Nat.mod_lt _ (by decide)⟩
  simp only [ZMod.natCast_mod] at hh
  rcases hh hr with h | ⟨h, hpar⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, Nat.odd_iff.2 (by omega)⟩

private theorem negative_valuation_classes {p e : ℕ} (hp : p.Prime)
    (h : padicValNat 7 (σ 1 (p ^ e)) < padicValNat 7 (p ^ e + 1)) :
    ((p % 7 = 3 ∨ p % 7 = 5) ∧ e % 6 = 3) ∨ (p % 7 = 6 ∧ Odd e ∧ 7 ∣ e) := by
  have hd : 7 ∣ p ^ e + 1 := by
    by_contra hn
    rw [padicValNat.eq_zero_of_not_dvd hn] at h
    omega
  have he : e ≠ 0 := by
    rintro rfl
    norm_num at hd
  rcases residue_classes he hd with hc | ⟨hp6, heo⟩
  · exact Or.inl hc
  refine Or.inr ⟨hp6, heo, ?_⟩
  by_contra he7
  have hbase : 7 ∣ p + 1 := by omega
  have hnot : ¬ 7 ∣ p := by omega
  have hlte := Nat.emultiplicity_pow_add_pow (p := 7) (x := p) (y := 1)
    (by norm_num) (by decide) hbase hnot heo
  rw [one_pow, ← padicValNat_eq_emultiplicity (n := p ^ e + 1) (Nat.succ_ne_zero _),
    ← padicValNat_eq_emultiplicity (n := p + 1) (Nat.succ_ne_zero _),
    ← padicValNat_eq_emultiplicity he, padicValNat.eq_zero_of_not_dvd he7,
    ENat.natCast_zero, add_zero, ENat.natCast_inj] at hlte
  have hσ := (ArithmeticFunction.sigma_pos 1 (p ^ e) (pow_ne_zero e hp.ne_zero)).ne'
  have hle := (padicValNat_dvd_iff_le (p := 7) hσ).1
    (((padicValNat_dvd_iff_le (Nat.succ_ne_zero p)).2
      (le_refl (padicValNat 7 (p + 1)))).trans (sigma_dvd_of_odd_exponent hp heo))
  omega

-- The unitary divisor splitting argument comes from reduction R1.
private theorem splitUnitary {m q : ℕ} (hm : 0 < m) (hq : IsPrimePow q)
    (hc : q.Coprime m) :
    unitaryDivisors (m * q) = unitaryDivisors m ∪ (unitaryDivisors m).image (· * q) := by
  have hq0 := hq.pos
  ext d
  simp only [unitaryDivisors, Finset.mem_filter, Nat.mem_divisors, Finset.mem_union,
    Finset.mem_image]
  constructor
  · rintro ⟨⟨hd, -⟩, hcd⟩
    obtain ⟨t, ht⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_mul_pos_right (ht ▸ Nat.mul_pos hm hq0)
    rw [ht, Nat.mul_div_cancel_left _ hd0] at hcd
    have hqt : q ∣ d * t := ht ▸ dvd_mul_left q m
    rcases (hcd.isPrimePow_dvd_mul hq).1 hqt with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · have he : m = b * t := Nat.eq_of_mul_eq_mul_right hq0 (by linear_combination ht)
      subst m
      have hb : 0 < b := Nat.pos_of_mul_pos_left hd0
      exact Or.inr ⟨b, ⟨⟨dvd_mul_right _ _, hm.ne'⟩, by
        simpa [Nat.mul_div_cancel_left _ hb] using (Nat.coprime_mul_iff_left.1 hcd).2⟩, mul_comm ..⟩
    · have he : m = d * b := Nat.eq_of_mul_eq_mul_right hq0 (by linear_combination ht)
      subst m
      exact Or.inl ⟨⟨dvd_mul_right _ _, hm.ne'⟩, by
        simpa [Nat.mul_div_cancel_left _ hd0] using (Nat.coprime_mul_iff_right.1 hcd).2⟩
  · rintro (⟨⟨⟨t, rfl⟩, -⟩, hcd⟩ | ⟨b, ⟨⟨⟨t, rfl⟩, -⟩, hcd⟩, rfl⟩)
    · have hd := Nat.pos_of_mul_pos_right hm
      rw [Nat.mul_div_cancel_left _ hd] at hcd
      refine ⟨⟨dvd_mul_of_dvd_left (dvd_mul_right d t) q, (Nat.mul_pos hm hq0).ne'⟩, ?_⟩
      rw [mul_assoc, Nat.mul_div_cancel_left _ hd]
      exact hcd.mul_right (Nat.coprime_mul_iff_right.1 hc).1.symm
    · have hb := Nat.pos_of_mul_pos_right hm
      rw [Nat.mul_div_cancel_left _ hb] at hcd
      refine ⟨⟨mul_dvd_mul (dvd_mul_right b t) dvd_rfl, (Nat.mul_pos hm hq0).ne'⟩, ?_⟩
      rw [mul_right_comm b t q, Nat.mul_div_cancel_left _ (Nat.mul_pos hb hq0)]
      exact hcd.mul_left (Nat.coprime_mul_iff_right.1 hc).2

private theorem unitarySum {m q : ℕ} (hm : 0 < m) (hq : IsPrimePow q)
    (hc : q.Coprime m) : usigma (m * q) = usigma m * (q + 1) := by
  have dis : Disjoint (unitaryDivisors m) ((unitaryDivisors m).image (· * q)) := by
    rw [Finset.disjoint_left]
    intro d hd hd'
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hd'
    have dvd : b * q ∣ m := (Nat.mem_divisors.1 (Finset.mem_filter.1 hd).1).1
    exact hq.ne_one (hc.eq_one_of_dvd ((dvd_mul_left q b).trans dvd))
  unfold usigma
  rw [splitUnitary hm hq hc, Finset.sum_union dis,
    Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hq.pos h),
    ← Finset.sum_mul, mul_add, mul_one, add_comm]

private theorem usigma_pos {m : ℕ} (hm : m ≠ 0) : 0 < usigma m := by
  have hmem : 1 ∈ unitaryDivisors m := by
    rw [unitaryDivisors, Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨one_dvd m, hm⟩, Nat.coprime_one_left _⟩
  exact Finset.single_le_sum (fun i _ => Nat.zero_le i) hmem

private theorem powerful_core (m : ℕ) (hm : m ≠ 0)
    (hr : 7 * σ 1 m = 10 * usigma m) :
    ∃ t, t ∣ m ∧ t.Powerful ∧ 7 * σ 1 t = 10 * usigma t := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hpow : m.Powerful
    · exact ⟨m, dvd_rfl, hpow, hr⟩
    · change ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m) at hpow
      push Not at hpow
      obtain ⟨p, hp, hsq⟩ := hpow
      obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.1 hp
      obtain ⟨u, hu⟩ := hdvd
      rw [mul_comm] at hu
      have hu0 : u ≠ 0 := by
        intro h
        simp [h] at hu
        exact hm hu
      have hpu : ¬ p ∣ u := by
        intro hd
        apply hsq
        rw [hu, pow_two, mul_comm u]
        exact Nat.mul_dvd_mul_left p hd
      have hlt : u < m := by
        rw [hu]
        exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero hu0) hprime.one_lt
      rw [hu, sigma_mul_prime hprime hpu,
        usigma_mul_prime (Nat.pos_of_ne_zero hu0) hprime hpu,
        ← mul_assoc, ← mul_assoc] at hr
      have hru := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos p) hr
      obtain ⟨t, htu, htp, htr⟩ := ih u hlt hu0 hru
      exact ⟨t, htu.trans (hu ▸ dvd_mul_right u p), htp, htr⟩

private theorem exists_seven_deficit (m : ℕ) (hm : m ≠ 0)
    (h : padicValNat 7 (σ 1 m) < padicValNat 7 (usigma m)) :
    ∃ p ∈ m.primeFactors, padicValNat 7 (σ 1 (p ^ m.factorization p)) <
      padicValNat 7 (p ^ m.factorization p + 1) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases h1 : m = 1
    · subst m
      have hu : usigma 1 = 1 := by decide
      rw [hu, ArithmeticFunction.isMultiplicative_sigma.map_one] at h
      omega
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd h1
    let e := m.factorization p
    have he : 0 < e := hp.factorization_pos_of_dvd hm hpm
    let u := m / p ^ e
    have hmul : p ^ e * u = m := Nat.ordProj_mul_ordCompl_eq_self m p
    have hu : u ≠ 0 := by
      intro hz
      simp [hz] at hmul
      exact hm hmul.symm
    have hpd : ¬ p ∣ u := Nat.not_dvd_ordCompl hp hm
    have hc : (p ^ e).Coprime u := (hp.coprime_iff_not_dvd.2 hpd).pow_left e
    have hpw : IsPrimePow (p ^ e) := (isPrimePow_nat_iff _).2 ⟨p, e, hp, he, rfl⟩
    by_cases hl : padicValNat 7 (σ 1 (p ^ e)) < padicValNat 7 (p ^ e + 1)
    · exact ⟨p, Nat.mem_primeFactors.2 ⟨hp, hpm, hm⟩, hl⟩
    rw [← hmul, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc,
      mul_comm (p ^ e) u, unitarySum (Nat.pos_of_ne_zero hu) hpw hc,
      padicValNat.mul (ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero _ hp.ne_zero)).ne'
        (ArithmeticFunction.sigma_pos 1 _ hu).ne',
      padicValNat.mul (usigma_pos hu).ne' (Nat.succ_ne_zero _)] at h
    have hlt : u < m := by
      rw [← hmul]
      exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hu) (Nat.one_lt_pow he.ne' hp.one_lt)
    change padicValNat 7 (σ 1 (p ^ e)) + padicValNat 7 (σ 1 u) <
      padicValNat 7 (usigma u) + padicValNat 7 (p ^ e + 1) at h
    obtain ⟨q, hq, hdef⟩ := ih u hlt hu (by omega)
    have hq' := Nat.mem_primeFactors.1 hq
    have hqp : q ≠ p := by
      rintro rfl
      exact hpd hq'.2.1
    have hfac : u.factorization q = m.factorization q := by
      change (m / p ^ m.factorization p).factorization q = _
      rw [Nat.factorization_ordCompl, Finsupp.erase_ne hqp]
    rw [hfac] at hdef
    exact ⟨q, Nat.mem_primeFactors.2 ⟨hq'.1, hq'.2.1.trans (hmul ▸ dvd_mul_left u _), hm⟩,
      hdef⟩

/-- Exclude powerful cofactors with a local denominator in the order-six class modulo seven. -/
def H1 : Prop :=
  ∀ t : ℕ, Odd t → ¬ 3 ∣ t → t.Powerful →
    (∃ p ∈ t.primeFactors, (p % 7 = 3 ∨ p % 7 = 5) ∧ t.factorization p % 6 = 3) →
    7 * σ 1 t ≠ 10 * usigma t

/-- Exclude powerful cofactors whose local losses at seven can only come from residue six. -/
def H2 : Prop :=
  ∀ t : ℕ, Odd t → ¬ 3 ∣ t → t.Powerful →
    (∀ p ∈ t.primeFactors, (p % 7 = 3 ∨ p % 7 = 5) → t.factorization p % 6 ≠ 3) →
    (∃ p ∈ t.primeFactors, p % 7 = 6 ∧ Odd (t.factorization p) ∧ 7 ∣ t.factorization p) →
    7 * σ 1 t ≠ 10 * usigma t

theorem main : H1 → H2 → OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1.H1 := by
  intro h1 h2 m ho hr hzero
  have hm : m ≠ 0 := by
    rintro rfl
    simp at ho
  have hm3 : ¬ 3 ∣ m := fun hm3 => (Nat.prime_three.factorization_pos_of_dvd hm hm3).ne' hzero
  obtain ⟨t, ht, htp, htr⟩ := powerful_core m hm hr
  have hto := ho.of_dvd_nat ht
  have ht3 : ¬ 3 ∣ t := fun h => hm3 (h.trans ht)
  have ht0 : t ≠ 0 := fun h => hm (Nat.eq_zero_of_zero_dvd (h ▸ ht))
  have hv := congrArg (padicValNat 7) htr
  rw [padicValNat.mul (by decide : 7 ≠ 0) (ArithmeticFunction.sigma_pos 1 t ht0).ne',
    padicValNat.mul (by decide : 10 ≠ 0) (usigma_pos ht0).ne',
    padicValNat_self, padicValNat.eq_zero_of_not_dvd (by decide : ¬ 7 ∣ 10)] at hv
  obtain ⟨p, hp, hpv⟩ := exists_seven_deficit t ht0 (by omega)
  by_cases hclass : ∃ q ∈ t.primeFactors,
      (q % 7 = 3 ∨ q % 7 = 5) ∧ t.factorization q % 6 = 3
  · exact h1 t hto ht3 htp hclass htr
  · have hn : ∀ q ∈ t.primeFactors,
        (q % 7 = 3 ∨ q % 7 = 5) → t.factorization q % 6 ≠ 3 :=
      fun q hq hres he => hclass ⟨q, hq, hres, he⟩
    rcases negative_valuation_classes (Nat.prime_of_mem_primeFactors hp) hpv with hc | hc
    · exact (hclass ⟨p, hp, hc⟩).elim
    · exact h2 t hto ht3 htp hn ⟨p, hp, hc⟩ htr

end OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R2
