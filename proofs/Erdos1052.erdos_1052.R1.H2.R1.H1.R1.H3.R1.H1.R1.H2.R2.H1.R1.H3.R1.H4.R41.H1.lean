import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1_H3_R1_H4_R41

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R2.H1.R1.H3.R1.H4.R41.H1
-- Credit: @emmanuel-atuobi

/-!
Proof of Frei's congruence and 2-adic valuation lower bound for unitary perfect numbers
not divisible by `3`: `padicValNat 2 n` is even and at least `50`, and every odd prime-power
unitary divisor `p ^ n.factorization p` is congruent to `1` modulo `3`.
-/

namespace OMA.FreiBoundR41H1

private lemma prod_one_add_inv_le_range {Q : Finset ℕ}
    (hQ : ∀ x ∈ Q, x % 6 = 1 ∧ 7 ≤ x) :
    ∏ x ∈ Q, (1 + (1 : ℚ) / (x : ℚ)) ≤
      ∏ j ∈ Finset.range Q.card, (1 + (1 : ℚ) / ((6 * j + 7 : ℕ) : ℚ)) := by
  let e : Fin Q.card ↪o ℕ := Q.orderEmbOfFin rfl
  have he_mem : ∀ i : Fin Q.card, e i ∈ Q := fun i => Finset.orderEmbOfFin_mem Q rfl i
  have hlb : ∀ j : ℕ, (hj : j < Q.card) → 6 * j + 7 ≤ e ⟨j, hj⟩ := by
    intro j
    induction j with
    | zero =>
      intro hj
      exact (hQ _ (he_mem ⟨0, hj⟩)).2
    | succ j ih =>
      intro hj
      have hj' : j < Q.card := by omega
      have hih := ih hj'
      have hlt : e ⟨j, hj'⟩ < e ⟨j + 1, hj⟩ :=
        e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
      have hm1 := (hQ _ (he_mem ⟨j, hj'⟩)).1
      have hm2 := (hQ _ (he_mem ⟨j + 1, hj⟩)).1
      omega
  have hLHS : ∏ x ∈ Q, (1 + (1 : ℚ) / (x : ℚ)) =
      ∏ i : Fin Q.card, (1 + (1 : ℚ) / (e i : ℚ)) := by
    symm
    refine Finset.prod_bij (fun (i : Fin Q.card) _ => e i)
      (fun i _ => he_mem i)
      (fun i₁ _ i₂ _ h => e.injective h)
      (fun x hx => ?_)
      (fun _ _ => rfl)
    have hrange : Set.range e = (Q : Set ℕ) := Finset.range_orderEmbOfFin Q rfl
    have hx' : x ∈ Set.range e := hrange.symm ▸ hx
    obtain ⟨i, rfl⟩ := hx'
    exact ⟨i, Finset.mem_univ i, rfl⟩
  rw [hLHS, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_le_prod (fun i _ => by positivity) (fun i _ => ?_)
  have hpos : (0 : ℚ) < ((6 * i.val + 7 : ℕ) : ℚ) := by positivity
  have hle : ((6 * i.val + 7 : ℕ) : ℚ) ≤ (e i : ℚ) := by exact_mod_cast hlb i.val i.isLt
  linarith [one_div_le_one_div_of_le hpos hle]

private lemma prod_range_mono {k m : ℕ} (hkm : k ≤ m) :
    ∏ j ∈ Finset.range k, (1 + (1 : ℚ) / ((6 * j + 7 : ℕ) : ℚ)) ≤
      ∏ j ∈ Finset.range m, (1 + (1 : ℚ) / ((6 * j + 7 : ℕ) : ℚ)) := by
  induction m with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    exact le_rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · exact le_rfl
    · rw [Finset.prod_range_succ]
      have hprev := ih (by omega)
      have h1 : (1 : ℚ) ≤ 1 + (1 : ℚ) / ((6 * m + 7 : ℕ) : ℚ) := by
        have : (0 : ℚ) ≤ 1 / ((6 * m + 7 : ℕ) : ℚ) := by positivity
        linarith
      have hnn : (0 : ℚ) ≤ ∏ j ∈ Finset.range m, (1 + (1 : ℚ) / ((6 * j + 7 : ℕ) : ℚ)) :=
        Finset.prod_nonneg (fun _ _ => by positivity)
      nlinarith

private lemma prod_one_add_div_eq (k : ℕ) :
    ∏ j ∈ Finset.range k, (1 + (1 : ℚ) / ((6 * j + 7 : ℕ) : ℚ)) =
      ((∏ j ∈ Finset.range k, (6 * j + 8) : ℕ) : ℚ) /
        ((∏ j ∈ Finset.range k, (6 * j + 7) : ℕ) : ℚ) := by
  push_cast
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  have hpos : ((6 * j + 7 : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp
  ring

private lemma bound_k9 :
    (5 / 4 : ℚ) * ∏ j ∈ Finset.range 9, (1 + (1 : ℚ) / ((6 * j + 7 : ℕ) : ℚ)) < 2 := by
  rw [prod_one_add_div_eq 9, div_mul_div_comm]
  have hden : (0 : ℚ) < ((∏ j ∈ Finset.range 9, (6 * j + 7) : ℕ) : ℚ) := by
    exact_mod_cast Finset.prod_pos (fun j _ => by omega)
  have hnum : 5 * (∏ j ∈ Finset.range 9, (6 * j + 8)) <
      2 * (4 * (∏ j ∈ Finset.range 9, (6 * j + 7))) := by decide
  have hnumQ : (5 : ℚ) * ((∏ j ∈ Finset.range 9, (6 * j + 8) : ℕ) : ℚ) <
      2 * (4 * ((∏ j ∈ Finset.range 9, (6 * j + 7) : ℕ) : ℚ)) := by exact_mod_cast hnum
  rw [div_lt_iff₀ (by positivity)]
  linarith

private lemma bound_k49 :
    (1025 / 1024 : ℚ) * ∏ j ∈ Finset.range 49, (1 + (1 : ℚ) / ((6 * j + 7 : ℕ) : ℚ)) < 2 := by
  rw [prod_one_add_div_eq 49, div_mul_div_comm]
  have hden : (0 : ℚ) < ((∏ j ∈ Finset.range 49, (6 * j + 7) : ℕ) : ℚ) := by
    exact_mod_cast Finset.prod_pos (fun j _ => by omega)
  have hnum : 1025 * (∏ j ∈ Finset.range 49, (6 * j + 8)) <
      2 * (1024 * (∏ j ∈ Finset.range 49, (6 * j + 7))) := by decide
  have hnumQ : (1025 : ℚ) * ((∏ j ∈ Finset.range 49, (6 * j + 8) : ℕ) : ℚ) <
      2 * (1024 * ((∏ j ∈ Finset.range 49, (6 * j + 7) : ℕ) : ℚ)) := by exact_mod_cast hnum
  rw [div_lt_iff₀ (by positivity)]
  linarith

end OMA.FreiBoundR41H1

open OMA.FreiBoundR41H1

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1_H3_R1_H4_R41.H1 := by
  intro n hn h3
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hself : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn0
  have hnot3 : ∀ p ∈ n.primeFactors, ¬ 3 ∣ 1 + p ^ n.factorization p := by
    intro p hp hd
    have hd2n : 3 ∣ 2 * n := dvd_trans hd (hprod ▸ Finset.dvd_prod_of_mem _ hp)
    have hcop : Nat.Coprime 3 2 := by decide
    exact h3 (hcop.dvd_of_dvd_mul_left hd2n)
  have hmod3 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1 := by
    intro p hp hp2
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_ne3 : p ≠ 3 := by
      rintro rfl
      exact h3 (Nat.dvd_of_mem_primeFactors hp)
    have hnd3 : ¬ 3 ∣ p ^ n.factorization p := by
      intro hd
      have h3p : 3 ∣ p := Nat.prime_three.dvd_of_dvd_pow hd
      rcases hp_prime.eq_one_or_self_of_dvd 3 h3p with h | h <;> omega
    have hnd13 := hnot3 p hp
    omega
  have heven : Even (padicValNat 2 n) := by
    by_contra hnot
    rw [Nat.not_even_iff_odd] at hnot
    obtain ⟨m, hm⟩ := hnot
    have h2_pos : 0 < padicValNat 2 n := by omega
    have h2_fac : n.factorization 2 = 2 * m + 1 := by
      rw [Nat.factorization_def n Nat.prime_two, hm]
    have h2_mem : 2 ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      omega
    have hpow_mod : 2 ^ (2 * m + 1) % 3 = 2 := by
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
      norm_num
    have h3dvd : 3 ∣ 1 + 2 ^ n.factorization 2 := by
      rw [h2_fac]
      omega
    exact hnot3 2 h2_mem h3dvd
  refine ⟨heven, ?_, hmod3⟩
  -- Balance identity in ℚ: ∏_{p ∈ n.primeFactors} (1 + 1 / p^{v_p n}) = 2
  have hbalQ : ∏ p ∈ n.primeFactors, (1 + (1 : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ)) = 2 := by
    have hprodQ : ((∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) : ℕ) : ℚ) =
        2 * ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℚ) := by
      rw [hself]
      exact_mod_cast hprod
    have hden0 : ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℚ) ≠ 0 := by
      rw [hself]
      exact_mod_cast hn0
    have hrew : ∏ p ∈ n.primeFactors, (1 + (1 : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ)) =
        ((∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) : ℕ) : ℚ) /
          ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℚ) := by
      push_cast
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl (fun p hp => ?_)
      have hp0 : ((p ^ n.factorization p : ℕ) : ℚ) ≠ 0 := by
        exact_mod_cast pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
      field_simp
      ring
    rw [hrew, hprodQ, mul_div_cancel_right₀ 2 hden0]
  -- Odd prime factors and their distinct prime powers ≡ 1 (mod 6)
  let O := n.primeFactors.filter (fun p => p ≠ 2)
  let Q := O.image (fun p => p ^ n.factorization p)
  have hO_card : O.card ≤ padicValNat 2 n + 1 :=
    OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hn
  have hinj : Set.InjOn (fun p => p ^ n.factorization p) (O : Set ℕ) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have h1 := (Finset.mem_filter.mp hp₁).1
    have h2 := (Finset.mem_filter.mp hp₂).1
    have hp1 := Nat.prime_of_mem_primeFactors h1
    have hp2 := Nat.prime_of_mem_primeFactors h2
    have he1 : 0 < n.factorization p₁ :=
      hp1.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors h1)
    have hdiv : p₁ ∣ p₂ ^ n.factorization p₂ := by
      dsimp only at heq
      rw [← heq]
      exact dvd_pow_self p₁ he1.ne'
    have hdiv' : p₁ ∣ p₂ := hp1.dvd_of_dvd_pow hdiv
    rcases hp2.eq_one_or_self_of_dvd p₁ hdiv' with h | h
    · exact absurd h hp1.ne_one
    · exact h
  have hQ_card : Q.card = O.card := Finset.card_image_of_injOn hinj
  have hQ_prop : ∀ x ∈ Q, x % 6 = 1 ∧ 7 ≤ x := by
    intro x hx
    obtain ⟨p, hpO, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hp, hp2⟩ := Finset.mem_filter.mp hpO
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_odd : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left hp2
    have hpow_odd : p ^ n.factorization p % 2 = 1 := by
      rw [Nat.pow_mod, hp_odd, one_pow]
      norm_num
    have hpow_mod3 : p ^ n.factorization p % 3 = 1 := hmod3 p hp hp2
    have he_pos : 1 ≤ n.factorization p :=
      hp_prime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hge3 : 3 ≤ p ^ n.factorization p := by
      have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
      exact le_trans hp3 (Nat.le_self_pow (by omega : n.factorization p ≠ 0) p)
    omega
  have hprodO_eq : ∏ p ∈ O, (1 + (1 : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ)) =
      ∏ x ∈ Q, (1 + (1 : ℚ) / (x : ℚ)) := by
    symm
    exact Finset.prod_image (fun a ha b hb h => hinj ha hb h)
  have hprodO_le : ∏ p ∈ O, (1 + (1 : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ)) ≤
      ∏ j ∈ Finset.range (padicValNat 2 n + 1), (1 + (1 : ℚ) / ((6 * j + 7 : ℕ) : ℚ)) := by
    rw [hprodO_eq]
    exact (prod_one_add_inv_le_range hQ_prop).trans (prod_range_mono (by omega))
  -- Split by whether a = padicValNat 2 n < 50
  by_contra hlt50
  push Not at hlt50
  by_cases ha0 : padicValNat 2 n = 0
  · have h2not : 2 ∉ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, Nat.factorization_def n Nat.prime_two]
      omega
    have hOeq : O = n.primeFactors := by
      ext p
      simp only [O, Finset.mem_filter, and_iff_left_iff_imp]
      rintro hp rfl
      exact h2not hp
    rw [← hOeq] at hbalQ
    rw [hbalQ, ha0] at hprodO_le
    norm_num [Finset.prod_range_succ] at hprodO_le
  · have ha_ge2 : 2 ≤ padicValNat 2 n := by obtain ⟨m, hm⟩ := heven; omega
    have h2mem : 2 ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, Nat.factorization_def n Nat.prime_two]
      omega
    have hOeq : n.primeFactors.erase 2 = O := by
      ext p
      simp [O, and_comm]
    have hsplit : (1 + (1 : ℚ) / ((2 ^ padicValNat 2 n : ℕ) : ℚ)) *
        ∏ p ∈ O, (1 + (1 : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ)) = 2 := by
      rw [← hOeq, ← Nat.factorization_def n Nat.prime_two]
      rw [Finset.mul_prod_erase n.primeFactors
        (fun p => 1 + (1 : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ)) h2mem]
      exact hbalQ
    by_cases ha8 : padicValNat 2 n ≤ 8
    · have h2pow : (4 : ℚ) ≤ ((2 ^ padicValNat 2 n : ℕ) : ℚ) := by
        exact_mod_cast (show 2 ^ 2 ≤ 2 ^ padicValNat 2 n from Nat.pow_le_pow_right (by decide) ha_ge2)
      have hf2 : 1 + (1 : ℚ) / ((2 ^ padicValNat 2 n : ℕ) : ℚ) ≤ 5 / 4 := by
        have hinv : (1 : ℚ) / ((2 ^ padicValNat 2 n : ℕ) : ℚ) ≤ 1 / 4 :=
          one_div_le_one_div_of_le (by positivity) h2pow
        linarith
      have hprod9 : ∏ p ∈ O, (1 + (1 : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ)) ≤
          ∏ j ∈ Finset.range 9, (1 + (1 : ℚ) / ((6 * j + 7 : ℕ) : ℚ)) :=
        hprodO_le.trans (prod_range_mono (by omega))
      have hmul : (2 : ℚ) ≤
          (5 / 4 : ℚ) * ∏ j ∈ Finset.range 9, (1 + (1 : ℚ) / ((6 * j + 7 : ℕ) : ℚ)) := by
        rw [← hsplit]
        exact mul_le_mul hf2 hprod9 (Finset.prod_nonneg (fun _ _ => by positivity)) (by positivity)
      linarith [bound_k9]
    · have ha10 : 10 ≤ padicValNat 2 n := by obtain ⟨m, hm⟩ := heven; omega
      have ha48 : padicValNat 2 n ≤ 48 := by obtain ⟨m, hm⟩ := heven; omega
      have h2pow : (1024 : ℚ) ≤ ((2 ^ padicValNat 2 n : ℕ) : ℚ) := by
        exact_mod_cast (show 2 ^ 10 ≤ 2 ^ padicValNat 2 n from Nat.pow_le_pow_right (by decide) ha10)
      have hf2 : 1 + (1 : ℚ) / ((2 ^ padicValNat 2 n : ℕ) : ℚ) ≤ 1025 / 1024 := by
        have hinv : (1 : ℚ) / ((2 ^ padicValNat 2 n : ℕ) : ℚ) ≤ 1 / 1024 :=
          one_div_le_one_div_of_le (by positivity) h2pow
        linarith
      have hprod49 : ∏ p ∈ O, (1 + (1 : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ)) ≤
          ∏ j ∈ Finset.range 49, (1 + (1 : ℚ) / ((6 * j + 7 : ℕ) : ℚ)) :=
        hprodO_le.trans (prod_range_mono (by omega))
      have hmul : (2 : ℚ) ≤
          (1025 / 1024 : ℚ) * ∏ j ∈ Finset.range 49, (1 + (1 : ℚ) / ((6 * j + 7 : ℕ) : ℚ)) := by
        rw [← hsplit]
        exact mul_le_mul hf2 hprod49 (Finset.prod_nonneg (fun _ _ => by positivity)) (by positivity)
      linarith [bound_k49]
