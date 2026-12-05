import OMAReductions.R_mo_281938_R1

-- Step H1 of reduction mo-281938.R1 (reductions/mo-281938.R1.lean)
-- Credit: @julianibarz

namespace OMA.R_mo_281938_R1_H1

open OMA.S_mo_281938 Finset

/-- Local prime factor score f_p(j) = (j + 1) / p^(j * ε) is maximized at e = ⌊1/(p^ε - 1)⌋,
    and strictly smaller for all j > e. -/
lemma local_score_max {p : ℕ} (hp : p.Prime) {ε : ℝ} (hε : 0 < ε) :
    let e := Nat.floor (1 / ((p : ℝ) ^ ε - 1))
    (∀ j : ℕ, ((j : ℝ) + 1) / (p : ℝ) ^ ((j : ℝ) * ε) ≤
      ((e : ℝ) + 1) / (p : ℝ) ^ ((e : ℝ) * ε)) ∧
    (∀ j : ℕ, e < j → ((j : ℝ) + 1) / (p : ℝ) ^ ((j : ℝ) * ε) <
      ((e : ℝ) + 1) / (p : ℝ) ^ ((e : ℝ) * ε)) := by
  intro e
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hpε_gt1 : (1 : ℝ) < (p : ℝ) ^ ε := Real.one_lt_rpow hp1 hε
  have hpε_pos : (0 : ℝ) < (p : ℝ) ^ ε := by linarith
  have hpε_sub : 0 < (p : ℝ) ^ ε - 1 := sub_pos.mpr hpε_gt1
  have hstep_le : ∀ j : ℕ, j < e →
      ((j : ℝ) + 1) / (p : ℝ) ^ ((j : ℝ) * ε) ≤
        (((j + 1 : ℕ) : ℝ) + 1) / (p : ℝ) ^ (((j + 1 : ℕ) : ℝ) * ε) := by
    intro j hj
    have hpow_pos : (0 : ℝ) < (p : ℝ) ^ ((j : ℝ) * ε) := Real.rpow_pos_of_pos hp_pos _
    have hpow_succ : (p : ℝ) ^ (((j + 1 : ℕ) : ℝ) * ε) = (p : ℝ) ^ ((j : ℝ) * ε) * (p : ℝ) ^ ε := by
      push_cast
      rw [add_mul, one_mul, Real.rpow_add hp_pos]
    rw [hpow_succ, div_le_div_iff₀ hpow_pos (mul_pos hpow_pos hpε_pos)]
    have hje : ((j + 1 : ℕ) : ℝ) ≤ 1 / ((p : ℝ) ^ ε - 1) := by
      have h1 : (j + 1 : ℕ) ≤ e := hj
      have h2 : (e : ℝ) ≤ 1 / ((p : ℝ) ^ ε - 1) := Nat.floor_le (by positivity)
      exact le_trans (by exact_mod_cast h1) h2
    rw [le_div_iff₀ hpε_sub] at hje
    push_cast at hje ⊢
    nlinarith
  have hstep_gt : ∀ j : ℕ, e ≤ j →
      (((j + 1 : ℕ) : ℝ) + 1) / (p : ℝ) ^ (((j + 1 : ℕ) : ℝ) * ε) <
        ((j : ℝ) + 1) / (p : ℝ) ^ ((j : ℝ) * ε) := by
    intro j hj
    have hpow_pos : (0 : ℝ) < (p : ℝ) ^ ((j : ℝ) * ε) := Real.rpow_pos_of_pos hp_pos _
    have hpow_succ : (p : ℝ) ^ (((j + 1 : ℕ) : ℝ) * ε) = (p : ℝ) ^ ((j : ℝ) * ε) * (p : ℝ) ^ ε := by
      push_cast
      rw [add_mul, one_mul, Real.rpow_add hp_pos]
    rw [hpow_succ, div_lt_div_iff₀ (mul_pos hpow_pos hpε_pos) hpow_pos]
    have hje : 1 / ((p : ℝ) ^ ε - 1) < ((j + 1 : ℕ) : ℝ) := by
      have h1 : 1 / ((p : ℝ) ^ ε - 1) < (e : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (e : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      push_cast
      linarith
    rw [div_lt_iff₀ hpε_sub] at hje
    push_cast at hje ⊢
    nlinarith
  have hgt_all : ∀ j : ℕ, e < j →
      ((j : ℝ) + 1) / (p : ℝ) ^ ((j : ℝ) * ε) <
        ((e : ℝ) + 1) / (p : ℝ) ^ ((e : ℝ) * ε) := by
    intro j hj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hj
    induction d with
    | zero => exact hstep_gt e le_rfl
    | succ d ih =>
      have h1 := hstep_gt (e + d + 1) (by omega)
      have h2 := ih (by omega)
      have heq : e + (d + 1) + 1 = (e + d + 1) + 1 := by omega
      rw [heq]
      exact lt_trans h1 h2
  have hle_all : ∀ j : ℕ, j ≤ e →
      ((j : ℝ) + 1) / (p : ℝ) ^ ((j : ℝ) * ε) ≤
        ((e : ℝ) + 1) / (p : ℝ) ^ ((e : ℝ) * ε) := by
    intro j hj
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
    induction d generalizing j with
    | zero => simp at hd; rw [hd]
    | succ d ih =>
      have hjlt : j < e := by omega
      exact le_trans (hstep_le j hjlt) (ih (j + 1) (by omega) (by omega))
  refine ⟨fun j => ?_, hgt_all⟩
  by_cases h : j ≤ e
  · exact hle_all j h
  · exact le_of_lt (hgt_all j (by omega))

/-- Multiplicative expansion of d(k) / k^ε over any finite set of primes containing k.primeFactors. -/
lemma div_rpow_eq_prod {k : ℕ} (hk : k ≠ 0) {S : Finset ℕ}
    (hS : k.primeFactors ⊆ S) (ε : ℝ) :
    (k.divisors.card : ℝ) / (k : ℝ) ^ ε =
      ∏ p ∈ S, ((k.factorization p : ℝ) + 1) / (p : ℝ) ^ ((k.factorization p : ℝ) * ε) := by
  have hk_prod : k = ∏ p ∈ S, p ^ k.factorization p := by
    have h1 : ∏ p ∈ k.primeFactors, p ^ k.factorization p = k := by
      have h := Nat.prod_factorization_pow_eq_self hk
      rwa [Finsupp.prod, Nat.support_factorization] at h
    conv_lhs => rw [← h1]
    exact Finset.prod_subset hS (fun p _ hp => by
      have : k.factorization p = 0 := by
        by_contra hne
        exact hp (Nat.support_factorization k ▸ Finsupp.mem_support_iff.mpr hne)
      simp [this])
  have hd_prod : k.divisors.card = ∏ p ∈ S, (k.factorization p + 1) := by
    rw [Nat.card_divisors hk]
    exact Finset.prod_subset hS (fun p _ hp => by
      have : k.factorization p = 0 := by
        by_contra hne
        exact hp (Nat.support_factorization k ▸ Finsupp.mem_support_iff.mpr hne)
      simp [this])
  have hnum : (k.divisors.card : ℝ) = ∏ p ∈ S, ((k.factorization p : ℝ) + 1) := by
    rw [hd_prod, Nat.cast_prod]
    congr 1; ext p; push_cast; rfl
  have hden : (k : ℝ) ^ ε = ∏ p ∈ S, (p : ℝ) ^ ((k.factorization p : ℝ) * ε) := by
    conv_lhs => rw [hk_prod]
    rw [Nat.cast_prod, ← Real.finsetProd_rpow S (fun i => ((i ^ k.factorization i : ℕ) : ℝ))
      (fun p _ => Nat.cast_nonneg _)]
    apply Finset.prod_congr rfl
    intro p _
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  rw [hnum, hden, Finset.prod_div_distrib]

end OMA.R_mo_281938_R1_H1

theorem OMA.solution : OMA.R_mo_281938_R1.H1 := by
  intro ε hε
  let B : ℕ := Nat.floor ((2 : ℝ) ^ (1 / ε)) + 1
  let P : Finset ℕ := (Finset.range (B + 1)).filter Nat.Prime
  let e : ℕ → ℕ := fun p => Nat.floor (1 / ((p : ℝ) ^ ε - 1))
  let n : ℕ := ∏ p ∈ P, p ^ e p
  have hn_pos : 0 < n := by
    apply Finset.prod_pos
    intro p hp
    exact Nat.pow_pos (Finset.mem_filter.mp hp).2.pos
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn_pos
  have he_zero_outside : ∀ p : ℕ, p.Prime → p ∉ P → e p = 0 := by
    intro p hp hpP
    have hge : B + 1 ≤ p := by
      by_contra hlt
      push Not at hlt
      exact hpP (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hp⟩)
    have hp_gt : (2 : ℝ) ^ (1 / ε) < (p : ℝ) := by
      have h1 : (2 : ℝ) ^ (1 / ε) < (B : ℝ) := by
        dsimp [B]; push_cast; exact Nat.lt_floor_add_one _
      have h2 : (B : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show B ≤ p by omega)
      linarith
    have hpε_gt2 : (2 : ℝ) < (p : ℝ) ^ ε := by
      have h1 : ((2 : ℝ) ^ (1 / ε)) ^ ε < (p : ℝ) ^ ε :=
        Real.rpow_lt_rpow (by positivity) hp_gt hε
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hε.ne',
        Real.rpow_one] at h1
      exact h1
    dsimp [e]
    rw [Nat.floor_eq_zero]
    rw [div_lt_one (by linarith)]
    linarith
  have hnfac : ∀ p : ℕ, p.Prime → n.factorization p = e p := by
    intro p hp
    have hfac_prod : n.factorization = ∑ q ∈ P, (q ^ e q).factorization := by
      apply Nat.factorization_prod
      intro q hq
      exact Nat.ne_of_gt (Nat.pow_pos (Finset.mem_filter.mp hq).2.pos)
    rw [hfac_prod, Finsupp.finsetSum_apply]
    have hterm : ∀ q ∈ P, (q ^ e q).factorization p = if q = p then e p else 0 := by
      intro q hq
      have hqP : q.Prime := (Finset.mem_filter.mp hq).2
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hqP.factorization]
      by_cases hqp : q = p
      · subst hqp; simp
      · simp [hqp, Finsupp.single_eq_of_ne (Ne.symm hqp)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    by_cases hpP : p ∈ P
    · simp [hpP]
    · simp [hpP, he_zero_outside p hp hpP]
  refine ⟨n, ⟨hn_pos, ε, hε, fun k hk1 => ?_⟩, hnfac⟩
  have hk0 : k ≠ 0 := by omega
  let S : Finset ℕ := k.primeFactors ∪ n.primeFactors
  have hS_prime : ∀ p ∈ S, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact (Nat.mem_primeFactors.mp h).1
    · exact (Nat.mem_primeFactors.mp h).1
  have hk_eq := OMA.R_mo_281938_R1_H1.div_rpow_eq_prod hk0 (S := S) Finset.subset_union_left ε
  have hn_eq := OMA.R_mo_281938_R1_H1.div_rpow_eq_prod hn0 (S := S) Finset.subset_union_right ε
  have hterm_pos : ∀ p ∈ S, ∀ j : ℕ, 0 < ((j : ℝ) + 1) / (p : ℝ) ^ ((j : ℝ) * ε) := by
    intro p hp j
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hS_prime p hp).pos
    exact div_pos (by positivity) (Real.rpow_pos_of_pos hp_pos _)
  have hterm_le : ∀ p ∈ S,
      ((k.factorization p : ℝ) + 1) / (p : ℝ) ^ ((k.factorization p : ℝ) * ε) ≤
        ((n.factorization p : ℝ) + 1) / (p : ℝ) ^ ((n.factorization p : ℝ) * ε) := by
    intro p hp
    have hp' := hS_prime p hp
    rw [hnfac p hp']
    exact (OMA.R_mo_281938_R1_H1.local_score_max hp' hε).1 (k.factorization p)
  constructor
  · intro _
    rw [hk_eq, hn_eq]
    exact Finset.prod_le_prod (fun p hp => le_of_lt (hterm_pos p hp _)) hterm_le
  · intro hnk
    have hex : ∃ p ∈ S, n.factorization p < k.factorization p := by
      by_contra hall
      push Not at hall
      have hfac_le : ∀ p : ℕ, k.factorization p ≤ n.factorization p := by
        intro p
        by_cases hpS : p ∈ S
        · exact hall p hpS
        · have hkp : k.factorization p = 0 := by
            by_contra hne
            have hmem : p ∈ k.primeFactors :=
              Nat.support_factorization k ▸ Finsupp.mem_support_iff.mpr hne
            exact hpS (Finset.mem_union_left _ hmem)
          omega
      have hdvd : k ∣ n := (Nat.factorization_le_iff_dvd hk0 hn0).mp hfac_le
      have hle : k ≤ n := Nat.le_of_dvd hn_pos hdvd
      omega
    obtain ⟨p₀, hp₀S, hp₀lt⟩ := hex
    rw [hk_eq, hn_eq, ← Finset.mul_prod_erase _ _ hp₀S, ← Finset.mul_prod_erase _ _ hp₀S]
    have hp₀ := hS_prime p₀ hp₀S
    have hlt_p₀ : ((k.factorization p₀ : ℝ) + 1) / (p₀ : ℝ) ^ ((k.factorization p₀ : ℝ) * ε) <
        ((n.factorization p₀ : ℝ) + 1) / (p₀ : ℝ) ^ ((n.factorization p₀ : ℝ) * ε) := by
      rw [hnfac p₀ hp₀] at hp₀lt ⊢
      exact (OMA.R_mo_281938_R1_H1.local_score_max hp₀ hε).2 (k.factorization p₀) hp₀lt
    have hle_rest :
        ∏ p ∈ S.erase p₀, ((k.factorization p : ℝ) + 1) / (p : ℝ) ^ ((k.factorization p : ℝ) * ε) ≤
        ∏ p ∈ S.erase p₀, ((n.factorization p : ℝ) + 1) / (p : ℝ) ^ ((n.factorization p : ℝ) * ε) :=
      Finset.prod_le_prod (fun p hp => le_of_lt (hterm_pos p (Finset.mem_of_mem_erase hp) _))
        (fun p hp => hterm_le p (Finset.mem_of_mem_erase hp))
    have hpos_rest :
        0 < ∏ p ∈ S.erase p₀, ((k.factorization p : ℝ) + 1) / (p : ℝ) ^ ((k.factorization p : ℝ) * ε) :=
      Finset.prod_pos (fun p hp => hterm_pos p (Finset.mem_of_mem_erase hp) _)
    have hpos_n : 0 < ((n.factorization p₀ : ℝ) + 1) / (p₀ : ℝ) ^ ((n.factorization p₀ : ℝ) * ε) :=
      hterm_pos p₀ hp₀S _
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hlt_p₀ hpos_rest)
      (mul_le_mul_of_nonneg_left hle_rest (le_of_lt hpos_n))
