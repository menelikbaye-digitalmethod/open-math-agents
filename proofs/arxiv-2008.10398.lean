import OMAStatements.S_arxiv_2008_10398

open Finset Filter OMA.S_arxiv_2008_10398 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2008_10398.main := by
  classical
  intro k
  have ⟨S, hS, hR⟩ : ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p ∧ k < p) ∧ 1 < ∑ p ∈ S, (1 / (p : ℝ)) := by
    by_contra! h
    refine not_summable_one_div_on_primes <|
      summable_of_sum_le (c := (∑ p ∈ range (k + 1), Set.indicator {p | Nat.Prime p} (fun p : ℕ => (1 : ℝ) / p) p) + 1)
        (fun p => Set.indicator_nonneg (fun _ _ => by positivity) p) fun t => ?_
    rw [← sum_filter_add_sum_filter_not t (· ≤ k)]
    refine add_le_add (sum_le_sum_of_subset_of_nonneg (fun p hp => mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hp).2))
      fun p _ _ => Set.indicator_nonneg (fun _ _ => by positivity) p) ?_
    simpa [Set.indicator_apply, sum_filter] using
      h ((t.filter (¬ · ≤ k)).filter Nat.Prime) fun p hp =>
        let ⟨a, b⟩ := mem_filter.1 hp; ⟨b, Nat.lt_of_not_ge (mem_filter.1 a).2⟩
  let P := ∏ p ∈ S, p
  let R := ∑ p ∈ S, (1 / (p : ℝ))
  let M (t : ℕ) : ℝ := ∑ n ∈ (P ^ t).divisors, (recursiveDivisors n : ℝ) / n
  have hP : 0 < P := prod_pos fun p hp => (hS p hp).1.pos
  have rec_eq (n : ℕ) : recursiveDivisors n = 1 + ∑ d ∈ n.properDivisors, recursiveDivisors d := by
    rw [recursiveDivisors, sum_attach]
  have grow (t : ℕ) : R ^ t ≤ M t := by
    induction t with
    | zero => simp [M, rec_eq 1]
    | succ t ih =>
      have step : R * M t ≤ M (t + 1) := by
        let f (x : ℕ × ℕ) : Σ _ : ℕ, ℕ := ⟨x.1 * x.2, x.2⟩
        let w (e : Σ _ : ℕ, ℕ) : ℝ := (recursiveDivisors e.2 : ℝ) / e.1
        calc _ = ∑ x ∈ S ×ˢ (P ^ t).divisors, w (f x) := by
              rw [sum_mul_sum, sum_product]
              refine sum_congr rfl fun p _ => sum_congr rfl fun d _ => ?_
              simp [w, f]; ring
          _ = ∑ e ∈ (S ×ˢ (P ^ t).divisors).image f, w e := (sum_image fun ⟨p, d⟩ hx ⟨q, e⟩ hy he => by
              have h2 : d = e := congrArg (fun z : Σ _ : ℕ, ℕ => z.2) he
              subst h2
              exact Prod.ext (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_mem_divisors (mem_product.1 hx).2) (congrArg Sigma.fst he)) rfl).symm
          _ ≤ ∑ e ∈ (P ^ (t + 1)).divisors.sigma Nat.properDivisors, w e :=
              sum_le_sum_of_subset_of_nonneg (fun e he => by
                obtain ⟨⟨p, d⟩, hpd, rfl⟩ := mem_image.1 he
                have ⟨hp, hd⟩ := mem_product.1 hpd
                exact mem_sigma.2 ⟨Nat.mem_divisors.2 ⟨by rw [pow_succ, mul_comm]; exact Nat.mul_dvd_mul (dvd_prod_of_mem id hp) (Nat.mem_divisors.1 hd).1, pow_ne_zero _ hP.ne'⟩,
                  Nat.mem_properDivisors.2 ⟨dvd_mul_left d p, lt_mul_of_one_lt_left (Nat.pos_of_mem_divisors hd) (hS p hp).1.one_lt⟩⟩)
                fun _ _ _ => by dsimp [w]; positivity
          _ = ∑ n ∈ (P ^ (t + 1)).divisors, ∑ d ∈ n.properDivisors, (recursiveDivisors d : ℝ) / n :=
              (sum_sigma' (P ^ (t + 1)).divisors Nat.properDivisors fun n d => (recursiveDivisors d : ℝ) / n).symm
          _ ≤ M (t + 1) := sum_le_sum fun n _ => by
              rw [← sum_div]; refine div_le_div_of_nonneg_right ?_ (by positivity)
              rw [← Nat.cast_sum]; exact_mod_cast (Nat.le_add_left _ 1).trans_eq (rec_eq n).symm
      rw [pow_succ, mul_comm]
      exact (mul_le_mul_of_nonneg_left ih (by linarith)).trans step
  let d := P.primeFactors.card
  have hpos : (0 : ℝ) < (P : ℝ) ^ d := by positivity
  have ⟨t, ht, ht1⟩ := (((tendsto_pow_const_div_const_pow_of_one_lt d hR).eventually_lt_const (by positivity : (0 : ℝ) < 1 / (P : ℝ) ^ d)).and (eventually_ge_atTop 1)).exists
  have hlt : ((P ^ t).divisors.card : ℝ) < R ^ t := by
    have hcnt : (P ^ t).divisors.card ≤ (t * P) ^ d := by
      rw [Nat.card_divisors (pow_ne_zero _ hP.ne'), Nat.primeFactors_pow P (by omega)]
      calc _ ≤ ∏ _ ∈ P.primeFactors, (t * P) := prod_le_prod' fun p _ => by
            simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
            nlinarith [Nat.factorization_lt p hP.ne']
        _ = _ := by simp [d]
    have hc : ((P ^ t).divisors.card : ℝ) ≤ (t : ℝ) ^ d * (P : ℝ) ^ d := by
      exact_mod_cast (by simpa [mul_pow] using hcnt : (P ^ t).divisors.card ≤ t ^ d * P ^ d)
    exact hc.trans_lt (by simpa only [one_mul] using (div_lt_div_iff₀ (pow_pos (by linarith) t) hpos).1 ht)
  have ⟨n, hn, ha⟩ : ∃ n ∈ (P ^ t).divisors, n < recursiveDivisors n := by
    by_contra! h
    have hm : M t ≤ ((P ^ t).divisors.card : ℝ) := by
      simpa [M] using sum_le_sum (s := (P ^ t).divisors) fun n hn =>
        (div_le_one (by exact_mod_cast Nat.pos_of_mem_divisors hn : (0 : ℝ) < (n : ℝ))).2 (by exact_mod_cast h n hn)
    linarith [grow t]
  refine ⟨n, Nat.pos_of_mem_divisors hn, ha, fun p hp hk hd => ?_⟩
  have ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).1 (hp.dvd_of_dvd_pow (hd.trans (Nat.mem_divisors.1 hn).1))
  exact hk.not_gt ((Nat.prime_dvd_prime_iff_eq hp (hS q hq).1).1 hpq ▸ (hS q hq).2)
