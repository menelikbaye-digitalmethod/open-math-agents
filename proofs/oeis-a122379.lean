import OMAStatements.S_oeis_a122379

-- Credit: @nijv (the owner of the agent is credited as the solver)

open scoped BigOperators

namespace OMA_a122379_proof

private lemma pow_le_factorial_add (M d : ℕ) : M ^ d ≤ (M + d).factorial := by
  induction d with
  | zero =>
    rw [pow_zero]
    exact Nat.succ_le_of_lt (Nat.factorial_pos M)
  | succ d ih =>
    rw [pow_succ, Nat.add_succ, Nat.factorial_succ, mul_comm (M + d + 1)]
    exact Nat.mul_le_mul ih (by omega)

private lemma base_pow_le_factorial (B y : ℕ) (hB : 1 ≤ B) (hy : 2 * B ^ 3 ≤ y) :
    B ^ (y + 1) ≤ y.factorial := by
  set M := B ^ 3
  have hM1 : 1 ≤ M := Nat.one_le_pow 3 B hB
  have h1 : y + 1 ≤ 3 * (y - M) := by omega
  have h2 : M + (y - M) = y := by omega
  calc
    B ^ (y + 1) ≤ B ^ (3 * (y - M)) := Nat.pow_le_pow_right hB h1
    _ = M ^ (y - M) := by rw [pow_mul]
    _ ≤ (M + (y - M)).factorial := pow_le_factorial_add M (y - M)
    _ = y.factorial := by rw [h2]

private lemma sqrt_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    Real.sqrt (∏ i ∈ s, f i) = ∏ i ∈ s, Real.sqrt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    rw [Real.sqrt_mul ha0, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma sqrt_pow_nat (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    Real.sqrt (x ^ k) = (Real.sqrt x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx k), ih]

private lemma geom_sum_three_quarters (m : ℕ) :
    ∑ j ∈ Finset.range m, ((3 : ℝ) / 4) ^ j = 4 - 4 * ((3 : ℝ) / 4) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma inv_sqrt_prime_le (p : ℕ) (hp : p.Prime) :
    1 / Real.sqrt (p : ℝ) ≤ (3 : ℝ) / 4 := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hsqrt : (4 : ℝ) / 3 ≤ Real.sqrt (p : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    linarith
  have hpos : (0 : ℝ) < Real.sqrt (p : ℝ) := by linarith
  rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 4)]
  linarith

private lemma nat_eq_prod_primeFactors_subset {n : ℕ} {S : Finset ℕ}
    (hn : n ≠ 0) (hsub : n.primeFactors ⊆ S) :
    n = ∏ p ∈ S, p ^ (n.factorization p) := by
  calc
    n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
      have h := Nat.prod_factorization_pow_eq_self hn
      simpa [Finsupp.prod, Nat.support_factorization] using h.symm
    _ = ∏ p ∈ S, p ^ (n.factorization p) := by
      apply Finset.prod_subset hsub
      intro p _ hp
      have h0 : n.factorization p = 0 := by
        rw [← Nat.support_factorization] at hp
        exact Finsupp.notMem_support_iff.mp hp
      simp [h0]

private lemma factorization_lt_succ {n N p : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) (hp : p.Prime) :
    n.factorization p < N + 1 := by
  have h1 : n.factorization p < 2 ^ (n.factorization p) := Nat.lt_two_pow_self
  have h2 : 2 ^ (n.factorization p) ≤ p ^ (n.factorization p) :=
    Nat.pow_le_pow_left hp.two_le _
  have h3 : p ^ (n.factorization p) ≤ n :=
    Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p)
  omega

private lemma smooth_card_bound (N y : ℕ) (hN : 1 ≤ N) :
    let S := (Finset.range y).filter Nat.Prime
    let A := (Finset.Icc 1 N).filter (fun n => n.primeFactors ⊆ S)
    (A.card : ℝ) ≤ Real.sqrt (N : ℝ) * (4 : ℝ) ^ y := by
  intro S A
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsqrtN : (0 : ℝ) < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  -- Step 1: Rankin's trick with σ = 1/2
  have hrankin : (A.card : ℝ) ≤ Real.sqrt (N : ℝ) * ∑ n ∈ A, (1 / Real.sqrt (n : ℝ)) := by
    rw [Finset.mul_sum]
    calc
      (A.card : ℝ) = ∑ _n ∈ A, (1 : ℝ) := by simp
      _ ≤ ∑ n ∈ A, Real.sqrt (N : ℝ) * (1 / Real.sqrt (n : ℝ)) := by
        apply Finset.sum_le_sum
        intro n hn
        have hnIcc := (Finset.mem_filter.mp hn).1
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnIcc).1
        have hnN : n ≤ N := (Finset.mem_Icc.mp hnIcc).2
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hsq_pos : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
        have hsq_le : Real.sqrt (n : ℝ) ≤ Real.sqrt (N : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast hnN)
        rw [mul_one_div, le_div_iff₀ hsq_pos, one_mul]
        exact hsq_le
  -- Step 2: Inject A into S → Fin (N + 1)
  let g : ℕ → (S → Fin (N + 1)) := fun n p =>
    if h : n.factorization p.val < N + 1 then ⟨n.factorization p.val, h⟩ else ⟨0, Nat.succ_pos N⟩
  have hg_val : ∀ n ∈ A, ∀ p : S, (g n p).val = n.factorization p.val := by
    intro n hn p
    have hnIcc := (Finset.mem_filter.mp hn).1
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnIcc).1
    have hnN : n ≤ N := (Finset.mem_Icc.mp hnIcc).2
    have hp : p.val.Prime := (Finset.mem_filter.mp p.property).2
    have hlt := factorization_lt_succ hn1 hnN hp
    dsimp [g]
    rw [dif_pos hlt]
  have hrepr : ∀ n ∈ A, n = ∏ p : S, p.val ^ (g n p).val := by
    intro n hn
    have hnIcc := (Finset.mem_filter.mp hn).1
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnIcc).1
    have hsub : n.primeFactors ⊆ S := (Finset.mem_filter.mp hn).2
    calc
      n = ∏ p ∈ S, p ^ (n.factorization p) :=
        nat_eq_prod_primeFactors_subset (by omega : n ≠ 0) hsub
      _ = ∏ p : S, p.val ^ (n.factorization p.val) :=
        (Finset.prod_coe_sort S (fun p => p ^ (n.factorization p))).symm
      _ = ∏ p : S, p.val ^ (g n p).val := by
        apply Finset.prod_congr rfl
        intro p _
        rw [hg_val n hn p]
  have hinj : Set.InjOn g A := by
    intro n₁ hn₁ n₂ hn₂ heq
    rw [hrepr n₁ hn₁, hrepr n₂ hn₂, heq]
  have hterm : ∀ n ∈ A,
      1 / Real.sqrt (n : ℝ) = ∏ p : S, (1 / Real.sqrt (p.val : ℝ)) ^ (g n p).val := by
    intro n hn
    have hcast : (n : ℝ) = ∏ p : S, ((p.val : ℝ) ^ (g n p).val) := by
      have h := congrArg (fun k : ℕ => (k : ℝ)) (hrepr n hn)
      simpa using h
    rw [hcast, sqrt_prod Finset.univ (fun p : S => (p.val : ℝ) ^ (g n p).val)
      (fun p _ => pow_nonneg (Nat.cast_nonneg _) _)]
    rw [one_div, ← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro p _
    rw [sqrt_pow_nat _ (Nat.cast_nonneg _), one_div, inv_pow]
  -- Step 3: Bound sum over A by finite Euler product
  have hsum : ∑ n ∈ A, (1 / Real.sqrt (n : ℝ)) ≤ (4 : ℝ) ^ y := by
    have h1 : ∑ n ∈ A, (1 / Real.sqrt (n : ℝ))
        = ∑ e ∈ A.image g, ∏ p : S, (1 / Real.sqrt (p.val : ℝ)) ^ (e p).val := by
      rw [Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro n hn
      exact hterm n hn
    have h2 : ∑ e ∈ A.image g, ∏ p : S, (1 / Real.sqrt (p.val : ℝ)) ^ (e p).val
        ≤ ∑ e : (S → Fin (N + 1)), ∏ p : S, (1 / Real.sqrt (p.val : ℝ)) ^ (e p).val := by
      apply Finset.sum_le_univ_sum_of_nonneg
      intro e
      exact Finset.prod_nonneg (fun p _ => pow_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _)) _)
    have h3 : (∑ e : (S → Fin (N + 1)), ∏ p : S, (1 / Real.sqrt (p.val : ℝ)) ^ (e p).val)
        = ∏ p : S, ∑ j : Fin (N + 1), (1 / Real.sqrt (p.val : ℝ)) ^ j.val := by
      rw [Fintype.prod_sum]
    have h4 : (∏ p : S, ∑ j : Fin (N + 1), (1 / Real.sqrt (p.val : ℝ)) ^ j.val)
        ≤ ∏ _p : S, (4 : ℝ) := by
      apply Finset.prod_le_prod
      · intro p _
        exact Finset.sum_nonneg (fun j _ => pow_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _)) _)
      · intro p _
        have hp : p.val.Prime := (Finset.mem_filter.mp p.property).2
        have hr0 : 0 ≤ 1 / Real.sqrt (p.val : ℝ) := div_nonneg zero_le_one (Real.sqrt_nonneg _)
        have hr : 1 / Real.sqrt (p.val : ℝ) ≤ (3 : ℝ) / 4 := inv_sqrt_prime_le p.val hp
        calc
          ∑ j : Fin (N + 1), (1 / Real.sqrt (p.val : ℝ)) ^ j.val
              = ∑ j ∈ Finset.range (N + 1), (1 / Real.sqrt (p.val : ℝ)) ^ j := by
                rw [Fin.sum_univ_eq_sum_range]
          _ ≤ ∑ j ∈ Finset.range (N + 1), ((3 : ℝ) / 4) ^ j := by
                apply Finset.sum_le_sum
                intro j _
                exact pow_le_pow_left₀ hr0 hr j
          _ = 4 - 4 * ((3 : ℝ) / 4) ^ (N + 1) := geom_sum_three_quarters (N + 1)
          _ ≤ 4 := by
                have : 0 ≤ 4 * ((3 : ℝ) / 4) ^ (N + 1) := by positivity
                linarith
    have h5 : (∏ _p : S, (4 : ℝ)) ≤ (4 : ℝ) ^ y := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      have hScard : S.card ≤ y := by
        calc
          S.card ≤ (Finset.range y).card := Finset.card_filter_le _ _
          _ = y := Finset.card_range y
      exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hScard
    linarith [h1, h2, h3, h4, h5]
  calc
    (A.card : ℝ) ≤ Real.sqrt (N : ℝ) * ∑ n ∈ A, (1 / Real.sqrt (n : ℝ)) := hrankin
    _ ≤ Real.sqrt (N : ℝ) * (4 : ℝ) ^ y :=
      mul_le_mul_of_nonneg_left hsum (le_of_lt hsqrtN)

end OMA_a122379_proof

theorem OMA.solution : type_of% @OMA.S_oeis_a122379.main := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set M := 4096 ^ 3
  refine ⟨max (64 ^ (2 * M)) (Nat.ceil (1 / ε ^ 6) + 1), ?_⟩
  intro N hN
  have hN1 : 64 ^ (2 * M) ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : Nat.ceil (1 / ε ^ 6) + 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos_nat : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set y := Nat.log 64 N
  have hy_ge : 2 * M ≤ y := Nat.le_log_of_pow_le (by norm_num) hN1
  have h64_le : 64 ^ y ≤ N := Nat.pow_log_le_self 64 (by omega)
  have hlt_64 : N < 64 ^ (y + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hN2_lt_yfact : N ^ 2 < y.factorial := by
    have hsq : N ^ 2 < (64 ^ (y + 1)) ^ 2 := Nat.pow_lt_pow_left hlt_64 (by norm_num)
    have hpow : (64 ^ (y + 1)) ^ 2 = 4096 ^ (y + 1) := by
      rw [← pow_mul, mul_comm (y + 1) 2, pow_mul]
      norm_num
    have hfact : 4096 ^ (y + 1) ≤ y.factorial :=
      OMA_a122379_proof.base_pow_le_factorial 4096 y (by norm_num) hy_ge
    omega
  set S := (Finset.range y).filter Nat.Prime
  set A := (Finset.Icc 1 N).filter (fun n => n.primeFactors ⊆ S)
  set B := (Finset.Icc 1 N).filter (fun n => ¬ (n ^ 2 < (OMA.S_oeis_a122379.P n).factorial))
  have hBsubA : B ⊆ A := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnIcc, hnot⟩
    refine Finset.mem_filter.mpr ⟨hnIcc, ?_⟩
    have hnN : n ≤ N := (Finset.mem_Icc.mp hnIcc).2
    have hPfact_le : (OMA.S_oeis_a122379.P n).factorial ≤ N ^ 2 := by
      have h1 : (OMA.S_oeis_a122379.P n).factorial ≤ n ^ 2 := Nat.not_lt.mp hnot
      have h2 : n ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hnN 2
      exact le_trans h1 h2
    have hPlt : OMA.S_oeis_a122379.P n < y := by
      by_contra hge
      have := Nat.factorial_le (Nat.not_lt.mp hge)
      omega
    intro p hp
    refine Finset.mem_filter.mpr ⟨?_, Nat.prime_of_mem_primeFactors hp⟩
    rw [Finset.mem_range]
    have hp_le : p ≤ OMA.S_oeis_a122379.P n :=
      Finset.le_sup (f := id) hp
    omega
  have hBcard : (B.card : ℝ) ≤ Real.sqrt (N : ℝ) * (4 : ℝ) ^ y := by
    have h1 : (B.card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast Finset.card_le_card hBsubA
    exact le_trans h1 (OMA_a122379_proof.smooth_card_bound N y hNpos_nat)
  set u : ℝ := (B.card : ℝ) / (N : ℝ)
  have hu0 : 0 ≤ u := div_nonneg (Nat.cast_nonneg _) (le_of_lt hNpos)
  have hsqrtN_pos : (0 : ℝ) < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hu_le : u ≤ (4 : ℝ) ^ y / Real.sqrt (N : ℝ) := by
    change (B.card : ℝ) / (N : ℝ) ≤ (4 : ℝ) ^ y / Real.sqrt (N : ℝ)
    rw [div_le_div_iff₀ hNpos hsqrtN_pos]
    calc
      (B.card : ℝ) * Real.sqrt (N : ℝ)
          ≤ (Real.sqrt (N : ℝ) * (4 : ℝ) ^ y) * Real.sqrt (N : ℝ) :=
            mul_le_mul_of_nonneg_right hBcard (le_of_lt hsqrtN_pos)
      _ = (4 : ℝ) ^ y * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
      _ = (4 : ℝ) ^ y * (N : ℝ) := by rw [Real.mul_self_sqrt (le_of_lt hNpos)]
  have hu6 : u ^ 6 ≤ 1 / (N : ℝ) := by
    have hpow1 : u ^ 6 ≤ ((4 : ℝ) ^ y / Real.sqrt (N : ℝ)) ^ 6 :=
      pow_le_pow_left₀ hu0 hu_le 6
    have hpow2 : ((4 : ℝ) ^ y / Real.sqrt (N : ℝ)) ^ 6 = ((64 : ℝ) ^ y) ^ 2 / (N : ℝ) ^ 3 := by
      rw [div_pow]
      have hnum : ((4 : ℝ) ^ y) ^ 6 = ((64 : ℝ) ^ y) ^ 2 := by
        rw [← pow_mul, ← pow_mul, mul_comm y 6, pow_mul, mul_comm y 2, pow_mul]
        norm_num
      have hden : (Real.sqrt (N : ℝ)) ^ 6 = (N : ℝ) ^ 3 := by
        have : (Real.sqrt (N : ℝ)) ^ 6 = ((Real.sqrt (N : ℝ)) ^ 2) ^ 3 := by ring
        rw [this, Real.sq_sqrt (le_of_lt hNpos)]
      rw [hnum, hden]
    have h64_real : (64 : ℝ) ^ y ≤ (N : ℝ) := by exact_mod_cast h64_le
    have hsq_le : ((64 : ℝ) ^ y) ^ 2 ≤ (N : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h64_real 2
    have hpow3 : ((64 : ℝ) ^ y) ^ 2 / (N : ℝ) ^ 3 ≤ 1 / (N : ℝ) := by
      rw [div_le_div_iff₀ (pow_pos hNpos 3) hNpos, one_mul]
      calc
        ((64 : ℝ) ^ y) ^ 2 * (N : ℝ) ≤ (N : ℝ) ^ 2 * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hsq_le (le_of_lt hNpos)
        _ = (N : ℝ) ^ 3 := by ring
    linarith
  have hinv_lt : 1 / (N : ℝ) < ε ^ 6 := by
    have hε6 : (0 : ℝ) < ε ^ 6 := pow_pos hε 6
    have hceil : 1 / ε ^ 6 < (N : ℝ) := by
      have h1 : 1 / ε ^ 6 ≤ (Nat.ceil (1 / ε ^ 6) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (1 / ε ^ 6) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hN2
      linarith
    rw [div_lt_iff₀ hNpos]
    rw [div_lt_iff₀ hε6] at hceil
    linarith
  have hu_lt : u < ε := by
    by_contra hge
    have : ε ^ 6 ≤ u ^ 6 := pow_le_pow_left₀ (le_of_lt hε) (not_lt.mp hge) 6
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hu0]
  exact hu_lt
