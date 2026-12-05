import OMAStatements.S_oeis_a331294

-- Problem: A331294: Positions of records in A331293.
-- Upstream: formal-conjectures statements/oeis-a331294.lean:0 (declaration OMA.S_oeis_a331294.main)
-- Credit: @dvelkow

namespace ProofA331294

open OMA.S_oeis_a331294
open scoped BigOperators Nat

/-! ## Section 1: Exact formula for A331293 -/

private lemma nth_prime_prime (i : ℕ) : (Nat.nth Nat.Prime i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

private lemma nth_prime_strictMono : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma nth_prime_pos (i : ℕ) : 0 < Nat.nth Nat.Prime i :=
  (nth_prime_prime i).pos

private lemma nth_prime_two_le (i : ℕ) : 2 ≤ Nat.nth Nat.Prime i :=
  (nth_prime_prime i).two_le

private lemma pr_succ (i : ℕ) : pr (i + 1) = pr i * Nat.nth Nat.Prime i := by
  simp [pr, Finset.prod_range_succ]

private lemma pr_pos (i : ℕ) : 0 < pr i := by
  unfold pr
  exact Finset.prod_pos fun j _ => nth_prime_pos j

private lemma pr_eq_primorial (r : ℕ) : pr (r + 1) = primorial (Nat.nth Nat.Prime r) := by
  unfold pr primorial
  symm
  refine Finset.prod_bij (fun p _ => Nat.count Nat.Prime p) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
    have hlt : p < Nat.nth Nat.Prime r + 1 := hp.1
    have hle : p ≤ Nat.nth Nat.Prime r := Nat.lt_succ_iff.mp hlt
    have hcount_le : Nat.count Nat.Prime p ≤ Nat.count Nat.Prime (Nat.nth Nat.Prime r) :=
      Nat.count_monotone Nat.Prime hle
    rw [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime r] at hcount_le
    omega
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_filter, Finset.mem_range] at hp₁ hp₂
    have h1 := Nat.nth_count hp₁.2
    have h2 := Nat.nth_count hp₂.2
    rw [← h1, ← h2, heq]
  · intro j hj
    simp only [Finset.mem_range] at hj
    refine ⟨Nat.nth Nat.Prime j, ?_, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime j⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (nth_prime_strictMono.monotone (Nat.lt_succ_iff.mp hj)),
      nth_prime_prime j⟩
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    exact (Nat.nth_count hp.2).symm

private lemma primeCounting_nth (r : ℕ) : Nat.primeCounting (Nat.nth Nat.Prime r) = r + 1 := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ,
    if_pos (nth_prime_prime r), Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime r]

private lemma infl_one : infl 1 = 1 := by
  simp [infl]

private lemma infl_pos {n : ℕ} : 0 < infl n := by
  unfold infl Finsupp.prod
  exact Finset.prod_pos fun p _ => pow_pos (primorial_pos p) _

private lemma infl_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : infl (a * b) = infl a * infl b := by
  unfold infl
  rw [Nat.factorization_mul ha hb]
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

private lemma infl_prime {p : ℕ} (hp : p.Prime) : infl p = primorial p := by
  simp [infl, hp.factorization]

private lemma infl_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) : infl (p ^ e) = primorial p ^ e := by
  simp [infl, hp.factorization_pow]

private lemma largestPrimeFactor_mem {m : ℕ} (hm : 2 ≤ m) :
    m.primeFactors.sup id ∈ m.primeFactors := by
  have hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image m.primeFactors id hne
  have hsup : m.primeFactors.sup id = p := by
    apply le_antisymm
    · exact Finset.sup_le fun q hq => hmax q hq
    · exact Finset.le_sup (f := id) hp
  rw [hsup]
  exact hp

private lemma largestPrimeFactor_prime {m : ℕ} (hm : 2 ≤ m) :
    (m.primeFactors.sup id).Prime :=
  Nat.prime_of_mem_primeFactors (largestPrimeFactor_mem hm)

private lemma largestPrimeFactor_dvd {m : ℕ} (hm : 2 ≤ m) :
    m.primeFactors.sup id ∣ m :=
  Nat.dvd_of_mem_primeFactors (largestPrimeFactor_mem hm)

private lemma prime_dvd_infl_le {m q : ℕ} (hq : q.Prime) (hdvd : q ∣ infl m) :
    q ≤ m.primeFactors.sup id := by
  unfold infl at hdvd
  rw [Finsupp.prod, hq.prime.dvd_finsetProd_iff] at hdvd
  obtain ⟨p, hp, hq_pow⟩ := hdvd
  have hp_mem : p ∈ m.primeFactors := by rwa [Nat.support_factorization] at hp
  have hq_prim : q ∣ primorial p := hq.prime.dvd_of_dvd_pow hq_pow
  have hq_le_p : q ≤ p := (Nat.Prime.dvd_primorial_iff hq).mp hq_prim
  have hp_le_sup : p ≤ m.primeFactors.sup id := Finset.le_sup (f := id) hp_mem
  exact le_trans hq_le_p hp_le_sup

private lemma pr_dvd_infl {m : ℕ} (hm : 2 ≤ m) : pr (A061395 m) ∣ infl m := by
  set p := m.primeFactors.sup id
  have hp : p.Prime := largestPrimeFactor_prime hm
  have hp_dvd : p ∣ m := largestPrimeFactor_dvd hm
  have hm0 : m ≠ 0 := by omega
  obtain ⟨u, hu⟩ := hp_dvd
  have hu0 : u ≠ 0 := by
    intro h; rw [h, mul_zero] at hu; exact hm0 hu
  have hinfl : infl m = primorial p * infl u := by
    rw [hu, infl_mul hp.ne_zero hu0, infl_prime hp]
  set r := Nat.count Nat.Prime p
  have hp_eq : p = Nat.nth Nat.Prime r := (Nat.nth_count hp).symm
  have hA : A061395 m = r + 1 := by
    unfold A061395
    show Nat.primeCounting p = r + 1
    rw [hp_eq, primeCounting_nth]
  rw [hA, pr_eq_primorial, ← hp_eq, hinfl]
  exact dvd_mul_right _ _

private lemma pr_dvd_of_le {a b : ℕ} (h : a ≤ b) : pr a ∣ pr b := by
  induction h with
  | refl => exact dvd_refl _
  | step _ ih => rw [pr_succ]; exact dvd_mul_of_dvd_left ih _

private lemma pdigit_infl_eq_zero_of_lt {m i : ℕ} (hm : 2 ≤ m) (hi : i < A061395 m) :
    pdigit (infl m) i = 0 := by
  unfold pdigit
  have hdiv : pr (i + 1) ∣ pr (A061395 m) := pr_dvd_of_le hi
  have hdvd : pr (i + 1) ∣ infl m := dvd_trans hdiv (pr_dvd_infl hm)
  rw [pr_succ] at hdvd
  obtain ⟨c, hc⟩ := hdvd
  rw [hc, mul_assoc, Nat.mul_div_cancel_left _ (pr_pos i), Nat.mul_mod_right]

private lemma pdigit_infl_ne_zero_at_h {m : ℕ} (hm : 2 ≤ m) :
    pdigit (infl m) (A061395 m) ≠ 0 := by
  unfold pdigit
  set p := m.primeFactors.sup id
  have hp : p.Prime := largestPrimeFactor_prime hm
  set r := Nat.count Nat.Prime p
  have hp_eq : p = Nat.nth Nat.Prime r := (Nat.nth_count hp).symm
  have hA : A061395 m = r + 1 := by
    unfold A061395
    show Nat.primeCounting p = r + 1
    rw [hp_eq, primeCounting_nth]
  set q := Nat.nth Nat.Prime (A061395 m)
  have hq : q.Prime := nth_prime_prime (A061395 m)
  intro hmod
  have hqdvd : q ∣ infl m / pr (A061395 m) := Nat.dvd_of_mod_eq_zero hmod
  have hq_infl : q ∣ infl m := by
    have hd := pr_dvd_infl hm
    have hmul : pr (A061395 m) * (infl m / pr (A061395 m)) = infl m :=
      Nat.mul_div_cancel' hd
    rw [← hmul]
    exact dvd_mul_of_dvd_right hqdvd _
  have hq_le : q ≤ p := prime_dvd_infl_le hq hq_infl
  have hp_lt_q : p < q := by
    rw [hp_eq]
    exact nth_prime_strictMono (by omega : r < A061395 m)
  omega

private lemma A329348_eq {m : ℕ} (hm : 2 ≤ m) :
    A329348 m = pdigit (infl m) (A061395 m) := by
  unfold A329348
  congr 1
  apply le_antisymm
  · exact Nat.sInf_le (pdigit_infl_ne_zero_at_h hm)
  · apply le_csInf ⟨A061395 m, pdigit_infl_ne_zero_at_h hm⟩
    intro i hi
    by_contra hlt
    push Not at hlt
    exact hi (pdigit_infl_eq_zero_of_lt hm hlt)

private lemma A331293_eq_div {m : ℕ} (hm : 2 ≤ m) :
    A331293 m = infl m / pr (1 + A061395 m) := by
  unfold A331293
  rw [A329348_eq hm]
  unfold pdigit
  set h := A061395 m
  have hdvd : pr h ∣ infl m := pr_dvd_infl hm
  set q := infl m / pr h
  set p := Nat.nth Nat.Prime h
  have hmul : infl m = pr h * q := (Nat.mul_div_cancel' hdvd).symm
  have hpr1 : pr (1 + h) = pr h * p := by rw [add_comm, pr_succ]
  rw [hpr1, hmul, ← Nat.mul_sub_left_distrib,
    Nat.mul_div_mul_left _ _ (pr_pos h), Nat.mul_div_mul_left _ _ (pr_pos h)]
  have hqm : q - q % p = p * (q / p) := by
    have := Nat.div_add_mod q p
    omega
  rw [hqm, Nat.mul_div_cancel_left _ (nth_prime_pos h)]

private lemma A331293_eq_div_quot {m : ℕ} (hm : 2 ≤ m) :
    A331293 m = infl (m / m.primeFactors.sup id) / Nat.nth Nat.Prime (A061395 m) := by
  rw [A331293_eq_div hm]
  set p := m.primeFactors.sup id
  have hp : p.Prime := largestPrimeFactor_prime hm
  have hp_dvd : p ∣ m := largestPrimeFactor_dvd hm
  have hm0 : m ≠ 0 := by omega
  set u := m / p
  have hu0 : u ≠ 0 := by
    have : p * u = m := Nat.mul_div_cancel' hp_dvd
    intro h; rw [h, mul_zero] at this; exact hm0 this.symm
  have hinfl : infl m = primorial p * infl u := by
    have : m = p * u := (Nat.mul_div_cancel' hp_dvd).symm
    rw [this, infl_mul hp.ne_zero hu0, infl_prime hp]
  set r := Nat.count Nat.Prime p
  have hp_eq : p = Nat.nth Nat.Prime r := (Nat.nth_count hp).symm
  have hA : A061395 m = r + 1 := by
    unfold A061395
    show Nat.primeCounting p = r + 1
    rw [hp_eq, primeCounting_nth]
  have hpr : pr (1 + A061395 m) = primorial p * Nat.nth Nat.Prime (A061395 m) := by
    rw [add_comm 1 (A061395 m), pr_succ, hA, pr_eq_primorial, ← hp_eq]
  rw [hinfl, hpr, Nat.mul_div_mul_left _ _ (primorial_pos p)]

private lemma A331293_prime_sq (r : ℕ) :
    A331293 (Nat.nth Nat.Prime r ^ 2) = pr (r + 1) / Nat.nth Nat.Prime (r + 1) := by
  set p := Nat.nth Nat.Prime r
  have hp : p.Prime := nth_prime_prime r
  have hm : 2 ≤ p ^ 2 := by nlinarith [hp.two_le]
  rw [A331293_eq_div hm]
  have hpf : (p ^ 2).primeFactors = {p} := by
    rw [Nat.primeFactors_pow _ (by norm_num), hp.primeFactors]
  have hsup : (p ^ 2).primeFactors.sup id = p := by simp [hpf]
  have hA : A061395 (p ^ 2) = r + 1 := by
    unfold A061395
    rw [hsup, primeCounting_nth]
  rw [hA, infl_prime_pow hp 2, ← pr_eq_primorial r, add_comm 1 (r + 1), pr_succ (r + 1), sq,
    Nat.mul_div_mul_left _ _ (pr_pos (r + 1))]

private lemma A331293_one : A331293 1 = 0 := by
  unfold A331293 A061395
  have hpf : (1 : ℕ).primeFactors = ∅ := by simp
  have hsup : (1 : ℕ).primeFactors.sup id = 0 := by simp [hpf]
  have hpc : Nat.primeCounting 0 = 0 := by simp
  have hinfl : infl 1 = 1 := infl_one
  have hpr1 : pr 1 = 2 := by simp [pr, Nat.nth_prime_zero_eq_two]
  rw [hsup, hpc, hinfl, hpr1]
  omega

/-! ## Section 2: Sharp Chebyshev bounds via the 30-identity -/

private lemma card_Ioc_dvd (N d : ℕ) (hd : 0 < d) :
    ((Finset.Ioc 0 N).filter (fun k => d ∣ k)).card = N / d := by
  have hEq : (Finset.Ioc 0 N).filter (fun k => d ∣ k) =
      (Finset.Ioc 0 (N / d)).image (fun t => d * t) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hk0, hkN⟩, ⟨t, rfl⟩⟩
      refine ⟨t, ⟨?_, ?_⟩, rfl⟩
      · by_contra h; push Not at h; simp [Nat.le_zero.mp h] at hk0
      · exact (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; exact hkN)
    · rintro ⟨t, ⟨ht0, htN⟩, rfl⟩
      refine ⟨⟨Nat.mul_pos hd ht0, ?_⟩, dvd_mul_right d t⟩
      have := (Nat.le_div_iff_mul_le hd).mp htN
      rwa [mul_comm] at this
  rw [hEq, Finset.card_image_of_injective _ (mul_right_injective₀ hd.ne'), Nat.card_Ioc, Nat.sub_zero]

private lemma log_factorial_eq_sum_vonMangoldt (N : ℕ) :
    Real.log (N ! : ℝ) =
      ∑ d ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt d * ((N / d : ℕ) : ℝ) := by
  have hfac : (N ! : ℝ) = ∏ k ∈ Finset.Ioc 0 N, (k : ℝ) := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, Finset.prod_Ioc_succ_top (Nat.zero_le n), ih, mul_comm]
  rw [hfac, Real.log_prod (fun k hk => by
    simp only [Finset.mem_Ioc] at hk; exact_mod_cast (by omega : k ≠ 0))]
  have h1 : ∀ k ∈ Finset.Ioc 0 N,
      Real.log (k : ℝ) = ∑ d ∈ Finset.Ioc 0 N,
        if d ∣ k then ArithmeticFunction.vonMangoldt d else 0 := by
    intro k hk
    simp only [Finset.mem_Ioc] at hk
    rw [← ArithmeticFunction.vonMangoldt_sum, ← Finset.sum_filter]
    congr 1
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨hd, hk0⟩
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hk.1
      have hdN : d ≤ N := le_trans (Nat.le_of_dvd hk.1 hd) hk.2
      exact ⟨⟨hd0, hdN⟩, hd⟩
    · rintro ⟨⟨_, _⟩, hd⟩
      exact ⟨hd, by omega⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [Finset.mem_Ioc] at hd
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_Ioc_dvd N d hd.1, mul_comm]

private def f30 (n d : ℕ) : ℤ :=
  ((30 * n / d : ℕ) : ℤ) - ((15 * n / d : ℕ) : ℤ) - ((10 * n / d : ℕ) : ℤ) -
    ((6 * n / d : ℕ) : ℤ) + ((n / d : ℕ) : ℤ)

private lemma mul_div_eq_div_of_dvd {a b c d n : ℕ} (hc : 0 < c) (h : b * c = a) :
    b * n / d = (a * n / d) / c := by
  rw [Nat.div_div_eq_div_mul, ← h, mul_right_comm b c n, Nat.mul_div_mul_right _ _ hc]

private lemma f30_bounds (n d : ℕ) : 0 ≤ f30 n d ∧ f30 n d ≤ 1 := by
  unfold f30
  set a := 30 * n / d
  have h15 : 15 * n / d = a / 2 := mul_div_eq_div_of_dvd (by norm_num) (by norm_num)
  have h10 : 10 * n / d = a / 3 := mul_div_eq_div_of_dvd (by norm_num) (by norm_num)
  have h6 : 6 * n / d = a / 5 := mul_div_eq_div_of_dvd (by norm_num) (by norm_num)
  have h1 : n / d = a / 30 := by
    have := mul_div_eq_div_of_dvd (n := n) (a := 30) (b := 1) (c := 30) (d := d) (by norm_num) (by norm_num)
    simpa using this
  rw [h15, h10, h6, h1]
  omega

private lemma f30_eq_one_of_Ioc (n d : ℕ) (h1 : 5 * n < d) (h2 : d ≤ 30 * n) : f30 n d = 1 := by
  have hd : 0 < d := by omega
  unfold f30
  set a := 30 * n / d
  have ha1 : 1 ≤ a := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  have ha5 : a ≤ 5 := by
    have : 30 * n < 6 * d := by omega
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hd).mpr (by omega))
  have h15 : 15 * n / d = a / 2 := mul_div_eq_div_of_dvd (by norm_num) (by norm_num)
  have h10 : 10 * n / d = a / 3 := mul_div_eq_div_of_dvd (by norm_num) (by norm_num)
  have h6 : 6 * n / d = a / 5 := mul_div_eq_div_of_dvd (by norm_num) (by norm_num)
  have h1' : n / d = a / 30 := by
    have := mul_div_eq_div_of_dvd (n := n) (a := 30) (b := 1) (c := 30) (d := d) (by norm_num) (by norm_num)
    simpa using this
  rw [h15, h10, h6, h1']
  omega

private noncomputable def S30 (n : ℕ) : ℝ :=
  Real.log ((30 * n)! : ℝ) - Real.log ((15 * n)! : ℝ) - Real.log ((10 * n)! : ℝ) -
    Real.log ((6 * n)! : ℝ) + Real.log (n ! : ℝ)

private lemma S30_eq_sum (n : ℕ) :
    S30 n = ∑ d ∈ Finset.Ioc 0 (30 * n), ArithmeticFunction.vonMangoldt d * (f30 n d : ℝ) := by
  unfold S30
  have hpad : ∀ k ≤ 30,
      Real.log ((k * n)! : ℝ) =
        ∑ d ∈ Finset.Ioc 0 (30 * n), ArithmeticFunction.vonMangoldt d * ((k * n / d : ℕ) : ℝ) := by
    intro k hk
    rw [log_factorial_eq_sum_vonMangoldt]
    apply Finset.sum_subset (Finset.Ioc_subset_Ioc_right (Nat.mul_le_mul_right n hk))
    intro d hd hnot
    simp only [Finset.mem_Ioc, not_and_or, not_le] at hd hnot
    have hgt : k * n < d := by omega
    rw [Nat.div_eq_of_lt hgt]
    simp
  have h1 := hpad 1 (by norm_num)
  simp only [one_mul] at h1
  rw [hpad 30 (by norm_num), hpad 15 (by norm_num), hpad 10 (by norm_num),
    hpad 6 (by norm_num), h1]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [f30, Int.cast_add, Int.cast_sub, Int.cast_natCast]
  ring

private lemma S30_le_psi (n : ℕ) : S30 n ≤ Chebyshev.psi (30 * n : ℕ) := by
  rw [S30_eq_sum, Chebyshev.psi, Nat.floor_natCast]
  refine Finset.sum_le_sum fun d _ => ?_
  have hf : (f30 n d : ℝ) ≤ 1 := by exact_mod_cast (f30_bounds n d).2
  have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt d := ArithmeticFunction.vonMangoldt_nonneg
  nlinarith

private lemma psi_sub_psi_le_S30 (n : ℕ) :
    Chebyshev.psi (30 * n : ℕ) - Chebyshev.psi (5 * n : ℕ) ≤ S30 n := by
  rw [S30_eq_sum, Chebyshev.psi, Chebyshev.psi, Nat.floor_natCast, Nat.floor_natCast]
  have hsub : Finset.Ioc 0 (5 * n) ⊆ Finset.Ioc 0 (30 * n) :=
    Finset.Ioc_subset_Ioc_right (by omega)
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  have hstep : ∑ d ∈ Finset.Ioc 0 (30 * n) \ Finset.Ioc 0 (5 * n),
      ArithmeticFunction.vonMangoldt d =
      ∑ d ∈ Finset.Ioc 0 (30 * n) \ Finset.Ioc 0 (5 * n),
        ArithmeticFunction.vonMangoldt d * (f30 n d : ℝ) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    simp only [Finset.mem_sdiff, Finset.mem_Ioc, not_and_or, not_le] at hd
    have h1 : 5 * n < d := by omega
    rw [f30_eq_one_of_Ioc n d h1 hd.1.2]
    simp
  rw [hstep]
  refine Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset ?_
  intro d _ _
  exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by exact_mod_cast (f30_bounds n d).1)

private lemma log_factorial_ge (m : ℕ) (hm : 1 ≤ m) :
    (m : ℝ) * Real.log m - m + 1 ≤ Real.log (m ! : ℝ) := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ j =>
      have hk : 1 ≤ j + 1 := by omega
      have ih' := ih hk
      have hpos1 : (0 : ℝ) < (j + 1 : ℕ) := by positivity
      have hpos2 : (0 : ℝ) < (j + 2 : ℕ) := by positivity
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul hpos2.ne' (by positivity)]
      have hstep : ((j + 1 : ℕ) : ℝ) * Real.log (((j + 2 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) ≤ 1 := by
        have hle := Real.log_le_sub_one_of_pos (div_pos hpos2 hpos1)
        have hcalc : ((j + 1 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ) - 1) = 1 := by
          field_simp
          push_cast
          ring
        nlinarith
      rw [Real.log_div hpos2.ne' hpos1.ne'] at hstep
      push_cast at ih' hstep ⊢
      have heq2 : (j : ℝ) + 1 + 1 = (j : ℝ) + 2 := by ring
      rw [heq2]
      linarith

private lemma log_factorial_le (m : ℕ) :
    Real.log (m ! : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * Real.log (m + 1 : ℕ) - m := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hpos1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hpos2 : (0 : ℝ) < (k + 2 : ℕ) := by positivity
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul hpos1.ne' (by positivity)]
    have hstep : 1 ≤ ((k + 2 : ℕ) : ℝ) * Real.log (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
      have hle := Real.one_sub_inv_le_log_of_pos (div_pos hpos2 hpos1)
      have hcalc : ((k + 2 : ℕ) : ℝ) * (1 - (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))⁻¹) = 1 := by
        field_simp
        push_cast
        ring
      nlinarith
    rw [Real.log_div hpos2.ne' hpos1.ne'] at hstep
    push_cast at ih hstep ⊢
    have heq2 : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
    rw [heq2]
    linarith

private lemma A30_log_eq :
    30 * Real.log 30 - 15 * Real.log 15 - 10 * Real.log 10 - 6 * Real.log 6 =
      Real.log (1007769600000 : ℝ) := by
  have h : (30 : ℝ) ^ (30 : ℕ) =
      (1007769600000 : ℝ) * (15 : ℝ) ^ (15 : ℕ) * (10 : ℝ) ^ (10 : ℕ) * (6 : ℝ) ^ (6 : ℕ) := by
    norm_num
  have hlog := congr_arg Real.log h
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma A30_bounds :
    (27.6 : ℝ) ≤ 30 * Real.log 30 - 15 * Real.log 15 - 10 * Real.log 10 - 6 * Real.log 6 ∧
    30 * Real.log 30 - 15 * Real.log 15 - 10 * Real.log 10 - 6 * Real.log 6 ≤ (27.7 : ℝ) := by
  rw [A30_log_eq]
  have he_lt : Real.exp 1 ≤ (27183 / 10000 : ℝ) := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
  have he_gt : (27182 / 10000 : ℝ) ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
  have he5_lt : Real.exp 1 ^ 5 ≤ (14842 / 100 : ℝ) := by
    calc Real.exp 1 ^ 5 ≤ (27183 / 10000 : ℝ) ^ 5 := by gcongr
      _ ≤ (14842 / 100 : ℝ) := by norm_num
  have he3_lt : Real.exp 1 ^ 3 ≤ (2009 / 100 : ℝ) := by
    calc Real.exp 1 ^ 3 ≤ (27183 / 10000 : ℝ) ^ 3 := by gcongr
      _ ≤ (2009 / 100 : ℝ) := by norm_num
  have he5_gt : (14839 / 100 : ℝ) ≤ Real.exp 1 ^ 5 := by
    calc (14839 / 100 : ℝ) ≤ (27182 / 10000 : ℝ) ^ 5 := by norm_num
      _ ≤ Real.exp 1 ^ 5 := by gcongr
  have he2_gt : (738 / 100 : ℝ) ≤ Real.exp 1 ^ 2 := by
    calc (738 / 100 : ℝ) ≤ (27182 / 10000 : ℝ) ^ 2 := by norm_num
      _ ≤ Real.exp 1 ^ 2 := by gcongr
  constructor
  · rw [Real.le_log_iff_exp_le (by norm_num)]
    have hpow : Real.exp (27.6 : ℝ) ^ (5 : ℕ) ≤ (1007769600000 : ℝ) ^ (5 : ℕ) := by
      rw [← Real.exp_nat_mul]
      have h138 : (5 : ℕ) * (27.6 : ℝ) = ((138 : ℕ) : ℝ) * 1 := by norm_num
      rw [h138, Real.exp_nat_mul]
      have hsplit : Real.exp 1 ^ 138 = (Real.exp 1 ^ 5) ^ 27 * Real.exp 1 ^ 3 := by ring
      rw [hsplit]
      calc (Real.exp 1 ^ 5) ^ 27 * Real.exp 1 ^ 3
          ≤ (14842 / 100 : ℝ) ^ 27 * (2009 / 100 : ℝ) := by gcongr
        _ ≤ (1007769600000 : ℝ) ^ 5 := by norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow
  · rw [Real.log_le_iff_le_exp (by norm_num)]
    have hpow : (1007769600000 : ℝ) ^ (10 : ℕ) ≤ Real.exp (27.7 : ℝ) ^ (10 : ℕ) := by
      rw [← Real.exp_nat_mul]
      have h277 : (10 : ℕ) * (27.7 : ℝ) = ((277 : ℕ) : ℝ) * 1 := by norm_num
      rw [h277, Real.exp_nat_mul]
      have hsplit : Real.exp 1 ^ 277 = (Real.exp 1 ^ 5) ^ 55 * Real.exp 1 ^ 2 := by ring
      rw [hsplit]
      calc (1007769600000 : ℝ) ^ 10
          ≤ (14839 / 100 : ℝ) ^ 55 * (738 / 100 : ℝ) := by norm_num
        _ ≤ (Real.exp 1 ^ 5) ^ 55 * Real.exp 1 ^ 2 := by gcongr
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow

private lemma mul_log_add_one_le (k : ℕ) (hk : 1 ≤ k) :
    (k : ℝ) * Real.log ((k : ℝ) + 1) ≤ (k : ℝ) * Real.log (k : ℝ) + 1 := by
  have hkpos : (0 : ℝ) < k := by positivity
  have h1 : Real.log (((k : ℝ) + 1) / k) ≤ ((k : ℝ) + 1) / k - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (by positivity) hkpos.ne'] at h1
  have h2 : (k : ℝ) * (((k : ℝ) + 1) / k - 1) = 1 := by field_simp; ring
  nlinarith

private lemma S30_ge (n : ℕ) (hn : 1 ≤ n) :
    27.6 * (n : ℝ) - 1 - 3 * Real.log (16 * (n : ℝ)) ≤ S30 n := by
  unfold S30
  have hnpos : (0 : ℝ) < n := by positivity
  have h30 := log_factorial_ge (30 * n) (by omega)
  have h1 := log_factorial_ge n hn
  have h15 := log_factorial_le (15 * n)
  have h10 := log_factorial_le (10 * n)
  have h6 := log_factorial_le (6 * n)
  have hb15 := mul_log_add_one_le (15 * n) (by omega)
  have hb10 := mul_log_add_one_le (10 * n) (by omega)
  have hb6 := mul_log_add_one_le (6 * n) (by omega)
  have hl15 : Real.log ((15 * n : ℕ) + 1 : ℝ) ≤ Real.log (16 * (n : ℝ)) := by
    apply Real.log_le_log (by positivity); push_cast; linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
  have hl10 : Real.log ((10 * n : ℕ) + 1 : ℝ) ≤ Real.log (16 * (n : ℝ)) := by
    apply Real.log_le_log (by positivity); push_cast; linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
  have hl6 : Real.log ((6 * n : ℕ) + 1 : ℝ) ≤ Real.log (16 * (n : ℝ)) := by
    apply Real.log_le_log (by positivity); push_cast; linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
  have hsplit : ∀ c : ℕ, (0 : ℝ) < c → Real.log ((c * n : ℕ) : ℝ) = Real.log c + Real.log n := by
    intro c hc; rw [Nat.cast_mul, Real.log_mul hc.ne' hnpos.ne']
  have hs30 := hsplit 30 (by norm_num)
  have hs15 := hsplit 15 (by norm_num)
  have hs10 := hsplit 10 (by norm_num)
  have hs6 := hsplit 6 (by norm_num)
  have hA := A30_bounds.1
  push_cast at h30 h1 h15 h10 h6 hb15 hb10 hb6 hl15 hl10 hl6 hs30 hs15 hs10 hs6
  nlinarith

private lemma S30_le (n : ℕ) (hn : 1 ≤ n) :
    S30 n ≤ 27.7 * (n : ℝ) + 2 * Real.log (31 * (n : ℝ)) := by
  unfold S30
  have hnpos : (0 : ℝ) < n := by positivity
  have h30 := log_factorial_le (30 * n)
  have h1 := log_factorial_le n
  have h15 := log_factorial_ge (15 * n) (by omega)
  have h10 := log_factorial_ge (10 * n) (by omega)
  have h6 := log_factorial_ge (6 * n) (by omega)
  have hb30 := mul_log_add_one_le (30 * n) (by omega)
  have hb1 := mul_log_add_one_le n hn
  have hl30 : Real.log ((30 * n : ℕ) + 1 : ℝ) ≤ Real.log (31 * (n : ℝ)) := by
    apply Real.log_le_log (by positivity); push_cast; linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
  have hl1 : Real.log ((n : ℝ) + 1) ≤ Real.log (31 * (n : ℝ)) := by
    apply Real.log_le_log (by positivity); linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
  have hsplit : ∀ c : ℕ, (0 : ℝ) < c → Real.log ((c * n : ℕ) : ℝ) = Real.log c + Real.log n := by
    intro c hc; rw [Nat.cast_mul, Real.log_mul hc.ne' hnpos.ne']
  have hs30 := hsplit 30 (by norm_num)
  have hs15 := hsplit 15 (by norm_num)
  have hs10 := hsplit 10 (by norm_num)
  have hs6 := hsplit 6 (by norm_num)
  have hA := A30_bounds.2
  push_cast at h30 h1 h15 h10 h6 hb30 hb1 hl30 hl1 hs30 hs15 hs10 hs6
  nlinarith

private lemma log_two_lt_07 : Real.log 2 < (0.7 : ℝ) := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have he : (2718 / 1000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hpow : (2 : ℝ) ^ (10 : ℕ) < Real.exp (0.7 : ℝ) ^ (10 : ℕ) := by
    rw [← Real.exp_nat_mul]
    have h7 : (10 : ℕ) * (0.7 : ℝ) = ((7 : ℕ) : ℝ) * 1 := by norm_num
    rw [h7, Real.exp_nat_mul]
    calc (2 : ℝ) ^ 10 < (2718 / 1000 : ℝ) ^ 7 := by norm_num
      _ < Real.exp 1 ^ 7 := by gcongr
  exact lt_of_pow_lt_pow_left₀ 10 (by positivity) hpow

private lemma log_two_gt_9_div_13 : (9 / 13 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have he : Real.exp 1 < (27183 / 10000 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpow : Real.exp (9 / 13 : ℝ) ^ (13 : ℕ) < (2 : ℝ) ^ (13 : ℕ) := by
    rw [← Real.exp_nat_mul]
    have h9 : (13 : ℕ) * (9 / 13 : ℝ) = ((9 : ℕ) : ℝ) * 1 := by norm_num
    rw [h9, Real.exp_nat_mul]
    calc Real.exp 1 ^ 9 < (27183 / 10000 : ℝ) ^ 9 := by gcongr
      _ < (2 : ℝ) ^ 13 := by norm_num
  exact lt_of_pow_lt_pow_left₀ 13 (by positivity) hpow

/-! Fast structurally recursive kernel primitives (pure `Nat.rec` + `Nat.ble`/`Nat.beq`). -/

private def log2Aux : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | f + 1, n, acc => if Nat.ble n 1 then acc else log2Aux f (n / 2) (acc + 1)

private def log2F (n : ℕ) : ℕ := log2Aux 120 n 0

private lemma two_pow_log2Aux_le : ∀ f n acc, 1 ≤ n →
    2 ^ log2Aux f n acc ≤ 2 ^ acc * n := by
  intro f
  induction f with
  | zero =>
    intro n acc hn
    simp only [log2Aux]
    exact Nat.le_mul_of_pos_right _ (by omega)
  | succ f ih =>
    intro n acc hn
    unfold log2Aux
    by_cases h1 : n ≤ 1
    · have hb : Nat.ble n 1 = true := Nat.ble_eq.mpr h1
      simp only [hb, ↓reduceIte]
      exact Nat.le_mul_of_pos_right _ (by omega)
    · have hb : Nat.ble n 1 = false := by
        cases h : Nat.ble n 1
        · rfl
        · exact absurd (Nat.ble_eq.mp h) h1
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have hdiv : 1 ≤ n / 2 := by omega
      have hih := ih (n / 2) (acc + 1) hdiv
      have hmul : 2 ^ (acc + 1) * (n / 2) ≤ 2 ^ acc * n := by
        rw [pow_succ, mul_assoc]
        exact Nat.mul_le_mul_left _ (by omega)
      exact le_trans hih hmul

private lemma two_pow_log2F_le {n : ℕ} (hn : 1 ≤ n) : 2 ^ log2F n ≤ n := by
  simpa [log2F] using two_pow_log2Aux_le 120 n 0 hn

private lemma lt_two_pow_log2Aux_succ : ∀ f n acc, n < 2 ^ (f + 1) →
    2 ^ acc * (n + 1) ≤ 2 ^ (log2Aux f n acc + 1) := by
  intro f
  induction f with
  | zero =>
    intro n acc hn
    simp only [log2Aux, pow_succ]
    have hle : n + 1 ≤ 2 := by omega
    exact Nat.mul_le_mul_left _ hle
  | succ f ih =>
    intro n acc hn
    unfold log2Aux
    by_cases h1 : n ≤ 1
    · have hb : Nat.ble n 1 = true := Nat.ble_eq.mpr h1
      simp only [hb, ↓reduceIte, pow_succ]
      exact Nat.mul_le_mul_left _ (by omega)
    · have hb : Nat.ble n 1 = false := by
        cases h : Nat.ble n 1
        · rfl
        · exact absurd (Nat.ble_eq.mp h) h1
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have hdiv : n / 2 < 2 ^ (f + 1) := by
        rw [pow_succ] at hn
        omega
      have hih := ih (n / 2) (acc + 1) hdiv
      have hmul : 2 ^ acc * (n + 1) ≤ 2 ^ (acc + 1) * (n / 2 + 1) := by
        rw [pow_succ, mul_assoc]
        exact Nat.mul_le_mul_left _ (by omega)
      exact le_trans hmul hih

private lemma lt_two_pow_log2F_succ {n : ℕ} (hn : n < 2 ^ 121) :
    n < 2 ^ (log2F n + 1) := by
  have h := lt_two_pow_log2Aux_succ 120 n 0 hn
  simp only [pow_zero, one_mul] at h
  exact Nat.lt_of_succ_le h

private def isPrimeAux : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f + 1, n, d =>
    if Nat.ble (n + 1) (d * d) then true
    else if Nat.beq (n % d) 0 then false
    else isPrimeAux f n (d + 2)

private def isPrimeF (n : ℕ) : Bool :=
  if Nat.ble n 1 then false
  else if Nat.beq n 2 then true
  else if Nat.beq (n % 2) 0 then false
  else isPrimeAux n n 3

private lemma isPrimeAux_iff : ∀ f n d,
    2 ≤ n → 3 ≤ d → Odd d → n ≤ d + 2 * f →
    (∀ q, q.Prime → q < d → ¬ q ∣ n) →
    (isPrimeAux f n d = true ↔ n.Prime) := by
  intro f
  induction f with
  | zero =>
    intro n d hn hd _ hbd hnodvd
    simp only [isPrimeAux, true_iff]
    by_contra hcomp
    have hmf := Nat.minFac_prime (by omega : n ≠ 1)
    have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hcomp
    have hlt : n.minFac < d := by nlinarith [hmf.two_le]
    exact hnodvd n.minFac hmf hlt (Nat.minFac_dvd n)
  | succ f ih =>
    intro n d hn hd hodd hbd hnodvd
    unfold isPrimeAux
    by_cases hgt : n + 1 ≤ d * d
    · have hb : Nat.ble (n + 1) (d * d) = true := Nat.ble_eq.mpr hgt
      simp only [hb, ↓reduceIte, true_iff]
      by_contra hcomp
      have hmf := Nat.minFac_prime (by omega : n ≠ 1)
      have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hcomp
      have hlt : n.minFac < d := by nlinarith [hmf.two_le]
      exact hnodvd n.minFac hmf hlt (Nat.minFac_dvd n)
    · have hb : Nat.ble (n + 1) (d * d) = false := by
        cases h : Nat.ble (n + 1) (d * d)
        · rfl
        · exact absurd (Nat.ble_eq.mp h) hgt
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      by_cases hdvd : n % d = 0
      · have hq : Nat.beq (n % d) 0 = true := Nat.beq_eq.mpr hdvd
        simp only [hq, ↓reduceIte, Bool.false_eq_true, false_iff]
        intro hnp
        have hdd : d ∣ n := Nat.dvd_of_mod_eq_zero hdvd
        rcases (Nat.dvd_prime hnp).mp hdd with hd1 | hdn
        · omega
        · nlinarith
      · have hq : Nat.beq (n % d) 0 = false := by
          cases h : Nat.beq (n % d) 0
          · rfl
          · exact absurd (Nat.beq_eq.mp h) hdvd
        simp only [hq, Bool.false_eq_true, ↓reduceIte]
        apply ih n (d + 2) hn (by omega) (by obtain ⟨k, rfl⟩ := hodd; exact ⟨k + 1, by omega⟩) (by omega)
        intro q hqp hqlt hqdn
        by_cases hq_lt : q < d
        · exact hnodvd q hqp hq_lt hqdn
        · by_cases hq_eq : q = d
          · rw [hq_eq] at hqdn; exact hdvd (Nat.mod_eq_zero_of_dvd hqdn)
          · have hq_d1 : q = d + 1 := by omega
            obtain ⟨k, rfl⟩ := hodd
            have h2q : 2 ∣ q := ⟨k + 1, by omega⟩
            rcases (Nat.dvd_prime hqp).mp h2q with h21 | h2e
            · omega
            · omega

private lemma isPrimeF_iff (n : ℕ) : isPrimeF n = true ↔ n.Prime := by
  unfold isPrimeF
  by_cases h1 : n ≤ 1
  · have hb : Nat.ble n 1 = true := Nat.ble_eq.mpr h1
    simp only [hb, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro hp; have := hp.two_le; omega
  · have hb : Nat.ble n 1 = false := by
      cases h : Nat.ble n 1
      · rfl
      · exact absurd (Nat.ble_eq.mp h) h1
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : n = 2
    · subst h2; simp [Nat.prime_two]
    · have hq2 : Nat.beq n 2 = false := by
        cases h : Nat.beq n 2
        · rfl
        · exact absurd (Nat.beq_eq.mp h) h2
      simp only [hq2, Bool.false_eq_true, ↓reduceIte]
      by_cases hev : n % 2 = 0
      · have hqe : Nat.beq (n % 2) 0 = true := Nat.beq_eq.mpr hev
        simp only [hqe, ↓reduceIte, Bool.false_eq_true, false_iff]
        intro hp
        rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hev) with h | h <;> omega
      · have hqe : Nat.beq (n % 2) 0 = false := by
          cases h : Nat.beq (n % 2) 0
          · rfl
          · exact absurd (Nat.beq_eq.mp h) hev
        simp only [hqe, Bool.false_eq_true, ↓reduceIte]
        apply isPrimeAux_iff n n 3 (by omega) (le_refl 3) ⟨1, by omega⟩ (by omega)
        intro q hqp hqlt hqdn
        have hq2' : q = 2 := by have := hqp.two_le; omega
        rw [hq2'] at hqdn
        exact hev (Nat.mod_eq_zero_of_dvd hqdn)

private def minFacAux : ℕ → ℕ → ℕ → ℕ
  | 0, n, _ => n
  | f + 1, n, d =>
    if Nat.ble (n + 1) (d * d) then n
    else if Nat.beq (n % d) 0 then d
    else minFacAux f n (d + 2)

private def minFacF (n : ℕ) : ℕ :=
  if Nat.ble n 1 then n
  else if Nat.beq (n % 2) 0 then 2
  else minFacAux n n 3

private lemma minFacAux_eq : ∀ f n d,
    2 ≤ n → 3 ≤ d → Odd d → n ≤ d + 2 * f →
    (∀ q, q.Prime → q < d → ¬ q ∣ n) →
    minFacAux f n d = n.minFac := by
  intro f
  induction f with
  | zero =>
    intro n d hn hd _ hbd hnodvd
    simp only [minFacAux]
    have hnp : n.Prime := by
      by_contra hcomp
      have hmf := Nat.minFac_prime (by omega : n ≠ 1)
      have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hcomp
      have hlt : n.minFac < d := by nlinarith [hmf.two_le]
      exact hnodvd n.minFac hmf hlt (Nat.minFac_dvd n)
    exact hnp.minFac_eq.symm
  | succ f ih =>
    intro n d hn hd hodd hbd hnodvd
    unfold minFacAux
    by_cases hgt : n + 1 ≤ d * d
    · have hb : Nat.ble (n + 1) (d * d) = true := Nat.ble_eq.mpr hgt
      simp only [hb, ↓reduceIte]
      have hnp : n.Prime := by
        by_contra hcomp
        have hmf := Nat.minFac_prime (by omega : n ≠ 1)
        have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hcomp
        have hlt : n.minFac < d := by nlinarith [hmf.two_le]
        exact hnodvd n.minFac hmf hlt (Nat.minFac_dvd n)
      exact hnp.minFac_eq.symm
    · have hb : Nat.ble (n + 1) (d * d) = false := by
        cases h : Nat.ble (n + 1) (d * d)
        · rfl
        · exact absurd (Nat.ble_eq.mp h) hgt
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      by_cases hdvd : n % d = 0
      · have hq : Nat.beq (n % d) 0 = true := Nat.beq_eq.mpr hdvd
        simp only [hq, ↓reduceIte]
        have hdd : d ∣ n := Nat.dvd_of_mod_eq_zero hdvd
        have hmf := Nat.minFac_prime (by omega : n ≠ 1)
        apply le_antisymm
        · by_contra hlt; push Not at hlt
          exact hnodvd n.minFac hmf hlt (Nat.minFac_dvd n)
        · exact Nat.minFac_le_of_dvd (by omega) hdd
      · have hq : Nat.beq (n % d) 0 = false := by
          cases h : Nat.beq (n % d) 0
          · rfl
          · exact absurd (Nat.beq_eq.mp h) hdvd
        simp only [hq, Bool.false_eq_true, ↓reduceIte]
        apply ih n (d + 2) hn (by omega) (by obtain ⟨k, rfl⟩ := hodd; exact ⟨k + 1, by omega⟩) (by omega)
        intro q hqp hqlt hqdn
        by_cases hq_lt : q < d
        · exact hnodvd q hqp hq_lt hqdn
        · by_cases hq_eq : q = d
          · rw [hq_eq] at hqdn; exact hdvd (Nat.mod_eq_zero_of_dvd hqdn)
          · have hq_d1 : q = d + 1 := by omega
            obtain ⟨k, rfl⟩ := hodd
            have h2q : 2 ∣ q := ⟨k + 1, by omega⟩
            rcases (Nat.dvd_prime hqp).mp h2q with h21 | h2e <;> omega

private lemma minFacF_eq {n : ℕ} (hn : 2 ≤ n) : minFacF n = n.minFac := by
  unfold minFacF
  have hb : Nat.ble n 1 = false := by
    cases h : Nat.ble n 1
    · rfl
    · have := Nat.ble_eq.mp h; omega
  simp only [hb, Bool.false_eq_true, ↓reduceIte]
  by_cases hev : n % 2 = 0
  · have hqe : Nat.beq (n % 2) 0 = true := Nat.beq_eq.mpr hev
    simp only [hqe, ↓reduceIte]
    have hmf := Nat.minFac_prime (by omega : n ≠ 1)
    exact le_antisymm hmf.two_le (Nat.minFac_le_of_dvd (le_refl 2) (Nat.dvd_of_mod_eq_zero hev))
  · have hqe : Nat.beq (n % 2) 0 = false := by
      cases h : Nat.beq (n % 2) 0
      · rfl
      · exact absurd (Nat.beq_eq.mp h) hev
    simp only [hqe, Bool.false_eq_true, ↓reduceIte]
    apply minFacAux_eq n n 3 hn (le_refl 3) ⟨1, by omega⟩ (by omega)
    intro q hqp hqlt hqdn
    have hq2' : q = 2 := by have := hqp.two_le; omega
    rw [hq2'] at hqdn
    exact hev (Nat.mod_eq_zero_of_dvd hqdn)

private def isPowOf : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, p, n =>
    if Nat.beq n 1 then true
    else if Nat.beq (n % p) 0 then isPowOf f p (n / p)
    else false

private lemma isPowOf_pow : ∀ e f p, 2 ≤ p → e ≤ f → isPowOf (f + 1) p (p ^ e) = true := by
  intro e
  induction e with
  | zero => intro f p _ _; simp [isPowOf]
  | succ k ih =>
    intro f p hp hkf
    cases f with
    | zero => omega
    | succ f' =>
      unfold isPowOf
      have hge2 : 2 ≤ p ^ (k + 1) := by
        calc 2 ≤ p := hp
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hne1 : Nat.beq (p ^ (k + 1)) 1 = false := by
        cases h : Nat.beq (p ^ (k + 1)) 1
        · rfl
        · have := Nat.beq_eq.mp h; omega
      have hmod : Nat.beq (p ^ (k + 1) % p) 0 = true := by
        rw [Nat.beq_eq, pow_succ, Nat.mul_mod_left]
      have hdiv : p ^ (k + 1) / p = p ^ k := by
        rw [pow_succ, Nat.mul_div_cancel _ (by omega)]
      simp only [hne1, Bool.false_eq_true, ↓reduceIte, hmod, hdiv]
      exact ih f' p hp (by omega)

private def countPrimesF : ℕ → ℕ
  | 0 => 0
  | n + 1 => countPrimesF n + if isPrimeF n then 1 else 0

private lemma countPrimesF_eq (n : ℕ) : countPrimesF n = Nat.count Nat.Prime n := by
  induction n with
  | zero => simp [countPrimesF]
  | succ k ih =>
    simp only [countPrimesF, Nat.count_succ, ih]
    by_cases hp : k.Prime
    · simp [(isPrimeF_iff k).mpr hp, hp]
    · have hf : isPrimeF k = false := by
        cases h : isPrimeF k
        · rfl
        · exact absurd ((isPrimeF_iff k).mp h) hp
      simp [hf, hp]

/-! Fast computable check that `10 * ψ m ≤ 16 * m * log 2 ≤ 11.5 * m` for `m ≤ 1440`. -/
private def ppLog2F (n : ℕ) : ℕ :=
  if Nat.ble n 1 then 0 else
    let p := minFacF n
    if isPowOf 15 p n then log2F (p ^ 10) + 1 else 0

private lemma vonMangoldt_le_ppLog2 {n : ℕ} (hn : n ≤ 1440) :
    10 * ArithmeticFunction.vonMangoldt n ≤ (ppLog2F n : ℝ) * Real.log 2 := by
  by_cases hpp : IsPrimePow n
  · rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, e, hp, he, rfl⟩ := hpp
    have hn2 : 2 ≤ p ^ e := by
      have : 2 ≤ p := hp.two_le
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ p ^ 1 := Nat.pow_le_pow_left this 1
        _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
    have hb : Nat.ble (p ^ e) 1 = false := by
      cases h : Nat.ble (p ^ e) 1
      · rfl
      · have := Nat.ble_eq.mp h; omega
    have hmf : minFacF (p ^ e) = p := by
      rw [minFacF_eq hn2]
      have hmfp := Nat.minFac_prime (by omega : p ^ e ≠ 1)
      have hdvd : (p ^ e).minFac ∣ p := hmfp.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ e))
      exact ((Nat.dvd_prime hp).mp hdvd).resolve_left hmfp.ne_one
    have he14 : e ≤ 14 := by
      by_contra hgt; push Not at hgt
      have : 2 ^ 15 ≤ p ^ e := le_trans (Nat.pow_le_pow_left hp.two_le 15) (Nat.pow_le_pow_right hp.pos (by omega))
      omega
    have hpow_ok : isPowOf 15 p (p ^ e) = true := isPowOf_pow e 14 p hp.two_le he14
    have hpp_eq : ppLog2F (p ^ e) = log2F (p ^ 10) + 1 := by
      unfold ppLog2F
      simp only [hb, Bool.false_eq_true, ↓reduceIte, hmf, hpow_ok]
    rw [hpp_eq, ArithmeticFunction.vonMangoldt_apply_pow (by omega),
      ArithmeticFunction.vonMangoldt_apply_prime hp]
    have hp_lt : p ^ 10 < 2 ^ 121 := by
      have hp_le : p ≤ 1440 := by
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
          _ ≤ 1440 := hn
      calc p ^ 10 ≤ 1440 ^ 10 := Nat.pow_le_pow_left hp_le 10
        _ < 2 ^ 121 := by norm_num
    have hlt : p ^ 10 < 2 ^ (log2F (p ^ 10) + 1) := lt_two_pow_log2F_succ hp_lt
    have hlog_le : Real.log ((p ^ 10 : ℕ) : ℝ) ≤ Real.log ((2 ^ (log2F (p ^ 10) + 1) : ℕ) : ℝ) := by
      apply Real.log_le_log (by exact_mod_cast pow_pos hp.pos 10)
      exact_mod_cast hlt.le
    rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow, Nat.cast_ofNat] at hlog_le
    push_cast at hlog_le ⊢
    linarith
  · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp, mul_zero]
    positivity

private def checkPsiF : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | steps + 1, k, acc =>
    let nxt := k + 1
    let acc' := acc + ppLog2F nxt
    if Nat.ble acc' (16 * nxt) then checkPsiF steps nxt acc' else false

private lemma checkPsiF_sound : ∀ steps k acc,
    acc = ∑ n ∈ Finset.Ioc 0 k, ppLog2F n →
    checkPsiF steps k acc = true →
    ∀ m, k < m → m ≤ k + steps → (∑ n ∈ Finset.Ioc 0 m, ppLog2F n) ≤ 16 * m := by
  intro steps
  induction steps with
  | zero => intro k _ _ _ m h1 h2; omega
  | succ s ih =>
    intro k acc hacc hchk m hm1 hm2
    unfold checkPsiF at hchk
    dsimp only at hchk
    have hacc' : acc + ppLog2F (k + 1) = ∑ n ∈ Finset.Ioc 0 (k + 1), ppLog2F n := by
      rw [hacc, Finset.sum_Ioc_succ_top (Nat.zero_le k)]
    by_cases hok : acc + ppLog2F (k + 1) ≤ 16 * (k + 1)
    · have hb : Nat.ble (acc + ppLog2F (k + 1)) (16 * (k + 1)) = true := Nat.ble_eq.mpr hok
      simp only [hb, ↓reduceIte] at hchk
      by_cases hm : m = k + 1
      · subst hm; rw [← hacc']; exact hok
      · exact ih (k + 1) _ hacc' hchk m (by omega) (by omega)
    · have hb : Nat.ble (acc + ppLog2F (k + 1)) (16 * (k + 1)) = false := by
        cases h : Nat.ble (acc + ppLog2F (k + 1)) (16 * (k + 1))
        · rfl
        · exact absurd (Nat.ble_eq.mp h) hok
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at hchk

private lemma checkPsiF_1440 : checkPsiF 1440 0 0 = true := by decide +kernel

private lemma psi_nat_le_115 (m : ℕ) : Chebyshev.psi m ≤ 1.15 * (m : ℝ) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m ≤ 1440
    · cases m with
      | zero => simp [Chebyshev.psi]
      | succ k =>
        have hsum : (∑ n ∈ Finset.Ioc 0 (k + 1), ppLog2F n) ≤ 16 * (k + 1) := by
          have h0 : (0 : ℕ) = ∑ n ∈ Finset.Ioc 0 0, ppLog2F n := by simp
          exact checkPsiF_sound 1440 0 0 h0 checkPsiF_1440 (k + 1) (by omega) hm
        have h10 : 10 * Chebyshev.psi (k + 1 : ℕ) ≤
            ((∑ n ∈ Finset.Ioc 0 (k + 1), ppLog2F n : ℕ) : ℝ) * Real.log 2 := by
          rw [Chebyshev.psi, Nat.floor_natCast, Finset.mul_sum, Nat.cast_sum, Finset.sum_mul]
          exact Finset.sum_le_sum fun n hn =>
            vonMangoldt_le_ppLog2 (le_trans (Finset.mem_Ioc.mp hn).2 hm)
        have hsum_r : ((∑ n ∈ Finset.Ioc 0 (k + 1), ppLog2F n : ℕ) : ℝ) ≤ 16 * ((k + 1 : ℕ) : ℝ) := by
          exact_mod_cast hsum
        have hlog2 : Real.log 2 < 0.7 := log_two_lt_07
        have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        nlinarith
    · push Not at hm
      set n := m / 30 + 1
      have hn48 : 48 ≤ n := by omega
      have hm_le : m ≤ 30 * n := by omega
      have hm_ge : 30 * (n - 1) ≤ m := by omega
      have h5n_lt : 5 * n < m := by omega
      have hpsi_mono : Chebyshev.psi m ≤ Chebyshev.psi (30 * n : ℕ) :=
        Chebyshev.psi_mono (by exact_mod_cast hm_le)
      have hsub := psi_sub_psi_le_S30 n
      have hS := S30_le n (by omega)
      have hih := ih (5 * n) h5n_lt
      -- Bound log(31 * n) <= n / 50 - 1 + 11 * 0.7 = n / 50 + 6.7!
      have hlog31 : Real.log (31 * (n : ℝ)) ≤ (n : ℝ) / 50 + 6.7 := by
        have hpos : (0 : ℝ) < 31 * (n : ℝ) / 1550 := by positivity
        have hle := Real.log_le_sub_one_of_pos hpos
        rw [Real.log_div (by positivity) (by norm_num)] at hle
        have h1550 : Real.log (1550 : ℝ) ≤ 11 * 0.7 := by
          calc Real.log (1550 : ℝ) ≤ Real.log ((2 : ℝ) ^ (11 : ℕ)) := by
                apply Real.log_le_log (by norm_num); norm_num
            _ = 11 * Real.log 2 := by rw [Real.log_pow]; norm_num
            _ ≤ 11 * 0.7 := by linarith [log_two_lt_07]
        linarith
      have hm_real : (30 * (n : ℝ) - 30) ≤ (m : ℝ) := by
        have : 30 * (n - 1) ≤ m := by omega
        have hcast : ((30 * (n - 1) : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
        rw [Nat.cast_mul, Nat.cast_sub (by omega)] at hcast
        push_cast at hcast
        linarith
      have hn_real : (48 : ℝ) ≤ n := by exact_mod_cast hn48
      push_cast at hih hS hsub hpsi_mono
      linarith

private lemma psi_le_115 {x : ℝ} (hx : 0 ≤ x) : Chebyshev.psi x ≤ 1.15 * x := by
  rw [Chebyshev.psi_eq_psi_coe_floor]
  calc Chebyshev.psi ⌊x⌋₊ ≤ 1.15 * (⌊x⌋₊ : ℝ) := psi_nat_le_115 ⌊x⌋₊
    _ ≤ 1.15 * x := by nlinarith [Nat.floor_le hx]

private lemma theta_le_115 {x : ℝ} (hx : 0 ≤ x) : Chebyshev.theta x ≤ 1.15 * x :=
  le_trans (Chebyshev.theta_le_psi x) (psi_le_115 hx)

/-! Lower bound on `θ x` for `x ≥ 1300` and `x ≥ 2000`. -/

private lemma rpow_inv_le_div {x c : ℝ} {k : ℕ} (hk : 1 ≤ k) (hx : 0 ≤ x) (hc : 0 < c)
    (hpow : c ^ k ≤ x ^ (k - 1)) : x ^ ((k : ℝ)⁻¹) ≤ x / c := by
  have hkpos : (0 : ℝ) < k := by positivity
  have hle : (x ^ ((k : ℝ)⁻¹)) ^ k ≤ (x / c) ^ k := by
    rw [← Real.rpow_natCast (x ^ ((k : ℝ)⁻¹)), ← Real.rpow_mul hx, inv_mul_cancel₀ hkpos.ne',
      Real.rpow_one, div_pow, le_div_iff₀ (pow_pos hc k)]
    have hsplit : x ^ k = x * x ^ (k - 1) := by
      cases k with
      | zero => omega
      | succ j => simp [pow_succ']
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left hpow hx
  exact le_of_pow_le_pow_left₀ (by omega) (div_nonneg hx hc.le) hle

private lemma theta_ge_general {x : ℝ} (hx : 30 ≤ x) :
    0.92 * x - 28.6 - 3 * Real.log x -
      1.15 * (x ^ (2 : ℝ)⁻¹ + x ^ (3 : ℝ)⁻¹ + x ^ (5 : ℝ)⁻¹) ≤ Chebyshev.theta x := by
  have hx0 : 0 ≤ x := by linarith
  set n := ⌊x / 30⌋₊
  have hn1 : 1 ≤ n := (Nat.le_floor_iff (by positivity)).mpr (by linarith)
  have h30n_le : (30 * n : ℝ) ≤ x := by
    have : (n : ℝ) ≤ x / 30 := Nat.floor_le (by positivity)
    linarith
  have hx_lt : x < 30 * ((n : ℝ) + 1) := by
    have : x / 30 < (n : ℝ) + 1 := Nat.lt_floor_add_one (x / 30)
    linarith
  have hpsi_ge : S30 n ≤ Chebyshev.psi x := by
    calc S30 n ≤ Chebyshev.psi (30 * n : ℕ) := S30_le_psi n
      _ ≤ Chebyshev.psi x := Chebyshev.psi_mono (by push_cast; exact h30n_le)
  have hS := S30_ge n hn1
  have hlog_le : Real.log (16 * (n : ℝ)) ≤ Real.log x := by
    apply Real.log_le_log (by positivity)
    linarith
  have hdiff := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  have hp2 := psi_le_115 (x := x ^ (2 : ℝ)⁻¹) (by positivity)
  have hp3 := psi_le_115 (x := x ^ (3 : ℝ)⁻¹) (by positivity)
  have hp5 := psi_le_115 (x := x ^ (5 : ℝ)⁻¹) (by positivity)
  linarith

private lemma theta_ge_083_large {x : ℝ} (hx : 1300 ≤ x) :
    0.83 * x ≤ Chebyshev.theta x := by
  have hgen := theta_ge_general (by linarith : 30 ≤ x)
  have hx0 : 0 ≤ x := by linarith
  have h2 : x ^ (2 : ℝ)⁻¹ ≤ x / 36 := by
    have := rpow_inv_le_div (x := x) (c := 36) (k := 2) (by norm_num) hx0 (by norm_num) (by norm_num; linarith)
    simpa using this
  have h3 : x ^ (3 : ℝ)⁻¹ ≤ x / 110 := by
    have := rpow_inv_le_div (x := x) (c := 110) (k := 3) (by norm_num) hx0 (by norm_num) (by norm_num; nlinarith)
    simpa using this
  have h5 : x ^ (5 : ℝ)⁻¹ ≤ x / 250 := by
    have hpow : (250 : ℝ) ^ 5 ≤ x ^ 4 := by
      calc (250 : ℝ) ^ 5 ≤ (1300 : ℝ) ^ 4 := by norm_num
        _ ≤ x ^ 4 := by gcongr
    have := rpow_inv_le_div (x := x) (c := 250) (k := 5) (by norm_num) hx0 (by norm_num) hpow
    simpa using this
  have hlog : Real.log x ≤ x / 1300 + 6.7 := by
    have hle := Real.log_le_sub_one_of_pos (show (0 : ℝ) < x / 1300 by positivity)
    rw [Real.log_div (by positivity) (by norm_num)] at hle
    have h1300 : Real.log (1300 : ℝ) ≤ 11 * 0.7 := by
      calc Real.log (1300 : ℝ) ≤ Real.log ((2 : ℝ) ^ (11 : ℕ)) := by
            apply Real.log_le_log (by norm_num); norm_num
        _ = 11 * Real.log 2 := by rw [Real.log_pow]; norm_num
        _ ≤ 11 * 0.7 := by linarith [log_two_lt_07]
    linarith
  linarith

private lemma theta_ge_0855_large {x : ℝ} (hx : 2000 ≤ x) :
    0.855 * x ≤ Chebyshev.theta x := by
  have hgen := theta_ge_general (by linarith : 30 ≤ x)
  have hx0 : 0 ≤ x := by linarith
  have h2 : x ^ (2 : ℝ)⁻¹ ≤ x / 44 := by
    have := rpow_inv_le_div (x := x) (c := 44) (k := 2) (by norm_num) hx0 (by norm_num) (by norm_num; linarith)
    simpa using this
  have h3 : x ^ (3 : ℝ)⁻¹ ≤ x / 150 := by
    have := rpow_inv_le_div (x := x) (c := 150) (k := 3) (by norm_num) hx0 (by norm_num) (by norm_num; nlinarith)
    simpa using this
  have h5 : x ^ (5 : ℝ)⁻¹ ≤ x / 400 := by
    have hpow : (400 : ℝ) ^ 5 ≤ x ^ 4 := by
      calc (400 : ℝ) ^ 5 ≤ (2000 : ℝ) ^ 4 := by norm_num
        _ ≤ x ^ 4 := by gcongr
    have := rpow_inv_le_div (x := x) (c := 400) (k := 5) (by norm_num) hx0 (by norm_num) hpow
    simpa using this
  have hlog : Real.log x ≤ x / 2000 + 6.7 := by
    have hle := Real.log_le_sub_one_of_pos (show (0 : ℝ) < x / 2000 by positivity)
    rw [Real.log_div (by positivity) (by norm_num)] at hle
    have h2000 : Real.log (2000 : ℝ) ≤ 11 * 0.7 := by
      calc Real.log (2000 : ℝ) ≤ Real.log ((2 : ℝ) ^ (11 : ℕ)) := by
            apply Real.log_le_log (by norm_num); norm_num
        _ = 11 * Real.log 2 := by rw [Real.log_pow]; norm_num
        _ ≤ 11 * 0.7 := by linarith [log_two_lt_07]
    linarith
  linarith

/-! Fast computable check that `12 * m ≤ ∑_{p ≤ m, p prime} log2F (p ^ 10)` for `127 ≤ m ≤ 1300`. -/
private def checkThetaF : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | steps + 1, k, acc =>
    let nxt := k + 1
    let acc' := if isPrimeF nxt then acc + log2F (nxt ^ 10) else acc
    if Nat.ble 127 nxt then
      if Nat.ble (12 * nxt) acc' then checkThetaF steps nxt acc' else false
    else checkThetaF steps nxt acc'

private lemma sum_log2F_prime_step (k : ℕ) :
    (∑ p ∈ (Finset.range (k + 1 + 1)).filter Nat.Prime, log2F (p ^ 10)) =
      (∑ p ∈ (Finset.range (k + 1)).filter Nat.Prime, log2F (p ^ 10)) +
        if Nat.Prime (k + 1) then log2F ((k + 1) ^ 10) else 0 := by
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with hp
  · rw [Finset.sum_insert (by simp), add_comm]
  · simp

private lemma checkThetaF_sound : ∀ steps k acc,
    acc = ∑ p ∈ (Finset.range (k + 1)).filter Nat.Prime, log2F (p ^ 10) →
    checkThetaF steps k acc = true →
    ∀ m, k < m → m ≤ k + steps → 127 ≤ m →
      12 * m ≤ ∑ p ∈ (Finset.range (m + 1)).filter Nat.Prime, log2F (p ^ 10) := by
  intro steps
  induction steps with
  | zero => intro k _ _ _ m h1 h2 _; omega
  | succ s ih =>
    intro k acc hacc hchk m hm1 hm2 hm127
    unfold checkThetaF at hchk
    dsimp only at hchk
    have hacc' : (if isPrimeF (k + 1) then acc + log2F ((k + 1) ^ 10) else acc) =
        ∑ p ∈ (Finset.range (k + 1 + 1)).filter Nat.Prime, log2F (p ^ 10) := by
      rw [sum_log2F_prime_step, ← hacc]
      by_cases hp : Nat.Prime (k + 1)
      · simp [(isPrimeF_iff (k + 1)).mpr hp, hp]
      · have hf : isPrimeF (k + 1) = false := by
          cases h : isPrimeF (k + 1)
          · rfl
          · exact absurd ((isPrimeF_iff (k + 1)).mp h) hp
        simp [hf, hp]
    set acc' := if isPrimeF (k + 1) then acc + log2F ((k + 1) ^ 10) else acc
    by_cases h127 : 127 ≤ k + 1
    · have hb1 : Nat.ble 127 (k + 1) = true := Nat.ble_eq.mpr h127
      simp only [hb1, ↓reduceIte] at hchk
      by_cases hok : 12 * (k + 1) ≤ acc'
      · have hb2 : Nat.ble (12 * (k + 1)) acc' = true := Nat.ble_eq.mpr hok
        simp only [hb2, ↓reduceIte] at hchk
        by_cases hm : m = k + 1
        · subst hm; rw [← hacc']; exact hok
        · exact ih (k + 1) acc' hacc' hchk m (by omega) (by omega) hm127
      · have hb2 : Nat.ble (12 * (k + 1)) acc' = false := by
          cases h : Nat.ble (12 * (k + 1)) acc'
          · rfl
          · exact absurd (Nat.ble_eq.mp h) hok
        simp only [hb2, Bool.false_eq_true, ↓reduceIte] at hchk
    · have hb1 : Nat.ble 127 (k + 1) = false := by
        cases h : Nat.ble 127 (k + 1)
        · rfl
        · exact absurd (Nat.ble_eq.mp h) h127
      simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hchk
      have hm_ne : m ≠ k + 1 := by omega
      exact ih (k + 1) acc' hacc' hchk m (by omega) (by omega) hm127

private lemma checkThetaF_1300 : checkThetaF 1300 0 0 = true := by decide +kernel

private lemma theta_ge_083 (m : ℕ) (hm : 127 ≤ m) : 0.83 * (m : ℝ) ≤ Chebyshev.theta m := by
  by_cases hbig : 1300 ≤ m
  · exact theta_ge_083_large (by exact_mod_cast hbig)
  · push Not at hbig
    have hsum : 12 * m ≤ ∑ p ∈ (Finset.range (m + 1)).filter Nat.Prime, log2F (p ^ 10) := by
      have h0 : (0 : ℕ) = ∑ p ∈ (Finset.range 1).filter Nat.Prime, log2F (p ^ 10) := by decide
      exact checkThetaF_sound 1300 0 0 h0 checkThetaF_1300 m (by omega) (by omega) hm
    have hpow : 2 ^ (∑ p ∈ (Finset.range (m + 1)).filter Nat.Prime, log2F (p ^ 10)) ≤
        primorial m ^ 10 := by
      rw [← Finset.prod_pow_eq_pow_sum]
      unfold primorial
      rw [← Finset.prod_pow]
      refine Finset.prod_le_prod' fun p hp => ?_
      have hp1 : 1 ≤ p ^ 10 := Nat.one_le_pow 10 p (Nat.Prime.pos (Finset.mem_filter.mp hp).2)
      exact two_pow_log2F_le hp1
    have hle : (2 : ℕ) ^ (12 * m) ≤ primorial m ^ 10 :=
      le_trans (Nat.pow_le_pow_right (by norm_num) hsum) hpow
    have hlog : Real.log ((2 : ℝ) ^ (12 * m)) ≤ Real.log ((primorial m : ℝ) ^ 10) := by
      apply Real.log_le_log (by positivity)
      exact_mod_cast hle
    rw [Real.log_pow, Real.log_pow] at hlog
    rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]
    have h2 := log_two_gt_9_div_13
    push_cast at hlog
    nlinarith

/-! Prime gap bound: for every `m ≥ 11`, there is a prime `q` with `m < q < 1.35 * m`. -/

private lemma exists_prime_in_135_large (m : ℕ) (hm : 1500 ≤ m) :
    ∃ q : ℕ, q.Prime ∧ m < q ∧ (q : ℝ) < 1.35 * (m : ℝ) := by
  have hx : (2000 : ℝ) ≤ 1.35 * (m : ℝ) := by
    have : (1500 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have h1 : 0.855 * (1.35 * (m : ℝ)) ≤ Chebyshev.theta (1.35 * (m : ℝ)) :=
    theta_ge_0855_large hx
  have h2 : Chebyshev.theta m ≤ 1.15 * (m : ℝ) := theta_le_115 (by positivity)
  have hlt : Chebyshev.theta m < Chebyshev.theta (1.35 * (m : ℝ)) := by
    have : (1500 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  by_contra hno
  push Not at hno
  have hsub : (Finset.Ioc 0 ⌊1.35 * (m : ℝ)⌋₊).filter Nat.Prime ⊆
      (Finset.Ioc 0 m).filter Nat.Prime := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hq ⊢
    refine ⟨⟨hq.1.1, ?_⟩, hq.2⟩
    by_contra hgt
    push Not at hgt
    have hq_le : (q : ℝ) ≤ 1.35 * (m : ℝ) :=
      le_trans (by exact_mod_cast hq.1.2) (Nat.floor_le (by positivity))
    have hq_ge : 1.35 * (m : ℝ) ≤ (q : ℝ) := hno q hq.2 hgt
    have hq_eq : (q : ℝ) = 1.35 * (m : ℝ) := le_antisymm hq_le hq_ge
    have h20 : 20 * q = 27 * m := by
      have : (20 : ℝ) * (q : ℝ) = 27 * (m : ℝ) := by linarith
      exact_mod_cast this
    have h3dvd : 3 ∣ q := by
      have : 3 ∣ 20 * q := ⟨9 * m, by omega⟩
      exact (Nat.Prime.dvd_mul Nat.prime_three).mp this |>.resolve_left (by decide)
    have hq3 : q = 3 := ((Nat.dvd_prime hq.2).mp h3dvd).resolve_left (by decide) |>.symm
    omega
  have hle : Chebyshev.theta (1.35 * (m : ℝ)) ≤ Chebyshev.theta m := by
    unfold Chebyshev.theta
    rw [Nat.floor_natCast]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
      Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le)
  linarith

private lemma exists_prime_in_135 (m : ℕ) (hm : 11 ≤ m) :
    ∃ q : ℕ, q.Prime ∧ m < q ∧ (q : ℝ) < 1.35 * (m : ℝ) := by
  by_cases hbig : 1500 ≤ m
  · exact exists_prime_in_135_large m hbig
  · push Not at hbig
    -- 21-prime ladder covering [11, 1499]:
    have step : ∀ p : ℕ, p.Prime → m < p → 100 * p < 135 * m →
        ∃ q : ℕ, q.Prime ∧ m < q ∧ (q : ℝ) < 1.35 * (m : ℝ) := by
      intro p hp h1 h2
      refine ⟨p, hp, h1, ?_⟩
      have : (100 : ℝ) * (p : ℝ) < 135 * (m : ℝ) := by exact_mod_cast h2
      linarith
    by_cases h1 : m < 13
    · exact step 13 (by norm_num) h1 (by omega)
    by_cases h2 : m < 17
    · exact step 17 (by norm_num) h2 (by omega)
    by_cases h3 : m < 19
    · exact step 19 (by norm_num) h3 (by omega)
    by_cases h4 : m < 23
    · exact step 23 (by norm_num) h4 (by omega)
    by_cases h5 : m < 31
    · exact step 31 (by norm_num) h5 (by omega)
    by_cases h6 : m < 41
    · exact step 41 (by norm_num) h6 (by omega)
    by_cases h7 : m < 53
    · exact step 53 (by norm_num) h7 (by omega)
    by_cases h8 : m < 71
    · exact step 71 (by norm_num) h8 (by omega)
    by_cases h9 : m < 89
    · exact step 89 (by norm_num) h9 (by omega)
    by_cases h10 : m < 113
    · exact step 113 (by norm_num) h10 (by omega)
    by_cases h11 : m < 151
    · exact step 151 (by norm_num) h11 (by omega)
    by_cases h12 : m < 199
    · exact step 199 (by norm_num) h12 (by omega)
    by_cases h13 : m < 263
    · exact step 263 (by norm_num) h13 (by omega)
    by_cases h14 : m < 353
    · exact step 353 (by norm_num) h14 (by omega)
    by_cases h15 : m < 467
    · exact step 467 (by norm_num) h15 (by omega)
    by_cases h16 : m < 619
    · exact step 619 (by norm_num) h16 (by omega)
    by_cases h17 : m < 829
    · exact step 829 (by norm_num) h17 (by omega)
    by_cases h18 : m < 1117
    · exact step 1117 (by norm_num) h18 (by omega)
    by_cases h19 : m < 1499
    · exact step 1499 (by norm_num) h19 (by omega)
    exact step 1511 (by norm_num) (by omega) (by omega)

private lemma nth_prime_four : Nat.nth Nat.Prime 4 = 11 := by
  have h0 : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two
  have h1 : Nat.nth Nat.Prime 1 = 3 := Nat.nth_prime_one_eq_three
  have h2 : Nat.nth Nat.Prime 2 = 5 := Nat.nth_prime_two_eq_five
  have hcount : Nat.count Nat.Prime 11 = 4 := by decide
  rw [← hcount, Nat.nth_count (by norm_num : Nat.Prime 11)]

private lemma nth_prime_succ_lt (r : ℕ) (hr : 4 ≤ r) :
    (Nat.nth Nat.Prime (r + 1) : ℝ) < 1.35 * (Nat.nth Nat.Prime r : ℝ) := by
  have h11 : 11 ≤ Nat.nth Nat.Prime r := by
    rw [← nth_prime_four]
    exact nth_prime_strictMono.monotone hr
  obtain ⟨q, hq, hlt, hbd⟩ := exists_prime_in_135 (Nat.nth Nat.Prime r) h11
  have hle : Nat.nth Nat.Prime (r + 1) ≤ q := by
    have hcount_lt : Nat.count Nat.Prime (Nat.nth Nat.Prime r) < Nat.count Nat.Prime q := by
      rw [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime r]
      have h1 : Nat.count Nat.Prime (Nat.nth Nat.Prime r + 1) ≤ Nat.count Nat.Prime q :=
        Nat.count_monotone Nat.Prime hlt
      rw [Nat.count_succ, if_pos (nth_prime_prime r),
        Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime r] at h1
      omega
    have hge : r + 1 ≤ Nat.count Nat.Prime q := by
      rwa [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime r] at hcount_lt
    calc Nat.nth Nat.Prime (r + 1) ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime q) :=
          nth_prime_strictMono.monotone hge
      _ = q := Nat.nth_count hq
  exact lt_of_le_of_lt (by exact_mod_cast hle) hbd

/-! ## Section 3: Main analytic inequality for `p_r ≥ 127` (`r ≥ 30`) -/

private lemma div_le_div_of_mul_le {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) :
    a / b ≤ c / d := by
  have h1 : a / b = (a * d) / (b * d) := (Nat.mul_div_mul_right a b hd).symm
  have h2 : c / d = (c * b) / (b * d) := by
    rw [mul_comm c b, Nat.mul_div_mul_left c d hb]
  rw [h1, h2]
  exact Nat.div_le_div_right h

private lemma A331293_le_of_mul_le {r k : ℕ} (hk : 2 ≤ k)
    (h : infl (k / k.primeFactors.sup id) * Nat.nth Nat.Prime (r + 1) ≤
         pr (r + 1) * Nat.nth Nat.Prime (A061395 k)) :
    A331293 k ≤ A331293 (Nat.nth Nat.Prime r ^ 2) := by
  rw [A331293_eq_div_quot hk, A331293_prime_sq]
  exact div_le_div_of_mul_le (nth_prime_pos _) (nth_prime_pos _) h

private lemma A331293_le_of_log_le {r k : ℕ} (hk : 2 ≤ k)
    (h : Real.log (infl (k / k.primeFactors.sup id) : ℝ) +
         Real.log (Nat.nth Nat.Prime (r + 1) : ℝ) ≤
         Chebyshev.theta (Nat.nth Nat.Prime r : ℝ) +
         Real.log (Nat.nth Nat.Prime (A061395 k) : ℝ)) :
    A331293 k ≤ A331293 (Nat.nth Nat.Prime r ^ 2) := by
  apply A331293_le_of_mul_le hk
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast, ← pr_eq_primorial] at h
  have hpos1 : (0 : ℝ) < infl (k / k.primeFactors.sup id) := by exact_mod_cast infl_pos
  have hpos2 : (0 : ℝ) < Nat.nth Nat.Prime (r + 1) := by exact_mod_cast nth_prime_pos (r + 1)
  have hpos3 : (0 : ℝ) < pr (r + 1) := by exact_mod_cast pr_pos (r + 1)
  have hpos4 : (0 : ℝ) < Nat.nth Nat.Prime (A061395 k) := by exact_mod_cast nth_prime_pos _
  rw [← Real.log_mul hpos1.ne' hpos2.ne', ← Real.log_mul hpos3.ne' hpos4.ne'] at h
  have hreal : ((infl (k / k.primeFactors.sup id) * Nat.nth Nat.Prime (r + 1) : ℕ) : ℝ) ≤
      ((pr (r + 1) * Nat.nth Nat.Prime (A061395 k) : ℕ) : ℝ) := by
    push_cast
    exact (Real.log_le_log_iff (mul_pos hpos1 hpos2) (mul_pos hpos3 hpos4)).mp h
  exact_mod_cast hreal

/-- Exact case: if `m = k / p_j` is `1` or a prime `≤ p_r`, then `A331293 k ≤ A331293 (p_r^2)`. -/
private lemma A331293_le_of_quot_one_or_prime {r k : ℕ}
    (hk_gt : Nat.nth Nat.Prime r ^ 2 < k)
    (hcase : k / k.primeFactors.sup id = 1 ∨
      ((k / k.primeFactors.sup id).Prime ∧ k / k.primeFactors.sup id ≤ Nat.nth Nat.Prime r)) :
    A331293 k ≤ A331293 (Nat.nth Nat.Prime r ^ 2) := by
  have hk2 : 2 ≤ k := by
    have := nth_prime_two_le r
    nlinarith
  apply A331293_le_of_mul_le hk2
  set p := k.primeFactors.sup id
  set m := k / p
  have hp : p.Prime := largestPrimeFactor_prime hk2
  have hpm : p * m = k := Nat.mul_div_cancel' (largestPrimeFactor_dvd hk2)
  rcases hcase with hm1 | ⟨hm_prime, hm_le⟩
  · rw [hm1, infl_one, one_mul]
    have hpr : Nat.nth Nat.Prime (r + 1) ≤ pr (r + 1) * Nat.nth Nat.Prime (A061395 k) := by
      -- Since p = lpf k and k = p * 1 = p > p_r^2 > p_r, we have p > p_r, so A061395 k >= r + 2
      have hp_gt : Nat.nth Nat.Prime r < p := by
        have := nth_prime_two_le r
        nlinarith
      have hA_ge : r + 1 ≤ A061395 k := by
        unfold A061395
        show r + 1 ≤ Nat.primeCounting p
        rw [← primeCounting_nth r]
        exact Nat.monotone_primeCounting hp_gt.le
      calc Nat.nth Nat.Prime (r + 1)
          ≤ 1 * Nat.nth Nat.Prime (A061395 k) := by
            rw [one_mul]; exact nth_prime_strictMono.monotone hA_ge
        _ ≤ pr (r + 1) * Nat.nth Nat.Prime (A061395 k) :=
            Nat.mul_le_mul_right _ (pr_pos (r + 1))
    exact hpr
  · -- m is prime and m <= p_r, so p * m = k > p_r^2 implies p > p_r!
    have hp_gt : Nat.nth Nat.Prime r < p := by
      by_contra hle; push Not at hle
      nlinarith
    have hA_ge : r + 1 ≤ A061395 k := by
      unfold A061395
      show r + 1 ≤ Nat.primeCounting p
      rw [← primeCounting_nth r]
      exact Nat.monotone_primeCounting hp_gt.le
    rw [infl_prime hm_prime, pr_eq_primorial r]
    exact Nat.mul_le_mul (primorial_mono hm_le) (nth_prime_strictMono.monotone hA_ge)

/-- Sum of prime factors with multiplicity. -/
private def sopfr (m : ℕ) : ℕ := m.factorization.sum fun q e => e * q

private lemma sopfr_one : sopfr 1 = 0 := by simp [sopfr]

private lemma sopfr_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    sopfr (a * b) = sopfr a + sopfr b := by
  unfold sopfr
  rw [Nat.factorization_mul ha hb]
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

private lemma sopfr_prime {p : ℕ} (hp : p.Prime) : sopfr p = p := by
  simp [sopfr, hp.factorization]

private lemma sopfr_le_self (m : ℕ) : sopfr m ≤ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m ≤ 1
    · interval_cases m <;> simp [sopfr]
    · push Not at hm
      by_cases hp : m.Prime
      · rw [sopfr_prime hp]
      · set p := m.minFac
        have hpp : p.Prime := Nat.minFac_prime (by omega)
        have hdvd : p ∣ m := Nat.minFac_dvd m
        obtain ⟨u, hpu⟩ := hdvd
        have hu0 : u ≠ 0 := by intro h0; rw [h0, mul_zero] at hpu; omega
        have hu2 : 2 ≤ u := by
          by_contra hlt; push Not at hlt
          have hu1 : u = 1 := by omega
          rw [hu1, mul_one] at hpu
          exact hp (hpu ▸ hpp)
        have hu_lt : u < m := by nlinarith [hpp.two_le]
        rw [hpu, sopfr_mul hpp.ne_zero hu0, sopfr_prime hpp]
        have := ih u hu_lt
        nlinarith [hpp.two_le]

private lemma sopfr_le_of_dvd {m a : ℕ} (hm : 1 ≤ m) (hdvd : a ∣ m) :
    sopfr m ≤ a + m / a := by
  by_cases ha : a = 0
  · subst ha; simp at hdvd; omega
  · have hmul : a * (m / a) = m := Nat.mul_div_cancel' hdvd
    have hq0 : m / a ≠ 0 := by intro h0; rw [h0, mul_zero] at hmul; omega
    conv_lhs => rw [← hmul]
    rw [sopfr_mul ha hq0]
    exact Nat.add_le_add (sopfr_le_self a) (sopfr_le_self (m / a))

private lemma sopfr_le_composite {m : ℕ} (hm : 2 ≤ m) (hcomp : ¬ m.Prime) :
    (sopfr m : ℝ) ≤ 2 + (m : ℝ) / 2 := by
  set a := m.minFac
  have ha_prime : a.Prime := Nat.minFac_prime (by omega)
  have ha2 : 2 ≤ a := ha_prime.two_le
  have hdvd : a ∣ m := Nat.minFac_dvd m
  obtain ⟨b, hab⟩ := hdvd
  have hb0 : b ≠ 0 := by intro h0; rw [h0, mul_zero] at hab; omega
  have hb2 : 2 ≤ b := by
    by_contra hlt; push Not at hlt
    have hb1 : b = 1 := by omega
    rw [hb1, mul_one] at hab
    exact hcomp (hab ▸ ha_prime)
  have hle : sopfr m ≤ a + b := by
    have h1 := sopfr_le_of_dvd (by omega) (Nat.minFac_dvd m)
    have hdiv : m / a = b := by rw [hab, Nat.mul_div_cancel_left b ha_prime.pos]
    rwa [hdiv] at h1
  have hreal : (sopfr m : ℝ) ≤ (a : ℝ) + (b : ℝ) := by exact_mod_cast hle
  have ha_r : (2 : ℝ) ≤ a := by exact_mod_cast ha2
  have hb_r : (2 : ℝ) ≤ b := by exact_mod_cast hb2
  have hm_r : (m : ℝ) = (a : ℝ) * (b : ℝ) := by exact_mod_cast hab
  nlinarith

private lemma sopfr_le_odd_composite {m : ℕ} (hm : 2 ≤ m) (hcomp : ¬ m.Prime) (h2 : ¬ 2 ∣ m) :
    (sopfr m : ℝ) ≤ 3 + (m : ℝ) / 3 := by
  set a := m.minFac
  have ha_prime : a.Prime := Nat.minFac_prime (by omega)
  have ha3 : 3 ≤ a := by
    have ha2 : 2 ≤ a := ha_prime.two_le
    by_contra hlt; push Not at hlt
    have : a = 2 := by omega
    exact h2 (this ▸ Nat.minFac_dvd m)
  have hdvd : a ∣ m := Nat.minFac_dvd m
  obtain ⟨b, hab⟩ := hdvd
  have hb3 : 3 ≤ b := by
    have hsq : a ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hcomp
    have : a ≤ b := by nlinarith
    omega
  have hle : sopfr m ≤ a + b := by
    have h1 := sopfr_le_of_dvd (by omega) (Nat.minFac_dvd m)
    have hdiv : m / a = b := by rw [hab, Nat.mul_div_cancel_left b ha_prime.pos]
    rwa [hdiv] at h1
  have hreal : (sopfr m : ℝ) ≤ (a : ℝ) + (b : ℝ) := by exact_mod_cast hle
  have ha_r : (3 : ℝ) ≤ a := by exact_mod_cast ha3
  have hb_r : (3 : ℝ) ≤ b := by exact_mod_cast hb3
  have hm_r : (m : ℝ) = (a : ℝ) * (b : ℝ) := by exact_mod_cast hab
  nlinarith

private lemma log_infl_le (m : ℕ) :
    Real.log (infl m : ℝ) ≤ 1.15 * (sopfr m : ℝ) := by
  unfold infl sopfr Finsupp.prod Finsupp.sum
  rw [Nat.cast_prod, Real.log_prod (fun p _ => by exact_mod_cast (pow_pos (primorial_pos p) _).ne'),
    Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul]
  have hth : Real.log (primorial p : ℝ) ≤ 1.15 * (p : ℝ) := by
    have := theta_le_115 (x := (p : ℝ)) (by positivity)
    rwa [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast] at this
  have he : (0 : ℝ) ≤ (m.factorization p : ℝ) := by positivity
  nlinarith

private lemma sq_le_two_pow {B : ℕ} (hB : 5 ≤ B) : B ^ 2 ≤ 2 ^ B := by
  induction B with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 5
    · interval_cases k <;> omega
    · push Not at hk
      have ih' := ih hk
      calc (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
        _ ≤ 2 * 2 ^ k := by omega
        _ = 2 ^ (k + 1) := by rw [pow_succ']

private lemma prime_div_log_le {q B : ℕ} (hq : q.Prime) (hB : 5 ≤ B) (hle : q ≤ B) :
    (q : ℝ) / Real.log q ≤ (B : ℝ) / Real.log B := by
  have hq_pos : (0 : ℝ) < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hB_pos : (0 : ℝ) < Real.log B := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
  rw [div_le_div_iff₀ hq_pos hB_pos]
  by_cases hq2 : q = 2
  · subst hq2
    have hpow : ((B : ℝ) ^ 2) ≤ (2 : ℝ) ^ B := by exact_mod_cast sq_le_two_pow hB
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog ⊢
    linarith
  · have hq3 : 3 ≤ q := by have := hq.two_le; omega
    have h1_le_logq : (1 : ℝ) ≤ Real.log q := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      calc Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
        _ ≤ (q : ℝ) := by exact_mod_cast hq3
    have hratio : Real.log ((B : ℝ) / (q : ℝ)) ≤ (B : ℝ) / (q : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at hratio
    have hq_r : (0 : ℝ) < q := by positivity
    have hB_ge : (q : ℝ) ≤ B := by exact_mod_cast hle
    have hmul : (q : ℝ) * (Real.log B - Real.log q) ≤ ((B : ℝ) - (q : ℝ)) := by
      have h1 : (q : ℝ) * ((B : ℝ) / (q : ℝ) - 1) = (B : ℝ) - (q : ℝ) := by field_simp
      nlinarith
    nlinarith

private lemma sopfr_le_div_log_mul_log {m B : ℕ} (hm : 1 ≤ m) (hB : 5 ≤ B)
    (hpf : ∀ q ∈ m.primeFactors, q ≤ B) :
    (sopfr m : ℝ) ≤ ((B : ℝ) / Real.log B) * Real.log m := by
  have hm0 : m ≠ 0 := by omega
  have hlogm : Real.log (m : ℝ) =
      ∑ q ∈ m.factorization.support, (m.factorization q : ℝ) * Real.log q := by
    have hprod : m = m.factorization.prod (· ^ ·) := (Nat.prod_factorization_pow_eq_self hm0).symm
    conv_lhs => rw [hprod]
    unfold Finsupp.prod
    rw [Nat.cast_prod, Real.log_prod]
    · refine Finset.sum_congr rfl fun q _ => ?_
      rw [Nat.cast_pow, Real.log_pow]
    · intro q hq
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors (by rwa [Nat.support_factorization] at hq)
      exact_mod_cast (pow_pos hqp.pos _).ne'
  rw [hlogm, Finset.mul_sum]
  unfold sopfr Finsupp.sum
  rw [Nat.cast_sum]
  refine Finset.sum_le_sum fun q hq => ?_
  have hq_mem : q ∈ m.primeFactors := by rwa [Nat.support_factorization] at hq
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_le : q ≤ B := hpf q hq_mem
  have hdiv := prime_div_log_le hqp hB hq_le
  have hlogq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hqp.one_lt)
  have hq_bound : (q : ℝ) ≤ ((B : ℝ) / Real.log B) * Real.log q := by
    exact (div_le_iff₀ hlogq).mp hdiv
  rw [Nat.cast_mul]
  have he : (0 : ℝ) ≤ (m.factorization q : ℝ) := by positivity
  nlinarith

private lemma real_div_log_mono {a b : ℝ} (ha : 3 ≤ a) (hab : a ≤ b) :
    a / Real.log a ≤ b / Real.log b := by
  have hla : 1 ≤ Real.log a := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hlb : 0 < Real.log b := lt_of_lt_of_le (by linarith) (Real.log_le_log (by linarith) hab)
  rw [div_le_div_iff₀ (by linarith) hlb]
  have hratio : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
  rw [Real.log_div (by linarith) (by linarith)] at hratio
  have hmul : a * (Real.log b - Real.log a) ≤ b - a := by
    have : a * (b / a - 1) = b - a := by field_simp
    nlinarith
  nlinarith

private lemma log_const_bounds :
    (3.23 : ℝ) ≤ Real.log (25.4 : ℝ) ∧
    Real.log (45.6 : ℝ) ≤ (3.83 : ℝ) ∧
    (3.64 : ℝ) ≤ Real.log (38.1 : ℝ) ∧
    Real.log (30.4 : ℝ) ≤ (3.42 : ℝ) ∧
    (3.92 : ℝ) ≤ Real.log (50.8 : ℝ) ∧
    Real.log (15.2 : ℝ) ≤ (2.73 : ℝ) ∧
    Real.log (172 : ℝ) ≤ (5.15 : ℝ) := by
  have he_lt : Real.exp 1 ≤ (27183 / 10000 : ℝ) := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
  have he_gt : (27182 / 10000 : ℝ) ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
  -- Helper: exp(a/b) <= c via exp(1)^a <= c^b, and c <= exp(a/b) via c^b <= exp(1)^a
  have h_le : ∀ (a b : ℕ) (c : ℝ), 0 < b → 0 < c → (27183 / 10000 : ℝ) ^ a ≤ c ^ b →
      ((a : ℝ) / (b : ℝ)) ≤ Real.log c := by
    intro a b c hb hc hpow
    rw [Real.le_log_iff_exp_le hc]
    have hp : Real.exp ((a : ℝ) / (b : ℝ)) ^ b ≤ c ^ b := by
      rw [← Real.exp_nat_mul]
      have : (b : ℝ) * ((a : ℝ) / (b : ℝ)) = (a : ℝ) * 1 := by field_simp
      rw [this, Real.exp_nat_mul]
      exact le_trans (pow_le_pow_left₀ (by positivity) he_lt a) hpow
    exact le_of_pow_le_pow_left₀ hb.ne' hc.le hp
  have h_ge : ∀ (a b : ℕ) (c : ℝ), 0 < b → 0 < c → c ^ b ≤ (27182 / 10000 : ℝ) ^ a →
      Real.log c ≤ ((a : ℝ) / (b : ℝ)) := by
    intro a b c hb hc hpow
    rw [Real.log_le_iff_le_exp hc]
    have hp : c ^ b ≤ Real.exp ((a : ℝ) / (b : ℝ)) ^ b := by
      rw [← Real.exp_nat_mul]
      have : (b : ℝ) * ((a : ℝ) / (b : ℝ)) = (a : ℝ) * 1 := by field_simp
      rw [this, Real.exp_nat_mul]
      exact le_trans hpow (pow_le_pow_left₀ (by norm_num) he_gt a)
    exact le_of_pow_le_pow_left₀ hb.ne' (by positivity) hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 3.23 <= log 25.4: use 323/100? Even simpler: 3.23 < 13/4 = 3.25? No, log 25.4 = 3.2347, so use 323/100 -> 13/4 is too big; 29/9 = 3.222, 42/13 = 3.23077!
    have := h_le 42 13 25.4 (by norm_num) (by norm_num) (by norm_num)
    linarith
  · -- log 45.6 = 3.8199 <= 3.83: 23/6 = 3.833 no, 383/100; 19/5 = 3.80 no; 34/9 = 3.77; 46/12 = 3.833; 50/13 = 3.846; 65/17 = 3.8235!
    have := h_ge 65 17 45.6 (by norm_num) (by norm_num) (by norm_num)
    linarith
  · -- 3.64 <= log 38.1 = 3.6402: wait 3.64 is very close to 3.6402! Use 3.635 = 727/200? Or 40/11 = 3.6363 <= 3.6402! Wait: check 40/11 = 3.6363!
    -- Wait: 3.640214: 38.1 >= 3.64 -> 182/50 = 91/25 = 3.64! Let's check 91/25!
    have := h_le 91 25 38.1 (by norm_num) (by norm_num) (by norm_num)
    linarith
  · -- log 30.4 = 3.4144 <= 3.42: 41/12 = 3.4166 <= 3.42!
    have := h_ge 41 12 30.4 (by norm_num) (by norm_num) (by norm_num)
    linarith
  · -- 3.92 <= log 50.8 = 3.92789: 51/13 = 3.92307 >= 3.92!
    have := h_le 51 13 50.8 (by norm_num) (by norm_num) (by norm_num)
    linarith
  · -- log 15.2 = 2.72129 <= 2.73: 30/11 = 2.7272 <= 2.73!
    have := h_ge 30 11 15.2 (by norm_num) (by norm_num) (by norm_num)
    linarith
  · -- log 172 = 5.14749 <= 5.15: 103/20 = 5.15!
    have := h_ge 103 20 172 (by norm_num) (by norm_num) (by norm_num)
    linarith

private lemma log_135_le_0041 {x : ℝ} (hx : 127 ≤ x) :
    Real.log (1.35 * x) ≤ 0.041 * x := by
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1.35 * x / 172 by positivity)
  rw [Real.log_div (by positivity) (by norm_num)] at h1
  have h172 := log_const_bounds.2.2.2.2.2.2
  linarith

private lemma infl_le_30_of_le_five {u : ℕ} (hu : u ≤ 5) : infl u ≤ 30 := by
  interval_cases u
  · simp [infl]
  · simp [infl]
  · rw [infl_prime (by norm_num)]; decide
  · rw [infl_prime (by norm_num)]; decide
  · have : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [this, infl_prime_pow (by norm_num)]; decide
  · rw [infl_prime (by norm_num)]; decide

private lemma nth_prime_thirty : Nat.nth Nat.Prime 30 = 127 := by
  have hcount : Nat.count Nat.Prime 127 = 30 := by
    rw [← countPrimesF_eq]; decide +kernel
  rw [← hcount, Nat.nth_count (by norm_num : Nat.Prime 127)]

private lemma subcase3b_sopfr_bound {m q pj pr_val : ℕ}
    (hm1 : 1 ≤ m) (hpr127 : 127 ≤ pr_val) (hq_le_pj : q ≤ pj) (hpj_pos : 1 ≤ pj)
    (hpf_m_le_q : ∀ p ∈ m.primeFactors, p ≤ q)
    (hpm_lt : (pj : ℝ) * (m : ℝ) < 1.8225 * (pr_val : ℝ) ^ 2)
    (hq_small : (q : ℝ) ≤ 0.40 * (pr_val : ℝ)) :
    1.15 * (sopfr m : ℝ) + 0.041 * (pr_val : ℝ) ≤ 0.83 * (pr_val : ℝ) := by
  have hpr_r : (127 : ℝ) ≤ pr_val := by exact_mod_cast hpr127
  have hpj_r : (1 : ℝ) ≤ pj := by exact_mod_cast hpj_pos
  have hq_le_pj_r : (q : ℝ) ≤ pj := by exact_mod_cast hq_le_pj
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hlogm_nn : (0 : ℝ) ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
  by_cases hq4 : q ≤ 4
  · have hsop := sopfr_le_div_log_mul_log hm1 (B := 5) (by norm_num) (fun p hp => by have := hpf_m_le_q p hp; omega)
    have hlog5 : (1.6 : ℝ) ≤ Real.log (5 : ℝ) := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have he : Real.exp 1 ≤ (27183 / 10000 : ℝ) := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
      have hp : Real.exp (1.6 : ℝ) ^ (5 : ℕ) ≤ (5 : ℝ) ^ (5 : ℕ) := by
        rw [← Real.exp_nat_mul, show (5 : ℕ) * (1.6 : ℝ) = ((8 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        calc Real.exp 1 ^ 8 ≤ (27183 / 10000 : ℝ) ^ 8 := by gcongr
          _ ≤ (5 : ℝ) ^ 5 := by norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hp
    have hlogm : Real.log (m : ℝ) ≤ 2 * (0.041 * (pr_val : ℝ)) := by
      have hm_lt_sq : (m : ℝ) ≤ (1.35 * (pr_val : ℝ)) ^ 2 := by nlinarith only [hpm_lt, hpj_r, hm_pos]
      calc Real.log (m : ℝ) ≤ Real.log ((1.35 * (pr_val : ℝ)) ^ 2) :=
            Real.log_le_log hm_pos hm_lt_sq
        _ = 2 * Real.log (1.35 * (pr_val : ℝ)) := by rw [Real.log_pow]; norm_num
        _ ≤ 2 * (0.041 * (pr_val : ℝ)) := by linarith only [log_135_le_0041 hpr_r]
    have h5div : (5 : ℝ) / Real.log 5 ≤ 5 / 1.6 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlog5
    nlinarith only [hsop, h5div, hlogm, hlogm_nn, hpr_r]
  · push Not at hq4
    have hq5 : 5 ≤ q := by omega
    have hsop := sopfr_le_div_log_mul_log hm1 hq5 hpf_m_le_q
    by_cases hq20 : (q : ℝ) ≤ 0.20 * (pr_val : ℝ)
    · have hdiv : (q : ℝ) / Real.log q ≤ (0.20 * (pr_val : ℝ)) / Real.log (0.20 * (pr_val : ℝ)) :=
        real_div_log_mono (by exact_mod_cast (by omega : 3 ≤ q)) hq20
      have hl1 : (3.23 : ℝ) ≤ Real.log (0.20 * (pr_val : ℝ)) :=
        le_trans log_const_bounds.1 (Real.log_le_log (by norm_num) (by linarith only [hpr_r]))
      have hl2 : Real.log (45.6 : ℝ) ≤ 3.83 := log_const_bounds.2.1
      have hlogm : Real.log (m : ℝ) ≤ 2 * Real.log (0.20 * (pr_val : ℝ)) + 3.83 := by
        have hm_le : (m : ℝ) ≤ (0.20 * (pr_val : ℝ)) ^ 2 * 45.6 := by
          nlinarith only [hpm_lt, hpj_r, hm_pos]
        calc Real.log (m : ℝ)
            ≤ Real.log ((0.20 * (pr_val : ℝ)) ^ 2 * 45.6) := Real.log_le_log hm_pos hm_le
          _ = 2 * Real.log (0.20 * (pr_val : ℝ)) + Real.log 45.6 := by
              rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow]; norm_num
          _ ≤ 2 * Real.log (0.20 * (pr_val : ℝ)) + 3.83 := by linarith only [hl2]
      have hLpos : (0 : ℝ) < Real.log (0.20 * (pr_val : ℝ)) := by linarith only [hl1]
      have hstep : ((0.20 * (pr_val : ℝ)) / Real.log (0.20 * (pr_val : ℝ))) * Real.log (m : ℝ) ≤
          0.20 * (pr_val : ℝ) * (2 + 3.83 / 3.23) := by
        calc ((0.20 * (pr_val : ℝ)) / Real.log (0.20 * (pr_val : ℝ))) * Real.log (m : ℝ)
            ≤ ((0.20 * (pr_val : ℝ)) / Real.log (0.20 * (pr_val : ℝ))) *
                (2 * Real.log (0.20 * (pr_val : ℝ)) + 3.83) := by gcongr
          _ = 0.20 * (pr_val : ℝ) * (2 + 3.83 / Real.log (0.20 * (pr_val : ℝ))) := by field_simp
          _ ≤ 0.20 * (pr_val : ℝ) * (2 + 3.83 / 3.23) := by
              have hinv : 3.83 / Real.log (0.20 * (pr_val : ℝ)) ≤ 3.83 / 3.23 :=
                div_le_div_of_nonneg_left (by norm_num) (by norm_num) hl1
              nlinarith only [hinv, hpr_r]
      nlinarith only [hsop, hdiv, hlogm_nn, hstep, hpr_r]
    · push Not at hq20
      by_cases hq30 : (q : ℝ) ≤ 0.30 * (pr_val : ℝ)
      · have hdiv : (q : ℝ) / Real.log q ≤ (0.30 * (pr_val : ℝ)) / Real.log (0.30 * (pr_val : ℝ)) :=
          real_div_log_mono (by exact_mod_cast (by omega : 3 ≤ q)) hq30
        have hl1 : (3.64 : ℝ) ≤ Real.log (0.30 * (pr_val : ℝ)) :=
          le_trans log_const_bounds.2.2.1 (Real.log_le_log (by norm_num) (by linarith only [hpr_r]))
        have hl2 : Real.log (30.4 : ℝ) ≤ 3.42 := log_const_bounds.2.2.2.1
        have hlogm : Real.log (m : ℝ) ≤ Real.log (0.30 * (pr_val : ℝ)) + 3.42 := by
          have hm_le : (m : ℝ) ≤ (0.30 * (pr_val : ℝ)) * 30.4 := by
            have h1 : (0.20 * (pr_val : ℝ)) * (m : ℝ) < 1.8225 * (pr_val : ℝ) ^ 2 := by
              nlinarith only [hpm_lt, hq_le_pj_r, hq20, hm_pos]
            nlinarith only [h1, hpr_r]
          calc Real.log (m : ℝ)
              ≤ Real.log ((0.30 * (pr_val : ℝ)) * 30.4) := Real.log_le_log hm_pos hm_le
            _ = Real.log (0.30 * (pr_val : ℝ)) + Real.log 30.4 :=
                Real.log_mul (by positivity) (by norm_num)
            _ ≤ Real.log (0.30 * (pr_val : ℝ)) + 3.42 := by linarith only [hl2]
        have hLpos : (0 : ℝ) < Real.log (0.30 * (pr_val : ℝ)) := by linarith only [hl1]
        have hstep : ((0.30 * (pr_val : ℝ)) / Real.log (0.30 * (pr_val : ℝ))) * Real.log (m : ℝ) ≤
            0.30 * (pr_val : ℝ) * (1 + 3.42 / 3.64) := by
          calc ((0.30 * (pr_val : ℝ)) / Real.log (0.30 * (pr_val : ℝ))) * Real.log (m : ℝ)
              ≤ ((0.30 * (pr_val : ℝ)) / Real.log (0.30 * (pr_val : ℝ))) *
                  (Real.log (0.30 * (pr_val : ℝ)) + 3.42) := by gcongr
            _ = 0.30 * (pr_val : ℝ) * (1 + 3.42 / Real.log (0.30 * (pr_val : ℝ))) := by field_simp
            _ ≤ 0.30 * (pr_val : ℝ) * (1 + 3.42 / 3.64) := by
                have hinv : 3.42 / Real.log (0.30 * (pr_val : ℝ)) ≤ 3.42 / 3.64 :=
                  div_le_div_of_nonneg_left (by norm_num) (by norm_num) hl1
                nlinarith only [hinv, hpr_r]
        nlinarith only [hsop, hdiv, hlogm_nn, hstep, hpr_r]
      · push Not at hq30
        have hdiv : (q : ℝ) / Real.log q ≤ (0.40 * (pr_val : ℝ)) / Real.log (0.40 * (pr_val : ℝ)) :=
          real_div_log_mono (by exact_mod_cast (by omega : 3 ≤ q)) hq_small
        have hl1 : (3.92 : ℝ) ≤ Real.log (0.40 * (pr_val : ℝ)) :=
          le_trans log_const_bounds.2.2.2.2.1 (Real.log_le_log (by norm_num) (by linarith only [hpr_r]))
        have hl2 : Real.log (15.2 : ℝ) ≤ 2.73 := log_const_bounds.2.2.2.2.2.1
        have hlogm : Real.log (m : ℝ) ≤ Real.log (0.40 * (pr_val : ℝ)) + 2.73 := by
          have hm_le : (m : ℝ) ≤ (0.40 * (pr_val : ℝ)) * 15.2 := by
            have h1 : (0.30 * (pr_val : ℝ)) * (m : ℝ) < 1.8225 * (pr_val : ℝ) ^ 2 := by
              nlinarith only [hpm_lt, hq_le_pj_r, hq30, hm_pos]
            nlinarith only [h1, hpr_r]
          calc Real.log (m : ℝ)
              ≤ Real.log ((0.40 * (pr_val : ℝ)) * 15.2) := Real.log_le_log hm_pos hm_le
            _ = Real.log (0.40 * (pr_val : ℝ)) + Real.log 15.2 :=
                Real.log_mul (by positivity) (by norm_num)
            _ ≤ Real.log (0.40 * (pr_val : ℝ)) + 2.73 := by linarith only [hl2]
        have hLpos : (0 : ℝ) < Real.log (0.40 * (pr_val : ℝ)) := by linarith only [hl1]
        have hstep : ((0.40 * (pr_val : ℝ)) / Real.log (0.40 * (pr_val : ℝ))) * Real.log (m : ℝ) ≤
            0.40 * (pr_val : ℝ) * (1 + 2.73 / 3.92) := by
          calc ((0.40 * (pr_val : ℝ)) / Real.log (0.40 * (pr_val : ℝ))) * Real.log (m : ℝ)
              ≤ ((0.40 * (pr_val : ℝ)) / Real.log (0.40 * (pr_val : ℝ))) *
                  (Real.log (0.40 * (pr_val : ℝ)) + 2.73) := by gcongr
            _ = 0.40 * (pr_val : ℝ) * (1 + 2.73 / Real.log (0.40 * (pr_val : ℝ))) := by field_simp
            _ ≤ 0.40 * (pr_val : ℝ) * (1 + 2.73 / 3.92) := by
                have hinv : 2.73 / Real.log (0.40 * (pr_val : ℝ)) ≤ 2.73 / 3.92 :=
                  div_le_div_of_nonneg_left (by norm_num) (by norm_num) hl1
                nlinarith only [hinv, hpr_r]
        nlinarith only [hsop, hdiv, hlogm_nn, hstep, hpr_r]

private lemma no_record_between_large (r : ℕ) (hr : 30 ≤ r) (k : ℕ)
    (hk1 : Nat.nth Nat.Prime r ^ 2 < k) (hk2 : k < Nat.nth Nat.Prime (r + 1) ^ 2) :
    A331293 k ≤ A331293 (Nat.nth Nat.Prime r ^ 2) := by
  set pr_val := Nat.nth Nat.Prime r
  set pr1_val := Nat.nth Nat.Prime (r + 1)
  have hpr127 : 127 ≤ pr_val := by
    rw [← nth_prime_thirty]
    exact nth_prime_strictMono.monotone hr
  have hpr_r : (127 : ℝ) ≤ pr_val := by exact_mod_cast hpr127
  have hpr1_pos : (0 : ℝ) < pr1_val := by exact_mod_cast nth_prime_pos (r + 1)
  have hpr1_lt : (pr1_val : ℝ) < 1.35 * (pr_val : ℝ) := nth_prime_succ_lt r (by omega)
  have hk_lt_r : (k : ℝ) < 1.8225 * (pr_val : ℝ) ^ 2 := by
    have hk2_r : (k : ℝ) < (pr1_val : ℝ) ^ 2 := by exact_mod_cast hk2
    nlinarith only [hk2_r, hpr1_lt, hpr1_pos, hpr_r]
  have htheta_pr : 0.83 * (pr_val : ℝ) ≤ Chebyshev.theta (pr_val : ℝ) :=
    theta_ge_083 pr_val hpr127
  have hk2_le : 2 ≤ k := by nlinarith only [hk1, hpr127]
  set pj := k.primeFactors.sup id
  set m := k / pj
  have hpj : pj.Prime := largestPrimeFactor_prime hk2_le
  have hpm : pj * m = k := Nat.mul_div_cancel' (largestPrimeFactor_dvd hk2_le)
  have hm0 : m ≠ 0 := by intro h0; rw [h0, mul_zero] at hpm; omega
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
  have hpm_r : (pj : ℝ) * (m : ℝ) = (k : ℝ) := by exact_mod_cast hpm
  -- First dispose of m = 1 or m prime <= pr_val
  by_cases hm_easy : m = 1 ∨ (m.Prime ∧ m ≤ pr_val)
  · exact A331293_le_of_quot_one_or_prime hk1 hm_easy
  push Not at hm_easy
  have hm2 : 2 ≤ m := by
    have hne1 : m ≠ 1 := hm_easy.1
    omega
  have hpf_m_le_pj : ∀ q ∈ m.primeFactors, q ≤ pj := by
    intro q hq
    have hq_dvd_k : q ∣ k := dvd_trans (Nat.dvd_of_mem_primeFactors hq) ⟨pj, by rw [mul_comm]; exact hpm.symm⟩
    have hq_mem : q ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq, hq_dvd_k, by omega⟩
    exact Finset.le_sup (f := id) hq_mem
  have hlog_pr1 : Real.log (pr1_val : ℝ) ≤ 0.041 * (pr_val : ℝ) := by
    calc Real.log (pr1_val : ℝ) ≤ Real.log (1.35 * (pr_val : ℝ)) :=
          Real.log_le_log hpr1_pos hpr1_lt.le
      _ ≤ 0.041 * (pr_val : ℝ) := log_135_le_0041 hpr_r
  have hlog_pj1_nonneg : (0 : ℝ) ≤ Real.log (Nat.nth Nat.Prime (A061395 k) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (nth_prime_prime _).one_lt.le)
  -- Split on pj < pr_val vs pj = pr_val vs pj > pr_val
  rcases lt_trichotomy pj pr_val with hpj_lt | hpj_eq | hpj_gt
  · -- Case 3: pj < pr_val
    set q := m.primeFactors.sup id
    have hq_prime : q.Prime := largestPrimeFactor_prime hm2
    have hq_le_pj : q ≤ pj := hpf_m_le_pj q (largestPrimeFactor_mem hm2)
    have hpf_m_le_q : ∀ p ∈ m.primeFactors, p ≤ q := fun p hp => Finset.le_sup (f := id) hp
    by_cases hq_small : (q : ℝ) ≤ 0.40 * (pr_val : ℝ)
    · -- Subcase 3b: q <= 0.40 * pr_val
      apply A331293_le_of_log_le hk2_le
      have hlog_infl : Real.log (infl m : ℝ) ≤ 1.15 * (sopfr m : ℝ) := log_infl_le m
      have hpm_lt : (pj : ℝ) * (m : ℝ) < 1.8225 * (pr_val : ℝ) ^ 2 := hpm_r.symm ▸ hk_lt_r
      have hsub := subcase3b_sopfr_bound hm1 hpr127 hq_le_pj hpj.one_lt.le hpf_m_le_q hpm_lt hq_small
      linarith only [hlog_infl, hlog_pr1, hsub, htheta_pr, hlog_pj1_nonneg]
    · -- Subcase 3a / 3c: q > 0.40 * pr_val
      push Not at hq_small
      set u := m / q
      have hqu : q * u = m := Nat.mul_div_cancel' (largestPrimeFactor_dvd hm2)
      have hu0 : u ≠ 0 := by intro h0; rw [h0, mul_zero] at hqu; omega
      have hqu_r : (q : ℝ) * (u : ℝ) = (m : ℝ) := by exact_mod_cast hqu
      by_cases hu5 : u ≤ 5
      · -- Subcase 3a: u <= 5, exact!
        apply A331293_le_of_mul_le hk2_le
        have hinfl_m : infl m ≤ primorial pj * 30 := by
          rw [← hqu, infl_mul hq_prime.ne_zero hu0, infl_prime hq_prime]
          exact Nat.mul_le_mul (primorial_mono hq_le_pj) (infl_le_30_of_le_five hu5)
        have hpr_ge : primorial pj * pr_val ≤ pr (r + 1) := by
          have h1 : primorial pj ∣ pr r := by
            have hle_prev : pj ≤ Nat.nth Nat.Prime (r - 1) := by
              have hcount_lt : Nat.count Nat.Prime pj < r := by
                have h1 : Nat.count Nat.Prime pj < Nat.count Nat.Prime pr_val := by
                  by_contra hge; push Not at hge
                  have : pr_val ≤ pj := by
                    calc pr_val = Nat.nth Nat.Prime r := rfl
                      _ = Nat.nth Nat.Prime (Nat.count Nat.Prime pr_val) := by
                          rw [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime r]
                      _ ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime pj) :=
                          nth_prime_strictMono.monotone hge
                      _ = pj := Nat.nth_count hpj
                  omega
                rwa [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime r] at h1
              calc pj = Nat.nth Nat.Prime (Nat.count Nat.Prime pj) := (Nat.nth_count hpj).symm
                _ ≤ Nat.nth Nat.Prime (r - 1) := nth_prime_strictMono.monotone (by omega)
            have hr1 : r - 1 + 1 = r := by omega
            rw [← hr1, pr_eq_primorial (r - 1)]
            exact primorial_dvd_primorial hle_prev
          rw [pr_succ r]
          exact Nat.mul_le_mul_right pr_val (Nat.le_of_dvd (pr_pos r) h1)
        have hpj1_gt : (0.40 : ℝ) * (pr_val : ℝ) < (Nat.nth Nat.Prime (A061395 k) : ℝ) := by
          have hpj_lt_next : pj < Nat.nth Nat.Prime (A061395 k) := by
            set j := Nat.count Nat.Prime pj
            have hpj_eq : pj = Nat.nth Nat.Prime j := (Nat.nth_count hpj).symm
            have hA : A061395 k = j + 1 := by
              unfold A061395; show Nat.primeCounting pj = j + 1; rw [hpj_eq, primeCounting_nth]
            rw [hA, hpj_eq]; exact nth_prime_strictMono (by omega)
          have h1 : (q : ℝ) ≤ pj := by exact_mod_cast hq_le_pj
          have h2 : (pj : ℝ) < Nat.nth Nat.Prime (A061395 k) := by exact_mod_cast hpj_lt_next
          linarith only [hq_small, h1, h2]
        have h30_le : 30 * pr1_val ≤ pr_val * Nat.nth Nat.Prime (A061395 k) := by
          have hreal : (30 : ℝ) * (pr1_val : ℝ) ≤ (pr_val : ℝ) * (Nat.nth Nat.Prime (A061395 k) : ℝ) := by
            nlinarith only [hpr1_lt, hpj1_gt, hpr_r]
          exact_mod_cast hreal
        calc infl m * pr1_val ≤ (primorial pj * 30) * pr1_val := Nat.mul_le_mul_right _ hinfl_m
          _ = primorial pj * (30 * pr1_val) := by ring
          _ ≤ primorial pj * (pr_val * Nat.nth Nat.Prime (A061395 k)) := Nat.mul_le_mul_left _ h30_le
          _ = (primorial pj * pr_val) * Nat.nth Nat.Prime (A061395 k) := by ring
          _ ≤ pr (r + 1) * Nat.nth Nat.Prime (A061395 k) := Nat.mul_le_mul_right _ hpr_ge
      · -- Subcase 3c: u >= 6 and q > 0.40 * pr_val -> q < 0.552 * pr_val and u < 12!
        push Not at hu5
        have hu6 : (6 : ℝ) ≤ u := by exact_mod_cast (by omega : 6 ≤ u)
        have hpj_ge_q : (q : ℝ) ≤ pj := by exact_mod_cast hq_le_pj
        have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq_prime.pos
        have hq_lt_552 : (q : ℝ) < 0.552 * (pr_val : ℝ) := by
          have hsq : (q : ℝ) ^ 2 * 6 < 1.8225 * (pr_val : ℝ) ^ 2 := by
            nlinarith only [hpm_r, hqu_r, hk_lt_r, hpj_ge_q, hu6, hq_pos]
          nlinarith only [hsq, hq_pos, hpr_r]
        have hu_le_11 : (u : ℝ) < 12 := by
          have hq2 : (0.40 * (pr_val : ℝ)) ^ 2 < (q : ℝ) ^ 2 := by nlinarith only [hq_small, hpr_r, hq_pos]
          have hqm : (q : ℝ) ^ 2 * (u : ℝ) ≤ (pj : ℝ) * (m : ℝ) := by nlinarith only [hpj_ge_q, hqu_r, hu6, hq_pos]
          have h1 : (0.40 * (pr_val : ℝ)) ^ 2 * (u : ℝ) < 1.8225 * (pr_val : ℝ) ^ 2 := by
            nlinarith only [hq2, hqm, hpm_r, hk_lt_r, hu6]
          nlinarith only [h1, hpr_r]
        apply A331293_le_of_log_le hk2_le
        have hlog_infl : Real.log (infl m : ℝ) ≤ 1.15 * (sopfr m : ℝ) := log_infl_le m
        have hsop_m : (sopfr m : ℝ) ≤ (q : ℝ) + (u : ℝ) := by
          have : sopfr m ≤ q + u := by
            rw [← hqu, sopfr_mul hq_prime.ne_zero hu0, sopfr_prime hq_prime]
            exact Nat.add_le_add_left (sopfr_le_self u) q
          exact_mod_cast this
        linarith only [hlog_infl, hsop_m, hq_lt_552, hu_le_11, hpr_r, hlog_pr1, htheta_pr, hlog_pj1_nonneg]
  · -- Case 2: pj = pr_val
    have hA_eq : A061395 k = r + 1 := by
      unfold A061395; show Nat.primeCounting pj = r + 1; rw [hpj_eq, primeCounting_nth]
    have hm_gt : pr_val < m := by
      rw [hpj_eq] at hpm; nlinarith only [hk1, hpm]
    have hm_lt : (m : ℝ) < 1.8225 * (pr_val : ℝ) := by
      have hpj_r : (pj : ℝ) = (pr_val : ℝ) := by exact_mod_cast hpj_eq
      rw [hpj_r] at hpm_r
      nlinarith only [hpm_r, hk_lt_r, hpr_r]
    have hm_comp : ¬ m.Prime := by
      intro hmp
      have := hpf_m_le_pj m (Nat.mem_primeFactors.mpr ⟨hmp, dvd_refl m, by omega⟩)
      omega
    by_cases h2dvd : 2 ∣ m
    · obtain ⟨u, h2u⟩ := h2dvd
      have hu_lt_pr : u < pr_val := by
        have h2u_r : (m : ℝ) = 2 * (u : ℝ) := by exact_mod_cast h2u
        have : (u : ℝ) < (pr_val : ℝ) := by linarith only [hm_lt, h2u_r, hpr_r]
        exact_mod_cast this
      have hu2 : 2 ≤ u := by omega
      by_cases hup : u.Prime
      · -- m = 2 * u with u prime < pr_val: exact!
        apply A331293_le_of_mul_le hk2_le
        rw [hA_eq]
        have hinfl_m : infl m ≤ pr (r + 1) := by
          rw [h2u, infl_mul (by norm_num) hup.ne_zero, infl_prime (by norm_num), infl_prime hup]
          have h2p : primorial 2 = 2 := by decide
          rw [h2p]
          have hu_le_prev : u ≤ Nat.nth Nat.Prime (r - 1) := by
            have hcount_lt : Nat.count Nat.Prime u < r := by
              by_contra hge; push Not at hge
              have : pr_val ≤ u := by
                calc pr_val = Nat.nth Nat.Prime r := rfl
                  _ ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime u) := nth_prime_strictMono.monotone hge
                  _ = u := Nat.nth_count hup
              omega
            calc u = Nat.nth Nat.Prime (Nat.count Nat.Prime u) := (Nat.nth_count hup).symm
              _ ≤ Nat.nth Nat.Prime (r - 1) := nth_prime_strictMono.monotone (by omega)
          have hr1 : r - 1 + 1 = r := by omega
          have hpu_le : primorial u ≤ pr r := by
            rw [← hr1, pr_eq_primorial (r - 1)]
            exact primorial_mono hu_le_prev
          rw [pr_succ r]
          have : 2 ≤ pr_val := by omega
          nlinarith only [hpu_le, this]
        exact Nat.mul_le_mul_right _ hinfl_m
      · -- u is composite!
        apply A331293_le_of_log_le hk2_le
        rw [hA_eq]
        have hlog_infl : Real.log (infl m : ℝ) ≤ 1.15 * (sopfr m : ℝ) := log_infl_le m
        have hsop_u := sopfr_le_composite hu2 hup
        have hsop_m : (sopfr m : ℝ) = 2 + (sopfr u : ℝ) := by
          have : sopfr m = 2 + sopfr u := by
            rw [h2u, sopfr_mul (by norm_num) (by omega), sopfr_prime (by norm_num)]
          exact_mod_cast this
        have h2u_r : (m : ℝ) = 2 * (u : ℝ) := by exact_mod_cast h2u
        linarith only [hlog_infl, hsop_u, hsop_m, h2u_r, hm_lt, htheta_pr, hpr_r]
    · -- m is odd composite!
      apply A331293_le_of_log_le hk2_le
      rw [hA_eq]
      have hlog_infl : Real.log (infl m : ℝ) ≤ 1.15 * (sopfr m : ℝ) := log_infl_le m
      have hsop := sopfr_le_odd_composite hm2 hm_comp h2dvd
      linarith only [hlog_infl, hsop, hm_lt, htheta_pr, hpr_r]
  · -- Case 1: pj > pr_val, so pj >= pr1_val, m < pr1_val < 1.35 * pr_val, and A061395 k >= r + 2!
    have hpj_ge : pr1_val ≤ pj := by
      have hcount_gt : r < Nat.count Nat.Prime pj := by
        by_contra hle; push Not at hle
        have : pj ≤ pr_val := by
          calc pj = Nat.nth Nat.Prime (Nat.count Nat.Prime pj) := (Nat.nth_count hpj).symm
            _ ≤ Nat.nth Nat.Prime r := nth_prime_strictMono.monotone hle
        omega
      calc pr1_val = Nat.nth Nat.Prime (r + 1) := rfl
        _ ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime pj) := nth_prime_strictMono.monotone hcount_gt
        _ = pj := Nat.nth_count hpj
    have hm_lt_pr1 : m < pr1_val := by
      by_contra hge; push Not at hge
      have : pr1_val ^ 2 ≤ k := by nlinarith only [hpm, hpj_ge, hge]
      omega
    have hm_comp : ¬ m.Prime := by
      intro hmp
      have hm_le_pr : m ≤ pr_val := by
        by_contra hgt; push Not at hgt
        have hcount_gt : r < Nat.count Nat.Prime m := by
          by_contra hle; push Not at hle
          have : m ≤ pr_val := by
            calc m = Nat.nth Nat.Prime (Nat.count Nat.Prime m) := (Nat.nth_count hmp).symm
              _ ≤ Nat.nth Nat.Prime r := nth_prime_strictMono.monotone hle
          omega
        have : pr1_val ≤ m := by
          calc pr1_val = Nat.nth Nat.Prime (r + 1) := rfl
            _ ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime m) := nth_prime_strictMono.monotone hcount_gt
            _ = m := Nat.nth_count hmp
        omega
      have := hm_easy.2 hmp
      omega
    have hA_ge : r + 1 ≤ A061395 k := by
      unfold A061395; show r + 1 ≤ Nat.primeCounting pj
      rw [← primeCounting_nth r]
      exact Nat.monotone_primeCounting hpj_gt.le
    have hlog_pj1_ge : Real.log (pr1_val : ℝ) ≤ Real.log (Nat.nth Nat.Prime (A061395 k) : ℝ) :=
      Real.log_le_log hpr1_pos (by exact_mod_cast nth_prime_strictMono.monotone hA_ge)
    apply A331293_le_of_log_le hk2_le
    have hlog_infl : Real.log (infl m : ℝ) ≤ 1.15 * (sopfr m : ℝ) := log_infl_le m
    have hsop := sopfr_le_composite hm2 hm_comp
    have hm_r : (m : ℝ) < 1.35 * (pr_val : ℝ) :=
      lt_trans (by exact_mod_cast hm_lt_pr1) hpr1_lt
    linarith only [hlog_infl, hsop, hm_r, htheta_pr, hlog_pj1_ge, hpr_r]

/-! ## Section 4: Finite verification for `k < 127^2 = 16129` -/

/-! ### Part 4a: Exact computable evaluation of `A331293 k` for `1 ≤ k ≤ 169` -/

private def lpfAuxF : ℕ → ℕ → ℕ
  | _, 0 => 0
  | k, d + 1 => if isPrimeF (d + 1) && Nat.beq (k % (d + 1)) 0 then d + 1 else lpfAuxF k d

private def lpfF (k : ℕ) : ℕ := lpfAuxF k k

private lemma lpfAuxF_eq_sup : ∀ k n,
    (∀ p ∈ k.primeFactors, p ≤ n) →
    (∃ p ∈ k.primeFactors, p ≤ n) →
    lpfAuxF k n = k.primeFactors.sup id := by
  intro k n
  induction n with
  | zero =>
    rintro _ ⟨p, hp, h0⟩
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  | succ d ih =>
    intro hle hex
    unfold lpfAuxF
    by_cases hpd : (d + 1).Prime ∧ (d + 1) ∣ k
    · have hcond : (isPrimeF (d + 1) && Nat.beq (k % (d + 1)) 0) = true := by
        simp [(isPrimeF_iff (d + 1)).mpr hpd.1, Nat.mod_eq_zero_of_dvd hpd.2]
      simp only [hcond, ↓reduceIte]
      have hk0 : k ≠ 0 := by
        obtain ⟨p, hp, _⟩ := hex
        exact (Nat.mem_primeFactors.mp hp).2.2
      have hmem : d + 1 ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨hpd.1, hpd.2, hk0⟩
      apply le_antisymm
      · exact Finset.le_sup (f := id) hmem
      · exact Finset.sup_le fun q hq => hle q hq
    · have hcond : (isPrimeF (d + 1) && Nat.beq (k % (d + 1)) 0) = false := by
        cases h : (isPrimeF (d + 1) && Nat.beq (k % (d + 1)) 0)
        · rfl
        · rw [Bool.and_eq_true] at h
          exact absurd ⟨(isPrimeF_iff (d + 1)).mp h.1, Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h.2)⟩ hpd
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      apply ih
      · intro p hp
        have hp_le := hle p hp
        by_contra hgt; push Not at hgt
        have hp_eq : p = d + 1 := by omega
        rw [hp_eq] at hp
        exact hpd ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp⟩
      · obtain ⟨p, hp, _⟩ := hex
        refine ⟨p, hp, ?_⟩
        have hp_le := hle p hp
        by_contra hgt; push Not at hgt
        have hp_eq : p = d + 1 := by omega
        rw [hp_eq] at hp
        exact hpd ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp⟩

private lemma lpfF_eq {k : ℕ} (hk : 2 ≤ k) : lpfF k = k.primeFactors.sup id := by
  apply lpfAuxF_eq_sup
  · intro p hp; exact Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
  · have hmem : k.minFac ∈ k.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd k, by omega⟩
    exact ⟨k.minFac, hmem, Nat.le_of_dvd (by omega) (Nat.minFac_dvd k)⟩

private def nextPrimeAuxF : ℕ → ℕ → ℕ
  | 0, c => c
  | fuel + 1, c => if isPrimeF c then c else nextPrimeAuxF fuel (c + 1)

private def nextPrimeF (p : ℕ) : ℕ := nextPrimeAuxF (p + 2) (p + 1)

private lemma nextPrimeAuxF_sound : ∀ fuel c,
    (∃ q, c ≤ q ∧ q < c + fuel ∧ q.Prime) →
    (nextPrimeAuxF fuel c).Prime ∧ c ≤ nextPrimeAuxF fuel c ∧
    ∀ q, c ≤ q → q < nextPrimeAuxF fuel c → ¬ q.Prime := by
  intro fuel
  induction fuel with
  | zero => rintro c ⟨q, h1, h2, _⟩; omega
  | succ f ih =>
    intro c hex
    unfold nextPrimeAuxF
    by_cases hc : c.Prime
    · simp only [(isPrimeF_iff c).mpr hc, ↓reduceIte]
      exact ⟨hc, le_refl _, fun q h1 h2 _ => by omega⟩
    · have hf : isPrimeF c = false := by
        cases h : isPrimeF c
        · rfl
        · exact absurd ((isPrimeF_iff c).mp h) hc
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      have hex' : ∃ q, c + 1 ≤ q ∧ q < c + 1 + f ∧ q.Prime := by
        obtain ⟨q, h1, h2, hqp⟩ := hex
        refine ⟨q, ?_, by omega, hqp⟩
        by_contra hlt; push Not at hlt
        have : q = c := by omega
        exact hc (this ▸ hqp)
      obtain ⟨hp, hge, hmin⟩ := ih (c + 1) hex'
      refine ⟨hp, by omega, fun q h1 h2 hqp => ?_⟩
      by_cases hqc : q = c
      · exact hc (hqc ▸ hqp)
      · exact hmin q (by omega) h2 hqp

private lemma nextPrimeF_eq {p : ℕ} (hp : p.Prime) :
    nextPrimeF p = Nat.nth Nat.Prime (Nat.primeCounting p) := by
  set r := Nat.count Nat.Prime p
  have hp_eq : p = Nat.nth Nat.Prime r := (Nat.nth_count hp).symm
  have hpc : Nat.primeCounting p = r + 1 := by rw [hp_eq, primeCounting_nth]
  rw [hpc]
  obtain ⟨q, hqp, hq_gt, hq_le⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  have hex : ∃ q, p + 1 ≤ q ∧ q < p + 1 + (p + 2) ∧ q.Prime :=
    ⟨q, by omega, by omega, hqp⟩
  obtain ⟨hnp, hge, hmin⟩ := nextPrimeAuxF_sound (p + 2) (p + 1) hex
  have hnp_gt : p < nextPrimeF p := hge
  apply le_antisymm
  · have hlt_next : p < Nat.nth Nat.Prime (r + 1) := by
      rw [hp_eq]; exact nth_prime_strictMono (by omega)
    by_contra hgt; push Not at hgt
    exact hmin (Nat.nth Nat.Prime (r + 1)) (by omega) hgt (nth_prime_prime (r + 1))
  · have hcount_gt : r < Nat.count Nat.Prime (nextPrimeF p) := by
      by_contra hle; push Not at hle
      have : nextPrimeF p ≤ p := by
        calc nextPrimeF p = Nat.nth Nat.Prime (Nat.count Nat.Prime (nextPrimeF p)) := (Nat.nth_count hnp).symm
          _ ≤ Nat.nth Nat.Prime r := nth_prime_strictMono.monotone hle
          _ = p := hp_eq.symm
      omega
    calc Nat.nth Nat.Prime (r + 1)
        ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime (nextPrimeF p)) := nth_prime_strictMono.monotone hcount_gt
      _ = nextPrimeF p := Nat.nth_count hnp

private def primF : ℕ → ℕ
  | 0 => 1
  | n + 1 => if isPrimeF (n + 1) then (n + 1) * primF n else primF n

private lemma primF_eq (n : ℕ) : primF n = primorial n := by
  induction n with
  | zero => simp [primF]
  | succ k ih =>
    unfold primF primorial
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hp : Nat.Prime (k + 1)
    · simp only [(isPrimeF_iff (k + 1)).mpr hp, ↓reduceIte, hp]
      rw [Finset.prod_insert (by simp)]
      exact congrArg ((k + 1) * ·) ih
    · have hf : isPrimeF (k + 1) = false := by
        cases h : isPrimeF (k + 1)
        · rfl
        · exact absurd ((isPrimeF_iff (k + 1)).mp h) hp
      simp only [hf, Bool.false_eq_true, ↓reduceIte, hp]
      exact ih

private def inflAuxF : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | _ + 1, 1 => 1
  | fuel + 1, m =>
    let p := minFacF m
    primF p * inflAuxF fuel (m / p)

private def inflF (m : ℕ) : ℕ := inflAuxF m m

private lemma inflAuxF_eq : ∀ fuel m, 1 ≤ m → m ≤ fuel → inflAuxF fuel m = infl m := by
  intro fuel
  induction fuel with
  | zero => intro m h1 h2; omega
  | succ f ih =>
    intro m hm1 hm2
    cases m with
    | zero => omega
    | succ k =>
      cases k with
      | zero => simp [inflAuxF, infl_one]
      | succ j =>
        simp only [inflAuxF]
        have hm'2 : 2 ≤ j + 2 := by omega
        have hmf : minFacF (j + 2) = (j + 2).minFac := minFacF_eq hm'2
        rw [hmf]
        have hpp : (j + 2).minFac.Prime := Nat.minFac_prime (by omega)
        have hdvd : (j + 2).minFac ∣ j + 2 := Nat.minFac_dvd (j + 2)
        have hmul : (j + 2).minFac * ((j + 2) / (j + 2).minFac) = j + 2 := Nat.mul_div_cancel' hdvd
        have hq0 : (j + 2) / (j + 2).minFac ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hmul; omega
        have hq1 : 1 ≤ (j + 2) / (j + 2).minFac := Nat.pos_of_ne_zero hq0
        have hq_le : (j + 2) / (j + 2).minFac ≤ f := by
          have : 2 * ((j + 2) / (j + 2).minFac) ≤ j + 2 := by nlinarith [hpp.two_le]
          omega
        rw [primF_eq, ih ((j + 2) / (j + 2).minFac) hq1 hq_le, ← infl_prime hpp,
          ← infl_mul hpp.ne_zero hq0, hmul]

private lemma inflF_eq {m : ℕ} (hm : 1 ≤ m) : inflF m = infl m :=
  inflAuxF_eq m m hm (le_refl m)

private def valF (k : ℕ) : ℕ :=
  if Nat.ble k 1 then 0 else inflF (k / lpfF k) / nextPrimeF (lpfF k)

private lemma valF_eq {k : ℕ} (hk : 1 ≤ k) : valF k = A331293 k := by
  by_cases hk1 : k = 1
  · subst hk1; simp [valF, A331293_one]
  · have hk2 : 2 ≤ k := by omega
    unfold valF
    have hb : Nat.ble k 1 = false := by
      cases h : Nat.ble k 1
      · rfl
      · have := Nat.ble_eq.mp h; omega
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    rw [A331293_eq_div_quot hk2, lpfF_eq hk2]
    have hmul : k.primeFactors.sup id * (k / k.primeFactors.sup id) = k :=
      Nat.mul_div_cancel' (largestPrimeFactor_dvd hk2)
    have hq0 : k / k.primeFactors.sup id ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hmul; omega
    rw [inflF_eq (Nat.pos_of_ne_zero hq0), nextPrimeF_eq (largestPrimeFactor_prime hk2)]
    rfl

private def smallRecs : List ℕ := [1, 8, 16, 25, 27, 49, 75, 81, 121, 169]

private def checkSmallRecsF : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | steps + 1, k, curMax =>
    let nxt := k + 1
    let v := valF nxt
    let isRec := if Nat.beq nxt 1 then true else Nat.ble (curMax + 1) v
    let expected := smallRecs.contains nxt
    if isRec == expected then
      checkSmallRecsF steps nxt (if isRec then v else curMax)
    else false

private lemma checkSmallRecsF_169 : checkSmallRecsF 169 0 0 = true := by decide +kernel

private lemma checkSmallRecsF_sound : ∀ steps k curMax,
    (∀ j, 1 ≤ j → j ≤ k → A331293 j ≤ curMax) →
    (1 ≤ k → ∃ j, 1 ≤ j ∧ j ≤ k ∧ A331293 j = curMax) →
    checkSmallRecsF steps k curMax = true →
    ∀ m, k < m → m ≤ k + steps → (IsRecord m ↔ m ∈ smallRecs) := by
  intro steps
  induction steps with
  | zero => intro k _ _ _ _ m h1 h2; omega
  | succ s ih =>
    intro k curMax hle hex hchk m hm1 hm2
    unfold checkSmallRecsF at hchk
    dsimp only at hchk
    set nxt := k + 1
    set v := valF nxt
    have hv : v = A331293 nxt := valF_eq (by omega)
    set isRec : Bool := if Nat.beq nxt 1 then true else Nat.ble (curMax + 1) v
    have hrec_iff : isRec = true ↔ IsRecord nxt := by
      show (if Nat.beq nxt 1 then true else Nat.ble (curMax + 1) v) = true ↔ IsRecord nxt
      by_cases h1 : nxt = 1
      · simp only [h1, Nat.beq_refl, ↓reduceIte, true_iff]
        exact ⟨le_refl 1, fun j hj1 hj2 => by omega⟩
      · have hne1 : Nat.beq nxt 1 = false := by
          cases h : Nat.beq nxt 1
          · rfl
          · exact absurd (Nat.beq_eq.mp h) h1
        simp only [hne1, Bool.false_eq_true, ↓reduceIte, Nat.ble_eq, hv]
        constructor
        · intro hlt
          exact ⟨by omega, fun j hj1 hj2 => lt_of_le_of_lt (hle j hj1 (by omega)) (by omega)⟩
        · rintro ⟨_, hlt⟩
          obtain ⟨j, hj1, hj2, hjeq⟩ := hex (by omega)
          have := hlt j hj1 (by omega)
          omega
    by_cases heq : (isRec == smallRecs.contains nxt) = true
    · simp only [heq, ↓reduceIte] at hchk
      have hiff_nxt : IsRecord nxt ↔ nxt ∈ smallRecs := by
        rw [← hrec_iff, beq_iff_eq.mp heq, List.contains_iff_mem]
      by_cases hm : m = nxt
      · subst hm; exact hiff_nxt
      · have hle' : ∀ j, 1 ≤ j → j ≤ nxt →
            A331293 j ≤ if isRec = true then v else curMax := by
          intro j hj1 hj2
          by_cases hjn : j = nxt
          · subst hjn; rw [← hv]
            cases hr : isRec
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hnot : ¬ IsRecord nxt := by rw [← hrec_iff, hr]; decide
              by_cases h1 : nxt = 1
              · exfalso; exact hnot ⟨by omega, fun i hi1 hi2 => by omega⟩
              · have hne1 : Nat.beq nxt 1 = false := by
                  cases h : Nat.beq nxt 1
                  · rfl
                  · exact absurd (Nat.beq_eq.mp h) h1
                have hble : Nat.ble (curMax + 1) v = false := by
                  simpa [isRec, hne1] using hr
                by_contra hgt; push Not at hgt
                have : Nat.ble (curMax + 1) v = true := Nat.ble_eq.mpr (by omega)
                rw [this] at hble; cases hble
            · simp
          · have hjk := hle j hj1 (by omega)
            cases hr : isRec
            · simp [hjk]
            · simp only [↓reduceIte]
              by_cases h1 : nxt = 1
              · omega
              · have hne1 : Nat.beq nxt 1 = false := by
                  cases h : Nat.beq nxt 1
                  · rfl
                  · exact absurd (Nat.beq_eq.mp h) h1
                have hble : curMax + 1 ≤ v := Nat.ble_eq.mp (by simpa [isRec, hne1] using hr)
                omega
        have hex' : 1 ≤ nxt → ∃ j, 1 ≤ j ∧ j ≤ nxt ∧
            A331293 j = if isRec = true then v else curMax := by
          intro _
          cases hr : isRec
          · simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases h1 : nxt = 1
            · exfalso; have : isRec = true := by simp [isRec, h1]
              rw [this] at hr; cases hr
            · obtain ⟨j, hj1, hj2, hjeq⟩ := hex (by omega)
              exact ⟨j, hj1, by omega, hjeq⟩
          · exact ⟨nxt, by omega, le_refl _, by simp [hv]⟩
        exact ih nxt _ hle' hex' hchk m (by omega) (by omega)
    · have hf : (isRec == smallRecs.contains nxt) = false := by
        cases h : (isRec == smallRecs.contains nxt)
        · rfl
        · exact absurd h heq
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at hchk

private lemma small_records_iff {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ 169) :
    IsRecord m ↔ m ∈ smallRecs := by
  have hle : ∀ j, 1 ≤ j → j ≤ 0 → A331293 j ≤ 0 := fun _ h1 h2 => by omega
  have hex : 1 ≤ 0 → ∃ j, 1 ≤ j ∧ j ≤ 0 ∧ A331293 j = 0 := fun h => by omega
  exact checkSmallRecsF_sound 169 0 0 hle hex checkSmallRecsF_169 m (by omega) hm2

/-! ### Part 4b: Fast `log2F` verification for `5 ≤ r ≤ 29` (`169 < k < 16129`) -/

private def lp10F (p : ℕ) : ℕ := log2F (p ^ 10)
private def up10F (p : ℕ) : ℕ := log2F (p ^ 10) + 1

private def lPrim10F : ℕ → ℕ
  | 0 => 0
  | n + 1 => lPrim10F n + if isPrimeF (n + 1) then lp10F (n + 1) else 0

private def uPrim10F : ℕ → ℕ
  | 0 => 0
  | n + 1 => uPrim10F n + if isPrimeF (n + 1) then up10F (n + 1) else 0

private lemma two_pow_lPrim10F_le (n : ℕ) : 2 ^ lPrim10F n ≤ primorial n ^ 10 := by
  induction n with
  | zero => simp [lPrim10F]
  | succ k ih =>
    unfold lPrim10F
    rw [← primF_eq (k + 1), primF, primF_eq]
    by_cases hp : Nat.Prime (k + 1)
    · simp only [(isPrimeF_iff (k + 1)).mpr hp, ↓reduceIte]
      rw [pow_add, mul_pow, mul_comm ((k + 1) ^ 10)]
      have hlp : 2 ^ lp10F (k + 1) ≤ (k + 1) ^ 10 :=
        two_pow_log2F_le (Nat.one_le_pow 10 (k + 1) hp.pos)
      exact Nat.mul_le_mul ih hlp
    · have hf : isPrimeF (k + 1) = false := by
        cases h : isPrimeF (k + 1)
        · rfl
        · exact absurd ((isPrimeF_iff (k + 1)).mp h) hp
      simp only [hf, Bool.false_eq_true, ↓reduceIte, add_zero]
      exact ih

private lemma primorial_pow_le_two_pow_uPrim10F {n : ℕ} (hn : n ≤ 127) :
    primorial n ^ 10 ≤ 2 ^ uPrim10F n := by
  induction n with
  | zero => simp [uPrim10F]
  | succ k ih =>
    unfold uPrim10F
    rw [← primF_eq (k + 1), primF, primF_eq]
    by_cases hp : Nat.Prime (k + 1)
    · simp only [(isPrimeF_iff (k + 1)).mpr hp, ↓reduceIte]
      rw [pow_add, mul_pow, mul_comm ((k + 1) ^ 10)]
      have hlt : (k + 1) ^ 10 < 2 ^ 121 := by
        calc (k + 1) ^ 10 ≤ 127 ^ 10 := Nat.pow_le_pow_left hn 10
          _ < 2 ^ 121 := by norm_num
      have hup : (k + 1) ^ 10 ≤ 2 ^ up10F (k + 1) := (lt_two_pow_log2F_succ hlt).le
      exact Nat.mul_le_mul (ih (by omega)) hup
    · have hf : isPrimeF (k + 1) = false := by
        cases h : isPrimeF (k + 1)
        · rfl
        · exact absurd ((isPrimeF_iff (k + 1)).mp h) hp
      simp only [hf, Bool.false_eq_true, ↓reduceIte, add_zero]
      exact ih (by omega)

-- Fast O(1) lookup table for primes <= 127: (lPrim10F p, uPrim10F p, nextPrimeF p, lp10F p, up10F p)
private def primeInfo : ℕ → ℕ × ℕ × ℕ × ℕ × ℕ
  |   2 => (  10,   11,   3, 10, 11)
  |   3 => (  25,   27,   5, 15, 16)
  |   5 => (  48,   51,   7, 23, 24)
  |   7 => (  76,   80,  11, 28, 29)
  |  11 => ( 110,  115,  13, 34, 35)
  |  13 => ( 147,  153,  17, 37, 38)
  |  17 => ( 187,  194,  19, 40, 41)
  |  19 => ( 229,  237,  23, 42, 43)
  |  23 => ( 274,  283,  29, 45, 46)
  |  29 => ( 322,  332,  31, 48, 49)
  |  31 => ( 371,  382,  37, 49, 50)
  |  37 => ( 423,  435,  41, 52, 53)
  |  41 => ( 476,  489,  43, 53, 54)
  |  43 => ( 530,  544,  47, 54, 55)
  |  47 => ( 585,  600,  53, 55, 56)
  |  53 => ( 642,  658,  59, 57, 58)
  |  59 => ( 700,  717,  61, 58, 59)
  |  61 => ( 759,  777,  67, 59, 60)
  |  67 => ( 819,  838,  71, 60, 61)
  |  71 => ( 880,  900,  73, 61, 62)
  |  73 => ( 941,  962,  79, 61, 62)
  |  79 => (1004, 1026,  83, 63, 64)
  |  83 => (1067, 1090,  89, 63, 64)
  |  89 => (1131, 1155,  97, 64, 65)
  |  97 => (1196, 1221, 101, 65, 66)
  | 101 => (1262, 1288, 103, 66, 67)
  | 103 => (1328, 1355, 107, 66, 67)
  | 107 => (1395, 1423, 109, 67, 68)
  | 109 => (1462, 1491, 113, 67, 68)
  | 113 => (1530, 1560, 127, 68, 69)
  | 127 => (1599, 1630, 131, 69, 70)
  |   _ => (0, 0, 0, 0, 0)

private def lPrimFast (p : ℕ) : ℕ := (primeInfo p).1
private def uPrimFast (p : ℕ) : ℕ := (primeInfo p).2.1
private def npFast (p : ℕ) : ℕ := (primeInfo p).2.2.1
private def lpFast (p : ℕ) : ℕ := (primeInfo p).2.2.2.1
private def upFast (p : ℕ) : ℕ := (primeInfo p).2.2.2.2

private lemma primeInfo_correct : ∀ p : Fin 128,
    isPrimeF p.val = true →
    lPrimFast p.val = lPrim10F p.val ∧
    uPrimFast p.val = uPrim10F p.val ∧
    npFast p.val = nextPrimeF p.val ∧
    lpFast p.val = lp10F p.val ∧
    upFast p.val = up10F p.val := by
  decide +kernel

private lemma lPrimFast_prime : ∀ m : Fin 128,
    lPrimFast m.val ≠ 0 → isPrimeF m.val = true := by
  decide +kernel

private def bigOmega (n : ℕ) : ℕ := n.factorization.sum fun _ e => e

private lemma bigOmega_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    bigOmega (a * b) = bigOmega a + bigOmega b := by
  unfold bigOmega
  rw [Nat.factorization_mul ha hb]
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

private lemma bigOmega_prime {p : ℕ} (hp : p.Prime) : bigOmega p = 1 := by
  simp [bigOmega, hp.factorization]

private lemma three_pow_bigOmega_le {n : ℕ} (hn : 1 ≤ n) (h2 : ¬ 2 ∣ n) :
    3 ^ bigOmega n ≤ n := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  have hprod : n = n.factorization.prod (· ^ ·) := (Nat.prod_factorization_pow_eq_self hn0).symm
  conv_rhs => rw [hprod]
  unfold bigOmega Finsupp.sum Finsupp.prod
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod' fun p hp => ?_
  have hmem : p ∈ n.primeFactors := by rwa [Nat.support_factorization] at hp
  have hpp := Nat.prime_of_mem_primeFactors hmem
  have hp3 : 3 ≤ p := by
    have := hpp.two_le
    by_contra hlt; push Not at hlt
    have : p = 2 := by omega
    exact h2 (this ▸ Nat.dvd_of_mem_primeFactors hmem)
  exact Nat.pow_le_pow_left hp3 _

private def splitOdd : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, rem, _, acc => (rem, acc)
  | f + 1, rem, d, acc =>
    if Nat.ble (rem + 1) (d * d) then (rem, acc)
    else if Nat.beq (rem % d) 0 then
      let q := rem / d
      if Nat.beq q 1 then (d, acc)
      else splitOdd f q d (acc + uPrimFast d)
    else splitOdd f rem (d + 2) acc

private lemma splitOdd_sound : ∀ fuel k rem d acc,
    2 ≤ rem → ¬ 2 ∣ rem → 3 ≤ d → Odd d →
    (∀ q, q.Prime → q < d → ¬ q ∣ rem) →
    (∃ e, 1 ≤ e ∧ e * rem = k ∧ (∀ p ∈ e.primeFactors, p ≤ d) ∧ infl e ^ 10 ≤ 2 ^ acc) →
    rem ≤ 16129 →
    129 + 2 * bigOmega rem ≤ 2 * fuel + d →
    let res := splitOdd fuel rem d acc
    res.1 = k.primeFactors.sup id ∧ infl (k / res.1) ^ 10 ≤ 2 ^ res.2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro k rem d acc hrem2 _ hd3 _ hnodvd ⟨e, he1, hek, he_pf, he_infl⟩ hrem_bd hfuel
    simp only [splitOdd]
    have hd129 : 129 ≤ d := by omega
    have hrem_p : rem.Prime := by
      by_contra hcomp
      have hmf := Nat.minFac_prime (by omega : rem ≠ 1)
      have hsq : rem.minFac ^ 2 ≤ rem := Nat.minFac_sq_le_self (by omega) hcomp
      have hlt : rem.minFac < d := by nlinarith
      exact hnodvd rem.minFac hmf hlt (Nat.minFac_dvd rem)
    have hrem_ge_d : d ≤ rem := by
      by_contra hlt; push Not at hlt
      exact hnodvd rem hrem_p hlt (dvd_refl rem)
    have hsup : rem = k.primeFactors.sup id := by
      have hk2 : 2 ≤ k := by nlinarith
      have hmem : rem ∈ k.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hrem_p, ⟨e, by rw [mul_comm]; exact hek.symm⟩, by omega⟩
      apply le_antisymm
      · exact Finset.le_sup (f := id) hmem
      · refine Finset.sup_le fun p hp => ?_
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hpd : p ∣ e * rem := hek.symm ▸ Nat.dvd_of_mem_primeFactors hp
        rcases hpp.dvd_mul.mp hpd with hpe | hpr
        · have : p ≤ d := he_pf p (Nat.mem_primeFactors.mpr ⟨hpp, hpe, by omega⟩)
          exact le_trans this hrem_ge_d
        · exact Nat.le_of_dvd (by omega) hpr
    have hquot : k / rem = e := by rw [← hek, Nat.mul_div_cancel e (by omega)]
    exact ⟨hsup, hquot ▸ he_infl⟩
  | succ f ih =>
    intro k rem d acc hrem2 hodd_rem hd3 hodd_d hnodvd ⟨e, he1, hek, he_pf, he_infl⟩ hrem_bd hfuel
    unfold splitOdd
    have hk2 : 2 ≤ k := by nlinarith
    by_cases hgt : rem + 1 ≤ d * d
    · have hb : Nat.ble (rem + 1) (d * d) = true := Nat.ble_eq.mpr hgt
      simp only [hb, ↓reduceIte]
      have hrem_p : rem.Prime := by
        by_contra hcomp
        have hmf := Nat.minFac_prime (by omega : rem ≠ 1)
        have hsq : rem.minFac ^ 2 ≤ rem := Nat.minFac_sq_le_self (by omega) hcomp
        have hlt : rem.minFac < d := by nlinarith
        exact hnodvd rem.minFac hmf hlt (Nat.minFac_dvd rem)
      have hrem_ge_d : d ≤ rem := by
        by_contra hlt; push Not at hlt
        exact hnodvd rem hrem_p hlt (dvd_refl rem)
      have hsup : rem = k.primeFactors.sup id := by
        have hmem : rem ∈ k.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hrem_p, ⟨e, by rw [mul_comm]; exact hek.symm⟩, by omega⟩
        apply le_antisymm
        · exact Finset.le_sup (f := id) hmem
        · refine Finset.sup_le fun p hp => ?_
          have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
          have hpd : p ∣ e * rem := hek.symm ▸ Nat.dvd_of_mem_primeFactors hp
          rcases hpp.dvd_mul.mp hpd with hpe | hpr
          · have : p ≤ d := he_pf p (Nat.mem_primeFactors.mpr ⟨hpp, hpe, by omega⟩)
            exact le_trans this hrem_ge_d
          · exact Nat.le_of_dvd (by omega) hpr
      have hquot : k / rem = e := by rw [← hek, Nat.mul_div_cancel e (by omega)]
      exact ⟨hsup, hquot ▸ he_infl⟩
    · have hb : Nat.ble (rem + 1) (d * d) = false := by
        cases h : Nat.ble (rem + 1) (d * d)
        · rfl
        · exact absurd (Nat.ble_eq.mp h) hgt
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have hd_le_127 : d ≤ 127 := by
        have : d * d ≤ 16129 := by omega
        nlinarith
      by_cases hdvd : rem % d = 0
      · have hq : Nat.beq (rem % d) 0 = true := Nat.beq_eq.mpr hdvd
        simp only [hq, ↓reduceIte]
        have hdp : d.Prime := by
          by_contra hcomp
          have hmf := Nat.minFac_prime (by omega : d ≠ 1)
          have hlt : d.minFac < d := by
            have hle : d.minFac ≤ d := Nat.minFac_le (by omega)
            by_contra hge; push Not at hge
            have : d.minFac = d := by omega
            exact hcomp (this ▸ hmf)
          exact hnodvd d.minFac hmf hlt (dvd_trans (Nat.minFac_dvd d) (Nat.dvd_of_mod_eq_zero hdvd))
        set q := rem / d
        have hdq : d * q = rem := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdvd)
        by_cases hq1 : q = 1
        · have hqb : Nat.beq q 1 = true := Nat.beq_eq.mpr hq1
          simp only [hqb, ↓reduceIte]
          have hrem_eq : rem = d := by rw [← hdq, hq1, mul_one]
          have hsup : d = k.primeFactors.sup id := by
            have hmem : d ∈ k.primeFactors :=
              Nat.mem_primeFactors.mpr ⟨hdp, ⟨e, by rw [mul_comm, ← hrem_eq]; exact hek.symm⟩, by omega⟩
            apply le_antisymm
            · exact Finset.le_sup (f := id) hmem
            · refine Finset.sup_le fun p hp => ?_
              have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
              have hpd : p ∣ e * d := (hrem_eq ▸ hek).symm ▸ Nat.dvd_of_mem_primeFactors hp
              rcases hpp.dvd_mul.mp hpd with hpe | hpr
              · exact he_pf p (Nat.mem_primeFactors.mpr ⟨hpp, hpe, by omega⟩)
              · exact Nat.le_of_dvd (by omega) hpr
          have hquot : k / d = e := by rw [← hek, hrem_eq, Nat.mul_div_cancel e (by omega)]
          exact ⟨hsup, hquot ▸ he_infl⟩
        · have hqb : Nat.beq q 1 = false := by
            cases h : Nat.beq q 1
            · rfl
            · exact absurd (Nat.beq_eq.mp h) hq1
          simp only [hqb, Bool.false_eq_true, ↓reduceIte]
          have hq0 : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hdq; omega
          have hq2 : 2 ≤ q := by
            have h1 := Nat.pos_of_ne_zero hq0
            omega
          have hq_odd : ¬ 2 ∣ q := fun h2q => hodd_rem (dvd_trans h2q ⟨d, by rw [mul_comm]; exact hdq.symm⟩)
          have hq_nodvd : ∀ p, p.Prime → p < d → ¬ p ∣ q := fun p hpp hplt hpq =>
            hnodvd p hpp hplt (dvd_trans hpq ⟨d, by rw [mul_comm]; exact hdq.symm⟩)
          have he' : ∃ e', 1 ≤ e' ∧ e' * q = k ∧ (∀ p ∈ e'.primeFactors, p ≤ d) ∧
              infl e' ^ 10 ≤ 2 ^ (acc + uPrimFast d) := by
            refine ⟨e * d, by nlinarith, by rw [mul_assoc, hdq, hek], ?_, ?_⟩
            · intro p hp
              have hpp := Nat.prime_of_mem_primeFactors hp
              have hpd := Nat.dvd_of_mem_primeFactors hp
              rcases hpp.dvd_mul.mp hpd with hpe | hpd'
              · exact he_pf p (Nat.mem_primeFactors.mpr ⟨hpp, hpe, by omega⟩)
              · exact Nat.le_of_dvd (by omega) hpd'
            · rw [infl_mul (by omega) hdp.ne_zero, infl_prime hdp, mul_pow, pow_add]
              have hu_eq : uPrimFast d = uPrim10F d :=
                (primeInfo_correct ⟨d, by omega⟩ ((isPrimeF_iff d).mpr hdp)).2.1
              rw [hu_eq]
              exact Nat.mul_le_mul he_infl (primorial_pow_le_two_pow_uPrim10F hd_le_127)
          have hom : bigOmega rem = 1 + bigOmega q := by
            rw [← hdq, bigOmega_mul hdp.ne_zero hq0, bigOmega_prime hdp]
          exact ih k q d (acc + uPrimFast d) hq2 hq_odd hd3 hodd_d hq_nodvd he' (by nlinarith) (by omega)
      · have hq : Nat.beq (rem % d) 0 = false := by
          cases h : Nat.beq (rem % d) 0
          · rfl
          · exact absurd (Nat.beq_eq.mp h) hdvd
        simp only [hq, Bool.false_eq_true, ↓reduceIte]
        have hnodvd' : ∀ q, q.Prime → q < d + 2 → ¬ q ∣ rem := by
          intro q hqp hqlt hqd
          by_cases hq_lt : q < d
          · exact hnodvd q hqp hq_lt hqd
          · by_cases hq_eq : q = d
            · rw [hq_eq] at hqd; exact hdvd (Nat.mod_eq_zero_of_dvd hqd)
            · have hq_d1 : q = d + 1 := by omega
              obtain ⟨t, rfl⟩ := hodd_d
              have h2q : 2 ∣ q := ⟨t + 1, by omega⟩
              rcases (Nat.dvd_prime hqp).mp h2q with h | h <;> omega
        have he' : ∃ e', 1 ≤ e' ∧ e' * rem = k ∧ (∀ p ∈ e'.primeFactors, p ≤ d + 2) ∧
            infl e' ^ 10 ≤ 2 ^ acc :=
          ⟨e, he1, hek, fun p hp => by have := he_pf p hp; omega, he_infl⟩
        have hodd' : Odd (d + 2) := by obtain ⟨t, rfl⟩ := hodd_d; exact ⟨t + 1, by omega⟩
        exact ih k rem (d + 2) acc hrem2 hodd_rem (by omega) hodd' hnodvd' he' hrem_bd (by omega)

private def splitEven : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, rem, acc => (rem, acc)
  | f + 1, rem, acc =>
    if Nat.beq (rem % 2) 0 then
      let q := rem / 2
      if Nat.beq q 1 then (2, acc)
      else splitEven f q (acc + 11)
    else splitOdd 80 rem 3 acc

private lemma splitEven_sound : ∀ fuel k rem acc,
    2 ≤ rem → rem ≤ 16129 → rem < 2 ^ fuel →
    (∃ e, 1 ≤ e ∧ e * rem = k ∧ (∀ p ∈ e.primeFactors, p ≤ 2) ∧ infl e ^ 10 ≤ 2 ^ acc) →
    let res := splitEven fuel rem acc
    res.1 = k.primeFactors.sup id ∧ infl (k / res.1) ^ 10 ≤ 2 ^ res.2 := by
  intro fuel
  induction fuel with
  | zero => intro k rem acc h1 _ hlt _; omega
  | succ f ih =>
    intro k rem acc hrem2 hrem_bd hlt ⟨e, he1, hek, he_pf, he_infl⟩
    unfold splitEven
    have hk2 : 2 ≤ k := by nlinarith
    by_cases hev : rem % 2 = 0
    · have hq : Nat.beq (rem % 2) 0 = true := Nat.beq_eq.mpr hev
      simp only [hq, ↓reduceIte]
      set q := rem / 2
      have h2q : 2 * q = rem := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hev)
      by_cases hq1 : q = 1
      · have hqb : Nat.beq q 1 = true := Nat.beq_eq.mpr hq1
        simp only [hqb, ↓reduceIte]
        have hrem_eq : rem = 2 := by rw [← h2q, hq1, mul_one]
        have hsup : 2 = k.primeFactors.sup id := by
          have hmem : 2 ∈ k.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ⟨e, by rw [mul_comm, ← hrem_eq]; exact hek.symm⟩, by omega⟩
          apply le_antisymm
          · exact Finset.le_sup (f := id) hmem
          · refine Finset.sup_le fun p hp => ?_
            have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
            have hpd : p ∣ e * 2 := (hrem_eq ▸ hek).symm ▸ Nat.dvd_of_mem_primeFactors hp
            rcases hpp.dvd_mul.mp hpd with hpe | hpr
            · exact he_pf p (Nat.mem_primeFactors.mpr ⟨hpp, hpe, by omega⟩)
            · exact Nat.le_of_dvd (by omega) hpr
        have hquot : k / 2 = e := by rw [← hek, hrem_eq, Nat.mul_div_cancel e (by omega)]
        exact ⟨hsup, hquot ▸ he_infl⟩
      · have hqb : Nat.beq q 1 = false := by
          cases h : Nat.beq q 1
          · rfl
          · exact absurd (Nat.beq_eq.mp h) hq1
        simp only [hqb, Bool.false_eq_true, ↓reduceIte]
        have hq0 : q ≠ 0 := by intro h0; rw [h0, mul_zero] at h2q; omega
        have hq2 : 2 ≤ q := by have := Nat.pos_of_ne_zero hq0; omega
        have hq_lt : q < 2 ^ f := by rw [pow_succ] at hlt; omega
        have he' : ∃ e', 1 ≤ e' ∧ e' * q = k ∧ (∀ p ∈ e'.primeFactors, p ≤ 2) ∧
            infl e' ^ 10 ≤ 2 ^ (acc + 11) := by
          refine ⟨e * 2, by nlinarith, by rw [mul_assoc, h2q, hek], ?_, ?_⟩
          · intro p hp
            have hpp := Nat.prime_of_mem_primeFactors hp
            have hpd := Nat.dvd_of_mem_primeFactors hp
            rcases hpp.dvd_mul.mp hpd with hpe | hpd'
            · exact he_pf p (Nat.mem_primeFactors.mpr ⟨hpp, hpe, by omega⟩)
            · exact Nat.le_of_dvd (by omega) hpd'
          · rw [infl_mul (by omega) (by norm_num), infl_prime Nat.prime_two, mul_pow, pow_add]
            have h2p : primorial 2 ^ 10 ≤ 2 ^ 11 := by decide
            exact Nat.mul_le_mul he_infl h2p
        exact ih k q (acc + 11) hq2 (by omega) hq_lt he'
    · have hq : Nat.beq (rem % 2) 0 = false := by
        cases h : Nat.beq (rem % 2) 0
        · rfl
        · exact absurd (Nat.beq_eq.mp h) hev
      simp only [hq, Bool.false_eq_true, ↓reduceIte]
      have hodd : ¬ 2 ∣ rem := fun h2 => hev (Nat.mod_eq_zero_of_dvd h2)
      have hnodvd : ∀ p, p.Prime → p < 3 → ¬ p ∣ rem := by
        intro p hpp hplt hp2
        have : p = 2 := by have := hpp.two_le; omega
        exact hodd (this ▸ hp2)
      have hom8 : bigOmega rem ≤ 8 := by
        have hpow := three_pow_bigOmega_le (by omega) hodd
        by_contra hgt; push Not at hgt
        have : 3 ^ 9 ≤ 3 ^ bigOmega rem := Nat.pow_le_pow_right (by norm_num) hgt
        omega
      have he' : ∃ e', 1 ≤ e' ∧ e' * rem = k ∧ (∀ p ∈ e'.primeFactors, p ≤ 3) ∧
          infl e' ^ 10 ≤ 2 ^ acc :=
        ⟨e, he1, hek, fun p hp => by have := he_pf p hp; omega, he_infl⟩
      exact splitOdd_sound 80 k rem 3 acc hrem2 hodd (le_refl 3) ⟨1, by omega⟩ hnodvd he' hrem_bd (by omega)

-- Fast checkMidF using O(1) 5-tuple primeInfo table and splitEven/splitOdd!
private def checkMidF : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | steps + 1, k, pr_v, pr1_v =>
    if Nat.beq k (pr1_v * pr1_v) then
      checkMidF steps (k + 1) pr1_v (npFast pr1_v)
    else
      let res := splitEven 16 k 0
      let pj := res.1
      let u_m := res.2
      let m := k / pj
      let ok :=
        if Nat.beq m 1 then true
        else if Nat.ble m pr_v && !Nat.beq (lPrimFast m) 0 then true
        else if Nat.ble pr1_v pj then Nat.ble u_m (lPrimFast pr_v)
        else
          let np := npFast pj
          Nat.ble (u_m + upFast pr1_v) (lPrimFast pr_v + lpFast np)
      if ok then checkMidF steps (k + 1) pr_v pr1_v else false

private lemma runCheckMid_true : checkMidF 15959 170 13 17 = true := by decide +kernel

private lemma checkMidF_sound : ∀ steps k r,
    5 ≤ r → r ≤ 29 →
    Nat.nth Nat.Prime r ^ 2 < k →
    k ≤ Nat.nth Nat.Prime (r + 1) ^ 2 →
    k + steps ≤ 16129 →
    checkMidF steps k (Nat.nth Nat.Prime r) (Nat.nth Nat.Prime (r + 1)) = true →
    ∀ r' k', 5 ≤ r' → r' ≤ 29 →
      Nat.nth Nat.Prime r' ^ 2 < k' → k' < Nat.nth Nat.Prime (r' + 1) ^ 2 →
      k ≤ k' → k' < k + steps →
      A331293 k' ≤ A331293 (Nat.nth Nat.Prime r' ^ 2) := by
  intro steps
  induction steps with
  | zero => intro k r _ _ _ _ _ _ r' k' _ _ _ _ h1 h2; omega
  | succ s ih =>
    intro k r hr5 hr29 hk_gt hk_le hbd hchk r' k' hr'5 hr'29 hk'1 hk'2 hk'ge hk'lt
    have hpr_le : Nat.nth Nat.Prime r ≤ 127 := by
      rw [← nth_prime_thirty]; exact nth_prime_strictMono.monotone (by omega)
    have hpr1_le : Nat.nth Nat.Prime (r + 1) ≤ 127 := by
      rw [← nth_prime_thirty]; exact nth_prime_strictMono.monotone (by omega)
    unfold checkMidF at hchk
    dsimp only at hchk
    by_cases hsq : k = Nat.nth Nat.Prime (r + 1) ^ 2
    · have hsq' : Nat.beq k (Nat.nth Nat.Prime (r + 1) * Nat.nth Nat.Prime (r + 1)) = true := by
        rw [Nat.beq_eq, ← sq]; exact hsq
      simp only [hsq', ↓reduceIte] at hchk
      have hnp_eq : npFast (Nat.nth Nat.Prime (r + 1)) = Nat.nth Nat.Prime (r + 2) := by
        have := (primeInfo_correct ⟨Nat.nth Nat.Prime (r + 1), by omega⟩
          ((isPrimeF_iff _).mpr (nth_prime_prime (r + 1)))).2.2.1
        rw [this, nextPrimeF_eq (nth_prime_prime (r + 1)), primeCounting_nth]
      rw [hnp_eq] at hchk
      have hk'_ne : k' ≠ k := by
        intro heq; subst heq
        rcases lt_trichotomy r' (r + 1) with hlt | heq' | hgt
        · have : Nat.nth Nat.Prime (r' + 1) ≤ Nat.nth Nat.Prime (r + 1) :=
            nth_prime_strictMono.monotone hlt
          nlinarith
        · subst heq'; omega
        · have : Nat.nth Nat.Prime (r + 1) ≤ Nat.nth Nat.Prime r' :=
            nth_prime_strictMono.monotone hgt.le
          nlinarith
      have hr1_29 : r + 1 ≤ 29 := by
        by_contra hgt; push Not at hgt
        have hr_eq : r = 29 := by omega
        subst hr_eq
        have : Nat.nth Nat.Prime 30 = 127 := nth_prime_thirty
        rw [this] at hsq
        omega
      have hk1_le : k + 1 ≤ Nat.nth Nat.Prime (r + 2) ^ 2 := by
        have hlt : Nat.nth Nat.Prime (r + 1) < Nat.nth Nat.Prime (r + 2) :=
          nth_prime_strictMono (by omega)
        nlinarith
      exact ih (k + 1) (r + 1) (by omega) hr1_29
        (by rw [← hsq]; omega) hk1_le (by omega) hchk r' k' hr'5 hr'29 hk'1 hk'2 (by omega) (by omega)
    · have hsq' : Nat.beq k (Nat.nth Nat.Prime (r + 1) * Nat.nth Nat.Prime (r + 1)) = false := by
        cases h : Nat.beq k (Nat.nth Nat.Prime (r + 1) * Nat.nth Nat.Prime (r + 1))
        · rfl
        · have heq := Nat.beq_eq.mp h
          rw [← sq] at heq
          exact absurd heq hsq
      simp only [hsq', Bool.false_eq_true, ↓reduceIte] at hchk
      set res := splitEven 16 k 0
      set pj := res.1
      set u_m := res.2
      set m := k / pj
      set ok : Bool :=
        if Nat.beq m 1 then true
        else if Nat.ble m (Nat.nth Nat.Prime r) && !Nat.beq (lPrimFast m) 0 then true
        else if Nat.ble (Nat.nth Nat.Prime (r + 1)) pj then Nat.ble u_m (lPrimFast (Nat.nth Nat.Prime r))
        else Nat.ble (u_m + upFast (Nat.nth Nat.Prime (r + 1)))
          (lPrimFast (Nat.nth Nat.Prime r) + lpFast (npFast pj))
      have hchk' : (if ok = true then checkMidF s (k + 1) (Nat.nth Nat.Prime r) (Nat.nth Nat.Prime (r + 1)) else false) = true := hchk
      cases hok_val : ok
      · simp [hok_val] at hchk'
      · simp only [hok_val, ↓reduceIte] at hchk'
        by_cases hk'_eq : k' = k
        · have hr'_eq : r' = r := by
            subst hk'_eq
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : Nat.nth Nat.Prime (r' + 1) ≤ Nat.nth Nat.Prime r :=
                nth_prime_strictMono.monotone hlt
              nlinarith
            · have : Nat.nth Nat.Prime (r + 1) ≤ Nat.nth Nat.Prime r' :=
                nth_prime_strictMono.monotone hgt
              nlinarith
          rw [hk'_eq, hr'_eq]
          have hk2 : 2 ≤ k := by have := nth_prime_two_le r; nlinarith
          have hfact := splitEven_sound 16 k k 0 hk2 (by omega) (by omega)
            ⟨1, le_refl 1, one_mul k, by simp, by simp [infl_one]⟩
          have hpj_eq : pj = k.primeFactors.sup id := hfact.1
          have hu_m_bd : infl m ^ 10 ≤ 2 ^ u_m := hfact.2
          have hok : (if Nat.beq m 1 then true
            else if Nat.ble m (Nat.nth Nat.Prime r) && !Nat.beq (lPrimFast m) 0 then true
            else if Nat.ble (Nat.nth Nat.Prime (r + 1)) pj then Nat.ble u_m (lPrimFast (Nat.nth Nat.Prime r))
            else Nat.ble (u_m + upFast (Nat.nth Nat.Prime (r + 1)))
              (lPrimFast (Nat.nth Nat.Prime r) + lpFast (npFast pj))) = true := hok_val
          by_cases hm1 : m = 1
          · exact A331293_le_of_quot_one_or_prime hk_gt (Or.inl (hpj_eq ▸ hm1))
          · have hm1b : Nat.beq m 1 = false := by
              cases h : Nat.beq m 1
              · rfl
              · exact absurd (Nat.beq_eq.mp h) hm1
            simp only [hm1b, Bool.false_eq_true, ↓reduceIte] at hok
            by_cases hmp : (Nat.ble m (Nat.nth Nat.Prime r) && !Nat.beq (lPrimFast m) 0) = true
            · rw [Bool.and_eq_true] at hmp
              have hm_le : m ≤ Nat.nth Nat.Prime r := Nat.ble_eq.mp hmp.1
              have hlp_ne : lPrimFast m ≠ 0 := by
                intro h0; simp [h0] at hmp
              have hm_prime : m.Prime :=
                (isPrimeF_iff m).mp (lPrimFast_prime ⟨m, by omega⟩ hlp_ne)
              exact A331293_le_of_quot_one_or_prime hk_gt (Or.inr ⟨hpj_eq ▸ hm_prime, hpj_eq ▸ hm_le⟩)
            · have hmpf : (Nat.ble m (Nat.nth Nat.Prime r) && !Nat.beq (lPrimFast m) 0) = false := by
                cases h : (Nat.ble m (Nat.nth Nat.Prime r) && !Nat.beq (lPrimFast m) 0)
                · rfl
                · exact absurd h hmp
              simp only [hmpf, Bool.false_eq_true, ↓reduceIte] at hok
              have hlpr : 2 ^ lPrimFast (Nat.nth Nat.Prime r) ≤ pr (r + 1) ^ 10 := by
                have := (primeInfo_correct ⟨Nat.nth Nat.Prime r, by omega⟩
                  ((isPrimeF_iff _).mpr (nth_prime_prime r))).1
                rw [this, pr_eq_primorial r]
                exact two_pow_lPrim10F_le _
              by_cases hpj_big : Nat.nth Nat.Prime (r + 1) ≤ pj
              · have hb : Nat.ble (Nat.nth Nat.Prime (r + 1)) pj = true := Nat.ble_eq.mpr hpj_big
                simp only [hb, ↓reduceIte, Nat.ble_eq] at hok
                have hinfl_le : infl m ≤ pr (r + 1) := by
                  have hpow : infl m ^ 10 ≤ pr (r + 1) ^ 10 :=
                    le_trans hu_m_bd (le_trans (Nat.pow_le_pow_right (by norm_num) hok) hlpr)
                  exact le_of_pow_le_pow_left₀ (by norm_num) (Nat.zero_le _) hpow
                apply A331293_le_of_mul_le hk2
                rw [← hpj_eq]
                have hA_ge : r + 1 ≤ A061395 k := by
                  unfold A061395; rw [← hpj_eq]
                  rw [← primeCounting_nth r]
                  exact Nat.monotone_primeCounting (le_trans (nth_prime_strictMono (by omega : r < r + 1)).le hpj_big)
                exact Nat.mul_le_mul hinfl_le (nth_prime_strictMono.monotone hA_ge)
              · have hb : Nat.ble (Nat.nth Nat.Prime (r + 1)) pj = false := by
                  cases h : Nat.ble (Nat.nth Nat.Prime (r + 1)) pj
                  · rfl
                  · exact absurd (Nat.ble_eq.mp h) hpj_big
                simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.ble_eq] at hok
                push Not at hpj_big
                have hpj_prime : pj.Prime := hpj_eq ▸ largestPrimeFactor_prime hk2
                have hpj_le127 : pj ≤ 127 := by omega
                have hnp_pj : npFast pj = Nat.nth Nat.Prime (A061395 k) := by
                  have := (primeInfo_correct ⟨pj, by omega⟩ ((isPrimeF_iff _).mpr hpj_prime)).2.2.1
                  rw [this, nextPrimeF_eq hpj_prime]
                  unfold A061395; rw [← hpj_eq]
                have hnp_le127 : Nat.nth Nat.Prime (A061395 k) ≤ 127 := by
                  have hlt_count : A061395 k ≤ r + 1 := by
                    unfold A061395; rw [← hpj_eq]
                    have hlt_r1 : pj < Nat.nth Nat.Prime (r + 1) := hpj_big
                    have hle_pr : pj ≤ Nat.nth Nat.Prime r := by
                      by_contra hgt; push Not at hgt
                      have hcnt : r < Nat.count Nat.Prime pj := by
                        by_contra hle; push Not at hle
                        have : pj ≤ Nat.nth Nat.Prime r := by
                          calc pj = Nat.nth Nat.Prime (Nat.count Nat.Prime pj) := (Nat.nth_count hpj_prime).symm
                            _ ≤ Nat.nth Nat.Prime r := nth_prime_strictMono.monotone hle
                        omega
                      have : Nat.nth Nat.Prime (r + 1) ≤ pj := by
                        calc Nat.nth Nat.Prime (r + 1)
                            ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime pj) := nth_prime_strictMono.monotone hcnt
                          _ = pj := Nat.nth_count hpj_prime
                      omega
                    rw [← primeCounting_nth r]
                    exact Nat.monotone_primeCounting hle_pr
                  exact le_trans (nth_prime_strictMono.monotone hlt_count) hpr1_le
                have hup_pr1 : Nat.nth Nat.Prime (r + 1) ^ 10 ≤ 2 ^ upFast (Nat.nth Nat.Prime (r + 1)) := by
                  have := (primeInfo_correct ⟨Nat.nth Nat.Prime (r + 1), by omega⟩
                    ((isPrimeF_iff _).mpr (nth_prime_prime (r + 1)))).2.2.2.2
                  rw [this]
                  have hlt : Nat.nth Nat.Prime (r + 1) ^ 10 < 2 ^ 121 := by
                    calc Nat.nth Nat.Prime (r + 1) ^ 10 ≤ 127 ^ 10 := Nat.pow_le_pow_left hpr1_le 10
                      _ < 2 ^ 121 := by norm_num
                  exact (lt_two_pow_log2F_succ hlt).le
                have hlp_pj1 : 2 ^ lpFast (npFast pj) ≤ Nat.nth Nat.Prime (A061395 k) ^ 10 := by
                  rw [hnp_pj]
                  have := (primeInfo_correct ⟨Nat.nth Nat.Prime (A061395 k), by omega⟩
                    ((isPrimeF_iff _).mpr (nth_prime_prime _))).2.2.2.1
                  rw [this]
                  exact two_pow_log2F_le (Nat.one_le_pow 10 _ (nth_prime_pos _))
                have hpow : (infl m * Nat.nth Nat.Prime (r + 1)) ^ 10 ≤
                    (pr (r + 1) * Nat.nth Nat.Prime (A061395 k)) ^ 10 := by
                  rw [mul_pow, mul_pow]
                  calc infl m ^ 10 * Nat.nth Nat.Prime (r + 1) ^ 10
                      ≤ 2 ^ u_m * 2 ^ upFast (Nat.nth Nat.Prime (r + 1)) := Nat.mul_le_mul hu_m_bd hup_pr1
                    _ = 2 ^ (u_m + upFast (Nat.nth Nat.Prime (r + 1))) := (pow_add _ _ _).symm
                    _ ≤ 2 ^ (lPrimFast (Nat.nth Nat.Prime r) + lpFast (npFast pj)) :=
                        Nat.pow_le_pow_right (by norm_num) hok
                    _ = 2 ^ lPrimFast (Nat.nth Nat.Prime r) * 2 ^ lpFast (npFast pj) :=
                        pow_add _ _ _
                    _ ≤ pr (r + 1) ^ 10 * Nat.nth Nat.Prime (A061395 k) ^ 10 :=
                        Nat.mul_le_mul hlpr hlp_pj1
                apply A331293_le_of_mul_le hk2
                rw [← hpj_eq]
                exact le_of_pow_le_pow_left₀ (by norm_num) (Nat.zero_le _) hpow
        · exact ih (k + 1) r hr5 hr29
            (by omega) (by omega) (by omega) hchk' r' k' hr'5 hr'29 hk'1 hk'2 (by omega) (by omega)

private lemma nth_prime_five : Nat.nth Nat.Prime 5 = 13 := by
  have hcount : Nat.count Nat.Prime 13 = 5 := by decide
  rw [← hcount, Nat.nth_count (by norm_num : Nat.Prime 13)]

private lemma nth_prime_six : Nat.nth Nat.Prime 6 = 17 := by
  have hcount : Nat.count Nat.Prime 17 = 6 := by decide
  rw [← hcount, Nat.nth_count (by norm_num : Nat.Prime 17)]

private lemma no_record_between_mid (r : ℕ) (hr5 : 5 ≤ r) (hr29 : r ≤ 29) (k : ℕ)
    (hk1 : Nat.nth Nat.Prime r ^ 2 < k) (hk2 : k < Nat.nth Nat.Prime (r + 1) ^ 2) :
    A331293 k ≤ A331293 (Nat.nth Nat.Prime r ^ 2) := by
  have h170_le : 170 ≤ k := by
    have : 13 ≤ Nat.nth Nat.Prime r := by
      rw [← nth_prime_five]; exact nth_prime_strictMono.monotone hr5
    nlinarith
  have hk_lt : k < 170 + 15959 := by
    have : Nat.nth Nat.Prime (r + 1) ≤ 127 := by
      rw [← nth_prime_thirty]; exact nth_prime_strictMono.monotone (by omega)
    nlinarith
  have hrun := runCheckMid_true
  rw [← nth_prime_five, ← nth_prime_six] at hrun
  exact checkMidF_sound 15959 170 5
    (le_refl 5) (by norm_num) (by rw [nth_prime_five]; norm_num) (by rw [nth_prime_six]; norm_num)
    (by norm_num) hrun r k hr5 hr29 hk1 hk2 h170_le hk_lt

private lemma no_record_between (r : ℕ) (hr : 5 ≤ r) (k : ℕ)
    (hk1 : Nat.nth Nat.Prime r ^ 2 < k) (hk2 : k < Nat.nth Nat.Prime (r + 1) ^ 2) :
    A331293 k ≤ A331293 (Nat.nth Nat.Prime r ^ 2) := by
  by_cases hr30 : 30 ≤ r
  · exact no_record_between_large r hr30 k hk1 hk2
  · exact no_record_between_mid r hr (by omega) k hk1 hk2

/-! ## Section 5: Strict monotonicity of records at `p_r^2` and final `Nat.nth` identity -/

private lemma A331293_prime_sq_strictMono (r : ℕ) (hr : 4 ≤ r) :
    A331293 (Nat.nth Nat.Prime r ^ 2) < A331293 (Nat.nth Nat.Prime (r + 1) ^ 2) := by
  rw [A331293_prime_sq r, A331293_prime_sq (r + 1)]
  set p1 := Nat.nth Nat.Prime (r + 1)
  set p2 := Nat.nth Nat.Prime (r + 2)
  have hp1_ge : 13 ≤ p1 := by
    rw [← nth_prime_five]; exact nth_prime_strictMono.monotone (by omega)
  have hp2_lt : p2 < 2 * p1 := by
    have hlt : (p2 : ℝ) < 1.35 * (p1 : ℝ) := nth_prime_succ_lt (r + 1) (by omega)
    have : (p2 : ℝ) < 2 * (p1 : ℝ) := by linarith [show (0 : ℝ) < p1 by exact_mod_cast nth_prime_pos (r + 1)]
    exact_mod_cast this
  have hpr_ge : 2310 ≤ pr (r + 1) := by
    rw [pr_eq_primorial r]
    have h11 : 11 ≤ Nat.nth Nat.Prime r := by
      rw [← nth_prime_four]; exact nth_prime_strictMono.monotone hr
    calc 2310 = primorial 11 := by decide
      _ ≤ primorial (Nat.nth Nat.Prime r) := primorial_mono h11
  rw [pr_succ (r + 1)]
  have hmul : (pr (r + 1) / p1 + 1) * p2 ≤ pr (r + 1) * p1 := by
    have hdiv_le : pr (r + 1) / p1 * p1 ≤ pr (r + 1) := Nat.div_mul_le_self _ _
    have h1 : pr (r + 1) / p1 * p2 ≤ 2 * pr (r + 1) := by
      have : pr (r + 1) / p1 * p2 ≤ pr (r + 1) / p1 * (2 * p1) :=
        Nat.mul_le_mul_left _ hp2_lt.le
      nlinarith
    have h2 : p2 ≤ 2 * pr (r + 1) := by
      have hp1_le_pr : p1 ≤ pr (r + 1) := by
        have hlt1 : (p1 : ℝ) < 1.35 * (Nat.nth Nat.Prime r : ℝ) := nth_prime_succ_lt r hr
        have hlt2 : p1 ≤ 2 * Nat.nth Nat.Prime r := by
          have : (p1 : ℝ) ≤ 2 * (Nat.nth Nat.Prime r : ℝ) := by linarith [show (0 : ℝ) ≤ Nat.nth Nat.Prime r by positivity]
          exact_mod_cast this
        have hpr_r_ge2 : 2 ≤ pr r := by
          have h1 : pr 1 ∣ pr r := pr_dvd_of_le (by omega)
          have hp1 : pr 1 = 2 := by simp [pr, Nat.nth_prime_zero_eq_two]
          rw [hp1] at h1
          exact Nat.le_of_dvd (pr_pos r) h1
        rw [pr_succ r]
        nlinarith
      omega
    nlinarith
  have hle : pr (r + 1) / p1 + 1 ≤ pr (r + 1) * p1 / p2 :=
    (Nat.le_div_iff_mul_le (nth_prime_pos (r + 2))).mpr hmul
  exact Nat.lt_of_succ_le hle

private lemma A331293_lt_prime_sq (r : ℕ) (hr : 5 ≤ r) :
    ∀ k, 1 ≤ k → k < Nat.nth Nat.Prime r ^ 2 → A331293 k < A331293 (Nat.nth Nat.Prime r ^ 2) := by
  induction r with
  | zero => omega
  | succ j ih =>
    intro k hk1 hk2
    by_cases hj : j = 4
    · subst hj
      have h169 : Nat.nth Nat.Prime 5 ^ 2 = 169 := by rw [nth_prime_five]; norm_num
      have hrec169 : IsRecord 169 := (small_records_iff (by norm_num) (le_refl 169)).mpr (by simp [smallRecs])
      rw [h169] at hk2 ⊢
      exact hrec169.2 k hk1 hk2
    · have hj5 : 5 ≤ j := by omega
      have hih := ih hj5
      have hmono := A331293_prime_sq_strictMono j (by omega)
      rcases lt_trichotomy k (Nat.nth Nat.Prime j ^ 2) with hlt | heq | hgt
      · exact lt_trans (hih k hk1 hlt) hmono
      · rw [heq]; exact hmono
      · exact lt_of_le_of_lt (no_record_between j hj5 k hgt hk2) hmono

private lemma isRecord_iff_all (m : ℕ) :
    IsRecord m ↔
      m ∈ ({1, 8, 16, 25, 27, 49, 75, 81} : Finset ℕ) ∨
      ∃ r : ℕ, 4 ≤ r ∧ m = Nat.nth Nat.Prime r ^ 2 := by
  by_cases hm0 : m = 0
  · subst hm0
    constructor
    · rintro ⟨h1, _⟩; omega
    · rintro (hmem | ⟨r, hr, heq⟩)
      · simp at hmem
      · have := nth_prime_two_le r; nlinarith
  · have hm1 : 1 ≤ m := by omega
    by_cases hm169 : m ≤ 169
    · rw [small_records_iff hm1 hm169]
      constructor
      · intro hmem
        simp only [smallRecs, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · left; simp
        · left; simp
        · left; simp
        · left; simp
        · left; simp
        · left; simp
        · left; simp
        · left; simp
        · right; exact ⟨4, le_refl 4, by rw [nth_prime_four]; norm_num⟩
        · right; exact ⟨5, by norm_num, by rw [nth_prime_five]; norm_num⟩
      · rintro (hmem | ⟨r, hr, rfl⟩)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        · have hr5 : r ≤ 5 := by
            by_contra hgt; push Not at hgt
            have : 17 ≤ Nat.nth Nat.Prime r := by
              rw [← nth_prime_six]; exact nth_prime_strictMono.monotone hgt
            nlinarith
          interval_cases r
          · rw [nth_prime_four]; decide
          · rw [nth_prime_five]; decide
    · push Not at hm169
      constructor
      · intro hrec
        have hex : ∃ r, 5 ≤ r ∧ m < Nat.nth Nat.Prime (r + 1) ^ 2 := by
          refine ⟨m + 5, by omega, ?_⟩
          have hge : m + 6 ≤ Nat.nth Nat.Prime (m + 6) :=
            StrictMono.id_le nth_prime_strictMono (m + 6)
          nlinarith
        set r := Nat.find hex
        have hr_spec := Nat.find_spec hex
        have hr5 : 5 ≤ r := hr_spec.1
        have hm_lt : m < Nat.nth Nat.Prime (r + 1) ^ 2 := hr_spec.2
        have hpr_le : Nat.nth Nat.Prime r ^ 2 ≤ m := by
          by_cases hr_eq5 : r = 5
          · rw [hr_eq5, nth_prime_five]; omega
          · have hmin := Nat.find_min hex (show r - 1 < r by omega)
            push Not at hmin
            have h1 := hmin (by omega)
            rwa [show r - 1 + 1 = r by omega] at h1
        by_cases hmeq : m = Nat.nth Nat.Prime r ^ 2
        · exact Or.inr ⟨r, by omega, hmeq⟩
        · exfalso
          have hgt : Nat.nth Nat.Prime r ^ 2 < m := by omega
          have hle := no_record_between r hr5 m hgt hm_lt
          have hlt := hrec.2 (Nat.nth Nat.Prime r ^ 2) (by have := nth_prime_two_le r; nlinarith) hgt
          omega
      · rintro (hmem | ⟨r, hr, rfl⟩)
        · exfalso
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        · have hr5 : 5 ≤ r := by
            by_contra hlt; push Not at hlt
            have : r = 4 := by omega
            rw [this, nth_prime_four] at hm169; omega
          exact ⟨by have := nth_prime_two_le r; nlinarith, A331293_lt_prime_sq r hr5⟩

open Classical in
private lemma count_isRecord_prime_sq (r : ℕ) (hr : 4 ≤ r) :
    Nat.count IsRecord (Nat.nth Nat.Prime r ^ 2) = r + 4 := by
  rw [Nat.count_eq_card_filter_range]
  set S1 : Finset ℕ := {1, 8, 16, 25, 27, 49, 75, 81}
  set S2 : Finset ℕ := (Finset.Ico 4 r).image (fun i => Nat.nth Nat.Prime i ^ 2)
  have hEq : (Finset.range (Nat.nth Nat.Prime r ^ 2)).filter IsRecord = S1 ∪ S2 := by
    ext m
    simp only [S2, Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image, Finset.mem_Ico]
    rw [isRecord_iff_all]
    have h121 : 121 ≤ Nat.nth Nat.Prime r ^ 2 := by
      have : 11 ≤ Nat.nth Nat.Prime r := by
        rw [← nth_prime_four]; exact nth_prime_strictMono.monotone hr
      nlinarith
    constructor
    · rintro ⟨hm_lt, hm_s1 | ⟨i, hi4, rfl⟩⟩
      · exact Or.inl hm_s1
      · right
        refine ⟨i, ⟨hi4, ?_⟩, rfl⟩
        by_contra hge; push Not at hge
        have : Nat.nth Nat.Prime r ≤ Nat.nth Nat.Prime i := nth_prime_strictMono.monotone hge
        nlinarith
    · rintro (hm_s1 | ⟨i, ⟨hi4, hir⟩, rfl⟩)
      · refine ⟨?_, Or.inl hm_s1⟩
        have hm81 : m ≤ 81 := by
          simp only [S1, Finset.mem_insert, Finset.mem_singleton] at hm_s1
          rcases hm_s1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        omega
      · refine ⟨?_, Or.inr ⟨i, hi4, rfl⟩⟩
        have hlt : Nat.nth Nat.Prime i < Nat.nth Nat.Prime r := nth_prime_strictMono hir
        nlinarith
  rw [hEq, Finset.card_union_of_disjoint]
  · have hc1 : S1.card = 8 := by decide
    have hc2 : S2.card = r - 4 := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro i j hij
        have hsq : Nat.nth Nat.Prime i = Nat.nth Nat.Prime j := by nlinarith
        exact nth_prime_strictMono.injective hsq
    omega
  · rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [S2, Finset.mem_image, Finset.mem_Ico] at hm2
    obtain ⟨i, ⟨hi4, _⟩, rfl⟩ := hm2
    have h121 : 121 ≤ Nat.nth Nat.Prime i ^ 2 := by
      have : 11 ≤ Nat.nth Nat.Prime i := by
        rw [← nth_prime_four]; exact nth_prime_strictMono.monotone hi4
      nlinarith
    simp only [S1, Finset.mem_insert, Finset.mem_singleton] at hm1
    rcases hm1 with h | h | h | h | h | h | h | h <;> omega

open Classical in
private theorem main_proof :
    ∀ n : ℕ, 9 ≤ n → a n = Nat.nth Nat.Prime (n - 5) ^ 2 := by
  intro n hn
  set r := n - 5
  have hr4 : 4 ≤ r := by omega
  have hrec : IsRecord (Nat.nth Nat.Prime r ^ 2) :=
    (isRecord_iff_all _).mpr (Or.inr ⟨r, hr4, rfl⟩)
  have hcnt : Nat.count IsRecord (Nat.nth Nat.Prime r ^ 2) = n - 1 := by
    rw [count_isRecord_prime_sq r hr4]; omega
  unfold a
  rw [← hcnt, Nat.nth_count hrec]

end ProofA331294

theorem OMA.solution : type_of% @OMA.S_oeis_a331294.main :=
  ProofA331294.main_proof
