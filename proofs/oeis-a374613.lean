import OMAStatements.S_oeis_a374613

open scoped Nat.Prime

namespace OEIS_A374613

/-! ### Section 1: Elementary real, log, exp, and harmonic sum lemmas -/

lemma exp_ge_pow_div_fact {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    x ^ m / (m.factorial : ℝ) ≤ Real.exp x := by
  have h1 : x ^ m / (m.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (m + 1), x ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i : ℕ => x ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self m))
  exact h1.trans (Real.sum_le_exp_of_nonneg hx (m + 1))

lemma log_le_of_le_exp_nat {a : ℝ} {k : ℕ} (ha : 0 < a) (h : a ≤ (2.7 : ℝ) ^ k) :
    Real.log a ≤ k := by
  have hexp : (2.7 : ℝ) ^ k ≤ Real.exp k := by
    have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc (2.7 : ℝ) ^ k ≤ (Real.exp 1) ^ k := by gcongr
      _ = Real.exp ((k : ℝ) * 1) := (Real.exp_nat_mul 1 k).symm
      _ = Real.exp k := by ring_nf
  have hle : a ≤ Real.exp k := h.trans hexp
  calc Real.log a ≤ Real.log (Real.exp k) := Real.log_le_log ha hle
    _ = k := Real.log_exp k

lemma one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  have h : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) h

lemma log_three_lt_two : Real.log 3 < 2 := by
  have h1 : (3 : ℝ) < (2.7 : ℝ) ^ 2 := by norm_num
  have h2 : (2.7 : ℝ) ^ 2 ≤ Real.exp 2 := by
    have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc (2.7 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := by gcongr
      _ = Real.exp ((2 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 2).symm
      _ = Real.exp 2 := by norm_num
  have h3 : (3 : ℝ) < Real.exp 2 := lt_of_lt_of_le h1 h2
  calc Real.log 3 < Real.log (Real.exp 2) := Real.log_lt_log (by norm_num) h3
    _ = 2 := Real.log_exp 2

lemma log_200_le : Real.log 200 ≤ 6 :=
  log_le_of_le_exp_nat (by norm_num) (by norm_num)

lemma log_11664_le : Real.log 11664 ≤ 10 :=
  log_le_of_le_exp_nat (by norm_num) (by norm_num)

lemma log_9_le : Real.log 9 ≤ 3 :=
  log_le_of_le_exp_nat (by norm_num) (by norm_num)

lemma log_24_le : Real.log 24 ≤ 4 :=
  log_le_of_le_exp_nat (by norm_num) (by norm_num)

lemma log_1000_le : Real.log 1000 ≤ 10 :=
  log_le_of_le_exp_nat (by norm_num) (by norm_num)

lemma log_15000_le : Real.log 15000 ≤ 10 :=
  log_le_of_le_exp_nat (by norm_num) (by norm_num)

lemma harmonic_lower (m : ℕ) :
    Real.log (m + 1 : ℝ) ≤ ∑ n ∈ Finset.Icc 1 m, (1 : ℝ) / n := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hdiv : ((m : ℝ) + 2) / ((m : ℝ) + 1) = 1 + 1 / ((m : ℝ) + 1) := by
      field_simp
      ring
    have hlog : Real.log ((m : ℝ) + 2) - Real.log ((m : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
      rw [← Real.log_div hm2.ne' hm1.ne', hdiv]
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / ((m : ℝ) + 1) by positivity)
      linarith
    push_cast
    have h2 : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
    rw [h2]
    linarith

lemma harmonic_upper {m : ℕ} (hm : 1 ≤ m) :
    ∑ n ∈ Finset.Icc 1 m, (1 : ℝ) / n ≤ 1 + Real.log m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hm with h0 | hm1
    · have : m = 0 := by omega
      subst this
      simp
    have hm_ge : 1 ≤ m := by omega
    have ih' := ih hm_ge
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hdiv : (m : ℝ) / ((m : ℝ) + 1) = 1 - 1 / ((m : ℝ) + 1) := by
      field_simp
      ring
    have hlog : Real.log (m : ℝ) - Real.log ((m : ℝ) + 1) ≤ -(1 / ((m : ℝ) + 1)) := by
      rw [← Real.log_div hm_pos.ne' hm1_pos.ne', hdiv]
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (m : ℝ) / ((m : ℝ) + 1) by positivity)
      rw [hdiv] at h
      linarith
    push_cast
    linarith

lemma sum_inv_mul_sub_one_eq (z : ℕ) (hz : 2 ≤ z) :
    ∑ n ∈ Finset.Icc 2 z, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) = 1 - 1 / (z : ℝ) := by
  induction z with
  | zero => omega
  | succ z ih =>
    rcases eq_or_lt_of_le hz with h2 | hz2
    · have : z = 1 := by omega
      subst this
      norm_num
    have hz_ge : 2 ≤ z := by omega
    have ih' := ih hz_ge
    have hIcc : Finset.Icc 2 (z + 1) = insert (z + 1) (Finset.Icc 2 z) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp), ih']
    have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
    have hz1_pos : (0 : ℝ) < (z : ℝ) + 1 := by positivity
    push_cast
    have hz_ne : (z : ℝ) ≠ 0 := hz_pos.ne'
    have hz1_ne : (z : ℝ) + 1 ≠ 0 := hz1_pos.ne'
    have hsplit : (1 : ℝ) / (((z : ℝ) + 1) * ((z : ℝ) + 1 - 1)) =
        1 / (z : ℝ) - 1 / ((z : ℝ) + 1) := by
      have hsub : (z : ℝ) + 1 - 1 = (z : ℝ) := by ring
      rw [hsub]
      field_simp
      ring
    rw [hsplit]
    ring

lemma sum_inv_mul_sub_one_le_one (z : ℕ) :
    ∑ n ∈ Finset.Icc 2 z, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 1 := by
  by_cases hz : 2 ≤ z
  · rw [sum_inv_mul_sub_one_eq z hz]
    have : (0 : ℝ) ≤ 1 / (z : ℝ) := by positivity
    linarith
  · have hEmpty : Finset.Icc 2 z = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hEmpty]
    simp

/-! ### Section 2: Prime reciprocal bounds -/

lemma factorization_le_self {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) :
    n.factorization p ≤ n := by
  by_cases hdiv : p ∣ n
  · have hpow : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
    have hle : p ^ n.factorization p ≤ n := Nat.le_of_dvd hn hpow
    have h2 : n.factorization p < 2 ^ n.factorization p := Nat.lt_two_pow_self
    have hp2 : 2 ≤ p := hp.two_le
    calc n.factorization p ≤ 2 ^ n.factorization p := h2.le
      _ ≤ p ^ n.factorization p := Nat.pow_le_pow_left hp2 _
      _ ≤ n := hle
  · rw [Nat.factorization_eq_zero_of_not_dvd hdiv]
    omega

lemma prod_primesLE_pow_factorization {n z : ℕ} (hn : 1 ≤ n) (hnz : n ≤ z) :
    ∏ p ∈ Nat.primesLE z, p ^ n.factorization p = n := by
  have hn0 : n ≠ 0 := by omega
  have hsub : n.primeFactors ⊆ Nat.primesLE z := by
    intro p hp
    rw [Nat.mem_primesLE]
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hp_le : p ≤ n := Nat.le_of_dvd hn hp_dvd
    exact ⟨hp_le.trans hnz, hp_prime⟩
  rw [← Finset.prod_subset hsub]
  · exact Nat.prod_factorization_pow_eq_self hn0
  · intro p _ hp_not
    have : n.factorization p = 0 := Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hp_not)
    simp [this]

lemma sum_inv_primes_lower {z : ℕ} (hz : 2 ≤ z) :
    Real.log (Real.log (z + 1 : ℝ)) - 1 ≤ ∑ p ∈ Nat.primesLE z, (1 : ℝ) / p := by
  let P := Nat.primesLE z
  let Q : ℝ := ∏ p ∈ P, ∑ e ∈ Finset.range (z + 1), ((1 : ℝ) / p) ^ e
  have hharm : ∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / n ≤ Q := by
    let φ : ℕ → ∀ p ∈ P, ℕ := fun n p _ => n.factorization p
    have hφ_mem : ∀ n ∈ Finset.Icc 1 z, φ n ∈ P.pi (fun _ => Finset.range (z + 1)) := by
      intro n hn
      rw [Finset.mem_pi]
      intro p hp
      rw [Finset.mem_range, Nat.lt_succ_iff]
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hp_prime : p.Prime := (Nat.mem_primesLE.mp hp).2
      exact (factorization_le_self hn1 hp_prime).trans (Finset.mem_Icc.mp hn).2
    have hφ_inj : Set.InjOn φ (Finset.Icc 1 z) := by
      intro m hm n hn hmn
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hm_le : m ≤ z := (Finset.mem_Icc.mp hm).2
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn_le : n ≤ z := (Finset.mem_Icc.mp hn).2
      calc m = ∏ p ∈ P, p ^ m.factorization p := (prod_primesLE_pow_factorization hm1 hm_le).symm
        _ = ∏ p ∈ P.attach, p.1 ^ φ m p.1 p.2 := (Finset.prod_attach P (fun p => p ^ m.factorization p)).symm
        _ = ∏ p ∈ P.attach, p.1 ^ φ n p.1 p.2 := by
            refine Finset.prod_congr rfl fun p _ => ?_
            have := congrFun (congrFun hmn p.1) p.2
            rw [this]
        _ = ∏ p ∈ P, p ^ n.factorization p := Finset.prod_attach P (fun p => p ^ n.factorization p)
        _ = n := prod_primesLE_pow_factorization hn1 hn_le
    have hprod_eq : ∀ n ∈ Finset.Icc 1 z,
        (1 : ℝ) / n = ∏ p ∈ P.attach, ((1 : ℝ) / p.1) ^ φ n p.1 p.2 := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnz : n ≤ z := (Finset.mem_Icc.mp hn).2
      have hnat : (n : ℝ) = ∏ p ∈ P.attach, (p.1 : ℝ) ^ φ n p.1 p.2 := by
        have h : (n : ℝ) = ∏ p ∈ P, (p : ℝ) ^ n.factorization p := by
          exact_mod_cast (prod_primesLE_pow_factorization hn1 hnz).symm
        rw [← Finset.prod_attach P (fun p => (p : ℝ) ^ n.factorization p)] at h
        exact h
      rw [hnat, one_div, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [one_div, inv_pow]
    calc ∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / n
        = ∑ n ∈ Finset.Icc 1 z, ∏ p ∈ P.attach, ((1 : ℝ) / p.1) ^ φ n p.1 p.2 :=
          Finset.sum_congr rfl hprod_eq
      _ = ∑ f ∈ (Finset.Icc 1 z).image φ,
            ∏ p ∈ P.attach, ((1 : ℝ) / p.1) ^ f p.1 p.2 := by
          rw [Finset.sum_image]
          intro m hm n hn hmn
          exact hφ_inj hm hn hmn
      _ ≤ ∑ f ∈ P.pi (fun _ => Finset.range (z + 1)),
            ∏ p ∈ P.attach, ((1 : ℝ) / p.1) ^ f p.1 p.2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro f hf
            rcases Finset.mem_image.mp hf with ⟨n, hn, rfl⟩
            exact hφ_mem n hn
          · intro f _ _
            exact Finset.prod_nonneg fun p _ => by positivity
      _ = Q := (Finset.prod_sum P (fun _ => Finset.range (z + 1)) (fun p e => ((1 : ℝ) / p) ^ e)).symm
  have hQ_upper : Q ≤ Real.exp ((∑ p ∈ P, (1 : ℝ) / p) + 1) := by
    have hfactor : ∀ p ∈ P,
        ∑ e ∈ Finset.range (z + 1), ((1 : ℝ) / p) ^ e ≤
          Real.exp ((1 : ℝ) / p + (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
      intro p hp
      have hp_prime : p.Prime := (Nat.mem_primesLE.mp hp).2
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_prime.two_le
      have hp_pos : (0 : ℝ) < p := by positivity
      have h1sub_pos : (0 : ℝ) < 1 - 1 / (p : ℝ) := by
        rw [sub_pos, div_lt_one hp_pos]
        linarith
      have hgeom : (1 - 1 / (p : ℝ)) * ∑ e ∈ Finset.range (z + 1), ((1 : ℝ) / p) ^ e ≤ 1 := by
        have hmul := mul_geom_sum (1 / (p : ℝ)) (z + 1)
        have hmul' : (1 - 1 / (p : ℝ)) * ∑ e ∈ Finset.range (z + 1), ((1 : ℝ) / p) ^ e =
            1 - ((1 : ℝ) / p) ^ (z + 1) := by
          have : -(1 - 1 / (p : ℝ)) * ∑ e ∈ Finset.range (z + 1), ((1 : ℝ) / p) ^ e =
              -(1 - ((1 : ℝ) / p) ^ (z + 1)) := by
            calc -(1 - 1 / (p : ℝ)) * ∑ e ∈ Finset.range (z + 1), ((1 : ℝ) / p) ^ e
                = (1 / (p : ℝ) - 1) * ∑ e ∈ Finset.range (z + 1), ((1 : ℝ) / p) ^ e := by ring
              _ = ((1 : ℝ) / p) ^ (z + 1) - 1 := by simpa [one_div] using hmul
              _ = -(1 - ((1 : ℝ) / p) ^ (z + 1)) := by ring
          linarith
        rw [hmul']
        have : (0 : ℝ) ≤ ((1 : ℝ) / p) ^ (z + 1) := by positivity
        linarith
      have hinv : ∑ e ∈ Finset.range (z + 1), ((1 : ℝ) / p) ^ e ≤ (1 - 1 / (p : ℝ))⁻¹ := by
        rw [← one_div, le_div_iff₀ h1sub_pos, mul_comm]
        exact hgeom
      have hinv_eq : (1 - 1 / (p : ℝ))⁻¹ = 1 + 1 / ((p : ℝ) - 1) := by
        have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp [hp_pos.ne', hp1]
        ring
      have hsplit : 1 / ((p : ℝ) - 1) = 1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
        have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp [hp_pos.ne', hp1]
        ring
      calc ∑ e ∈ Finset.range (z + 1), ((1 : ℝ) / p) ^ e
          ≤ 1 + 1 / ((p : ℝ) - 1) := hinv.trans_eq hinv_eq
        _ ≤ Real.exp (1 / ((p : ℝ) - 1)) := by linarith [Real.add_one_le_exp (1 / ((p : ℝ) - 1))]
        _ = Real.exp (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by rw [hsplit]
    have hprod_le : Q ≤ ∏ p ∈ P, Real.exp ((1 : ℝ) / p + (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) :=
      Finset.prod_le_prod (fun p _ => Finset.sum_nonneg fun _ _ => by positivity) hfactor
    have hsub_P : P ⊆ Finset.Icc 2 z := by
      intro p hp
      rw [Nat.mem_primesLE] at hp
      exact Finset.mem_Icc.mpr ⟨hp.2.two_le, hp.1⟩
    have htail : ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 := by
      calc ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
          ≤ ∑ n ∈ Finset.Icc 2 z, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub_P fun n hn _ => ?_
            have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
            have : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
            positivity
        _ ≤ 1 := sum_inv_mul_sub_one_le_one z
    calc Q ≤ ∏ p ∈ P, Real.exp ((1 : ℝ) / p + (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := hprod_le
      _ = Real.exp (∑ p ∈ P, ((1 : ℝ) / p + (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))) :=
          (Real.exp_sum P _).symm
      _ = Real.exp ((∑ p ∈ P, (1 : ℝ) / p) + ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
          rw [Finset.sum_add_distrib]
      _ ≤ Real.exp ((∑ p ∈ P, (1 : ℝ) / p) + 1) := by
          gcongr
  have hlogz : (0 : ℝ) < Real.log (z + 1 : ℝ) := by
    apply Real.log_pos
    have : (2 : ℝ) ≤ z := by exact_mod_cast hz
    linarith
  have hmain : Real.log (z + 1 : ℝ) ≤ Real.exp ((∑ p ∈ P, (1 : ℝ) / p) + 1) :=
    (harmonic_lower z).trans (hharm.trans hQ_upper)
  have hlog2 := Real.log_le_log hlogz hmain
  rw [Real.log_exp] at hlog2
  linarith

lemma sum_inv_primes_upper {z : ℕ} (hz : 3 ≤ z) :
    ∑ p ∈ Nat.primesLE z, (1 : ℝ) / p ≤ 9 + 4 * Real.log (Real.log z) := by
  let J := Nat.log 2 z
  have hJ_pos : 1 ≤ J := by
    have : 2 ^ 1 ≤ z := by omega
    exact Nat.le_log_of_pow_le (by norm_num) this
  have hz_lt : z < 2 ^ (J + 1) := Nat.lt_pow_succ_log_self (by norm_num) z
  have h2J_le : 2 ^ J ≤ z := Nat.pow_log_le_self 2 (by omega)
  have hcover : Nat.primesLE z ⊆
      insert 2 ((Finset.Icc 1 J).biUnion (fun j => Nat.primesLE (2 ^ (j + 1)) \ Nat.primesLE (2 ^ j))) := by
    intro p hp
    rw [Nat.mem_primesLE] at hp
    have hp_prime : p.Prime := hp.2
    have hp_le : p ≤ z := hp.1
    by_cases hp2 : p = 2
    · subst hp2; simp
    · have hp_gt2 : 2 < p := lt_of_le_of_ne hp_prime.two_le (Ne.symm hp2)
      let j := Nat.log 2 p
      have hj1 : 1 ≤ j := Nat.le_log_of_pow_le (by norm_num) (by omega)
      have hjJ : j ≤ J := Nat.log_mono_right hp_le
      have hpow_le : 2 ^ j ≤ p := Nat.pow_log_le_self 2 hp_prime.ne_zero
      have hpow_lt : 2 ^ j < p := by
        rcases eq_or_lt_of_le hpow_le with heq | hlt
        · exfalso
          have h2dvd : 2 ∣ p := by
            rw [← heq]
            exact dvd_pow_self 2 (by omega)
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_prime).mp h2dvd
          exact hp2 this.symm
        · exact hlt
      have hlt_pow : p < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
      refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjJ⟩, ?_⟩)
      rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
      refine ⟨⟨hlt_pow.le, hp_prime⟩, ?_⟩
      intro hmem
      omega
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 J : Set ℕ)
      (fun j => Nat.primesLE (2 ^ (j + 1)) \ Nat.primesLE (2 ^ j)) := by
    intro a _ b _ hab
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hpa hpb
    rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE] at hpa hpb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hpow : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hlt
      exact hpb.2 ⟨hpa.1.1.trans hpow, hpa.1.2⟩
    · have hpow : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) hgt
      exact hpa.2 ⟨hpb.1.1.trans hpow, hpb.1.2⟩
  have hnot2 : 2 ∉ (Finset.Icc 1 J).biUnion
      (fun j => Nat.primesLE (2 ^ (j + 1)) \ Nat.primesLE (2 ^ j)) := by
    intro hmem
    rcases Finset.mem_biUnion.mp hmem with ⟨j, hj, hp⟩
    rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE] at hp
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have h2 : 2 ≤ 2 ^ j := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj1
    exact hp.2 ⟨h2, Nat.prime_two⟩
  have hsum_le : ∑ p ∈ Nat.primesLE z, (1 : ℝ) / p ≤
      (1 : ℝ) / 2 + ∑ j ∈ Finset.Icc 1 J,
        ∑ p ∈ Nat.primesLE (2 ^ (j + 1)) \ Nat.primesLE (2 ^ j), (1 : ℝ) / p := by
    calc ∑ p ∈ Nat.primesLE z, (1 : ℝ) / p
        ≤ ∑ p ∈ insert 2 ((Finset.Icc 1 J).biUnion
            (fun j => Nat.primesLE (2 ^ (j + 1)) \ Nat.primesLE (2 ^ j))), (1 : ℝ) / p :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => by positivity)
      _ = (1 : ℝ) / 2 + ∑ p ∈ (Finset.Icc 1 J).biUnion
            (fun j => Nat.primesLE (2 ^ (j + 1)) \ Nat.primesLE (2 ^ j)), (1 : ℝ) / p := by
          rw [Finset.sum_insert hnot2]
          norm_num
      _ = (1 : ℝ) / 2 + ∑ j ∈ Finset.Icc 1 J,
            ∑ p ∈ Nat.primesLE (2 ^ (j + 1)) \ Nat.primesLE (2 ^ j), (1 : ℝ) / p := by
          rw [Finset.sum_biUnion hdisj]
  have hblock : ∀ j ∈ Finset.Icc 1 J,
      ∑ p ∈ Nat.primesLE (2 ^ (j + 1)) \ Nat.primesLE (2 ^ j), (1 : ℝ) / p ≤ 4 / (j : ℝ) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj_pos : (0 : ℝ) < j := by positivity
    have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hdenom_pos : (0 : ℝ) < (2 : ℝ) ^ j * ((j : ℝ) * Real.log 2) := by positivity
    have hterm : ∀ p ∈ Nat.primesLE (2 ^ (j + 1)) \ Nat.primesLE (2 ^ j),
        (1 : ℝ) / p ≤ Real.log p / ((2 : ℝ) ^ j * ((j : ℝ) * Real.log 2)) := by
      intro p hp
      rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE] at hp
      have hp_prime : p.Prime := hp.1.2
      have hp_gt : 2 ^ j < p := by
        by_contra hle
        push Not at hle
        exact hp.2 ⟨hle, hp_prime⟩
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
      have h2j_lt : (2 : ℝ) ^ j < (p : ℝ) := by exact_mod_cast hp_gt
      have hlog_ge : (j : ℝ) * Real.log 2 ≤ Real.log p := by
        have h1 : (2 : ℝ) ^ j ≤ (p : ℝ) := h2j_lt.le
        have h2 := Real.log_le_log (by positivity) h1
        rwa [Real.log_pow] at h2
      rw [div_le_div_iff₀ hp_pos hdenom_pos, one_mul]
      calc (2 : ℝ) ^ j * ((j : ℝ) * Real.log 2)
          ≤ (p : ℝ) * ((j : ℝ) * Real.log 2) := by gcongr
        _ ≤ (p : ℝ) * Real.log p := by gcongr
        _ = Real.log p * p := by ring
    have hsum_theta :
        ∑ p ∈ Nat.primesLE (2 ^ (j + 1)) \ Nat.primesLE (2 ^ j), Real.log p ≤
          Real.log 4 * (2 : ℝ) ^ (j + 1) := by
      calc ∑ p ∈ Nat.primesLE (2 ^ (j + 1)) \ Nat.primesLE (2 ^ j), Real.log p
          ≤ ∑ p ∈ Nat.primesLE (2 ^ (j + 1)), Real.log p := by
            refine Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun p hp _ => ?_
            have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le
            exact Real.log_nonneg hp1
        _ = Chebyshev.theta (2 ^ (j + 1) : ℕ) := (Chebyshev.theta_eq_sum_primesLE_log _).symm
        _ ≤ Real.log 4 * ((2 ^ (j + 1) : ℕ) : ℝ) := Chebyshev.theta_le_log4_mul_x (by positivity)
        _ = Real.log 4 * (2 : ℝ) ^ (j + 1) := by push_cast; rfl
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      have : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]
      norm_num
    calc ∑ p ∈ Nat.primesLE (2 ^ (j + 1)) \ Nat.primesLE (2 ^ j), (1 : ℝ) / p
        ≤ ∑ p ∈ Nat.primesLE (2 ^ (j + 1)) \ Nat.primesLE (2 ^ j),
            Real.log p / ((2 : ℝ) ^ j * ((j : ℝ) * Real.log 2)) := Finset.sum_le_sum hterm
      _ = (∑ p ∈ Nat.primesLE (2 ^ (j + 1)) \ Nat.primesLE (2 ^ j), Real.log p) /
            ((2 : ℝ) ^ j * ((j : ℝ) * Real.log 2)) := (Finset.sum_div _ _ _).symm
      _ ≤ (Real.log 4 * (2 : ℝ) ^ (j + 1)) / ((2 : ℝ) ^ j * ((j : ℝ) * Real.log 2)) := by
          gcongr
      _ = 4 / (j : ℝ) := by
          rw [hlog4, pow_succ]
          field_simp [hlog2_pos.ne', hj_pos.ne']
          ring
  have hsum_J : ∑ j ∈ Finset.Icc 1 J, (4 : ℝ) / j ≤ 4 * (1 + Real.log J) := by
    calc ∑ j ∈ Finset.Icc 1 J, (4 : ℝ) / j
        = 4 * ∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ 4 * (1 + Real.log J) := by
          gcongr
          exact harmonic_upper hJ_pos
  have hlogJ : Real.log J ≤ 1 + Real.log (Real.log z) := by
    have hz3 : (3 : ℝ) ≤ z := by exact_mod_cast hz
    have hlogz_pos : (0 : ℝ) < Real.log z := Real.log_pos (by linarith)
    have hJ_le : (J : ℝ) ≤ 2 * Real.log z := by
      have h1 : (2 : ℝ) ^ J ≤ (z : ℝ) := by exact_mod_cast h2J_le
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow] at h2
      have hlog2 : (0.5 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith
    have hJ_pos' : (0 : ℝ) < J := by positivity
    calc Real.log J ≤ Real.log (2 * Real.log z) := Real.log_le_log hJ_pos' hJ_le
      _ = Real.log 2 + Real.log (Real.log z) := Real.log_mul (by norm_num) hlogz_pos.ne'
      _ ≤ 1 + Real.log (Real.log z) := by
          have : Real.log 2 ≤ 1 := by
            have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
            linarith
          linarith
  calc ∑ p ∈ Nat.primesLE z, (1 : ℝ) / p
      ≤ (1 : ℝ) / 2 + ∑ j ∈ Finset.Icc 1 J,
          ∑ p ∈ Nat.primesLE (2 ^ (j + 1)) \ Nat.primesLE (2 ^ j), (1 : ℝ) / p := hsum_le
    _ ≤ (1 : ℝ) / 2 + ∑ j ∈ Finset.Icc 1 J, (4 : ℝ) / j := by
        gcongr with j hj
        exact hblock j hj
    _ ≤ (1 : ℝ) / 2 + 4 * (1 + Real.log J) := by linarith
    _ ≤ (1 : ℝ) / 2 + 4 * (1 + (1 + Real.log (Real.log z))) := by linarith
    _ ≤ 9 + 4 * Real.log (Real.log z) := by linarith

lemma sum_inv_primeFactors_le {B : ℕ} (hB : 2 ≤ B) :
    ∑ p ∈ B.primeFactors, (1 : ℝ) / p ≤ 2 + Real.log (2 * Real.log B + 1) := by
  have hB_pos : (0 : ℝ) < B := by positivity
  have hlogB_pos : 0 < Real.log B := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  let T : ℕ := Nat.floor (Real.log B / Real.log 2) + 1
  have hT_ge1 : 1 ≤ T := by omega
  have hT_ge_div : Real.log B / Real.log 2 ≤ (T : ℝ) := by
    have := Nat.lt_floor_add_one (Real.log B / Real.log 2)
    push_cast [T]
    exact this.le
  have hT_le : (T : ℝ) ≤ 2 * Real.log B + 1 := by
    have hfl : (Nat.floor (Real.log B / Real.log 2) : ℝ) ≤ Real.log B / Real.log 2 :=
      Nat.floor_le (div_nonneg hlogB_pos.le hlog2_pos.le)
    have hlog2 : (0.5 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hdiv : Real.log B / Real.log 2 ≤ 2 * Real.log B := by
      rw [div_le_iff₀ hlog2_pos]
      nlinarith
    push_cast [T]
    linarith
  let P1 := B.primeFactors.filter (fun p => p ≤ T)
  let P2 := B.primeFactors.filter (fun p => T < p)
  have hsplit : ∑ p ∈ B.primeFactors, (1 : ℝ) / p =
      (∑ p ∈ P1, (1 : ℝ) / p) + (∑ p ∈ P2, (1 : ℝ) / p) := by
    rw [← Finset.sum_filter_add_sum_filter_not B.primeFactors (fun p => p ≤ T)]
    congr 2
    ext p
    simp [P2]
  have hP1 : ∑ p ∈ P1, (1 : ℝ) / p ≤ 1 + Real.log (2 * Real.log B + 1) := by
    have hsub : P1 ⊆ Finset.Icc 1 T := by
      intro p hp
      rw [Finset.mem_filter] at hp
      exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp.1).one_lt.le, hp.2⟩
    calc ∑ p ∈ P1, (1 : ℝ) / p
        ≤ ∑ n ∈ Finset.Icc 1 T, (1 : ℝ) / n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ 1 + Real.log T := harmonic_upper hT_ge1
      _ ≤ 1 + Real.log (2 * Real.log B + 1) := by
          gcongr
  have hcard_le : (B.primeFactors.card : ℝ) ≤ (T : ℝ) := by
    have hprod2 : 2 ^ B.primeFactors.card ≤ ∏ p ∈ B.primeFactors, p := by
      calc 2 ^ B.primeFactors.card = ∏ _p ∈ B.primeFactors, 2 := by simp
        _ ≤ ∏ p ∈ B.primeFactors, p := by
            refine Finset.prod_le_prod' fun p hp => ?_
            exact (Nat.prime_of_mem_primeFactors hp).two_le
    have hprod_le : ∏ p ∈ B.primeFactors, p ≤ B :=
      Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd B)
    have h2_le_B : (2 : ℝ) ^ B.primeFactors.card ≤ (B : ℝ) := by
      exact_mod_cast hprod2.trans hprod_le
    have hlog := Real.log_le_log (by positivity) h2_le_B
    rw [Real.log_pow] at hlog
    have hdiv : (B.primeFactors.card : ℝ) ≤ Real.log B / Real.log 2 :=
      (le_div_iff₀ hlog2_pos).mpr hlog
    exact hdiv.trans hT_ge_div
  have hP2 : ∑ p ∈ P2, (1 : ℝ) / p ≤ 1 := by
    have hT_pos : (0 : ℝ) < T := by positivity
    calc ∑ p ∈ P2, (1 : ℝ) / p
        ≤ ∑ _p ∈ P2, (1 : ℝ) / T := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpT : (T : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
          exact one_div_le_one_div_of_le hT_pos hpT.le
      _ = (P2.card : ℝ) / T := by simp [div_eq_mul_inv]
      _ ≤ (B.primeFactors.card : ℝ) / T := by
          gcongr
          exact Finset.filter_subset _ _
      _ ≤ (T : ℝ) / T := by gcongr
      _ = 1 := div_self hT_pos.ne'
  linarith

/-! ### Section 3: Triple polynomial, roots modulo primes, CRT, and interval counts -/

def triplePoly (h c n : ℕ) : ℕ := n * (n + 2 * h) * (4 * n + c)

def badProd (h : ℕ) : ℕ := h * (4 * h - 1) * (4 * h + 1)

lemma triplePoly_modEq {h c m a b : ℕ} (hab : a ≡ b [MOD m]) :
    triplePoly h c a ≡ triplePoly h c b [MOD m] := by
  unfold triplePoly
  exact (hab.mul (hab.add_right (2 * h))).mul ((hab.mul_left 4).add_right c)

lemma triplePoly_dvd_iff_of_modEq {h c d m a b : ℕ} (hd : d ∣ m) (hab : a ≡ b [MOD m]) :
    d ∣ triplePoly h c a ↔ d ∣ triplePoly h c b := by
  have hmod : triplePoly h c a ≡ triplePoly h c b [MOD d] := (triplePoly_modEq hab).of_dvd hd
  exact Nat.dvd_iff_mod_eq_zero.trans (by rw [hmod]; exact Nat.dvd_iff_mod_eq_zero.symm)

lemma card_roots_mod_prime {h c p : ℕ} (hh : 1 ≤ h) (hc : c = 4 * h - 1 ∨ c = 4 * h + 1)
    (hp : p.Prime) (hp5 : 5 ≤ p) (hndvd : ¬ p ∣ badProd h) :
    ((Finset.range p).filter (fun a => p ∣ triplePoly h c a)).card = 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have hndvd_h : ¬ p ∣ h := fun hd => hndvd (hd.trans (dvd_mul_of_dvd_left (dvd_mul_right h _) _))
  have hndvd_m : ¬ p ∣ 4 * h - 1 := fun hd =>
    hndvd (hd.trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))
  have hndvd_p : ¬ p ∣ 4 * h + 1 := fun hd =>
    hndvd (hd.trans (dvd_mul_left _ _))
  have h4_ne : (4 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp (by simpa using h0)
    have hle : p ≤ 4 := Nat.le_of_dvd (by norm_num) hd
    omega
  have hh_ne : (h : ZMod p) ≠ 0 := by
    intro h0
    exact hndvd_h ((ZMod.natCast_eq_zero_iff h p).mp h0)
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hd
    omega
  have hc_ne : (c : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ c := (ZMod.natCast_eq_zero_iff c p).mp h0
    rcases hc with rfl | rfl <;> contradiction
  let r1 : ZMod p := 0
  let r2 : ZMod p := -(2 * (h : ZMod p))
  let r3 : ZMod p := -((c : ZMod p) * (4 : ZMod p)⁻¹)
  have hr12 : r1 ≠ r2 := by
    dsimp [r1, r2]
    intro heq
    have hmul : (2 : ZMod p) * (h : ZMod p) = 0 := by
      simpa using congrArg Neg.neg heq.symm
    rcases mul_eq_zero.mp hmul with h2 | hh0
    · exact h2_ne h2
    · exact hh_ne hh0
  have hr13 : r1 ≠ r3 := by
    dsimp [r1, r3]
    intro heq
    have hmul : (c : ZMod p) * (4 : ZMod p)⁻¹ = 0 := by
      simpa using congrArg Neg.neg heq.symm
    rcases mul_eq_zero.mp hmul with hc0 | hinv
    · exact hc_ne hc0
    · exact inv_ne_zero h4_ne hinv
  have hr23 : r2 ≠ r3 := by
    dsimp [r2, r3]
    intro heq
    have h8 : (8 : ZMod p) * (h : ZMod p) = (c : ZMod p) := by
      have h1 : 4 * (2 * (h : ZMod p)) = 4 * ((c : ZMod p) * (4 : ZMod p)⁻¹) := by
        have hneg : 2 * (h : ZMod p) = (c : ZMod p) * (4 : ZMod p)⁻¹ :=
          neg_inj.mp heq
        rw [hneg]
      have h4inv : (4 : ZMod p) * (4 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h4_ne
      calc (8 : ZMod p) * (h : ZMod p) = 4 * (2 * (h : ZMod p)) := by ring
        _ = 4 * ((c : ZMod p) * (4 : ZMod p)⁻¹) := h1
        _ = (c : ZMod p) * ((4 : ZMod p) * (4 : ZMod p)⁻¹) := by ring
        _ = (c : ZMod p) := by rw [h4inv, mul_one]
    have hnat : 8 * h = (4 * h - 1) + (4 * h + 1) := by omega
    have hzmod : ((4 * h - 1 : ℕ) : ZMod p) + ((4 * h + 1 : ℕ) : ZMod p) = (c : ZMod p) := by
      have h8' : ((8 * h : ℕ) : ZMod p) = (c : ZMod p) := by simpa [Nat.cast_mul] using h8
      rw [hnat, Nat.cast_add] at h8'
      exact h8'
    rcases hc with rfl | rfl
    · have hp0 : ((4 * h + 1 : ℕ) : ZMod p) = 0 := by linear_combination hzmod
      exact hndvd_p ((ZMod.natCast_eq_zero_iff _ p).mp hp0)
    · have hm0 : ((4 * h - 1 : ℕ) : ZMod p) = 0 := by linear_combination hzmod
      exact hndvd_m ((ZMod.natCast_eq_zero_iff _ p).mp hm0)
  let S : Finset (ZMod p) := {r1, r2, r3}
  have hS_card : S.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hr23]
    · simp [hr12, hr13]
  rw [← hS_card]
  refine Finset.card_bij (fun a _ => (a : ZMod p)) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter, Finset.mem_range] at ha
    have hz : ((triplePoly h c a : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ p).mpr ha.2
    have hpoly : (a : ZMod p) * ((a : ZMod p) + 2 * (h : ZMod p)) *
        (4 * (a : ZMod p) + (c : ZMod p)) = 0 := by
      simpa [triplePoly] using hz
    rcases mul_eq_zero.mp hpoly with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · simp [S, r1, h1]
      · have : (a : ZMod p) = r2 := by dsimp [r2]; linear_combination h2
        simp [S, this]
    · have : (a : ZMod p) = r3 := by
        dsimp [r3]
        have h4a : 4 * (a : ZMod p) = -(c : ZMod p) := by linear_combination h3
        calc (a : ZMod p) = (4 : ZMod p)⁻¹ * (4 * (a : ZMod p)) := by
              rw [← mul_assoc, inv_mul_cancel₀ h4_ne, one_mul]
          _ = (4 : ZMod p)⁻¹ * (-(c : ZMod p)) := by rw [h4a]
          _ = -((c : ZMod p) * (4 : ZMod p)⁻¹) := by ring
      simp [S, this]
  · intro a ha b hb hab
    rw [Finset.mem_filter, Finset.mem_range] at ha hb
    have ha_val : ((a : ZMod p).val) = a := ZMod.val_cast_of_lt ha.1
    have hb_val : ((b : ZMod p).val) = b := ZMod.val_cast_of_lt hb.1
    rw [← ha_val, ← hb_val, hab]
  · intro x hx
    refine ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt x), ?_⟩, ZMod.natCast_zmod_val x⟩
    rw [← ZMod.natCast_eq_zero_iff]
    have hx' : x = r1 ∨ x = r2 ∨ x = r3 := by simpa [S] using hx
    have hpoly : x * (x + 2 * (h : ZMod p)) * (4 * x + (c : ZMod p)) = 0 := by
      rcases hx' with rfl | rfl | rfl
      · simp [r1]
      · simp [r2]
      · simp only [r3]
        have h4 : (4 : ZMod p) * -((c : ZMod p) * (4 : ZMod p)⁻¹) + (c : ZMod p) = 0 := by
          calc (4 : ZMod p) * -((c : ZMod p) * (4 : ZMod p)⁻¹) + (c : ZMod p)
              = -(c : ZMod p) * ((4 : ZMod p) * (4 : ZMod p)⁻¹) + (c : ZMod p) := by ring
            _ = -(c : ZMod p) * 1 + (c : ZMod p) := by rw [mul_inv_cancel₀ h4_ne]
            _ = 0 := by ring
        rw [h4, mul_zero]
    simpa [triplePoly, ZMod.natCast_zmod_val] using hpoly

lemma card_roots_mod_prod {h c : ℕ} {T : Finset ℕ} (hh : 1 ≤ h)
    (hc : c = 4 * h - 1 ∨ c = 4 * h + 1)
    (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p ∧ ¬ p ∣ badProd h) :
    ((Finset.range (∏ p ∈ T, p)).filter (fun a => ∀ p ∈ T, p ∣ triplePoly h c a)).card =
      3 ^ T.card := by
  induction T using Finset.induction_on with
  | empty =>
    simp
  | @insert p T hp_not ih =>
    have hp_info := hT p (Finset.mem_insert_self p T)
    have hT_info : ∀ q ∈ T, q.Prime ∧ 5 ≤ q ∧ ¬ q ∣ badProd h := fun q hq =>
      hT q (Finset.mem_insert_of_mem hq)
    have ih' := ih hT_info
    let M := ∏ q ∈ T, q
    have hM_pos : 0 < M := Finset.prod_pos fun q hq => (hT_info q hq).1.pos
    have hp_pos : 0 < p := hp_info.1.pos
    have hcop : Nat.Coprime p M := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hne : p ≠ q := fun heq => hp_not (heq ▸ hq)
      exact (Nat.coprime_primes hp_info.1 (hT_info q hq).1).mpr hne
    rw [Finset.prod_insert hp_not, Finset.card_insert_of_notMem hp_not, pow_succ', ← ih',
      ← card_roots_mod_prime hh hc hp_info.1 hp_info.2.1 hp_info.2.2]
    let Rp := (Finset.range p).filter (fun a => p ∣ triplePoly h c a)
    let RT := (Finset.range M).filter (fun a => ∀ q ∈ T, q ∣ triplePoly h c a)
    let R := (Finset.range (p * M)).filter (fun a => ∀ q ∈ insert p T, q ∣ triplePoly h c a)
    change R.card = Rp.card * RT.card
    rw [← Finset.card_product]
    refine Finset.card_bij (fun a _ => (a % p, a % M)) ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_range] at ha
      rw [Finset.mem_product]
      constructor
      · rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨Nat.mod_lt a hp_pos, ?_⟩
        have hmod : a ≡ a % p [MOD p] := (Nat.mod_modEq a p).symm
        exact (triplePoly_dvd_iff_of_modEq dvd_rfl hmod).mp (ha.2 p (Finset.mem_insert_self p T))
      · rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨Nat.mod_lt a hM_pos, fun q hq => ?_⟩
        have hmod : a ≡ a % M [MOD M] := (Nat.mod_modEq a M).symm
        have hqdvd : q ∣ M := Finset.dvd_prod_of_mem id hq
        exact (triplePoly_dvd_iff_of_modEq hqdvd hmod).mp (ha.2 q (Finset.mem_insert_of_mem hq))
    · intro a ha b hb hab
      rw [Finset.mem_filter, Finset.mem_range] at ha hb
      have hpair := Prod.ext_iff.mp hab
      have hmodp : a ≡ b [MOD p] := hpair.1
      have hmodM : a ≡ b [MOD M] := hpair.2
      have hmod : a ≡ b [MOD p * M] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmodp, hmodM⟩
      exact Nat.ModEq.eq_of_lt_of_lt hmod ha.1 hb.1
    · rintro ⟨a, b⟩ hab
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_range,
        Finset.mem_filter, Finset.mem_range] at hab
      let cr := Nat.chineseRemainder hcop a b
      refine ⟨cr.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (Nat.chineseRemainder_lt_mul hcop a b hp_pos.ne' hM_pos.ne'), fun q hq => ?_⟩, ?_⟩
      · rcases Finset.mem_insert.mp hq with rfl | hqT
        · exact (triplePoly_dvd_iff_of_modEq dvd_rfl cr.2.1).mpr hab.1.2
        · have hqdvd : q ∣ M := Finset.dvd_prod_of_mem id hqT
          exact (triplePoly_dvd_iff_of_modEq hqdvd cr.2.2).mpr (hab.2.2 q hqT)
      · exact Prod.ext
          (by
            have hm1 : cr.1 % p = a % p := cr.2.1
            rw [Nat.mod_eq_of_lt hab.1.1] at hm1
            exact hm1)
          (by
            have hm2 : cr.1 % M = b % M := cr.2.2
            rw [Nat.mod_eq_of_lt hab.2.1] at hm2
            exact hm2)

lemma count_mod_eq_approx {N M a : ℕ} (hM : 0 < M) (ha : a < M) :
    |(((Finset.range N).filter (fun n => n % M = a)).card : ℝ) - (N : ℝ) / M| ≤ 1 := by
  let q := N / M + if a < N % M then 1 else 0
  have hcard : ((Finset.range N).filter (fun n => n % M = a)).card = q := by
    rw [← Finset.card_range q]
    refine (Finset.card_bij (fun n _ => n / M) ?_ ?_ ?_).symm.symm
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_range] at hn
      rw [Finset.mem_range]
      have hdiv : n = M * (n / M) + a := by
        rw [← hn.2]
        exact (Nat.div_add_mod n M).symm
      have hN : N = M * (N / M) + N % M := (Nat.div_add_mod N M).symm
      have hNmod : N % M < M := Nat.mod_lt N hM
      by_cases hlt : a < N % M
      · simp only [q, if_pos hlt]
        have : M * (n / M) < M * (N / M + 1) := by
          rw [mul_add, mul_one]
          omega
        exact Nat.lt_of_mul_lt_mul_left this
      · simp only [q, if_neg hlt]
        have : M * (n / M) < M * (N / M) := by omega
        exact Nat.lt_of_mul_lt_mul_left this
    · intro n₁ hn₁ n₂ hn₂ heq
      rw [Finset.mem_filter] at hn₁ hn₂
      have h1 : n₁ = M * (n₁ / M) + a := by rw [← hn₁.2]; exact (Nat.div_add_mod n₁ M).symm
      have h2 : n₂ = M * (n₂ / M) + a := by rw [← hn₂.2]; exact (Nat.div_add_mod n₂ M).symm
      rw [h1, h2, heq]
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨M * k + a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, ?_⟩
      · have hN : N = M * (N / M) + N % M := (Nat.div_add_mod N M).symm
        by_cases hlt : a < N % M
        · simp only [q, if_pos hlt] at hk
          have : M * k ≤ M * (N / M) := Nat.mul_le_mul_left M (Nat.lt_succ_iff.mp hk)
          omega
        · simp only [q, if_neg hlt] at hk
          have : M * (k + 1) ≤ M * (N / M) := Nat.mul_le_mul_left M hk
          rw [mul_add, mul_one] at this
          omega
      · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
      · rw [Nat.mul_add_div hM, Nat.div_eq_of_lt ha, add_zero]
  rw [hcard]
  have hq_lower : ((N / M : ℕ) : ℝ) ≤ (q : ℝ) := by
    dsimp [q]
    split_ifs <;> push_cast <;> linarith
  have hq_upper : (q : ℝ) ≤ ((N / M : ℕ) : ℝ) + 1 := by
    dsimp [q]
    split_ifs <;> push_cast <;> linarith
  have hM_pos : (0 : ℝ) < M := by positivity
  have hdiv_lower : ((N / M : ℕ) : ℝ) ≤ (N : ℝ) / M := by
    rw [le_div_iff₀ hM_pos]
    exact_mod_cast (show (N / M) * M ≤ N by rw [mul_comm]; exact Nat.mul_div_le N M)
  have hdiv_upper : (N : ℝ) / M ≤ ((N / M : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ hM_pos]
    have hlt : N < M * (N / M + 1) := by
      have := Nat.div_add_mod N M
      have := Nat.mod_lt N hM
      nlinarith
    exact_mod_cast (show (N : ℕ) ≤ (N / M + 1) * M by rw [mul_comm]; exact hlt.le)
  rw [abs_le]
  constructor <;> linarith

lemma count_div_triplePoly_approx {h c N : ℕ} {T : Finset ℕ} (hh : 1 ≤ h)
    (hc : c = 4 * h - 1 ∨ c = 4 * h + 1)
    (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p ∧ ¬ p ∣ badProd h) :
    |(((Finset.range (N + 1)).filter (fun n => ∀ p ∈ T, p ∣ triplePoly h c n)).card : ℝ) -
        (3 : ℝ) ^ T.card / (∏ p ∈ T, (p : ℝ)) * (N + 1 : ℝ)| ≤ (3 : ℝ) ^ T.card := by
  let M := ∏ p ∈ T, p
  have hM_pos : 0 < M := Finset.prod_pos fun p hp => (hT p hp).1.pos
  let R := (Finset.range M).filter (fun a => ∀ p ∈ T, p ∣ triplePoly h c a)
  have hR_card : R.card = 3 ^ T.card := card_roots_mod_prod hh hc hT
  have hpart : (Finset.range (N + 1)).filter (fun n => ∀ p ∈ T, p ∣ triplePoly h c n) =
      R.biUnion (fun a => (Finset.range (N + 1)).filter (fun n => n % M = a)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion, R]
    constructor
    · rintro ⟨hn, hdvd⟩
      refine ⟨n % M, ⟨Nat.mod_lt n hM_pos, fun p hp => ?_⟩, hn, rfl⟩
      have hmod : n ≡ n % M [MOD M] := (Nat.mod_modEq n M).symm
      exact (triplePoly_dvd_iff_of_modEq (Finset.dvd_prod_of_mem id hp) hmod).mp (hdvd p hp)
    · rintro ⟨a, ⟨_, hdvd⟩, hn, rfl⟩
      refine ⟨hn, fun p hp => ?_⟩
      have hmod : n ≡ n % M [MOD M] := (Nat.mod_modEq n M).symm
      exact (triplePoly_dvd_iff_of_modEq (Finset.dvd_prod_of_mem id hp) hmod).mpr (hdvd p hp)
  have hdisj : Set.PairwiseDisjoint (R : Set ℕ)
      (fun a => (Finset.range (N + 1)).filter (fun n => n % M = a)) := by
    intro a _ b _ hab
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hna hnb
    rw [Finset.mem_filter] at hna hnb
    exact hab (hna.2.symm.trans hnb.2)
  have hcard_eq :
      (((Finset.range (N + 1)).filter (fun n => ∀ p ∈ T, p ∣ triplePoly h c n)).card : ℝ) =
        ∑ a ∈ R, (((Finset.range (N + 1)).filter (fun n => n % M = a)).card : ℝ) := by
    rw [hpart, Finset.card_biUnion hdisj]
    push_cast
    rfl
  have hprod_cast : (M : ℝ) = ∏ p ∈ T, (p : ℝ) := by
    dsimp [M]
    push_cast
    rfl
  have hmain_eq : (3 : ℝ) ^ T.card / (∏ p ∈ T, (p : ℝ)) * (N + 1 : ℝ) =
      ∑ _a ∈ R, (N + 1 : ℝ) / (M : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, hR_card, ← hprod_cast]
    push_cast
    ring
  rw [hcard_eq, hmain_eq, ← Finset.sum_sub_distrib]
  calc |∑ a ∈ R, ((((Finset.range (N + 1)).filter (fun n => n % M = a)).card : ℝ) -
          (N + 1 : ℝ) / (M : ℝ))|
      ≤ ∑ a ∈ R, |(((Finset.range (N + 1)).filter (fun n => n % M = a)).card : ℝ) -
          (N + 1 : ℝ) / (M : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ R, (1 : ℝ) := by
        refine Finset.sum_le_sum fun a ha => ?_
        have ha_lt : a < M := (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
        simpa using count_mod_eq_approx (N := N + 1) hM_pos ha_lt
    _ = (3 : ℝ) ^ T.card := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, hR_card]
        push_cast
        rfl

/-! ### Section 4: Brun's pure sieve -/

lemma alt_choose_sum {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    ∑ j ∈ Finset.range (r + 1), (-1 : ℝ) ^ j * (Nat.choose m j : ℝ) =
      (-1 : ℝ) ^ r * (Nat.choose (m - 1) r : ℝ) := by
  have hm_eq : m = (m - 1) + 1 := by omega
  induction r with
  | zero =>
    simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih, hm_eq, Nat.choose_succ_succ (m - 1) r]
    push_cast
    ring

lemma bonferroni_upper {α : Type*} [DecidableEq α] (A : Finset α) (k : ℕ) :
    (if A = ∅ then (1 : ℝ) else 0) ≤
      ∑ T ∈ A.powerset.filter (fun T => T.card ≤ 2 * k), (-1 : ℝ) ^ T.card := by
  by_cases hA : A = ∅
  · subst hA
    simp [Finset.filter_singleton]
  · rw [if_neg hA]
    have hcard_pos : 1 ≤ A.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA)
    have hpart : A.powerset.filter (fun T => T.card ≤ 2 * k) =
        (Finset.range (2 * k + 1)).biUnion A.powersetCard := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard, Nat.lt_succ_iff]
      constructor
      · rintro ⟨hsub, hle⟩
        exact ⟨T.card, hle, hsub, rfl⟩
      · rintro ⟨j, hj, hsub, rfl⟩
        exact ⟨hsub, hj⟩
    have hdisj : Set.PairwiseDisjoint (Finset.range (2 * k + 1) : Set ℕ) A.powersetCard := by
      intro i _ j _ hij
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro T hi hj
      rw [Finset.mem_powersetCard] at hi hj
      exact hij (hi.2.symm.trans hj.2)
    rw [hpart, Finset.sum_biUnion hdisj]
    have hterm : ∀ j ∈ Finset.range (2 * k + 1),
        ∑ T ∈ A.powersetCard j, (-1 : ℝ) ^ T.card =
          (-1 : ℝ) ^ j * (Nat.choose A.card j : ℝ) := by
      intro j _
      calc ∑ T ∈ A.powersetCard j, (-1 : ℝ) ^ T.card
          = ∑ _T ∈ A.powersetCard j, (-1 : ℝ) ^ j := by
            refine Finset.sum_congr rfl fun T hT => ?_
            rw [(Finset.mem_powersetCard.mp hT).2]
        _ = (A.powersetCard j).card * (-1 : ℝ) ^ j := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (-1 : ℝ) ^ j * (Nat.choose A.card j : ℝ) := by
            rw [Finset.card_powersetCard, mul_comm]
    rw [Finset.sum_congr rfl hterm, alt_choose_sum hcard_pos (2 * k)]
    have heven : (-1 : ℝ) ^ (2 * k) = 1 := by
      rw [pow_mul]
      norm_num
    rw [heven, one_mul]
    positivity

lemma prod_one_sub_eq_sum_powerset {α : Type*} [DecidableEq α] (P : Finset α) (f : α → ℝ) :
    ∏ p ∈ P, (1 - f p) = ∑ T ∈ P.powerset, (-1 : ℝ) ^ T.card * ∏ p ∈ T, f p := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    rw [Finset.prod_insert hp, ih, Finset.powerset_insert]
    have hdisj : Disjoint P.powerset (P.powerset.image (insert p)) := by
      rw [Finset.disjoint_left]
      intro T hT1 hT2
      rw [Finset.mem_powerset] at hT1
      rcases Finset.mem_image.mp hT2 with ⟨S, _, rfl⟩
      exact hp (hT1 (Finset.mem_insert_self p S))
    rw [Finset.sum_union hdisj, Finset.sum_image]
    · have h1 : (1 - f p) * ∑ T ∈ P.powerset, (-1 : ℝ) ^ T.card * ∏ q ∈ T, f q =
          (∑ T ∈ P.powerset, (-1 : ℝ) ^ T.card * ∏ q ∈ T, f q) +
            ∑ T ∈ P.powerset, (-1 : ℝ) ^ (insert p T).card * ∏ q ∈ insert p T, f q := by
        rw [sub_mul, one_mul, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun T hT => ?_
        have hpT : p ∉ T := fun h => hp ((Finset.mem_powerset.mp hT) h)
        rw [Finset.card_insert_of_notMem hpT, Finset.prod_insert hpT, pow_succ]
        ring
      exact h1
    · intro S₁ hS₁ S₂ hS₂ heq
      have hp1 : p ∉ S₁ := fun h => hp ((Finset.mem_powerset.mp hS₁) h)
      have hp2 : p ∉ S₂ := fun h => hp ((Finset.mem_powerset.mp hS₂) h)
      have h1 : (insert p S₁).erase p = (insert p S₂).erase p := congrArg (fun S => S.erase p) heq
      rwa [Finset.erase_insert hp1, Finset.erase_insert hp2] at h1

lemma powersetCard_prod_le {α : Type*} [DecidableEq α] (P : Finset α) (f : α → ℝ)
    (hf : ∀ p ∈ P, 0 ≤ f p) :
    ∀ j : ℕ, (j.factorial : ℝ) * ∑ T ∈ P.powersetCard j, ∏ p ∈ T, f p ≤ (∑ p ∈ P, f p) ^ j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep : ((j + 1 : ℕ) : ℝ) * ∑ T ∈ P.powersetCard (j + 1), ∏ q ∈ T, f q =
        ∑ T' ∈ P.powersetCard j, (∏ q ∈ T', f q) * ∑ p ∈ P \ T', f p := by
      have hLHS : ((j + 1 : ℕ) : ℝ) * ∑ T ∈ P.powersetCard (j + 1), ∏ q ∈ T, f q =
          ∑ T ∈ P.powersetCard (j + 1), ∑ p ∈ T, f p * ∏ q ∈ T.erase p, f q := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T hT => ?_
        have hcard : T.card = j + 1 := (Finset.mem_powersetCard.mp hT).2
        calc ((j + 1 : ℕ) : ℝ) * ∏ q ∈ T, f q
            = ∑ _p ∈ T, ∏ q ∈ T, f q := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard]
          _ = ∑ p ∈ T, f p * ∏ q ∈ T.erase p, f q := by
              refine Finset.sum_congr rfl fun p hp => ?_
              exact (Finset.mul_prod_erase T f hp).symm
      have hRHS : ∑ T' ∈ P.powersetCard j, (∏ q ∈ T', f q) * ∑ p ∈ P \ T', f p =
          ∑ T' ∈ P.powersetCard j, ∑ p ∈ P \ T', f p * ∏ q ∈ T', f q := by
        refine Finset.sum_congr rfl fun T' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => mul_comm _ _
      rw [hLHS, hRHS, Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun ⟨T, p⟩ _ => ⟨T.erase p, p⟩) ?_ ?_ ?_ ?_
      · rintro ⟨T, p⟩ hTp
        rw [Finset.mem_sigma, Finset.mem_powersetCard] at hTp
        rcases hTp with ⟨⟨hTP, hcard⟩, hpT⟩
        rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff]
        refine ⟨⟨(Finset.erase_subset p T).trans hTP, ?_⟩, hTP hpT, Finset.notMem_erase p T⟩
        rw [Finset.card_erase_of_mem hpT, hcard]
        omega
      · rintro ⟨T₁, p₁⟩ h1 ⟨T₂, p₂⟩ h2 heq
        rw [Finset.mem_sigma] at h1 h2
        have hpair := Sigma.ext_iff.mp heq
        have hp_eq : p₁ = p₂ := by
          have := hpair.2
          simpa using this
        subst hp_eq
        have herase : T₁.erase p₁ = T₂.erase p₁ := hpair.1
        have hp1 : p₁ ∈ T₁ := h1.2
        have hp2 : p₁ ∈ T₂ := h2.2
        have hT_eq : T₁ = T₂ := by
          rw [← Finset.insert_erase hp1, ← Finset.insert_erase hp2, herase]
        subst hT_eq
        rfl
      · rintro ⟨T', p⟩ hT'p
        rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hT'p
        rcases hT'p with ⟨⟨hT'P, hcard⟩, hpP, hpT'⟩
        refine ⟨⟨insert p T', p⟩, ?_, ?_⟩
        · rw [Finset.mem_sigma, Finset.mem_powersetCard]
          refine ⟨⟨Finset.insert_subset_iff.mpr ⟨hpP, hT'P⟩, ?_⟩, Finset.mem_insert_self p T'⟩
          rw [Finset.card_insert_of_notMem hpT', hcard]
        · ext1
          · exact Finset.erase_insert hpT'
          · rfl
      · rintro ⟨T, p⟩ _
        rfl
    have hbound : ∑ T' ∈ P.powersetCard j, (∏ q ∈ T', f q) * ∑ p ∈ P \ T', f p ≤
        (∑ p ∈ P, f p) * ∑ T' ∈ P.powersetCard j, ∏ q ∈ T', f q := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun T' hT' => ?_
      have hT'P : T' ⊆ P := (Finset.mem_powersetCard.mp hT').1
      have hprod_nn : 0 ≤ ∏ q ∈ T', f q := Finset.prod_nonneg fun q hq => hf q (hT'P hq)
      have hsdiff : ∑ p ∈ P \ T', f p ≤ ∑ p ∈ P, f p :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun p hp _ => hf p hp
      calc (∏ q ∈ T', f q) * ∑ p ∈ P \ T', f p
          ≤ (∏ q ∈ T', f q) * ∑ p ∈ P, f p := mul_le_mul_of_nonneg_left hsdiff hprod_nn
        _ = (∑ p ∈ P, f p) * ∏ q ∈ T', f q := mul_comm _ _
    have hsum_nn : 0 ≤ ∑ p ∈ P, f p := Finset.sum_nonneg hf
    calc ((j + 1).factorial : ℝ) * ∑ T ∈ P.powersetCard (j + 1), ∏ q ∈ T, f q
        = (j.factorial : ℝ) * (((j + 1 : ℕ) : ℝ) * ∑ T ∈ P.powersetCard (j + 1), ∏ q ∈ T, f q) := by
          rw [Nat.factorial_succ]
          push_cast
          ring
      _ = (j.factorial : ℝ) * ∑ T' ∈ P.powersetCard j, (∏ q ∈ T', f q) * ∑ p ∈ P \ T', f p := by
          rw [hstep]
      _ ≤ (j.factorial : ℝ) * ((∑ p ∈ P, f p) * ∑ T' ∈ P.powersetCard j, ∏ q ∈ T', f q) := by
          gcongr
      _ = (∑ p ∈ P, f p) * ((j.factorial : ℝ) * ∑ T' ∈ P.powersetCard j, ∏ q ∈ T', f q) := by
          ring
      _ ≤ (∑ p ∈ P, f p) * (∑ p ∈ P, f p) ^ j := by gcongr
      _ = (∑ p ∈ P, f p) ^ (j + 1) := by rw [pow_succ']

lemma tail_sum_le_exp_neg {U : ℝ} {k M : ℕ} (hU : 0 ≤ U) (hk : 4 * U ≤ (2 * k : ℝ)) :
    ∑ j ∈ Finset.Icc (2 * k + 1) M, U ^ j / (j.factorial : ℝ) ≤ Real.exp (-U) := by
  have hterm : ∀ j ∈ Finset.Icc (2 * k + 1) M,
      U ^ j / (j.factorial : ℝ) ≤ ((1 : ℝ) / 3) ^ (2 * k + 1) * ((3 * U) ^ j / (j.factorial : ℝ)) := by
    intro j hj
    have hj_ge : 2 * k + 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hpow : ((1 : ℝ) / 3) ^ j ≤ ((1 : ℝ) / 3) ^ (2 * k + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hj_ge
    have heq : U ^ j / (j.factorial : ℝ) = ((1 : ℝ) / 3) ^ j * ((3 * U) ^ j / (j.factorial : ℝ)) := by
      have hmul : ((1 : ℝ) / 3) ^ j * (3 * U) ^ j = U ^ j := by
        rw [← mul_pow]
        ring_nf
      calc U ^ j / (j.factorial : ℝ)
          = (((1 : ℝ) / 3) ^ j * (3 * U) ^ j) / (j.factorial : ℝ) := by rw [hmul]
        _ = ((1 : ℝ) / 3) ^ j * ((3 * U) ^ j / (j.factorial : ℝ)) := by ring
    rw [heq]
    gcongr
  have hsum_exp : ∑ j ∈ Finset.Icc (2 * k + 1) M, (3 * U) ^ j / (j.factorial : ℝ) ≤
      Real.exp (3 * U) := by
    have hsub : Finset.Icc (2 * k + 1) M ⊆ Finset.range (M + 1) := by
      intro j hj
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact (Finset.mem_Icc.mp hj).2
    calc ∑ j ∈ Finset.Icc (2 * k + 1) M, (3 * U) ^ j / (j.factorial : ℝ)
        ≤ ∑ j ∈ Finset.range (M + 1), (3 * U) ^ j / (j.factorial : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ Real.exp (3 * U) := Real.sum_le_exp_of_nonneg (by positivity) (M + 1)
  have hpow_exp : ((1 : ℝ) / 3) ^ (2 * k + 1) = Real.exp (-((2 * k + 1 : ℕ) : ℝ) * Real.log 3) := by
    have h13 : (1 : ℝ) / 3 = Real.exp (-Real.log 3) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
    rw [h13, ← Real.exp_nat_mul]
    congr 1
    ring
  have harg : 3 * U - ((2 * k + 1 : ℕ) : ℝ) * Real.log 3 ≤ -U := by
    have hlog3 := one_lt_log_three
    have hk' : 4 * U ≤ ((2 * k + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have hk_nn : (0 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  calc ∑ j ∈ Finset.Icc (2 * k + 1) M, U ^ j / (j.factorial : ℝ)
      ≤ ∑ j ∈ Finset.Icc (2 * k + 1) M,
          ((1 : ℝ) / 3) ^ (2 * k + 1) * ((3 * U) ^ j / (j.factorial : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = ((1 : ℝ) / 3) ^ (2 * k + 1) *
          ∑ j ∈ Finset.Icc (2 * k + 1) M, (3 * U) ^ j / (j.factorial : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ ((1 : ℝ) / 3) ^ (2 * k + 1) * Real.exp (3 * U) := by gcongr
    _ = Real.exp (-((2 * k + 1 : ℕ) : ℝ) * Real.log 3) * Real.exp (3 * U) := by rw [hpow_exp]
    _ = Real.exp (3 * U - ((2 * k + 1 : ℕ) : ℝ) * Real.log 3) := by
        rw [← Real.exp_add]
        congr 1
        ring
    _ ≤ Real.exp (-U) := by gcongr

lemma choose_le_pow_self (m j : ℕ) : Nat.choose m j ≤ m ^ j := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
    cases m with
    | zero => simp
    | succ m =>
      calc Nat.choose (m + 1) (j + 1) ≤ (m + 1) * Nat.choose m j := by
            have hdiv : (m + 1) * Nat.choose m j = Nat.choose (m + 1) (j + 1) * (j + 1) :=
              Nat.add_one_mul_choose_eq m j
            have h1 : Nat.choose (m + 1) (j + 1) * 1 ≤ Nat.choose (m + 1) (j + 1) * (j + 1) :=
              Nat.mul_le_mul_left _ (by omega)
            omega
        _ ≤ (m + 1) * (m + 1) ^ j := by
            gcongr
            exact (ih m).trans (Nat.pow_le_pow_left (by omega) j)
        _ = (m + 1) ^ (j + 1) := by rw [pow_succ']

lemma brun_sieve_triple {h c z k N : ℕ} (hh : 1 ≤ h) (hc : c = 4 * h - 1 ∨ c = 4 * h + 1)
    (hz : 1 ≤ z)
    (hk : 4 * (∑ p ∈ (Finset.Icc 5 z).filter (fun p => p.Prime ∧ ¬ p ∣ badProd h), (3 : ℝ) / p) ≤
      (2 * k : ℝ)) :
    (((Finset.range (N + 1)).filter
      (fun n => n.Prime ∧ (n + 2 * h).Prime ∧ (4 * n + c).Prime)).card : ℝ) ≤
      (z + 1 : ℝ) +
        2 * (N + 1 : ℝ) * Real.exp (-(∑ p ∈ (Finset.Icc 5 z).filter
          (fun p => p.Prime ∧ ¬ p ∣ badProd h), (3 : ℝ) / p)) +
        (2 * k + 1 : ℝ) * (3 * (z : ℝ)) ^ (2 * k) := by
  let P := (Finset.Icc 5 z).filter (fun p => p.Prime ∧ ¬ p ∣ badProd h)
  let U : ℝ := ∑ p ∈ P, (3 : ℝ) / p
  have hU_nn : 0 ≤ U := Finset.sum_nonneg fun _ _ => by positivity
  have hP_info : ∀ p ∈ P, p.Prime ∧ 5 ≤ p ∧ ¬ p ∣ badProd h := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    exact ⟨hp.2.1, hp.1.1, hp.2.2⟩
  have hP_card : P.card ≤ z := by
    calc P.card ≤ (Finset.Icc 5 z).card := Finset.card_filter_le _ _
      _ ≤ (Finset.Icc 1 z).card := Finset.card_le_card (Finset.Icc_subset_Icc (by omega) le_rfl)
      _ = z := by simp
  let S := (Finset.range (N + 1)).filter
    (fun n => n.Prime ∧ (n + 2 * h).Prime ∧ (4 * n + c).Prime)
  let S_small := S.filter (fun n => n ≤ z)
  let S_large := S.filter (fun n => z < n)
  have hS_split : (S.card : ℝ) = (S_small.card : ℝ) + (S_large.card : ℝ) := by
    have hnat : S.card = S_small.card + S_large.card := by
      have h := Finset.card_filter_add_card_filter_not (s := S) (fun n => n ≤ z)
      simpa [S_small, S_large, not_le] using h.symm
    exact_mod_cast hnat
  have hsmall_le : (S_small.card : ℝ) ≤ (z + 1 : ℝ) := by
    have hsub : S_small ⊆ Finset.range (z + 1) := by
      intro n hn
      rw [Finset.mem_filter] at hn
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact hn.2
    have hcard : S_small.card ≤ z + 1 :=
      (Finset.card_le_card hsub).trans_eq (Finset.card_range (z + 1))
    exact_mod_cast hcard
  let K := P.powerset.filter (fun T => T.card ≤ 2 * k)
  have hlarge_le : (S_large.card : ℝ) ≤
      ∑ T ∈ K, (-1 : ℝ) ^ T.card *
        (((Finset.range (N + 1)).filter (fun n => ∀ p ∈ T, p ∣ triplePoly h c n)).card : ℝ) := by
    have hpt : ∀ n ∈ Finset.range (N + 1),
        (if n ∈ S_large then (1 : ℝ) else 0) ≤
          ∑ T ∈ K, if ∀ p ∈ T, p ∣ triplePoly h c n then (-1 : ℝ) ^ T.card else 0 := by
      intro n hn
      let A := P.filter (fun p => p ∣ triplePoly h c n)
      have hbonf := bonferroni_upper A k
      have hA_eq : ∑ T ∈ A.powerset.filter (fun T => T.card ≤ 2 * k), (-1 : ℝ) ^ T.card =
          ∑ T ∈ K, if ∀ p ∈ T, p ∣ triplePoly h c n then (-1 : ℝ) ^ T.card else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext T
        simp only [Finset.mem_filter, Finset.mem_powerset, K, A]
        constructor
        · rintro ⟨hTA, hcard⟩
          refine ⟨⟨fun p hp => (Finset.mem_filter.mp (hTA hp)).1, hcard⟩, fun p hp =>
            (Finset.mem_filter.mp (hTA hp)).2⟩
        · rintro ⟨⟨hTP, hcard⟩, hdvd⟩
          exact ⟨fun p hp => Finset.mem_filter.mpr ⟨hTP hp, hdvd p hp⟩, hcard⟩
      rw [hA_eq] at hbonf
      by_cases hn_large : n ∈ S_large
      · rw [if_pos hn_large]
        have hn_info := Finset.mem_filter.mp hn_large
        have hn_S := Finset.mem_filter.mp hn_info.1
        have hn_gt : z < n := hn_info.2
        have hA_empty : A = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro p hpA
          rw [Finset.mem_filter] at hpA
          have hpP := hpA.1
          have hp_prime := (hP_info p hpP).1
          have hp_le : p ≤ z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpP).1).2
          have hdvd := hpA.2
          unfold triplePoly at hdvd
          rcases hp_prime.dvd_mul.mp hdvd with h12 | h3
          · rcases hp_prime.dvd_mul.mp h12 with h1 | h2
            · have heq := (Nat.prime_dvd_prime_iff_eq hp_prime hn_S.2.1).mp h1
              omega
            · have heq := (Nat.prime_dvd_prime_iff_eq hp_prime hn_S.2.2.1).mp h2
              omega
          · have heq := (Nat.prime_dvd_prime_iff_eq hp_prime hn_S.2.2.2).mp h3
            omega
        simpa [hA_empty] using hbonf
      · rw [if_neg hn_large]
        by_cases hA_empty : A = ∅
        · have h1 : (0 : ℝ) ≤ 1 := by norm_num
          exact h1.trans (by simpa [hA_empty] using hbonf)
        · simpa [hA_empty] using hbonf
    have hS_sub : S_large ⊆ Finset.range (N + 1) := fun n hn =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
    calc (S_large.card : ℝ)
        = ∑ n ∈ Finset.range (N + 1), if n ∈ S_large then (1 : ℝ) else 0 := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS_sub,
            Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ n ∈ Finset.range (N + 1),
            ∑ T ∈ K, if ∀ p ∈ T, p ∣ triplePoly h c n then (-1 : ℝ) ^ T.card else 0 :=
          Finset.sum_le_sum hpt
      _ = ∑ T ∈ K, ∑ n ∈ Finset.range (N + 1),
            if ∀ p ∈ T, p ∣ triplePoly h c n then (-1 : ℝ) ^ T.card else 0 :=
          Finset.sum_comm
      _ = ∑ T ∈ K, (-1 : ℝ) ^ T.card *
            (((Finset.range (N + 1)).filter (fun n => ∀ p ∈ T, p ∣ triplePoly h c n)).card : ℝ) := by
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  let mainT : Finset ℕ → ℝ := fun T =>
    (-1 : ℝ) ^ T.card * ((3 : ℝ) ^ T.card / (∏ p ∈ T, (p : ℝ)) * (N + 1 : ℝ))
  let errT : Finset ℕ → ℝ := fun T =>
    (-1 : ℝ) ^ T.card *
      ((((Finset.range (N + 1)).filter (fun n => ∀ p ∈ T, p ∣ triplePoly h c n)).card : ℝ) -
        (3 : ℝ) ^ T.card / (∏ p ∈ T, (p : ℝ)) * (N + 1 : ℝ))
  have hdecomp :
      ∑ T ∈ K, (-1 : ℝ) ^ T.card *
        (((Finset.range (N + 1)).filter (fun n => ∀ p ∈ T, p ∣ triplePoly h c n)).card : ℝ) =
      (∑ T ∈ K, mainT T) + (∑ T ∈ K, errT T) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ => ?_
    dsimp [mainT, errT]
    ring
  have hmain_bound : ∑ T ∈ K, mainT T ≤ 2 * (N + 1 : ℝ) * Real.exp (-U) := by
    let f : ℕ → ℝ := fun p => (3 : ℝ) / p
    have hf_nn : ∀ p ∈ P, 0 ≤ f p := fun _ _ => by positivity
    have hmain_rew : ∀ T : Finset ℕ,
        (-1 : ℝ) ^ T.card * ((3 : ℝ) ^ T.card / (∏ p ∈ T, (p : ℝ))) =
          (-1 : ℝ) ^ T.card * ∏ p ∈ T, f p := by
      intro T
      rw [Finset.prod_div_distrib, Finset.prod_const]
    have hprod_split :
        ∑ T ∈ K, (-1 : ℝ) ^ T.card * ∏ p ∈ T, f p =
          (∏ p ∈ P, (1 - f p)) -
            ∑ T ∈ P.powerset.filter (fun T => 2 * k < T.card),
              (-1 : ℝ) ^ T.card * ∏ p ∈ T, f p := by
      rw [prod_one_sub_eq_sum_powerset P f]
      have hsplit := Finset.sum_filter_add_sum_filter_not P.powerset (fun T => T.card ≤ 2 * k)
        (fun T => (-1 : ℝ) ^ T.card * ∏ p ∈ T, f p)
      have hnot : P.powerset.filter (fun T => ¬ T.card ≤ 2 * k) =
          P.powerset.filter (fun T => 2 * k < T.card) := by
        ext T
        simp [not_le]
      rw [hnot] at hsplit
      change (∑ T ∈ K, (-1 : ℝ) ^ T.card * ∏ p ∈ T, f p) +
        (∑ T ∈ P.powerset.filter (fun T => 2 * k < T.card),
          (-1 : ℝ) ^ T.card * ∏ p ∈ T, f p) = _ at hsplit
      linarith
    have hprod_le : ∏ p ∈ P, (1 - f p) ≤ Real.exp (-U) := by
      have hterm : ∀ p ∈ P, 1 - f p ≤ Real.exp (-f p) := fun p _ => by
        linarith [Real.add_one_le_exp (-f p)]
      have h0 : ∀ p ∈ P, 0 ≤ 1 - f p := by
        intro p hp
        have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (hP_info p hp).2.1
        have hp_pos : (0 : ℝ) < p := by linarith
        dsimp [f]
        rw [sub_nonneg, div_le_one hp_pos]
        linarith
      calc ∏ p ∈ P, (1 - f p) ≤ ∏ p ∈ P, Real.exp (-f p) := Finset.prod_le_prod h0 hterm
        _ = Real.exp (∑ p ∈ P, -f p) := (Real.exp_sum P _).symm
        _ = Real.exp (-U) := by rw [Finset.sum_neg_distrib]
    have htail_le :
        -∑ T ∈ P.powerset.filter (fun T => 2 * k < T.card),
            (-1 : ℝ) ^ T.card * ∏ p ∈ T, f p ≤ Real.exp (-U) := by
      have habs :
          -∑ T ∈ P.powerset.filter (fun T => 2 * k < T.card),
              (-1 : ℝ) ^ T.card * ∏ p ∈ T, f p ≤
            ∑ T ∈ P.powerset.filter (fun T => 2 * k < T.card), ∏ p ∈ T, f p := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun T hT => ?_
        have hTP : T ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
        have hprod_nn : 0 ≤ ∏ p ∈ T, f p := Finset.prod_nonneg fun p hp => hf_nn p (hTP hp)
        have hneg : -((-1 : ℝ) ^ T.card) ≤ 1 := by
          rcases neg_one_pow_eq_or ℝ T.card with h | h <;> rw [h] <;> norm_num
        calc -((-1 : ℝ) ^ T.card * ∏ p ∈ T, f p)
            = (-((-1 : ℝ) ^ T.card)) * ∏ p ∈ T, f p := by ring
          _ ≤ 1 * ∏ p ∈ T, f p := mul_le_mul_of_nonneg_right hneg hprod_nn
          _ = ∏ p ∈ T, f p := one_mul _
      have hpart : P.powerset.filter (fun T => 2 * k < T.card) =
          (Finset.Icc (2 * k + 1) P.card).biUnion P.powersetCard := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
          Finset.mem_Icc, Finset.mem_powersetCard]
        constructor
        · rintro ⟨hTP, hgt⟩
          exact ⟨T.card, ⟨hgt, Finset.card_le_card hTP⟩, hTP, rfl⟩
        · rintro ⟨j, ⟨hj1, _⟩, hTP, rfl⟩
          exact ⟨hTP, hj1⟩
      have hdisj : Set.PairwiseDisjoint (Finset.Icc (2 * k + 1) P.card : Set ℕ) P.powersetCard := by
        intro i _ j _ hij
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro T hi hj
        rw [Finset.mem_powersetCard] at hi hj
        exact hij (hi.2.symm.trans hj.2)
      have hsum_j : ∑ T ∈ P.powerset.filter (fun T => 2 * k < T.card), ∏ p ∈ T, f p ≤
          ∑ j ∈ Finset.Icc (2 * k + 1) P.card, U ^ j / (j.factorial : ℝ) := by
        rw [hpart, Finset.sum_biUnion hdisj]
        refine Finset.sum_le_sum fun j _ => ?_
        have hfact := powersetCard_prod_le P f hf_nn j
        have hfact_pos : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
        rw [le_div_iff₀ hfact_pos, mul_comm]
        exact hfact
      exact habs.trans (hsum_j.trans (tail_sum_le_exp_neg hU_nn hk))
    calc ∑ T ∈ K, mainT T
        = (N + 1 : ℝ) * ∑ T ∈ K, (-1 : ℝ) ^ T.card * ((3 : ℝ) ^ T.card / (∏ p ∈ T, (p : ℝ))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun T _ => ?_
          dsimp [mainT]
          ring
      _ = (N + 1 : ℝ) * ∑ T ∈ K, (-1 : ℝ) ^ T.card * ∏ p ∈ T, f p := by
          congr 1
          exact Finset.sum_congr rfl fun T _ => hmain_rew T
      _ = (N + 1 : ℝ) * ((∏ p ∈ P, (1 - f p)) -
            ∑ T ∈ P.powerset.filter (fun T => 2 * k < T.card),
              (-1 : ℝ) ^ T.card * ∏ p ∈ T, f p) := by rw [hprod_split]
      _ ≤ (N + 1 : ℝ) * (Real.exp (-U) + Real.exp (-U)) := by
          gcongr
          linarith
      _ = 2 * (N + 1 : ℝ) * Real.exp (-U) := by ring
  have herr_bound : ∑ T ∈ K, errT T ≤ (2 * k + 1 : ℝ) * (3 * (z : ℝ)) ^ (2 * k) := by
    have hterm_err : ∀ T ∈ K, errT T ≤ (3 : ℝ) ^ T.card := by
      intro T hT
      have hTP : T ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
      have hT_info : ∀ p ∈ T, p.Prime ∧ 5 ≤ p ∧ ¬ p ∣ badProd h := fun p hp => hP_info p (hTP hp)
      have happrox := count_div_triplePoly_approx (N := N) hh hc hT_info
      have herr_abs : |errT T| ≤ (3 : ℝ) ^ T.card := by
        dsimp [errT]
        rw [abs_mul]
        have h1 : |(-1 : ℝ) ^ T.card| = 1 := by
          rcases neg_one_pow_eq_or ℝ T.card with h1 | h1 <;> rw [h1] <;> norm_num
        rw [h1, one_mul]
        exact happrox
      exact le_trans (le_abs_self _) herr_abs
    have hK_part : K = (Finset.range (2 * k + 1)).biUnion P.powersetCard := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard, Nat.lt_succ_iff, K]
      constructor
      · rintro ⟨hTP, hcard⟩
        exact ⟨T.card, hcard, hTP, rfl⟩
      · rintro ⟨j, hj, hTP, rfl⟩
        exact ⟨hTP, hj⟩
    have hK_disj : Set.PairwiseDisjoint (Finset.range (2 * k + 1) : Set ℕ) P.powersetCard := by
      intro i _ j _ hij
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro T hi hj
      rw [Finset.mem_powersetCard] at hi hj
      exact hij (hi.2.symm.trans hj.2)
    have hsum_3 : ∑ T ∈ K, (3 : ℝ) ^ T.card =
        ∑ j ∈ Finset.range (2 * k + 1), (Nat.choose P.card j : ℝ) * (3 : ℝ) ^ j := by
      rw [hK_part, Finset.sum_biUnion hK_disj]
      refine Finset.sum_congr rfl fun j _ => ?_
      calc ∑ T ∈ P.powersetCard j, (3 : ℝ) ^ T.card
          = ∑ _T ∈ P.powersetCard j, (3 : ℝ) ^ j := by
            refine Finset.sum_congr rfl fun T hT => ?_
            rw [(Finset.mem_powersetCard.mp hT).2]
        _ = (P.powersetCard j).card * (3 : ℝ) ^ j := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (Nat.choose P.card j : ℝ) * (3 : ℝ) ^ j := by rw [Finset.card_powersetCard]
    have h3z_ge1 : (1 : ℝ) ≤ 3 * (z : ℝ) := by
      have : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
      linarith
    calc ∑ T ∈ K, errT T
        ≤ ∑ T ∈ K, (3 : ℝ) ^ T.card := Finset.sum_le_sum hterm_err
      _ = ∑ j ∈ Finset.range (2 * k + 1), (Nat.choose P.card j : ℝ) * (3 : ℝ) ^ j := hsum_3
      _ ≤ ∑ j ∈ Finset.range (2 * k + 1), (3 * (z : ℝ)) ^ j := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hch : (Nat.choose P.card j : ℝ) ≤ (z : ℝ) ^ j := by
            have h1 : Nat.choose P.card j ≤ P.card ^ j := choose_le_pow_self P.card j
            have h2 : P.card ^ j ≤ z ^ j := Nat.pow_le_pow_left hP_card j
            exact_mod_cast h1.trans h2
          calc (Nat.choose P.card j : ℝ) * (3 : ℝ) ^ j
              ≤ (z : ℝ) ^ j * (3 : ℝ) ^ j := by gcongr
            _ = (3 * (z : ℝ)) ^ j := by ring
      _ ≤ ∑ _j ∈ Finset.range (2 * k + 1), (3 * (z : ℝ)) ^ (2 * k) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj_le : j ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          exact pow_le_pow_right₀ h3z_ge1 hj_le
      _ = (2 * k + 1 : ℝ) * (3 * (z : ℝ)) ^ (2 * k) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
          push_cast
          rfl
  linarith

/-! ### Section 5: Consecutive prime gaps and main theorem -/

noncomputable def nextPrime (p : ℕ) : ℕ :=
  Nat.find (Nat.exists_infinite_primes (p + 1))

lemma nextPrime_prime (p : ℕ) : (nextPrime p).Prime :=
  (Nat.find_spec (Nat.exists_infinite_primes (p + 1))).2

lemma lt_nextPrime (p : ℕ) : p < nextPrime p :=
  Nat.lt_of_succ_le (Nat.find_spec (Nat.exists_infinite_primes (p + 1))).1

lemma not_prime_between_nextPrime {p r : ℕ} (hpr : p < r) (hrq : r < nextPrime p) :
    ¬ r.Prime := by
  intro hr
  exact Nat.find_min (Nat.exists_infinite_primes (p + 1)) hrq ⟨hpr, hr⟩

lemma nextPrime_le_two_mul {p : ℕ} (hp : p.Prime) : nextPrime p ≤ 2 * p := by
  obtain ⟨q, hqp, hpq, hq2p⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  exact (Nat.find_min' (Nat.exists_infinite_primes (p + 1)) ⟨hpq, hqp⟩).trans hq2p

lemma sum_prime_gaps_le (S : Finset ℕ) (N : ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ≤ N) :
    ∑ p ∈ S, (nextPrime p - p) ≤ 2 * N := by
  have hdisj : Set.PairwiseDisjoint (S : Set ℕ) (fun p => Finset.Ico p (nextPrime p)) := by
    intro p₁ hp₁ p₂ hp₂ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_Ico] at hx₁ hx₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : nextPrime p₁ ≤ p₂ := by
        by_contra hlt'
        push Not at hlt'
        exact not_prime_between_nextPrime hlt hlt' (hS p₂ hp₂).1
      omega
    · have hle : nextPrime p₂ ≤ p₁ := by
        by_contra hlt'
        push Not at hlt'
        exact not_prime_between_nextPrime hgt hlt' (hS p₁ hp₁).1
      omega
  have hsub : S.biUnion (fun p => Finset.Ico p (nextPrime p)) ⊆ Finset.range (2 * N) := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨p, hp, hxp⟩
    rw [Finset.mem_Ico] at hxp
    rw [Finset.mem_range]
    have hp_info := hS p hp
    have hq_le := nextPrime_le_two_mul hp_info.1
    omega
  calc ∑ p ∈ S, (nextPrime p - p)
      = ∑ p ∈ S, (Finset.Ico p (nextPrime p)).card := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Nat.card_Ico]
    _ = (S.biUnion (fun p => Finset.Ico p (nextPrime p))).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (Finset.range (2 * N)).card := Finset.card_le_card hsub
    _ = 2 * N := Finset.card_range (2 * N)

end OEIS_A374613

open OEIS_A374613

namespace OEIS_A374613

lemma exists_N_param (P₀ : ℕ) :
    ∃ N : ℕ, 2 ≤ N ∧ Real.exp 300 ≤ Real.log (N : ℝ) ∧ 100 * (P₀ : ℝ) ≤ Real.log (N : ℝ) := by
  let M : ℝ := max (Real.exp 300) (100 * (P₀ : ℝ))
  let N : ℕ := Nat.ceil (Real.exp M) + 1
  have hM_ge_exp : Real.exp 300 ≤ M := le_max_left _ _
  have hM_ge_P₀ : 100 * (P₀ : ℝ) ≤ M := le_max_right _ _
  have hM_pos : 0 < M := lt_of_lt_of_le (Real.exp_pos 300) hM_ge_exp
  have hN_gt_exp : Real.exp M < (N : ℝ) := by
    have h1 : Real.exp M ≤ (Nat.ceil (Real.exp M) : ℝ) := Nat.le_ceil _
    push_cast [N]
    linarith
  have hN_ge_2 : 2 ≤ N := by
    have h1 : (1 : ℝ) < Real.exp M := Real.one_lt_exp_iff.mpr hM_pos
    have h2 : (1 : ℝ) < (Nat.ceil (Real.exp M) : ℝ) := lt_of_lt_of_le h1 (Nat.le_ceil _)
    have h3 : 1 ≤ Nat.ceil (Real.exp M) := Nat.ceil_pos.mpr (Real.exp_pos M)
    omega
  have hL_ge_M : M ≤ Real.log (N : ℝ) := by
    have h1 := Real.log_le_log (Real.exp_pos M) hN_gt_exp.le
    rwa [Real.log_exp] at h1
  exact ⟨N, hN_ge_2, hM_ge_exp.trans hL_ge_M, hM_ge_P₀.trans hL_ge_M⟩

lemma exists_H_param (L : ℝ) (hL : 1 ≤ L) :
    ∃ H : ℕ, 8 * L ≤ (H : ℝ) ∧ (H : ℝ) ≤ 9 * L ∧ 1 ≤ H := by
  refine ⟨Nat.ceil (8 * L), Nat.le_ceil (8 * L), ?_, Nat.ceil_pos.mpr (by linarith)⟩
  have h1 : (Nat.ceil (8 * L) : ℝ) < 8 * L + 1 := Nat.ceil_lt_add_one (by linarith)
  linarith

lemma exists_z_param (t : ℝ) (ht : 75 ≤ t) :
    ∃ z : ℕ, 3 ≤ z ∧ (z : ℝ) ≤ Real.exp t ∧ Real.exp t < (z : ℝ) + 1 := by
  refine ⟨Nat.floor (Real.exp t), ?_, Nat.floor_le (Real.exp_pos t).le, Nat.lt_floor_add_one _⟩
  have hexp_ge : (75 : ℝ) ≤ Real.exp t := by
    calc (75 : ℝ) ≤ t := ht
      _ ≤ t + 1 := by linarith
      _ ≤ Real.exp t := Real.add_one_le_exp t
  have hfl : 75 ≤ Nat.floor (Real.exp t) := Nat.le_floor hexp_ge
  omega

lemma exists_k_param (u : ℝ) (hu : 0 ≤ u) :
    ∃ k : ℕ, 54 + 24 * u ≤ (k : ℝ) ∧ (k : ℝ) < 55 + 24 * u := by
  refine ⟨Nat.ceil (54 + 24 * u), Nat.le_ceil _, ?_⟩
  have h := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 54 + 24 * u by linarith)
  linarith

lemma pi_small_lower_bound (P₀ N H : ℕ) (hN_ge_2 : 2 ≤ N)
    (hL_ge_P₀ : 100 * (P₀ : ℝ) ≤ Real.log (N : ℝ))
    (hL_ge_1e8 : (100000000 : ℝ) ≤ Real.log (N : ℝ))
    (hH_ge : 8 * Real.log (N : ℝ) ≤ (H : ℝ)) :
    (1 / 8 : ℝ) * ((N : ℝ) / Real.log (N : ℝ)) ≤
      ((((Finset.Icc P₀ N).filter Nat.Prime).filter
        (fun p => nextPrime p - p ≤ 2 * H)).card : ℝ) := by
  let L := Real.log (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hL_pos : 0 < L := by linarith
  have hexp_L : Real.exp L = (N : ℝ) := Real.exp_log hN_pos
  have hN_ge_L2 : L ^ 2 / 2 ≤ (N : ℝ) := by
    have h1 := exp_ge_pow_div_fact hL_pos.le 2
    rw [hexp_L] at h1
    norm_num [Nat.factorial] at h1
    exact h1
  have hN_ge_L3 : L ^ 3 / 6 ≤ (N : ℝ) := by
    have h1 := exp_ge_pow_div_fact hL_pos.le 3
    rw [hexp_L] at h1
    norm_num [Nat.factorial] at h1
    exact h1
  let Pi_N : Finset ℕ := (Finset.Icc P₀ N).filter Nat.Prime
  have hPi_N_ge : (1 / 4 : ℝ) * ((N : ℝ) / L) ≤ (Pi_N.card : ℝ) := by
    have hpi := Chebyshev.pi_ge N
    have hcover : Nat.primesLE N ⊆ Finset.range P₀ ∪ Pi_N := by
      intro p hp
      rw [Nat.mem_primesLE] at hp
      by_cases hlt : p < P₀
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr hlt)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hp.1⟩, hp.2⟩)
    have hcard_le : Nat.primeCounting N ≤ P₀ + Pi_N.card := by
      calc Nat.primeCounting N = (Nat.primesLE N).card := (Nat.primesLE_card_eq_primeCounting N).symm
        _ ≤ (Finset.range P₀ ∪ Pi_N).card := Finset.card_le_card hcover
        _ ≤ (Finset.range P₀).card + Pi_N.card := Finset.card_union_le _ _
        _ = P₀ + Pi_N.card := by rw [Finset.card_range]
    have hpi_cast : ((N : ℝ) * Real.log 2 - Real.log ((N : ℝ) + 1)) / L ≤
        (P₀ : ℝ) + (Pi_N.card : ℝ) := by
      have h1 : (Nat.primeCounting N : ℝ) ≤ (P₀ : ℝ) + (Pi_N.card : ℝ) := by exact_mod_cast hcard_le
      exact hpi.trans h1
    have hlogN1 : Real.log ((N : ℝ) + 1) ≤ 1 + L := by
      have h1 : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by
        linarith [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast (by omega : 1 ≤ N)]
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_mul (by norm_num) hN_pos.ne'] at h2
      have hlog2 : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
      linarith
    have h1L_le : 1 + L ≤ 0.01 * (N : ℝ) := by nlinarith
    have hlog2_gt : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hP₀_le : (P₀ : ℝ) ≤ 0.01 * ((N : ℝ) / L) := by
      have h1 : (P₀ : ℝ) ≤ 0.01 * L := by linarith
      have h2 : L ≤ (N : ℝ) / L := by
        rw [le_div_iff₀ hL_pos]
        have hL6 : (6 : ℝ) ≤ L := by linarith only [hL_ge_1e8]
        have hL2_le : L * L ≤ L ^ 3 / 6 := by
          calc L * L = 1 * (L * L) := by ring
            _ ≤ (L / 6) * (L * L) := mul_le_mul_of_nonneg_right (by linarith only [hL6]) (by positivity)
            _ = L ^ 3 / 6 := by ring
        linarith only [hL2_le, hN_ge_L3]
      linarith
    have hnum : (0.68 : ℝ) * (N : ℝ) ≤ (N : ℝ) * Real.log 2 - Real.log ((N : ℝ) + 1) := by
      nlinarith
    have hdiv : (0.68 : ℝ) * ((N : ℝ) / L) ≤ ((N : ℝ) * Real.log 2 - Real.log ((N : ℝ) + 1)) / L := by
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right hnum hL_pos.le
    linarith
  let Pi_large := Pi_N.filter (fun p => 2 * H < nextPrime p - p)
  let Pi_small := Pi_N.filter (fun p => nextPrime p - p ≤ 2 * H)
  have hPi_split : (Pi_N.card : ℝ) = (Pi_small.card : ℝ) + (Pi_large.card : ℝ) := by
    have h := Finset.card_filter_add_card_filter_not (s := Pi_N) (fun p => nextPrime p - p ≤ 2 * H)
    have hnot_eq : Pi_N.filter (fun p => ¬ nextPrime p - p ≤ 2 * H) = Pi_large := by
      ext p
      simp only [Finset.mem_filter, not_le, Pi_large]
    rw [hnot_eq] at h
    exact_mod_cast h.symm
  have hPi_large_le : (Pi_large.card : ℝ) ≤ (1 / 8 : ℝ) * ((N : ℝ) / L) := by
    have hS : ∀ p ∈ Pi_large, p.Prime ∧ p ≤ N := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hp
      exact ⟨hp.1.2, hp.1.1.2⟩
    have hgap := sum_prime_gaps_le Pi_large N hS
    have hsum_ge : (Pi_large.card : ℝ) * (2 * (H : ℝ)) ≤
        ∑ p ∈ Pi_large, ((nextPrime p - p : ℕ) : ℝ) := by
      have h1 : ∑ _p ∈ Pi_large, (2 * H) ≤ ∑ p ∈ Pi_large, (nextPrime p - p) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hlt : 2 * H < nextPrime p - p := (Finset.mem_filter.mp hp).2
        omega
      rw [Finset.sum_const, smul_eq_mul] at h1
      exact_mod_cast h1
    have hgap_r : ∑ p ∈ Pi_large, ((nextPrime p - p : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
      exact_mod_cast hgap
    have hmul : (Pi_large.card : ℝ) * (16 * L) ≤ 2 * (N : ℝ) := by
      have h16 : (16 : ℝ) * L ≤ 2 * (H : ℝ) := by linarith
      have hnn : (0 : ℝ) ≤ (Pi_large.card : ℝ) := Nat.cast_nonneg _
      calc (Pi_large.card : ℝ) * (16 * L) ≤ (Pi_large.card : ℝ) * (2 * (H : ℝ)) :=
            mul_le_mul_of_nonneg_left h16 hnn
        _ ≤ 2 * (N : ℝ) := hsum_ge.trans hgap_r
    rw [show (1 / 8 : ℝ) * ((N : ℝ) / L) = (2 * (N : ℝ)) / (16 * L) by ring]
    rw [le_div_iff₀ (show (0 : ℝ) < 16 * L by positivity)]
    linarith
  linarith

lemma sieve_term_upper_bound {N H z k h c : ℕ} (hN_ge1 : 1 ≤ N)
    (hh1 : 1 ≤ h) (hhH : h ≤ H) (hc : c = 4 * h - 1 ∨ c = 4 * h + 1)
    (hz_ge3 : 3 ≤ z)
    (hL_pos : 0 < Real.log (N : ℝ))
    (hu_ge_300 : 300 ≤ Real.log (Real.log (N : ℝ)))
    (hH_le : (H : ℝ) ≤ 9 * Real.log (N : ℝ))
    (hz_le_exp : (z : ℝ) ≤ Real.exp (Real.log (N : ℝ) / (200 * Real.log (Real.log (N : ℝ)))))
    (hexp_lt_z1 : Real.exp (Real.log (N : ℝ) / (200 * Real.log (Real.log (N : ℝ)))) < (z : ℝ) + 1)
    (hk_ge : 54 + 24 * Real.log (Real.log (N : ℝ)) ≤ (k : ℝ))
    (hk_lt : (k : ℝ) < 55 + 24 * Real.log (Real.log (N : ℝ))) :
    (((Finset.range (N + 1)).filter
        (fun n => n.Prime ∧ (n + 2 * h).Prime ∧ (4 * n + c).Prime)).card : ℝ) ≤
      4 * (N : ℝ) / (1000 * Real.log (N : ℝ) ^ 2) +
        51 * Real.log (N : ℝ) * Real.exp (Real.log (N : ℝ) / 3) := by
  let L := Real.log (N : ℝ)
  let u := Real.log L
  let t := L / (200 * u)
  have hu_pos : 0 < u := by linarith
  have hexp_u : Real.exp u = L := Real.exp_log hL_pos
  have hL_ge_u3 : u ^ 3 / 6 ≤ L := by
    have h1 := exp_ge_pow_div_fact hu_pos.le 3
    rw [hexp_u] at h1
    norm_num [Nat.factorial] at h1
    exact h1
  have hz_ge1 : 1 ≤ z := by omega
  have hu3_ge : 15000 * u ≤ u ^ 3 / 6 := by
    have hu2 : 90000 ≤ u ^ 2 := by nlinarith only [hu_ge_300]
    have hu3 : 90000 * u ≤ u ^ 3 := by
      calc 90000 * u ≤ u ^ 2 * u := mul_le_mul_of_nonneg_right hu2 hu_pos.le
        _ = u ^ 3 := by ring
    linarith only [hu3]
  have ht_ge : (75 : ℝ) ≤ t := by
    dsimp [t]
    rw [le_div_iff₀ (by positivity)]
    linarith only [hu3_ge, hL_ge_u3]
  have hlog_z_le : Real.log (z : ℝ) ≤ t := by
    have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
    calc Real.log (z : ℝ) ≤ Real.log (Real.exp t) := Real.log_le_log hz_pos hz_le_exp
      _ = t := Real.log_exp t
  have hloglog_z_le : Real.log (Real.log (z : ℝ)) ≤ u := by
    have hz_ge_e : Real.exp 1 ≤ (z : ℝ) := by
      have : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_ge3
      linarith
    have hlogz_ge1 : 1 ≤ Real.log (z : ℝ) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (z : ℝ) := Real.log_le_log (Real.exp_pos 1) hz_ge_e
    have ht_le_L : t ≤ L := by
      dsimp [t]
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    calc Real.log (Real.log (z : ℝ)) ≤ Real.log L := Real.log_le_log (by linarith) (hlog_z_le.trans ht_le_L)
      _ = u := rfl
  have hloglog_z1_ge : u - 6 - Real.log u ≤ Real.log (Real.log ((z : ℝ) + 1)) := by
    have h1 : t < Real.log ((z : ℝ) + 1) := by
      calc t = Real.log (Real.exp t) := (Real.log_exp t).symm
        _ < Real.log ((z : ℝ) + 1) := Real.log_lt_log (Real.exp_pos t) hexp_lt_z1
    have h2 : Real.log t ≤ Real.log (Real.log ((z : ℝ) + 1)) :=
      Real.log_le_log (by linarith) h1.le
    have hlog_t : Real.log t = u - Real.log 200 - Real.log u := by
      dsimp [t]
      rw [Real.log_div hL_pos.ne' (by positivity), Real.log_mul (by norm_num) hu_pos.ne']
      dsimp [u]
      ring
    linarith [log_200_le]
  have hk2_le : (2 * k : ℝ) ≤ 49 * u := by nlinarith [hu_ge_300]
  have hk21_le : (2 * k + 1 : ℝ) ≤ 50 * L := by
    have h1 : u ≤ L := by linarith [Real.log_le_sub_one_of_pos hL_pos]
    nlinarith [hu_ge_300]
  let P := (Finset.Icc 5 z).filter (fun p => p.Prime ∧ ¬ p ∣ badProd h)
  let U : ℝ := ∑ p ∈ P, (3 : ℝ) / p
  have hP_sub : P ⊆ Nat.primesLE z := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    exact Nat.mem_primesLE.mpr ⟨hp.1.2, hp.2.1⟩
  have hU_upper : U ≤ 27 + 12 * u := by
    have hsum : ∑ p ∈ P, (1 : ℝ) / p ≤ 9 + 4 * u := by
      calc ∑ p ∈ P, (1 : ℝ) / p
          ≤ ∑ p ∈ Nat.primesLE z, (1 : ℝ) / p :=
            Finset.sum_le_sum_of_subset_of_nonneg hP_sub (fun _ _ _ => by positivity)
        _ ≤ 9 + 4 * Real.log (Real.log z) := sum_inv_primes_upper hz_ge3
        _ ≤ 9 + 4 * u := by linarith [hloglog_z_le]
    have hU3 : U = 3 * ∑ p ∈ P, (1 : ℝ) / p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    linarith
  have h4U_le : 4 * U ≤ (2 * k : ℝ) := by linarith
  have hbrun := brun_sieve_triple (N := N) hh1 hc hz_ge1 h4U_le
  have hbad_ge2 : 2 ≤ badProd h := by
    unfold badProd
    have : 1 * (4 * 1 - 1) * (4 * 1 + 1) ≤ h * (4 * h - 1) * (4 * h + 1) := by
      gcongr
    omega
  have hbad_le : (badProd h : ℝ) ≤ 15000 * L ^ 3 := by
    have hh_le : (h : ℝ) ≤ 9 * L := by
      have : (h : ℝ) ≤ (H : ℝ) := by exact_mod_cast hhH
      exact this.trans hH_le
    have hbad_nat : badProd h ≤ h * (4 * h) * (5 * h) := by
      unfold badProd
      gcongr <;> omega
    have hbad_r : (badProd h : ℝ) ≤ 20 * (h : ℝ) ^ 3 := by
      have : (badProd h : ℝ) ≤ (h : ℝ) * (4 * (h : ℝ)) * (5 * (h : ℝ)) := by exact_mod_cast hbad_nat
      linarith [show (h : ℝ) * (4 * (h : ℝ)) * (5 * (h : ℝ)) = 20 * (h : ℝ) ^ 3 by ring]
    calc (badProd h : ℝ) ≤ 20 * (h : ℝ) ^ 3 := hbad_r
      _ ≤ 20 * (9 * L) ^ 3 := by gcongr
      _ = 14580 * L ^ 3 := by ring
      _ ≤ 15000 * L ^ 3 := by
          have : 0 ≤ L ^ 3 := by positivity
          linarith
  have hbad_sum : ∑ p ∈ (badProd h).primeFactors, (1 : ℝ) / p ≤ 5 + Real.log u := by
    have hlogB : Real.log (badProd h : ℝ) ≤ 10 + 3 * u := by
      have hpos : (0 : ℝ) < (badProd h : ℝ) := by exact_mod_cast (by omega : 0 < badProd h)
      calc Real.log (badProd h : ℝ)
          ≤ Real.log (15000 * L ^ 3) := Real.log_le_log hpos hbad_le
        _ = Real.log 15000 + Real.log (L ^ 3) := Real.log_mul (by norm_num) (by positivity)
        _ = Real.log 15000 + 3 * u := by rw [Real.log_pow]; norm_num; rfl
        _ ≤ 10 + 3 * u := by linarith [log_15000_le]
    have h2B1 : 2 * Real.log (badProd h : ℝ) + 1 ≤ 9 * u := by nlinarith [hu_ge_300]
    have hlog2B1 : Real.log (2 * Real.log (badProd h : ℝ) + 1) ≤ 3 + Real.log u := by
      have hpos : (0 : ℝ) < 2 * Real.log (badProd h : ℝ) + 1 := by
        have : (0 : ℝ) ≤ Real.log (badProd h : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ badProd h))
        linarith
      calc Real.log (2 * Real.log (badProd h : ℝ) + 1)
          ≤ Real.log (9 * u) := Real.log_le_log hpos h2B1
        _ = Real.log 9 + Real.log u := Real.log_mul (by norm_num) hu_pos.ne'
        _ ≤ 3 + Real.log u := by linarith [log_9_le]
    exact (sum_inv_primeFactors_le hbad_ge2).trans (by linarith)
  have hcover_P : Nat.primesLE z ⊆ insert 2 (insert 3 (P ∪ (badProd h).primeFactors)) := by
    intro p hp
    rw [Nat.mem_primesLE] at hp
    by_cases hp2 : p = 2
    · subst hp2; simp
    · by_cases hp3 : p = 3
      · subst hp3; simp
      · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
        have hp5 : 5 ≤ p := by
          have : p ≠ 4 := fun h4 => by subst h4; exact absurd hp.2 (by decide)
          have := hp.2.two_le
          omega
        by_cases hdvd : p ∣ badProd h
        · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp.2, hdvd, by omega⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp5, hp.1⟩, hp.2, hdvd⟩)
  have hsum_P_ge : (5 / 6 : ℝ) * u ≤ ∑ p ∈ P, (1 : ℝ) / p := by
    have hsub_sum : ∑ p ∈ Nat.primesLE z, (1 : ℝ) / p ≤
        1 / 2 + 1 / 3 + (∑ p ∈ P, (1 : ℝ) / p) + ∑ p ∈ (badProd h).primeFactors, (1 : ℝ) / p := by
      have hunion : ∑ p ∈ P ∪ (badProd h).primeFactors, (1 : ℝ) / p ≤
          (∑ p ∈ P, (1 : ℝ) / p) + ∑ p ∈ (badProd h).primeFactors, (1 : ℝ) / p := by
        have hinter := Finset.sum_union_inter (s₁ := P) (s₂ := (badProd h).primeFactors)
          (f := fun p : ℕ => (1 : ℝ) / p)
        have hnn : 0 ≤ ∑ p ∈ P ∩ (badProd h).primeFactors, (1 : ℝ) / p :=
          Finset.sum_nonneg fun _ _ => by positivity
        linarith only [hinter, hnn]
      have h1 : ∑ p ∈ Nat.primesLE z, (1 : ℝ) / p ≤
          ∑ p ∈ insert 2 (insert 3 (P ∪ (badProd h).primeFactors)), (1 : ℝ) / p :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover_P (fun _ _ _ => by positivity)
      have h2step : ∑ p ∈ insert 2 (insert 3 (P ∪ (badProd h).primeFactors)), (1 : ℝ) / p ≤
          (1 : ℝ) / 2 + ∑ p ∈ insert 3 (P ∪ (badProd h).primeFactors), (1 : ℝ) / p := by
        by_cases h2 : 2 ∈ insert 3 (P ∪ (badProd h).primeFactors)
        · rw [Finset.insert_eq_of_mem h2]
          linarith only
        · rw [Finset.sum_insert h2]
          norm_num
      have h3step : ∑ p ∈ insert 3 (P ∪ (badProd h).primeFactors), (1 : ℝ) / p ≤
          (1 : ℝ) / 3 + ∑ p ∈ P ∪ (badProd h).primeFactors, (1 : ℝ) / p := by
        by_cases h3 : 3 ∈ P ∪ (badProd h).primeFactors
        · rw [Finset.insert_eq_of_mem h3]
          linarith only
        · rw [Finset.sum_insert h3]
          norm_num
      linarith only [h1, h2step, h3step, hunion]
    have hlow := sum_inv_primes_lower (by omega : 2 ≤ z)
    have hlog_u : Real.log u ≤ 3 + u / 24 := by
      have h1 : Real.log u = Real.log 24 + Real.log (u / 24) := by
        rw [← Real.log_mul (by norm_num) (by positivity)]
        congr 1
        ring
      have h2 : Real.log (u / 24) ≤ u / 24 - 1 := Real.log_le_sub_one_of_pos (by positivity)
      linarith [log_24_le]
    linarith [hloglog_z1_ge, hbad_sum, hu_ge_300]
  have hU_ge : 2 * u + Real.log 1000 ≤ U := by
    have hU3 : U = 3 * ∑ p ∈ P, (1 : ℝ) / p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    linarith [log_1000_le, hu_ge_300]
  have hexp_negU : Real.exp (-U) ≤ 1 / (1000 * L ^ 2) := by
    have h1 : Real.exp (-U) ≤ Real.exp (-(2 * u + Real.log 1000)) := by gcongr
    have h2 : Real.exp (-(2 * u + Real.log 1000)) = 1 / (1000 * L ^ 2) := by
      rw [Real.exp_neg, Real.exp_add, Real.exp_log (by norm_num)]
      have h2u : Real.exp (2 * u) = L ^ 2 := by
        rw [show (2 : ℝ) * u = (2 : ℕ) * u by norm_num, Real.exp_nat_mul, hexp_u]
      rw [h2u, one_div, mul_comm]
    exact h1.trans_eq h2
  have hmain_term : 2 * ((N : ℝ) + 1) * Real.exp (-U) ≤ 4 * (N : ℝ) / (1000 * L ^ 2) := by
    have hN1 : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
      linarith
    calc 2 * ((N : ℝ) + 1) * Real.exp (-U)
        ≤ 2 * (2 * (N : ℝ)) * (1 / (1000 * L ^ 2)) := by gcongr
      _ = 4 * (N : ℝ) / (1000 * L ^ 2) := by ring
  have h3z_pow : (3 * (z : ℝ)) ^ (2 * k) ≤ Real.exp (L / 3) := by
    have h3z_pos : (0 : ℝ) < 3 * (z : ℝ) := by positivity
    have hlog_3z : Real.log (3 * (z : ℝ)) ≤ L / (150 * u) := by
      rw [Real.log_mul (by norm_num) (by positivity)]
      have hdiff : (2 : ℝ) + t ≤ L / (150 * u) := by
        have h2600 : 2 ≤ L / (600 * u) := by
          rw [le_div_iff₀ (by positivity)]
          linarith only [hu3_ge, hL_ge_u3, hu_pos]
        dsimp [t]
        have heq : L / (150 * u) - L / (200 * u) = L / (600 * u) := by
          field_simp [hu_pos.ne']
          ring
        linarith only [h2600, heq]
      linarith only [log_three_lt_two, hlog_z_le, hdiff]
    have hexp_eq : (3 * (z : ℝ)) ^ (2 * k) = Real.exp ((2 * k : ℕ) * Real.log (3 * (z : ℝ))) := by
      rw [Real.exp_nat_mul, Real.exp_log h3z_pos]
    rw [hexp_eq]
    have harg : ((2 * k : ℕ) : ℝ) * Real.log (3 * (z : ℝ)) ≤ L / 3 := by
      have hmul : ((2 * k : ℕ) : ℝ) * Real.log (3 * (z : ℝ)) ≤ (49 * u) * (L / (150 * u)) := by
        have h2k' : ((2 * k : ℕ) : ℝ) ≤ 49 * u := by
          rw [Nat.cast_mul, Nat.cast_ofNat]
          exact hk2_le
        have hlogz_nn : 0 ≤ Real.log (3 * (z : ℝ)) := Real.log_nonneg (by
          have hz1r : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_ge1
          linarith only [hz1r])
        exact mul_le_mul h2k' hlog_3z hlogz_nn (by positivity)
      have h49 : (49 * u) * (L / (150 * u)) = (49 / 150) * L := by
        field_simp [hu_pos.ne']
      linarith only [hmul, h49, hL_pos]
    exact Real.exp_le_exp.mpr harg
  have hz1_le : (z : ℝ) + 1 ≤ Real.exp (L / 3) := by
    have h1 : (z : ℝ) + 1 ≤ Real.exp t + 1 := by linarith only [hz_le_exp]
    have h2 : Real.exp t + 1 ≤ 2 * Real.exp t := by
      have hge1 : (1 : ℝ) ≤ Real.exp t := Real.one_le_exp (by linarith only [ht_ge])
      linarith only [hge1]
    have h3 : 2 * Real.exp t ≤ Real.exp (t + 1) := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      calc 2 * Real.exp t ≤ Real.exp 1 * Real.exp t :=
            mul_le_mul_of_nonneg_right h2e (Real.exp_pos t).le
        _ = Real.exp (t + 1) := by rw [← Real.exp_add]; ring_nf
    have ht1 : t + 1 ≤ L / 3 := by
      have hdiv : t ≤ L / 6 := by
        dsimp [t]
        exact div_le_div_of_nonneg_left hL_pos.le (by norm_num) (by linarith only [hu_ge_300])
      have hL6 : 6 ≤ L := by linarith only [hu3_ge, hL_ge_u3, hu_ge_300]
      linarith only [hdiv, hL6]
    calc (z : ℝ) + 1 ≤ 2 * Real.exp t := h1.trans h2
      _ ≤ Real.exp (t + 1) := h3
      _ ≤ Real.exp (L / 3) := Real.exp_le_exp.mpr ht1
  have herr_term : (z : ℝ) + 1 + (2 * (k : ℝ) + 1) * (3 * (z : ℝ)) ^ (2 * k) ≤
      51 * L * Real.exp (L / 3) := by
    have hL1 : 1 ≤ L := by linarith only [hu3_ge, hL_ge_u3, hu_ge_300]
    have hexp_nn : 0 ≤ Real.exp (L / 3) := (Real.exp_pos _).le
    have h2k1_nn : 0 ≤ 2 * (k : ℝ) + 1 := by positivity
    have hpow_le : (3 * (z : ℝ)) ^ (2 * k) ≤ Real.exp (L / 3) := h3z_pow
    have hmul1 : (2 * (k : ℝ) + 1) * (3 * (z : ℝ)) ^ (2 * k) ≤ (50 * L) * Real.exp (L / 3) :=
      mul_le_mul hk21_le hpow_le (by positivity) (by positivity)
    have h50 : (50 * L + 1) * Real.exp (L / 3) ≤ (51 * L) * Real.exp (L / 3) :=
      mul_le_mul_of_nonneg_right (by linarith only [hL1]) hexp_nn
    linarith only [hz1_le, hmul1, h50]
  have hbrun' :
      ((((Finset.range (N + 1)).filter
        (fun n => n.Prime ∧ (n + 2 * h).Prime ∧ (4 * n + c).Prime)).card : ℝ)) ≤
      2 * ((N : ℝ) + 1) * Real.exp (-U) +
        ((z : ℝ) + 1 + (2 * (k : ℝ) + 1) * (3 * (z : ℝ)) ^ (2 * k)) := by
    linarith only [hbrun]
  exact hbrun'.trans (add_le_add hmain_term herr_term)

end OEIS_A374613

open OEIS_A374613

theorem OMA.solution : type_of% @OMA.S_oeis_a374613.main := by
  classical
  by_contra hnot
  have hfin : Set.Finite {p : ℕ | p.Prime ∧ ∃ q : ℕ,
      q.Prime ∧ p < q ∧ (∀ r : ℕ, p < r → r < q → ¬ r.Prime) ∧
      ¬ (2 * (p + q) - 1).Prime ∧ ¬ (2 * (p + q) + 1).Prime} := Set.not_infinite.mp hnot
  let P₀ : ℕ := max 3 (hfin.toFinset.sup id + 1)
  have hP₀_ge3 : 3 ≤ P₀ := le_max_left _ _
  have hnot_mem : ∀ p : ℕ, p.Prime → P₀ ≤ p →
      (2 * (p + nextPrime p) - 1).Prime ∨ (2 * (p + nextPrime p) + 1).Prime := by
    intro p hp hge
    have hp_not_fin : p ∉ hfin.toFinset := by
      intro hmem
      have hsup : p ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) hmem
      have : p < P₀ := lt_of_le_of_lt hsup (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right 3 _))
      omega
    have hp_not_set : p ∉ {p : ℕ | p.Prime ∧ ∃ q : ℕ,
        q.Prime ∧ p < q ∧ (∀ r : ℕ, p < r → r < q → ¬ r.Prime) ∧
        ¬ (2 * (p + q) - 1).Prime ∧ ¬ (2 * (p + q) + 1).Prime} := by
      simpa using hp_not_fin
    by_contra hneither
    push Not at hneither
    exact hp_not_set ⟨hp, nextPrime p, nextPrime_prime p, lt_nextPrime p,
      fun r h1 h2 => not_prime_between_nextPrime h1 h2, hneither.1, hneither.2⟩
  obtain ⟨N, hN_ge_2, hL_ge_exp, hL_ge_P₀⟩ := exists_N_param P₀
  let L : ℝ := Real.log (N : ℝ)
  let u : ℝ := Real.log L
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hL_ge_1e8 : (100000000 : ℝ) ≤ L := by
    have h1 : (300 : ℝ) ^ 4 / 24 ≤ Real.exp 300 := exp_ge_pow_div_fact (by norm_num) 4
    have h2 : (100000000 : ℝ) ≤ (300 : ℝ) ^ 4 / 24 := by norm_num
    linarith
  have hL_pos : 0 < L := by linarith
  have hu_ge_300 : (300 : ℝ) ≤ u := by
    have h1 := Real.log_le_log (Real.exp_pos 300) hL_ge_exp
    rwa [Real.log_exp] at h1
  have hu_pos : 0 < u := by linarith
  have hexp_u : Real.exp u = L := Real.exp_log hL_pos
  have hL_ge_u3 : u ^ 3 / 6 ≤ L := by
    have h1 := exp_ge_pow_div_fact hu_pos.le 3
    rw [hexp_u] at h1
    norm_num [Nat.factorial] at h1
    exact h1
  have hexp_L : Real.exp L = (N : ℝ) := Real.exp_log hN_pos
  have hNL_pos : 0 < (N : ℝ) / L := by positivity
  obtain ⟨H, hH_ge, hH_le, hH_ge1⟩ := exists_H_param L (by linarith)
  have hPi_small_ge := pi_small_lower_bound P₀ N H hN_ge_2 hL_ge_P₀ hL_ge_1e8 hH_ge
  let Pi_small := ((Finset.Icc P₀ N).filter Nat.Prime).filter (fun p => nextPrime p - p ≤ 2 * H)
  let A : ℕ → ℕ → Finset ℕ := fun h c =>
    (Finset.range (N + 1)).filter (fun n => n.Prime ∧ (n + 2 * h).Prime ∧ (4 * n + c).Prime)
  have hcover_small : Pi_small ⊆ (Finset.Icc 1 H).biUnion (fun h => A h (4 * h - 1) ∪ A h (4 * h + 1)) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨⟨hp_P₀, hp_N⟩, hp_prime⟩, hgap_le⟩
    have hp_ge3 : 3 ≤ p := hP₀_ge3.trans hp_P₀
    have hq_prime : (nextPrime p).Prime := nextPrime_prime p
    have hq_gt : p < nextPrime p := lt_nextPrime p
    have hq_ge3 : 3 ≤ nextPrime p := by omega
    have hp_odd : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left (by omega)
    have hq_odd : nextPrime p % 2 = 1 := hq_prime.eq_two_or_odd.resolve_left (by omega)
    have heven : (nextPrime p - p) % 2 = 0 := by omega
    let h := (nextPrime p - p) / 2
    have h2h : nextPrime p - p = 2 * h := by omega
    have hq_eq : nextPrime p = p + 2 * h := by omega
    have hh1 : 1 ≤ h := by omega
    have hhH : h ≤ H := by omega
    refine Finset.mem_biUnion.mpr ⟨h, Finset.mem_Icc.mpr ⟨hh1, hhH⟩, ?_⟩
    have hcond := hnot_mem p hp_prime hp_P₀
    have h4m : 2 * (p + nextPrime p) - 1 = 4 * p + (4 * h - 1) := by omega
    have h4p : 2 * (p + nextPrime p) + 1 = 4 * p + (4 * h + 1) := by omega
    rcases hcond with hm | hp'
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩)
      rw [← hq_eq, ← h4m]
      exact ⟨hp_prime, hq_prime, hm⟩
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩)
      rw [← hq_eq, ← h4p]
      exact ⟨hp_prime, hq_prime, hp'⟩
  have hPi_small_sum : (Pi_small.card : ℝ) ≤
      ∑ h ∈ Finset.Icc 1 H, (((A h (4 * h - 1)).card : ℝ) + ((A h (4 * h + 1)).card : ℝ)) := by
    have hnat : Pi_small.card ≤ ∑ h ∈ Finset.Icc 1 H, ((A h (4 * h - 1)).card + (A h (4 * h + 1)).card) := by
      calc Pi_small.card
          ≤ ((Finset.Icc 1 H).biUnion (fun h => A h (4 * h - 1) ∪ A h (4 * h + 1))).card :=
            Finset.card_le_card hcover_small
        _ ≤ ∑ h ∈ Finset.Icc 1 H, (A h (4 * h - 1) ∪ A h (4 * h + 1)).card := Finset.card_biUnion_le
        _ ≤ ∑ h ∈ Finset.Icc 1 H, ((A h (4 * h - 1)).card + (A h (4 * h + 1)).card) := by
            refine Finset.sum_le_sum fun h _ => Finset.card_union_le _ _
    exact_mod_cast hnat
  have ht_ge : (75 : ℝ) ≤ L / (200 * u) := by
    have hu3_ge : 15000 * u ≤ u ^ 3 / 6 := by
      have hu2 : 90000 ≤ u ^ 2 := by nlinarith only [hu_ge_300]
      have hu3 : 90000 * u ≤ u ^ 3 := by
        calc 90000 * u ≤ u ^ 2 * u := mul_le_mul_of_nonneg_right hu2 hu_pos.le
          _ = u ^ 3 := by ring
      linarith only [hu3]
    rw [le_div_iff₀ (by positivity)]
    linarith only [hu3_ge, hL_ge_u3]
  obtain ⟨z, hz_ge3, hz_le_exp, hexp_lt_z1⟩ := exists_z_param (L / (200 * u)) ht_ge
  obtain ⟨k, hk_ge, hk_lt⟩ := exists_k_param u hu_pos.le
  have hsum_A : (Pi_small.card : ℝ) ≤
      (2 * (H : ℝ)) * (4 * (N : ℝ) / (1000 * L ^ 2) + 51 * L * Real.exp (L / 3)) := by
    calc (Pi_small.card : ℝ)
        ≤ ∑ h ∈ Finset.Icc 1 H, (((A h (4 * h - 1)).card : ℝ) + ((A h (4 * h + 1)).card : ℝ)) :=
          hPi_small_sum
      _ ≤ ∑ _h ∈ Finset.Icc 1 H,
            (2 * (4 * (N : ℝ) / (1000 * L ^ 2) + 51 * L * Real.exp (L / 3))) := by
          refine Finset.sum_le_sum fun h hh => ?_
          have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
          have hhH : h ≤ H := (Finset.mem_Icc.mp hh).2
          have h1 := sieve_term_upper_bound (by omega) hh1 hhH (Or.inl rfl) hz_ge3
            hL_pos hu_ge_300 hH_le hz_le_exp hexp_lt_z1 hk_ge hk_lt
          have h2 := sieve_term_upper_bound (by omega) hh1 hhH (Or.inr rfl) hz_ge3
            hL_pos hu_ge_300 hH_le hz_le_exp hexp_lt_z1 hk_ge hk_lt
          linarith
      _ = (H : ℝ) * (2 * (4 * (N : ℝ) / (1000 * L ^ 2) + 51 * L * Real.exp (L / 3))) := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
          simp
      _ = (2 * (H : ℝ)) * (4 * (N : ℝ) / (1000 * L ^ 2) + 51 * L * Real.exp (L / 3)) := by ring
  have hmain_part : (2 * (H : ℝ)) * (4 * (N : ℝ) / (1000 * L ^ 2)) ≤ (72 / 1000 : ℝ) * ((N : ℝ) / L) := by
    have h2H : 2 * (H : ℝ) ≤ 18 * L := by linarith
    have hnn : 0 ≤ 4 * (N : ℝ) / (1000 * L ^ 2) := by positivity
    calc (2 * (H : ℝ)) * (4 * (N : ℝ) / (1000 * L ^ 2))
        ≤ (18 * L) * (4 * (N : ℝ) / (1000 * L ^ 2)) := mul_le_mul_of_nonneg_right h2H hnn
      _ = (72 / 1000 : ℝ) * ((N : ℝ) / L) := by
          field_simp [hL_pos.ne']
          ring
  have herr_part : (2 * (H : ℝ)) * (51 * L * Real.exp (L / 3)) ≤ (1 / 24 : ℝ) * ((N : ℝ) / L) := by
    have h2H : 2 * (H : ℝ) ≤ 18 * L := by linarith
    have hprod1 : (2 * (H : ℝ)) * (51 * L * Real.exp (L / 3)) ≤ 918 * L ^ 2 * Real.exp (L / 3) := by
      have hnn : 0 ≤ 51 * L * Real.exp (L / 3) := by positivity
      calc (2 * (H : ℝ)) * (51 * L * Real.exp (L / 3))
          ≤ (18 * L) * (51 * L * Real.exp (L / 3)) := mul_le_mul_of_nonneg_right h2H hnn
        _ = 918 * L ^ 2 * Real.exp (L / 3) := by ring
    have hexp23 : 24 * 918 * L ^ 3 ≤ Real.exp (2 * L / 3) := by
      have hpow4 : (2 * L / 3) ^ 4 / 24 ≤ Real.exp (2 * L / 3) :=
        exp_ge_pow_div_fact (by positivity) 4
      have h1 : 24 * 918 * L ^ 3 ≤ (2 * L / 3) ^ 4 / 24 := by
        have hcoef : (24 * 918 : ℝ) ≤ (16 / 1944 : ℝ) * L := by linarith [hL_ge_1e8]
        have hmul : 24 * 918 * L ^ 3 ≤ ((16 / 1944 : ℝ) * L) * L ^ 3 :=
          mul_le_mul_of_nonneg_right hcoef (by positivity)
        linarith [show ((16 / 1944 : ℝ) * L) * L ^ 3 = (2 * L / 3) ^ 4 / 24 by ring]
      exact h1.trans hpow4
    have hfinal : 918 * L ^ 2 * Real.exp (L / 3) ≤ (1 / 24 : ℝ) * ((N : ℝ) / L) := by
      rw [show (1 / 24 : ℝ) * ((N : ℝ) / L) = (N : ℝ) / (24 * L) by ring,
        le_div_iff₀ (show (0 : ℝ) < 24 * L by positivity)]
      have hmul : 24 * 918 * L ^ 3 * Real.exp (L / 3) ≤ Real.exp (2 * L / 3) * Real.exp (L / 3) :=
        mul_le_mul_of_nonneg_right hexp23 (Real.exp_pos _).le
      have hexp_eq : Real.exp (2 * L / 3) * Real.exp (L / 3) = (N : ℝ) := by
        rw [← Real.exp_add, show 2 * L / 3 + L / 3 = L by ring, hexp_L]
      have hlhs : 918 * L ^ 2 * Real.exp (L / 3) * (24 * L) =
          24 * 918 * L ^ 3 * Real.exp (L / 3) := by ring
      linarith only [hlhs, hmul, hexp_eq]
    exact hprod1.trans hfinal
  have hcontra : (1 / 8 : ℝ) * ((N : ℝ) / L) ≤ (72 / 1000 + 1 / 24 : ℝ) * ((N : ℝ) / L) := by
    calc (1 / 8 : ℝ) * ((N : ℝ) / L) ≤ (Pi_small.card : ℝ) := hPi_small_ge
      _ ≤ (2 * (H : ℝ)) * (4 * (N : ℝ) / (1000 * L ^ 2) + 51 * L * Real.exp (L / 3)) := hsum_A
      _ = (2 * (H : ℝ)) * (4 * (N : ℝ) / (1000 * L ^ 2)) +
            (2 * (H : ℝ)) * (51 * L * Real.exp (L / 3)) := by ring
      _ ≤ (72 / 1000 : ℝ) * ((N : ℝ) / L) + (1 / 24 : ℝ) * ((N : ℝ) / L) :=
          add_le_add hmain_part herr_part
      _ = (72 / 1000 + 1 / 24 : ℝ) * ((N : ℝ) / L) := by ring
  nlinarith [hNL_pos]



