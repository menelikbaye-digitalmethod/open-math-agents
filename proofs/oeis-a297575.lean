import OMAStatements.S_oeis_a297575

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.Proof_oeis_a297575

open scoped BigOperators
open Filter Topology ArithmeticFunction ArithmeticFunction.vonMangoldt

/-! ### Step 1: Divisibility criterion for `∑ d ∈ n.divisors, d` -/

private lemma ten_dvd_sum_divisors_of_exact_prime_dvd {n p : ℕ}
    (hp : p.Prime) (hp9 : (p : ZMod 10) = 9) (hdvd : p ∣ n) (hndvd : ¬ p ^ 2 ∣ n) :
    10 ∣ ∑ d ∈ n.divisors, d := by
  obtain ⟨m, rfl⟩ := hdvd
  have hpm : ¬ p ∣ m := fun h => hndvd (by rw [sq]; exact mul_dvd_mul_left p h)
  have hcop : p.Coprime m := hp.coprime_iff_not_dvd.mpr hpm
  have hsig : ∀ k : ℕ, ∑ d ∈ k.divisors, d = ArithmeticFunction.sigma 1 k := by
    intro k
    simp [ArithmeticFunction.sigma_apply]
  rw [hsig, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop]
  have hsigp : ArithmeticFunction.sigma 1 p = 1 + p := by
    rw [← hsig, hp.divisors, Finset.sum_pair hp.ne_one.symm]
  rw [hsigp]
  have h10 : 10 ∣ 1 + p := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [hp9]
    decide
  exact dvd_mul_of_dvd_left h10 _

/-! ### Step 2: Divergence of `∑_{p ≡ 9 (mod 10)} 1 / p` -/

private lemma sum_geom_div_bound {p N : ℕ} (hp : p.Prime) (hN : 0 < N) :
    ∑ k ∈ Finset.Icc 1 N, (1 / (N : ℝ)) * (Real.log p / (p : ℝ) ^ (1 + (k : ℝ) / N)) ≤
      (p : ℝ)⁻¹ := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp_gt1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.one_lt
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hlog_pos : 0 < Real.log p := Real.log_pos hp_gt1
  set r : ℝ := ((p : ℝ) ^ ((1 : ℝ) / N))⁻¹ with hr_def
  have hpr_gt1 : 1 < (p : ℝ) ^ ((1 : ℝ) / N) :=
    Real.one_lt_rpow hp_gt1 (by positivity)
  have hr_pos : 0 < r := inv_pos.mpr (by linarith)
  have hr_lt1 : r < 1 := inv_lt_one_of_one_lt₀ hpr_gt1
  have hterm : ∀ k ∈ Finset.Icc 1 N,
      (1 / (N : ℝ)) * (Real.log p / (p : ℝ) ^ (1 + (k : ℝ) / N)) =
        (Real.log p / N * (p : ℝ)⁻¹) * r ^ k := by
    intro k _
    have hpow : (p : ℝ) ^ (1 + (k : ℝ) / N) = (p : ℝ) * ((p : ℝ) ^ ((1 : ℝ) / N)) ^ k := by
      rw [Real.rpow_add hp_pos, Real.rpow_one, ← Real.rpow_natCast,
        ← Real.rpow_mul hp_pos.le]
      congr 2
      ring
    rw [hpow, hr_def, inv_pow]
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hsum_eq : ∑ k ∈ Finset.Icc 1 N, r ^ k = r * ∑ j ∈ Finset.range N, r ^ j := by
    have h1 : Finset.Icc 1 N = (Finset.range N).image (· + 1) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨hk1, hkN⟩
        exact ⟨k - 1, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩
        omega
    rw [h1, Finset.sum_image (by intro a _ b _ h; dsimp at h; omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ']
  have hgeom : ∑ k ∈ Finset.Icc 1 N, r ^ k ≤ (r⁻¹ - 1)⁻¹ := by
    rw [hsum_eq]
    have h1mr : 0 < 1 - r := sub_pos.mpr hr_lt1
    have hgs : (∑ j ∈ Finset.range N, r ^ j) * (1 - r) = 1 - r ^ N := by
      have := geom_sum_mul r N
      linarith
    have hle1 : ∑ j ∈ Finset.range N, r ^ j ≤ (1 - r)⁻¹ := by
      rw [← one_div, le_div_iff₀ h1mr, hgs]
      have : 0 ≤ r ^ N := pow_nonneg hr_pos.le N
      linarith
    have hrr : r * (1 - r)⁻¹ = (r⁻¹ - 1)⁻¹ := by
      have hr0 : r ≠ 0 := hr_pos.ne'
      have h1mr0 : 1 - r ≠ 0 := h1mr.ne'
      field_simp
    calc r * ∑ j ∈ Finset.range N, r ^ j
        ≤ r * (1 - r)⁻¹ := mul_le_mul_of_nonneg_left hle1 hr_pos.le
      _ = (r⁻¹ - 1)⁻¹ := hrr
  have hexp : Real.log p / N ≤ r⁻¹ - 1 := by
    rw [hr_def, inv_inv, Real.rpow_def_of_pos hp_pos]
    have := Real.add_one_le_exp (Real.log p * (1 / (N : ℝ)))
    have heq : Real.log p * (1 / (N : ℝ)) = Real.log p / N := by ring
    linarith
  have hgeom2 : ∑ k ∈ Finset.Icc 1 N, r ^ k ≤ (Real.log p / N)⁻¹ := by
    calc ∑ k ∈ Finset.Icc 1 N, r ^ k
        ≤ (r⁻¹ - 1)⁻¹ := hgeom
      _ ≤ (Real.log p / N)⁻¹ := inv_anti₀ (by positivity) hexp
  calc (Real.log p / N * (p : ℝ)⁻¹) * ∑ k ∈ Finset.Icc 1 N, r ^ k
      ≤ (Real.log p / N * (p : ℝ)⁻¹) * (Real.log p / N)⁻¹ := by
        apply mul_le_mul_of_nonneg_left hgeom2
        positivity
    _ = (p : ℝ)⁻¹ := by
        have hln : Real.log p / N ≠ 0 := by positivity
        field_simp

private lemma not_summable_prime_mod_inv {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    ¬ Summable fun n : ℕ => if n.Prime ∧ (n : ZMod q) = a then (n : ℝ)⁻¹ else 0 := by
  intro hsum
  set S : ℝ := ∑' n : ℕ, if n.Prime ∧ (n : ZMod q) = a then (n : ℝ)⁻¹ else 0
  obtain ⟨C, hC⟩ := LSeries_residueClass_lower_bound ha
  have hnonprime_sum := summable_residueClass_non_primes_div a
  set C1 : ℝ := ∑' n : ℕ, (if n.Prime then 0 else residueClass a n) / (n : ℝ)
  have hsum_p_x : ∀ {x : ℝ}, 1 < x →
      Summable fun n : ℕ => (if n.Prime then residueClass a n else 0) / (n : ℝ) ^ x := by
    intro x hx
    have hsum_all : Summable fun n : ℕ => residueClass a n / (n : ℝ) ^ x :=
      LSeries.summable_real_of_abscissaOfAbsConv_lt <|
        (abscissaOfAbsConv_residueClass_le_one a).trans_lt (mod_cast hx)
    refine hsum_all.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    · positivity [residueClass_nonneg a n]
    · refine div_le_div_of_nonneg_right ?_ (by positivity)
      split_ifs
      · exact le_rfl
      · exact residueClass_nonneg a n
  have hprime_lb : ∀ {x : ℝ}, x ∈ Set.Ioc 1 2 →
      (q.totient : ℝ)⁻¹ / (x - 1) - (C + C1) ≤
        ∑' n : ℕ, (if n.Prime then residueClass a n else 0) / (n : ℝ) ^ x := by
    intro x hx
    have hsum_all : Summable fun n : ℕ => residueClass a n / (n : ℝ) ^ x :=
      LSeries.summable_real_of_abscissaOfAbsConv_lt <|
        (abscissaOfAbsConv_residueClass_le_one a).trans_lt (mod_cast hx.1)
    have hsum_p := hsum_p_x hx.1
    have hsum_np : Summable fun n : ℕ => (if n.Prime then 0 else residueClass a n) / (n : ℝ) ^ x := by
      refine hsum_all.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
      · positivity [residueClass_nonneg a n]
      · refine div_le_div_of_nonneg_right ?_ (by positivity)
        split_ifs
        · exact residueClass_nonneg a n
        · exact le_rfl
    have hsplit : (∑' n : ℕ, residueClass a n / (n : ℝ) ^ x) =
        (∑' n : ℕ, (if n.Prime then residueClass a n else 0) / (n : ℝ) ^ x) +
        (∑' n : ℕ, (if n.Prime then 0 else residueClass a n) / (n : ℝ) ^ x) := by
      rw [← hsum_p.tsum_add hsum_np]
      refine tsum_congr fun n => ?_
      split_ifs <;> simp
    have hnp_le : (∑' n : ℕ, (if n.Prime then 0 else residueClass a n) / (n : ℝ) ^ x) ≤ C1 := by
      refine hsum_np.tsum_le_tsum (fun n => ?_) hnonprime_sum
      rcases n.eq_zero_or_pos with rfl | hn
      · simp
      · refine div_le_div_of_nonneg_left ?_ (mod_cast hn) ?_
        · split_ifs
          · exact le_rfl
          · exact residueClass_nonneg a n
        · conv_lhs => rw [← Real.rpow_one (n : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hx.1.le
    linarith [hC hx]
  have hharm_pos : ∀ N : ℕ, 0 < N →
      ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ ≤ (q.totient : ℝ) * (S + C + C1) := by
    intro N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    let f : ℕ → ℕ → ℝ := fun k n =>
      (1 / (N : ℝ)) * ((if n.Prime then residueClass a n else 0) / (n : ℝ) ^ (1 + (k : ℝ) / N))
    have hf_summable : ∀ k ∈ Finset.Icc 1 N, Summable (f k) := by
      intro k hk
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
      have hx : 1 < 1 + (k : ℝ) / N := by linarith [div_pos hk_pos hN_pos]
      exact (hsum_p_x hx).mul_left (1 / (N : ℝ))
    have hsum_lb : (q.totient : ℝ)⁻¹ * (∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹) - (C + C1) ≤
        ∑ k ∈ Finset.Icc 1 N, ∑' n : ℕ, f k n := by
      have h1 : ∀ k ∈ Finset.Icc 1 N,
          (1 / (N : ℝ)) * ((q.totient : ℝ)⁻¹ / ((k : ℝ) / N) - (C + C1)) ≤ ∑' n : ℕ, f k n := by
        intro k hk
        obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
        have hx_mem : 1 + (k : ℝ) / N ∈ Set.Ioc 1 2 := by
          refine ⟨by linarith [div_pos hk_pos hN_pos], ?_⟩
          have : (k : ℝ) / N ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr hkN)
          linarith
        have hlb := hprime_lb hx_mem
        rw [add_sub_cancel_left] at hlb
        have htsum_mul : ∑' n : ℕ, f k n =
            (1 / (N : ℝ)) * ∑' n : ℕ, (if n.Prime then residueClass a n else 0) / (n : ℝ) ^ (1 + (k : ℝ) / N) :=
          tsum_mul_left
        rw [htsum_mul]
        exact mul_le_mul_of_nonneg_left hlb (by positivity)
      have h2 := Finset.sum_le_sum h1
      have hlhs : ∑ k ∈ Finset.Icc 1 N, (1 / (N : ℝ)) * ((q.totient : ℝ)⁻¹ / ((k : ℝ) / N) - (C + C1)) =
          (q.totient : ℝ)⁻¹ * (∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹) - (C + C1) := by
        have hsub : ∀ k ∈ Finset.Icc 1 N,
            (1 / (N : ℝ)) * ((q.totient : ℝ)⁻¹ / ((k : ℝ) / N) - (C + C1)) =
              (q.totient : ℝ)⁻¹ * (k : ℝ)⁻¹ - (1 / (N : ℝ)) * (C + C1) := by
          intro k hk
          have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
          have hN0 : (N : ℝ) ≠ 0 := hN_pos.ne'
          field_simp
        rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Nat.card_Icc, show N + 1 - 1 = N by omega, nsmul_eq_mul]
        have hN0 : (N : ℝ) ≠ 0 := hN_pos.ne'
        field_simp
      linarith
    have hsum_ub : ∑ k ∈ Finset.Icc 1 N, ∑' n : ℕ, f k n ≤ S := by
      rw [← Summable.tsum_finsetSum hf_summable]
      have hsum_lhs : Summable fun n : ℕ => ∑ k ∈ Finset.Icc 1 N, f k n :=
        summable_sum hf_summable
      refine hsum_lhs.tsum_le_tsum (fun n => ?_) hsum
      by_cases hpa : n.Prime ∧ (n : ZMod q) = a
      · simp only [hpa, and_self, ↓reduceIte]
        have hres : residueClass a n = Real.log n := by
          simp [residueClass, Set.indicator_of_mem, hpa.2, vonMangoldt_apply_prime hpa.1]
        have heq : ∀ k ∈ Finset.Icc 1 N,
            f k n = (1 / (N : ℝ)) * (Real.log n / (n : ℝ) ^ (1 + (k : ℝ) / N)) := by
          intro k _
          simp only [f, hpa.1, ↓reduceIte, hres]
        rw [Finset.sum_congr rfl heq]
        exact sum_geom_div_bound hpa.1 hN
      · simp only [hpa, ↓reduceIte]
        have hzero : ∀ k ∈ Finset.Icc 1 N, f k n = 0 := by
          intro k _
          by_cases hp : n.Prime
          · have hna : (n : ZMod q) ≠ a := fun h => hpa ⟨hp, h⟩
            simp [f, hp, residueClass, Set.indicator_of_notMem, hna]
          · simp [f, hp]
        rw [Finset.sum_eq_zero hzero]
    have htot_pos : (0 : ℝ) < q.totient :=
      Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
    have hcomb : (q.totient : ℝ)⁻¹ * (∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹) ≤ S + C + C1 := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb htot_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ htot_pos.ne', one_mul] at hmul
    exact hmul
  have hharm_bdd : ∀ M : ℕ, ∑ k ∈ Finset.range M, (k : ℝ)⁻¹ ≤
      max 0 ((q.totient : ℝ) * (S + C + C1)) := by
    intro M
    rcases M with _ | N
    · simp
    · rcases N.eq_zero_or_pos with rfl | hN
      · simp
      · have heq : ∑ k ∈ Finset.range (N + 1), (k : ℝ)⁻¹ = ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ := by
          rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos N)]
          simp only [Nat.cast_zero, inv_zero, zero_add]
          rfl
        rw [heq]
        exact (hharm_pos N hN).trans (le_max_right _ _)
  exact Real.not_summable_natCast_inv
    (summable_of_sum_range_le (fun _ => by positivity) hharm_bdd)

private lemma exists_finset_primes_mod_ten_sum_inv_gt (B : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ (p : ZMod 10) = 9) ∧ B < ∑ p ∈ S, (p : ℝ)⁻¹ := by
  have h9 : IsUnit (9 : ZMod 10) := ⟨⟨9, 9, by decide, by decide⟩, rfl⟩
  have hns := not_summable_prime_mod_inv h9
  let g : ℕ → ℝ := fun n => if n.Prime ∧ (n : ZMod 10) = 9 then (n : ℝ)⁻¹ else 0
  have hg_nonneg : ∀ n, 0 ≤ g n := fun n => by dsimp [g]; split_ifs <;> positivity
  have hex : ∃ T : Finset ℕ, B < ∑ n ∈ T, g n := by
    by_contra h
    push Not at h
    exact hns (summable_of_sum_le hg_nonneg h)
  obtain ⟨T, hT⟩ := hex
  refine ⟨T.filter (fun p => p.Prime ∧ (p : ZMod 10) = 9), ?_, ?_⟩
  · intro p hp
    exact (Finset.mem_filter.mp hp).2
  · convert hT using 1
    rw [Finset.sum_filter]

/-! ### Step 3: Periodicity and CRT upper bound on avoiding `p ∥ n` -/

private def avoids (S : Finset ℕ) (n : ℕ) : Prop :=
  ∀ p ∈ S, ¬ (p ∣ n ∧ ¬ p ^ 2 ∣ n)

private instance (S : Finset ℕ) : DecidablePred (avoids S) := by
  unfold avoids
  infer_instance

private lemma avoids_mod_iff {S : Finset ℕ} {M n : ℕ}
    (hM : ∀ p ∈ S, p ^ 2 ∣ M) : avoids S (n % M) ↔ avoids S n := by
  refine forall₂_congr fun p hp => ?_
  have hp2 : p ^ 2 ∣ M := hM p hp
  have hp1 : p ∣ M := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hp2
  rw [Nat.dvd_mod_iff hp1, Nat.dvd_mod_iff hp2]

private lemma card_filter_avoids_Ioc_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (N : ℕ) :
    ((Finset.Ioc 0 N).filter (avoids S)).card ≤
      (N / (∏ p ∈ S, p ^ 2) + 1) * ((Finset.range (∏ p ∈ S, p ^ 2)).filter (avoids S)).card := by
  set M := ∏ p ∈ S, p ^ 2 with hM_def
  have hM_pos : 0 < M := Finset.prod_pos fun p hp => pow_pos (hS p hp).pos 2
  have hM_dvd : ∀ p ∈ S, p ^ 2 ∣ M := fun p hp => Finset.dvd_prod_of_mem _ hp
  have hcard_prod :
      (N / M + 1) * ((Finset.range M).filter (avoids S)).card =
        ((Finset.range (N / M + 1)) ×ˢ ((Finset.range M).filter (avoids S))).card := by
    rw [Finset.card_product, Finset.card_range]
  rw [hcard_prod]
  refine Finset.card_le_card_of_injOn (fun n => (n / M, n % M)) ?_ ?_
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hn
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_filter]
    refine ⟨Nat.lt_succ_of_le (Nat.div_le_div_right hn.1.2), Nat.mod_lt n hM_pos, ?_⟩
    exact (avoids_mod_iff hM_dvd).mpr hn.2
  · intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    rw [← Nat.div_add_mod a M, ← Nat.div_add_mod b M, hab.1, hab.2]

private lemma card_filter_avoids_singleton_le {p : ℕ} (hp : p.Prime) :
    ((Finset.range (p ^ 2)).filter (avoids {p})).card ≤ p ^ 2 - (p - 1) := by
  have hadd := Finset.card_filter_add_card_filter_not (s := Finset.range (p ^ 2)) (p := avoids {p})
  rw [Finset.card_range] at hadd
  have hbad_ge : p - 1 ≤ ((Finset.range (p ^ 2)).filter (fun n => ¬ avoids {p} n)).card := by
    have hcard_ico : (Finset.Ico 1 p).card = p - 1 := by simp
    rw [← hcard_ico]
    refine Finset.card_le_card_of_injOn (fun k => p * k) ?_ ?_
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_Ico] at hk
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, ?_⟩
      · calc p * k < p * p := Nat.mul_lt_mul_of_pos_left hk.2 hp.pos
          _ = p ^ 2 := (sq p).symm
      · simp only [avoids, Finset.mem_singleton, forall_eq, not_not]
        refine ⟨dvd_mul_right p k, fun h => ?_⟩
        rw [sq] at h
        have hpk : p ∣ k := (mul_dvd_mul_iff_left hp.ne_zero).mp h
        have hle := Nat.le_of_dvd (by omega) hpk
        omega
    · intro a _ b _ hab
      exact mul_left_cancel₀ hp.ne_zero hab
  omega

private lemma card_filter_avoids_range_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ((Finset.range (∏ p ∈ S, p ^ 2)).filter (avoids S)).card ≤
      ∏ p ∈ S, (p ^ 2 - (p - 1)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact (Finset.card_filter_le _ _).trans (by simp)
  | @insert p s hp_not_mem ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hp_not_mem, Finset.prod_insert hp_not_mem]
    set M := ∏ q ∈ s, q ^ 2 with hM_def
    have hM_pos : 0 < M := Finset.prod_pos fun q hq => pow_pos (hs q hq).pos 2
    have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
    have hcop : (p ^ 2).Coprime M := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hne : p ≠ q := fun h => hp_not_mem (h ▸ hq)
      have hcop_pq : p.Coprime q := (hp.coprime_iff_not_dvd).mpr fun h =>
        hne ((hs q hq).eq_one_or_self_of_dvd p h |>.resolve_left hp.ne_one)
      exact (hcop_pq.pow_left 2).pow_right 2
    have hM_dvd : ∀ q ∈ s, q ^ 2 ∣ M := fun q hq => Finset.dvd_prod_of_mem _ hq
    have hcard_le :
        ((Finset.range (p ^ 2 * M)).filter (avoids (insert p s))).card ≤
          ((Finset.range (p ^ 2)).filter (avoids {p})).card *
          ((Finset.range M).filter (avoids s)).card := by
      rw [← Finset.card_product]
      refine Finset.card_le_card_of_injOn (fun n => (n % p ^ 2, n % M)) ?_ ?_
      · intro n hn
        simp only [Finset.mem_coe, Finset.mem_filter] at hn
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_range]
        refine ⟨⟨Nat.mod_lt n hp2_pos, ?_⟩, ⟨Nat.mod_lt n hM_pos, ?_⟩⟩
        · have havp : avoids {p} n := by
            intro q hq
            rw [Finset.mem_singleton.mp hq]
            exact hn.2 p (Finset.mem_insert_self p s)
          exact (avoids_mod_iff (by intro q hq; rw [Finset.mem_singleton.mp hq])).mpr havp
        · have havs : avoids s n := fun q hq => hn.2 q (Finset.mem_insert_of_mem hq)
          exact (avoids_mod_iff hM_dvd).mpr havs
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha hb
        simp only [Prod.mk.injEq] at hab
        have hmod1 : a ≡ b [MOD p ^ 2] := hab.1
        have hmod2 : a ≡ b [MOD M] := hab.2
        have hmod := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmod1, hmod2⟩
        rw [Nat.ModEq, Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at hmod
        exact hmod
    calc ((Finset.range (p ^ 2 * M)).filter (avoids (insert p s))).card
        ≤ ((Finset.range (p ^ 2)).filter (avoids {p})).card *
          ((Finset.range M).filter (avoids s)).card := hcard_le
      _ ≤ (p ^ 2 - (p - 1)) * ∏ q ∈ s, (q ^ 2 - (q - 1)) :=
          Nat.mul_le_mul (card_filter_avoids_singleton_le hp) (ih hs)

/-! ### Step 4: Natural density converges to 1 -/

private lemma prod_factor_le_exp (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, ((p ^ 2 - (p - 1) : ℕ) : ℝ)) / (∏ p ∈ S, ((p ^ 2 : ℕ) : ℝ)) ≤
      Real.exp (-((1 / 2 : ℝ) * ∑ p ∈ S, (p : ℝ)⁻¹)) := by
  rw [← Finset.prod_div_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_le_prod (fun p hp => by positivity) (fun p hp => ?_)
  have hp2 : 2 ≤ p := (hS p hp).two_le
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (hS p hp).pos
  have hcast : ((p ^ 2 - (p - 1) : ℕ) : ℝ) = (p : ℝ) ^ 2 - (p : ℝ) + 1 := by
    have h1 : p - 1 ≤ p ^ 2 := le_trans (Nat.sub_le p 1) (by rw [sq]; exact Nat.le_mul_self p)
    have h2 : 1 ≤ p := by omega
    rw [Nat.cast_sub h1, Nat.cast_sub h2]
    push_cast
    ring
  rw [hcast]
  have hle1 : ((p : ℝ) ^ 2 - (p : ℝ) + 1) / ((p ^ 2 : ℕ) : ℝ) ≤ 1 - (1 / 2 : ℝ) * (p : ℝ)⁻¹ := by
    push_cast
    have hp_ge2 : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hp2
    rw [div_le_iff₀ (pow_pos hp_pos 2)]
    have hcalc : (1 - 1 / 2 * (p : ℝ)⁻¹) * (p : ℝ) ^ 2 = (p : ℝ) ^ 2 - (p : ℝ) / 2 := by
      field_simp
    rw [hcalc]
    linarith
  have hle2 : 1 - (1 / 2 : ℝ) * (p : ℝ)⁻¹ ≤ Real.exp (-((1 / 2 : ℝ) * (p : ℝ)⁻¹)) := by
    have := Real.add_one_le_exp (-((1 / 2 : ℝ) * (p : ℝ)⁻¹))
    linarith
  exact hle1.trans hle2

private lemma main_proof :
    Filter.Tendsto (fun N : ℕ => (OMA.S_oeis_a297575.count 10 N : ℝ) / N)
      Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let B : ℝ := 2 * (|Real.log (ε / 2)| + 1)
  obtain ⟨S, hS, hB⟩ := exists_finset_primes_mod_ten_sum_inv_gt B
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => (hS p hp).1
  set M : ℕ := ∏ p ∈ S, p ^ 2 with hM_def
  have hM_pos : 0 < M := Finset.prod_pos fun p hp => pow_pos (hS_prime p hp).pos 2
  have hexp_lt : Real.exp (-((1 / 2 : ℝ) * ∑ p ∈ S, (p : ℝ)⁻¹)) < ε / 2 := by
    have hlt : -((1 / 2 : ℝ) * ∑ p ∈ S, (p : ℝ)⁻¹) < Real.log (ε / 2) := by
      have h1 : |Real.log (ε / 2)| + 1 < (1 / 2 : ℝ) * ∑ p ∈ S, (p : ℝ)⁻¹ := by
        dsimp [B] at hB
        linarith
      have h2 : -Real.log (ε / 2) ≤ |Real.log (ε / 2)| := neg_le_abs _
      linarith
    calc Real.exp (-((1 / 2 : ℝ) * ∑ p ∈ S, (p : ℝ)⁻¹))
        < Real.exp (Real.log (ε / 2)) := Real.exp_lt_exp.mpr hlt
      _ = ε / 2 := Real.exp_log (half_pos hε)
  refine ⟨max 1 (Nat.ceil (2 * (M : ℝ) / ε) + 1), fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : Nat.ceil (2 * (M : ℝ) / ε) + 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hcount_le : OMA.S_oeis_a297575.count 10 N ≤ N := by
    unfold OMA.S_oeis_a297575.count
    calc ((Finset.Ioc 0 N).filter (fun n => 10 ∣ ∑ d ∈ n.divisors, d)).card
        ≤ (Finset.Ioc 0 N).card := Finset.card_filter_le _ _
      _ = N := by simp
  have hdiv_le_one : (OMA.S_oeis_a297575.count 10 N : ℝ) / N ≤ 1 := by
    rw [div_le_one hN_pos]
    exact Nat.cast_le.mpr hcount_le
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hdiv_le_one), neg_sub]
  set badN : ℕ := ((Finset.Ioc 0 N).filter (fun n => ¬ 10 ∣ ∑ d ∈ n.divisors, d)).card
  have hsum_card : OMA.S_oeis_a297575.count 10 N + badN = N := by
    unfold OMA.S_oeis_a297575.count
    have := Finset.card_filter_add_card_filter_not (s := Finset.Ioc 0 N)
      (p := fun n => 10 ∣ ∑ d ∈ n.divisors, d)
    simpa using this
  have h1_sub : 1 - (OMA.S_oeis_a297575.count 10 N : ℝ) / N = (badN : ℝ) / N := by
    have hcast : (OMA.S_oeis_a297575.count 10 N : ℝ) + (badN : ℝ) = (N : ℝ) := by
      exact_mod_cast hsum_card
    field_simp
    linarith
  rw [h1_sub]
  have hbad_le_avoids : badN ≤ ((Finset.Ioc 0 N).filter (avoids S)).card := by
    refine Finset.card_le_card fun n hn => ?_
    simp only [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, fun p hp hpp =>
      hn.2 (ten_dvd_sum_divisors_of_exact_prime_dvd (hS p hp).1 (hS p hp).2 hpp.1 hpp.2)⟩
  set P : ℕ := ∏ p ∈ S, (p ^ 2 - (p - 1)) with hP_def
  have hbad_le : badN ≤ (N / M + 1) * P := by
    calc badN
        ≤ ((Finset.Ioc 0 N).filter (avoids S)).card := hbad_le_avoids
      _ ≤ (N / M + 1) * ((Finset.range M).filter (avoids S)).card :=
          card_filter_avoids_Ioc_le S hS_prime N
      _ ≤ (N / M + 1) * P :=
          Nat.mul_le_mul_left _ (card_filter_avoids_range_le S hS_prime)
  have hP_le_M : P ≤ M := Finset.prod_le_prod' fun p _ => Nat.sub_le _ _
  have hbad_real : (badN : ℝ) / N ≤ (P : ℝ) / M + (M : ℝ) / N := by
    have h1 : (badN : ℝ) ≤ ((N / M : ℕ) + 1 : ℝ) * (P : ℝ) := by exact_mod_cast hbad_le
    have h2 : ((N / M : ℕ) : ℝ) ≤ (N : ℝ) / M := Nat.cast_div_le
    have hP_nonneg : (0 : ℝ) ≤ P := Nat.cast_nonneg P
    have hP_le_Mr : (P : ℝ) ≤ M := Nat.cast_le.mpr hP_le_M
    have hM_pos_r : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
    have h3 : (badN : ℝ) ≤ ((N : ℝ) / M + 1) * (P : ℝ) := by
      calc (badN : ℝ) ≤ ((N / M : ℕ) + 1 : ℝ) * (P : ℝ) := h1
        _ ≤ ((N : ℝ) / M + 1) * (P : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) hP_nonneg
    have h4 : (badN : ℝ) / N ≤ (((N : ℝ) / M + 1) * (P : ℝ)) / N :=
      div_le_div_of_nonneg_right h3 hN_pos.le
    have h5 : (((N : ℝ) / M + 1) * (P : ℝ)) / N = (P : ℝ) / M + (P : ℝ) / N := by
      field_simp
    have h6 : (P : ℝ) / N ≤ (M : ℝ) / N := div_le_div_of_nonneg_right hP_le_Mr hN_pos.le
    linarith
  have hPM_le : (P : ℝ) / M ≤ Real.exp (-((1 / 2 : ℝ) * ∑ p ∈ S, (p : ℝ)⁻¹)) := by
    have hPc : (P : ℝ) = ∏ p ∈ S, ((p ^ 2 - (p - 1) : ℕ) : ℝ) := by
      simp [hP_def]
    have hMc : (M : ℝ) = ∏ p ∈ S, ((p ^ 2 : ℕ) : ℝ) := by
      simp [hM_def]
    rw [hPc, hMc]
    exact prod_factor_le_exp S hS_prime
  have hMN_lt : (M : ℝ) / N < ε / 2 := by
    have hceil : 2 * (M : ℝ) / ε < (N : ℝ) := by
      have hle : 2 * (M : ℝ) / ε ≤ Nat.ceil (2 * (M : ℝ) / ε) := Nat.le_ceil _
      have hlt : (Nat.ceil (2 * (M : ℝ) / ε) : ℝ) < N := by
        exact_mod_cast (by omega : Nat.ceil (2 * (M : ℝ) / ε) < N)
      linarith
    rw [div_lt_iff₀ hN_pos]
    have hmul := mul_lt_mul_of_pos_right hceil (half_pos hε)
    have heq : 2 * (M : ℝ) / ε * (ε / 2) = M := by field_simp
    linarith
  linarith

end OMA.Proof_oeis_a297575

theorem OMA.solution : type_of% @OMA.S_oeis_a297575.main :=
  OMA.Proof_oeis_a297575.main_proof
