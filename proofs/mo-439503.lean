import OMAStatements.S_mo_439503

namespace OMA.P_mo_439503

open MeasureTheory OMA.S_mo_439503

private def u0 : ZPoint := (1, 0)
private def v0 : ZPoint := (0, 1)

private lemma cone_u0_v0 (x : E) : x ∈ cone u0 v0 ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 := by
  constructor
  · rintro ⟨a, b, ha, hb, hx0, hx1⟩
    simp only [u0, v0, Int.cast_one, Int.cast_zero, mul_one, mul_zero, add_zero, zero_add] at hx0 hx1
    exact ⟨hx0 ▸ ha, hx1 ▸ hb⟩
  · rintro ⟨hx0, hx1⟩
    refine ⟨x 0, x 1, hx0, hx1, ?_, ?_⟩
    · simp [u0, v0]
    · simp [u0, v0]

private lemma measurableSet_cone_u0_v0 : MeasurableSet (cone u0 v0) := by
  have hEq : cone u0 v0 = ((fun x : E => x 0) ⁻¹' Set.Ici 0) ∩ ((fun x : E => x 1) ⁻¹' Set.Ici 0) := by
    ext x
    simp [cone_u0_v0]
  rw [hEq]
  have h0 : Continuous (fun x : E => x 0) := by fun_prop
  have h1 : Continuous (fun x : E => x 1) := by fun_prop
  exact (isClosed_Ici.preimage h0).measurableSet.inter (isClosed_Ici.preimage h1).measurableSet

private def pq : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | j + 1 => (3 * (pq j).1 - 4 * (pq j).2, 4 * (pq j).1 + 3 * (pq j).2)

private lemma pq_sq (j : ℕ) : (pq j).1 ^ 2 + (pq j).2 ^ 2 = (5 : ℤ) ^ (2 * j) := by
  induction j with
  | zero => simp [pq]
  | succ j ih =>
    simp only [pq]
    have hpow : (5 : ℤ) ^ (2 * (j + 1)) = 25 * (5 : ℤ) ^ (2 * j) := by
      rw [mul_add, mul_one, pow_add]
      ring
    rw [hpow, ← ih]
    ring

private lemma pq_mod5 (j : ℕ) (hj : 1 ≤ j) : (pq j).1 % 5 = 3 ∧ (pq j).2 % 5 = 4 := by
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero => simp [pq]
    | succ k =>
      have ⟨h1, h2⟩ := ih (Nat.succ_le_succ (Nat.zero_le k))
      rw [pq]
      dsimp only
      omega

private def pt (N j : ℕ) : ZPoint :=
  (|(pq j).1| * (5 : ℤ) ^ (N - j), |(pq j).2| * (5 : ℤ) ^ (N - j))

private lemma pt_mem_shell {N j : ℕ} (hj : j ≤ N) :
    pt N j ∈ shell u0 v0 (5 ^ (2 * N)) := by
  have hsq : (pt N j).1 ^ 2 + (pt N j).2 ^ 2 = ((5 ^ (2 * N) : ℕ) : ℤ) := by
    simp only [pt, mul_pow, sq_abs]
    rw [← add_mul, pq_sq j, ← pow_mul, ← pow_add]
    have hexp : 2 * j + (N - j) * 2 = 2 * N := by omega
    rw [hexp]
    norm_cast
  have hle1 : (pt N j).1 ^ 2 ≤ ((5 ^ (2 * N) : ℕ) : ℤ) := by
    have : 0 ≤ (pt N j).2 ^ 2 := sq_nonneg _
    linarith
  have hle2 : (pt N j).2 ^ 2 ≤ ((5 ^ (2 * N) : ℕ) : ℤ) := by
    have : 0 ≤ (pt N j).1 ^ 2 := sq_nonneg _
    linarith
  have hbox1 : -((5 ^ (2 * N) : ℕ) : ℤ) - 1 ≤ (pt N j).1 ∧ (pt N j).1 ≤ ((5 ^ (2 * N) : ℕ) : ℤ) + 1 := by
    constructor <;> nlinarith
  have hbox2 : -((5 ^ (2 * N) : ℕ) : ℤ) - 1 ≤ (pt N j).2 ∧ (pt N j).2 ≤ ((5 ^ (2 * N) : ℕ) : ℤ) + 1 := by
    constructor <;> nlinarith
  have hcone : loc (pt N j) ∈ cone u0 v0 := by
    rw [cone_u0_v0]
    have hp1 : (0 : ℤ) ≤ (pt N j).1 := mul_nonneg (abs_nonneg _) (pow_nonneg (by norm_num) _)
    have hp2 : (0 : ℤ) ≤ (pt N j).2 := mul_nonneg (abs_nonneg _) (pow_nonneg (by norm_num) _)
    have hloc0 : (loc (pt N j)) 0 = ((pt N j).1 : ℝ) := by simp [loc]
    have hloc1 : (loc (pt N j)) 1 = ((pt N j).2 : ℝ) := by simp [loc]
    rw [hloc0, hloc1]
    exact ⟨by simp [hp1], by simp [hp2]⟩
  unfold shell
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  exact ⟨⟨hbox1, hbox2⟩, hsq, hcone⟩

private lemma pt_ne_of_lt {N j k : ℕ} (hjk : j < k) (hk : k ≤ N) :
    pt N j ≠ pt N k := by
  intro heq
  have hfst : |(pq j).1| * (5 : ℤ) ^ (N - j) = |(pq k).1| * (5 : ℤ) ^ (N - k) :=
    congrArg Prod.fst heq
  have hexp : N - j = (k - j) + (N - k) := by omega
  rw [hexp, pow_add, ← mul_assoc] at hfst
  have hpow_ne : (5 : ℤ) ^ (N - k) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hcancel : |(pq j).1| * (5 : ℤ) ^ (k - j) = |(pq k).1| := mul_right_cancel₀ hpow_ne hfst
  have hdvd : (5 : ℤ) ∣ |(pq k).1| := by
    rw [← hcancel]
    have h5 : (5 : ℤ) ∣ (5 : ℤ) ^ (k - j) := dvd_pow_self 5 (by omega)
    exact dvd_mul_of_dvd_right h5 _
  rcases hdvd with ⟨r, hr⟩
  have hmod : (pq k).1 % 5 = 3 := (pq_mod5 k (by omega)).1
  rcases abs_cases (pq k).1 with ⟨habs, _⟩ | ⟨habs, _⟩ <;> omega

private lemma card_shell_ge (N : ℕ) : N ≤ (shell u0 v0 (5 ^ (2 * N))).card := by
  have hinj : Set.InjOn (pt N) (Finset.Icc 1 N : Set ℕ) := by
    intro j hj k hk hEq
    simp only [Finset.coe_Icc, Set.mem_Icc] at hj hk
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · exact absurd hEq (pt_ne_of_lt hlt hk.2)
    · rfl
    · exact absurd hEq.symm (pt_ne_of_lt hgt hj.2)
  have hsub : (Finset.Icc 1 N).image (pt N) ⊆ shell u0 v0 (5 ^ (2 * N)) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨j, hj, rfl⟩
    exact pt_mem_shell (Finset.mem_Icc.mp hj).2
  calc
    N = ((Finset.Icc 1 N).image (pt N)).card := by
      rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
      omega
    _ ≤ (shell u0 v0 (5 ^ (2 * N))).card := Finset.card_le_card hsub

private lemma int_sq_mod_two (x : ℤ) : x ^ 2 % 2 = x % 2 := by
  rcases Int.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> ring_nf <;> omega

private lemma phase_half_of_odd_sq {z : ZPoint} {m : ℕ}
    (hm : m % 2 = 1) (hsq : z.1 ^ 2 + z.2 ^ 2 = (m : ℤ)) :
    phase (1 / 2) (1 / 2) (loc z) = -1 := by
  have hpar1 : z.1 ^ 2 % 2 = z.1 % 2 := int_sq_mod_two z.1
  have hpar2 : z.2 ^ 2 % 2 = z.2 % 2 := int_sq_mod_two z.2
  have hodd : (z.1 + z.2) % 2 = 1 := by omega
  obtain ⟨t, ht⟩ : ∃ t : ℤ, z.1 + z.2 = 2 * t + 1 := ⟨(z.1 + z.2 - 1) / 2, by omega⟩
  have hloc0 : (loc z) 0 = (z.1 : ℝ) := by simp [loc]
  have hloc1 : (loc z) 1 = (z.2 : ℝ) := by simp [loc]
  unfold phase
  rw [hloc0, hloc1]
  have harg :
      2 * (Real.pi : ℂ) * Complex.I *
          (((1 / 2 : ℝ) : ℂ) * ((z.1 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * ((z.2 : ℝ) : ℂ)) =
        (Real.pi : ℂ) * Complex.I + (t : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    have htC : (z.1 : ℂ) + (z.2 : ℂ) = 2 * (t : ℂ) + 1 := by exact_mod_cast ht
    push_cast
    linear_combination (Real.pi : ℂ) * Complex.I * htC
  rw [harg, Complex.exp_periodic.int_mul t, Complex.exp_pi_mul_I]

private lemma norm_shellSum_pow5 (N : ℕ) :
    ‖shellSum u0 v0 (1 / 2) (1 / 2) (5 ^ (2 * N))‖ = ((shell u0 v0 (5 ^ (2 * N))).card : ℝ) := by
  have hm : (5 ^ (2 * N)) % 2 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have hsum :
      shellSum u0 v0 (1 / 2) (1 / 2) (5 ^ (2 * N)) = -((shell u0 v0 (5 ^ (2 * N))).card : ℂ) := by
    unfold shellSum
    have hcongr :
        ∑ z ∈ shell u0 v0 (5 ^ (2 * N)), phase (1 / 2) (1 / 2) (loc z) =
          ∑ _z ∈ shell u0 v0 (5 ^ (2 * N)), (-1 : ℂ) := by
      refine Finset.sum_congr rfl ?_
      intro z hz
      unfold shell at hz
      simp only [Finset.mem_filter] at hz
      exact phase_half_of_odd_sq hm hz.2.1
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hsum, norm_neg, Complex.norm_natCast]

private lemma norm_phase (a b : ℝ) (x : E) : ‖phase a b x‖ = 1 := by
  unfold phase
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) * (x 0 : ℝ) + (b : ℂ) * (x 1 : ℝ)) =
        ((2 * Real.pi * (a * x 0 + b * x 1) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma continuous_phase (a b : ℝ) : Continuous (phase a b) := by
  unfold phase
  fun_prop

private lemma volume_closedBall_E {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall (0 : E) r) = ENNReal.ofReal (r ^ 2 * Real.pi) := by
  rw [EuclideanSpace.volume_closedBall]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  have hpi : √Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hgam : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
    norm_num [Real.Gamma_two]
  rw [hpi, hgam, div_one, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (sq_nonneg r)]

private lemma regionIntegral_diff_bound {s : ℝ} (hs : 1 / 4 ≤ s) :
    ‖regionIntegral u0 v0 (1 / 2) (1 / 2) s -
        regionIntegral u0 v0 (1 / 2) (1 / 2) (s - 1 / 4)‖ ≤ 1 := by
  set C1 : Set E := Metric.closedBall 0 (Real.sqrt s)
  set C2 : Set E := Metric.closedBall 0 (Real.sqrt (s - 1 / 4))
  set A : Set E := cone u0 v0 ∩ C1
  set B : Set E := cone u0 v0 ∩ C2
  have hs0 : 0 ≤ s := by linarith
  have hs1 : 0 ≤ s - 1 / 4 := by linarith
  have hC21 : C2 ⊆ C1 := Metric.closedBall_subset_closedBall (Real.sqrt_le_sqrt (by linarith))
  have hBA : B ⊆ A := Set.inter_subset_inter_right _ hC21
  have hIntC1 : IntegrableOn (phase (1 / 2) (1 / 2)) C1 volume :=
    (continuous_phase (1 / 2) (1 / 2)).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (Real.sqrt s))
  have hIntB : IntegrableOn (phase (1 / 2) (1 / 2)) B volume :=
    hIntC1.mono_set (Set.inter_subset_right.trans hC21)
  have hIntDiff : IntegrableOn (phase (1 / 2) (1 / 2)) (A \ B) volume :=
    hIntC1.mono_set (Set.sdiff_subset.trans Set.inter_subset_right)
  have hMeasA : MeasurableSet A :=
    measurableSet_cone_u0_v0.inter Metric.isClosed_closedBall.measurableSet
  have hMeasB : MeasurableSet B :=
    measurableSet_cone_u0_v0.inter Metric.isClosed_closedBall.measurableSet
  have hUnion : ∫ x in A, phase (1 / 2) (1 / 2) x =
      (∫ x in B, phase (1 / 2) (1 / 2) x) + ∫ x in A \ B, phase (1 / 2) (1 / 2) x := by
    have h := MeasureTheory.setIntegral_union disjoint_sdiff_self_right
      (hMeasA.diff hMeasB) hIntB hIntDiff
    rwa [Set.union_sdiff_cancel hBA] at h
  have hDiffEq :
      regionIntegral u0 v0 (1 / 2) (1 / 2) s -
          regionIntegral u0 v0 (1 / 2) (1 / 2) (s - 1 / 4) =
        ∫ x in A \ B, phase (1 / 2) (1 / 2) x := by
    change (∫ x in A, phase (1 / 2) (1 / 2) x) - (∫ x in B, phase (1 / 2) (1 / 2) x) = _
    rw [hUnion]
    ring
  rw [hDiffEq]
  have hSubDiff : A \ B ⊆ C1 \ C2 := by
    intro x hx
    exact ⟨hx.1.2, fun hx2 => hx.2 ⟨hx.1.1, hx2⟩⟩
  have hVolC1 : volume C1 = ENNReal.ofReal (s * Real.pi) := by
    rw [volume_closedBall_E (Real.sqrt_nonneg s), Real.sq_sqrt hs0]
  have hVolC2 : volume C2 = ENNReal.ofReal ((s - 1 / 4) * Real.pi) := by
    rw [volume_closedBall_E (Real.sqrt_nonneg _), Real.sq_sqrt hs1]
  have hVolDiff : volume (C1 \ C2) = ENNReal.ofReal (Real.pi / 4) := by
    rw [MeasureTheory.measure_sdiff hC21 Metric.isClosed_closedBall.measurableSet.nullMeasurableSet
      (by rw [hVolC2]; exact ENNReal.ofReal_ne_top)]
    rw [hVolC1, hVolC2, ← ENNReal.ofReal_sub _ (mul_nonneg hs1 Real.pi_pos.le)]
    congr 1
    ring
  have hVolAB_le : volume (A \ B) ≤ ENNReal.ofReal (Real.pi / 4) := by
    rw [← hVolDiff]
    exact measure_mono hSubDiff
  have hVolAB_lt : volume (A \ B) < ⊤ :=
    lt_of_le_of_lt hVolAB_le ENNReal.ofReal_lt_top
  have hNorm :
      ‖∫ x in A \ B, phase (1 / 2) (1 / 2) x‖ ≤ 1 * volume.real (A \ B) := by
    refine MeasureTheory.norm_setIntegral_le_of_norm_le_const hVolAB_lt ?_
    intro x _
    rw [norm_phase]
  have hRealLe : volume.real (A \ B) ≤ Real.pi / 4 := by
    rw [MeasureTheory.measureReal_def]
    have hto : (volume (A \ B)).toReal ≤ (ENNReal.ofReal (Real.pi / 4)).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hVolAB_le
    rwa [ENNReal.toReal_ofReal (by positivity)] at hto
  have hpi4 : Real.pi / 4 ≤ 1 := by
    have := Real.pi_lt_four
    linarith
  linarith

private lemma half_ne_int (k : ℤ) : (1 / 2 : ℝ) ≠ (k : ℝ) := by
  intro h
  have h2 : (1 : ℝ) = ((2 * k : ℤ) : ℝ) := by
    push_cast
    linarith
  have hZ : (1 : ℤ) = 2 * k := by exact_mod_cast h2
  omega

theorem disproof_aux : ¬ (∀ (u v : ZPoint), u.1 * v.2 - u.2 * v.1 ≠ 0 →
    ∀ a b : ℝ, (∀ k : ℤ, a ≠ k) → (∀ k : ℤ, b ≠ k) →
    ∃ K : ℝ, ∀ s : ℝ, 0 ≤ s →
      ‖(∑ m ∈ Finset.range (⌊s⌋₊ + 1), shellSum u v a b m) -
        regionIntegral u v a b s‖ ≤ K) := by
  intro hmain
  have hdet : u0.1 * v0.2 - u0.2 * v0.1 ≠ 0 := by norm_num [u0, v0]
  obtain ⟨K, hK⟩ := hmain u0 v0 hdet (1 / 2) (1 / 2) half_ne_int half_ne_int
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * |K| + 2)
  set m : ℕ := 5 ^ (2 * N)
  have hm1 : 1 ≤ m := Nat.one_le_pow _ _ (by norm_num)
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hs0 : (0 : ℝ) ≤ (m : ℝ) := by linarith
  have hs1 : (0 : ℝ) ≤ (m : ℝ) - 1 / 4 := by linarith
  have hfloor_m : ⌊(m : ℝ)⌋₊ = m := Nat.floor_natCast m
  have hfloor_m' : ⌊(m : ℝ) - 1 / 4⌋₊ = m - 1 := by
    rw [Nat.floor_eq_iff hs1]
    have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub hm1, Nat.cast_one]
    rw [hsub]
    constructor <;> linarith
  have hsum_diff :
      (∑ r ∈ Finset.range (⌊(m : ℝ)⌋₊ + 1), shellSum u0 v0 (1 / 2) (1 / 2) r) -
        (∑ r ∈ Finset.range (⌊(m : ℝ) - 1 / 4⌋₊ + 1), shellSum u0 v0 (1 / 2) (1 / 2) r) =
      shellSum u0 v0 (1 / 2) (1 / 2) m := by
    rw [hfloor_m, hfloor_m', Nat.sub_add_cancel hm1, Finset.sum_range_succ]
    ring
  have hnorm_sum : (N : ℝ) ≤ ‖shellSum u0 v0 (1 / 2) (1 / 2) m‖ := by
    rw [norm_shellSum_pow5 N]
    exact_mod_cast card_shell_ge N
  have hbound_m := hK (m : ℝ) hs0
  have hbound_m' := hK ((m : ℝ) - 1 / 4) hs1
  have hint_diff :
      ‖regionIntegral u0 v0 (1 / 2) (1 / 2) (m : ℝ) -
        regionIntegral u0 v0 (1 / 2) (1 / 2) ((m : ℝ) - 1 / 4)‖ ≤ 1 :=
    regionIntegral_diff_bound (by linarith)
  set Sm : ℂ := ∑ r ∈ Finset.range (⌊(m : ℝ)⌋₊ + 1), shellSum u0 v0 (1 / 2) (1 / 2) r
  set Sm' : ℂ := ∑ r ∈ Finset.range (⌊(m : ℝ) - 1 / 4⌋₊ + 1), shellSum u0 v0 (1 / 2) (1 / 2) r
  set Im : ℂ := regionIntegral u0 v0 (1 / 2) (1 / 2) (m : ℝ)
  set Im' : ℂ := regionIntegral u0 v0 (1 / 2) (1 / 2) ((m : ℝ) - 1 / 4)
  have hdecomp : Sm - Sm' = (Sm - Im) + (Im - Im') - (Sm' - Im') := by ring
  have htri : ‖Sm - Sm'‖ ≤ ‖Sm - Im‖ + ‖Im - Im'‖ + ‖Sm' - Im'‖ := by
    calc
      ‖Sm - Sm'‖ = ‖(Sm - Im) + (Im - Im') - (Sm' - Im')‖ := by rw [hdecomp]
      _ ≤ ‖(Sm - Im) + (Im - Im')‖ + ‖Sm' - Im'‖ := norm_sub_le _ _
      _ ≤ ‖Sm - Im‖ + ‖Im - Im'‖ + ‖Sm' - Im'‖ := by
        linarith [norm_add_le (Sm - Im) (Im - Im')]
  have hK_le : K ≤ |K| := le_abs_self K
  have hN_le : (N : ℝ) ≤ 2 * |K| + 1 := by
    have h1 : (N : ℝ) ≤ ‖Sm - Sm'‖ := by
      rw [show Sm - Sm' = shellSum u0 v0 (1 / 2) (1 / 2) m from hsum_diff]
      exact hnorm_sum
    linarith
  linarith

end OMA.P_mo_439503

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_439503.main) := OMA.P_mo_439503.disproof_aux
