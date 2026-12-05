import OMAStatements.S_oeis_a268107

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a268107

open Polynomial Filter Topology

private lemma P_even_succ (m : ℕ) : P (2 * m + 2) = P (2 * m + 1) + P (2 * m) := by
  have h : (2 * m) % 2 = 0 := Nat.mul_mod_right 2 m
  simp [P, h]

private lemma P_odd_succ (m : ℕ) : P (2 * m + 3) = P (2 * m + 2) * P (2 * m + 1) := by
  simp [P]

private lemma P_coeff_zero : ∀ n : ℕ, (P n).coeff 0 = 0
  | 0 => by simp [P]
  | 1 => by simp [P]
  | n + 2 => by
    simp only [P]
    split_ifs
    · simp [P_coeff_zero (n + 1), P_coeff_zero n]
    · simp [Polynomial.mul_coeff_zero, P_coeff_zero (n + 1), P_coeff_zero n]

private lemma P_odd_coeff_eq_zero : ∀ n k : ℕ, k ≤ n → (P (2 * n + 1)).coeff k = 0
  | 0, k, hk => by
    have hk0 : k = 0 := by omega
    subst hk0
    simp [P]
  | n + 1, k, hk => by
    rw [show 2 * (n + 1) + 1 = 2 * n + 3 by omega, P_odd_succ, Polynomial.coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    have hadd : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rcases Nat.eq_zero_or_pos x.1 with h1 | h1
    · rw [h1, P_coeff_zero, zero_mul]
    · have h2 : x.2 ≤ n := by omega
      rw [P_odd_coeff_eq_zero n x.2 h2, mul_zero]

private lemma P_even_coeff_mono (k : ℕ) : Monotone (fun m => (P (2 * m)).coeff k) := by
  refine monotone_nat_of_le_succ fun m => ?_
  rw [show 2 * (m + 1) = 2 * m + 2 by omega, P_even_succ, Polynomial.coeff_add]
  exact Nat.le_add_left _ _

private lemma P_even_coeff_eq_of_ge {k m : ℕ} (hm : k ≤ m) :
    (P (2 * m)).coeff k = (P (2 * k)).coeff k := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, P_even_succ, Polynomial.coeff_add,
      P_odd_coeff_eq_zero m k hm, zero_add, ih]

private lemma P_even_coeff_eq_A045761 {k m : ℕ} (hm : k ≤ m) :
    (P (2 * m)).coeff k = A045761 k := by
  unfold A045761
  rw [show 2 * k + 4 = 2 * (k + 2) by omega, P_even_coeff_eq_of_ge hm,
    P_even_coeff_eq_of_ge (by omega : k ≤ k + 2)]

private lemma P_even_coeff_le_A045761 (m k : ℕ) : (P (2 * m)).coeff k ≤ A045761 k := by
  unfold A045761
  rw [show 2 * k + 4 = 2 * (k + 2) by omega]
  rcases le_total m (k + 2) with h | h
  · exact P_even_coeff_mono k h
  · rw [P_even_coeff_eq_of_ge (by omega : k ≤ m), P_even_coeff_eq_of_ge (by omega : k ≤ k + 2)]

private lemma P_even_coeff_one {m : ℕ} (hm : 1 ≤ m) : (P (2 * m)).coeff 1 = 1 := by
  rw [P_even_coeff_eq_of_ge hm]
  simp [P]

private noncomputable def evalP (n : ℕ) (x : ℝ) : ℝ :=
  ((P n).map (Nat.castRingHom ℝ)).eval x

private lemma evalP_eq_sum (n : ℕ) (x : ℝ) :
    evalP n x = ∑ i ∈ Finset.range ((P n).natDegree + 1), ((P n).coeff i : ℝ) * x ^ i := by
  unfold evalP
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  simp only [Nat.coe_castRingHom]

private lemma evalP_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ evalP n x := by
  rw [evalP_eq_sum]
  refine Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx i)

private lemma evalP_even_eq_h (x : ℝ) : ∀ n : ℕ, evalP (2 * n) x = h x n
  | 0 => by simp [evalP, P, h]
  | 1 => by simp [evalP, P, h]
  | n + 2 => by
    have ih1 := evalP_even_eq_h x (n + 1)
    have ih0 := evalP_even_eq_h x n
    have hadd1 : evalP (2 * n + 2) x = evalP (2 * n + 1) x + evalP (2 * n) x := by
      unfold evalP
      rw [P_even_succ, Polynomial.map_add, Polynomial.eval_add]
    have hadd2 : evalP (2 * n + 4) x = evalP (2 * n + 3) x + evalP (2 * n + 2) x := by
      unfold evalP
      rw [show 2 * n + 4 = 2 * (n + 1) + 2 by omega, P_even_succ,
        Polynomial.map_add, Polynomial.eval_add,
        show 2 * (n + 1) + 1 = 2 * n + 3 by omega,
        show 2 * (n + 1) = 2 * n + 2 by omega]
    have hmul : evalP (2 * n + 3) x = evalP (2 * n + 2) x * evalP (2 * n + 1) x := by
      unfold evalP
      rw [P_odd_succ, Polynomial.map_mul, Polynomial.eval_mul]
    rw [show 2 * (n + 2) = 2 * n + 4 by omega, hadd2, hmul, h]
    rw [show 2 * (n + 1) = 2 * n + 2 by omega] at ih1
    rw [ih1] at hadd1 ⊢
    rw [ih0] at hadd1
    have hsub : evalP (2 * n + 1) x = h x (n + 1) - h x n := by linarith
    rw [hsub]
    ring

private lemma h_mono {x : ℝ} (hx : 0 ≤ x) : Monotone (h x) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [← evalP_even_eq_h x n, ← evalP_even_eq_h x (n + 1),
    show 2 * (n + 1) = 2 * n + 2 by omega]
  have hadd : evalP (2 * n + 2) x = evalP (2 * n + 1) x + evalP (2 * n) x := by
    unfold evalP
    rw [P_even_succ, Polynomial.map_add, Polynomial.eval_add]
  linarith [evalP_nonneg (2 * n + 1) hx]

private lemma h_diff_ge {y r : ℝ} (hy : 0 ≤ y) (hyr : y ≤ r) {n : ℕ} (hn : 1 ≤ n) :
    h y n + (r - y) ≤ h r n := by
  rw [← evalP_even_eq_h y n, ← evalP_even_eq_h r n, evalP_eq_sum, evalP_eq_sum]
  set N := (P (2 * n)).natDegree + 1
  have h1mem : 1 ∈ Finset.range N := by
    rw [Finset.mem_range]
    have hc : (P (2 * n)).coeff 1 ≠ 0 := by rw [P_even_coeff_one hn]; norm_num
    have hle : 1 ≤ (P (2 * n)).natDegree := Polynomial.le_natDegree_of_ne_zero hc
    omega
  have hsub :
      (∑ i ∈ Finset.range N, ((P (2 * n)).coeff i : ℝ) * r ^ i) -
      (∑ i ∈ Finset.range N, ((P (2 * n)).coeff i : ℝ) * y ^ i) =
      ∑ i ∈ Finset.range N, ((P (2 * n)).coeff i : ℝ) * (r ^ i - y ^ i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hterm : ((P (2 * n)).coeff 1 : ℝ) * (r ^ 1 - y ^ 1) ≤
      ∑ i ∈ Finset.range N, ((P (2 * n)).coeff i : ℝ) * (r ^ i - y ^ i) := by
    refine Finset.single_le_sum
      (f := fun i => ((P (2 * n)).coeff i : ℝ) * (r ^ i - y ^ i))
      (fun i _ => mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (pow_le_pow_left₀ hy hyr i)))
      h1mem
  rw [P_even_coeff_one hn] at hterm
  simp only [Nat.cast_one, one_mul, pow_one] at hterm
  linarith

private lemma h_succ_sub (r : ℝ) (n : ℕ) :
    h r (n + 2) - h r (n + 1) = h r (n + 1) * (h r (n + 1) - h r n) := by
  simp only [h]
  ring

private lemma h_diff_pos {r : ℝ} (hr : 0 < r) : ∀ n : ℕ, 0 < h r (n + 1) - h r n
  | 0 => by simp [h, hr]
  | n + 1 => by
    rw [h_succ_sub]
    have hpos : 0 < h r (n + 1) := by
      have h1 : h r 1 ≤ h r (n + 1) := h_mono hr.le (by omega)
      simp only [h] at h1
      linarith
    exact mul_pos hpos (h_diff_pos hr n)

private lemma h_unbounded_of_ge_one {r : ℝ} (hr : 0 < r) {N : ℕ} (hN : 1 ≤ h r N) :
    ¬ BddAbove (Set.range (h r)) := by
  intro ⟨M, hM⟩
  set d := h r (N + 1) - h r N
  have hd : 0 < d := h_diff_pos hr N
  have hstep : ∀ j : ℕ, d ≤ h r (N + j + 1) - h r (N + j) := by
    intro j
    induction j with
    | zero => simp [d]
    | succ j ih =>
      rw [show N + (j + 1) + 1 = (N + j) + 2 by omega,
        show N + (j + 1) = (N + j) + 1 by omega, h_succ_sub]
      have hge1 : 1 ≤ h r (N + j + 1) := hN.trans (h_mono hr.le (by omega))
      nlinarith
  have hgrow : ∀ j : ℕ, h r N + j * d ≤ h r (N + j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hs := hstep j
      push_cast
      rw [show N + (j + 1) = N + j + 1 by omega]
      linarith
  obtain ⟨j, hj⟩ := exists_nat_gt ((M - h r N) / d)
  have hj1 : M < h r N + (j : ℝ) * d := by
    have := (div_lt_iff₀ hd).mp hj
    linarith
  have hj2 : h r (N + j) ≤ M := hM ⟨N + j, rfl⟩
  linarith [hgrow j]

private lemma term_le_h (k : ℝ) (hk : 0 ≤ k) (n : ℕ) :
    (A045761 n : ℝ) * k ^ n ≤ h k n := by
  rw [← evalP_even_eq_h k n, ← P_even_coeff_eq_A045761 (le_refl n)]
  by_cases hdeg : n ≤ (P (2 * n)).natDegree
  · rw [evalP_eq_sum]
    have hmem : n ∈ Finset.range ((P (2 * n)).natDegree + 1) := by
      rw [Finset.mem_range]; omega
    exact Finset.single_le_sum
      (f := fun i => ((P (2 * n)).coeff i : ℝ) * k ^ i)
      (fun i _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hk i)) hmem
  · have hzero : (P (2 * n)).coeff n = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hzero]
    simpa using evalP_nonneg (2 * n) hk

private lemma h_le_tsum {r : ℝ} (hr : 0 ≤ r)
    (hs : Summable (fun k => (A045761 k : ℝ) * r ^ k)) (n : ℕ) :
    h r n ≤ ∑' k, (A045761 k : ℝ) * r ^ k := by
  rw [← evalP_even_eq_h r n, evalP_eq_sum]
  calc ∑ i ∈ Finset.range ((P (2 * n)).natDegree + 1), ((P (2 * n)).coeff i : ℝ) * r ^ i
      ≤ ∑ i ∈ Finset.range ((P (2 * n)).natDegree + 1), (A045761 i : ℝ) * r ^ i := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (P_even_coeff_le_A045761 n i)) (pow_nonneg hr i)
    _ ≤ ∑' k, (A045761 k : ℝ) * r ^ k :=
        hs.sum_le_tsum _ (fun i _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr i))

private lemma norm_ofScalars_A045761 (n : ℕ) :
    ‖FormalMultilinearSeries.ofScalars ℝ (fun k => (A045761 k : ℝ)) n‖ = (A045761 n : ℝ) := by
  rw [FormalMultilinearSeries.ofScalars, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg _), ContinuousMultilinearMap.norm_mkPiAlgebraFin, mul_one]

end OMA.S_oeis_a268107

open Polynomial Filter Topology OMA.S_oeis_a268107 in
theorem OMA.solution : type_of% @OMA.S_oeis_a268107.main := by
  set p := FormalMultilinearSeries.ofScalars ℝ (fun n => (A045761 n : ℝ))
  set S : Set ℝ := {k : ℝ | 0 ≤ k ∧ ∃ L : ℝ, L < 1 ∧ Tendsto (h k) atTop (nhds L)}
  have h0S : (0 : ℝ) ∈ S := by
    refine ⟨le_refl 0, 0, by norm_num, ?_⟩
    have h0 : h 0 = fun _ => 0 := by
      ext n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        match n with
        | 0 => rfl
        | 1 => rfl
        | m + 2 => simp [h, ih (m + 1) (by omega), ih m (by omega)]
    rw [h0]
    exact tendsto_const_nhds
  have hSbdd : BddAbove S := by
    refine ⟨1, fun k hk => ?_⟩
    rcases hk with ⟨hk0, L, hL1, hLt⟩
    have hkL : k ≤ L := by
      have : h k 1 ≤ L := (h_mono hk0).ge_of_tendsto hLt 1
      simpa [h] using this
    linarith
  have hlam_nonneg : 0 ≤ lam := le_csSup hSbdd h0S
  apply le_antisymm
  · -- Upper bound: p.radius ≤ ENNReal.ofReal lam
    by_contra hlt
    push Not at hlt
    obtain ⟨r, hlam_r, hr_rad⟩ : ∃ r : NNReal, lam < (r : ℝ) ∧ (r : ENNReal) < p.radius := by
      rcases eq_or_ne p.radius ⊤ with htop | hne
      · refine ⟨(⟨lam + 1, by linarith⟩ : NNReal), by change lam < lam + 1; linarith, ?_⟩
        rw [htop]
        exact ENNReal.coe_lt_top
      · have hRpos : 0 < p.radius.toReal :=
          ENNReal.toReal_pos (ne_of_gt (lt_of_le_of_lt zero_le' hlt)) hne
        have hRlt : lam < p.radius.toReal := by
          have h1 : ENNReal.ofReal lam < ENNReal.ofReal p.radius.toReal := by
            rwa [ENNReal.ofReal_toReal hne]
          exact (ENNReal.ofReal_lt_ofReal_iff hRpos).mp h1
        have hmid_nonneg : 0 ≤ (lam + p.radius.toReal) / 2 := by linarith
        refine ⟨NNReal.mk ((lam + p.radius.toReal) / 2) hmid_nonneg,
          by change lam < (lam + p.radius.toReal) / 2; linarith, ?_⟩
        have hlt2 : ENNReal.ofReal ((lam + p.radius.toReal) / 2) < ENNReal.ofReal p.radius.toReal :=
          (ENNReal.ofReal_lt_ofReal_iff hRpos).mpr (by linarith)
        rw [ENNReal.ofReal_toReal hne, ENNReal.ofReal_eq_coe_nnreal hmid_nonneg] at hlt2
        exact hlt2
    have hr_pos : 0 < (r : ℝ) := lt_of_le_of_lt hlam_nonneg hlam_r
    have hsum : Summable (fun n => (A045761 n : ℝ) * (r : ℝ) ^ n) := by
      have hs := p.summable_norm_mul_pow hr_rad
      simpa [p, norm_ofScalars_A045761] using hs
    have hrbdd : BddAbove (Set.range (h r)) := by
      refine ⟨∑' k, (A045761 k : ℝ) * (r : ℝ) ^ k, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact h_le_tsum r.coe_nonneg hsum n
    set y : ℝ := (lam + r) / 2
    have hlam_y : lam < y := by dsimp [y]; linarith
    have hy_r : y < r := by dsimp [y]; linarith
    have hy_nonneg : 0 ≤ y := by linarith
    have hybdd : BddAbove (Set.range (h y)) := by
      rcases hrbdd with ⟨M, hM⟩
      refine ⟨max M 0, ?_⟩
      rintro _ ⟨n, rfl⟩
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [h]
      · have hle := h_diff_ge hy_nonneg hy_r.le (Nat.pos_of_ne_zero hn0)
        have hMn : h r n ≤ M := hM ⟨n, rfl⟩
        exact le_trans (by linarith) (le_max_left M 0)
    have hy_tend : Tendsto (h y) atTop (nhds (⨆ n, h y n)) :=
      tendsto_atTop_ciSup (h_mono hy_nonneg) hybdd
    set L := ⨆ n, h y n
    have hL_ge : 1 ≤ L := by
      by_contra hL1
      push Not at hL1
      have hyS : y ∈ S := ⟨hy_nonneg, L, hL1, hy_tend⟩
      have : y ≤ lam := le_csSup hSbdd hyS
      linarith
    have hev : ∀ᶠ n in atTop, 1 - (r - y) / 2 < h y n := by
      exact hy_tend.eventually (Ioi_mem_nhds (by linarith))
    obtain ⟨N, hN⟩ := (hev.and (eventually_ge_atTop 1)).exists
    have hrN : 1 ≤ h r N := by
      have hdiff := h_diff_ge hy_nonneg hy_r.le hN.2
      linarith [hN.1]
    exact h_unbounded_of_ge_one hr_pos hrN hrbdd
  · -- Lower bound: ENNReal.ofReal lam ≤ p.radius
    rcases eq_or_ne p.radius ⊤ with htop | hne
    · rw [htop]; exact le_top
    · rw [← ENNReal.ofReal_toReal hne]
      refine ENNReal.ofReal_le_ofReal ?_
      refine csSup_le ⟨0, h0S⟩ fun k hk => ?_
      rcases hk with ⟨hk0, L, hL1, hLt⟩
      have hkle : ENNReal.ofReal k ≤ p.radius := by
        rw [ENNReal.ofReal_eq_coe_nnreal hk0]
        refine p.le_radius_of_bound L fun n => ?_
        rw [norm_ofScalars_A045761]
        exact le_trans (term_le_h k hk0 n) ((h_mono hk0).ge_of_tendsto hLt n)
      have h1 : ENNReal.ofReal k ≤ ENNReal.ofReal p.radius.toReal := by
        rwa [ENNReal.ofReal_toReal hne]
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h1
