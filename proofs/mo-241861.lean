import OMAStatements.S_mo_241861

open MeasureTheory Metric
open scoped ENNReal Real
open OMA.S_mo_241861

private lemma direction_norm {n : ℕ} (i : Fin n) (f : Space n ≃ₗᵢ[ℝ] Space n) :
    ‖direction i f‖ = 1 := by
  simp [direction]

private lemma tube_volume_bound {d : ℕ} (N R : ℝ)
    (f : Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1)) :
    volume (tube 0 N f ∩ closedBall 0 R) ≤ ENNReal.ofReal (2 * R) := by
  classical
  let a : Fin (d + 1) → ℝ := fun j => if j = 0 then R else 1 / 2
  let box : Set (Fin (d + 1) → ℝ) := Set.univ.pi (fun j => Set.Icc (-a j) (a j))
  let coord : Space (d + 1) → (Fin (d + 1) → ℝ) := fun x => (f.symm x).ofLp
  have hcoord : MeasurePreserving coord :=
    (PiLp.volume_preserving_ofLp _).comp f.symm.measurePreserving
  have hb : MeasurableSet box :=
    MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Icc)
  calc
    _ ≤ volume (coord ⁻¹' box) := by
      apply measure_mono
      intro x hx j _
      apply abs_le.mp
      by_cases hj : j = 0
      · have h := PiLp.norm_apply_le (f.symm x) j
        rw [f.symm.norm_map, Real.norm_eq_abs] at h
        simpa [a, hj] using h.trans (by simpa [mem_closedBall, dist_zero_right] using hx.2)
      · simpa [a, hj] using hx.1 j
    _ = volume box := hcoord.measure_preimage hb.nullMeasurableSet
    _ = ENNReal.ofReal (2 * R) := by
      rw [show volume box = ∏ j, volume (Set.Icc (-a j) (a j)) from volume_pi_pi _,
        Finset.prod_eq_single (0 : Fin (d + 1))]
      · rw [Real.volume_Icc]
        simp only [a, if_pos rfl]
        congr 1
        ring
      · intro j _ hj
        rw [Real.volume_Icc]
        norm_num [a, hj]
      · simp

private lemma tube_measurable {n : ℕ} (i : Fin n) (N : ℝ)
    (f : Space n ≃ₗᵢ[ℝ] Space n) : MeasurableSet (tube i N f) := by
  classical
  let a : Fin n → ℝ := fun j => if j = i then N / 2 else 1 / 2
  let coord : Space n → (Fin n → ℝ) := fun x => (f.symm x).ofLp
  have h : tube i N f = coord ⁻¹' Set.univ.pi (fun j => Set.Icc (-a j) (a j)) := by
    ext x
    change (∀ j, |f.symm x j| ≤ a j) ↔
      ∀ j ∈ (Set.univ : Set (Fin n)), coord x j ∈ Set.Icc (-a j) (a j)
    simp only [Set.mem_univ, true_implies, Set.mem_Icc, abs_le]
    rfl
  rw [h]
  exact (MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Icc)).preimage
    ((PiLp.volume_preserving_ofLp _).comp f.symm.measurePreserving).measurable

private lemma tube_axis_error {d : ℕ} (N : ℝ)
    (f : Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1))
    {x : Space (d + 1)} (hx : x ∈ tube 0 N f) :
    |f.symm x 0| ≤ N / 2 ∧
      ‖x - (f.symm x 0) • direction 0 f‖ ≤ (d : ℝ) + 1 := by
  classical
  refine ⟨by simpa using hx 0, ?_⟩
  let v := f.symm x - EuclideanSpace.single 0 (f.symm x 0)
  have hv : f v = x - (f.symm x 0) • direction 0 f := by
    simp only [v, direction, map_sub, LinearIsometryEquiv.apply_symm_apply, ← map_smul]
    congr 2
    ext j
    change (EuclideanSpace.single 0 (f.symm x 0)) j =
      (f.symm x 0) * (EuclideanSpace.single 0 (1 : ℝ)) j
    by_cases hj : j = 0 <;> simp [hj]
  have hcoord (j : Fin (d + 1)) : ‖v.ofLp j‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    change |f.symm x j - (EuclideanSpace.single 0 (f.symm x 0)) j| ≤ 1
    by_cases hj : j = 0
    · subst j
      simp
    · have h := hx j
      simp only [hj, if_false] at h
      simpa [hj] using h.trans (by norm_num)
  have hsq : ‖v‖ ^ 2 ≤ (d : ℝ) + 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ _j : Fin (d + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun j _ => by nlinarith [hcoord j, norm_nonneg (v.ofLp j)]
      _ = _ := by simp [Nat.cast_add]
  rw [← hv, f.norm_map]
  have hd : (0 : ℝ) ≤ d := by positivity
  nlinarith [norm_nonneg v, sq_nonneg (d : ℝ)]

private lemma axis_cap {n : ℕ} {x u : Space n} {t D : ℝ} (hu : ‖u‖ = 1)
    (h : ‖x - t • u‖ ≤ D) :
    ‖‖x‖ • u - x‖ ≤ 2 * D ∨ ‖‖x‖ • u - -x‖ ≤ 2 * D := by
  have positive_case (y : Space n) (s : ℝ) (hs : 0 ≤ s)
      (hy : ‖y - s • u‖ ≤ D) : ‖‖y‖ • u - y‖ ≤ 2 * D := by
    have hnorm := abs_norm_sub_norm_le y (s • u)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, hu, mul_one] at hnorm
    have heq : ‖y‖ • u - y = (‖y‖ - s) • u - (y - s • u) := by
      rw [sub_smul]
      abel
    rw [heq]
    calc
      _ ≤ ‖(‖y‖ - s) • u‖ + ‖y - s • u‖ := norm_sub_le _ _
      _ = |‖y‖ - s| + ‖y - s • u‖ := by rw [norm_smul, Real.norm_eq_abs, hu, mul_one]
      _ ≤ _ := by linarith
  by_cases ht : 0 ≤ t
  · exact Or.inl (positive_case x t ht h)
  · right
    have hneg : ‖-x - (-t) • u‖ = ‖x - t • u‖ := by
      rw [neg_smul, neg_sub_neg, norm_sub_rev]
    simpa only [norm_neg] using positive_case (-x) (-t) (by linarith) (hneg.trans_le h)

private lemma ball_packing {d : ℕ} {ι : Type} [Fintype ι]
    (z : ι → Space (d + 1)) (v w : Space (d + 1)) {r : ℝ} (hr : 0 ≤ r)
    (hsep : Pairwise fun i j => 2 ≤ dist (z i) (z j))
    (hmem : ∀ i, dist (z i) v + 1 ≤ r ∨ dist (z i) w + 1 ≤ r) :
    (Fintype.card ι : ℝ) ≤ 2 * r ^ (d + 1) := by
  classical
  let V : ℝ≥0∞ := volume (ball (0 : Space (d + 1)) 1)
  have hv (y : Space (d + 1)) (s : ℝ) (hs : 0 ≤ s) :
      volume (ball y s) = ENNReal.ofReal (s ^ (d + 1)) * V := by
    simp [V, EuclideanSpace.volume_ball, ENNReal.ofReal_pow hs]
  have hV0 : V ≠ 0 := (Metric.measure_ball_pos _ _ (by norm_num)).ne'
  have hVtop : V ≠ ⊤ := measure_ball_lt_top.ne
  have hd : Pairwise (Function.onFun Disjoint (fun i => ball (z i) 1)) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x hi hj => ?_
    have ht := dist_triangle (z i) x (z j)
    rw [dist_comm (z i) x] at ht
    have hs := hsep hij
    change dist x (z i) < 1 at hi
    change dist x (z j) < 1 at hj
    linarith
  have hsub : (⋃ i, ball (z i) 1) ⊆ ball v r ∪ ball w r := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    change dist x (z i) < 1 at hi
    rcases hmem i with hv | hw
    · exact Or.inl (lt_of_le_of_lt (dist_triangle _ _ _) (by linarith))
    · exact Or.inr (lt_of_le_of_lt (dist_triangle _ _ _) (by linarith))
  have h : (Fintype.card ι : ℝ≥0∞) * V ≤ ENNReal.ofReal (2 * r ^ (d + 1)) * V := by
    calc
      _ = volume (⋃ i, ball (z i) 1) := by
        rw [measure_iUnion hd (fun _ => measurableSet_ball), tsum_fintype]
        simp [hv]
      _ ≤ volume (ball v r) + volume (ball w r) :=
        (measure_mono hsub).trans (measure_union_le _ _)
      _ = _ := by
        rw [hv _ _ hr, hv _ _ hr, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2
        ring
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    (by simpa using (ENNReal.mul_le_mul_iff_left hV0 hVtop).mp h)

-- Replicating each direction at several radii removes one dimension from the packing bound.
private lemma direction_packing {d : ℕ} {ι : Type} [Fintype ι]
    (u : ι → Space (d + 1)) (v : Space (d + 1)) {N A : ℝ} (hN : 0 < N) (hA : N ≤ A)
    {M : ℕ} (hM : 0 < M)
    (hu : ∀ i, ‖u i‖ = 1)
    (hsep : Pairwise fun i j => 1 / N ≤ dist (u i) (u j))
    (hcap : ∀ i, dist (A • u i) v ≤ 4 * ((d : ℝ) + 1) * M ∨
      dist (A • u i) (-v) ≤ 4 * ((d : ℝ) + 1) * M) :
    (Fintype.card ι : ℝ) ≤ (2 * (8 * ((d : ℝ) + 1) + 3) ^ (d + 1)) * (M : ℝ) ^ d := by
  let z : ι × Fin M → Space (d + 1) := fun ij => (2 * (A + (ij.2.val : ℝ))) • u ij.1
  have hAz : 0 ≤ A := hN.le.trans hA
  have hMz : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have hzNorm (i : ι × Fin M) : ‖z i‖ = 2 * (A + (i.2.val : ℝ)) := by
    simp [z, norm_smul, hu, Real.norm_of_nonneg (show 0 ≤ 2 * (A + (i.2.val : ℝ)) by positivity)]
  have hzSep : Pairwise fun i j => 2 ≤ dist (z i) (z j) := by
    rintro ⟨i, a⟩ ⟨j, b⟩ hij
    by_cases hab : a = b
    · subst b
      have hij' : i ≠ j := fun h => hij (by simp [h])
      have hqa : 0 ≤ 2 * (A + (a.val : ℝ)) := by positivity
      change 2 ≤ dist ((2 * (A + (a.val : ℝ))) • u i) ((2 * (A + (a.val : ℝ))) • u j)
      rw [dist_smul₀, Real.norm_of_nonneg hqa]
      calc
        2 = (2 * N) * (1 / N) := by field_simp
        _ ≤ _ := mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) a.val])
          (hsep hij') (by positivity) (by positivity)
    · have hn : a.val ≠ b.val := fun h => hab (Fin.ext h)
      have h := abs_norm_sub_norm_le (z (i, a)) (z (j, b))
      rw [← dist_eq_norm, hzNorm, hzNorm] at h
      apply le_trans _ h
      rcases lt_or_gt_of_ne hn with hlt | hgt
      · have hc : (a.val : ℝ) + 1 ≤ b.val := by exact_mod_cast hlt
        exact (le_abs.mpr (Or.inr (by linarith)))
      · have hc : (b.val : ℝ) + 1 ≤ a.val := by exact_mod_cast hgt
        exact (le_abs.mpr (Or.inl (by linarith)))
  have hzClose (i : ι × Fin M) (w : Space (d + 1))
      (hi : dist (A • u i.1) w ≤ 4 * ((d : ℝ) + 1) * M) :
      dist (z i) ((2 : ℝ) • w) + 1 ≤ (8 * ((d : ℝ) + 1) + 3) * M := by
    have h1 : dist (z i) ((2 : ℝ) • (A • u i.1)) = 2 * (i.2.val : ℝ) := by
      simp only [z]
      rw [dist_eq_norm, smul_smul, ← sub_smul, norm_smul, hu, mul_one,
        show 2 * (A + (i.2.val : ℝ)) - 2 * A = 2 * (i.2.val : ℝ) by ring,
        Real.norm_of_nonneg (by positivity)]
    have h2 : dist ((2 : ℝ) • (A • u i.1)) ((2 : ℝ) • w) ≤
        2 * (4 * ((d : ℝ) + 1) * M) := by simpa [dist_smul₀] using hi
    have h3 := dist_triangle (z i) ((2 : ℝ) • (A • u i.1)) ((2 : ℝ) • w)
    have hiM : (i.2.val : ℝ) ≤ M := by exact_mod_cast i.2.isLt.le
    linarith
  have h := ball_packing z ((2 : ℝ) • v) (-((2 : ℝ) • v))
    (r := (8 * ((d : ℝ) + 1) + 3) * M) (by positivity) hzSep (fun i => by
      rcases hcap i.1 with hi | hi
      · exact Or.inl (hzClose i v hi)
      · exact Or.inr (by simpa only [smul_neg] using hzClose i (-v) hi))
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_pow, pow_succ (M : ℝ), ← mul_assoc] at h
  apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < M)
  simpa only [mul_assoc] using h

private def shell {n : ℕ} (k : ℕ) : Set (Space n) :=
  closedBall 0 ((2 : ℝ) ^ k) ∩ {x | k = 0 ∨ (2 : ℝ) ^ k ≤ 2 * ‖x‖}

private lemma shell_measurable {n : ℕ} (k : ℕ) : MeasurableSet (shell (n := n) k) := by
  have h : MeasurableSet ({x : Space n | (2 : ℝ) ^ k ≤ 2 * ‖x‖}) :=
    measurableSet_le measurable_const (measurable_const.mul continuous_norm.measurable)
  by_cases hk : k = 0
  · simpa [shell, hk] using (measurableSet_closedBall (x := (0 : Space n)) (ε := (2 : ℝ) ^ k))
  · simpa [shell, hk] using
      (measurableSet_closedBall (x := (0 : Space n)) (ε := (2 : ℝ) ^ k)).inter h

private lemma shell_cover {n K : ℕ} {x : Space n} (hx : ‖x‖ ≤ (2 : ℝ) ^ K) :
    ∃ k ≤ K, x ∈ shell k := by
  classical
  let h : ∃ k : ℕ, ‖x‖ ≤ (2 : ℝ) ^ k := ⟨K, hx⟩
  refine ⟨Nat.find h, Nat.find_min' h hx, ?_, ?_⟩
  · simpa [mem_closedBall, dist_zero_right] using Nat.find_spec h
  · rcases hk : Nat.find h with _ | k
    · exact Or.inl rfl
    · right
      have hlt : k < Nat.find h := by omega
      have hn := lt_of_not_ge (Nat.find_min h hlt)
      rw [pow_succ]
      linarith

private noncomputable def packingConstant (d : ℕ) : ℝ :=
  2 * (8 * ((d : ℝ) + 1) + 3) ^ (d + 1)

private lemma shell_count {d m K k : ℕ} {N : ℝ} (hN : 0 < N)
    (hA : N ≤ (2 : ℝ) ^ K) (hk : k ≤ K)
    (f : Fin m → (Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1)))
    (hsep : ∀ i j : Fin m, i ≠ j → 1 / N ≤ dist (direction 0 (f i)) (direction 0 (f j)))
    (s : Finset (Fin m)) {x : Space (d + 1)} (hx : x ∈ shell k)
    (ht : ∀ i ∈ s, x ∈ tube 0 N (f i)) :
    (s.card : ℝ) ≤ packingConstant d * ((2 : ℝ) ^ (K - k)) ^ d := by
  let A : ℝ := (2 : ℝ) ^ K
  let M : ℕ := 2 ^ (K - k)
  let u : s → Space (d + 1) := fun i => direction 0 (f i)
  have hM : 0 < M := by dsimp [M]; positivity
  have hMr : (M : ℝ) = (2 : ℝ) ^ (K - k) := by simp [M, Nat.cast_pow]
  have hscale : (M : ℝ) * (2 : ℝ) ^ k = A := by
    rw [hMr, ← pow_add, Nat.sub_add_cancel hk]
  have hp (v : Space (d + 1))
      (hv : ∀ i : s, dist (A • u i) v ≤ 4 * ((d : ℝ) + 1) * M ∨
        dist (A • u i) (-v) ≤ 4 * ((d : ℝ) + 1) * M) :
      (s.card : ℝ) ≤ packingConstant d * ((2 : ℝ) ^ (K - k)) ^ d := by
    simpa only [Fintype.card_coe, packingConstant, hMr] using
      direction_packing u v hN hA hM (fun i => direction_norm 0 (f i))
        (fun _ _ hij => hsep _ _ (fun h => hij (Subtype.ext h))) hv
  by_cases hz : k = 0
  · apply hp 0
    intro i
    left
    have hAM : A = M := by simpa [hz] using hscale.symm
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (hN.le.trans hA),
      show ‖u i‖ = 1 from direction_norm 0 (f i), mul_one]
    change A ≤ 4 * ((d : ℝ) + 1) * M
    rw [hAM]
    have hd : 0 ≤ (d : ℝ) := by positivity
    simpa using mul_le_mul_of_nonneg_right (show 1 ≤ 4 * ((d : ℝ) + 1) by linarith)
      (Nat.cast_nonneg (α := ℝ) M)
  · have hlow : (2 : ℝ) ^ k ≤ 2 * ‖x‖ := hx.2.resolve_left hz
    have hpos : 0 < ‖x‖ := by linarith [show (0 : ℝ) < 2 ^ k by positivity]
    have hAs : 0 ≤ A / ‖x‖ := div_nonneg (hN.le.trans hA) hpos.le
    have hAsM : A / ‖x‖ ≤ 2 * M := by
      apply (div_le_iff₀ hpos).mpr
      rw [← hscale]
      nlinarith [mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg (α := ℝ) M)]
    apply hp ((A / ‖x‖) • x)
    intro i
    have hu : ‖u i‖ = 1 := direction_norm 0 (f i)
    have haxis := axis_cap hu (tube_axis_error N (f i) (ht i i.2)).2
    have hdist (w : Space (d + 1)) (hw : ‖‖x‖ • u i - w‖ ≤ 2 * ((d : ℝ) + 1)) :
        dist (A • u i) ((A / ‖x‖) • w) ≤ 4 * ((d : ℝ) + 1) * M := by
      have heq : (A / ‖x‖) * ‖x‖ = A := div_mul_cancel₀ _ hpos.ne'
      have heq' : A • u i - (A / ‖x‖) • w = (A / ‖x‖) • (‖x‖ • u i - w) := by
        rw [smul_sub, smul_smul, heq]
      rw [dist_eq_norm, heq', norm_smul, Real.norm_of_nonneg hAs]
      calc
        _ ≤ (2 * M) * (2 * ((d : ℝ) + 1)) :=
          mul_le_mul hAsM hw (norm_nonneg _) (by positivity)
        _ = _ := by ring
    rcases haxis with h | h
    · exact Or.inl (hdist x h)
    · exact Or.inr (by simpa only [smul_neg] using hdist (-x) h)

private noncomputable def logConstant (D : ℝ) : ℝ :=
  (Real.log D / Real.log 2 + 3) / Real.log 2

private lemma dyadic_cutoff {D N : ℝ} (hD : 1 ≤ D) (hN : 2 ≤ N) :
    ∃ K : ℕ, D * N ≤ (2 : ℝ) ^ K ∧ (2 : ℝ) ^ K ≤ 2 * D * N ∧
      (K : ℝ) + 1 ≤ logConstant D * Real.log N := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hDN : 1 ≤ D * N := one_le_mul_of_one_le_of_one_le hD (by linarith)
  have hq : 0 ≤ Real.log (D * N) / Real.log 2 :=
    div_nonneg (Real.log_nonneg hDN) hL.le
  let q := Real.log (D * N) / Real.log 2
  let K := ⌈q⌉₊
  have hEq : (2 : ℝ) ^ q = D * N := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    dsimp [q]
    rw [show Real.log 2 * (Real.log (D * N) / Real.log 2) = Real.log (D * N) by
      field_simp, Real.exp_log (by positivity)]
  have hqK : q ≤ K := Nat.le_ceil q
  have hKq : (K : ℝ) < q + 1 := Nat.ceil_lt_add_one hq
  refine ⟨K, ?_, ?_, ?_⟩
  · rw [← hEq, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hqK
  · have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hKq.le
    rw [Real.rpow_natCast, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, hEq] at h
    linarith
  · have ht : 1 ≤ Real.log N / Real.log 2 := by
      have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hN
      exact (le_div_iff₀ hL).mpr (by simpa using h)
    have hd : 0 ≤ Real.log D / Real.log 2 := div_nonneg (Real.log_nonneg hD) hL.le
    have hlog : q = Real.log D / Real.log 2 + Real.log N / Real.log 2 := by
      dsimp [q]
      rw [Real.log_mul (by positivity) (by positivity), add_div]
    calc
      (K : ℝ) + 1 ≤ Real.log D / Real.log 2 + Real.log N / Real.log 2 + 2 := by
        linarith
      _ ≤ (Real.log D / Real.log 2 + 3) * (Real.log N / Real.log 2) := by
        nlinarith [mul_nonneg (show 0 ≤ Real.log D / Real.log 2 + 2 by linarith)
          (sub_nonneg.mpr ht)]
      _ = _ := by unfold logConstant; ring

private lemma tube_support {d : ℕ} {N : ℝ} (hN : 2 ≤ N)
    (f : Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1)) {x : Space (d + 1)}
    (hx : x ∈ tube 0 N f) : ‖x‖ ≤ ((d : ℝ) + 1) * N := by
  obtain ⟨hcoord, herror⟩ := tube_axis_error N f hx
  have htriangle := norm_add_le (x - (f.symm x 0) • direction 0 f)
    ((f.symm x 0) • direction 0 f)
  rw [sub_add_cancel, norm_smul, Real.norm_eq_abs, direction_norm, mul_one] at htriangle
  have hd : 0 ≤ (d : ℝ) := by positivity
  nlinarith [mul_nonneg hd (show 0 ≤ N - 1 by linarith)]

private lemma pointwise_holder {n m : ℕ} (T : Fin m → Set (Space n))
    (c : Fin m → ℂ) (x : Space n) (s : Finset (Fin m))
    (hs : ∀ i, i ∈ s ↔ x ∈ T i) {p : ℝ} (hp : 1 ≤ p) :
    ‖∑ i, (T i).indicator (fun _ => c i) x‖ₑ ^ p ≤
      (s.card : ℝ≥0∞) ^ (p - 1) * ∑ i, (T i).indicator (fun _ => ‖c i‖ₑ ^ p) x := by
  classical
  have hfilter {R : Type} [AddCommMonoid R] (g : Fin m → R) :
      (∑ i, (T i).indicator (fun _ => g i) x) = ∑ i ∈ s, g i := by
    have heq : s = Finset.univ.filter (fun i => x ∈ T i) := by
      ext i
      simp [hs]
    rw [heq, Finset.sum_filter]
    simp only [Set.indicator_apply]
  rw [hfilter, hfilter]
  exact (ENNReal.rpow_le_rpow (enorm_sum_le s c) (by linarith)).trans
    (ENNReal.rpow_sum_le_const_mul_sum_rpow s (fun i => ‖c i‖ₑ) hp)

private lemma count_to_weight {d j : ℕ} (hd : 1 ≤ d) {B M : ℝ} (hB : 1 ≤ B)
    (hM : 0 ≤ M) (hj : (j : ℝ) ≤ B * M ^ d) :
    (j : ℝ≥0∞) ^ (1 / (d : ℝ)) ≤ ENNReal.ofReal (B * M) := by
  have hBd : B ≤ B ^ d := by simpa using pow_le_pow_right₀ hB hd
  have hj' : (j : ℝ) ≤ (B * M) ^ d := by
    rw [mul_pow]
    exact hj.trans (mul_le_mul_of_nonneg_right hBd (by positivity))
  have h := ENNReal.ofReal_le_ofReal hj'
  rw [ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by positivity)] at h
  calc
    _ ≤ ((ENNReal.ofReal (B * M)) ^ d) ^ (1 / (d : ℝ)) :=
      ENNReal.rpow_le_rpow h (by positivity)
    _ = _ := by
      rw [← ENNReal.rpow_natCast (ENNReal.ofReal (B * M)), ← ENNReal.rpow_mul,
        mul_one_div_cancel (by positivity : (d : ℝ) ≠ 0), ENNReal.rpow_one]

theorem OMA.solution : type_of% @OMA.S_mo_241861.main := by
  classical
  intro d hd
  let D : ℝ := (d : ℝ) + 1
  let B := packingConstant d
  let C := 4 * B * D * logConstant D
  have hD : 1 ≤ D := by dsimp [D]; linarith [Nat.cast_nonneg (α := ℝ) d]
  have hB : 1 ≤ B := by
    have h : 1 ≤ (8 * ((d : ℝ) + 1) + 3) ^ (d + 1) :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) d])
    dsimp [B, packingConstant]
    linarith
  have hLog : 0 < logConstant D := by
    have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h := Real.log_nonneg hD
    unfold logConstant
    positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro N hN m f hsep _ c
  let p : ℝ := (d + 1 : ℕ) / (d : ℝ)
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hp' : p - 1 = 1 / (d : ℝ) := by
    dsimp [p]
    push_cast
    field_simp
    ring
  have hp : 1 ≤ p := by
    linarith [show 0 < 1 / (d : ℝ) by positivity]
  have hp0 : 0 < p := by linarith
  let T : Fin m → Set (Space (d + 1)) := fun i => tube 0 N (f i)
  let F : Space (d + 1) → ℂ := fun x => ∑ i, (T i).indicator (fun _ => c i) x
  let w : Fin m → ℝ≥0∞ := fun i => ‖c i‖ₑ ^ p
  change eLpNorm F (ENNReal.ofReal p) volume ≤
    (ENNReal.ofReal (C * N * Real.log N) * ∑ i, w i) ^ (1 / p)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
    (by simp [ENNReal.ofReal_eq_zero, hp0.not_ge]) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp0.le]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  obtain ⟨K, hK, hK', hlog⟩ := dyadic_cutoff hD hN
  let A : ℝ := 2 ^ K
  have hN0 : 0 < N := by linarith
  have hA : N ≤ A := (le_mul_of_one_le_left hN0.le hD).trans hK
  let R : ℕ → ℝ := fun k => 2 ^ k
  let M : ℕ → ℝ := fun k => 2 ^ (K - k)
  let G : ℕ → Space (d + 1) → ℝ≥0∞ :=
    fun k x => ∑ i, (T i ∩ shell k).indicator (fun _ => w i) x
  let weight : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (B * M k)
  have hmeas (k : ℕ) (i : Fin m) : MeasurableSet (T i ∩ shell k) :=
    (tube_measurable 0 N (f i)).inter (shell_measurable k)
  have hG (k : ℕ) : Measurable (G k) := by
    exact Finset.measurable_sum _ (fun i _ => measurable_const.indicator (hmeas k i))
  have hpoint (x : Space (d + 1)) :
      ‖F x‖ₑ ^ p ≤ ∑ k ∈ Finset.range (K + 1), weight k * G k x := by
    by_cases hx : ∃ i, x ∈ T i
    · obtain ⟨i, hi⟩ := hx
      have hsupp := (tube_support hN (f i) hi).trans hK
      obtain ⟨k, hk, hxk⟩ := shell_cover hsupp
      let s := Finset.univ.filter (fun i : Fin m => x ∈ T i)
      have hs (i : Fin m) : i ∈ s ↔ x ∈ T i := by simp [s]
      have hc := shell_count hN0 hA hk f hsep s hxk (fun i hi => (hs i).mp hi)
      have hweight : (s.card : ℝ≥0∞) ^ (p - 1) ≤ weight k := by
        rw [hp']
        exact count_to_weight hd hB (by dsimp [M]; positivity) hc
      have hGx : (∑ i, (T i).indicator (fun _ => w i) x) = G k x := by
        apply Finset.sum_congr rfl
        intro i _
        simp [Set.indicator_apply, hxk]
      calc
        _ ≤ (s.card : ℝ≥0∞) ^ (p - 1) * G k x := by
          rw [← hGx]
          exact pointwise_holder T c x s hs hp
        _ ≤ weight k * G k x := mul_le_mul_of_nonneg_right hweight bot_le
        _ ≤ _ := Finset.single_le_sum (f := fun j => weight j * G j x) (fun _ _ => bot_le)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    · push Not at hx
      simp [F, Set.indicator_of_notMem (hx _), ENNReal.zero_rpow_of_pos hp0]
  have hshell (k : ℕ) (hk : k ≤ K) :
      (∫⁻ x, weight k * G k x ∂volume) ≤
        ENNReal.ofReal (2 * B * A) * ∑ i, w i := by
    have hMR : M k * R k = A := by
      dsimp [M, R, A]
      rw [← pow_add, Nat.sub_add_cancel hk]
    have hGint : (∫⁻ x, G k x ∂volume) ≤
        (∑ i, w i) * ENNReal.ofReal (2 * R k) := by
      dsimp only [G]
      rw [lintegral_finsetSum _ (fun i _ => measurable_const.indicator (hmeas k i)),
        Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      rw [lintegral_indicator_const (hmeas k i)]
      refine mul_le_mul_of_nonneg_left ?_ bot_le
      have hsub : T i ∩ shell k ⊆ tube 0 N (f i) ∩ closedBall 0 (R k) :=
        fun _ hx => ⟨hx.1, hx.2.1⟩
      exact (measure_mono hsub).trans (tube_volume_bound N (R k) (f i))
    rw [lintegral_const_mul _ (hG k)]
    calc
      _ ≤ weight k * ((∑ i, w i) * ENNReal.ofReal (2 * R k)) := mul_le_mul_of_nonneg_left hGint bot_le
      _ = _ := by
        rw [← mul_assoc, mul_right_comm, show weight k = ENNReal.ofReal (B * M k) from rfl,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        calc
          B * M k * (2 * R k) = 2 * B * (M k * R k) := by ring
          _ = _ := by rw [hMR]
  calc
    _ ≤ ∫⁻ x, ∑ k ∈ Finset.range (K + 1), weight k * G k x ∂volume :=
      lintegral_mono hpoint
    _ = ∑ k ∈ Finset.range (K + 1), ∫⁻ x, weight k * G k x ∂volume :=
      lintegral_finsetSum _ (fun k _ => (hG k).const_mul _)
    _ ≤ ∑ _k ∈ Finset.range (K + 1), ENNReal.ofReal (2 * B * A) * ∑ i, w i :=
      Finset.sum_le_sum fun k hk => hshell k (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    _ = ENNReal.ofReal (((K : ℝ) + 1) * (2 * B * A)) * ∑ i, w i := by
      have hcast : ((K + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((K : ℝ) + 1) := by
        rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, ENNReal.ofReal_natCast]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, hcast,
        ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (C * N * Real.log N) * ∑ i, w i := by
      refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le
      calc
        _ ≤ (logConstant D * Real.log N) * (2 * B * (2 * D * N)) := by
          exact mul_le_mul hlog (mul_le_mul_of_nonneg_left hK' (by positivity))
            (by positivity) (mul_nonneg hLog.le (Real.log_nonneg (by linarith)))
        _ = _ := by dsimp [C]; ring
