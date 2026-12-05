import OMAStatements.S_mo_484890

open MeasureTheory Set Filter
open scoped Topology BigOperators Real InnerProductSpace

namespace OMA.S_mo_484890.Counterexample

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A finite family of supporting half-spaces sandwiches two concentric balls. -/
private theorem finite_sandwich {n : ℕ} {t s : ℝ} (ht : 0 < t) (hts : t < s) :
    ∃ (m : ℕ) (v : Fin m → E n),
      Metric.closedBall (0 : E n) t ⊆ {x | ∀ i, ⟪v i, x⟫_ℝ ≤ t} ∧
      {x | ∀ i, ⟪v i, x⟫_ℝ ≤ t} ⊆ Metric.closedBall (0 : E n) s := by
  classical
  let S := Metric.sphere (0 : E n) 1
  let U (v : S) : Set (E n) := {x | t / s < ⟪v.val, x⟫_ℝ}
  have hs : 0 < s := ht.trans hts
  have hcover : S ⊆ ⋃ v, U v := by
    intro x hx
    have hx' : ‖x‖ = 1 := by simpa [S, Metric.mem_sphere, dist_zero_right] using hx
    refine mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
    change t / s < ⟪x, x⟫_ℝ
    rw [real_inner_self_eq_norm_sq, hx', one_pow]
    exact (div_lt_one hs).2 hts
  obtain ⟨F, hF⟩ := (isCompact_sphere (0 : E n) 1).elim_finite_subcover U
    (fun v => isOpen_lt continuous_const (by fun_prop)) hcover
  let e := F.equivFin.symm
  let v (i : Fin F.card) : E n := (e i).val.val
  have hv (i : Fin F.card) : ‖v i‖ = 1 := by
    have h := (e i).val.property
    simpa only [v, dist_zero_right] using (Metric.mem_sphere.mp h)
  refine ⟨F.card, v, ?_, ?_⟩
  · intro x hx i
    have hx' : ‖x‖ ≤ t := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    simpa [hv i] using (real_inner_le_norm (v i) x).trans (by simpa [hv i] using hx')
  · intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! h
    have hxpos : 0 < ‖x‖ := hs.trans h
    let y : E n := ‖x‖⁻¹ • x
    have hy : y ∈ S := by
      simp [S, y, norm_smul,
        inv_mul_cancel₀ hxpos.ne']
    obtain ⟨w, hw, hw'⟩ := mem_iUnion₂.mp (hF hy)
    let i := e.symm ⟨w, hw⟩
    have hi : v i = w.val := by simp [v, i]
    have hinner : t / s < ⟪w.val, y⟫_ℝ := hw'
    rw [show y = ‖x‖⁻¹ • x from rfl, real_inner_smul_right,
      ← div_eq_inv_mul, lt_div_iff₀ hxpos] at hinner
    have hle : ⟪w.val, x⟫_ℝ ≤ t := by simpa [hi] using hx i
    have hts' : 0 < t / s := div_pos ht hs
    have heq : t / s * s = t := div_mul_cancel₀ _ hs.ne'
    linarith [mul_lt_mul_of_pos_left h hts']

/-- The lower Stirling bound gives the needed estimate in the ambient dimension. -/
private theorem factorial_lower {n : ℕ} (hn : 0 < n) :
    ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
  have htwo : (1 : ℝ) ≤ 2 * Real.pi * (n : ℝ) := by
    have hp := Real.pi_gt_three
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith [mul_nonneg (show 0 ≤ Real.pi - 3 by linarith)
      (show 0 ≤ (n : ℝ) - 1 by linarith)]
  have hroot : 1 ≤ Real.sqrt (2 * Real.pi * (n : ℝ)) := by
    simpa using Real.sqrt_le_sqrt htwo
  exact (le_mul_of_one_le_left (by positivity) hroot).trans (Stirling.le_factorial_stirling n)

/-- The normalized Stirling sequence gives a polynomial factor in the block dimension. -/
private theorem factorial_upper {k : ℕ} (hk : 0 < k) :
    (k.factorial : ℝ) ≤ Real.exp 1 * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have h := Stirling.stirlingSeq'_antitone (Nat.zero_le n)
  change Stirling.stirlingSeq (n + 1) ≤ Stirling.stirlingSeq 1 at h
  rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq, div_le_iff₀ (by positivity)] at h
  have hn : 1 ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hroot : Real.sqrt (2 * ((n + 1 : ℕ) : ℝ)) ≤
      Real.sqrt 2 * ((n + 1 : ℕ) : ℝ) := by
    apply (Real.sqrt_le_left (by positivity)).2
    rw [mul_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
    nlinarith [mul_nonneg (show 0 ≤ ((n + 1 : ℕ) : ℝ) by positivity)
      (show 0 ≤ ((n + 1 : ℕ) : ℝ) - 1 by linarith)]
  refine h.trans ?_
  calc
    _ ≤ (Real.exp 1 / Real.sqrt 2) *
        ((Real.sqrt 2 * ((n + 1 : ℕ) : ℝ)) * (((n + 1 : ℕ) : ℝ) / Real.exp 1) ^ (n + 1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hroot (by positivity)) (by positivity)
    _ = _ := by
      field_simp

/-- The exponential gain from t / r eventually exceeds the polynomial factor. -/
private theorem choose_block_size {r t : ℝ} (hr : 0 < r) (hrt : r < t) :
    ∃ k : ℕ, 0 < k ∧
      (k.factorial : ℝ) * r ^ (2 * k) <
        ((k : ℝ) / Real.exp 1) ^ k * t ^ (2 * k) := by
  have ht := hr.trans hrt
  have hbase : 1 < (t / r) ^ 2 := by
    have h : 1 < t / r := (one_lt_div₀ hr).2 hrt
    nlinarith [sq_nonneg (t / r - 1)]
  have hev : ∀ᶠ k : ℕ in atTop, (k : ℝ) / ((t / r) ^ 2) ^ k < (Real.exp 1)⁻¹ := by
    simpa using (tendsto_order.1 (tendsto_pow_const_div_const_pow_of_one_lt 1 hbase)).2 _
      (show 0 < (Real.exp 1)⁻¹ by positivity)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hev
  let k := max k₀ 1
  have hk : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have h := hk₀ k (le_max_left _ _)
  rw [inv_eq_one_div, lt_div_iff₀ (by positivity), div_mul_eq_mul_div, div_lt_one (by positivity)] at h
  have h' : Real.exp 1 * (k : ℝ) * r ^ (2 * k) < t ^ (2 * k) := by
    rw [mul_comm (k : ℝ), ← pow_mul, div_pow,
      lt_div_iff₀ (by positivity)] at h
    exact h
  refine ⟨k, hk, (mul_le_mul_of_nonneg_right (factorial_upper hk) (by positivity)).trans_lt ?_⟩
  calc
    _ = ((k : ℝ) / Real.exp 1) ^ k * (Real.exp 1 * (k : ℝ) * r ^ (2 * k)) := by ring
    _ < _ := mul_lt_mul_of_pos_left h' (by positivity)

private theorem measurable_facets {n m : ℕ} {P : Set (E n)}
    (hP : HasAtMostFacets P m) : MeasurableSet P := by
  obtain ⟨v, t, rfl⟩ := hP
  have h : {x | ∀ i, ⟪v i, x⟫_ℝ ≤ t i} = ⋂ i, {x | ⟪v i, x⟫_ℝ ≤ t i} := by
    ext x
    simp
  rw [h]
  exact MeasurableSet.iInter fun i => (isClosed_le (by fun_prop) continuous_const).measurableSet

private noncomputable def split (a b : ℕ) :
    E (a + b) ≃ₗᵢ[ℝ] WithLp 2 (E a × E b) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
    (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin a ⊕ Fin b => ℝ))

private theorem split_inner_left {a b : ℕ} (v : E a) (x : E (a + b)) :
    ⟪(split a b).symm (WithLp.toLp 2 (v, 0)), x⟫_ℝ = ⟪v, ((split a b) x).fst⟫_ℝ := by
  have h := (split a b).inner_map_map ((split a b).symm (WithLp.toLp 2 (v, 0))) x
  simpa [WithLp.prod_inner_apply] using h.symm

private theorem split_inner_right {a b : ℕ} (v : E b) (x : E (a + b)) :
    ⟪(split a b).symm (WithLp.toLp 2 (0, v)), x⟫_ℝ = ⟪v, ((split a b) x).snd⟫_ℝ := by
  have h := (split a b).inner_map_map ((split a b).symm (WithLp.toLp 2 (0, v))) x
  simpa [WithLp.prod_inner_apply] using h.symm

/-- Orthogonal products add squared radii and facet counts, and multiply volumes. -/
private theorem product_polytope {a b m l : ℕ} {P : Set (E a)} {Q : Set (E b)}
    (hP : HasAtMostFacets P m) (hQ : HasAtMostFacets Q l)
    (hPi : (interior P).Nonempty) (hQi : (interior Q).Nonempty)
    {A B : ℝ} (hPA : ∀ x ∈ P, ‖x‖ ^ 2 ≤ A) (hQB : ∀ x ∈ Q, ‖x‖ ^ 2 ≤ B) :
    ∃ T : Set (E (a + b)), HasAtMostFacets T (m + l) ∧ (interior T).Nonempty ∧
      (∀ x ∈ T, ‖x‖ ^ 2 ≤ A + B) ∧ volume T = volume P * volume Q := by
  let f : E (a + b) → E a × E b := WithLp.ofLp ∘ split a b
  let T := f ⁻¹' (P ×ˢ Q)
  have hf : Continuous f := (WithLp.prod_continuous_ofLp 2 _ _).comp (split a b).continuous
  have hmeas : MeasurePreserving f :=
    (WithLp.volume_preserving_ofLp (E a) (E b)).comp (split a b).measurePreserving
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · obtain ⟨u, p, rfl⟩ := hP
    obtain ⟨v, q, rfl⟩ := hQ
    let N : Fin m ⊕ Fin l → E (a + b) :=
      Sum.elim (fun i => (split a b).symm (WithLp.toLp 2 (u i, 0)))
        (fun i => (split a b).symm (WithLp.toLp 2 (0, v i)))
    let D : Fin m ⊕ Fin l → ℝ := Sum.elim p q
    refine ⟨N ∘ finSumFinEquiv.symm, D ∘ finSumFinEquiv.symm, ?_⟩
    ext x
    change ((∀ i, ⟪u i, ((split a b) x).fst⟫_ℝ ≤ p i) ∧
      (∀ i, ⟪v i, ((split a b) x).snd⟫_ℝ ≤ q i)) ↔
      ∀ i, ⟪N (finSumFinEquiv.symm i), x⟫_ℝ ≤ D (finSumFinEquiv.symm i)
    constructor
    · intro h i
      cases he : (finSumFinEquiv.symm i : Fin m ⊕ Fin l) with
      | inl j => simpa [he, N, D, split_inner_left] using h.1 j
      | inr j => simpa [he, N, D, split_inner_right] using h.2 j
    · intro h
      constructor
      · intro j
        simpa [N, D, split_inner_left] using h (finSumFinEquiv (Sum.inl j))
      · intro j
        simpa [N, D, split_inner_right] using h (finSumFinEquiv (Sum.inr j))
  · obtain ⟨x, hx⟩ := hPi
    obtain ⟨y, hy⟩ := hQi
    let z := (split a b).symm (WithLp.toLp 2 (x, y))
    have hz : f z ∈ interior P ×ˢ interior Q := by
      simpa [f, z] using (show (x, y) ∈ interior P ×ˢ interior Q from ⟨hx, hy⟩)
    refine ⟨z, mem_interior_iff_mem_nhds.mpr ?_⟩
    exact mem_of_superset
      (((isOpen_interior.prod isOpen_interior).preimage hf).mem_nhds hz)
      (preimage_mono (prod_mono interior_subset interior_subset))
  · intro x hx
    change f x ∈ P ×ˢ Q at hx
    rw [← (split a b).norm_map, WithLp.prod_norm_sq_eq_of_L2]
    exact add_le_add (hPA _ hx.1) (hQB _ hx.2)
  · rw [show T = f ⁻¹' (P ×ˢ Q) from rfl,
      hmeas.measure_preimage ((measurable_facets hP).prod (measurable_facets hQ)).nullMeasurableSet]
    exact Measure.prod_prod P Q

private theorem repeat_polytope {b m : ℕ} {P : Set (E b)} {A : ℝ}
    (hP : HasAtMostFacets P m) (hPi : (interior P).Nonempty)
    (hPA : ∀ x ∈ P, ‖x‖ ^ 2 ≤ A) (j : ℕ) (hj : 0 < j) :
    ∃ T : Set (E (j * b)), HasAtMostFacets T (j * m) ∧ (interior T).Nonempty ∧
      (∀ x ∈ T, ‖x‖ ^ 2 ≤ (j : ℝ) * A) ∧ volume T = volume P ^ j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hz : j = 0
    · subst j
      have base (d l : ℕ) (hd : d = b) (hl : l = m) :
          ∃ T : Set (E d), HasAtMostFacets T l ∧ (interior T).Nonempty ∧
            (∀ x ∈ T, ‖x‖ ^ 2 ≤ A) ∧ volume T = volume P := by
        subst d
        subst l
        exact ⟨P, hP, hPi, hPA, rfl⟩
      have hA : (↑(0 + 1 : ℕ) : ℝ) * A = A := by simp
      have hV : volume P ^ (0 + 1 : ℕ) = volume P := by simp
      rw [hA, hV]
      exact base (1 * b) (1 * m) (Nat.one_mul b) (Nat.one_mul m)
    · obtain ⟨T, hT, hTi, hTA, hvol⟩ := ih (Nat.pos_of_ne_zero hz)
      obtain ⟨U, hU, hUi, hUA, huvol⟩ := product_polytope hT hP hTi hPi hTA hPA
      rw [Nat.succ_mul, Nat.succ_mul]
      refine ⟨U, hU, hUi, ?_, ?_⟩
      · simpa [Nat.cast_succ, add_mul] using hUA
      · rw [huvol, hvol, pow_succ]

private theorem volume_even {k n : ℕ} (hn : n = 2 * k) (hk : 0 < k) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall (0 : E n) r) =
      ENNReal.ofReal (r ^ n * (Real.pi ^ k / (k.factorial : ℝ))) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  rw [InnerProductSpace.volume_closedBall_of_dim_even
    (show Module.finrank ℝ (E n) = 2 * k by simpa using hn),
    finrank_euclideanSpace_fin,
    ENNReal.ofReal_mul (pow_nonneg hr _), ENNReal.ofReal_pow hr]

/-- The product of the smaller block balls has volume greater than a ball of radius r. -/
private theorem volume_comparison {k j : ℕ} (hk : 0 < k) (hj : 0 < j)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (h : (k.factorial : ℝ) * r ^ (2 * k) < ((k : ℝ) / Real.exp 1) ^ k * t ^ (2 * k)) :
    r ^ (j * (2 * k)) * (Real.pi ^ (j * k) / ((j * k).factorial : ℝ)) <
      (((t / √(j : ℝ)) ^ (2 * k)) * (Real.pi ^ k / (k.factorial : ℝ))) ^ j := by
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hJ : 0 < √(j : ℝ) := Real.sqrt_pos.2 hj'
  have hfac := factorial_lower (Nat.mul_pos hj hk)
  have hfac' : (√(j : ℝ) ^ (2 * k) * ((k : ℝ) / Real.exp 1) ^ k) ^ j ≤
      ((j * k).factorial : ℝ) := by
    rw [pow_mul _ 2 k, Real.sq_sqrt hj'.le, ← mul_pow, ← pow_mul, mul_comm k j]
    simpa only [Nat.cast_mul, mul_div_assoc] using hfac
  have hpow := pow_lt_pow_left₀ h (by positivity) hj.ne'
  rw [mul_pow, mul_pow] at hpow
  have hstrict :
      (r ^ (2 * k)) ^ j * (√(j : ℝ) ^ (2 * k) * (k.factorial : ℝ)) ^ j <
        (t ^ (2 * k)) ^ j * ((j * k).factorial : ℝ) :=
    calc
      _ = (√(j : ℝ) ^ (2 * k)) ^ j * ((k.factorial : ℝ) ^ j * (r ^ (2 * k)) ^ j) := by
        rw [mul_pow]
        ring
      _ < (√(j : ℝ) ^ (2 * k)) ^ j * ((((k : ℝ) / Real.exp 1) ^ k) ^ j *
          (t ^ (2 * k)) ^ j) := mul_lt_mul_of_pos_left hpow (by positivity)
      _ = (t ^ (2 * k)) ^ j * (√(j : ℝ) ^ (2 * k) * ((k : ℝ) / Real.exp 1) ^ k) ^ j := by
        rw [mul_pow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hfac' (by positivity)
  have hratio :
      (r ^ (2 * k)) ^ j / ((j * k).factorial : ℝ) <
        (t ^ (2 * k)) ^ j / (√(j : ℝ) ^ (2 * k) * (k.factorial : ℝ)) ^ j :=
    (div_lt_div_iff₀ (by positivity) (by positivity)).2 hstrict
  calc
    _ = (Real.pi ^ k) ^ j * ((r ^ (2 * k)) ^ j / ((j * k).factorial : ℝ)) := by
      rw [Nat.mul_comm j (2 * k), Nat.mul_comm j k, pow_mul, pow_mul]
      ring
    _ < (Real.pi ^ k) ^ j * ((t ^ (2 * k)) ^ j /
          (√(j : ℝ) ^ (2 * k) * (k.factorial : ℝ)) ^ j) :=
      mul_lt_mul_of_pos_left hratio (by positivity)
    _ = _ := by
      simp only [div_pow, mul_pow]
      ring

private theorem scaled_block {k : ℕ} {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    {m : ℕ} (v : Fin m → E k)
    (h₁ : Metric.closedBall (0 : E k) t ⊆ {x | ∀ i, ⟪v i, x⟫_ℝ ≤ t})
    (h₂ : {x | ∀ i, ⟪v i, x⟫_ℝ ≤ t} ⊆ Metric.closedBall (0 : E k) 1) :
    ∃ P : Set (E k), HasAtMostFacets P m ∧ (interior P).Nonempty ∧
      Metric.closedBall (0 : E k) (t / s) ⊆ P ∧
      (∀ x ∈ P, ‖x‖ ^ 2 ≤ (1 / s) ^ 2) := by
  let P : Set (E k) := {x | ∀ i, ⟪v i, x⟫_ℝ ≤ t / s}
  have hball : Metric.closedBall (0 : E k) (t / s) ⊆ P := by
    intro x hx i
    have hnorm : ‖x‖ ≤ t / s := by simpa using hx
    have hx' : s • x ∈ Metric.closedBall (0 : E k) t := by
      simpa [norm_smul, abs_of_pos hs, mul_comm s] using (le_div_iff₀ hs).1 hnorm
    have h := h₁ hx' i
    rw [real_inner_smul_right, mul_comm s] at h
    exact (le_div_iff₀ hs).2 h
  refine ⟨P, ⟨v, fun _ => t / s, rfl⟩, ?_, hball, ?_⟩
  · refine ⟨0, interior_mono (Metric.ball_subset_closedBall.trans hball) ?_⟩
    rw [Metric.isOpen_ball.interior_eq]
    exact Metric.mem_ball_self (div_pos ht hs)
  · intro x hx
    have hx' : s • x ∈ {x | ∀ i, ⟪v i, x⟫_ℝ ≤ t} := by
      intro i
      rw [real_inner_smul_right, mul_comm s]
      exact (le_div_iff₀ hs).1 (hx i)
    have hnorm : s * ‖x‖ ≤ 1 := by
      simpa [norm_smul, abs_of_pos hs] using h₂ hx'
    exact pow_le_pow_left₀ (norm_nonneg _) ((le_div_iff₀ hs).2 (by rwa [mul_comm])) 2

/-- Use enough copies of the fixed block to fit the quadratic facet budget. -/
private theorem volume_counterexample {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (n₀ : ℕ) :
    ∃ (n : ℕ) (P : Set (E n)) (m : ℕ),
      n₀ ≤ n ∧ (m : ℝ) ≤ 1 * (n : ℝ) ^ (2 : ℕ) ∧
      HasAtMostFacets P m ∧ (interior P).Nonempty ∧
      P ⊆ Metric.closedBall 0 1 ∧ r < volumeRadius P := by
  obtain ⟨t, hrt, ht1⟩ := exists_between hr1
  have ht := hr.trans hrt
  obtain ⟨k, hk, hsize⟩ := choose_block_size hr hrt
  obtain ⟨m, v, hi, ho⟩ := finite_sandwich (n := 2 * k) ht ht1
  let j := max (max n₀ m) 1
  have hj : 0 < j := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  let n := j * (2 * k)
  have hn : 0 < n := Nat.mul_pos hj (by omega)
  have hjn : j ≤ n := Nat.le_mul_of_pos_right j (by omega)
  have hmn : m ≤ n := ((le_max_right n₀ m).trans (le_max_left _ 1)).trans hjn
  have hn₀ : n₀ ≤ n := ((le_max_left n₀ m).trans (le_max_left _ 1)).trans hjn
  have hm : (↑(j * m) : ℝ) ≤ 1 * (n : ℝ) ^ (2 : ℕ) := by
    rw [one_mul, ← Nat.cast_pow]
    exact_mod_cast (show j * m ≤ n ^ 2 by simpa [pow_two] using Nat.mul_le_mul hjn hmn)
  let s := √(j : ℝ)
  have hs : 0 < s := Real.sqrt_pos.2 hj'
  obtain ⟨Q, hfQ, hQi, hQball, hQnorm⟩ := scaled_block ht hs v hi ho
  obtain ⟨P, hP, hPi, hPnorm, hPvol⟩ := repeat_polytope hfQ hQi hQnorm j hj
  have hn' : n = 2 * (j * k) := by dsimp [n]; ring
  have hs2 : s ^ 2 = (j : ℝ) := Real.sq_sqrt hj'.le
  have hPball : P ⊆ Metric.closedBall (0 : E n) 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    apply le_of_sq_le_sq _ (by norm_num)
    calc
      ‖x‖ ^ 2 ≤ (j : ℝ) * (1 / s) ^ 2 := hPnorm x hx
      _ = 1 ^ 2 := by rw [div_pow, hs2]; field_simp
  refine ⟨n, P, j * m, hn₀, hm, hP, hPi, hPball, ?_⟩
  let V : ℝ := Real.pi ^ (j * k) / ((j * k).factorial : ℝ)
  let W : ℝ := (t / s) ^ (2 * k) * (Real.pi ^ k / (k.factorial : ℝ))
  have hV : 0 < V := by dsimp [V]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hVball : (volume (Metric.closedBall (0 : E n) 1)).toReal = V := by
    rw [volume_even hn' (Nat.mul_pos hj hk) (by norm_num), one_pow, one_mul]
    exact ENNReal.toReal_ofReal hV.le
  have hWball : volume (Metric.closedBall (0 : E (2 * k)) (t / s)) = ENNReal.ofReal W :=
    volume_even rfl hk (by positivity)
  have hVol : W ^ j ≤ (volume P).toReal := by
    have h₁ : ENNReal.ofReal W ≤ volume Q := hWball ▸ measure_mono hQball
    have h₂ : ENNReal.ofReal (W ^ j) ≤ volume P := by
      rw [ENNReal.ofReal_pow hW, hPvol]
      exact pow_le_pow_left' h₁ j
    exact (ENNReal.ofReal_le_iff_le_toReal
      (ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono hPball))).1 h₂
  have hcmp : r ^ n * V < W ^ j := volume_comparison hk hj hr ht hsize
  have hratio : r ^ n < (volume P).toReal / V :=
    (lt_div_iff₀ hV).2 (hcmp.trans_le hVol)
  unfold volumeRadius
  rw [hVball]
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hroot := Real.rpow_lt_rpow (pow_nonneg hr.le _) hratio (one_div_pos.2 hnR)
  rwa [← Real.rpow_natCast, ← Real.rpow_mul hr.le, mul_one_div_cancel hnR.ne',
    Real.rpow_one] at hroot

end OMA.S_mo_484890.Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_484890.main) := by
  intro h
  obtain ⟨r, n₀, hr, hr1, _, hb⟩ := h 2 1 zero_lt_one
  obtain ⟨n, P, m, hn, hm, hP, hi, ho, hvol⟩ :=
    OMA.S_mo_484890.Counterexample.volume_counterexample hr hr1 n₀
  exact hvol.not_ge (hb n hn P m hm hP hi ho)

