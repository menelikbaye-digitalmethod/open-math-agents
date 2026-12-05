import OMAStatements.S_mo_458793

/-!
For a center in a compact interior disk, the hit probability is the square of the radius
once the ball fits inside the unit disk. At the rim, reflection gives a lower bound with
half that leading term and a summable cubic error. At mesh size `1/(4m)`, the probabilities
of an individual cell surviving the first `m²` trials are of order at most `m⁻²` and
`m⁻¹` in the interior and on the rim, respectively. If the number of surviving cells
is bounded, disjoint later blocks give a uniformly positive probability of clearing all
of them. The finite-prefix failure probabilities converge by compactness, so their limit
must be zero.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace OMA.MO458793

open OMA.S_mo_458793 (D)

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable abbrev diskLaw : Measure Plane := cond volume D

private noncomputable def radius (n : ℕ) : ℝ := 1 / Real.sqrt ((n : ℝ) + 1)

private noncomputable def mesh (m : ℕ) : ℝ := 1 / (4 * (m : ℝ))

private theorem radius_pos (n : ℕ) : 0 < radius n := by
  unfold radius
  positivity

private theorem radius_sq (n : ℕ) : radius n ^ 2 = 1 / ((n : ℝ) + 1) := by
  rw [radius, div_pow, one_pow, Real.sq_sqrt (by positivity)]

private theorem inv_le_radius {n : ℕ} {a : ℝ} (ha : 0 < a) (h : (n : ℝ) + 1 ≤ a ^ 2) :
    1 / a ≤ radius n := by
  unfold radius
  exact one_div_le_one_div_of_le (Real.sqrt_pos.2 (by positivity))
    (Real.sqrt_le_iff.mpr ⟨ha.le, h⟩)

private theorem radius_le_inv {n : ℕ} {a : ℝ} (ha : 0 < a) (h : a ^ 2 ≤ (n : ℝ) + 1) :
    radius n ≤ 1 / a := by
  unfold radius
  exact one_div_le_one_div_of_le ha ((Real.le_sqrt ha.le (by positivity)).mpr h)

private theorem mesh_pos {m : ℕ} (hm : 0 < m) : 0 < mesh m := by
  have : 0 < (m : ℝ) := by exact_mod_cast hm
  unfold mesh
  positivity

private theorem mesh_le_quarter {m : ℕ} (hm : 0 < m) : mesh m ≤ 1 / 4 := by
  have : (1 : ℝ) ≤ m := by exact_mod_cast hm
  unfold mesh
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

private theorem two_mesh_le_radius {m n : ℕ} (hm : 0 < m) (hn : n < 2 * (m * m)) :
    2 * mesh m ≤ radius n := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (n : ℝ) + 1 ≤ 2 * ((m : ℝ) * m) := by
    exact_mod_cast Nat.succ_le_of_lt hn
  calc
    2 * mesh m = 1 / (2 * (m : ℝ)) := by unfold mesh; ring
    _ ≤ radius n := inv_le_radius (by positivity) (by nlinarith)

private theorem volume_D : (volume : Measure Plane) D = ENNReal.ofReal Real.pi := by
  rw [D, EuclideanSpace.volume_closedBall_fin_two]
  simp

private theorem volumeReal_ball (x : Plane) {t : ℝ} (ht : 0 ≤ t) :
    (volume : Measure Plane).real (Metric.ball x t) = t ^ 2 * Real.pi := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal ht, ENNReal.toReal_ofReal Real.pi_pos.le]

private theorem diskLaw_ball_real (x : Plane) (t : ℝ) :
    diskLaw.real (Metric.ball x t) =
      (volume : Measure Plane).real (D ∩ Metric.ball x t) / Real.pi := by
  simp only [measureReal_def, diskLaw,
    cond_apply (show MeasurableSet D from Metric.isClosed_closedBall.measurableSet), volume_D,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal Real.pi_pos.le]
  ring

private theorem diskLaw_ball_of_subset {x : Plane} {t : ℝ} (ht : 0 ≤ t)
    (h : Metric.ball x t ⊆ D) : diskLaw.real (Metric.ball x t) = t ^ 2 := by
  rw [diskLaw_ball_real, inter_eq_right.mpr h, volumeReal_ball x ht]
  exact mul_div_cancel_right₀ _ Real.pi_ne_zero

/-- Reflection through a center shifted inward by at most t² pairs the points of the
smaller ball so that at least one member of each pair lies in the disk. -/
private theorem diskLaw_ball_lower {y : Plane} (hy : y ∈ D) {t : ℝ} (ht : 0 ≤ t)
    (ht₁ : t ≤ 1) : t ^ 2 / 2 - t ^ 3 ≤ diskLaw.real (Metric.ball y t) := by
  have hy' : ‖y‖ ≤ 1 := by simpa [D, Metric.mem_closedBall, dist_zero_right] using hy
  have ht₂ : t ^ 2 ≤ 1 := by nlinarith
  have ht₃ : 0 ≤ t - t ^ 2 := by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht₁)]
  let c : Plane := (1 - t ^ 2) • y
  let B : Set Plane := Metric.ball c (t - t ^ 2)
  let S : Set Plane := D ∩ Metric.ball y t
  let f : Plane → Plane := fun x ↦ c + c - x
  have hf : MeasurePreserving f volume volume :=
    (volume : Measure Plane).measurePreserving_sub_left (c + c)
  have hc : ‖c‖ ≤ 1 - t ^ 2 := by
    rw [show ‖c‖ = |1 - t ^ 2| * ‖y‖ by simp [c, norm_smul, Real.norm_eq_abs],
      abs_of_nonneg (sub_nonneg.mpr ht₂)]
    simpa using mul_le_mul_of_nonneg_left hy' (sub_nonneg.mpr ht₂)
  have hcy : dist c y ≤ t ^ 2 := by
    rw [dist_eq_norm, show c - y = (-(t ^ 2)) • y by dsimp [c]; module,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg t)]
    simpa using mul_le_mul_of_nonneg_left hy' (sq_nonneg t)
  have hB : B ⊆ Metric.ball y t := by
    intro x hx
    have hxc : dist x c < t - t ^ 2 := Metric.mem_ball.mp hx
    exact Metric.mem_ball.mpr ((dist_triangle x c y).trans_lt (by linarith))
  have hRf (x : Plane) : dist (f x) c = dist x c := by
    rw [dist_eq_norm, dist_eq_norm, show f x - c = -(x - c) by dsimp [f]; abel, norm_neg]
  have hsub : B ⊆ S ∪ f ⁻¹' S := by
    intro x hx
    have hx' : dist x c < t - t ^ 2 := Metric.mem_ball.mp hx
    have hfx : f x ∈ B := Metric.mem_ball.mpr (by rwa [hRf])
    by_cases h : x ∈ D
    · exact Or.inl ⟨h, hB hx⟩
    · right
      refine ⟨?_, hB hfx⟩
      by_contra hn
      have hx₁ : 1 < ‖x‖ := by simpa [D, Metric.mem_closedBall, dist_zero_right] using h
      have hx₂ : 1 < ‖f x‖ := by simpa [D, Metric.mem_closedBall, dist_zero_right] using hn
      have hv : ‖x - c‖ ≤ t := by rw [← dist_eq_norm]; linarith [sq_nonneg t]
      have hv₂ : ‖x - c‖ ^ 2 ≤ t ^ 2 := by gcongr
      have hc₂ : ‖c‖ ^ 2 ≤ (1 - t ^ 2) ^ 2 := by gcongr
      have hpar := parallelogram_law_with_norm ℝ c (x - c)
      rw [show c + (x - c) = x by abel, show c - (x - c) = f x by dsimp [f]; abel] at hpar
      nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht₂)]
  have hs : MeasurableSet S := Metric.isClosed_closedBall.measurableSet.inter
    Metric.isOpen_ball.measurableSet
  have hpres : volume (f ⁻¹' S) = volume S := hf.measure_preimage hs.nullMeasurableSet
  have hfin : volume S ≠ ∞ := ne_top_of_le_ne_top
    (by rw [volume_D]; exact ENNReal.ofReal_ne_top) (measure_mono inter_subset_left)
  have hv : volume B ≤ volume S + volume S := calc
    volume B ≤ volume (S ∪ f ⁻¹' S) := measure_mono hsub
    _ ≤ volume S + volume (f ⁻¹' S) := measure_union_le S _
    _ = _ := by rw [hpres]
  have hv' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin, hfin⟩) hv
  rw [ENNReal.toReal_add hfin hfin] at hv'
  change (volume : Measure Plane).real B ≤ _ at hv'
  rw [volumeReal_ball c ht₃] at hv'
  rw [diskLaw_ball_real, le_div_iff₀ Real.pi_pos]
  change (t ^ 2 / 2 - t ^ 3) * Real.pi ≤ (volume S).toReal
  nlinarith [mul_nonneg (sq_nonneg (t ^ 2)) Real.pi_pos.le]

private theorem diskLaw_mesh_lower {m : ℕ} (hm : 0 < m) {y : Plane} (hy : y ∈ D) :
    1 / (64 * (m : ℝ) ^ 2) ≤ diskLaw.real (Metric.ball y (mesh m)) := by
  have h₀ := mesh_pos hm
  have h₁ := mesh_le_quarter hm
  calc
    1 / (64 * (m : ℝ) ^ 2) = mesh m ^ 2 / 4 := by unfold mesh; ring
    _ ≤ mesh m ^ 2 / 2 - mesh m ^ 3 := by
      nlinarith [mul_nonneg (sq_nonneg (mesh m)) (sub_nonneg.mpr h₁)]
    _ ≤ _ := diskLaw_ball_lower hy h₀.le (by linarith)

private theorem sum_radius_le (m : ℕ) (s : Finset ℕ) (hs : s ⊆ Finset.range (m * m)) :
    ∑ n ∈ s, radius n ≤ 2 * (m : ℝ) := by
  have h (n : ℕ) : radius n ≤
      2 * (Real.sqrt (((n + 1 : ℕ) : ℝ)) - Real.sqrt (n : ℝ)) := by
    unfold radius
    rw [Nat.cast_add, Nat.cast_one, div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ n by positivity),
      Real.sq_sqrt (show (0 : ℝ) ≤ n + 1 by positivity),
      sq_nonneg (Real.sqrt ((n : ℝ) + 1) - Real.sqrt (n : ℝ))]
  calc
    _ ≤ ∑ n ∈ s, 2 * (Real.sqrt (((n + 1 : ℕ) : ℝ)) - Real.sqrt (n : ℝ)) :=
      Finset.sum_le_sum fun n _ ↦ h n
    _ ≤ ∑ n ∈ Finset.range (m * m),
          2 * (Real.sqrt (((n + 1 : ℕ) : ℝ)) - Real.sqrt (n : ℝ)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hs fun n _ _ ↦ ?_
      exact (radius_pos n).le.trans (h n)
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_range_sub (fun n : ℕ ↦ Real.sqrt (n : ℝ))]
      simp [Nat.cast_mul]

private theorem summable_radius_cube : Summable (fun n ↦ radius n ^ 3) := by
  have h := (summable_nat_add_iff (f := fun n : ℕ ↦
    1 / (n : ℝ) ^ (3 / 2 : ℝ)) 1).2 (Real.summable_one_div_nat_rpow.mpr (by norm_num))
  have he (n : ℕ) : radius n ^ 3 = 1 / (((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by
    rw [radius, div_pow, one_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), Nat.cast_add, Nat.cast_one]
    norm_num
  exact h.congr fun n ↦ (he n).symm

private theorem sum_radius_sq_ge {start stop : ℕ} (h : start ≤ stop) :
    Real.log ((stop : ℝ) + 1) - Real.log ((start : ℝ) + 1) ≤
      ∑ n ∈ Finset.Ico start stop, radius n ^ 2 := by
  let f (n : ℕ) := Real.log ((n : ℝ) + 1)
  calc
    _ = ∑ n ∈ Finset.Ico start stop, (f (n + 1) - f n) := by
      rw [Finset.sum_Ico_eq_sub _ h, Finset.sum_range_sub, Finset.sum_range_sub]
      dsimp [f]
      ring
    _ ≤ _ := Finset.sum_le_sum fun n _ ↦ by
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hn' : 0 < ((n + 1 : ℕ) : ℝ) + 1 := by positivity
      have hratio : (((n + 1 : ℕ) : ℝ) + 1) / ((n : ℝ) + 1) - 1 =
          1 / ((n : ℝ) + 1) := by push_cast; field_simp; ring
      dsimp [f]
      rw [radius_sq, ← Real.log_div hn'.ne' hn.ne', ← hratio]
      exact Real.log_le_sub_one_of_pos (by positivity)

private abbrev Grid (d m : ℕ) := Fin d → Fin (64 * m + 1)

private noncomputable def bin (m : ℕ) (x : ℝ) (hx : |x| ≤ 4) : Fin (64 * m + 1) := by
  have h₀ : 0 ≤ (8 * (m : ℝ)) * (x + 4) := by
    exact mul_nonneg (by positivity) (by linarith [(abs_le.mp hx).1])
  refine ⟨⌊(8 * (m : ℝ)) * (x + 4)⌋₊, (Nat.floor_lt h₀).2 ?_⟩
  push_cast
  have h₁ := mul_le_mul_of_nonneg_left
    (show x + 4 ≤ 8 by linarith [(abs_le.mp hx).2]) (show 0 ≤ 8 * (m : ℝ) by positivity)
  linarith

private theorem bin_close {m : ℕ} (hm : 0 < m) {x y : ℝ}
    (hx : |x| ≤ 4) (hy : |y| ≤ 4) (h : bin m x hx = bin m y hy) :
    |x - y| ≤ mesh m / 2 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hx' : 0 ≤ (8 * (m : ℝ)) * (x + 4) :=
    mul_nonneg (by positivity) (by linarith [(abs_le.mp hx).1])
  have hy' : 0 ≤ (8 * (m : ℝ)) * (y + 4) :=
    mul_nonneg (by positivity) (by linarith [(abs_le.mp hy).1])
  have he : ⌊(8 * (m : ℝ)) * (x + 4)⌋₊ = ⌊(8 * (m : ℝ)) * (y + 4)⌋₊ :=
    congrArg Fin.val h
  have hxy := Nat.lt_floor_add_one ((8 * (m : ℝ)) * (x + 4))
  have hyx := Nat.lt_floor_add_one ((8 * (m : ℝ)) * (y + 4))
  rw [← he] at hyx
  rw [he] at hxy
  have hscale : mesh m / 2 = 1 / (8 * (m : ℝ)) := by unfold mesh; ring
  have hdiv : 0 < 8 * (m : ℝ) := by positivity
  have h₁ : x - y ≤ 1 / (8 * (m : ℝ)) :=
    (le_div_iff₀ hdiv).2 (by nlinarith [Nat.floor_le hy'])
  have h₂ : y - x ≤ 1 / (8 * (m : ℝ)) :=
    (le_div_iff₀ hdiv).2 (by nlinarith [Nat.floor_le hx'])
  rw [hscale, abs_le]
  exact ⟨by linarith, h₁⟩

/-- In each occupied grid box choose a representative of the set. -/
private theorem net_of_coordinates {K : Set Plane} (hK : K.Nonempty) {d m : ℕ}
    (hm : 0 < m) (coord : K → Fin d → ℝ)
    (hbound : ∀ x i, |coord x i| ≤ 4)
    (hclose : ∀ x y : K, (∀ i, |coord x i - coord y i| ≤ mesh m / 2) →
      dist (x : Plane) y ≤ mesh m) :
    ∃ net : Grid d m → K, ∀ x : K, ∃ i, dist (x : Plane) (net i) ≤ mesh m := by
  classical
  obtain ⟨z, hz⟩ := hK
  let label (x : K) : Grid d m := fun i ↦ bin m (coord x i) (hbound x i)
  let net (i : Grid d m) : K := if h : ∃ x, label x = i then h.choose else ⟨z, hz⟩
  refine ⟨net, fun x ↦ ⟨label x, hclose x _ ?_⟩⟩
  have he : ∃ y, label y = label x := ⟨x, rfl⟩
  have hl : label (net (label x)) = label x := by
    dsimp only [net]
    rw [dif_pos he]
    exact he.choose_spec
  intro i
  exact bin_close hm (hbound x i) (hbound (net (label x)) i) (congrFun hl.symm i)

private noncomputable abbrev asComplex : Plane ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

private theorem dist_le_coordinate_sum (x y : Plane) : dist x y ≤
    |(asComplex x).re - (asComplex y).re| + |(asComplex x).im - (asComplex y).im| := by
  rw [← asComplex.isometry.dist_eq x y, dist_eq_norm]
  exact Complex.norm_le_abs_re_add_abs_im (asComplex x - asComplex y)

private theorem plane_net {K : Set Plane} (hK : K.Nonempty) (hsub : K ⊆ D)
    {m : ℕ} (hm : 0 < m) :
    ∃ net : Grid 2 m → K, ∀ x : K, ∃ i, dist (x : Plane) (net i) ≤ mesh m := by
  let coord (x : K) (i : Fin 2) : ℝ :=
    if i = 0 then (asComplex x).re else (asComplex x).im
  refine net_of_coordinates hK hm coord (fun x i ↦ ?_) (fun x y h ↦ ?_)
  · have hx : ‖asComplex x‖ ≤ 1 := by
      rw [asComplex.norm_map]
      simpa [D, Metric.mem_closedBall, dist_zero_right] using hsub x.property
    by_cases hi : i = 0
    · simpa only [coord, if_pos hi] using (Complex.abs_re_le_norm _).trans (hx.trans (by norm_num))
    · simpa only [coord, if_neg hi] using (Complex.abs_im_le_norm _).trans (hx.trans (by norm_num))
  · have hr := h 0
    have hi := h 1
    simp only [coord, if_pos rfl] at hr
    simp only [coord, if_neg (by decide : (1 : Fin 2) ≠ 0)] at hi
    exact (dist_le_coordinate_sum x y).trans (by linarith)

private abbrev rim : Set Plane := Metric.sphere 0 1

private theorem rim_subset : rim ⊆ D := Metric.sphere_subset_closedBall

private theorem rim_net {m : ℕ} (hm : 0 < m) :
    ∃ net : Grid 1 m → rim, ∀ x : rim, ∃ i, dist (x : Plane) (net i) ≤ mesh m := by
  have hne : rim.Nonempty := ⟨asComplex.symm 1, by
    change dist (asComplex.symm 1) 0 = 1
    rw [dist_zero_right, asComplex.symm.norm_map, norm_one]⟩
  let coord (x : rim) (_ : Fin 1) := (asComplex x).arg
  refine net_of_coordinates hne hm coord (fun x _ ↦ ?_) (fun x y h ↦ ?_)
  · exact abs_le.mpr ⟨(neg_lt_neg Real.pi_lt_four).le.trans (Complex.neg_pi_lt_arg _).le,
      (Complex.arg_le_pi _).trans Real.pi_lt_four.le⟩
  · have hn (z : rim) : ‖asComplex z‖ = 1 := by
      rw [asComplex.norm_map, ← dist_zero_right]
      exact Metric.mem_sphere.mp z.property
    have hre (z : rim) : (asComplex z).re = Real.cos (asComplex z).arg := by
      have h₀ : asComplex z ≠ 0 := by
        intro hz
        simpa [hz] using hn z
      rw [Complex.cos_arg h₀, hn, div_one]
    have him (z : rim) : (asComplex z).im = Real.sin (asComplex z).arg := by
      rw [Complex.sin_arg, hn, div_one]
    have ha := h 0
    exact (dist_le_coordinate_sum x y).trans (by
      rw [hre, hre, him, him]
      have hc := Real.abs_cos_sub_cos_le (asComplex x).arg (asComplex y).arg
      have hs := Real.abs_sin_sub_sin_le (asComplex x).arg (asComplex y).arg
      change |(asComplex x).arg - (asComplex y).arg| ≤ mesh m / 2 at ha
      linarith)

section Probability

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → Plane}

private abbrev coordinates (X : ℕ → Ω → Plane) (s : Set ℕ) : MeasurableSpace Ω :=
  ⨆ n ∈ s, (inferInstance : MeasurableSpace Plane).comap (X n)

omit [MeasurableSpace Ω] in
private theorem coordinates_mono {s t : Set ℕ} (h : s ⊆ t) :
    coordinates X s ≤ coordinates X t :=
  iSup₂_le fun n hn ↦ le_iSup₂
    (f := fun i (_ : i ∈ t) ↦ (inferInstance : MeasurableSpace Plane).comap (X i)) n (h hn)

private theorem coordinates_le (hX : ∀ n, Measurable (X n)) (s : Set ℕ) :
    coordinates X s ≤ ‹MeasurableSpace Ω› :=
  iSup₂_le fun n _ ↦ (hX n).comap_le

omit [MeasurableSpace Ω] in
private theorem measurable_coordinates_apply {s : Set ℕ} {n : ℕ} (hn : n ∈ s) :
    @Measurable Ω Plane (coordinates X s) _ (X n) := by
  intro U hU
  have h : (inferInstance : MeasurableSpace Plane).comap (X n) ≤ coordinates X s :=
    le_iSup₂ (f := fun i (_ : i ∈ s) ↦ (inferInstance : MeasurableSpace Plane).comap (X i)) n hn
  exact h _ ⟨U, hU, rfl⟩

omit [IsProbabilityMeasure μ] in
private theorem real_inter_of_disjoint
    (hX : ∀ n, Measurable (X n)) (hi : iIndepFun X μ)
    {s t : Set ℕ} (hst : Disjoint s t) {A B : Set Ω}
    (hA : MeasurableSet[coordinates X s] A) (hB : MeasurableSet[coordinates X t] B) :
    μ.real (A ∩ B) = μ.real A * μ.real B := by
  have h := indep_iSup_of_disjoint (fun n ↦ (hX n).comap_le) hi.iIndep hst
  simp only [measureReal_def, (Indep_iff _ _ _).1 h A B hA hB, ENNReal.toReal_mul]

private theorem real_biInter_of_disjoint {ι : Type*}
    (hX : ∀ n, Measurable (X n)) (hi : iIndepFun X μ)
    (s : ι → Set ℕ) (E : ι → Set Ω) (hs : Pairwise (fun i j ↦ Disjoint (s i) (s j)))
    (hE : ∀ i, MeasurableSet[coordinates X (s i)] (E i)) (I : Finset ι) :
    μ.real (⋂ i ∈ I, E i) = ∏ i ∈ I, μ.real (E i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    have hd : Disjoint (s a) (⋃ i ∈ I, s i) := by
      refine Set.disjoint_left.mpr fun n hn hni ↦ ?_
      rcases Set.mem_iUnion₂.mp hni with ⟨i, hiI, hni⟩
      have hne : a ≠ i := fun e ↦ ha (by simpa [e] using hiI)
      exact Set.disjoint_left.mp (hs hne) hn hni
    have hM : MeasurableSet[coordinates X (⋃ i ∈ I, s i)] (⋂ i ∈ I, E i) :=
      I.measurableSet_biInter fun i hiI ↦
        coordinates_mono (s := s i) (subset_iUnion₂ (s := fun j (_ : j ∈ I) ↦ s j) i hiI) _ (hE i)
    rw [show (⋂ i ∈ insert a I, E i) = E a ∩ (⋂ i ∈ I, E i) by
          ext ω
          simp,
      Finset.prod_insert ha,
      real_inter_of_disjoint hX hi hd (hE a) hM, ih]

private theorem measureReal_misses_le (hX : ∀ n, Measurable (X n)) (hi : iIndepFun X μ)
    (s : Finset ℕ) (U : ℕ → Set Plane) (hU : ∀ n, MeasurableSet (U n)) :
    μ.real (⋂ n ∈ s, X n ⁻¹' (U n)ᶜ) ≤
      Real.exp (-(∑ n ∈ s, μ.real (X n ⁻¹' U n))) := by
  simp only [measureReal_def]
  rw [hi.measure_inter_preimage_eq_mul s (fun n _ ↦ (hU n).compl),
    ENNReal.toReal_prod, ← Finset.sum_neg_distrib, Real.exp_sum]
  apply Finset.prod_le_prod (fun _ _ ↦ ENNReal.toReal_nonneg)
  intro n _
  rw [preimage_compl]
  change μ.real ((X n ⁻¹' U n)ᶜ) ≤ Real.exp (-μ.real (X n ⁻¹' U n))
  rw [measureReal_compl ((hU n).preimage (hX n)), probReal_univ]
  exact Real.one_sub_le_exp_neg _

omit [IsProbabilityMeasure μ] in
private theorem measureReal_hit (hX : ∀ n, Measurable (X n))
    (hLaw : ∀ n, μ.map (X n) = diskLaw) (n : ℕ) (x : Plane) (t : ℝ) :
    μ.real (X n ⁻¹' Metric.ball x t) = diskLaw.real (Metric.ball x t) := by
  rw [← hLaw n, measureReal_def, measureReal_def,
    Measure.map_apply (hX n) Metric.isOpen_ball.measurableSet]

private def finiteFailure (X : ℕ → Ω → Plane) (K : Set Plane) (N : ℕ) : Set Ω :=
  {ω | ¬ (K ⊆ ⋃ n : Fin N, Metric.ball (X n ω) (radius n))}

omit [MeasurableSpace Ω] in
private theorem finiteFailure_anti (K : Set Plane) : Antitone (finiteFailure X K) := by
  intro N M hNM ω hω hcover
  apply hω
  intro x hx
  rcases mem_iUnion.mp (hcover hx) with ⟨n, hn⟩
  exact mem_iUnion.mpr ⟨⟨n, n.isLt.trans_le hNM⟩, hn⟩

omit [MeasurableSpace Ω] in
private theorem finiteFailure_measurable (K : Set Plane) (hK : IsCompact K) (N : ℕ) :
    MeasurableSet[coordinates X (Set.Iio N)] (finiteFailure X K N) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F : Set ((Fin N → Plane) × K) :=
    ⋂ n : Fin N, {p | radius n ≤ dist (p.2 : Plane) (p.1 n)}
  have hF : IsClosed F := by
    refine isClosed_iInter fun n ↦ isClosed_le continuous_const ?_
    exact (continuous_subtype_val.comp continuous_snd).dist ((continuous_apply n).comp continuous_fst)
  let Z (ω : Ω) (n : Fin N) : Plane := X n ω
  have hZ : @Measurable Ω (Fin N → Plane) (coordinates X (Set.Iio N)) _ Z :=
    @measurable_pi_lambda Ω (Fin N) (fun _ ↦ Plane) (coordinates X (Set.Iio N)) _ Z
      fun n ↦ measurable_coordinates_apply n.isLt
  have heq : finiteFailure X K N = Z ⁻¹' (Prod.fst '' F) := by
    ext ω
    simp [finiteFailure, F, Z, Set.subset_def, Metric.mem_ball, not_lt, not_forall]
  rw [heq]
  let _ : MeasurableSpace Ω := coordinates X (Set.Iio N)
  exact (isClosedMap_fst_of_compactSpace _ hF).measurableSet.preimage hZ

private def misses (X : ℕ → Ω → Plane) (start m : ℕ) (x : Plane) : Set Ω :=
  ⋂ n ∈ Finset.Ico start (m * m), X n ⁻¹' (Metric.ball x (radius n - mesh m))ᶜ

omit [MeasurableSpace Ω] in
private theorem misses_measurable (start m : ℕ) (x : Plane) :
    MeasurableSet[coordinates X (Set.Iio (m * m))] (misses X start m x) :=
  (Finset.Ico start (m * m)).measurableSet_biInter fun _ hn ↦
    Metric.isOpen_ball.measurableSet.compl.preimage
      (measurable_coordinates_apply (Finset.mem_Ico.mp hn).2)

private theorem measureReal_misses_critical
    (hX : ∀ n, Measurable (X n)) (hi : iIndepFun X μ)
    (hLaw : ∀ n, μ.map (X n) = diskLaw)
    {d start m : ℕ} (hm : 0 < m) (hstart : start ≤ m * m) {x : Plane}
    (hmass : ∀ n ≥ start, ∀ e : ℝ, 0 ≤ e → e ≤ radius n →
      (d : ℝ) / 2 * radius n ^ 2 - 2 * e * radius n - radius n ^ 3 ≤
        diskLaw.real (Metric.ball x (radius n - e))) :
    μ.real (misses X start m x) ≤
      Real.exp ((d : ℝ) / 2 * Real.log ((start : ℝ) + 1) + 1 +
        ∑' n, radius n ^ 3) / (m : ℝ) ^ d := by
  let s := Finset.Ico start (m * m)
  let C := (d : ℝ) / 2 * Real.log ((start : ℝ) + 1) + 1 + ∑' n, radius n ^ 3
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h_mesh := mesh_pos hm
  have hsum : (d : ℝ) * Real.log (m : ℝ) - C ≤
      ∑ n ∈ s, diskLaw.real (Metric.ball x (radius n - mesh m)) := by
    have hp : ∑ n ∈ s, ((d : ℝ) / 2 * radius n ^ 2 - 2 * mesh m * radius n -
        radius n ^ 3) ≤ ∑ n ∈ s, diskLaw.real (Metric.ball x (radius n - mesh m)) := by
      apply Finset.sum_le_sum
      intro n hn
      have hn' := Finset.mem_Ico.mp hn
      apply hmass n hn'.1 _ h_mesh.le
      have h := two_mesh_le_radius hm (n := n) (by omega)
      linarith
    have hsq : Real.log (((m * m : ℕ) : ℝ) + 1) - Real.log ((start : ℝ) + 1) ≤
        ∑ n ∈ s, radius n ^ 2 := sum_radius_sq_ge hstart
    have hmsq : (m : ℝ) ^ 2 ≤ (((m * m : ℕ) : ℝ) + 1) := by push_cast; nlinarith
    have hlog : 2 * Real.log (m : ℝ) ≤ Real.log (((m * m : ℕ) : ℝ) + 1) := by
      simpa only [Real.log_pow, Nat.cast_ofNat] using
        Real.log_le_log (by positivity) hmsq
    have hsq' := mul_le_mul_of_nonneg_left
      ((sub_le_sub_right hlog (Real.log ((start : ℝ) + 1))).trans hsq)
      (show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity)
    have hr := sum_radius_le m s (fun n hn ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hn).2)
    have he := mul_le_mul_of_nonneg_left hr (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h_mesh.le)
    have heq : 2 * mesh m * (2 * (m : ℝ)) = 1 := by
      unfold mesh
      field_simp [hm'.ne']
      norm_num
    rw [heq] at he
    have hc := summable_radius_cube.sum_le_tsum s
      (fun n _ ↦ pow_nonneg (radius_pos n).le 3)
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hp
    dsimp only [C]
    nlinarith only [hp, hsq', he, hc]
  calc
    μ.real (misses X start m x) ≤
        Real.exp (-(∑ n ∈ s, diskLaw.real (Metric.ball x (radius n - mesh m)))) := by
      simpa only [misses, s, measureReal_hit hX hLaw] using
        (measureReal_misses_le hX hi s (fun n ↦ Metric.ball x (radius n - mesh m))
          (fun _ ↦ Metric.isOpen_ball.measurableSet))
    _ ≤ Real.exp (C - (d : ℝ) * Real.log (m : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log hm']

private noncomputable def alive {ι : Type*} [Fintype ι] (E : ι → Set Ω) (ω : Ω) : Finset ι := by
  classical
  exact Finset.univ.filter fun i ↦ ω ∈ E i

omit [MeasurableSpace Ω] in
@[simp] private theorem mem_alive {ι : Type*} [Fintype ι] {E : ι → Set Ω} {ω : Ω} {i : ι} :
    i ∈ alive E ω ↔ ω ∈ E i := by
  simp [alive]

omit [MeasurableSpace Ω] in
private theorem measurable_alive_eq {ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {E : ι → Set Ω} (hE : ∀ i, MeasurableSet[mΩ] (E i)) (S : Finset ι) :
    MeasurableSet[mΩ] {ω | alive E ω = S} := by
  classical
  have h : {ω | alive E ω = S} = ⋂ i, if i ∈ S then E i else (E i)ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, Finset.ext_iff, mem_alive, mem_iInter]
    exact forall_congr' fun i ↦ by by_cases hi : i ∈ S <;> simp [hi]
  rw [h]
  exact MeasurableSet.iInter fun i ↦ by
    by_cases hi : i ∈ S
    · simpa only [if_pos hi] using hE i
    · simpa only [if_neg hi] using (hE i).compl

private theorem measureReal_many_alive {ι : Type*} [Fintype ι] {E : ι → Set Ω}
    (hE : ∀ i, MeasurableSet (E i)) (M : ℕ) :
    (M : ℝ) * μ.real {ω | M < (alive E ω).card} ≤ ∑ i, μ.real (E i) := by
  classical
  let B : Set Ω := {ω | M < (alive E ω).card}
  have hB : MeasurableSet B := by
    have heq : B = ⋃ S : {S : Finset ι // M < S.card}, {ω | alive E ω = S.val} := by
      ext ω
      simp [B]
    rw [heq]
    exact MeasurableSet.iUnion fun S ↦ measurable_alive_eq hE S.val
  let I (i : ι) := (E i).indicator (fun _ : Ω ↦ (1 : ℝ))
  have hI (i : ι) : Integrable (I i) μ := (integrable_const _).indicator (hE i)
  have hcount (ω : Ω) : ∑ i, I i ω = ((alive E ω).card : ℝ) := by
    rw [alive, Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : ω ∈ E i <;> simp [I, h]
  calc
    (M : ℝ) * μ.real B = ∫ ω, B.indicator (fun _ ↦ (M : ℝ)) ω ∂μ := by
      rw [integral_indicator_const _ hB, smul_eq_mul, mul_comm]
    _ ≤ ∫ ω, ∑ i, I i ω ∂μ := by
      apply integral_mono ((integrable_const _).indicator hB)
        (integrable_finsetSum _ (fun i _ ↦ hI i))
      intro ω
      change B.indicator (fun _ ↦ (M : ℝ)) ω ≤ ∑ i, I i ω
      rw [hcount]
      by_cases h : ω ∈ B
      · rw [indicator_of_mem h]
        exact_mod_cast (show M < (alive E ω).card from h).le
      · rw [indicator_of_notMem h]
        positivity
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ ↦ hI i)]
      simp [I, integral_indicator_const _ (hE _), smul_eq_mul]

private noncomputable def blockSuccess (M : ℕ) : ℝ := 1 - Real.exp (-(1 / (64 * (M : ℝ))))

private theorem blockSuccess_pos {M : ℕ} (hM : 0 < M) : 0 < blockSuccess M := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)))

private theorem blockSuccess_le_one (M : ℕ) : blockSuccess M ≤ 1 :=
  sub_le_self _ (Real.exp_nonneg _)

/-- Give each surviving cell its own disjoint block of future centers. -/
private theorem clear_cells {ι : Type*}
    (hX : ∀ n, Measurable (X n)) (hi : iIndepFun X μ)
    (hLaw : ∀ n, μ.map (X n) = diskLaw) {M k : ℕ} (hM : 0 < M) (hk : 0 < k)
    (net : ι → Plane) (hnet : ∀ i, net i ∈ D) (S : Finset ι) (hS : S.card ≤ M) :
    let m := M * k
    ∃ E : Set Ω, MeasurableSet[coordinates X (Set.Ico (m * m) (2 * (m * m)))] E ∧
      blockSuccess M ^ M ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ i ∈ S, Metric.closedBall (net i) (mesh m) ⊆
        ⋃ n : ℕ, Metric.ball (X n ω) (radius n) := by
  classical
  let m := M * k
  change ∃ E : Set Ω, MeasurableSet[coordinates X (Set.Ico (m * m) (2 * (m * m)))] E ∧
    blockSuccess M ^ M ≤ μ.real E ∧
    ∀ ω ∈ E, ∀ i ∈ S, Metric.closedBall (net i) (mesh m) ⊆
      ⋃ n : ℕ, Metric.ball (X n ω) (radius n)
  have hm : 0 < m := Nat.mul_pos hM hk
  obtain ⟨embed⟩ : Nonempty (S ↪ Fin M) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hS)
  let b := m * k
  let a (i : S) := m * m + (embed i).val * b
  let B (i : S) := Finset.Ico (a i) (a i + b)
  let E (i : S) := ⋃ n ∈ B i, X n ⁻¹' Metric.ball (net i) (mesh m)
  have hb : M * b = m * m := by dsimp [b, m]; ring
  have hend (i : S) : a i + b ≤ 2 * (m * m) := calc
    _ = m * m + ((embed i).val + 1) * b := by dsimp [a]; ring
    _ ≤ m * m + M * b := Nat.add_le_add_left (Nat.mul_le_mul_right _ (embed i).isLt) _
    _ = _ := by rw [hb]; omega
  have hBsub (i : S) : (↑(B i) : Set ℕ) ⊆ Set.Ico (m * m) (2 * (m * m)) := by
    intro n hn
    have ⟨hn₁, hn₂⟩ := Finset.mem_Ico.mp hn
    exact ⟨(Nat.le_add_right _ _).trans hn₁, hn₂.trans_le (hend i)⟩
  have hordered (i j : S) (hij : (embed i).val < (embed j).val) : a i + b ≤ a j := calc
    _ = m * m + ((embed i).val + 1) * b := by dsimp [a]; ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hij) _
  have hdis : Pairwise (fun i j : S ↦ Disjoint (↑(B i) : Set ℕ) (↑(B j) : Set ℕ)) := by
    intro i j hij
    have hv : (embed i).val ≠ (embed j).val := fun h ↦ hij (embed.injective (Fin.ext h))
    refine Set.disjoint_left.mpr fun n hn hn' ↦ ?_
    have ⟨hn₁, hn₂⟩ := Finset.mem_Ico.mp hn
    have ⟨hn₃, hn₄⟩ := Finset.mem_Ico.mp hn'
    rcases lt_or_gt_of_ne hv with h | h
    · exact (not_lt_of_ge ((hordered i j h).trans hn₃)) hn₂
    · exact (not_lt_of_ge ((hordered j i h).trans hn₁)) hn₄
  have hE (i : S) : MeasurableSet[coordinates X (↑(B i) : Set ℕ)] (E i) :=
    (B i).measurableSet_biUnion fun n hn ↦ Metric.isOpen_ball.measurableSet.preimage
      (measurable_coordinates_apply (show n ∈ (↑(B i) : Set ℕ) from hn))
  have hp (i : S) : blockSuccess M ≤ μ.real (E i) := by
    have hcomp : (E i)ᶜ = ⋂ n ∈ B i, X n ⁻¹' (Metric.ball (net i) (mesh m))ᶜ := by
      simp only [E, Set.compl_iUnion, preimage_compl]
    have hmass : 1 / (64 * (M : ℝ)) ≤
        ∑ n ∈ B i, μ.real (X n ⁻¹' Metric.ball (net i) (mesh m)) := by
      have hM' : (0 : ℝ) < M := by exact_mod_cast hM
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      calc
        _ = (b : ℝ) * (1 / (64 * (m : ℝ) ^ 2)) := by
          dsimp [b, m]
          push_cast
          field_simp [hM'.ne', hk'.ne']
        _ = ∑ _n ∈ B i, (1 / (64 * (m : ℝ) ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          simp [B, Nat.card_Ico]
        _ ≤ _ := Finset.sum_le_sum fun n _ ↦ by
          rw [measureReal_hit hX hLaw]
          exact diskLaw_mesh_lower hm (hnet i)
    have hmiss : μ.real ((E i)ᶜ) ≤ Real.exp (-(1 / (64 * (M : ℝ)))) := by
      rw [hcomp]
      exact (measureReal_misses_le hX hi (B i) _ (fun _ ↦
        Metric.isOpen_ball.measurableSet)).trans (Real.exp_le_exp.mpr (neg_le_neg hmass))
    rw [measureReal_compl (coordinates_le hX _ _ (hE i)), probReal_univ] at hmiss
    unfold blockSuccess
    linarith
  refine ⟨⋂ i : S, E i, MeasurableSet.iInter (fun i ↦ coordinates_mono (hBsub i) _ (hE i)),
    ?_, ?_⟩
  · have hprod : μ.real (⋂ i : S, E i) = ∏ i : S, μ.real (E i) := by
      simpa using real_biInter_of_disjoint hX hi (fun i : S ↦ (↑(B i) : Set ℕ)) E hdis hE
        Finset.univ
    calc
      _ ≤ blockSuccess M ^ Fintype.card S := pow_le_pow_of_le_one (blockSuccess_pos hM).le
        (blockSuccess_le_one M) (by simpa using hS)
      _ = ∏ _i : S, blockSuccess M := by simp
      _ ≤ ∏ i : S, μ.real (E i) :=
        Finset.prod_le_prod (fun _ _ ↦ (blockSuccess_pos hM).le) fun i _ ↦ hp i
      _ = _ := hprod.symm
  · intro ω hω i hiS x hx
    have h : ω ∈ E ⟨i, hiS⟩ := mem_iInter.mp hω _
    rcases mem_iUnion₂.mp h with ⟨n, hn, hhit⟩
    have hnr := two_mesh_le_radius hm (hBsub ⟨i, hiS⟩ hn).2
    refine mem_iUnion.mpr ⟨n, Metric.mem_ball.mpr ?_⟩
    have hhit' : dist (X n ω) (net i) < mesh m := Metric.mem_ball.mp hhit
    have hx' : dist x (net i) ≤ mesh m := Metric.mem_closedBall.mp hx
    have ht := dist_triangle x (net i) (X n ω)
    rw [dist_comm (net i)] at ht
    linarith

private def failure (X : ℕ → Ω → Plane) (K : Set Plane) : Set Ω :=
  {ω | ¬ (K ⊆ ⋃ n : ℕ, Metric.ball (X n ω) (radius n))}

omit [MeasurableSpace Ω] in
private theorem failure_subset_finite (K : Set Plane) (N : ℕ) :
    failure X K ⊆ finiteFailure X K N := by
  intro ω hω hcover
  apply hω
  intro x hx
  rcases mem_iUnion.mp (hcover hx) with ⟨n, hn⟩
  exact mem_iUnion.mpr ⟨n.val, hn⟩

omit [MeasurableSpace Ω] in
private theorem failure_eq_iInter (K : Set Plane) (hK : IsCompact K) :
    failure X K = ⋂ N, finiteFailure X K N := by
  classical
  refine Subset.antisymm (subset_iInter fun N ↦ failure_subset_finite K N) ?_
  intro ω hω hcover
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun n ↦ Metric.ball (X n ω) (radius n))
    (fun _ ↦ Metric.isOpen_ball) hcover
  let N := s.sup id + 1
  apply mem_iInter.mp hω N
  intro x hx
  rcases mem_iUnion₂.mp (hs hx) with ⟨n, hn, hxn⟩
  have hn' : n < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)
  exact mem_iUnion.mpr ⟨⟨n, hn'⟩, hxn⟩

private theorem failure_measurable (hX : ∀ n, Measurable (X n))
    (K : Set Plane) (hK : IsCompact K) : MeasurableSet (failure X K) := by
  rw [failure_eq_iInter K hK]
  exact MeasurableSet.iInter fun N ↦ coordinates_le hX _ _ (finiteFailure_measurable K hK N)

/-- On each past configuration with at most M surviving cells, the future clears them
with a probability bounded below independently of the mesh. -/
private theorem clearance_progress {ι : Type*} [Fintype ι]
    (hX : ∀ n, Measurable (X n)) (hi : iIndepFun X μ) (hLaw : ∀ n, μ.map (X n) = diskLaw)
    {K : Set Plane} (hK : IsCompact K) (hKD : K ⊆ D)
    {M k : ℕ} (hM : 0 < M) (hk : 0 < k) (start : ℕ) (C : ℝ)
    (net : ι → K) (hnet : ∀ x : K, ∃ i, dist (x : Plane) (net i) ≤ mesh (M * k))
    (hmean : ∑ i, μ.real (misses X start (M * k) (net i)) ≤ C) :
    let m := M * k
    blockSuccess M ^ M * (μ.real (finiteFailure X K (m * m)) - C / (M : ℝ)) ≤
      μ.real (finiteFailure X K (m * m)) - μ.real (failure X K) := by
  classical
  let m := M * k
  let F := finiteFailure X K (m * m)
  let E (i : ι) := misses X start m (net i)
  let Bad : Set Ω := {ω | M < (alive E ω).card}
  let Small := {S : Finset ι // S.card ≤ M}
  let G (S : Small) := F ∩ {ω | alive E ω = S.val}
  have hpast (i : ι) : MeasurableSet[coordinates X (Set.Iio (m * m))] (E i) :=
    misses_measurable _ _ _
  have hG (S : Small) : MeasurableSet[coordinates X (Set.Iio (m * m))] (G S) :=
    (finiteFailure_measurable K hK _).inter (measurable_alive_eq hpast S.val)
  have hpair : Pairwise (fun i j : Small ↦ Disjoint (G i) (G j)) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun ω hω hω' ↦ ?_
    exact hij (Subtype.ext (hω.2.symm.trans hω'.2))
  have hm' : (0 : ℝ) < M := by exact_mod_cast hM
  have hbad : μ.real Bad ≤ C / (M : ℝ) := by
    apply (le_div_iff₀ hm').mpr
    rw [mul_comm]
    exact (measureReal_many_alive (fun i ↦ coordinates_le hX _ _ (hpast i)) M).trans hmean
  have hsub : F ⊆ (⋃ S : Small, G S) ∪ Bad := by
    intro ω hω
    by_cases h : (alive E ω).card ≤ M
    · exact Or.inl (mem_iUnion.mpr ⟨⟨alive E ω, h⟩, hω, rfl⟩)
    · exact Or.inr (Nat.lt_of_not_ge h)
  have hgood : μ.real F - C / (M : ℝ) ≤ μ.real (⋃ S : Small, G S) := by
    have h := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
    linarith
  have hclear (S : Small) : ∃ T : Set Ω,
      MeasurableSet[coordinates X (Set.Ico (m * m) (2 * (m * m)))] T ∧
      blockSuccess M ^ M ≤ μ.real T ∧
      ∀ ω ∈ T, ∀ i ∈ S.val, Metric.closedBall (net i : Plane) (mesh m) ⊆
        ⋃ n : ℕ, Metric.ball (X n ω) (radius n) :=
    clear_cells hX hi hLaw hM hk (fun i ↦ (net i : Plane))
      (fun i ↦ hKD (net i).property) S.val S.property
  choose T hT ht hcover using hclear
  have hwin : (⋃ S : Small, G S ∩ T S) ⊆ F \ failure X K := by
    intro ω hω
    rcases mem_iUnion.mp hω with ⟨S, hω⟩
    refine ⟨hω.1.1, ?_⟩
    intro hfail
    apply hfail
    intro x hx
    rcases hnet ⟨x, hx⟩ with ⟨i, hxi⟩
    by_cases h : i ∈ S.val
    · exact hcover S ω hω.2 i h (Metric.mem_closedBall.mpr hxi)
    · have hnot : ω ∉ E i := by
        intro he
        have hi' : i ∈ alive E ω := mem_alive.mpr he
        exact h ((show alive E ω = S.val from hω.1.2) ▸ hi')
      have hhit : ∃ n ∈ Finset.Ico start (m * m),
          X n ω ∈ Metric.ball (net i : Plane) (radius n - mesh m) := by
        simpa only [E, misses, mem_iInter, mem_preimage, mem_compl_iff, not_forall,
          Classical.not_not, exists_prop] using hnot
      rcases hhit with ⟨n, _, hn⟩
      have hn' := Metric.mem_ball.mp hn
      have htri := dist_triangle x (net i : Plane) (X n ω)
      rw [dist_comm (net i : Plane)] at htri
      exact mem_iUnion.mpr ⟨n, Metric.mem_ball.mpr (by linarith)⟩
  have hdis : Disjoint (Set.Iio (m * m)) (Set.Ico (m * m) (2 * (m * m))) :=
    Set.disjoint_left.mpr fun _ hn hn' ↦ (not_lt_of_ge hn'.1) hn
  have huv : μ.real (⋃ S : Small, G S ∩ T S) = ∑ S : Small, μ.real (G S ∩ T S) :=
    measureReal_iUnion_fintype
      (fun _ _ h ↦ (hpair h).mono inter_subset_left inter_subset_left)
      (fun S ↦ (coordinates_le hX _ _ (hG S)).inter (coordinates_le hX _ _ (hT S)))
  change blockSuccess M ^ M * (μ.real F - C / (M : ℝ)) ≤ μ.real F - μ.real (failure X K)
  calc
    _ ≤ blockSuccess M ^ M * μ.real (⋃ S : Small, G S) :=
      mul_le_mul_of_nonneg_left hgood (pow_nonneg (blockSuccess_pos hM).le _)
    _ = ∑ S : Small, blockSuccess M ^ M * μ.real (G S) := by
      rw [measureReal_iUnion_fintype hpair (fun S ↦ coordinates_le hX _ _ (hG S)), Finset.mul_sum]
    _ ≤ ∑ S : Small, μ.real (G S ∩ T S) := by
      apply Finset.sum_le_sum
      intro S _
      rw [real_inter_of_disjoint hX hi hdis (hG S) (hT S), mul_comm (blockSuccess M ^ M)]
      exact mul_le_mul_of_nonneg_left (ht S) measureReal_nonneg
    _ = μ.real (⋃ S : Small, G S ∩ T S) := huv.symm
    _ ≤ μ.real (F \ failure X K) := measureReal_mono hwin
    _ = _ := measureReal_sdiff (failure_subset_finite _ _) (failure_measurable hX K hK)

/-- The critical hit estimate balances the number of grid cells, leaving a bounded
expected number of survivors. Independent later blocks then force extinction. -/
private theorem critical_cover (hX : ∀ n, Measurable (X n)) (hi : iIndepFun X μ)
    (hLaw : ∀ n, μ.map (X n) = diskLaw) {K : Set Plane} (hK : IsCompact K) (hKD : K ⊆ D)
    (d start : ℕ)
    (hnet : ∀ m : ℕ, 0 < m →
      ∃ net : Grid d m → K, ∀ x : K, ∃ i, dist (x : Plane) (net i) ≤ mesh m)
    (hmass : ∀ x ∈ K, ∀ n ≥ start, ∀ e : ℝ, 0 ≤ e → e ≤ radius n →
      (d : ℝ) / 2 * radius n ^ 2 - 2 * e * radius n - radius n ^ 3 ≤
        diskLaw.real (Metric.ball x (radius n - e))) :
    ∀ᵐ ω ∂μ, K ⊆ ⋃ n : ℕ, Metric.ball (X n ω) (radius n) := by
  classical
  rw [ae_iff]
  change μ (failure X K) = 0
  apply (measureReal_eq_zero_iff (μ := μ) (s := failure X K)).mp
  let C₀ := Real.exp ((d : ℝ) / 2 * Real.log ((start : ℝ) + 1) + 1 + ∑' n, radius n ^ 3)
  let C := (65 : ℝ) ^ d * C₀
  let p := μ.real (failure X K)
  change p = 0
  by_contra hp
  have hp₀ : 0 < p := lt_of_le_of_ne measureReal_nonneg (Ne.symm hp)
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (C / (p / 2))
  let M := M₀ + 1
  have hM : 0 < M := Nat.succ_pos _
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hM' : C / (M : ℝ) < p / 2 := by
    have h : C / (p / 2) < (M : ℝ) :=
      hM₀.trans_le (by exact_mod_cast Nat.le_succ M₀)
    exact (div_lt_iff₀ hMr).mpr (by
      rw [mul_comm]
      exact (div_lt_iff₀ (by linarith : 0 < p / 2)).mp h)
  let η := blockSuccess M ^ M
  have hη : 0 < η := pow_pos (blockSuccess_pos hM) _
  have ht : Tendsto (fun n ↦ μ.real (finiteFailure X K n)) atTop (𝓝 p) := by
    apply (ENNReal.tendsto_toReal (measure_ne_top μ (failure X K))).comp
    rw [failure_eq_iInter K hK]
    exact tendsto_measure_iInter_atTop
      (fun N ↦ (coordinates_le hX _ _ (finiteFailure_measurable K hK N)).nullMeasurableSet)
      (finiteFailure_anti K) ⟨0, measure_ne_top _ _⟩
  obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds
    (show p < p + η * (p / 2) from lt_add_of_pos_right _ (by positivity)))).exists
  let k := N + start + 1
  let m := M * k
  have hk : 0 < k := Nat.succ_pos _
  have hm : 0 < m := Nat.mul_pos hM hk
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hkm : k ≤ m * m :=
    (Nat.le_mul_of_pos_left k hM).trans (Nat.le_mul_of_pos_left m hm)
  have hstart : start ≤ m * m := (show start ≤ k by dsimp [k]; omega).trans hkm
  have hNM : N ≤ m * m := (show N ≤ k by dsimp [k]; omega).trans hkm
  obtain ⟨net, hclose⟩ := hnet m hm
  have hmean : ∑ i, μ.real (misses X start m (net i)) ≤ C := by
    have hcard : Fintype.card (Grid d m) ≤ (65 * m) ^ d := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      exact Nat.pow_le_pow_left (by omega) _
    have hcard' : (Fintype.card (Grid d m) : ℝ) ≤ (65 * (m : ℝ)) ^ d := by exact_mod_cast hcard
    calc
      _ ≤ ∑ _i : Grid d m, C₀ / (m : ℝ) ^ d := by
        apply Finset.sum_le_sum
        intro i _
        exact measureReal_misses_critical hX hi hLaw hm hstart (hmass _ (net i).property)
      _ = (Fintype.card (Grid d m) : ℝ) * (C₀ / (m : ℝ) ^ d) := by simp [nsmul_eq_mul]
      _ ≤ (65 * (m : ℝ)) ^ d * (C₀ / (m : ℝ) ^ d) :=
        mul_le_mul_of_nonneg_right hcard' (div_nonneg (Real.exp_nonneg _) (by positivity))
      _ = C := by
        rw [mul_pow, mul_assoc]
        dsimp only [C]
        field_simp [hmr.ne']
  have hstep := clearance_progress hX hi hLaw hK hKD hM hk start C net hclose hmean
  change η * (μ.real (finiteFailure X K (m * m)) - C / (M : ℝ)) ≤
    μ.real (finiteFailure X K (m * m)) - p at hstep
  have hlo : p ≤ μ.real (finiteFailure X K (m * m)) :=
    measureReal_mono (failure_subset_finite _ _)
  have hhi : μ.real (finiteFailure X K (m * m)) < p + η * (p / 2) :=
    (measureReal_mono (finiteFailure_anti K hNM)).trans_lt hN
  have hlt : η * (p / 2) <
      η * (μ.real (finiteFailure X K (m * m)) - C / (M : ℝ)) :=
    mul_lt_mul_of_pos_left (by linarith) hη
  linarith

private theorem cover_rim (hX : ∀ n, Measurable (X n)) (hi : iIndepFun X μ)
    (hLaw : ∀ n, μ.map (X n) = diskLaw) :
    ∀ᵐ ω ∂μ, rim ⊆ ⋃ n : ℕ, Metric.ball (X n ω) (radius n) := by
  refine critical_cover hX hi hLaw (isCompact_sphere _ _) rim_subset 1 0
    (fun _ hm ↦ rim_net hm) ?_
  intro x hx n _ e he₀ he
  have hr : radius n ≤ 1 := by
    simpa using radius_le_inv (n := n) (a := 1) (by norm_num) (by norm_num)
  have h₁ := diskLaw_ball_lower (rim_subset hx) (sub_nonneg.mpr he) (by linarith : radius n - e ≤ 1)
  have h₃ : (radius n - e) ^ 3 ≤ radius n ^ 3 := by gcongr; linarith
  norm_num
  nlinarith only [h₁, h₃, sq_nonneg e, mul_nonneg he₀ (radius_pos n).le]

private def innerDisk (j : ℕ) : Set Plane := Metric.closedBall 0 (1 - 1 / ((j : ℝ) + 1))

private theorem innerDisk_subset (j : ℕ) : innerDisk j ⊆ D :=
  Metric.closedBall_subset_closedBall (sub_le_self _ (by positivity))

private theorem cover_innerDisk (hX : ∀ n, Measurable (X n)) (hi : iIndepFun X μ)
    (hLaw : ∀ n, μ.map (X n) = diskLaw) (j : ℕ) :
    ∀ᵐ ω ∂μ, innerDisk j ⊆ ⋃ n : ℕ, Metric.ball (X n ω) (radius n) := by
  refine critical_cover hX hi hLaw (isCompact_closedBall _ _) (innerDisk_subset j) 2 ((j + 1) ^ 2)
    (fun _ hm ↦ plane_net ⟨0, ?_⟩ (innerDisk_subset j) hm) ?_
  · have h : 1 / ((j : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
    change dist (0 : Plane) 0 ≤ 1 - 1 / ((j : ℝ) + 1)
    simpa only [dist_self] using sub_nonneg.mpr h
  · intro x hx n hn e he₀ he
    have hr : radius n ≤ 1 / ((j : ℝ) + 1) := radius_le_inv (by positivity) (by
      exact_mod_cast hn.trans (Nat.le_succ n))
    have hsub : Metric.ball x (radius n - e) ⊆ D := by
      intro y hy
      have hxy := Metric.mem_ball.mp hy
      have hx' := Metric.mem_closedBall.mp hx
      exact Metric.mem_closedBall.mpr ((dist_triangle y x 0).trans (by linarith))
    rw [diskLaw_ball_of_subset (sub_nonneg.mpr he) hsub]
    norm_num
    nlinarith only [sq_nonneg e, pow_nonneg (radius_pos n).le 3]

end Probability

end OMA.MO458793

open OMA.MO458793 in
theorem OMA.solution : type_of% @OMA.S_mo_458793.main := by
  intro Ω _ μ _ X hX hi hLaw
  change ∀ᵐ ω ∂μ, OMA.S_mo_458793.D ⊆ ⋃ n : ℕ, Metric.ball (X n ω) (radius n)
  filter_upwards [cover_rim hX hi hLaw, ae_all_iff.2 (cover_innerDisk hX hi hLaw)] with ω hR hI
  intro x hx
  have h : dist x 0 ≤ 1 := Metric.mem_closedBall.mp hx
  rcases eq_or_lt_of_le h with he | hl
  · exact hR (Metric.mem_sphere.mpr he)
  · obtain ⟨j, hj⟩ := exists_nat_one_div_lt (sub_pos.mpr hl)
    exact hI j (Metric.mem_closedBall.mpr (by linarith))
