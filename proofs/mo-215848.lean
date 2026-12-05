import OMAStatements.S_mo_215848
import Mathlib

namespace W261b
open MeasureTheory

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev E3 := EuclideanSpace ℝ (Fin 3)

noncomputable def L (a b : E3) : E2 →ₗ[ℝ] E3 :=
  (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).toLinearMap.smulRight a +
  (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).toLinearMap.smulRight b

lemma L_apply (a b : E3) (s : E2) : L a b s = s 0 • a + s 1 • b := by
  simp [L]

lemma normDet_sq_L (a b : E3) :
    (L a b).normDet ^ 2 = (inner ℝ a a * inner ℝ b b - inner ℝ a b * inner ℝ b a) := by
  have := (L a b).normDet_sq_eq_det_gram (EuclideanSpace.basisFun (Fin 2) ℝ)
  simpa [Matrix.det_fin_two, Matrix.gram, L_apply] using this

noncomputable def Δ : Set E2 := convexHull ℝ {0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1}

lemma tri (X a b : E3) :
    convexHull ℝ {X, a + X, b + X} = (fun y => y + X) '' (L a b '' Δ) := by
  let F : E2 →ᵃ[ℝ] E3 := (L a b).toAffineMap + AffineMap.const ℝ E2 X
  have hF : ∀ s, F s = L a b s + X := fun s => rfl
  have : (fun y => y + X) '' (L a b '' Δ) = F '' Δ := by
    rw [Set.image_image]; rfl
  rw [this, Δ, AffineMap.image_convexHull]
  congr 1
  simp [Set.image_insert_eq, hF, L_apply]

lemma measure_tri (X a b : E3) (S : Set E2) :
    μHE[2] ((fun y => y + X) '' (L a b '' S)) = ENNReal.ofReal (L a b).normDet * volume S := by
  have hi : Isometry (fun y : E3 => y + X) := Isometry.of_dist_eq (fun p q => dist_add_right p q X)
  rw [hi.euclideanHausdorffMeasure_image]
  have := (L a b).euclideanHausdorffMeasure_image_eq_normDet_mul_volume S
  rwa [finrank_euclideanSpace_fin] at this


open OMA.S_mo_215848

noncomputable def v : Fin 4 → E2 :=
  ![WithLp.toLp 2 ![3, 0], WithLp.toLp 2 ![0, 6], WithLp.toLp 2 ![-3, 0], WithLp.toLp 2 ![0, -6]]

def u : Fin 4 → ℝ := ![-4, 8, -4, 8]

lemma hR (i : Fin 4) : finRotate 4 i = i + 1 := finRotate_apply i

lemma lift_zero (h : ℝ) : lift (0 : E2) h = WithLp.toLp 2 ![0, 0, h] := by
  simp [lift]

noncomputable def V (i : Fin 4) : E3 := lift (v i) (u i)

lemma Vval : V 0 = WithLp.toLp 2 ![3, 0, -4] ∧ V 1 = WithLp.toLp 2 ![0, 6, 8] ∧
    V 2 = WithLp.toLp 2 ![-3, 0, -4] ∧ V 3 = WithLp.toLp 2 ![0, -6, 8] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [V, lift, v, u]

lemma normDet_val (i : Fin 4) (h : ℝ) :
    (L (V i - lift 0 h) (V (finRotate 4 i) - lift 0 h)).normDet ^ 2 = 45 * h ^ 2 + 144 * h + 1476 := by
  rw [normDet_sq_L, hR, lift_zero]
  obtain ⟨h0, h1, h2, h3⟩ := Vval
  fin_cases i <;> simp [h0, h1, h2, h3, PiLp.inner_apply, Fin.sum_univ_three, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] <;> ring


noncomputable def N (i : Fin 4) (h : ℝ) : ℝ :=
  (L (V i - lift 0 h) (V (finRotate 4 i) - lift 0 h)).normDet

def T (h : ℝ) (i : Fin 4) : Set E3 := convexHull ℝ {lift 0 h, V i, V (finRotate 4 i)}

lemma T_eq (h : ℝ) (i : Fin 4) : T h i = (fun y => y + lift 0 h) ''
    (L (V i - lift 0 h) (V (finRotate 4 i) - lift 0 h) '' Δ) := by
  rw [← tri, T, sub_add_cancel, sub_add_cancel]

lemma Δ_nonneg : ∀ s ∈ Δ, 0 ≤ s 0 ∧ 0 ≤ s 1 := by
  intro s hs
  have hc : Convex ℝ {s : E2 | 0 ≤ s 0 ∧ 0 ≤ s 1} := by
    intro x hx y hy a b ha hb _
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at *
    constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
  have hsub : ({0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1} : Set E2) ⊆
      {s : E2 | 0 ≤ s 0 ∧ 0 ≤ s 1} := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl <;> simp
  exact convexHull_min hsub hc hs

lemma vol_hyper (k : Fin 2) : volume {s : E2 | s k = 0} = 0 := by
  have hk : LinearMap.ker (EuclideanSpace.proj k : E2 →L[ℝ] ℝ).toLinearMap ≠ ⊤ := by
    intro htop
    have : (EuclideanSpace.single k (1 : ℝ) : E2) ∈ LinearMap.ker
        (EuclideanSpace.proj k : E2 →L[ℝ] ℝ).toLinearMap := by rw [htop]; trivial
    simp at this
  have := Measure.addHaar_submodule (volume : Measure E2) _ hk
  convert this using 2
  ext s
  simp

lemma null_piece (h : ℝ) (i : Fin 4) (k : Fin 2) :
    μHE[2] ((fun y => y + lift 0 h) '' (L (V i - lift 0 h) (V (finRotate 4 i) - lift 0 h) ''
      {s : E2 | s k = 0})) = 0 := by
  rw [measure_tri, vol_hyper, mul_zero]

lemma inter_sub (h : ℝ) (i j : Fin 4) (hij : i ≠ j) : T h i ∩ T h j ⊆
    ((fun y => y + lift 0 h) '' (L (V i - lift 0 h) (V (finRotate 4 i) - lift 0 h) ''
      {s : E2 | s 0 = 0})) ∪ ((fun y => y + lift 0 h) ''
      (L (V i - lift 0 h) (V (finRotate 4 i) - lift 0 h) '' {s : E2 | s 1 = 0})) := by
  rw [T_eq, T_eq]
  rintro p ⟨⟨_, ⟨s, hs, rfl⟩, rfl⟩, ⟨_, ⟨t, ht, rfl⟩, hpt⟩⟩
  have hs' := Δ_nonneg s hs
  have ht' := Δ_nonneg t ht
  have e0 := congrArg (fun q : E3 => q 0) hpt
  have e1 := congrArg (fun q : E3 => q 1) hpt
  obtain ⟨h0, h1, h2, h3⟩ := Vval
  suffices s 0 = 0 ∨ s 1 = 0 by
    rcases this with hz | hz
    · exact Or.inl ⟨_, ⟨s, hz, rfl⟩, rfl⟩
    · exact Or.inr ⟨_, ⟨s, hz, rfl⟩, rfl⟩
  simp only [L_apply, hR, lift_zero] at e0 e1
  obtain ⟨s0, s1⟩ := hs'
  obtain ⟨t0, t1⟩ := ht'
  fin_cases i <;> fin_cases j <;> simp [h0, h1, h2, h3] at e0 e1 hij ⊢ <;>
    first | (left; linarith) | (right; linarith)

lemma area_eq (h : ℝ) : fanArea 4 v u 0 h = ∑ i, ENNReal.ofReal (N i h) * volume Δ := by
  have hU : fanGraph 4 v u 0 h = ⋃ i, T h i := rfl
  rw [fanArea, hU, measure_iUnion₀, tsum_fintype]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [T_eq, measure_tri, N]
  · intro i j hij
    show μHE[2] (T h i ∩ T h j) = 0
    exact measure_mono_null (inter_sub h i j hij)
      (measure_union_null (null_piece h i 0) (null_piece h i 1))
  · intro i
    exact ((Set.toFinite ({lift 0 h, V i, V (finRotate 4 i)} : Set E3)).isCompact_convexHull (𝕜 := ℝ)
      ).isClosed.measurableSet.nullMeasurableSet

lemma N_le (i : Fin 4) (h : ℝ) : N i (-8/5) ≤ N i h := by
  have a1 := normDet_val i (-8/5)
  have a2 := normDet_val i h
  have p1 : 0 ≤ N i (-8/5) := LinearMap.normDet_nonneg _
  have p2 : 0 ≤ N i h := LinearMap.normDet_nonneg _
  rw [← N] at a1 a2
  nlinarith [sq_nonneg (h + 8/5)]

lemma area_min (h : ℝ) : fanArea 4 v u 0 (-8/5) ≤ fanArea 4 v u 0 h := by
  rw [area_eq, area_eq]
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (N_le i h)) (by simp))


lemma convex_v : IsConvexPolygon 4 v := by
  intro i j h1 h2
  rw [hR] at h2
  fin_cases i <;> fin_cases j <;> simp [orient, v] at h1 h2 ⊢ <;> norm_num

lemma interior_v : (0 : E2) ∈ interior (convexHull ℝ (Set.range v)) := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨1, one_pos, fun p hp => ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hp
  have ha : |p 0| < 1 := lt_of_le_of_lt (PiLp.norm_apply_le p 0) hp
  have hb : |p 1| < 1 := lt_of_le_of_lt (PiLp.norm_apply_le p 1) hp
  set a := p 0
  set b := p 1
  have a1 := neg_abs_le a
  have a2 := le_abs_self a
  have b1 := neg_abs_le b
  have b2 := le_abs_self b
  set w : ℝ := 1 - |a| / 3 - |b| / 6 with hw
  let wt : Fin 4 → ℝ := ![(|a| + a) / 6 + w / 4, (|b| + b) / 12 + w / 4,
    (|a| - a) / 6 + w / 4, (|b| - b) / 12 + w / 4]
  have hp : p = ∑ i, wt i • v i := by
    ext k
    fin_cases k <;> simp [Fin.sum_univ_four, wt, v, a, b] <;> ring
  rw [hp]
  apply (convex_convexHull ℝ _).sum_mem
  · intro i _
    fin_cases i <;> simp [wt] <;> linarith [abs_nonneg a, abs_nonneg b]
  · simp [Fin.sum_univ_four, wt, w]; ring
  · intro i _
    exact subset_convexHull ℝ _ (Set.mem_range_self i)

lemma noncop : ¬ Coplanar ℝ (Set.range fun i => lift (v i) (u i)) := by
  intro hc
  rw [coplanar_iff_finrank_le_two] at hc
  obtain ⟨h0, h1, h2, h3⟩ := Vval
  have hmem : ∀ k : Fin 3, ![V 1 -ᵥ V 0, V 2 -ᵥ V 0, V 3 -ᵥ V 0] k ∈
      vectorSpan ℝ (Set.range fun i => lift (v i) (u i)) := by
    intro k
    fin_cases k <;> exact vsub_mem_vectorSpan ℝ (Set.mem_range_self _) (Set.mem_range_self _)
  let w : Fin 3 → vectorSpan ℝ (Set.range fun i => lift (v i) (u i)) := fun k => ⟨_, hmem k⟩
  have hli : LinearIndependent ℝ w := by
    apply LinearIndependent.of_comp (vectorSpan ℝ _).subtype
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have e0 := congrArg (fun q : E3 => q 0) hg
    have e1 := congrArg (fun q : E3 => q 1) hg
    have e2 := congrArg (fun q : E3 => q 2) hg
    simp [Fin.sum_univ_three, w, h0, h1, h2, h3] at e0 e1 e2
    intro k
    fin_cases k <;> simp <;> linarith
  have := hli.fintype_card_le_finrank
  simp at this
  omega

lemma cs (a b c p0 p1 p2 r : ℝ) (hr : 0 < r) (hr2 : r ^ 2 = p0 ^ 2 + p1 ^ 2 + p2 ^ 2) :
    (r ^ 2 - (a * p0 + b * p1 + c * p2)) / r ≤
      Real.sqrt ((a - p0) ^ 2 + (b - p1) ^ 2 + (c - p2) ^ 2) := by
  apply le_trans (le_abs_self _) (Real.abs_le_sqrt _)
  rw [div_pow, div_le_iff₀ (by positivity), hr2]
  nlinarith [sq_nonneg ((a - p0) * p1 - (b - p1) * p0), sq_nonneg ((a - p0) * p2 - (c - p2) * p0),
    sq_nonneg ((b - p1) * p2 - (c - p2) * p1)]

lemma dist_coord (q : E3) (i : Fin 4) : dist q (lift (v i) (u i)) =
    Real.sqrt ((q 0 - V i 0) ^ 2 + (q 1 - V i 1) ^ 2 + (q 2 - V i 2) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp only [Real.dist_eq, sq_abs]
  rfl


lemma Vc : V 0 0 = 3 ∧ V 0 1 = 0 ∧ V 0 2 = -4 ∧ V 1 0 = 0 ∧ V 1 1 = 6 ∧ V 1 2 = 8 ∧
    V 2 0 = -3 ∧ V 2 1 = 0 ∧ V 2 2 = -4 ∧ V 3 0 = 0 ∧ V 3 1 = -6 ∧ V 3 2 = 8 := by
  obtain ⟨h0, h1, h2, h3⟩ := Vval
  simp [h0, h1, h2, h3]

lemma bound (q : E3) (i : Fin 4) (r : ℝ) (hr : 0 < r)
    (hr2 : r ^ 2 = V i 0 ^ 2 + V i 1 ^ 2 + V i 2 ^ 2) :
    (r ^ 2 - (q 0 * V i 0 + q 1 * V i 1 + q 2 * V i 2)) / r ≤ dist q (lift (v i) (u i)) := by
  rw [dist_coord]
  exact cs _ _ _ _ _ _ r hr hr2

lemma dist0 (h : ℝ) (i : Fin 4) : dist (lift 0 h) (lift (v i) (u i)) =
    Real.sqrt (V i 0 ^ 2 + V i 1 ^ 2 + (h - V i 2) ^ 2) := by
  rw [dist_coord, lift_zero]
  congr 1
  simp

lemma s25 : Real.sqrt 25 = 5 := by
  rw [show (25 : ℝ) = 5 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)

lemma s100 : Real.sqrt 100 = 10 := by
  rw [show (100 : ℝ) = 10 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)

lemma at0 : ∑ i, dist (lift 0 0) (lift (v i) (u i)) = 30 := by
  obtain ⟨a00, a01, a02, a10, a11, a12, a20, a21, a22, a30, a31, a32⟩ := Vc
  rw [Fin.sum_univ_four]
  simp only [dist0, a00, a01, a02, a10, a11, a12, a20, a21, a22, a30, a31, a32]
  norm_num [s25, s100]

lemma med0 : IsGeometricMedian (fun i => lift (v i) (u i)) (lift 0 0) := by
  intro q
  rw [at0]
  obtain ⟨a00, a01, a02, a10, a11, a12, a20, a21, a22, a30, a31, a32⟩ := Vc
  have B0 := bound q 0 5 (by norm_num) (by rw [a00, a01, a02]; norm_num)
  have B1 := bound q 1 10 (by norm_num) (by rw [a10, a11, a12]; norm_num)
  have B2 := bound q 2 5 (by norm_num) (by rw [a20, a21, a22]; norm_num)
  have B3 := bound q 3 10 (by norm_num) (by rw [a30, a31, a32]; norm_num)
  rw [a00, a01, a02] at B0
  rw [a10, a11, a12] at B1
  rw [a20, a21, a22] at B2
  rw [a30, a31, a32] at B3
  rw [Fin.sum_univ_four]
  linarith

lemma notmed : ¬ IsGeometricMedian (fun i => lift (v i) (u i)) (lift 0 (-8/5)) := by
  intro hm
  have H := hm (lift 0 0)
  rw [at0, Fin.sum_univ_four] at H
  simp only [dist0] at H
  obtain ⟨a00, a01, a02, a10, a11, a12, a20, a21, a22, a30, a31, a32⟩ := Vc
  rw [a00, a01, a02, a10, a11, a12, a20, a21, a22, a30, a31, a32] at H
  have l0 : (3.8 : ℝ) < Real.sqrt (3 ^ 2 + 0 ^ 2 + (-8/5 - -4) ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have l1 : (11.3 : ℝ) < Real.sqrt (0 ^ 2 + 6 ^ 2 + (-8/5 - 8) ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have l2 : (3.8 : ℝ) < Real.sqrt ((-3) ^ 2 + 0 ^ 2 + (-8/5 - -4) ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have l3 : (11.3 : ℝ) < Real.sqrt (0 ^ 2 + (-6) ^ 2 + (-8/5 - 8) ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

end W261b

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_215848.main) := by
  intro H
  exact W261b.notmed (H 4 W261b.v W261b.u 0 (by norm_num) W261b.convex_v W261b.interior_v
    W261b.noncop ⟨0, W261b.med0⟩ (-8/5) W261b.area_min)

