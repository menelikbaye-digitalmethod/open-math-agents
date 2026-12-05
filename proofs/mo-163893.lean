import OMAStatements.S_mo_163893

/-! Sharp triangle packing in the unit disk. The statement is the project’s accepted formalization of MathOverflow 163893 by @strickvl. The construction proves both attainability and the upper bound for every positive number of triangles. -/

-- TwoSeparation
section
namespace FelixDisk
open Set OMA.S_mo_163893

/-- Nonzero coordinate determinant implies full-dimensional convex hull. -/
theorem triangle_interior_nonempty {v : Fin 3 → Point} (hv : triangleArea v ≠ 0) :
    (interior (convexHull ℝ (range v))).Nonempty := by
  apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
  let D := (v 1 0-v 0 0)*(v 2 1-v 0 1) - (v 1 1-v 0 1)*(v 2 0-v 0 0)
  have hD : D ≠ 0 := by
    intro he
    apply hv
    change |D| / 2 = 0
    simp [he]
  let S := affineSpan ℝ (range v)
  have hV (i : Fin 3) : v i ∈ S := subset_affineSpan ℝ _ (mem_range_self i)
  apply top_unique
  intro x _
  let a := ((x 0-v 0 0)*(v 2 1-v 0 1)-(x 1-v 0 1)*(v 2 0-v 0 0))/D
  let b := ((v 1 0-v 0 0)*(x 1-v 0 1)-(v 1 1-v 0 1)*(x 0-v 0 0))/D
  have hg := S.smul_vsub_vadd_mem a (hV 1) (hV 0)
    (S.smul_vsub_vadd_mem b (hV 2) (hV 0) (hV 0))
  change a • (v 1-v 0) + (b • (v 2-v 0) + v 0) ∈ S at hg
  suffices he : a • (v 1-v 0) + (b • (v 2-v 0) + v 0) = x by simpa only [he] using hg
  ext i
  change a*(v 1 i-v 0 i) + (b*(v 2 i-v 0 i)+v 0 i) = x i
  fin_cases i <;> unfold a b <;> field_simp [hD] <;> dsimp [D] <;> ring

private theorem coordinates_of_functional (f : StrongDual ℝ Point) :
    ∃ a b : ℝ, ∀ p : Point, f p = a*p 0 + b*p 1 := by
  let x : Point := !₂[1,0]
  let y : Point := !₂[0,1]
  refine ⟨f x,f y,fun p => ?_⟩
  have he : p 0 • x + p 1 • y = p := by
    ext i
    change p 0 * x i + p 1 * y i = p i
    fin_cases i <;> simp [x,y]
  calc
    f p = f (p 0 • x+p 1 • y) := congrArg f he.symm
    _ = _ := by simp [mul_comm]

theorem two_separation {v w : Fin 3 → Point} (hv : triangleArea v ≠ 0)
    (hw : triangleArea w ≠ 0) (hd : Disjoint (interior (convexHull ℝ (range v)))
      (interior (convexHull ℝ (range w)))) :
    ∃ nx ny c : ℝ, nx^2 + ny^2 = 1 ∧
      (∀ i, nx*(v i 0)+ny*(v i 1) ≤ c) ∧ ∀ i, c ≤ nx*(w i 0)+ny*(w i 1) := by
  let T := convexHull ℝ (range w)
  have hV := triangle_interior_nonempty hv
  have hW := triangle_interior_nonempty hw
  have hc : Convex ℝ T := convex_convexHull _ _
  obtain ⟨f,c,hf,h1,h2⟩ := geometric_hahn_banach_of_nonempty_interior
    (convex_convexHull ℝ (range v)) hc.interior hd hV hW
  have hcl : closure (interior T) ⊆ f ⁻¹' Ici c :=
    closure_minimal (fun x hx => h2 x hx) (isClosed_Ici.preimage f.continuous)
  rw [hc.closure_interior_eq_closure_of_nonempty_interior hW] at hcl
  obtain ⟨a,b,hab⟩ := coordinates_of_functional f
  have hpos : 0 < a^2+b^2 := by
    by_contra! h
    have ha : a=0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b=0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    apply hf
    ext x
    simp [hab,ha,hb]
  let r := Real.sqrt (a^2+b^2)
  have hr : 0 < r := Real.sqrt_pos.mpr hpos
  have hr2 : r^2 = a^2+b^2 := Real.sq_sqrt hpos.le
  refine ⟨a/r,b/r,c/r, ?_, ?_, ?_⟩
  · rw [div_pow, div_pow, ← add_div, ← hr2, div_self (by positivity)]
  · intro i
    have H := h1 (v i) (subset_convexHull ℝ _ (mem_range_self i))
    rw [hab] at H
    calc
      a/r * v i 0 + b/r * v i 1 = (a*v i 0 + b*v i 1)/r := by ring
      _ ≤ c/r := div_le_div_of_nonneg_right H hr.le
  · intro i
    have H : c ≤ f (w i) := hcl (subset_closure (subset_convexHull ℝ _ (mem_range_self i)))
    rw [hab] at H
    calc
      c/r ≤ (a*w i 0 + b*w i 1)/r := div_le_div_of_nonneg_right H hr.le
      _ = _ := by ring

end FelixDisk
end

-- Prep
section
namespace FelixDisk
open Set OMA.S_mo_163893

noncomputable def triangleCentroid (v : Fin 3 → Point) : Point :=
  Finset.univ.centroid ℝ v

noncomputable def shrinkTriangle (t : ℝ) (v : Fin 3 → Point) (j : Fin 3) : Point :=
  (1-t) • triangleCentroid v + t • v j

theorem triangleCentroid_mem_interior {v : Fin 3 → Point} (hv : triangleArea v ≠ 0) :
    triangleCentroid v ∈ interior (convexHull ℝ (range v)) := by
  have H := interior_convexHull_nonempty_iff_affineSpan_eq_top.mp (triangle_interior_nonempty hv)
  have hi : AffineIndependent ℝ v := by
    apply (affineIndependent_iff_finrank_vectorSpan_eq ℝ v (show Fintype.card (Fin 3) = 2+1 by decide)).2
    rw [← direction_affineSpan, H, AffineSubspace.direction_top]
    simp [Point]
  let b : AffineBasis (Fin 3) ℝ Point := ⟨v,hi,H⟩
  exact b.centroid_mem_interior_convexHull

theorem shrink_hull_subset_interior {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1)
    {v : Fin 3 → Point} (hv : triangleArea v ≠ 0) :
    convexHull ℝ (range (shrinkTriangle t v)) ⊆ interior (convexHull ℝ (range v)) := by
  apply convexHull_min _ (convex_convexHull ℝ (range v)).interior
  rintro _ ⟨j,rfl⟩
  exact (convex_convexHull ℝ (range v)).combo_interior_self_mem_interior
    (triangleCentroid_mem_interior hv) (subset_convexHull ℝ _ (mem_range_self j))
    (sub_pos.mpr ht1) ht (sub_add_cancel 1 t)

theorem shrink_hull_subset_disk {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1)
    {v : Fin 3 → Point} (hv : triangleArea v ≠ 0) (hb : ∀ j, ‖v j‖ ≤ 1) :
    convexHull ℝ (range (shrinkTriangle t v)) ⊆ Metric.ball 0 1 := by
  have hcl : convexHull ℝ (range v) ⊆ Metric.closedBall 0 1 := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨j,rfl⟩
    simpa only [Metric.mem_closedBall, dist_zero_right] using hb j
  exact (shrink_hull_subset_interior ht ht1 hv).trans (by
    simpa only [interior_closedBall (0 : Point) one_ne_zero] using interior_mono hcl)

theorem area_shrinkTriangle (t : ℝ) (v : Fin 3 → Point) :
    triangleArea (shrinkTriangle t v) = t^2 * triangleArea v := by
  have hd (j k : Fin 3) (u : Fin 2) :
      shrinkTriangle t v j u - shrinkTriangle t v k u = t*(v j u - v k u) := by
    change ((1-t)*triangleCentroid v u+t*v j u) - ((1-t)*triangleCentroid v u+t*v k u) = _
    ring
  simp only [triangleArea, hd]
  rw [show t*(v 1 0-v 0 0)*(t*(v 2 1-v 0 1)) - t*(v 1 1-v 0 1)*(t*(v 2 0-v 0 0)) =
      t^2*((v 1 0-v 0 0)*(v 2 1-v 0 1) - (v 1 1-v 0 1)*(v 2 0-v 0 0)) by ring,
      abs_mul, abs_of_nonneg (sq_nonneg _)]
  ring

/-- Discard zero-area slots and shrink the remaining triangles. The closed triangles
are compact, pairwise disjoint and lie in the open disk. -/
theorem prepare_packing {N : ℕ} {a t : ℝ} (ha : a ∈ packingAreas N)
    (ht : 0 < t) (ht1 : t < 1) :
    ∃ (s : Finset (Fin N)) (w : Fin N → Fin 3 → Point),
      (∀ i ∈ s, 0 < triangleArea (w i)) ∧
      (∀ i ∈ s, IsCompact (convexHull ℝ (range (w i))) ∧
        convexHull ℝ (range (w i)) ⊆ Metric.ball 0 1) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j →
        Disjoint (convexHull ℝ (range (w i))) (convexHull ℝ (range (w j)))) ∧
      ∑ i ∈ s, triangleArea (w i) = t^2 * a := by
  classical
  obtain ⟨v,hb,hd,rfl⟩ := ha
  let s := Finset.univ.filter (fun i => triangleArea (v i) ≠ 0)
  have hs {i : Fin N} : i ∈ s ↔ triangleArea (v i) ≠ 0 := by simp [s]
  refine ⟨s,fun i => shrinkTriangle t (v i),?_,?_,?_,?_⟩
  · intro i hi
    rw [area_shrinkTriangle]
    exact mul_pos (sq_pos_of_pos ht) (lt_of_le_of_ne (by unfold triangleArea; positivity) (hs.mp hi).symm)
  · intro i hi
    exact ⟨(finite_range _).isCompact_convexHull ℝ, shrink_hull_subset_disk ht.le ht1 (hs.mp hi) (hb i)⟩
  · intro i hi j hj hij
    exact (hd i j hij).mono (shrink_hull_subset_interior ht.le ht1 (hs.mp hi))
      (shrink_hull_subset_interior ht.le ht1 (hs.mp hj))
  · simp only [area_shrinkTriangle, ← Finset.mul_sum]
    congr 1
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    simpa [hs] using hi

end FelixDisk
end

-- Polygon
section
namespace FelixDisk
open Real Finset Set OMA.S_mo_163893

/-- Area of the regular unit-circumradius polygon with `n` sides. -/
noncomputable def regularArea (n : ℕ) : ℝ := n / 2 * sin (2 * π / n)

private theorem tangent_sin {u x : ℝ} (hu : u ∈ Set.Icc 0 π) (hx : x ∈ Set.Icc 0 π) :
    sin x ≤ sin u + cos u * (x-u) := by
  rcases lt_trichotomy x u with h|rfl|h
  · have ht := strictConcaveOn_sin_Icc.concaveOn.le_slope_of_hasDerivAt hx hu h (hasDerivAt_sin u)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at ht
    linarith
  · simp
  · have ht := strictConcaveOn_sin_Icc.concaveOn.slope_le_of_hasDerivAt hu hx h (hasDerivAt_sin u)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at ht
    linarith

/-- Adding sides can only increase the regular polygon's area. -/
theorem regularArea_mono {n m : ℕ} (hn : 2 ≤ n) (hnm : n ≤ m) :
    regularArea n ≤ regularArea m := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (n:ℝ) ≤ m := by exact_mod_cast hnm
  have hn0 : (0:ℝ)<n := by linarith
  have hm0 : (0:ℝ) < m := by linarith
  let t : ℝ := n/m
  have ht : 0 ≤ t := div_nonneg hn0.le hm0.le
  have ht1 : t ≤ 1 := (div_le_one hm0).mpr hm'
  have harg : 2*π/(n:ℝ) ∈ Set.Icc 0 π :=
    ⟨by positivity, (div_le_iff₀ hn0).mpr (by nlinarith [mul_le_mul_of_nonneg_left hn' pi_pos.le])⟩
  have h := strictConcaveOn_sin_Icc.concaveOn.2
    (show (0:ℝ)∈Set.Icc 0 π from ⟨le_rfl,pi_pos.le⟩) harg (sub_nonneg.mpr ht1) ht
    (show 1-t+t=1 by ring)
  simp only [smul_eq_mul, sin_zero, mul_zero, zero_add] at h
  have he : t*(2*π/(n:ℝ))=2*π/(m:ℝ) := by dsimp [t]; field_simp
  rw [he] at h
  have hm := mul_le_mul_of_nonneg_left h hm0.le
  have hn1 : (m:ℝ)*t=n := by dsimp [t]; field_simp
  rw [← mul_assoc,hn1] at hm
  unfold regularArea
  linarith

private theorem triangle_min : 2 ≤ 2*regularArea 3 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hp := Real.sqrt_nonneg (3:ℝ)
  norm_num [regularArea, show 2*π/3=π-π/3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  nlinarith

private theorem square_value : 2*regularArea 4 = 4 := by
  norm_num [regularArea, show 2*π/4=π/2 by ring, Real.sin_pi_div_two]

/-- The sine bound remains true with arbitrary radial weights between zero and one.
This includes a reflex gap in the cyclic ordering of the rays. -/
theorem weighted_gaps {n : ℕ} (hn : 3 ≤ n) (g w : Fin n → ℝ)
    (hg : ∀ i, 0 ≤ g i) (hw : ∀ i, w i ∈ Set.Icc 0 1) (hs : ∑ i, g i = 2*π) :
    |∑ i, w i * sin (g i)| ≤ 2 * regularArea n := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  let u : ℝ := 2*π/n
  have hu : u ∈ Set.Icc 0 π :=
    ⟨by dsimp [u]; positivity, (div_le_iff₀ hn0).mpr (by
      have hh : (2:ℝ) ≤ n := by exact_mod_cast (show 2≤n by omega)
      nlinarith [mul_le_mul_of_nonneg_left hh pi_pos.le])⟩
  have reg : 2 * regularArea n = n * sin u := by unfold regularArea u; ring
  have minreg : 2 ≤ 2*regularArea n := by linarith [regularArea_mono (n:=3) (by decide) hn, triangle_min]
  apply abs_le.mpr
  constructor
  · have low (i : Fin n) : -(g i/π) ≤ w i * sin (g i) := by
      by_cases hi : g i ≤ π
      · have h := Real.sin_nonneg_of_nonneg_of_le_pi (hg i) hi
        exact le_trans (neg_nonpos_of_nonneg (div_nonneg (hg i) pi_pos.le)) (mul_nonneg (hw i).1 h)
      · have h : -1 ≤ w i*sin (g i) := by
          nlinarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_sin (g i)) (hw i).1, (hw i).2]
        have hdiv : 1 ≤ g i/π := (one_le_div pi_pos).mpr (le_of_not_ge hi)
        linarith
    have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => low i)
    rw [Finset.sum_neg_distrib, ← Finset.sum_div, hs] at hsum
    have hpi : 2*π/π=2 := by field_simp
    linarith
  · by_cases hsmall : ∀ i, g i ≤ π
    · have hterm (i : Fin n) : w i * sin (g i) ≤ sin u + cos u*(g i-u) :=
        (mul_le_of_le_one_left (Real.sin_nonneg_of_nonneg_of_le_pi (hg i) (hsmall i))
          (hw i).2).trans (tangent_sin hu ⟨hg i,hsmall i⟩)
      have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hterm i)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hs] at hsum
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      have heu : (n:ℝ)*u=2*π := by dsimp [u]; field_simp
      simpa [heu, reg] using hsum
    · push Not at hsmall
      obtain ⟨i,hi⟩ := hsmall
      have all_le (j : Fin n) : g j ≤ 2*π := by
        rw [← hs]
        exact Finset.single_le_sum (fun k _ => hg k) (Finset.mem_univ j)
      have hsin : sin (g i) ≤ 0 := by
        have hh := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hi.le)
          (show g i-π≤π by linarith [all_le i])
        rwa [Real.sin_sub_pi, neg_nonneg] at hh
      have hterm : w i*sin (g i) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hw i).1 hsin
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      by_cases h3 : n=3
      · have H := Finset.sum_le_sum (s:=Finset.univ.erase i) (fun j _ =>
            (mul_le_mul_of_nonneg_left (Real.sin_le_one (g j)) (hw j).1).trans (by simpa using (hw j).2))
        simp [h3] at H
        have Htotal := Finset.sum_erase_add Finset.univ (fun k => w k*sin (g k)) (Finset.mem_univ i)
        linarith
      · have H := Finset.sum_le_sum (s:=Finset.univ.erase i) (fun j _ => show w j*sin (g j) ≤ g j by
          by_cases hj : 0 ≤ sin (g j)
          · exact (mul_le_of_le_one_left hj (hw j).2).trans (Real.sin_le (hg j))
          · exact (mul_nonpos_of_nonneg_of_nonpos (hw j).1 (le_of_not_ge hj)).trans (hg j))
        have S := Finset.sum_erase_add Finset.univ g (Finset.mem_univ i)
        rw [hs] at S
        have hp := regularArea_mono (n:=4) (by decide) (show 4≤n by omega)
        linarith [square_value, Real.pi_lt_four]

end FelixDisk
end

-- PolygonGeometry
section
namespace FelixDisk
open Real OMA.S_mo_163893

/-- A shoelace sum on a path. For a polygon the last point repeats the first. -/
noncomputable def signedPolygonArea {n : ℕ} (p : Fin (n+1) → Point) : ℝ :=
  (∑ i : Fin n, (p i.castSucc 0 * p i.succ 1 - p i.castSucc 1 * p i.succ 0))/2

/-- Polar coordinates in the Euclidean plane of the original packing question. -/
noncomputable def polarPoint (r a : ℝ) : Point := !₂[r*cos a, r*sin a]

private theorem det_polar (r s a b : ℝ) :
    polarPoint r a 0 * polarPoint s b 1 - polarPoint r a 1 * polarPoint s b 0 =
    (r*s)*sin (b-a) := by
  change r*cos a*(s*sin b) - r*sin a*(s*cos b) = _
  rw [sin_sub]
  ring

/-- A single increasing angular turn bounds the area, even with radii below one. -/
theorem area_of_angular_turn {n : ℕ} (hn : 3 ≤ n)
    (r a : Fin (n+1) → ℝ) (hr : ∀ i, r i ∈ Set.Icc 0 1)
    (ha : Monotone a) (hclose : a (Fin.last n) = a 0 + 2*π) :
    |signedPolygonArea (fun i => polarPoint (r i) (a i))| ≤ regularArea n := by
  let g := fun i : Fin n => a i.succ - a i.castSucc
  let w := fun i : Fin n => r i.castSucc * r i.succ
  have hg (i : Fin n) : 0 ≤ g i := sub_nonneg.mpr (ha Fin.castSucc_lt_succ.le)
  have hw (i : Fin n) : w i ∈ Set.Icc 0 1 :=
    ⟨mul_nonneg (hr _).1 (hr _).1, mul_le_one₀ (hr _).2 (hr _).1 (hr _).2⟩
  have hsum : ∑ i, g i = 2*π := by
    unfold g
    rw [Finset.sum_sub_distrib]
    linarith [Fin.sum_univ_succ a, Fin.sum_univ_castSucc a, hclose]
  have h := weighted_gaps hn g w hg hw hsum
  unfold signedPolygonArea
  simp only [det_polar, abs_div, abs_of_pos (show (0:ℝ)<2 by norm_num)]
  exact (div_le_iff₀ (by norm_num)).mpr (by simpa [w,g,mul_comm] using h)

private noncomputable def asComplex (p : Point) : ℂ := ⟨p 0, p 1⟩

private theorem norm_asComplex (p : Point) : ‖asComplex p‖ = ‖p‖ := by
  rw [Complex.norm_def, Complex.normSq_apply, EuclideanSpace.norm_eq]
  simp [asComplex, Fin.sum_univ_two, pow_two]

noncomputable def pointAngle (p : Point) : ℝ := (asComplex p).arg

theorem polar_recover (p : Point) : polarPoint ‖p‖ (pointAngle p) = p := by
  ext i
  fin_cases i
  · change ‖p‖ * cos (asComplex p).arg = (asComplex p).re
    rw [← norm_asComplex, Complex.norm_mul_cos_arg]
  · change ‖p‖ * sin (asComplex p).arg = (asComplex p).im
    rw [← norm_asComplex, Complex.norm_mul_sin_arg]

private theorem polar_periodic (r a : ℝ) : polarPoint r (a+2*π) = polarPoint r a := by
  ext i
  fin_cases i <;> simp [polarPoint, Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- Close a path of vertices by appending its first vertex. -/
noncomputable def closeVertices {n : ℕ} [NeZero n] (p : Fin n → Point) : Fin (n+1) → Point :=
  Fin.snoc p (p 0)

/-- Points of the disk listed in nondecreasing polar angle, including repeated angles
and configurations contained in a semicircle, satisfy the regular polygon bound. -/
theorem area_ordered_disk {n : ℕ} [NeZero n] (hn : 3 ≤ n) (p : Fin n → Point)
    (hp : ∀ i, ‖p i‖ ≤ 1) (ho : Monotone (pointAngle ∘ p)) :
    |signedPolygonArea (closeVertices p)| ≤ regularArea n := by
  let a : Fin (n+1) → ℝ := Fin.snoc (pointAngle ∘ p) (pointAngle (p 0) + 2*π)
  let r : Fin (n+1) → ℝ := Fin.snoc (fun i => ‖p i‖) ‖p 0‖
  have hr (i : Fin (n+1)) : r i ∈ Set.Icc 0 1 := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [r] using And.intro (norm_nonneg (p 0)) (hp 0)
    · simpa [r] using And.intro (norm_nonneg (p j)) (hp j)
  have ha : Monotone a := by
    intro i j hij
    revert hij
    refine Fin.lastCases ?_ (fun k => ?_) j
    · refine Fin.lastCases ?_ (fun k => ?_) i
      · intro _
        exact le_rfl
      · intro _
        simp only [a,Fin.snoc_castSucc,Fin.snoc_last,Function.comp_apply,pointAngle]
        linarith [Complex.arg_le_pi (asComplex (p k)), Complex.neg_pi_lt_arg (asComplex (p 0))]
    · refine Fin.lastCases ?_ (fun l => ?_) i
      · intro h
        exact False.elim ((Fin.castSucc_lt_last k).not_ge h)
      · intro h
        simp only [a,Fin.snoc_castSucc]
        exact ho (Fin.castSucc_le_castSucc_iff.mp h)
  have ha0 : a 0 = pointAngle (p 0) := by
    have he : (0:Fin (n+1)) = (0:Fin n).castSucc := Fin.ext rfl
    rw [he]
    simp [a]
  have hclose : a (Fin.last n) = a 0+2*π := by simp [a,ha0]
  have he : closeVertices p = fun i => polarPoint (r i) (a i) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [closeVertices, a, r, polar_periodic, polar_recover]
    · simp [closeVertices, a, r, polar_recover]
  rw [he]
  exact area_of_angular_turn hn r a hr ha hclose

/-- Polar-angle sorting produces the usual counterclockwise cyclic ordering on the
unit circle, and a radial ordering for arbitrary disk points. -/
noncomputable def angleSort {n : ℕ} (p : Fin n → Point) : Equiv.Perm (Fin n) :=
  Tuple.sort (pointAngle ∘ p)

theorem area_sorted_disk {n : ℕ} [NeZero n] (hn : 3 ≤ n) (p : Fin n → Point)
    (hp : ∀ i, ‖p i‖ ≤ 1) :
    |signedPolygonArea (closeVertices (p ∘ angleSort p))| ≤ regularArea n := by
  exact area_ordered_disk hn _ (fun i => hp _) (Tuple.monotone_sort (pointAngle ∘ p))

end FelixDisk
end

-- PrepPolygon
section
namespace FelixDisk
open OMA.S_mo_163893 Set Real Filter Topology

noncomputable def regularVertex (n : ℕ) (j : Fin n) : Point :=
  polarPoint 1 ((j.val : ℝ)*(2*π/n))

noncomputable def regularHull (n : ℕ) : Set Point := convexHull ℝ (range (regularVertex n))

theorem norm_regularVertex {n : ℕ} (j : Fin n) : ‖regularVertex n j‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [regularVertex,polarPoint,Fin.sum_univ_two,sq_abs,Real.cos_sq_add_sin_sq]

theorem regularHull_subset_closedDisk (n : ℕ) :
    regularHull n ⊆ Metric.closedBall (0:Point) 1 := by
  apply convexHull_min _ (convex_closedBall _ _)
  rintro _ ⟨i,rfl⟩
  simpa only [Metric.mem_closedBall,dist_zero_right] using (norm_regularVertex i).le

private theorem nearest_regular_normal (n : ℕ) (hn : 3 ≤ n) (a : ℝ) :
    ∃ i : Fin n, cos (π/n) ≤ cos ((i.val : ℝ)*(2*π/n)-a) := by
  let h : ℝ := 2*π/n
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hh : 0<h := by dsimp [h]; positivity
  let m := round (a/h)
  let i : Fin n := ⟨(m%(n:ℤ)).toNat, by
    have hp : (0:ℤ)<n := by exact_mod_cast (show 0<n by omega)
    have hnneg := Int.emod_nonneg m hp.ne'
    have hlt := Int.emod_lt_of_pos m hp
    omega⟩
  have he : (m:ℝ) = (i.val:ℝ)+(n:ℝ)*((m/(n:ℤ):ℤ):ℝ) := by
    have hnat : (i.val:ℤ) = m % (n:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hn'.ne'))
    exact_mod_cast (show m = (i.val:ℤ)+(n:ℤ)*(m/(n:ℤ)) by rw [hnat,Int.emod_add_mul_ediv])
  have hclose : |(m:ℝ)*h-a| ≤ π/n := by
    have H := mul_le_mul_of_nonneg_right (abs_sub_round (a/h)) hh.le
    change |a/h-(m:ℝ)| *h ≤ 1/2*h at H
    have e : |a/h-(m:ℝ)| *h = |(m:ℝ)*h-a| := by
      calc
        _ = |(a/h-(m:ℝ))*h| := by rw [abs_mul,abs_of_pos hh]
        _ = |a-(m:ℝ)*h| := by rw [sub_mul,div_mul_cancel₀ _ hh.ne']
        _ = _ := abs_sub_comm _ _
    calc _ = |a/h-(m:ℝ)| *h := e.symm
         _ ≤ 1/2*h := H
         _ = _ := by dsimp [h]; ring
  have hbound : π/(n:ℝ) ≤ π := (div_le_self Real.pi_pos.le (by exact_mod_cast (show 1≤n by omega)))
  have H := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hbound hclose
  have hcos : cos |(m:ℝ)*h-a|=cos ((m:ℝ)*h-a) := by
    rcases le_total 0 ((m:ℝ)*h-a) with h0|h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_nonpos h0,cos_neg]
  rw [hcos] at H
  have hperiod : (m:ℝ)*h-a = ((i.val:ℝ)*h-a)+((m/(n:ℤ):ℤ):ℝ)*(2*π) := by
    calc
      (m:ℝ)*h-a = ((i.val:ℝ)+(n:ℝ)*((m/(n:ℤ):ℤ):ℝ))*h-a := by rw [← he]
      _ = _ := by dsimp [h]; field_simp; ring
  rw [hperiod,cos_add_int_mul_two_pi] at H
  exact ⟨i,H⟩

private noncomputable def normalComplex (f : StrongDual ℝ Point) : ℂ :=
  ⟨f !₂[1,0], f !₂[0,1]⟩

private theorem eval_polar_normal (f : StrongDual ℝ Point) (r a : ℝ) :
    f (polarPoint r a) = r*‖normalComplex f‖*cos (a-(normalComplex f).arg) := by
  let z := normalComplex f
  let u : Point := !₂[1,0]
  let v : Point := !₂[0,1]
  have he : polarPoint r a = (r*cos a) • u + (r*sin a) • v := by
    ext i
    change polarPoint r a i = (r*cos a)*u i + (r*sin a)*v i
    fin_cases i <;> simp [polarPoint,u,v]
  rw [he,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,cos_sub]
  change r*cos a*z.re + r*sin a*z.im = r*‖z‖*(cos a*cos z.arg + sin a*sin z.arg)
  rw [← Complex.norm_mul_cos_arg z, ← Complex.norm_mul_sin_arg z]
  ring

/-- The closed apothem ball of the inscribed regular n-gon lies in its convex hull. -/
theorem apothem_ball_subset_regularHull (n : ℕ) (hn : 3 ≤ n) :
    Metric.closedBall 0 (cos (π/n)) ⊆ regularHull n := by
  intro p hp
  by_contra hnmem
  obtain ⟨f,c,hlo,hhi⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (range (regularVertex n))) ((finite_range _).isCompact_convexHull ℝ).isClosed hnmem
  let z := normalComplex f
  obtain ⟨i,hi⟩ := nearest_regular_normal n hn z.arg
  have hvertex := hlo (regularVertex n i) (subset_convexHull ℝ _ (mem_range_self i))
  have hpn : ‖p‖ ≤ cos (π/n) := by simpa using hp
  have he : f p = ‖p‖*‖z‖*cos (pointAngle p-z.arg) := by
    simpa only [polar_recover] using eval_polar_normal f ‖p‖ (pointAngle p)
  rw [regularVertex,eval_polar_normal,one_mul] at hvertex
  exact (not_lt_of_ge (show f p ≤ f (regularVertex n i) from by
    rw [he,regularVertex,eval_polar_normal,one_mul]
    calc
      _ ≤ ‖p‖*‖z‖ := mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (cos_le_one _)
      _ ≤ cos (π/n)*‖z‖ := mul_le_mul_of_nonneg_right hpn (norm_nonneg _)
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hi (norm_nonneg _))) (by
        rw [regularVertex,eval_polar_normal,one_mul]
        exact hvertex.trans hhi)

theorem apothem_tendsto_one : Tendsto (fun n : ℕ => cos (π/n)) atTop (𝓝 1) := by
  simpa only [cos_zero,Function.comp_def] using Real.continuous_cos.continuousAt.tendsto.comp
    (tendsto_const_div_atTop_nhds_zero_nat π)

/-- Every compact subset of the open disk lies strictly inside a single regular
inscribed polygon. The empty set is allowed. -/
theorem exists_regularHull_of_compact {K : Set Point} (hc : IsCompact K)
    (hK : K ⊆ Metric.ball 0 1) :
    ∃ n : ℕ, 3 ≤ n ∧ K ⊆ interior (regularHull n) := by
  rcases K.eq_empty_or_nonempty with he|hne
  · exact ⟨3,le_rfl,he ▸ empty_subset _⟩
  obtain ⟨p,hp,hmax⟩ := hc.exists_isMaxOn hne continuous_norm.continuousOn
  have hlt : ‖p‖ < 1 := by simpa using hK hp
  obtain ⟨n,hn,hr⟩ := ((eventually_ge_atTop 3).and ((tendsto_order.mp apothem_tendsto_one).1 _ hlt)).exists
  refine ⟨n,hn,?_⟩
  have hball : Metric.ball (0:Point) (cos (π/n)) ⊆ interior (regularHull n) :=
    Metric.isOpen_ball.subset_interior_iff.mpr
      (Metric.ball_subset_closedBall.trans (apothem_ball_subset_regularHull n hn))
  apply Subset.trans _ hball
  intro x hx
  simpa using (hmax hx).trans_lt hr

/-- Apply the regular enclosure simultaneously to all compact shrunken triangles. -/
theorem prepare_in_regular_polygon {N : ℕ} {a t : ℝ} (ha : a ∈ packingAreas N)
    (ht : 0 < t) (ht1 : t < 1) :
    ∃ (n : ℕ) (s : Finset (Fin N)) (w : Fin N → Fin 3 → Point), 3 ≤ n ∧
      (∀ i ∈ s, 0 < triangleArea (w i)) ∧
      (∀ i ∈ s, convexHull ℝ (range (w i)) ⊆ interior (regularHull n)) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j →
        Disjoint (convexHull ℝ (range (w i))) (convexHull ℝ (range (w j)))) ∧
      ∑ i ∈ s, triangleArea (w i) = t^2*a := by
  obtain ⟨s,w,hpos,hcompact,hdis,hsum⟩ := prepare_packing ha ht ht1
  let K : Set Point := ⋃ i ∈ s, convexHull ℝ (range (w i))
  have hc : IsCompact K := s.isCompact_biUnion (fun i hi => (hcompact i hi).1)
  have hK : K ⊆ Metric.ball 0 1 := iUnion₂_subset (fun i hi => (hcompact i hi).2)
  obtain ⟨n,hn,hsub⟩ := exists_regularHull_of_compact hc hK
  exact ⟨n,s,w,hn,hpos,fun i hi => (subset_iUnion₂ i hi).trans hsub,hdis,hsum⟩

end FelixDisk
end

-- PrepComplex
section
namespace FelixDisk.Subdivision
open Set Finset Geometry OMA.S_mo_163893
open scoped Classical
noncomputable section

/-- Two geometric simplices may meet only along their common vertices' hull. -/
def Fits (s t : Finset Point) : Prop :=
  convexHull ℝ (s : Set Point) ∩ convexHull ℝ (t : Set Point) ⊆ convexHull ℝ (s ∩ t : Set Point)

abbrev Independent (s : Finset Point) : Prop := AffineIndependent ℝ ((↑) : s → Point)

theorem fits_self (s : Finset Point) : Fits s s := by simp [Fits]
theorem Fits.symm {s t : Finset Point} (h : Fits s t) : Fits t s := by
  simpa only [Fits,Set.inter_comm] using h

/-- A face of either simplex inherits compatibility; this is the gluing step needed
when adjoining a new diagonal or triangle to a straight-line graph. -/
theorem Fits.subfaces {a b s t : Finset Point} (h : Fits a b)
    (ha : Independent a) (hb : Independent b) (hs : s ⊆ a) (ht : t ⊆ b) : Fits s t := by
  intro x hx
  have hAB : x ∈ convexHull ℝ ((a ∩ b : Finset Point) : Set Point) := by
    rw [coe_inter]
    exact h ⟨convexHull_mono (Finset.coe_subset.mpr hs) hx.1,
      convexHull_mono (Finset.coe_subset.mpr ht) hx.2⟩
  have hsAB : x ∈ convexHull ℝ ((s ∩ (a ∩ b) : Finset Point) : Set Point) := by
    rw [coe_inter, ha.convexHull_inter hs Finset.inter_subset_left]
    exact ⟨hx.1,hAB⟩
  have hsb : s ∩ (a ∩ b) ⊆ b := Finset.inter_subset_right.trans Finset.inter_subset_right
  have hst : x ∈ convexHull ℝ ((↑(s ∩ (a ∩ b)) : Set Point) ∩ ↑t) := by
    rw [hb.convexHull_inter hsb ht]
    exact ⟨hsAB,hx.2⟩
  apply convexHull_mono _ hst
  intro y hy
  exact ⟨(Finset.mem_inter.mp hy.1).1,hy.2⟩

def CompatibleFamily (W : Finset Point) (C : Finset (Finset Point)) : Prop :=
  (∀ s ∈ C, s ⊆ W ∧ Independent s) ∧ ∀ s ∈ C, ∀ t ∈ C, Fits s t

private lemma insert_family {W : Finset Point} {C : Finset (Finset Point)} {s : Finset Point}
    (hC : CompatibleFamily W C) (hs : s ⊆ W) (hi : Independent s)
    (hf : ∀ t ∈ C, Fits s t) : CompatibleFamily W (insert s C) := by
  constructor
  · intro t ht
    rcases mem_insert.mp ht with rfl|h
    · exact ⟨hs,hi⟩
    · exact hC.1 _ h
  · intro t ht u hu
    rcases mem_insert.mp ht with hts|htc
    · subst t
      rcases mem_insert.mp hu with hus|huc
      · subst u; exact fits_self _
      · exact hf _ huc
    · rcases mem_insert.mp hu with hus|huc
      · subst u; exact (hf _ htc).symm
      · exact hC.2 _ htc _ huc

/-- A saturated finite geometric simplicial complex on a prescribed vertex cloud.
Every compatible nonempty simplex whose vertices belong to the cloud is already a face. -/
theorem maximal_geometric_complex (W : Finset Point) (seed : Finset (Finset Point))
    (hseed : CompatibleFamily W seed) :
    ∃ (K : SimplicialComplex ℝ Point), K.faces.Finite ∧
      (∀ s ∈ seed, s.Nonempty → s ∈ K.faces) ∧
      (∀ s ∈ K.faces, s ⊆ W) ∧
      ∀ s : Finset Point, s.Nonempty → s ⊆ W → Independent s →
        (∀ t ∈ K.faces, Fits s t) → s ∈ K.faces := by
  classical
  let good := W.powerset.powerset.filter (fun C => seed ⊆ C ∧ CompatibleFamily W C)
  have hmem {C : Finset (Finset Point)} : C ∈ good ↔ seed ⊆ C ∧ CompatibleFamily W C := by
    simp only [good,mem_filter,Finset.mem_powerset]
    exact ⟨fun h => h.2,fun h => ⟨fun s hs => Finset.mem_powerset.mpr (h.2.1 _ hs).1,h⟩⟩
  obtain ⟨C,hCg,hmax⟩ := good.exists_max_image Finset.card ⟨seed,hmem.mpr ⟨Finset.Subset.rfl,hseed⟩⟩
  obtain ⟨hseedC,hC⟩ := hmem.mp hCg
  have complete (s : Finset Point) (hs : s ⊆ W) (hi : Independent s)
      (hf : ∀ t ∈ C, Fits s t) : s ∈ C := by
    by_contra hm
    have hgi := hmem.mpr ⟨hseedC.trans (Finset.subset_insert _ _),insert_family hC hs hi hf⟩
    have := hmax (insert s C) hgi
    rw [Finset.card_insert_of_notMem hm] at this
    omega
  have hdown : IsLowerSet (C : Set (Finset Point)) := by
    intro a b hba ha
    apply complete b (hba.trans (hC.1 _ ha).1) ((hC.1 _ ha).2.mono (Finset.coe_subset.mpr hba))
    intro t ht
    exact (hC.2 _ ha _ ht).subfaces (hC.1 _ ha).2 (hC.1 _ ht).2 hba Finset.Subset.rfl
  let K := SimplicialComplex.ofErase (𝕜 := ℝ) (C : Set (Finset Point)) (fun _ h => (hC.1 _ h).2)
    hdown (fun _ ha _ hb => hC.2 _ ha _ hb)
  refine ⟨K,C.finite_toSet.subset (fun _ h => h.1),?_,?_,?_⟩
  · intro s hs hn
    exact ⟨hseedC hs,hn.ne_empty⟩
  · intro s hs
    exact (hC.1 s hs.1).1
  · intro s hn hs hi hf
    refine ⟨complete s hs hi ?_,hn.ne_empty⟩
    intro t ht
    by_cases hm : t=∅
    · simp [hm,Fits]
    · exact hf t ⟨ht,hm⟩

end
end FelixDisk.Subdivision
end

-- PrepMarked
section
namespace FelixDisk.Subdivision
open Set Finset Geometry OMA.S_mo_163893
open scoped Classical
noncomputable section

def triangleVerts (v : Fin 3 → Point) : Finset Point := univ.image v

@[simp] theorem coe_triangleVerts (v : Fin 3 → Point) : (triangleVerts v : Set Point) = range v := by
  simp [triangleVerts]

private theorem triangle_indep {v : Fin 3 → Point} (hv : triangleArea v ≠ 0) :
    Independent (triangleVerts v) := by
  have h := interior_convexHull_nonempty_iff_affineSpan_eq_top.mp (triangle_interior_nonempty hv)
  have hi : AffineIndependent ℝ v := by
    apply (affineIndependent_iff_finrank_vectorSpan_eq ℝ v (show Fintype.card (Fin 3)=2+1 by decide)).2
    rw [← direction_affineSpan, h, AffineSubspace.direction_top]
    simp [Point]
  have he : (↑(triangleVerts v) : Set Point) = range v := coe_triangleVerts v
  change AffineIndependent ℝ (fun p : ↥(↑(triangleVerts v) : Set Point) => (p : Point))
  rw [he]
  exact hi.range

private theorem fit_disjoint {a b : Finset Point}
    (h : Disjoint (convexHull ℝ (a : Set Point)) (convexHull ℝ (b : Set Point))) : Fits a b := by
  unfold Fits
  rw [Set.disjoint_iff_inter_eq_empty.mp h]
  exact empty_subset _

def markedSeed {N : ℕ} (s : Finset (Fin N)) (w : Fin N → Fin 3 → Point) (B : Finset Point) :
    Finset (Finset Point) :=
  s.image (fun i => triangleVerts (w i)) ∪ B.image (fun x => {x})

def vertexCloud {N : ℕ} (s : Finset (Fin N)) (w : Fin N → Fin 3 → Point) (B : Finset Point) :
    Finset Point := (markedSeed s w B).biUnion id

theorem markedSeed_compatible {N : ℕ} (s : Finset (Fin N)) (w : Fin N → Fin 3 → Point)
    (B : Finset Point) (hpos : ∀ i ∈ s, 0 < triangleArea (w i))
    (hdis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      Disjoint (convexHull ℝ (range (w i))) (convexHull ℝ (range (w j))))
    (hfree : ∀ b ∈ B, ∀ i ∈ s, b ∉ convexHull ℝ (range (w i))) :
    CompatibleFamily (vertexCloud s w B) (markedSeed s w B) := by
  have hsingle (b c : Point) : Fits {b} {c} := by
    simpa only [Fits,coe_singleton,convexHull_singleton] using subset_convexHull ℝ ({b} ∩ {c} : Set Point)
  have hmixed (i) (hi : i ∈ s) (b) (hb : b ∈ B) : Fits {b} (triangleVerts (w i)) := by
    apply fit_disjoint
    simpa only [coe_singleton,convexHull_singleton,coe_triangleVerts,Set.disjoint_singleton_left]
      using hfree b hb i hi
  constructor
  · intro t ht
    constructor
    · intro x hx
      exact mem_biUnion.mpr ⟨t,ht,hx⟩
    · rcases mem_union.mp ht with ht|ht
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
        exact triangle_indep (hpos i hi).ne'
      · obtain ⟨b,_,rfl⟩ := mem_image.mp ht
        apply affineIndependent_of_subsingleton 
  · intro t ht u hu
    rcases mem_union.mp ht with ht|ht <;> rcases mem_union.mp hu with hu|hu
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
      by_cases he : i=j
      · subst j; exact fits_self _
      · apply fit_disjoint
        simpa only [coe_triangleVerts] using hdis i hi j hj he
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
      exact (hmixed i hi b hb).symm
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp ht
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
      exact hmixed i hi b hb
    · obtain ⟨b,_,rfl⟩ := mem_image.mp ht
      obtain ⟨c,_,rfl⟩ := mem_image.mp hu
      exact hsingle _ _

def polygonCorners (n : ℕ) : Finset Point := univ.image (regularVertex n)

theorem prepared_complex {N : ℕ} {A t : ℝ} (hA : A ∈ packingAreas N) (ht : 0 < t) (ht1 : t < 1) :
    ∃ (n : ℕ) (s : Finset (Fin N)) (w : Fin N → Fin 3 → Point) (K : SimplicialComplex ℝ Point),
      3 ≤ n ∧ K.faces.Finite ∧
      (∀ i ∈ s, 0 < triangleArea (w i) ∧ triangleVerts (w i) ∈ K.faces ∧
        convexHull ℝ (range (w i)) ⊆ interior (regularHull n)) ∧
      (∀ j : Fin n, regularVertex n j ∈ K.vertices) ∧
      K.vertices = (vertexCloud s w (polygonCorners n) : Set Point) ∧
      (∀ u : Finset Point, u.Nonempty → u ⊆ vertexCloud s w (polygonCorners n) → Independent u →
        (∀ f ∈ K.faces, Fits u f) → u ∈ K.faces) ∧ ∑ i ∈ s, triangleArea (w i) = t^2*A := by
  obtain ⟨n,s,w,hn,hpos,hinc,hdis,hsum⟩ := prepare_in_regular_polygon hA ht ht1
  let B := polygonCorners n
  have hfree (b : Point) (hb : b ∈ B) (i) (hi : i ∈ s) : b ∉ convexHull ℝ (range (w i)) := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    intro hc
    have h := interior_mono (regularHull_subset_closedDisk n) (hinc i hi hc)
    simp [interior_closedBall (0:Point) one_ne_zero,norm_regularVertex] at h
  obtain ⟨K,hfin,hmark,hvertex,hmax⟩ := maximal_geometric_complex
    _ _ (markedSeed_compatible s w B hpos hdis hfree)
  have seed1 (x) (hx : x ∈ vertexCloud s w B) : x ∈ K.vertices := by
    obtain ⟨u,hu,hx⟩ := mem_biUnion.mp hx
    exact K.down_closed (hmark u hu ⟨x,hx⟩) (Finset.singleton_subset_iff.mpr hx) (singleton_nonempty _)
  refine ⟨n,s,w,K,hn,hfin,?_,?_,?_,hmax,hsum⟩
  · intro i hi
    refine ⟨hpos i hi,hmark _ (mem_union_left _ (mem_image_of_mem _ hi)) ?_,hinc i hi⟩
    exact ⟨w i 0,mem_image_of_mem _ (mem_univ 0)⟩
  · intro j
    apply seed1
    exact mem_biUnion.mpr ⟨{regularVertex n j},mem_union_right _
      (mem_image_of_mem _ (mem_image_of_mem _ (mem_univ j))),mem_singleton_self _⟩
  · ext x
    exact ⟨fun hx => hvertex {x} hx (mem_singleton_self _),seed1 x⟩

end
end FelixDisk.Subdivision
end

-- PrepSides
section
namespace FelixDisk.Subdivision
open Set Finset Geometry OMA.S_mo_163893
open scoped Classical
noncomputable section

/-- A point of a planar simplex outside its ordinary interior lies on a face with
at most two vertices. This includes the lower-dimensional simplex cases. -/
theorem simplex_boundary_small {f : Finset Point} (hi : Independent f)
    {x : Point} (hx : x ∈ convexHull ℝ (f:Set Point)) (hn : x ∉ interior (convexHull ℝ (f:Set Point))) :
    ∃ g ⊆ f, g.card ≤ 2 ∧ x ∈ convexHull ℝ (g:Set Point) := by
  by_cases hsmall : f.card ≤ 2
  · exact ⟨f,Finset.Subset.rfl,hsmall,hx⟩
  have hcard : f.card=3 := by
    have h := hi.card_le_finrank_succ
    simp [Point] at h
    have hdim := (vectorSpan ℝ (Set.range (Subtype.val : ↥f → Point))).finrank_le
    simp [Point] at hdim
    omega
  have htop := hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Point,hcard])
  let b : AffineBasis (↥f) ℝ Point := ⟨Subtype.val,hi,htop⟩
  have hr : range b = (f:Set Point) := Subtype.range_val
  have hp : ∀ j, 0 ≤ b.coord j x := by
    simpa only [←hr,b.convexHull_eq_nonneg_coord,Set.mem_ofPred_eq] using hx
  have hbad : ¬ ∀ j, 0 < b.coord j x := by
    simpa only [←hr,b.interior_convexHull,Set.mem_ofPred_eq] using hn
  obtain ⟨j,hj⟩ := not_forall.mp hbad
  have h0 := le_antisymm (le_of_not_gt hj) (hp j)
  have hmass := b.sum_coord_apply_eq_one x
  have hsum := b.linear_combination_coord_eq_self x
  rw [←Finset.sum_erase_add _ _ (mem_univ j),h0,add_zero] at hmass
  rw [←Finset.sum_erase_add _ _ (mem_univ j),h0,zero_smul,add_zero] at hsum
  refine ⟨f.erase j.val,erase_subset _ _,?_,?_⟩
  · simp [card_erase_of_mem j.prop,hcard]
  · rw [←hsum]
    apply (convex_convexHull ℝ _).sum_mem (fun l _ => hp l) hmass
    intro l hl
    apply subset_convexHull ℝ _
    exact mem_erase.mpr ⟨fun he => (mem_erase.mp hl).1 (Subtype.ext he),l.prop⟩

/-- In a saturated planar complex, the open candidate segment need only avoid
edges and vertices; testing triangle interiors is redundant. -/
theorem edge_of_small_faces {W : Finset Point} {K : SimplicialComplex ℝ Point}
    (hmax : ∀ u : Finset Point, u.Nonempty → u ⊆ W → Independent u →
      (∀ f ∈ K.faces, Fits u f) → u ∈ K.faces)
    {a b : Point} (ha : a ∈ K.vertices) (hb : b ∈ K.vertices)
    (habw : ({a,b}:Finset Point) ⊆ W) (hind : Independent {a,b})
    (havoid : ∀ g ∈ K.faces, g.card ≤ 2 → g ≠ {a,b} →
      Disjoint (openSegment ℝ a b) (convexHull ℝ (g:Set Point))) :
    ({a,b} : Finset Point) ∈ K.faces := by
  by_contra hnot
  apply hnot
  apply hmax _ (by simp) habw hind
  intro f hf x hx
  by_cases hxa : x=a
  · subst x
    apply subset_convexHull ℝ _
    exact ⟨by simp,(K.vertex_mem_convexHull_iff ha hf).mp hx.2⟩
  by_cases hxb : x=b
  · subst x
    apply subset_convexHull ℝ _
    exact ⟨by simp,(K.vertex_mem_convexHull_iff hb hf).mp hx.2⟩
  have hxseg : x ∈ openSegment ℝ a b := mem_openSegment_of_ne_left_right (Ne.symm hxa) (Ne.symm hxb) (by
    simpa only [coe_insert,coe_singleton,convexHull_pair] using hx.1)
  let T := convexHull ℝ (f:Set Point)
  have hcl : IsClosed T := (f.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hcover : openSegment ℝ a b ⊆ interior T ∪ Tᶜ := by
    intro y hy
    by_cases hyT : y ∈ T
    · apply Or.inl
      by_contra hni
      obtain ⟨g,hgf,hcard,hyg⟩ := simplex_boundary_small (K.indep hf) hyT hni
      have hgne : g.Nonempty := by
        by_contra h
        simp [Finset.not_nonempty_iff_eq_empty.mp h] at hyg
      have hface := K.down_closed hf hgf hgne
      exact Set.disjoint_left.mp (havoid g hface hcard (fun he => hnot (he ▸ hface))) hy hyg
    · exact Or.inr hyT
  have hsd : Disjoint (interior T) Tᶜ := Set.disjoint_left.mpr fun _ hi hc => hc (interior_subset hi)
  rcases (convex_openSegment (𝕜:=ℝ) a b).isPreconnected.subset_or_subset isOpen_interior
      hcl.isOpen_compl hsd hcover with hin|hout
  · have hss : segment ℝ a b ⊆ T := segment_subset_closure_openSegment.trans
      (closure_minimal (hin.trans interior_subset) hcl)
    have hv1 := (K.vertex_mem_convexHull_iff ha hf).mp (hss (left_mem_segment ..))
    have hv2 := (K.vertex_mem_convexHull_iff hb hf).mp (hss (right_mem_segment ..))
    exact (hnot (K.down_closed hf (Finset.insert_subset hv1 (Finset.singleton_subset_iff.mpr hv2)) (by simp))).elim
  · exact (hout hxseg hx.2).elim

end
end FelixDisk.Subdivision
end

-- PrepDiagonal
section
namespace FelixDisk.Subdivision
open Set Finset Geometry OMA.S_mo_163893
open scoped Classical
noncomputable section

/-- General position in the plane: every set of at most three distinct vertices is affinely independent. -/
def GeneralPosition (W : Finset Point) : Prop :=
  ∀ u : Finset Point, u ⊆ W → u.card ≤ 3 → Independent u

theorem segment_avoids_compatible {a b : Point} (hab : a≠b) {g : Finset Point}
    (hcard : g.card ≤ 2) (hne : g ≠ {a,b}) (hfit : Fits {a,b} g) :
    Disjoint (openSegment ℝ a b) (convexHull ℝ (g:Set Point)) := by
  let e : Finset Point := {a,b}
  have he : e.card=2 := by simp [e,hab]
  have hsmall : (e ∩ g).card ≤ 1 := by
    by_contra! htwo
    have h1 : e ∩ g = e := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have h2 : e ⊆ g := h1 ▸ Finset.inter_subset_right (s₁:=e) (s₂:=g)
    exact hne (Finset.eq_of_subset_of_card_le h2 (by omega)).symm
  apply Set.disjoint_left.mpr
  intro y hy1 hy2
  have hyseg : y ∈ convexHull ℝ (e:Set Point) := by
    simpa only [e,coe_insert,coe_singleton,convexHull_pair] using (openSegment_subset_segment ℝ a b hy1)
  have h3 : y ∈ convexHull ℝ ((e ∩ g : Finset Point): Set Point) := by
    rw [coe_inter]
    exact hfit ⟨hyseg,hy2⟩
  rw [(Finset.card_le_one_iff_subsingleton.mp hsmall).convex.convexHull_eq] at h3
  have hends : y=a ∨ y=b := by simpa [e] using (mem_inter.mp h3).1
  rcases hends with rfl|rfl
  · exact hab (left_mem_openSegment_iff.mp hy1)
  · exact hab (right_mem_openSegment_iff.mp hy1)

private theorem fits_of_small_union {a b : Finset Point} {W : Finset Point} (gp : GeneralPosition W)
    (ha : a ⊆ W) (hb : b ⊆ W) (hsize : (a ∪ b).card ≤ 3) : Fits a b := by
  exact (AffineIndependent.convexHull_inter' (gp _ (Finset.union_subset ha hb) hsize)).symm.subset

/-- A simple segment may be inserted as soon as it avoids proper crossings with edges
whose endpoints are disjoint from its own. The entire simplicial complex is respected. -/
theorem edge_admissible_of_noncrossing {W : Finset Point} {K : SimplicialComplex ℝ Point}
    (hW : K.vertices = (W:Set Point)) (gp : GeneralPosition W)
    (hmax : ∀ u : Finset Point, u.Nonempty → u ⊆ W → Independent u →
      (∀ f ∈ K.faces, Fits u f) → u ∈ K.faces)
    {a b : Point} (ha : a ∈ W) (hb : b ∈ W) (hab : a ≠ b)
    (hcross : ∀ c d : Point, c ≠ d → ({c,d} : Finset Point) ∈ K.faces →
      a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      Disjoint (openSegment ℝ a b) (openSegment ℝ c d)) :
    ({a,b} : Finset Point) ∈ K.faces := by
  let e : Finset Point := {a,b}
  have he : e.card=2 := by simp [e,hab]
  have heW : e ⊆ W := Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  apply edge_of_small_faces hmax (hW ▸ ha) (hW ▸ hb) heW (gp e heW (by omega))
  intro g hg hcard hne
  have hgW : g ⊆ W := by
    intro x hx
    rw [←Finset.mem_coe,←hW]
    exact K.down_closed hg (Finset.singleton_subset_iff.mpr hx) (singleton_nonempty _)
  by_cases h3 : (e ∪ g).card ≤ 3
  · exact segment_avoids_compatible hab hcard hne (fits_of_small_union gp heW hgW h3)
  have htwo : g.card=2 := by have := Finset.card_union_le e g; omega
  obtain ⟨c,d,hcd,rfl⟩ := Finset.card_eq_two.mp htwo
  have hden : (e ∩ {c,d} : Finset Point).card = 0 := by
    have := Finset.card_union_add_card_inter e ({c,d}:Finset Point)
    omega
  have hdis : Disjoint e ({c,d}:Finset Point) := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hden)
  have h4 (i) (hi : i ∈ e) (j) (hj : j ∈ ({c,d}:Finset Point)) : i≠j :=
    fun eq => Finset.disjoint_left.mp hdis hi (eq ▸ hj)
  have hnon := hcross c d hcd hg
    (h4 a (by simp [e]) c (by simp)) (h4 a (by simp [e]) d (by simp))
    (h4 b (by simp [e]) c (by simp)) (h4 b (by simp [e]) d (by simp))
  have hpt (p) (hp : p ∈ ({c,d}:Finset Point)) :
      Disjoint (openSegment ℝ a b) (convexHull ℝ (({p}:Finset Point):Set Point)) := by
    apply segment_avoids_compatible hab (by simp) (by intro h; have := congrArg Finset.card h; simp [hab] at this)
    apply fits_of_small_union gp heW (Finset.singleton_subset_iff.mpr (hgW hp))
    have := Finset.card_union_le e ({p}:Finset Point)
    simp only [Finset.card_singleton] at this
    omega
  apply Set.disjoint_left.mpr
  intro x hax hcx
  have hcx' : x ∈ segment ℝ c d := by
    simpa only [coe_insert,coe_singleton,convexHull_pair] using hcx
  by_cases hc : c=x
  · subst x; exact Set.disjoint_left.mp (hpt c (by simp)) hax (by simp)
  by_cases hd : d=x
  · subst x; exact Set.disjoint_left.mp (hpt d (by simp)) hax (by simp)
  exact Set.disjoint_left.mp hnon hax (mem_openSegment_of_ne_left_right hc hd hcx')

end
end FelixDisk.Subdivision
end

-- PrepGP
section
namespace FelixDisk.Subdivision
open Set Finset Geometry OMA.S_mo_163893
open scoped Classical
noncomputable section

theorem generalPosition_insert {W : Finset Point} {x : Point} (gp : GeneralPosition W)
    (avoid : ∀ u : Finset Point, u ⊆ W → u.card ≤ 2 → x ∉ affineSpan ℝ (u : Set Point)) :
    GeneralPosition (insert x W) := by
  intro t ht ht3
  by_cases hx : x∈t
  · let e : ↥t := ⟨x,hx⟩
    let u := t.erase x
    have huW : u⊆W := by
      intro y hy
      exact (mem_insert.mp (ht (mem_erase.mp hy).2)).resolve_left (mem_erase.mp hy).1
    have huc : u.card≤2 := by dsimp [u]; rw [card_erase_of_mem hx]; omega
    let emb : {i : ↥t // i ≠ e} ↪ ↥u :=
      ⟨fun i => ⟨i.1,mem_erase.mpr ⟨fun h => i.2 (Subtype.ext h),i.1.prop⟩⟩,
       fun a b h => by apply Subtype.ext; apply Subtype.ext; exact congrArg (fun v : ↥u => (v : Point)) h⟩
    apply AffineIndependent.affineIndependent_of_notMem_span (i:=e)
    · exact (gp u huW (by omega)).comp_embedding emb
    · intro h
      apply avoid u huW huc
      apply affineSpan_mono ℝ _ h
      rintro p ⟨y,hy,rfl⟩
      exact mem_erase.mpr ⟨fun he => hy (Subtype.ext he), y.2⟩
  · apply gp _ _ ht3
    intro y hy
    exact (mem_insert.mp (ht hy)).resolve_left (fun he => hx (he ▸ hy))

theorem generalPosition_point_in_open {W : Finset Point} (gp : GeneralPosition W)
    {O : Set Point} (ho : IsOpen O) (hne : O.Nonempty) :
    ∃ x ∈ O, GeneralPosition (insert x W) := by
  let U := W.powerset.filter (fun f => f.card≤2)
  let A (s : ↥U) := affineSpan ℝ (s.val : Set Point)
  have hopen (s : ↥U) : IsOpen ((A s : Set Point)ᶜ) := (A s).closed_of_finiteDimensional.isOpen_compl
  have hdense (s : ↥U) : Dense ((A s : Set Point)ᶜ) := by
    obtain ⟨hs,hc⟩ := mem_filter.mp s.2
    have hi := gp s.val (mem_powerset.mp hs) (by omega)
    apply interior_eq_empty_iff_dense_compl.mp
    apply Set.not_nonempty_iff_eq_empty.mp
    intro hint
    have he : A s = ⊤ := by
      have hn : (interior (convexHull ℝ (A s : Set Point))).Nonempty :=
        hint.mono (interior_mono (subset_convexHull ℝ _))
      simpa only [AffineSubspace.affineSpan_coe] using affineSpan_eq_top_of_nonempty_interior hn
    have hcard := hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mp (by simpa [A] using he)
    simp [Point] at hcard
    omega
  obtain ⟨x,hU,hx⟩ := (dense_iInter_of_isOpen hopen hdense).exists_mem_open ho hne
  refine ⟨x,hx,generalPosition_insert gp ?_⟩
  intro u hu hc
  exact Set.mem_iInter.mp hU (⟨u,mem_filter.mpr ⟨mem_powerset.mpr hu,hc⟩⟩ : ↥U)

theorem polygonCorners_generalPosition (n : ℕ) : GeneralPosition (polygonCorners n) := by
  have hS : EuclideanGeometry.Cospherical (polygonCorners n : Set Point) := by
    refine ⟨0,1,?_⟩
    intro p hp
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hp
    simpa only [dist_zero_right] using norm_regularVertex j
  intro t ht h3
  by_cases h1 : t.card ≤ 1
  · let := Finset.card_le_one_iff_subsingleton_coe.mp h1
    apply affineIndependent_of_subsingleton
  by_cases h2 : t.card = 2
  · obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp h2
    have h := (affineIndependent_of_ne ℝ hab).range
    change AffineIndependent ℝ ((↑) : ↥((({a,b}:Finset Point):Set Point)) → Point)
    have he : range ![a,b] = (({a,b}:Finset Point):Set Point) := by
      ext x
      simp [Matrix.range_cons,Matrix.range_empty,or_comm]
    rw [←he]
    exact h
  · obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp (show t.card=3 by omega)
    have h := (hS.affineIndependent_of_mem_of_ne (ht (by simp : a∈({a,b,c}:Finset Point)))
      (ht (by simp : b∈({a,b,c}:Finset Point))) (ht (by simp : c∈({a,b,c}:Finset Point)))
      hab hac hbc).range
    change AffineIndependent ℝ ((↑) : ↥((({a,b,c}:Finset Point):Set Point)) → Point)
    have he : range ![a,b,c] = (({a,b,c}:Finset Point):Set Point) := by
      ext x
      simp [Matrix.range_cons,Matrix.range_empty,or_comm,or_left_comm]
    rw [←he]
    exact h

theorem generalPosition_select {ι : Type*} {B : Finset Point} (gp : GeneralPosition B)
    (s : Finset ι) (O : ι → Set Point) (ho : ∀ i∈s, IsOpen (O i)) (hn : ∀ i∈s, (O i).Nonempty) :
    ∃ z : ι → Point, (∀ i∈s, z i∈O i) ∧ GeneralPosition (B ∪ s.image z) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp, by simpa using gp⟩
  | @insert i s hi ih =>
    obtain ⟨z,hz,hgp⟩ := ih (fun j hj => ho j (mem_insert_of_mem hj))
      (fun j hj => hn j (mem_insert_of_mem hj))
    obtain ⟨x,hx,hnew⟩ := generalPosition_point_in_open hgp
      (ho i (mem_insert_self ..)) (hn i (mem_insert_self ..))
    refine ⟨Function.update z i x,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · simpa using hx
      · simpa [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)] using hz j hj
    · have he : s.image (Function.update z i x) = s.image z := by
        apply Finset.image_congr
        intro j hj
        exact Function.update_of_ne (ne_of_mem_of_not_mem hj hi) ..
      simpa [image_insert,he,Finset.union_insert] using hnew

end
end FelixDisk.Subdivision
end

-- PrepPerturb
section
namespace FelixDisk.Subdivision
open Set Finset Geometry OMA.S_mo_163893
open scoped Classical
noncomputable section

theorem continuous_triangleArea : Continuous triangleArea := by
  unfold triangleArea
  fun_prop (disch := positivity)

theorem vertexCloud_eq {N : ℕ} (s : Finset (Fin N)) (w : Fin N → Fin 3 → Point) (B : Finset Point) :
    vertexCloud s w B = B ∪ (s.product (Finset.univ : Finset (Fin 3))).image (fun ij => w ij.1 ij.2) := by
  ext x
  constructor
  · intro hx
    obtain ⟨u,hu,hx⟩ := Finset.mem_biUnion.mp hx
    rcases Finset.mem_union.mp hu with hm|hb
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i,j),Finset.mem_product.mpr ⟨hi,Finset.mem_univ j⟩,rfl⟩)
    · obtain ⟨b,hbB,rfl⟩ := Finset.mem_image.mp hb
      exact Finset.mem_union_left _ ((Finset.mem_singleton.mp hx).symm ▸ hbB)
  · intro hx
    rcases Finset.mem_union.mp hx with hb|hm
    · exact Finset.mem_biUnion.mpr ⟨{x},Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb),Finset.mem_singleton_self _⟩
    · obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp hm
      exact Finset.mem_biUnion.mpr ⟨triangleVerts (w i),Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_product.mp hij).1),Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩

/-- Move each marked vertex into the old triangle's interior, retaining the prescribed
finite boundary and changing each area by less than an arbitrary tolerance. -/
theorem perturb_marked {N : ℕ} (s : Finset (Fin N)) (w : Fin N → Fin 3 → Point) (B : Finset Point)
    (gp : GeneralPosition B) (hpos : ∀ i∈s, 0<triangleArea (w i)) {η : ℝ} (hη : 0<η) :
    ∃ z : Fin N → Fin 3 → Point, GeneralPosition (vertexCloud s z B) ∧
      ∀ i∈s, convexHull ℝ (range (z i)) ⊆ interior (convexHull ℝ (range (w i))) ∧
        0 < triangleArea (z i) ∧ |triangleArea (z i)-triangleArea (w i)| < η := by
  have radius (i) (hi : i∈s) : ∃ r : ℝ, 0<r ∧ ∀ z, dist z (w i)<r →
      dist (triangleArea z) (triangleArea (w i)) < min η (triangleArea (w i)) :=
    Metric.continuousAt_iff.mp continuous_triangleArea.continuousAt _ (lt_min hη (hpos i hi))
  choose r hr hnear using radius
  let O (ij : Fin N × Fin 3) : Set Point := if hi : ij.1∈s then
    interior (convexHull ℝ (range (w ij.1))) ∩ Metric.ball (w ij.1 ij.2) (r ij.1 hi) else univ
  have hopen (ij) (hij : ij∈s ×ˢ (univ : Finset (Fin 3))) : IsOpen (O ij) := by
    simpa [O,(mem_product.mp hij).1] using isOpen_interior.inter (Metric.isOpen_ball :
      IsOpen (Metric.ball (w ij.1 ij.2) (r ij.1 (mem_product.mp hij).1)))
  have hne (ij) (hij : ij∈s ×ˢ (univ : Finset (Fin 3))) : (O ij).Nonempty := by
    have hi := (mem_product.mp hij).1
    have hv : w ij.1 ij.2 ∈ closure (interior (convexHull ℝ (range (w ij.1)))) := by
      rw [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior
        (triangle_interior_nonempty (hpos _ hi).ne')]
      exact subset_closure (subset_convexHull ℝ _ (mem_range_self _))
    obtain ⟨p,hp,hpr⟩ := Metric.mem_closure_iff.mp hv _ (hr _ hi)
    exact ⟨p, by simpa [O,hi,Metric.mem_ball,dist_comm] using And.intro hp hpr⟩
  obtain ⟨f,hf,hgp⟩ := generalPosition_select gp _ O hopen hne
  let z (i : Fin N) (j : Fin 3) := f (i,j)
  refine ⟨z,by rwa [vertexCloud_eq],?_⟩
  intro i hi
  have hj (j : Fin 3) : z i j∈ interior (convexHull ℝ (range (w i))) ∧ dist (z i j) (w i j)<r i hi := by
    simpa only [O,dif_pos hi,z,Set.mem_inter_iff,Metric.mem_ball] using hf (i,j) (mem_product.mpr ⟨hi,mem_univ _⟩)
  have hdiff := hnear i hi (z i) ((dist_pi_lt_iff (hr i hi)).2 fun j => (hj j).2)
  rw [Real.dist_eq, lt_min_iff] at hdiff
  refine ⟨convexHull_min (by rintro _ ⟨j,rfl⟩; exact (hj j).1) (convex_convexHull ℝ _).interior,?_,hdiff.1⟩
  have hneg := (abs_lt.mp hdiff.2).1
  linarith

end
end FelixDisk.Subdivision
end

-- PrepGPComplex
section
namespace FelixDisk.Subdivision
open Set Finset Geometry OMA.S_mo_163893
open scoped Classical
noncomputable section

/-- Every packing has arbitrarily accurate marked approximants on a planar vertex set
in general position, with the boundary of the enclosing regular polygon fixed. -/
theorem prepared_complex_gp {N : ℕ} {A t ε : ℝ} (hA : A ∈ packingAreas N) (ht : 0<t)
    (ht1 : t<1) (hε : 0<ε) :
    ∃ (n : ℕ) (s : Finset (Fin N)) (w : Fin N → Fin 3 → Point) (K : SimplicialComplex ℝ Point),
      3 ≤ n ∧ K.faces.Finite ∧ GeneralPosition (vertexCloud s w (polygonCorners n)) ∧
      (∀ i ∈ s, 0 < triangleArea (w i) ∧ triangleVerts (w i) ∈ K.faces ∧
        convexHull ℝ (range (w i)) ⊆ interior (regularHull n)) ∧
      (∀ j : Fin n, regularVertex n j ∈ K.vertices) ∧
      K.vertices = (vertexCloud s w (polygonCorners n) : Set Point) ∧
      (∀ u : Finset Point, u.Nonempty → u ⊆ vertexCloud s w (polygonCorners n) → Independent u →
        (∀ f ∈ K.faces, Fits u f) → u ∈ K.faces) ∧
      (∀ i∈s, ∀ j∈s, i≠j → Disjoint (convexHull ℝ (range (w i))) (convexHull ℝ (range (w j)))) ∧
      t^2*A-ε ≤ ∑ i ∈ s, triangleArea (w i) := by
  obtain ⟨n,s,v,hn,hpos,hinc,hdis,hsum⟩ := prepare_in_regular_polygon hA ht ht1
  let η := ε/(s.card+1)
  have hη : 0<η := by dsimp [η]; positivity
  let B := polygonCorners n
  obtain ⟨w,hgp,hw⟩ := perturb_marked s v B (polygonCorners_generalPosition n) hpos hη
  have hsub (i) (hi : i∈s) := (hw i hi).1.trans interior_subset
  have hpos' (i) (hi : i∈s) := (hw i hi).2.1
  have hinc' (i) (hi : i∈s) := (hsub i hi).trans (hinc i hi)
  have hdis' (i) (hi : i∈s) (j) (hj : j∈s) (hij : i≠j) := (hdis i hi j hj hij).mono (hsub i hi) (hsub j hj)
  have hfree (b : Point) (hb : b∈B) (i) (hi : i∈s) : b ∉ convexHull ℝ (range (w i)) := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    intro hc
    have h := interior_mono (regularHull_subset_closedDisk n) (hinc' i hi hc)
    simp [interior_closedBall (0:Point) one_ne_zero,norm_regularVertex] at h
  obtain ⟨K,hfin,hmark,hvertex,hmax⟩ := maximal_geometric_complex
    _ _ (markedSeed_compatible s w B hpos' hdis' hfree)
  have seed1 (x) (hx : x ∈ vertexCloud s w B) : x ∈ K.vertices := by
    obtain ⟨u,hu,hx⟩ := mem_biUnion.mp hx
    exact K.down_closed (hmark u hu ⟨x,hx⟩) (Finset.singleton_subset_iff.mpr hx) (singleton_nonempty _)
  refine ⟨n,s,w,K,hn,hfin,hgp,?_,?_,?_,hmax,hdis',?_⟩
  · intro i hi
    refine ⟨hpos' i hi,hmark _ (mem_union_left _ (mem_image_of_mem _ hi)) ?_,hinc' i hi⟩
    exact ⟨w i 0,mem_image_of_mem _ (mem_univ 0)⟩
  · intro j
    apply seed1
    exact mem_biUnion.mpr ⟨{regularVertex n j},mem_union_right _
      (mem_image_of_mem _ (mem_image_of_mem _ (mem_univ j))),mem_singleton_self _⟩
  · ext x
    exact ⟨fun hx => hvertex {x} hx (mem_singleton_self _),seed1 x⟩
  · have hbd := Finset.sum_le_sum (s:=s) (f:=fun i => triangleArea (v i)-η) (g:=fun i => triangleArea (w i))
      (fun i hi => by have h := (abs_lt.mp (hw i hi).2.2).1; linarith)
    rw [Finset.sum_sub_distrib,hsum] at hbd
    simp only [Finset.sum_const,nsmul_eq_mul] at hbd
    have he : ((s.card:ℝ)+1)*η = ε := by dsimp [η]; field_simp
    linarith

end
end FelixDisk.Subdivision
end

-- Winding
section
open Set OMA.S_mo_163893
namespace FelixDisk.Ray
noncomputable section

def side (p a b : Point) : ℝ :=
  (a 0 - p 0) * (b 1 - p 1) - (a 1 - p 1) * (b 0 - p 0)

def crossing (p a b : Point) : ℤ :=
  if a 1 < p 1 ∧ p 1 < b 1 ∧ 0 < side p a b then 1
  else if b 1 < p 1 ∧ p 1 < a 1 ∧ side p a b < 0 then -1 else 0

theorem side_flip (p a b : Point) : side p b a = -side p a b := by
  unfold side
  ring

theorem crossing_flip (p a b : Point) : crossing p b a = -crossing p a b := by
  unfold crossing
  rw [side_flip p a b]
  split_ifs <;> simp_all; grind

theorem height_relation (p a b c : Point) :
    (a 1-p 1)*side p b c + (b 1-p 1)*side p c a + (c 1-p 1)*side p a b = 0 := by
  unfold side
  ring

def winding (p a b c : Point) : ℤ := crossing p a b + crossing p b c + crossing p c a

theorem winding_rotate (p a b c : Point) : winding p a b c = winding p b c a := by
  unfold winding
  omega

theorem cooriented (p a b c : Point) :
    side p a b + side p b c + side p c a = side a b c := by
  unfold side
  ring

private theorem no_both_negative (x y z A B C : ℝ) (h : x*A+y*B+z*C=0)
    (ho : 0 ≤ A+B+C) (hxyz : (x<0 ∧ 0<y ∧ 0<z) ∨ (0<x ∧ y<0 ∧ z<0))
    (hB : B<0) (hC : C<0) : False := by
  have hA : 0 < A := by linarith
  rcases hxyz with ⟨hx,hy,hz⟩ | ⟨hx,hy,hz⟩
  · linarith [mul_neg_of_neg_of_pos hx hA, mul_neg_of_pos_of_neg hy hB,
      mul_neg_of_pos_of_neg hz hC]
  · linarith [mul_pos hx hA, mul_pos_of_neg_of_neg hy hB, mul_pos_of_neg_of_neg hz hC]

/-- The winding of a weakly counterclockwise triangle is nonnegative at all generic points.
Only line crossings of the horizontal ray need a nonzero determinant. -/
theorem winding_nonneg (p a b c : Point) (hor : 0 ≤ side a b c)
    (ha : a 1 ≠ p 1) (hb : b 1 ≠ p 1) (hc : c 1 ≠ p 1)
    (hab : a 1 ≠ b 1 → side p a b ≠ 0)
    (hbc : b 1 ≠ c 1 → side p b c ≠ 0)
    (hca : c 1 ≠ a 1 → side p c a ≠ 0) : 0 ≤ winding p a b c := by
  have odd (a b c : Point) (ho : 0 ≤ side a b c)
      (hs : (a 1<p 1 ∧ p 1<b 1 ∧ p 1<c 1) ∨ (p 1<a 1 ∧ b 1<p 1 ∧ c 1<p 1))
      (hne : side p a b ≠ 0) (hne' : side p c a ≠ 0) : 0 ≤ winding p a b c := by
    have hh := no_both_negative (a 1-p 1) (b 1-p 1) (c 1-p 1)
      (side p b c) (side p c a) (side p a b) (height_relation p a b c) (by
        have hh := cooriented p a b c
        linarith) (by rcases hs with h|h <;> [left; right] <;> simp_all)
    rcases hs with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩ <;>
      simp [winding, crossing, h₁,h₂,h₃,not_lt_of_gt h₁,not_lt_of_gt h₂,not_lt_of_gt h₃] <;>
      split_ifs <;> first | decide | exact False.elim (hh (by grind) (by grind))
  have hrot : ∀ a b c : Point, side a b c = side b c a := by intros; unfold side; ring
  rcases lt_or_gt_of_ne ha with ha|ha <;> rcases lt_or_gt_of_ne hb with hb|hb <;>
    rcases lt_or_gt_of_ne hc with hc|hc
  · simp [winding,crossing,not_lt_of_gt ha,not_lt_of_gt hb,not_lt_of_gt hc]
  · rw [←winding_rotate p c a b]
    exact odd c a b (by rwa [hrot c a b]) (Or.inr ⟨hc,ha,hb⟩) (hca (by linarith)) (hbc (by linarith))
  · rw [winding_rotate p a b c]
    exact odd b c a (by rwa [←hrot a b c]) (Or.inr ⟨hb,hc,ha⟩) (hbc (by linarith)) (hab (by linarith))
  · exact odd a b c hor (Or.inl ⟨ha,hb,hc⟩) (hab (by linarith)) (hca (by linarith))
  · exact odd a b c hor (Or.inr ⟨ha,hb,hc⟩) (hab (by linarith)) (hca (by linarith))
  · rw [winding_rotate p a b c]
    exact odd b c a (by rwa [←hrot a b c]) (Or.inl ⟨hb,hc,ha⟩) (hbc (by linarith)) (hab (by linarith))
  · rw [←winding_rotate p c a b]
    exact odd c a b (by rwa [hrot c a b]) (Or.inl ⟨hc,ha,hb⟩) (hca (by linarith)) (hbc (by linarith))
  · simp [winding,crossing,not_lt_of_gt ha,not_lt_of_gt hb,not_lt_of_gt hc]

def strict (p a b c : Point) : Prop :=
  0 < side p a b ∧ 0 < side p b c ∧ 0 < side p c a

theorem strict_rotate (p a b c : Point) : strict p a b c ↔ strict p b c a := by
  unfold strict
  tauto

theorem winding_one_iff (p a b c : Point)
    (ha : a 1 ≠ p 1) (hb : b 1 ≠ p 1) (hc : c 1 ≠ p 1)
    (hab : a 1 ≠ b 1 → side p a b ≠ 0)
    (hbc : b 1 ≠ c 1 → side p b c ≠ 0)
    (hca : c 1 ≠ a 1 → side p c a ≠ 0) :
    winding p a b c = 1 ↔ strict p a b c := by
  have odd (a b c : Point)
      (hs : (a 1<p 1 ∧ p 1<b 1 ∧ p 1<c 1) ∨ (p 1<a 1 ∧ b 1<p 1 ∧ c 1<p 1))
      (hne : side p a b ≠ 0) (hne' : side p c a ≠ 0) :
      winding p a b c = 1 ↔ strict p a b c := by
    have middle (h : 0 < side p a b) (h' : 0 < side p c a) : 0 < side p b c := by
      by_contra! hn
      have eqn := height_relation p a b c
      rcases hs with ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩
      · linarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h₁.le) hn,
          mul_pos (sub_pos.mpr h₂) h', mul_pos (sub_pos.mpr h₃) h]
      · linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h₁.le) hn,
          mul_neg_of_neg_of_pos (sub_neg.mpr h₂) h', mul_neg_of_neg_of_pos (sub_neg.mpr h₃) h]
    rcases hs with ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩ <;>
      simp [winding, crossing, strict,h₁,h₂,h₃,not_lt_of_gt h₁,not_lt_of_gt h₂,not_lt_of_gt h₃] <;>
      split_ifs <;> grind
  have same (hs : (a 1<p 1 ∧ b 1<p 1 ∧ c 1<p 1) ∨ (p 1<a 1 ∧ p 1<b 1 ∧ p 1<c 1)) :
      winding p a b c = 1 ↔ strict p a b c := by
    have hh := height_relation p a b c
    rcases hs with ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩ <;>
      simp [winding, crossing, strict,not_lt_of_gt h₁,not_lt_of_gt h₂,not_lt_of_gt h₃] <;>
      intro hA hB <;> by_contra! hC
    · linarith [mul_neg_of_neg_of_pos (sub_neg.mpr h₁) hB,
        mul_neg_of_neg_of_pos (sub_neg.mpr h₂) hC, mul_neg_of_neg_of_pos (sub_neg.mpr h₃) hA]
    · linarith [mul_pos (sub_pos.mpr h₁) hB, mul_pos (sub_pos.mpr h₂) hC,
        mul_pos (sub_pos.mpr h₃) hA]
  rcases lt_or_gt_of_ne ha with ha|ha <;> rcases lt_or_gt_of_ne hb with hb|hb <;>
    rcases lt_or_gt_of_ne hc with hc|hc
  · exact same (Or.inl ⟨ha,hb,hc⟩)
  · rw [←winding_rotate p c a b, ←strict_rotate p c a b]
    exact odd c a b (Or.inr ⟨hc,ha,hb⟩) (hca (by linarith)) (hbc (by linarith))
  · rw [winding_rotate p a b c, strict_rotate p a b c]
    exact odd b c a (Or.inr ⟨hb,hc,ha⟩) (hbc (by linarith)) (hab (by linarith))
  · exact odd a b c (Or.inl ⟨ha,hb,hc⟩) (hab (by linarith)) (hca (by linarith))
  · exact odd a b c (Or.inr ⟨ha,hb,hc⟩) (hab (by linarith)) (hca (by linarith))
  · rw [winding_rotate p a b c, strict_rotate p a b c]
    exact odd b c a (Or.inl ⟨hb,hc,ha⟩) (hbc (by linarith)) (hab (by linarith))
  · rw [←winding_rotate p c a b, ←strict_rotate p c a b]
    exact odd c a b (Or.inl ⟨hc,ha,hb⟩) (hca (by linarith)) (hbc (by linarith))
  · exact same (Or.inr ⟨ha,hb,hc⟩)

end
end FelixDisk.Ray
end

-- WindingHull
section
open Set OMA.S_mo_163893
namespace FelixDisk.Ray
noncomputable section

def hull (a b c : Point) := convexHull ℝ ({a,b,c} : Set Point)

theorem side_rotate (p a b : Point) : side p a b = side a b p := by unfold side; ring

theorem side_affine (p q a b : Point) (u v : ℝ) (hw : u+v=1) :
    side (u • p + v • q) a b = u*side p a b + v*side q a b := by
  unfold side
  simp
  rw [show u=1-v by linarith]
  ring

theorem sides_of_mem {p a b c : Point} (hor : 0 ≤ side a b c) (hm : p ∈ hull a b c) :
    0 ≤ side p a b ∧ 0 ≤ side p b c ∧ 0 ≤ side p c a := by
  have hconv (x y : Point) : Convex ℝ {q : Point | 0 ≤ side q x y} := by
    rintro q hq r hr u v hu hv huv
    change 0 ≤ side (u • q+v • r) x y
    rw [side_affine _ _ _ _ _ _ huv]
    exact add_nonneg (mul_nonneg hu hq) (mul_nonneg hv hr)
  have edge (x y z : Point) (h : 0 ≤ side x y z) :
      hull x y z ⊆ {q : Point | 0 ≤ side q x y} := by
    apply convexHull_min _ (hconv x y)
    simp only [insert_subset_iff, singleton_subset_iff, mem_ofPred_eq]
    rw [side_rotate z x y]
    exact ⟨by simp [side],by simp [side],h⟩
  have hr (x y z : Point) : hull x y z = hull y z x := by
    unfold hull
    congr 1
    ext
    simp only [mem_insert_iff, mem_singleton_iff]
    tauto
  exact ⟨edge a b c hor hm, edge b c a (by rwa [←side_rotate a b c]) (hr a b c ▸ hm),
    edge c a b (by rwa [side_rotate c a b]) ((hr c a b).symm ▸ hm)⟩

theorem strict_mem_hull {p a b c : Point} (hs : strict p a b c) : p ∈ hull a b c := by
  rcases hs with ⟨hab,hbc,hca⟩
  let v : Fin 3 → Point := ![a,b,c]
  let w : Fin 3 → ℝ := ![side p b c, side p c a, side p a b]
  have hn (i : Fin 3) (_ : i ∈ Finset.univ) : 0 ≤ w i := by
    fin_cases i <;> first | exact hab.le | exact hbc.le | exact hca.le
  have ht : 0 < ∑ i, w i := by simp [w,Fin.sum_univ_three]; linarith
  have hv (i : Fin 3) (_ : i ∈ Finset.univ) : v i ∈ ({a,b,c} : Set Point) := by
    fin_cases i <;> simp [v]
  have hh := Finset.univ.centerMass_mem_convexHull hn ht hv
  suffices h : Finset.univ.centerMass w v = p by rwa [←h]
  ext k
  fin_cases k <;> simp [Finset.centerMass, Fin.sum_univ_three, w, v] <;>
    field_simp [show side p b c + side p c a + side p a b ≠ 0 by linarith] <;> unfold side <;> ring

theorem isOpen_strict (a b c : Point) : IsOpen {p : Point | strict p a b c} := by
  have op (a b : Point) : IsOpen {p : Point | 0 < side p a b} := by
    apply isOpen_lt continuous_const
    unfold side
    fun_prop
  exact (op a b).inter ((op b c).inter (op c a))

theorem strict_mem_interior {p a b c : Point} (hs : strict p a b c) : p ∈ interior (hull a b c) :=
  interior_maximal (fun _ => strict_mem_hull) (isOpen_strict a b c) hs

theorem strict_of_mem_generic {p a b c : Point} (hor : 0 ≤ side a b c)
    (ha : a 1 ≠ p 1) (hab : a ≠ b → side p a b ≠ 0) (hbc : b ≠ c → side p b c ≠ 0)
    (hca : c ≠ a → side p c a ≠ 0) (hm : p ∈ hull a b c) : strict p a b c := by
  obtain ⟨h₁,h₂,h₃⟩ := sides_of_mem hor hm
  have distAB : a ≠ b := by
    rintro rfl
    by_cases hh : c=a
    · subst c
      have eq : p=a := by simpa [hull] using hm
      exact ha (eq ▸ rfl)
    · have hh' := hca hh
      rw [side_flip p c a] at h₂
      linarith [lt_of_le_of_ne h₃ (Ne.symm hh')]
  have distBC : b ≠ c := by
    rintro rfl
    rw [side_flip p a b] at h₃
    exact (hab distAB) (by linarith)
  have distCA : c ≠ a := by
    rintro rfl
    rw [side_flip p c b] at h₂
    exact (hab distAB) (by linarith)
  exact ⟨lt_of_le_of_ne h₁ (hab distAB).symm, lt_of_le_of_ne h₂ (hbc distBC).symm,
    lt_of_le_of_ne h₃ (hca distCA).symm⟩

end
end FelixDisk.Ray
end

-- PrepIncidence
section
namespace FelixDisk.Subdivision
open Set Finset Geometry OMA.S_mo_163893 Filter Topology
open scoped Classical
noncomputable section

theorem triangular_faces_disjoint {K : SimplicialComplex ℝ Point} {s t : Finset Point}
    (hs : s∈K.faces) (ht : t∈K.faces) (hs3 : s.card=3) (ht3 : t.card=3) (hne : s≠t) :
    Disjoint (interior (convexHull ℝ (s:Set Point))) (interior (convexHull ℝ (t:Set Point))) := by
  apply Set.disjoint_iff_inter_eq_empty.mpr
  rw [←interior_inter,K.convexHull_inter_convexHull hs ht,←Finset.coe_inter]
  apply Set.not_nonempty_iff_eq_empty.mp
  intro hh
  let u := s∩t
  have hun : u.Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    change (interior (convexHull ℝ (u:Set Point))).Nonempty at hh
    simp [he] at hh
  have huf := K.down_closed hs (show u⊆s from Finset.inter_subset_left) hun
  have htop := affineSpan_eq_top_of_nonempty_interior hh
  have hc := (K.indep huf).affineSpan_eq_top_iff_card_eq_finrank_add_one.mp (by rw [Subtype.range_val]; exact htop)
  simp only [Fintype.card_coe,Point,finrank_euclideanSpace_fin] at hc
  have eus := Finset.eq_of_subset_of_card_le (show u⊆s from Finset.inter_subset_left) (by omega)
  have eut := Finset.eq_of_subset_of_card_le (show u⊆t from Finset.inter_subset_right) (by omega)
  exact hne (eus.symm.trans eut)

private theorem side_continuous (a b : Point) : Continuous (fun p => Ray.side p a b) := by
  unfold Ray.side; fun_prop

/-- Two positively oriented triangles sharing the same directed side overlap
immediately to the left of its midpoint. -/
theorem shared_left_interiors {a b c d : Point} (hc : 0<Ray.side a b c) (hd : 0<Ray.side a b d) :
    (interior (Ray.hull a b c) ∩ interior (Ray.hull a b d)).Nonempty := by
  let m := (1/2:ℝ) • a + (1/2:ℝ) • b
  have hmc (k : Point) (hk : 0<Ray.side a b k) : 0<Ray.side m b k ∧ 0<Ray.side m k a := by
    simp only [m,Ray.side_affine _ _ _ _ _ _ (show (1/2:ℝ)+1/2=1 by norm_num)]
    have hb : Ray.side b b k=0 := by simp [Ray.side]
    have ha : Ray.side a k a=0 := by simp [Ray.side]
    rw [hb,ha,←Ray.side_rotate a b k]
    constructor <;> linarith
  let O := {p : Point | (0<Ray.side p b c ∧ 0<Ray.side p c a) ∧ (0<Ray.side p b d ∧ 0<Ray.side p d a)}
  have ho : IsOpen O := ((isOpen_lt continuous_const (side_continuous b c)).inter
    (isOpen_lt continuous_const (side_continuous c a))).inter
    ((isOpen_lt continuous_const (side_continuous b d)).inter (isOpen_lt continuous_const (side_continuous d a)))
  have hm : m∈O := ⟨hmc c hc,hmc d hd⟩
  let P (u : ℝ) := (1-u) • m+u • c
  have hP : Continuous P := by dsimp [P]; fun_prop
  have hO : ∀ᶠ u in 𝓝[>] (0:ℝ), P u∈O := by
    have hp0 : Tendsto P (𝓝[>] (0:ℝ)) (𝓝 (P 0)) := hP.continuousAt.continuousWithinAt
    exact hp0.eventually_mem (ho.mem_nhds (by simpa [P] using hm))
  have hpos : ∀ᶠ u in 𝓝[>] (0:ℝ), 0<u := self_mem_nhdsWithin
  obtain ⟨u,hu,huO⟩ := (hpos.and hO).exists
  have h0 : Ray.side m a b=0 := by
    simp [m,Ray.side]; ring
  have hfirst : 0<Ray.side (P u) a b := by
    dsimp only [P]
    rw [Ray.side_affine _ _ _ _ _ _ (by ring),h0,mul_zero,zero_add,Ray.side_rotate c a b]
    exact mul_pos hu hc
  exact ⟨P u,Ray.strict_mem_interior ⟨hfirst,huO.1⟩,Ray.strict_mem_interior ⟨hfirst,huO.2⟩⟩

/-- A directed edge can carry at most one face on its left in a plane complex. -/
theorem directed_face_unique {K : SimplicialComplex ℝ Point} {a b c d : Point}
    (fc : ({a,b,c}:Finset Point)∈K.faces) (fd : ({a,b,d}:Finset Point)∈K.faces)
    (hc : 0<Ray.side a b c) (hd : 0<Ray.side a b d) : c=d := by
  have ne3 (p : Point) (h : 0<Ray.side a b p) : a≠b ∧ a≠p ∧ b≠p := by
    refine ⟨?_,?_,?_⟩ <;> rintro rfl <;> simp [Ray.side,mul_comm] at h
  obtain ⟨hab,hac,hbc⟩ := ne3 c hc
  obtain ⟨_,had,hbd⟩ := ne3 d hd
  by_contra hne
  have hneq : ({a,b,c}:Finset Point)≠{a,b,d} := by
    intro he
    have hmem : c ∈ ({a,b,d}:Finset Point) := he ▸ (by simp : c∈({a,b,c}:Finset Point))
    simp [hac.symm,hbc.symm,hne] at hmem
  have hdis := triangular_faces_disjoint fc fd (by simp [hab,hac,hbc]) (by simp [hab,had,hbd]) hneq
  obtain ⟨p,hp,hq⟩ := shared_left_interiors hc hd
  apply Set.disjoint_left.mp hdis
  · simpa only [Finset.coe_insert,Finset.coe_singleton,Ray.hull] using hp
  · simpa only [Finset.coe_insert,Finset.coe_singleton,Ray.hull] using hq

end
end FelixDisk.Subdivision
end

-- PrepCells
section
namespace FelixDisk.Subdivision
open Set Finset Geometry OMA.S_mo_163893
open scoped Classical
noncomputable section

/-- All simplices of cardinality k of the finite geometric complex. -/
def cells (W : Finset Point) (K : SimplicialComplex ℝ Point) (k : ℕ) :=
  W.powerset.filter (fun s => s∈K.faces ∧ s.card=k)

@[simp] theorem mem_cells {W : Finset Point} {K : SimplicialComplex ℝ Point} {k : ℕ} {s : Finset Point} :
    s∈cells W K k ↔ s⊆W ∧ s∈K.faces ∧ s.card=k := by simp [cells]

end
end FelixDisk.Subdivision
end

-- ForestPlanarCount
section
namespace FelixDisk.Planar
open Finset
noncomputable section

/-- Signed crossing of the directed color cut 0–1. -/
def cut (a b : Fin 3) : ℤ :=
  if a = 0 ∧ b = 1 then 1 else if a = 1 ∧ b = 0 then -1 else 0

def faceSign (a b c : Fin 3) : ℤ := cut a b + cut b c + cut c a

def differs (a b : Fin 3) : ℤ := if a = b then 0 else 1
def changes (a b c : Fin 3) : ℤ := differs a b + differs b c + differs c a
def mono (a b c : Fin 3) : ℤ := if a = b ∧ b = c then 1 else 0

theorem color_triangle (a b c : Fin 3) :
    changes a b c = 2 * (1 - mono a b c) + |faceSign a b c| := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

theorem sign_reversed (a b c : Fin 3) :
    faceSign a c b = -(faceSign a b c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

theorem all_face_signs_nonneg {F : Type*} [Fintype F]
    (A B C : F → Fin 3) (vertices monoEdges crossEdges : ℕ)
    (euler : (vertices : ℤ) + Fintype.card F = 1 + monoEdges + crossEdges)
    (fiberEuler : (vertices : ℤ) + ∑ f, mono (A f) (B f) (C f) ≤ monoEdges + 3)
    (doubleCount : (∑ f, changes (A f) (B f) (C f)) = 2*(crossEdges : ℤ)-3)
    (boundaryDegree : (∑ f, faceSign (A f) (B f) (C f)) = 1) :
    ∀ f, 0 ≤ faceSign (A f) (B f) (C f) := by
  classical
  have H := doubleCount
  simp_rw [color_triangle,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib] at H
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at H
  have hle : (∑ f, |faceSign (A f) (B f) (C f)|) ≤ 1 := by omega
  intro f
  by_contra! hn
  have hs : (∑ i, faceSign (A i) (B i) (C i)) <
      ∑ i, |faceSign (A i) (B i) (C i)| :=
    Finset.sum_lt_sum (fun i _ => le_abs_self _) ⟨f,mem_univ _,by rw [abs_of_neg hn]; omega⟩
  omega

end
end FelixDisk.Planar
end

-- ForestPlanarRank
section
namespace FelixDisk.Planar
open Finset
noncomputable section

def neighbors {E V : Type*} (ends : E → V × V) (x y : V) : Prop :=
  ∃ e, ends e = (x,y) ∨ ends e = (y,x)

def difference {E V : Type*} (ends : E → V × V) : (V → ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun x e := x (ends e).2 - x (ends e).1
  map_add' x y := by funext e; simp; ring
  map_smul' a x := by funext e; simp; ring

private theorem potential_constant {E V : Type*} {ends : E → V × V}
    (x : (difference ends).ker) {a b}
    (h : Relation.ReflTransGen (neighbors ends) a b) : x.val a = x.val b := by
  induction h with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨e,he|he⟩ := h
    all_goals
      have z := congrFun (LinearMap.mem_ker.mp x.prop) e
      simp [difference,he] at z
    · exact ih.trans (sub_eq_zero.mp z).symm
    · exact ih.trans (sub_eq_zero.mp z)

theorem monochrome_euler {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]
    (ends : E → V × V) (col : V → Fin 3) (rep : Fin 3 → V)
    (hc : ∀ i, Relation.ReflTransGen (neighbors ends) i (rep (col i)))
    (D : (E → ℝ) →ₗ[ℝ] (F → ℝ))
    (cycle : ∀ x, D (difference ends x) = 0) (hs : Function.Surjective D) :
    Fintype.card V + Fintype.card F ≤ Fintype.card E + 3 := by
  let R : (difference ends).ker →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun x c => x.val (rep c), map_add' := by intros; rfl, map_smul' := by intros; rfl }
  have hR : Function.Injective R := by
    intro x y h
    apply Subtype.ext
    ext i
    exact (potential_constant x (hc i)).trans
      ((congrFun h (col i)).trans (potential_constant y (hc i)).symm)
  have H := LinearMap.finrank_le_finrank_of_injective hR
  have hsub : (difference ends).range ≤ D.ker := by
    rintro _ ⟨x,rfl⟩
    exact cycle x
  have H' := Submodule.finrank_mono hsub
  have h0 := (difference ends).finrank_range_add_finrank_ker
  have h1 := D.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top] at h1
  simp only [Module.finrank_pi,Fintype.card_fin] at H h0 h1
  omega

/-- Summed oriented face incidences. A point strictly inside each face, evaluated by its
winding number on the edges, supplies biorthogonal boundary certificates. -/
def circulation {F E : Type*} [Fintype E] (inc : F → E → ℝ) :
    (E → ℝ) →ₗ[ℝ] (F → ℝ) where
  toFun x f := ∑ e, inc f e * x e
  map_add' x y := by ext f; simp [mul_add,Finset.sum_add_distrib]
  map_smul' a x := by ext f; simp [Finset.mul_sum,mul_left_comm]

theorem circulation_surj {F E : Type*} [Fintype F] [Fintype E] [DecidableEq F]
    (inc : F → E → ℝ) (test : F → E → ℝ)
    (h : ∀ f g, ∑ e, inc f e * test g e = if f=g then 1 else 0) :
    Function.Surjective (circulation inc) := by
  classical
  intro x
  refine ⟨∑ g, x g • test g,?_⟩
  rw [map_sum]
  ext f
  simp [Finset.sum_apply,circulation,map_smul,h,mul_ite]

end
end FelixDisk.Planar
end

-- ForestPlanarDual
section
namespace FelixDisk.Planar
open Finset Relation
noncomputable section

/-- Face incidence of an edge. An absent face represents the exterior. -/
def dualInc {E F : Type*} [DecidableEq F] (dual : E → Option F × Option F)
    (f : F) (e : E) : ℝ :=
  (if (dual e).1 = some f then 1 else 0) - (if (dual e).2 = some f then 1 else 0)

private def delta {F : Type*} [DecidableEq F] (a : Option F) : F → ℝ :=
  fun f => if a = some f then 1 else 0

/-- For a disk triangulation, every face of the dual graph reaches the exterior. This
supplies all the independent area/face certificates without any winding-number theorem. -/
theorem dual_surjective {E F : Type*} [Fintype E] [Fintype F] [DecidableEq F]
    (dual : E → Option F × Option F)
    (conn : ∀ f, ReflTransGen (neighbors dual) (some f) none) :
    Function.Surjective (circulation (dualInc dual)) := by
  classical
  let D := circulation (dualInc dual)
  have step {a b} (h : neighbors dual a b) : delta a - delta b ∈ D.range := by
    obtain ⟨e,h|h⟩ := h
    · refine ⟨Pi.single e 1,?_⟩
      ext f; simp [D,circulation,Pi.single_apply,dualInc,delta,h,mul_ite]
    · refine ⟨-(Pi.single e 1),?_⟩
      rw [map_neg]
      ext f; simp [D,circulation,Pi.single_apply,dualInc,delta,h,mul_ite]
  have path {a b} (h : ReflTransGen (neighbors dual) a b) : delta a - delta b ∈ D.range := by
    induction h with
    | refl => simp
    | tail _ H ih =>
      simpa only [sub_add_sub_cancel] using D.range.add_mem ih (step H)
  have base (f : F) : delta (some f) ∈ D.range := by
    have := path (conn f)
    simpa [show delta (F:=F) none = 0 by ext; simp [delta]] using this
  intro x
  have H := D.range.sum_mem (t := univ) (fun f _ => D.range.smul_mem (x f) (base f))
  have he : (∑ f, x f • delta (some f)) = x := by ext; simp [delta,mul_ite]
  rw [he] at H
  exact H

end
end FelixDisk.Planar
end

-- ForestPlanarDisk
section
namespace FelixDisk.Planar
open Finset Relation
noncomputable section
open scoped Classical

/-- Corners and edge incidences of an oriented triangulated disk. An `Option.none`
incident face is the exterior. Each undirected edge has a chosen forward orientation. -/
structure Disk (V E F H : Type*) [Fintype V] [Fintype E] [Fintype F] [Fintype H]
    [DecidableEq F] where
  ends : E → V × V
  dual : E → Option F × Option F
  a : F → V
  b : F → V
  c : F → V
  outer : H → V × V
  euler : Fintype.card V + Fintype.card F = Fintype.card E + 1
  dualConn : ∀ f, ReflTransGen (neighbors dual) (some f) none
  /-- Sides of each triangular face, read counterclockwise. -/
  sides : ∀ (f : F) (g : V → V → ℝ), g (a f) (b f) + g (b f) (c f) + g (c f) (a f) =
    ∑ e, ((if (dual e).1 = some f then g (ends e).1 (ends e).2 else 0) +
           (if (dual e).2 = some f then g (ends e).2 (ends e).1 else 0))
  /-- Gluing all face boundaries pairs the internal directed sides, leaving the outer cycle. -/
  glue : ∀ g : V → V → ℤ,
    (∑ f, (g (a f) (b f) + g (b f) (c f) + g (c f) (a f))) +
      ∑ h, g (outer h).2 (outer h).1 =
      ∑ e, (g (ends e).1 (ends e).2 + g (ends e).2 (ends e).1)

variable {V E F H : Type*} [Fintype V] [Fintype E] [Fintype F] [Fintype H] [DecidableEq F]
variable (d : Disk V E F H) (col : V → Fin 3)

abbrev MonoEdge := {e : E // col (d.ends e).1 = col (d.ends e).2}
abbrev MonoFace := {f : F // col (d.a f) = col (d.b f) ∧ col (d.b f) = col (d.c f)}

def edgeEnds (e : MonoEdge d col) := d.ends e.val
private def restrictedInc (f : MonoFace d col) (e : MonoEdge d col) := dualInc d.dual f.val e.val

private theorem faces_cycle (x : V → ℝ) (f : F) :
    ∑ e, dualInc d.dual f e * difference d.ends x e = 0 := by
  have h := d.sides f (fun a b => x b - x a)
  simp only [dualInc,difference,LinearMap.coe_mk,AddHom.coe_mk,sub_mul,ite_mul,one_mul,zero_mul]
  convert h.symm.trans (show (x (d.b f) - x (d.a f)) + (x (d.c f) - x (d.b f)) +
      (x (d.a f) - x (d.c f)) = 0 by ring) using 1
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> ring

private theorem cross_inc_zero (f : MonoFace d col) {e : E}
    (he : col (d.ends e).1 ≠ col (d.ends e).2) : dualInc d.dual f.val e = 0 := by
  let g (x y : V) : ℝ := if col x = col y then 0 else 1
  have h := d.sides f.val g
  have h0 : (∑ e, ((if (d.dual e).1 = some f.val then g (d.ends e).1 (d.ends e).2 else 0) +
      (if (d.dual e).2 = some f.val then g (d.ends e).2 (d.ends e).1 else 0))) = 0 := by
    rw [←h]; simp [g,f.prop.1,f.prop.2]
  have ht := Finset.single_le_sum (f := fun e => ((if (d.dual e).1 = some f.val then
      g (d.ends e).1 (d.ends e).2 else 0) + (if (d.dual e).2 = some f.val then
      g (d.ends e).2 (d.ends e).1 else 0))) (s := Finset.univ)
      (fun i _ => by dsimp [g]; split_ifs <;> norm_num) (Finset.mem_univ e)
  rw [h0] at ht
  unfold dualInc
  dsimp [g] at ht
  simp only [if_neg he,if_neg (Ne.symm he)] at ht
  split_ifs at * <;> norm_num at *

private theorem restricted_sum (f : MonoFace d col) (x : E → ℝ) :
    circulation (restrictedInc d col) (fun e => x e.val) f = circulation (dualInc d.dual) x f.val := by
  change (∑ e : MonoEdge d col, dualInc d.dual f.val e.val * x e.val) = _
  let P (e : E) := col (d.ends e).1 = col (d.ends e).2
  rw [← Finset.sum_subtype (Finset.univ.filter P) (by simp [P]) (fun e => dualInc d.dual f.val e * x e)]
  change (∑ e ∈ Finset.univ.filter P, _) = ∑ e, _
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro e _ he
  have h : ¬ P e := by simpa using he
  rw [cross_inc_zero d col f h,zero_mul]


theorem disk_fiber_bound (rep : Fin 3 → V)
    (hconn : ∀ i, ReflTransGen (neighbors (edgeEnds d col)) i (rep (col i))) :
    Fintype.card V + Fintype.card (MonoFace d col) ≤ Fintype.card (MonoEdge d col) + 3 := by
  apply monochrome_euler (edgeEnds d col) col rep hconn (circulation (restrictedInc d col))
  · intro x
    ext f
    exact (restricted_sum d col f (difference d.ends x)).trans (faces_cycle d x f.val)
  · have surj := dual_surjective d.dual d.dualConn
    intro x
    let y (f : F) : ℝ := if h : col (d.a f) = col (d.b f) ∧ col (d.b f) = col (d.c f) then x ⟨f,h⟩ else 0
    obtain ⟨z,hz⟩ := surj y
    refine ⟨fun e => z e.val,?_⟩
    ext f
    rw [restricted_sum]
    rw [hz]; simp [y,f.prop]

/-- Three connected color classes, placed in three consecutive positively ordered boundary
arcs of an oriented disk, force every rainbow triangle to preserve that order. -/
theorem disk_order (rep : Fin 3 → V)
    (hconn : ∀ i, ReflTransGen (neighbors (edgeEnds d col)) i (rep (col i)))
    (harc : ∑ h, differs (col (d.outer h).1) (col (d.outer h).2) = 3)
    (hdeg : ∑ h, cut (col (d.outer h).1) (col (d.outer h).2) = 1) :
    ∀ f, 0 ≤ faceSign (col (d.a f)) (col (d.b f)) (col (d.c f)) := by
  classical
  let m := Fintype.card (MonoEdge d col)
  let k := Fintype.card {e : E // col (d.ends e).1 ≠ col (d.ends e).2}
  have heq : m+k = Fintype.card E := by
    let P (e : E) := col (d.ends e).1 = col (d.ends e).2
    have H := Fintype.card_congr (Equiv.sumCompl P)
    simpa [Fintype.card_sum,P,m,k] using H
  have mface : (∑ f, mono (col (d.a f)) (col (d.b f)) (col (d.c f))) =
      (Fintype.card (MonoFace d col) : ℤ) := by
    unfold mono
    rw [Finset.sum_boole,Fintype.card_subtype]
  have kc : (∑ e, differs (col (d.ends e).1) (col (d.ends e).2)) = (k:ℤ) := by
    unfold differs
    dsimp [k]
    rw [Fintype.card_subtype,← Finset.sum_boole]
    apply Finset.sum_congr rfl; intro e _; split_ifs <;> simp_all
  have hsym (a b : Fin 3) : differs b a = differs a b := by simp [differs,eq_comm]
  have hcut (a b : Fin 3) : cut b a = -cut a b := by fin_cases a <;> fin_cases b <;> decide
  apply all_face_signs_nonneg _ _ _ (Fintype.card V) m k
  · have := d.euler; omega
  · rw [mface]; exact_mod_cast disk_fiber_bound d col rep hconn
  · have G := d.glue (fun a b => differs (col a) (col b))
    change (∑ f, changes _ _ _) + (∑ h, differs _ _) = _ at G
    conv at G => lhs; rhs; arg 2; intro h; rw [hsym]
    conv at G => rhs; arg 2; intro e; rhs; rw [hsym]
    simp only [Finset.sum_add_distrib,kc,harc] at G
    omega
  · have G := d.glue (fun a b => cut (col a) (col b))
    change (∑ f, faceSign _ _ _) + (∑ h, cut _ _) = _ at G
    conv at G => lhs; rhs; arg 2; intro h; rw [hcut]
    conv at G => rhs; arg 2; intro e; rhs; rw [hcut]
    simp only [Finset.sum_neg_distrib,hdeg,add_neg_cancel,Finset.sum_const_zero] at G
    omega

end
end FelixDisk.Planar
end

-- ForestAlgebra
section
namespace FelixDisk
open Matrix Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Determinants of independent random rows factor through their row means.
The identity is algebraic and does not require weights of total mass one. -/
theorem forest_det_mean {C : V → Type*} [∀ i, Fintype (C i)]
    (w : ∀ i, C i → ℝ) (row : ∀ i, C i → V → ℝ) :
    (Matrix.of (fun i => ∑ c, w i c • row i c)).det =
      ∑ f : ∀ i, C i, (∏ i, w i (f i)) * (Matrix.of (fun i => row i (f i))).det := by
  let F := (Matrix.detRowAlternating : (V → ℝ) [⋀^V]→ₗ[ℝ] ℝ).toMultilinearMap
  change F (fun i => ∑ c, w i c • row i c) = _
  rw [F.map_sum]
  apply Finset.sum_congr rfl
  intro f _
  exact F.map_smul_univ (fun i => w i (f i)) (fun i => row i (f i))

/-- Replacing two columns by images under the original matrix multiplies its
determinant by the corresponding two-by-two coordinate minor. -/
theorem forest_two_columns (L : Matrix V V ℝ) {i j : V} (hij : i ≠ j) (x y : V → ℝ) :
    ((L.updateCol i (L *ᵥ x)).updateCol j (L *ᵥ y)).det =
      L.det * (x i * y j - y i * x j) := by
  let I : Matrix V V ℝ := 1
  let U : Matrix V (Fin 2) ℝ := fun a b => if b = 0 then x a - I a i else y a - I a j
  let V' : Matrix (Fin 2) V ℝ := fun a b => if a = 0 then I i b else I j b
  have hUV : (I.updateCol i x).updateCol j y = I + U*V' := by
    ext a b
    rw [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_two]
    by_cases hj : b = j
    · subst b
      simp [U,V',I,hij,Matrix.one_apply]
    · by_cases hi : b = i
      · subst b
        simp [U,V',I,hij,hij.symm,Matrix.one_apply]
      · simp [U,V',I,hi,Ne.symm hi,hj,Ne.symm hj,Matrix.one_apply]
  have hdet : ((I.updateCol i x).updateCol j y).det = x i*y j - y i*x j := by
    rw [hUV,show I = 1 from rfl,Matrix.det_one_add_mul_comm,Matrix.det_fin_two]
    simp only [Matrix.add_apply,Matrix.mul_apply]
    simp [V',U,I,Matrix.one_apply,hij,hij.symm,ite_mul]
  calc
    _ = (L * ((I.updateCol i x).updateCol j y)).det := by
      rw [Matrix.mul_updateCol, Matrix.mul_updateCol, show L*I = L from Matrix.mul_one L]
    _ = _ := by rw [Matrix.det_mul,hdet]
end
end FelixDisk
end

-- ForestParents
section
namespace FelixDisk
open Matrix Finset Function
noncomputable section
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

def reachable (B : Finset V) (p : V → V) (i : V) : Prop := ∃ k : ℕ, p^[k] i ∈ B
def rooted (B : Finset V) (p : V → V) : Prop := ∀ i, reachable B p i

omit [Fintype V] [DecidableEq V] in
theorem reachable_parent {B : Finset V} {p : V → V} {i} (hi : i ∉ B) :
    reachable B p i ↔ reachable B p (p i) := by
  constructor
  · rintro ⟨k,h⟩
    cases k with
    | zero => exact (hi h).elim
    | succ k => exact ⟨k,h⟩
  · rintro ⟨k,h⟩
    exact ⟨k+1,h⟩

def hitTime {B : Finset V} {p : V → V} {i} (h : reachable B p i) : ℕ :=
  Nat.find (show ∃ k : ℕ, p^[k] i ∈ B from h)

omit [Fintype V] in
theorem hitTime_step {B : Finset V} {p : V → V} {i} (h : reachable B p i) (hi : i ∉ B) :
    hitTime h = hitTime ((reachable_parent hi).mp h) + 1 :=
  Nat.find_comp_succ (show ∃ k : ℕ, p^[k] i ∈ B from h)
    (show ∃ k : ℕ, p^[k+1] i ∈ B from (reachable_parent hi).mp h) hi

def rootCoord (B : Finset V) (p : V → V) (z : V → ℝ) (i : V) : ℝ :=
  if h : reachable B p i then z (p^[hitTime h] i) else 0

omit [Fintype V] in
theorem rootCoord_boundary (B : Finset V) (p : V → V) (z : V → ℝ) {i} (hi : i ∈ B) :
    rootCoord B p z i = z i := by
  have h : reachable B p i := ⟨0,hi⟩
  have H : hitTime h = 0 := Nat.find_eq_zero _ |>.mpr hi
  simp [rootCoord,h,H]

omit [Fintype V] in
theorem rootCoord_step (B : Finset V) (p : V → V) (z : V → ℝ) {i} (hi : i ∉ B) :
    rootCoord B p z i = rootCoord B p z (p i) := by
  by_cases h : reachable B p i
  · have h' := (reachable_parent hi).mp h
    simp only [rootCoord,dif_pos h,dif_pos h']
    rw [hitTime_step h hi,Function.iterate_succ_apply]
  · have h' := mt (reachable_parent hi).mpr h
    simp [rootCoord,h,h']

def parentL (B : Finset V) (p : V → V) : Matrix V V ℝ :=
  fun i j => (1 : Matrix V V ℝ) i j - if i ∈ B then 0 else (1 : Matrix V V ℝ) (p i) j

theorem parentL_mul (B : Finset V) (p : V → V) (v : V → ℝ) (i : V) :
    (parentL B p *ᵥ v) i = v i - if i ∈ B then 0 else v (p i) := by
  by_cases hi : i ∈ B <;> simp [Matrix.mulVec,dotProduct,parentL,hi,sub_mul,
    Finset.sum_sub_distrib,Matrix.one_apply,ite_mul]

theorem parentL_coord (B : Finset V) (p : V → V) (z : V → ℝ) :
    parentL B p *ᵥ rootCoord B p z = fun i => if i ∈ B then z i else 0 := by
  funext i
  by_cases hi : i ∈ B
  · simp [parentL_mul,rootCoord_boundary,hi]
  · simp [parentL_mul,rootCoord_step B p z hi,hi]

theorem det_parentL_bad (B : Finset V) (p : V → V) (h : ¬rooted B p) :
    (parentL B p).det = 0 := by
  classical
  obtain ⟨u,hu⟩ := not_forall.mp h
  let v : V → ℝ := fun i => if reachable B p i then 0 else 1
  have hker : parentL B p *ᵥ v = 0 := by
    funext i
    by_cases hi : i ∈ B
    · simp [parentL_mul,v,hi,show reachable B p i from ⟨0,hi⟩]
    · simp [parentL_mul,v,hi,reachable_parent hi]
  by_contra hd
  have H := (parentL B p).eq_zero_of_mulVec_eq_zero hd hker
  simpa [v,hu] using congrFun H u

theorem det_parentL_good (B : Finset V) (p : V → V) (h : rooted B p) :
    (parentL B p).det = 1 := by
  let rank : V → ℕᵒᵈ := fun i => hitTime (h i)
  have hrow {i j} (hh : hitTime (h i) ≤ hitTime (h j)) :
      parentL B p i j = (1 : Matrix V V ℝ) i j := by
    by_cases hi : i ∈ B
    · simp [parentL,hi]
    · have hp : p i ≠ j := by
        rintro rfl
        have H := hitTime_step (h i) hi
        omega
      simp [parentL,hi,Matrix.one_apply,hp]
  have ht : (parentL B p).BlockTriangular rank := by
    intro i j hij
    change hitTime (h i) < hitTime (h j) at hij
    have hne : i ≠ j := by rintro rfl; omega
    simp [hrow hij.le,hne]
  rw [ht.det]
  apply Finset.prod_eq_one
  intro a _
  suffices ((parentL B p).toSquareBlock rank a) = 1 by rw [this,Matrix.det_one]
  ext i j
  change parentL B p i.val j.val = _
  have He : hitTime (h i.val) = hitTime (h j.val) := i.prop.trans j.prop.symm
  rw [hrow He.le]
  simp [Matrix.one_apply,Subtype.ext_iff]

theorem det_parentL (B : Finset V) (p : V → V) :
    (parentL B p).det = if rooted B p then 1 else 0 := by
  by_cases h : rooted B p <;> simp [h,det_parentL_good,det_parentL_bad]

end
end FelixDisk
end

-- ForestMean
section
namespace FelixDisk
open Matrix Finset
noncomputable section
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

def forestWeight (w : V → V → ℝ) (p : V → V) : ℝ := ∏ i, w i (p i)
def boundaryColumn (B : Finset V) (x : V → ℝ) : V → ℝ := fun i => if i ∈ B then x i else 0
def weightedL (B : Finset V) (w : V → V → ℝ) : Matrix V V ℝ :=
  Matrix.of (fun i => ∑ c, w i c • parentL B (fun _ => c) i)

theorem weightedL_det (B : Finset V) (w : V → V → ℝ) :
    (weightedL B w).det = ∑ p : V → V with rooted B p, forestWeight w p := by
  rw [weightedL, forest_det_mean]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  change forestWeight w p * (parentL B p).det = _
  by_cases h : rooted B p <;> simp [det_parentL,h]

theorem weightedL_coord (B : Finset V) (w : V → V → ℝ)
    (hw : ∀ i, ∑ c, w i c = 1) (x : V → ℝ)
    (hx : ∀ i ∉ B, x i = ∑ c, w i c * x c) :
    weightedL B w *ᵥ x = boundaryColumn B x := by
  funext i
  change dotProduct (∑ c, w i c • parentL B (fun _ => c) i) x = _
  rw [sum_dotProduct]
  simp only [smul_dotProduct,smul_eq_mul]
  change (∑ c, w i c * ((parentL B (fun _ => c) *ᵥ x) i)) = _
  simp only [parentL_mul]
  by_cases h : i ∈ B
  · simp [h,← Finset.sum_mul,hw,boundaryColumn]
  · simp [h,boundaryColumn,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hw,←hx i h]

private def replaceTwo (L : Matrix V V ℝ) (i j : V) (X Y : V → ℝ) :=
  (L.updateCol i X).updateCol j Y

private theorem mean_replace (B : Finset V) (w : V → V → ℝ) (hw : ∀ i, ∑ c, w i c = 1)
    (i j : V) (X Y : V → ℝ) :
    replaceTwo (weightedL B w) i j X Y =
      Matrix.of (fun a => ∑ c, w a c • replaceTwo (parentL B (fun _ => c)) i j X Y a) := by
  ext a b
  by_cases hb : b = j
  · subst b
    simp [replaceTwo,Finset.sum_apply,← Finset.sum_mul,hw]
  · by_cases ha : b = i
    · subst b
      simp [replaceTwo,hb,Finset.sum_apply,← Finset.sum_mul,hw]
    · simp [replaceTwo,weightedL,hb,ha,Finset.sum_apply]

def orientPair (x y : V → ℝ) (i j : V) : ℝ := x i * y j - y i * x j

/-- Weighted joint root determinant, before division by the probability of the forest event. -/
theorem forest_pair_mean (B : Finset V) (w : V → V → ℝ) (hw : ∀ i, ∑ c, w i c = 1)
    (x y : V → ℝ) (hx : ∀ i ∉ B, x i = ∑ c, w i c * x c)
    (hy : ∀ i ∉ B, y i = ∑ c, w i c * y c) (i j : V) :
    (∑ p : V → V with rooted B p, forestWeight w p *
      orientPair (rootCoord B p x) (rootCoord B p y) i j) =
    (∑ p : V → V with rooted B p, forestWeight w p) * orientPair x y i j := by
  by_cases hij : i=j
  · subst j; simp [orientPair,mul_comm]
  let X := boundaryColumn B x
  let Y := boundaryColumn B y
  have H := congrArg Matrix.det (mean_replace B w hw i j X Y)
  rw [forest_det_mean] at H
  have hmean : (replaceTwo (weightedL B w) i j X Y).det =
      (weightedL B w).det * orientPair x y i j := by
    simpa only [X,Y,orientPair,replaceTwo,weightedL_coord B w hw x hx, weightedL_coord B w hw y hy] using
      forest_two_columns (weightedL B w) hij x y
  rw [hmean,weightedL_det] at H
  rw [H, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  have hdet : (replaceTwo (parentL B p) i j X Y).det =
      (parentL B p).det * orientPair (rootCoord B p x) (rootCoord B p y) i j := by
    have hx' : parentL B p *ᵥ rootCoord B p x = X := parentL_coord B p x
    have hy' : parentL B p *ᵥ rootCoord B p y = Y := parentL_coord B p y
    rw [←hx', ←hy']
    exact forest_two_columns (parentL B p) hij (rootCoord B p x) (rootCoord B p y)
  change _ = forestWeight w p * (replaceTwo (parentL B p) i j X Y).det
  rw [hdet,det_parentL]
  by_cases hp : rooted B p <;> simp [hp]

end
end FelixDisk
end

-- ForestFaces
section
namespace FelixDisk
open Finset OMA.S_mo_163893
noncomputable section
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

def signedFace (x y : V → ℝ) (f : Fin 3 → V) : ℝ :=
  orientPair x y (f 0) (f 1) + orientPair x y (f 1) (f 2) + orientPair x y (f 2) (f 0)

omit [Fintype V] [DecidableEq V] in
theorem triangleArea_of_signed (z : V → Point) (f : Fin 3 → V) :
    triangleArea (z ∘ f) = |signedFace (fun i => z i 0) (fun i => z i 1) f| / 2 := by
  unfold triangleArea signedFace orientPair
  congr 2
  dsimp
  ring

theorem forest_faces_mean {T : Type*} (faces : T → Fin 3 → V) (marked : Finset T)
    (B : Finset V) (w : V → V → ℝ) (hw : ∀ i, ∑ c, w i c = 1)
    (x y : V → ℝ) (hx : ∀ i ∉ B, x i = ∑ c, w i c * x c)
    (hy : ∀ i ∉ B, y i = ∑ c, w i c * y c) :
    (∑ p : V → V with rooted B p, forestWeight w p *
      ∑ t ∈ marked, signedFace (rootCoord B p x) (rootCoord B p y) (faces t)) =
      (∑ p : V → V with rooted B p, forestWeight w p) *
      ∑ t ∈ marked, signedFace x y (faces t) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  simp only [signedFace,mul_add,Finset.sum_add_distrib,forest_pair_mean B w hw x y hx hy]

/-- At least one positive-weight rooted forest does at least as well on the total marked
signed area as the given harmonic embedding. -/
theorem exists_forest_ge {T : Type*} (faces : T → Fin 3 → V) (marked : Finset T)
    (B : Finset V) (w : V → V → ℝ) (hw : ∀ i, ∑ c, w i c = 1)
    (hn : ∀ i j, 0 ≤ w i j) (hp : ∃ p, rooted B p ∧ 0 < forestWeight w p)
    (x y : V → ℝ) (hx : ∀ i ∉ B, x i = ∑ c, w i c * x c)
    (hy : ∀ i ∉ B, y i = ∑ c, w i c * y c) :
    ∃ p, rooted B p ∧ 0 < forestWeight w p ∧
      (∑ t ∈ marked, signedFace x y (faces t)) ≤
      ∑ t ∈ marked, signedFace (rootCoord B p x) (rootCoord B p y) (faces t) := by
  classical
  by_contra! h
  have eqn := forest_faces_mean faces marked B w hw x y hx hy
  rw [Finset.sum_mul] at eqn
  obtain ⟨p,hp,hpos⟩ := hp
  apply eqn.not_lt (Finset.sum_lt_sum ?_ ⟨p,by simp [hp],?__⟩)
  · intro q hq
    have pos : 0 ≤ forestWeight w q := Finset.prod_nonneg (fun i _ => hn i _)
    rcases pos.eq_or_lt with hz|hz
    · simp [← hz]
    · exact mul_le_mul_of_nonneg_left ((h q (by simpa using hq) hz).le) pos
  · exact mul_lt_mul_of_pos_left (h p hp hpos) hpos

end
end FelixDisk
end

-- ForestSupport
section
namespace FelixDisk
open Finset Relation
noncomputable section
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

private def supportedSteps (B : Finset V) (w : V → V → ℝ) : ℕ → V → Prop
  | 0, i => i ∈ B
  | k+1, i => ∃ j, 0 < w i j ∧ supportedSteps B w k j

/-- The rooted event has positive product weight whenever each vertex can reach a boundary
vertex using positive-probability edges. The choices at the boundary are immaterial. -/
theorem exists_supported_forest (B : Finset V) (w : V → V → ℝ) (hw : ∀ i, ∑ j, w i j = 1)
    (hc : ∀ i, ∃ b ∈ B, ReflTransGen (fun i j => 0 < w i j) i b) :
    ∃ p, rooted B p ∧ 0 < forestWeight w p := by
  classical
  have hreach (i : V) : ∃ k : ℕ, supportedSteps B w k i := by
    obtain ⟨b,hb,H⟩ := hc i
    induction H using ReflTransGen.head_induction_on with
    | refl => exact ⟨0,hb⟩
    | head h _ ih => obtain ⟨k,hk⟩ := ih; exact ⟨k+1,_,h,hk⟩
  let d (i : V) := Nat.find (hreach i)
  have branch (i : V) : ∃ j, 0 < w i j ∧ (i ∉ B → d j < d i) := by
    by_cases hi : i ∈ B
    · have he : ∃ j, 0 < w i j := by
        by_contra! hn
        have hle := Finset.sum_nonpos (s := Finset.univ) (fun j _ => hn j)
        rw [hw i] at hle
        linarith
      obtain ⟨j,hj⟩ := he
      exact ⟨j,hj,fun hn => (hn hi).elim⟩
    · have H : supportedSteps B w (d i) i := Nat.find_spec (hreach i)
      cases hk : d i with
      | zero => rw [hk] at H; exact (hi H).elim
      | succ k =>
        rw [hk] at H
        obtain ⟨j,hj,hh⟩ := H
        have le : d j ≤ k := Nat.find_min' (hreach j) hh
        exact ⟨j,hj,fun _ => by omega⟩
  choose p hp hr using branch
  refine ⟨p,?_,Finset.prod_pos (fun i _ => hp i)⟩
  intro i
  induction h : d i using Nat.strong_induction_on generalizing i with
  | h k ih =>
    by_cases hB : i ∈ B
    · exact ⟨0,hB⟩
    · exact (reachable_parent hB).mpr (ih (d (p i)) (h ▸ hr i hB) _ rfl)

end
end FelixDisk
end

-- ForestArea
section
namespace FelixDisk
open Finset OMA.S_mo_163893
noncomputable section
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

def rootPoint (B : Finset V) (p : V → V) (z : V → Point) (i : V) : Point :=
  !₂[rootCoord B p (fun k => z k 0) i, rootCoord B p (fun k => z k 1) i]

omit [Fintype V] in
theorem rootPoint_in_boundary (B : Finset V) (p : V → V) (z : V → Point)
    (h : rooted B p) (i : V) : ∃ b ∈ B, rootPoint B p z i = z b := by
  refine ⟨p^[hitTime (h i)] i,Nat.find_spec (h i),?_⟩
  ext k
  fin_cases k <;> simp [rootPoint,rootCoord,h i]

/-- For any finite embedded triangular complex with positive barycentric paths to the
boundary, one supported forest carries its consistently oriented marked faces onto
boundary triples with at least their original total (unsigned) Euclidean area. -/
theorem exists_boundary_area_ge {T : Type*} (faces : T → Fin 3 → V) (marked : Finset T)
    (B : Finset V) (w : V → V → ℝ) (hw : ∀ i, ∑ j, w i j = 1)
    (hn : ∀ i j, 0 ≤ w i j)
    (hc : ∀ i, ∃ b ∈ B, Relation.ReflTransGen (fun i j => 0 < w i j) i b)
    (z : V → Point) (hz : ∀ i ∉ B, z i = ∑ j, w i j • z j)
    (hor : ∀ t ∈ marked, 0 ≤ signedFace (fun i => z i 0) (fun i => z i 1) (faces t)) :
    ∃ p, rooted B p ∧ 0 < forestWeight w p ∧
      (∀ i, ∃ b ∈ B, rootPoint B p z i = z b) ∧
      ∑ t ∈ marked, triangleArea (z ∘ faces t) ≤
        ∑ t ∈ marked, triangleArea (rootPoint B p z ∘ faces t) := by
  have hcoord (u : Fin 2) (i : V) (hi : i ∉ B) :
      z i u = ∑ j, w i j * z j u := by
    have H := congrArg (fun v : Point => v u) (hz i hi)
    simpa using H
  obtain ⟨p,hp,hw',h⟩ := exists_forest_ge faces marked B w hw hn
    (exists_supported_forest B w hw hc) _ _ (hcoord 0) (hcoord 1)
  refine ⟨p,hp,hw',rootPoint_in_boundary B p z hp,?_⟩
  simp only [triangleArea_of_signed,← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ = ∑ t ∈ marked, signedFace (fun i => z i 0) (fun i => z i 1) (faces t) :=
      Finset.sum_congr rfl (fun t ht => abs_of_nonneg (hor t ht))
    _ ≤ ∑ t ∈ marked, signedFace (rootCoord B p (fun i => z i 0))
        (rootCoord B p (fun i => z i 1)) (faces t) := h
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro t _
      exact le_abs_self _
end
end FelixDisk
end

-- ForestPlanarArc
section
namespace FelixDisk.Planar
open Finset Function Relation
noncomputable section
open scoped Classical

def arcColor (b c i : ℕ) : Fin 3 := if i<b then 0 else if i<c then 1 else 2
def succCyc {n : ℕ} (i : Fin (n+1)) : Fin (n+1) :=
  if h : i.val+1<n+1 then ⟨i.val+1,h⟩ else 0

private theorem arc_cuts_at {n b c : ℕ} (hb : 0<b) (hc : b<c) (hn : c≤n) (i : Fin (n+1)) :
    cut (arcColor b c i) (arcColor b c (succCyc i)) = (if i.val=b-1 then 1 else 0) ∧
    differs (arcColor b c i) (arcColor b c (succCyc i)) =
      (if i.val=b-1 then 1 else 0) + (if i.val=c-1 then 1 else 0) +
      (if i.val=n then 1 else 0) := by
  unfold succCyc
  split <;> simp only [Fin.val_zero]
  all_goals
    unfold cut differs arcColor
    split_ifs <;> first | decide | omega

theorem arc_totals {n b c : ℕ} (hb : 0<b) (hc : b<c) (hn : c≤n) :
    (∑ i : Fin (n+1), differs (arcColor b c i) (arcColor b c (succCyc i))) = 3 ∧
    (∑ i : Fin (n+1), cut (arcColor b c i) (arcColor b c (succCyc i))) = 1 := by
  have sum1 (k : ℕ) (hk : k≤n) :
      (∑ i : Fin (n+1), if i.val=k then (1:ℤ) else 0) = 1 := by
    let j : Fin (n+1) := ⟨k,by omega⟩
    have he (i : Fin (n+1)) : (i.val=k) ↔ i=j := @Fin.ext_iff _ i j |>.symm
    simp [he]
  simp only [(arc_cuts_at hb hc hn _).1,(arc_cuts_at hb hc hn _).2, Finset.sum_add_distrib,
    sum1 (b-1) (by omega),sum1 (c-1) (by omega),sum1 n le_rfl]
  norm_num

private theorem arc_constant {b c a z : ℕ} (h : arcColor b c a = arcColor b c z)
    {x : ℕ} (hax : a≤x) (hxz : x≤z) : arcColor b c x = arcColor b c a := by
  unfold arcColor at *
  split_ifs at * <;> first | assumption | rfl | omega

private theorem symm_neighbors {V E : Type*} {ends : E → V × V} {x y : V}
    (h : neighbors ends x y) : neighbors ends y x := by
  obtain ⟨e,H⟩ := h; exact ⟨e,H.symm⟩

private theorem reverse_neighbors {V E : Type*} {ends : E → V × V} {x y : V}
    (h : ReflTransGen (neighbors ends) x y) : ReflTransGen (neighbors ends) y x := by
  induction h with
  | refl => exact .refl
  | tail _ hh ih => exact ih.head (symm_neighbors hh)

theorem arc_connected {n b c : ℕ} {V E : Type*} (bd : Fin (n+1) → V)
    (ends : E → V × V) (hE : ∀ i : Fin (n+1), arcColor b c i = arcColor b c (succCyc i) →
      neighbors ends (bd i) (bd (succCyc i))) (i j : Fin (n+1))
    (hh : arcColor b c i = arcColor b c j) : ReflTransGen (neighbors ends) (bd i) (bd j) := by
  have forward (i j : Fin (n+1)) (hij : i≤j) (hs : arcColor b c i = arcColor b c j) :
      ReflTransGen (neighbors ends) (bd i) (bd j) := by
    induction a : j.val generalizing j with
    | zero => have he : i=j := Fin.ext (by omega); subst j; exact .refl
    | succ k ih =>
      by_cases he : i=j
      · subst j; exact .refl
      · let t : Fin (n+1) := ⟨k,by omega⟩
        have eqj : succCyc t = j := by apply Fin.ext; simp [succCyc,t,show k+1<n+1 by omega,a]
        have ht : arcColor b c t = arcColor b c i :=
          arc_constant hs (by change i.val≤k; have : i.val<j.val := lt_of_le_of_ne hij (fun h => he (Fin.ext h)); omega)
            (by change k≤j.val; omega)
        exact (ih t (by change i.val≤k; have : i.val<j.val := lt_of_le_of_ne hij (fun h => he (Fin.ext h)); omega) ht.symm rfl).tail
          (eqj ▸ hE t (by rw [eqj,ht,hs]))
  rcases le_total i j with h|h
  · exact forward _ _ h hh
  · exact reverse_neighbors (forward _ _ h hh.symm)

end
end FelixDisk.Planar
end

-- ForestPlanarRoot
section
namespace FelixDisk.Planar
open Finset Function Relation OMA.S_mo_163893
noncomputable section
open scoped Classical
variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq F]
variable {n : ℕ} (d : Disk V E F (Fin (n+1))) (bd : Fin (n+1) → V)

def boundarySet := Finset.univ.image bd

def rootVertex (p : V → V) (h : rooted (boundarySet bd) p) (i : V) := p^[hitTime (h i)] i

omit [Fintype V] in
theorem rootVertex_mem (p : V → V) (h : rooted (boundarySet bd) p) (i : V) :
    rootVertex bd p h i ∈ boundarySet bd := Nat.find_spec (h i)

omit [Fintype V] in
theorem rootVertex_on (p : V → V) (h : rooted (boundarySet bd) p) (j : Fin (n+1)) :
    rootVertex bd p h (bd j) = bd j := by
  have hf : bd j ∈ boundarySet bd := Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have h0 : hitTime (h (bd j)) = 0 := Nat.find_eq_zero _ |>.mpr hf
  simp [rootVertex,h0]

omit [Fintype V] in
theorem rootVertex_step (p : V → V) (h : rooted (boundarySet bd) p) (i : V)
    (hi : i ∉ boundarySet bd) : rootVertex bd p h i = rootVertex bd p h (p i) := by
  simp only [rootVertex,hitTime_step (h i) hi,iterate_succ_apply]

def rootIndex (p : V → V) (h : rooted (boundarySet bd) p) (i : V) : Fin (n+1) :=
  Function.invFun bd (rootVertex bd p h i)

omit [Fintype V] in
theorem rootIndex_mem (p : V → V) (h : rooted (boundarySet bd) p) (i : V) :
    bd (rootIndex bd p h i) = rootVertex bd p h i := by
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (rootVertex_mem bd p h i)
  exact Function.invFun_eq ⟨j,hj⟩

omit [DecidableEq V] in
private theorem monoEdge_step {col : V → Fin 3} {a b : V} (h : neighbors d.ends a b)
    (hcol : col a = col b) : neighbors (edgeEnds d col) a b := by
  obtain ⟨e,h|h⟩ := h
  · exact ⟨⟨e,by simp [h,hcol]⟩,Or.inl h⟩
  · exact ⟨⟨e,by simp [h,hcol]⟩,Or.inr h⟩

/-- Arbitrarily chosen disjoint parent paths linking a face to the outer cycle preserve
the cyclic order of their distinct roots. Here the conclusion tests all possible pairs of
cuts in the outer cycle; a reversed triple fails its own such test. -/
theorem forest_cut_order
    (bdinj : Injective bd) (cycle : ∀ i, d.outer i = (bd i,bd (succCyc i)))
    (border : ∀ i, neighbors d.ends (bd i) (bd (succCyc i)))
    (p : V → V) (root : rooted (boundarySet bd) p)
    (edges : ∀ i ∉ boundarySet bd, neighbors d.ends i (p i))
    {b c : ℕ} (hb : 0<b) (hbc : b<c) (hc : c≤n) (f : F) :
    let q := rootIndex bd p root
    0 ≤ faceSign (arcColor b c (q (d.a f))) (arcColor b c (q (d.b f)))
      (arcColor b c (q (d.c f))) := by
  classical
  let q := rootIndex bd p root
  let col (i : V) := arcColor b c (q i)
  have atBoundary (j : Fin (n+1)) : col (bd j) = arcColor b c j := by
    simp [col,q,rootIndex,rootVertex_on,Function.leftInverse_invFun bdinj j]
  let rep' (s : Fin 3) : Fin (n+1) := if s=0 then 0 else if s=1 then ⟨b,by omega⟩ else ⟨c,by omega⟩
  have hrep (s : Fin 3) : arcColor b c (rep' s) = s := by
    fin_cases s <;> simp [rep',arcColor,hb,hbc,not_lt_of_ge hbc.le]
  let R := neighbors (edgeEnds d col)
  have path (i : V) : ReflTransGen R i (rootVertex bd p root i) := by
    induction hh : hitTime (root i) using Nat.strong_induction_on generalizing i with
    | h k ih =>
      by_cases hi : i ∈ boundarySet bd
      · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
        rw [rootVertex_on]
      · have hraw := rootVertex_step bd p root i hi
        have ht := hitTime_step (root i) hi
        have H := ih (hitTime (root (p i))) (by omega) (p i) rfl
        rw [hraw]
        exact H.head (monoEdge_step d (edges i hi) (by simp [col,q,rootIndex,hraw]))
  have connect (i : V) : ReflTransGen R i (bd (rep' (col i))) := by
    have H := path i
    rw [← rootIndex_mem bd p root i] at H
    apply H.trans
    apply arc_connected (b:=b) (c:=c) bd (edgeEnds d col) _ _ _ (hrep (col i)).symm
    intro j hj
    apply monoEdge_step d (border j)
    simpa only [atBoundary] using hj
  have htot := arc_totals hb hbc hc
  exact disk_order d col (fun s => bd (rep' s)) connect
    (by simpa only [cycle,atBoundary] using htot.1)
    (by simpa only [cycle,atBoundary] using htot.2) f

end
end FelixDisk.Planar
end

-- ForestPlanarArea
section
namespace FelixDisk.Planar
open Finset Function OMA.S_mo_163893
noncomputable section
open scoped Classical

/-- Indices in positive cyclic order, including ties. -/
def cyclic {n} (a b c : Fin (n+1)) : Prop :=
  (a≤b ∧ b≤c) ∨ (b≤c ∧ c≤a) ∨ (c≤a ∧ a≤b)

theorem cyclic_of_cuts {n : ℕ} (a b c : Fin (n+1))
    (good : ∀ u v : ℕ, 0<u → u<v → v≤n →
      0 ≤ faceSign (arcColor u v a) (arcColor u v b) (arcColor u v c)) :
    cyclic a b c := by
  by_contra h
  unfold cyclic at h
  have disj : (a.val<c.val ∧ c.val<b.val) ∨ (b.val<a.val ∧ a.val<c.val) ∨
      (c.val<b.val ∧ b.val<a.val) := by omega
  rcases disj with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
  · have H := good c b (by omega) h2 (by omega)
    simp [arcColor,h1,h2,not_lt_of_ge h2.le,faceSign,cut] at H
  · have H := good a c (by omega) h2 (by omega)
    simp [arcColor,h1,h2,not_lt_of_ge h2.le,faceSign,cut] at H
  · have H := good b a (by omega) h2 (by omega)
    simp [arcColor,h1,h2,not_lt_of_ge h2.le,faceSign,cut] at H

def twice (a b c : Point) : ℝ :=
  (b 0-a 0)*(c 1-a 1)-(b 1-a 1)*(c 0-a 0)

theorem twice_rotate (a b c : Point) : twice a b c = twice b c a := by unfold twice;ring

variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq F]
variable {n : ℕ} (d : Disk V E F (Fin (n+1))) (bd : Fin (n+1) → V)

theorem forest_cyclic (bdinj : Injective bd) (cycle : ∀ i, d.outer i = (bd i,bd (succCyc i)))
    (border : ∀ i, neighbors d.ends (bd i) (bd (succCyc i)))
    (p : V → V) (root : rooted (boundarySet bd) p)
    (edges : ∀ i ∉ boundarySet bd, neighbors d.ends i (p i)) (f : F) :
    let q := rootIndex bd p root
    cyclic (q (d.a f)) (q (d.b f)) (q (d.c f)) :=
  cyclic_of_cuts _ _ _ (fun _ _ h1 h2 h3 => forest_cut_order d bd bdinj cycle border p root edges h1 h2 h3 f)

omit [Fintype V] in
theorem rootPoint_eq_boundary (p : V → V) (root : rooted (boundarySet bd) p)
    (z : V → Point) (i : V) : rootPoint (boundarySet bd) p z i = z (bd (rootIndex bd p root i)) := by
  rw [rootIndex_mem bd p root i]
  ext k
  fin_cases k <;> simp [rootPoint,rootCoord,root i,rootVertex]

/-- Each image face has nonnegative signed area if the boundary vertices are given
in counterclockwise convex order; forest edges can be collapsed freely. -/
theorem forest_orientation (bdinj : Injective bd)
    (cycle : ∀ i, d.outer i = (bd i,bd (succCyc i)))
    (border : ∀ i, neighbors d.ends (bd i) (bd (succCyc i)))
    (p : V → V) (root : rooted (boundarySet bd) p)
    (edges : ∀ i ∉ boundarySet bd, neighbors d.ends i (p i))
    (z : V → Point) (convexOrder : ∀ i j k : Fin (n+1), i≤j → j≤k →
      0 ≤ twice (z (bd i)) (z (bd j)) (z (bd k))) (f : F) :
    let q := rootPoint (boundarySet bd) p z
    0 ≤ twice (q (d.a f)) (q (d.b f)) (q (d.c f)) := by
  simp only [rootPoint_eq_boundary bd p root]
  rcases forest_cyclic d bd bdinj cycle border p root edges f with h|h|h
  · exact convexOrder _ _ _ h.1 h.2
  · rw [twice_rotate]; exact convexOrder _ _ _ h.1 h.2
  · rw [← twice_rotate _ _ _]; exact convexOrder _ _ _ h.1 h.2

end
end FelixDisk.Planar
end

-- PrepDual
section
namespace FelixDisk.Planar
open Set Finset Relation
open scoped Classical
noncomputable section

/-- If every face has positive signed area, no union of faces can form a closed
dual component away from the exterior. Interior directed edge contributions cancel. -/
theorem dual_connected_of_positive {V E F : Type*} [Fintype E] [Fintype F] [DecidableEq F]
    (ends : E → V × V) (dual : E → Option F × Option F) (a b c : F → V)
    (g : V → V → ℝ) (flip : ∀ u v, g v u = -g u v)
    (positive : ∀ f,0 < g (a f) (b f)+g (b f) (c f)+g (c f) (a f))
    (sides : ∀ f,g (a f) (b f)+g (b f) (c f)+g (c f) (a f) =
      ∑ e,((if (dual e).1 = some f then g (ends e).1 (ends e).2 else 0) +
           (if (dual e).2 = some f then g (ends e).2 (ends e).1 else 0))) :
    ∀ f, ReflTransGen (neighbors dual) (some f) none := by
  classical
  intro f
  by_contra hn
  let R (x : Option F) := ReflTransGen (neighbors dual) (some f) x
  let S := Finset.univ.filter (fun t : F => R (some t))
  have hf : f∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ReflTransGen.refl⟩
  have heq (e : E) : R (dual e).1 ↔ R (dual e).2 :=
    ⟨fun h => h.tail ⟨e,Or.inl rfl⟩, fun h => h.tail ⟨e,Or.inr rfl⟩⟩
  have hid (u : Option F) (v : ℝ) :
      (∑ j∈S, if u=some j then v else 0) = if R u then v else 0 := by
    cases u with
    | none => simp [show ¬R none from hn]
    | some j => simp [S]
  have hs : 0 < ∑ j∈S,(g (a j) (b j)+g (b j) (c j)+g (c j) (a j)) :=
    Finset.sum_pos (fun j _ => positive j) ⟨f,hf⟩
  simp_rw [sides] at hs
  rw [Finset.sum_comm] at hs
  have hzero (e : E) :
      (∑ j∈S,((if (dual e).1=some j then g (ends e).1 (ends e).2 else 0) +
                (if (dual e).2=some j then g (ends e).2 (ends e).1 else 0)))=0 := by
    rw [Finset.sum_add_distrib,hid,hid,flip (ends e).1 (ends e).2]
    by_cases h : R (dual e).1
    · simp [h,(heq e).mp h]
    · simp [h,mt (heq e).mpr h]
  simp only [hzero,Finset.sum_const_zero,lt_self_iff_false] at hs

end
end FelixDisk.Planar
end

-- PrepDarts
section
namespace FelixDisk.Planar
open Finset OMA.S_mo_163893
open scoped Classical
noncomputable section

abbrev Darts (F H : Type*) := (F × Fin 3) ⊕ H

def dartLabel {F H : Type*} : Darts F H → Option F := Sum.elim (fun p => some p.1) (fun _ => none)

def dartEnds {V F H : Type*} (z : F → Fin 3 → V) (outer : H → V × V) : Darts F H → V × V :=
  Sum.elim (fun p => (z p.1 p.2,z p.1 (p.2+1))) (fun h => (outer h).swap)

def edgeSlot {V E : Type*} (ends : E → V × V) (s : E × Fin 2) : V × V :=
  if s.2=0 then ends s.1 else (ends s.1).swap

def dartDual {F H E : Type*} (e : Darts F H ≃ E × Fin 2) (k : E) : Option F × Option F :=
  (dartLabel (e.symm (k,0)),dartLabel (e.symm (k,1)))

variable {V E F H : Type*} [Fintype E] [Fintype F] [Fintype H]

/-- Reindex all face and exterior darts by their underlying edge and orientation. -/
theorem dart_sum {A : Type*} [AddCommMonoid A] (z : F → Fin 3 → V) (outer : H → V × V)
    (ends : E → V × V) (e : Darts F H ≃ E × Fin 2)
    (agreement : ∀ t,dartEnds z outer t = edgeSlot ends (e t)) (g : Option F → V → V → A) :
    (∑ f,∑ j : Fin 3,g (some f) (z f j) (z f (j+1))) +
      (∑ h,g none (outer h).2 (outer h).1) =
    ∑ k,(g (dartDual e k).1 (ends k).1 (ends k).2 + g (dartDual e k).2 (ends k).2 (ends k).1) := by
  let lhs (t : Darts F H) := g (dartLabel t) (dartEnds z outer t).1 (dartEnds z outer t).2
  let rhs (s : E × Fin 2) := g (dartLabel (e.symm s)) (edgeSlot ends s).1 (edgeSlot ends s).2
  have eq (t) : lhs t = rhs (e t) := by simp only [lhs,rhs,agreement,e.symm_apply_apply]
  calc
    _ = ∑ t,lhs t := by
      change _ = ∑ t : (F × Fin 3) ⊕ H, lhs t
      rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
      rfl
    _ = ∑ t,rhs (e t) := Finset.sum_congr rfl (fun t _ => eq t)
    _ = ∑ s,rhs s := e.sum_comp _
    _ = _ := by rw [Fintype.sum_prod_type]; congr 1; funext k; rw [Fin.sum_univ_two]; rfl

/-- The two directed-incidence identities and dual connectedness in the forest
interface follow from unique dart coverage and positively oriented Euclidean faces. -/
def disk_of_darts [Fintype V] [DecidableEq F] (z : F → Fin 3 → V) (outer : H → V × V)
    (ends : E → V × V) (e : Darts F H ≃ E × Fin 2)
    (agreement : ∀ t,dartEnds z outer t = edgeSlot ends (e t))
    (coord : V → Point) (positive : ∀ f,0<twice (coord (z f 0)) (coord (z f 1)) (coord (z f 2)))
    (euler : Fintype.card V + Fintype.card F = Fintype.card E+1) : Disk V E F H := by
  have sides (f : F) (g : V → V → ℝ) :
      g (z f 0) (z f 1)+g (z f 1) (z f 2)+g (z f 2) (z f 0) =
       ∑ k,((if (dartDual e k).1 = some f then g (ends k).1 (ends k).2 else 0)+
            (if (dartDual e k).2 = some f then g (ends k).2 (ends k).1 else 0)) := by
    have h := dart_sum z outer ends e agreement (fun o x y => if o=some f then g x y else 0)
    simpa [Fin.sum_univ_three,←ite_add,add_assoc] using h
  refine ⟨ends,dartDual e,fun f => z f 0,fun f => z f 1,fun f => z f 2,outer,euler,?_,sides,?_⟩
  · let g (u v : V) := coord u 0*coord v 1-coord u 1*coord v 0
    apply dual_connected_of_positive ends (dartDual e) _ _ _ g (fun u v => by dsimp [g]; ring) _ (fun f => sides f g)
    intro f
    convert positive f using 1
    dsimp [twice,g]; ring
  · intro g
    have h := dart_sum z outer ends e agreement (fun _ x y => g x y)
    simpa [Fin.sum_univ_three,add_assoc] using h

/-- It suffices that each oriented edge is represented by exactly one geometric
dart and conversely. This builds the equivalence used by the construction above. -/
def dartsEquivOfCoverage (z : F → Fin 3 → V) (outer : H → V × V) (ends : E → V × V)
    (uniqueD : Function.Injective (dartEnds z outer)) (uniqueE : Function.Injective (edgeSlot ends))
    (cover : Set.range (dartEnds z outer)=Set.range (edgeSlot ends)) : Darts F H ≃ E × Fin 2 :=
  (Equiv.ofInjective _ uniqueD).trans
    ((Equiv.setCongr cover).trans (Equiv.ofInjective _ uniqueE).symm)

omit [Fintype E] [Fintype F] [Fintype H] in
theorem dartsEquiv_agrees (z : F → Fin 3 → V) (outer : H → V × V) (ends : E → V × V)
    (uniqueD : Function.Injective (dartEnds z outer)) (uniqueE : Function.Injective (edgeSlot ends))
    (cover : Set.range (dartEnds z outer)=Set.range (edgeSlot ends)) :
    ∀ t,dartEnds z outer t=edgeSlot ends (dartsEquivOfCoverage z outer ends uniqueD uniqueE cover t) := by
  intro t
  let q := Equiv.ofInjective _ uniqueE
  let d := (Equiv.setCongr cover) ((Equiv.ofInjective _ uniqueD) t)
  exact (congrArg Subtype.val (q.apply_symm_apply d)).symm

end
end FelixDisk.Planar
end

-- EarBarrier
section
namespace FelixDisk.Ear
open Set
abbrev XY := ℝ × ℝ
def height (p : XY) := p.1+p.2
def firstSpoke : XY := (1,0)
def secondSpoke : XY := (0,1)
def spoke := segment ℝ (0:XY) firstSpoke ∪ segment ℝ (0:XY) secondSpoke
def quadrant (p : XY) : Prop := 0≤p.1 ∧ 0≤p.2

private theorem side_mem {p : XY} (hp : min p.1 p.2=0) (hh : height p≤1) : p∈spoke := by
  have hq : 0 ≤ min p.1 p.2 := hp.ge
  have x := (le_min_iff.mp hq).1
  have y := (le_min_iff.mp hq).2
  change p.1+p.2≤1 at hh
  rcases le_total p.1 p.2 with H|H
  · rw [min_eq_left H] at hp
    right
    rw [segment_eq_image]
    refine ⟨p.2,⟨y,by linarith⟩,?_⟩
    ext <;> simp [secondSpoke,hp]
  · rw [min_eq_right H] at hp
    left
    rw [segment_eq_image]
    refine ⟨p.1,⟨x,by linarith⟩,?_⟩
    ext <;> simp [firstSpoke,hp]

private def along (x y : XY) (t : ℝ) : XY := (1-t) • x + t • y
private theorem along_X (x y : XY) (t : ℝ) : (along x y t).1=(1-t)*x.1+t*y.1 := rfl
private theorem along_Y (x y : XY) (t : ℝ) : (along x y t).2=(1-t)*x.2+t*y.2 := rfl
private theorem along_H (x y : XY) (t : ℝ) : height (along x y t)=height x+t*(height y-height x) := by
  simp only [height,along_X,along_Y];ring

/-- Walking along an edge from an outside endpoint towards a first-quadrant
point, at nondecreasing height, hits one of the two protected spokes.
The crossing takes place strictly inside the edge. -/
private theorem low_endpoint {x y : XY} {t : ℝ} (ht : t∈Ioo (0:ℝ) 1)
    (hx : height x≤height (along x y t)) (he : height (along x y t)≤1)
    (hi : 0 < (along x y t).1 ∧ 0 < (along x y t).2)
    (hfree : Disjoint (openSegment ℝ x y) spoke) : quadrant x := by
  by_contra h
  have hneg : min x.1 x.2 < 0 := lt_of_not_ge (fun hq => h (le_min_iff.mp hq))
  let f (s : ℝ) := min (along x y s).1 (along x y s).2
  have cf : Continuous f := by dsimp [f,along];fun_prop
  have hf0 : f 0 < 0 := by simpa [f,along] using hneg
  have hft : 0 < f t := lt_min hi.1 hi.2
  obtain ⟨s,hs,hs0⟩ := intermediate_value_Ioo ht.1.le cf.continuousOn (show (0:ℝ)∈Ioo (f 0) (f t) from ⟨hf0,hft⟩)
  have hh : 0≤height y-height x := by
    rw [along_H] at hx
    by_contra! no
    linarith [mul_neg_of_pos_of_neg ht.1 no]
  have hhs : height (along x y s)≤1 := by
    rw [along_H] at he ⊢
    linarith [mul_le_mul_of_nonneg_right hs.2.le hh]
  have hm : along x y s∈openSegment ℝ x y :=
    (openSegment_eq_image ℝ x y).symm ▸ ⟨s,⟨hs.1,hs.2.trans ht.2⟩,rfl⟩
  exact (Set.disjoint_left.mp hfree) hm (side_mem hs0 hhs)

/-- A segment disjoint from the two existing spokes that passes through the
positive wedge at height at most one has an endpoint in the closed wedge at
no greater height. -/
theorem endpoint_of_clear_edge {x y p : XY} (hp : p∈openSegment ℝ x y)
    (hi : 0 < p.1 ∧ 0 < p.2) (he : height p≤1) (hfree : Disjoint (openSegment ℝ x y) spoke) :
    (quadrant x ∧ height x≤height p) ∨ (quadrant y ∧ height y≤height p) := by
  by_cases hl : height x≤height p
  · left
    rw [openSegment_eq_image] at hp
    obtain ⟨t,ht,rfl⟩ := hp
    exact ⟨low_endpoint ht hl he hi hfree,hl⟩
  · right
    rw [openSegment_symm,openSegment_eq_image] at hp
    obtain ⟨s,hs,rfl⟩ := hp
    change ¬height x ≤ height (along y x s) at hl
    have H : height y ≤ height (along y x s) := by
      rw [along_H] at hl ⊢
      have hh : 0≤height x-height y := by
        by_contra! no
        linarith [mul_neg_of_pos_of_neg (sub_pos.mpr hs.2) no]
      linarith [mul_nonneg hs.1.le hh]
    exact ⟨low_endpoint hs H he hi (by rwa [openSegment_symm]),H⟩

/-- A cloud point nearest the tip in affine height is visible from the tip,
against any edge respecting the original spokes and this minimum. -/
theorem closest_clear {p x y : XY} (hpos : 0 < p.1 ∧ 0 < p.2) (Ph : height p≤1)
    (hfx : quadrant x → height p ≤ height x) (hfy : quadrant y → height p ≤ height y)
    (hfree : Disjoint (openSegment ℝ x y) spoke) :
    Disjoint (openSegment ℝ (0:XY) p) (openSegment ℝ x y) := by
  apply Set.disjoint_left.mpr
  intro z hz he
  rw [openSegment_eq_image] at hz
  obtain ⟨t,ht,rfl⟩ := hz
  simp only [smul_zero,zero_add] at he
  have X : 0 < (t • p).1 := mul_pos ht.1 hpos.1
  have Y : 0 < (t • p).2 := mul_pos ht.1 hpos.2
  have hh : height (t • p) < height p := by
    change t*p.1+t*p.2 < p.1+p.2
    nlinarith [mul_pos (sub_pos.mpr ht.2) (add_pos hpos.1 hpos.2)]
  rcases endpoint_of_clear_edge he ⟨X,Y⟩ (hh.le.trans Ph) hfree with H|H
  · exact (hh.trans_le (hfx H.1)).not_ge H.2
  · exact (hh.trans_le (hfy H.1)).not_ge H.2

end FelixDisk.Ear
end

-- EarWedge
section
namespace FelixDisk.Ear
open Set Finset

abbrev tip : XY := 0
def angleInterior (p : XY) : Prop := 0 < p.1 ∧ 0 < p.2

/-- Hypotheses provided by a maximal noncrossing straight-line graph, in a frame
in which the two chosen consecutive spokes are the coordinate unit segments. -/
structure WedgeGraph (W : Finset XY) (E : XY → XY → Prop) : Prop where
  end_mem : ∀ x y,E x y → x∈W ∧ y∈W
  spanned : tip∈W ∧ firstSpoke∈W ∧ secondSpoke∈W
  add_edge : ∀ p∈W,∀ q∈W,p≠q → (∀x y,E x y → x≠p → y≠p → x≠q → y≠q →
    Disjoint (openSegment ℝ p q) (openSegment ℝ x y)) → E p q
  symmetric : ∀ {x y}, E x y → E y x
  clear_spokes : ∀ x y,E x y → x≠tip → y≠tip → Disjoint (openSegment ℝ x y) spoke
  axisX : ∀q∈W,q.1=0 → q=tip ∨ q=secondSpoke
  axisY : ∀q∈W,q.2=0 → q=tip ∨ q=firstSpoke
  base : ∀q∈W,height q=1 → q=firstSpoke ∨ q=secondSpoke
  consecutive : ∀q,E tip q → ¬angleInterior q

theorem WedgeGraph.empty_inside {W E} (G : WedgeGraph W E) :
    ∀p∈W,angleInterior p → height p < 1 → False := by
  classical
  intro q hq qi qh
  let s := W.filter (fun p => angleInterior p ∧ height p < 1)
  obtain ⟨p,hp,hmin⟩ := s.exists_min_image height ⟨q,mem_filter.mpr ⟨hq,qi,qh⟩⟩
  have hw := (mem_filter.mp hp).1
  obtain ⟨pi,ph⟩ := (mem_filter.mp hp).2
  suffices H : E tip p from G.consecutive p H pi
  have hn : tip≠p := fun h => by rw [←h] at pi;exact lt_irrefl _ pi.1
  apply G.add_edge _ G.spanned.1 _ hw hn
  intro x y hxy hx hy _ _
  have P (z : XY) (hz : z∈W) (ho : z≠tip) (hq : quadrant z) : height p≤height z := by
    by_contra! h
    have hh : height z < 1 := h.trans ph
    have pos : angleInterior z := by
      constructor
      · apply lt_of_le_of_ne hq.1
        intro h0
        rcases G.axisX _ hz h0.symm with h|h
        · exact ho h
        · rw [h] at hh;norm_num [height,secondSpoke] at hh
      · apply lt_of_le_of_ne hq.2
        intro h0
        rcases G.axisY _ hz h0.symm with h|h
        · exact ho h
        · rw [h] at hh;norm_num [height,firstSpoke] at hh
    exact h.not_ge (hmin z (mem_filter.mpr ⟨hz,pos,hh⟩))
  exact closest_clear pi ph.le (P x (G.end_mem _ _ hxy).1 hx) (P y (G.end_mem _ _ hxy).2 hy) (G.clear_spokes _ _ hxy hx hy)

private theorem base_pt {p : XY} (hp : p∈openSegment ℝ firstSpoke secondSpoke) :
    angleInterior p ∧ height p=1 := by
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hp
  simpa [angleInterior,height,firstSpoke,secondSpoke,Prod.smul_fst,Prod.smul_snd] using And.intro (And.intro ha hb) hab

private theorem interior_ray {p v : XY} (hi : angleInterior p) (hp : p∈openSegment ℝ tip v) : angleInterior v := by
  obtain ⟨a,b,_,hb,_,rfl⟩ := hp
  obtain ⟨h1,h2⟩ := hi
  change 0 < a*0+b*v.1 at h1
  change 0 < a*0+b*v.2 at h2
  simp only [mul_zero,zero_add] at h1 h2
  exact ⟨pos_of_mul_pos_right h1 hb.le,pos_of_mul_pos_right h2 hb.le⟩

/-- A consecutive pair of spokes spanning a strictly convex wedge closes
to a three-cycle by an actual edge of the maximal graph. Its interior is empty. -/
theorem WedgeGraph.base_edge {W E} (G : WedgeGraph W E) : E firstSpoke secondSpoke := by
  apply G.add_edge _ G.spanned.2.1 _ G.spanned.2.2 (by norm_num [firstSpoke,secondSpoke])
  intro x y hxy hxA hyA hxB hyB
  apply Set.disjoint_left.mpr
  intro p hp he
  obtain ⟨pi,ph⟩ := base_pt hp
  by_cases hx : x=tip
  · subst x;exact G.consecutive y hxy (interior_ray pi he)
  by_cases hy : y=tip
  · subst y;rw [openSegment_symm] at he
    exact G.consecutive x (G.symmetric hxy) (interior_ray pi he)
  have force (z : XY) (hz : z∈W) (h0 : z≠tip) (hA : z≠firstSpoke) (hB : z≠secondSpoke)
      (hw : quadrant z ∧ height z≤height p) : False := by
    have hz1 : height z<1 := lt_of_le_of_ne (hw.2.trans_eq ph) (fun he => (G.base _ hz he).elim hA hB)
    have zi : angleInterior z := ⟨lt_of_le_of_ne hw.1.1 (fun h => (G.axisX _ hz h.symm).elim h0 hB),
      lt_of_le_of_ne hw.1.2 (fun h => (G.axisY _ hz h.symm).elim h0 hA)⟩
    exact G.empty_inside z hz zi hz1
  exact (endpoint_of_clear_edge he pi ph.le (G.clear_spokes x y hxy hx hy)).elim
    (force _ (G.end_mem _ _ hxy).1 hx hxA hxB) (force _ (G.end_mem _ _ hxy).2 hy hyA hyB)

end FelixDisk.Ear
end

-- EarFrame
section
namespace FelixDisk.Ear
open OMA.S_mo_163893

/-- Affine coordinates of a non-collinear wedge, without fixing an orientation. -/
theorem wedge_frame (o a b : Point) (hne : Ray.side o a b≠0) :
    ∃ e : XY ≃ᵃ[ℝ] Point, e 0=o ∧ e firstSpoke=a ∧ e secondSpoke=b := by
  let f : XY →ₗ[ℝ] Point :=
    { toFun := fun x => x.1 • (a-o)+x.2 • (b-o)
      map_add' := fun x y => by simp [add_smul];abel
      map_smul' := fun r x => by simp [smul_add,smul_smul] }
  have hi : Function.Injective f := by
    apply (LinearMap.ker_eq_bot.mp _)
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have hx0 := congrArg (fun z : Point => z 0) hx
    have hx1 := congrArg (fun z : Point => z 1) hx
    change x.1*(a 0-o 0)+x.2*(b 0-o 0)=0 at hx0
    change x.1*(a 1-o 1)+x.2*(b 1-o 1)=0 at hx1
    have h1 : x.1*Ray.side o a b=0 := by unfold Ray.side;linear_combination (b 1-o 1)*hx0-(b 0-o 0)*hx1
    have h2 : x.2*Ray.side o a b=0 := by unfold Ray.side;linear_combination (a 0-o 0)*hx1-(a 1-o 1)*hx0
    exact Prod.ext ((mul_eq_zero.mp h1).resolve_right hne) ((mul_eq_zero.mp h2).resolve_right hne)
  have eqdim : Module.finrank ℝ XY=Module.finrank ℝ Point := by simp [XY,Point,Module.finrank_prod]
  let L := LinearEquiv.ofBijective f ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank eqdim).mp hi⟩
  let e := L.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ Point o)
  refine ⟨e,?_,?_,?_⟩
  · change o+((0:ℝ) • (a-o)+(0:ℝ) • (b-o))=o
    simp
  · change o+((1:ℝ) • (a-o)+(0:ℝ) • (b-o))=a
    simp
  · change o+((0:ℝ) • (a-o)+(1:ℝ) • (b-o))=b
    simp

end FelixDisk.Ear
end

-- EarApply
section
open Set Finset Geometry OMA.S_mo_163893
namespace FelixDisk.Ear
open FelixDisk.Subdivision
open scoped Classical
noncomputable section

def frameEdge (e : XY ≃ᵃ[ℝ] Point) (K : SimplicialComplex ℝ Point) (x y : XY) : Prop :=
  x ≠ y ∧ ({e x,e y} : Finset Point) ∈ K.faces

theorem on_line {W : Finset Point} (gp : GeneralPosition W) {p a b : Point}
    (hp : p∈W) (ha : a∈W) (hb : b∈W) (h : p∈affineSpan ℝ ({a,b}:Set Point)) : p=a ∨ p=b := by
  let u : Finset Point := {p,a,b}
  have sub : u⊆W := by simp [u,Finset.insert_subset_iff,hp,ha,hb]
  have card : u.card≤3 := by
    have h1 := Finset.card_insert_le p ({a,b}:Finset Point)
    have h2 := Finset.card_insert_le a ({b}:Finset Point)
    simp only [Finset.card_singleton] at h2
    dsimp [u]; omega
  let s : Set u := {z | (z:Point)=a ∨ (z:Point)=b}
  have hi : ((↑) : u→Point) '' s = ({a,b}:Set Point) := by
    ext j
    constructor
    · rintro ⟨z,hz,rfl⟩; exact hz
    · rintro (hj|hj)
      · exact ⟨⟨a,by simp [u]⟩,Or.inl rfl,hj.symm⟩
      · change j=b at hj
        exact ⟨⟨b,by simp [u]⟩,Or.inr rfl,hj.symm⟩
  exact ((gp _ sub card).mem_affineSpan_iff (⟨p,by simp [u]⟩:u) s).mp (hi ▸ h)

theorem on_frame_line {W : Finset Point} (gp : GeneralPosition W) (e : XY ≃ᵃ[ℝ] Point)
    {p a b : XY} (hp : e p∈W) (ha : e a∈W) (hb : e b∈W) (t : ℝ)
    (he : p=AffineMap.lineMap a b t) : p=a ∨ p=b := by
  have hh : e p = AffineMap.lineMap (e a) (e b) t := he ▸ e.toAffineMap.apply_lineMap _ _ _
  exact (on_line gp hp ha hb (hh ▸ AffineMap.lineMap_mem_affineSpan_pair _ _ _)).imp (fun H => e.injective H) (fun H => e.injective H)

theorem frame_mem_open {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']
    (e : V ≃ᵃ[ℝ] V') {p a b : V} (h : p∈openSegment ℝ a b) : e p∈openSegment ℝ (e a) (e b) := by
  exact (image_openSegment ℝ e.toAffineMap a b) ▸ (Set.mem_image_of_mem e.toAffineMap h)

theorem frame_mem_seg {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']
    (e : V ≃ᵃ[ℝ] V') {p a b : V} (h : p∈segment ℝ a b) : e p∈segment ℝ (e a) (e b) := by
  exact (image_segment ℝ e.toAffineMap a b) ▸ (Set.mem_image_of_mem e.toAffineMap h)

/-- Pull the edges of a saturated complex into the coordinates of an ordered wedge. -/
theorem geometric_wedge {W : Finset Point} {K : SimplicialComplex ℝ Point}
    (e : XY ≃ᵃ[ℝ] Point) (hW : K.vertices=(W:Set Point)) (gp : GeneralPosition W)
    (hmax : ∀u:Finset Point,u.Nonempty → u⊆W → Independent u → (∀f∈K.faces,Fits u f) → u∈K.faces)
    (hA : frameEdge e K tip firstSpoke) (hB : frameEdge e K tip secondSpoke)
    (consec : ∀q, frameEdge e K tip q → ¬angleInterior q) :
    WedgeGraph (W.image e.symm) (frameEdge e K) := by
  have HW (x : XY) : x∈W.image e.symm ↔ e x∈W := by
    constructor
    · rintro hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      simpa using hy
    · intro h;exact Finset.mem_image.mpr ⟨e x,h,e.symm_apply_apply x⟩
  have ends (x y : XY) (h : frameEdge e K x y) : e x∈W ∧ e y∈W := by
    have v (z) (hz:z∈({e x,e y}:Finset Point)) : z∈W := by
      rw [←Finset.mem_coe,←hW]
      exact K.down_closed h.2 (Finset.singleton_subset_iff.mpr hz) (singleton_nonempty _)
    exact ⟨v _ (by simp),v _ (by simp)⟩
  obtain ⟨hO,h1⟩ := ends _ _ hA
  have h2 := (ends _ _ hB).2
  refine ⟨fun x y H => ⟨(HW x).mpr (ends x y H).1,(HW y).mpr (ends x y H).2⟩,
    ⟨(HW _).mpr hO,(HW _).mpr h1,(HW _).mpr h2⟩,?_,?_,?_,?_,?_,?_,consec⟩
  · intro p hp q hq hpq test
    refine ⟨hpq,edge_admissible_of_noncrossing hW gp hmax ((HW _).mp hp) ((HW _).mp hq)
      (fun h => hpq (e.injective h)) ?_⟩
    rintro c d hcd hed hpc hpd hqc hqd
    let x := e.symm c
    let y := e.symm d
    have ex : e x=c := e.apply_symm_apply c
    have ey : e y=d := e.apply_symm_apply d
    have hx (z : XY) (h:e z≠c) : x≠z := fun H => h (H ▸ ex)
    have hy (z : XY) (h:e z≠d) : y≠z := fun H => h (H ▸ ey)
    have H := test x y ⟨fun he => hcd (ex.symm.trans ((congrArg e he).trans ey)),by rwa [ex,ey]⟩
      (hx _ hpc) (hy _ hpd) (hx _ hqc) (hy _ hqd)
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have hpz : e.symm z∈openSegment ℝ p q := by simpa using frame_mem_open e.symm hz
    exact Set.disjoint_left.mp H hpz (frame_mem_open e.symm hz')
  · intro x y H;exact ⟨H.1.symm,by rw [Finset.pair_comm];exact H.2⟩
  · intro x y H hxo hyo
    have part (v : XY) (hv : frameEdge e K tip v) :
        Disjoint (openSegment ℝ x y) (segment ℝ tip v) := by
      have neq : ({e tip,e v}:Finset Point) ≠ {e x,e y} := by
        intro he
        have htip : e tip∈({e x,e y}:Finset Point) := he ▸ (by simp)
        simp [Ne.symm hxo,Ne.symm hyo] at htip
      have hc : ({e tip,e v}:Finset Point).card≤2 := by
        have HH := Finset.card_insert_le (e tip) ({e v}:Finset Point);simpa using HH
      have hdis := segment_avoids_compatible (fun he => H.1 (e.injective he)) hc neq
        (K.inter_subset_convexHull H.2 hv.2)
      apply Set.disjoint_left.mpr
      intro z hz hz'
      apply Set.disjoint_left.mp hdis (frame_mem_open e hz)
      simpa only [Finset.coe_insert,Finset.coe_singleton,convexHull_pair] using frame_mem_seg e hz'
    exact Set.disjoint_union_right.mpr ⟨part _ hA,part _ hB⟩
  · intro q hq hx
    apply on_frame_line gp e ((HW _).mp hq) hO h2 q.2
    ext <;> simp [AffineMap.lineMap_apply_module,secondSpoke,hx]
  · intro q hq hy
    apply on_frame_line gp e ((HW _).mp hq) hO h1 q.1
    ext <;> simp [AffineMap.lineMap_apply_module,firstSpoke,hy]
  · intro q hq ht
    apply on_frame_line gp e ((HW _).mp hq) h1 h2 q.2
    change q.1+q.2=1 at ht
    ext <;> simp [AffineMap.lineMap_apply_module,firstSpoke,secondSpoke]
    linarith

end
end FelixDisk.Ear
end

-- EarWindow
section
namespace FelixDisk.Ear
open Set Finset
open scoped Classical
noncomputable section

/-- The window triangle has corners S=(0,0), Q=(1,0), O=(0,1).
Its angular order from the viewing point O is x/(1-y). -/
def windowPoint (p : XY) : Prop := 0<p.1 ∧ 0≤p.2 ∧ height p≤1
def windowAngle (p : XY) : ℝ := p.1/(1-p.2)

private def stretch (t : ℝ) (ht : 0<t) : XY ≃ᵃ[ℝ] XY :=
  (show XY ≃ₗ[ℝ] XY from
    { toFun := fun p => (p.1/t,p.2)
      invFun := fun p => (p.1*t,p.2)
      left_inv := fun _ => Prod.ext (div_mul_cancel₀ _ ht.ne') rfl
      right_inv := fun _ => Prod.ext (mul_div_cancel_right₀ _ ht.ne') rfl
      map_add' := fun _ _ => Prod.ext (add_div _ _ _) rfl
      map_smul' := fun _ _ => Prod.ext (mul_div_assoc _ _ _) rfl }).toAffineEquiv

private theorem stretch_spoke {t : ℝ} (ht : 0<t) (ht1 : t≤1) {p : XY} (hp : stretch t ht p∈spoke) : p∈spoke := by
  rcases hp with h|h
  · left
    obtain ⟨a,b,ha,hb,hab,he⟩ := h
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    change a*0+b*1=p.1/t at hx
    change a*0+b*0=p.2 at hy
    have h1 : b=p.1/t := by linarith
    have hx1 : p.1=b*t := (eq_div_iff ht.ne').mp h1 |>.symm
    rw [segment_eq_image]
    refine ⟨b*t,⟨mul_nonneg hb ht.le,(mul_le_of_le_one_right hb ht1).trans (by linarith)⟩,?_⟩
    ext <;> simp [firstSpoke] <;> linarith
  · right
    obtain ⟨a,b,ha,hb,hab,he⟩ := h
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    change a*0+b*0=p.1/t at hx
    change a*0+b*1=p.2 at hy
    have hx0 : p.1=0 := (div_eq_zero_iff.mp (show p.1/t=0 by linarith)).resolve_right ht.ne'
    refine ⟨a,b,ha,hb,hab,?_⟩
    ext <;> simp [secondSpoke,hx0]
    linarith

private theorem stretch_clear {t : ℝ} (ht : 0<t) (ht1 : t≤1) {x y : XY}
    (h : Disjoint (openSegment ℝ x y) spoke) :
    Disjoint (openSegment ℝ (stretch t ht x) (stretch t ht y)) spoke := by
  apply Set.disjoint_left.mpr
  intro w hw hsp
  let e := stretch t ht
  have hw' : e.symm w∈openSegment ℝ x y := by simpa [e] using frame_mem_open e.symm hw
  exact Set.disjoint_left.mp h hw' (stretch_spoke ht ht1 (by simpa [e] using hsp))

theorem minimum_window_visible {W : Finset XY} {E : XY→XY→Prop}
    (hQ : firstSpoke∈W)
    (ends : ∀x y,E x y → x∈W ∧ y∈W)
    (base : ∀x∈W,x.1=0 → 0≤x.2 → x.2≤1 → x=secondSpoke)
    (line : ∀p∈W,windowPoint p → ∀x∈W,x.1*(1-p.2)=p.1*(1-x.2) → x=secondSpoke ∨ x=p)
    (safe : ∀x y,E x y → x≠secondSpoke → y≠secondSpoke →
      (x.2=0 ∧ y.2=0) ∨ Disjoint (openSegment ℝ x y) spoke) :
    ∃ p∈W,windowPoint p ∧ ∀x y,E x y → x≠secondSpoke → y≠secondSpoke → x≠p → y≠p →
      Disjoint (openSegment ℝ secondSpoke p) (openSegment ℝ x y) := by
  let G := W.filter windowPoint
  have hQ' : firstSpoke∈G := Finset.mem_filter.mpr ⟨hQ,by norm_num [windowPoint,firstSpoke,height]⟩
  obtain ⟨p,hp,hm⟩ := G.exists_min_image windowAngle ⟨_,hQ'⟩
  obtain ⟨hpW,hp1,hp2,hpH⟩ := Finset.mem_filter.mp hp
  change p.1+p.2 ≤ 1 at hpH
  have hpy : 0<1-p.2 := by linarith
  let t := windowAngle p
  have ht : 0<t := div_pos hp1 hpy
  have ht1 : t≤1 := (div_le_one hpy).mpr (by linarith)
  have hpangle : p.1=t*(1-p.2) := (div_mul_cancel₀ _ hpy.ne').symm
  refine ⟨p,hpW,⟨hp1,hp2,hpH⟩,?_⟩
  intro x y hxy hxO hyO hxp hyp
  apply Set.disjoint_left.mpr
  intro z hz hzz
  obtain ⟨a,b,ha,hb,hab,he⟩ := hz
  have hz1 := congrArg Prod.fst he
  have hz2 := congrArg Prod.snd he
  change a*0+b*p.1=z.1 at hz1
  change a*1+b*p.2=z.2 at hz2
  have hzX : 0<z.1 := by nlinarith [mul_pos hb hp1]
  have hzY : 0<z.2 := by nlinarith [mul_nonneg hb.le hp2]
  rcases safe x y hxy hxO hyO with hflat|hclear
  · obtain ⟨a',b',_,_,_,he'⟩ := hzz
    have hh := congrArg Prod.snd he'
    change a'*x.2+b'*y.2=z.2 at hh
    rw [hflat.1,hflat.2] at hh; linarith
  have hzs : height (stretch t ht z)=1 := by
    change z.1/t+z.2=1
    apply (eq_sub_iff_add_eq).mp
    apply (div_eq_iff ht.ne').mpr
    nlinarith [congrArg (fun r : ℝ => b*r) hpangle,congrArg (fun r : ℝ => t*r) hz2,
      congrArg (fun r : ℝ => t*r) hab]
  have impossible (r : XY) (hr : r∈W) (hrO : r≠secondSpoke) (hrp : r≠p)
      (H : quadrant (stretch t ht r) ∧ height (stretch t ht r)≤height (stretch t ht z)) : False := by
    rw [hzs] at H
    obtain ⟨⟨hX,hY⟩,hh⟩ := H
    change 0≤r.1/t at hX
    change 0≤r.2 at hY
    change r.1/t+r.2≤1 at hh
    have hRy : r.2≤1 := by linarith
    have hRx : 0<r.1 := lt_of_le_of_ne (nonneg_of_mul_nonneg_left (b:=t⁻¹) (by simpa [div_eq_mul_inv] using hX) (inv_pos.mpr ht))
      (fun he => hrO (base _ hr he.symm hY hRy))
    have hRy' : 0<1-r.2 := by linarith [div_pos hRx ht]
    have hraw := (div_le_iff₀ ht).mp (show r.1/t≤1-r.2 by linarith)
    have hR : windowPoint r := ⟨hRx,hY,by
      change r.1+r.2≤1
      linarith [mul_le_of_le_one_right hRy'.le ht1]⟩
    have hm' := hm r (Finset.mem_filter.mpr ⟨hr,hR⟩)
    change t≤r.1/(1-r.2) at hm'
    have eqr : r.1=t*(1-r.2) := by linarith [(le_div_iff₀ hRy').mp hm']
    apply (line p hpW ⟨hp1,hp2,hpH⟩ r hr ?_).elim hrO hrp
    rw [eqr,hpangle];ring
  have hh := endpoint_of_clear_edge (frame_mem_open (stretch t ht) hzz)
    (⟨div_pos hzX ht,hzY⟩ : 0<(stretch t ht z).1 ∧ 0<(stretch t ht z).2) hzs.le (stretch_clear ht ht1 hclear)
  exact hh.elim (impossible x (ends _ _ hxy).1 hxO hxp) (impossible y (ends _ _ hxy).2 hyO hyp)

end
end FelixDisk.Ear
end

-- EarFirst
section
open Set Finset Geometry OMA.S_mo_163893
namespace FelixDisk.Ear
open FelixDisk.Subdivision
open scoped Classical
noncomputable section

/-- The open part of a ray before its first obstacle meets no obstacle. -/
theorem first_hit {C : Set Point} (hC : IsClosed C) {o p : Point} (hO : o∉C)
    (hit : ∃t∈Ioo (0:ℝ) 1, AffineMap.lineMap o p t∈C) :
    ∃s∈Ioo (0:ℝ) 1, AffineMap.lineMap o p s∈C ∧
      Disjoint (openSegment ℝ o (AffineMap.lineMap o p s)) C := by
  obtain ⟨t,ht,htC⟩ := hit
  let I := Icc (0:ℝ) t ∩ (AffineMap.lineMap o p ⁻¹' C)
  have closed : IsClosed I := isClosed_Icc.inter (hC.preimage AffineMap.lineMap_continuous)
  have htI : t∈I := ⟨⟨ht.1.le,le_rfl⟩,htC⟩
  have bound : BddBelow I := ⟨0,fun _ h => h.1.1⟩
  let s := sInf I
  have hs : s∈I := closed.csInf_mem ⟨t,htI⟩ bound
  have spos : 0<s := lt_of_le_of_ne hs.1.1 (fun h => hO (by simpa [←h] using hs.2))
  refine ⟨s,⟨spos,hs.1.2.trans_lt ht.2⟩,hs.2,Set.disjoint_left.mpr ?_⟩
  intro x hx hxC
  rw [openSegment_eq_image_lineMap] at hx
  obtain ⟨u,hu,rfl⟩ := hx
  have hcmp : AffineMap.lineMap o (AffineMap.lineMap o p s) u = AffineMap.lineMap o p (u*s) := by
    exact AffineMap.lineMap_lineMap_right _ _ _ _
  rw [hcmp] at hxC
  have hlt : u*s<s := mul_lt_of_lt_one_left spos hu.2
  exact hlt.not_ge (csInf_le bound ⟨⟨mul_nonneg hu.1.le spos.le,hlt.le.trans hs.1.2⟩,hxC⟩)

def supportEdge (K : SimplicialComplex ℝ Point) (x y : Point) : Prop :=
  x≠y ∧ ({x,y}:Finset Point)∈K.faces

def obstacles (K : SimplicialComplex ℝ Point) (W : Finset Point) (o : Point) : Set Point :=
  ⋃ e ∈ ((W×ˢW).filter fun e => supportEdge K e.1 e.2 ∧ e.1≠o ∧ e.2≠o), segment ℝ e.1 e.2

theorem obstacles_closed (K : SimplicialComplex ℝ Point) (W : Finset Point) (o : Point) :
    IsClosed (obstacles K W o) :=
  Set.Finite.isClosed_biUnion (Finset.finite_toSet _) (fun _ _ => by
    rw [segment_eq_image_lineMap];exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed)

theorem in_obstacles {K W o z} : z∈obstacles K W o ↔ ∃x∈W,∃y∈W,
    supportEdge K x y ∧ x≠o ∧ y≠o ∧ z∈segment ℝ x y := by
  simp only [obstacles,mem_iUnion,Finset.mem_filter,Finset.mem_product]
  constructor
  · rintro ⟨⟨x,y⟩,⟨⟨hx,hy⟩,H,hxo,hyo⟩,hz⟩
    exact ⟨x,hx,y,hy,H,hxo,hyo,hz⟩
  · rintro ⟨x,hx,y,hy,H,hxo,hyo,hz⟩
    exact ⟨(x,y),⟨⟨hx,hy⟩,H,hxo,hyo⟩,hz⟩

theorem obstacle_origin {W : Finset Point} {K : SimplicialComplex ℝ Point}
    (hW : K.vertices=(W:Set Point)) {o:Point} (ho:o∈W) : o∉obstacles K W o := by
  intro h
  obtain ⟨x,_,y,_,hxy,hxo,hyo,h⟩ := in_obstacles.mp h
  have hov : o∈K.vertices := by rwa [hW]
  have h' := (K.vertex_mem_convexHull_iff hov hxy.2).mp (by
    simpa only [Finset.coe_insert,Finset.coe_singleton,convexHull_pair] using h)
  simp [Ne.symm hxo,Ne.symm hyo] at h'

/-- In the plane a vanishing signed determinant puts the third point on the line. -/
theorem side_zero_line {a b c : Point} (hab : a≠b) (h : FelixDisk.Ray.side a b c=0) :
    c∈affineSpan ℝ ({a,b}:Set Point) := by
  unfold FelixDisk.Ray.side at h
  suffices ∃t : ℝ, c = AffineMap.lineMap a b t by
    obtain ⟨t,ht⟩ := this
    exact ht ▸ AffineMap.lineMap_mem_affineSpan_pair _ _ _
  by_cases h0 : b 0-a 0=0
  · have h1 : b 1-a 1≠0 := by
      intro h1
      apply hab;ext i;fin_cases i <;> dsimp <;> linarith
    use (c 1-a 1)/(b 1-a 1)
    have hc0 : c 0-a 0=0 := by
      apply (mul_eq_zero.mp (show (b 1-a 1)*(c 0-a 0)=0 by rw [h0] at h; linarith)).resolve_left h1
    ext i;fin_cases i <;> simp only [AffineMap.lineMap_apply_module',PiLp.add_apply,PiLp.smul_apply,
      PiLp.sub_apply,smul_eq_mul] <;> dsimp <;> field_simp <;> nlinarith
  · use (c 0-a 0)/(b 0-a 0)
    ext i;fin_cases i <;> simp only [AffineMap.lineMap_apply_module',PiLp.add_apply,PiLp.smul_apply,
      PiLp.sub_apply,smul_eq_mul] <;> dsimp <;> field_simp <;> nlinarith


end
end FelixDisk.Ear
end

-- EarSight
section
open Set Finset Geometry OMA.S_mo_163893
namespace FelixDisk.Ear
open FelixDisk.Subdivision
open scoped Classical
noncomputable section

theorem windowMem {W : Finset Point} {e : XY ≃ᵃ[ℝ] Point} {x : XY} : x∈W.image e.symm ↔ e x∈W := by
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    simpa using hy
  · intro h;exact Finset.mem_image.mpr ⟨_,h,e.symm_apply_apply _⟩

theorem frameEnds {W : Finset Point} {K : SimplicialComplex ℝ Point}
    (hW : K.vertices=(W:Set Point)) {e : XY ≃ᵃ[ℝ] Point} {x y : XY} (h : frameEdge e K x y) :
    x∈W.image e.symm ∧ y∈W.image e.symm := by
  have v (z) (hz:z∈({e x,e y}:Finset Point)) : z∈W := by
    rw [←Finset.mem_coe,←hW]
    exact K.down_closed h.2 (Finset.singleton_subset_iff.mpr hz) (singleton_nonempty _)
  exact ⟨windowMem.mpr (v _ (by simp)),windowMem.mpr (v _ (by simp))⟩

theorem frameSaturated {W : Finset Point} {K : SimplicialComplex ℝ Point}
    (hW : K.vertices=(W:Set Point)) (gp : GeneralPosition W)
    (hmax : ∀u:Finset Point,u.Nonempty → u⊆W → Independent u → (∀f∈K.faces,Fits u f) → u∈K.faces)
    (e : XY ≃ᵃ[ℝ] Point) {p q : XY} (hp : p∈W.image e.symm) (hq : q∈W.image e.symm) (hpq : p≠q)
    (test : ∀x y,frameEdge e K x y → x≠p → y≠p → x≠q → y≠q →
      Disjoint (openSegment ℝ p q) (openSegment ℝ x y)) : frameEdge e K p q := by
  refine ⟨hpq,edge_admissible_of_noncrossing hW gp hmax (windowMem.mp hp) (windowMem.mp hq)
    (fun h => hpq (e.injective h)) ?_⟩
  rintro c d hcd hed hpc hpd hqc hqd
  let x := e.symm c
  let y := e.symm d
  have ex : e x=c := e.apply_symm_apply c
  have ey : e y=d := e.apply_symm_apply d
  have hx (z : XY) (h:e z≠c) : x≠z := fun H => h (H ▸ ex)
  have hy (z : XY) (h:e z≠d) : y≠z := fun H => h (H ▸ ey)
  have H := test x y ⟨fun he => hcd (ex.symm.trans ((congrArg e he).trans ey)),by rwa [ex,ey]⟩
    (hx _ hpc) (hy _ hpd) (hx _ hqc) (hy _ hqd)
  apply Set.disjoint_left.mpr
  intro z hz hz'
  have hpz : e.symm z∈openSegment ℝ p q := by simpa using frame_mem_open e.symm hz
  exact Set.disjoint_left.mp H hpz (frame_mem_open e.symm hz')

theorem window_neighbor {W : Finset Point} {K : SimplicialComplex ℝ Point}
    (hW : K.vertices=(W:Set Point)) (gp : GeneralPosition W)
    (hmax : ∀u:Finset Point,u.Nonempty → u⊆W → Independent u → (∀f∈K.faces,Fits u f) → u∈K.faces)
    (e : XY ≃ᵃ[ℝ] Point) (hO : e secondSpoke∈W) (hQ : e firstSpoke∈W)
    (hBase : ∀x∈W.image e.symm,x.1=0 → 0≤x.2 → x.2≤1 → x=secondSpoke)
    (hSafe : ∀x y,frameEdge e K x y → x≠secondSpoke → y≠secondSpoke →
      (x.2=0 ∧ y.2=0) ∨ Disjoint (openSegment ℝ x y) spoke) :
    ∃ q : XY, e q∈W ∧ frameEdge e K secondSpoke q ∧ windowPoint q := by
  have hO' : secondSpoke∈W.image e.symm := windowMem.mpr hO
  have line (p : XY) (hp : p∈W.image e.symm) (pH : windowPoint p)
      (x : XY) (hx : x∈W.image e.symm) (h : x.1*(1-p.2)=p.1*(1-x.2)) : x=secondSpoke ∨ x=p := by
    apply on_frame_line gp e (windowMem.mp hx) hO (windowMem.mp hp) (x.1/p.1)
    have pn : p.1≠0 := pH.1.ne'
    ext <;> simp [secondSpoke,AffineMap.lineMap_apply_module] <;> field_simp
    linarith
  obtain ⟨q,hq,hqP,ht⟩ := minimum_window_visible (windowMem.mpr hQ)
    (fun _ _ h => frameEnds hW h) hBase line hSafe
  exact ⟨q,windowMem.mp hq,frameSaturated hW gp hmax e hO' hq
    (fun h => by rw [←h] at hqP;exact lt_irrefl _ hqP.1) ht,hqP⟩

theorem functional_window {e : XY ≃ᵃ[ℝ] Point} {q : XY} (hq : windowPoint q)
    (L : Point →ₗ[ℝ] ℝ) (hS : L (e secondSpoke)<L (e tip)) (hQ : L (e secondSpoke)<L (e firstSpoke)) :
    L (e secondSpoke)<L (e q) := by
  let f := L.toAffineMap.comp e.toAffineMap
  have fm (p : XY) : f p = f 0+ p.1*(f firstSpoke-f 0)+p.2*(f secondSpoke-f 0) := by
    have he : p = p.1 • firstSpoke + p.2 • secondSpoke := by ext <;> simp [firstSpoke,secondSpoke]
    have h1 := f.map_vadd (0:XY) firstSpoke
    have h2 := f.map_vadd (0:XY) secondSpoke
    have hp := f.map_vadd (0:XY) (p.1 • firstSpoke+p.2 • secondSpoke)
    simp only [vadd_eq_add,add_zero,map_add,map_smul,smul_eq_mul] at hp h1 h2
    rw [←he] at hp
    rw [hp,h1,h2];ring
  change f secondSpoke<f q
  change f secondSpoke<f 0 at hS
  change f secondSpoke<f firstSpoke at hQ
  obtain ⟨hx,_,hh⟩ := hq
  change q.1+q.2≤1 at hh
  rw [fm q]
  nlinarith [mul_pos hx (sub_pos.mpr hQ),mul_nonneg (show 0≤1-q.1-q.2 by linarith) (sub_nonneg.mpr hS.le)]

end
end FelixDisk.Ear
end

-- EarGuard
section
open Set Finset Geometry OMA.S_mo_163893
namespace FelixDisk.Ear
open FelixDisk.Subdivision
open scoped Classical
noncomputable section

theorem window_safe {W : Finset Point} {K : SimplicialComplex ℝ Point}
    (hW : K.vertices=(W:Set Point)) (e : XY ≃ᵃ[ℝ] Point) {r : Point}
    (ed : supportEdge K (e firstSpoke) r) (hit : e tip∈openSegment ℝ (e firstSpoke) r)
    (hO : e secondSpoke∈W)
    (clear : Disjoint (openSegment ℝ (e secondSpoke) (e tip)) (obstacles K W (e secondSpoke))) :
    ∀x y,frameEdge e K x y → x≠secondSpoke → y≠secondSpoke →
      (x.2=0 ∧ y.2=0) ∨ Disjoint (openSegment ℝ x y) spoke := by
  have hr : (e.symm r).2=0 := by
    have H : tip∈openSegment ℝ firstSpoke (e.symm r) := by simpa using frame_mem_open e.symm hit
    obtain ⟨a,b,_,hb,_,he⟩ := H
    have y := congrArg Prod.snd he
    change a*0+b*(e.symm r).2=0 at y
    exact (mul_eq_zero.mp (by simpa using y)).resolve_left hb.ne'
  intro x y he hx hy
  let f : Finset Point := {e x,e y}
  let b : Finset Point := {e firstSpoke,r}
  by_cases same : b=f
  · left
    have flat (z : XY) (hz:e z∈f) : z.2=0 := by
      rw [←same] at hz
      rcases Finset.mem_insert.mp hz with h|h
      · rw [e.injective h]; rfl
      · have eqr : e z=r := Finset.mem_singleton.mp h
        have hzr : z=e.symm r := e.injective (eqr.trans (e.apply_symm_apply r).symm)
        rwa [hzr]
    exact ⟨flat x (by simp [f]),flat y (by simp [f])⟩
  · right
    have card : b.card≤2 := by simpa [b] using Finset.card_insert_le (e firstSpoke) ({r}:Finset Point)
    have D := segment_avoids_compatible (fun H => he.1 (e.injective H)) card same (K.inter_subset_convexHull he.2 ed.2)
    have avoid : Disjoint (openSegment ℝ (e x) (e y)) (segment ℝ (e firstSpoke) r) := by
      simpa only [b,Finset.coe_insert,Finset.coe_singleton,convexHull_pair] using D
    have hblock : e tip∈segment ℝ (e firstSpoke) r := openSegment_subset_segment ℝ _ _ hit
    apply Set.disjoint_left.mpr
    intro z hz hsp
    have eh := frame_mem_open e hz
    have zO : e z∈obstacles K W (e secondSpoke) := in_obstacles.mpr
      ⟨e x,windowMem.mp (frameEnds hW he).1,e y,windowMem.mp (frameEnds hW he).2,
      ⟨fun h => he.1 (e.injective h),he.2⟩,fun h => hx (e.injective h),fun h => hy (e.injective h),
      openSegment_subset_segment ℝ _ _ eh⟩
    rcases hsp with h|h
    · exact Set.disjoint_left.mp avoid eh
        ((convex_segment (e firstSpoke) r).segment_subset hblock (left_mem_segment ℝ _ _) (frame_mem_seg e h))
    · have zseg := frame_mem_seg e h
      rw [segment_symm] at zseg
      by_cases h1 : e secondSpoke=e z
      · exact obstacle_origin hW hO (h1.symm ▸ zO)
      by_cases h2 : e tip=e z
      · exact Set.disjoint_left.mp avoid eh (h2 ▸ hblock)
      exact Set.disjoint_left.mp clear (mem_openSegment_of_ne_left_right h1 h2 zseg) zO

end
end FelixDisk.Ear
end

-- EarHalfPlane
section
open Set Finset Geometry OMA.S_mo_163893
namespace FelixDisk.Ear
open FelixDisk.Subdivision
open scoped Classical
noncomputable section

private theorem le_on_segment (L : Point→ₗ[ℝ] ℝ) {a b s:Point} {t:ℝ}
    (ha:L a≤t) (hb:L b≤t) (hs:s∈segment ℝ a b) : L s≤t := by
  obtain ⟨u,v,hu,hv,huv,rfl⟩ := hs
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left ha hu,mul_le_mul_of_nonneg_left hb hv,
    congrArg (fun z:ℝ => z*t) huv]

private theorem after_hit {W : Finset Point} {K : SimplicialComplex ℝ Point}
    (hW : K.vertices=(W:Set Point)) (gp : GeneralPosition W)
    (hmax : ∀u:Finset Point,u.Nonempty → u⊆W → Independent u → (∀f∈K.faces,Fits u f) → u∈K.faces)
    (L : Point→ₗ[ℝ] ℝ) {o p s q r : Point} (ho:o∈W) (hp:p∈W) (hq:q∈W) (hr:r∈W)
    (ed : supportEdge K q r) (oq : o≠q) (that : o≠r)
    (S : s∈openSegment ℝ q r) (Sop : s∈segment ℝ o p)
    (ltS : L o<L s) (ltP : L s<L p) (ltQ : L o<L q)
    (clear : Disjoint (openSegment ℝ o s) (obstacles K W o)) :
    ∃ j∈W,({o,j}:Finset Point)∈K.faces ∧ L o<L j := by
  have sq : s≠q := fun he => ed.1 (left_mem_openSegment_iff.mp (he ▸ S))
  have sqr := openSegment_subset_segment ℝ _ _ S
  have sl : s∈affineSpan ℝ ({q,r}:Set Point) := by
    apply convexHull_subset_affineSpan ({q,r}:Set Point)
    rwa [convexHull_pair]
  have det : FelixDisk.Ray.side s q o≠0 := by
    intro he
    have oo := side_zero_line sq he
    have inc : affineSpan ℝ ({s,q}:Set Point)≤affineSpan ℝ {q,r} :=
      affineSpan_le.mpr (by rintro z (hh|hh); exact hh ▸ sl; exact hh ▸ mem_affineSpan ℝ (Set.mem_insert _ _))
    exact (on_line gp ho hq hr (inc oo)).elim oq that
  obtain ⟨e,hs,h1,h2⟩ := wedge_frame s q o det
  have axis (x : XY) (hx:x∈W.image e.symm) (hx0:x.1=0) (hlo:0≤x.2) (hup:x.2≤1) : x=secondSpoke := by
    have xx : x = AffineMap.lineMap tip secondSpoke x.2 := by
      ext <;> simp [AffineMap.lineMap_apply_module,secondSpoke,hx0]
    have xe : e x=AffineMap.lineMap s o x.2 := by
      calc
        e x=e (AffineMap.lineMap tip secondSpoke x.2) := congrArg e xx
        _=AffineMap.lineMap (e tip) (e secondSpoke) x.2 := e.toAffineMap.apply_lineMap _ _ _
        _=_ := by rw [hs,h2]
    have pos : e x∈segment ℝ s o := xe ▸ lineMap_mem_segment ℝ _ _ ⟨hlo,hup⟩
    have op : e x∈segment ℝ o p := (convex_segment o p).segment_subset Sop (left_mem_segment ℝ _ _) pos
    have ol : e x∈affineSpan ℝ ({o,p}:Set Point) := by
      apply convexHull_subset_affineSpan ({o,p}:Set Point); rwa [convexHull_pair]
    rcases on_line gp (windowMem.mp hx) ho hp ol with H|H
    · exact e.injective (H.trans h2.symm)
    · have hh := le_on_segment L le_rfl ltS.le pos
      rw [H] at hh; linarith
  have edge : supportEdge K (e firstSpoke) r := h1 ▸ ed
  have hit : e tip∈openSegment ℝ (e firstSpoke) r := by rwa [hs,h1]
  have hold : Disjoint (openSegment ℝ (e secondSpoke) (e tip)) (obstacles K W (e secondSpoke)) := by rwa [hs,h2]
  obtain ⟨z,hzW,hed,hz⟩ := window_neighbor hW gp hmax e (h2 ▸ ho) (h1 ▸ hq) axis (window_safe hW e edge hit (h2 ▸ ho) hold)
  refine ⟨e z,hzW,by simpa only [←h2] using hed.2,?_⟩
  rw [←h2]
  exact functional_window hz L (by rwa [h2,hs]) (by rwa [h2,h1])

/-- Every side of a line through a vertex which contains any vertex of the cloud
also contains a neighbor in the saturated, straight-line, general-position complex. -/
theorem improving_neighbor {W : Finset Point} {K : SimplicialComplex ℝ Point}
    (hW : K.vertices=(W:Set Point)) (gp : GeneralPosition W)
    (hmax : ∀u:Finset Point,u.Nonempty → u⊆W → Independent u → (∀f∈K.faces,Fits u f) → u∈K.faces)
    (L : Point→ₗ[ℝ] ℝ) {o : Point} (ho:o∈W) (hp : ∃p∈W,L o<L p) :
    ∃ j∈W,({o,j}:Finset Point)∈K.faces ∧ L o<L j := by
  obtain ⟨p,hp,hop⟩ := hp
  by_cases ed : ({o,p}:Finset Point)∈K.faces
  · exact ⟨p,hp,ed,hop⟩
  have notclear : ∃t∈Set.Ioo (0:ℝ) 1,AffineMap.lineMap o p t∈obstacles K W o := by
    by_contra! hh
    apply ed (edge_admissible_of_noncrossing hW gp hmax ho hp (fun he => hop.ne (congrArg L he)) ?_)
    intro x y hxy hface hox hoy _ _
    have Wof (u) (hu:u∈({x,y}:Finset Point)) : u∈W := by
      rw [←Finset.mem_coe,←hW]
      exact K.down_closed hface (Finset.singleton_subset_iff.mpr hu) (singleton_nonempty _)
    apply Set.disjoint_left.mpr
    intro z hz H
    rw [openSegment_eq_image_lineMap] at hz
    obtain ⟨t,ht,rfl⟩ := hz
    exact hh t ht (in_obstacles.mpr ⟨x,Wof _ (by simp),y,Wof _ (by simp),
      ⟨hxy,hface⟩,hox.symm,hoy.symm,openSegment_subset_segment ℝ _ _ H⟩)
  obtain ⟨t,ht,hob,hclear⟩ := first_hit (obstacles_closed K W o) (obstacle_origin hW ho) notclear
  let s := AffineMap.lineMap o p t
  have hs : s∈segment ℝ o p := lineMap_mem_segment ℝ _ _ ⟨ht.1.le,ht.2.le⟩
  have ls : L s=(1-t)*L o+t*L p := by simp [s,AffineMap.lineMap_apply_module]
  have ltS : L o<L s := by nlinarith [mul_pos ht.1 (sub_pos.mpr hop)]
  have ltP : L s<L p := by nlinarith [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr hop)]
  have hnot : s∉W := by
    intro H
    have sl : s ∈ affineSpan ℝ ({o,p}:Set Point) := AffineMap.lineMap_mem_affineSpan_pair _ _ _
    rcases on_line gp H ho hp sl with he|he <;> rw [he] at ltS ltP <;> linarith
  obtain ⟨x,hx,y,hy,hed,hxo,hyo,hsxy⟩ := in_obstacles.mp hob
  have os : s∈openSegment ℝ x y := mem_openSegment_of_ne_left_right (fun he => hnot (he ▸ hx)) (fun he => hnot (he ▸ hy)) hsxy
  by_cases lx : L o<L x
  · exact after_hit hW gp hmax L ho hp hx hy hed hxo.symm hyo.symm os hs ltS ltP lx hclear
  · have ly : L o<L y := lt_of_not_ge (fun H => ltS.not_ge (le_on_segment L (not_lt.mp lx) H hsxy))
    have sw : supportEdge K y x := ⟨hed.1.symm,by rw [Finset.pair_comm];exact hed.2⟩
    exact after_hit hW gp hmax L ho hp hy hx sw hyo.symm hxo.symm (by rwa [openSegment_symm]) hs ltS ltP ly hclear

end
end FelixDisk.Ear
end

-- PrepFillTriangle
section
namespace FelixDisk.Subdivision
open Set Finset Geometry OMA.S_mo_163893
open scoped Classical
noncomputable section

private theorem simplex_proper_disjoint {t g : Finset Point} (ht : t.card = 3)
    (hi : Independent t) (hgt : g ⊆ t) (hg : g.card ≤ 2) :
    Disjoint (interior (convexHull ℝ (t:Set Point))) (convexHull ℝ (g:Set Point)) := by
  have htop := hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Point,ht])
  let b : AffineBasis (↥t) ℝ Point := ⟨Subtype.val,hi,htop⟩
  have hr : range b = (t:Set Point) := Subtype.range_val
  obtain ⟨v,hvt,hvg⟩ : ∃ v∈t,v∉g := by
    by_contra! h
    have hle := Finset.card_le_card h
    omega
  let j : ↥t := ⟨v,hvt⟩
  have hide : convexHull ℝ (g:Set Point) ⊆ (b.coord j) ⁻¹' Iic 0 := by
    apply convexHull_min _ ((convex_Iic (0:ℝ)).affine_preimage (b.coord j))
    intro p hp
    let l : ↥t := ⟨p,hgt hp⟩
    have hne : j≠l := by
      intro he
      have heq : v=p := congrArg Subtype.val he
      exact hvg (heq ▸ hp)
    change b.coord j (b l) ≤ 0
    rw [b.coord_apply_ne hne]
  apply Set.disjoint_left.mpr
  intro x hx hg'
  rw [←hr,b.interior_convexHull] at hx
  exact (hx j).not_ge (hide hg')

private theorem nonempty_of_in_hull {x : Point} {g : Finset Point}
    (hx : x ∈ convexHull ℝ (g:Set Point)) : g.Nonempty := by
  by_contra hn
  simp [Finset.not_nonempty_iff_eq_empty.mp hn] at hx

/-- If every side of a triangle occurs in the complex, no edge can reach its open interior
unless a vertex of the complex occurs inside the closed triangle away from its own corners. -/
private theorem existing_edge_misses {K : SimplicialComplex ℝ Point} {t g : Finset Point}
    (ht : t.card=3) (hi : Independent t) (hside : ∀ u ⊆ t, u.Nonempty → u.card ≤ 2 → u ∈ K.faces)
    (hempty : ∀ x ∈ K.vertices, x ∈ convexHull ℝ (t:Set Point) → x ∈ t)
    (hgf : g ∈ K.faces) (hg : g.card ≤ 2) :
    Disjoint (interior (convexHull ℝ (t:Set Point))) (convexHull ℝ (g:Set Point)) := by
  let T := convexHull ℝ (t:Set Point)
  have hcl : IsClosed T := (t.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hvertex (p) (hp : p ∈ g) : p ∈ K.vertices :=
    K.down_closed hgf (Finset.singleton_subset_iff.mpr hp) (singleton_nonempty _)
  by_cases hsub : g ⊆ t
  · exact simplex_proper_disjoint ht hi hsub hg
  by_cases h1 : g.card ≤ 1
  · have hv := (Finset.card_le_one_iff_subsingleton.mp h1).convex (𝕜:=ℝ)
    rw [hv.convexHull_eq]
    apply Set.disjoint_left.mpr
    intro x hx hxg
    exact hsub (fun y hy => (Finset.card_le_one.mp h1 y hy x hxg) ▸ hempty x (hvertex x hxg) (interior_subset hx))
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp (by omega : g.card=2)
  have hcover : openSegment ℝ a b ⊆ interior T ∪ Tᶜ := by
    intro y hy
    by_cases hyT : y ∈ T
    · apply Or.inl
      by_contra hn
      obtain ⟨u,hut,huc,hyu⟩ := simplex_boundary_small hi hyT hn
      have huK := hside u hut (nonempty_of_in_hull hyu) huc
      have hune : u ≠ {a,b} := fun e => hsub (e ▸ hut)
      exact Set.disjoint_left.mp (segment_avoids_compatible hab huc hune
        (K.inter_subset_convexHull hgf huK)) hy hyu
    · exact Or.inr hyT
  have hdis : Disjoint (interior T) Tᶜ := Set.disjoint_left.mpr fun _ h hc => hc (interior_subset h)
  rcases (convex_openSegment (𝕜:=ℝ) a b).isPreconnected.subset_or_subset isOpen_interior
      hcl.isOpen_compl hdis hcover with hin|hout
  · have hs : segment ℝ a b ⊆ T := segment_subset_closure_openSegment.trans
      (closure_minimal (hin.trans interior_subset) hcl)
    have ha := hempty a (hvertex a (by simp)) (hs (left_mem_segment ..))
    have hb := hempty b (hvertex b (by simp)) (hs (right_mem_segment ..))
    exact (hsub (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb))).elim
  · apply Set.disjoint_left.mpr
    intro x hx hxg
    have hseg : x ∈ segment ℝ a b := by simpa only [coe_insert,coe_singleton,convexHull_pair] using hxg
    have hnot (y) (hy : y ∈ ({a,b}:Finset Point)) : y ≠ x := by
      intro he
      subst y
      have hxt := hempty x (hvertex x hy) (interior_subset hx)
      exact Set.disjoint_left.mp (simplex_proper_disjoint ht hi (Finset.singleton_subset_iff.mpr hxt)
        (by simp : ({x}:Finset Point).card ≤ 2)) hx (by simp)
    exact hout (mem_openSegment_of_ne_left_right (hnot a (by simp)) (hnot b (by simp)) hseg) (interior_subset hx)

/-- Filling an empty triangular circuit of the geometric complex needs no global
Jordan-curve theorem. Its three corners and all its sides suffice. -/
theorem empty_triangle_face {K : SimplicialComplex ℝ Point} {W t : Finset Point}
    (hmax : ∀ u : Finset Point, u.Nonempty → u ⊆ W → Independent u →
      (∀ f ∈ K.faces, Fits u f) → u ∈ K.faces)
    (ht : t.card = 3) (htW : t ⊆ W) (hi : Independent t)
    (hside : ∀ u ⊆ t, u.Nonempty → u.card ≤ 2 → u ∈ K.faces)
    (hempty : ∀ x ∈ K.vertices, x ∈ convexHull ℝ (t:Set Point) → x ∈ t) : t ∈ K.faces := by
  have hne : t.Nonempty := Finset.card_pos.mp (by omega)
  have htop := hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Point,ht])
  let b : AffineBasis (↥t) ℝ Point := ⟨Subtype.val,hi,htop⟩
  have hr : range b = (t:Set Point) := Subtype.range_val
  let T := convexHull ℝ (t:Set Point)
  have hni : (interior T).Nonempty := ⟨_, hr ▸ b.centroid_mem_interior_convexHull⟩
  have hcv : Convex ℝ T := convex_convexHull .. 
  by_contra hn
  apply hn
  apply hmax t hne htW hi
  intro f hf
  let F := convexHull ℝ (f:Set Point)
  have hclF : IsClosed F := (f.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hcover : interior T ⊆ interior F ∪ Fᶜ := by
    intro y hy
    by_cases hyF : y ∈ F
    · apply Or.inl
      by_contra hnF
      obtain ⟨u,huf,hcard,hyu⟩ := simplex_boundary_small (K.indep hf) hyF hnF
      exact Set.disjoint_left.mp (existing_edge_misses ht hi hside hempty
        (K.down_closed hf huf (nonempty_of_in_hull hyu)) hcard) hy hyu
    · exact Or.inr hyF
  have hdf : Disjoint (interior F) Fᶜ := Set.disjoint_left.mpr fun _ h hc => hc (interior_subset h)
  rcases hcv.interior.isPreconnected.subset_or_subset isOpen_interior hclF.isOpen_compl hdf hcover with hin|hout
  · have hTF : T ⊆ F := subset_closure.trans <|
      (hcv.closure_interior_eq_closure_of_nonempty_interior hni) ▸ closure_minimal (hin.trans interior_subset) hclF
    apply False.elim (hn (K.down_closed hf ?_ hne))
    intro x hx
    have hv : x ∈ K.vertices := hside {x} (Finset.singleton_subset_iff.mpr hx) (singleton_nonempty _) (by simp)
    exact (K.vertex_mem_convexHull_iff hv hf).mp (hTF (subset_convexHull ℝ _ hx))
  · intro x hx
    have hnI : x ∉ interior T := fun h => hout h hx.2
    obtain ⟨u,hut,huc,hxu⟩ := simplex_boundary_small hi hx.1 hnI
    have huF := K.inter_subset_convexHull (hside u hut (nonempty_of_in_hull hxu) huc) hf ⟨hxu,hx.2⟩
    exact convexHull_mono (Set.inter_subset_inter_left _ (Finset.coe_subset.mpr hut)) huF

/-- With a general-position vertex set, one checks just the three edges and the
open interior of the candidate triangle. -/
theorem empty_triangle_of_edges {K : SimplicialComplex ℝ Point} {W t : Finset Point}
    (hW : K.vertices = (W:Set Point)) (gp : GeneralPosition W)
    (hmax : ∀ u : Finset Point, u.Nonempty → u ⊆ W → Independent u →
      (∀ f ∈ K.faces, Fits u f) → u ∈ K.faces)
    (ht : t.card = 3) (htW : t ⊆ W)
    (hedges : ∀ a ∈ t, ∀ b ∈ t, a ≠ b → ({a,b}:Finset Point) ∈ K.faces)
    (hempty : ∀ x ∈ W, x ∉ t → x ∉ interior (convexHull ℝ (t:Set Point))) : t ∈ K.faces := by
  have hi := gp t htW (by omega)
  apply empty_triangle_face hmax ht htW hi
  · intro u hut hun hcard
    by_cases hc : u.card=1
    · obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp hc
      have hv : x ∈ K.vertices := hW ▸ htW (hut (mem_singleton_self x))
      exact hv
    · have := Finset.card_pos.mpr hun
      obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp (by omega : u.card=2)
      exact hedges a (hut (by simp)) b (hut (by simp)) hab
  · intro x hxK hxt
    by_contra hx
    have hxW : x ∈ W := by rwa [hW] at hxK
    obtain ⟨u,hut,huc,hxu⟩ := simplex_boundary_small hi hxt (hempty x hxW hx)
    have h3 : (({x}:Finset Point) ∪ u).card ≤ 3 := by
      have H := Finset.card_union_le ({x}:Finset Point) u
      simp only [Finset.card_singleton] at H
      omega
    have hin := gp _ (Finset.union_subset (Finset.singleton_subset_iff.mpr hxW) (hut.trans htW)) h3
    have hfs : Fits {x} u := (AffineIndependent.convexHull_inter' hin).symm.subset
    have hbad := hfs (show x ∈ convexHull ℝ (({x}:Finset Point):Set Point) ∩ convexHull ℝ (u:Set Point) from
      ⟨by simp,hxu⟩)
    have he : ({x}:Finset Point) ∩ u = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton_left.mpr (fun hu => hx (hut hu)))
    simp only [← coe_inter,he,coe_empty,convexHull_empty,Set.mem_empty_iff_false] at hbad

end
end FelixDisk.Subdivision
end

-- EarFace
section
open Set Finset Geometry OMA.S_mo_163893
namespace FelixDisk.Ear
open FelixDisk.Subdivision
open scoped Classical
noncomputable section

private theorem in_standard_triangle {p:XY}
    (hp : p∈convexHull ℝ ({tip,firstSpoke,secondSpoke}:Set XY)) :
    quadrant p ∧ height p≤1 := by
  let S : Set XY := {z|quadrant z ∧ height z≤1}
  have hC : Convex ℝ S := by
    intro x hx y hy a b ha hb h
    obtain ⟨⟨hx1,hx2⟩,hx3⟩ := hx
    obtain ⟨⟨hy1,hy2⟩,hy3⟩ := hy
    change x.1+x.2≤1 at hx3
    change y.1+y.2≤1 at hy3
    change (0≤a*x.1+b*y.1 ∧ 0≤a*x.2+b*y.2) ∧ a*x.1+b*y.1+(a*x.2+b*y.2)≤1
    refine ⟨⟨by positivity,by positivity⟩,?_⟩
    linarith [mul_le_mul_of_nonneg_left hx3 ha,mul_le_mul_of_nonneg_left hy3 hb]
  apply convexHull_min (t:=S) _ hC hp
  rintro x (h|h|h) <;> simp_all [S,quadrant,height,firstSpoke,secondSpoke,tip]

/-- In a saturated general-position plane complex, consecutive incident edges bounding
a convex wedge determine an actual triangle face. No polygon-face decomposition is assumed. -/
theorem consecutive_face {W : Finset Point} {K : SimplicialComplex ℝ Point}
    (e : XY ≃ᵃ[ℝ] Point) (hW : K.vertices=(W:Set Point)) (gp : GeneralPosition W)
    (hmax : ∀u:Finset Point,u.Nonempty → u⊆W → Independent u → (∀f∈K.faces,Fits u f) → u∈K.faces)
    (hA : frameEdge e K tip firstSpoke) (hB : frameEdge e K tip secondSpoke)
    (consec : ∀q, frameEdge e K tip q → ¬angleInterior q) :
    ({e tip,e firstSpoke,e secondSpoke}:Finset Point)∈K.faces := by
  have G := geometric_wedge e hW gp hmax hA hB consec
  have hAB := G.base_edge
  let t : Finset Point := {e tip,e firstSpoke,e secondSpoke}
  have dOA : e tip≠e firstSpoke := fun h => hA.1 (e.injective h)
  have dOB : e tip≠e secondSpoke := fun h => hB.1 (e.injective h)
  have dAB : e firstSpoke≠e secondSpoke := fun h => hAB.1 (e.injective h)
  have ct : t.card=3 := by simp [t,dOA,dOB,dAB]
  have Wof (z : XY) (hz : z∈W.image e.symm) : e z∈W := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    simpa using hy
  have sub : t⊆W := by
    simp [t,Finset.insert_subset_iff,Wof tip G.spanned.1,
      Wof firstSpoke G.spanned.2.1,Wof secondSpoke G.spanned.2.2]
  apply empty_triangle_of_edges hW gp hmax ct sub
  · intro a ha b hb hne
    simp only [t,Finset.mem_insert,Finset.mem_singleton] at ha hb
    rcases ha with h|h|h <;> subst a <;> rcases hb with h|h|h <;> subst b
    all_goals first | exact (hne rfl).elim | exact hA.2 | exact hB.2 | exact hAB.2 | (rw [Finset.pair_comm];first | exact hA.2 | exact hB.2 | exact hAB.2)
  · intro p hpW hpt hin
    let q := e.symm p
    have eqp : e q=p := e.apply_symm_apply p
    have hq : q∈W.image e.symm := Finset.mem_image.mpr ⟨p,hpW,rfl⟩
    have hi : e.symm p∈convexHull ℝ (e.symm.toAffineMap '' (t:Set Point)) :=
      (e.symm.toAffineMap.image_convexHull _) ▸ (Set.mem_image_of_mem e.symm.toAffineMap (interior_subset hin))
    have he : e.symm.toAffineMap '' (t:Set Point) = {tip,firstSpoke,secondSpoke} := by
      simp [t,Set.image_insert_eq]
    rw [he] at hi
    obtain ⟨hpos,hht⟩ := in_standard_triangle hi
    have excl (z : XY) (hz : e z∈t) : q≠z := fun h => hpt (by rwa [←eqp,h])
    have hnO := excl tip (by simp [t])
    have hnA := excl firstSpoke (by simp [t])
    have hnB := excl secondSpoke (by simp [t])
    apply G.empty_inside q hq
    · exact ⟨lt_of_le_of_ne hpos.1 (fun h => (G.axisX _ hq h.symm).elim hnO hnB),
        lt_of_le_of_ne hpos.2 (fun h => (G.axisY _ hq h.symm).elim hnO hnA)⟩
    · exact lt_of_le_of_ne hht (fun h => (G.base _ hq h).elim hnA hnB)

end
end FelixDisk.Ear
end

-- EarAdjacent
section
open Set Finset Geometry OMA.S_mo_163893
namespace FelixDisk.Ear
open FelixDisk.Subdivision
open scoped Classical
noncomputable section

def orientedFunctional (o a : Point) : Point →ₗ[ℝ] ℝ where
  toFun p := (a 0-o 0)*p 1-(a 1-o 1)*p 0
  map_add' p q := by simp; ring
  map_smul' r p := by simp; ring

theorem orientedFunctional_sub (o a p : Point) :
    orientedFunctional o a p-orientedFunctional o a o=Ray.side o a p := by
  unfold orientedFunctional Ray.side;dsimp;ring

private def shear (b : XY) (hy : b.2 ≠ 0) : XY ≃ᵃ[ℝ] XY :=
  (show XY ≃ₗ[ℝ] XY from
    { toFun := fun p => (p.1+p.2*b.1,p.2*b.2)
      invFun := fun p => (p.1-p.2/b.2*b.1,p.2/b.2)
      left_inv := fun p => by dsimp; rw [mul_div_cancel_right₀ _ hy];ext <;> simp
      right_inv := fun p => by dsimp; rw [div_mul_cancel₀ _ hy];ext <;> simp
      map_add' := fun p q => by ext <;> dsimp <;> ring
      map_smul' := fun r p => by ext <;> dsimp <;> ring }).toAffineEquiv

theorem frame_side (e : XY≃ᵃ[ℝ] Point) (q : XY) :
    Ray.side (e tip) (e firstSpoke) (e q) = q.2 * Ray.side (e tip) (e firstSpoke) (e secondSpoke) := by
  let f := e.toAffineMap
  have he : q = q.1 • firstSpoke + q.2 • secondSpoke := by ext <;> simp [firstSpoke,secondSpoke]
  have h1 := f.map_vadd (0:XY) firstSpoke
  have h2 := f.map_vadd (0:XY) secondSpoke
  have hp := f.map_vadd (0:XY) (q.1 • firstSpoke+q.2 • secondSpoke)
  simp only [vadd_eq_add,add_zero,map_add,map_smul] at hp h1 h2
  rw [←he] at hp
  have eq : e q=e tip+q.1 • (e firstSpoke-e tip)+q.2 • (e secondSpoke-e tip) := by
    change f q=f 0+q.1 • (f firstSpoke-f 0)+q.2 • (f secondSpoke-f 0)
    rw [hp,h1,h2];module
  have X (i:Fin 2) := congrArg (fun z:Point=>z i) eq
  unfold Ray.side
  rw [X 0,X 1]
  simp only [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  ring

/-- Every oriented edge of a saturated complex has an incident triangle on its
left whenever any vertex lies on its left. -/
theorem edge_left_face {W : Finset Point} {K : SimplicialComplex ℝ Point}
    (hW : K.vertices=(W:Set Point)) (gp : GeneralPosition W)
    (hmax : ∀u:Finset Point,u.Nonempty → u⊆W → Independent u → (∀f∈K.faces,Fits u f) → u∈K.faces)
    {o a:Point} (ho:o∈W) (ed : supportEdge K o a) (pos : ∃p∈W,0<Ray.side o a p) :
    ∃j∈W, 0<Ray.side o a j ∧ ({o,a,j}:Finset Point)∈K.faces := by
  let L := orientedFunctional o a
  obtain ⟨p,hp,hpp⟩ := pos
  have Lp : L o<L p := by dsimp [L];linarith [orientedFunctional_sub o a p]
  obtain ⟨b,hb,heb,Lb⟩ := improving_neighbor hW gp hmax L ho ⟨p,hp,Lp⟩
  have hpos : 0<Ray.side o a b := by dsimp [L] at Lb;linarith [orientedFunctional_sub o a b]
  obtain ⟨e,hO,hA,hB⟩ := wedge_frame o a b hpos.ne'
  have pos0 : 0<Ray.side (e tip) (e firstSpoke) (e secondSpoke) := by rwa [hO,hA,hB]
  let T : Finset XY := (W.image e.symm).filter (fun x => frameEdge e K tip x ∧ 0<x.2)
  have inT : secondSpoke∈T := by
    apply Finset.mem_filter.mpr
    refine ⟨windowMem.mpr (hB ▸ hb),⟨by intro hz; have hh:=congrArg Prod.snd hz;norm_num [secondSpoke,tip] at hh,?_⟩,by norm_num [secondSpoke]⟩
    rwa [hO,hB]
  obtain ⟨u,hu,hmaxSlope⟩ := T.exists_max_image (fun x => x.1/x.2) ⟨_,inT⟩
  obtain ⟨huW,edgeU,huy⟩ := Finset.mem_filter.mp hu
  let d := shear u huy.ne'
  let e' := d.trans e
  have d0 : d tip=tip := by change ((0:ℝ)+0*u.1,0*u.2)=0; simp
  have d1 : d firstSpoke=firstSpoke := by change ((1:ℝ)+0*u.1,0*u.2)=(1,0);simp
  have d2 : d secondSpoke=u := by change (0+1*u.1,1*u.2)=u; simp
  have eo : e' tip=o := (congrArg e d0).trans hO
  have ea : e' firstSpoke=a := (congrArg e d1).trans hA
  have eu : e' secondSpoke=e u := congrArg e d2
  have jpos : 0<Ray.side o a (e u) := by rw [←hO,←hA,frame_side];exact mul_pos huy pos0
  refine ⟨e u,windowMem.mp huW,jpos,?_⟩
  rw [←eo,←ea,←eu]
  apply consecutive_face e' hW gp hmax
  · exact ⟨by intro hz;have hh:=congrArg Prod.fst hz;norm_num [tip,firstSpoke] at hh,by rw [eo,ea];exact ed.2⟩
  · exact ⟨by intro hz;have hh:=congrArg Prod.snd hz;norm_num [tip,secondSpoke] at hh,by rw [eo,eu,←hO];exact edgeU.2⟩
  · intro q hq H
    let v := d q
    have dpos : 0<v.2 := mul_pos H.2 huy
    have hed : frameEdge e K tip v := by
      refine ⟨fun he => hq.1 (d.injective (d0.trans he)),?_⟩
      change ({e tip,e (d q)}:Finset Point)∈K.faces
      rw [←d0];exact hq.2
    have hT : v∈T := Finset.mem_filter.mpr ⟨(frameEnds hW hed).2,hed,dpos⟩
    have hlt : u.1/u.2<v.1/v.2 := by
      apply (div_lt_div_iff₀ huy dpos).mpr
      change u.1*(q.2*u.2)<(q.1+q.2*u.1)*u.2
      nlinarith [mul_pos H.1 huy]
    exact hlt.not_ge (hmaxSlope v hT)

/-- The same incidence criterion on the right of a directed edge. -/
theorem edge_right_face {W : Finset Point} {K : SimplicialComplex ℝ Point}
    (hW : K.vertices=(W:Set Point)) (gp : GeneralPosition W)
    (hmax : ∀u:Finset Point,u.Nonempty → u⊆W → Independent u → (∀f∈K.faces,Fits u f) → u∈K.faces)
    {o a:Point} (ha:a∈W) (ed : supportEdge K o a) (neg : ∃p∈W,Ray.side o a p<0) :
    ∃j∈W, Ray.side o a j<0 ∧ ({o,a,j}:Finset Point)∈K.faces := by
  have flip (p : Point) : Ray.side a o p = -Ray.side o a p := by unfold Ray.side;ring
  obtain ⟨p,hp,hn⟩ := neg
  obtain ⟨j,hj,hpos,ht⟩ := edge_left_face hW gp hmax ha
    (show supportEdge K a o from ⟨ed.1.symm,by rw [Finset.pair_comm];exact ed.2⟩)
    ⟨p,hp,by rw [flip];linarith⟩
  rw [flip] at hpos
  exact ⟨j,hj,by linarith,by simpa only [Finset.insert_comm] using ht⟩

end
end FelixDisk.Ear
end

-- PrepCellOrder
section
namespace FelixDisk.Subdivision
open Set Finset Geometry OMA.S_mo_163893
open scoped Classical
noncomputable section

variable {W : Finset Point} {K : SimplicialComplex ℝ Point}

theorem edge_pair_exists (e : ↥(cells W K 2)) :
    ∃ p : ↥W × ↥W, p.1≠p.2 ∧ ({(p.1:Point),(p.2:Point)}:Finset Point)=e.val := by
  obtain ⟨hW,_,hc⟩ := mem_cells.mp e.prop
  obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp hc
  rw [he] at hW
  exact ⟨(⟨a,hW (by simp)⟩,⟨b,hW (by simp)⟩),fun h => hab (congrArg Subtype.val h),he.symm⟩

def cellEnds (e : ↥(cells W K 2)) : ↥W × ↥W := (edge_pair_exists e).choose

theorem cellEnds_spec (e : ↥(cells W K 2)) :
    (cellEnds e).1≠(cellEnds e).2 ∧ ({((cellEnds e).1:Point),((cellEnds e).2:Point)}:Finset Point)=e.val :=
  (edge_pair_exists e).choose_spec

theorem face_order_exists (gp : GeneralPosition W) (f : ↥(cells W K 3)) :
    ∃ c : Fin 3 → ↥W, ({(c 0:Point),(c 1:Point),(c 2:Point)}:Finset Point)=f.val ∧
      0<Ray.side (c 0) (c 1) (c 2) := by
  obtain ⟨hW,_,hc⟩ := mem_cells.mp f.prop
  obtain ⟨a,b,c,hab,hac,hbc,he⟩ := Finset.card_eq_three.mp hc
  rw [he] at hW
  let a' : ↥W := ⟨a,hW (by simp)⟩
  let b' : ↥W := ⟨b,hW (by simp)⟩
  let c' : ↥W := ⟨c,hW (by simp)⟩
  have hn : Ray.side a b c ≠ 0 := by
    intro hz
    exact (Ear.on_line gp c'.prop a'.prop b'.prop (Ear.side_zero_line hab hz)).elim hac.symm hbc.symm
  rcases lt_or_gt_of_ne hn with hl|hl
  · refine ⟨![a',c',b'],?_,?_⟩
    · change {a,c,b}=f.val
      rw [he,Finset.pair_comm c b]
    · change 0<Ray.side a c b
      rw [Ray.side_flip]; linarith
  · exact ⟨![a',b',c'],he.symm,hl⟩

def faceOrder (gp : GeneralPosition W) (f : ↥(cells W K 3)) : Fin 3 → ↥W := (face_order_exists gp f).choose

theorem faceOrder_spec (gp : GeneralPosition W) (f : ↥(cells W K 3)) :
    ({(faceOrder gp f 0:Point),(faceOrder gp f 1:Point),(faceOrder gp f 2:Point)}:Finset Point)=f.val ∧
    0<Ray.side (faceOrder gp f 0) (faceOrder gp f 1) (faceOrder gp f 2) := (face_order_exists gp f).choose_spec

theorem faceOrder_inj (gp : GeneralPosition W) (f : ↥(cells W K 3)) : Function.Injective (faceOrder gp f) := by
  have hn := (faceOrder_spec gp f).2
  let z := faceOrder gp f
  change Function.Injective z
  change 0<Ray.side (z 0) (z 1) (z 2) at hn
  have n01 : z 0≠z 1 := by intro h; rw [h] at hn; simp [Ray.side] at hn
  have n02 : z 0≠z 2 := by intro h; rw [h] at hn; simp [Ray.side] at hn
  have n12 : z 1≠z 2 := by intro h; rw [h] at hn; simp [Ray.side,mul_comm] at hn
  intro i j he
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; first | exact n01 he | exact n01 he.symm | exact n02 he | exact n02 he.symm | exact n12 he | exact n12 he.symm)

theorem faceOrder_cyclic (gp : GeneralPosition W) (f : ↥(cells W K 3)) (j : Fin 3) :
    let z := faceOrder gp f
    ({(z j:Point),(z (j+1):Point),(z (j+2):Point)}:Finset Point)=f.val ∧
      0<Ray.side (z j) (z (j+1)) (z (j+2)) := by
  obtain ⟨he,hpos⟩ := faceOrder_spec gp f
  let z := faceOrder gp f
  have rotate (a b c : Point) : ({a,b,c}:Finset Point)={b,c,a} := by ext; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto
  fin_cases j
  · exact ⟨he,hpos⟩
  · exact ⟨(rotate _ _ _).symm.trans he,(Ray.side_rotate _ _ _ ▸ hpos : 0<Ray.side (z 1) (z 2) (z 0))⟩
  · exact ⟨(rotate _ _ _).trans he,(Ray.side_rotate (z 2) (z 0) (z 1)).symm ▸ hpos⟩

end
end FelixDisk.Subdivision
end

-- PrepFaceDarts
section
namespace FelixDisk.Subdivision
open Set Finset Geometry OMA.S_mo_163893
open scoped Classical
noncomputable section
variable {W : Finset Point} {K : SimplicialComplex ℝ Point}
abbrev GeoFaces (W : Finset Point) (K : SimplicialComplex ℝ Point) := ↥(cells W K 3)

def faceDart (gp : GeneralPosition W) (x : GeoFaces W K × Fin 3) : ↥W × ↥W :=
  (faceOrder gp x.1 x.2, faceOrder gp x.1 (x.2+1))

theorem ordered_face_dart (gp : GeneralPosition W) (f : GeoFaces W K) (a b c : ↥W)
    (hf : ({(a:Point),(b:Point),(c:Point)}:Finset Point)=f.val) (hpos : 0<Ray.side a b c) :
    ∃ j,faceDart gp (f,j)=(a,b) := by
  let z := faceOrder gp f
  have hABC := (faceOrder_spec gp f).1
  have ha : (a:Point)∈({(z 0:Point),(z 1:Point),(z 2:Point)}:Finset Point) := by rw [hABC,←hf];simp
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha
  obtain ⟨j,hj⟩ : ∃j,z j=a := by
    rcases ha with h|h|h
    · exact ⟨0,Subtype.ext h.symm⟩
    · exact ⟨1,Subtype.ext h.symm⟩
    · exact ⟨2,Subtype.ext h.symm⟩
  obtain ⟨ht,hz⟩ := faceOrder_cyclic gp f j
  change ({(z j:Point),(z (j+1):Point),(z (j+2):Point)}:Finset Point)=f.val at ht
  change 0<Ray.side (z j) (z (j+1)) (z (j+2)) at hz
  rw [hj] at ht hz
  have hmem (u : ↥W) (hu : (u:Point)∈f.val) : u=a ∨ u=z (j+1) ∨ u=z (j+2) := by
    rw [←ht] at hu
    simpa only [Finset.mem_insert,Finset.mem_singleton,Subtype.val_inj] using hu
  have hab : a≠b := by rintro rfl; simp [Ray.side] at hpos
  have hac : a≠c := by rintro rfl; simp [Ray.side] at hpos
  have hbc : b≠c := by rintro rfl; simp [Ray.side,mul_comm] at hpos
  have hb := (hmem b (hf ▸ (by simp))).resolve_left hab.symm
  have hc := (hmem c (hf ▸ (by simp))).resolve_left hac.symm
  refine ⟨j,Prod.ext hj ?_⟩
  change z (j+1)=b
  rcases hb with hb|hb
  · exact hb.symm
  rcases hc with hc|hc
  · rw [←hb,←hc,Ray.side_flip] at hz
    linarith
  · exact (hbc (hb.trans hc.symm)).elim

theorem faceDart_injective (gp : GeneralPosition W) : Function.Injective (faceDart (K:=K) gp) := by
  rintro ⟨f,i⟩ ⟨g,j⟩ h
  let z := faceOrder (K:=K) gp
  have ha : z f i=z g j := congrArg Prod.fst h
  have hb : z f (i+1)=z g (j+1) := congrArg Prod.snd h
  have hh (f : GeoFaces W K) (i : Fin 3) :
      ({(z f i:Point),(z f (i+1):Point),(z f (i+2):Point)}:Finset Point)∈K.faces ∧
      0<Ray.side (z f i) (z f (i+1)) (z f (i+2)) := by
    obtain ⟨he,hp⟩ := faceOrder_cyclic gp f i
    exact ⟨he ▸ (mem_cells.mp f.prop).2.1,hp⟩
  obtain ⟨hf,hp⟩ := hh f i
  obtain ⟨hg,hq⟩ := hh g j
  rw [ha,hb] at hf hp
  have hc := directed_face_unique hf hg hp hq
  have hface : f=g := by
    apply Subtype.ext
    rw [←(faceOrder_cyclic gp f i).1,←(faceOrder_cyclic gp g j).1]
    change ({(z f i:Point),(z f (i+1):Point),(z f (i+2):Point)}:Finset Point)=_
    rw [ha,hb,hc]
  subst g
  exact Prod.ext rfl (faceOrder_inj gp f ha)

theorem faceDart_range (gp : GeneralPosition W) {u v : ↥W} :
    (u,v)∈Set.range (faceDart (K:=K) gp) ↔
    ∃ c : ↥W, ({(u:Point),(v:Point),(c:Point)}:Finset Point)∈K.faces ∧ 0<Ray.side u v c := by
  constructor
  · rintro ⟨⟨f,j⟩,h⟩
    obtain ⟨he,hp⟩ := faceOrder_cyclic gp f j
    have hu : faceOrder gp f j=u := congrArg Prod.fst h
    have hv : faceOrder gp f (j+1)=v := congrArg Prod.snd h
    rw [hu,hv] at he hp
    exact ⟨_,he ▸ (mem_cells.mp f.prop).2.1,hp⟩
  · rintro ⟨c,hf,hp⟩
    have huv : (u:Point)≠v := by intro h;rw [h] at hp;simp [Ray.side] at hp
    have huc : (u:Point)≠c := by intro h;rw [h] at hp;simp [Ray.side] at hp
    have hvc : (v:Point)≠c := by intro h;rw [h] at hp;simp [Ray.side,mul_comm] at hp
    let f : GeoFaces W K := ⟨{u.val,v.val,c.val},mem_cells.mpr ⟨by simp [Finset.insert_subset_iff],hf,by simp [huv,huc,hvc]⟩⟩
    obtain ⟨j,hj⟩ := ordered_face_dart gp f u v c rfl hp
    exact ⟨(f,j),hj⟩

end
end FelixDisk.Subdivision
end

-- PrepBoundaryEdge
section
namespace FelixDisk.Subdivision
open Set Finset Geometry OMA.S_mo_163893
open scoped Classical
noncomputable section

theorem exposed_edge {W : Finset Point} {K : SimplicialComplex ℝ Point}
    (hW : K.vertices=(W:Set Point)) (gp : GeneralPosition W)
    (hmax : ∀u : Finset Point,u.Nonempty → u⊆W → Independent u → (∀f∈K.faces,Fits u f) → u∈K.faces)
    {a b : Point} (ha : a∈W) (hb : b∈W) (hab : a≠b) (exposed : ¬∃p∈W,0<Ray.side a b p) :
    ({a,b}:Finset Point)∈K.faces := by
  apply edge_admissible_of_noncrossing hW gp hmax ha hb hab
  intro c d _ fcd hac had hbc hbd
  have hsub : ({c,d}:Finset Point) ⊆ W := by
    intro x hx
    have hv := K.down_closed fcd (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty x)
    change x∈K.vertices at hv
    simpa only [hW,Finset.mem_coe] using hv
  have lt (z : Point) (hz : z∈W) (haz : a≠z) (hbz : b≠z) : Ray.side z a b<0 := by
    rw [Ray.side_rotate]
    apply lt_of_le_of_ne (not_lt.mp (fun hp => exposed ⟨z,hz,hp⟩))
    intro he
    exact (Ear.on_line gp hz ha hb (Ear.side_zero_line hab he)).elim haz.symm hbz.symm
  have hc := lt c (hsub (by simp)) hac hbc
  have hd := lt d (hsub (by simp)) had hbd
  apply Set.disjoint_left.mpr
  intro x hx hy
  have h0 : Ray.side x a b=0 := by
    obtain ⟨u,v,_,_,huv,rfl⟩ := hx
    rw [Ray.side_affine a b a b u v huv]
    simp [Ray.side,mul_comm]
  obtain ⟨u,v,hu,hv,huv,rfl⟩ := hy
  rw [Ray.side_affine c d a b u v huv] at h0
  linarith [mul_neg_of_pos_of_neg hu hc,mul_neg_of_pos_of_neg hv hd]

end
end FelixDisk.Subdivision
end

-- PrepDartCover
section
namespace FelixDisk.Subdivision
open Set Finset Geometry OMA.S_mo_163893
open scoped Classical
noncomputable section
variable {W : Finset Point} {K : SimplicialComplex ℝ Point} {H : Type*}

def clockRim (outer : H → ↥W × ↥W) (h : H) := (outer h).swap

theorem all_darts_injective (gp : GeneralPosition W) (outer : H → ↥W × ↥W)
    (oinj : Function.Injective outer)
    (clean : ∀h x, x∈W → Ray.side (outer h).2 (outer h).1 x ≤ 0) :
    Function.Injective (Planar.dartEnds (@faceOrder W K gp) outer) := by
  have sep (x : GeoFaces W K × Fin 3) (h : H) : faceDart gp x ≠ (outer h).swap := by
    intro he
    have hc := (faceDart_range (K:=K) gp (u:=(outer h).2) (v:=(outer h).1)).mp ⟨x,he⟩
    obtain ⟨p,_,hp⟩ := hc
    exact hp.not_ge (clean h p p.prop)
  rintro (p|h) (q|k) he
  · exact congrArg Sum.inl (faceDart_injective gp he)
  · exact (sep p k he).elim
  · exact (sep q h he.symm).elim
  · exact congrArg Sum.inr (oinj (Prod.swap_injective he))

theorem all_darts_range (gp : GeneralPosition W) (hW : K.vertices=(W:Set Point))
    (hmax : ∀u:Finset Point,u.Nonempty → u⊆W → Independent u → (∀f∈K.faces,Fits u f) → u∈K.faces)
    (outer : H → ↥W × ↥W) (one : ∀h,(outer h).1≠(outer h).2)
    (rim : ∀u v : ↥W,u≠v → ((¬∃x∈W,0<Ray.side u v x) ↔ ∃h, (outer h).swap=(u,v))) (u v : ↥W) :
    (u,v)∈Set.range (Planar.dartEnds (@faceOrder W K gp) outer) ↔
      u≠v ∧ ({(u:Point),(v:Point)}:Finset Point)∈K.faces := by
  constructor
  · rintro ⟨(x|h),he⟩
    · obtain ⟨p,hh,hp⟩ := (faceDart_range gp).mp (show (u,v)∈Set.range (faceDart (K:=K) gp) from ⟨x,he⟩)
      have hne : u≠v := by rintro rfl; simp [Ray.side] at hp
      refine ⟨hne,K.down_closed hh ?_ (Finset.insert_nonempty ..)⟩
      simp [Finset.insert_subset_iff]
    · have hu : (outer h).2=u := congrArg Prod.fst he
      have hv : (outer h).1=v := congrArg Prod.snd he
      have hne : u≠v := by rw [←hu,←hv]; exact (one h).symm
      refine ⟨hne,exposed_edge hW gp hmax u.prop v.prop (fun h => hne (Subtype.ext h)) ((rim u v hne).2 ⟨h,he⟩)⟩
  · rintro ⟨hne,hed⟩
    by_cases hs : ∃x∈W,0<Ray.side u v x
    · obtain ⟨p,hp,hpos,hf⟩ := Ear.edge_left_face hW gp hmax u.prop ⟨fun h => hne (Subtype.ext h),hed⟩ hs
      obtain ⟨x,he⟩ := (faceDart_range gp).mpr (show ∃c:↥W, ({(u:Point),(v:Point),(c:Point)}:Finset Point)∈K.faces ∧ 0<Ray.side u v c from ⟨⟨p,hp⟩,hf,hpos⟩)
      exact ⟨Sum.inl x,he⟩
    · obtain ⟨h,he⟩ := (rim u v hne).1 hs
      exact ⟨Sum.inr h,he⟩

end
end FelixDisk.Subdivision
end

-- WindingGeneric
section
open Set OMA.S_mo_163893
namespace FelixDisk.Ray
noncomputable section

private theorem dense_nonzero_affine (f : Point → ℝ) (w : Point) (hw : f w ≠ 0)
    (ha : ∀ (p q : Point) (u v : ℝ), u+v=1 →
      f (u • p+v • q) = u*f p + v*f q) : Dense {p | f p ≠ 0} := by
  intro p
  by_cases hp : f p = 0
  · apply closure_mono (s := openSegment ℝ p w) _ (segment_subset_closure_openSegment (left_mem_segment ℝ p w))
    rintro _ ⟨u,v,hu,hv,huv,rfl⟩
    change f (u • p+v • w) ≠ 0
    simpa [ha _ _ _ _ huv,hp] using mul_ne_zero hv.ne' hw
  · exact subset_closure hp

def generic {V : Type*} (z : V → Point) (p : Point) : Prop :=
  (∀ i, z i 1 ≠ p 1) ∧ (∀ i j, z i ≠ z j → side p (z i) (z j) ≠ 0)

theorem generic_dense {V : Type*} [Finite V] (z : V → Point) :
    Dense {p | generic z p} := by
  classical
  let Y (i : V) : Set Point := {p | z i 1 ≠ p 1}
  let S (ij : V × V) : Set Point := {p | z ij.1 ≠ z ij.2 → side p (z ij.1) (z ij.2) ≠ 0}
  have oy (i : V) : IsOpen (Y i) := isOpen_ne_fun continuous_const (by fun_prop)
  have dy (i : V) : Dense (Y i) := by
    have hh := dense_nonzero_affine (fun p => z i 1 - p 1) (!₂[0,z i 1+1])
      (by simp) (by intro p q u v h; simp; rw [show u=1-v by linarith]; ring)
    simpa [Y,sub_ne_zero] using hh
  have os (ij : V×V) : IsOpen (S ij) := by
    by_cases h : z ij.1 = z ij.2
    · simp [S,h]
    · simp [S,h]
      apply isOpen_ne_fun _ continuous_const
      unfold side
      fun_prop
  have ds (ij : V×V) : Dense (S ij) := by
    let a := z ij.1
    let b := z ij.2
    by_cases h : a=b
    · simp [S,show z ij.1=z ij.2 from h]
    · have hw : side (!₂[a 0+(b 1-a 1),a 1-(b 0-a 0)]) a b ≠ 0 := by
        intro hh
        apply h
        have hh' : (b 1 - a 1)^2 + (b 0 - a 0)^2 = 0 := by
          simp [side] at hh
          nlinarith only [hh]
        have heq : b 1-a 1=0 ∧ b 0-a 0=0 := by
          constructor <;> nlinarith [sq_nonneg (b 1-a 1),sq_nonneg (b 0-a 0)]
        ext k
        fin_cases k
        · exact (sub_eq_zero.mp heq.2).symm
        · exact (sub_eq_zero.mp heq.1).symm
      simpa [S,show z ij.1 ≠ z ij.2 from h] using
        (dense_nonzero_affine (fun p => side p a b) _ hw (fun p q u v h => side_affine p q a b u v h))
  have hd := (dense_iInter_of_isOpen oy dy).inter_of_isOpen_left (dense_iInter_of_isOpen os ds) (isOpen_iInter_of_finite oy)
  apply hd.mono
  intro p hp
  exact ⟨fun i => mem_iInter.mp hp.1 i, fun i j => mem_iInter.mp hp.2 (i,j)⟩

end
end FelixDisk.Ray
end

-- WindingFaces
section
open Set OMA.S_mo_163893
namespace FelixDisk.Ray
noncomputable section
open scoped Classical

theorem winding_le_one {p a b c : Point} (ha : a 1 ≠ p 1) (hb : b 1 ≠ p 1) (hc : c 1 ≠ p 1) :
    winding p a b c ≤ 1 := by
  rcases lt_or_gt_of_ne ha with ha|ha <;> rcases lt_or_gt_of_ne hb with hb|hb <;>
    rcases lt_or_gt_of_ne hc with hc|hc <;>
    simp [winding,crossing,ha,hb,hc,not_lt_of_gt ha,not_lt_of_gt hb,not_lt_of_gt hc] <;>
    split_ifs <;> decide

variable {V T : Type*}

def faceHull (z : V → Point) (f : Fin 3 → V) :=
  interior (hull (z (f 0)) (z (f 1)) (z (f 2)))

def evalFace {G : Type*} [Add G] (w : V → V → G) (f : Fin 3 → V) :=
  w (f 0) (f 1) + w (f 1) (f 2) + w (f 2) (f 0)

theorem face_winding_eq_indicator (z : V → Point) (f : Fin 3 → V) (p : Point)
    (hgen : generic z p) (hor : 0 ≤ side (z (f 0)) (z (f 1)) (z (f 2))) :
    evalFace (fun i j => crossing p (z i) (z j)) f = if p ∈ faceHull z f then (1:ℤ) else 0 := by
  let a := z (f 0)
  let b := z (f 1)
  let c := z (f 2)
  have hh (i j : V) (h : z i 1 ≠ z j 1) := hgen.2 i j (fun e => h (e ▸ rfl))
  change winding p a b c = _
  have he := winding_one_iff p a b c (hgen.1 (f 0)) (hgen.1 (f 1)) (hgen.1 (f 2))
    (hh _ _) (hh _ _) (hh _ _)
  split_ifs with h
  · exact he.mpr (strict_of_mem_generic hor (hgen.1 _) (hgen.2 _ _) (hgen.2 _ _) (hgen.2 _ _)
      (interior_subset h))
  · have hne : winding p a b c ≠ 1 :=
      fun eq => h (strict_mem_interior (he.mp eq))
    have hlo := winding_nonneg p a b c hor (hgen.1 _) (hgen.1 _) (hgen.1 _)
      (hh _ _) (hh _ _) (hh _ _)
    have hhi := winding_le_one (a := a) (b := b) (c := c) (hgen.1 _) (hgen.1 _) (hgen.1 _)
    omega

/-- The boundary cancellation identity is a combinatorial property of the original oriented
triangulation. Keeping its boundary fixed and every image face weakly counterclockwise therefore
preserves disjointness of the interiors, even when vertices coincide or faces flatten. -/
theorem disjoint_after_boundary_fixed {E : Type*} [Fintype E] [Fintype T] [Finite V]
    (f : T → Fin 3 → V) (src dst : E → V) (z z' : V → Point)
    (chain : ∀ w : V → V → ℤ, (∀ i j, w j i = -w i j) →
       ∑ t, evalFace w (f t) = ∑ e, w (src e) (dst e))
    (fix₁ : ∀ e, z' (src e) = z (src e)) (fix₂ : ∀ e, z' (dst e) = z (dst e))
    (hor : ∀ t, 0 ≤ side (z (f t 0)) (z (f t 1)) (z (f t 2)))
    (hor' : ∀ t, 0 ≤ side (z' (f t 0)) (z' (f t 1)) (z' (f t 2)))
    (hold : Pairwise (fun t u => Disjoint (faceHull z (f t)) (faceHull z (f u)))) :
    Pairwise (fun t u => Disjoint (faceHull z' (f t)) (faceHull z' (f u))) := by
  classical
  intro t u htu
  rw [Set.disjoint_left]
  intro x hxt hxu
  obtain ⟨p,hp,hpu⟩ := (generic_dense (Sum.elim z z')).exists_mem_open
    (isOpen_interior.inter isOpen_interior) (show (faceHull z' (f t) ∩ faceHull z' (f u)).Nonempty from ⟨x,hxt,hxu⟩)
  have g : generic z p := ⟨fun i => hp.1 (.inl i), fun i j => hp.2 (.inl i) (.inl j)⟩
  have g' : generic z' p := ⟨fun i => hp.1 (.inr i), fun i j => hp.2 (.inr i) (.inr j)⟩
  have total (q : V → Point) (hg : generic q p)
      (ho : ∀ i, 0 ≤ side (q (f i 0)) (q (f i 1)) (q (f i 2))) :
      ((Finset.univ.filter (fun i => p ∈ faceHull q (f i))).card : ℤ) =
        ∑ e, crossing p (q (src e)) (q (dst e)) := by
    rw [← chain (fun i j => crossing p (q i) (q j)) (fun i j => crossing_flip p (q i) (q j))]
    simp only [face_winding_eq_indicator q _ p hg (ho _)]
    simp
  have hn := total z g hor
  have hn' := total z' g' hor'
  simp only [fix₁,fix₂] at hn'
  have old : (Finset.univ.filter (fun i => p ∈ faceHull z (f i))).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    by_contra hne
    apply Set.disjoint_left.mp (hold hne) (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have newH : (Finset.univ.filter (fun i => p ∈ faceHull z' (f i))).card ≤ 1 := by omega
  exact htu (Finset.card_le_one.mp newH t (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpu.1⟩) u (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpu.2⟩))

end
end FelixDisk.Ray
end

-- WindingDisk
section
namespace FelixDisk.Planar
open Set OMA.S_mo_163893
noncomputable section
variable {V E F H : Type*} [Fintype V] [Fintype E] [Fintype F] [Fintype H] [DecidableEq F]

def Disk.corners (d : Disk V E F H) (f : F) : Fin 3 → V := ![d.a f,d.b f,d.c f]

theorem Disk.boundary_chain (d : Disk V E F H) (w : V → V → ℤ)
    (anti : ∀ i j, w j i = -w i j) :
    ∑ f, Ray.evalFace w (d.corners f) = ∑ h, w (d.outer h).1 (d.outer h).2 := by
  have h := d.glue w
  have he (e : E) : w (d.ends e).1 (d.ends e).2 + w (d.ends e).2 (d.ends e).1 = 0 := by
    rw [anti (d.ends e).1 (d.ends e).2]; omega
  have hb (e : H) : w (d.outer e).2 (d.outer e).1 = -w (d.outer e).1 (d.outer e).2 := anti _ _
  simp only [he,Finset.sum_const_zero,hb,Finset.sum_neg_distrib] at h
  change ∑ f, (w (d.a f) (d.b f) + w (d.b f) (d.c f) + w (d.c f) (d.a f)) = _
  omega

omit [Fintype V] in
theorem faceHull_range (z : V → Point) (f : Fin 3 → V) :
    Ray.faceHull z f = interior (convexHull ℝ (range (z ∘ f))) := by
  have hr : range (z ∘ f) = ({z (f 0),z (f 1),z (f 2)} : Set Point) := by
    ext p
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp
    · rintro (h|h|h)
      · exact ⟨0,h.symm⟩
      · exact ⟨1,h.symm⟩
      · exact ⟨2,(mem_singleton_iff.mp h).symm⟩
  rw [hr]
  rfl

/-- A map of a disk triangulation with fixed boundary and weakly positive oriented
face images has pairwise disjoint image interiors, in the original packing statement's topology. -/
theorem Disk.disjoint_mapped_interiors (d : Disk V E F H) (z z' : V → Point)
    (fix₁ : ∀ h, z' (d.outer h).1 = z (d.outer h).1)
    (fix₂ : ∀ h, z' (d.outer h).2 = z (d.outer h).2)
    (hor : ∀ t, 0 ≤ Ray.side (z (d.a t)) (z (d.b t)) (z (d.c t)))
    (hor' : ∀ t, 0 ≤ Ray.side (z' (d.a t)) (z' (d.b t)) (z' (d.c t)))
    (hold : Pairwise (fun t u => Disjoint (interior (convexHull ℝ (range (z ∘ d.corners t))))
      (interior (convexHull ℝ (range (z ∘ d.corners u)))))) :
    Pairwise (fun t u => Disjoint (interior (convexHull ℝ (range (z' ∘ d.corners t))))
      (interior (convexHull ℝ (range (z' ∘ d.corners u))))) := by
  simpa only [faceHull_range] using Ray.disjoint_after_boundary_fixed d.corners
    (fun h => (d.outer h).1) (fun h => (d.outer h).2) z z' d.boundary_chain fix₁ fix₂ hor hor'
    (by simpa only [faceHull_range] using hold)

end
end FelixDisk.Planar
end

-- ForestPlanarReduce
section
namespace FelixDisk.Planar
open Finset Function Set OMA.S_mo_163893
noncomputable section
open scoped Classical
variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq F]
variable {n : ℕ} (d : Disk V E F (Fin (n+1))) (bd : Fin (n+1) → V)

/-- Boundary reduction on a triangulated polygon: one map simultaneously preserves
disjoint interiors, sends every vertex onto the prescribed boundary, and increases the
sum of the marked Euclidean triangle areas. -/
theorem boundary_reduction (bdinj : Injective bd) (cycle : ∀ i, d.outer i = (bd i,bd (succCyc i)))
    (border : ∀ i, neighbors d.ends (bd i) (bd (succCyc i))) (marked : Finset F)
    (w : V → V → ℝ) (hw : ∀ i, ∑ j, w i j = 1) (hn : ∀ i j, 0 ≤ w i j)
    (edges : ∀ i ∉ boundarySet bd, ∀ j, 0 < w i j → neighbors d.ends i j)
    (hc : ∀ i, ∃ b ∈ boundarySet bd, Relation.ReflTransGen (fun i j => 0 < w i j) i b)
    (z : V → Point) (hz : ∀ i ∉ boundarySet bd, z i = ∑ j, w i j • z j)
    (convexOrder : ∀ i j k : Fin (n+1), i≤j → j≤k → 0 ≤ twice (z (bd i)) (z (bd j)) (z (bd k)))
    (hor : ∀ f, 0 ≤ twice (z (d.a f)) (z (d.b f)) (z (d.c f)))
    (separate : Pairwise (fun f g => Disjoint (interior (convexHull ℝ (range (z ∘ d.corners f))))
      (interior (convexHull ℝ (range (z ∘ d.corners g)))))) :
    ∃ q : V → Point, (∀ i, ∃ j, q i = z (bd j)) ∧ (∀ j, q (bd j) = z (bd j)) ∧
      Pairwise (fun f g => Disjoint (interior (convexHull ℝ (range (q ∘ d.corners f))))
        (interior (convexHull ℝ (range (q ∘ d.corners g))))) ∧
      (∑ f ∈ marked, triangleArea (z ∘ d.corners f)) ≤ ∑ f ∈ marked, triangleArea (q ∘ d.corners f) := by
  have pos (f : F) : 0 ≤ signedFace (fun i => z i 0) (fun i => z i 1) (d.corners f) := by
    have h := hor f
    simp [signedFace,orientPair,Disk.corners,twice] at *
    linarith
  obtain ⟨p,hp,hwp,_,harea⟩ := exists_boundary_area_ge d.corners marked (boundarySet bd)
    w hw hn hc z hz (fun f _ => pos f)
  let q := rootPoint (boundarySet bd) p z
  have hfix (j : Fin (n+1)) : q (bd j) = z (bd j) := by
    rw [show q (bd j) = _ from rootPoint_eq_boundary bd p hp z (bd j),
      rootIndex_mem bd p hp, rootVertex_on]
  have he (i : V) (hi : i ∉ boundarySet bd) : neighbors d.ends i (p i) := by
    apply edges i hi
    apply lt_of_le_of_ne (hn i (p i))
    intro H
    have := Finset.prod_eq_zero (f:=fun j => w j (p j)) (Finset.mem_univ i) H.symm
    exact hwp.ne' this
  have hqo (f : F) : 0 ≤ twice (q (d.a f)) (q (d.b f)) (q (d.c f)) :=
    forest_orientation d bd bdinj cycle border p hp he z convexOrder f
  refine ⟨q,fun i => ⟨_,rootPoint_eq_boundary bd p hp z i⟩,hfix,?_,harea⟩
  apply d.disjoint_mapped_interiors z q
  · intro i; rw [cycle]; exact hfix i
  · intro i; rw [cycle]; exact hfix (succCyc i)
  · exact hor
  · exact hqo
  · exact separate
end
end FelixDisk.Planar
end

-- PrepWeights
section
namespace FelixDisk.Subdivision
open Set Finset Geometry OMA.S_mo_163893
open scoped Classical
noncomputable section

/-- A nonconstant linear height has an original vertex strictly above each interior point. -/
theorem higher_vertex {S : Finset Point} {x : Point} (hx : x ∈ interior (convexHull ℝ (S : Set Point)))
    (L : Point →L[ℝ] ℝ) (hL : L≠0) : ∃ a ∈ S, L x<L a := by
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hv : ∃ v, 0<L v := by
    by_contra! h
    apply hL
    ext v
    have ht := h (-v)
    simpa using le_antisymm (h v) (by simpa using ht)
  obtain ⟨v,hv⟩ := hv
  let r := δ/(2*(‖v‖+1))
  have hr : 0<r := by dsimp [r]; positivity
  have hh : r*(2*(‖v‖+1))=δ := by dsimp [r]; field_simp
  have h1 : x+r • v ∈ convexHull ℝ (S : Set Point) := by
    apply hball
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    nlinarith [norm_nonneg v,mul_nonneg (norm_nonneg v) hr.le]
  by_contra! h
  have hsub : convexHull ℝ (S:Set Point) ⊆ {y | L y≤ L x} := by
    apply convexHull_min (fun a ha => h a ha)
    exact convex_halfSpace_le L.toLinearMap.isLinear (L x)
  have hbad := hsub h1
  change L (x+r • v) ≤ L x at hbad
  rw [map_add,map_smul,smul_eq_mul] at hbad
  linarith [mul_pos hr hv]

/-- The half-plane condition in an open star produces an ordinary barycentric row,
supported on proper neighbors. -/
theorem weights_from_halfplanes {S : Finset Point} {x : Point} (hs : S.Nonempty)
    (localHigher : ∀ L : Point →L[ℝ] ℝ, L≠0 → ∃ j∈S, L x<L j) :
    ∃ w : Point → ℝ, (∀ j∈S,0≤w j) ∧ ∑ j∈S,w j=1 ∧ ∑ j∈S,w j • j=x := by
  apply Finset.mem_convexHull'.mp
  by_contra h
  obtain ⟨f,c,hlo,hhi⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ (S:Set Point))
    (S.finite_toSet.isCompact_convexHull ℝ).isClosed h
  have hf : f≠0 := by
    rintro rfl
    obtain ⟨a,ha⟩ := hs
    have hp := (hlo a (subset_convexHull ℝ _ ha)).trans hhi
    simp at hp
  obtain ⟨j,hj,hu⟩ := localHigher f hf
  exact (hu.trans (hlo j (subset_convexHull ℝ _ hj))).asymm hhi

end
end FelixDisk.Subdivision
end

-- PrepWeightsEscape
section
namespace FelixDisk.Subdivision
open Set Finset Geometry OMA.S_mo_163893
open scoped Classical
noncomputable section

/-- A finite planar vertex set has a linear height whose values are all distinct. -/
theorem injective_cloud_height (W : Finset Point) :
    ∃ L : Point →L[ℝ] ℝ, Set.InjOn L (W:Set Point) := by
  let forbidden := (W.product W).image (fun p => (p.2 0-p.1 0)/(p.1 1-p.2 1))
  obtain ⟨r,hr⟩ := forbidden.exists_notMem
  let L : Point →L[ℝ] ℝ := EuclideanSpace.proj (𝕜:=ℝ) 0 + r • EuclideanSpace.proj (𝕜:=ℝ) 1
  refine ⟨L,?_⟩
  intro a ha b hb he
  change a 0+r*a 1=b 0+r*b 1 at he
  by_cases h1 : a 1=b 1
  · have h0 : a 0=b 0 := by rw [h1] at he; linarith
    ext i
    fin_cases i <;> assumption
  · apply False.elim
    apply hr
    have e : (b 0-a 0)/(a 1-b 1)=r := (div_eq_iff (sub_ne_zero.mpr h1)).mpr (by linarith)
    exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,e⟩

/-- Every finite nonnegative barycentric walk on distinct vertices reaches the
boundary provided an interior row has no self-loop. This uses no symmetry of weights. -/
theorem barycentric_escape {W : Finset Point} (B : Finset ↥W) (w : ↥W → ↥W → ℝ)
    (rows : ∀ i, ∑ j,w i j = 1) (nonneg : ∀ i j,0≤w i j)
    (noSelf : ∀ i∉B,w i i=0)
    (avg : ∀ i∉B, (i : Point)=∑ j,w i j • (j : Point)) :
    ∀ i, ∃ b∈B, Relation.ReflTransGen (fun i j => 0<w i j) i b := by
  classical
  obtain ⟨L,hL⟩ := injective_cloud_height W
  intro i
  let R := Finset.univ.filter (fun j => Relation.ReflTransGen (fun i j => 0<w i j) i j)
  have hmem (j) : j∈R ↔ Relation.ReflTransGen (fun i j => 0<w i j) i j := by simp [R]
  obtain ⟨k,hk,hm⟩ := R.exists_max_image (fun j => L (j:Point)) ⟨i,(hmem i).mpr .refl⟩
  refine ⟨k,?_,(hmem k).mp hk⟩
  by_contra hkb
  have hadv (j : ↥W) (hj : 0<w k j) : L (j:Point)<L (k:Point) := by
    have hrj := (hmem j).mpr (((hmem k).mp hk).tail hj)
    apply lt_of_le_of_ne (hm j hrj)
    intro he
    have hjk : j=k := Subtype.ext (hL j.prop k.prop he)
    rw [hjk,noSelf k hkb] at hj
    exact (lt_irrefl _ hj)
  have hex : ∃ j, 0<w k j := by
    by_contra! h
    have hz (j) : w k j=0 := le_antisymm (h j) (nonneg _ _)
    simpa [hz] using rows k
  obtain ⟨l,hl⟩ := hex
  have hlt : (∑ j,w k j * L (j:Point)) < ∑ j,w k j * L (k:Point) := by
    apply Finset.sum_lt_sum
    · intro j _
      rcases (nonneg k j).eq_or_lt with hz|hpos
      · simp [←hz]
      · exact mul_le_mul_of_nonneg_left (hadv j hpos).le hpos.le
    · exact ⟨l,Finset.mem_univ _,mul_lt_mul_of_pos_left (hadv l hl) hl⟩
  have he := congrArg L (avg k hkb)
  simp only [map_sum,map_smul,smul_eq_mul] at he
  rw [←Finset.sum_mul,rows,one_mul,←he] at hlt
  exact (lt_irrefl _ hlt)

end
end FelixDisk.Subdivision
end

-- PrepWeightsRow
section
namespace FelixDisk.Subdivision
open Set Finset Geometry OMA.S_mo_163893
open scoped Classical
noncomputable section

theorem cloud_vertex_interior {N n : ℕ} (s : Finset (Fin N)) (v : Fin N → Fin 3 → Point)
    (hv : ∀ i∈s, convexHull ℝ (range (v i)) ⊆ interior (regularHull n)) :
    let W := vertexCloud s v (polygonCorners n)
    ∀ p∈W, p∉polygonCorners n → p∈interior (convexHull ℝ (W:Set Point)) := by
  dsimp only
  intro p hp hB
  rw [vertexCloud_eq] at hp
  obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp ((Finset.mem_union.mp hp).resolve_left hB)
  apply interior_mono _ (hv i (Finset.mem_product.mp hij).1 (subset_convexHull ℝ _ (mem_range_self j)))
  apply convexHull_mono
  rintro _ ⟨j,rfl⟩
  rw [vertexCloud_eq]
  exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))

/-- From angular visibility at each interior vertex to all five weight, support and
absorption hypotheses of the forest boundary reduction. -/
theorem forest_weights {W : Finset Point} (B : Finset ↥W) (adj : ↥W → ↥W → Prop)
    (inside : ∀ i∉B, (i:Point)∈interior (convexHull ℝ (W:Set Point)))
    (visible : ∀ i∉B, ∀ L : Point →L[ℝ] ℝ, (∃ p : ↥W, L (i:Point)<L (p:Point)) →
      ∃ j : ↥W, adj i j ∧ L (i:Point)<L (j:Point)) :
    ∃ w : ↥W → ↥W → ℝ, (∀ i,∑ j,w i j=1) ∧ (∀ i j,0≤w i j) ∧
      (∀ i∉B,∀ j,0<w i j → adj i j) ∧
      (∀ i,∃ b∈B, Relation.ReflTransGen (fun i j => 0<w i j) i b) ∧
      (∀ i∉B, (i:Point)=∑ j,w i j • (j:Point)) := by
  classical
  have row (i : ↥W) : ∃ u : ↥W → ℝ, (∑ j,u j=1) ∧ (∀ j,0≤u j) ∧
      (i∉B → (∀ j,0<u j → adj i j) ∧ u i=0 ∧ (i:Point)=∑ j,u j • (j:Point)) := by
    by_cases hb : i∈B
    · exact ⟨fun j => if j=i then 1 else 0,by simp,fun j => by by_cases he : j=i <;> simp [he],fun h => (h hb).elim⟩
    let J := Finset.univ.filter (fun j => j≠i ∧ adj i j)
    let S := J.image (fun j : ↥W => (j:Point))
    have high (L : Point →L[ℝ] ℝ) (hL : L≠0) : ∃ p∈S,L (i:Point)<L p := by
      obtain ⟨p,hp,hup⟩ := higher_vertex (inside i hb) L hL
      obtain ⟨j,hj,hlt⟩ := visible i hb L ⟨⟨p,hp⟩,hup⟩
      have hne : j≠i := by rintro rfl; exact hlt.false
      exact ⟨j,Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne,hj⟩),hlt⟩
    have hL0 : (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2) : Point →L[ℝ] ℝ) ≠ 0 := by
      intro h
      have he := DFunLike.congr_fun h (!₂[1,0]:Point)
      norm_num at he
    obtain ⟨p,hp,_⟩ := high _ hL0
    obtain ⟨u,hu,hu1,hu2⟩ := weights_from_halfplanes ⟨p,hp⟩ high
    rw [Finset.sum_image (fun a _ b _ he => Subtype.ext he)] at hu1 hu2
    let w (j : ↥W) := if j∈J then u (j:Point) else 0
    have hfilter : Finset.univ.filter (fun j : ↥W => j∈J) = J := by ext j; simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    have eq_sum (f : ↥W → ℝ) : ∑ j,(if j∈J then f j else 0) = ∑ j∈J,f j := by
      rw [←Finset.sum_filter,hfilter]
    have hn (j : ↥W) : 0≤w j := by
      dsimp [w]; split
      next hj => exact hu j (Finset.mem_image_of_mem _ hj)
      next => exact le_rfl
    refine ⟨w,(eq_sum _).trans hu1,hn,fun _ => ⟨?_,by simp [w,J],?_⟩⟩
    · intro j hj
      by_contra hx
      simp [w,J,hx] at hj
    · rw [←hu2]
      change _ = ∑ j,(if j∈J then u (j:Point) else 0) • (j:Point)
      simp only [ite_smul,zero_smul,←Finset.sum_filter]
      rw [hfilter]
  choose w hsum hpos hinner using row
  have havg := fun i hi => (hinner i hi).2.2
  exact ⟨w,hsum,hpos,fun i hi => (hinner i hi).1,
    barycentric_escape B w hsum hpos (fun i hi => (hinner i hi).2.1) havg,havg⟩

end
end FelixDisk.Subdivision
end

-- PrepWeightsComplex
section
namespace FelixDisk.Subdivision
open Set Finset Geometry OMA.S_mo_163893
open scoped Classical
noncomputable section

theorem maximal_complex_weights {W : Finset Point} {K : SimplicialComplex ℝ Point}
    (hW : K.vertices=(W:Set Point)) (gp : GeneralPosition W)
    (hmax : ∀u : Finset Point,u.Nonempty → u⊆W → Independent u → (∀f∈K.faces,Fits u f) → u∈K.faces)
    (B : Finset ↥W) (inside : ∀i∉B, (i:Point)∈interior (convexHull ℝ (W:Set Point))) :
    ∃ w : ↥W → ↥W → ℝ, (∀ i,∑ j,w i j=1) ∧ (∀ i j,0≤w i j) ∧
      (∀ i∉B,∀ j,0<w i j → ({(i:Point),(j:Point)} : Finset Point)∈K.faces) ∧
      (∀ i,∃ b∈B, Relation.ReflTransGen (fun i j => 0<w i j) i b) ∧
      (∀ i∉B, (i:Point)=∑ j,w i j • (j:Point)) := by
  apply forest_weights B _ inside
  rintro i _ L ⟨p,hp⟩
  obtain ⟨j,hj,he,hlt⟩ := Ear.improving_neighbor hW gp hmax L.toLinearMap i.prop ⟨p,p.prop,hp⟩
  exact ⟨⟨j,hj⟩,he,hlt⟩

end
end FelixDisk.Subdivision
end

-- PrepEulerRank
section
namespace FelixDisk.Planar
open Finset Relation
open scoped Classical
noncomputable section

/-- Rank-nullity for the primal difference map and dual circulation: a connected
primal graph and connected dual with closed face boundaries give V+F≤E+1. -/
theorem disk_euler_le {V E F : Type*} [Fintype V] [Fintype E] [Fintype F] [DecidableEq F]
    (ends : E → V × V) (dual : E → Option F × Option F) (base : V)
    (primal : ∀ v, ReflTransGen (neighbors ends) v base)
    (conn : ∀ f, ReflTransGen (neighbors dual) (some f) none)
    (cycle : ∀ (x : V → ℝ) f, ∑ e,dualInc dual f e * difference ends x e = 0) :
    Fintype.card V + Fintype.card F ≤ Fintype.card E + 1 := by
  let d := difference ends
  let D := circulation (dualInc dual)
  have constant (x : d.ker) {u v} (hu : neighbors ends u v) : x.val u=x.val v := by
    obtain ⟨e,he|he⟩ := hu
    all_goals
      have h := congrFun (LinearMap.mem_ker.mp x.prop) e
      simp [d,difference,he] at h
    · exact (sub_eq_zero.mp h).symm
    · exact (sub_eq_zero.mp h)
  have pathEq (x : d.ker) {v b : V} (hp : ReflTransGen (neighbors ends) v b) : x.val v=x.val b := by
    induction hp with
    | refl => rfl
    | tail _ h ih => exact ih.trans (constant x h)
  have val_base (x : d.ker) (v : V) : x.val v=x.val base := pathEq x (primal v)
  let ev : d.ker →ₗ[ℝ] ℝ :=
    { toFun := fun x => x.val base
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hi : Function.Injective ev := by
    intro x y h
    apply Subtype.ext; funext v
    exact (val_base x v).trans (h.trans (val_base y v).symm)
  have h1 := LinearMap.finrank_le_finrank_of_injective hi
  have hsub : d.range ≤ D.ker := by
    rintro _ ⟨x,rfl⟩
    exact LinearMap.mem_ker.mpr (funext (cycle x))
  have h2 := Submodule.finrank_mono hsub
  have h3 := d.finrank_range_add_finrank_ker
  have h4 := D.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (dual_surjective dual conn),finrank_top] at h4
  simp only [Module.finrank_pi,Module.finrank_self] at h1 h3 h4
  omega

theorem cycle_of_dart_sides {V E F : Type*} [Fintype E] [DecidableEq F]
    (ends : E → V × V) (dual : E → Option F × Option F) (a b c : F → V)
    (sides : ∀ (f:F) (g : V → V → ℝ),g (a f) (b f)+g (b f) (c f)+g (c f) (a f) =
      ∑ e,((if (dual e).1=some f then g (ends e).1 (ends e).2 else 0) +
           (if (dual e).2=some f then g (ends e).2 (ends e).1 else 0))) :
    ∀ (x : V → ℝ) f, ∑ e,dualInc dual f e * difference ends x e = 0 := by
  intro x f
  have h := sides f (fun i j => x j - x i)
  simp only [dualInc,difference,LinearMap.coe_mk,AddHom.coe_mk,sub_mul,ite_mul,one_mul,zero_mul]
  convert h.symm.trans (show (x (b f)-x (a f))+(x (c f)-x (b f))+(x (a f)-x (c f))=0 by ring) using 1
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> ring

end
end FelixDisk.Planar

namespace FelixDisk.Subdivision
open OMA.S_mo_163893 Set Finset Geometry Relation
open scoped Classical
noncomputable section

theorem primal_connected {W : Finset Point} {K : SimplicialComplex ℝ Point} (hne : W.Nonempty)
    (hW : K.vertices=(W:Set Point)) (gp : GeneralPosition W)
    (hmax : ∀u : Finset Point,u.Nonempty → u⊆W → Independent u → (∀f∈K.faces,Fits u f) → u∈K.faces) :
    ∃ b : ↥W, ∀ i : ↥W,ReflTransGen (fun i j : ↥W => i≠j ∧ ({(i:Point),(j:Point)}:Finset Point)∈K.faces) i b := by
  obtain ⟨L,hL⟩ := injective_cloud_height W
  obtain ⟨b,hb,hbM⟩ := W.exists_max_image L hne
  let adj (i j : ↥W) := i≠j ∧ ({(i:Point),(j:Point)}:Finset Point)∈K.faces
  refine ⟨⟨b,hb⟩,?_⟩
  intro i
  let R := Finset.univ.filter (fun t : ↥W => ReflTransGen adj i t)
  have mem (t) : t∈R ↔ ReflTransGen adj i t := by simp [R]
  obtain ⟨p,hp,hpM⟩ := R.exists_max_image (fun j => L (j:Point)) ⟨i,(mem i).mpr .refl⟩
  suffices hpb : p=⟨b,hb⟩ from hpb ▸ (mem p).mp hp
  by_contra hn
  have hlt := lt_of_le_of_ne (hbM p p.prop) (fun h => hn (Subtype.ext (hL p.prop hb h)))
  obtain ⟨q,hq,hed,hup⟩ := Ear.improving_neighbor hW gp hmax L.toLinearMap p.prop ⟨b,hb,hlt⟩
  have hadj : adj p ⟨q,hq⟩ := ⟨fun he => (ne_of_lt hup) (congrArg (fun z : ↥W => L (z:Point)) he),hed⟩
  exact hup.not_ge (hpM ⟨q,hq⟩ ((mem _).mpr (((mem _).mp hp).tail hadj)))

end
end FelixDisk.Subdivision
end

-- EarSweep
section
open Set Finset Geometry OMA.S_mo_163893
namespace FelixDisk.Ear
open FelixDisk.Subdivision
open scoped Classical
noncomputable section

def sweepX (t : ℝ) : Point →ₗ[ℝ] ℝ where
  toFun p := p 0+t*p 1
  map_add' p q := by simp;ring
  map_smul' r p := by simp;ring

def sweepY : Point →ₗ[ℝ] ℝ where
  toFun p := p 1
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

theorem generic_sweep (W:Finset Point) : ∃ t:ℝ, Set.InjOn (sweepX t) (W:Set Point) := by
  let bad := (W×ˢW).image (fun e => (e.2 0-e.1 0)/(e.1 1-e.2 1))
  obtain ⟨t,ht⟩ := Finset.exists_notMem bad
  refine ⟨t,?_⟩
  intro x hx y hy he
  change x 0+t*x 1=y 0+t*y 1 at he
  by_cases hy' : x 1=y 1
  · ext i;fin_cases i <;> dsimp <;> rw [hy'] at he <;> linarith
  · exfalso
    apply ht (Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,?_⟩)
    exact (div_eq_iff (sub_ne_zero.mpr hy')).mpr (by linarith)

def dropX (t:ℝ) (o p:Point) : ℝ := sweepX t o - sweepX t p
def riseY (o p:Point) : ℝ := sweepY p - sweepY o
def sweepSlope (t:ℝ) (o p:Point) : ℝ := riseY o p / dropX t o p

theorem sweep_det (t:ℝ) (o a b:Point) : Ray.side o a b =
    riseY o a * dropX t o b - riseY o b * dropX t o a := by
  change (a 0-o 0)*(b 1-o 1)-(a 1-o 1)*(b 0-o 0) =
    (a 1-o 1)*(o 0+t*o 1-(b 0+t*b 1))-(b 1-o 1)*(o 0+t*o 1-(a 0+t*a 1))
  ring

theorem slope_inj {W : Finset Point} (gp : GeneralPosition W) {t:ℝ} {o a b:Point}
    (ho:o∈W) (ha:a∈W) (hb:b∈W) (da:0<dropX t o a) (db:0<dropX t o b)
    (eq : sweepSlope t o a=sweepSlope t o b) : a=b := by
  have det : Ray.side o a b=0 := by
    rw [sweep_det t]
    exact sub_eq_zero.mpr ((div_eq_div_iff da.ne' db.ne').mp eq)
  have na : o≠a := fun h => by rw [←h] at da; simp [dropX] at da
  have nb : b≠o := fun h => by rw [h] at db; simp [dropX] at db
  exact ((on_line gp hb ho ha (side_zero_line na det)).resolve_left nb).symm

theorem functional_coordinates (L : Point→ₗ[ℝ] ℝ) (e:XY≃ᵃ[ℝ] Point) (p:XY) :
    L (e p)-L (e tip)=p.1*(L (e firstSpoke)-L (e tip))+p.2*(L (e secondSpoke)-L (e tip)) := by
  let f := L.toAffineMap.comp e.toAffineMap
  have he : p = p.1 • firstSpoke + p.2 • secondSpoke := by ext <;> simp [firstSpoke,secondSpoke]
  have h1 := f.map_vadd (0:XY) firstSpoke
  have h2 := f.map_vadd (0:XY) secondSpoke
  have hp := f.map_vadd (0:XY) (p.1 • firstSpoke+p.2 • secondSpoke)
  simp only [vadd_eq_add,add_zero,map_add,map_smul,smul_eq_mul] at hp h1 h2
  rw [←he] at hp
  change f p-f 0=p.1*(f firstSpoke-f 0)+p.2*(f secondSpoke-f 0)
  rw [hp,h1,h2];ring

/-- Successive lower neighbors in sweep order span a true triangle face. -/
theorem successive_face {W : Finset Point} {K : SimplicialComplex ℝ Point}
    (hW : K.vertices=(W:Set Point)) (gp : GeneralPosition W)
    (hmax : ∀u:Finset Point,u.Nonempty → u⊆W → Independent u → (∀f∈K.faces,Fits u f) → u∈K.faces)
    (t:ℝ) {o a b : Point} (edA : supportEdge K o a) (edB : supportEdge K o b)
    (da:0<dropX t o a) (db:0<dropX t o b) (lt:sweepSlope t o a<sweepSlope t o b)
    (succ : ∀p∈W,supportEdge K o p → 0<dropX t o p →
      sweepSlope t o a<sweepSlope t o p → sweepSlope t o p<sweepSlope t o b → False) :
    ({o,a,b}:Finset Point)∈K.faces := by
  have cross := (div_lt_div_iff₀ da db).mp lt
  have det : Ray.side o a b≠0 := by rw [sweep_det t];linarith
  obtain ⟨e,h0,h1,h2⟩ := wedge_frame o a b det
  rw [←h0,←h1,←h2]
  apply consecutive_face e hW gp hmax
  · refine ⟨fun he => edA.1 (h0.symm.trans ((congrArg e he).trans h1)),?_⟩
    rw [h0,h1];exact edA.2
  · refine ⟨fun he => edB.1 (h0.symm.trans ((congrArg e he).trans h2)),?_⟩
    rw [h0,h2];exact edB.2
  · intro q hed qpos
    have hX := functional_coordinates (sweepX t) e q
    have hY := functional_coordinates sweepY e q
    rw [h0,h1,h2] at hX hY
    have DX : dropX t o (e q) = q.1*dropX t o a + q.2*dropX t o b := by
      unfold dropX;linarith
    have DY : riseY o (e q)=q.1*riseY o a+q.2*riseY o b := hY
    have dq : 0<dropX t o (e q) := DX ▸ add_pos (mul_pos qpos.1 da) (mul_pos qpos.2 db)
    have edq : supportEdge K o (e q) := ⟨fun he => hed.1 (e.injective (h0.trans he)),by rw [←h0];exact hed.2⟩
    apply succ (e q) (windowMem.mp (frameEnds hW hed).2) edq dq
    · apply (div_lt_div_iff₀ da dq).mpr
      rw [DX,DY]
      nlinarith [mul_pos qpos.2 (sub_pos.mpr cross)]
    · apply (div_lt_div_iff₀ dq db).mpr
      rw [DX,DY]
      nlinarith [mul_pos qpos.1 (sub_pos.mpr cross)]

end
end FelixDisk.Ear
end

-- EarEuler
section
open Set Finset Geometry OMA.S_mo_163893
namespace FelixDisk.Ear
open FelixDisk.Subdivision
open scoped Classical
noncomputable section

private def lower (t:ℝ) (W:Finset Point) (K:SimplicialComplex ℝ Point) (v u:Point) : Prop :=
  u∈W ∧ supportEdge K v u ∧ 0<dropX t v u

/-- Sweep labels: the first descending edge at a vertex labels the vertex; each
further descending edge labels the triangle between it and the previous edge. -/
private def tag {W:Finset Point} {K:SimplicialComplex ℝ Point} (t:ℝ)
    (e:↥(cells W K 2)) : Sum ↥W ↥(cells W K 3) → Prop
  | .inl v => ∃u,lower t W K v u ∧ e.val={v.val,u} ∧
      ∀w,lower t W K v w → sweepSlope t v u ≤ sweepSlope t v w
  | .inr f => ∃v∈W,∃u,lower t W K v u ∧ ∃w,lower t W K v w ∧
      sweepSlope t v w<sweepSlope t v u ∧ e.val={v,u} ∧ f.val={v,u,w}

private theorem label_pair {W : Finset Point} {K : SimplicialComplex ℝ Point}
    (hW : K.vertices=(W:Set Point)) (gp : GeneralPosition W)
    (hmax : ∀u:Finset Point,u.Nonempty → u⊆W → Independent u → (∀f∈K.faces,Fits u f) → u∈K.faces)
    (t:ℝ) (e:↥(cells W K 2)) {v u : Point} (hv:v∈W) (hu : lower t W K v u) (he:e.val={v,u}) :
    ∃g,tag t e g := by
  let T := W.filter (fun w => lower t W K v w ∧ sweepSlope t v w<sweepSlope t v u)
  by_cases ne : T.Nonempty
  · obtain ⟨w,hw,prev⟩ := T.exists_max_image (sweepSlope t v) ne
    obtain ⟨hwW,hwL,ltwu⟩ := Finset.mem_filter.mp hw
    have face := successive_face hW gp hmax t hwL.2.1 hu.2.1 hwL.2.2 hu.2.2 ltwu (by
      intro p hp ed dp low high
      exact low.not_ge (prev _ (Finset.mem_filter.mpr ⟨hp,⟨hp,ed,dp⟩,high⟩)))
    have hwu : w≠u := fun h => ltwu.ne (congrArg (sweepSlope t v) h)
    have hu3 : ({v,u,w}:Finset Point)∈cells W K 3 := by
      apply mem_cells.mpr
      refine ⟨by simp [Finset.insert_subset_iff,hv,hu.1,hwW],?_,?_⟩
      · simpa only [Finset.insert_comm,Finset.pair_comm] using face
      · simp [hu.2.1.1,hwL.2.1.1,hwu.symm]
    exact ⟨.inr ⟨_,hu3⟩,v,hv,u,hu,w,hwL,ltwu,he,rfl⟩
  · refine ⟨.inl ⟨v,hv⟩,u,hu,he,fun w hw => le_of_not_gt ?_⟩
    exact fun h => ne ⟨w,Finset.mem_filter.mpr ⟨hw.1,hw,h⟩⟩

private theorem edge_label {W : Finset Point} {K : SimplicialComplex ℝ Point}
    (hW : K.vertices=(W:Set Point)) (gp : GeneralPosition W)
    (hmax : ∀u:Finset Point,u.Nonempty → u⊆W → Independent u → (∀f∈K.faces,Fits u f) → u∈K.faces)
    (t:ℝ) (inj : Set.InjOn (sweepX t) (W:Set Point)) (e:↥(cells W K 2)) : ∃g,tag t e g := by
  obtain ⟨sub,hf,card⟩ := mem_cells.mp e.prop
  obtain ⟨v,u,hne,he⟩ := Finset.card_eq_two.mp card
  have hv : v∈W := sub (by rw [he];simp)
  have hu : u∈W := sub (by rw [he];simp)
  have hxu : sweepX t v≠sweepX t u := fun h => hne (inj hv hu h)
  rw [he] at hf
  rcases lt_or_gt_of_ne hxu with H|H
  · have eq : e.val={u,v} := he.trans (Finset.pair_comm _ _)
    exact label_pair hW gp hmax t e hu ⟨hv,⟨hne.symm,by rw [Finset.pair_comm];exact hf⟩,sub_pos.mpr H⟩ eq
  · exact label_pair hW gp hmax t e hv ⟨hu,⟨hne,hf⟩,sub_pos.mpr H⟩ he

private theorem unique_label {W : Finset Point} {K : SimplicialComplex ℝ Point} (gp : GeneralPosition W)
    (t : ℝ) (inj : Set.InjOn (sweepX t) (W:Set Point)) {e d : ↥(cells W K 2)} (g)
    (h : tag t e g) (k : tag t d g) : e=d := by
  cases g with
  | inl v =>
    obtain ⟨u,hu,eu,minu⟩ := h
    obtain ⟨w,hw,ew,minw⟩ := k
    have heq := slope_inj gp v.prop hu.1 hw.1 hu.2.2 hw.2.2 ((minu w hw).antisymm (minw u hu))
    exact Subtype.ext (eu.trans ((congrArg (fun p => ({v.val,p}:Finset Point)) heq).trans ew.symm))
  | inr f =>
    obtain ⟨v,hv,u,hu,w,hw,ltwu,eu,F⟩ := h
    obtain ⟨V,hV,U,hU,Z,hZ,ltZU,eU,G⟩ := k
    have mem (x a b c:Point) (h:x∈({a,b,c}:Finset Point)) : x=a ∨ x=b ∨ x=c := by simpa using h
    have top (x a b c:Point) (h:x∈({a,b,c}:Finset Point))
        (hb : lower t W K a b) (hc : lower t W K a c) : sweepX t x ≤ sweepX t a := by
      rcases mem _ _ _ _ h with H|H|H <;> subst x
      · exact le_rfl
      · exact (sub_pos.mp hb.2.2).le
      · exact (sub_pos.mp hc.2.2).le
    have Fg (p : Point) (hp:p∈({v,u,w}:Finset Point)) : p∈({V,U,Z}:Finset Point) := by rwa [←G,F]
    have Gf (p : Point) (hp:p∈({V,U,Z}:Finset Point)) : p∈({v,u,w}:Finset Point) := by rwa [←F,G]
    have idv := inj hv hV ((top _ _ _ _ (Fg v (by simp)) hU hZ).antisymm (top _ _ _ _ (Gf V (by simp)) hu hw))
    subst V
    have a := mem _ _ _ _ (Fg u (by simp))
    have b := mem _ _ _ _ (Fg w (by simp))
    have ua := hu.2.1.1
    have wa := hw.2.1.1
    have iu : u=U := by
      rcases a with eq|eq|eq
      · exact (ua eq.symm).elim
      · exact eq
      · subst u
        rcases b with hh|hh|hh
        · exact (wa hh.symm).elim
        · rw [hh] at ltwu;linarith
        · rw [hh] at ltwu;linarith
    exact Subtype.ext (eu.trans ((congrArg (fun p => ({v,p}:Finset Point)) iu).trans eU.symm))

/-- Sweeping a finite saturated plane complex counts its edge set injectively
by nonminimum vertices and distinct triangle faces. -/
theorem euler_sweep_le {W : Finset Point} {K : SimplicialComplex ℝ Point}
    (ne : W.Nonempty) (hW : K.vertices=(W:Set Point)) (gp : GeneralPosition W)
    (hmax : ∀u:Finset Point,u.Nonempty → u⊆W → Independent u → (∀f∈K.faces,Fits u f) → u∈K.faces) :
    (cells W K 2).card+1 ≤ W.card+(cells W K 3).card := by
  obtain ⟨t,inj⟩ := generic_sweep W
  obtain ⟨m,hm,hmin⟩ := W.exists_min_image (sweepX t) ne
  choose g hg using edge_label hW gp hmax t inj
  let map : Option ↥(cells W K 2) → Sum ↥W ↥(cells W K 3)
    | none => .inl ⟨m,hm⟩
    | some e => g e
  have avoid (e:↥(cells W K 2)) : g e≠.inl ⟨m,hm⟩ := by
    intro h
    have HE := hg e
    rw [h] at HE
    obtain ⟨u,hu,_,_⟩ := HE
    exact (sub_pos.mp hu.2.2).not_ge (hmin u hu.1)
  have hi : Function.Injective map := by
    intro a b hab
    cases a with
    | none => cases b with
              | none => rfl
              | some d => exact (avoid d hab.symm).elim
    | some e => cases b with
                | none => exact (avoid e hab).elim
                | some d =>
                  congr 1
                  have hgd : g e=g d := hab
                  exact unique_label gp t inj (g d) (hgd ▸ hg e) (hg d)
  simpa using Fintype.card_le_of_injective map hi

end
end FelixDisk.Ear
end

-- EarSlots
section
namespace FelixDisk.Subdivision
open Finset Set Geometry OMA.S_mo_163893
open scoped Classical
noncomputable section
variable {W:Finset Point} {K:SimplicialComplex ℝ Point}

private theorem edgeSlot_spec (s : ↥(cells W K 2) × Fin 2) :
    let p := Planar.edgeSlot cellEnds s
    p.1≠p.2 ∧ ({(p.1:Point),(p.2:Point)}:Finset Point)=s.1.val := by
  obtain ⟨e,i⟩ := s
  obtain ⟨H,H'⟩ := cellEnds_spec e
  fin_cases i
  · exact ⟨H,H'⟩
  · exact ⟨H.symm,(Finset.pair_comm _ _).trans H'⟩

theorem edgeSlot_injective : Function.Injective (Planar.edgeSlot (@cellEnds W K)) := by
  rintro ⟨e,i⟩ ⟨f,j⟩ h
  have H := (edgeSlot_spec (e,i)).2
  rw [h] at H
  obtain rfl : e=f := Subtype.ext (H.symm.trans (edgeSlot_spec (f,j)).2)
  fin_cases i <;> fin_cases j
  all_goals first | rfl | (exfalso; first | exact (cellEnds_spec e).1 (congrArg Prod.fst h) | exact (cellEnds_spec e).1 (congrArg Prod.snd h))

theorem mem_range_edgeSlot {u v:↥W} :
    (u,v)∈Set.range (Planar.edgeSlot (@cellEnds W K)) ↔
      u≠v ∧ ({(u:Point),(v:Point)}:Finset Point)∈K.faces := by
  constructor
  · rintro ⟨s,hs⟩
    have HH := edgeSlot_spec s
    dsimp only at HH
    rw [hs] at HH
    exact ⟨HH.1,HH.2 ▸ (mem_cells.mp s.1.prop).2.1⟩
  · rintro ⟨huv,hf⟩
    let e : ↥(cells W K 2) := ⟨{u.val,v.val},mem_cells.mpr ⟨by simp [Finset.insert_subset_iff,u.prop,v.prop],hf,
      by simp [show u.val≠v.val from fun he => huv (Subtype.ext he)]⟩⟩
    obtain ⟨hne,he⟩ := cellEnds_spec e
    have either (x : ↥W) (hx : x.val∈e.val) : x=u ∨ x=v := by
      have ha : x.val=u.val ∨ x.val=v.val := by simpa [e] using hx
      exact ha.imp Subtype.ext Subtype.ext
    have h1 := either (cellEnds e).1 (he ▸ (by simp))
    have h2 := either (cellEnds e).2 (he ▸ (by simp))
    rcases h1 with a|a <;> rcases h2 with b|b
    · exact (hne (a.trans b.symm)).elim
    · exact ⟨(e,0),Prod.ext a b⟩
    · exact ⟨(e,1),Prod.ext b a⟩
    · exact (hne (a.trans b.symm)).elim

theorem neighbors_cellEnds_iff {u v:↥W} : Planar.neighbors (@cellEnds W K) u v ↔
    u≠v ∧ ({(u:Point),(v:Point)}:Finset Point)∈K.faces := by
  rw [←mem_range_edgeSlot]
  constructor
  · rintro ⟨e,h|h⟩
    · exact ⟨(e,0),h⟩
    · exact ⟨(e,1),congrArg Prod.swap h⟩
  · rintro ⟨⟨e,i⟩,h⟩
    refine ⟨e,?_⟩
    fin_cases i
    · exact Or.inl h
    · exact Or.inr (congrArg Prod.swap h)

end
end FelixDisk.Subdivision
end

-- PrepGeoDisk
section
namespace FelixDisk.Subdivision
open Set Finset Geometry OMA.S_mo_163893
open scoped Classical
noncomputable section

/-- A saturated general-position planar complex with a specified exterior boundary
satisfies the oriented-disk interface used by the forest estimate. -/
theorem exists_oriented_disk {W : Finset Point} {K : SimplicialComplex ℝ Point} {H : Type*} [Fintype H]
    (ne : W.Nonempty) (gp : GeneralPosition W) (hW : K.vertices=(W:Set Point))
    (hmax : ∀u:Finset Point,u.Nonempty → u⊆W → Independent u → (∀f∈K.faces,Fits u f) → u∈K.faces)
    (outer : H → ↥W × ↥W) (oinj : Function.Injective outer) (one : ∀ h,(outer h).1≠(outer h).2)
    (rim : ∀u v : ↥W,u≠v → ((¬∃x∈W,0<Ray.side u v x) ↔ ∃h, (outer h).swap=(u,v))) :
    ∃ d : Planar.Disk ↥W ↥(cells W K 2) (GeoFaces W K) H,
      d.ends=cellEnds ∧ d.outer=outer ∧ d.a=(fun f => faceOrder gp f 0) ∧
      d.b=(fun f => faceOrder gp f 1) ∧ d.c=(fun f => faceOrder gp f 2) := by
  let z := @faceOrder W K gp
  let ends := @cellEnds W K
  have clean (h : H) (x : Point) (hx : x∈W) : Ray.side (outer h).2 (outer h).1 x≤0 :=
    not_lt.mp (fun hx' => ((rim _ _ (one h).symm).mpr ⟨h,rfl⟩) ⟨x,hx,hx'⟩)
  have ud := all_darts_injective (K:=K) gp outer oinj clean
  have ue := edgeSlot_injective (W:=W) (K:=K)
  have cover : Set.range (Planar.dartEnds z outer)=Set.range (Planar.edgeSlot ends) := by
    ext ⟨u,v⟩
    exact (all_darts_range gp hW hmax outer one rim u v).trans mem_range_edgeSlot.symm
  let e := Planar.dartsEquivOfCoverage z outer ends ud ue cover
  have agree := Planar.dartsEquiv_agrees z outer ends ud ue cover
  let dual := Planar.dartDual e
  let a (f : GeoFaces W K) := z f 0
  let b (f : GeoFaces W K) := z f 1
  let c (f : GeoFaces W K) := z f 2
  have sides (f : GeoFaces W K) (g : ↥W → ↥W → ℝ) :
      g (a f) (b f)+g (b f) (c f)+g (c f) (a f) =
       ∑ k,((if (dual k).1 = some f then g (ends k).1 (ends k).2 else 0)+
            (if (dual k).2 = some f then g (ends k).2 (ends k).1 else 0)) := by
    have h := Planar.dart_sum z outer ends e agree (fun o x y => if o=some f then g x y else 0)
    simpa [Fin.sum_univ_three,←ite_add,add_assoc,a,b,c,dual] using h
  let g (u v : ↥W) := u.val 0*v.val 1-u.val 1*v.val 0
  have area (f : GeoFaces W K) : 0<g (a f) (b f)+g (b f) (c f)+g (c f) (a f) := by
    convert (faceOrder_spec gp f).2 using 1
    dsimp only [g,a,b,c,z,Ray.side]; ring
  have conn := Planar.dual_connected_of_positive ends dual a b c g (fun u v => by dsimp [g]; ring) area (fun f => sides f g)
  obtain ⟨root,hroot⟩ := primal_connected ne hW gp hmax
  have primal (i : ↥W) : Relation.ReflTransGen (Planar.neighbors ends) i root :=
    Relation.ReflTransGen.mono (fun _ _ => neighbors_cellEnds_iff.mpr) i root (hroot i)
  have le1 := Planar.disk_euler_le ends dual root primal conn (Planar.cycle_of_dart_sides ends dual a b c sides)
  have le2 := Ear.euler_sweep_le ne hW gp hmax
  have euler : Fintype.card ↥W + Fintype.card (GeoFaces W K) = Fintype.card ↥(cells W K 2)+1 :=
    le_antisymm le1 (by simpa [GeoFaces] using le2)
  let d := Planar.disk_of_darts z outer ends e agree (fun i => (i:Point)) (fun f => (faceOrder_spec gp f).2) euler
  exact ⟨d,rfl,rfl,rfl,rfl,rfl⟩

end
end FelixDisk.Subdivision
end

-- CapTents
section
namespace FelixDisk.Cap
open Set Real MeasureTheory
open OMA.S_mo_163893

noncomputable def line (a b u v x : ℝ) := ((b-x)*u + (x-a)*v)/(b-a)
noncomputable def pt (x y : ℝ) : Point := !₂[x,y]
noncomputable def vertices (h : ℝ → ℝ) (a b c : ℝ) : Fin 3 → Point :=
  ![pt a (h a),pt b (h b),pt c (h c)]

theorem line_left {a b : ℝ} (hab : a<b) (u v : ℝ) : line a b u v a = u := by
  unfold line; field_simp [sub_ne_zero.mpr hab.ne']; ring

theorem line_right {a b : ℝ} (hab : a<b) (u v : ℝ) : line a b u v b = v := by
  unfold line; field_simp [sub_ne_zero.mpr hab.ne']; ring

theorem line_cont (a b u v : ℝ) : Continuous (line a b u v) := by unfold line; fun_prop

theorem line_integral {a b : ℝ} (hab : a<b) (u v : ℝ) :
    (∫ x in a..b, line a b u v x) = (b-a)*(u+v)/2 := by
  have e (x : ℝ) : line a b u v x = ((b*u-a*v)+(v-u)*x)/(b-a) := by unfold line; ring
  simp_rw [e]
  have hc : Continuous (fun x : ℝ => (v-u)*x) := by fun_prop
  rw [intervalIntegral.integral_div,intervalIntegral.integral_add (intervalIntegrable_const (c:=b*u-a*v))
    (hc.intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    integral_id,intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  field_simp [sub_ne_zero.mpr hab.ne']; ring

noncomputable def tent (a b c H x : ℝ) :=
  H * max 0 (min ((x-a)/(b-a)) ((c-x)/(c-b)))

theorem tent_cont (a b c H : ℝ) : Continuous (tent a b c H) := by unfold tent; fun_prop

theorem tent_nonneg (a b c : ℝ) {H : ℝ} (hH : 0 ≤ H) (x : ℝ) : 0≤tent a b c H x :=
  mul_nonneg hH (le_max_left ..)

theorem tent_left {a b c x : ℝ} (hab : a<b) (hbc : b<c) (hx : x≤b) (H : ℝ) :
    tent a b c H x = H*max 0 ((x-a)/(b-a)) := by
  have h1 : (x-a)/(b-a) ≤ 1 := (div_le_one (sub_pos.mpr hab)).mpr (by linarith)
  have h2 : 1 ≤ (c-x)/(c-b) := (one_le_div (sub_pos.mpr hbc)).mpr (by linarith)
  simp [tent,min_eq_left (h1.trans h2)]

theorem tent_right {a b c x : ℝ} (hab : a<b) (hbc : b<c) (hx : b≤x) (H : ℝ) :
    tent a b c H x = H*max 0 ((c-x)/(c-b)) := by
  have h1 : 1 ≤ (x-a)/(b-a) := (one_le_div (sub_pos.mpr hab)).mpr (by linarith)
  have h2 : (c-x)/(c-b) ≤ 1 := (div_le_one (sub_pos.mpr hbc)).mpr (by linarith)
  simp [tent,min_eq_right (h2.trans h1)]

theorem tent_mid_left {a b c x : ℝ} (hab : a<b) (hbc : b<c) (hx : x∈Icc a b) (H : ℝ) :
    tent a b c H x = line a b 0 H x := by
  rw [tent_left hab hbc hx.2, max_eq_right (div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hab.le))]
  unfold line; ring

theorem tent_mid_right {a b c x : ℝ} (hab : a<b) (hbc : b<c) (hx : x∈Icc b c) (H : ℝ) :
    tent a b c H x = line b c H 0 x := by
  rw [tent_right hab hbc hx.1,max_eq_right (div_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hbc.le))]
  unfold line; ring

theorem tent_off_left {a b c x : ℝ} (hab : a<b) (hbc : b<c) (hx : x≤a) (H : ℝ) :
    tent a b c H x = 0 := by
  rw [tent_left hab hbc (hx.trans hab.le),max_eq_left (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hx) (sub_nonneg.mpr hab.le)),mul_zero]

theorem tent_off_right {a b c x : ℝ} (hab : a<b) (hbc : b<c) (hx : c≤x) (H : ℝ) :
    tent a b c H x = 0 := by
  rw [tent_right hab hbc (hbc.le.trans hx),max_eq_left (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hx) (sub_nonneg.mpr hbc.le)),mul_zero]

theorem integral_tent {A B a b c : ℝ} (ha : A ≤ a) (hab : a<b) (hbc : b<c) (hc : c≤ B) (H : ℝ) :
    (∫ x in A..B, tent a b c H x) = (c-a)*H/2 := by
  have hf := (tent_cont a b c H).intervalIntegrable (μ:=volume)
  have hleft : (∫ x in A..a, tent a b c H x)=0 := by
    have h := intervalIntegral.integral_congr (μ:=volume) (a:=A) (b:=a) (g:=fun _ => (0:ℝ))
      (fun x hx => tent_off_left hab hbc ((uIcc_of_le ha) ▸ hx : x∈Icc A a).2 H)
    simpa using h
  have hright : (∫ x in c..B, tent a b c H x)=0 := by
    have h := intervalIntegral.integral_congr (μ:=volume) (a:=c) (b:=B) (g:=fun _ => (0:ℝ))
      (fun x hx => tent_off_right hab hbc ((uIcc_of_le hc) ▸ hx : x∈Icc c B).1 H)
    simpa using h
  have hl := intervalIntegral.integral_congr (μ:=volume) (a:=a) (b:=b)
    (fun x hx => tent_mid_left hab hbc ((uIcc_of_le hab.le) ▸ hx) H)
  have hr := intervalIntegral.integral_congr (μ:=volume) (a:=b) (b:=c)
    (fun x hx => tent_mid_right hab hbc ((uIcc_of_le hbc.le) ▸ hx) H)
  rw [←intervalIntegral.integral_add_adjacent_intervals (hf A c) (hf c B),
    ←intervalIntegral.integral_add_adjacent_intervals (hf A a) (hf a c),
    ←intervalIntegral.integral_add_adjacent_intervals (hf a b) (hf b c),
    hleft,hright,hl,hr,line_integral hab,line_integral hbc]
  ring

theorem convex_tent_between {a b c u v H : ℝ} (hab : a<b) (hbc : b<c) (hH : 0≤H)
    (h : v≤b ∨ b≤u) : ConvexOn ℝ (Icc u v) (tent a b c H) := by
  have haff (m t : ℝ) : ConvexOn ℝ (Icc u v) (fun x => m*x+t) := by
    refine ⟨convex_Icc ..,fun x _ y _ s t' _ _ he => ?_⟩
    simp only [smul_eq_mul]; nlinarith [congrArg (fun z => z*t) he]
  rcases h with h|h
  · apply ((convexOn_const (0:ℝ) (convex_Icc u v)).sup (haff (1/(b-a)) (-a/(b-a)))).smul hH |>.congr
    intro x hx
    rw [tent_left hab hbc (hx.2.trans h)]
    change H*max 0 (_*x+_) = _
    congr 2; ring
  · apply ((convexOn_const (0:ℝ) (convex_Icc u v)).sup (haff (-1/(c-b)) (c/(c-b)))).smul hH |>.congr
    intro x hx
    rw [tent_right hab hbc (h.trans hx.1)]
    change H*max 0 (_*x+_) = _
    congr 2; ring

noncomputable def peak (h : ℝ → ℝ) (a b c : ℝ) := h b-line a c (h a) (h c) b

theorem area_eq_integral {A B a b c : ℝ} (h : ℝ → ℝ) (ha : A≤a) (hab : a<b) (hbc : b<c)
    (hc : c≤B) (hH : 0≤peak h a b c) :
    triangleArea (vertices h a b c) = ∫ x in A..B, tent a b c (peak h a b c) x := by
  rw [integral_tent ha hab hbc hc]
  have e : (b-a)*(h c-h a)-(h b-h a)*(c-a) = -((c-a)*peak h a b c) := by
    unfold peak line
    field_simp [ne_of_gt (show 0<c-a by linarith)]; ring
  change |(b-a)*(h c-h a)-(h b-h a)*(c-a)|/2 = _
  rw [e,abs_neg,abs_of_nonneg (mul_nonneg (by linarith) hH)]

end FelixDisk.Cap
end

-- CapSlices
section
namespace FelixDisk.Cap
open OMA.S_mo_163893
open Set Real MeasureTheory Finset

theorem chord_le_concave {A B a b x : ℝ} {h : ℝ → ℝ} (hh : ConcaveOn ℝ (Icc A B) h)
    (ha : a ∈ Icc A B) (hb : b ∈ Icc A B) (hab : a<b) (hx : x∈Icc a b) :
    line a b (h a) (h b) x ≤ h x := by
  let s := (b-x)/(b-a)
  let t := (x-a)/(b-a)
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hab.le)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hab.le)
  have hst : s+t=1 := by dsimp [s,t];field_simp [sub_ne_zero.mpr hab.ne'];ring
  have ex : s*a+t*b=x := by dsimp [s,t];field_simp [sub_ne_zero.mpr hab.ne'];ring
  have h := hh.2 ha hb hs ht hst
  simp only [smul_eq_mul,ex] at h
  exact le_trans (by dsimp [s,t,line];ring_nf; rfl) h

theorem peak_nonneg {A B a b c : ℝ} {h : ℝ → ℝ} (hh : ConcaveOn ℝ (Icc A B) h)
    (ha : a∈Icc A B) (hc : c∈Icc A B) (hab : a<b) (hbc : b<c) : 0 ≤ peak h a b c :=
  sub_nonneg.mpr (chord_le_concave hh ha hc (hab.trans hbc) ⟨hab.le,hbc.le⟩)

theorem top_left {h : ℝ → ℝ} {a b c x : ℝ} (hab : a<b) (hbc : b<c) (hx : x∈Icc a b) :
    line a c (h a) (h c) x + tent a b c (peak h a b c) x = line a b (h a) (h b) x := by
  rw [tent_mid_left hab hbc hx]; unfold peak line
  field_simp [sub_ne_zero.mpr hab.ne',sub_ne_zero.mpr (hab.trans hbc).ne'];ring

theorem top_right {h : ℝ → ℝ} {a b c x : ℝ} (hab : a<b) (hbc : b<c) (hx : x∈Icc b c) :
    line a c (h a) (h c) x + tent a b c (peak h a b c) x = line b c (h b) (h c) x := by
  rw [tent_mid_right hab hbc hx]; unfold peak line
  field_simp [sub_ne_zero.mpr hbc.ne',sub_ne_zero.mpr (hab.trans hbc).ne'];ring

private theorem chord_mem {C : Set Point} (hC : Convex ℝ C) {a b u v : ℝ}
    (hu : pt a u ∈ C) (hv : pt b v ∈ C) (hab : a<b) {x : ℝ} (hx : x∈Icc a b) :
    pt x (line a b u v x) ∈ C := by
  let s := (b-x)/(b-a)
  let t := (x-a)/(b-a)
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hab.le)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hab.le)
  have hst : s+t=1 := by dsimp [s,t];field_simp [sub_ne_zero.mpr hab.ne'];ring
  have he : s • pt a u + t • pt b v = pt x (line a b u v x) := by
    ext i; fin_cases i
    · change s*a+t*b=x; dsimp [s,t]; field_simp [sub_ne_zero.mpr hab.ne'];ring
    · change s*u+t*v=line a b u v x; unfold s t line; ring
  exact he ▸ hC hu hv hs ht hst

private theorem vertical_mem {C : Set Point} (hC : Convex ℝ C) {x l u y : ℝ}
    (hl : pt x l ∈ C) (hu : pt x u ∈ C) (hy : y∈Ioo l u) : pt x y ∈ C := by
  let s := (u-y)/(u-l)
  let t := (y-l)/(u-l)
  have hd := sub_pos.mpr (hy.1.trans hy.2)
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr hy.2.le) hd.le
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hy.1.le) hd.le
  have hst : s+t=1 := by dsimp [s,t];field_simp [hd.ne'];ring
  have he : s • pt x l + t • pt x u = pt x y := by
    ext i; fin_cases i
    · change s*x+t*x=x; rw [←add_mul,hst,one_mul]
    · change s*l+t*u=y; dsimp [s,t];field_simp [hd.ne'];ring
  exact he ▸ hC hl hu hs ht hst

theorem interior_of_slice {h : ℝ → ℝ} {a b c x y : ℝ} (hab : a<b) (hbc : b<c)
    (hy : y ∈ Ioo (line a c (h a) (h c) x)
      (line a c (h a) (h c) x + tent a b c (peak h a b c) x)) :
    pt x y ∈ interior (convexHull ℝ (range (vertices h a b c))) := by
  let lo := line a c (h a) (h c)
  let t := tent a b c (peak h a b c)
  let U := {p : Point | lo (p 0)<p 1 ∧ p 1<lo (p 0)+t (p 0)}
  have hopen : IsOpen U := by
    have h0 : Continuous (fun p : Point => p 0) := PiLp.continuous_apply .. 
    have h1 : Continuous (fun p : Point => p 1) := PiLp.continuous_apply ..
    have hl := (line_cont a c (h a) (h c)).comp h0
    have ht := (tent_cont a b c (peak h a b c)).comp h0
    exact (isOpen_lt hl h1).inter (isOpen_lt h1 (hl.add ht))
  refine interior_maximal (t:=U) ?_ hopen (show pt x y ∈ U from hy)
  intro p hp
  let xp := p 0
  let yp := p 1
  have hh : yp∈Ioo (lo xp) (lo xp+t xp) := hp
  have htpos : 0<t xp := by linarith [hh.1,hh.2]
  have ha : a<xp := by
    by_contra! hn
    exact (tent_off_left hab hbc hn _).not_gt htpos
  have hc : xp<c := by
    by_contra! hn
    exact (tent_off_right hab hbc hn _).not_gt htpos
  let C := convexHull ℝ (range (vertices h a b c))
  have hC : Convex ℝ C := convex_convexHull .. 
  have v (j : Fin 3) : vertices h a b c j ∈ C := subset_convexHull ℝ _ (mem_range_self _)
  have hl : pt xp (lo xp) ∈ C := chord_mem hC (v 0) (v 2) (hab.trans hbc) ⟨ha.le,hc.le⟩
  have hu : pt xp (lo xp+t xp) ∈ C := by
    rcases le_total xp b with hb|hb
    · change pt xp (line a c (h a) (h c) xp+tent a b c (peak h a b c) xp) ∈ C
      rw [top_left hab hbc ⟨ha.le,hb⟩]; exact chord_mem hC (v 0) (v 1) hab ⟨ha.le,hb⟩
    · change pt xp (line a c (h a) (h c) xp+tent a b c (peak h a b c) xp) ∈ C
      rw [top_right hab hbc ⟨hb,hc.le⟩]; exact chord_mem hC (v 1) (v 2) hbc ⟨hb,hc.le⟩
  have hp' : pt xp yp = p := by ext i;fin_cases i <;> rfl
  exact hp' ▸ vertical_mem hC hl hu hh

/-- Disjoint triangle interiors control the sum of all vertical section lengths. -/
theorem sum_tents_le {k : ℕ} {A B base : ℝ} {h : ℝ → ℝ} (hh : ConcaveOn ℝ (Icc A B) h)
    (hg : ∀ x ∈ Icc A B, base ≤ h x) (a b c : Fin k → ℝ)
    (ha : ∀ i, A ≤ a i) (hab : ∀ i, a i<b i) (hbc : ∀ i, b i<c i) (hc : ∀ i,c i ≤ B)
    (hd : Pairwise (fun i j => Disjoint (interior (convexHull ℝ (range (vertices h (a i) (b i) (c i)))))
      (interior (convexHull ℝ (range (vertices h (a j) (b j) (c j))))))) {x : ℝ} (hx : x∈Icc A B) :
    (∑ i, tent (a i) (b i) (c i) (peak h (a i) (b i) (c i)) x) ≤ h x-base := by
  let lo (i : Fin k) := line (a i) (c i) (h (a i)) (h (c i)) x
  let T (i : Fin k) := tent (a i) (b i) (c i) (peak h (a i) (b i) (c i)) x
  let U (i : Fin k) := Ioo (lo i) (lo i+T i)
  have ai (i : Fin k) : a i ∈ Icc A B := ⟨ha i,((hab i).le.trans (hbc i).le).trans (hc i)⟩
  have ci (i : Fin k) : c i ∈ Icc A B := ⟨((ha i).trans (hab i).le).trans (hbc i).le,hc i⟩
  have bi (i : Fin k) : b i∈Icc A B := ⟨(ha i).trans (hab i).le,(hbc i).le.trans (hc i)⟩
  have hT (i : Fin k) : 0 ≤ T i := tent_nonneg _ _ _ (peak_nonneg hh (ai i) (ci i) (hab i) (hbc i)) _
  have hdis : Pairwise (Function.onFun Disjoint U) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro y hy hy'
    exact Set.disjoint_left.mp (hd hij) (interior_of_slice (hab i) (hbc i) hy)
      (interior_of_slice (hab j) (hbc j) hy')
  have hsub : (⋃ i, U i) ⊆ Icc base (h x) := by
    intro y hy
    obtain ⟨i,hy⟩ := mem_iUnion.mp hy
    change lo i<y ∧ y<lo i+T i at hy
    have ht : 0<T i := by linarith [hy.1,hy.2]
    have ha' : a i < x := by by_contra! hn;exact (tent_off_left (hab i) (hbc i) hn _).not_gt ht
    have hc' : x<c i := by by_contra! hn;exact (tent_off_right (hab i) (hbc i) hn _).not_gt ht
    constructor
    · apply le_trans _ hy.1.le
      change base≤(_+_)/_
      apply (le_div_iff₀ (by linarith : 0<c i-a i)).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hc'.le) (sub_nonneg.mpr (hg (a i) (ai i))),
        mul_nonneg (sub_nonneg.mpr ha'.le) (sub_nonneg.mpr (hg (c i) (ci i)))]
    · apply hy.2.le.trans
      change line (a i) (c i) _ _ x + tent (a i) (b i) (c i) (peak h _ _ _) x ≤ h x
      rcases le_total x (b i) with hb|hb
      · rw [top_left (hab i) (hbc i) ⟨ha'.le,hb⟩];exact chord_le_concave hh (ai i) (bi i) (hab i) ⟨ha'.le,hb⟩
      · rw [top_right (hab i) (hbc i) ⟨hb,hc'.le⟩];exact chord_le_concave hh (bi i) (ci i) (hbc i) ⟨hb,hc'.le⟩
  have hm := measureReal_mono (μ:=volume) hsub (by simp [Real.volume_Icc])
  rw [measureReal_iUnion_fintype hdis (fun _ => measurableSet_Ioo) (fun i => by simp [U,Real.volume_Ioo]),Real.volume_real_Icc_of_le (hg x hx)] at hm
  have hi (i : Fin k) : volume.real (U i)=T i := by
    rw [show U i = Ioo (lo i) (lo i+T i) from rfl,Real.volume_real_Ioo_of_le (by linarith [hT i])];ring
  simpa only [hi] using hm

end FelixDisk.Cap
end

-- CapPacking
section
namespace FelixDisk.Cap
open OMA.S_mo_163893
open Set Real MeasureTheory Finset

/-- Sort the endpoints and the k peak positions, retaining harmless duplicate knots. -/
theorem knots {k : ℕ} {A B : ℝ} (hAB : A≤B) (b : Fin k → ℝ) (hb : ∀ i, b i∈Icc A B) :
    ∃ q : ℕ → ℝ, Monotone q ∧ q 0=A ∧ q (k+1)=B ∧
      (∀ j, q j ∈ Icc A B) ∧ (∀ i, ∃ j ≤ k+1, q j = b i) ∧
      (∀ j i, q (j+1) ≤ b i ∨ b i ≤ q j) := by
  let u (i : Fin (k+2)) := if h : i.val<k then b ⟨i.val,h⟩ else if i.val=k then A else B
  let v := u ∘ Tuple.sort u
  let pos (n : ℕ) : Fin (k+2) := ⟨min n (k+1),by have := min_le_right n (k+1);omega⟩
  let q (n : ℕ) := v (pos n)
  have hv : Monotone v := Tuple.monotone_sort u
  have hm : Monotone q := fun i j hij => hv (show pos i ≤ pos j from min_le_min_right _ hij)
  have hval (j : Fin (k+2)) : ∃ i ≤ k+1, q i = u j := by
    let z := (Tuple.sort u).symm j
    refine ⟨z.val,by have := z.isLt;omega,?_⟩
    have hz : pos z.val = z := Fin.ext (min_eq_left (by have := z.isLt;omega))
    simp [q,hz,v,z]
  have hr (i : ℕ) : q i ∈ Icc A B := by
    change u _ ∈ Icc A B
    unfold u;split_ifs <;> first | exact hb _ | exact ⟨le_rfl,hAB⟩ | exact ⟨hAB,le_rfl⟩
  have hhit (i : Fin k) : ∃ j ≤ k+1, q j = b i := by
    simpa [u,i.isLt] using hval (⟨i.val,by omega⟩ : Fin (k+2))
  have hA := hval (⟨k,by omega⟩ : Fin (k+2))
  have hB := hval (⟨k+1,by omega⟩ : Fin (k+2))
  simp only [u,lt_irrefl,↓reduceIte] at hA
  simp [u] at hB
  obtain ⟨i,_,hi⟩ := hA
  obtain ⟨j,hj,hB⟩ := hB
  refine ⟨q,hm,le_antisymm ((hm (Nat.zero_le i)).trans_eq hi) (hr _).1,
    le_antisymm (hr _).2 (hB ▸ hm hj),hr,hhit,?_⟩
  intro j i
  obtain ⟨l,_,hl⟩ := hhit i
  rcases le_total (j+1) l with hj|hj
  · exact Or.inl ((hm hj).trans_eq hl)
  · by_cases he : l = j+1
    · exact Or.inl (he ▸ hl).le
    · exact Or.inr (hl ▸ hm (show l ≤ j by omega))

private theorem integral_le_trapezoid {u v : ℝ} {f : ℝ → ℝ} (huv : u≤v)
    (hf : Continuous f) (hc : ConvexOn ℝ (Icc u v) f) :
    (∫ x in u..v,f x) ≤ (v-u)*(f u + f v)/2 := by
  rcases huv.eq_or_lt with he|hlt
  · simp [he]
  rw [←line_integral hlt]
  apply intervalIntegral.integral_mono_on huv (hf.intervalIntegrable ..) ((line_cont ..).intervalIntegrable ..)
  intro x hx
  have h := chord_le_concave (h:=fun t => -f t) hc.neg
    (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv) hlt hx
  have hl : line u v (-f u) (-f v) x = -line u v (f u) (f v) x := by unfold line; ring
  linarith

/-- The total area of k interior-disjoint triangles inscribed in a concave cap is bounded by
the inscribed broken line through no more than k additional points of its upper boundary. -/
theorem packing_le_chain {k : ℕ} {A B base : ℝ} {h : ℝ → ℝ} (hAB : A≤B)
    (hh : ConcaveOn ℝ (Icc A B) h) (hg : ∀ x ∈ Icc A B, base ≤ h x)
    (a b c : Fin k → ℝ) (ha : ∀ i, A≤a i) (hab : ∀ i, a i<b i)
    (hbc : ∀ i, b i<c i) (hc : ∀ i,c i≤B)
    (hd : Pairwise (fun i j => Disjoint (interior (convexHull ℝ (range (vertices h (a i) (b i) (c i)))))
      (interior (convexHull ℝ (range (vertices h (a j) (b j) (c j))))))) :
    ∃ q : ℕ → ℝ, Monotone q ∧ q 0=A ∧ q (k+1)=B ∧
      (∀ j, q j∈Icc A B) ∧ (∀ i, ∃ j ≤ k+1, q j = b i) ∧
      (∑ i, triangleArea (vertices h (a i) (b i) (c i))) ≤
        ∑ j ∈ Finset.range (k+1), (q (j+1)-q j)*((h (q j)-base)+(h (q (j+1))-base))/2 := by
  have bi (i) : b i∈Icc A B := ⟨(ha i).trans (hab i).le,(hbc i).le.trans (hc i)⟩
  obtain ⟨q,hq,qA,qB,qr,qhit,qgap⟩ := knots hAB b bi
  refine ⟨q,hq,qA,qB,qr,qhit,?_⟩
  let t (i : Fin k) := tent (a i) (b i) (c i) (peak h (a i) (b i) (c i))
  have hH (i : Fin k) : 0 ≤ peak h (a i) (b i) (c i) := peak_nonneg hh
    ⟨ha i,((hab i).le.trans (hbc i).le).trans (hc i)⟩
    ⟨((ha i).trans (hab i).le).trans (hbc i).le,hc i⟩ (hab i) (hbc i)
  have he (i : Fin k) : triangleArea (vertices h (a i) (b i) (c i)) =
      ∑ j ∈ Finset.range (k+1), ∫ x in q j..q (j+1),t i x := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun j _ =>
      (tent_cont _ _ _ _).intervalIntegrable (q j) (q (j+1))),qA,qB]
    exact area_eq_integral h (ha i) (hab i) (hbc i) (hc i) (hH i)
  simp_rw [he]
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  have hle := hq (Nat.le_succ j)
  calc
    _ ≤ ∑ i, (q (j+1)-q j)*(t i (q j)+t i (q (j+1)))/2 := by
      apply sum_le_sum
      intro i _
      exact integral_le_trapezoid hle (tent_cont ..) (convex_tent_between (hab i) (hbc i) (hH i) (qgap j i))
    _ = (q (j+1)-q j)*((∑ i, t i (q j))+(∑ i, t i (q (j+1))))/2 := by
      rw [←sum_div,←mul_sum,sum_add_distrib]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hle)
      exact add_le_add (sum_tents_le hh hg a b c ha hab hbc hc hd (qr j))
        (sum_tents_le hh hg a b c ha hab hbc hc hd (qr (j+1)))

end FelixDisk.Cap
end

-- CapCircle
section
namespace FelixDisk.Cap
open Set Real MeasureTheory Finset
open OMA.S_mo_163893

noncomputable def arc (x : ℝ) := Real.sqrt (1-x^2)

theorem sq_le_radius {R x : ℝ} (hx : x ∈ Icc (-R) R) : x^2≤R^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.1)]

theorem arc_circle {R x : ℝ} (hR : R∈Icc (0:ℝ) 1) (hx : x∈Icc (-R) R) :
    x^2 + (arc x)^2 = 1 := by
  unfold arc
  rw [Real.sq_sqrt (by nlinarith [sq_le_radius hx,sq_le_radius (show R∈Icc (-1:ℝ) 1 from ⟨by linarith [hR.1],hR.2⟩)])];ring

theorem concave_arc {R : ℝ} (hR : R∈Icc (0:ℝ) 1) : ConcaveOn ℝ (Icc (-R) R) arc := by
  refine ⟨convex_Icc ..,?_⟩
  intro x hx y hy s t hs ht hst
  simp only [smul_eq_mul]
  apply Real.le_sqrt_of_sq_le
  have e : (s*x+t*y)^2+(s*arc x+t*arc y)^2 + s*t*((x-y)^2+(arc x-arc y)^2) =
      (s+t)*(s*(x^2+(arc x)^2)+t*(y^2+(arc y)^2)) := by ring
  rw [arc_circle hR hx,arc_circle hR hy,mul_one,mul_one,hst,mul_one] at e
  nlinarith [mul_nonneg (mul_nonneg hs ht) (add_nonneg (sq_nonneg (x-y)) (sq_nonneg (arc x-arc y)))]

theorem chord_below_arc {R x : ℝ} (hx : x ∈ Icc (-R) R) : arc R ≤ arc x :=
  Real.sqrt_le_sqrt (by linarith [sq_le_radius hx])

theorem chain_area {h : ℝ → ℝ} {base : ℝ} (q : ℕ → ℝ) (m : ℕ) (h0 : h (q 0)=base) (hm : h (q m)=base) :
    (∑ j ∈ Finset.range m, (q (j+1)-q j)*((h (q j)-base)+(h (q (j+1))-base))/2) =
    ((∑ j ∈ Finset.range m, (q (j+1)*h (q j)-q j*h (q (j+1)))) - base*(q m-q 0))/2 := by
  have hi (j : ℕ) : (q (j+1)-q j)*((h (q j)-base)+(h (q (j+1))-base))/2 =
      ((q (j+1)*h (q j)-q j*h (q (j+1)))+
        (q (j+1)*h (q (j+1))-q j*h (q j))-2*base*(q (j+1)-q j))/2 := by ring
  simp_rw [hi]
  rw [←sum_div,sum_sub_distrib,sum_add_distrib,←mul_sum,
    Finset.sum_range_sub (fun j => q j*h (q j)),Finset.sum_range_sub q,hm,h0]
  ring

/-- In a minor circular segment the packed area is bounded by the area of an
inscribed polygon.  The two chord endpoints and at most k additional points
form the polygon, whose area on the right is the signed shoelace formula. -/
theorem unit_cap_packing {k : ℕ} {R : ℝ} (hR : R ∈ Icc (0:ℝ) 1)
    (a b c : Fin k → ℝ) (ha : ∀ i,-R ≤ a i) (hab : ∀ i,a i < b i)
    (hbc : ∀ i,b i < c i) (hc : ∀ i,c i ≤ R)
    (hd : Pairwise (fun i j => Disjoint (interior (convexHull ℝ (range (vertices arc (a i) (b i) (c i)))))
      (interior (convexHull ℝ (range (vertices arc (a j) (b j) (c j))))))) :
    ∃ q : ℕ → ℝ, Monotone q ∧ q 0 = -R ∧ q (k+1)=R ∧
      (∀ j, q j ∈ Icc (-R) R ∧ (q j)^2 + (arc (q j))^2 = 1) ∧
      (∀ i, ∃ j ≤ k+1, q j = b i) ∧
      (∑ i, triangleArea (vertices arc (a i) (b i) (c i))) ≤
        ((∑ j ∈ Finset.range (k+1), (q (j+1)*arc (q j)-q j*arc (q (j+1)))) - arc R*(2*R))/2 := by
  obtain ⟨q,hq,h0,hm,hr,hb,harea⟩ := packing_le_chain (by linarith [hR.1] : -R≤R)
    (concave_arc hR) (fun _ hx => chord_below_arc hx)
    a b c ha hab hbc hc hd
  refine ⟨q,hq,h0,hm,fun j => ⟨hr j,arc_circle hR (hr j)⟩,hb,?_⟩
  have h0' : arc (q 0) = arc R := by rw [h0];simp [arc]
  have hm' : arc (q (k+1)) = arc R := by rw [hm]
  rw [chain_area q (k+1) h0' hm',h0,hm] at harea
  simpa [two_mul] using harea

end FelixDisk.Cap
end

-- CapEar
section
namespace FelixDisk.Cap
open Real Set
open OMA.S_mo_163893

noncomputable def unitPoint (t : ℝ) := pt (cos t) (sin t)
noncomputable def tri (u t v : ℝ) := triangleArea ![unitPoint u,unitPoint t,unitPoint v]

theorem unit_period (t : ℝ) : unitPoint (t+2*π) = unitPoint t := by
  simp [unitPoint]

theorem tri_cycle (u t v : ℝ) : tri u t v = tri t v u := by
  unfold tri triangleArea
  change |(cos t-cos u)*(sin v-sin u)-(sin t-sin u)*(cos v-cos u)|/2 =
      |(cos v-cos t)*(sin u-sin t)-(sin v-sin t)*(cos u-cos t)|/2
  congr 2;ring

private theorem angle_cos {u t v : ℝ} (hu : u ≤ t) (hv : t ≤ v) (hspan : v-u ≤ 2*π) :
    cos ((v-u)/2) ≤ cos (t-(u+v)/2) := by
  rw [←cos_abs (t-(u+v)/2)]
  exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
    (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem tri_angle {u t v : ℝ} (hu : u ≤ t) (hv : t ≤ v) (hspan : v-u ≤ 2*π) :
    tri u t v = sin ((v-u)/2)*(cos (t-(u+v)/2)-cos ((v-u)/2)) := by
  let w := (v-u)/2
  have hw : 0 ≤ sin w := sin_nonneg_of_nonneg_of_le_pi (by dsimp [w];linarith) (by dsimp [w];linarith)
  have hcoef := angle_cos hu hv hspan
  have hdet : (cos t-cos u)*(sin v-sin u)-(sin t-sin u)*(cos v-cos u) =
      sin (t-u)+sin (v-t)-sin (v-u) := by simp only [sin_sub];ring
  have hsum : sin (t-u)+sin (v-t) = 2*sin w*cos (t-(u+v)/2) := by
    rw [Real.sin_add_sin]
    rw [show ((t-u)+(v-t))/2=w by dsimp [w];ring, show ((t-u)-(v-t))/2=t-(u+v)/2 by ring]
  have htw : sin (v-u) = 2*sin w*cos w := by
    rw [show v-u=2*w by dsimp [w];ring, sin_two_mul]
  change |(cos t-cos u)*(sin v-sin u)-(sin t-sin u)*(cos v-cos u)|/2 = _
  rw [hdet,hsum,htw,abs_of_nonneg (by nlinarith [mul_nonneg hw (sub_nonneg.mpr hcoef)])]
  dsimp [w];ring

/-- On any segment of the arc opposite a fixed chord, at least one end gives an
inscribed triangle no larger than that of a specified intermediate point. -/
theorem slide_to_end {u l t r v : ℝ} (hul : u ≤ l) (hlt : l ≤ t) (htr : t ≤ r)
    (hrv : r ≤ v) (hspan : v-u ≤ 2*π) :
    tri u l v ≤ tri u t v ∨ tri u r v ≤ tri u t v := by
  have ht := htr.trans hrv
  have hu := hul.trans hlt
  have hw : 0 ≤ sin ((v-u)/2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [tri_angle hul (hlt.trans ht) hspan,tri_angle hu ht hspan,
    tri_angle (hu.trans htr) hrv hspan]
  rcases le_total t ((u+v)/2) with h|h
  · left
    apply mul_le_mul_of_nonneg_left _ hw
    apply sub_le_sub_right
    rw [←cos_neg (l-(u+v)/2),←cos_neg (t-(u+v)/2)]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  · right
    apply mul_le_mul_of_nonneg_left _ hw
    apply sub_le_sub_right
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)

private theorem tri_period1 (s t v : ℝ) : tri (s+2*π) t v = tri s t v := by unfold tri;rw [unit_period]
private theorem tri_period2 (s t v : ℝ) : tri s (t+2*π) v = tri s t v := by unfold tri;rw [unit_period]
private theorem tri_period3 (s t v : ℝ) : tri s t (v+2*π) = tri s t v := by unfold tri;rw [unit_period]

/-- Among three consecutive vertices of a cyclic polygon one can find an ear
whose area is at most the area of any designated three of its vertices.
Angles are lifted monotonically to ℤ, with a turn of 2π after m vertices. -/
theorem ear_le_triangle {m : ℤ} (_hm : 3 ≤ m) (θ : ℤ → ℝ) (ht : Monotone θ)
    (hp : ∀ n, θ (n+m)=θ n+2*π) {i j k : ℤ} (hij : i < j) (hjk : j < k) (hk : k < i+m) :
    ∃ n : ℤ, tri (θ n) (θ (n+1)) (θ (n+2)) ≤ tri (θ i) (θ j) (θ k) := by
  have slide {a b c : ℤ} (hab : a < b) (hbc : b < c) (hspan : c ≤ a+m) :
      tri (θ a) (θ (a+1)) (θ c) ≤ tri (θ a) (θ b) (θ c) ∨
      tri (θ a) (θ (c-1)) (θ c) ≤ tri (θ a) (θ b) (θ c) := by
    have h := ht hspan
    rw [hp] at h
    exact slide_to_end (ht (by omega : a ≤ a+1)) (ht (by omega : a+1 ≤ b))
      (ht (by omega : b ≤ c-1)) (ht (by omega : c-1 ≤ c)) (by linarith)
  have adjacent (a s : ℤ) (h : a+1 < s) (h' : s < a+m) :
      ∃ n : ℤ, tri (θ n) (θ (n+1)) (θ (n+2)) ≤ tri (θ a) (θ (a+1)) (θ s) := by
    have hget := slide (a:=a+1) (b:=s) (c:=a+m) h h' (by omega)
    rw [show a+1+1=a+2 by omega,hp a,tri_period3,tri_period3,tri_period3] at hget
    rw [tri_cycle (θ a) (θ (a+1)) (θ s)]
    rcases hget with hh|hh
    · exact ⟨a, (tri_cycle (θ a) (θ (a+1)) (θ (a+2))).le.trans hh⟩
    · rw [show a+m-1=(a-1)+m by omega,hp,tri_period2] at hh
      refine ⟨a-1,?_⟩
      rw [show a-1+1=a by omega,show a-1+2=a+1 by omega]
      exact (tri_cycle (θ (a+1)) (θ (a-1)) (θ a)).symm.le.trans hh
  rcases slide hij hjk hk.le with h|h
  · obtain ⟨n,hn⟩ := adjacent i k (by omega) hk
    exact ⟨n,hn.trans h⟩
  · obtain ⟨n,hn⟩ := adjacent (k-1) (i+m) (by omega) (by omega)
    rw [show k-1+1=k by omega,hp i,tri_period3] at hn
    exact ⟨n,hn.trans ((tri_cycle (θ i) (θ (k-1)) (θ k)).symm.le.trans h)⟩

end FelixDisk.Cap
end

-- ChordCross
section
open OMA.S_mo_163893 Set Real

namespace FelixDisk.Cap
noncomputable section

theorem circle_ccw {u v w : ℝ} (hu : u<v) (hv : v<w) (h : w<u+2*π) :
    0 < Ray.side (unitPoint u) (unitPoint v) (unitPoint w) := by
  let s := (w-u)/2
  have hs : 0<s := by dsimp [s]; linarith
  have hsπ : s<π := by dsimp [s]; linarith
  have hc : cos s < cos (v-(u+w)/2) := by
    rw [←cos_abs (v-(u+w)/2)]
    exact cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hsπ.le
      (abs_lt.mpr ⟨by dsimp [s];linarith,by dsimp [s];linarith⟩)
  have hdet : Ray.side (unitPoint u) (unitPoint v) (unitPoint w) =
      sin (v-u)+sin (w-v)-sin (w-u) := by
    change (cos v-cos u)*(sin w-sin u) - (sin v-sin u)*(cos w-cos u) = _
    simp only [sin_sub]
    ring
  have htw : sin (w-u) = 2*sin s*cos s := by
    rw [show w-u=2*s by dsimp [s];ring, sin_two_mul]
  rw [hdet,htw,sin_add_sin,show ((v-u)+(w-v))/2=s by dsimp [s];ring,
    show ((v-u)-(w-v))/2=v-(u+w)/2 by ring]
  nlinarith [mul_pos (sin_pos_of_pos_of_lt_pi hs hsπ) (sub_pos.mpr hc)]

private theorem no_separating_line (a b c d : Point) (s t h : ℝ) (hn : s^2+t^2=1)
    (habc : 0<Ray.side a b c) (hbcd : 0<Ray.side b c d)
    (hacd : 0<Ray.side a c d) (habd : 0<Ray.side a b d)
    (ha : s*a 0+t*a 1 ≤ h) (hb : h ≤ s*b 0+t*b 1)
    (hc : s*c 0+t*c 1 ≤ h) (hd : h ≤ s*d 0+t*d 1) : False := by
  let v (x : Point) := s*x 0+t*x 1-h
  have rel : Ray.side b c d*v a - Ray.side a c d*v b +
      Ray.side a b d*v c - Ray.side a b c*v d = 0 := by unfold Ray.side v; ring
  have va := mul_nonpos_of_nonneg_of_nonpos hbcd.le (show v a≤0 from sub_nonpos.mpr ha)
  have vb := mul_nonneg hacd.le (show 0≤v b from sub_nonneg.mpr hb)
  have vc := mul_nonpos_of_nonneg_of_nonpos habd.le (show v c≤0 from sub_nonpos.mpr hc)
  have vd := mul_nonneg habc.le (show 0≤v d from sub_nonneg.mpr hd)
  have ea := (mul_eq_zero.mp (show Ray.side b c d*v a=0 by linarith)).resolve_left hbcd.ne'
  have eb := (mul_eq_zero.mp (show Ray.side a c d*v b=0 by linarith)).resolve_left hacd.ne'
  have ec := (mul_eq_zero.mp (show Ray.side a b d*v c=0 by linarith)).resolve_left habd.ne'
  have xs : s * Ray.side a b c = 0 := by
    unfold Ray.side v at *
    linear_combination (c 1-a 1)*eb - (b 1-a 1)*ec + (b 1-c 1)*ea
  have xt : t * Ray.side a b c = 0 := by
    unfold Ray.side v at *
    linear_combination (b 0-a 0)*ec - (c 0-a 0)*eb + (c 0-b 0)*ea
  have s0 := (mul_eq_zero.mp xs).resolve_right habc.ne'
  have t0 := (mul_eq_zero.mp xt).resolve_right habc.ne'
  simp [s0,t0] at hn

/-- Two positive-area circle triangles with disjoint interiors have no alternating pair
of endpoints on a single turn of the circle, regardless of their vertex labels. -/
theorem no_alternating_endpoints (v w : Fin 3 → Point) (hv : triangleArea v ≠ 0)
    (hw : triangleArea w ≠ 0)
    (sep : Disjoint (interior (convexHull ℝ (range v))) (interior (convexHull ℝ (range w))))
    {a b c d : ℝ} (hab : a<b) (hbc : b<c) (hcd : c<d) (hd : d<a+2*π)
    (ha₁ : unitPoint a ∈ range v) (hb₁ : unitPoint b ∈ range w)
    (hc₁ : unitPoint c ∈ range v) (hd₁ : unitPoint d ∈ range w) : False := by
  obtain ⟨s,t,h,hn,hl,hr⟩ := two_separation hv hw sep
  obtain ⟨ia,ea⟩ := ha₁
  obtain ⟨ib,eb⟩ := hb₁
  obtain ⟨ic,ec⟩ := hc₁
  obtain ⟨id,ed⟩ := hd₁
  exact no_separating_line _ _ _ _ s t h hn (circle_ccw hab hbc (by linarith))
    (circle_ccw hbc hcd (by linarith)) (circle_ccw (hab.trans hbc) hcd hd)
    (circle_ccw hab (hbc.trans hcd) hd) (ea ▸ hl ia) (eb ▸ hr ib) (ec ▸ hl ic) (ed ▸ hr id)

end
end FelixDisk.Cap
end

-- RegSupport
section
open Set OMA.S_mo_163893 Real
namespace FelixDisk.Subdivision
open scoped Classical
noncomputable section

def cyclicLt {m : ℕ} (i j k : Fin m) : Prop :=
  (i.val < j.val ∧ j.val < k.val) ∨ (j.val < k.val ∧ k.val < i.val) ∨
    (k.val < i.val ∧ i.val < j.val)

theorem regular_ordered {m : ℕ} {i j k : Fin m} (h : cyclicLt i j k) :
    0 < Ray.side (regularVertex m i) (regularVertex m j) (regularVertex m k) := by
  have one (x y z : Fin m) (hxy : x.val < y.val) (hyz : y.val < z.val) :
      0 < Ray.side (regularVertex m x) (regularVertex m y) (regularVertex m z) := by
    let d : ℝ := 2*π/m
    have hm : (0:ℝ) < m := by exact_mod_cast (Nat.zero_le _ |>.trans_lt x.isLt)
    have hd : 0<d := by dsimp [d]; positivity
    have hz : (z.val:ℝ) * d < 2*π := by
      have hz' := mul_lt_mul_of_pos_right (show (z.val:ℝ) < m by exact_mod_cast z.isLt) hd
      have eq : (m:ℝ)*d=2*π := by dsimp [d]; field_simp
      linarith
    have start : (0:ℝ) ≤ (x.val:ℝ)*d := mul_nonneg (Nat.cast_nonneg _) hd.le
    have ht := Cap.circle_ccw (mul_lt_mul_of_pos_right (show (x.val:ℝ)<y.val by exact_mod_cast hxy) hd)
        (mul_lt_mul_of_pos_right (show (y.val:ℝ)<z.val by exact_mod_cast hyz) hd)
        (by linarith : (z.val:ℝ)*d<(x.val:ℝ)*d+2*π)
    simpa [regularVertex, polarPoint,Cap.unitPoint,Cap.pt,d] using ht
  rcases h with h|h|h
  · exact one _ _ _ h.1 h.2
  · rw [Ray.side_rotate]
    exact one _ _ _ h.1 h.2
  · rw [Ray.side_rotate, Ray.side_rotate (regularVertex m j)]
    exact one _ _ _ h.1 h.2

theorem regularVertex_inj {m : ℕ} (hm : 3 ≤ m) : Function.Injective (regularVertex m) := by
  intro i j hij
  by_contra hne
  have hh : i.val ≠ j.val := fun h => hne (Fin.ext h)
  obtain ⟨k, hik, hjk⟩ : ∃ k : Fin m, k.val ≠ i.val ∧ k.val ≠ j.val := by
    by_cases h0 : i.val = 0 ∨ j.val = 0
    · by_cases h1 : i.val = 1 ∨ j.val = 1
      · exact ⟨⟨2,by omega⟩,by dsimp;omega,by dsimp;omega⟩
      · exact ⟨⟨1,by omega⟩,by dsimp;omega,by dsimp;omega⟩
    · exact ⟨⟨0,by omega⟩,by dsimp;omega,by dsimp;omega⟩
  have hc : cyclicLt i j k ∨ cyclicLt j i k := by unfold cyclicLt;omega
  rcases hc with h|h
  · have hh := regular_ordered h
    simp [hij,Ray.side] at hh
  · have hh := regular_ordered h
    simp [hij,Ray.side] at hh

theorem regular_succ_ccw {n : ℕ} (i k : Fin (n+1)) (hk : k ≠ i)
    (hks : k ≠ Planar.succCyc i) :
    0 < Ray.side (regularVertex _ i) (regularVertex _ (Planar.succCyc i)) (regularVertex _ k) := by
  apply regular_ordered
  have hki : k.val ≠ i.val := fun h => hk (Fin.ext h)
  have hks' : k.val ≠ (Planar.succCyc i).val := fun h => hks (Fin.ext h)
  unfold cyclicLt
  have he : (Planar.succCyc i).val = if i.val+1<n+1 then i.val+1 else 0 := by
    unfold Planar.succCyc; split <;> rfl
  rw [he] at hks' ⊢
  by_cases hh : i.val+1<n+1
  · simp only [if_pos hh] at hks' ⊢; omega
  · simp only [if_neg hh] at hks' ⊢; omega

end
end FelixDisk.Subdivision
end

-- RegSupportCloud
section
open Set OMA.S_mo_163893 Real
namespace FelixDisk.Subdivision
open scoped Classical
noncomputable section

private theorem boundary_side_flip (p q x : Point) : Ray.side q p x = - Ray.side p q x := by
  unfold Ray.side; ring

private theorem regular_right_support {n : ℕ} (j : Fin (n+1)) {x : Point}
    (hx : x ∈ regularHull (n+1)) :
    Ray.side (regularVertex _ (Planar.succCyc j)) (regularVertex _ j) x ≤ 0 := by
  let a := regularVertex _ (Planar.succCyc j)
  let b := regularVertex _ j
  let L := Ear.orientedFunctional a b
  have hh : regularHull (n+1) ⊆ {y | L y ≤ L a} := by
    apply convexHull_min _ (convex_halfSpace_le L.isLinear (L a))
    rintro _ ⟨k,rfl⟩
    change L (regularVertex _ k) ≤ L a
    rw [←sub_nonpos,show L (regularVertex _ k)-L a=Ray.side a b (regularVertex _ k) from
      Ear.orientedFunctional_sub _ _ _]
    by_cases h : k=j
    · subst k; simp [b,Ray.side,mul_comm]
    by_cases hs : k=Planar.succCyc j
    · subst k; simp [a,Ray.side]
    have hpos := regular_succ_ccw j k h hs
    exact (boundary_side_flip b a _).symm ▸ neg_nonpos.mpr hpos.le
  have h := hh hx
  change L x ≤ L a at h
  exact (Ear.orientedFunctional_sub a b x) ▸ sub_nonpos.mpr h

private theorem oriented_ne {p q : Point} (hpq : p ≠ q) :
    (Ear.orientedFunctional p q).toContinuousLinearMap ≠ 0 := by
  intro hz
  have eq (x : Point) : (q 0-p 0)*x 1-(q 1-p 1)*x 0=0 := by
    exact DFunLike.congr_fun hz x
  have h0 := eq !₂[(1:ℝ),0]
  have h1 := eq !₂[(0:ℝ),1]
  simp at h0 h1
  apply hpq
  ext i
  fin_cases i <;> simp_all <;> linarith

theorem regular_cloud_support {N n : ℕ} (s : Finset (Fin N)) (w : Fin N → Fin 3 → Point)
    (hin : ∀ i ∈ s, convexHull ℝ (range (w i)) ⊆ interior (regularHull (n+1))) :
    let W := vertexCloud s w (polygonCorners (n+1))
    ∀ p∈W, ∀ q∈W, p≠q →
      ((¬∃ x∈W, 0<Ray.side p q x) ↔
        ∃ j : Fin (n+1), p=regularVertex _ (Planar.succCyc j) ∧ q=regularVertex _ j) := by
  intro W p hp q hq hpq
  let L := (Ear.orientedFunctional p q).toContinuousLinearMap
  have Lsub (x : Point) : L x-L p=Ray.side p q x := Ear.orientedFunctional_sub _ _ _
  have Lpq : L p=L q := by have h := Lsub q; simp [Ray.side] at h; linarith
  have corners (j : Fin (n+1)) : regularVertex _ j ∈ W := by
    change regularVertex _ j ∈ vertexCloud s w _
    rw [vertexCloud_eq]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  constructor
  · intro h0
    have corner (r : Point) (hr : r∈W) (h : L r=L p) : r ∈ polygonCorners (n+1) := by
      by_contra hbad
      obtain ⟨x,hx,hv⟩ := higher_vertex (cloud_vertex_interior s w hin r hr hbad) L (oriented_ne hpq)
      exact h0 ⟨x,hx, by rw [←Lsub]; linarith⟩
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (corner p hp rfl)
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (corner q hq Lpq.symm)
    refine ⟨j,?_,hj.symm⟩
    by_contra hne
    have hji : i ≠ j := by rintro rfl; exact hpq (hi.symm.trans hj)
    have hjs : i ≠ Planar.succCyc j := by rintro rfl; exact hne hi.symm
    have hor := regular_succ_ccw j i hji hjs
    have hr : Ray.side (regularVertex _ j) (regularVertex _ (Planar.succCyc j)) (regularVertex _ i) =
        Ray.side p q (regularVertex _ (Planar.succCyc j)) := by
      rw [←hi,←hj,←Ray.side_rotate]
    exact h0 ⟨_,corners _,hr ▸ hor⟩
  · rintro ⟨j,rfl,rfl⟩ ⟨x,hx,hxpos⟩
    apply hxpos.not_ge (regular_right_support j ?_)
    change x∈vertexCloud s w (polygonCorners (n+1)) at hx
    rw [vertexCloud_eq] at hx
    rcases Finset.mem_union.mp hx with hx|hx
    · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hx
      exact subset_convexHull ℝ _ (mem_range_self k)
    · obtain ⟨⟨i,k⟩,hk,rfl⟩ := Finset.mem_image.mp hx
      exact interior_subset (hin i (Finset.mem_product.mp hk).1
        (subset_convexHull ℝ _ (mem_range_self k)))

end
end FelixDisk.Subdivision
end

-- CapRegular
section
namespace FelixDisk.Cap
open Set Real Finset
open OMA.S_mo_163893

private theorem angle_arc {R x : ℝ} (hR : R∈Icc (0:ℝ) 1) (hx : x∈Icc (-R) R) :
    pointAngle (pt (-x) (arc x)) = arccos (-x) := by
  let z : ℂ := ⟨-x,arc x⟩
  have h := arc_circle hR hx
  have hn : ‖z‖=1 := by
    rw [Complex.norm_def,Complex.normSq_apply]
    change √((-x)*(-x)+arc x*arc x)=1
    rw [show (-x)*(-x)+arc x*arc x=1 by nlinarith];simp
  change z.arg=arccos (-x)
  rw [Complex.arg_of_im_nonneg_of_ne_zero (Real.sqrt_nonneg _) (by
    intro he;rw [he,norm_zero] at hn; norm_num at hn),hn,div_one]

private theorem norm_arc {R x : ℝ} (hR : R∈Icc (0:ℝ) 1) (hx : x∈Icc (-R) R) :
    ‖pt (-x) (arc x)‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have h := arc_circle hR hx
  simp only [Fin.sum_univ_two,pt,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
    Real.norm_eq_abs,sq_abs,neg_sq]
  rw [h,Real.sqrt_one]

/-- The exact disk upper bound holds for every packing whose ordered vertices
lie on the boundary arc of a common minor circular segment, including a semicircle. -/
theorem unit_cap_regular {k : ℕ} (hk : 0<k) {R : ℝ} (hR : R ∈ Icc (0:ℝ) 1)
    (a b c : Fin k → ℝ) (ha : ∀ i,-R ≤ a i) (hab : ∀ i,a i < b i)
    (hbc : ∀ i,b i < c i) (hc : ∀ i,c i ≤ R)
    (hd : Pairwise (fun i j => Disjoint (interior (convexHull ℝ (range (vertices arc (a i) (b i) (c i)))))
      (interior (convexHull ℝ (range (vertices arc (a j) (b j) (c j))))))) :
    (∑ i, triangleArea (vertices arc (a i) (b i) (c i))) ≤ regularArea (k+2) := by
  obtain ⟨q,hq,q0,ql,qr,_,harea⟩ := unit_cap_packing hR a b c ha hab hbc hc hd
  let v (i : Fin (k+2)) := pt (-q i.val) (arc (q i.val))
  have ho : Monotone (pointAngle ∘ v) := by
    intro i j hij
    change pointAngle (pt _ _) ≤ pointAngle (pt _ _)
    rw [angle_arc hR (qr i).1,angle_arc hR (qr j).1]
    exact antitone_arccos (neg_le_neg (hq hij))
  have hh := area_ordered_disk (n:=k+2) (by omega) v (fun i => (norm_arc hR (qr i).1).le) ho
  let E (j : Fin (k+2)) := closeVertices v j.castSucc 0 * closeVertices v j.succ 1 -
    closeVertices v j.castSucc 1 * closeVertices v j.succ 0
  let D (j : ℕ) := q (j+1)*arc (q j)-q j*arc (q (j+1))
  have e (i : Fin (k+1)) : E i.castSucc=D i.val := by
    have hf : i.castSucc.succ=i.succ.castSucc := Fin.ext rfl
    dsimp only [E,closeVertices]
    rw [hf,Fin.snoc_castSucc,Fin.snoc_castSucc]
    change (-q i.val)*arc (q (i.val+1)) - arc (q i.val)*(-q (i.val+1)) = _
    dsimp [D];ring
  have el : E (Fin.last (k+1)) = -arc R*(2*R) := by
    dsimp only [E,closeVertices]
    rw [Fin.snoc_castSucc]
    have hf : (Fin.last (k+1)).succ = Fin.last (k+2) := Fin.ext rfl
    rw [hf,Fin.snoc_last]
    change (-q (k+1))*arc (q 0)-arc (q (k+1))*(-q 0) = _
    rw [q0,ql];simp [arc];ring
  have hsho : signedPolygonArea (closeVertices v) =
      ((∑ j ∈ Finset.range (k+1), D j)-arc R*(2*R))/2 := by
    change (∑ j, E j)/2=_
    rw [Fin.sum_univ_castSucc,el]
    simp_rw [e]
    rw [Fin.sum_univ_eq_sum_range D]
    ring
  rw [←hsho] at harea
  exact harea.trans ((le_abs_self _).trans hh)

end FelixDisk.Cap
end

-- CapOriginal
section
namespace FelixDisk.Cap
open Set Real Finset
open OMA.S_mo_163893

private theorem perms (e : Equiv.Perm (Fin 3)) :
    (e 0=0 ∧ e 1=1 ∧ e 2=2) ∨ (e 0=0 ∧ e 1=2 ∧ e 2=1) ∨
    (e 0=1 ∧ e 1=0 ∧ e 2=2) ∨ (e 0=1 ∧ e 1=2 ∧ e 2=0) ∨
    (e 0=2 ∧ e 1=0 ∧ e 2=1) ∨ (e 0=2 ∧ e 1=1 ∧ e 2=0) := by decide +revert

theorem area_perm (v : Fin 3 → Point) (e : Equiv.Perm (Fin 3)) :
    triangleArea (v ∘ e) = triangleArea v := by
  rcases perms e with h|h|h|h|h|h <;>
    simp only [triangleArea,Function.comp_apply,h.1,h.2.1,h.2.2] <;>
    congr 1 <;> rw [abs_eq_abs] <;> first | left;ring1 | right;ring1

theorem area_hull_perm (v : Fin 3 → Point) (e : Equiv.Perm (Fin 3)) :
    convexHull ℝ (Set.range (v ∘ e)) = convexHull ℝ (Set.range v) := by
  rw [e.surjective.range_comp]

private theorem eq_of_coords (P : Point) (h : P 1=arc (P 0)) : P=pt (P 0) (arc (P 0)) := by
  ext i;fin_cases i
  · rfl
  · exact h

theorem sorted_cap_data {k : ℕ} {R : ℝ}
    (v : Fin k → Fin 3 → Point) (hx : ∀ i j, v i j 0 ∈ Icc (-R) R) (hy : ∀ i j, v i j 1 = arc (v i j 0))
    (pos : ∀ i, triangleArea (v i) ≠ 0)
    (hd : Pairwise (fun i j => Disjoint (interior (convexHull ℝ (Set.range (v i))))
      (interior (convexHull ℝ (Set.range (v j)))))) :
    ∃ a b c : Fin k → ℝ, (∀i, -R≤a i) ∧ (∀i,a i < b i) ∧ (∀i,b i < c i) ∧ (∀i,c i≤R) ∧
      Pairwise (fun i j => Disjoint (interior (convexHull ℝ (Set.range (vertices arc (a i) (b i) (c i)))))
        (interior (convexHull ℝ (Set.range (vertices arc (a j) (b j) (c j)))))) ∧
      (∀i, triangleArea (vertices arc (a i) (b i) (c i))=triangleArea (v i)) := by
  let X (i : Fin k) (j : Fin 3) := v i j 0
  let e (i : Fin k) := Tuple.sort (X i)
  let a (i : Fin k) := X i (e i 0)
  let b (i : Fin k) := X i (e i 1)
  let c (i : Fin k) := X i (e i 2)
  have htri (i : Fin k) : v i ∘ e i = vertices arc (a i) (b i) (c i) := by
    funext j; fin_cases j <;> exact eq_of_coords _ (hy _ _)
  have harea (i) : triangleArea (vertices arc (a i) (b i) (c i)) = triangleArea (v i) := by
    rw [←htri,area_perm]
  have hn (i) : triangleArea (vertices arc (a i) (b i) (c i)) ≠ 0 := harea i ▸ pos i
  have hab (i) : a i < b i := by
    apply lt_of_le_of_ne (Tuple.monotone_sort (X i) (show (0:Fin 3)≤1 by decide))
    intro h
    apply hn i
    change |(b i-a i)*(arc (c i)-arc (a i))-(arc (b i)-arc (a i))*(c i-a i)|/2=0
    change a i=b i at h
    rw [h];simp
  have hbc (i) : b i < c i := by
    apply lt_of_le_of_ne (Tuple.monotone_sort (X i) (show (1:Fin 3)≤2 by decide))
    intro h
    apply hn i
    change |(b i-a i)*(arc (c i)-arc (a i))-(arc (b i)-arc (a i))*(c i-a i)|/2=0
    change b i=c i at h
    rw [h,mul_comm (c i-a i)];simp
  have hs (i) : convexHull ℝ (Set.range (vertices arc (a i) (b i) (c i))) =
      convexHull ℝ (Set.range (v i)) := by rw [←htri,area_hull_perm]
  refine ⟨a,b,c,fun i => (hx i _).1,hab,hbc,fun i => (hx i _).2,?_,harea⟩
  intro i j hij
  rw [hs,hs]
  exact hd hij

private theorem sorted_nonzero {k : ℕ} (hk : 0<k) {R : ℝ} (hR : R∈Icc (0:ℝ) 1)
    (v : Fin k → Fin 3 → Point) (hx : ∀ i j, v i j 0 ∈ Icc (-R) R) (hy : ∀ i j, v i j 1 = arc (v i j 0))
    (pos : ∀ i, triangleArea (v i) ≠ 0)
    (hd : Pairwise (fun i j => Disjoint (interior (convexHull ℝ (Set.range (v i))))
      (interior (convexHull ℝ (Set.range (v j)))))) :
    (∑ i, triangleArea (v i)) ≤ regularArea (k+2) := by
  obtain ⟨a,b,c,ha,hab,hbc,hc,hdis,harea⟩ := sorted_cap_data v hx hy pos hd
  simpa only [harea] using unit_cap_regular hk hR a b c ha hab hbc hc hdis

/-- Full upper bound for arbitrarily labeled packing slots in a minor circular
segment. Repeated vertices and zero-area triangles are allowed. -/
theorem boundary_cap_regular {k : ℕ} {R : ℝ} (hR : R∈Icc (0:ℝ) 1)
    (v : Fin k → Fin 3 → Point) (hx : ∀ i j, v i j 0 ∈ Icc (-R) R) (hy : ∀ i j, v i j 1 = arc (v i j 0))
    (hd : Pairwise (fun i j => Disjoint (interior (convexHull ℝ (Set.range (v i))))
      (interior (convexHull ℝ (Set.range (v j)))))) :
    (∑ i, triangleArea (v i)) ≤ regularArea (k+2) := by
  classical
  let s : Finset (Fin k) := univ.filter fun i => triangleArea (v i) ≠ 0
  let e := s.equivFin.symm
  have hs (i : Fin s.card) : triangleArea (v (e i).val) ≠ 0 := (mem_filter.mp (e i).property).2
  have he : (∑ i : Fin s.card, triangleArea (v (e i).val)) = ∑ i : Fin k, triangleArea (v i) := by
    rw [e.sum_comp (fun z : s => triangleArea (v z.val)),Finset.sum_coe_sort s (fun i => triangleArea (v i))]
    exact Finset.sum_subset (subset_univ s) (fun i _ hi => by simpa [s] using hi)
  rw [←he]
  have hc : s.card ≤ k := (card_le_univ s).trans_eq (Fintype.card_fin k)
  apply le_trans _ (regularArea_mono (n:=s.card+2) (by omega) (by omega : s.card+2≤k+2))
  by_cases hpos : 0<s.card
  · exact sorted_nonzero hpos hR (fun i => v (e i).val) (fun i => hx (e i).val)
      (fun i => hy (e i).val) hs (fun i j hij => hd (by
        intro h
        exact hij (e.injective (Subtype.ext h))))
  · have h0 : s.card=0 := by omega
    have emp : IsEmpty (Fin s.card) := ⟨fun i => by have := i.isLt;omega⟩
    rw [Finset.sum_of_isEmpty,h0]
    norm_num [regularArea,Real.sin_pi]

end FelixDisk.Cap
end

-- CapAngles
section
namespace FelixDisk.Cap
open Finset Set Real OMA.S_mo_163893

/-- In the normalized cap of chord half-length R the knots furnished by the
packing proof give nonnegative angular gaps adding to the central angle.
The area between the path and the chord is half the sine sum minus the
sine of the central angle. -/
theorem unit_cap_angles {k : ℕ} {R : ℝ} (hR : R ∈ Icc (0:ℝ) 1)
    (a b c : Fin k → ℝ) (ha : ∀ i,-R ≤ a i) (hab : ∀ i,a i < b i)
    (hbc : ∀ i,b i < c i) (hc : ∀ i,c i ≤ R)
    (hd : Pairwise (fun i j => Disjoint (interior (convexHull ℝ (range (vertices arc (a i) (b i) (c i)))))
      (interior (convexHull ℝ (range (vertices arc (a j) (b j) (c j))))))) :
    ∃ g : Fin (k+1) → ℝ, (∀i, 0 ≤ g i) ∧ (∑ i, g i) = arccos (-R)-arccos R ∧
      (∑ i, triangleArea (vertices arc (a i) (b i) (c i))) ≤
        ((∑ i, sin (g i)) - sin (arccos (-R)-arccos R))/2 := by
  obtain ⟨q,hq,q0,ql,qr,_,harea⟩ := unit_cap_packing hR a b c ha hab hbc hc hd
  let θ (i : ℕ) := arccos (-q i)
  let g (i : ℕ) := θ (i+1)-θ i
  have ht : Monotone θ := fun i j hij => antitone_arccos (neg_le_neg (hq hij))
  have sinθ (i : ℕ) : sin (θ i)=arc (q i) := by simp [θ,sin_arccos,arc]
  have cosθ (i : ℕ) : cos (θ i)= -q i :=
    cos_arccos (by linarith [(qr i).1.2,hR.2]) (by linarith [(qr i).1.1,hR.2])
  have ends : θ (k+1)-θ 0=arccos (-R)-arccos R := by simp [θ,ql,q0]
  have edge (i j : ℕ) : sin (θ j-θ i)=q j*arc (q i)-q i*arc (q j) := by
    rw [sin_sub,sinθ,sinθ,cosθ,cosθ];ring
  refine ⟨fun i => g i.val,fun i => sub_nonneg.mpr (ht (Nat.le_succ _)),?_,?_⟩
  · rw [Fin.sum_univ_eq_sum_range g, Finset.sum_range_sub θ];exact ends
  · rw [←ends,edge,ql,q0]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => sin (g i))]
    simp only [g,edge]
    simp [arc] at harea ⊢
    linarith

end FelixDisk.Cap
end

-- CapRotation
section
namespace FelixDisk.Cap
open Real Set Finset OMA.S_mo_163893

/-- Reflection sending the unit vector of angle t to the spatial north pole. -/
noncomputable def reflect (t : ℝ) (p : Point) : Point :=
  pt (-sin t*p 0+cos t*p 1) (cos t*p 0+sin t*p 1)

@[simp] theorem reflect_x (t : ℝ) (p : Point) : reflect t p 0 = -sin t*p 0+cos t*p 1 := rfl
@[simp] theorem reflect_y (t : ℝ) (p : Point) : reflect t p 1 = cos t*p 0+sin t*p 1 := rfl

private theorem reflect_inv (t : ℝ) (p : Point) : reflect t (reflect t p)=p := by
  ext i
  fin_cases i
  · change reflect t (reflect t p) 0=p 0
    simp only [reflect_x,reflect_y]
    linear_combination (p 0)*(sin_sq_add_cos_sq t)
  · change reflect t (reflect t p) 1=p 1
    simp only [reflect_y,reflect_x]
    linear_combination (p 1)*(sin_sq_add_cos_sq t)

noncomputable def reflectEquiv (t : ℝ) : Point ≃L[ℝ] Point :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := reflect t
      invFun := reflect t
      map_add' := by intro x y;ext i;fin_cases i <;> simp <;> ring
      map_smul' := by intro r x;ext i;fin_cases i <;> simp <;> ring
      left_inv := reflect_inv t
      right_inv := reflect_inv t }

theorem reflect_area (t : ℝ) (v : Fin 3 → Point) : triangleArea (reflect t ∘ v) = triangleArea v := by
  unfold triangleArea
  simp only [Function.comp_apply,reflect_x,reflect_y]
  congr 1;rw [abs_eq_abs];right
  linear_combination -((v 1 0-v 0 0)*(v 2 1-v 0 1)-(v 1 1-v 0 1)*(v 2 0-v 0 0))*(sin_sq_add_cos_sq t)

theorem reflect_packing {k : ℕ} (t : ℝ) (v : Fin k → Fin 3 → Point)
    (hd : Pairwise (fun i j => Disjoint (interior (convexHull ℝ (range (v i))))
      (interior (convexHull ℝ (range (v j)))))) :
    Pairwise (fun i j => Disjoint (interior (convexHull ℝ (range (reflect t ∘ v i))))
      (interior (convexHull ℝ (range (reflect t ∘ v j))))) := by
  let e := reflectEquiv t
  have he (i : Fin k) : interior (convexHull ℝ (range (reflect t ∘ v i))) =
      e '' interior (convexHull ℝ (range (v i))) := by
    change _ = e.toHomeomorph '' interior _
    rw [e.toHomeomorph.image_interior]
    congr 1
    change convexHull ℝ (range ((e.toLinearMap : Point → Point) ∘ v i)) = _
    rw [Set.range_comp,←e.toLinearMap.image_convexHull]
    rfl
  intro i j hij
  rw [he,he]
  exact (Set.disjoint_image_iff e.injective).mpr (hd hij)

/-- Arbitrarily labelled circle triangles in a minor arc are dominated by the
sine sum on a subdivision of the *original angular interval*. -/
theorem angular_cap {k : ℕ} {s t : ℝ} (hst : s≤t) (hspan : t-s≤π)
    (u : Fin k → Fin 3 → ℝ) (hu : ∀ i j,u i j∈Icc s t)
    (hpos : ∀i, triangleArea (unitPoint ∘ u i) ≠ 0)
    (hd : Pairwise (fun i j => Disjoint (interior (convexHull ℝ (range (unitPoint ∘ u i))))
      (interior (convexHull ℝ (range (unitPoint ∘ u j)))))) :
    ∃ g : Fin (k+1) → ℝ, (∀i, 0≤g i) ∧ (∑ i,g i)=t-s ∧
      (∑ i, triangleArea (unitPoint ∘ u i)) ≤ ((∑i,sin (g i))-sin (t-s))/2 := by
  let mid := (t+s)/2
  let d := (t-s)/2
  let R := sin d
  let v (i) := reflect mid ∘ (unitPoint ∘ u i)
  have hd0 : 0≤d := by dsimp [d];linarith
  have hdπ : d≤π/2 := by dsimp [d];linarith
  have hr : R ∈ Icc (0:ℝ) 1 := ⟨sin_nonneg_of_nonneg_of_le_pi hd0 (by linarith [pi_pos]),sin_le_one _⟩
  have xy (i j) : v i j 0=sin (u i j-mid) ∧ v i j 1=cos (u i j-mid) := by
    change -sin mid*cos (u i j)+cos mid*sin (u i j)=_ ∧ cos mid*cos (u i j)+sin mid*sin (u i j)=_
    rw [sin_sub,cos_sub];constructor <;> ring
  have rang (i j) : -d≤u i j-mid ∧ u i j-mid≤d := by dsimp [d,mid];constructor <;> linarith [(hu i j).1,(hu i j).2]
  have hx (i j) : v i j 0 ∈ Icc (-R) R := by
    rw [(xy i j).1]
    change -sin d ≤ _ ∧ _ ≤ sin d
    rw [←sin_neg]
    exact ⟨Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) ((rang i j).2.trans hdπ) (rang i j).1,
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [(rang i j).1]) hdπ (rang i j).2⟩
  have hy (i j) : v i j 1 = arc (v i j 0) := by
    rw [(xy i j).1,(xy i j).2]
    unfold arc;rw [←Real.cos_sq',Real.sqrt_sq (Real.cos_nonneg_of_mem_Icc (by constructor <;> linarith [(rang i j).1,(rang i j).2]))]
  have ha (i) : triangleArea (v i)=triangleArea (unitPoint ∘ u i) := reflect_area _ _
  obtain ⟨a,b,c,hA,hAB,hBC,hC,hDis,harea⟩ := sorted_cap_data v hx hy (fun i => ha i ▸ hpos i) (reflect_packing mid _ hd)
  obtain ⟨g,hg,hs,H⟩ := unit_cap_angles hr a b c hA hAB hBC hC hDis
  have hθ : arccos (-R)-arccos R=t-s := by
    have h1 : arccos R=π/2-d := by
      rw [←arccos_cos (by linarith : 0≤π/2-d) (by linarith [pi_pos] : π/2-d≤π),Real.cos_pi_div_two_sub]
    rw [Real.arccos_neg,h1];dsimp [d];ring
  refine ⟨g,hg,hs.trans hθ,?_⟩
  simpa only [harea,ha,hθ] using H

end FelixDisk.Cap
end

-- CapFiniteEar
section
namespace FelixDisk.Cap
open Real
open OMA.S_mo_163893

def nextIndex {m : ℕ} (i : Fin m) (n : ℕ) : Fin m :=
  ⟨(i.val+n)%m, Nat.mod_lt _ (by have := i.isLt;omega)⟩

/-- In a polygon given by a finite cyclically sorted array of unit-circle
vertices, every triangle of vertices bounds the area of some consecutive ear. -/
theorem finite_ear {m : ℕ} (hm : 3 ≤ m) (α : Fin m → ℝ) (hmono : Monotone α)
    (hwidth : ∀ i j, α i ≤ α j + 2*π) {i j k : Fin m} (hij : i<j) (hjk : j<k) :
    ∃ n : Fin m, tri (α n) (α (nextIndex n 1)) (α (nextIndex n 2)) ≤ tri (α i) (α j) (α k) := by
  have hm' : (0:ℤ) < m := by omega
  let w (n : ℤ) : Fin m := ⟨(n % m).toNat,by
    have hh := Int.emod_lt_of_pos n hm'
    have h0 := Int.emod_nonneg n hm'.ne'
    omega⟩
  let θ (n : ℤ) := α (w n) + ((n/(m:ℤ):ℤ):ℝ)*(2*π)
  have hw (n : ℤ) : (((w n).val:ℕ):ℤ)=n % m := Int.toNat_of_nonneg (Int.emod_nonneg n hm'.ne')
  have wid (s : Fin m) : w (s.val:ℤ)=s := by
    apply Fin.ext; change ((s.val:ℤ)%m).toNat=s.val
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast s.isLt)];simp
  have hwadd (n : ℤ) (t : ℕ) : w (n+(t:ℤ)) = nextIndex (w n) t := by
    apply Fin.ext
    apply Int.ofNat_inj.mp
    rw [hw,show ((nextIndex (w n) t).val:ℤ) = (((w n).val:ℤ)+t)%m by simp [nextIndex]]
    rw [hw,Int.emod_add_emod]
  have hθ : Monotone θ := by
    intro a b hab
    rcases (Int.ediv_le_ediv hm' hab).eq_or_lt with he|he
    · have e := Int.emod_add_mul_ediv a (m:ℤ)
      rw [he] at e
      have h := Int.emod_add_mul_ediv b (m:ℤ)
      have hww : w a ≤ w b := by change (a%(m:ℤ)).toNat ≤ (b%(m:ℤ)).toNat;omega
      dsimp only [θ];rw [he];linarith [hmono hww]
    · have h : ((a/(m:ℤ):ℤ):ℝ)+1 ≤ ((b/(m:ℤ):ℤ):ℝ) := by exact_mod_cast (show a/m+1 ≤ b/m by omega)
      change α (w a)+_*_ ≤ α (w b)+_*_
      nlinarith [hwidth (w a) (w b),mul_le_mul_of_nonneg_right h (show 0 ≤ 2*π by positivity)]
  have hperiod (n : ℤ) : θ (n+m)=θ n+2*π := by
    have hwm : w (n+m) = w n := by apply Fin.ext;change ((n+m)%(m:ℤ)).toNat=(n%m).toNat;simp
    simp only [θ,hwm,Int.add_ediv_of_dvd_right (dvd_refl (m:ℤ)),Int.ediv_self hm'.ne',Int.cast_add,Int.cast_one];ring
  have hu (a : ℤ) : unitPoint (θ a)=unitPoint (α (w a)) := by
    simp [θ,unitPoint,cos_add_int_mul_two_pi,sin_add_int_mul_two_pi]
  obtain ⟨n,hn⟩ := ear_le_triangle (m:=(m:ℤ)) (by exact_mod_cast hm) θ hθ hperiod
    (i:=(i.val:ℤ)) (j:=(j.val:ℤ)) (k:=(k.val:ℤ)) (by exact_mod_cast hij) (by exact_mod_cast hjk)
    (by have := i.isLt; have := k.isLt; omega)
  refine ⟨w n,?_⟩
  unfold tri at hn ⊢
  simp only [hu,wid] at hn
  simpa only [show n+1 = n+((1:ℕ):ℤ) by rfl,show n+2 = n+((2:ℕ):ℤ) by rfl,hwadd] using hn

end FelixDisk.Cap
end

-- CapRemove
section
namespace FelixDisk.Cap
open Real Finset
open OMA.S_mo_163893

theorem sum_merged {m : ℕ} (hm : 4 ≤ m) (g : Fin m → ℝ)
    (h0 : ∀ i, 0 ≤ g i) (hs : ∑ i, g i = 2*π) {a b : Fin m} (hne : a ≠ b) :
    (∑ i, sin (g i)) - (sin (g a)+sin (g b)-sin (g a+g b)) ≤ 2*regularArea (m-1) := by
  classical
  let s := (univ : Finset (Fin m)).erase b
  let f (i : Fin m) := if i=a then g a+g b else g i
  have ha : a∈s := by simpa [s] using hne
  have add_term (F : ℝ → ℝ) : (∑ i ∈ s, F (f i)) = (∑ i, F (g i)) - F (g a) - F (g b) + F (g a+g b) := by
    have h1 := Finset.sum_erase_add s (fun i => F (f i)) ha
    have h2 := Finset.sum_erase_add s (fun i => F (g i)) ha
    have h3 := Finset.sum_erase_add univ (fun i => F (g i)) (mem_univ b)
    have h4 : ∑ i ∈ s.erase a, F (f i) = ∑ i ∈ s.erase a, F (g i) := by
      apply sum_congr rfl
      intro i hi
      simp [f,(mem_erase.mp hi).1]
    rw [h4,show f a=g a+g b by simp [f]] at h1
    change (∑ i ∈ s, F (g i)) + F (g b) = _ at h3
    linarith
  let e := s.equivFin.symm
  have hsum (F : ℝ → ℝ) : (∑ i : Fin s.card, F (f (e i).val)) = ∑ i ∈ s, F (f i) := by
    rw [e.sum_comp (fun z : s => F (f z.val)),Finset.sum_coe_sort s (fun i => F (f i))]
  have hc : s.card=m-1 := by simp [s]
  have hg := weighted_gaps (n:=s.card) (by omega) (fun i => f (e i).val) (fun _ => 1)
    (fun i => by dsimp [f]; split <;> positivity [h0 a,h0 b,h0 (e i).val])
    (fun _ => by constructor <;> norm_num)
    (by change (∑ i : Fin s.card, id (f (e i).val)) = _;rw [hsum, add_term];simp [hs])
  simp only [one_mul] at hg
  rw [hsum,add_term,hc] at hg
  linarith [le_abs_self ((∑ i, sin (g i))-sin (g a)-sin (g b)+sin (g a+g b))]

noncomputable def circleGap {m : ℕ} (α : Fin m → ℝ) (i : Fin m) : ℝ :=
  α (nextIndex i 1) - α i + if i.val+1=m then 2*π else 0

private theorem nextIndex_two {m : ℕ} (i : Fin m) :
    nextIndex (nextIndex i 1) 1 = nextIndex i 2 := by
  apply Fin.ext
  simp only [nextIndex,Nat.mod_add_mod]

private theorem next_ne {m : ℕ} (hm : 4 ≤ m) (i : Fin m) : i ≠ nextIndex i 1 := by
  intro h
  have hv := congrArg Fin.val h
  change i.val=(i.val+1)%m at hv
  by_cases hl : i.val+1 < m
  · rw [Nat.mod_eq_of_lt hl] at hv;omega
  · rw [show i.val+1=m by omega, Nat.mod_self] at hv;omega

private theorem sin_gap {m : ℕ} (α : Fin m → ℝ) (i : Fin m) :
    sin (circleGap α i) = sin (α (nextIndex i 1)-α i) := by
  unfold circleGap
  split <;> simp

private theorem sin_gap_pair {m : ℕ} (α : Fin m → ℝ) (i : Fin m) :
    sin (circleGap α i + circleGap α (nextIndex i 1)) = sin (α (nextIndex i 2)-α i) := by
  unfold circleGap
  rw [nextIndex_two]
  generalize α (nextIndex i 2)=w, α (nextIndex i 1)=v, α i=u
  split <;> split
  · rw [show v-u+2*π+(w-v+2*π)=(w-u+2*π)+2*π by ring];simp
  · rw [show v-u+2*π+(w-v+0)=(w-u)+2*π by ring];simp
  · rw [show v-u+0+(w-v+2*π)=(w-u)+2*π by ring];simp
  · congr 1;ring

theorem circle_gap_sum {m : ℕ} (hm : 0 < m) (α : Fin m → ℝ) : ∑ i, circleGap α i = 2*π := by
  let : NeZero m := ⟨by omega⟩
  let ell : Fin m := ⟨m-1,by omega⟩
  have one_eq : ∀ i : Fin m, (i.val+1=m) ↔ i=ell := by
    intro i
    constructor
    · intro h;apply Fin.ext;dsimp [ell];omega
    · rintro rfl;dsimp [ell];omega
  have he : ∀i : Fin m, nextIndex i 1=i+1 := by
    intro i;apply Fin.ext
    simp [nextIndex, Fin.val_add]
  simp only [circleGap,one_eq,he,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  have hh : (∑ x, α (x+1))=∑ x,α x := Equiv.sum_comp (Equiv.addRight (1 : Fin m)) α
  simp [hh]

private theorem circle_gap_nonneg {m : ℕ} (α : Fin m → ℝ) (hmono : Monotone α)
    (hwidth : ∀ i j, α i ≤ α j+2*π) (i : Fin m) : 0≤circleGap α i := by
  unfold circleGap
  split_ifs with h
  · linarith [hwidth i (nextIndex i 1)]
  · have hl : i.val+1 < m := by omega
    have hii : i≤nextIndex i 1 := by
      change i.val≤(i.val+1)%m
      rw [Nat.mod_eq_of_lt hl];omega
    linarith [hmono hii]

/-- Subtracting the area of any triangle of vertices of a cyclic unit polygon
bounds its remaining area by that of the regular polygon with one fewer vertex. -/
theorem polygon_minus_triangle {m : ℕ} (hm : 4 ≤ m) (α : Fin m → ℝ) (hmono : Monotone α)
    (hwidth : ∀i j, α i ≤ α j+2*π) {i j k : Fin m} (hij : i < j) (hjk : j < k) :
    (∑ l, sin (α (nextIndex l 1) - α l))/2 - tri (α i) (α j) (α k) ≤ regularArea (m-1) := by
  obtain ⟨p,hp⟩ := finite_ear (by omega) α hmono hwidth hij hjk
  have h := sum_merged hm (circleGap α) (circle_gap_nonneg α hmono hwidth)
    (circle_gap_sum (by omega) α) (next_ne hm p)
  rw [sin_gap_pair] at h
  simp only [sin_gap,nextIndex_two] at h
  have orient (u v w : ℝ) : sin (v-u)+sin (w-v)-sin (w-u) ≤ 2*tri u v w := by
    change _ ≤ 2*(|(cos v-cos u)*(sin w-sin u)-(sin v-sin u)*(cos w-cos u)|/2)
    have hdet : sin (v-u)+sin (w-v)-sin (w-u) =
       (cos v-cos u)*(sin w-sin u)-(sin v-sin u)*(cos w-cos u) := by simp only [sin_sub];ring
    rw [hdet];linarith [le_abs_self ((cos v-cos u)*(sin w-sin u)-(sin v-sin u)*(cos w-cos u))]
  linarith [orient (α p) (α (nextIndex p 1)) (α (nextIndex p 2))]

end FelixDisk.Cap
end

-- CapThree
section
namespace FelixDisk.Cap
open Real Finset
open OMA.S_mo_163893

private theorem loss_mono {x X y : ℝ} (hx : 0≤x) (hxX : x≤X) (hy : 0≤y)
    (hspan : 2*X+y ≤ 2*π) :
    sin x+sin y-sin (x+y) ≤ sin X+sin y-sin (X+y) := by
  have h1 (t : ℝ) : sin t+sin y-sin (t+y) = sin y-2*sin (y/2)*cos (t+y/2) := by
    have H := Real.sin_sub_sin t (t+y)
    rw [show (t+(t+y))/2=t+y/2 by ring, show (t-(t+y))/2= -(y/2) by ring, sin_neg] at H
    linarith
  rw [h1,h1]
  have hc := cos_le_cos_of_nonneg_of_le_pi (by linarith : 0≤x+y/2)
    (by linarith : X+y/2≤π) (by linarith : x+y/2≤X+y/2)
  have hy' := sin_nonneg_of_nonneg_of_le_pi (by linarith : 0≤y/2) (by linarith : y/2≤π)
  nlinarith [mul_le_mul_of_nonneg_left hc hy']

/-- Merge a gap of each of the two shorter original arcs. The area lost is at
most that of the central triangle, including when the central triangle is thin. -/
theorem three_chains {k : Fin 3 → ℕ} (g : (i : Fin 3) → Fin (k i+1) → ℝ)
    (hg : ∀i j, 0≤g i j) (hs : ∑ i, ∑ j, g i j=2*π) (hk : 0 < ∑ i, k i) :
    (∑ i : Fin 3, ∑ j, sin (g i j))/2 ≤ regularArea ((∑ i,k i)+3) ∧
    ((∑ i : Fin 3, ∑ j, sin (g i j)) - ∑ i, sin (∑ j, g i j))/2 ≤ regularArea ((∑ i,k i)+2) := by
  classical
  let B := Σ i : Fin 3, Fin (k i+1)
  let L (s : B) := g s.1 s.2
  let N := Fintype.card B
  let e := Fintype.equivFin B
  let f (s : Fin N) := L (e.symm s)
  have hN : N=(∑ i,k i)+3 := by simp [N,B,Fintype.card_sigma,Finset.sum_add_distrib]
  have hsum (h : ℝ → ℝ) : ∑s, h (f s) = ∑ i, ∑ j, h (g i j) := by
    rw [show (∑s,h (f s)) = ∑ s : B,h (L s) from Equiv.sum_comp e.symm (fun s => h (L s))]
    exact Fintype.sum_sigma _
  have fs : ∑ s, f s=2*π := (hsum id).trans hs
  have f0 (s) : 0≤f s := hg _ _
  have H := weighted_gaps (n:=N) (by omega) f (fun _ => 1) f0 (fun _ => by constructor <;> norm_num) fs
  simp only [one_mul] at H
  rw [hsum,hN] at H
  constructor
  · linarith [le_abs_self (∑ i : Fin 3,∑ j,sin (g i j))]
  let A (i : Fin 3) := ∑ j,g i j
  let p := Tuple.sort A
  let a := p 0
  let b := p 1
  let c := p 2
  have sorted : Monotone (A ∘ p) := Tuple.monotone_sort A
  have hac : A a≤A c := sorted (show (0:Fin 3)≤2 by decide)
  have hbc : A b≤A c := sorted (show (1:Fin 3)≤2 by decide)
  have sides (h : ℝ → ℝ) : ∑i,h (A i)=h (A a)+h (A b)+h (A c) := by
    rw [← Equiv.sum_comp p (fun i => h (A i)),Fin.sum_univ_three]
  have hside : A a + A b + A c = 2*π := (sides id).symm.trans hs
  let x := g a 0
  let y := g b 0
  have hx : x≤ A a := single_le_sum (fun i _ => hg a i) (mem_univ _)
  have hy : y≤ A b := single_le_sum (fun i _ => hg b i) (mem_univ _)
  have hx0 : 0≤x := hg _ _
  have hy0 : 0≤y := hg _ _
  have H1 := loss_mono hx0 hx hy0 (by linarith : 2*A a+y≤2*π)
  have H2 := loss_mono hy0 hy (hx0.trans hx) (by linarith : 2*A b+A a≤2*π)
  rw [add_comm y (A a),add_comm (A b) (A a)] at H2
  have hsin : sin (A a+A b) = -sin (A c) := by rw [show A a+A b=2*π-A c by linarith,Real.sin_two_pi_sub]
  have hneq : (a:Fin 3) ≠ b := fun h => (by decide : (0:Fin 3)≠1) (p.injective h)
  let l : B := ⟨a,0⟩
  let r : B := ⟨b,0⟩
  have hne : e l ≠ e r := fun h => hneq (congrArg Sigma.fst (e.injective h))
  have HM := sum_merged (m:=N) (by omega) f f0 fs hne
  have hl : f (e l)=x := by change L (e.symm (e l))=x;rw [e.symm_apply_apply]
  have hr : f (e r)=y := by change L (e.symm (e r))=y;rw [e.symm_apply_apply]
  rw [hl,hr,hsum,show N-1=(∑ i,k i)+2 by omega] at HM
  rw [← show (∑ i,sin (A i))=(∑ i,sin (∑ j,g i j)) from rfl,sides]
  linarith

end FelixDisk.Cap
end

-- CapAssembly
section
namespace FelixDisk.Cap
open Real Finset Set OMA.S_mo_163893

private theorem tri_sines {a b c : ℝ} (hab : a≤b) (hbc : b≤c) (hca : c≤a+2*π)
    (h1 : b-a≤π) (h2 : c-b≤π) (h3 : a+2*π-c≤π) :
    tri a b c = (sin (b-a)+sin (c-b)+sin (a+2*π-c))/2 := by
  have hs : sin (a+2*π-c) = -sin (c-a) := by rw [show a+2*π-c= -(c-a)+2*π by ring,sin_add_two_pi,sin_neg]
  have hd : (cos b-cos a)*(sin c-sin a)-(sin b-sin a)*(cos c-cos a) =
      sin (b-a)+sin (c-b)+sin (a+2*π-c) := by rw [hs];simp only [sin_sub];ring
  have hpos : 0 ≤ sin (b-a)+sin (c-b)+sin (a+2*π-c) := by
    linarith [sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hab) h1,
      sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hbc) h2,
      sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hca) h3]
  change |(cos b-cos a)*(sin c-sin a)-(sin b-sin a)*(cos c-cos a)|/2=_
  rw [hd,abs_of_nonneg hpos]

/-- Boundary packing in the three exterior caps of an origin-containing
triangle. The first bound counts the central triangle as packed, the second
leaves it free. Each triangle is arbitrarily labelled in its own arc. -/
theorem three_arc_packing {a b c : ℝ} (s t : Fin 3 → ℝ)
    (hS : s=![a,b,c]) (hT : t=![b,c,a+2*π]) (ordered : ∀i,s i≤t i)
    (minor : ∀i,t i-s i≤π) {k : Fin 3 → ℕ} (hk : 0 < ∑ i,k i)
    (u : (i : Fin 3) → Fin (k i) → Fin 3 → ℝ) (hu : ∀ i j l,u i j l∈Icc (s i) (t i))
    (hpos : ∀i j, triangleArea (unitPoint ∘ u i j) ≠ 0)
    (hd : ∀i, Pairwise (fun j l => Disjoint (interior (convexHull ℝ (range (unitPoint ∘ u i j))))
      (interior (convexHull ℝ (range (unitPoint ∘ u i l)))))) :
    (∑i,∑j, triangleArea (unitPoint ∘ u i j)) + tri a b c ≤ regularArea ((∑i,k i)+3) ∧
      (∑i,∑j, triangleArea (unitPoint ∘ u i j)) ≤ regularArea ((∑i,k i)+2) := by
  classical
  choose g hg hsum hbound using fun i => angular_cap (ordered i) (minor i) (u i) (hu i) (hpos i) (hd i)
  have sumang : ∑i, ∑j,g i j=2*π := by simp_rw [hsum];rw [Fin.sum_univ_three,hS,hT];dsimp;ring
  have sine : (∑i,sin (t i-s i))/2 = tri a b c := by
    rw [Fin.sum_univ_three,hS,hT]
    apply (tri_sines (a:=a) (b:=b) (c:=c) _ _ _ _ _ _).symm
    · simpa [hS,hT] using ordered (0:Fin 3)
    · simpa [hS,hT] using ordered (1:Fin 3)
    · simpa [hS,hT] using ordered (2:Fin 3)
    · simpa [hS,hT] using minor (0:Fin 3)
    · simpa [hS,hT] using minor (1:Fin 3)
    · simpa [hS,hT] using minor (2:Fin 3)
  obtain ⟨hm,hn⟩ := three_chains g hg sumang hk
  simp only [hsum] at hn
  have H := sum_le_sum (s:=univ) (fun i _ => hbound i)
  rw [←Finset.sum_div,Finset.sum_sub_distrib] at H
  constructor <;> linarith

end FelixDisk.Cap
end

-- CapLaminar
section
namespace FelixDisk.Cap
open Real Set Finset OMA.S_mo_163893

/-- A diameter cut or the two ends of the largest arc surrounding its antipode
divide a finite laminar system of minor arcs into three minor arcs. -/
theorem laminar_partition {n : ℕ} (a : ℝ) (l r : Fin n → ℝ) (hl : ∀i, a≤l i)
    (hr : ∀i,r i≤a+2*π) (hlen : ∀i,r i-l i≤π)
    (lam : ∀i j, r i≤l j ∨ r j≤l i ∨ (l i≤l j ∧ r j≤r i) ∨ (l j≤l i ∧ r i≤r j)) :
    ∃ b c, a≤b ∧ b≤c ∧ c≤a+2*π ∧ b-a≤π ∧ c-b≤π ∧ a+2*π-c≤π ∧
      ∀i,r i≤b ∨ (b≤l i ∧ r i≤c) ∨ c≤l i := by
  classical
  let s := univ.filter (fun i => l i < a+π ∧ a+π < r i)
  by_cases h : s.Nonempty
  · obtain ⟨j,hj,hmax⟩ := s.exists_max_image (fun i => r i-l i) h
    have hmid := (mem_filter.mp hj).2
    refine ⟨l j,r j,hl j,by linarith,hr j,by linarith,hlen j,by linarith,?_⟩
    intro i
    rcases lam i j with h|h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · have hi : i∈s := mem_filter.mpr ⟨mem_univ _,⟨by linarith [h.1,hmid.1],by linarith [h.2,hmid.2]⟩⟩
      have hm := hmax i hi
      exact Or.inr (Or.inl ⟨by linarith [h.2],by linarith [h.1]⟩)
    · exact Or.inr (Or.inl h)
  · refine ⟨a+π,a+π,by linarith [pi_pos],le_rfl,by linarith [pi_pos],by linarith,by linarith [pi_pos],by linarith,?_⟩
    intro i
    by_cases hh : r i≤a+π
    · exact Or.inl hh
    · right;right
      by_contra hn
      exact h ⟨i,mem_filter.mpr ⟨mem_univ _,⟨lt_of_not_ge hn,lt_of_not_ge hh⟩⟩⟩

/-- The source packing bound whenever a grouped arc support has been found,
without requiring a dependent enumeration of the initial packing. -/
theorem assigned_arc_packing {n : ℕ} (hn : 0 < n) {a b c : ℝ}
    {s t : Fin 3 → ℝ} (hS : s=![a,b,c]) (hT : t=![b,c,a+2*π])
    (ordered : ∀i,s i≤t i) (minor : ∀i,t i-s i≤π) (color : Fin n → Fin 3)
    (u : Fin n → Fin 3 → ℝ) (hu : ∀i j,u i j∈Icc (s (color i)) (t (color i)))
    (hpos : ∀i,triangleArea (unitPoint ∘ u i) ≠ 0)
    (hd : Pairwise (fun i j => Disjoint (interior (convexHull ℝ (range (unitPoint ∘ u i))))
      (interior (convexHull ℝ (range (unitPoint ∘ u j)))))) :
    (∑i,triangleArea (unitPoint ∘ u i))+tri a b c ≤ regularArea (n+3) ∧
    (∑i,triangleArea (unitPoint ∘ u i)) ≤ regularArea (n+2) := by
  classical
  let B (i : Fin 3) := {j : Fin n // color j=i}
  let k (i : Fin 3) := Fintype.card (B i)
  let e (i : Fin 3) := (Fintype.equivFin (B i)).symm
  have hsum (f : Fin n → ℝ) : (∑i,∑j : Fin (k i),f ((e i j).val)) = ∑j,f j := by
    calc _ = ∑i,∑j : B i,f j.val := sum_congr rfl (fun i _ => Equiv.sum_comp (e i) _)
         _ = ∑j : Σ i,B i,f j.2.val := (Fintype.sum_sigma (fun z : Σ i,B i => f z.2.val)).symm
         _ = _ := Equiv.sum_comp (Equiv.sigmaFiberEquiv color) f
  have hcard : ∑i,k i=n := by
    rw [show (∑i,k i) = Fintype.card (Σ i,B i) by simp [k,Fintype.card_sigma],
      Fintype.card_congr (Equiv.sigmaFiberEquiv color),Fintype.card_fin]
  have H := three_arc_packing s t hS hT ordered minor (k:=k) (hcard.symm ▸ hn)
    (fun i j => u (e i j).val) (fun i j h => by simpa only [(e i j).property] using hu (e i j).val h)
    (fun i j => hpos _) (fun i j l h => hd (fun q => h ((e i).injective (Subtype.ext q))))
  simpa only [hsum (fun j => triangleArea (unitPoint ∘ u j)),hcard] using H

theorem laminar_packing {n : ℕ} (hn : 0 < n) (a : ℝ) (l r : Fin n → ℝ) (hl : ∀i, a≤l i)
    (hr : ∀i,r i≤a+2*π) (hlen : ∀i,r i-l i≤π)
    (lam : ∀i j, r i≤l j ∨ r j≤l i ∨ (l i≤l j ∧ r j≤r i) ∨ (l j≤l i ∧ r i≤r j))
    (u : Fin n → Fin 3 → ℝ) (hu : ∀i j,u i j∈Icc (l i) (r i))
    (hpos : ∀i,triangleArea (unitPoint ∘ u i) ≠ 0)
    (hd : Pairwise (fun i j => Disjoint (interior (convexHull ℝ (range (unitPoint ∘ u i))))
      (interior (convexHull ℝ (range (unitPoint ∘ u j)))))) :
    (∑i,triangleArea (unitPoint ∘ u i)) ≤ regularArea (n+2) := by
  obtain ⟨b,c,h1,h2,h3,h4,h5,h6,divide⟩ := laminar_partition a l r hl hr hlen lam
  let s : Fin 3 → ℝ := ![a,b,c]
  let t : Fin 3 → ℝ := ![b,c,a+2*π]
  have covered (i : Fin n) : ∃ z : Fin 3,∀ j,u i j∈Icc (s z) (t z) := by
    rcases divide i with h|h|h
    · exact ⟨0,fun j => ⟨(hl i).trans (hu i j).1,(hu i j).2.trans h⟩⟩
    · exact ⟨1,fun j => ⟨h.1.trans (hu i j).1,(hu i j).2.trans h.2⟩⟩
    · exact ⟨2,fun j => ⟨h.trans (hu i j).1,(hu i j).2.trans (hr i)⟩⟩
  choose color hc using covered
  exact (assigned_arc_packing hn (s:=s) (t:=t) rfl rfl
    (fun i => by fin_cases i <;> first | exact h1 | exact h2 | exact h3)
    (fun i => by fin_cases i <;> first | exact h4 | exact h5 | exact h6) color u hc hpos hd).2

end FelixDisk.Cap
end

-- CapSides
section
namespace FelixDisk.Cap
open Set Finset Real OMA.S_mo_163893

private theorem wrap_shift (a l u : ℝ) :
    unitPoint (toIcoMod (show 0 < 2*π by positivity) a l + (u-l)) = unitPoint u := by
  let hp : 0 < 2*π := by positivity
  have Heq : toIcoMod hp a l +(u-l)=u+(-(toIcoDiv hp a l):ℤ)*(2*π) := by
    rw [←self_sub_toIcoDiv_zsmul, zsmul_eq_mul,Int.cast_neg];ring
  rw [Heq];simp only [unitPoint,cos_add_int_mul_two_pi,sin_add_int_mul_two_pi]

def arcBeg (a b c : ℝ) : Fin 3 → ℝ := ![a,b,c]
noncomputable def arcEnd (a b c : ℝ) : Fin 3 → ℝ := ![b,c,a+2*π]
def inside (p : Point) (s t : ℝ) : Prop := p ∈ unitPoint '' Icc s t

/-- A finite non-interlacing family of minor arcs can be covered by three minor
arcs partitioning the full circle. Each input arc keeps both endpoints in a
single output arc, including an arc ending precisely at the cut. -/
theorem short_arc_partition {ι : Type*} [Fintype ι] [Nonempty ι] (l r : ι → ℝ)
    (hlen : ∀i,0≤r i-l i ∧ r i-l i≤π)
    (hno : ∀i j : ι,∀ {a b c d : ℝ},a < b → b < c → c < d → d < a+2*π →
      unitPoint a=unitPoint (l i) → unitPoint c=unitPoint (r i) →
      unitPoint b=unitPoint (l j) → unitPoint d=unitPoint (r j) → False) :
    ∃ a b c : ℝ, (∀ z,arcBeg a b c z≤arcEnd a b c z) ∧
      (∀ z,arcEnd a b c z-arcBeg a b c z≤π) ∧ ∀i,∃ z,
        inside (unitPoint (l i)) (arcBeg a b c z) (arcEnd a b c z) ∧
        inside (unitPoint (r i)) (arcBeg a b c z) (arcEnd a b c z) := by
  classical
  obtain ⟨e,_,hme⟩ := Finset.univ.exists_max_image (fun i => r i-l i) Finset.univ_nonempty
  let a := l e
  let L i := toIcoMod (show 0 < 2*π by positivity) a (l i)
  let R i := L i+(r i-l i)
  have hl (i) : L i∈Ico a (a+2*π) := toIcoMod_mem_Ico _ _ _
  have hL (i) : unitPoint (L i)=unitPoint (l i) := by simpa [L] using wrap_shift a (l i) (l i)
  have hR (i) : unitPoint (R i)=unitPoint (r i) := wrap_shift a (l i) (r i)
  have dl (i) : R i-L i=r i-l i := by dsimp [R];ring
  have hb (i) : R i≤a+2*π := by
    by_contra! H
    have maxlen := hme i (mem_univ _)
    have small := (hlen i).2
    have smallE := (hlen e).2
    have H1 : L i < a+2*π := (hl i).2
    have H2 : R i < r e+2*π := by dsimp [a] at H1;linarith [dl i]
    have H3 : r e+2*π < L i+2*π := by dsimp [a] at H;linarith [dl i]
    exact hno i e H1 H H2 H3 (hL i) (hR i) (unit_period _) (unit_period _)
  have inter (i j) : ¬(L i<L j ∧ L j<R i ∧ R i<R j) := by
    rintro ⟨hi,hj,hk⟩
    exact hno i j hi hj hk (by linarith [dl i,dl j,(hlen i).2,(hlen j).2])
      (hL i) (hR i) (hL j) (hR j)
  have lam (i j) : R i≤L j ∨ R j≤L i ∨ (L i≤L j ∧ R j≤R i) ∨ (L j≤L i ∧ R i≤R j) := by
    by_contra! h
    by_cases he : L i≤L j
    · exact inter i j (by grind)
    · exact inter j i (by grind)
  let f := (Fintype.equivFin ι).symm
  obtain ⟨b,c,h1,h2,h3,h4,h5,h6,hdiv⟩ := laminar_partition a (fun i => L (f i)) (fun i => R (f i))
    (fun i => (hl _).1) (fun i => hb _) (fun i => (dl _).trans_le (hlen _).2) (fun i j => lam _ _)
  refine ⟨a,b,c,fun z => by fin_cases z <;> first | exact h1 | exact h2 | exact h3,
    fun z => by fin_cases z <;> first | exact h4 | exact h5 | exact h6,?_⟩
  intro i
  have hh := hdiv (f.symm i)
  rw [f.apply_symm_apply] at hh
  have hLR : L i≤R i := by linarith [(hlen i).1,dl i]
  have fit : ∃ z, L i∈Icc (arcBeg a b c z) (arcEnd a b c z) ∧ R i∈Icc (arcBeg a b c z) (arcEnd a b c z) := by
    rcases hh with h|⟨hh,h⟩|h
    · exact ⟨0,⟨(hl _).1,hLR.trans h⟩,⟨(hl _).1.trans hLR,h⟩⟩
    · exact ⟨1,⟨hh,hLR.trans h⟩,⟨hh.trans hLR,h⟩⟩
    · exact ⟨2,⟨h,hLR.trans (hb i)⟩,⟨h.trans hLR,hb i⟩⟩
  obtain ⟨z,hz,hz'⟩ := fit
  exact ⟨z,⟨L i,hz,hL _⟩,⟨R i,hz',hR _⟩⟩

end FelixDisk.Cap
end

-- CapSidePacking
section
namespace FelixDisk.Cap
open Set Finset Real OMA.S_mo_163893

theorem angle_separate {s t : ℝ} (h : s<t) (hspan : t < s+2*π) : unitPoint s≠unitPoint t := by
  intro he
  have hh := circle_ccw (v:=(s+t)/2) (by linarith : s<(s+t)/2) (by linarith : (s+t)/2<t) hspan
  rw [←he] at hh
  simp [FelixDisk.Ray.side] at hh

private theorem no_four (v : Fin 3 → Point) {a b c d : ℝ} (hab : a<b) (hbc : b<c)
    (hcd : c<d) (hspan : d < a+2*π) (h1 : unitPoint a∈range v) (h2 : unitPoint b∈range v)
    (h3 : unitPoint c∈range v) (h4 : unitPoint d∈range v) : False := by
  let θ : Fin 4 → ℝ := ![a,b,c,d]
  have inc : StrictMono θ := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    fin_cases j <;> first | exact hab | exact hbc | exact hcd
  have inj : Function.Injective (fun i => unitPoint (θ i)) := by
    intro i j h
    apply (le_antisymm _ _)
    · by_contra! hi
      exact angle_separate (inc hi) (by linarith [inc.monotone (Fin.zero_le j),inc.monotone (Fin.le_last i),show θ 0=a by rfl,show θ (Fin.last 3)=d by rfl]) h.symm
    · by_contra! hi
      exact angle_separate (inc hi) (by linarith [inc.monotone (Fin.zero_le i),inc.monotone (Fin.le_last j),show θ 0=a by rfl,show θ (Fin.last 3)=d by rfl]) h
  have mem (i : Fin 4) : unitPoint (θ i)∈range v := by fin_cases i <;> first | exact h1 | exact h2 | exact h3 | exact h4
  choose f hf using mem
  have fint : Function.Injective f := fun i j h => inj ((hf i).symm.trans ((congrArg v h).trans (hf j)))
  have := Fintype.card_le_of_injective f fint
  norm_num at this

private theorem short_pair (p q : ℝ) : ∃ s t : ℝ, 0≤t-s ∧ t-s≤π ∧
    ((unitPoint s=unitPoint p ∧ unitPoint t=unitPoint q) ∨
    (unitPoint s=unitPoint q ∧ unitPoint t=unitPoint p)) := by
  let hp : 0 < 2*π := by positivity
  let z := toIcoMod hp p q
  have hz : z∈Ico p (p+2*π) := toIcoMod_mem_Ico _ _ _
  have he : unitPoint z=unitPoint q := by
    rw [show z=q+(-(toIcoDiv hp p q):ℤ)*(2*π) by dsimp [z];rw [←self_sub_toIcoDiv_zsmul,zsmul_eq_mul,Int.cast_neg];ring]
    simp only [unitPoint,cos_add_int_mul_two_pi,sin_add_int_mul_two_pi]
  by_cases h : z-p≤π
  · exact ⟨p,z,sub_nonneg.mpr hz.1,h,Or.inl ⟨rfl,he⟩⟩
  · exact ⟨z,p+2*π,sub_nonneg.mpr hz.2.le,by linarith,Or.inr ⟨he,unit_period p⟩⟩

/-- For a packing of actual boundary triangles, three minor arcs partition
the circle in such a way that the endpoints of any side share a closed arc. -/
theorem sides_covered {n : ℕ} (hn : 0 < n) (v : Fin n → Fin 3 → Point)
    (hc : ∀i j,‖v i j‖=1) (hp : ∀i,triangleArea (v i)≠0)
    (hd : Pairwise (fun i j => Disjoint (interior (convexHull ℝ (range (v i))))
      (interior (convexHull ℝ (range (v j)))))) :
    ∃a b c, (∀z,arcBeg a b c z≤arcEnd a b c z) ∧ (∀z,arcEnd a b c z-arcBeg a b c z≤π) ∧
      ∀i j k,∃z,inside (v i j) (arcBeg a b c z) (arcEnd a b c z) ∧
        inside (v i k) (arcBeg a b c z) (arcEnd a b c z) := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let α (i j) := pointAngle (v i j)
  have he (i j) : unitPoint (α i j)=v i j := by
    have h := polar_recover (v i j)
    rw [hc i j] at h
    simpa [α,unitPoint,pt,polarPoint] using h
  let E := Fin n × Fin 3 × Fin 3
  have sh (e : E) := short_pair (α e.1 e.2.1) (α e.1 e.2.2)
  choose l r hl hr dir using sh
  simp only [he] at dir
  have mem (e : E) : unitPoint (l e)∈range (v e.1) ∧ unitPoint (r e)∈range (v e.1) := by
    rcases dir e with ⟨h,h'⟩|⟨h,h'⟩ <;> simp only [h,h'] <;> exact ⟨mem_range_self _,mem_range_self _⟩
  have no (i j : E) {a b c d : ℝ} (hab : a<b) (hbc : b<c) (hcd : c<d) (hd' : d<a+2*π)
      (ha : unitPoint a=unitPoint (l i)) (hc' : unitPoint c=unitPoint (r i))
      (hb : unitPoint b=unitPoint (l j)) (hd'' : unitPoint d=unitPoint (r j)) : False := by
    have h1 := ha.symm ▸ (mem i).1
    have h2 := hb.symm ▸ (mem j).1
    have h3 := hc'.symm ▸ (mem i).2
    have h4 := hd''.symm ▸ (mem j).2
    by_cases eq : i.1=j.1
    · rw [←eq] at h2 h4
      exact no_four _ hab hbc hcd hd' h1 h2 h3 h4
    · exact no_alternating_endpoints _ _ (hp _) (hp _) (hd eq) hab hbc hcd hd' h1 h2 h3 h4
  obtain ⟨a,b,c,hord,hminor,hcov⟩ := short_arc_partition l r (fun i => ⟨hl i,hr i⟩) no
  refine ⟨a,b,c,hord,hminor,?_⟩
  intro i j k
  let edge : E := ⟨i,j,k⟩
  obtain ⟨z,h1,h2⟩ := hcov edge
  refine ⟨z,?_⟩
  rcases dir edge with ⟨h,h'⟩|⟨h,h'⟩
  · exact ⟨h ▸ h1,h' ▸ h2⟩
  · exact ⟨h' ▸ h2,h ▸ h1⟩

end FelixDisk.Cap
end

-- CapGroups
section
namespace FelixDisk.Cap
open Set Finset Real OMA.S_mo_163893

noncomputable def central (a b c : ℝ) : Fin 3 → Point := ![unitPoint a,unitPoint b,unitPoint c]

theorem vertex_inj {v : Fin 3 → Point} (hv : triangleArea v≠0) : Function.Injective v := by
  intro i j he
  by_contra hn
  apply hv
  fin_cases i <;> fin_cases j <;> first | exact False.elim (hn rfl) |
    ((first | change v 0=v 1 at he | change v 0=v 2 at he | change v 1=v 0 at he | change v 1=v 2 at he | change v 2=v 0 at he | change v 2=v 1 at he); unfold triangleArea; rw [he];simp [mul_comm])

private theorem unique_sector {a b c : ℝ} (h : ∀z,arcBeg a b c z≤arcEnd a b c z) {P : Point}
    (hnc : P∉range (central a b c)) {i j : Fin 3}
    (hi : inside P (arcBeg a b c i) (arcEnd a b c i))
    (hj : inside P (arcBeg a b c j) (arcEnd a b c j)) : i=j := by
  obtain ⟨x,hx,hxp⟩ := hi
  obtain ⟨y,hy,hyp⟩ := hj
  have hab : a≤b := h 0
  have hbc : b≤c := h 1
  have hca : c≤a+2*π := h 2
  have lo (s) : a≤arcBeg a b c s := by fin_cases s <;> first | exact le_rfl | exact hab | exact hab.trans hbc
  have up (s) : arcEnd a b c s≤a+2*π := by fin_cases s <;> first | exact le_rfl | exact hca | exact hbc.trans hca
  have nn (t : ℝ) (ht : unitPoint t=P) : t≠a ∧ t≠b ∧ t≠c ∧ t≠a+2*π := by
    refine ⟨?_,?_,?_,?_⟩
    · rintro rfl;exact hnc ⟨0,ht⟩
    · rintro rfl;exact hnc ⟨1,ht⟩
    · rintro rfl;exact hnc ⟨2,ht⟩
    · rintro rfl;exact hnc ⟨0,(unit_period a).symm.trans ht⟩
  have xl := lt_of_le_of_ne ((lo i).trans hx.1) (nn x hxp).1.symm
  have xu := lt_of_le_of_ne (hx.2.trans (up i)) (nn x hxp).2.2.2
  have yl := (lo j).trans hy.1
  have yu := hy.2.trans (up j)
  have he : x=y := by
    rcases lt_trichotomy x y with hh|hh|hh
    · exact False.elim (angle_separate hh (by linarith) (hxp.trans hyp.symm))
    · exact hh
    · exact False.elim (angle_separate hh (by linarith) (hyp.trans hxp.symm))
  subst y
  have nnx := nn x hxp
  obtain ⟨hx1,hx2⟩ := hx
  obtain ⟨hy1,hy2⟩ := hy
  fin_cases i <;> fin_cases j <;> first | rfl | (dsimp [arcBeg,arcEnd] at hx1 hx2 hy1 hy2;grind)

theorem group_triangle {a b c : ℝ} (h : ∀z,arcBeg a b c z≤arcEnd a b c z)
    (v : Fin 3 → Point) (hp : triangleArea v≠0)
    (hside : ∀i j, ∃z, inside (v i) (arcBeg a b c z) (arcEnd a b c z) ∧
      inside (v j) (arcBeg a b c z) (arcEnd a b c z)) :
    (∃ z,∀j, inside (v j) (arcBeg a b c z) (arcEnd a b c z)) ∨
    (∃ e : Equiv.Perm (Fin 3),v=central a b c ∘ e) := by
  classical
  by_cases allc : ∀j,v j∈range (central a b c)
  · right
    choose f hf using allc
    have hinj : Function.Injective f := fun i j he =>
      vertex_inj hp ((hf i).symm.trans ((congrArg (central a b c) he).trans (hf j)))
    exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj,rfl⟩),funext fun j => (hf j).symm⟩
  · push Not at allc
    obtain ⟨j,hj⟩ := allc
    obtain ⟨z,hz,_⟩ := hside j j
    refine Or.inl ⟨z,?_⟩
    intro i
    obtain ⟨z',hz',hi⟩ := hside j i
    rwa [unique_sector h hj hz' hz] at hi

end FelixDisk.Cap
end

-- CapBoundary
section
namespace FelixDisk.Cap
open Set Finset Real OMA.S_mo_163893

private theorem central_regular {a b c : ℝ} (ho : ∀z,arcBeg a b c z≤arcEnd a b c z) :
    triangleArea (central a b c) ≤ regularArea 3 := by
  let g (i : Fin 3) := arcEnd a b c i-arcBeg a b c i
  have hg : ∑i,g i=2*π := by rw [Fin.sum_univ_three];change (b-a)+(c-b)+(a+2*π-c)=_;ring
  have H := weighted_gaps (by decide : 3≤3) g (fun _ => 1) (fun i => sub_nonneg.mpr (ho _))
    (fun _ => by constructor <;> norm_num) hg
  simp only [one_mul,Fin.sum_univ_three] at H
  change |sin (b-a)+sin (c-b)+sin (a+2*π-c)|≤_ at H
  rw [show a+2*π-c= -(c-a)+2*π by ring,sin_add_two_pi,sin_neg] at H
  change |(cos b-cos a)*(sin c-sin a)-(sin b-sin a)*(cos c-cos a)|/2 ≤ _
  have he : (cos b-cos a)*(sin c-sin a)-(sin b-sin a)*(cos c-cos a)=
      sin (b-a)+sin (c-b)+ -sin (c-a) := by simp only [sin_sub];ring
  rw [he];linarith

private theorem grouped {n : ℕ} (hn : 0 < n) (v : Fin n → Fin 3 → Point) {a b c : ℝ}
    (ho : ∀z,arcBeg a b c z≤arcEnd a b c z) (hm : ∀z,arcEnd a b c z-arcBeg a b c z≤π)
    (fit : ∀i,∃z,∀j,inside (v i j) (arcBeg a b c z) (arcEnd a b c z))
    (hp : ∀i,triangleArea (v i)≠0)
    (hd : Pairwise (fun i j => Disjoint (interior (convexHull ℝ (range (v i))))
      (interior (convexHull ℝ (range (v j)))))) :
    (∑i,triangleArea (v i))+tri a b c ≤ regularArea (n+3) ∧
      (∑i,triangleArea (v i)) ≤ regularArea (n+2) := by
  classical
  choose z hz using fit
  choose u hu he using hz
  have huv (i) : unitPoint ∘ u i=v i := funext (fun j => he i j)
  have H := assigned_arc_packing hn (s:=arcBeg a b c) (t:=arcEnd a b c) rfl rfl ho hm z u hu
    (fun i => by rw [huv];exact hp i) (fun i j hij => by dsimp only;rw [huv,huv];exact hd hij)
  simpa only [huv] using H

theorem positive_boundary_packing {n : ℕ} (hn : 0 < n) (v : Fin n → Fin 3 → Point)
    (hc : ∀i j,‖v i j‖=1) (hp : ∀i,triangleArea (v i)≠0)
    (hd : Pairwise (fun i j => Disjoint (interior (convexHull ℝ (range (v i))))
      (interior (convexHull ℝ (range (v j)))))) : (∑i,triangleArea (v i)) ≤ regularArea (n+2) := by
  classical
  obtain ⟨a,b,c,ho,hm,cover⟩ := sides_covered hn v hc hp hd
  let good (i : Fin n) := ∃z,∀j,inside (v i j) (arcBeg a b c z) (arcEnd a b c z)
  have gr (i) := group_triangle ho (v i) (hp i) (cover i)
  by_cases hall : ∀i,good i
  · exact (grouped hn v ho hm hall hp hd).2
  push Not at hall
  obtain ⟨o,hbad⟩ := hall
  obtain ⟨e,eo⟩ := (gr o).resolve_left hbad
  have hT : triangleArea (v o)=tri a b c := by rw [eo,area_perm];rfl
  have just (i : Fin n) (hne : i≠o) : good i := by
    rcases gr i with h|⟨p,ep⟩
    · exact h
    · have H := hd hne
      change Disjoint (interior (convexHull ℝ (range (v i)))) (interior (convexHull ℝ (range (v o)))) at H
      rw [ep,eo,area_hull_perm,area_hull_perm] at H
      obtain ⟨z,hz⟩ := triangle_interior_nonempty (hp i)
      rw [ep,area_hull_perm] at hz
      exact False.elim ((Set.disjoint_left.mp H) hz hz)
  let s := (univ : Finset (Fin n)).erase o
  let f := s.equivFin.symm
  have card : s.card=n-1 := by simp [s]
  have sums : (∑i : Fin s.card, triangleArea (v (f i).val)) + triangleArea (v o) = ∑i,triangleArea (v i) := by
    rw [Equiv.sum_comp f (fun j : s => triangleArea (v j.val)),
      Finset.sum_coe_sort s (fun j => triangleArea (v j))]
    exact Finset.sum_erase_add univ _ (mem_univ o)
  rw [←sums]
  by_cases hs : 0 < s.card
  · have H := (grouped hs (fun i => v (f i).val) ho hm (fun i => just _ (mem_erase.mp (f i).property).1)
      (fun i => hp _) (fun i j hij => hd (fun h => hij (f.injective (Subtype.ext h))))).1
    rwa [hT,show n+2=s.card+3 by omega]
  · have emp : IsEmpty (Fin s.card) := ⟨fun i => by have := i.isLt;omega⟩
    rw [sum_of_isEmpty,zero_add,eo,area_perm,show n+2=3 by omega]
    exact central_regular ho

/-- Every packing whose vertices lie on the unit circle satisfies the sharp
upper bound of the source problem, without any chosen central face, ordering,
arc partition, or nondegeneracy hypothesis. -/
theorem boundary_packing {n : ℕ} (v : Fin n → Fin 3 → Point)
    (hc : ∀i j,‖v i j‖=1)
    (hd : Pairwise (fun i j => Disjoint (interior (convexHull ℝ (range (v i))))
      (interior (convexHull ℝ (range (v j)))))) : (∑i,triangleArea (v i)) ≤ regularArea (n+2) := by
  classical
  let s := univ.filter (fun i => triangleArea (v i)≠0)
  let e := s.equivFin.symm
  have hs (i : Fin s.card) : triangleArea (v (e i).val)≠0 := (mem_filter.mp (e i).property).2
  have sumE : (∑i : Fin s.card,triangleArea (v (e i).val))=∑i,triangleArea (v i) := by
    rw [Equiv.sum_comp e (fun j : s => triangleArea (v j.val)),Finset.sum_coe_sort s (fun j => triangleArea (v j))]
    exact sum_subset (subset_univ s) (fun i _ hi => by simpa [s] using hi)
  have hsN : s.card≤n := (card_le_univ s).trans_eq (Fintype.card_fin n)
  rw [←sumE]
  apply le_trans _ (regularArea_mono (n:=s.card+2) (by omega) (show s.card+2≤n+2 by omega))
  by_cases hp : 0 < s.card
  · exact positive_boundary_packing hp (fun i => v (e i).val) (fun i => hc _) hs
      (fun i j hij => hd (fun h => hij (e.injective (Subtype.ext h))))
  · have emp : IsEmpty (Fin s.card) := ⟨fun i => by have := i.isLt;omega⟩
    rw [sum_of_isEmpty,show s.card=0 by omega]
    norm_num [regularArea,Real.sin_pi]

end FelixDisk.Cap
end

-- CapTriangulated
section
namespace FelixDisk.Planar
open Finset Function Set OMA.S_mo_163893
noncomputable section
open scoped Classical
variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq F]
variable {n : ℕ} (d : Disk V E F (Fin (n+1))) (bd : Fin (n+1) → V)

/-- Sharp packing bound for an arbitrary marked family of faces of a
triangulated disk whose boundary vertices lie on the unit circle. -/
theorem triangulated_packing (bdinj : Injective bd) (cycle : ∀ i, d.outer i = (bd i,bd (succCyc i)))
    (border : ∀ i, neighbors d.ends (bd i) (bd (succCyc i))) (marked : Finset F)
    (w : V → V → ℝ) (hw : ∀ i, ∑ j, w i j = 1) (hn : ∀ i j, 0 ≤ w i j)
    (edges : ∀ i ∉ boundarySet bd, ∀ j, 0 < w i j → neighbors d.ends i j)
    (hc : ∀ i, ∃ b ∈ boundarySet bd, Relation.ReflTransGen (fun i j => 0 < w i j) i b)
    (z : V → Point) (hz : ∀ i ∉ boundarySet bd, z i = ∑ j, w i j • z j)
    (convexOrder : ∀ i j k : Fin (n+1), i≤j → j≤k → 0 ≤ twice (z (bd i)) (z (bd j)) (z (bd k)))
    (hor : ∀ f, 0 ≤ twice (z (d.a f)) (z (d.b f)) (z (d.c f)))
    (separate : Pairwise (fun f g => Disjoint (interior (convexHull ℝ (range (z ∘ d.corners f))))
      (interior (convexHull ℝ (range (z ∘ d.corners g))))))
    (hcircle : ∀ i, ‖z (bd i)‖=1) :
    (∑ f ∈ marked, triangleArea (z ∘ d.corners f)) ≤ FelixDisk.regularArea (marked.card+2) := by
  obtain ⟨q,hq,_,hdis,hbest⟩ := boundary_reduction d bd bdinj cycle border marked w hw hn edges hc z hz convexOrder hor separate
  apply hbest.trans
  let e := marked.equivFin.symm
  let v (i : Fin marked.card) := q ∘ d.corners (e i).val
  have hp (i j) : ‖v i j‖=1 := by
    obtain ⟨k,hk⟩ := hq (d.corners (e i).val j)
    change ‖q (d.corners (e i).val j)‖=1
    rw [hk,hcircle]
  have hd : Pairwise (fun i j => Disjoint (interior (convexHull ℝ (range (v i))))
      (interior (convexHull ℝ (range (v j))))) := fun i j hij =>
    hdis (fun he => hij (e.injective (Subtype.ext he)))
  have H := FelixDisk.Cap.boundary_packing v hp hd
  rw [show (∑i,triangleArea (v i)) = ∑f ∈ marked,triangleArea (q ∘ d.corners f) by
    rw [Equiv.sum_comp e (fun f : marked => triangleArea (q ∘ d.corners f.val)),
      Finset.sum_coe_sort marked (fun f => triangleArea (q ∘ d.corners f))]] at H
  exact H

end
end FelixDisk.Planar
end

-- PrepCloudBound
section
namespace FelixDisk.Subdivision
open Set Finset Geometry OMA.S_mo_163893
open scoped Classical
noncomputable section

theorem faceOrder_range {W : Finset Point} {K : SimplicialComplex ℝ Point} (gp : GeneralPosition W)
    (f : GeoFaces W K) : Set.range (fun j => (faceOrder gp f j:Point))=(f.val : Set Point) := by
  rw [←(faceOrder_spec gp f).1]
  ext x
  simp only [Set.mem_range,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨j,rfl⟩
    fin_cases j <;> simp
  · rintro (h|h|h)
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩
    · exact ⟨2,h.symm⟩

theorem cloud_marked_bound {N n : ℕ} (s : Finset (Fin N)) (v : Fin N → Fin 3 → Point) (hn : 3≤n+1)
    (hin : ∀i∈s,convexHull ℝ (range (v i)) ⊆ interior (regularHull (n+1)))
    {K : SimplicialComplex ℝ Point}
    (gp : GeneralPosition (vertexCloud s v (polygonCorners (n+1))))
    (hW : K.vertices=(vertexCloud s v (polygonCorners (n+1)):Set Point))
    (hmax : ∀u:Finset Point,u.Nonempty → u⊆vertexCloud s v (polygonCorners (n+1)) → Independent u →
      (∀f∈K.faces,Fits u f) → u∈K.faces)
    (marked : Finset (GeoFaces (vertexCloud s v (polygonCorners (n+1))) K)) :
    (∑ f∈marked,triangleArea (fun j => (faceOrder gp f j:Point))) ≤ regularArea (marked.card+2) := by
  let W := vertexCloud s v (polygonCorners (n+1))
  have hcorner (j : Fin (n+1)) : regularVertex (n+1) j∈W := by
    dsimp only [W];rw [vertexCloud_eq]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  let bd (j : Fin (n+1)) : ↥W := ⟨regularVertex (n+1) j,hcorner j⟩
  have bi : Function.Injective bd := fun _ _ h => regularVertex_inj hn (congrArg Subtype.val h)
  let outer (j : Fin (n+1)) := (bd j,bd (Planar.succCyc j))
  have oi : Function.Injective outer := fun _ _ h => bi (congrArg Prod.fst h)
  have one (j : Fin (n+1)) : (outer j).1≠(outer j).2 := by
    intro h; have e := congrArg Fin.val (bi h)
    change j.val = (Planar.succCyc j).val at e
    unfold Planar.succCyc at e
    split at e <;> simp only [Fin.val_zero] at e <;> omega
  have rim (u v' : ↥W) (hne : u≠v') :
      (¬∃x∈W,0<Ray.side u v' x) ↔ ∃j,(outer j).swap=(u,v') := by
    rw [regular_cloud_support s v hin u u.prop v' v'.prop (fun h => hne (Subtype.ext h))]
    constructor
    · rintro ⟨j,hu,hv⟩
      exact ⟨j,Prod.ext (Subtype.ext hu.symm) (Subtype.ext hv.symm)⟩
    · rintro ⟨j,he⟩
      exact ⟨j,(congrArg (fun p : ↥W × ↥W => p.1.val) he).symm,
        (congrArg (fun p : ↥W × ↥W => p.2.val) he).symm⟩
  obtain ⟨d,hed,hou,ha,hb,hc⟩ := exists_oriented_disk ⟨_,hcorner 0⟩ gp hW hmax outer oi one rim
  have cyc (j) : d.outer j=(bd j,bd (Planar.succCyc j)) := by rw [hou]
  have ed (j) : Planar.neighbors d.ends (bd j) (bd (Planar.succCyc j)) := by
    rw [hed,neighbors_cellEnds_iff]
    refine ⟨one j,?_⟩
    have he := exposed_edge hW gp hmax (bd (Planar.succCyc j)).prop (bd j).prop
      (fun h => (one j).symm (Subtype.ext h)) ((rim _ _ (one j).symm).2 ⟨j,rfl⟩)
    rwa [Finset.pair_comm]
  have inside (u : ↥W) (hu : u∉Planar.boundarySet bd) : u.val∈interior (convexHull ℝ (W:Set Point)) := by
    apply cloud_vertex_interior s v hin u u.prop
    intro hb
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hb
    apply hu
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,Subtype.ext hj⟩
  have visible (i : ↥W) (_ : i∉Planar.boundarySet bd) (L : Point →L[ℝ] ℝ)
      (hx : ∃p : ↥W, L (i:Point)<L (p:Point)) :
      ∃j : ↥W, Planar.neighbors d.ends i j ∧ L (i:Point)<L (j:Point) := by
    obtain ⟨p,hp⟩ := hx
    obtain ⟨q,hq,hf,hl⟩ := Ear.improving_neighbor hW gp hmax L.toLinearMap i.prop ⟨p,p.prop,hp⟩
    refine ⟨⟨q,hq⟩,?_,hl⟩
    rw [hed,neighbors_cellEnds_iff]
    exact ⟨fun he => hl.ne (congrArg (fun j : ↥W => L (j:Point)) he),hf⟩
  obtain ⟨w,hsum,hpos,wadj,hreach,havg⟩ := forest_weights (Planar.boundarySet bd)
    (Planar.neighbors d.ends) inside visible
  have ho (i j k : Fin (n+1)) (hij:i≤j) (hjk:j≤k) : 0≤Planar.twice (bd i) (bd j) (bd k) := by
    rcases hij.eq_or_lt with h|h
    · subst j; simp [Planar.twice]
    rcases hjk.eq_or_lt with hh|hh
    · subst k; simp [Planar.twice,mul_comm]
    exact (regular_ordered (Or.inl ⟨h,hh⟩ : cyclicLt i j k)).le
  have hf (f) : 0≤Planar.twice (d.a f:Point) (d.b f:Point) (d.c f:Point) := by
    rw [ha,hb,hc];exact (faceOrder_spec gp f).2.le
  have corners (f) : (fun y : ↥W => (y:Point)) ∘ d.corners f = fun j => (faceOrder gp f j:Point) := by
    funext j
    fin_cases j <;> simp [Planar.Disk.corners,ha,hb,hc]
  have sep : Pairwise (fun f g => Disjoint
      (interior (convexHull ℝ (range ((fun y : ↥W => (y:Point)) ∘ d.corners f))))
      (interior (convexHull ℝ (range ((fun y : ↥W => (y:Point)) ∘ d.corners g))))) := by
    intro f g hne
    rw [corners,corners,faceOrder_range,faceOrder_range]
    exact triangular_faces_disjoint (mem_cells.mp f.prop).2.1 (mem_cells.mp g.prop).2.1
      (mem_cells.mp f.prop).2.2 (mem_cells.mp g.prop).2.2 (fun h => hne (Subtype.ext h))
  have H := Planar.triangulated_packing d bd bi cyc ed marked w hsum hpos wadj hreach
    (fun i => (i:Point)) havg ho hf sep (fun i => norm_regularVertex i)
  simpa only [corners] using H

end
end FelixDisk.Subdivision
end

-- RegMarked
section
open Set Finset Geometry OMA.S_mo_163893
namespace FelixDisk.Subdivision
open scoped Classical
noncomputable section

private theorem pos_vertices_injective {v : Fin 3 → Point} (h : 0 < triangleArea v) :
    Function.Injective v := by
  have hp : Ray.side (v 0) (v 1) (v 2) ≠ 0 := by
    intro hz
    change 0 < |Ray.side (v 0) (v 1) (v 2)|/2 at h
    simp [hz] at h
  have h01 : v 0 ≠ v 1 := by intro he; simp [he,Ray.side] at hp
  have h02 : v 0 ≠ v 2 := by intro he; simp [he,Ray.side] at hp
  have h12 : v 1 ≠ v 2 := by intro he; simp [he,Ray.side,mul_comm] at hp
  intro i j eq
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

private theorem verts_three (u : Fin 3 → Point) :
    triangleVerts u = {u 0,u 1,u 2} := by
  ext y
  simp [triangleVerts, Fin.exists_fin_succ,eq_comm]

private theorem same_area_of_range {u v : Fin 3 → Point} (hu : Function.Injective u)
    (he : Set.range u ⊆ Set.range v) : triangleArea u = triangleArea v := by
  have hh (j : Fin 3) : ∃ k, v k = u j := he (mem_range_self j)
  choose t ht using hh
  have hti : Function.Injective t := by
    intro a b h
    exact hu ((ht a).symm.trans ((congrArg v h).trans (ht b)))
  let e := Equiv.ofBijective t ⟨hti,Finite.surjective_of_injective hti⟩
  have eq : u = v ∘ e := funext (fun j => (ht j).symm)
  rw [eq,Cap.area_perm]

theorem mark_packing_faces {N : ℕ} {W : Finset Point} {K : SimplicialComplex ℝ Point}
    (gp : GeneralPosition W) (hvtx : K.vertices=(W:Set Point))
    (s : Finset (Fin N)) (w : Fin N → Fin 3 → Point) (hp : ∀ i∈s, 0<triangleArea (w i))
    (hm : ∀ i∈s, triangleVerts (w i)∈K.faces)
    (hd : ∀ i∈s, ∀ j∈s, i≠j → Disjoint (convexHull ℝ (range (w i))) (convexHull ℝ (range (w j)))) :
    ∃ marked : Finset (GeoFaces W K), marked.card = s.card ∧
      (∑ f ∈ marked, triangleArea (fun j => (faceOrder gp f j : Point))) = ∑ i ∈ s, triangleArea (w i) := by
  let mark (i : ↥s) : GeoFaces W K := ⟨triangleVerts (w i), mem_cells.mpr ⟨by
    intro p h
    rw [← Finset.mem_coe, ←hvtx]
    rw [K.vertices_eq]
    exact Set.mem_iUnion₂.mpr ⟨_,hm i i.prop,h⟩, hm i i.prop, by
      simp [triangleVerts,Finset.card_image_of_injective _ (pos_vertices_injective (hp i i.prop))]⟩⟩
  have mi : Function.Injective mark := by
    intro i j hij
    by_contra h
    have hne : i.val≠j.val := fun h' => h (Subtype.ext h')
    have he : triangleVerts (w i)=triangleVerts (w j) := congrArg Subtype.val hij
    have e : Set.range (w i)=Set.range (w j) := by simpa using congrArg (fun s:Finset Point => (s:Set Point)) he
    have dis := hd i i.prop j j.prop hne
    rw [e,disjoint_self] at dis
    have mem := subset_convexHull ℝ _ (mem_range_self (f:=w j) 0)
    simp [dis] at mem
  refine ⟨univ.image mark, by simp [Finset.card_image_of_injective _ mi], ?_⟩
  rw [Finset.sum_image (fun _ _ _ _ h => mi h), ← Finset.sum_attach s (fun i => triangleArea (w i))]
  apply Finset.sum_congr rfl
  intro i _
  apply same_area_of_range (Subtype.val_injective.comp (faceOrder_inj gp (mark i)))
  rw [←coe_triangleVerts, ←coe_triangleVerts, verts_three]
  simp only [Function.comp_apply]
  rw [(faceOrder_spec gp (mark i)).1]

end
end FelixDisk.Subdivision
end

-- Fan
section
open Set Real
open OMA.S_mo_163893

namespace FelixDisk

noncomputable def circle (s : ℝ) : Point := !₂[cos (2*s), sin (2*s)]

private theorem norm_circle (s : ℝ) : ‖circle s‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [circle, Fin.sum_univ_two, sq_abs, Real.cos_sq_add_sin_sq]

noncomputable def step (N : ℕ) : ℝ := π / (N+2)
noncomputable def angle (N j : ℕ) : ℝ := (j:ℝ) * step N
noncomputable def cell (N j : ℕ) : Fin 3 → Point :=
  ![circle 0, circle (angle N (j+1)), circle (angle N (j+2))]

private theorem step_pos (N : ℕ) : 0 < step N := by
  unfold step
  positivity

private theorem angle_succ (N j : ℕ) : angle N (j+1) = angle N j + step N := by
  simp [angle, add_mul]

private theorem angle_le_pi (N j : ℕ) (h : j ≤ N+2) : angle N j ≤ π := by
  have hd : (0:ℝ) < N+2 := by positivity
  unfold angle step
  rw [← mul_div_assoc, div_le_iff₀ hd]
  have h' : (j:ℝ) ≤ N+2 := by exact_mod_cast h
  nlinarith [mul_le_mul_of_nonneg_right h' Real.pi_pos.le]

private theorem determinant (s t : ℝ) :
    (cos (2*s)-1)*sin (2*t) - sin (2*s)*(cos (2*t)-1) =
    4*sin s*sin t*sin (t-s) := by
  simp only [cos_two_mul, sin_two_mul, sin_sub]
  linear_combination (4*cos t*sin t)*(sin_sq_add_cos_sq s) - (4*cos s*sin s)*(sin_sq_add_cos_sq t)

private theorem determinant_area (s t : ℝ) :
    (cos (2*s)-1)*sin (2*t) - sin (2*s)*(cos (2*t)-1) =
    sin (2*(t-s)) + sin (2*s) - sin (2*t) := by
  rw [mul_sub 2 t s, sin_sub]
  ring

private theorem cell_area (N j : ℕ) (hj : j < N) :
    triangleArea (cell N j) =
      (sin (2*step N) + sin (2*angle N (j+1)) - sin (2*angle N (j+2))) / 2 := by
  let s := angle N (j+1)
  let t := angle N (j+2)
  have hts : t-s = step N := by
    dsimp only [t, s]
    rw [show j+2 = (j+1)+1 by omega, angle_succ]
    ring
  have hsa : 0 ≤ s := mul_nonneg (Nat.cast_nonneg _) (step_pos _).le
  have hta : 0 ≤ t := mul_nonneg (Nat.cast_nonneg _) (step_pos _).le
  have hstep : step N ≤ π := by simpa [angle] using angle_le_pi N 1 (by omega)
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hsa (angle_le_pi N (j+1) (by omega))
  have ht := Real.sin_nonneg_of_nonneg_of_le_pi hta (angle_le_pi N (j+2) (by omega))
  have hd := Real.sin_nonneg_of_nonneg_of_le_pi (step_pos N).le hstep
  change |(cos (2*s) - cos (2*0)) * (sin (2*t) - sin (2*0)) -
      (sin (2*s) - sin (2*0)) * (cos (2*t) - cos (2*0))|/2 = _
  simp only [mul_zero, sin_zero, cos_zero, sub_zero]
  rw [abs_of_nonneg (by rw [determinant, hts]; positivity), determinant_area, hts]


private theorem telescope (h : ℕ → ℝ) (b : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (b + h (i+1) - h (i+2))/2) =
    ((n:ℝ)*b + h 1 - h (n+1))/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

theorem fan_area (N : ℕ) :
    (∑ i : Fin N, triangleArea (cell N i)) =
      ((N:ℝ)+2)/2 * sin (2*π / ((N:ℝ)+2)) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => triangleArea (cell N j))]
  rw [Finset.sum_congr rfl (fun i hi => cell_area N i (Finset.mem_range.mp hi))]
  rw [telescope (fun j => sin (2*angle N j))]
  have h1 : angle N 1 = step N := by simp [angle]
  have hlast : angle N (N+1) = π - step N := by
    unfold angle step
    push_cast
    field_simp
    ring
  rw [h1, hlast, mul_sub, sin_sub, Real.sin_two_pi, Real.cos_two_pi]
  unfold step
  rw [← mul_div_assoc]
  ring

private noncomputable def proj (a : ℝ) (p : Point) : ℝ := cos a*p 0 + sin a*p 1

private theorem proj_circle (a s : ℝ) :
    proj a (circle s) - cos a = -2 * sin s * sin (s-a) := by
  change cos a * cos (2*s) + sin a * sin (2*s) - cos a = _
  simp only [cos_two_mul, sin_two_mul, sin_sub]
  linear_combination 2*cos a*(sin_sq_add_cos_sq s)

private theorem proj_linear (a : ℝ) : IsLinearMap ℝ (proj a) := by
  constructor
  · intro x y
    change cos a * (x 0+y 0) + sin a * (x 1+y 1) = _
    unfold proj
    ring
  · intro k x
    change cos a * (k*x 0) + sin a * (k*x 1) = k * _
    unfold proj
    ring

private theorem angle_mono (N : ℕ) : Monotone (angle N) := by
  intro i j hij
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (step_pos _).le

private theorem proj_before {s a : ℝ} (h0 : 0 ≤ s) (hsa : s ≤ a) (ha : a ≤ π) :
    cos a ≤ proj a (circle s) := by
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi h0 (hsa.trans ha)
  have h := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hsa) (show a-s ≤ π by linarith)
  rw [← sub_nonneg, proj_circle, show s-a = -(a-s) by ring, Real.sin_neg]
  nlinarith [mul_nonneg hs h]

private theorem proj_after {s a : ℝ} (h0 : 0 ≤ a) (has : a ≤ s) (hs : s ≤ π) :
    proj a (circle s) ≤ cos a := by
  have h := Real.sin_nonneg_of_nonneg_of_le_pi (h0.trans has) hs
  have h' := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr has) (show s-a ≤ π by linarith)
  rw [← sub_nonpos, proj_circle]
  nlinarith [mul_nonneg h h']

private theorem hull_separate {a : ℝ} {S T : Set Point}
    (hS : S ⊆ {p | cos a ≤ proj a p}) (hT : T ⊆ {p | proj a p ≤ cos a}) :
    Disjoint (interior (convexHull ℝ S)) (interior (convexHull ℝ T)) := by
  have HS := convexHull_min hS (convex_halfSpace_ge (proj_linear a) (cos a))
  have HT := convexHull_min hT (convex_halfSpace_le (proj_linear a) (cos a))
  rw [Set.disjoint_left]
  intro p hp hq
  have hge : cos a ≤ proj a p := HS (interior_subset hp)
  obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hq)
  let v := circle (a/2)
  have hv : ‖v‖ = 1 := norm_circle _
  have ha : proj a v = 1 := by
    change cos a * cos (2*(a/2)) + sin a * sin (2*(a/2)) = _
    rw [show 2*(a/2)=a by ring]
    nlinarith [Real.sin_sq_add_cos_sq a]
  have hb : p + (r/2) • v ∈ Metric.ball p r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hv,
      Real.norm_eq_abs, abs_of_pos (by positivity), mul_one]
    linarith
  have hl : proj a (p + (r/2) • v) ≤ cos a := HT (hB hb)
  rw [(proj_linear a).map_add, (proj_linear a).map_smul, ha, smul_eq_mul, mul_one] at hl
  linarith


private theorem disjoint_ordered (N i j : ℕ) (hij : i<j) (hj : j<N) :
    Disjoint (interior (convexHull ℝ (Set.range (cell N i))))
      (interior (convexHull ℝ (Set.range (cell N j)))) := by
  let a := angle N (i+2)
  have h0 : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) (step_pos _).le
  have ha : a ≤ π := angle_le_pi _ _ (by omega)
  have hbase : proj a (circle 0) = cos a := by
    apply sub_eq_zero.mp
    simpa using proj_circle a 0
  apply hull_separate (a := a)
  · rintro x ⟨k, rfl⟩
    fin_cases k
    · exact hbase.ge
    · exact proj_before (mul_nonneg (Nat.cast_nonneg _) (step_pos _).le)
        (angle_mono _ (show i+1 ≤ i+2 by omega)) ha
    · exact proj_before h0 le_rfl ha
  · rintro x ⟨k, rfl⟩
    fin_cases k
    · exact hbase.le
    · exact proj_after h0 (angle_mono _ (show i+2 ≤ j+1 by omega))
        (angle_le_pi N _ (by omega))
    · exact proj_after h0 (angle_mono _ (show i+2 ≤ j+2 by omega))
        (angle_le_pi N _ (by omega))

/-- The regular inscribed polygon, triangulated from one of its vertices, attains
the proposed area in the original Euclidean packing problem. -/
theorem regular_fan_mem (N : ℕ) :
    ((N:ℝ)+2)/2 * Real.sin (2*Real.pi / ((N:ℝ)+2)) ∈ packingAreas N := by
  refine ⟨fun i => cell N i.val, ?_, ?_, (fan_area N).symm⟩
  · intro i j
    fin_cases j <;> exact (norm_circle _).le
  · intro i j h
    rcases lt_or_gt_of_ne h with hij | hji
    · exact disjoint_ordered N i j hij j.isLt
    · exact (disjoint_ordered N j i hji i.isLt).symm

end FelixDisk
end

-- RegLimit
section
namespace FelixDisk.Subdivision
open Set Filter Topology OMA.S_mo_163893

theorem packing_limit {A B : ℝ}
    (hb : ∀ t : ℝ, 0<t → t<1 → ∀ ε : ℝ, 0<ε → t^2*A-ε ≤ B) : A ≤ B := by
  have bound (t : ℝ) (h0 : 0<t) (h1 : t<1) : t^2*A ≤ B := by
    by_contra! hh
    have m := hb t h0 h1 ((t^2*A-B)/2) (by linarith)
    linarith
  have hlim : Tendsto (fun t : ℝ => t^2*A) (𝓝[<] (1:ℝ)) (𝓝 (1^2*A)) :=
    ((continuousAt_id.pow 2).mul continuousAt_const).continuousWithinAt
  have hpos : ∀ᶠ t : ℝ in 𝓝[<] (1:ℝ), 0<t := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num))
  have hend : ∀ᶠ t : ℝ in 𝓝[<] (1:ℝ), t<1 := self_mem_nhdsWithin
  simpa using le_of_tendsto hlim ((hpos.and hend).mono fun x hx => bound x hx.1 hx.2)

theorem full_packing_of_bound (h : ∀ N, ∀ a ∈ packingAreas N, a ≤ regularArea (N+2)) :
    type_of% @OMA.S_mo_163893.main := by
  intro N _
  refine ⟨regular_fan_mem N, fun a ha => ?_⟩
  simpa [regularArea] using h N a ha

end FelixDisk.Subdivision
end

-- RegComplete
section
namespace FelixDisk.Subdivision
open Set Finset Geometry OMA.S_mo_163893

theorem complete_packing : type_of% @OMA.S_mo_163893.main := by
  classical
  apply full_packing_of_bound
  intro N A hA
  apply packing_limit
  intro t ht ht1 ε hε
  obtain ⟨n,s,w,K,hn,_,gp,hm,_,hW,hmax,hd,ha⟩ := prepared_complex_gp hA ht ht1 hε
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨marked, hc, harea⟩ := mark_packing_faces gp hW s w
      (fun i hi => (hm i hi).1) (fun i hi => (hm i hi).2.1) hd
    have bound := cloud_marked_bound s w hn (fun i hi => (hm i hi).2.2) gp hW hmax marked
    rw [harea,hc] at bound
    have hsize : s.card ≤ N := by simpa using (Finset.card_le_univ s)
    exact ha.trans (bound.trans (regularArea_mono (by omega) (by omega)))

end FelixDisk.Subdivision
end

theorem OMA.solution : type_of% @OMA.S_mo_163893.main := FelixDisk.Subdivision.complete_packing
