import OMAStatements.S_mo_147322

open Set MeasureTheory
open scoped InnerProductSpace

namespace OMA.S_mo_147322

private abbrev v3 (x y z : ℝ) : E := WithLp.toLp 2 ![x,y,z]
private def box (h : Fin 3 → ℝ) : Set E :=
  PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ) ⁻¹' univ.pi (fun i => Icc (-h i) (h i))

private lemma box_compact (h : Fin 3 → ℝ) : IsCompact (box h) :=
  (Homeomorph.isCompact_preimage _).2 (isCompact_univ_pi fun _ => isCompact_Icc)

private lemma box_convex (h : Fin 3 → ℝ) : Convex ℝ (box h) :=
  (convex_pi (fun _ _ => convex_Icc _ _)).linear_preimage
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toLinearMap

private lemma box_interior (h : Fin 3 → ℝ) (x : E) :
    x ∈ interior (box h) ↔ ∀ i, |x i| < h i := by
  rw [box, ← Homeomorph.preimage_interior, interior_pi_set (Set.toFinite _)]
  simp [abs_lt, interior_Icc, PiLp.homeomorph]

private lemma box_frontier (a b c : ℝ) (x : E) :
    x ∈ frontier (box ![a,b,c]) ↔
      (|x 0| ≤ a ∧ |x 1| ≤ b ∧ |x 2| ≤ c) ∧
      ¬ (|x 0| < a ∧ |x 1| < b ∧ |x 2| < c) := by
  rw [frontier, (box_compact _).isClosed.closure_eq, mem_sdiff, box_interior]
  have hx : x ∈ box ![a,b,c] ↔ ∀ i, |x i| ≤ ![a,b,c] i := by
    simp [box, abs_le, PiLp.homeomorph, Pi.le_def, forall_and]
  rw [hx]
  simp [Fin.forall_fin_succ]

private abbrev frame (y z s t : ℝ) : E := v3 s (-z*t) (y*t)
private abbrev normal (y z : ℝ) : E := v3 0 y z

private lemma inner_normal (y z : ℝ) (p : E) :
    ⟪normal y z,p⟫_ℝ = y * p 1 + z * p 2 := by
  simp [PiLp.inner_apply, normal, v3, Fin.sum_univ_succ, RCLike.inner_apply]
  ring

private lemma normal_unit {y z : ℝ} (hu : y^2+z^2=1) : ‖normal y z‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs, hu]

private lemma vertical_isometry {y z : ℝ} (hu : y^2+z^2=1) (s : ℝ) :
    Isometry (frame y z s) := by
  apply Isometry.of_dist_eq
  intro t w
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_succ, Real.dist_eq, sq_abs]
  have he : (-z*t - -z*w)^2 + (y*t - y*w)^2 = (t-w)^2 := by
    linear_combination (t-w)^2 * hu
  rw [← Real.sqrt_sq_eq_abs (t-w)]
  congr 1
  linarith

private lemma horizontal_isometry (y z t : ℝ) :
    Isometry (fun s => frame y z s t) := by
  apply Isometry.of_dist_eq
  intro s r
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_succ, Real.dist_eq, sq_abs, Real.sqrt_sq_eq_abs]

private lemma frame_injective {y z s t r w : ℝ} (hy : 0<y)
    (h : frame y z s t = frame y z r w) : s=r ∧ t=w := by
  have h0 := congrArg (fun v : E => v 0) h
  have h2 := congrArg (fun v : E => v 2) h
  change s=r at h0
  change y*t=y*w at h2
  exact ⟨h0, (mul_right_inj' hy.ne').mp h2⟩

private lemma frame_frontier {a b c y z : ℝ}
    (hy : 0 < y) (hz : 0 < z) (hzy : z<y) (hc : 0<c) (hcb : c≤b) (s t : ℝ) :
    frame y z s t ∈ frontier (box ![a,b,c]) ↔
      (|s|≤a ∧ |t|≤c/y) ∧ (|s|=a ∨ |t|=c/y) := by
  rw [box_frontier]
  change (|s|≤a ∧ |(-z)*t|≤b ∧ |y*t|≤c) ∧ ¬ (|s|<a ∧ |(-z)*t|<b ∧ |y*t|<c) ↔ _
  simp only [abs_mul, abs_neg, abs_of_pos hz, abs_of_pos hy, le_div_iff₀ hy, eq_div_iff hy.ne']
  have hless (h : y*|t|≤c) : z*|t|<b := by
    rcases eq_or_lt_of_le (abs_nonneg t) with he | ht
    · rw [← he]; linarith
    · have := mul_lt_mul_of_pos_right hzy ht
      linarith
  constructor
  · rintro ⟨⟨hs, _, ht⟩, hn⟩
    have hb := hless ht
    constructor
    · exact ⟨hs, by linarith⟩
    · by_cases hs' : |s|=a
      · exact Or.inl hs'
      · right
        have : ¬ y*|t|<c := fun h => hn ⟨lt_of_le_of_ne hs hs',hb,h⟩
        linarith
  · rintro ⟨⟨hs, ht⟩, h⟩
    have ht' : y*|t|≤c := by linarith
    refine ⟨⟨hs,(hless ht').le,ht'⟩, ?_⟩
    rintro ⟨hs',_,ht''⟩
    rcases h with h|h <;> linarith


private abbrev ve (y z s w : ℝ) : Set E := frame y z s '' Icc (-w) w
private abbrev he (y z t a : ℝ) : Set E := (fun s => frame y z s t) '' Ioo (-a) a

private lemma section_frame {a b c y z : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hcb : c ≤ b)
    (hy : 0 < y) (hz : 0 < z) (hzy : z < y) :
    frontier (box ![a,b,c]) ∩ {p | ⟪normal y z,p⟫_ℝ = 0} =
      ve y z (-a) (c/y) ∪ ve y z a (c/y) ∪
      he y z (-(c/y)) a ∪ he y z (c/y) a := by
  ext p
  constructor
  · rintro ⟨hp, hplane⟩
    change ⟪normal y z, p⟫_ℝ = 0 at hplane
    rw [inner_normal] at hplane
    let t := p 2 / y
    have hrep : frame y z (p 0) t = p := by
      ext i
      fin_cases i
      · rfl
      · change -z*(p 2/y)=p 1
        field_simp
        linarith
      · change y*(p 2/y)=p 2
        field_simp
    rw [← hrep] at hp
    obtain ⟨⟨hs,ht⟩,hb⟩ := (frame_frontier hy hz hzy hc hcb _ _).mp hp
    by_cases hh : |p 0|=a
    · have ht' := abs_le.mp ht
      rcases (abs_eq ha.le).mp hh with hr | hr
      · left; left; right; exact ⟨t, ht', hr ▸ hrep⟩
      · left; left; left; exact ⟨t, ht', hr ▸ hrep⟩
    · have hs' := abs_lt.mp (lt_of_le_of_ne hs hh)
      rcases (abs_eq (div_pos hc hy).le).mp (hb.resolve_left hh) with hr|hr
      · right; exact ⟨p 0, hs', hr ▸ hrep⟩
      · left; right; exact ⟨p 0, hs', hr ▸ hrep⟩
  · have edge (s t : ℝ) (hs : |s|≤a) (ht : |t|≤c/y)
        (hb : |s|=a ∨ |t|=c/y) :
        frame y z s t ∈ frontier (box ![a,b,c]) ∩ {p | ⟪normal y z,p⟫_ℝ = 0} := by
      refine ⟨(frame_frontier hy hz hzy hc hcb _ _).2 ⟨⟨hs,ht⟩,hb⟩,?_⟩
      change ⟪normal y z, frame y z s t⟫_ℝ = 0
      rw [inner_normal]
      change y*(-z*t)+z*(y*t)=0
      ring
    have hw := (div_pos hc hy).le
    rintro (((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩)
    · apply edge <;> simp_all [abs_le.mpr ht, abs_of_nonneg ha.le]
    · apply edge <;> simp_all [abs_le.mpr ht, abs_of_nonneg ha.le]
    · apply edge <;> simp_all [(abs_lt.mpr hs).le, abs_of_nonneg hw]
    · apply edge <;> simp_all [(abs_lt.mpr hs).le, abs_of_nonneg hw]

private lemma perimeter_box {a b c y z : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hcb : c ≤ b)
    (hy : 0 < y) (hz : 0 < z) (hzy : z < y) (hu : y^2+z^2=1) :
    perimeter (box ![a,b,c]) (normal y z) = 4*(a+c/y) := by
  rw [perimeter, section_frame ha hc hcb hy hz hzy]
  let w := c/y
  have hw : 0<w := div_pos hc hy
  have vv : Disjoint (ve y z (-a) w) (ve y z a w) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨t,_,rfl⟩ ⟨v,_,eq⟩
    have := (frame_injective hy eq).1
    linarith
  have hh : Disjoint (he y z (-w) a) (he y z w a) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨s,_,rfl⟩ ⟨r,_,eq⟩
    have := (frame_injective hy eq).2
    linarith
  have vh (s t : ℝ) (hs : s = -a ∨ s=a) :
      Disjoint (ve y z s w) (he y z t a) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨v,_,rfl⟩ ⟨r,⟨hr,hr'⟩,eq⟩
    have := (frame_injective hy eq).1
    rcases hs with hs|hs <;> linarith
  have vm (s : ℝ) : MeasurableSet (ve y z s w) :=
    ((vertical_isometry hu s).isClosedEmbedding.measurableEmbedding.measurableSet_image).2
      measurableSet_Icc
  have hm (t : ℝ) : MeasurableSet (he y z t a) :=
    ((horizontal_isometry y z t).isClosedEmbedding.measurableEmbedding.measurableSet_image).2
      measurableSet_Ioo
  have vl (s : ℝ) : Measure.hausdorffMeasure 1 (ve y z s w) = ENNReal.ofReal (2*w) := by
    rw [ve, (vertical_isometry hu s).hausdorffMeasure_image (Or.inl (by norm_num)),
      hausdorffMeasure_real, Real.volume_Icc]; congr 1; ring
  have hl (t : ℝ) : Measure.hausdorffMeasure 1 (he y z t a) = ENNReal.ofReal (2*a) := by
    rw [he, (horizontal_isometry y z t).hausdorffMeasure_image (Or.inl (by norm_num)),
      hausdorffMeasure_real, Real.volume_Ioo]; congr 1; ring
  have d (t : ℝ) : Disjoint (ve y z (-a) w ∪ ve y z a w) (he y z t a) :=
    disjoint_union_left.mpr ⟨vh _ _ (Or.inl rfl), vh _ _ (Or.inr rfl)⟩
  change (Measure.hausdorffMeasure 1
    (ve y z (-a) w ∪ ve y z a w ∪ he y z (-w) a ∪ he y z w a)).toReal = _
  rw [measure_union (disjoint_union_left.mpr ⟨d _,hh⟩) (hm _), measure_union (d _) (hm _),
    measure_union vv (vm _), vl, vl, hl, hl]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  dsimp [w]
  ring
private lemma radial_ray {K : Set E} {u : E} {r : ℝ} (hu : ‖u‖=1) (hr : 0<r) :
    r • u ∈ radialBody K ↔ r ≤ perimeter K u := by
  have hn : u ≠ 0 := by intro heq; simp [heq] at hu
  have hp : perimeter K (r • u) = perimeter K u := by
    unfold perimeter
    congr 3
    ext p
    simp [inner_smul_left, hr.ne']
  simp [radialBody, hn, hr.ne', norm_smul, Real.norm_eq_abs,
    abs_of_pos hr, hu, hp]


/-- All rectangular boxes fail, even if the marked point is their center.
Permuting the axes puts the three positive half-side lengths in this order. -/
theorem box_not_convex {a b c : ℝ} (ha : 0<a) (hac : a≤c) (hcb : c≤b) :
    ¬ Convex ℝ (radialBody (box ![a,b,c])) := by
  let A := normal (55/73) (48/73)
  let B := normal (21/29) (20/29)
  let C := normal (120/169) (119/169)
  let u : ℝ := 7227/22765
  let v : ℝ := 15548/22765
  let R : ℝ := 4*(a+c/(55/73))
  let S : ℝ := 4*(a+c/(21/29))
  let T : ℝ := 4*(a+c/(120/169))
  have hu : 0<u := by norm_num [u]
  have hv : 0<v := by norm_num [v]
  have hc := lt_of_lt_of_le ha hac
  have hR : 0<R := by dsimp [R]; positivity
  have hT : 0<T := by dsimp [T]; positivity
  have hA : ‖A‖=1 := normal_unit (by norm_num)
  have hB : ‖B‖=1 := normal_unit (by norm_num)
  have hC : ‖C‖=1 := normal_unit (by norm_num)
  have pA : perimeter (box ![a,b,c]) A = R :=
    perimeter_box ha hc hcb (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have pB : perimeter (box ![a,b,c]) B = S :=
    perimeter_box ha hc hcb (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have pC : perimeter (box ![a,b,c]) C = T :=
    perimeter_box ha hc hcb (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have eB : B = u • A + v • C := by
    ext i
    fin_cases i <;> norm_num [A,B,C,u,v,normal,v3]
  let D := u*T+v*R
  have hD : 0<D := by dsimp [D]; positivity
  have hsep : S*D < R*T := by
    have hpos := mul_pos ha (show 0 < 16047*c-15400*a by linarith)
    dsimp [S,D,R,T,u,v]
    nlinarith
  intro hconv
  have hleft := (radial_ray hA hR).2 pA.ge
  have hright := (radial_ray hC hT).2 pC.ge
  have hsum : u*T/D+v*R/D=1 := by rw [← add_div]; exact div_self hD.ne'
  have hmem := hconv hleft hright (div_nonneg (mul_nonneg hu.le hT.le) hD.le)
    (div_nonneg (mul_nonneg hv.le hR.le) hD.le) hsum
  have heq : (u*T/D) • (R • A) + (v*R/D) • (T • C) = (R*T/D) • B := by
    rw [eB, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 2 <;> ring
  rw [heq] at hmem
  have hupper := (radial_ray hB (div_pos (mul_pos hR hT) hD)).mp hmem
  rw [pB, div_le_iff₀ hD] at hupper
  exact (not_lt_of_ge hupper) hsep

/-- The profile of section perimeters of a ball with radius R and center
(d,0,0), after division by the common factor 2π. -/
def ballProfile (R d : ℝ) : Set E :=
  {x | (‖x‖^2 - R^2/2)^2 + (d*x 0)^2  ≤  (R^2/2)^2}

theorem ballProfile_ray {R d r : ℝ} {u : E} (hu : ‖u‖=1) (hr : 0<r) :
    r • u ∈ ballProfile R d ↔ r^2  ≤  R^2 - (d*u 0)^2 := by
  change (‖r • u‖^2-R^2/2)^2 + (d*(r*u 0))^2  ≤  (R^2/2)^2 ↔ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hu, mul_one]
  calc
    _ ↔ r^2*r^2 ≤ r^2*(R^2-(d*u 0)^2) := by constructor <;> intro h <;> nlinarith only [h]
    _ ↔ _ := mul_le_mul_iff_right₀ (sq_pos_of_pos hr)

private lemma ballProfile_convex {R d : ℝ} (hd : 2*d^2 ≤ R^2) :
    Convex ℝ (ballProfile R d) := by
  let m := R^2/2
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hd' : d^2 ≤ m := by dsimp [m]; linarith
  have hn : ConvexOn ℝ (univ : Set E) (fun x => ‖x‖^2) :=
    (convexOn_norm convex_univ).pow (fun {_} _ => norm_nonneg _) 2
  have hmconv : ConvexOn ℝ (univ : Set E) (fun x => ‖x‖^2-m) :=
    hn.sub (concaveOn_const m convex_univ)
  have hmpos : ConvexOn ℝ (univ : Set E) (fun x => max (‖x‖^2-m) 0) :=
    hmconv.sup (convexOn_const 0 convex_univ)
  have hmax : ConvexOn ℝ (univ : Set E) (fun x => (max (‖x‖^2-m) 0)^2) :=
    hmpos.pow (fun {_} _ => le_max_right _ _) 2
  let L : E →ₗ[ℝ] ℝ := d • PiLp.projₗ 2 (fun _ : Fin 3 => ℝ) 0
  have hlin : ConvexOn ℝ (univ : Set E) (fun x => (d*x 0)^2) :=
    by simpa [L, Function.comp_def] using (Even.convexOn_pow (𝕜 := ℝ) even_two).comp_linearMap (g := L)
  have heq : ballProfile R d =
      {x ∈ (univ : Set E) | (max (‖x‖^2-m) 0)^2+(d*x 0)^2  ≤  m^2} := by
    ext x
    change _ ↔ _ ∧ _
    simp only [mem_univ, true_and]
    change (‖x‖^2-m)^2+(d*x 0)^2 ≤ m^2 ↔ _
    by_cases h : m ≤ ‖x‖^2
    · rw [max_eq_left (sub_nonneg.mpr h)]
    · rw [max_eq_right (by linarith)]
      have hx : |x 0| ≤ ‖x‖ := PiLp.norm_apply_le x 0
      have hs : (x 0)^2  ≤  ‖x‖^2 := by nlinarith [abs_le.mp hx]
      have hl : (d*x 0)^2  ≤  m*‖x‖^2 := by
        rw [mul_pow]; exact mul_le_mul hd' hs (sq_nonneg _) hm
      have hquad := mul_nonneg (sq_nonneg ‖x‖) (show 0 ≤ m-‖x‖^2 by linarith)
      have hsmall := mul_le_mul_of_nonneg_left (le_of_not_ge h) hm
      constructor <;> intro hmem <;> nlinarith
  rw [heq]
  exact (hmax.add hlin).convex_le _



private abbrev axisPoint (s t : ℝ) : E := WithLp.toLp 2 ![s,t,0]

private lemma axisPoint_norm_sq (s t : ℝ) : ‖axisPoint s t‖^2=s^2+t^2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs]

private lemma axisPoint_mem {s t R d : ℝ} :
    axisPoint s t ∈ ballProfile R d ↔
      (s^2+t^2-R^2/2)^2+(d*s)^2 ≤ (R^2/2)^2 := by
  change (‖axisPoint s t‖^2-R^2/2)^2+(d*s)^2 ≤ _ ↔ _
  rw [axisPoint_norm_sq]

/-- The normalized ball profile is convex precisely up to the offset R / √2. -/
theorem ballProfile_convex_iff {R d : ℝ} (hd : 0 ≤ d) (hdR : d<R) :
    Convex ℝ (ballProfile R d) ↔ 2*d^2 ≤ R^2 := by
  refine ⟨fun hconv => ?_, ballProfile_convex⟩
  by_contra! h
  let m := R^2/2
  have hm : 0 < m := by dsimp [m]; have hp : 0 < R := lt_of_le_of_lt hd hdR; positivity
  have hless : m<d^2 := by dsimp [m]; linarith
  have hdp : 0<d := by
    rcases hd.eq_or_lt with he|he
    · nlinarith
    · exact he
  let s := m/d
  have hs : 0<s := div_pos hm hdp
  have hds : d*s=m := by dsimp [s]; field_simp
  have hsq : s^2 < m := by
    dsimp [s]
    rw [div_pow, div_lt_iff₀ (sq_pos_of_pos hdp)]
    nlinarith [mul_pos hm (sub_pos.mpr hless)]
  let t := Real.sqrt (m-s^2)
  have ht : t^2=m-s^2 := Real.sq_sqrt (by linarith)
  have hmem (v : ℝ) (hv : v^2=t^2) : axisPoint s v ∈ ballProfile R d := by
    rw [axisPoint_mem, hds]
    change (s^2+v^2-m)^2+m^2 ≤ m^2
    rw [hv, ht]
    ring_nf
    rfl
  have h1 := hmem t rfl
  have h2 := hmem (-t) (by ring)
  have half := hconv h1 h2 (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have he : (1/2:ℝ) • axisPoint s t + (1/2:ℝ) • axisPoint s (-t) = axisPoint s 0 := by
    ext i
    fin_cases i <;> simp [axisPoint]
    all_goals ring
  rw [he, axisPoint_mem, hds] at half
  change (s^2+0^2-m)^2+m^2 ≤ m^2 at half
  nlinarith [sq_pos_of_neg (sub_neg.mpr hsq)]

end OMA.S_mo_147322

open OMA.S_mo_147322 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_147322.main) := by
  intro universal
  let h : Fin 3 → ℝ := ![1,1,1]
  have ho : (0 : E) ∈ interior (box h) := by
    apply (box_interior _ _).2
    intro i
    fin_cases i <;> norm_num [h]
  exact box_not_convex (a:=1) (b:=1) (c:=1) (by norm_num) (by norm_num) (by norm_num)
    (universal (box h) (box_compact h) (box_convex h) ho)
