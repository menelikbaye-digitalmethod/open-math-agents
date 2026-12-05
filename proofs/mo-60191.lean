import OMAStatements.S_mo_60191


namespace TriangleSurface

open Set MeasureTheory
open scoped ENNReal
noncomputable section

abbrev Plane := ℝ × ℝ
abbrev Space := Plane × ℝ

def triangle : Set Plane := {p | -1 ≤ p.1 ∧ -1 ≤ p.2 ∧ p.1+p.2 ≤ 1}
def strictTriangle : Set Plane := {p | -1 < p.1 ∧ -1 < p.2 ∧ p.1+p.2 < 1}
def prism (t : ℝ) := triangle ×ˢ Icc (-t) t

def plus {E : Type*} [TopologicalSpace E] [Neg E] (C : Set E) :=
  {p ∈ frontier C | -p ∉ C}
def minus {E : Type*} [TopologicalSpace E] [Neg E] (C : Set E) :=
  {p ∈ frontier C | -p ∈ interior C}

lemma strict_interior : strictTriangle ⊆ interior triangle := by
  have op : IsOpen strictTriangle :=
    (isOpen_lt continuous_const continuous_fst).inter ((isOpen_lt continuous_const
      continuous_snd).inter (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
  apply op.subset_interior_iff.mpr
  rintro p ⟨hx,hy,hs⟩
  exact ⟨hx.le,hy.le,hs.le⟩

lemma closed_triangle : IsClosed triangle :=
  (isClosed_le continuous_const continuous_fst).inter ((isClosed_le continuous_const
    continuous_snd).inter (isClosed_le (continuous_fst.add continuous_snd) continuous_const))

private lemma closed_prism (t : ℝ) : IsClosed (prism t) := closed_triangle.prod isClosed_Icc

def left (q : Plane) : Space := ((-1,q.1),q.2)

def cap (t : ℝ) (q : Plane) : Space := (q,t)

def capPatch : Set Plane := Icc (5/4) (3/2) ×ˢ Icc (-3/4) (-1/2)
def sidePatch (t : ℝ) : Set Plane := Icc (1/4) (1/2) ×ˢ Icc (-t/2) (t/2)

lemma bottomHeight {p : Plane} (hp : p ∈ triangle) :
    p.1 ≤ 2 ∧ p.2 ≤ 2 := by
  rcases hp with ⟨hx,hy,hs⟩
  constructor <;> linarith

lemma capPatch_subset {t : ℝ} (ht : 0 < t) : cap t '' capPatch ⊆ plus (prism t) := by
  rintro _ ⟨⟨x,y⟩,⟨⟨hx,hx'⟩,hy,hy'⟩,rfl⟩
  constructor
  · rw [frontier, (closed_prism t).closure_eq]
    constructor
    · change (-1 ≤ x ∧ -1 ≤ y ∧ x+y ≤ 1) ∧ -t ≤ t ∧ t ≤ t
      dsimp at hx hx' hy hy'
      grind
    · rw [prism, interior_prod_eq, interior_Icc]
      rintro ⟨_,_,h⟩
      exact (lt_irrefl _) h
  · rintro ⟨⟨h,_⟩,_⟩
    change (-1:ℝ) ≤ -x at h
    linarith

lemma sidePatch_subset {t : ℝ} (ht : 0 < t) : left '' sidePatch t ⊆ minus (prism t) := by
  rintro _ ⟨⟨y,z⟩,⟨⟨hy,hy'⟩,hz,hz'⟩,rfl⟩
  constructor
  · rw [frontier, (closed_prism t).closure_eq]
    constructor
    · change (-1 ≤ (-1:ℝ) ∧ -1 ≤ y ∧ -1+y ≤ 1) ∧ -t ≤ z ∧ z ≤ t
      dsimp at hy hy' hz hz'
      grind
    · rw [prism, interior_prod_eq]
      rintro ⟨hi,_⟩
      have sub : triangle ⊆ Ici (-1) ×ˢ (univ : Set ℝ) := fun _ h => ⟨h.1,Set.mem_univ _⟩
      have := interior_mono sub hi
      rw [interior_prod_eq, interior_Ici] at this
      exact lt_irrefl (-1 : ℝ) this.1
  · rw [prism, interior_prod_eq, interior_Icc]
    exact ⟨strict_interior ⟨by norm_num [left],by dsimp [left]; linarith,
      by dsimp [left]; linarith⟩,by dsimp [left]; linarith,by dsimp [left]; linarith⟩

lemma prism_compact (t : ℝ) : IsCompact (prism t) := by
  apply IsCompact.prod _ isCompact_Icc
  apply (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset closed_triangle
  intro p hp
  have hu := bottomHeight hp
  exact ⟨⟨hp.1,hu.1⟩,hp.2.1,hu.2⟩

lemma prism_convex (t : ℝ) : Convex ℝ (prism t) := by
  apply Convex.prod _ (convex_Icc ..)
  intro p hp q hq a b ha hb hab
  obtain ⟨hp₁,hp₂,hp₃⟩ := hp
  obtain ⟨hq₁,hq₂,hq₃⟩ := hq
  change -1 ≤ a*p.1+b*q.1 ∧ -1 ≤ a*p.2+b*q.2 ∧ a*p.1+b*q.1+(a*p.2+b*q.2) ≤ 1
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hp₁ ha,mul_le_mul_of_nonneg_left hq₁ hb],
    by nlinarith [mul_le_mul_of_nonneg_left hp₂ ha,mul_le_mul_of_nonneg_left hq₂ hb],
    by nlinarith [mul_le_mul_of_nonneg_left hp₃ ha,mul_le_mul_of_nonneg_left hq₃ hb]⟩

end
end TriangleSurface

namespace TriangleSurface
open Set MeasureTheory
noncomputable section

def cycle : Plane ≃ᵐ Plane where
  toFun p := (p.2,-(p.2+p.1))
  invFun p := (-(p.2+p.1),p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  measurable_toFun := by
    change Measurable (fun p : Plane => (p.2,-(p.2+p.1)))
    fun_prop
  measurable_invFun := by
    change Measurable (fun p : Plane => (-(p.2+p.1),p.1))
    fun_prop

lemma cycle_preserves : MeasurePreserving cycle volume volume := by
  let shear := measurePreserving_prod_add_swap (volume : Measure ℝ) volume
  let flip := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (Measure.measurePreserving_neg (volume : Measure ℝ))
  exact flip.comp shear

end
end TriangleSurface

namespace TriangleSurface.Wide
open Set MeasureTheory
open scoped ENNReal NNReal
noncomputable section

abbrev U (n : ℕ) := Fin n → ℝ
abbrev W (n : ℕ) := Plane × U (n+1)
abbrev WallPar (n : ℕ) := ℝ × U (n+1)
abbrev CapPar (n : ℕ) := Plane × U n
def box (n : ℕ) (t : ℝ) := (univ : Set (Fin n)).pi fun _ => Icc (-t) t
def body (n : ℕ) (t : ℝ) : Set (W n) := triangle ×ˢ box (n+1) t
private lemma box_mem {n} {v : U n} {t : ℝ} : v ∈ box n t ↔ ∀ i, -t ≤ v i ∧ v i ≤ t := by
  change (∀ i ∈ (univ : Set (Fin n)), v i ∈ Icc (-t) t) ↔ _
  simp only [mem_univ,true_implies,mem_Icc]
private lemma box_int {n} {v : U n} {t : ℝ} :
    v ∈ interior (box n t) ↔ ∀ i, -t < v i ∧ v i < t := by
  rw [box,interior_pi_set (Set.toFinite _)]
  simp [Set.mem_pi]
private lemma box_compact (n) (t : ℝ) : IsCompact (box n t) :=
  isCompact_univ_pi fun _ => isCompact_Icc
private lemma box_volume (n) (t : ℝ) :
    volume (box n t) = ENNReal.ofReal (2*t)^n := by
  rw [box,volume_pi_pi]
  simp [Real.volume_Icc,two_mul]

private lemma triangle_compact : IsCompact triangle := by
  apply (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset closed_triangle
  intro p hp
  exact ⟨⟨hp.1,(bottomHeight hp).1⟩,hp.2.1,(bottomHeight hp).2⟩

theorem compact (n) (t : ℝ) : IsCompact (body n t) := triangle_compact.prod (box_compact ..)
theorem convex (n) (t : ℝ) : Convex ℝ (body n t) := by
  apply Convex.prod
  · intro p hp q hq a b ha hb hab
    have h := prism_convex 1 (show (p,(0:ℝ)) ∈ prism 1 from ⟨hp,by norm_num [Icc]⟩)
      (show (q,(0:ℝ)) ∈ prism 1 from ⟨hq,by norm_num [Icc]⟩) ha hb hab
    exact h.1
  · exact convex_pi fun _ _ => convex_Icc ..

theorem zero_int {n} {t : ℝ} (ht : 0 < t) : (0 : W n) ∈ interior (body n t) := by
  rw [body,interior_prod_eq]
  exact ⟨strict_interior ⟨by norm_num,by norm_num,by norm_num⟩,
    box_int.mpr (fun i => ⟨by simpa using ht,ht⟩)⟩

def wl {n} (q : WallPar n) : W n := ((-1,q.1),q.2)
def wb {n} (q : WallPar n) : W n := ((q.1,-1),q.2)
def wd {n} (q : WallPar n) : W n := ((q.1,1-q.1),q.2)
def cp {n} (i : Fin (n+1)) (b : ℝ) (q : CapPar n) : W n := (q.1,i.insertNth b q.2)
def walls (n) (t : ℝ) : Set (WallPar n) := Icc (-1) 2 ×ˢ box (n+1) t
def caps (n) (t : ℝ) : Set (CapPar n) := capPatch ×ˢ box n t
def mins (n) (t : ℝ) : Set (WallPar n) := Icc (1/4) (1/2) ×ˢ box (n+1) (t/2)

private lemma wl_iso (n) : Isometry (@wl n) := by
  apply Isometry.of_dist_eq; intro p q; simp [wl,Prod.dist_eq]
private lemma wb_iso (n) : Isometry (@wb n) := by
  apply Isometry.of_dist_eq; intro p q; simp [wb,Prod.dist_eq]
private lemma wd_iso (n) : Isometry (@wd n) := by
  apply Isometry.of_dist_eq
  intro p q
  have h : dist (1-p.1) (1-q.1) = dist p.1 q.1 := by
    rw [Real.dist_eq,Real.dist_eq,show 1-p.1-(1-q.1) = -(p.1-q.1) by ring,abs_neg]
  simp only [wd,Prod.dist_eq,h,max_self]
private lemma cp_iso {n} (i : Fin (n+1)) (b : ℝ) : Isometry (cp i b) := by
  apply Isometry.of_dist_eq
  intro p q
  simp [cp,Prod.dist_eq,Fin.dist_insertNth_insertNth]

private lemma tri_boundary {x y : ℝ} (hp : (x,y) ∈ triangle)
    (hn : (x,y) ∉ interior triangle) : x = -1 ∨ y = -1 ∨ x+y=1 := by
  obtain ⟨hx,hy,hs⟩ := hp
  by_contra! h
  exact hn (strict_interior ⟨by grind,by grind,by grind⟩)

lemma minus_wall {n} (t : ℝ) : minus (body n t) ⊆
    wl '' walls n t ∪ wb '' walls n t ∪ wd '' walls n t := by
  rintro ⟨⟨x,y⟩,v⟩ ⟨hf,hneg⟩
  rw [frontier,(compact n t).isClosed.closure_eq] at hf
  obtain ⟨⟨hxy,hv⟩,hn⟩ := hf
  have hb := bottomHeight hxy
  rw [body,interior_prod_eq] at hn hneg
  have hi : v ∈ interior (box (n+1) t) := by
    apply box_int.mpr
    intro i
    have h := box_int.mp hneg.2 i
    change -t < -v i ∧ -v i < t at h
    grind
  rcases tri_boundary hxy (fun h => hn ⟨h,hi⟩) with he|he|he
  · subst x; exact Or.inl (Or.inl ⟨(y,v),⟨⟨hxy.2.1,hb.2⟩,hv⟩,rfl⟩)
  · subst y; exact Or.inl (Or.inr ⟨(x,v),⟨⟨hxy.1,hb.1⟩,hv⟩,rfl⟩)
  · exact Or.inr ⟨(x,v),⟨⟨hxy.1,hb.1⟩,hv⟩,by simp [wd]; linarith⟩

lemma cap_plus {n} {t : ℝ} (ht : 0 < t) :
    cp (0 : Fin (n+1)) t '' caps n t ⊆ plus (body n t) := by
  rintro _ ⟨⟨p,v⟩,⟨hp,hv⟩,rfl⟩
  have h := capPatch_subset ht (show cap t p ∈ cap t '' capPatch from ⟨p,hp,rfl⟩)
  rcases h with ⟨hf,he⟩
  rw [frontier,(prism_compact t).isClosed.closure_eq] at hf
  have hu : (0 : Fin (n+1)).insertNth t v ∈ box (n+1) t := by
    apply box_mem.mpr
    intro i
    refine Fin.succAboveCases (0 : Fin (n+1)) ?_ ?_ i
    · simp [ht.le]
    · intro j; simpa using box_mem.mp hv j
  constructor
  · rw [frontier,(compact n t).isClosed.closure_eq]
    refine ⟨⟨hf.1.1,hu⟩,?_⟩
    rw [body,interior_prod_eq]
    rintro ⟨_,hv'⟩
    have hh := (box_int.mp hv' 0).2
    simp [cp] at hh
  · rintro ⟨hneg,_⟩
    exact he ⟨hneg,by change -t ≤ -t ∧ -t ≤ t; grind⟩

lemma side_minus {n} {t : ℝ} (ht : 0 < t) : wl '' mins n t ⊆ minus (body n t) := by
  rintro _ ⟨⟨y,v⟩,⟨hy,hv⟩,rfl⟩
  have h := sidePatch_subset ht (show left (y,0) ∈ left '' sidePatch t from
    ⟨(y,0),⟨hy,by change -t/2 ≤ 0 ∧ 0 ≤ t/2; grind⟩,rfl⟩)
  obtain ⟨hf,hi⟩ := h
  rw [frontier,(prism_compact t).isClosed.closure_eq] at hf
  rw [prism,interior_prod_eq] at hi
  constructor
  · rw [frontier,(compact n t).isClosed.closure_eq]
    refine ⟨⟨hf.1.1,box_mem.mpr (fun i => ?_)⟩,?_⟩
    · have h := box_mem.mp hv i
      change -t ≤ v i ∧ v i ≤ t
      dsimp at h
      grind
    · rw [body,interior_prod_eq]
      rintro ⟨hint,_⟩
      apply hf.2
      rw [prism,interior_prod_eq,interior_Icc]
      exact ⟨hint,by change -t < 0 ∧ 0 < t; grind⟩
  · rw [body,interior_prod_eq]
    refine ⟨hi.1,box_int.mpr (fun i => ?_)⟩
    have := box_mem.mp hv i
    change -t < -v i ∧ -v i < t
    grind

abbrev dim (n : ℕ) : ℝ := n+2

private lemma normalized {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) [ν.IsAddHaarMeasure] :
    ∃ c : ℝ, 0 < c ∧ ∀ s : Set X,
      μH[(Module.finrank ℝ X : ℝ)] s = ENNReal.ofReal c * ν s := by
  let H : Measure X := μH[(Module.finrank ℝ X : ℝ)]
  let c := H.addHaarScalarFactor ν
  refine ⟨(c:ℝ),Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure H ν,?_⟩
  intro s
  change H s = _
  have h := Measure.isAddLeftInvariant_eq_smul H ν
  conv_lhs => rw [h]
  simp [c,Measure.smul_apply]

private lemma wall_norm (n) : ∃ c : ℝ, 0 < c ∧ ∀ s : Set (WallPar n),
    μH[dim n] s = ENNReal.ofReal c * volume s := by
  let : (volume : Measure (WallPar n)).IsAddHaarMeasure := by
    change ((volume : Measure ℝ).prod (volume : Measure (U (n+1)))).IsAddHaarMeasure
    infer_instance
  have h : (Module.finrank ℝ (WallPar n) : ℝ) = dim n := by
    simp [WallPar,U,dim,Module.finrank_prod]; ring
  simpa only [h] using normalized (volume : Measure (WallPar n))

private lemma cap_norm (n) : ∃ c : ℝ, 0 < c ∧ ∀ s : Set (CapPar n),
    μH[dim n] s = ENNReal.ofReal c * volume s := by
  let : (volume : Measure (U n)).IsAddHaarMeasure := MeasureTheory.isAddHaarMeasure_volume_pi (Fin n)
  let : (volume : Measure (CapPar n)).IsAddHaarMeasure := by
    change ((volume : Measure Plane).prod (volume : Measure (U n))).IsAddHaarMeasure
    infer_instance
  have h : (Module.finrank ℝ (CapPar n) : ℝ) = dim n := by
    simp [CapPar,Plane,U,dim,Module.finrank_prod]; ring
  simpa only [h] using normalized (volume : Measure (CapPar n))

private lemma boxProduct {X : Type*} [MeasureSpace X] (s : Set X) (n) (t : ℝ) :
    volume (s ×ˢ box n t) = volume s * ENNReal.ofReal (2*t)^n := by
  change (volume.prod volume) _ = _
  rw [Measure.prod_prod,box_volume]

private lemma capPatch_area : volume capPatch = ENNReal.ofReal (1/16) := by
  change ((volume : Measure ℝ).prod volume) _ = _
  rw [capPatch,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,← ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem bounds (n) : ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ t : ℝ, 0 < t →
    ENNReal.ofReal (A*(2*t)^n) ≤ μH[dim n] (plus (body n t)) ∧
    0 < μH[dim n] (minus (body n t)) ∧
    μH[dim n] (minus (body n t)) ≤ ENNReal.ofReal (B*(2*t)^(n+1)) := by
  obtain ⟨a,ha,hc⟩ := cap_norm n
  obtain ⟨b,hb,hw⟩ := wall_norm n
  refine ⟨a*(1/16),9*b,by positivity,by positivity,?_⟩
  intro t ht
  have hd : 0 ≤ dim n := by dsimp [dim]; positivity
  constructor
  · have h := measure_mono (μ := μH[dim n]) (cap_plus (n:=n) ht)
    rw [(cp_iso _ _).hausdorffMeasure_image (Or.inl hd),hc,caps,boxProduct,capPatch_area] at h
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul ha.le,ENNReal.ofReal_pow (by positivity)]
    simpa only [mul_assoc] using h
  constructor
  · have h := measure_mono (μ := μH[dim n]) (side_minus (n:=n) ht)
    rw [(wl_iso n).hausdorffMeasure_image (Or.inl hd),hw,mins,boxProduct,Real.volume_Icc] at h
    apply lt_of_lt_of_le _ h
    refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hb).ne' ?_
    refine (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne' ?_).ne'
    exact pow_ne_zero _ (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  · have h1 := measure_union_le (μ := μH[dim n]) (wl '' walls n t ∪ wb '' walls n t) (wd '' walls n t)
    have h2 := measure_union_le (μ := μH[dim n]) (wl '' walls n t) (wb '' walls n t)
    have h := (measure_mono (μ := μH[dim n]) (minus_wall (n:=n) t)).trans
      (h1.trans (add_le_add_left h2 _))
    rw [(wl_iso n).hausdorffMeasure_image (Or.inl hd),(wb_iso n).hausdorffMeasure_image (Or.inl hd),
      (wd_iso n).hausdorffMeasure_image (Or.inl hd),hw,walls,boxProduct,Real.volume_Icc] at h
    apply h.trans_eq
    rw [show (2:ℝ)-(-1)=3 by norm_num,← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul hb.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring

theorem unbounded (n) (r : ℝ) (hr : 0 ≤ r) :
    ∃ t : ℝ, 0 < t ∧ 0 < μH[dim n] (minus (body n t)) ∧
      ENNReal.ofReal r * μH[dim n] (minus (body n t)) < μH[dim n] (plus (body n t)) := by
  obtain ⟨a,b,ha,hb,h⟩ := bounds n
  let t := a/(4*b*(r+1))
  have ht : 0 < t := by dsimp [t]; positivity
  obtain ⟨hp,hm,hu⟩ := h t ht
  refine ⟨t,ht,hm,lt_of_lt_of_le (lt_of_le_of_lt (mul_le_mul_right hu _) ?_) hp⟩
  rw [← ENNReal.ofReal_mul hr]
  apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
  rw [pow_succ]
  have hcut : r*b*(2*t) < a := by
    dsimp [t]
    have den : 0 < 4*b*(r+1) := by positivity
    field_simp
    nlinarith [mul_pos ha hb,mul_nonneg (mul_nonneg ha.le hb.le) hr]
  nlinarith only [mul_lt_mul_of_pos_right hcut (show 0 < (2*t)^n by positivity)]

private def capBox (n) (t : ℝ) : Set (CapPar n) := triangle ×ˢ box n t

theorem frontier_finite (n) (t : ℝ) : μH[dim n] (frontier (body n t)) ≠ ⊤ := by
  let sides := wl '' walls n t ∪ wb '' walls n t ∪ wd '' walls n t
  let faces (i : Fin (n+1)) := cp i t '' capBox n t ∪ cp i (-t) '' capBox n t
  have sub : frontier (body n t) ⊆ sides ∪ ⋃ i, faces i := by
    rintro ⟨⟨x,y⟩,v⟩ hf
    rw [frontier,(compact n t).isClosed.closure_eq] at hf
    obtain ⟨⟨hxy,hv⟩,hn⟩ := hf
    rw [body,interior_prod_eq] at hn
    by_cases h : (x,y) ∈ interior triangle
    · right
      have hv' : v ∉ interior (box (n+1) t) := fun hh => hn ⟨h,hh⟩
      rw [box_int] at hv'
      push Not at hv'
      obtain ⟨i,hi⟩ := hv'
      have hvi := box_mem.mp hv i
      have he : v i = t ∨ v i = -t := by grind
      apply Set.mem_iUnion.mpr
      refine ⟨i,?_⟩
      have hpar : ((x,y),i.removeNth v) ∈ capBox n t :=
        ⟨hxy,box_mem.mpr (fun j => box_mem.mp hv (i.succAbove j))⟩
      rcases he with he|he
      · left; exact ⟨_,hpar,by simp [cp,←he]⟩
      · right; exact ⟨_,hpar,by simp [cp,←he]⟩
    · left
      have hb := bottomHeight hxy
      rcases tri_boundary hxy h with he|he|he
      · subst x; exact Or.inl (Or.inl ⟨(y,v),⟨⟨hxy.2.1,hb.2⟩,hv⟩,rfl⟩)
      · subst y; exact Or.inl (Or.inr ⟨(x,v),⟨⟨hxy.1,hb.1⟩,hv⟩,rfl⟩)
      · exact Or.inr ⟨(x,v),⟨⟨hxy.1,hb.1⟩,hv⟩,by simp [wd]; linarith⟩
  obtain ⟨a,_,ha⟩ := cap_norm n
  obtain ⟨b,_,hb⟩ := wall_norm n
  have hd : 0 ≤ dim n := by dsimp [dim]; positivity
  have hwall : μH[dim n] (walls n t) ≠ ⊤ := by
    rw [hb]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (isCompact_Icc.prod (box_compact ..)).measure_ne_top
  have hcap : μH[dim n] (capBox n t) ≠ ⊤ := by
    rw [ha]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (triangle_compact.prod (box_compact ..)).measure_ne_top
  apply ne_top_of_le_ne_top _ (measure_mono sub)
  apply measure_union_ne_top
  · unfold sides
    repeat' apply measure_union_ne_top
    · simpa [(wl_iso n).hausdorffMeasure_image (Or.inl hd)] using hwall
    · simpa [(wb_iso n).hausdorffMeasure_image (Or.inl hd)] using hwall
    · simpa [(wd_iso n).hausdorffMeasure_image (Or.inl hd)] using hwall
  · apply ne_top_of_le_ne_top _ (measure_iUnion_le _)
    rw [tsum_fintype]
    apply ENNReal.sum_ne_top.mpr
    intro i _
    apply measure_union_ne_top
    · simpa [(cp_iso i t).hausdorffMeasure_image (Or.inl hd)] using hcap
    · simpa [(cp_iso i (-t)).hausdorffMeasure_image (Or.inl hd)] using hcap

private def sym (n) : W n ≃ᵐ W n := cycle.prodCongr (MeasurableEquiv.neg _)
private def linearSym (n) : W n →L[ℝ] W n where
  toFun p := ((p.1.2,-(p.1.2+p.1.1)),-p.2)
  map_add' p q := by ext <;> simp <;> ring
  map_smul' a p := by ext <;> simp; ring
  cont := by fun_prop

theorem moment (n) (t : ℝ) : (∫ p in body n t, p) = 0 := by
  have mp : MeasurePreserving (sym n) volume volume :=
    cycle_preserves.prod (Measure.measurePreserving_neg (volume : Measure (U (n+1))))
  have pre : sym n ⁻¹' body n t = body n t := by
    ext p
    rcases p with ⟨⟨x,y⟩,v⟩
    change ((-1 ≤ y ∧ -1 ≤ -(y+x) ∧ y + -(y+x) ≤ 1) ∧ -v ∈ box (n+1) t) ↔
      ((-1 ≤ x ∧ -1 ≤ y ∧ x+y ≤ 1) ∧ v ∈ box (n+1) t)
    simp only [box_mem,Pi.neg_apply]
    grind
  have hs := mp.setIntegral_preimage_emb (sym n).measurableEmbedding (fun p => p) (body n t)
  rw [pre] at hs
  have hi : IntegrableOn (fun p : W n => p) (body n t) :=
    continuous_id.continuousOn.integrableOn_compact (compact n t)
  change (∫ p in body n t, linearSym n p) = ∫ p in body n t, p at hs
  rw [(linearSym n).integral_comp_comm hi] at hs
  generalize (∫ p in body n t, p) = v at hs ⊢
  obtain ⟨⟨x,y⟩,v⟩ := v
  change ((y,-(y+x)),-v) = ((x,y),v) at hs
  have hx : y=x := congrArg (fun p : W n => p.1.1) hs
  have hy : -(y+x)=y := congrArg (fun p : W n => p.1.2) hs
  ext i
  · change x=0; linarith
  · change y=0; linarith
  · have hv : -v i=v i := congrArg (fun p : W n => p.2 i) hs
    change v i=0
    linarith

end
end TriangleSurface.Wide

namespace TriangleSurface.Wide
open Set MeasureTheory
open scoped ENNReal NNReal
noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin (n+3))
variable {n : ℕ}

private def euclid (n : ℕ) : W n ≃L[ℝ] E n :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [W,Plane,U,E,Module.finrank_prod]; omega)

private theorem mapped_frontier (e : (W n) ≃L[ℝ] (E n)) (s : Set (W n)) :
    e '' frontier s = frontier (e '' s) := e.toHomeomorph.image_frontier s

private theorem mapped_interior (e : (W n) ≃L[ℝ] (E n)) (s : Set (W n)) :
    e '' interior s = interior (e '' s) := e.toHomeomorph.image_interior s

private theorem plus_image (e : (W n) ≃L[ℝ] (E n)) (s : Set (W n)) :
    plus (e '' s) = e '' plus s := by
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  change (e x ∈ frontier (e '' s) ∧ -(e x) ∉ e '' s) ↔ e x ∈ e '' plus s
  rw [← mapped_frontier,← e.map_neg x]
  simp only [e.injective.mem_set_image]
  rfl

private theorem minus_image (e : (W n) ≃L[ℝ] (E n)) (s : Set (W n)) :
    minus (e '' s) = e '' minus s := by
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  change (e x ∈ frontier (e '' s) ∧ -(e x) ∈ interior (e '' s)) ↔ e x ∈ e '' minus s
  rw [← mapped_frontier,← mapped_interior,← e.map_neg x]
  simp only [e.injective.mem_set_image]
  rfl

private theorem transported_moment (e : (W n) ≃L[ℝ] (E n)) (t : ℝ) :
    (∫ p in e '' body n t, p) = 0 := by
  let : (volume : Measure (U (n+1))).IsAddHaarMeasure :=
    MeasureTheory.isAddHaarMeasure_volume_pi (Fin (n+1))
  let : (volume : Measure (W n)).IsAddHaarMeasure := by
    change ((volume : Measure Plane).prod (volume : Measure (U (n+1)))).IsAddHaarMeasure
    infer_instance
  obtain ⟨c,_,hc⟩ := e.symm.toLinearEquiv.toLinearMap.exists_map_addHaar_eq_smul_addHaar
    volume volume e.symm.surjective
  have mapEq : Measure.map e.symm volume = c • volume := hc
  have ch := e.symm.toHomeomorph.isClosedEmbedding.setIntegral_map (μ := volume)
    (f := fun q : (W n) => e q) (body n t)
  change (∫ q in body n t, e q ∂Measure.map e.symm volume) =
    ∫ p in e.symm ⁻¹' body n t, e (e.symm p) at ch
  rw [mapEq] at ch
  simp only [e.apply_symm_apply,Measure.restrict_smul,integral_smul_measure] at ch
  have hi : IntegrableOn (fun p : (W n) => p) (body n t) :=
    continuous_id.continuousOn.integrableOn_compact (compact n t)
  have hzero := e.toContinuousLinearMap.integral_comp_comm hi
  change (∫ q in body n t, e q) = e (∫ q in body n t, q) at hzero
  rw [moment,map_zero] at hzero
  rw [hzero,smul_zero] at ch
  simpa only [e.image_eq_preimage_symm] using ch.symm

private theorem upper (e : (W n) ≃L[ℝ] (E n)) (s : Set (W n)) :
    μH[dim n] (e '' s) ≤ (‖e.toContinuousLinearMap‖₊ : ℝ≥0∞)^(n+2) * μH[dim n] s := by
  have h := e.toContinuousLinearMap.lipschitz.hausdorffMeasure_image_le
    (d := dim n) (by dsimp [dim]; positivity) s
  change μH[dim n] (e '' s) ≤ (‖e.toContinuousLinearMap‖₊ : ℝ≥0∞)^(dim n) * μH[dim n] s at h
  simpa only [dim,←Nat.cast_ofNat (R := ℝ) (n := 2),←Nat.cast_add,ENNReal.rpow_natCast] using h

private theorem lower (e : (W n) ≃L[ℝ] (E n)) (s : Set (W n)) :
    μH[dim n] s ≤ (‖e.symm.toContinuousLinearMap‖₊ : ℝ≥0∞)^(n+2) * μH[dim n] (e '' s) := by
  have h := e.symm.toContinuousLinearMap.lipschitz.hausdorffMeasure_image_le (d := dim n)
    (by dsimp [dim]; positivity) (e '' s)
  change μH[dim n] (e.symm '' (e '' s)) ≤ _ at h
  simpa only [Set.image_image,e.symm_apply_apply,Set.image_id',dim,←Nat.cast_ofNat (R := ℝ) (n := 2),←Nat.cast_add,ENNReal.rpow_natCast] using h

/-- For every bound, a full-dimensional compact convex body in every Euclidean dimension at least three,
with volume centroid zero and positive interior-reflected boundary area, exceeds the bound. -/
theorem unbounded_euclidean (n : ℕ) (r : ℝ) :
    ∃ C : Set (E n), IsCompact C ∧ Convex ℝ C ∧ (0 : (E n)) ∈ interior C ∧
      (∫ x in C, x) = 0 ∧ 0 < (μH[dim n] (minus C)).toReal ∧
      r < (μH[dim n] (plus C)).toReal / (μH[dim n] (minus C)).toReal := by
  let e := euclid n
  let a : ℝ≥0 := ‖e.toContinuousLinearMap‖₊
  let b : ℝ≥0 := ‖e.symm.toContinuousLinearMap‖₊
  let R := (b:ℝ)^(n+2)*max r 0*(a:ℝ)^(n+2)
  obtain ⟨t,ht,hm,hs⟩ := unbounded n R (by dsimp [R]; positivity)
  let C := e '' body n t
  have hplus : μH[dim n] (plus (body n t)) ≤ (b:ℝ≥0∞)^(n+2)*μH[dim n] (plus C) := by
    simpa only [C,plus_image] using lower e (plus (body n t))
  have hminus : μH[dim n] (minus C) ≤ (a:ℝ≥0∞)^(n+2)*μH[dim n] (minus (body n t)) := by
    simpa only [C,minus_image] using upper e (minus (body n t))
  have hml : μH[dim n] (minus (body n t)) ≤ (b:ℝ≥0∞)^(n+2)*μH[dim n] (minus C) := by
    simpa only [C,minus_image] using lower e (minus (body n t))
  have pos : 0 < μH[dim n] (minus C) := by
    by_contra! h
    rw [nonpos_iff_eq_zero.mp h,mul_zero] at hml
    exact hm.not_ge hml
  have finC : μH[dim n] (frontier C) ≠ ⊤ := by
    change μH[dim n] (frontier (e '' body n t)) ≠ ⊤
    rw [← mapped_frontier]
    apply ne_top_of_le_ne_top _ (upper e (frontier (body n t)))
    exact ENNReal.mul_ne_top (by finiteness) (frontier_finite n t)
  have fm := ne_top_of_le_ne_top finC (measure_mono (μ := μH[dim n])
    (show minus C ⊆ frontier C from fun _ h => h.1))
  have fp := ne_top_of_le_ne_top finC (measure_mono (μ := μH[dim n])
    (show plus C ⊆ frontier C from fun _ h => h.1))
  have gap : ENNReal.ofReal (max r 0) * μH[dim n] (minus C) < μH[dim n] (plus C) := by
    by_contra! h
    apply hs.not_ge
    calc
      μH[dim n] (plus (body n t)) ≤ (b:ℝ≥0∞)^(n+2) * μH[dim n] (plus C) := hplus
      _ ≤ (b:ℝ≥0∞)^(n+2) * (ENNReal.ofReal (max r 0) *
          ((a:ℝ≥0∞)^(n+2) * μH[dim n] (minus (body n t)))) := by
        gcongr
        exact h.trans (by gcongr)
      _ = ENNReal.ofReal R * μH[dim n] (minus (body n t)) := by
        dsimp [R]
        rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_pow (by positivity)]
        simp only [ENNReal.ofReal_coe_nnreal,mul_assoc]
  have hreal := (ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fm) fp).mpr gap
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (le_max_right ..)] at hreal
  have dm : 0 < (μH[dim n] (minus C)).toReal := ENNReal.toReal_pos pos.ne' fm
  refine ⟨C,(compact n t).image e.continuous,(convex n t).linear_image e.toLinearEquiv.toLinearMap,
    ?_,transported_moment e t,dm,(le_max_left r 0).trans_lt ((lt_div_iff₀ dm).mpr hreal)⟩
  change (0 : (E n)) ∈ interior (e '' body n t)
  rw [← mapped_interior]
  exact ⟨0,zero_int ht,map_zero e⟩

end
end TriangleSurface.Wide


namespace Bacher.PlanarHeptagon

noncomputable section

/-! The exact moment cancellation and limiting length quotient of the seven-vertex examples. -/

def height (h k w : ℝ) : ℝ := 4*(k-h)/(3*(k+h)^2*h*w^2)+2*h*w/3

theorem moment_cancellation {h k w : ℝ} (hh : 0<h) (hk : h<k) (hw : 0<w) :
    -(h*w^2*(height h k w-2*h*w/3))+
      (∫ u in (0:ℝ)..(2/(k+h)), ((1-h*u)^2-(1-k*u)^2))=0 := by
  let P (u : ℝ) := (k-h)*u^2+(h^2-k^2)*u^3/3
  have d (u : ℝ) : HasDerivAt P ((1-h*u)^2-(1-k*u)^2) u := by
    let i := hasDerivAt_id u
    dsimp [P]
    convert! (((i.pow 2).const_mul (k-h)).add
      (((i.pow 3).const_mul (h^2-k^2)).div_const 3)) using 1
    simp [id]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => d x) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  dsimp [height,P]
  have hsum : 0<k+h := by linarith
  field_simp
  ring

def lengthRatio (n : ℝ) : ℝ :=
  let A := Real.sqrt (n^4+1)
  let B := Real.sqrt (n^4+n^2)
  ((1/n^2+2/(n+1))*A+(2/(n+1)-1/n)*B)/(1+B/n)

theorem ratio_lower_estimate {n : ℝ} (hn : 2≤n) : 3-9/n < lengthRatio n := by
  have hn0 : 0<n := by linarith
  let A := Real.sqrt (n^4+1)
  let B := Real.sqrt (n^4+n^2)
  have hA : n^2≤A := by
    dsimp [A]
    rw [Real.le_sqrt (by positivity) (by positivity)]
    nlinarith [sq_nonneg n]
  have hB : n^2≤B := by
    dsimp [B]
    rw [Real.le_sqrt (by positivity) (by positivity)]
    nlinarith [sq_nonneg n]
  have hB' : B≤n^2+1 := by
    dsimp [B]
    rw [Real.sqrt_le_iff]
    constructor <;> nlinarith [sq_nonneg n]
  have hδ : 0 ≤ 2/(n+1)-1/n := by
    rw [sub_nonneg,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hp : 0 ≤ 1/n^2+2/(n+1) := by positivity
  have hnum := add_le_add (mul_le_mul_of_nonneg_left hA hp) (mul_le_mul_of_nonneg_left hB hδ)
  have heq : (1/n^2+2/(n+1))*n^2+(2/(n+1)-1/n)*n^2=3*n-3+4/(n+1) := by
    field_simp
    ring
  rw [heq] at hnum
  have hden : 0<1+B/n := by dsimp [B]; positivity
  have hden' : 1+B/n≤1+n+1/n := by
    have h₁ := div_le_div_of_nonneg_right hB' hn0.le
    have h₂ : (n^2+1)/n=n+1/n := by
      field_simp
    rw [h₂] at h₁
    linarith
  change 3-9/n < ((1/n^2+2/(n+1))*A+(2/(n+1)-1/n)*B)/(1+B/n)
  apply (lt_div_iff₀ hden).mpr
  by_cases hpos : 0≤3-9/n
  · have h₀ := mul_le_mul_of_nonneg_left hden' hpos
    have hh : (3-9/n)*(1+n+1/n) < 3*n-3 := by
      field_simp
      nlinarith [sq_nonneg n]
    linarith [show 0<4/(n+1) by positivity]
  · have hneg := mul_neg_of_neg_of_pos (lt_of_not_ge hpos) hden
    linarith [show 0<4/(n+1) by positivity]

theorem arbitrarily_close_from_below {r : ℝ} (hr : r<3) :
    ∃ n : ℕ, 2≤n ∧ r<lengthRatio n := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 2 (9/(3-r)))
  have h₁ : (2:ℝ)<n := lt_of_le_of_lt (le_max_left ..) hn
  have h₂ : 9/(3-r)<n := lt_of_le_of_lt (le_max_right ..) hn
  have hn0 : 0<(n:ℝ) := by linarith
  have hh := (div_lt_iff₀ (sub_pos.mpr hr)).mp h₂
  refine ⟨n,by exact_mod_cast h₁.le,lt_trans ?_ (ratio_lower_estimate h₁.le)⟩
  have hdiv : 9/(n:ℝ)<3-r := (div_lt_iff₀ hn0).mpr (by nlinarith)
  linarith

end
end Bacher.PlanarHeptagon

/-! Exact weighted areas and component aggregation in the planar reflection proof. -/

namespace Bacher.PlanarWingMoments

open Set MeasureTheory

theorem affine_product_integral (c a u b l : ℝ) :
    (∫ x in (0:ℝ)..l, (c+a*x)*(u+b*x)) =
      c*u*l+(c*b+a*u)*l^2/2+a*b*l^3/3 := by
  let P (x : ℝ) := c*u*x+(c*b+a*u)*x^2/2+a*b*x^3/3
  have hP (x : ℝ) : HasDerivAt P ((c+a*x)*(u+b*x)) x := by
    let i := hasDerivAt_id x
    dsimp [P]
    convert! (((i.const_mul (c*u)).add (((i.pow 2).const_mul (c*b+a*u)).div_const 2)).add
      (((i.pow 3).const_mul (a*b)).div_const 3)) using 1
    simp [id]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hP x) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [P]

/-- A wing of concave width at least zero at its tip contains the chord triangle.
The moment estimate retains the x-weight. -/
theorem right_wing_moment {W : ℝ → ℝ} {c p : ℝ} (hc : 0 ≤ c) (hp : 0 < p)
    (hcv : ConcaveOn ℝ (Icc 0 p) W) (hcont : ContinuousOn W (Icc 0 p)) (hend : 0 ≤ W p) :
    W 0*p*(c+p/3)/2 ≤ ∫ x in (0:ℝ)..p, (c+x)*W x := by
  have chord (x : ℝ) (hx : x ∈ Icc 0 p) : W 0+(-W 0/p)*x ≤ W x := by
    obtain ⟨ha,hb⟩ := hx
    rcases ha.eq_or_lt with e|ha
    · simp [←e]
    rcases hb.eq_or_lt with e|hb
    · subst x
      simpa [div_mul_cancel₀ _ hp.ne'] using hend
    have h := hcv.slope_anti_adjacent (x := (0:ℝ)) (y := x) (z := p)
      (by exact ⟨le_rfl,hp.le⟩) (by exact ⟨hp.le,le_rfl⟩) ha hb
    rw [div_le_div_iff₀ (sub_pos.mpr hb) (sub_pos.mpr ha)] at h
    apply le_of_mul_le_mul_right (a := p) _ hp
    field_simp
    nlinarith [mul_nonneg hend ha.le]
  have hi := intervalIntegral.integral_mono_on (μ := volume) hp.le
    (Continuous.intervalIntegrable (show Continuous (fun x : ℝ => (c+1*x)*(W 0+(-W 0/p)*x)) by
      fun_prop) 0 p)
    (ContinuousOn.intervalIntegrable_of_Icc hp.le
      (show ContinuousOn (fun x : ℝ => (c+x)*W x) (Icc 0 p) from
        (continuous_const.add continuous_id).continuousOn.mul hcont))
    (fun x hx => by simpa using mul_le_mul_of_nonneg_left (chord x hx) (add_nonneg hc hx.1))
  rw [affine_product_integral] at hi
  convert hi using 1
  field_simp
  ring

/-- One mismatch interval contributes at most this to the absolute negative moment. -/
noncomputable def componentMoment (c l : ℝ) := c*l^2/2-l^3/6

theorem component_bound {w : ℝ → ℝ} {c l : ℝ} (hl : 0 ≤ l) (hlc : l ≤ c)
    (hcont : ContinuousOn w (Icc 0 l)) (hw : ∀ x ∈ Icc 0 l, w x ≤ l-x) :
    (∫ x in (0:ℝ)..l, (c-x)*w x) ≤ componentMoment c l := by
  have hi := intervalIntegral.integral_mono_on (μ := volume) hl
    (ContinuousOn.intervalIntegrable_of_Icc hl
      (show ContinuousOn (fun x : ℝ => (c-x)*w x) (Icc 0 l) from
       (continuous_const.sub continuous_id).continuousOn.mul hcont))
    (Continuous.intervalIntegrable (show Continuous (fun x : ℝ => (c+(-1)*x)*(l+(-1)*x)) by
      fun_prop) 0 l)
    (fun x hx => by simpa [sub_eq_add_neg] using
      mul_le_mul_of_nonneg_left (hw x hx) (sub_nonneg.mpr (hx.2.trans hlc)))
  rw [affine_product_integral] at hi
  convert hi using 1
  unfold componentMoment
  ring

theorem component_superadditive {c a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : a+b ≤ c) :
    componentMoment c a+componentMoment c b ≤ componentMoment c (a+b) := by
  unfold componentMoment
  nlinarith [mul_nonneg (mul_nonneg ha hb) (show 0 ≤ c-(a+b)/2 by linarith)]

end Bacher.PlanarWingMoments

namespace Bacher.HeptagonBody

open Set MeasureTheory

noncomputable section

abbrev Plane := ℝ × ℝ

structure Shape where
  k : ℝ
  m : ℝ
  w : ℝ
  hk : 1 < k
  hw : 0 < w
  hwm : w < m

namespace Shape

variable (s : Shape)

def height := s.m+1
def wing := 2/(s.k+1)
def mid := 1/s.k
def upper (x : ℝ) := min (s.height-s.w) (s.height-|x|)
def lower (x : ℝ) := max (|x|-s.height) (s.k*(|x|-s.m)-1)

def body : Set Plane := {p | s.lower p.1 ≤ p.2 ∧ p.2 ≤ s.upper p.1}
def exterior : Set Plane := {p ∈ frontier s.body | -p ∉ s.body}
def inner : Set Plane := {p ∈ frontier s.body | -p ∈ interior s.body}

theorem upper_cont : Continuous s.upper := by unfold upper; fun_prop
theorem lower_cont : Continuous s.lower := by unfold lower; fun_prop

theorem closed_body : IsClosed s.body :=
  (isClosed_le (s.lower_cont.comp continuous_fst) continuous_snd).inter
    (isClosed_le continuous_snd (s.upper_cont.comp continuous_fst))

theorem interior_iff (x y : ℝ) :
    (x,y) ∈ interior s.body ↔ s.lower x < y ∧ y < s.upper x := by
  constructor
  · intro h
    obtain ⟨e,he,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
    have hv (z : ℝ) (hz : |z|<e) : (x,y+z)∈s.body := by
      apply hball
      rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
      simp [show y+z-y=z by ring,hz]
    have h₁ := (hv (e/2) (by rw [abs_of_pos (by positivity)]; linarith)).2
    have h₂ := (hv (-e/2) (by rw [abs_of_neg (by linarith)]; linarith)).1
    exact ⟨by dsimp at h₂; linarith, by dsimp at h₁; linarith⟩
  · intro h
    have op : IsOpen {p : Plane | s.lower p.1<p.2 ∧ p.2< s.upper p.1} :=
      (isOpen_lt (s.lower_cont.comp continuous_fst) continuous_snd).inter
        (isOpen_lt continuous_snd (s.upper_cont.comp continuous_fst))
    apply op.subset_interior_iff.mpr _ h
    exact fun _ hp => ⟨hp.1.le,hp.2.le⟩

theorem frontier_iff (x y : ℝ) :
    (x,y)∈frontier s.body ↔
      (s.lower x≤y ∧ y≤ s.upper x) ∧ (y=s.lower x ∨ y=s.upper x) := by
  rw [frontier,s.closed_body.closure_eq]
  change (s.lower x ≤ y ∧ y ≤ s.upper x) ∧ (x,y)∉interior s.body ↔ _
  rw [s.interior_iff]
  grind

theorem upper_neg (x : ℝ) : s.upper (-x)=s.upper x := by simp [upper]
theorem lower_neg (x : ℝ) : s.lower (-x)=s.lower x := by simp [lower]

theorem reflection_inner (x y : ℝ) :
    (x,y)∈s.inner ↔ (x,y)∈frontier s.body ∧ s.lower x < -y ∧ -y < s.upper x := by
  change ((x,y)∈frontier s.body ∧ (-x,-y)∈interior s.body) ↔ _
  rw [s.interior_iff,s.upper_neg,s.lower_neg]

theorem reflection_exterior (x y : ℝ) :
    (x,y)∈s.exterior ↔ (x,y)∈frontier s.body ∧ (-y< s.lower x ∨ s.upper x < -y) := by
  change ((x,y)∈frontier s.body ∧ ¬(s.lower (-x)≤ -y ∧ -y≤ s.upper (-x))) ↔ _
  rw [s.upper_neg,s.lower_neg]
  grind

theorem mid_pos : 0< s.mid := by unfold mid; have := s.hk; positivity
theorem wing_pos : 0< s.wing := by unfold wing; have := s.hk; positivity
theorem mid_lt_wing : s.mid< s.wing := by
  have hk := s.hk
  unfold mid wing
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith
theorem wing_lt_one : s.wing<1 := by
  have hk := s.hk
  unfold wing
  rw [div_lt_one (by positivity)]
  linarith

theorem wing_identity : (s.k+1)*s.wing=2 := by
  unfold wing
  have h : s.k+1 ≠ 0 := by linarith [s.hk]
  field_simp

theorem mid_identity : s.k*s.mid=1 := by
  unfold mid
  apply mul_one_div_cancel
  linarith [s.hk]

theorem upper_central {x : ℝ} (hx : |x|≤ s.w) : s.upper x=s.height-s.w :=
  min_eq_left (by linarith)
theorem upper_outer {x : ℝ} (hx : s.w≤|x|) : s.upper x=s.height-|x| :=
  min_eq_right (by linarith)
theorem lower_central {x : ℝ} (hx : |x|≤ s.m) : s.lower x=|x|-s.height := by
  apply max_eq_left
  unfold height
  nlinarith [mul_nonneg (sub_nonneg.mpr s.hk.le) (sub_nonneg.mpr hx)]
theorem lower_outer {x : ℝ} (hx : s.m≤|x|) : s.lower x=s.k*(|x|-s.m)-1 := by
  apply max_eq_right
  unfold height
  nlinarith [mul_nonneg (sub_nonneg.mpr s.hk.le) (sub_nonneg.mpr hx)]

theorem slice_nonempty (x : ℝ) : s.lower x ≤ s.upper x ↔ |x| ≤ s.m+s.wing := by
  rcases le_or_gt |x| s.m with hm|hm
  · rw [s.lower_central hm]
    have hw := s.wing_pos
    have hm' := s.hwm
    unfold upper height
    rw [le_min_iff]
    constructor <;> intro h
    · linarith
    · constructor <;> linarith
  · rw [s.upper_outer (s.hwm.le.trans hm.le),s.lower_outer hm.le]
    have hk : 0< s.k+1 := by linarith [s.hk]
    have h := s.wing_identity
    have scale := (mul_le_mul_iff_right₀ hk (b := |x|-s.m) (c := s.wing))
    unfold height
    constructor
    · intro w
      have := scale.mp (by nlinarith only [h,w])
      linarith
    · intro w
      have := scale.mpr (by linarith)
      nlinarith only [this,h]

theorem upper_pos {x : ℝ} (hx : |x|≤ s.m+s.wing) : 0< s.upper x := by
  unfold upper height
  rw [lt_min_iff]
  constructor <;> linarith [s.hwm,s.wing_lt_one]

theorem gap_below (x : ℝ) : s.upper x+s.lower x<0 ↔ |x|< s.w := by
  rcases lt_or_ge |x| s.w with hw|hw
  · rw [s.upper_central hw.le,s.lower_central (hw.le.trans s.hwm.le)]
    constructor <;> intro h <;> linarith
  · rw [s.upper_outer hw]
    rcases le_or_gt |x| s.m with hm|hm
    · rw [s.lower_central hm]
      constructor <;> intro h <;> linarith
    · rw [s.lower_outer hm.le]
      unfold height
      have H := mul_pos (sub_pos.mpr s.hk) (sub_pos.mpr hm)
      constructor <;> intro h <;> nlinarith

theorem gap_above (x : ℝ) : 0< s.upper x+s.lower x ↔ s.m< |x| := by
  rcases le_or_gt |x| s.m with hm|hm
  · rw [s.lower_central hm]
    have h := min_le_right (s.height-s.w) (s.height-|x|)
    change 0 < min (s.height-s.w) (s.height-|x|)+(|x|-s.height) ↔ _
    constructor <;> intro w <;> linarith
  · rw [s.upper_outer (s.hwm.le.trans hm.le),s.lower_outer hm.le]
    unfold height
    have H := mul_pos (sub_pos.mpr s.hk) (sub_pos.mpr hm)
    constructor <;> intro w <;> nlinarith

theorem lower_negative_outer {x : ℝ} (hm : s.m≤|x|) :
    s.lower x<0 ↔ |x|< s.m+s.mid := by
  rw [s.lower_outer hm]
  have hk : 0< s.k := by linarith [s.hk]
  have id := s.mid_identity
  have scale := mul_lt_mul_iff_right₀ hk (b := |x|-s.m) (c := s.mid)
  constructor
  · intro h
    have := scale.mp (by nlinarith only [h,id])
    linarith
  · intro h
    have := scale.mpr (by linarith)
    nlinarith only [this,id]

theorem inner_iff (x y : ℝ) : (x,y)∈s.inner ↔
    (|x|< s.w ∧ y=s.height-s.w) ∨
    (s.m< |x| ∧ |x|< s.m+s.mid ∧ y=s.k*(|x|-s.m)-1) := by
  rw [s.reflection_inner,s.frontier_iff]
  constructor
  · rintro ⟨⟨⟨hl,hu⟩,hy|hy⟩,h₁,h₂⟩
    · have hx := (s.gap_above x).mp (by linarith)
      exact Or.inr ⟨hx,(s.lower_negative_outer hx.le).mp (by linarith),
        hy.trans (s.lower_outer hx.le)⟩
    · have hx := (s.gap_below x).mp (by linarith)
      exact Or.inl ⟨hx,hy.trans (s.upper_central hx.le)⟩
  · rintro (⟨hx,hy⟩|⟨hx,hx',hy⟩)
    · have hu := s.upper_central hx.le
      have h := (s.gap_below x).mpr hx
      have p := s.upper_pos (x := x) (by linarith [s.hwm,s.wing_pos])
      grind
    · have hl := s.lower_outer hx.le
      have h := (s.gap_above x).mpr hx
      have p := (s.lower_negative_outer hx.le).mpr hx'
      grind

theorem exterior_iff (x y : ℝ) : (x,y)∈s.exterior ↔
    (|x|< s.w ∧ y=|x|-s.height) ∨
    (s.m< |x| ∧ |x|≤ s.m+s.wing ∧ y=s.height-|x|) ∨
    (s.m+s.mid< |x| ∧ |x|≤ s.m+s.wing ∧ y=s.k*(|x|-s.m)-1) := by
  rw [s.reflection_exterior,s.frontier_iff]
  have lowerPos (x : ℝ) (h : 0< s.lower x) : s.m+s.mid< |x| := by
    by_cases hm : |x|≤ s.m
    · rw [s.lower_central hm] at h
      unfold height at h
      linarith
    rw [s.lower_outer (by linarith)] at h
    have hk : 0< s.k := by linarith [s.hk]
    have := (mul_lt_mul_iff_right₀ hk (b := s.mid) (c := |x|-s.m)).mp
      (by nlinarith only [h,s.mid_identity])
    linarith
  constructor
  · rintro ⟨⟨⟨hl,hu⟩,hy|hy⟩,hout⟩
    all_goals have bound := (s.slice_nonempty x).mp (hl.trans hu)
    · rcases hout with h|h
      · have hx := lowerPos x (by linarith)
        have hm : s.m< |x| := by linarith [s.mid_pos]
        exact Or.inr (Or.inr ⟨hx,bound,hy.trans (s.lower_outer hm.le)⟩)
      · have hx := (s.gap_below x).mp (by linarith)
        exact Or.inl ⟨hx,hy.trans (s.lower_central (hx.le.trans s.hwm.le))⟩
    · rcases hout with h|h
      · have hx := (s.gap_above x).mp (by linarith)
        exact Or.inr (Or.inl ⟨hx,bound,hy.trans (s.upper_outer (s.hwm.le.trans hx.le))⟩)
      · linarith [s.upper_pos bound]
  · rintro (⟨hx,hy⟩|⟨hx,hx',hy⟩|⟨hx,hx',hy⟩)
    · have hl := s.lower_central (hx.le.trans s.hwm.le)
      have hu := s.upper_pos (x := x) (by linarith [s.hwm,s.wing_pos])
      have h := (s.gap_below x).mpr hx
      grind
    · have hu := s.upper_outer (s.hwm.le.trans hx.le)
      have h := (s.gap_above x).mpr hx
      have nn := (s.slice_nonempty x).mpr hx'
      grind
    · have hm : s.m< |x| := by linarith [s.mid_pos]
      have hk : 0< s.k := by linarith [s.hk]
      have hl := s.lower_outer hm.le
      have h := (mul_lt_mul_iff_right₀ hk (b := s.mid) (c := |x|-s.m)).mpr (by linarith)
      have hpos : 0< s.lower x := by nlinarith only [hl,h,s.mid_identity]
      have nn := (s.slice_nonempty x).mpr hx'
      grind

theorem body_constraints (x y : ℝ) : (x,y) ∈ s.body ↔
    y ≤ s.height-s.w ∧ |x|+y ≤ s.height ∧ |x|-y ≤ s.height ∧
    s.k*|x|-y ≤ s.k*s.m+1 := by
  change max _ _ ≤ y ∧ y ≤ min _ _ ↔ _
  simp only [max_le_iff,le_min_iff]
  constructor
  · rintro ⟨⟨A,B⟩,C,D⟩
    exact ⟨C,by linarith,by linarith,by nlinarith⟩
  · rintro ⟨A,B,C,D⟩
    exact ⟨⟨by linarith,by nlinarith⟩,A,by linarith⟩

theorem convex_body : Convex ℝ s.body := by
  rintro ⟨x,y⟩ h₁ ⟨u,v⟩ h₂ a b ha hb hab
  obtain ⟨A,B,C,D⟩ := (s.body_constraints x y).mp h₁
  obtain ⟨A',B',C',D'⟩ := (s.body_constraints u v).mp h₂
  change (a*x+b*u,a*y+b*v) ∈ s.body
  rw [s.body_constraints]
  have step {x y t : ℝ} (hx : x≤t) (hy : y≤t) : a*x+b*y≤t := by
    calc
      _≤a*t+b*t := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _=t := by rw [←add_mul,hab,one_mul]
  have h : |a*x+b*u|≤a*|x|+b*|u| := by
    simpa [abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] using abs_add_le (a*x) (b*u)
  exact ⟨step A A',by nlinarith only [step B B',h],by nlinarith only [step C C',h],
    by nlinarith only [step D D',mul_le_mul_of_nonneg_left h (show 0≤ s.k by linarith [s.hk])]⟩

theorem compact_body : IsCompact s.body := by
  have hbox : IsCompact (Icc (-(s.m+s.wing)) (s.m+s.wing) ×ˢ Icc (-s.height) s.height) :=
    isCompact_Icc.prod isCompact_Icc
  apply hbox.of_isClosed_subset s.closed_body
  rintro ⟨x,y⟩ h
  have bound := (s.slice_nonempty x).mp (h.1.trans h.2)
  have ⟨h₁,h₂⟩ := abs_le.mp bound
  obtain ⟨A,_,C,_⟩ := (s.body_constraints x y).mp h
  exact ⟨⟨h₁,h₂⟩,⟨by linarith [abs_nonneg x],by linarith [s.hw]⟩⟩

theorem zero_interior : (0 : Plane) ∈ interior s.body := by
  change ((0:ℝ),0) ∈ interior s.body
  rw [s.interior_iff,s.upper_central (by simpa using s.hw.le),
    s.lower_central (by simpa using s.hw.le.trans s.hwm.le)]
  simp only [abs_zero,zero_sub,height]
  constructor <;> linarith [s.hw,s.hwm]
end Shape
end
end Bacher.HeptagonBody

namespace Bacher.HeptagonBody.Shape

open Set MeasureTheory

noncomputable section

private theorem slice_indicator (s : Shape) (x y : ℝ) :
    s.body.indicator Prod.snd (x,y) = (Icc (s.lower x) (s.upper x)).indicator id y := by
  classical
  by_cases h : s.lower x≤y ∧ y≤ s.upper x
  · rw [Set.indicator_of_mem (show (x,y)∈s.body from h),
      Set.indicator_of_mem (show y∈Icc (s.lower x) (s.upper x) from h)]; rfl
  · rw [Set.indicator_of_notMem (show (x,y)∉s.body from h),
      Set.indicator_of_notMem (show y∉Icc (s.lower x) (s.upper x) from h)]

theorem vertical_moment (s : Shape) :
    (∫ p in s.body, p.2) =
       ∫ x in (-(s.m+s.wing))..(s.m+s.wing), (s.upper x^2-s.lower x^2)/2 := by
  let b := s.m+s.wing
  have hb : 0≤b := by dsimp [b]; linarith [s.hw,s.hwm,s.wing_pos]
  have hs := s.closed_body.measurableSet
  have hi : IntegrableOn Prod.snd s.body :=
    continuous_snd.continuousOn.integrableOn_compact s.compact_body
  rw [← integral_indicator hs]
  change (∫ p : ℝ × ℝ, s.body.indicator Prod.snd p ∂volume.prod volume) = _
  rw [integral_prod _ (hi.integrable_indicator hs)]
  have he (x : ℝ) : (∫ y, s.body.indicator Prod.snd (x,y)) =
      (Icc (-b) b).indicator (fun x => (s.upper x^2-s.lower x^2)/2) x := by
    simp only [slice_indicator]
    rw [integral_indicator measurableSet_Icc]
    by_cases h : x∈Icc (-b) b
    · rw [indicator_of_mem h,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le]
      · simp [id,integral_id]
      · exact (s.slice_nonempty x).mpr (abs_le.mpr h)
    · have hn : s.upper x<s.lower x := lt_of_not_ge (fun w => h (abs_le.mp ((s.slice_nonempty x).mp w)))
      simp [Icc_eq_empty_of_lt hn,indicator_of_notMem h]
  simp_rw [he]
  rw [integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (show -(s.m+s.wing)≤ s.m+s.wing by dsimp [b] at hb; linarith)]

theorem vertical_zero (s : Shape) (hh : s.height=Bacher.PlanarHeptagon.height 1 s.k s.w) :
    (∫ p in s.body, p.2)=0 := by
  let F := fun x : ℝ => s.upper x^2-s.lower x^2
  let b := s.m+s.wing
  have hF : Continuous F := (s.upper_cont.pow 2).sub (s.lower_cont.pow 2)
  have heven (x : ℝ) : F (-x)=F x := by simp [F,s.upper_neg,s.lower_neg]
  have H₁ : (∫ x in (0:ℝ)..s.w, F x) = -(s.w^2*(s.height-2*s.w/3)) := by
    have e : (∫ x in (0:ℝ)..s.w, F x) =
        ∫ x in (0:ℝ)..s.w, (-s.w+1*x)*((2*s.height-s.w)+(-1)*x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le s.hw.le] at hx
      have h : |x|=x := abs_of_nonneg hx.1
      dsimp [F]
      rw [s.upper_central (x := x) (by rw [h]; exact hx.2),
        s.lower_central (x := x) (by rw [h]; exact hx.2.trans s.hwm.le),h]
      ring
    rw [e,Bacher.PlanarWingMoments.affine_product_integral]
    ring
  have H₂ : (∫ x in s.w..s.m, F x) = 0 := by
    have e : (∫ x in s.w..s.m, F x) = ∫ _x in s.w..s.m, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le s.hwm.le] at hx
      have h : |x|=x := abs_of_nonneg (s.hw.le.trans hx.1)
      dsimp [F]
      rw [s.upper_outer (x := x) (by rw [h]; exact hx.1),
        s.lower_central (x := x) (by rw [h]; exact hx.2),h]
      ring
    simpa using e
  have H₃ : (∫ x in s.m..b, F x) =
    ∫ u in (0:ℝ)..s.wing, ((1-u)^2-(1-s.k*u)^2) := by
    have e := intervalIntegral.integral_comp_add_left (a := 0) (b := s.wing) F s.m
    simp only [add_zero] at e
    rw [←e]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le s.wing_pos.le] at hx
    have h : |s.m+x|=s.m+x := abs_of_nonneg (by linarith [s.hw,s.hwm,hx.1])
    dsimp [F]
    rw [s.upper_outer (by rw [h]; linarith [s.hwm,hx.1]),
      s.lower_outer (by rw [h]; linarith [hx.1]),h]
    unfold height
    ring
  have half : (∫ x in (0:ℝ)..b, F x)=0 := by
    rw [←intervalIntegral.integral_add_adjacent_intervals
      (hF.intervalIntegrable 0 s.w) (hF.intervalIntegrable s.w b),
      ←intervalIntegral.integral_add_adjacent_intervals
      (hF.intervalIntegrable s.w s.m) (hF.intervalIntegrable s.m b),
      H₁,H₂,H₃,zero_add]
    have h := Bacher.PlanarHeptagon.moment_cancellation (h := 1) (k := s.k) (w := s.w)
      (by norm_num) s.hk s.hw
    simpa [hh,wing] using h
  have evenhalf := intervalIntegral.integral_comp_neg (a := 0) (b := b) F
  simp only [heven,neg_zero,half] at evenhalf
  rw [s.vertical_moment]
  change (∫ x in (-b)..b, F x/2)=0
  rw [intervalIntegral.integral_div,←intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (-b) 0) (hF.intervalIntegrable 0 b),←evenhalf,half]
  norm_num

theorem horizontal_zero (s : Shape) : (∫ p in s.body, p.1)=0 := by
  let e := (MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl ℝ)
  have mp : MeasurePreserving e volume volume :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (MeasurePreserving.id (volume : Measure ℝ))
  have h := mp.setIntegral_preimage_emb e.measurableEmbedding Prod.fst s.body
  have he : e ⁻¹' s.body=s.body := by
    ext ⟨x,y⟩
    change (s.lower (-x)≤y ∧ y≤ s.upper (-x)) ↔ (s.lower x≤y ∧ y≤ s.upper x)
    rw [s.lower_neg,s.upper_neg]
  rw [he] at h
  change (∫ p in s.body, -p.1)=∫ p in s.body, p.1 at h
  rw [integral_neg] at h
  linarith

theorem moment_zero (s : Shape) (hh : s.height=Bacher.PlanarHeptagon.height 1 s.k s.w) :
    (∫ p in s.body, p)=0 := by
  have hi : IntegrableOn (fun p : Plane => p) s.body :=
    continuous_id.continuousOn.integrableOn_compact s.compact_body
  have A := (ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm hi
  have B := (ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm hi
  apply Prod.ext
  · exact A.symm.trans s.horizontal_zero
  · exact B.symm.trans (s.vertical_zero hh)

end
end Bacher.HeptagonBody.Shape

namespace Bacher.HeptagonBody.Shape

open Set

noncomputable section

inductive OutsideEdge | center | top | steep deriving DecidableEq

instance : Fintype OutsideEdge :=
  ⟨{.center,.top,.steep},by intro i; cases i <;> simp⟩

def signed (sign : Bool) (t : ℝ) : ℝ := if sign then t else -t

@[simp] theorem signed_abs (sign : Bool) (t : ℝ) : |signed sign t|=|t| := by
  cases sign <;> simp [signed]

def slope (s : Shape) : OutsideEdge → ℝ
  | .center => 1
  | .top => -1
  | .steep => s.k

def intercept (s : Shape) : OutsideEdge → ℝ
  | .center => -s.height
  | .top => s.height
  | .steep => -s.k*s.m-1

def leftEnd (s : Shape) : OutsideEdge → ℝ
  | .center => 0
  | .top => s.m
  | .steep => s.m+s.mid

def rightEnd (s : Shape) : OutsideEdge → ℝ
  | .center => s.w
  | .top => s.m+s.wing
  | .steep => s.m+s.wing

def ray (sign : Bool) (a b x : ℝ) : Plane := (signed sign x,a*x+b)

def outsideArc (s : Shape) (i : Bool × OutsideEdge) : Set Plane :=
  ray i.1 (s.slope i.2) (s.intercept i.2) '' Ioo (s.leftEnd i.2) (s.rightEnd i.2)

theorem leftEnd_nonneg (s : Shape) (i : OutsideEdge) : 0≤ s.leftEnd i := by
  cases i <;> dsimp [leftEnd] <;> linarith [s.hw,s.hwm,s.mid_pos]

theorem end_lt (s : Shape) (i : OutsideEdge) : s.leftEnd i< s.rightEnd i := by
  cases i <;> dsimp [leftEnd,rightEnd] <;> linarith [s.hw,s.wing_pos,s.mid_lt_wing]

theorem arc_subset (s : Shape) (i : Bool × OutsideEdge) : s.outsideArc i ⊆ s.exterior := by
  rintro _ ⟨t,⟨hl,hr⟩,rfl⟩
  have ht : 0<t := lt_of_le_of_lt (s.leftEnd_nonneg i.2) hl
  rw [ray,s.exterior_iff,signed_abs,abs_of_pos ht]
  obtain ⟨sign,i⟩ := i
  cases i <;> simp only [slope,intercept,leftEnd,rightEnd] at *
  · exact Or.inl ⟨hr,by ring⟩
  · exact Or.inr (Or.inl ⟨hl,hr.le,by ring⟩)
  · exact Or.inr (Or.inr ⟨hl,hr.le,by ring⟩)

theorem arc_disjoint (s : Shape) : Pairwise (fun i j => Disjoint (s.outsideArc i) (s.outsideArc j)) := by
  rintro ⟨i,A⟩ ⟨j,B⟩ hne
  rw [Set.disjoint_left]
  rintro _ ⟨x,⟨hx,hx'⟩,rfl⟩ ⟨y,⟨hy,hy'⟩,he⟩
  have px : 0<x := lt_of_le_of_lt (s.leftEnd_nonneg A) hx
  have py : 0<y := lt_of_le_of_lt (s.leftEnd_nonneg B) hy
  have ex : signed j y=signed i x := congrArg Prod.fst he
  have ey : s.slope B*y+s.intercept B=s.slope A*x+s.intercept A := congrArg Prod.snd he
  have same : j=i := by
    cases i <;> cases j <;> simp_all [signed] <;> linarith
  subst j
  have xy : y=x := by cases i <;> simpa [signed] using ex
  subst y
  change s.leftEnd A<x at hx
  change x< s.rightEnd A at hx'
  change s.leftEnd B<x at hy
  change x< s.rightEnd B at hy'
  have kpos : 0< s.k+1 := by linarith [s.hk]
  have impossible (h : x< s.m+s.wing) :
      s.k*x+(-s.k*s.m-1) ≠ -1*x+s.height := by
    intro heq
    unfold height at heq
    nlinarith only [mul_pos kpos (sub_pos.mpr h),s.wing_identity,heq]
  cases A <;> cases B <;> simp only [leftEnd,rightEnd,slope,intercept] at *
  all_goals first | exact hne rfl | exact impossible hx' ey | exact impossible hy' ey.symm |
    linarith [s.hwm,s.mid_pos]

def innerCap (s : Shape) : Set Plane :=
    (fun t : ℝ => (t,s.height-s.w)) '' Ioo (-s.w) s.w

def innerSide (s : Shape) (b : Bool) : Set Plane :=
    ray b s.k (-s.k*s.m-1) '' Ioo s.m (s.m+s.mid)

theorem inner_union (s : Shape) : s.inner=s.innerCap ∪ s.innerSide false ∪ s.innerSide true := by
  ext ⟨x,y⟩
  rw [s.inner_iff]
  have hm : 0< s.m := lt_trans s.hw s.hwm
  constructor
  · rintro (⟨hx,rfl⟩|⟨hx,hb,hy⟩)
    · exact Or.inl (Or.inl ⟨x,abs_lt.mp hx,rfl⟩)
    · rcases le_or_gt 0 x with h|h
      · rw [abs_of_nonneg h] at hx hb hy
        exact Or.inr ⟨x,⟨hx,hb⟩,by dsimp [ray,signed]; congr 1; nlinarith⟩
      · rw [abs_of_neg h] at hx hb hy
        exact Or.inl (Or.inr ⟨-x,⟨hx,hb⟩,by simp [ray,signed]; nlinarith⟩)
  · rintro ((⟨t,h,e⟩|⟨t,⟨hl,hr⟩,e⟩)|⟨t,⟨hl,hr⟩,e⟩)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact Or.inl ⟨abs_lt.mpr h,rfl⟩
    all_goals
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      simp only [signed_abs,abs_of_pos (lt_trans hm hl)]
      exact Or.inr ⟨hl,hr,by ring⟩

theorem exterior_covered (s : Shape) : s.exterior ⊆
    ⋃ i : Bool × OutsideEdge, ray i.1 (s.slope i.2) (s.intercept i.2) ''
      Icc (s.leftEnd i.2) (s.rightEnd i.2) := by
  rintro ⟨x,y⟩ h
  let sign := decide (0≤x)
  have hs : signed sign |x|=x := by
    by_cases hx : 0≤x
    · simp [signed,sign,hx,abs_of_nonneg hx]
    · simp [signed,sign,hx,abs_of_neg (lt_of_not_ge hx)]
  rcases (s.exterior_iff x y).mp h with ⟨hx,hy⟩|⟨hx,hb,hy⟩|⟨hx,hb,hy⟩
  · exact mem_iUnion.mpr ⟨(sign,.center),|x|,⟨abs_nonneg _,hx.le⟩,
      by ext <;> simp [ray,hs,slope,intercept,hy]; ring⟩
  · exact mem_iUnion.mpr ⟨(sign,.top),|x|,⟨hx.le,hb⟩,
      by ext <;> simp [ray,hs,slope,intercept,hy]; ring⟩
  · exact mem_iUnion.mpr ⟨(sign,.steep),|x|,⟨hx.le,hb⟩,
      by ext <;> simp [ray,hs,slope,intercept,hy]; ring⟩

end
end Bacher.HeptagonBody.Shape

namespace Bacher.HeptagonChart

open Set MeasureTheory
open scoped ENNReal

noncomputable section

abbrev Plane := ℝ × ℝ
abbrev E := EuclideanSpace ℝ (Fin 2)

def point (x y : ℝ) : E := WithLp.toLp 2 ![x,y]

@[simp] theorem coordinate_zero (x y : ℝ) : point x y 0=x := rfl
@[simp] theorem coordinate_one (x y : ℝ) : point x y 1=y := rfl

def chart (a : ℝ) (ha : a ≠ 0) : Plane ≃L[ℝ] E :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun p => point (a*p.1) p.2
    invFun := fun p => (p 0/a,p 1)
    left_inv := by rintro ⟨x,y⟩; simp [ha]
    right_inv := by
      intro p
      ext i
      fin_cases i <;> simp
      field_simp
    map_add' := by
      rintro ⟨x,y⟩ ⟨z,w⟩
      ext i
      fin_cases i <;> simp [point,mul_add]
    map_smul' := by
      rintro c ⟨x,y⟩
      ext i
      fin_cases i <;> simp [point,mul_left_comm] }

def line (a s t x : ℝ) : E := point (a*x) (s*x+t)

theorem line_eq (a s t : ℝ) :
    line a s t = (AffineMap.lineMap (point 0 t) (point a (s+t)) : ℝ → E) := by
  funext x
  rw [AffineMap.lineMap_apply_module]
  ext i
  fin_cases i <;> simp [line,point] <;> ring

theorem line_dist (a s t : ℝ) : dist (point 0 t) (point a (s+t))=Real.sqrt (a^2+s^2) := by
  simp [EuclideanSpace.dist_eq,Fin.sum_univ_two,point,Real.dist_eq]

theorem line_measure (a s t : ℝ) (S : Set ℝ) :
    μH[1] (line a s t '' S) = ENNReal.ofReal (Real.sqrt (a^2+s^2))*volume S := by
  rw [line_eq,hausdorffMeasure_lineMap_image,hausdorffMeasure_real]
  change ((nndist (point 0 t) (point a (s+t)) : ℝ≥0∞)*volume S) = _
  rw [← ENNReal.ofReal_coe_nnreal]
  simp [line_dist]

theorem measurable_line_image {a s t : ℝ} (ha : a≠0) {S : Set ℝ} (hS : MeasurableSet S) :
    MeasurableSet (line a s t '' S) := by
  have e : line a s t '' S = (fun p : E => p 0/a) ⁻¹' S ∩ {p : E | p 1=s*(p 0/a)+t} := by
    ext p
    constructor
    · rintro ⟨x,hx,rfl⟩
      simpa [line,ha] using hx
    · rintro ⟨hx,hy⟩
      refine ⟨p 0/a,hx,?_⟩
      ext i
      fin_cases i <;> simp [line] <;> first | exact hy.symm | field_simp
  rw [e]
  exact (hS.preimage (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet

end
end Bacher.HeptagonChart

namespace Bacher.HeptagonBody.Shape

open Set MeasureTheory Bacher.HeptagonChart
open scoped ENNReal

noncomputable section

theorem chart_ray_image {a : ℝ} (ha : a≠0) (b : Bool) (k h : ℝ) (S : Set ℝ) :
    chart a ha '' (ray b k h '' S) = line (signed b a) k h '' S := by
  rw [image_image]
  congr 1
  funext x
  change point (a*signed b x) (k*x+h)=point (signed b a*x) (k*x+h)
  cases b <;> simp [signed]

theorem ray_length {a : ℝ} (ha : a≠0) (b : Bool) (k h : ℝ) (S : Set ℝ) :
    μH[1] (chart a ha '' (ray b k h '' S)) =
    ENNReal.ofReal (Real.sqrt (a^2+k^2))*volume S := by
  rw [chart_ray_image ha,line_measure]
  cases b <;> simp [signed]

theorem measurable_ray {a : ℝ} (ha : a≠0) (b : Bool) (k h : ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) : MeasurableSet (chart a ha '' (ray b k h '' S)) := by
  rw [chart_ray_image ha]
  exact measurable_line_image (by cases b <;> simp [signed,ha]) hS

def edgeLength (s : Shape) (a : ℝ) (i : OutsideEdge) : ℝ :=
  (s.rightEnd i-s.leftEnd i)*Real.sqrt (a^2+s.slope i^2)

theorem outside_arc_length (s : Shape) {a : ℝ} (ha : a≠0) (i : Bool × OutsideEdge) :
    μH[1] (chart a ha '' s.outsideArc i) = ENNReal.ofReal (s.edgeLength a i.2) := by
  rw [outsideArc,ray_length,Real.volume_Ioo,← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  simp only [edgeLength,mul_comm]

theorem outer_lower (s : Shape) {a : ℝ} (ha : a≠0) :
    ENNReal.ofReal (2*((s.w+s.wing)*Real.sqrt (a^2+1)
      +(s.wing-s.mid)*Real.sqrt (a^2+s.k^2))) ≤ μH[1] (chart a ha '' s.exterior) := by
  let E := fun i : Bool × OutsideEdge => chart a ha '' s.outsideArc i
  have small : (⋃ i, E i) ⊆ chart a ha '' s.exterior :=
    iUnion_subset (fun i => image_mono (s.arc_subset i))
  have dis : Pairwise (fun i j => Disjoint (E i) (E j)) := by
    intro i j h
    exact Set.disjoint_image_of_injective (chart a ha).injective (s.arc_disjoint h)
  have mb (i : Bool × OutsideEdge) : MeasurableSet (E i) :=
    measurable_ray ha i.1 _ _ measurableSet_Ioo
  have hl := measure_mono (μ := μH[1]) small
  rw [measure_iUnion dis mb,tsum_fintype] at hl
  simp only [E,s.outside_arc_length ha] at hl
  have np (i : Bool × OutsideEdge) : 0≤ s.edgeLength a i.2 :=
    mul_nonneg (sub_nonneg.mpr (s.end_lt i.2).le) (Real.sqrt_nonneg _)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => np i)] at hl
  have univE : (Finset.univ : Finset OutsideEdge)={.center,.top,.steep} := rfl
  convert hl using 2
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp [univE,edgeLength,rightEnd,leftEnd,slope]
  ring

theorem outer_finite (s : Shape) {a : ℝ} (ha : a≠0) :
    μH[1] (chart a ha '' s.exterior)≠⊤ := by
  have hs := image_mono (f := chart a ha) s.exterior_covered
  rw [Set.image_iUnion] at hs
  apply ne_top_of_le_ne_top _ ((measure_mono (μ := μH[1]) hs).trans (measure_iUnion_le _))
  rw [tsum_fintype]
  simp only [ray_length,Real.volume_Icc]
  exact ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)

theorem inner_upper (s : Shape) {a : ℝ} (ha : 0<a) :
    μH[1] (chart a ha.ne' '' s.inner) ≤
    ENNReal.ofReal (2*(s.w*a+s.mid*Real.sqrt (a^2+s.k^2))) := by
  rw [s.inner_union,image_union,image_union]
  have A : μH[1] (chart a ha.ne' '' s.innerCap) =
      ENNReal.ofReal (2*s.w*a) := by
    have e : s.innerCap=ray true 0 (s.height-s.w) '' Ioo (-s.w) s.w := by
      change (fun x => (x,s.height-s.w)) '' _ =
        (fun x => (signed true x,0*x+(s.height-s.w))) '' _
      simp [signed]
    rw [e,ray_length,Real.volume_Ioo,← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    rw [show a^2+(0:ℝ)^2=a^2 by ring,Real.sqrt_sq ha.le]
    congr 1
    ring
  have B (b : Bool) : μH[1] (chart a ha.ne' '' s.innerSide b) =
      ENNReal.ofReal (s.mid*Real.sqrt (a^2+s.k^2)) := by
    rw [innerSide,ray_length,Real.volume_Ioo,← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    simp [mul_comm]
  have hX := measure_union_le (μ := μH[1]) (chart a ha.ne' '' s.innerCap)
    (chart a ha.ne' '' s.innerSide false)
  have hY := measure_union_le (μ := μH[1])
    (chart a ha.ne' '' s.innerCap ∪ chart a ha.ne' '' s.innerSide false)
    (chart a ha.ne' '' s.innerSide true)
  apply (hY.trans (add_le_add_left hX _)).trans_eq
  have hw := s.hw
  have hm := s.mid_pos
  rw [A,B,B,←ENNReal.ofReal_add (by positivity) (by positivity),
    ←ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

theorem inner_positive (s : Shape) {a : ℝ} (ha : 0<a) :
    0<μH[1] (chart a ha.ne' '' s.inner) := by
  have sub : ray true 0 (s.height-s.w) '' Ioo (-s.w) s.w ⊆ s.inner := by
    rw [s.inner_union]
    intro p h
    apply Or.inl (Or.inl _)
    simpa [innerCap,ray,signed] using h
  have hh := measure_mono (μ := μH[1]) (image_mono (f := chart a ha.ne') sub)
  rw [ray_length,Real.volume_Ioo] at hh
  apply lt_of_lt_of_le _ hh
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (by positivity))).ne'
    (ENNReal.ofReal_pos.mpr (by linarith [s.hw])).ne'

end
end Bacher.HeptagonBody.Shape

namespace Bacher.HeptagonSharpness

open Set MeasureTheory HeptagonBody HeptagonChart
open scoped ENNReal

noncomputable section

private theorem height_admissible {n : ℝ} (hn : 3≤n) :
    1/n^2 < PlanarHeptagon.height 1 n (1/n^2)-1 := by
  let z := n-3
  have hz : 0≤z := sub_nonneg.mpr hn
  have hn' : n=z+3 := by unfold z; ring
  rw [hn']
  unfold PlanarHeptagon.height
  field_simp
  ring_nf
  linarith only [hz,pow_nonneg hz 2,pow_nonneg hz 3,pow_nonneg hz 4,
    pow_nonneg hz 5,pow_nonneg hz 6,pow_nonneg hz 7]

def family (n : ℝ) (hn : 3≤n) : Shape where
  k := n
  m := PlanarHeptagon.height 1 n (1/n^2)-1
  w := 1/n^2
  hk := by linarith
  hw := by positivity
  hwm := height_admissible hn

private theorem centered (s : Shape) {a : ℝ} (ha : a ≠ 0)
    (hh : s.height=PlanarHeptagon.height 1 s.k s.w) :
    (∫ p in chart a ha '' s.body, p) = 0 := by
  let e := chart a ha
  let : (volume : Measure HeptagonBody.Plane).IsAddHaarMeasure := by
    change ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure
    infer_instance
  obtain ⟨c,_,hc⟩ := e.symm.toLinearEquiv.toLinearMap.exists_map_addHaar_eq_smul_addHaar
    volume volume e.symm.surjective
  have mapEq : Measure.map e.symm volume=c • volume := hc
  have ch := e.symm.toHomeomorph.isClosedEmbedding.setIntegral_map (μ := volume)
    (f := fun q : HeptagonBody.Plane => e q) s.body
  change (∫ q in s.body, e q ∂Measure.map e.symm volume) =
    ∫ p in e.symm ⁻¹' s.body, e (e.symm p) at ch
  rw [mapEq] at ch
  simp only [e.apply_symm_apply,Measure.restrict_smul,integral_smul_measure] at ch
  have hi : IntegrableOn (fun p : HeptagonBody.Plane => p) s.body :=
    continuous_id.continuousOn.integrableOn_compact s.compact_body
  have hzero := e.toContinuousLinearMap.integral_comp_comm hi
  change (∫ p in s.body, e p) = e (∫ p in s.body, p) at hzero
  rw [s.moment_zero hh,map_zero] at hzero
  rw [hzero,smul_zero] at ch
  change (∫ p in e '' s.body, p)=0
  simpa only [e.image_eq_preimage_symm] using ch.symm

private theorem map_frontier (e : HeptagonBody.Plane ≃L[ℝ] E) (C : Set HeptagonBody.Plane) :
    e '' frontier C=frontier (e '' C) := e.toHomeomorph.image_frontier C

private theorem map_interior (e : HeptagonBody.Plane ≃L[ℝ] E) (C : Set HeptagonBody.Plane) :
    e '' interior C=interior (e '' C) := e.toHomeomorph.image_interior C

private theorem outer_transport (s : Shape) {a : ℝ} (ha : a≠0) :
    {p ∈ frontier (chart a ha '' s.body) | -p∉chart a ha '' s.body} =
    chart a ha '' s.exterior := by
  let e := chart a ha
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  change (e x ∈ frontier (e '' s.body) ∧ -e x∉e '' s.body) ↔ e x∈e '' s.exterior
  rw [←map_frontier,←e.map_neg]
  simp only [e.injective.mem_set_image]
  rfl

private theorem inner_transport (s : Shape) {a : ℝ} (ha : a≠0) :
    {p ∈ frontier (chart a ha '' s.body) | -p∈interior (chart a ha '' s.body)} =
    chart a ha '' s.inner := by
  let e := chart a ha
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  change (e x ∈ frontier (e '' s.body) ∧ -e x∈interior (e '' s.body)) ↔ e x∈e '' s.inner
  rw [←map_frontier,←map_interior,←e.map_neg]
  simp only [e.injective.mem_set_image]
  rfl

theorem sharpness (r : ℝ) (hr : r<3) : ∃ C : Set E,
    IsCompact C ∧ Convex ℝ C ∧ (0:E)∈interior C ∧ (∫ x in C, x)=0 ∧
    0<(μH[1] {p ∈ frontier C | -p∈interior C}).toReal ∧
    r < (μH[1] {p ∈ frontier C | -p∉C}).toReal /
      (μH[1] {p ∈ frontier C | -p∈interior C}).toReal := by
  let R := max r 0
  have hR : R<3 := max_lt hr (by norm_num)
  have hR0 : 0≤R := le_max_right .. 
  obtain ⟨N,hN⟩ := exists_nat_gt (max 3 (9/(3-R)))
  let n : ℝ := N
  have hn : 3≤n := (lt_of_le_of_lt (le_max_left ..) hN).le
  have hn0 : 0<n := by linarith
  have rn : 9/(3-R)<n := lt_of_le_of_lt (le_max_right ..) hN
  have hratio : R<PlanarHeptagon.lengthRatio n := by
    have hh := (div_lt_iff₀ (sub_pos.mpr hR)).mp rn
    have hdiv : 9/n<3-R := (div_lt_iff₀ hn0).mpr (by nlinarith)
    exact lt_trans (by linarith) (PlanarHeptagon.ratio_lower_estimate (by linarith))
  let s := family n hn
  have ha : 0<n^2 := by positivity
  let e := chart (n^2) ha.ne'
  refine ⟨e '' s.body,s.compact_body.image e.continuous,s.convex_body.linear_image
      e.toLinearEquiv.toLinearMap,?_,centered s ha.ne' ?_,?_,?_⟩
  · rw [←map_interior]
    exact ⟨0,s.zero_interior,map_zero e⟩
  · dsimp [s,family,Shape.height]
    ring
  · rw [inner_transport]
    exact ENNReal.toReal_pos (s.inner_positive ha).ne'
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (s.inner_upper ha))
  · rw [inner_transport,outer_transport]
    have fe := s.outer_finite ha.ne'
    have fi := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (s.inner_upper ha)
    have pos := ENNReal.toReal_pos (s.inner_positive ha).ne' fi
    have hL := ENNReal.toReal_mono fe (s.outer_lower ha.ne')
    have hU := ENNReal.toReal_mono ENNReal.ofReal_ne_top (s.inner_upper ha)
    let A := Real.sqrt (n^4+1)
    let B := Real.sqrt (n^4+n^2)
    have hp : 0≤(s.w+s.wing)*Real.sqrt ((n^2)^2+1)+
      (s.wing-s.mid)*Real.sqrt ((n^2)^2+s.k^2) := by
      have := s.hw
      have := s.wing_pos
      have := s.mid_lt_wing
      positivity
    rw [ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hp)] at hL
    rw [ENNReal.toReal_ofReal (by have := s.hw; have := s.mid_pos; positivity)] at hU
    have n4 : (n^2)^2 = n^4 := by ring
    change R<((1/n^2+2/(n+1))*A+(2/(n+1)-1/n)*B)/(1+B/n) at hratio
    have de : 0<1+B/n := by dsimp [B]; positivity
    have hgap := (lt_div_iff₀ de).mp hratio
    change _ ≤ 2*(1/n^2*n^2+1/n*Real.sqrt ((n^2)^2+n^2)) at hU
    change 2*((1/n^2+2/(n+1))*Real.sqrt ((n^2)^2+1)+
      (2/(n+1)-1/n)*Real.sqrt ((n^2)^2+n^2)) ≤ _ at hL
    rw [n4] at hL hU
    rw [one_div_mul_cancel (ne_of_gt ha)] at hU
    change _ ≤ 2*(1+1/n*B) at hU
    change 2*((1/n^2+2/(n+1))*A+(2/(n+1)-1/n)*B) ≤ _ at hL
    apply (le_max_left r 0).trans_lt ((lt_div_iff₀ pos).mpr ?_)
    calc
      _ ≤ R * (2*(1+1/n*B)) := mul_le_mul_of_nonneg_left hU hR0
      _ < 2*((1/n^2+2/(n+1))*A+(2/(n+1)-1/n)*B) := by
        rw [show 1/n*B=B/n by ring]
        linarith
      _ ≤ _ := hL

end
end Bacher.HeptagonSharpness




/-! MathOverflow 60191. Roland Bacher's planar boundary ratio on the full class
of compact, full-dimensional nonsymmetric convex polygons with centroid zero.
The Euclidean lengths below exclude all shared boundary portions. -/

namespace Bacher.PlanarCrofton
open Set MeasureTheory Real
open scoped Pointwise ENNReal
noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 2)

def project (θ : ℝ) (x : E) := x 0*cos θ+x 1*sin θ

theorem abs_cos_integral (φ : ℝ) : (∫θ in (0:ℝ)..π,|cos (θ-φ)|)=2 := by
  let f := fun t : ℝ => |cos t|
  have periodic : Function.Periodic f π := fun x => by simp [f,cos_add_pi]
  have h := periodic.intervalIntegral_add_eq (-φ) (-(π/2))
  have s := intervalIntegral.integral_comp_sub_right (a:=(0:ℝ)) (b:=π) f φ
  rw [show -φ+π=π-φ by ring,show -(π/2)+π=π/2 by ring] at h
  rw [zero_sub,h] at s
  change (∫θ in (0:ℝ)..π,f (θ-φ))=2
  rw [s]
  have eq : (∫x in -(π/2)..(π/2),f x)=∫x in -(π/2)..(π/2), cos x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith [pi_pos] : -(π/2)≤π/2)] at hx
    exact abs_of_nonneg (cos_nonneg_of_mem_Icc hx)
  rw [eq,integral_cos]
  norm_num

theorem angular (x y : ℝ) : (∫θ in (0:ℝ)..π,|x*cos θ+y*sin θ|)=2*sqrt (x^2+y^2) := by
  let z : ℂ := ⟨x,y⟩
  have cx : ‖z‖*cos z.arg=x := Complex.norm_mul_cos_arg z
  have sy : ‖z‖*sin z.arg=y := Complex.norm_mul_sin_arg z
  have intro' (θ : ℝ) : |x*cos θ+y*sin θ|=‖z‖*|cos (θ-z.arg)| := by
    rw [←abs_of_nonneg (norm_nonneg z),←abs_mul]
    congr 1
    rw [cos_sub,mul_add,←cx,←sy]
    ring
  simp_rw [intro']
  rw [intervalIntegral.integral_const_mul,abs_cos_integral]
  have eq : ‖z‖=sqrt (x^2+y^2) := by simp [Complex.norm_def,Complex.normSq_apply,z,pow_two]
  rw [eq,mul_comm]

theorem project_lineMap (a b : E) (θ s : ℝ) :
    project θ (AffineMap.lineMap a b s)=project θ a+(project θ b-project θ a)*s := by
  rw [AffineMap.lineMap_apply_module]
  simp [project,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

theorem projected_line_set (a b : E) (θ : ℝ) (S : Set ℝ) :
    project θ '' ((AffineMap.lineMap a b : ℝ → E) '' S)=
    project θ a +ᵥ ((project θ b-project θ a) • S) := by
  ext y
  let k := project θ b-project θ a
  constructor
  · rintro ⟨z,⟨s,hs,rfl⟩,rfl⟩
    exact ⟨k*s,⟨s,hs,rfl⟩,(project_lineMap a b θ s).symm⟩
  · rintro ⟨u,⟨s,hs,rfl⟩,rfl⟩
    exact ⟨_,⟨s,hs,rfl⟩,project_lineMap a b θ s⟩

theorem projected_line (a b : E) (θ : ℝ) (S : Set ℝ) :
    volume.real (project θ '' ((AffineMap.lineMap a b : ℝ → E) '' S)) =
      |project θ b-project θ a| * volume.real S := by
  rw [projected_line_set,measureReal_def,measure_vadd,Measure.addHaar_smul,ENNReal.toReal_mul]
  simp [measureReal_def]

/-- The planar Crofton formula on every subset of every Euclidean segment.
The parameter set may be an arbitrary Borel subset or even nonmeasurable. -/
theorem line_crofton (a b : E) (S : Set ℝ) :
    (∫θ in (0:ℝ)..π, volume.real (project θ '' ((AffineMap.lineMap a b : ℝ → E) '' S))) =
      2*(μH[1] ((AffineMap.lineMap a b : ℝ → E) '' S)).toReal := by
  simp_rw [projected_line]
  rw [intervalIntegral.integral_mul_const,hausdorffMeasure_lineMap_image,hausdorffMeasure_real]
  change _=2*(((nndist a b : ℝ≥0∞)*volume S).toReal)
  rw [ENNReal.toReal_mul]
  have e (θ : ℝ) : project θ b-project θ a=(b 0-a 0)*cos θ+(b 1-a 1)*sin θ := by
    unfold project
    ring
  simp_rw [e]
  rw [angular]
  have d : dist a b=sqrt ((b 0-a 0)^2+(b 1-a 1)^2) := by
    simp [EuclideanSpace.dist_eq,Fin.sum_univ_two,Real.dist_eq]
    congr 1
    ring
  change 2*_ * (volume S).toReal=2*((dist a b)*(volume S).toReal)
  rw [d]
  ring

end
end Bacher.PlanarCrofton

namespace Bacher.PlanarCrofton
open Set MeasureTheory Real
open scoped ENNReal
noncomputable section

/-- Additive Cauchy-Crofton for finitely many marked Borel parts of straight
edges. Pieces may meet on Hausdorff-null sets, including shared endpoints.
Their projected lengths are added with multiplicity. -/
theorem polygon_crofton {ι : Type*} (edges : Finset ι) (a b : ι→E) (S : ι→Set ℝ)
    (bounded : ∀i∈edges,S i⊆Icc 0 1)
    (measurable : ∀i∈edges,MeasurableSet ((AffineMap.lineMap (a i) (b i) : ℝ→E) '' S i))
    (pairwise : (edges : Set ι).Pairwise (fun i j => AEDisjoint μH[1]
      ((AffineMap.lineMap (a i) (b i) : ℝ→E) '' S i) ((AffineMap.lineMap (a j) (b j) : ℝ→E) '' S j))) :
    (∫θ in (0:ℝ)..π, ∑i∈edges, volume.real (project θ '' ((AffineMap.lineMap (a i) (b i) : ℝ→E) '' S i))) =
      2*(μH[1] (⋃i∈edges,(AffineMap.lineMap (a i) (b i) : ℝ→E) '' S i)).toReal := by
  let piece (i : ι) := (AffineMap.lineMap (a i) (b i) : ℝ→E) '' S i
  have int (i : ι) : IntervalIntegrable (fun θ => volume.real (project θ '' piece i)) volume 0 π := by
    dsimp only [piece]
    simp_rw [projected_line]
    exact Continuous.intervalIntegrable (by unfold project; fun_prop) _ _
  have fin (i : ι) (hi : i∈edges) : μH[1] (piece i)≠⊤ := by
    dsimp only [piece]
    rw [hausdorffMeasure_lineMap_image,hausdorffMeasure_real]
    change (nndist (a i) (b i) : ℝ≥0∞)*volume (S i)≠⊤
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top ((measure_mono (bounded i hi)).trans_lt isCompact_Icc.measure_lt_top).ne
  change (∫θ in (0:ℝ)..π,∑i∈edges,volume.real (project θ '' piece i))=2*μH[1].real (⋃i∈edges,piece i)
  rw [intervalIntegral.integral_finset_sum (fun i _ => int i),
    measureReal_biUnion_finset₀ pairwise (fun i h => (measurable i h).nullMeasurableSet) fin,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => line_crofton (a i) (b i) (S i)

end
end Bacher.PlanarCrofton

/-! Exact weighted areas and component aggregation in the planar reflection proof. -/



namespace Bacher.PlanarCumulative
open MeasureTheory Set
noncomputable section

/-- Lebesgue length already encountered in S when sweeping from left to right. -/
def cumulative (S : Set ℝ) (x : ℝ) : ℝ := (volume.restrict S).real (Iic x)

private theorem finiteRestrict {S : Set ℝ} (hf : volume S≠⊤) : IsFiniteMeasure (volume.restrict S) :=
  ⟨by simpa using hf.lt_top⟩

theorem cumulative_mono {S : Set ℝ} (hf : volume S≠⊤) : Monotone (cumulative S) := by
  letI := finiteRestrict hf
  exact fun _ _ h => measureReal_mono (Iic_subset_Iic.mpr h)

theorem cumulative_diff {S : Set ℝ} (hf : volume S≠⊤) {x y : ℝ} (h : x≤y) :
    cumulative S y-cumulative S x=(volume.restrict S).real (Ioc x y) := by
  letI := finiteRestrict hf
  have d : Disjoint (Iic x) (Ioc x y) := Set.disjoint_left.mpr (fun _ ha hb => hb.1.not_ge ha)
  have u := measureReal_union (μ:=volume.restrict S) d measurableSet_Ioc
  rw [Iic_union_Ioc_eq_Iic h] at u
  unfold cumulative
  linarith

theorem cumulative_lipschitz {S : Set ℝ} (hf : volume S≠⊤) : LipschitzWith 1 (cumulative S) := by
  have one {x y : ℝ} (h : x≤y) : dist (cumulative S x) (cumulative S y) ≤ dist x y := by
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ((cumulative_mono hf) h)),neg_sub,
      Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr h),neg_sub,cumulative_diff hf h,
      measureReal_restrict_apply measurableSet_Ioc,←Real.volume_real_Ioc_of_le h]
    exact measureReal_mono inter_subset_left (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one,one_mul]
  rcases le_total x y with h|h
  · exact one h
  · simpa [dist_comm] using one h

/-- Sweeping any bounded measurable set parametrizes its own length measure
uniformly, including sets with infinitely many gaps. -/
theorem uniform {S : Set ℝ} (hs : MeasurableSet S) {a b : ℝ} (hab : a≤b) (sub : S⊆Icc a b) :
    Measure.map (cumulative S) (volume.restrict S)=volume.restrict (Ioc 0 (volume.real S)) := by
  classical
  let μ : Measure ℝ := volume.restrict S
  let F := cumulative S
  let L := volume.real S
  have hf : volume S≠⊤ := ((measure_mono sub).trans_lt isCompact_Icc.measure_lt_top).ne
  letI : IsFiniteMeasure μ := finiteRestrict hf
  have mono : Monotone F := cumulative_mono hf
  have ct : Continuous F := (cumulative_lipschitz hf).continuous
  have za : F a=0 := by
    have eq : volume (Iic a ∩ S)=0 := measure_mono_null (t:={a}) (fun x hx => by
      exact Set.mem_singleton_iff.mpr (le_antisymm hx.1 (sub hx.2).1)) (measure_singleton _)
    simp [F,cumulative,measureReal_def,Measure.restrict_apply measurableSet_Iic,eq]
  have zb : F b=L := by
    rw [show F b=volume.real (Iic b∩S) from measureReal_restrict_apply measurableSet_Iic]
    exact congrArg _ (inter_eq_right.mpr (fun x hx => (sub hx).2))
  change Measure.map F μ=volume.restrict (Ioc 0 L)
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply ct.measurable measurableSet_Iic,Measure.restrict_apply measurableSet_Iic]
  by_cases neg : t<0
  · have e : F ⁻¹' Iic t=∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
      have non : 0≤F x := measureReal_nonneg
      exact neg.not_ge (non.trans hx)
    have empty : Iic t∩Ioc 0 L=∅ := eq_empty_iff_forall_notMem.mpr fun _ h => neg.not_gt (h.2.1.trans_le h.1)
    simp [e,empty]
  by_cases endpt : L≤t
  · have e : F ⁻¹' Iic t∩S=S := inter_eq_right.mpr (fun x hx => by
      change F x≤t
      exact (mono (sub hx).2).trans (zb.le.trans endpt))
    change volume.restrict S (F ⁻¹' Iic t)=_
    rw [Measure.restrict_apply' hs,e,inter_eq_right.mpr (show Ioc 0 L⊆Iic t from fun _ h => h.2.trans endpt)]
    simp [Real.volume_Ioc,L,measureReal_def,ENNReal.ofReal_toReal hf]
  obtain ⟨w,hw,wt⟩ := intermediate_value_Icc hab ct.continuousOn
    (show t∈Icc (F a) (F b) by rw [za,zb]; exact ⟨le_of_not_gt neg,le_of_not_ge endpt⟩)
  let A := Icc a b ∩ F ⁻¹' {t}
  have compact : IsCompact A := isCompact_Icc.inter_right (isClosed_singleton.preimage ct)
  have m := compact.sSup_mem (show A.Nonempty from ⟨w,hw,wt⟩)
  have ft : F (sSup A)=t := m.2
  have eq : F ⁻¹' Iic t∩S=Iic (sSup A)∩S := by
    ext x
    simp only [mem_inter_iff,mem_preimage,mem_Iic]
    constructor
    · rintro ⟨h,hx⟩
      refine ⟨?_,hx⟩
      by_contra! bad
      exact bad.not_ge (le_csSup compact.bddAbove (show x∈A from
        ⟨sub hx,le_antisymm h (ft ▸ mono bad.le)⟩))
    · exact fun h => ⟨(mono h.1).trans ft.le,h.2⟩
  have eμ : μ (F ⁻¹' Iic t)=μ (Iic (sSup A)) := by
    simp only [μ,Measure.restrict_apply' hs,eq]
  rw [eμ,Iic_inter_Ioc_of_le (le_of_not_ge endpt),Real.volume_Ioc,sub_zero]
  exact (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm.trans (congrArg ENNReal.ofReal ft)

theorem polynomial_sweep {S : Set ℝ} (hs : MeasurableSet S) {a b c : ℝ} (hab : a≤b) (sub : S⊆Icc a b) :
    (∫ x in S,(c-cumulative S x)*(volume.real S-cumulative S x)) =
      Bacher.PlanarWingMoments.componentMoment c (volume.real S) := by
  let L := volume.real S
  let f := fun t : ℝ => (c-t)*(L-t)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have fin : volume S≠⊤ := ((measure_mono sub).trans_lt isCompact_Icc.measure_lt_top).ne
  have changeVar := integral_map (μ:=volume.restrict S)
    (cumulative_lipschitz fin).continuous.aemeasurable hf.aestronglyMeasurable
  rw [uniform hs hab sub] at changeVar
  change (∫x in S, f (cumulative S x))=_
  rw [←changeVar,←intervalIntegral.integral_of_le (show (0:ℝ)≤L from measureReal_nonneg)]
  have e : f=(fun x => (c+(-1)*x)*(L+(-1)*x)) := by funext; simp [f,sub_eq_add_neg]
  rw [e,Bacher.PlanarWingMoments.affine_product_integral]
  unfold Bacher.PlanarWingMoments.componentMoment
  dsimp [L]
  ring

end
end Bacher.PlanarCumulative

namespace Bacher.PlanarMismatchMoment
open MeasureTheory Set Bacher.PlanarCumulative Bacher.PlanarWingMoments
noncomputable section

def positiveSet (a b : ℝ) (H : ℝ → ℝ) := {x | x∈Icc a b ∧ 0<H x}

theorem measurable_positive {H : ℝ → ℝ} {a b : ℝ} (cont : ContinuousOn H (Icc a b)) :
    MeasurableSet (positiveSet a b H) := by
  have e : positiveSet a b H=Icc a b \ (Icc a b∩H ⁻¹' Iic 0) := by
    ext x
    simp only [positiveSet,mem_setOf_eq,Set.mem_sdiff,mem_inter_iff,mem_preimage,mem_Iic]
    by_cases h : x∈Icc a b <;> simp [h]
  rw [e]
  exact measurableSet_Icc.diff (cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).measurableSet

/-- One-sided secant control forces a full interval of positive mismatch to
the right of x. Its length dominates H(x), with no component enumeration. -/
theorem pointwise {H : ℝ → ℝ} {a b c x : ℝ} (ac : -c≤a)
    (slope : ∀ x∈Icc a b, ∀y∈Icc a b, x≤y → H x-H y≤y-x)
    (hb : H b≤0 ∨ c≤b) (hx : x∈positiveSet a b H)
    (small : volume.real (positiveSet a b H)≤c) :
    -(x*H x) ≤ (c-cumulative (positiveSet a b H) x)*
      (volume.real (positiveSet a b H)-cumulative (positiveSet a b H) x) := by
  let S := positiveSet a b H
  let μ : Measure ℝ := volume.restrict S
  have sx : x∈S := hx
  obtain ⟨⟨ax,xb⟩,px⟩ := hx
  have sub : S⊆Icc a b := fun _ h => h.1
  have hf : volume S≠⊤ := ((measure_mono sub).trans_lt isCompact_Icc.measure_lt_top).ne
  letI : IsFiniteMeasure μ := ⟨by simpa [μ] using hf.lt_top⟩
  have add : cumulative S x+μ.real (Ioi x)=volume.real S := by
    have h := measureReal_union (μ:=μ) (s₁:=Iic x) (s₂:=Ioi x)
      (Set.disjoint_left.mpr fun z a b => (show x<z from b).not_ge (show z≤x from a)) measurableSet_Ioi
    have u : Iic x∪Ioi x=univ := by ext y; simp [le_or_gt]
    rw [u] at h
    simpa [μ,cumulative] using h.symm
  have ff : cumulative S x≤volume.real S := by
    have n : 0≤μ.real (Ioi x) := measureReal_nonneg
    linarith
  by_cases nx : 0≤x
  · exact (neg_nonpos.mpr (mul_nonneg nx px.le)).trans
      (mul_nonneg (sub_nonneg.mpr (ff.trans small)) (sub_nonneg.mpr ff))
  have endpt : x+H x≤b := by
    rcases hb with hb|hb
    · have := slope x ⟨ax,xb⟩ b ⟨ax.trans xb,le_rfl⟩ xb
      linarith
    · by_contra! past
      have contained : Icc x b⊆S := by
        intro y hy
        have s := slope x ⟨ax,xb⟩ y ⟨ax.trans hy.1,hy.2⟩ hy.1
        exact ⟨⟨ax.trans hy.1,hy.2⟩,by linarith [hy.2]⟩
      have m := measureReal_mono (μ:=volume) contained hf
      rw [Real.volume_real_Icc_of_le xb] at m
      change volume.real S≤c at small
      linarith
  have incl : Ioo x (x+H x) ⊆ Ioi x∩S := by
    intro y hy
    have s := slope x ⟨ax,xb⟩ y ⟨ax.trans hy.1.le,hy.2.le.trans endpt⟩ hy.1.le
    exact ⟨hy.1,⟨ax.trans hy.1.le,hy.2.le.trans endpt⟩,by linarith [hy.2]⟩
  have left : cumulative S x≤x+c := by
    rw [cumulative,measureReal_restrict_apply measurableSet_Iic]
    have i : Iic x∩S ⊆ Icc a x := fun _ h => ⟨(sub h.2).1,h.1⟩
    have le := measureReal_mono (μ:=volume) i isCompact_Icc.measure_lt_top.ne
    rw [Real.volume_real_Icc_of_le ax] at le
    linarith
  have right : H x≤volume.real S-cumulative S x := by
    have m := measureReal_mono (μ:=volume) incl
      (((measure_mono inter_subset_right).trans_lt hf.lt_top).ne)
    rw [Real.volume_real_Ioo_of_le (by linarith : x≤x+H x)] at m
    have e : μ.real (Ioi x)=volume.real (Ioi x∩S) := measureReal_restrict_apply measurableSet_Ioi
    linarith
  calc
    -(x*H x) = (-x)*H x := by ring
    _ ≤ (c-cumulative S x)*H x := mul_le_mul_of_nonneg_right (by linarith) px.le
    _ ≤ (c-cumulative S x)*(volume.real S-cumulative S x) :=
      mul_le_mul_of_nonneg_left right (sub_nonneg.mpr (ff.trans small))

/-- The total signed moment on all positive mismatch points is bounded by Φ of
their total Lebesgue length, even for infinitely many components. -/
theorem positive_bound {H : ℝ → ℝ} {a b c : ℝ} (ab : a≤b) (ac : -c≤a)
    (cont : ContinuousOn H (Icc a b))
    (slope : ∀ x∈Icc a b, ∀y∈Icc a b, x≤y → H x-H y≤y-x)
    (hb : H b≤0 ∨ c≤b) (small : volume.real (positiveSet a b H)≤c) :
    (∫x in positiveSet a b H,-(x*H x))≤componentMoment c (volume.real (positiveSet a b H)) := by
  let S := positiveSet a b H
  have sub : S⊆Icc a b := fun _ h => h.1
  have ms : MeasurableSet S := by
    exact measurable_positive cont
  have fin : volume S≠⊤ := ((measure_mono sub).trans_lt isCompact_Icc.measure_lt_top).ne
  have CF := (cumulative_lipschitz fin).continuous
  have i₁ : IntegrableOn (fun x => -(x*H x)) S :=
    (ContinuousOn.integrableOn_compact isCompact_Icc ((continuous_id.continuousOn.mul cont).neg)).mono_set sub
  have i₂ : IntegrableOn (fun x => (c-cumulative S x)*(volume.real S-cumulative S x)) S :=
    (ContinuousOn.integrableOn_compact isCompact_Icc
      (((continuous_const.sub CF).mul (continuous_const.sub CF)).continuousOn)).mono_set sub
  rw [←polynomial_sweep ms ab sub]
  exact setIntegral_mono_on i₁ i₂ ms (fun _ h => pointwise ac slope hb h small)

end
end Bacher.PlanarMismatchMoment

namespace Bacher.PlanarMismatchMoment
open MeasureTheory Set Bacher.PlanarWingMoments
open scoped Pointwise
noncomputable section

def mismatch (a b : ℝ) (H : ℝ → ℝ) := {x | x∈Icc a b ∧ H x≠0}

/-- Negative moment over a central interval is bounded sharply in terms of the
total genuine length of the roof mismatch. Endpoint signs and the lower secant
bound suffice, even for nonpolygonal roofs with arbitrary closed contact sets. -/
theorem signed_bound_general {H : ℝ → ℝ} {a b c : ℝ} (ab : a≤b) (ac : -c≤a) (bc : b≤c)
    (cont : ContinuousOn H (Icc a b))
    (slope : ∀ x∈Icc a b, ∀y∈Icc a b, x≤y → H x-H y≤y-x)
    (ha : 0≤H a ∨ a≤ -c) (hb : H b≤0 ∨ c≤b) (small : volume.real (mismatch a b H)≤c) :
    -(componentMoment c (volume.real (mismatch a b H))) ≤ ∫x in Icc a b,x*H x := by
  classical
  let D := Icc a b
  let P := positiveSet a b H
  let N := {x | x∈D ∧ H x<0}
  let R := fun t => -H (-t)
  let T := positiveSet (-b) (-a) R
  let U := mismatch a b H
  have sp : P⊆D := fun _ z => z.1
  have sn : N⊆D := fun _ z => z.1
  have su : U⊆D := fun _ z => z.1
  have dm : MeasurableSet D := measurableSet_Icc
  have pm : MeasurableSet P := measurable_positive cont
  have nm : MeasurableSet N := by simpa [N,D,positiveSet] using measurable_positive cont.neg
  have un : P∪N=U := by
    ext x
    change ((x∈D ∧ 0<H x) ∨ (x∈D ∧ H x<0)) ↔ (x∈D ∧ H x≠0)
    rcases lt_trichotomy (H x) 0 with h|h|h
    · simp [h,h.not_gt,h.ne]
    · simp [h]
    · simp [h,h.not_gt,h.ne']
  have dis : Disjoint P N := Set.disjoint_left.mpr fun _ p n => p.2.not_gt n.2
  have fin (S : Set ℝ) (s : S⊆D) : volume S≠⊤ := ((measure_mono s).trans_lt isCompact_Icc.measure_lt_top).ne
  have lens : volume.real U=volume.real P+volume.real N := by
    rw [←un,measureReal_union dis nm (fin _ sp) (fin _ sn)]
  have np : 0≤volume.real N := measureReal_nonneg
  have pp : 0≤volume.real P := measureReal_nonneg
  change volume.real U≤c at small
  have bp := positive_bound ab ac cont slope hb (show volume.real P≤c by linarith)
  have eqT : T= -N := by
    ext x
    change ((-b≤x ∧ x≤ -a) ∧ 0< -H (-x)) ↔ ((a≤ -x ∧ -x≤b) ∧ H (-x)<0)
    simp only [neg_le,le_neg,neg_pos]
    tauto
  have ltN : volume.real T=volume.real N := by simp [eqT,measureReal_def]
  have rev (x : ℝ) (hx : x∈Icc (-b) (-a)) : -x∈D := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have rc : ContinuousOn R (Icc (-b) (-a)) := (cont.comp continuous_neg.continuousOn rev).neg
  have rs (x : ℝ) (hx : x∈Icc (-b) (-a)) (y : ℝ) (hy : y∈Icc (-b) (-a)) (xy : x≤y) :
      R x-R y≤y-x := by
    have s := slope (-y) (rev y hy) (-x) (rev x hx) (neg_le_neg xy)
    dsimp [R]
    linarith
  have bn := positive_bound (neg_le_neg ab) (neg_le_neg bc) rc rs
    (ha.imp (fun z => by simpa [R] using z) (fun z => by linarith))
    (show volume.real T≤c by linarith)
  change (∫x in T, -(x*R x))≤componentMoment c (volume.real T) at bn
  have bN : (∫x in N,-(x*H x))≤componentMoment c (volume.real N) := by
    have tr := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding (fun x => -(x*H x)) N
    change (∫x in -N,-(-x*H (-x)))=∫x in N,-(x*H x) at tr
    rw [←tr,←eqT,←ltN]
    simpa [R] using bn
  let f := fun x => -(x*H x)
  have fi : IntegrableOn f D := ContinuousOn.integrableOn_compact isCompact_Icc ((continuous_id.continuousOn.mul cont).neg)
  have intsum : (∫x in D,f x)=(∫x in P,f x)+(∫x in N,f x) := by
    rw [←setIntegral_union dis nm (fi.mono_set sp) (fi.mono_set sn),un]
    apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero dm.nullMeasurableSet su
    exact Filter.Eventually.of_forall fun x hx => by
      have zero : H x=0 := by by_contra no; exact hx.2 ⟨hx.1,no⟩
      simp [f,zero]
  have super := component_superadditive pp np (show volume.real P+volume.real N≤c by linarith)
  change (∫x in P,f x)≤_ at bp
  change (∫x in N,f x)≤_ at bN
  have h : (∫x in D,f x)≤componentMoment c (volume.real U) := by
    rw [intsum,lens]
    exact (add_le_add bp bN).trans super
  dsimp only [f] at h
  rw [integral_neg] at h
  linarith

theorem signed_bound {H : ℝ → ℝ} {a b c : ℝ} (ab : a≤b) (ac : -c≤a) (bc : b≤c)
    (cont : ContinuousOn H (Icc a b))
    (slope : ∀ x∈Icc a b, ∀y∈Icc a b, x≤y → H x-H y≤y-x)
    (ha : 0≤H a) (hb : H b≤0) (small : volume.real (mismatch a b H)≤c) :
    -(componentMoment c (volume.real (mismatch a b H))) ≤ ∫x in Icc a b,x*H x :=
  signed_bound_general ab ac bc cont slope (Or.inl ha) (Or.inl hb) small

end
end Bacher.PlanarMismatchMoment

namespace Bacher.PlanarMismatchMoment
open MeasureTheory Set
noncomputable section

theorem last_contact {H : ℝ → ℝ} {c τ d : ℝ} (hc : 0<c) (ht : 0<τ) (hd : 0<d)
    (cont : ContinuousOn H (Icc (-c) c))
    (low : ∀ x∈Icc (-c) c, ∀y∈Icc (-c) c, x≤y → H x-H y≤y-x)
    (high : ∀ x∈Icc (-c) c, ∀y∈Icc (-c) c, x≤y → H y-H x≤(y-x)/d)
    (left : H (-c)=τ) (right : H c=1)
    (small : volume.real (mismatch (-c) c H)≤c) :
    ∃ t∈Icc (-c) c, H t=0 ∧ (∀x∈Ioc t c,0<H x) ∧ d≤c-t ∧
      τ+(c-t)≤volume.real (mismatch (-c) c H) ∧
      volume.real (mismatch (-c) t H)+(c-t)=volume.real (mismatch (-c) c H) := by
  classical
  let D := Icc (-c) c
  let Z := D∩H ⁻¹' {0}
  let S := mismatch (-c) c H
  have ss : S⊆D := fun _ x => x.1
  have fin : volume S≠⊤ := ((measure_mono ss).trans_lt isCompact_Icc.measure_lt_top).ne
  have lD : -c∈D := ⟨le_rfl,by linarith⟩
  have rD : c∈D := ⟨by linarith,le_rfl⟩
  have znon : Z.Nonempty := by
    by_contra not
    have same : S=D := Subset.antisymm ss (fun x hx => ⟨hx,fun h => not ⟨x,hx,h⟩⟩)
    change volume.real S≤c at small
    rw [same,Real.volume_real_Icc_of_le (by linarith : -c≤c)] at small
    linarith
  have zc : IsCompact Z :=
    isCompact_Icc.of_isClosed_subset (cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  let t := sSup Z
  have mt : t∈Z := zc.sSup_mem znon
  have tD := mt.1
  have t0 : H t=0 := mt.2
  have no (x : ℝ) (hx : x∈Ioc t c) : H x≠0 := fun h =>
    (not_le_of_gt hx.1) (le_csSup zc.bddAbove (show x∈Z from ⟨⟨tD.1.trans hx.1.le,hx.2⟩,h⟩))
  have pos (x : ℝ) (hx : x∈Ioc t c) : 0<H x := by
    by_contra! neg
    have sub : Icc x c⊆D := fun _ z => ⟨tD.1.trans (hx.1.le.trans z.1),z.2⟩
    obtain ⟨w,hw,h0⟩ := intermediate_value_Icc hx.2 (cont.mono sub)
      (show (0:ℝ)∈Icc (H x) (H c) by rw [right]; exact ⟨neg,zero_le_one⟩)
    exact no w ⟨hx.1.trans_le hw.1,hw.2⟩ h0
  have dlength : d≤c-t := by
    have h := high t tD c rD tD.2
    rw [right,t0,sub_zero,le_div_iff₀ hd,one_mul] at h
    exact h
  have tlength : -c+τ≤t := by
    have h := low (-c) lD t tD tD.1
    rw [left,t0] at h
    linarith
  let before := mismatch (-c) t H
  have finB : volume before≠⊤ := ((measure_mono (show before⊆Icc (-c) t from fun _ h => h.1)).trans_lt
    isCompact_Icc.measure_lt_top).ne
  have parts : before∪Ioc t c=S := by
    ext x
    change (((-c≤x ∧ x≤t) ∧ H x≠0) ∨ (t<x ∧ x≤c)) ↔ ((-c≤x ∧ x≤c) ∧ H x≠0)
    constructor
    · rintro (h|h)
      · exact ⟨⟨h.1.1,h.1.2.trans tD.2⟩,h.2⟩
      · exact ⟨⟨tD.1.trans h.1.le,h.2⟩,no x h⟩
    · rintro ⟨h,hn⟩
      rcases le_or_gt x t with ht|ht
      · exact Or.inl ⟨⟨h.1,ht⟩,hn⟩
      · exact Or.inr ⟨ht,h.2⟩
  have dis : Disjoint before (Ioc t c) := Set.disjoint_left.mpr fun _ u v => v.1.not_ge u.1.2
  have add : volume.real before+(c-t)=volume.real S := by
    rw [←parts,measureReal_union dis measurableSet_Ioc finB (by simp [Real.volume_Ioc]),
      Real.volume_real_Ioc_of_le tD.2]
  have leftSub : Ico (-c) (-c+τ) ⊆ before := by
    intro x hx
    have xD : x∈D := ⟨hx.1,hx.2.le.trans (tlength.trans tD.2)⟩
    have h := low (-c) lD x xD hx.1
    rw [left] at h
    exact ⟨⟨hx.1,hx.2.le.trans tlength⟩,by linarith [hx.2]⟩
  have L := measureReal_mono (μ:=volume) leftSub finB
  rw [Real.volume_real_Ico_of_le (by linarith : -c≤ -c+τ)] at L
  exact ⟨t,tD,t0,pos,dlength,by linarith,add⟩

end
end Bacher.PlanarMismatchMoment

namespace Bacher.PlanarWingMoments
open Set MeasureTheory
noncomputable section

theorem component_mono {c a b : ℝ} (a0 : 0≤a) (ab : a≤b) (bc : b≤c) :
    componentMoment c a ≤ componentMoment c b := by
  have p := component_superadditive a0 (sub_nonneg.mpr ab) (by linarith : a+(b-a)≤c)
  rw [show a+(b-a)=b by ring] at p
  have h : 0≤componentMoment c (b-a) := by
    unfold componentMoment
    nlinarith only [mul_nonneg (sq_nonneg (b-a)) (show 0≤3*c-(b-a) by linarith)]
  linarith

theorem left_integral {W : ℝ → ℝ} {c r τ β : ℝ} (hc : 0≤c) (hr : 0≤r)
    (cont : ContinuousOn W (Icc 0 r)) (bound : ∀z∈Icc 0 r,W z≤τ-z/β) :
    (∫z in (0:ℝ)..r,(c+z)*W z) ≤
      c*τ*r+(τ-c/β)*r^2/2-r^3/(3*β) := by
  have h := intervalIntegral.integral_mono_on (μ:=volume) hr
    (((continuous_const.add continuous_id).continuousOn.mul cont).intervalIntegrable_of_Icc hr)
    (Continuous.intervalIntegrable (show Continuous (fun z : ℝ => (c+1*z)*(τ+(-1/β)*z)) by fun_prop) 0 r)
    (fun z hz => calc
      (c+z)*W z ≤ (c+z)*(τ-z/β) := mul_le_mul_of_nonneg_left (bound z hz) (add_nonneg hc hz.1)
      _ = (c+1*z)*(τ+(-1/β)*z) := by ring)
  rw [affine_product_integral] at h
  apply h.trans_eq
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem tail_integral {H : ℝ → ℝ} {t c d : ℝ} (t0 : 0≤t) (d0 : 0<d) (gap : d≤c-t)
    (cont : ContinuousOn H (Icc t c)) (pos : ∀x∈Ioc t c, 0≤H x)
    (slope : ∀x∈Icc t c, H c-H x≤(c-x)/d) (right : H c=1) :
    c*d/2-d^2/6 ≤ ∫x in t..c,x*H x := by
  let a := c-d
  have ta : t≤a := by dsimp [a]; linarith
  have ac : a≤c := by dsimp [a]; linarith
  let f := fun x => x*H x
  have fi (u v : ℝ) (hu : t≤u) (hv : v≤c) (uv : u≤v) :
      IntervalIntegrable f volume u v :=
    ((continuous_id.continuousOn.mul cont).mono (Icc_subset_Icc hu hv)).intervalIntegrable_of_Icc uv
  have nonneg : 0≤∫x in t..a,f x := by
    rw [intervalIntegral.integral_of_le ta]
    apply setIntegral_nonneg measurableSet_Ioc
    exact fun x hx => mul_nonneg (t0.trans hx.1.le) (pos x ⟨hx.1,hx.2.trans ac⟩)
  let q := fun x : ℝ => x*(1-(c-x)/d)
  have mono : (∫x in a..c,q x) ≤ ∫x in a..c,f x :=
    intervalIntegral.integral_mono_on ac
      (Continuous.intervalIntegrable (show Continuous q by unfold q; fun_prop) _ _)
      (fi _ _ ta le_rfl ac) (fun x hx => by
        have h := slope x ⟨ta.trans hx.1,hx.2⟩
        rw [right] at h
        exact mul_le_mul_of_nonneg_left (by linarith) (t0.trans (ta.trans hx.1)))
  let P := fun x : ℝ => x^2/2-c/d*x^2/2+x^3/(3*d)
  have deriv (x : ℝ) : HasDerivAt P (q x) x := by
    let i := hasDerivAt_id x
    convert! ((((i.pow 2).div_const 2).sub (((i.pow 2).const_mul (c/d)).div_const 2)).add
      ((i.pow 3).div_const (3*d))) using 1
    simp [q,id]
    ring
  have eq : (∫x in a..c,q x)=c*d/2-d^2/6 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => deriv x) (Continuous.intervalIntegrable (by unfold q; fun_prop) _ _)]
    dsimp [P,a]
    field_simp
    ring
  rw [←eq,←intervalIntegral.integral_add_adjacent_intervals (fi _ _ le_rfl ac ta)
    (fi _ _ ta le_rfl ac)]
  linarith

end
end Bacher.PlanarWingMoments

/-! The scalar comparison for the sharp planar reflection-ratio bound, MO 60191.
The proof uses a divided difference, so both endpoints are covered without derivatives. -/

namespace PlanarReflection

noncomputable def momentBound (c r τ β : ℝ) : ℝ :=
  let T := 1+r-β
  3*c*(1+r/τ-T^2-2*τ*r+r^2/β) + 1-(r/τ)^2-3*τ*r^2+2*r^3/β+T^3

set_option maxHeartbeats 800000 in
private theorem scalar_comparison {c r τ β : ℝ} (hr : 0 < r) (hrt : r ≤ τ) (ht : τ ≤ 1)
    (hc : 1+r ≤ c) (hb : r/τ ≤ β) (hb' : β ≤ 1+r-τ) :
    0 ≤ momentBound c r τ β ∧ (r < 1 → 0 < momentBound c r τ β) := by
  let g := r/τ
  let U := 1+r-g
  let T := 1+r-β
  have tp : 0 < τ := hr.trans_le hrt
  have gp : 0 < g := div_pos hr tp
  have bp : 0 < β := gp.trans_le hb
  have g1 : g ≤ 1 := (div_le_one tp).2 hrt
  have rtg : r=τ*g := by dsimp [g]; field_simp
  have rg : r ≤ g := by nlinarith [mul_nonneg (sub_nonneg.mpr ht) gp.le,rtg]
  have tU : τ ≤ U := by dsimp [U]; nlinarith [mul_nonneg (sub_nonneg.mpr g1) (sub_nonneg.mpr ht),rtg]
  have U1 : U ≤ 1 := by dsimp [U]; linarith
  have tT : τ ≤ T := by dsimp [T]; linarith
  have TU : T ≤ U := by dsimp [T,U]; linarith
  have Uc : U ≤ c := by linarith
  have tc : τ ≤ c := tU.trans Uc
  have τr : τ*r ≤ r := by nlinarith [mul_nonneg (sub_nonneg.mpr ht) hr.le]
  have tsq : τ*r^2 ≤ U^3 := by
    have hs : r^2 ≤ τ^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hrt) (show 0 ≤ τ+r by linarith)]
    have hp : τ^3 ≤ U^3 := pow_le_pow_left₀ tp.le tU 3
    nlinarith [mul_nonneg tp.le (sub_nonneg.mpr hs)]
  have rem0 : 0 ≤ 1-g^2-τ*r^2+U^3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr g1) (show 0 ≤ 1+g by linarith)]
  have core0 : 0 ≤ 1-U^2+g-τ*r := by
    nlinarith [mul_nonneg (sub_nonneg.mpr U1) (show 0 ≤ 1+U by linarith)]
  have base : momentBound c r τ g = 3*c*(1-U^2+g-τ*r)+1-g^2-τ*r^2+U^3 := by
    unfold momentBound
    change 3*c*(1+g-U^2-2*τ*r+r^2/g)+1-g^2-3*τ*r^2+2*r^3/g+U^3 = _
    field_simp [gp.ne']
    rw [rtg]
    ring
  have nonneg : 0 ≤ momentBound c r τ g := by
    rw [base]
    nlinarith [mul_nonneg (show 0 ≤ 3*c by linarith) core0]
  have pos (r1 : r < 1) : 0 < momentBound c r τ g := by
    rw [base]
    by_cases h : g<1
    · have : 0 < 1-g^2 := by nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 1+g by linarith)]
      nlinarith [mul_nonneg (show 0 ≤ 3*c by linarith) core0]
    · have : 0 < 1-U^2+g-τ*r := by
        nlinarith [mul_nonneg (sub_nonneg.mpr U1) (show 0 ≤ 1+U by linarith)]
      nlinarith [mul_pos (show 0 < 3*c by linarith) this]
  let A := 3*c*(U+T)-(U^2+U*T+T^2)
  have Amin : 6*c*τ-3*τ^2 ≤ A := by
    dsimp [A]
    nlinarith only [mul_nonneg (sub_nonneg.mpr tU) (show 0 ≤ 3*c-U-τ-T by linarith only [tc,Uc,TU]),
      mul_nonneg (sub_nonneg.mpr tT) (show 0 ≤ 3*c-T-2*τ by linarith only [tc,Uc,TU])]
  have invbound : τ^2*g/β ≤ τ^2 := by
    apply (div_le_iff₀ bp).2
    exact mul_le_mul_of_nonneg_left hb (sq_nonneg τ)
  have bracket : 0 ≤ A-(3*c+2*r)*(τ^2*g/β) := by
    have p := mul_le_mul_of_nonneg_left invbound (show 0 ≤ 3*c+2*r by linarith)
    have tb : 0 ≤ τ-τ^2 := by nlinarith [mul_nonneg tp.le (sub_nonneg.mpr ht)]
    nlinarith only [p,Amin,mul_nonneg (show 0 ≤ 3+3*c+2*r by linarith only [hr,hc]) tb,
      mul_nonneg tp.le (show 0 ≤ 3*c-3-2*r by linarith only [hc,hr])]
  have diff : momentBound c r τ β - momentBound c r τ g = (β-g)*(A-(3*c+2*r)*(τ^2*g/β)) := by
    unfold momentBound A U T
    change 3*c*(1+g-(1+r-β)^2-2*τ*r+r^2/β)+1-g^2-3*τ*r^2+2*r^3/β+(1+r-β)^3 -
      (3*c*(1+g-(1+r-g)^2-2*τ*r+r^2/g)+1-g^2-3*τ*r^2+2*r^3/g+(1+r-g)^3) = _
    field_simp [gp.ne',bp.ne']
    rw [rtg]
    ring
  have mono : momentBound c r τ g ≤ momentBound c r τ β := by
    apply sub_nonneg.mp
    rw [diff]
    exact mul_nonneg (sub_nonneg.mpr hb) bracket
  exact ⟨nonneg.trans mono,fun h => (pos h).trans_le mono⟩

theorem momentBound_nonneg {c r τ β : ℝ} (hr : 0 < r) (hrt : r ≤ τ) (ht : τ ≤ 1)
    (hc : 1+r ≤ c) (hb : r/τ ≤ β) (hb' : β ≤ 1+r-τ) :
    0 ≤ momentBound c r τ β := (scalar_comparison hr hrt ht hc hb hb').1

theorem momentBound_pos {c r τ β : ℝ} (hr : 0 < r) (hrt : r ≤ τ) (ht : τ ≤ 1)
    (hc : 1+r ≤ c) (hb : r/τ ≤ β) (hb' : β ≤ 1+r-τ) (hr' : r<1) :
    0 < momentBound c r τ β := (scalar_comparison hr hrt ht hc hb hb').2 hr'

end PlanarReflection

/-! Secant and wing comparisons used in the planar reflection proof. -/

namespace Bacher.PlanarRoofs

open Set

private theorem ordered_secants {F : ℝ → ℝ} {S : Set ℝ} (hF : ConcaveOn ℝ S F)
    {a b c d : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a < b) (hbc : b ≤ c) (hcd : c < d) :
    (F d - F c) / (d-c) ≤ (F b - F a) / (b-a) := by
  rcases hbc.eq_or_lt with rfl|hbc
  · exact hF.slope_anti_adjacent ha hd hab hcd
  · exact (hF.slope_anti_adjacent hb hd hbc hcd).trans
      (hF.slope_anti_adjacent ha hc hab hbc)

/-- A nonempty exterior wing controls how fast the difference of two concave roofs
can decrease across their common interval. -/
theorem right_wing_slope {F G : ℝ → ℝ} {c p q x y : ℝ}
    (hp : 0 < p) (hq : 0 ≤ q) (hx : -c ≤ x) (hxy : x < y) (hy : y ≤ c)
    (hF : ConcaveOn ℝ (Icc (-c-q) (c+p)) F)
    (hG : ConcaveOn ℝ (Icc (-c-p) (c+q)) G)
    (hend : 0 ≤ F (c+p) + G (-c-p)) :
    (F x-G x) - (F y-G y) ≤ (F c + G (-c))/p * (y-x) := by
  have A := ordered_secants hF (a := x) (b := y) (c := c) (d := c+p)
    (by constructor <;> linarith) (by constructor <;> linarith)
    (by constructor <;> linarith) (by constructor <;> linarith) hxy hy (by linarith)
  have B := ordered_secants hG (a := -c-p) (b := -c) (c := x) (d := y)
    (by constructor <;> linarith) (by constructor <;> linarith)
    (by constructor <;> linarith) (by constructor <;> linarith) (by linarith) hx hxy
  rw [show c+p-c=p by ring] at A
  rw [show -c-(-c-p)=p by ring] at B
  have E : (F (c+p)+G (-c-p))/p ≥ 0 := div_nonneg hend hp.le
  have W : ((F x-G x)-(F y-G y))/(y-x) ≤ (F c+G (-c))/p := by
    rw [show (F x-G x)-(F y-G y)=(G y-G x)-(F y-F x) by ring,sub_div]
    simpa only [add_div,sub_div] using
      (show (G y-G x)/(y-x)-(F y-F x)/(y-x) ≤ (F c+G (-c))/p by
        simp only [add_div,sub_div] at A B E ⊢
        linarith)
  exact (div_le_iff₀ (sub_pos.mpr hxy)).mp W

/-- The opposite nonempty wing bounds the increase of the roof difference. -/
theorem left_wing_slope {F G : ℝ → ℝ} {c p q x y : ℝ}
    (hp : 0 ≤ p) (hq : 0 < q) (hx : -c ≤ x) (hxy : x < y) (hy : y ≤ c)
    (hF : ConcaveOn ℝ (Icc (-c-q) (c+p)) F)
    (hG : ConcaveOn ℝ (Icc (-c-p) (c+q)) G)
    (hend : 0 ≤ F (-c-q) + G (c+q)) :
    (F y-G y) - (F x-G x) ≤ (F (-c) + G c)/q * (y-x) := by
  have h := right_wing_slope (F := G) (G := F) hq hp hx hxy hy hG hF
    (by simpa [add_comm] using hend)
  convert h using 1 <;> ring

/-- A shared roof value at t forces the short wing to narrow at a specific rate. -/
theorem left_wing_width_at {F G : ℝ → ℝ} {c p q t z : ℝ}
    (hp : 0 ≤ p) (htl : -c ≤ t) (ht : t < c)
    (hz : 0 ≤ z) (hzq : z ≤ q)
    (hF : ConcaveOn ℝ (Icc (-c-q) (c+p)) F)
    (hG : ConcaveOn ℝ (Icc (-c-p) (c+q)) G)
    (height : F c-G c=1) (hmatch : F t=G t) :
    F (-c-z) + G (c+z) ≤ F (-c)+G c-z/(c-t) := by
  rcases hz.eq_or_lt with rfl|hz
  · simp
  have A : (F c-F t)/(c-t) ≤ (F (-c)-F (-c-z))/z := by
    have h := ordered_secants hF (a := -c-z) (b := -c) (c := t) (d := c)
      (by constructor <;> linarith) (by constructor <;> linarith)
      (by constructor <;> linarith) (by constructor <;> linarith)
      (by linarith) htl ht
    simpa [show -c-(-c-z)=z by ring] using h
  have C : (G (c+z)-G c)/z ≤ (G c-F t)/(c-t) := by
    have h := hG.slope_anti_adjacent (x := t) (y := c) (z := c+z)
      (by constructor <;> linarith) (by constructor <;> linarith) ht (by linarith)
    simpa [hmatch,show c+z-c=z by ring] using h
  have H := (le_div_iff₀ hz).mp A
  have K := (div_le_iff₀ hz).mp C
  rw [sub_div] at H
  rw [sub_div] at K
  rw [show z/(c-t)=(1/(c-t))*z by ring]
  have gap : F c/(c-t)-G c/(c-t)=1/(c-t) := by rw [←sub_div,height]
  nlinarith only [H,K,congrArg (fun w : ℝ => w*z) gap]

theorem left_wing_width {F G : ℝ → ℝ} {c p q t z : ℝ}
    (hp : 0 ≤ p) (htl : -c ≤ t) (ht : t < c)
    (hz : 0 ≤ z) (hzq : z ≤ q)
    (hF : ConcaveOn ℝ (Icc (-c-q) (c+p)) F)
    (hG : ConcaveOn ℝ (Icc (-c-p) (c+q)) G)
    (hr : G c=0) (hu : F c=1) (hmatch : F t=G t) :
    F (-c-z) + G (c+z) ≤ F (-c)-z/(c-t) := by
  simpa [hr] using left_wing_width_at hp htl ht hz hzq hF hG (by simp [hr,hu]) hmatch

end Bacher.PlanarRoofs

namespace Bacher.PlanarDirectional
open Set MeasureTheory PlanarMismatchMoment PlanarWingMoments
noncomputable section

/-- Two nonzero wings, in units of the longer wing and its joining width.
For unequal wing lengths, a zero first moment forces strict projected excess. -/
theorem two_wing {H W V : ℝ → ℝ} {c r τ : ℝ} (hr : 0<r) (r1 : r≤1) (τ0 : 0<τ)
    (hc : 1+r≤c) (cont : ContinuousOn H (Icc (-c) c))
    (lower : ∀x∈Icc (-c) c, ∀y∈Icc (-c) c, x≤y → H x-H y≤y-x)
    (upper : ∀x∈Icc (-c) c, ∀y∈Icc (-c) c, x≤y → H y-H x≤(y-x)/(r/τ))
    (ends : H (-c)=τ ∧ H c=1)
    (cw : ConcaveOn ℝ (Icc 0 1) W) (uw : ContinuousOn W (Icc 0 1))
    (w0 : W 0=1) (w1 : 0≤W 1) (uv : ContinuousOn V (Icc 0 r))
    (wing : ∀ t∈Icc (-c) c, t<c → H t=0 → ∀z∈Icc 0 r,V z≤τ-z/(c-t))
    (moment : (∫x in (-c)..c,x*H x)+(∫z in (0:ℝ)..1,(c+z)*W z)-
      (∫z in (0:ℝ)..r,(c+z)*V z)=0) :
    1+r≤volume.real (mismatch (-c) c H) ∧ (r<1 → 1+r<volume.real (mismatch (-c) c H)) := by
  let I := volume.real (mismatch (-c) c H)
  by_cases small : I≤1+r
  · let d := r/τ
    have d0 : 0<d := div_pos hr τ0
    have c0 : 0<c := by linarith
    obtain ⟨t,ht,ht0,pos,gap,occupied,split⟩ :=
      last_contact c0 τ0 d0 cont lower upper ends.1 ends.2 (small.trans hc)
    let β := c-t
    have db : d≤β := gap
    have b0 : 0<β := d0.trans_le db
    have lt : t<c := sub_pos.mp b0
    change τ+β≤I at occupied
    change volume.real (mismatch (-c) t H)+β=I at split
    have td : τ+d≤1+r := by linarith
    have τd : τ*d=r := by dsimp [d]; field_simp
    have mul := mul_le_mul_of_nonneg_left td τ0.le
    have factor : (τ-1)*(τ-r)≤0 := by nlinarith only [mul,τd]
    have τ1 : τ≤1 := by
      by_contra! h
      exact (mul_pos (sub_pos.mpr h) (sub_pos.mpr (r1.trans_lt h))).not_ge factor
    have rτ : r≤τ := by
      by_contra! h
      exact (mul_pos_of_neg_of_neg (sub_neg.mpr (h.trans_le r1)) (sub_neg.mpr h)).not_ge factor
    have bmax : β≤1+r-τ := by linarith
    have t0 : 0≤t := by change c-t≤1+r-τ at bmax; linarith
    let T := 1+r-β
    let B := volume.real (mismatch (-c) t H)
    have B0 : 0≤B := measureReal_nonneg
    have BT : B≤T := by dsimp [B,T]; linarith
    have Tc : T≤c := by dsimp [T]; linarith
    have htI : Icc (-c) t⊆Icc (-c) c := Icc_subset_Icc le_rfl ht.2
    have hI : Icc t c⊆Icc (-c) c := Icc_subset_Icc ht.1 le_rfl
    have xBound := signed_bound ht.1 le_rfl ht.2 (cont.mono htI)
      (fun x hx y hy => lower x (htI hx) y (htI hy)) (ends.1 ▸ τ0.le) (le_of_eq ht0) (BT.trans Tc)
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le ht.1] at xBound
    change -(componentMoment c B)≤_ at xBound
    have early := component_mono B0 BT Tc
    have last := tail_integral t0 d0 gap (cont.mono hI) (fun x hx => (pos x hx).le)
      (fun x hx => upper x (hI hx) c ⟨by linarith,le_rfl⟩ hx.2) ends.2
    have side := right_wing_moment c0.le zero_lt_one cw uw w1
    rw [w0] at side
    have left := left_integral c0.le hr.le uv (wing t ht lt ht0)
    have join := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
      ((continuous_id.continuousOn.mul (cont.mono htI)).intervalIntegrable_of_Icc ht.1)
      ((continuous_id.continuousOn.mul (cont.mono hI)).intervalIntegrable_of_Icc ht.2)
    change (∫x in (-c)..t,x*H x)+(∫x in t..c,x*H x)=∫x in (-c)..c,x*H x at join
    change _ ≤ c*τ*r+(τ-c/β)*r^2/2-r^3/(3*β) at left
    have total : PlanarReflection.momentBound c r τ β≤0 := by
      have alg : PlanarReflection.momentBound c r τ β =
          6*(-componentMoment c T + (c*d/2-d^2/6)+(c+1/3)/2 -
          (c*τ*r+(τ-c/β)*r^2/2-r^3/(3*β))) := by
        dsimp [PlanarReflection.momentBound,componentMoment,T,d]
        ring
      rw [alg]
      linarith only [xBound,early,last,side,left,moment,join]
    have re : r=1 := r1.eq_of_not_lt (fun h =>
      (PlanarReflection.momentBound_pos hr rτ τ1 hc db bmax h).not_ge total)
    have te : τ=1 := by linarith
    have de : d=1 := by simp [d,re,te]
    exact ⟨by change 1+r≤I; linarith,fun h => (h.ne re).elim⟩
  · exact ⟨(lt_of_not_ge small).le,fun _ => lt_of_not_ge small⟩

end
end Bacher.PlanarDirectional

namespace Bacher.PlanarDirectional
open Set MeasureTheory PlanarMismatchMoment PlanarWingMoments
noncomputable section

/-- A single nonzero wing forces strict projected excess. The roof mismatch
can end with either sign, including on vertical support faces. -/
theorem one_wing {H W : ℝ → ℝ} {c : ℝ} (hc : 1≤c)
    (cont : ContinuousOn H (Icc (-c) c))
    (lower : ∀x∈Icc (-c) c, ∀y∈Icc (-c) c, x≤y → H x-H y≤y-x)
    (cw : ConcaveOn ℝ (Icc 0 1) W) (uw : ContinuousOn W (Icc 0 1))
    (w0 : W 0=1) (w1 : 0≤W 1)
    (moment : (∫x in (-c)..c,x*H x)+(∫z in (0:ℝ)..1,(c+z)*W z)=0) :
    1<volume.real (mismatch (-c) c H) := by
  by_contra! small
  have ba : -c≤c := by linarith
  have central := signed_bound_general ba le_rfl le_rfl cont lower (Or.inr le_rfl) (Or.inr le_rfl) (small.trans hc)
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le ba] at central
  have earlier := component_mono measureReal_nonneg small hc
  have side := right_wing_moment (show 0≤c by linarith) zero_lt_one cw uw w1
  rw [w0] at side
  unfold componentMoment at earlier
  change -(c*_ ^2/2-_ ^3/6) ≤ _ at central
  linarith

end
end Bacher.PlanarDirectional

namespace Bacher.PlanarBodyRoofs
open Set MeasureTheory
open scoped Pointwise
noncomputable section

abbrev P := ℝ × ℝ
def projection (K : Set P) := Prod.fst '' K
def fiber (K : Set P) (t : ℝ) := {y : ℝ | (t,y)∈K}
def roof (K : Set P) (t : ℝ) := sSup (fiber K t)
def floor (K : Set P) (t : ℝ) := sInf (fiber K t)

theorem mem_projection {K : Set P} {t : ℝ} : t∈projection K ↔ (fiber K t).Nonempty := by
  constructor
  · rintro ⟨⟨x,y⟩,h,rfl⟩
    exact ⟨_,h⟩
  · rintro ⟨y,h⟩
    exact ⟨(t,y),h,rfl⟩

theorem compact_fiber {K : Set P} (h : IsCompact K) (t : ℝ) : IsCompact (fiber K t) := by
  have eq : fiber K t=Prod.snd '' (K ∩ Prod.fst ⁻¹' {t}) := by
    ext y
    constructor
    · intro hy
      exact ⟨(t,y),⟨hy,rfl⟩,rfl⟩
    · rintro ⟨⟨a,b⟩,⟨hn,he⟩,rfl⟩
      change a=t at he
      exact he ▸ hn
  rw [eq]
  exact (h.inter_right (isClosed_singleton.preimage continuous_fst)).image continuous_snd

theorem roof_mem {K : Set P} (h : IsCompact K) {t : ℝ} (ht : t∈projection K) :
    (t,roof K t)∈K := (compact_fiber h t).sSup_mem (mem_projection.mp ht)

theorem floor_mem {K : Set P} (h : IsCompact K) {t : ℝ} (ht : t∈projection K) :
    (t,floor K t)∈K := (compact_fiber h t).sInf_mem (mem_projection.mp ht)

theorem le_roof {K : Set P} (h : IsCompact K) {t y : ℝ} (hy : (t,y)∈K) :
    y≤roof K t := le_csSup (compact_fiber h t).bddAbove hy

theorem floor_le {K : Set P} (h : IsCompact K) {t y : ℝ} (hy : (t,y)∈K) :
    floor K t≤y := csInf_le (compact_fiber h t).bddBelow hy

theorem projection_convex {K : Set P} (cv : Convex ℝ K) : Convex ℝ (projection K) := by
  exact cv.linear_image (LinearMap.fst ℝ ℝ ℝ)

theorem roof_concave {K : Set P} (h : IsCompact K) (cv : Convex ℝ K) :
    ConcaveOn ℝ (projection K) (roof K) := by
  refine ⟨projection_convex cv,?_⟩
  intro x hx y hy a b ha hb hab
  exact le_roof h (cv (roof_mem h hx) (roof_mem h hy) ha hb hab)

theorem floor_convex {K : Set P} (h : IsCompact K) (cv : Convex ℝ K) :
    ConvexOn ℝ (projection K) (floor K) := by
  refine ⟨projection_convex cv,?_⟩
  intro x hx y hy a b ha hb hab
  exact floor_le h (cv (floor_mem h hx) (floor_mem h hy) ha hb hab)

theorem fiber_eq {K : Set P} (h : IsCompact K) (cv : Convex ℝ K) {t : ℝ} (ht : t∈projection K) :
    fiber K t=Icc (floor K t) (roof K t) := by
  apply Set.Subset.antisymm
  · exact fun _ hy => ⟨floor_le h hy,le_roof h hy⟩
  · have fiberCV : Convex ℝ (fiber K t) := by
      intro x hx y hy a b ha hb hab
      have := cv hx hy ha hb hab
      have eq : a*t+b*t=t := by nlinarith only [congrArg (· * t) hab]
      simpa [fiber,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,eq] using this
    exact fiberCV.ordConnected.out (floor_mem h ht) (roof_mem h ht)

/-- The exact first coordinate of the true area moment is the integral of x
against the difference of the two endpoint roofs, including vertical boundary faces. -/
theorem horizontal_moment {K : Set P} (h : IsCompact K) (cv : Convex ℝ K) :
    (∫ p in K,p.1)=∫x in projection K,x*(roof K x-floor K x) := by
  classical
  have hi : IntegrableOn Prod.fst K := continuous_fst.continuousOn.integrableOn_compact h
  rw [←integral_indicator h.measurableSet]
  change (∫p : P, K.indicator Prod.fst p ∂volume.prod volume)=_
  rw [integral_prod _ (hi.integrable_indicator h.measurableSet)]
  have slice (x y : ℝ) : K.indicator Prod.fst (x,y)=(fiber K x).indicator (fun _ => x) y := by
    by_cases hy : (x,y)∈K <;> simp [Set.indicator,fiber,hy]
  have eq (x : ℝ) : (∫ y, K.indicator Prod.fst (x,y))=
      (projection K).indicator (fun x => x*(roof K x-floor K x)) x := by
    simp_rw [slice]
    rw [integral_indicator (compact_fiber h x).measurableSet]
    by_cases hx : x∈projection K
    · have le := floor_le h (roof_mem h hx)
      rw [indicator_of_mem hx,fiber_eq h cv hx,integral_const,measureReal_restrict_apply_univ]
      simp [Real.volume_real_Icc_of_le le,mul_comm]
    · have hempty : fiber K x=∅ := not_nonempty_iff_eq_empty.mp (fun a => hx (mem_projection.mpr a))
      simp [hempty,indicator_of_notMem hx]
  simp_rw [eq]
  exact integral_indicator (h.image continuous_fst).measurableSet

end
end Bacher.PlanarBodyRoofs

namespace Bacher.PlanarBodyRoofs
open Set Filter MeasureTheory
open scoped Pointwise Topology
noncomputable section

theorem projection_interior {K : Set P} (cv : Convex ℝ K) (nonempty : (interior K).Nonempty) :
    projection (interior K)=interior (projection K) := by
  have op : IsOpen (projection (interior K)) := isOpenMap_fst _ isOpen_interior
  have cv' := projection_convex cv.interior
  have c : projection K ⊆ closure (projection (interior K)) := by
    rintro y ⟨x,hx,rfl⟩
    apply image_closure_subset_closure_image continuous_fst
    refine ⟨x,?_,rfl⟩
    rw [cv.closure_interior_eq_closure_of_nonempty_interior nonempty]
    exact subset_closure hx
  apply Set.Subset.antisymm (isOpenMap_fst.image_interior_subset K)
  have n : (interior (projection (interior K))).Nonempty := by
    rw [op.interior_eq]
    exact nonempty.image Prod.fst
  change interior (projection K) ⊆ projection (interior K)
  simpa only [cv'.interior_closure_eq_interior_of_nonempty_interior n,op.interior_eq] using interior_mono c

theorem interior_iff {K : Set P} (h : IsCompact K) (cv : Convex ℝ K) (x y : ℝ) :
    (x,y)∈interior K ↔ x∈interior (projection K) ∧ floor K x<y ∧ y<roof K x := by
  constructor
  · intro hy
    have hx : x∈interior (projection K) := isOpenMap_fst.image_interior_subset K ⟨(x,y),hy,rfl⟩
    have pre : y∈interior (fiber K x) :=
      preimage_interior_subset_interior_preimage (continuous_const.prodMk continuous_id) hy
    rw [fiber_eq h cv (interior_subset hx),interior_Icc] at pre
    exact ⟨hx,pre⟩
  · rintro ⟨hx,lo,up⟩
    have lc : ContinuousAt (floor K) x :=
      ((floor_convex h cv).continuousOn_interior).continuousAt (isOpen_interior.mem_nhds hx)
    have uc : ContinuousAt (roof K) x :=
      ((roof_concave h cv).continuousOn_interior).continuousAt (isOpen_interior.mem_nhds hx)
    have lower : ContinuousAt ((floor K) ∘ (Prod.fst : P→ℝ)) (x,y) := lc.comp continuous_fst.continuousAt
    have upper : ContinuousAt ((roof K) ∘ (Prod.fst : P→ℝ)) (x,y) := uc.comp continuous_fst.continuousAt
    have pr : ∀ᶠ q : P in 𝓝 (x,y), q.1∈projection K := continuous_fst.continuousAt (mem_interior_iff_mem_nhds.mp hx)
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [pr,lower.eventually_lt continuous_snd.continuousAt lo,
      continuous_snd.continuousAt.eventually_lt upper up] with q hq a b
    change q.2∈fiber K q.1
    rw [fiber_eq h cv hq]
    exact ⟨a.le,b.le⟩

theorem roof_frontier {K : Set P} (h : IsCompact K) (cv : Convex ℝ K) {x : ℝ} (hx : x∈projection K) :
    (x,roof K x)∈frontier K := by
  rw [frontier,h.isClosed.closure_eq]
  exact ⟨roof_mem h hx,fun z => (lt_irrefl _ ((interior_iff h cv ..).mp z).2.2)⟩

theorem floor_frontier {K : Set P} (h : IsCompact K) (cv : Convex ℝ K) {x : ℝ} (hx : x∈projection K) :
    (x,floor K x)∈frontier K := by
  rw [frontier,h.isClosed.closure_eq]
  exact ⟨floor_mem h hx,fun z => (lt_irrefl _ ((interior_iff h cv ..).mp z).2.1)⟩

theorem reflected_roof {K : Set P} (h : IsCompact K) {x : ℝ} (hx : x∈projection (-K)) :
    roof (-K) x = -floor K (-x) := by
  have hR := roof_mem h.neg hx
  have inv : (-x,-roof (-K) x)∈K := hR
  have hx' : -x∈projection K := ⟨_,inv,rfl⟩
  have lower := floor_mem h hx'
  have neglower : (x,-floor K (-x))∈-K := by
    change (-x,- -floor K (-x))∈K
    simpa using lower
  linarith only [floor_le h inv,le_roof h.neg neglower]

theorem interiorPoint_fiber {K L : Set P} (cv : Convex ℝ K) (cl : Convex ℝ L)
    (nonempty : (interior (K∩L)).Nonempty) {x : ℝ} (hx : x∈interior (projection (K∩L))) :
    ∃ y, (x,y)∈interior K ∧ (x,y)∈interior L := by
  rw [←projection_interior (cv.inter cl) nonempty,mem_projection] at hx
  obtain ⟨y,hy⟩ := hx
  exact ⟨y,by simpa [fiber,interior_inter] using hy⟩

/-- On an interior fiber of the common core, the higher of two roof endpoints
is exterior to the opposite body, and the lower is interior. Equality gives
a common boundary endpoint. -/
theorem classify_roof {K L : Set P} (k : IsCompact K) (l : IsCompact L)
    (cv : Convex ℝ K) (cl : Convex ℝ L) (nonempty : (interior (K∩L)).Nonempty)
    {x : ℝ} (hx : x∈interior (projection (K∩L))) :
    ((x,roof K x)∈interior L ↔ roof K x<roof L x) ∧
    ((x,roof K x)∉L ↔ roof L x<roof K x) ∧
    ((x,roof K x)∈frontier L ↔ roof K x=roof L x) := by
  obtain ⟨y,hyK,hyL⟩ := interiorPoint_fiber cv cl nonempty hx
  obtain ⟨_,_,ky⟩ := (interior_iff k cv x y).mp hyK
  obtain ⟨xl,ly,_⟩ := (interior_iff l cl x y).mp hyL
  have low := ly.trans ky
  have int : (x,roof K x)∈interior L ↔ roof K x<roof L x := by simp [interior_iff l cl,xl,low]
  have ins : (x,roof K x)∈L ↔ roof K x≤roof L x := by
    change roof K x∈fiber L x ↔ _
    rw [fiber_eq l cl (interior_subset xl)]
    simp [low.le]
  refine ⟨int,by rw [ins,not_le],?_⟩
  rw [frontier,l.isClosed.closure_eq,Set.mem_sdiff,ins,int]
  exact ⟨fun z => le_antisymm z.1 (not_lt.mp z.2),fun e => ⟨e.le,e.not_lt⟩⟩

end
end Bacher.PlanarBodyRoofs

namespace Bacher.PlanarBodyRoofs

open Set Filter
open scoped Topology Pointwise
noncomputable section

theorem closed_superlevel {K : Set P} (h : IsCompact K) (z : ℝ) :
    IsClosed (projection K∩{x | z≤roof K x}) := by
  have eq : projection K∩{x | z≤roof K x}=Prod.fst '' (K∩Prod.snd ⁻¹' Ici z) := by
    ext x
    constructor
    · rintro ⟨hx,hz⟩
      exact ⟨(x,roof K x),⟨roof_mem h hx,hz⟩,rfl⟩
    · rintro ⟨⟨x,y⟩,⟨xy,hy⟩,rfl⟩
      exact ⟨⟨(x,y),xy,rfl⟩,hy.trans (le_roof h xy)⟩
  rw [eq]
  exact ((h.inter_right (isClosed_Ici.preimage continuous_snd)).image continuous_fst).isClosed

/-- The roofs are continuous up to both supporting lines, including vertical
faces. Compactness precludes downward jumps and concavity supplies a chord. -/
theorem continuous_roof {K : Set P} (h : IsCompact K) (cv : Convex ℝ K) {a b : ℝ}
    (ab : a<b) (proj : projection K=Icc a b) : ContinuousOn (roof K) (Icc a b) := by
  let F := roof K
  let chord (x : ℝ) := (b-x)/(b-a)*F a+(x-a)/(b-a)*F b
  have gap : b-a≠0 := sub_ne_zero.mpr ab.ne'
  have cA : chord a=F a := by simp [chord,gap]
  have cB : chord b=F b := by simp [chord,gap]
  have cc : Continuous chord := by unfold chord; fun_prop
  have C : ConcaveOn ℝ (Icc a b) F := proj ▸ roof_concave h cv
  have low (x : ℝ) (hx : x∈Icc a b) : chord x≤F x := by
    have p : 0≤(b-x)/(b-a) := div_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr ab.le)
    have q : 0≤(x-a)/(b-a) := div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr ab.le)
    have eq : (b-x)/(b-a)+(x-a)/(b-a)=1 := by field_simp; ring
    have z : (b-x)/(b-a)*a+(x-a)/(b-a)*b=x := by field_simp; ring
    have hh := C.2 (show a∈Icc a b from ⟨le_rfl,ab.le⟩) (show b∈Icc a b from ⟨ab.le,le_rfl⟩) p q eq
    simpa only [smul_eq_mul,z,chord] using hh
  have atEnd (x : ℝ) (hx : x∈Icc a b) (cx : chord x=F x) : ContinuousWithinAt F (Icc a b) x := by
    apply tendsto_order.mpr
    constructor
    · intro z hz
      have small : ∀ᶠ t in 𝓝[Icc a b] x, z<chord t :=
        (cc.continuousWithinAt.eventually (Ioi_mem_nhds (cx ▸ hz)))
      filter_upwards [small,self_mem_nhdsWithin] with t ht hD
      exact ht.trans_le (low t hD)
    · intro z hz
      have n : x∉projection K∩{x | z≤roof K x} := fun v => hz.not_ge v.2
      have nn := (closed_superlevel h z).isOpen_compl.mem_nhds n
      filter_upwards [mem_nhdsWithin_of_mem_nhds nn,self_mem_nhdsWithin] with t ht hD
      by_contra! bad
      exact ht ⟨proj ▸ hD,bad⟩
  intro x hx
  rcases hx.1.eq_or_lt with e|pa
  · exact e ▸ atEnd a ⟨le_rfl,ab.le⟩ cA
  rcases hx.2.eq_or_lt with e|pb
  · exact e ▸ atEnd b ⟨ab.le,le_rfl⟩ cB
  have op : x∈interior (Icc a b) := by simpa using And.intro pa pb
  exact (C.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds op)).continuousWithinAt

end
end Bacher.PlanarBodyRoofs

namespace Bacher.PlanarBodyRoofs
open Set MeasureTheory
open scoped Pointwise
noncomputable section

theorem affine_concave {F : ℝ→ℝ} {D : Set ℝ} {a b k z : ℝ}
    (h : ConcaveOn ℝ D F) (maps : MapsTo (fun x : ℝ => k*x+z) (Icc a b) D) :
    ConcaveOn ℝ (Icc a b) (fun x => F (k*x+z)) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy u v hu hv uv
  have q := h.2 (maps hx) (maps hy) hu hv uv
  simp only [smul_eq_mul] at q ⊢
  convert q using 2
  linear_combination -z * uv

theorem moment_decomposition {F G : ℝ → ℝ} {c p r : ℝ} (hc : 0≤c) (hp : 0≤p) (hr : 0≤r)
    (f : ContinuousOn F (Icc (-c-r) (c+p))) (g : ContinuousOn G (Icc (-c-p) (c+r))) :
    (∫x in (-c-r)..(c+p),x*(F x+G (-x))) =
    (∫x in (-c)..c,x*(F x-G x))+
      (∫z in (0:ℝ)..p,(c+z)*(F (c+z)+G (-c-z)))-
      (∫z in (0:ℝ)..r,(c+z)*(F (-c-z)+G (c+z))) := by
  let D := Icc (-c-r) (c+p)
  let M := fun x : ℝ => x*(F x+G (-x))
  have mm : ContinuousOn M D := continuous_id.continuousOn.mul
    (f.add (g.comp continuous_neg.continuousOn (fun x hx => ⟨by linarith [hx.2],by linarith [hx.1]⟩)))
  have ii (a b : ℝ) (l : -c-r≤a) (u : b≤c+p) (ab : a≤b) :
      IntervalIntegrable M volume a b :=
    (mm.mono (Icc_subset_Icc l u)).intervalIntegrable_of_Icc ab
  have i1 := ii (-c-r) (-c) le_rfl (by linarith) (by linarith)
  have i2 := ii (-c) c (by linarith) (by linarith) (by linarith)
  have i3 := ii c (c+p) (by linarith) le_rfl (by linarith)
  have centralF := f.mono (show Icc (-c) c ⊆ Icc (-c-r) (c+p) from Icc_subset_Icc (by linarith) (by linarith))
  have centralG := g.mono (show Icc (-c) c ⊆ Icc (-c-p) (c+r) from Icc_subset_Icc (by linarith) (by linarith))
  have qr : MapsTo (fun x : ℝ => -x) (Icc (-c) c) (Icc (-c) c) :=
    fun _ hx => ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have IF := (continuous_id.continuousOn.mul centralF).intervalIntegrable_of_Icc (μ:=volume) (by linarith : -c≤c)
  have IG := (continuous_id.continuousOn.mul centralG).intervalIntegrable_of_Icc (μ:=volume) (by linarith : -c≤c)
  have IR := (continuous_id.continuousOn.mul
    (centralG.comp continuous_neg.continuousOn qr)).intervalIntegrable_of_Icc (μ:=volume) (by linarith : -c≤c)
  change IntervalIntegrable (fun x => x*F x) volume (-c) c at IF
  change IntervalIntegrable (fun x => x*G x) volume (-c) c at IG
  change IntervalIntegrable (fun x => x*G (-x)) volume (-c) c at IR
  have reflect : (∫x in (-c)..c,x*G (-x))= -(∫x in (-c)..c,x*G x) := by
    have e := intervalIntegral.integral_comp_neg (a := -c) (b := c) (fun x : ℝ => x*G x)
    simp only [neg_neg,neg_mul,intervalIntegral.integral_neg] at e
    linarith
  have middle : (∫x in (-c)..c,M x)=∫x in (-c)..c,x*(F x-G x) := by
    simp only [M,mul_add,mul_sub]
    rw [intervalIntegral.integral_add IF IR,intervalIntegral.integral_sub IF IG,reflect,sub_eq_add_neg]
  have right : (∫x in c..(c+p),M x)=∫z in (0:ℝ)..p,(c+z)*(F (c+z)+G (-c-z)) := by
    have e := intervalIntegral.integral_comp_add_left (a:=0) (b:=p) M c
    simpa [M,neg_add_rev,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using e.symm
  have left : (∫x in (-c-r)..(-c),M x)= -(∫z in (0:ℝ)..r,(c+z)*(F (-c-z)+G (c+z))) := by
    have e := intervalIntegral.integral_comp_sub_left (a:=0) (b:=r) M (-c)
    rw [sub_zero] at e
    rw [←e,←intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro z hz
    change (-c-z)*(F (-c-z)+G (-(-c-z)))= -((c+z)*(F (-c-z)+G (c+z)))
    rw [show -(-c-z)=c+z by ring]
    ring
  change (∫x in (-c-r)..(c+p),M x)=_
  rw [←intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3,
    ←intervalIntegral.integral_add_adjacent_intervals i1 i2,left,middle,right]
  ring

theorem actual_moment {K : Set P} (k : IsCompact K) (cv : Convex ℝ K) {c p r : ℝ}
    (hc : 0≤c) (hp : 0≤p) (hr : 0≤r) (nonempty : -c-r<c+p)
    (pr : projection K=Icc (-c-r) (c+p)) (pl : projection (-K)=Icc (-c-p) (c+r)) :
    (∫ z in K,z.1) =
    (∫x in (-c)..c,x*(roof K x-roof (-K) x))+
      (∫z in (0:ℝ)..p,(c+z)*(roof K (c+z)+roof (-K) (-c-z)))-
      (∫z in (0:ℝ)..r,(c+z)*(roof K (-c-z)+roof (-K) (c+z))) := by
  have cf := continuous_roof k cv nonempty pr
  have cg := continuous_roof k.neg cv.neg (by linarith) pl
  rw [←moment_decomposition hc hp hr cf cg,horizontal_moment k cv,pr,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le nonempty.le]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le nonempty.le] at hx
  have xr : -x∈projection (-K) := by rw [pl]; exact ⟨by linarith [hx.2],by linarith [hx.1]⟩
  dsimp only
  rw [reflected_roof k xr,neg_neg,sub_eq_add_neg]

end
end Bacher.PlanarBodyRoofs

namespace Bacher.PlanarDirectional
open Set MeasureTheory PlanarMismatchMoment PlanarBodyRoofs PlanarRoofs
noncomputable section

/-- Arbitrary continuous concave roofs in normalized horizontal and vertical
units. Contact points can have any ordinate. No smoothness or restriction on
the common portions of the graphs is needed. -/
theorem roofs {F G : ℝ → ℝ} {c r : ℝ} (r0 : 0≤r) (r1 : r≤1) (hc : 1+r≤c)
    (cf : ConcaveOn ℝ (Icc (-c-r) (c+1)) F) (cg : ConcaveOn ℝ (Icc (-c-1) (c+r)) G)
    (uf : ContinuousOn F (Icc (-c-r) (c+1))) (ug : ContinuousOn G (Icc (-c-1) (c+r)))
    (rightTip : 0≤F (c+1)+G (-c-1)) (leftTip : 0≤F (-c-r)+G (c+r))
    (contact : 0<r → G (-c)= -G c) (longWidth : F c+G (-c)=1)
    (width : 0<r → 0<F (-c)-G (-c))
    (moment : (∫x in (-c-r)..(c+1),x*(F x+G (-x)))=0) :
    let I := volume.real (mismatch (-c) c (fun x => F x-G x))
    1+r≤I ∧ (r<1 → 1+r<I) := by
  let H := fun x => F x-G x
  let W := fun z => F (c+z)+G (-c-z)
  let V := fun z => F (-c-z)+G (c+z)
  let τ := H (-c)
  have c0 : 0≤c := by linarith
  have hf := uf.mono (show Icc (-c) c ⊆ Icc (-c-r) (c+1) from Icc_subset_Icc (by linarith) (by linarith))
  have hg := ug.mono (show Icc (-c) c ⊆ Icc (-c-1) (c+r) from Icc_subset_Icc (by linarith) (by linarith))
  have cont : ContinuousOn H (Icc (-c) c) := hf.sub hg
  have w0 : W 0=1 := by simpa [W] using longWidth
  have slope (x : ℝ) (hx : x∈Icc (-c) c) (y : ℝ) (hy : y∈Icc (-c) c) (xy : x≤y) :
      H x-H y≤y-x := by
    rcases xy.eq_or_lt with rfl|xy
    · simp
    · have h := right_wing_slope zero_lt_one r0 hx.1 xy hy.2 cf cg rightTip
      simpa [H,longWidth] using h
  have fwr (x : ℝ) (hx : x∈Icc 0 1) : c+x∈Icc (-c-r) (c+1) :=
    ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have gwr (x : ℝ) (hx : x∈Icc 0 1) : -c-x∈Icc (-c-1) (c+r) :=
    ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have slopeF := affine_concave (a:=0) (b:=1) (k:=1) (z:=c) cf
    (fun x hx => by simpa [add_comm] using fwr x hx)
  have slopeG := affine_concave (a:=0) (b:=1) (k:= -1) (z:= -c) cg
    (fun x hx => by simpa [sub_eq_add_neg,add_comm] using gwr x hx)
  have cw : ConcaveOn ℝ (Icc 0 1) W := by
    simpa [W,Pi.add_def,sub_eq_add_neg,add_comm] using slopeF.add slopeG
  have uw : ContinuousOn W (Icc 0 1) :=
    (uf.comp (continuous_const.add continuous_id).continuousOn fwr).add
    (ug.comp (continuous_const.sub continuous_id).continuousOn gwr)
  have uv : ContinuousOn V (Icc 0 r) :=
    (uf.comp (continuous_const.sub continuous_id).continuousOn
      (fun x hx => show -c-x∈Icc (-c-r) (c+1) from ⟨by linarith [hx.2],by linarith [hx.1]⟩)).add
    (ug.comp (continuous_const.add continuous_id).continuousOn
      (fun x hx => show c+x∈Icc (-c-1) (c+r) from ⟨by linarith [hx.1],by linarith [hx.2]⟩))
  have eq := moment_decomposition c0 zero_le_one r0 uf ug
  rw [moment] at eq
  change 0=(∫x in (-c)..c,x*H x)+(∫z in (0:ℝ)..1,(c+z)*W z)-
    (∫z in (0:ℝ)..r,(c+z)*V z) at eq
  rcases r0.eq_or_lt with er|rpos
  · subst r
    simp only [intervalIntegral.integral_same,sub_zero] at eq
    have strong := one_wing (by linarith) cont slope cw uw w0 rightTip eq.symm
    simpa [H] using And.intro strong.le (fun _ : (0:ℝ)<1 => strong)
  · have tau0 := width rpos
    have height : F c-G c=1 := by simpa [contact rpos,sub_eq_add_neg] using longWidth
    have short : F (-c)+G c=τ := by simp [τ,H,contact rpos]
    have high (x : ℝ) (hx : x∈Icc (-c) c) (y : ℝ) (hy : y∈Icc (-c) c) (xy : x≤y) :
        H y-H x≤(y-x)/(r/τ) := by
      rcases xy.eq_or_lt with rfl|xy
      · simp
      · have s := left_wing_slope zero_le_one rpos hx.1 xy hy.2 cf cg leftTip
        rw [short] at s
        have e : τ/r*(y-x)=(y-x)/(r/τ) := by field_simp
        exact s.trans_eq e
    have wing (t : ℝ) (ht : t∈Icc (-c) c) (lt : t<c) (ht0 : H t=0) (z : ℝ) (hz : z∈Icc 0 r) :
        V z≤τ-z/(c-t) := by
      rw [←short]
      exact left_wing_width_at zero_le_one ht.1 lt hz.1 hz.2 cf cg height (sub_eq_zero.mp ht0)
    exact two_wing rpos r1 tau0 hc cont slope high ⟨rfl,height⟩ cw uw w0 rightTip uv wing eq.symm

end
end Bacher.PlanarDirectional

namespace Bacher.PlanarDirectional
open Set MeasureTheory PlanarMismatchMoment PlanarBodyRoofs
noncomputable section

theorem scale_mismatch {H : ℝ→ℝ} {c p v : ℝ} (hp : 0<p) (hv : v≠0) :
    volume.real (mismatch (-(c/p)) (c/p) (fun x => H (p*x)/v)) =
      volume.real (mismatch (-c) c H)/p := by
  have eq : mismatch (-(c/p)) (c/p) (fun x => H (p*x)/v)=
      (fun x => p*x) ⁻¹' mismatch (-c) c H := by
    ext x
    change ((-(c/p)≤x ∧ x≤c/p) ∧ H (p*x)/v≠0) ↔ ((-c≤p*x ∧ p*x≤c) ∧ H (p*x)≠0)
    rw [←neg_div,div_le_iff₀ hp,le_div_iff₀ hp,mul_comm x p]
    simp [hv]
  rw [eq,measureReal_def,Real.volume_preimage_mul_left hp.ne',ENNReal.toReal_mul]
  simp [abs_of_pos hp,inv_nonneg.mpr hp.le,measureReal_def,div_eq_inv_mul]

theorem scale_body_moment {F G : ℝ→ℝ} {a b p v : ℝ} (hp : 0<p) (hv : 0<v)
    (h : (∫x in (p*a)..(p*b),x*(F x+G (-x)))=0) :
    (∫x in a..b,x*(F (p*x)/v+G (p*(-x))/v))=0 := by
  let m := fun x : ℝ => x*(F x+G (-x))
  have e := intervalIntegral.integral_comp_mul_left (a:=a) (b:=b) m hp.ne'
  change (∫x in a..b,m (p*x))=p⁻¹ • (∫x in (p*a)..(p*b),m x) at e
  change (∫x in (p*a)..(p*b),m x)=0 at h
  rw [h,smul_zero] at e
  have eq : (∫x in a..b,x*(F (p*x)/v+G (p*(-x))/v)) =
      (∫x in a..b,m (p*x))/(p*v) := by
    rw [←intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp [m]
    rw [mul_neg]
    field_simp
  rw [eq,e,zero_div]

theorem physical_roofs {F G : ℝ → ℝ} {c p q : ℝ} (p0 : 0<p) (q0 : 0≤q)
    (qp : q≤p) (hc : p+q≤c)
    (cf : ConcaveOn ℝ (Icc (-c-q) (c+p)) F) (cg : ConcaveOn ℝ (Icc (-c-p) (c+q)) G)
    (uf : ContinuousOn F (Icc (-c-q) (c+p))) (ug : ContinuousOn G (Icc (-c-p) (c+q)))
    (rightTip : 0≤F (c+p)+G (-c-p)) (leftTip : 0≤F (-c-q)+G (c+q))
    (contact : 0<q → G (-c)= -G c) (longWidth : 0<F c+G (-c))
    (width : 0<q → 0<F (-c)-G (-c))
    (moment : (∫x in (-c-q)..(c+p),x*(F x+G (-x)))=0) :
    let I := volume.real (mismatch (-c) c (fun x => F x-G x))
    p+q≤I ∧ (q<p → p+q<I) := by
  let a := c/p
  let r := q/p
  let v := F c+G (-c)
  have v0 : 0<v := longWidth
  have ap : p*a=c := by dsimp [a]; field_simp
  have rp : p*r=q := by dsimp [r]; field_simp
  have r0 : 0≤r := div_nonneg q0 p0.le
  have r1 : r≤1 := (div_le_one p0).mpr qp
  have ca : 1+r≤a := by
    apply le_of_mul_le_mul_left (a:=p) _ p0
    rw [ap,mul_add,mul_one,rp]
    exact hc
  have x₁ : p*(-a-r)= -c-q := by rw [mul_sub,mul_neg,ap,rp]
  have x₂ : p*(a+1)=c+p := by rw [mul_add,ap,mul_one]
  have x₃ : p*(-a-1)= -c-p := by rw [mul_sub,mul_neg,ap,mul_one]
  have x₄ : p*(a+r)=c+q := by rw [mul_add,ap,rp]
  have mf : MapsTo (fun x => p*x) (Icc (-a-r) (a+1)) (Icc (-c-q) (c+p)) := fun x hx =>
    ⟨x₁ ▸ mul_le_mul_of_nonneg_left hx.1 p0.le,x₂ ▸ mul_le_mul_of_nonneg_left hx.2 p0.le⟩
  have mg : MapsTo (fun x => p*x) (Icc (-a-1) (a+r)) (Icc (-c-p) (c+q)) := fun x hx =>
    ⟨x₃ ▸ mul_le_mul_of_nonneg_left hx.1 p0.le,x₄ ▸ mul_le_mul_of_nonneg_left hx.2 p0.le⟩
  let f := fun x => F (p*x)/v
  let g := fun x => G (p*x)/v
  have conc {S : Set ℝ} {h : ℝ→ℝ} {i j : ℝ} (ch : ConcaveOn ℝ S h)
      (map : MapsTo (fun x => p*x) (Icc i j) S) : ConcaveOn ℝ (Icc i j) (fun x => h (p*x)/v) := by
    have c' := affine_concave (k:=p) (z:=0) ch (show MapsTo (fun x => p*x+0) _ _ by simpa using map)
    refine ⟨convex_Icc _ _,?_⟩
    intro x hx y hy s t hs ht st
    have m := div_le_div_of_nonneg_right (c'.2 hx hy hs ht st) v0.le
    simpa [smul_eq_mul,add_div,mul_div_assoc] using m
  have fc : ContinuousOn f (Icc (-a-r) (a+1)) := (uf.comp (continuous_const.mul continuous_id).continuousOn mf).div_const _
  have gc : ContinuousOn g (Icc (-a-1) (a+r)) := (ug.comp (continuous_const.mul continuous_id).continuousOn mg).div_const _
  have rr : 0≤f (a+1)+g (-a-1) := by simpa [f,g,x₂,x₃,add_div] using div_nonneg rightTip v0.le
  have ll : 0≤f (-a-r)+g (a+r) := by simpa [f,g,x₁,x₄,add_div] using div_nonneg leftTip v0.le
  have qpos (s : 0<r) : 0<q := rp ▸ mul_pos p0 s
  have ct (s : 0<r) : g (-a)= -g a := by simp [g,mul_neg,ap,contact (qpos s),neg_div]
  have w₁ : f a+g (-a)=1 := by simp [f,g,mul_neg,ap,←add_div,v,v0.ne']
  have w₂ (s : 0<r) : 0<f (-a)-g (-a) := by simpa [f,g,mul_neg,ap,sub_div] using div_pos (width (qpos s)) v0
  have m := scale_body_moment p0 v0 (a:=-a-r) (b:=a+1) (by simpa [x₁,x₂] using moment)
  have h := roofs r0 r1 ca (conc cf mf) (conc cg mg) fc gc rr ll ct w₁ w₂ m
  have eq := scale_mismatch (H:=fun x => F x-G x) (c:=c) p0 v0.ne'
  change _ = _ at eq
  simp only [sub_div] at eq
  dsimp only [f,g,a,r] at h
  rw [eq] at h
  have alg : (1+q/p)*p=p+q := by field_simp
  constructor
  · have z := (le_div_iff₀ p0).mp h.1
    simpa only [alg] using z
  · intro strict
    have z := (lt_div_iff₀ p0).mp (h.2 ((div_lt_one p0).mpr strict))
    simpa only [alg] using z

end
end Bacher.PlanarDirectional

namespace Bacher.PlanarDirectional
open Set MeasureTheory PlanarMismatchMoment PlanarBodyRoofs
open scoped Pointwise
noncomputable section

theorem either_roof {F G : ℝ → ℝ} {c p q : ℝ} (p0 : 0<p) (q0 : 0≤q)
    (qp : q≤p) (hc : p+q≤c)
    (cf : ConcaveOn ℝ (Icc (-c-q) (c+p)) F) (cg : ConcaveOn ℝ (Icc (-c-p) (c+q)) G)
    (uf : ContinuousOn F (Icc (-c-q) (c+p))) (ug : ContinuousOn G (Icc (-c-p) (c+q)))
    (rightTip : 0≤F (c+p)+G (-c-p)) (leftTip : 0≤F (-c-q)+G (c+q))
    (contact : 0<q → G (-c)= -G c ∨ F c= -F (-c))
    (longWidth : 0<F c+G (-c)) (shortWidth : 0<q → 0<F (-c)+G c)
    (moment : (∫x in (-c-q)..(c+p),x*(F x+G (-x)))=0) :
    let I := volume.real (mismatch (-c) c (fun x => F x-G x))
    p+q≤I ∧ (q<p → p+q<I) := by
  by_cases first : 0<q → G (-c)= -G c
  · apply physical_roofs p0 q0 qp hc cf cg uf ug rightTip leftTip first longWidth _ moment
    exact fun qpos => by simpa [first qpos] using shortWidth qpos
  push_neg at first
  have swap := (contact first.1).resolve_left first.2
  let f := fun x => G (-x)
  let g := fun x => F (-x)
  have mf : MapsTo (fun x : ℝ => -x) (Icc (-c-q) (c+p)) (Icc (-c-p) (c+q)) :=
    fun x hx => ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have mg : MapsTo (fun x : ℝ => -x) (Icc (-c-p) (c+q)) (Icc (-c-q) (c+p)) :=
    fun x hx => ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have cf' : ConcaveOn ℝ (Icc (-c-q) (c+p)) f := by
    simpa [f] using affine_concave (k:= -1) (z:=0) cg (by simpa using mf)
  have cg' : ConcaveOn ℝ (Icc (-c-p) (c+q)) g := by
    simpa [g] using affine_concave (k:= -1) (z:=0) cf (by simpa using mg)
  have rt : 0≤f (c+p)+g (-c-p) := by
    simpa [f,g,show -(c+p)= -c-p by ring,show -(-c-p)=c+p by ring,add_comm] using rightTip
  have lt : 0≤f (-c-q)+g (c+q) := by
    simpa [f,g,show -(c+q)= -c-q by ring,show -(-c-q)=c+q by ring,add_comm] using leftTip
  have lw : 0<f c+g (-c) := by simpa [f,g,add_comm] using longWidth
  have sw : 0<f (-c)-g (-c) := by simpa [f,g,swap,add_comm] using shortWidth first.1
  have e := physical_roofs p0 q0 qp hc cf' cg' (ug.comp continuous_neg.continuousOn mf)
    (uf.comp continuous_neg.continuousOn mg) rt lt (fun _ => by simpa [g] using swap) lw (fun _ => sw)
    (by simpa [f,g,add_comm] using moment)
  have eq : mismatch (-c) c (fun x => f x-g x)= -mismatch (-c) c (fun x => F x-G x) := by
    ext x
    change ((-c≤x ∧ x≤c) ∧ G (-x)-F (-x)≠0) ↔ ((-c≤ -x ∧ -x≤c) ∧ F (-x)-G (-x)≠0)
    simp only [neg_le_neg_iff,le_neg,sub_ne_zero]
    constructor
    · rintro ⟨⟨a,b⟩,h⟩
      exact ⟨⟨b,by linarith⟩,h.symm⟩
    · rintro ⟨⟨a,b⟩,h⟩
      exact ⟨⟨by linarith,a⟩,h.symm⟩
  simpa [eq,measureReal_def] using e

end
end Bacher.PlanarDirectional

namespace Bacher.PlanarCentroidCore

open MeasureTheory Set
open scoped Pointwise
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- A planar homothetic copy inside a superlevel set bounds its true Lebesgue area. -/
theorem tail_area (rank : Module.finrank ℝ E=2) {K : Set E} (compact : IsCompact K) (convex : Convex ℝ K) {p : E} (hp : p∈K)
    (l : E →L[ℝ] ℝ) (b : ℝ) (nonnegative : ∀x∈K, 0≤l x+b) {t : ℝ} (ht : t∈Icc 0 1) :
    (1-t)^2 * volume.real K ≤
      (volume.restrict K).real {x | t*(l p+b)≤l x+b} := by
  let copy : Set E := (t • p) +ᵥ ((1-t) • K)
  have ar : volume.real copy=(1-t)^2*volume.real K := by
    change (volume ((t • p) +ᵥ ((1-t) • K))).toReal=_
    rw [measure_vadd,Measure.addHaar_smul_of_nonneg _ (sub_nonneg.mpr ht.2),ENNReal.toReal_mul]
    simp [rank,ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr ht.2) _),measureReal_def]
  rw [←ar,measureReal_restrict_apply' compact.measurableSet]
  apply measureReal_mono _ ((measure_mono inter_subset_right).trans_lt compact.measure_lt_top).ne
  rintro x ⟨y,⟨z,hz,rfl⟩,rfl⟩
  change t • p+(1-t) • z∈_
  refine ⟨?_,convex hp hz ht.1 (sub_nonneg.mpr ht.2) (by ring)⟩
  change t*(l p+b)≤l (t • p+(1-t) • z)+b
  simp only [map_add,map_smul,smul_eq_mul]
  nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (nonnegative z hz)]

/-- For any nonnegative affine function on a compact convex body in the plane,
three times its true area integral dominates its value at any point times area. -/
theorem affine_mean (rank : Module.finrank ℝ E=2) {K : Set E} (compact : IsCompact K) (convex : Convex ℝ K) {p : E} (hp : p∈K)
    (l : E →L[ℝ] ℝ) (b : ℝ) (nonnegative : ∀x∈K, 0≤l x+b) :
    (l p+b)*volume.real K ≤ 3*∫ x in K, (l x+b) := by
  let f := fun x : E => l x+b
  let M := f p
  have hM : 0≤M := nonnegative p hp
  have cf : Continuous f := l.continuous.add continuous_const
  have fi : IntegrableOn f K := ContinuousOn.integrableOn_compact compact cf.continuousOn
  have nn : 0 ≤ᵐ[volume.restrict K] f :=
    (ae_restrict_iff' compact.measurableSet).mpr (Filter.Eventually.of_forall nonnegative)
  by_cases zero : M=0
  · change M*volume.real K≤3*∫x in K, f x
    rw [zero,zero_mul]
    exact mul_nonneg (by norm_num) (integral_nonneg_of_ae nn)
  have pos : 0<M := lt_of_le_of_ne hM (Ne.symm zero)
  let g := fun x => min (f x) M
  have gi : IntegrableOn g K := ContinuousOn.integrableOn_compact compact (cf.min continuous_const).continuousOn
  have gn : 0 ≤ᵐ[volume.restrict K] g := nn.mono fun x h => le_min h hM
  have gb : g ≤ᵐ[volume.restrict K] (fun _ => M) := Filter.Eventually.of_forall fun _ => min_le_right .. 
  let tail := fun t : ℝ => (volume.restrict K).real {x | t≤g x}
  have layer : (∫x in K, g x)=∫ t in (0:ℝ)..M, tail t := by
    rw [gi.integral_eq_integral_Ioc_meas_le gn gb,intervalIntegral.integral_of_le hM]
  have anti : Antitone tail := by
    intro s t h
    refine measureReal_mono (fun _ hx => le_trans h hx) ?_
    exact (measure_mono (subset_univ _) |>.trans_lt (by simpa using compact.measure_lt_top)).ne
  have polynomial (x : ℝ) : HasDerivAt
      (fun x : ℝ => -(M-x)^3/(3*M^2)*volume.real K) ((1-x/M)^2*volume.real K) x := by
    convert! (((((hasDerivAt_const x M).sub (hasDerivAt_id x)).pow 3).neg.div_const
      (3*M^2)).mul_const (volume.real K)) using 1
    simp [Pi.neg_apply,Pi.sub_apply]
    field_simp
    ring_nf <;> simp
  have eval : (∫t in (0:ℝ)..M, (1-t/M)^2*volume.real K)=M*volume.real K/3 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => polynomial x)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    field_simp
    ring
  have point (t : ℝ) (ht : t∈Icc 0 M) : (1-t/M)^2*volume.real K≤tail t := by
      have t' : t/M∈Icc 0 1 := ⟨div_nonneg ht.1 hM,(div_le_one pos).mpr ht.2⟩
      have h := tail_area rank compact convex hp l b nonnegative t'
      have tt : (t/M)*(l p+b)=t := div_mul_cancel₀ _ zero
      rw [tt] at h
      have eq : {x | t≤g x}={x | t≤l x+b} := by ext x; simp [g,f,ht.2]
      simpa only [tail,eq] using h
  have bound := intervalIntegral.integral_mono_on hM
    (μ:=volume) (Continuous.intervalIntegrable (show Continuous (fun t:ℝ => (1-t/M)^2*volume.real K) by fun_prop) _ _)
    ((anti.antitoneOn _).intervalIntegrable (a:=0) (b:=M)) point
  rw [eval,←layer] at bound
  have le := integral_mono gi fi (fun x => min_le_left (f x) M)
  change M*volume.real K≤3*∫x in K, f x
  linarith

/-- The true volume centroid at zero forces the reflected half-body inside K. -/
theorem half_negative_mem (rank : Module.finrank ℝ E=2) {K : Set E} (compact : IsCompact K) (convex : Convex ℝ K)
    (hasInterior : (interior K).Nonempty) (centered : (∫x in K, x)=0) {p : E} (hp : p∈K) :
    (-1/2:ℝ) • p∈K := by
  by_contra out
  obtain ⟨l,a,hout,lower⟩ := geometric_hahn_banach_point_closed convex compact.isClosed out
  have h := affine_mean rank compact convex hp l (-a) (fun x hx => by have := lower x hx; linarith)
  have i : IntegrableOn id K := ContinuousOn.integrableOn_compact compact continuous_id.continuousOn
  have li : IntegrableOn (fun x => l x) K := ContinuousOn.integrableOn_compact compact l.continuous.continuousOn
  have consti : IntegrableOn (fun _ : E => -a) K := integrableOn_const compact.measure_lt_top.ne
  rw [integral_add li consti,ContinuousLinearMap.integral_comp_id_comm i l,centered,map_zero,
    zero_add,integral_const,measureReal_restrict_apply_univ,smul_eq_mul] at h
  have vp : 0<volume.real K := ENNReal.toReal_pos
    (ne_of_gt ((isOpen_interior.measure_pos _ hasInterior).trans_le (measure_mono interior_subset)))
    compact.measure_lt_top.ne
  have z : l p+ -a≤3*(-a) := le_of_mul_le_mul_right (a:=volume.real K) (by nlinarith only [h]) vp
  simp only [map_smul,smul_eq_mul] at hout
  linarith

theorem difference_core (rank : Module.finrank ℝ E=2) {K : Set E} (compact : IsCompact K) (convex : Convex ℝ K)
    (hasInterior : (interior K).Nonempty) (centered : (∫x in K, x)=0) {a b : E} (ha : a∈K) (hb : b∈K) :
    (1/3:ℝ) • (a-b)∈K ∧ -((1/3:ℝ) • (a-b))∈K := by
  have sub {x y : E} (hx : x∈K) (hy : y∈K) : (1/3:ℝ) • (x-y)∈K := by
    have h := convex hx (half_negative_mem rank compact convex hasInterior centered hy)
      (show (0:ℝ)≤1/3 by norm_num) (show (0:ℝ)≤2/3 by norm_num) (by norm_num)
    convert h using 1 <;> module
  refine ⟨sub ha hb,?_⟩
  simpa [←smul_neg] using sub hb ha

end
end Bacher.PlanarCentroidCore

namespace Bacher.PlanarBodyRoofs
open Set MeasureTheory
open scoped Pointwise
noncomputable section

theorem reflect_interior (K : Set P) : interior (-K)= -interior K :=
  ((Homeomorph.neg P).preimage_interior K).symm

theorem zero_inside {K : Set P} (k : IsCompact K) (cv : Convex ℝ K) (ne : (interior K).Nonempty)
    (centroid : (∫p in K,p)=0) : (0:P)∈interior K := by
  obtain ⟨x,hx⟩ := ne
  have hy := PlanarCentroidCore.half_negative_mem (by simp : Module.finrank ℝ P=2)
    k cv ⟨x,hx⟩ centroid (interior_subset hx)
  have h := cv.combo_interior_closure_mem_interior hx (subset_closure hy)
    (show (0:ℝ)<1/3 by norm_num) (show (0:ℝ)≤2/3 by norm_num) (by norm_num)
  convert h using 1 <;> module

theorem core_ne {K : Set P} (k : IsCompact K) (cv : Convex ℝ K) (ne : (interior K).Nonempty)
    (centroid : (∫p in K,p)=0) : (interior (K∩ -K)).Nonempty := by
  have z := zero_inside k cv ne centroid
  refine ⟨0,?_⟩
  rw [interior_inter,reflect_interior]
  simpa using And.intro z z

theorem support_radius {K : Set P} (k : IsCompact K) (cv : Convex ℝ K) (ne : (interior K).Nonempty)
    (centroid : (∫p in K,p)=0) {c p q : ℝ} (c0 : 0≤c) (p0 : 0≤p) (q0 : 0≤q)
    (kD : projection K=Icc (-c-q) (c+p)) (core : projection (K∩ -K)=Icc (-c) c) : p+q≤c := by
  have a : c+p∈projection K := by rw [kD]; exact ⟨by linarith,le_rfl⟩
  have b : -c-q∈projection K := by rw [kD]; exact ⟨le_rfl,by linarith⟩
  obtain ⟨⟨A,y⟩,hy,eA⟩ := a
  obtain ⟨⟨B,z⟩,hz,eB⟩ := b
  change A=c+p at eA
  change B= -c-q at eB
  subst A
  subst B
  have h := PlanarCentroidCore.difference_core (by simp : Module.finrank ℝ P=2) k cv ne centroid hy hz
  have bound : (1/3:ℝ)*((c+p)-(-c-q))∈projection (K∩ -K) := ⟨_,h,rfl⟩
  rw [core] at bound
  linarith [bound.2]

theorem full_fiber_width {K : Set P} (k : IsCompact K) (cv : Convex ℝ K) (ne : (interior K).Nonempty)
    {x : ℝ} (hx : x∈interior (projection K)) : floor K x<roof K x := by
  rw [←projection_interior cv ne] at hx
  obtain ⟨⟨x,y⟩,hy,rfl⟩ := hx
  have h := (interior_iff k cv x y).mp hy
  exact h.2.1.trans h.2.2

/-- On a supporting line of the intersection lying inside both projection
intervals, exactly one roof touches the floor of the other body. -/
theorem contact_pair {K L : Set P} (k : IsCompact K) (l : IsCompact L)
    (cv : Convex ℝ K) (cl : Convex ℝ L) (kn : (interior K).Nonempty) (ln : (interior L).Nonempty)
    {x : ℝ} (ix : x∈interior (projection K)) (iy : x∈interior (projection L))
    (touch : x∈projection (K∩L)) (endpt : x∉interior (projection (K∩L))) :
    floor K x=roof L x ∨ floor L x=roof K x := by
  obtain ⟨⟨w,y⟩,⟨yk,yl⟩,rfl⟩ := touch
  let x := w
  have cross₁ := (floor_le k yk).trans (le_roof l yl)
  have cross₂ := (floor_le l yl).trans (le_roof k yk)
  by_contra no
  push_neg at no
  have one := lt_of_le_of_ne cross₁ no.1
  have two := lt_of_le_of_ne cross₂ no.2
  have gap : max (floor K x) (floor L x) < min (roof K x) (roof L x) :=
    lt_min (max_lt (full_fiber_width k cv kn ix) two) (max_lt one (full_fiber_width l cl ln iy))
  obtain ⟨v,lo,up⟩ := exists_between gap
  have iK : (x,v)∈interior K := (interior_iff k cv ..).mpr
    ⟨ix,(le_max_left ..).trans_lt lo,up.trans_le (min_le_left ..)⟩
  have iL : (x,v)∈interior L := (interior_iff l cl ..).mpr
    ⟨iy,(le_max_right ..).trans_lt lo,up.trans_le (min_le_right ..)⟩
  apply endpt
  apply isOpenMap_fst.image_interior_subset (K∩L)
  exact ⟨(x,v),by rw [interior_inter]; exact ⟨iK,iL⟩,rfl⟩

end
end Bacher.PlanarBodyRoofs

namespace Bacher.PlanarBodyRoofs
open MeasureTheory Set Filter
open scoped Pointwise
noncomputable section

def topInside (K L : Set P) (x : ℝ) : ℝ := by
  classical
  exact if x∈projection K ∧ (x,roof K x)∈interior L then 1 else 0

def topOutside (K L : Set P) (x : ℝ) : ℝ := by
  classical
  exact if x∈projection K ∧ (x,roof K x)∉L then 1 else 0

def mismatchSet (K L : Set P) := {x | x∈interior (projection (K∩L)) ∧ roof K x≠roof L x}

theorem open_mismatch {K L : Set P} (k : IsCompact K) (l : IsCompact L) (cv : Convex ℝ K)
    (cl : Convex ℝ L) : IsOpen (mismatchSet K L) := by
  let D := interior (projection (K∩L))
  have sK : D⊆interior (projection K) := interior_mono (image_mono inter_subset_left)
  have sL : D⊆interior (projection L) := interior_mono (image_mono inter_subset_right)
  have f := ((roof_concave k cv).continuousOn_interior.mono sK).sub
    ((roof_concave l cl).continuousOn_interior.mono sL)
  have op := f.isOpen_inter_preimage isOpen_interior (isClosed_singleton (X:=ℝ) (x:=0)).isOpen_compl
  convert op using 1
  ext x
  simp [mismatchSet,D,sub_ne_zero]

theorem paired_inside_ae {K L : Set P} (k : IsCompact K) (l : IsCompact L)
    (cv : Convex ℝ K) (cl : Convex ℝ L) (ne : (interior (K∩L)).Nonempty)
    {a b : ℝ} (proj : projection (K∩L)=Icc a b) :
    (fun x => topInside K L x+topInside L K x) =ᵐ[volume]
      (mismatchSet K L).indicator (fun _ => (1:ℝ)) := by
  classical
  have almost (z : ℝ) : ∀ᵐ x : ℝ, x≠z := measure_eq_zero_iff_ae_notMem.mp (measure_singleton z)
  filter_upwards [almost a,almost b] with x xa xb
  by_cases hx : x∈projection (K∩L)
  · have xi : x∈interior (projection (K∩L)) := by
      rw [proj] at hx
      rw [proj,interior_Icc]
      exact ⟨lt_of_le_of_ne hx.1 xa.symm,lt_of_le_of_ne hx.2 xb⟩
    have xx : x∈interior (projection (L∩K)) := by rwa [inter_comm]
    have ne' : (interior (L∩K)).Nonempty := by rwa [inter_comm]
    have xk : x∈projection K := image_mono inter_subset_left hx
    have xl : x∈projection L := image_mono inter_subset_right hx
    have h₁ := (classify_roof k l cv cl ne xi).1
    have h₂ := (classify_roof l k cl cv ne' xx).1
    rcases lt_trichotomy (roof K x) (roof L x) with q|q|q
    · simp [topInside,xk,xl,h₁,h₂,mismatchSet,xi,q,q.not_gt,q.ne,Set.indicator]
    · have notInside : (x,roof L x)∉interior L := fun h => (lt_irrefl _ ((interior_iff l cl ..).mp h).2.2)
      simp [topInside,xk,xl,h₁,h₂,mismatchSet,xi,q,Set.indicator,notInside]
    · simp [topInside,xk,xl,h₁,h₂,mismatchSet,xi,q,q.not_gt,q.ne',Set.indicator]
  · have hk : ¬(x∈projection K ∧ (x,roof K x)∈interior L) := fun z =>
      hx ⟨_,⟨roof_mem k z.1,interior_subset z.2⟩,rfl⟩
    have hl : ¬(x∈projection L ∧ (x,roof L x)∈interior K) := fun z =>
      hx ⟨_,⟨interior_subset z.2,roof_mem l z.1⟩,rfl⟩
    have no : x∉interior (projection (K∩L)) := fun z => hx (interior_subset z)
    simp [topInside,hk,hl,mismatchSet,no,Set.indicator]

/-- The actual two upper boundary endpoint indicators integrate to horizontal
mismatch length. For L = −K the second endpoint equals the reflected lower one. -/
theorem projected_inside {K L : Set P} (k : IsCompact K) (l : IsCompact L)
    (cv : Convex ℝ K) (cl : Convex ℝ L) (ne : (interior (K∩L)).Nonempty)
    {a b : ℝ} (proj : projection (K∩L)=Icc a b) :
    (∫x, topInside K L x+topInside L K x)=volume.real (mismatchSet K L) := by
  rw [integral_congr_ae (paired_inside_ae k l cv cl ne proj),integral_indicator (open_mismatch k l cv cl).measurableSet]
  simp [integral_const,measureReal_restrict_apply_univ]

end
end Bacher.PlanarBodyRoofs

namespace Bacher.PlanarBodyRoofs
open MeasureTheory Set Filter
open scoped Pointwise
noncomputable section

def wingProjection (K L : Set P) := projection K \ projection (K∩L)

theorem paired_outside_ae {K L : Set P} (k : IsCompact K) (l : IsCompact L)
    (cv : Convex ℝ K) (cl : Convex ℝ L) (ne : (interior (K∩L)).Nonempty)
    {a b : ℝ} (proj : projection (K∩L)=Icc a b) :
    (fun x => topOutside K L x+topOutside L K x) =ᵐ[volume]
      (fun x => (mismatchSet K L).indicator (fun _ => (1:ℝ)) x+
        (wingProjection K L).indicator (fun _ => (1:ℝ)) x+
        (wingProjection L K).indicator (fun _ => (1:ℝ)) x) := by
  classical
  have almost (z : ℝ) : ∀ᵐ x : ℝ, x≠z := measure_eq_zero_iff_ae_notMem.mp (measure_singleton z)
  filter_upwards [almost a,almost b] with x xa xb
  by_cases hx : x∈projection (K∩L)
  · have xi : x∈interior (projection (K∩L)) := by
      rw [proj] at hx
      rw [proj,interior_Icc]
      exact ⟨lt_of_le_of_ne hx.1 xa.symm,lt_of_le_of_ne hx.2 xb⟩
    have xx : x∈interior (projection (L∩K)) := by rwa [inter_comm]
    have ne' : (interior (L∩K)).Nonempty := by rwa [inter_comm]
    have xk : x∈projection K := image_mono inter_subset_left hx
    have xl : x∈projection L := image_mono inter_subset_right hx
    have h₁ := (classify_roof k l cv cl ne xi).2.1
    have h₂ := (classify_roof l k cl cv ne' xx).2.1
    have wk : x∉wingProjection K L := fun z => z.2 hx
    have wl : x∉wingProjection L K := fun z => z.2 (by rwa [inter_comm])
    rw [indicator_of_notMem wk,indicator_of_notMem wl,add_zero,add_zero]
    rcases lt_trichotomy (roof K x) (roof L x) with q|q|q
    · simp [topOutside,xk,xl,h₁,h₂,mismatchSet,xi,q,q.not_gt,q.ne,Set.indicator]
    · have ml : (x,roof L x)∈L := roof_mem l xl
      simp [topOutside,xk,xl,h₁,h₂,mismatchSet,xi,q,Set.indicator,ml]
    · simp [topOutside,xk,xl,h₁,h₂,mismatchSet,xi,q,q.not_gt,q.ne',Set.indicator]
  · have hx' : x∉projection (L∩K) := by rwa [inter_comm]
    have kex (xk : x∈projection K) : (x,roof K x)∉L := fun z => hx ⟨_,⟨roof_mem k xk,z⟩,rfl⟩
    have lex (xl : x∈projection L) : (x,roof L x)∉K := fun z => hx ⟨_,⟨z,roof_mem l xl⟩,rfl⟩
    have no : x∉interior (projection (K∩L)) := fun z => hx (interior_subset z)
    by_cases xk : x∈projection K <;> by_cases xl : x∈projection L <;>
      simp_all [topOutside,mismatchSet,wingProjection,Set.indicator]

theorem projected_outside {K L : Set P} (k : IsCompact K) (l : IsCompact L)
    (cv : Convex ℝ K) (cl : Convex ℝ L) (ne : (interior (K∩L)).Nonempty)
    {a b : ℝ} (proj : projection (K∩L)=Icc a b) :
    (∫x, topOutside K L x+topOutside L K x)=volume.real (mismatchSet K L)+
      volume.real (wingProjection K L)+volume.real (wingProjection L K) := by
  classical
  have kc := k.image continuous_fst
  have lc := l.image continuous_fst
  have cc := (k.inter_right l.isClosed).image continuous_fst
  have sk : MeasurableSet (wingProjection K L) := kc.measurableSet.diff cc.measurableSet
  have sl : MeasurableSet (wingProjection L K) := by
    unfold wingProjection
    rw [inter_comm]
    exact lc.measurableSet.diff cc.measurableSet
  have sm := (open_mismatch k l cv cl).measurableSet
  have mk : mismatchSet K L⊆projection K := fun _ h => image_mono inter_subset_left (interior_subset h.1)
  have ik (S : Set ℝ) (ms : MeasurableSet S) (fin : volume S<⊤) :
      Integrable (S.indicator (fun _ => (1:ℝ))) volume := by
    exact (integrableOn_const fin.ne).integrable_indicator ms
  have im := ik _ sm ((measure_mono mk).trans_lt kc.measure_lt_top)
  have i₁ := ik _ sk ((measure_mono (show wingProjection K L⊆projection K from sdiff_subset)).trans_lt kc.measure_lt_top)
  have i₂ := ik _ sl ((measure_mono (show wingProjection L K⊆projection L from sdiff_subset)).trans_lt lc.measure_lt_top)
  have isum : Integrable (fun x => (mismatchSet K L).indicator (fun _ => (1:ℝ)) x+
      (wingProjection K L).indicator (fun _ => (1:ℝ)) x) volume := im.add i₁
  rw [integral_congr_ae (paired_outside_ae k l cv cl ne proj),integral_add isum i₂,
    integral_add im i₁,integral_indicator sm,integral_indicator sk,integral_indicator sl]
  simp [integral_const]

end
end Bacher.PlanarBodyRoofs

namespace Bacher.PlanarBodyRoofs
open Set MeasureTheory PlanarMismatchMoment
open scoped Pointwise
noncomputable section

theorem reflect_projection (K : Set P) : projection (-K)= -projection K := by
  ext x
  constructor
  · rintro ⟨⟨u,y⟩,h,rfl⟩
    exact ⟨(-u,-y),h,rfl⟩
  · rintro ⟨⟨u,y⟩,h,e⟩
    refine ⟨(-u,-y),by simpa using h,?_⟩
    change u= -x at e
    change -u=x
    linarith

theorem reflected_interval {K : Set P} {c p q : ℝ} (D : projection K=Icc (-c-q) (c+p)) :
    projection (-K)=Icc (-c-p) (c+q) := by
  rw [reflect_projection,D]
  ext x
  change (-c-q≤ -x ∧ -x≤c+p) ↔ (-c-p≤x ∧ x≤c+q)
  constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith

theorem chart_mismatch {K L : Set P} {c : ℝ} (D : projection (K∩L)=Icc (-c) c) :
    volume.real (mismatchSet K L)=volume.real (mismatch (-c) c (fun x => roof K x-roof L x)) := by
  apply congrArg ENNReal.toReal
  apply measure_congr
  have almost (z : ℝ) : ∀ᵐ x : ℝ, x≠z := measure_eq_zero_iff_ae_notMem.mp (measure_singleton z)
  filter_upwards [almost (-c),almost c] with x e₁ e₂
  apply propext
  change (x∈interior (projection (K∩L)) ∧ _) ↔ (x∈Icc (-c) c ∧ _)
  rw [D,interior_Icc,sub_ne_zero]
  exact and_congr_left fun _ => and_congr ⟨LT.lt.le,fun h => lt_of_le_of_ne h e₁.symm⟩
    ⟨LT.lt.le,fun h => lt_of_le_of_ne h e₂⟩

theorem projected_wings {K L : Set P} {c p q : ℝ} (c0 : 0≤c) (p0 : 0≤p) (q0 : 0≤q)
    (D : projection K=Icc (-c-q) (c+p)) (core : projection (K∩L)=Icc (-c) c) :
    volume.real (wingProjection K L)=p+q := by
  unfold wingProjection
  rw [D,core]
  have sub : Icc (-c) c ⊆ Icc (-c-q) (c+p) := Icc_subset_Icc (by linarith) (by linarith)
  rw [measureReal_sdiff (μ:=volume) sub measurableSet_Icc isCompact_Icc.measure_lt_top.ne,
    Real.volume_real_Icc_of_le (by linarith : -c-q≤c+p),Real.volume_real_Icc_of_le (by linarith : -c≤c)]
  ring

theorem chart_counts {K : Set P} {c p q : ℝ} (k : IsCompact K) (cv : Convex ℝ K)
    (ne : (interior (K∩ -K)).Nonempty) (c0 : 0≤c) (p0 : 0≤p) (q0 : 0≤q)
    (D : projection K=Icc (-c-q) (c+p)) (core : projection (K∩ -K)=Icc (-c) c) :
    let I := volume.real (mismatch (-c) c (fun x => roof K x-roof (-K) x))
    (∫x,topInside K (-K) x+topInside (-K) K x)=I ∧
      (∫x,topOutside K (-K) x+topOutside (-K) K x)=I+2*(p+q) := by
  have e := chart_mismatch core
  have mk := projected_wings c0 p0 q0 D core
  have ml := projected_wings c0 q0 p0 (reflected_interval D) (by rwa [inter_comm] : projection (-K∩K)=Icc (-c) c)
  exact ⟨(projected_inside k k.neg cv cv.neg ne core).trans e,by
    rw [projected_outside k k.neg cv cv.neg ne core,e,mk,ml]; ring⟩

end
end Bacher.PlanarBodyRoofs

namespace Bacher.PlanarBodyRoofs
open Set MeasureTheory PlanarMismatchMoment PlanarDirectional
open scoped Pointwise
noncomputable section

/-- The Cauchy projection inequality in an arbitrary coordinate chart. All
roof, support, centroid and inside/outside data are calculated from K. -/
theorem body_in_chart {K : Set P} (k : IsCompact K) (cv : Convex ℝ K) (ne : (interior K).Nonempty)
    (centroid : (∫z in K,z)=0) {c p q : ℝ} (c0 : 0≤c) (p0 : 0<p) (q0 : 0≤q) (qp : q≤p)
    (D : projection K=Icc (-c-q) (c+p)) (core : projection (K∩ -K)=Icc (-c) c) :
    let I := ∫x,topInside K (-K) x+topInside (-K) K x
    let E := ∫x,topOutside K (-K) x+topOutside (-K) K x
    E≤3*I ∧ (q<p → E<3*I) := by
  let F := roof K
  let G := roof (-K)
  have R := reflected_interval D
  have cn := core_ne k cv ne centroid
  have hc := support_radius k cv ne centroid c0 p0.le q0 D core
  have cpos : 0<c := by linarith
  have da : -c-q<c+p := by linarith
  have db : -c-p<c+q := by linarith
  have cf : ConcaveOn ℝ (Icc (-c-q) (c+p)) F := D ▸ roof_concave k cv
  have cg : ConcaveOn ℝ (Icc (-c-p) (c+q)) G := R ▸ roof_concave k.neg cv.neg
  have uf := continuous_roof k cv da D
  have ug := continuous_roof k.neg cv.neg db R
  have mir (x : ℝ) (h : x∈projection K) : G (-x)= -floor K x := by
    have h' : -x∈projection (-K) := by simpa [reflect_projection] using h
    simpa [G] using reflected_roof k h'
  have width_ge (x : ℝ) (h : x∈projection K) : 0≤F x+G (-x) := by
    rw [mir x h]
    exact sub_nonneg.mpr (floor_le k (roof_mem k h))
  have width_pos (x : ℝ) (h : x∈interior (projection K)) : 0<F x+G (-x) := by
    rw [mir x (interior_subset h)]
    exact sub_pos.mpr (full_fiber_width k cv ne h)
  have rt : 0≤F (c+p)+G (-c-p) := by
    simpa [show -(c+p)= -c-p by ring] using width_ge (c+p) (D ▸ (right_mem_Icc.mpr da.le))
  have lt : 0≤F (-c-q)+G (c+q) := by
    simpa [show -(-c-q)=c+q by ring] using width_ge (-c-q) (D ▸ (left_mem_Icc.mpr da.le))
  have ic : c∈interior (projection K) := by rw [D,interior_Icc]; exact ⟨by linarith,by linarith⟩
  have contact (hq : 0<q) : G (-c)= -G c ∨ F c= -F (-c) := by
    have il : c∈interior (projection (-K)) := by rw [R,interior_Icc]; exact ⟨by linarith,by linarith⟩
    have mid : c∈projection (K∩ -K) := by rw [core]; exact ⟨by linarith,le_rfl⟩
    have endpt : c∉interior (projection (K∩ -K)) := by rw [core,interior_Icc]; simp
    have ln : (interior (-K)).Nonempty := by rw [reflect_interior]; exact ne.neg
    rcases contact_pair k k.neg cv cv.neg ne ln ic il mid endpt with a|a
    · exact Or.inl (by rw [mir c (interior_subset ic),a])
    · have g' := reflected_roof k.neg (x:=-c) (by simpa [reflect_projection] using interior_subset il)
      simp only [neg_neg] at g'
      change floor (-K) c=F c at a
      change F (-c)= -floor (-K) c at g'
      exact Or.inr (by linarith)
  have sw (hq : 0<q) : 0<F (-c)+G c := by
    have ic' : -c∈interior (projection K) := by rw [D,interior_Icc]; exact ⟨by linarith,by linarith⟩
    simpa using width_pos (-c) ic'
  have hi : IntegrableOn id K := continuous_id.continuousOn.integrableOn_compact k
  have hz := (ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm hi
  change (∫z in K,z.1)=(∫z in K,z).1 at hz
  rw [centroid] at hz
  have m : (∫x in (-c-q)..(c+p),x*(F x+G (-x)))=0 := by
    calc
      _ = (∫z in K,z.1) := (moment_decomposition c0 p0.le q0 uf ug).trans
        (actual_moment k cv c0 p0.le q0 da D R).symm
      _ = _ := hz
  obtain ⟨weak,strong⟩ := either_roof p0 q0 qp hc cf cg uf ug rt lt contact (width_pos c ic) sw m
  obtain ⟨ins,out⟩ := chart_counts k cv cn c0 p0.le q0 D core
  dsimp only [F,G] at weak strong
  dsimp only
  rw [ins,out]
  exact ⟨by linarith,fun h => by linarith [strong h]⟩

end
end Bacher.PlanarBodyRoofs

namespace Bacher.PlanarBodyRoofs
open Set MeasureTheory
open scoped Pointwise
noncomputable section

theorem projection_segment {K : Set P} (k : IsCompact K) (cv : Convex ℝ K) (ne : K.Nonempty) :
    projection K=Icc (sInf (projection K)) (sSup (projection K)) := by
  have c := k.image continuous_fst
  have n := ne.image Prod.fst
  apply Subset.antisymm
  · exact fun x h => ⟨csInf_le c.bddBelow h,le_csSup c.bddAbove h⟩
  · exact (projection_convex cv).ordConnected.out (c.sInf_mem n) (c.sSup_mem n)

theorem centroid_neg {K : Set P} (centroid : (∫z in K,z)=0) : (∫z in -K,z)=0 := by
  have h := (Measure.measurePreserving_neg (volume : Measure P)).setIntegral_preimage_emb
    (MeasurableEquiv.neg P).measurableEmbedding id K
  change (∫z in -K, -z)= ∫z in K,z at h
  rw [integral_neg (fun z : P => z),centroid] at h
  exact neg_eq_zero.mp h

/-- All centered full-dimensional compact convex planar bodies satisfy the sharp
directional bound; inequality is strict whenever the two support distances differ.
No representation of the support, roofs, or contact sets is supplied as input. -/
theorem body_direction {K : Set P} (k : IsCompact K) (cv : Convex ℝ K) (ne : (interior K).Nonempty)
    (centroid : (∫z in K,z)=0) :
    let I := ∫x,topInside K (-K) x+topInside (-K) K x
    let E := ∫x,topOutside K (-K) x+topOutside (-K) K x
    E≤3*I ∧ (sSup (projection K)≠ -sInf (projection K) → E<3*I) := by
  let C := K∩ -K
  let c := sSup (projection C)
  let a := sInf (projection K)
  let b := sSup (projection K)
  let p := b-c
  let q := -a-c
  have kne : K.Nonempty := ne.mono interior_subset
  have cn := core_ne k cv ne centroid
  have cc : IsCompact C := k.inter_right k.neg.isClosed
  have cc' : IsCompact (projection C) := cc.image continuous_fst
  have cn' : (projection C).Nonempty := (cn.mono interior_subset).image Prod.fst
  have sym : -C=C := by
    ext x
    change (-x∈K ∧ - -x∈K) ↔ (x∈K ∧ -x∈K)
    simp [and_comm]
  have ps : -(projection C)=projection C := by rw [←reflect_projection,sym]
  have refl {x : ℝ} (hx : x∈projection C) : -x∈projection C := by
    rw [←ps]
    simpa using hx
  have mn : sInf (projection C)= -c := by
    have l := csInf_le cc'.bddBelow (refl (cc'.sSup_mem cn'))
    have u := le_csSup cc'.bddAbove (refl (cc'.sInf_mem cn'))
    change _ ≤c at u
    exact le_antisymm l (by linarith)
  have core : projection C=Icc (-c) c := (projection_segment cc (cv.inter cv.neg)
    (cn.mono interior_subset)).trans (by rw [mn])
  have c0 : 0≤c := by
    have h := csInf_le cc'.bddBelow (cc'.sSup_mem cn')
    rw [mn] at h
    change -c≤c at h
    linarith
  have D' : projection K=Icc a b := projection_segment k cv kne
  have sub : projection C⊆projection K := image_mono inter_subset_left
  have upper : c∈projection K := sub (cc'.sSup_mem cn')
  have lower : -c∈projection K := sub (refl (cc'.sSup_mem cn'))
  rw [D'] at upper lower
  have p0 : 0≤p := sub_nonneg.mpr upper.2
  have q0 : 0≤q := by dsimp [q]; linarith [lower.1]
  have D : projection K=Icc (-c-q) (c+p) := by
    rw [D']
    congr 1 <;> dsimp [p,q] <;> ring
  by_cases ord : q≤p
  · by_cases positive : 0<p
    · obtain ⟨weak,strong⟩ := body_in_chart k cv ne centroid c0 positive q0 ord D core
      exact ⟨weak,fun no => strong (lt_of_le_of_ne ord (by
        intro eq
        apply no
        change b= -a
        dsimp [p,q] at eq
        linarith))⟩
    · have pe : p=0 := by linarith
      have qe : q=0 := by linarith
      obtain ⟨inside,outside⟩ := chart_counts k cv cn c0 p0 q0 D core
      dsimp only
      rw [inside,outside,pe,qe]
      have n : 0≤volume.real (PlanarMismatchMoment.mismatch (-c) c (fun x => roof K x-roof (-K) x)) := measureReal_nonneg
      exact ⟨by linarith,fun no => (no (by change b= -a; dsimp [p,q] at pe qe; linarith)).elim⟩
  · have lt : p<q := lt_of_not_ge ord
    have nL : (interior (-K)).Nonempty := by rw [reflect_interior]; exact ne.neg
    have co : projection (-K∩ -(-K))=Icc (-c) c := by simpa [C,inter_comm] using core
    obtain ⟨weak,strong⟩ := body_in_chart k.neg cv.neg nL (centroid_neg centroid) c0
      (p0.trans_lt lt) p0 lt.le (reflected_interval D) co
    simpa only [neg_neg,add_comm] using And.intro weak
      (fun _ : sSup (projection K)≠ -sInf (projection K) => strong lt)

end
end Bacher.PlanarBodyRoofs

namespace Bacher.PlanarBodyRoofs
open Set MeasureTheory
open scoped Pointwise
noncomputable section

def bottomInside (K L : Set P) (x : ℝ) : ℝ := by
  classical
  exact if x∈projection K ∧ (x,floor K x)∈interior L then 1 else 0

def bottomOutside (K L : Set P) (x : ℝ) : ℝ := by
  classical
  exact if x∈projection K ∧ (x,floor K x)∉L then 1 else 0

theorem bottom_reflect {K : Set P} (k : IsCompact K) (x : ℝ) :
    bottomInside K (-K) x=topInside (-K) K (-x) ∧
    bottomOutside K (-K) x=topOutside (-K) K (-x) := by
  by_cases h : x∈projection K
  · have r : -x∈projection (-K) := by simpa [reflect_projection] using h
    have roo : roof (-K) (-x)= -floor K x := by simpa using reflected_roof k r
    have mi : (x,floor K x)∈interior (-K) ↔ (-x,-floor K x)∈interior K := by rw [reflect_interior]; rfl
    have mo : (x,floor K x)∉ -K ↔ (-x,-floor K x)∉K := Iff.rfl
    unfold bottomInside topInside bottomOutside topOutside
    constructor
    · by_cases yes : (x,floor K x)∈interior (-K)
      · rw [if_pos ⟨h,yes⟩,if_pos ⟨r,by rw [roo]; exact mi.mp yes⟩]
      · rw [if_neg (fun w => yes w.2),if_neg (fun w => yes (mi.mpr (roo ▸ w.2)))]
    · by_cases yes : (x,floor K x)∉ -K
      · rw [if_pos ⟨h,yes⟩,if_pos ⟨r,by rw [roo]; exact mo.mp yes⟩]
      · rw [if_neg (fun w => yes w.2),if_neg (fun w => yes (mo.mpr (roo ▸ w.2)))]
  · have r : -x∉projection (-K) := by simpa [reflect_projection] using h
    simp [bottomInside,topInside,bottomOutside,topOutside,h,r]

theorem integrable_top {K L : Set P} (k : IsCompact K) (l : IsCompact L) (cv : Convex ℝ K)
    (ne : (interior K).Nonempty) :
    Integrable (topInside K L) volume ∧ Integrable (topOutside K L) volume := by
  classical
  let D := projection K
  let a := sInf D
  let b := sSup D
  have ks : IsCompact D := k.image continuous_fst
  have pr : D=Icc a b := projection_segment k cv (ne.mono interior_subset)
  have ab : a<b := by
    obtain ⟨z,hz⟩ := ne
    have hz' : z.1∈interior D := isOpenMap_fst.image_interior_subset K ⟨z,hz,rfl⟩
    rw [pr,interior_Icc] at hz'
    exact hz'.1.trans hz'.2
  have cont : ContinuousOn (fun x => (x,roof K x)) D :=
    continuous_id.continuousOn.prodMk (pr ▸ continuous_roof k cv ab pr)
  have aux (S : Set P) (op : IsOpen S) :
      Integrable ((D∩(fun x => (x,roof K x)) ⁻¹' S).indicator (fun _ => (1:ℝ))) volume := by
    let A := D∩(fun x => (x,roof K x)) ⁻¹' S
    have e : A=D \ (D∩(fun x => (x,roof K x)) ⁻¹' Sᶜ) := by
      ext x
      simp only [A,mem_inter_iff,mem_sdiff,mem_preimage,mem_compl_iff]
      tauto
    have am : MeasurableSet A := by
      rw [e]
      exact ks.measurableSet.diff (cont.preimage_isClosed_of_isClosed ks.isClosed op.isClosed_compl).measurableSet
    exact (integrableOn_const ((measure_mono (show A⊆D from inter_subset_left)).trans_lt ks.measure_lt_top).ne).integrable_indicator am
  constructor
  · convert aux (interior L) isOpen_interior using 1
    funext x
    simp [topInside,D,Set.indicator]
  · convert aux Lᶜ l.isClosed.isOpen_compl using 1
    funext x
    simp [topOutside,D,Set.indicator]

/-- A line is counted once per upper or lower endpoint on the exterior or
interior boundary. Supports with vertical faces occur only at two x values. -/
theorem endpoint_direction {K : Set P} (k : IsCompact K) (cv : Convex ℝ K) (ne : (interior K).Nonempty)
    (centroid : (∫z in K,z)=0) :
    let I := ∫x,topInside K (-K) x+bottomInside K (-K) x
    let E := ∫x,topOutside K (-K) x+bottomOutside K (-K) x
    E≤3*I ∧ (sSup (projection K)≠ -sInf (projection K) → E<3*I) := by
  have n := ne.neg
  have ln : (interior (-K)).Nonempty := by rw [reflect_interior]; exact n
  obtain ⟨ki,ko⟩ := integrable_top (L:=-K) k k.neg cv ne
  obtain ⟨li,lo⟩ := integrable_top (L:=K) k.neg k cv.neg ln
  have mp := Measure.measurePreserving_neg (volume : Measure ℝ)
  have eI : bottomInside K (-K)=(fun x => topInside (-K) K (-x)) := funext fun x => (bottom_reflect k x).1
  have eO : bottomOutside K (-K)=(fun x => topOutside (-K) K (-x)) := funext fun x => (bottom_reflect k x).2
  have bi : Integrable (fun x => topInside (-K) K (-x)) volume :=
    (mp.integrable_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr li
  have bo : Integrable (fun x => topOutside (-K) K (-x)) volume :=
    (mp.integrable_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr lo
  have h := body_direction k cv ne centroid
  dsimp only at h ⊢
  rw [eI,eO,integral_add ki bi,integral_add ko bo,integral_neg_eq_self,integral_neg_eq_self]
  rwa [integral_add ki li,integral_add ko lo] at h

end
end Bacher.PlanarBodyRoofs

namespace Bacher.PlanarBodyRoofs
open Set MeasureTheory Filter
open scoped Pointwise
noncomputable section

def markedEndpoint (K A : Set P) (x : ℝ) : ℝ := by
  classical
  exact (if x∈projection K ∧ (x,roof K x)∈A then (1:ℝ) else 0)+
    (if x∈projection K ∧ (x,floor K x)∈A then 1 else 0)

theorem sum_indicators {ι : Type*} (e : Finset ι) (B : ι→Set P)
    (dis : (e : Set ι).PairwiseDisjoint B) (z : P) :
    ∑i∈e,(B i).indicator (fun _ => (1:ℝ)) z=(⋃i∈e,B i).indicator (fun _ => (1:ℝ)) z := by
  classical
  by_cases ex : z∈⋃i∈e,B i
  · obtain ⟨i,ie,iz⟩ := mem_iUnion₂.mp ex
    rw [Finset.sum_eq_single i,indicator_of_mem iz,indicator_of_mem ex]
    · intro j je ne
      apply indicator_of_notMem
      exact fun jz => Set.disjoint_left.mp (dis ie je ne.symm) iz jz
    · exact fun no => (no ie).elim
  · rw [indicator_of_notMem ex]
    exact Finset.sum_eq_zero fun i hi => indicator_of_notMem (fun h => ex (mem_iUnion₂.mpr ⟨i,hi,h⟩)) _

theorem frontier_endpoint {K : Set P} (k : IsCompact K) (cv : Convex ℝ K)
    {x y : ℝ} (h : (x,y)∈frontier K) (hx : x∈interior (projection K)) :
    y=roof K x ∨ y=floor K x := by
  rw [frontier,k.isClosed.closure_eq] at h
  by_contra no
  push Not at no
  exact h.2 ((interior_iff k cv ..).mpr ⟨hx,
    lt_of_le_of_ne (floor_le k h.1) no.2.symm,lt_of_le_of_ne (le_roof k h.1) no.1⟩)

theorem marked_slices {ι : Type*} (e : Finset ι) (B : ι→Set P) (K A : Set P)
    (k : IsCompact K) (cv : Convex ℝ K) (ne : (interior K).Nonempty)
    (parts : ⋃i∈e,B i=frontier K∩A) (dis : (e : Set ι).PairwiseDisjoint B)
    (single : ∀i∈e,∀ᵐ x : ℝ,∀u v : ℝ,(x,u)∈B i → (x,v)∈B i → u=v) :
    markedEndpoint K A =ᵐ[volume] (fun x => ∑i∈e,(projection (B i)).indicator (fun _ => (1:ℝ)) x) := by
  classical
  let D := projection K
  let a := sInf D
  let b := sSup D
  have pr : D=Icc a b := projection_segment k cv (ne.mono interior_subset)
  have inc (i : ι) (ie : i∈e) : B i⊆frontier K∩A := by
    rw [←parts]
    exact fun z hz => mem_iUnion₂.mpr ⟨i,ie,hz⟩
  have ae : ∀ᵐ x : ℝ,∀i∈e,∀u v : ℝ,(x,u)∈B i → (x,v)∈B i → u=v :=
    (e.eventually_all).mpr single
  have almost (z : ℝ) : ∀ᵐ x : ℝ, x≠z := measure_eq_zero_iff_ae_notMem.mp (measure_singleton z)
  filter_upwards [ae,almost a,almost b] with x sing xa xb
  by_cases hx : x∈D
  · have ix : x∈interior D := by
      rw [pr] at hx
      rw [pr,interior_Icc]
      exact ⟨lt_of_le_of_ne hx.1 xa.symm,lt_of_le_of_ne hx.2 xb⟩
    let u : P := (x,roof K x)
    let l : P := (x,floor K x)
    have uf : u∈frontier K := roof_frontier k cv hx
    have lf : l∈frontier K := floor_frontier k cv hx
    have piece (i : ι) (ie : i∈e) : (projection (B i)).indicator (fun _ => (1:ℝ)) x=
        (B i).indicator (fun _ => (1:ℝ)) u+(B i).indicator (fun _ => (1:ℝ)) l := by
      have unique (hu : u∈B i) : l∉B i := fun hl =>
        (full_fiber_width k cv ne ix).ne' (sing i ie _ _ hu hl)
      have project_iff : x∈projection (B i) ↔ u∈B i ∨ l∈B i := by
        constructor
        · rintro ⟨⟨t,y⟩,h,rfl⟩
          rcases frontier_endpoint k cv (inc i ie h).1 ix with he|he
          · exact Or.inl (by change (t,roof K t)∈B i; rwa [←he])
          · exact Or.inr (by change (t,floor K t)∈B i; rwa [←he])
        · rintro (h|h)
          · exact ⟨u,h,rfl⟩
          · exact ⟨l,h,rfl⟩
      by_cases hu : u∈B i
      · simp [Set.indicator,project_iff,hu,unique hu]
      · by_cases hl : l∈B i <;> simp [Set.indicator,project_iff,hu,hl]
    rw [Finset.sum_congr rfl piece,Finset.sum_add_distrib,sum_indicators e B dis u,sum_indicators e B dis l,parts]
    change x∈projection K at hx
    by_cases up : u∈A <;> by_cases low : l∈A <;>
      simp only [markedEndpoint,hx,true_and,Set.indicator,mem_inter_iff,uf,lf,u,l] at * <;> simp_all
  · have outside (i : ι) (hi : i∈e) : x∉projection (B i) := by
      rintro ⟨z,hz,rfl⟩
      exact hx ⟨z,k.isClosed.frontier_subset (inc i hi hz).1,rfl⟩
    rw [Finset.sum_eq_zero (fun i hi => indicator_of_notMem (outside i hi) _)]
    change x∉projection K at hx
    simp [markedEndpoint,hx]

theorem marked_integral {ι : Type*} (e : Finset ι) (B : ι→Set P) (K A : Set P)
    (k : IsCompact K) (cv : Convex ℝ K) (ne : (interior K).Nonempty)
    (parts : ⋃i∈e,B i=frontier K∩A) (dis : (e : Set ι).PairwiseDisjoint B)
    (single : ∀i∈e,∀ᵐ x : ℝ,∀u v : ℝ,(x,u)∈B i → (x,v)∈B i → u=v)
    (meas : ∀i∈e,MeasurableSet (projection (B i))) :
    (∫x,markedEndpoint K A x)=∑i∈e,volume.real (projection (B i)) := by
  have bnd (i : ι) (ie : i∈e) : projection (B i)⊆projection K := by
    apply image_mono
    intro z hz
    have all : z∈⋃i∈e,B i := mem_iUnion₂.mpr ⟨i,ie,hz⟩
    rw [parts] at all
    exact k.isClosed.frontier_subset all.1
  have ii (i : ι) (ie : i∈e) : Integrable ((projection (B i)).indicator (fun _ => (1:ℝ))) volume :=
    (integrableOn_const ((measure_mono (bnd i ie)).trans_lt (k.image continuous_fst).measure_lt_top).ne).integrable_indicator (meas i ie)
  rw [integral_congr_ae (marked_slices e B K A k cv ne parts dis single),integral_finsetSum e ii]
  apply Finset.sum_congr rfl
  intro i ie
  rw [integral_indicator (meas i ie)]
  simp [integral_const]

end
end Bacher.PlanarBodyRoofs

namespace Bacher.PlanarCrofton
open Set MeasureTheory Real PlanarBodyRoofs
open scoped Pointwise
noncomputable section

def coordinateChart (θ : ℝ) : E ≃L[ℝ] P :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun z => (project θ z,-z 0*sin θ+z 1*cos θ)
    invFun := fun ⟨x,y⟩ => WithLp.toLp 2 ![x*cos θ-y*sin θ,x*sin θ+y*cos θ]
    left_inv := by
      intro z
      ext i
      fin_cases i <;> simp [project] <;>
        first | nlinarith only [congrArg (fun a : ℝ => a*z 0) (sin_sq_add_cos_sq θ)]
              | nlinarith only [congrArg (fun a : ℝ => a*z 1) (sin_sq_add_cos_sq θ)]
    right_inv := by
      rintro ⟨x,y⟩
      apply Prod.ext <;> simp [project] <;>
        first | nlinarith only [congrArg (fun a : ℝ => a*x) (sin_sq_add_cos_sq θ)]
              | nlinarith only [congrArg (fun a : ℝ => a*y) (sin_sq_add_cos_sq θ)]
    map_add' := by
      intro a b
      apply Prod.ext <;> simp [project] <;> ring
    map_smul' := by
      intro t a
      apply Prod.ext <;> simp [project] <;> ring }

theorem chart_centroid {K : Set E} (k : IsCompact K) (centered : (∫z in K,z)=0)
    (e : E ≃L[ℝ] P) : (∫x in e '' K,x)=0 := by
  obtain ⟨c,_,hc⟩ := e.symm.toLinearEquiv.toLinearMap.exists_map_addHaar_eq_smul_addHaar
    volume volume e.symm.surjective
  have mapEq : Measure.map e.symm volume=c • volume := hc
  have ch := e.symm.toHomeomorph.isClosedEmbedding.setIntegral_map (μ:=volume) (f:=fun z : E => e z) K
  change (∫z in K,e z ∂Measure.map e.symm volume)=∫x in e.symm ⁻¹' K,e (e.symm x) at ch
  rw [mapEq] at ch
  simp only [e.apply_symm_apply,Measure.restrict_smul,integral_smul_measure] at ch
  have hi : IntegrableOn id K := continuous_id.continuousOn.integrableOn_compact k
  have hzero := e.toContinuousLinearMap.integral_comp_comm hi
  change (∫z in K,e z)=e (∫z in K,z) at hzero
  rw [centered,map_zero] at hzero
  rw [hzero,smul_zero] at ch
  simpa only [e.image_eq_preimage_symm] using ch.symm

theorem all_directions {K : Set E} (k : IsCompact K) (cv : Convex ℝ K) (ne : (interior K).Nonempty)
    (centroid : (∫z in K,z)=0) (θ : ℝ) :
    let B := coordinateChart θ '' K
    let I := ∫x,topInside B (-B) x+bottomInside B (-B) x
    let A := ∫x,topOutside B (-B) x+bottomOutside B (-B) x
    A≤3*I ∧ (sSup (project θ '' K)≠ -sInf (project θ '' K) → A<3*I) := by
  let e := coordinateChart θ
  have im : interior (e '' K)=e '' interior K := (e.toHomeomorph.image_interior K).symm
  have ne' : (interior (e '' K)).Nonempty := im ▸ ne.image e
  have pj : projection (e '' K)=project θ '' K := by rw [projection,image_image]; rfl
  have h := endpoint_direction (k.image e.continuous) (cv.linear_image e.toLinearEquiv.toLinearMap)
    ne' (chart_centroid k centroid e)
  change _ ∧ (sSup (projection (e '' K))≠ -sInf (projection (e '' K)) → _) at h
  rwa [pj] at h

end
end Bacher.PlanarCrofton

namespace Bacher.PlanarCrofton
open Set MeasureTheory Real PlanarBodyRoofs
open scoped Pointwise ENNReal
noncomputable section

/-- A finite Borel partition of a marked plane set into parts of segments. -/
structure StraightPartition (X : Set E) where
  n : ℕ
  start : Fin n→E
  finish : Fin n→E
  param : Fin n→Set ℝ
  unit : ∀i,param i⊆Icc 0 1
  measurableParam : ∀i,MeasurableSet (param i)
  measurablePiece : ∀i,MeasurableSet ((AffineMap.lineMap (start i) (finish i) : ℝ→E) '' param i)
  cover : (⋃i,(AffineMap.lineMap (start i) (finish i) : ℝ→E) '' param i)=X
  disjoint : Pairwise (fun i j => Disjoint ((AffineMap.lineMap (start i) (finish i) : ℝ→E) '' param i)
    ((AffineMap.lineMap (start j) (finish j) : ℝ→E) '' param j))

def StraightPartition.piece {X : Set E} (D : StraightPartition X) (i : Fin D.n) :=
  (AffineMap.lineMap (D.start i) (D.finish i) : ℝ→E) '' D.param i

def StraightPartition.restrict {X : Set E} (D : StraightPartition X) {A : Set E} (meas : MeasurableSet A) :
    StraightPartition (X∩A) where
  n := D.n
  start := D.start
  finish := D.finish
  param i := D.param i∩(AffineMap.lineMap (D.start i) (D.finish i)) ⁻¹' A
  unit i := inter_subset_left.trans (D.unit i)
  measurableParam i := (D.measurableParam i).inter (meas.preimage
    (show Continuous (AffineMap.lineMap (D.start i) (D.finish i) : ℝ → E) from
      AffineMap.lineMap_continuous).measurable)
  measurablePiece i := by rw [image_inter_preimage]; exact (D.measurablePiece i).inter meas
  cover := by simp_rw [image_inter_preimage]; rw [←iUnion_inter,D.cover]
  disjoint := fun i j ij => by
    simp only [image_inter_preimage]
    exact (D.disjoint ij).mono inter_subset_left inter_subset_left

theorem single_edge (θ : ℝ) (a b : E) (S : Set ℝ) :
    ∀ᵐ x : ℝ, ∀u v : ℝ, (x,u)∈coordinateChart θ '' ((AffineMap.lineMap a b : ℝ→E) '' S) →
      (x,v)∈coordinateChart θ '' ((AffineMap.lineMap a b : ℝ→E) '' S) → u=v := by
  have ae : ∀ᵐ x : ℝ, x≠project θ a := measure_eq_zero_iff_ae_notMem.mp (measure_singleton _)
  filter_upwards [ae] with x hx
  rintro u v ⟨_,⟨s,hs,rfl⟩,e⟩ ⟨_,⟨t,ht,rfl⟩,f⟩
  have e' := congrArg Prod.fst e
  have f' := congrArg Prod.fst f
  change project θ (AffineMap.lineMap a b s)=x at e'
  change project θ (AffineMap.lineMap a b t)=x at f'
  rw [project_lineMap] at e' f'
  have kp : project θ b-project θ a≠0 := by
    intro zero
    exact hx (by simpa [zero] using e'.symm)
  have same : s=t := mul_left_cancel₀ kp (by linarith only [e',f'])
  subst t
  exact congrArg Prod.snd (e.symm.trans f)

def shadow (K A : Set E) (θ : ℝ) :=
  ∫x,markedEndpoint (coordinateChart θ '' K) (coordinateChart θ '' A) x

theorem measured_shadow {K A : Set E} (k : IsCompact K) (cv : Convex ℝ K) (ne : (interior K).Nonempty)
    (D : StraightPartition (frontier K∩A)) (θ : ℝ) :
    shadow K A θ=∑i,volume.real (project θ '' D.piece i) := by
  let e := coordinateChart θ
  let B := fun i => e '' D.piece i
  have ef : e '' frontier K=frontier (e '' K) := e.toHomeomorph.image_frontier K
  have ei : interior (e '' K)=e '' interior K := (e.toHomeomorph.image_interior K).symm
  have parts : (⋃i∈(Finset.univ : Finset (Fin D.n)),B i)=frontier (e '' K)∩e '' A := by
    simp only [B,Finset.mem_univ,iUnion_true,←image_iUnion,StraightPartition.piece,D.cover,
      image_inter e.injective,ef]
  have dis : (↑(Finset.univ : Finset (Fin D.n)) : Set (Fin D.n)).PairwiseDisjoint B := by
    intro i hi j hj ij
    apply Set.disjoint_left.mpr
    rintro y ⟨z,zi,rfl⟩ ⟨w,wj,hw⟩
    exact Set.disjoint_left.mp (D.disjoint ij) zi (e.injective hw ▸ wj)
  have pj (i : Fin D.n) : projection (B i)=project θ '' D.piece i := by dsimp only [B,projection]; rw [image_image]; rfl
  have ms (i : Fin D.n) : MeasurableSet (projection (B i)) := by
    rw [pj,StraightPartition.piece,projected_line_set]
    exact ((D.measurableParam i).const_smul₀ _).const_vadd _
  have sn := marked_integral Finset.univ B (e '' K) (e '' A) (k.image e.continuous)
    (cv.linear_image e.toLinearEquiv.toLinearMap) (ei ▸ ne.image e)
    parts dis (fun i _ => single_edge θ (D.start i) (D.finish i) (D.param i)) (fun i _ => ms i)
  simpa only [shadow,e,pj] using sn

theorem shadow_crofton {K A : Set E} (k : IsCompact K) (cv : Convex ℝ K) (ne : (interior K).Nonempty)
    (D : StraightPartition (frontier K∩A)) :
    (∫θ in (0:ℝ)..π,shadow K A θ)=2*(μH[1] (frontier K∩A)).toReal := by
  simp_rw [measured_shadow k cv ne D]
  have d : (↑(Finset.univ : Finset (Fin D.n)) : Set (Fin D.n)).Pairwise
      (fun i j => AEDisjoint μH[1] (D.piece i) (D.piece j)) :=
    fun i _ j _ ij => (D.disjoint ij).aedisjoint
  have h := polygon_crofton Finset.univ D.start D.finish D.param (fun i _ => D.unit i)
    (fun i _ => D.measurablePiece i) d
  simpa only [Finset.mem_univ,iUnion_true,D.cover,StraightPartition.piece] using h

theorem shadow_continuous {K A : Set E} (k : IsCompact K) (cv : Convex ℝ K) (ne : (interior K).Nonempty)
    (D : StraightPartition (frontier K∩A)) : Continuous (shadow K A) := by
  have funEq : shadow K A=fun θ => ∑i,|project θ (D.finish i)-project θ (D.start i)| * volume.real (D.param i) := by
    funext θ
    simp only [measured_shadow k cv ne D,StraightPartition.piece,projected_line]
  rw [funEq]
  unfold project
  fun_prop

end
end Bacher.PlanarCrofton

namespace Bacher.PlanarCrofton
open Set MeasureTheory Real PlanarBodyRoofs
open scoped Pointwise
noncomputable section

theorem not_symmetric_direction {K : Set E} (k : IsCompact K) (cv : Convex ℝ K)
    (asym : K≠ -K) :
    ∃θ∈Icc (0:ℝ) π, sSup (project θ '' K)≠ -sInf (project θ '' K) := by
  classical
  have bad : ∃z∈K,-z∉K := by
    by_contra! incl
    apply asym
    ext z
    exact ⟨incl z,fun h => by simpa using incl (-z) h⟩
  obtain ⟨z,zin,out⟩ := bad
  obtain ⟨l,a,lower,upper⟩ := geometric_hahn_banach_point_closed cv k.isClosed out
  let e₀ : E := WithLp.toLp 2 ![1,0]
  let e₁ : E := WithLp.toLp 2 ![0,1]
  let Z : ℂ := ⟨l e₀,l e₁⟩
  have formula (p : E) : l p=‖Z‖*project Z.arg p := by
    have basis : p=p 0 • e₀+p 1 • e₁ := by
      ext i
      fin_cases i <;> simp [e₀,e₁]
    have lin := congrArg l basis
    rw [map_add,map_smul,map_smul] at lin
    simp only [smul_eq_mul] at lin
    have x : ‖Z‖*cos Z.arg=l e₀ := Complex.norm_mul_cos_arg Z
    have y : ‖Z‖*sin Z.arg=l e₁ := Complex.norm_mul_sin_arg Z
    rw [lin,←x,←y]
    unfold project
    ring
  have test (θ t : ℝ) (linear : ∀p,l p=t*project θ p) :
      sSup (project θ '' K)≠ -sInf (project θ '' K) := by
    let e := coordinateChart θ
    have pr : project θ '' K=projection (e '' K) := by rw [projection,image_image]; rfl
    have I := projection_segment (k.image e.continuous) (cv.linear_image e.toLinearEquiv.toLinearMap)
      ((show K.Nonempty from ⟨z,zin⟩).image e)
    rw [←pr] at I
    intro symmetric
    have hz : project θ z∈project θ '' K := ⟨z,zin,rfl⟩
    have negin : -project θ z∈project θ '' K := by
      rw [I] at hz ⊢
      exact ⟨by linarith [hz.2],by linarith [hz.1]⟩
    obtain ⟨p,pin,eq⟩ := negin
    have v := upper p pin
    rw [map_neg,linear] at lower
    rw [linear,eq] at v
    linarith
  by_cases s : 0≤Z.arg
  · exact ⟨Z.arg,⟨s,Complex.arg_le_pi Z⟩,test _ _ formula⟩
  · have lt := Complex.neg_pi_lt_arg Z
    refine ⟨Z.arg+π,⟨by linarith,by linarith⟩,test _ (-‖Z‖) ?_⟩
    intro p
    rw [formula]
    simp [project,cos_add_pi,sin_add_pi]
    ring

end
end Bacher.PlanarCrofton

namespace Bacher.PlanarCrofton
open Set MeasureTheory Real PlanarBodyRoofs
open scoped Pointwise ENNReal
noncomputable section

theorem chart_neg (θ : ℝ) (K : Set E) : coordinateChart θ '' (-K)= -(coordinateChart θ '' K) := by
  let e := coordinateChart θ
  ext x
  constructor
  · rintro ⟨z,h,rfl⟩
    exact ⟨-z,h,e.map_neg z⟩
  · rintro ⟨z,h,he⟩
    exact ⟨-z,by simpa using h,by rw [e.map_neg,he,neg_neg]⟩

theorem shadow_bounds {K : Set E} (k : IsCompact K) (cv : Convex ℝ K) (ne : (interior K).Nonempty)
    (centroid : (∫z in K,z)=0) (θ : ℝ) :
    shadow K (-K)ᶜ θ≤3*shadow K (interior (-K)) θ ∧
    (sSup (project θ '' K)≠ -sInf (project θ '' K) → shadow K (-K)ᶜ θ<3*shadow K (interior (-K)) θ) := by
  classical
  let e := coordinateChart θ
  let B := e '' K
  have ex : e '' (-K)ᶜ=(-B)ᶜ := by rw [image_compl_eq e.bijective,chart_neg]
  have inside : e '' interior (-K)=interior (-B) :=
    (e.toHomeomorph.image_interior (-K)).trans (congrArg interior (chart_neg θ K))
  have eI : shadow K (interior (-K)) θ=∫x,topInside B (-B) x+bottomInside B (-B) x := by
    change (∫x,markedEndpoint B (e '' interior (-K)) x)=_
    rw [inside]
    apply integral_congr_ae
    filter_upwards with x
    unfold markedEndpoint topInside bottomInside
    split_ifs <;> simp_all
  have eE : shadow K (-K)ᶜ θ=∫x,topOutside B (-B) x+bottomOutside B (-B) x := by
    change (∫x,markedEndpoint B (e '' (-K)ᶜ) x)=_
    rw [ex]
    apply integral_congr_ae
    filter_upwards with x
    unfold markedEndpoint topOutside bottomOutside
    split_ifs <;> simp_all
  rw [eI,eE]
  exact all_directions k cv ne centroid θ

/-- The actual one-dimensional Euclidean Hausdorff measure comparison, with
common portions excluded exactly as in the source, for every straight-edged
convex boundary. -/
theorem polygon_bound {K : Set E} (k : IsCompact K) (cv : Convex ℝ K) (ne : (interior K).Nonempty)
    (centroid : (∫z in K,z)=0) (D : StraightPartition (frontier K)) :
    (μH[1] {z∈frontier K | -z∉K}).toReal ≤ 3*(μH[1] {z∈frontier K | -z∈interior K}).toReal := by
  let I := interior (-K)
  let O := (-K)ᶜ
  have pi' := D.restrict (A:=I) isOpen_interior.measurableSet
  have po := D.restrict (A:=O) k.neg.isClosed.isOpen_compl.measurableSet
  have i := shadow_crofton k cv ne pi'
  have o := shadow_crofton k cv ne po
  have ci := shadow_continuous k cv ne pi'
  have co := shadow_continuous k cv ne po
  have bound := intervalIntegral.integral_mono_on (μ:=volume) pi_pos.le
    (co.intervalIntegrable 0 π) ((continuous_const.mul ci).intervalIntegrable 0 π)
    (fun θ _ => (shadow_bounds k cv ne centroid θ).1)
  change (∫θ in (0:ℝ)..π,shadow K O θ)≤∫θ in (0:ℝ)..π,(3:ℝ)*shadow K I θ at bound
  rw [intervalIntegral.integral_const_mul,i,o] at bound
  have ii : frontier K∩I={z∈frontier K | -z∈interior K} := by
    change frontier K∩interior (-K)=_
    rw [show interior (-K)= -interior K from ((Homeomorph.neg E).preimage_interior K).symm]
    rfl
  have oo : frontier K∩O={z∈frontier K | -z∉K} := rfl
  rw [ii,oo] at bound
  linarith

theorem polygon_strict {K : Set E} (k : IsCompact K) (cv : Convex ℝ K) (ne : (interior K).Nonempty)
    (centroid : (∫z in K,z)=0) (D : StraightPartition (frontier K)) (asym : K≠ -K) :
    (μH[1] {z∈frontier K | -z∉K}).toReal < 3*(μH[1] {z∈frontier K | -z∈interior K}).toReal := by
  let I := interior (-K)
  let O := (-K)ᶜ
  have pi' := D.restrict (A:=I) isOpen_interior.measurableSet
  have po := D.restrict (A:=O) k.neg.isClosed.isOpen_compl.measurableSet
  have i := shadow_crofton k cv ne pi'
  have o := shadow_crofton k cv ne po
  have ci := shadow_continuous k cv ne pi'
  have co := shadow_continuous k cv ne po
  obtain ⟨θ,hθ,unequal⟩ := not_symmetric_direction k cv asym
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt pi_pos
    co.continuousOn (continuous_const.mul ci).continuousOn (fun t _ => (shadow_bounds k cv ne centroid t).1)
    ⟨θ,hθ,(shadow_bounds k cv ne centroid θ).2 unequal⟩
  change (∫t in (0:ℝ)..π,shadow K O t)<∫t in (0:ℝ)..π,(3:ℝ)*shadow K I t at h
  rw [intervalIntegral.integral_const_mul,i,o] at h
  have ii : frontier K∩I={z∈frontier K | -z∈interior K} := by
    change frontier K∩interior (-K)=_
    rw [show interior (-K)= -interior K from ((Homeomorph.neg E).preimage_interior K).symm]
    rfl
  have oo : frontier K∩O={z∈frontier K | -z∉K} := rfl
  rw [ii,oo] at h
  linarith

end
end Bacher.PlanarCrofton

namespace Bacher.PlanarCrofton
open Set MeasureTheory Real
noncomputable section

/-- A finite cover by closed segments always admits a Borel disjointification,
including repeated edges, self-overlap in the representation, and vertices. -/
def straightCover {X : Set E} {n : ℕ} (a b : Fin n → E)
    (cover : (⋃i,segment ℝ (a i) (b i))=X) : StraightPartition X := by
  classical
  let f (i : Fin n) := (AffineMap.lineMap (a i) (b i) : ℝ → E)
  let T (i : Fin n) := segment ℝ (a i) (b i)
  let prior (i : Fin n) := ⋃ (j : Fin n) (_ : j < i), T j
  let S (i : Fin n) := Icc (0:ℝ) 1∩f i ⁻¹' (prior i)ᶜ
  have eq (i : Fin n) : f i '' S i=T i \ prior i := by
    dsimp only [S]
    rw [image_inter_preimage]
    change (AffineMap.lineMap (a i) (b i) : ℝ→E) '' Icc 0 1∩_=_
    rw [←segment_eq_image_lineMap]
    rfl
  have mt (i : Fin n) : MeasurableSet (T i) := by
    dsimp only [T]
    rw [segment_eq_image_lineMap]
    exact (isCompact_Icc.image AffineMap.lineMap_continuous).measurableSet
  have mp (i : Fin n) : MeasurableSet (prior i) := MeasurableSet.iUnion (fun j => MeasurableSet.iUnion (fun _ => mt j))
  refine ⟨n,a,b,S,fun _ => inter_subset_left,?_,?_,?_,?_⟩
  · intro i
    apply measurableSet_Icc.inter
    apply (mp i).compl.preimage
    exact (show Continuous (f i) by unfold f; fun_prop).measurable
  · intro i
    change MeasurableSet (f i '' S i)
    rw [eq]
    exact (mt i).diff (mp i)
  · change (⋃i,f i '' S i)=X
    rw [←cover]
    ext x
    simp only [mem_iUnion,eq]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨i,hi.1⟩
    · rintro ⟨k,hk⟩
      let good := Finset.univ.filter (fun i => x∈T i)
      have nonempty : good.Nonempty := ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩
      let i := good.min' nonempty
      have hi : i∈good := good.min'_mem nonempty
      refine ⟨i,(Finset.mem_filter.mp hi).2,?_⟩
      rintro hz
      obtain ⟨j,ji,hj⟩ := mem_iUnion₂.mp hz
      exact ji.not_ge (good.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩))
  · intro i j ij
    change Disjoint (f i '' S i) (f j '' S j)
    rw [eq,eq]
    apply Set.disjoint_left.mpr
    intro x xi xj
    rcases lt_or_gt_of_ne ij with h|h
    · exact xj.2 (mem_iUnion₂.mpr ⟨i,h,xi.1⟩)
    · exact xi.2 (mem_iUnion₂.mpr ⟨j,h,xj.1⟩)

end
end Bacher.PlanarCrofton

namespace Bacher.PlanarCrofton
open Set MeasureTheory
open scoped Pointwise ENNReal
noncomputable section

/-- Every full-dimensional nonsymmetric centered convex polygon has positive
interior-reflected length and reflection ratio strictly below three. -/
theorem polygon_result {K : Set E} (k : IsCompact K) (cv : Convex ℝ K) (ne : (interior K).Nonempty)
    (centroid : (∫z in K,z)=0)
    (polygon : ∃n : ℕ, ∃a b : Fin n→E,frontier K=⋃i,segment ℝ (a i) (b i))
    (asym : K≠ -K) :
    0<(μH[1] {z∈frontier K | -z∈interior K}).toReal ∧
      (μH[1] {z∈frontier K | -z∉K}).toReal / (μH[1] {z∈frontier K | -z∈interior K}).toReal < 3 := by
  obtain ⟨n,a,b,edge⟩ := polygon
  have bound := polygon_strict k cv ne centroid (straightCover a b edge.symm) asym
  have exterior : 0≤(μH[1] {z∈frontier K | -z∉K}).toReal := ENNReal.toReal_nonneg
  have pos : 0<(μH[1] {z∈frontier K | -z∈interior K}).toReal := by linarith
  exact ⟨pos,(div_lt_iff₀ pos).mpr bound⟩

end
end Bacher.PlanarCrofton


theorem OMA.solution : type_of% @OMA.S_mo_60191.main :=
  ⟨TriangleSurface.Wide.unbounded_euclidean, Bacher.HeptagonSharpness.sharpness,
    fun K compact convex full centered polygon asym =>
      Bacher.PlanarCrofton.polygon_result compact convex full centered polygon asym⟩
