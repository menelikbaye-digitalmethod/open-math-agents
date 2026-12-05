import OMAStatements.S_mo_22016
import Mathlib

namespace OMA.S_mo_22016
noncomputable section
section
open Set Metric Real

def ray (x : ℂ) := if x=0 then 1 else x/(‖x‖:ℂ)

theorem ray_unit (x : ℂ) : ‖ray x‖=1 := by
  by_cases h : x=0
  · simp [ray,h]
  · simp [ray,h,norm_ne_zero_iff.mpr h,abs_of_nonneg (norm_nonneg x)]

theorem ray_id (x : ℂ) : (‖x‖:ℂ)*ray x=x := by
  by_cases h : x=0
  · simp [ray,h]
  · rw [ray,if_neg h]
    field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)]

theorem ray_dist (x : ℂ) (s : ℝ) :
    dist x ((s:ℂ)*ray x) = |‖x‖-s| := by
  rw [dist_eq_norm]
  calc
    ‖x-(s:ℂ)*ray x‖ = ‖((‖x‖:ℂ)-s)*ray x‖ := by rw [sub_mul,ray_id]
    _ = _ := by rw [norm_mul,ray_unit,mul_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]

theorem subdisk {r : ℝ} (hr : 0 ≤ r) (x : ℂ) :
    closedBall x r ⊆ closedBall 0 1 ↔ ‖x‖+r ≤ 1 := by
  constructor
  · intro h
    let y := ((‖x‖+r:ℝ):ℂ)*ray x
    have hy : y∈closedBall x r := by
      change dist y x ≤ r
      rw [dist_comm,ray_dist]
      simp [abs_of_nonneg hr]
    have hn : ‖y‖ ≤ 1 := by simpa using h hy
    simpa only [y,norm_mul,ray_unit,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (add_nonneg (norm_nonneg x) hr)] using hn
  · intro h y hy
    apply (dist_triangle y x 0).trans
    rw [dist_zero_right]
    linarith [show dist y x  ≤  r from hy]

theorem circle_hits {s r : ℝ} (hs : 0 ≤ s) (hr : r∈Icc (0:ℝ) 1) :
    hits (sphere (0:ℂ) s) r ↔ s ≤ r ∧ 1-s ≤ 2*r := by
  constructor
  · intro h
    obtain ⟨y,hy,hd⟩ := h 0 ((subdisk hr.1 _).mpr (by simpa using hr.2))
    obtain ⟨w,hw,he⟩ := h ((1-r:ℝ):ℂ) ((subdisk hr.1 _).mpr (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hr.2)]; linarith))
    have yn : ‖y‖=s := by simpa using hy
    have wn : ‖w‖=s := by simpa using hw
    have hn := norm_sub_norm_le ((1-r:ℝ):ℂ) w
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hr.2),wn,← dist_eq_norm] at hn
    exact ⟨by simpa [yn] using hd,by linarith⟩
  · rintro ⟨h0,h1⟩ x hx
    have hx' := (subdisk hr.1 x).mp hx
    refine ⟨(s:ℂ)*ray x,by simp [norm_mul,ray_unit,abs_of_nonneg hs],?_⟩
    rw [ray_dist,abs_le]
    exact ⟨by linarith [norm_nonneg x],by linarith⟩
end

section
open Set Filter
open scoped Topology unitInterval

variable {E : Type*} [MetricSpace E]

def arcParam (f : unitInterval → E) := variationOnFromTo f univ 0

theorem arc_cont {f : unitInterval → E} (hc : Continuous f)
    (hv : BoundedVariationOn f univ) : Continuous (arcParam f) := by
  apply continuous_iff_continuousAt.mpr
  intro b
  apply continuousAt_iff_continuous_left'_right'.2
  constructor
  · have h := variationOnFromTo.tendsto_left (f:=f) (l:=f b) (mem_univ (0:unitInterval)) (mem_univ b)
      hv.locallyBoundedVariationOn (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    simpa [arcParam, ContinuousWithinAt] using h
  · have h := variationOnFromTo.tendsto_right (f:=f) (l:=f b) (mem_univ (0:unitInterval)) (mem_univ b)
      hv.locallyBoundedVariationOn (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    simpa [arcParam, ContinuousWithinAt] using h

theorem arc_dist {f : unitInterval → E} (hv : BoundedVariationOn f univ) (a b : unitInterval) :
    dist (f a) (f b) ≤ |arcParam f b - arcParam f a| := by
  wlog hab : a ≤ b generalizing a b
  · rw [dist_comm,abs_sub_comm]
    exact this b a (le_of_not_ge hab)
  have hd := eVariationOn.edist_le (f:=f)
    (show a ∈ (univ : Set unitInterval) ∩ Icc a b from ⟨mem_univ _, le_rfl, hab⟩)
    (show b ∈ (univ : Set unitInterval) ∩ Icc a b from ⟨mem_univ _,hab,le_rfl⟩)
  rw [arcParam, variationOnFromTo.sub_right hv.locallyBoundedVariationOn (mem_univ _) (mem_univ _) (mem_univ _),
    abs_of_nonneg (variationOnFromTo.nonneg_of_le _ _ hab), variationOnFromTo.eq_of_le _ _ hab, dist_edist]
  exact ENNReal.toReal_mono (hv.locallyBoundedVariationOn a b (mem_univ _) (mem_univ _)) hd

theorem arc_factor {f : unitInterval → E} (hc : Continuous f)
    (hv : BoundedVariationOn f univ) : ∃ g : unitInterval → E,
    g 0 = f 0 ∧ g 1 = f 1 ∧ range g = range f ∧
    ∀ s t, dist (g s) (g t) ≤ arcParam f 1 * dist s t := by
  let L := arcParam f 1
  have hz : arcParam f 0 = 0 := variationOnFromTo.self _ _ _
  have hL : 0 ≤ L := variationOnFromTo.nonneg_of_le _ _ zero_le_one
  have pre (s : unitInterval) : ∃ t, arcParam f t = L*(s:ℝ) := by
    have hs : L*(s:ℝ) ∈ Icc (arcParam f 0) (arcParam f 1) := by
      rw [hz]; exact ⟨mul_nonneg hL s.2.1,by simpa [L] using mul_le_mul_of_nonneg_left s.2.2 hL⟩
    obtain ⟨t,_,ht⟩ := intermediate_value_Icc (a:=(0:unitInterval)) (b:=1) zero_le_one
      (arc_cont hc hv).continuousOn hs
    exact ⟨t,ht⟩
  choose τ hτ using pre
  refine ⟨f ∘ τ,?_,?_,Subset.antisymm (Set.range_comp_subset_range _ _) ?_,?_⟩
  · apply dist_eq_zero.mp
    have h := arc_dist hv (τ 0) 0
    simpa [hτ,hz,Function.comp_def] using h
  · apply dist_eq_zero.mp
    have h := arc_dist hv (τ 1) 1
    simpa [hτ,L,Function.comp_def] using h
  · rintro _ ⟨t,rfl⟩
    have h0 : 0 ≤ arcParam f t := variationOnFromTo.nonneg_of_le _ _ t.property.1
    have h1 : arcParam f t ≤ L := variationOnFromTo.monotoneOn hv.locallyBoundedVariationOn
      (mem_univ 0) (mem_univ t) (mem_univ 1) t.property.2
    have ex : ∃ s : unitInterval, L*(s:ℝ)=arcParam f t := by
      rcases hL.eq_or_lt with hz|hl
      · exact ⟨0,by change L*0=_;linarith⟩
      · exact ⟨⟨arcParam f t/L,div_nonneg h0 hl.le,(div_le_one hl).mpr h1⟩,by dsimp;field_simp⟩
    obtain ⟨s,hs⟩ := ex
    refine ⟨s,dist_eq_zero.mp ?_⟩
    have h := arc_dist hv (τ s) t
    simpa [hτ,hs,Function.comp_def] using h
  · intro s t
    have h := arc_dist hv (τ s) (τ t)
    rw [hτ,hτ,← mul_sub,abs_mul,abs_of_nonneg hL,abs_sub_comm] at h
    exact h
end

section
open Set Metric
open scoped unitInterval ENNReal NNReal

variable {E : Type*} [MetricSpace E]

theorem unit_image : (Subtype.val : unitInterval → ℝ) '' univ = Icc 0 1 := by rw [Set.image_univ,Subtype.range_coe]

theorem restrict_var (f : ℝ → E) :
    eVariationOn (fun t : unitInterval => f t) univ = eVariationOn f (Icc 0 1) := by
  simpa only [unit_image,Function.comp_def] using eVariationOn.comp_eq_of_monotoneOn (t:=univ) f
    (Subtype.val : unitInterval → ℝ) (fun _ _ _ _ h => h)

theorem unit_id_var : eVariationOn (id : unitInterval → unitInterval) univ = 1 := by
  change eVariationOn (fun t : unitInterval => id (t:ℝ)) univ = 1
  rw [restrict_var,eVariationOn_id_Icc]
  norm_num

theorem arc_one (f : unitInterval → E) : arcParam f 1 = (eVariationOn f univ).toReal := by
  rw [arcParam, variationOnFromTo.eq_of_le _ _ zero_le_one]
  have h : Icc (0:unitInterval) 1 = univ := Set.eq_univ_of_forall (fun x => ⟨x.2.1,x.2.2⟩)
  simp [h]

def length {x y : E} (p : Path x y) := eVariationOn (⇑p) univ

theorem length_extend {x y : E} (p : Path x y) : length p = eVariationOn (⇑p.extend) (Icc 0 1) := by
  rw [← restrict_var,length]; exact eVariationOn.congr fun t _ => (p.extend_extends' t).symm

theorem length_trans {x y z : E} (p : Path x y) (q : Path y z) :
    length (p.trans q) = length p + length q := by
  rw [length_extend,length_extend,length_extend]
  have half := eVariationOn.Icc_add_Icc (⇑(p.trans q).extend) (s:=univ)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (1/2:ℝ) ≤ 1 by norm_num) (mem_univ _)
  simp only [univ_inter] at half
  rw [← half]
  congr 1
  · trans eVariationOn ((⇑p.extend) ∘ (fun t : ℝ => 2*t)) (Icc 0 (1/2))
    · exact eVariationOn.congr fun t ht => Path.extend_trans_of_le_half p q ht.2
    rw [eVariationOn.comp_eq_of_monotoneOn _ _ (by intro a ha b hb hab; dsimp; linarith)]
    congr 1
    ext t
    constructor
    · rintro ⟨u,⟨hu,hv⟩,rfl⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨hu,hv⟩; exact ⟨t/2,⟨by linarith,by linarith⟩,by ring⟩
  · trans eVariationOn ((⇑q.extend) ∘ (fun t : ℝ => 2*t-1)) (Icc (1/2) 1)
    · exact eVariationOn.congr fun t ht => Path.extend_trans_of_half_le p q ht.1
    rw [eVariationOn.comp_eq_of_monotoneOn _ _ (by intro a ha b hb hab; dsimp; linarith)]
    congr 1
    ext t
    constructor
    · rintro ⟨u,⟨hu,hv⟩,rfl⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨hu,hv⟩; exact ⟨(t+1)/2,⟨by linarith,by linarith⟩,by ring⟩

def edge (a b : ℂ) : Path a b where
  toFun t := AffineMap.lineMap a b (t:ℝ)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

theorem length_edge (a b : ℂ) : length (edge a b) = ENNReal.ofReal (dist a b) := by
  apply le_antisymm
  · let c : NNReal := nndist a b
    have hl : LipschitzWith c (⇑(edge a b)) := LipschitzWith.of_dist_le_mul fun s t => by
      change dist (AffineMap.lineMap a b (s:ℝ)) (AffineMap.lineMap a b (t:ℝ)) ≤ _
      rw [dist_lineMap_lineMap,mul_comm]; rfl
    have h := hl.lipschitzOnWith.comp_eVariationOn_le (g:=id) (s:=univ) (t:=univ) (mapsTo_univ _ _)
    simpa [length,unit_id_var,c,edist_dist] using h
  · have h := eVariationOn.edist_le (⇑(edge a b)) (mem_univ (0:unitInterval)) (mem_univ (1:unitInterval))
    simpa [length,edist_dist] using h

theorem edge_inside {a b : ℂ} (ha : a ∈ disk) (hb : b ∈ disk) :
    range (⇑(edge a b)) ⊆ disk := by
  rintro _ ⟨t,rfl⟩
  exact (convex_closedBall (0:ℂ) (1:ℝ)).lineMap_mem ha hb t.2
end

section
open Set Metric
open scoped ENNReal unitInterval

theorem excursion {x : ℂ} (hx : x ∈ disk) {d : ℝ} (hd : d ∈ Icc 0 2) :
    ∃ q : Path x x, range (⇑q) ⊆ disk ∧ length q = ENNReal.ofReal d := by
  let s := ‖x‖-d/2
  let y := (s:ℂ)*ray x
  have hn : ‖x‖ ≤ 1 := by simpa using hx
  have hy : y ∈ disk := by
    change dist y 0 ≤ 1
    rw [dist_zero_right]; simp only [y,norm_mul,ray_unit,mul_one,Complex.norm_real,Real.norm_eq_abs]
    apply abs_le.mpr; dsimp [s]; constructor <;> linarith [hd.1,hd.2,norm_nonneg x]
  have hdxy : dist x y = d/2 := by
    rw [show y=(s:ℂ)*ray x from rfl,ray_dist]; simp [s,abs_of_nonneg (show 0 ≤ d/2 by linarith [hd.1])]
  refine ⟨(edge x y).trans (edge y x),?_,?_⟩
  · rw [Path.trans_range]; exact union_subset (edge_inside hx hy) (edge_inside hy hx)
  · rw [length_trans,length_edge,length_edge,dist_comm y x,hdxy,← ENNReal.ofReal_add (by linarith [hd.1]) (by linarith [hd.1])]
    congr 1; ring

theorem extra_loop {x : ℂ} (hx : x ∈ disk) {d : ℝ} (hd : 0 ≤ d) :
    ∃ q : Path x x, range (⇑q) ⊆ disk ∧ length q = ENNReal.ofReal d := by
  obtain ⟨k,hk⟩ := exists_nat_ge d
  induction k generalizing d with
  | zero => exact excursion hx ⟨hd,by norm_num at hk; linarith⟩
  | succ k ih =>
    by_cases h : d ≤ 2
    · exact excursion hx ⟨hd,h⟩
    obtain ⟨p,hp,hlp⟩ := ih (d:=d-2) (by linarith) (by push_cast at hk; linarith)
    obtain ⟨q,hq,hlq⟩ := excursion hx (d:=2) (by norm_num)
    refine ⟨p.trans q,?_,?_⟩
    · rw [Path.trans_range]; exact union_subset hp hq
    · rw [length_trans,hlp,hlq,← ENNReal.ofReal_add (by linarith) (by norm_num),sub_add_cancel]

theorem pad {x : ℂ} (p : Path x x) (hp : range (⇑p) ⊆ disk) {L : ℝ} (hL : 0 ≤ L)
    (hle : length p ≤ ENNReal.ofReal L) :
    ∃ q : Path x x, range (⇑p) ⊆ range (⇑q) ∧ range (⇑q) ⊆ disk ∧ length q = ENNReal.ofReal L := by
  have hx := hp (mem_range_self (f:=⇑p) 0)
  rw [p.source] at hx
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal hL] at hr
  obtain ⟨e,he,hlen⟩ := extra_loop hx (d:=L-(length p).toReal) (by linarith)
  refine ⟨p.trans e,?_,?_,?_⟩
  · rw [Path.trans_range]; exact subset_union_left
  · rw [Path.trans_range]; exact union_subset hp he
  · rw [length_trans,hlen]; conv_lhs => lhs; rw [← ENNReal.ofReal_toReal hfin]
    rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg (by linarith)]
    congr 1; ring
end

section
open Set Metric BoundedContinuousFunction
open scoped unitInterval ENNReal NNReal

abbrev Curves := unitInterval →ᵇ ℂ

def family (L : ℝ) : Set Curves := {f | f 0=f 1 ∧ (∀ t, f t ∈ disk) ∧
  ∀ s t, dist (f s) (f t) ≤ L*dist s t}

theorem compact_family {L : ℝ} (hL : 0 ≤ L) : IsCompact (family L) := by
  have ev (t : unitInterval) : Continuous (fun f : Curves => f t) := continuous_eval_const t
  have H := (isClosed_eq (ev 0) (ev 1)).inter ((isClosed_iInter fun t =>
    (isClosed_closedBall (x:=(0:ℂ)) (ε:=1)).preimage (ev t)).inter (isClosed_iInter fun s : unitInterval =>
    isClosed_iInter fun t : unitInterval => isClosed_le ((ev s).dist (ev t)) (continuous_const (y:=L*dist s t))))
  apply arzela_ascoli₂ disk (isCompact_closedBall _ _)
  · convert H using 1
    ext f; simp only [family,disk,mem_setOf_eq,mem_inter_iff,mem_iInter,mem_preimage]
  · exact fun f t hf => hf.2.1 t
  · exact (LipschitzWith.uniformEquicontinuous _ (⟨L,hL⟩ : NNReal)
      (fun f => LipschitzWith.of_dist_le_mul f.property.2.2)).equicontinuous

def covers (z : ℝ × Curves) := ∀ w : disk, ∃ t : unitInterval, dist (((1-z.1:ℝ):ℂ)*w) (z.2 t) ≤ z.1

theorem covers_closed : IsClosed {z | covers z} := by
  have H (w : disk) : IsClosed {z : ℝ × Curves | ∃ t : unitInterval, dist (((1-z.1:ℝ):ℂ)*w) (z.2 t) ≤ z.1} := by
    let S := {p : (ℝ × Curves) × unitInterval | dist (((1-p.1.1:ℝ):ℂ)*w) (p.1.2 p.2) ≤ p.1.1}
    have h : IsClosed S := by
      apply isClosed_le _ (continuous_fst.comp continuous_fst)
      apply Continuous.dist
      · fun_prop
      · exact continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    convert isClosedMap_fst_of_compactSpace S h using 1
    ext z
    constructor
    · rintro ⟨t,ht⟩; exact ⟨(z,t),ht,rfl⟩
    · rintro ⟨⟨z,t⟩,ht,rfl⟩; exact ⟨t,ht⟩
  convert isClosed_iInter H using 1
  ext z; simp [covers]

theorem covers_iff {r : ℝ} (hr : r ∈ Icc 0 1) (f : Curves) :
    covers (r,f) ↔ hits (range (⇑f)) r := by
  constructor
  · intro h x hx
    have hn := (subdisk hr.1 x).mp hx
    obtain ⟨w,hw,he⟩ : ∃ w ∈ disk, ((1-r:ℝ):ℂ)*w=x := by
      by_cases hz : r=1
      · subst r
        have h0 : ‖x‖=0 := by linarith [norm_nonneg x]
        simpa [norm_eq_zero.mp h0] using (show ∃ w ∈ disk, (0:ℂ)*w=0 from ⟨0,by simp [disk],by simp⟩)
      have hp : 0 < 1-r := by linarith [hr.2.lt_of_ne hz]
      have hnz := Complex.ofReal_ne_zero.mpr hp.ne'
      refine ⟨x/((1-r:ℝ):ℂ),?_,by field_simp⟩
      change dist _ 0 ≤ 1
      rw [dist_zero_right,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
      exact (div_le_one hp).mpr (by linarith)
    obtain ⟨t,ht⟩ := h ⟨w,hw⟩
    exact ⟨f t,mem_range_self t,by change dist (((1-r:ℝ):ℂ)*w) (f t) ≤ r at ht; rwa [he] at ht⟩
  · intro h w
    have hn : ‖(w:ℂ)‖ ≤ 1 := by simpa only [disk,Metric.mem_closedBall,dist_zero_right] using w.property
    obtain ⟨_,⟨t,rfl⟩,ht⟩ := h (((1-r:ℝ):ℂ)*w) ((subdisk hr.1 _).mpr (by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hr.2)]
      linarith [mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr hr.2)]))
    exact ⟨t,ht⟩

theorem compact_best {L : ℝ} (hL : 0 ≤ L) :
    ∃ r ∈ Icc (0:ℝ) 1, ∃ f ∈ family L, hits (range (⇑f)) r ∧
      ∀ s ∈ Icc (0:ℝ) 1, ∀ g ∈ family L, hits (range (⇑g)) s → r ≤ s := by
  let K := (Icc (0:ℝ) 1 ×ˢ family L) ∩ {z | covers z}
  have hk : IsCompact K := (isCompact_Icc.prod (compact_family hL)).inter_right covers_closed
  have hz : (0:Curves) ∈ family L := ⟨rfl,by simp [disk],by intro s t; simpa using mul_nonneg hL (dist_nonneg (x:=s) (y:=t))⟩
  have hcov : covers (1,(0:Curves)) := by intro w; exact ⟨0,by simp⟩
  obtain ⟨⟨r,f⟩,hf,hm⟩ := hk.exists_isMinOn (show K.Nonempty from ⟨(1,0),⟨⟨by norm_num,le_rfl⟩,hz⟩,hcov⟩) continuous_fst.continuousOn
  exact ⟨r,hf.1.1,f,hf.1.2,(covers_iff hf.1.1 f).mp hf.2,fun s hs g hg hh =>
    hm (show (s,g) ∈ K from ⟨⟨hs,hg⟩,(covers_iff hs g).mpr hh⟩)⟩
end

section
open Set Metric
open scoped unitInterval ENNReal NNReal

def gridTime (n : ℕ) (hn : 0<n) (i : Fin (n+1)) : unitInterval :=
  ⟨i/n,by positivity,(div_le_one (by exact_mod_cast hn)).mpr (by exact_mod_cast (show i.val ≤ n by omega))⟩

theorem near_grid (n : ℕ) (hn : 0<n) (t : unitInterval) : ∃ i : Fin (n+1),
    dist t (gridTime n hn i) ≤ 1/(2*(n:ℝ)) := by
  let a := (n:ℝ)*(t:ℝ)+1/2
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have ha : 0 ≤ a := by dsimp [a]; linarith [mul_nonneg hn'.le t.2.1]
  have hlo := Nat.floor_le ha
  have hhi := Nat.lt_floor_add_one a
  have hik : ⌊a⌋₊ ≤ n := by
    have hh : (⌊a⌋₊:ℝ) < (n:ℝ)+1 := by
      dsimp [a] at hlo
      linarith [mul_le_mul_of_nonneg_left t.2.2 hn'.le]
    exact Nat.lt_succ_iff.mp (show ⌊a⌋₊ < n+1 by exact_mod_cast hh)
  refine ⟨⟨⌊a⌋₊,by omega⟩,?_⟩
  change |(t:ℝ)-⌊a⌋₊/(n:ℝ)| ≤ 1/(2*n)
  rw [abs_le]; dsimp [a] at hlo hhi
  constructor <;> field_simp <;> nlinarith

def chain (v : ℕ → ℂ) : (n : ℕ) → Path (v 0) (v n)
  | 0 => Path.refl _
  | n+1 => (chain v n).trans (edge (v n) (v (n+1)))

theorem chain_points (v : ℕ → ℂ) (n : ℕ) :
    (∀ j ≤ n, v j ∈ range (⇑(chain v n))) ∧
    ((∀ j ≤ n, v j ∈ disk) → range (⇑(chain v n)) ⊆ disk) := by
  induction n with
  | zero =>
    simp [chain]
  | succ n ih =>
    rw [chain,Path.trans_range]
    constructor
    · intro j hj
      rcases Nat.eq_or_lt_of_le hj with rfl | hj'
      · exact Or.inr ⟨1,(edge (v n) (v (n+1))).target⟩
      · exact Or.inl (ih.1 _ (by omega))
    · intro h
      exact union_subset (ih.2 fun j hj => h j (by omega)) (edge_inside (h n (by omega)) (h _ le_rfl))

theorem chain_length (v : ℕ → ℂ) (n : ℕ) {b : ℝ} (hb : 0 ≤ b) (hd : ∀ j < n, dist (v j) (v (j+1)) ≤ b) :
    length (chain v n) ≤ ENNReal.ofReal (n*b) := by
  induction n with
  | zero =>
    change eVariationOn (fun _ : unitInterval => v 0) univ ≤ _
    rw [eVariationOn.constant_on (by simp)]
    exact bot_le
  | succ n ih =>
    rw [chain,length_trans,length_edge,Nat.cast_succ,add_mul,one_mul,ENNReal.ofReal_add (by positivity) hb]
    exact add_le_add (ih fun j hj => hd j (by omega)) (ENNReal.ofReal_le_ofReal (hd n (by omega)))
end

section
open Set Metric BoundedContinuousFunction
open scoped unitInterval ENNReal NNReal

theorem use_path {x : ℂ} (p : Path x x) {L r : ℝ} (hL : 0 ≤ L) (hp : range (⇑p) ⊆ disk)
    (hl : length p ≤ ENNReal.ofReal L) (hh : hits (range (⇑p)) r) : feasible L r := by
  obtain ⟨q,hpq,hq,hql⟩ := pad p hp hL hl
  refine ⟨q,q.continuous,q.source.trans q.target.symm,hq,hql,?_⟩
  intro y hy
  obtain ⟨z,hz,hd⟩ := hh y hy
  exact ⟨z,hpq hz,hd⟩

theorem feasible_iff {L r : ℝ} (hL : 0 ≤ L) :
    feasible L r ↔ ∃ f ∈ family L, hits (range (⇑f)) r := by
  constructor
  · rintro ⟨f,hc,hclose,hf,hlen,hh⟩
    have hv : BoundedVariationOn f univ := hlen.trans_ne ENNReal.ofReal_ne_top
    obtain ⟨g,h0,h1,hr,hd⟩ := arc_factor hc hv
    rw [arc_one,hlen,ENNReal.toReal_ofReal hL] at hd
    have hlip : LipschitzWith (⟨L,hL⟩ : NNReal) g := LipschitzWith.of_dist_le_mul hd
    refine ⟨mkOfCompact ⟨g,hlip.continuous⟩,⟨h0.trans (hclose.trans h1.symm),fun t => hf ?_,hd⟩,?_⟩
    · exact hr ▸ mem_range_self (f:=g) t
    · change hits (range g) r; rwa [hr]
  · rintro ⟨f,hf,hh⟩
    let p : Path (f 0) (f 0) := ⟨f.toContinuousMap,rfl,hf.1.symm⟩
    have hlip : LipschitzWith (⟨L,hL⟩ : NNReal) (⇑f) := LipschitzWith.of_dist_le_mul hf.2.2
    have h := hlip.lipschitzOnWith.comp_eVariationOn_le (g:=id) (s:=univ) (t:=univ) (mapsTo_univ _ _)
    have hl : length p ≤ ENNReal.ofReal L := by
      change eVariationOn (⇑f) univ ≤ _
      change eVariationOn (fun t : unitInterval => f t) univ ≤ ENNReal.ofReal L
      simp only [Function.comp_id,unit_id_var,mul_one] at h
      exact h.trans_eq (ENNReal.ofReal_eq_coe_nnreal hL).symm
    exact use_path p hL (range_subset_iff.mpr hf.2.1) hl hh

theorem exact_min {L : ℝ} (hL : 0 ≤ L) :
    ∃ r ∈ Icc (0:ℝ) 1, feasible L r ∧ ∀ s ∈ Icc (0:ℝ) 1, feasible L s → r ≤ s := by
  obtain ⟨r,hr,f,hf,hh,hm⟩ := compact_best hL
  refine ⟨r,hr,(feasible_iff hL).mpr ⟨f,hf,hh⟩,?_⟩
  intro s hs h
  obtain ⟨g,hg,hhg⟩ := (feasible_iff hL).mp h
  exact hm s hs g hg hhg
end

section
open Set Metric BoundedContinuousFunction
open scoped unitInterval ENNReal NNReal

theorem mesh_realize {L r : ℝ} {n : ℕ} (hL : 0 ≤ L) (hn : 0<n)
    (h : meshFeasible L n r) : feasible L r := by
  obtain ⟨hr,v,hcycle,hD,hedge,hcov⟩ := h
  let idx (j : ℕ) : Fin (n+1) := ⟨min j n,by omega⟩
  let a (j : ℕ) := v (idx j)
  have hi (j : ℕ) (hj : j ≤ n) : (idx j).val=j := min_eq_left hj
  have hcycle' : a 0=a n := by simpa [a,idx,Fin.last] using hcycle
  let p : Path (a 0) (a 0) := (chain a n).cast rfl hcycle'
  have hp : range (⇑p) ⊆ disk := (chain_points a n).2 fun _ _ => hD _
  have hl := chain_length a n (b:=L/n) (by positivity) (by
    intro j hj
    let i : Fin n := ⟨j,hj⟩
    have h1 : idx j=i.castSucc := Fin.ext (hi j (by omega))
    have h2 : idx (j+1)=i.succ := Fin.ext (hi _ (by omega))
    simpa only [a,h1,h2] using hedge i)
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  rw [show (n:ℝ)*(L/n)=L by field_simp] at hl
  apply use_path p hL hp hl
  intro x hx
  obtain ⟨i,hi'⟩ := hcov x ((subdisk hr.1 x).mp hx)
  have hidx : idx i=i := Fin.ext (hi i (by omega))
  have hh := (chain_points a n).1 i (by omega)
  refine ⟨v i,?_,hi'⟩
  change v i ∈ range (⇑(chain a n))
  have heq : a i=v i := congrArg v hidx
  exact heq ▸ hh

theorem sample_mesh {L r : ℝ} {n : ℕ} (hL : 0 ≤ L) (hn : 0<n)
    (hr : r ∈ Icc (0:ℝ) 1) (f : Curves) (hf : f ∈ family L) (hh : hits (range (⇑f)) r) :
    meshFeasible L n (min 1 (r+L/(2*n))) := by
  let v (i : Fin (n+1)) := f (gridTime n hn i)
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hmin : 0 ≤ min 1 (r+L/(2*n)) := le_min zero_le_one (add_nonneg hr.1 (by positivity))
  refine ⟨⟨hmin,min_le_left ..⟩,v,?_,fun i => hf.2.1 _,?_,?_⟩
  · have h0 : gridTime n hn 0 = 0 := by ext; simp [gridTime]
    have h1 : gridTime n hn (Fin.last n) = 1 := by ext; simp [gridTime,hn'.ne']
    simpa only [v,h0,h1] using hf.1
  · intro j
    have h := hf.2.2 (gridTime n hn j.castSucc) (gridTime n hn j.succ)
    have he : dist (gridTime n hn j.castSucc) (gridTime n hn j.succ)=1/(n:ℝ) := by
      change |(j:ℝ)/n-((j.val+1:ℕ):ℝ)/n|=_
      push_cast; rw [← sub_div]; simp [abs_div,abs_of_pos hn']
    exact h.trans (by rw [he]; ring_nf; rfl)
  · intro x hx
    by_cases H : 1 ≤ r+L/(2*n)
    · rw [min_eq_left H] at hx ⊢
      have h0 : x=0 := norm_eq_zero.mp (by linarith [norm_nonneg x])
      refine ⟨0,?_⟩; rw [h0,dist_zero_left]
      have hd := hf.2.1 (gridTime n hn 0)
      simpa only [disk,mem_closedBall,dist_zero_right] using hd
    · rw [min_eq_right (le_of_not_ge H)] at hx ⊢
      have hx' : ‖x‖+r ≤ 1 := by linarith [show 0 ≤ L/(2*(n:ℝ)) by positivity]
      obtain ⟨_,⟨t,rfl⟩,ht⟩ := hh x ((subdisk hr.1 x).mpr hx')
      obtain ⟨i,hi⟩ := near_grid n hn t
      refine ⟨i,(dist_triangle x (f t) (v i)).trans ?_⟩
      have h := (hf.2.2 t (gridTime n hn i)).trans (mul_le_mul_of_nonneg_left hi hL)
      change dist x (f t) + dist (f t) (f (gridTime n hn i)) ≤ _
      linarith [show L*(1/(2*(n:ℝ)))=L/(2*n) by ring]
end

section
open Set Metric BoundedContinuousFunction
open scoped unitInterval ENNReal NNReal

theorem all_lengths {L : ℝ} (hL : 0 ≤ L) :
    answer L ∈ Icc (0:ℝ) 1 ∧ IsLeast {r | 0 ≤ r ∧ feasible L r} (answer L) ∧
    ∀ n : ℕ, 0<n → answer L ≤ meshRadius L n ∧ meshRadius L n ≤ answer L+L/(2*n) := by
  obtain ⟨r,hr,hex,hmin⟩ := exact_min hL
  obtain ⟨f,hf,hh⟩ := (feasible_iff hL).mp hex
  have sample (n : ℕ) (hn : 0<n) := sample_mesh hL hn hr f hf hh
  have low (n : ℕ) (hn : 0<n) (s : ℝ) (hs : meshFeasible L n s) := hmin s hs.1 (mesh_realize hL hn hs)
  have lb : ∀ s ∈ {s | ∃ n : ℕ, 0<n ∧ meshFeasible L n s}, r ≤ s := by
    rintro s ⟨n,hn,hs⟩; exact low n hn s hs
  have ne : {s | ∃ n : ℕ, 0<n ∧ meshFeasible L n s}.Nonempty :=
    ⟨_,1,by decide,sample 1 (by decide)⟩
  have eq : answer L=r := by
    apply le_antisymm _ (le_csInf ne lb)
    by_contra! hn
    change r < answer L at hn
    obtain ⟨k,hk⟩ := exists_nat_gt (L/(answer L-r))
    have hd : 0 < answer L-r := by linarith
    have hK : (0:ℝ)<k := (div_nonneg hL hd.le).trans_lt hk
    have hK' : 0 < k := by exact_mod_cast hK
    have hl := (div_lt_iff₀ hd).mp hk
    have he : L/(2*k) < answer L-r := (div_lt_iff₀ (by positivity)).mpr (by nlinarith [mul_pos hK hd])
    have hs := csInf_le (show BddBelow {s | ∃ n : ℕ, 0<n ∧ meshFeasible L n s} from ⟨r,lb⟩)
      (show min 1 (r+L/(2*k)) ∈ {s | ∃ n : ℕ, 0<n ∧ meshFeasible L n s} from ⟨k,hK',sample k hK'⟩)
    change answer L ≤ _ at hs
    linarith [(hs.trans (min_le_right ..))]
  rw [eq]
  refine ⟨hr,⟨⟨hr.1,hex⟩,?_⟩,?_⟩
  · intro s hs
    by_cases h : s ≤ 1
    · exact hmin s ⟨hs.1,h⟩ hs.2
    · exact hr.2.trans (le_of_not_ge h)
  · intro n hn
    have h := sample n hn
    exact ⟨le_csInf ⟨_,h⟩ (low n hn), (csInf_le (show BddBelow {s | meshFeasible L n s} from ⟨r,low n hn⟩) h).trans (min_le_right ..)⟩
end

section
open Set Metric Real MeasureTheory
open scoped unitInterval ENNReal NNReal BigOperators

def proj (θ : ℝ) (z : ℂ) := (Complex.exp ((θ:ℂ)*Complex.I)*z).im

theorem proj_sub (θ : ℝ) (z w : ℂ) : proj θ (z-w)=proj θ z-proj θ w := by simp [proj,mul_sub]

theorem proj_le (θ : ℝ) (z w : ℂ) : |proj θ z-proj θ w| ≤ dist z w := by
  rw [← proj_sub,dist_eq_norm]; exact (Complex.abs_im_le_norm _).trans_eq (by simp [norm_mul])

theorem proj_cont (z : ℂ) : Continuous (fun θ => proj θ z) := by unfold proj; fun_prop

theorem integral_proj (z : ℂ) : (∫ θ in 0..π, |proj θ z|)=2*‖z‖ := by
  have pol (θ : ℝ) : proj θ z = ‖z‖*sin (θ+z.arg) := by
    change (Complex.exp _ * z).im=_
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
    rw [mul_left_comm,← Complex.exp_add,← add_mul,← Complex.ofReal_add,Complex.mul_im]
    simp only [Complex.ofReal_im,zero_mul,add_zero,Complex.ofReal_re,Complex.exp_ofReal_mul_I_im]
  have per : Function.Periodic (fun x => |sin x|) π := fun x => by simp [Real.sin_add_pi]
  have habs : (∫ x in 0..π, |sin x|) = 2 := by
    calc
      _ = ∫ x in 0..π, sin x := intervalIntegral.integral_congr (by
        rw [uIcc_of_le pi_pos.le]; exact fun x hx => abs_of_nonneg (sin_nonneg_of_mem_Icc hx))
      _ = _ := by rw [integral_sin]; norm_num
  have shift := per.intervalIntegral_add_eq z.arg 0
  simp only [zero_add] at shift
  simp_rw [pol,abs_mul,abs_norm]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_add_right (fun x => |sin x|) z.arg]
  simp only [zero_add]; rw [add_comm π,shift,habs]; ring

def total (a : ℕ → ℝ) (n : ℕ) := ∑ k ∈ Finset.range n, |a (k+1)-a k|

theorem total_diff (a : ℕ → ℝ) {i j : ℕ} (h : i ≤ j) : |a j-a i| ≤ total a j-total a i := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have ht : total a (j+1)=total a j+|a (j+1)-a j| := Finset.sum_range_succ ..
    rw [ht]
    have htri := abs_add_le (a (j+1)-a j) (a j-a i)
    rw [sub_add_sub_cancel] at htri
    linarith

theorem closed_width (a : ℕ → ℝ) {n i j : ℕ} (h0 : a 0=a n) (hi : i ≤ n) (hj : j ≤ n) :
    2*|a i-a j| ≤ total a n := by
  wlog hij : i ≤ j generalizing i j
  · rw [abs_sub_comm]; exact this hj hi (by omega)
  have h := total_diff a hij
  have hl := total_diff a (Nat.zero_le i)
  have hr := total_diff a hj
  have ht := abs_add_le (a i-a 0) (a n-a j)
  rw [← h0] at ht hr
  rw [sub_add_sub_cancel] at ht
  rw [abs_sub_comm (a j)] at h
  rw [show total a 0=0 by simp [total],sub_zero] at hl
  linarith
end

section
open Set Metric Real MeasureTheory
open scoped unitInterval ENNReal NNReal BigOperators

theorem mesh_perimeter {L r : ℝ} {n : ℕ} (hn : 0<n) (h : meshFeasible L n r) :
    2*π*(1-2*r) ≤ L := by
  obtain ⟨hr,v,hcycle,hD,hedge,hcov⟩ := h
  let idx (j : ℕ) : Fin (n+1) := ⟨min j n,by omega⟩
  let a (j : ℕ) := v (idx j)
  have hi (j : ℕ) (hj : j ≤ n) : (idx j).val=j := min_eq_left hj
  have ha (i : Fin (n+1)) : a i = v i := congrArg v (Fin.ext (hi i (by omega)))
  have hc : a 0=a n := by simpa [a,idx,Fin.last] using hcycle
  have edges (j : ℕ) (hj : j<n) : ‖a (j+1)-a j‖ ≤ L/n := by
    let i : Fin n := ⟨j,hj⟩
    have h1 : idx j=i.castSucc := Fin.ext (hi j (by omega))
    have h2 : idx (j+1)=i.succ := Fin.ext (hi _ (by omega))
    rw [← dist_eq_norm,dist_comm]; simpa only [a,h1,h2] using hedge i
  let F (θ : ℝ) := ∑ j ∈ Finset.range n, |proj θ (a (j+1)-a j)|
  have bound (θ : ℝ) : 4*(1-2*r) ≤ F θ := by
    let u := Complex.exp ((θ:ℂ)*Complex.I)
    let x := ((1-r:ℝ):ℂ)*Complex.I/u
    have hu : u≠0 := Complex.exp_ne_zero _
    have hx : ‖x‖=1-r := by
      rw [show x=((1-r:ℝ):ℂ)*Complex.I/u from rfl,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hr.2)]
      simp [u]
    have hp : proj θ x = 1-r := by
      change (u * (((1-r:ℝ):ℂ)*Complex.I/u)).im = _
      rw [show u * (((1-r:ℝ):ℂ)*Complex.I/u)=((1-r:ℝ):ℂ)*Complex.I by field_simp]
      simp
    obtain ⟨i,h1⟩ := hcov x (by linarith)
    obtain ⟨j,h2⟩ := hcov (-x) (by rw [norm_neg,hx]; linarith)
    have lo := (abs_le.mp ((proj_le θ x (v i)).trans h1)).2
    have up := (abs_le.mp ((proj_le θ (-x) (v j)).trans h2)).1
    rw [hp] at lo
    rw [show proj θ (-x) = -(proj θ x) by simp [proj],hp] at up
    have hw := closed_width (fun k => proj θ (a k)) (congrArg (proj θ) hc) (i:=i.val) (j:=j.val) (by omega) (by omega)
    change 2*|proj θ (a i)-proj θ (a j)| ≤ _ at hw
    rw [ha i,ha j] at hw
    have ef : total (fun k => proj θ (a k)) n = F θ := by simp only [F,total,proj_sub]
    rw [ef] at hw
    linarith [le_abs_self (proj θ (v i)-proj θ (v j))]
  have integr (j : ℕ) : IntervalIntegrable (fun θ => |proj θ (a (j+1)-a j)|) volume 0 π :=
    (proj_cont _).abs.intervalIntegrable _ _
  have hf : IntervalIntegrable F volume 0 π := by
    apply Continuous.intervalIntegrable
    exact continuous_finsetSum _ fun j _ => (proj_cont _).abs
  have harea := intervalIntegral.integral_mono_on (μ:=volume) pi_pos.le intervalIntegrable_const hf (fun x _ => bound x)
  rw [intervalIntegral.integral_const] at harea
  change _ ≤ ∫ θ in 0..π, ∑ j ∈ Finset.range n, |proj θ (a (j+1)-a j)| at harea
  rw [intervalIntegral.integral_finsetSum (fun j _ => integr j)] at harea
  simp only [integral_proj,sub_zero,smul_eq_mul,← Finset.mul_sum] at harea
  have hsum := Finset.sum_le_sum (s:=Finset.range n) (fun j hj => edges j (Finset.mem_range.mp hj))
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hsum
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  rw [show (n:ℝ)*(L/n)=L by field_simp] at hsum
  linarith

theorem perimeter_lower {L : ℝ} (hL : 0 ≤ L) : (1-L/(2*π))/2 ≤ answer L := by
  have ne : {s | ∃ n : ℕ, 0<n ∧ meshFeasible L n s}.Nonempty := by
    obtain ⟨r,hr,hex,_⟩ := exact_min hL
    obtain ⟨f,hf,hh⟩ := (feasible_iff hL).mp hex
    exact ⟨_,1,by decide,sample_mesh hL (n:=1) (by decide) hr f hf hh⟩
  apply le_csInf ne
  rintro s ⟨n,hn,hs⟩
  have h := mesh_perimeter hn hs
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  have ha : 1-s*2 ≤ L/(2*π) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  linarith
end

section
open Set Metric Real BoundedContinuousFunction
open scoped unitInterval ENNReal NNReal

theorem circle_candidate {s L r : ℝ} (hs : s ∈ Icc 0 1) (hL : 2*π*s ≤ L)
    (hr : r ∈ Icc 0 1) (h0 : s ≤ r) (h1 : 1-s ≤ 2*r) : feasible L r := by
  let f : Curves := mkOfCompact ⟨fun t : unitInterval => circleMap 0 s (2*π*(t:ℝ)),by fun_prop⟩
  have hL' : 0 ≤ L := le_trans (mul_nonneg two_pi_pos.le hs.1) hL
  apply (feasible_iff hL').mpr
  refine ⟨f,⟨?_,?_,?_⟩,?_⟩
  · change circleMap 0 s (2*π*0)=circleMap 0 s (2*π*1)
    simpa using ((periodic_circleMap 0 s) 0).symm
  · intro t; change dist (circleMap 0 s _) 0 ≤ 1
    simpa [abs_of_nonneg hs.1] using hs.2
  · intro t v
    have h := (lipschitzWith_circleMap 0 s).dist_le_mul (2*π*(t:ℝ)) (2*π*(v:ℝ))
    change dist (circleMap 0 s _) (circleMap 0 s _) ≤ _
    apply h.trans
    rw [Real.dist_eq,← mul_sub,abs_mul,abs_of_pos two_pi_pos]
    change |s| *(2*π*|(t:ℝ)-v|) ≤ L*|(t:ℝ)-v|
    rw [abs_of_nonneg hs.1]
    nlinarith [mul_le_mul_of_nonneg_right hL (abs_nonneg ((t:ℝ)-v))]
  · have hh := (circle_hits hs.1 hr).mpr ⟨h0,h1⟩
    intro x hx
    obtain ⟨y,hy,hd⟩ := hh x hx
    refine ⟨y,?_,hd⟩
    have hi := image_circleMap_Ioc 0 s
    rw [abs_of_nonneg hs.1] at hi
    obtain ⟨t,ht,he⟩ := hi.symm ▸ hy
    refine ⟨⟨t/(2*π), div_nonneg ht.1.le two_pi_pos.le, (div_le_one two_pi_pos).mpr ht.2⟩,?_⟩
    change circleMap 0 s (2*π*(t/(2*π)))=y
    rwa [show 2*π*(t/(2*π))=t by field_simp]
end

section
open Set Real

theorem short_exact {L : ℝ} (hL : 0 ≤ L) (hs : L ≤ 2*π/3) :
    answer L = (1-L/(2*π))/2 := by
  let s := L/(2*π)
  have hp : 2*π*s=L := by dsimp [s]; field_simp
  have h0 : 0 ≤ s := div_nonneg hL two_pi_pos.le
  have h1 : s ≤ 1/3 := (div_le_iff₀ two_pi_pos).mpr (by linarith)
  have hf := circle_candidate (s:=s) (L:=L) (r:=(1-s)/2) ⟨h0,by linarith⟩ hp.le
    ⟨by linarith,by linarith⟩ (by linarith) (by linarith)
  exact le_antisymm ((all_lengths hL).2.1.2 ⟨by change 0 ≤ (1-s)/2; linarith,hf⟩) (perimeter_lower hL)
end

end
end OMA.S_mo_22016

open OMA.S_mo_22016 in
theorem OMA.solution : type_of% @OMA.S_mo_22016.main := by
  intro L hL
  obtain ⟨hr,hm,hn⟩ := all_lengths hL
  exact ⟨hr,hm,hn,short_exact hL⟩
