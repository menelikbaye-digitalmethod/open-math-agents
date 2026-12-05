import OMAStatements.S_oeis_a208951
/- OEIS A208951. Conjecture and attaining configuration: Peter Kagey.
   Formal statement: @max-otc, open-math-agents PR #58678. -/
open Set MeasureTheory
namespace OMA.S_oeis_a208951
private def wedge (a d : ℝ) : Set (ℝ × ℝ) :=
  regionBetween id (fun t => t + a * (1 - t/d)) (Ioo 0 d)
private theorem wedge_volume {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) :
    volume (wedge a d) = ENNReal.ofReal (a*d/2) := by
  have hf : Continuous (fun t : ℝ => t + a * (1-t/d)) := by fun_prop
  change volume.prod volume _ = _
  rw [wedge, volume_regionBetween_eq_integral
    (continuous_id.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self) measurableSet_Ioo]
  · congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hd.le]
    simp only [Pi.sub_apply, id_eq, add_sub_cancel_left]
    rw [intervalIntegral.integral_const_mul]
    simp_rw [div_eq_mul_inv]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_mul_const, integral_id]
    · simp; field_simp; ring
    · exact continuous_const.intervalIntegrable ..
    · exact (continuous_id.mul continuous_const).intervalIntegrable ..
  · intro t ht
    change t ≤ t + a*(1-t/d)
    have := (div_le_one hd).mpr ht.2.le
    exact le_add_of_nonneg_right (mul_nonneg ha (sub_nonneg.mpr this))
private theorem wedge_bounds {a d L : ℝ} {z : ℝ × ℝ} (hz : z ∈ wedge a d)
    (hd : 0 < d) (ha : d ≤ a) (hL : a ≤ L) (h2 : 2*d ≤ L) :
    0 < z.1 ∧ z.1 < z.2 ∧ z.2 < a ∧ z.1 + z.2 < L ∧
      d*z.2+(a-d)*z.1 < d*a := by
  obtain ⟨⟨ht,ht'⟩,hl,hu⟩ := hz
  change z.1 < z.2 at hl
  change z.2 < z.1+a*(1-z.1/d) at hu
  have he := div_mul_cancel₀ z.1 hd.ne'
  have hv := mul_lt_mul_of_pos_right hu hd
  have haux : (z.1 / d)*d*a = z.1*a := by rw [he]
  have hs : d*z.2+(a-d)*z.1 < d*a := by nlinarith only [hv,haux]
  refine ⟨ht, hl, ?_, ?_, hs⟩
  · by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) ht.le, mul_nonneg (sub_nonneg.mpr h) hd.le]
  · by_contra! h
    have hh := mul_nonneg (sub_nonneg.mpr h) hd.le
    have h3 := mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr ht'.le)
    have h4 := mul_nonneg (sub_nonneg.mpr h2) ht.le
    nlinarith only [hh,h3,h4,hs]
end OMA.S_oeis_a208951


namespace OMA.S_oeis_a208951

private theorem cornerCertificate {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ d * (a+b) = a+b-1 ∧
      (∀ x y : ℝ, ((x = a ∧ y = 0) ∨ (x = 0 ∧ y = b) ∨ (1 ≤ x ∧ 1 ≤ y)) →
        d*a ≤ d*x+(a-d)*y ∧ d*b ≤ d*y+(b-d)*x) := by
  let d := (a+b-1)/(a+b)
  have hs : 0 < a+b := by linarith
  have hd : 0 < d := div_pos (by linarith) hs
  have h1 : d ≤ 1 := (div_le_one hs).mpr (by linarith)
  have he : d*(a+b) = a+b-1 := div_mul_cancel₀ _ hs.ne'
  have hp : a+b-1 ≤ a*b := by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  refine ⟨d, hd, h1, he, ?_⟩
  intro x y h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨hx,hy⟩
  · constructor <;> nlinarith
  · constructor <;> nlinarith
  · constructor
    · nlinarith [mul_nonneg (by linarith : 0 ≤ a-d) (sub_nonneg.mpr hy),
        mul_nonneg hd.le (sub_nonneg.mpr hx), mul_nonneg (by linarith : 0 ≤ 1-d) (by linarith : 0 ≤ a)]
    · nlinarith [mul_nonneg (by linarith : 0 ≤ b-d) (sub_nonneg.mpr hx),
        mul_nonneg hd.le (sub_nonneg.mpr hy), mul_nonneg (by linarith : 0 ≤ 1-d) (by linarith : 0 ≤ b)]

end OMA.S_oeis_a208951

open MeasureTheory Set
namespace OMA.S_oeis_a208951
private def revCoord (L : ℝ) : Bool → ℝ → ℝ
  | false => id
  | true => fun x => L-x
private theorem rev_pres (L : ℝ) (i : Bool) : MeasurePreserving (revCoord L i) := by
  cases i
  · exact MeasurePreserving.id volume
  · exact volume.measurePreserving_sub_left L
private def frame (L : ℝ) (s i j : Bool) : ℝ × ℝ → ℝ × ℝ :=
  Prod.map (revCoord L i) (revCoord L j) ∘ (if s then Prod.swap else id)
private theorem frame_pres (L : ℝ) (s i j : Bool) : MeasurePreserving (frame L s i j) := by
  have hp := (rev_pres L i).prod (rev_pres L j)
  cases s
  · exact hp
  · exact hp.comp Measure.measurePreserving_swap
private def slot (L v : ℝ) (s i j : Bool) : Set (ℝ × ℝ) :=
  {z | let u := frame L s i j z; u.1 < u.2 ∧ u.1+u.2<L ∧ u.2<revCoord L j v}

private theorem slot_disjoint (L : ℝ) (v : Bool → Bool → ℝ)
    (s i j s' i' j' : Bool) (hn : (s,i,j) ≠ (s',i',j')) :
    Disjoint (slot L (v s i) s i j) (slot L (v s' i') s' i' j') := by
  rw [Set.disjoint_left]
  intro z hz hz'
  cases s <;> cases i <;> cases j <;> cases s' <;> cases i' <;> cases j' <;>
    simp_all [slot, frame, revCoord] <;> linarith
private theorem rev_mix (L : ℝ) (i : Bool) (x y r t : ℝ) (hrt : r+t=1) :
    revCoord L i (r*x+t*y) = r*revCoord L i x+t*revCoord L i y := by
  cases i <;> simp [revCoord] <;> nlinarith [congrArg (· * L) hrt]
private theorem frame_mix (L : ℝ) (s i j : Bool) (x y : ℝ × ℝ) (r t : ℝ) (hrt : r+t=1) :
    frame L s i j (r • x+t • y) = r • frame L s i j x+t • frame L s i j y := by
  cases s <;> ext <;> simp [frame, rev_mix, hrt, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
private theorem frame_support {L a d : ℝ} {s i j : Bool} {D : Set (ℝ × ℝ)}
    (hs : ∀ z ∈ D, d*a ≤ d*(frame L s i j z).2+(a-d)*(frame L s i j z).1) :
    ∀ z ∈ convexHull ℝ D, d*a ≤ d*(frame L s i j z).2+(a-d)*(frame L s i j z).1 := by
  apply convexHull_min hs
  intro x hx y hy r t hr ht hrt
  change d*a ≤ d*(frame L s i j x).2+(a-d)*(frame L s i j x).1 at hx
  change d*a ≤ d*(frame L s i j y).2+(a-d)*(frame L s i j y).1 at hy
  change d*a ≤ d*(frame L s i j (r • x+t • y)).2+(a-d)*(frame L s i j (r • x+t • y)).1
  rw [frame_mix _ _ _ _ _ _ _ _ hrt]
  change d*a ≤ d*(r*(frame L s i j x).2+t*(frame L s i j y).2)+(a-d)*(r*(frame L s i j x).1+t*(frame L s i j y).1)
  nlinarith only [mul_le_mul_of_nonneg_left hx hr, mul_le_mul_of_nonneg_left hy ht,
    congrArg (· * (d*a)) hrt]
private def rr {m : ℕ} (j : Bool) (k : Fin (m+1)) : Fin (m+1) := if j then k.rev else k
private theorem rr_rr {m : ℕ} (j : Bool) (k : Fin (m+1)) : rr j (rr j k) = k := by
  cases j <;> simp [rr]
private theorem rr_cast {m : ℕ} (j : Bool) (k : Fin (m+1)) :
    ((rr j k).val : ℝ) = revCoord m j k.val := by
  cases j <;> simp [rr, revCoord, Fin.val_rev, Nat.cast_sub (by omega : 1+k.val ≤ m+1), Nat.cast_sub (by omega : k.val ≤ m)] <;> push_cast <;> ring
private def orient {m : ℕ} (p : Equiv.Perm (Fin (m+1))) (s : Bool) : Equiv.Perm (Fin (m+1)) := if s then p.symm else p
private def edgeVal {m : ℕ} (p : Equiv.Perm (Fin (m+1))) (s i : Bool) := orient p s (rr i 0)
private theorem rev_edge {m : ℕ} (p : Equiv.Perm (Fin (m+1))) (s i j : Bool) :
    (orient p s).symm (rr j 0) = edgeVal p (!s) j := by cases s <;> rfl
private theorem axis_cases {m : ℕ} (p : Equiv.Perm (Fin (m+1))) (s i j : Bool) (k : Fin (m+1)) :
    let u := rr i k
    let w := rr j (orient p s k)
    (u = 0 ∧ w = rr j (edgeVal p s i)) ∨ (w = 0 ∧ u = rr i (edgeVal p (!s) j)) ∨
      (1 ≤ u.val ∧ 1 ≤ w.val) := by
  dsimp only
  by_cases hx : rr i k = 0
  · left; refine ⟨hx, ?_⟩
    have h := congrArg (rr i) hx
    rw [rr_rr] at h
    rw [h]; rfl
  by_cases hy : rr j (orient p s k) = 0
  · right; left; refine ⟨hy, ?_⟩
    have h := congrArg (rr j) hy
    rw [rr_rr] at h
    have h' := congrArg (orient p s).symm h
    rw [Equiv.symm_apply_apply, rev_edge p s i j] at h'
    rw [h']
  · right; right
    exact ⟨Nat.pos_of_ne_zero (fun h => hx (Fin.ext h)), Nat.pos_of_ne_zero (fun h => hy (Fin.ext h))⟩
end OMA.S_oeis_a208951

open Set MeasureTheory
open scoped Function
namespace OMA.S_oeis_a208951
private theorem allocate {ι : Type} [Fintype ι] {B H : Set (ℝ × ℝ)} {T : ι → Set (ℝ × ℝ)}
    (hf : volume B ≠ ⊤) (hH : H ⊆ B) (hT : ∀ i, T i ⊆ B)
    (hm : ∀ i, MeasurableSet (T i)) (hp : Pairwise (Disjoint on T))
    (hd : ∀ i, Disjoint H (T i)) :
    volume.real H + ∑ i, volume.real (T i) ≤ volume.real B := by
  have hU : (⋃ i, T i) ⊆ B := iUnion_subset hT
  rw [← measureReal_iUnion_fintype hp hm (fun i => (measure_mono (hT i)).trans_lt (lt_top_iff_ne_top.mpr hf) |>.ne)]
  rw [← measureReal_union (Set.disjoint_iUnion_right.mpr hd) (MeasurableSet.iUnion hm)
    ((measure_mono hH).trans_lt (lt_top_iff_ne_top.mpr hf)).ne
    ((measure_mono hU).trans_lt (lt_top_iff_ne_top.mpr hf)).ne]
  exact measureReal_mono (union_subset hH hU) hf
end OMA.S_oeis_a208951

namespace OMA.S_oeis_a208951
variable {m : ℕ} (p : Equiv.Perm (Fin (m+1)))
private def side (s i j : Bool) : ℝ := (rr j (edgeVal p s i)).val
private def dots := Set.range (fun k : Fin (m+1) => ((k.val : ℝ), ((p k).val : ℝ)))
private theorem side_zero (s i j : Bool) (h : side p s i j = 0) : side p (!s) j i = 0 := by
  unfold side at h
  have hh : rr j (edgeVal p s i) = 0 := Fin.ext (by change (rr j (edgeVal p s i)).val = 0; exact_mod_cast h)
  have hh' := congrArg (rr j) hh
  rw [rr_rr] at hh'
  have hh'' := congrArg (orient p s).symm hh'
  change (orient p s).symm (orient p s (rr i 0)) = _ at hh''
  rw [Equiv.symm_apply_apply, rev_edge p s i j] at hh''
  simp [side, ←hh'', rr_rr]
private theorem coord_cases (s i j : Bool) (z) (hz : z ∈ dots p) :
    let u := frame m s i j z
    (u.2 = side p s i j ∧ u.1 = 0) ∨ (u.2 = 0 ∧ u.1 = side p (!s) j i) ∨ (1 ≤ u.2 ∧ 1 ≤ u.1) := by
  obtain ⟨k,rfl⟩ := hz
  let t := if s then p k else k
  have hf : frame m s i j ((k.val : ℝ),((p k).val : ℝ)) =
      (((rr i t).val : ℝ), ((rr j (orient p s t)).val : ℝ)) := by
    cases s <;> simp [frame, t, rr_cast, orient]
  dsimp only
  rw [hf]
  rcases axis_cases p s i j t with ⟨h,h'⟩ | ⟨h,h'⟩ | ⟨h,h'⟩
  · left; simp [h,h',side]
  · right; left; simp [h,h',side]
  · right; right; simp only [Prod.fst, Prod.snd]; exact ⟨by exact_mod_cast h', by exact_mod_cast h⟩

private def box (L : ℝ) := Icc (0:ℝ) L ×ˢ Icc (0:ℝ) L
private theorem frame_box (L : ℝ) (s i j : Bool) (z : ℝ × ℝ) :
    frame L s i j z ∈ box L ↔ z ∈ box L := by
  rcases z with ⟨x,y⟩
  cases s <;> cases i <;> cases j <;> simp only [box, Set.mem_prod, Set.mem_Icc, frame, revCoord, Bool.false_eq_true, ↓reduceIte, Function.comp_apply, Prod.map_apply, id_eq, Prod.swap_prod_mk] <;> grind
private theorem oneSlot (hm : 3 ≤ m) (s i j : Bool) :
    let a := side p s i j
    let b := side p (!s) j i
    ∃ T : Set (ℝ × ℝ), MeasurableSet T ∧ T ⊆ box m ∧
      T ⊆ slot m (edgeVal p s i).val s i j ∧ Disjoint (convexHull ℝ (dots p)) T ∧
      2 * volume.real T = a * ((a+b-1)/(a+b)) := by
  dsimp only
  let a := side p s i j
  let b := side p (!s) j i
  by_cases ha : a = 0
  · exact ⟨∅, MeasurableSet.empty, empty_subset _, empty_subset _, disjoint_empty _, by change 2 * volume.real ∅ = a * _; simp [ha]⟩
  have hb : b ≠ 0 := by
    intro h; apply ha; simpa [b,a] using side_zero p (!s) j i h
  have pos (s i j : Bool) (h : side p s i j ≠ 0) : 1 ≤ side p s i j := by
    unfold side at *; exact_mod_cast Nat.pos_of_ne_zero (fun he => h (by simp [he]))
  obtain ⟨d,hd,h1,he,hs⟩ := cornerCertificate (pos s i j ha) (pos (!s) j i hb)
  change d*(a+b)=a+b-1 at he
  let f := frame (m:ℝ) s i j
  let T := f ⁻¹' wedge a d
  have hw : MeasurableSet (wedge a d) := by
    exact measurableSet_regionBetween measurable_id (by fun_prop) measurableSet_Ioo
  have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
  have ha1 : 1 ≤ a := pos _ _ _ ha
  have hb1 : 1 ≤ b := pos _ _ _ hb
  have haL : a ≤ m := by dsimp [a,side]; exact_mod_cast Nat.le_of_lt_succ (rr j (edgeVal p s i)).isLt
  have hbd (z) (hz : z ∈ T) := wedge_bounds (L := (m:ℝ)) hz hd (le_trans h1 ha1) haL (by linarith)
  refine ⟨T,hw.preimage (frame_pres _ _ _ _).measurable, ?_, ?_, ?_, ?_⟩
  · intro z hz
    apply (frame_box _ s i j z).mp
    obtain ⟨h,h',h'',_,_⟩ := hbd z hz
    exact ⟨⟨h.le, le_trans h'.le (le_trans h''.le haL)⟩,⟨le_trans h.le h'.le, le_trans h''.le haL⟩⟩
  · intro z hz
    obtain ⟨_,h,h',h'',_⟩ := hbd z hz
    exact ⟨h,h'', by simpa [a,side,rr_cast] using h'⟩
  · apply Set.disjoint_left.mpr
    intro z hz ht
    apply (not_lt_of_ge (frame_support (D := dots p) (s:=s) (i:=i) (j:=j) (a:=a) (d:=d) (L:=m) (fun w hw' => (hs _ _ (coord_cases p s i j w hw')).1) z hz)) (hbd z ht).2.2.2.2
  · change 2*(volume T).toReal = a * _
    rw [show volume T = volume (wedge a d) from (frame_pres _ _ _ _).measure_preimage hw.nullMeasurableSet, wedge_volume (by linarith) hd, ENNReal.toReal_ofReal (by positivity)]
    rw [← he, mul_div_cancel_right₀ _ (by linarith : a+b ≠ 0)]
    ring


private theorem upper0 (hm : 3 ≤ m) : volume.real (convexHull ℝ (dots p)) ≤ (m:ℝ)^2-2*m+2 := by
  classical
  choose T hme hsub hslot hdis harea using oneSlot p hm
  let U (k : Bool × Bool × Bool) := T k.1 k.2.1 k.2.2
  have hp : Pairwise (Function.onFun Disjoint U) := by
    rintro ⟨s,i,j⟩ ⟨s',i',j'⟩ hn
    exact (slot_disjoint m (fun s i => (edgeVal p s i).val) s i j s' i' j' hn).mono (hslot ..) (hslot ..)
  have hh : convexHull ℝ (dots p) ⊆ box m := by
    apply convexHull_min _ ((convex_Icc _ _).prod (convex_Icc _ _))
    rintro _ ⟨k,rfl⟩
    exact ⟨⟨by positivity, by change (k.val : ℝ) ≤ m; exact_mod_cast Nat.le_of_lt_succ k.isLt⟩,⟨by positivity, by change ((p k).val : ℝ) ≤ m; exact_mod_cast Nat.le_of_lt_succ (p k).isLt⟩⟩
  have hf : volume (box m) ≠ ⊤ := ((isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne
  have hb : volume.real (box m) = (m:ℝ)^2 := by
    rw [box, Measure.real, Measure.volume_eq_prod, Measure.prod_prod]; simp [Real.volume_Icc, pow_two]
  have h := allocate (T:=U) hf hh (fun k => hsub ..) (fun k => hme ..) hp (fun k => hdis ..)
  have pair (i j : Bool) : side p false i j + side p true j i - 1 ≤ 2*volume.real (T false i j) + 2*volume.real (T true j i) := by
    rw [harea,harea]; simp only [Bool.not_false,Bool.not_true]; rw [add_comm (side p true j i) (side p false i j), ←add_mul]
    by_cases hz : side p false i j + side p true j i = 0
    · rw [hz]; norm_num
    · field_simp; linarith
  have lengths (s i : Bool) : side p s i false + side p s i true = m := by simp [side,rr_cast,revCoord]
  rw [hb] at h
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, U] at h
  linarith only [h,pair true true,pair true false,pair false true,pair false false,lengths true true,lengths true false,lengths false true,lengths false false]


open scoped Pointwise
private def sqMat (L : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![L-1,1; -1,L-1]
private def sqSet (L : ℝ) : Set (ℝ × ℝ) := ((0,1) : ℝ × ℝ) +ᵥ
  (MeasurableEquiv.finTwoArrow '' ((sqMat L).toLin' '' Icc (0:Fin 2 → ℝ) 1))
private theorem sq_volume (L : ℝ) : volume.real (sqSet L) = (L-1)^2+1 := by
  unfold sqSet Measure.real
  rw [measure_vadd, ← (volume_preserving_finTwoArrow ℝ).map_eq, MeasurableEquiv.map_apply, Set.preimage_image_eq _ MeasurableEquiv.finTwoArrow.injective, Measure.addHaar_image_linearMap, LinearMap.det_toLin']
  have h : (sqMat L).det = (L-1)^2+1 := by simp [sqMat, Matrix.det_fin_two, sq]
  simp [h,abs_of_nonneg (by positivity : 0 ≤ (L-1)^2+1),Real.volume_Icc_pi] <;> positivity
private theorem sq_subset (L : ℝ) {H : Set (ℝ × ℝ)} (hc : Convex ℝ H)
    (h0 : (0,1) ∈ H) (h1 : (L-1,0) ∈ H) (h2 : (1,L) ∈ H) (h3 : (L,L-1) ∈ H) : sqSet L ⊆ H := by
  rintro _ ⟨_, ⟨_,⟨v,hv,rfl⟩,rfl⟩,rfl⟩
  let x := v 0
  let y := v 1
  have hx : 0 ≤ x := hv.1 0
  have hX : x ≤ 1 := hv.2 0
  have hy : 0 ≤ y := hv.1 1
  have hY : y ≤ 1 := hv.2 1
  have h := hc (hc h0 h1 (sub_nonneg.mpr hX) hx (sub_add_cancel _ _)) (hc h2 h3 (sub_nonneg.mpr hX) hx (sub_add_cancel _ _)) (sub_nonneg.mpr hY) hy (sub_add_cancel _ _)
  convert h using 1 <;> ext <;> change _ = _ <;> simp [sqMat, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, MeasurableEquiv.finTwoArrow, x,y] <;> ring


private theorem lower0 (hm : 3 ≤ m) : ∃ p : Equiv.Perm (Fin (m+1)),
    (m:ℝ)^2-2*m+2 ≤ volume.real (convexHull ℝ (dots p)) := by
  let a : Fin (m+1) := ⟨0,by omega⟩
  let b : Fin (m+1) := ⟨1,by omega⟩
  let c : Fin (m+1) := ⟨m,by omega⟩
  let d : Fin (m+1) := ⟨m-1,by omega⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a,b] at this; omega
  have hac : a ≠ c := by intro h; have := congrArg Fin.val h; dsimp [a,c] at this; omega
  have had : a ≠ d := by intro h; have := congrArg Fin.val h; dsimp [a,d] at this; omega
  have hbc : b ≠ c := by intro h; have := congrArg Fin.val h; dsimp [b,c] at this; omega
  have hbd : b ≠ d := by intro h; have := congrArg Fin.val h; dsimp [b,d] at this; omega
  have hcd : c ≠ d := by intro h; have := congrArg Fin.val h; dsimp [c,d] at this; omega
  let p := ((Equiv.swap c d).trans (Equiv.swap b c)).trans (Equiv.swap a b)
  have pa : p a = b := by simp [p,Equiv.swap_apply_def,hab,hac,had]
  have pb : p b = c := by simp [p,Equiv.swap_apply_def,hbc,hbd,hab.symm,hac.symm,hbc.symm]
  have pc : p c = d := by simp [p,Equiv.swap_apply_def,hcd.symm,hbd.symm,had.symm]
  have pd : p d = a := by simp [p,Equiv.swap_apply_def,hcd.symm,hbc.symm,hab.symm]
  have dot (k : Fin (m+1)) : ((k.val : ℝ),((p k).val : ℝ)) ∈ convexHull ℝ (dots p) := subset_convexHull _ _ ⟨k,rfl⟩
  have hh := sq_subset (m:ℝ) (convex_convexHull ℝ (dots p))
    (by have h := dot a; rw [pa] at h; simpa [a,b] using h) (by simpa [pd,d,a,Nat.cast_sub (by omega : 1 ≤ m)] using dot d)
    (by simpa [pb,b,c] using dot b) (by simpa [pc,c,d,Nat.cast_sub (by omega : 1 ≤ m)] using dot c)
  have hf := (Set.finite_range (fun k : Fin (m+1) => ((k.val:ℝ),((p k).val:ℝ)))).isCompact_convexHull (𝕜:=ℝ) |>.measure_lt_top (μ:=volume)
  have h := measureReal_mono hh hf.ne
  rw [sq_volume] at h
  exact ⟨p,by linarith⟩

end OMA.S_oeis_a208951

open Set MeasureTheory
open scoped Pointwise
namespace OMA.S_oeis_a208951
private theorem hull_shift {m : ℕ} (p : Equiv.Perm (Fin (m+1))) : hullArea (m+1) p = volume.real (convexHull ℝ (dots p)) := by
  unfold hullArea
  have h : (Set.range fun i : Fin (m+1) => (((i.val:ℝ)+1,((p i).val:ℝ)+1) : ℝ × ℝ)) = ((1,1):ℝ × ℝ) +ᵥ dots p := by
    ext z; constructor
    · rintro ⟨i,rfl⟩; exact ⟨_,⟨i,rfl⟩,by ext <;> simp [add_comm]⟩
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩; exact ⟨i,by ext <;> simp [add_comm]⟩
  rw [h,convexHull_vadd,measure_vadd]; rfl

private theorem verifiedRoot : ∀ n : ℕ, 4 ≤ n → a n = 2 * (n : ℝ) ^ 2 - 8 * (n : ℝ) + 10 := by
  rintro (_|m) hm
  · omega
  have hm' : 3 ≤ m := by omega
  have hu (p : Equiv.Perm (Fin (m+1))) : hullArea (m+1) p ≤ (m:ℝ)^2-2*m+2 := hull_shift p ▸ upper0 p hm'
  obtain ⟨p,hp⟩ := lower0 hm'
  rw [←hull_shift] at hp
  have hsup : sSup (Set.range (hullArea (m+1))) = (m:ℝ)^2-2*m+2 := le_antisymm
    (csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr hu))
    (hp.trans (le_csSup ⟨_,Set.forall_mem_range.mpr hu⟩ ⟨p,rfl⟩))
  unfold a; rw [hsup]; push_cast; ring
end OMA.S_oeis_a208951

theorem OMA.solution : type_of% @OMA.S_oeis_a208951.main := OMA.S_oeis_a208951.verifiedRoot
