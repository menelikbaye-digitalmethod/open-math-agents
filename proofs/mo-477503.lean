import OMAStatements.S_mo_477503
import Mathlib

namespace OMA.S_mo_477503
open Set MeasureTheory
open scoped ENNReal
noncomputable section
def clamp (l r x : ℝ) := max l (min x r)
theorem clamp_mem {l r : ℝ} (h : l≤r) (x : ℝ) : clamp l r x ∈ Icc l r :=
  ⟨le_max_left ..,max_le h (min_le_right ..)⟩

theorem snap_axis {l r l' r' a b x : ℝ} (hlr : l≤r) (hx : x∈Icc l' r')
    (hc : clamp l r x ∈ Icc a b) (lo : a≤l → a≤l') (hi : r≤b → r'≤b) :
    x ∈ Icc a b := by
  rcases lt_or_ge x l with H|H
  · have E : clamp l r x=l := by simp [clamp,min_eq_left (H.le.trans hlr),max_eq_left H.le]
    rw [E] at hc; exact ⟨(lo hc.1).trans hx.1,H.le.trans hc.2⟩
  · rcases le_or_gt x r with H'|H'
    · simpa [clamp,min_eq_left H',max_eq_right H] using hc
    · have E : clamp l r x=r := by simp [clamp,min_eq_right H'.le,max_eq_right hlr]
      rw [E] at hc; exact ⟨hc.1.trans H'.le,hx.2.trans (hi hc.2)⟩

theorem snap {P : Finset Box} {b : Box} (hb : valid b) (hP : region b ⊆ shape P) :
    ∃ c, valid c ∧ aligned P c ∧ region b ⊆ region c ∧ region c ⊆ shape P := by
  classical
  have orig : (b.left,b.bottom) ∈ region b := ⟨⟨le_rfl,hb.1⟩,⟨le_rfl,hb.2⟩⟩
  obtain ⟨u,hu,hpt⟩ := (show ∃ u∈P, (b.left,b.bottom)∈region u by simpa [shape] using hP orig)
  have orig' : (b.right,b.top) ∈ region b := ⟨⟨hb.1,le_rfl⟩,⟨hb.2,le_rfl⟩⟩
  obtain ⟨v,hv,hpt'⟩ := (show ∃ v∈P, (b.right,b.top)∈region v by simpa [shape] using hP orig')
  let left := (P.image Box.left).filter (· ≤ b.left)
  let right := (P.image Box.right).filter (b.right ≤ ·)
  let bot := (P.image Box.bottom).filter (· ≤ b.bottom)
  let top := (P.image Box.top).filter (b.top ≤ ·)
  have hl : left.Nonempty := ⟨u.left,Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hu,hpt.1.1⟩⟩
  have hr : right.Nonempty := ⟨v.right,Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hv,hpt'.1.2⟩⟩
  have hd : bot.Nonempty := ⟨u.bottom,Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hu,hpt.2.1⟩⟩
  have ht : top.Nonempty := ⟨v.top,Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hv,hpt'.2.2⟩⟩
  have L := Finset.mem_filter.mp (left.max'_mem hl)
  have R := Finset.mem_filter.mp (right.min'_mem hr)
  have D := Finset.mem_filter.mp (bot.max'_mem hd)
  have T := Finset.mem_filter.mp (top.min'_mem ht)
  refine ⟨⟨left.max' hl,right.min' hr,bot.max' hd,top.min' ht⟩,
    ⟨L.2.trans (hb.1.trans R.2),D.2.trans (hb.2.trans T.2)⟩,
    ⟨L.1,R.1,D.1,T.1⟩,fun p hp => ⟨⟨L.2.trans hp.1.1,hp.1.2.trans R.2⟩,
    ⟨D.2.trans hp.2.1,hp.2.2.trans T.2⟩⟩,?_⟩
  intro p hp
  let q : Pt := (clamp b.left b.right p.1,clamp b.bottom b.top p.2)
  have hq : q∈region b := ⟨clamp_mem hb.1 _,clamp_mem hb.2 _⟩
  obtain ⟨w,hw,hwq⟩ := (show ∃ w∈P, q∈region w by simpa [shape] using hP hq)
  apply mem_iUnion₂.mpr
  refine ⟨w,hw,?_⟩
  exact ⟨snap_axis hb.1 hp.1 hwq.1
    (fun h => left.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hw,h⟩))
    (fun h => right.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hw,h⟩)),
    snap_axis hb.2 hp.2 hwq.2
    (fun h => bot.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hw,h⟩))
    (fun h => top.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hw,h⟩))⟩
end
end OMA.S_mo_477503

namespace OMA.S_mo_477503
open Set
noncomputable section
theorem sample_point {C : Finset ℝ} {l r x : ℝ} (hl : l∈C) (hr : r∈C) (hx : x∈Icc l r) :
    ∃ s ∈ samples C, (∀ a∈C, a ≤ s ↔ a ≤ x) ∧ (∀ b∈C, s ≤ b ↔ x ≤ b) := by
  classical
  by_cases h : x∈C
  · exact ⟨x,Finset.mem_union_left _ h,by simp,by simp⟩
  let L := C.filter (·  ≤  x)
  let R := C.filter (x  ≤  ·)
  have hn : L.Nonempty := ⟨l,Finset.mem_filter.mpr ⟨hl,hx.1⟩⟩
  have hm : R.Nonempty := ⟨r,Finset.mem_filter.mpr ⟨hr,hx.2⟩⟩
  let a := L.max' hn
  let b := R.min' hm
  obtain ⟨ha,hax⟩ := Finset.mem_filter.mp (L.max'_mem hn)
  obtain ⟨hb,hxb⟩ := Finset.mem_filter.mp (R.min'_mem hm)
  have hax' : a<x := lt_of_le_of_ne hax (fun e => h (e ▸ ha))
  have hxb' : x<b := lt_of_le_of_ne hxb (fun e => h (e.symm ▸ hb))
  have hm1 : a<(a+b)/2 := by linarith
  have hm2 : (a+b)/2<b := by linarith
  refine ⟨(a+b)/2,Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩),?_,?_⟩
  · intro z hz
    by_cases hz' : z ≤ x
    · have H : z ≤ a := L.le_max' _ (Finset.mem_filter.mpr ⟨hz,hz'⟩)
      exact iff_of_true (H.trans hm1.le) hz'
    · have H : b ≤ z := R.min'_le _ (Finset.mem_filter.mpr ⟨hz,(lt_of_not_ge hz').le⟩)
      exact iff_of_false (hm2.trans_le H).not_ge hz'
  · intro z hz
    by_cases hz' : x ≤ z
    · have H : b ≤ z := R.min'_le _ (Finset.mem_filter.mpr ⟨hz,hz'⟩)
      exact iff_of_true (hm2.le.trans H) hz'
    · have H : z ≤ a := L.le_max' _ (Finset.mem_filter.mpr ⟨hz,(lt_of_not_ge hz').le⟩)
      exact iff_of_false (H.trans_lt hm1).not_ge hz'

theorem test_iff {P : Finset Box} {b : Box} (h : aligned P b) :
    test P b ↔ region b ⊆ shape P := by
  constructor
  · intro H p hp
    obtain ⟨x,hx,x1,x2⟩ := sample_point (Finset.mem_union_left _ h.1)
      (Finset.mem_union_right _ h.2.1) hp.1
    obtain ⟨y,hy,y1,y2⟩ := sample_point (Finset.mem_union_left _ h.2.2.1)
      (Finset.mem_union_right _ h.2.2.2) hp.2
    have equiv (w : Box) (hw : aligned P w) : (x,y)∈region w ↔ p∈region w := by
      exact and_congr (and_congr (x1 _ (Finset.mem_union_left _ hw.1))
        (x2 _ (Finset.mem_union_right _ hw.2.1))) (and_congr (y1 _ (Finset.mem_union_left _ hw.2.2.1))
        (y2 _ (Finset.mem_union_right _ hw.2.2.2)))
    obtain ⟨w,hw,hm⟩ := H x hx y hy ((equiv b h).mpr hp)
    exact mem_iUnion₂.mpr ⟨w,hw,(equiv w ⟨Finset.mem_image_of_mem _ hw,Finset.mem_image_of_mem _ hw,
      Finset.mem_image_of_mem _ hw,Finset.mem_image_of_mem _ hw⟩).mp hm⟩
  · intro H x _ y _ hb; simpa [shape] using H hb
end
end OMA.S_mo_477503

namespace OMA.S_mo_477503
open Set MeasureTheory
open scoped ENNReal
noncomputable section
theorem area_one (b : Box) : volume.real (region b)=boxArea b := by
  rw [region,Measure.volume_eq_prod,measureReal_prod_prod,Real.volume_real_Icc,Real.volume_real_Icc]
  rfl

theorem common_eq (G : Finset Box) (h : G.Nonempty) :
    (⋂ b∈G,region b)=region (common G h) := by
  ext p
  simp only [mem_iInter,region,Set.mem_prod,Set.mem_Icc,common,Finset.sup'_le_iff,Finset.le_inf'_iff]
  grind

theorem score_eq (F : Finset Box) : areaScore F=volume.real (shape F) := by
  rw [shape,measureReal_biUnion_eq_sum_powerset (s:=region) (t:=F) (fun b _ => measurableSet_Icc.prod measurableSet_Icc)
    (fun b _ => ((isCompact_Icc.prod isCompact_Icc : IsCompact (region b)).measure_lt_top).ne)]
  unfold areaScore; rw [Finset.sum_filter]
  apply Finset.sum_congr rfl; intro G hG
  split <;> rename_i h
  · rw [common_eq _ h,area_one]
  · rfl
end
end OMA.S_mo_477503

namespace OMA.S_mo_477503
open Set MeasureTheory
noncomputable section
theorem mem_frames {P : Finset Box} {b : Box} : b∈frames P ↔ aligned P b := by
  constructor
  · intro h; obtain ⟨⟨⟨l,r⟩,⟨d,t⟩⟩,hm,he⟩ := Finset.mem_image.mp h
    cases he
    simpa [aligned,and_assoc] using hm
  · intro h; exact Finset.mem_image.mpr ⟨((b.left,b.right),(b.bottom,b.top)),
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨h.1,h.2.1⟩,
        Finset.mem_product.mpr ⟨h.2.2.1,h.2.2.2⟩⟩,rfl⟩

theorem mem_pool {P : Finset Box} {b : Box} : b∈pool P ↔
    aligned P b ∧ valid b ∧ region b ⊆ shape P := by
  classical
  simp only [pool,Finset.mem_filter,mem_frames]; exact and_congr_right fun h => and_congr_right fun _ => test_iff h

theorem expand {P G : Finset Box} (h : ∀ b∈G, valid b ∧ region b ⊆ shape P) :
    ∃ F ⊆ pool P, F.card ≤ G.card ∧ shape G ⊆ shape F := by
  classical
  have pick (b : G) := snap (h b b.2).1 (h b b.2).2
  let f (b : G) := (pick b).choose
  have spec (b : G) := (pick b).choose_spec
  refine ⟨G.attach.image f,?_,(Finset.card_image_le.trans_eq G.card_attach),?_⟩
  · intro c hc
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hc
    exact mem_pool.mpr ⟨(spec b).2.1,(spec b).1,(spec b).2.2.2⟩
  · intro p hp; obtain ⟨b,hb,hpb⟩ := (show ∃ b∈G, p∈region b by simpa [shape] using hp)
    simp only [shape,Set.mem_iUnion,exists_prop]
    exact ⟨f ⟨b,hb⟩,Finset.mem_image_of_mem _ (G.mem_attach _),(spec ⟨b,hb⟩).2.2.1 hpb⟩

theorem compact_shape (P : Finset Box) : IsCompact (shape P) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [shape]
  | insert b P hb ih =>
    have h : shape (insert b P)=region b ∪ shape P := by ext; simp [shape]
    rw [h]; exact (isCompact_Icc.prod isCompact_Icc).union ih

theorem result (P : Finset Box) (k : ℕ) :
    (winning P k).Nonempty ∧ ∀ F ∈ winning P k,
      F.card ≤ k ∧ (∀ b∈F, valid b ∧ region b ⊆ shape P) ∧
      areaScore F = volume.real (shape F) ∧
      ∀ G : Finset Box, G.card ≤ k → (∀ b∈G, valid b ∧ region b ⊆ shape P) →
        volume.real (shape G) ≤ areaScore F := by
  classical
  have M {G : Finset Box} : G∈menus P k ↔ G⊆pool P ∧ G.card ≤ k := by simp [menus]
  obtain ⟨W,hw,hmax⟩ := (menus P k).exists_max_image areaScore
    (show (menus P k).Nonempty from ⟨∅,M.mpr ⟨by simp,by simp⟩⟩)
  refine ⟨⟨W,Finset.mem_filter.mpr ⟨hw,hmax⟩⟩,?_⟩
  intro F hF
  obtain ⟨hf,hm⟩ := Finset.mem_filter.mp hF
  obtain ⟨hs,hk⟩ := M.mp hf
  refine ⟨hk,fun b hb => (mem_pool.mp (hs hb)).2,score_eq F,?_⟩
  intro G hG admiss
  obtain ⟨H,hh,hle,hsub⟩ := expand admiss
  calc
    volume.real (shape G) ≤ volume.real (shape H) := measureReal_mono hsub (compact_shape H).measure_lt_top.ne
    _ = areaScore H := (score_eq H).symm
    _ ≤ areaScore F := hm H (M.mpr ⟨hh,hle.trans hG⟩)
end
end OMA.S_mo_477503

namespace OMA.S_mo_477503
open Set MeasureTheory
noncomputable section
theorem row_dominates {P : Finset Box} (hr : rowLayout P) {b : Box}
    (hv : valid b) (hh : b.bottom<b.top) (hP : region b ⊆ shape P) :
    ∃ w∈rowFrames P, region b ⊆ region w ∧ region w ⊆ shape P := by
  classical
  obtain ⟨v,hv',grid,hsub,hs⟩ := snap hv hP
  have leftCorner := hsub (show (b.left,b.bottom)∈region b from ⟨⟨le_rfl,hv.1⟩,⟨le_rfl,hv.2⟩⟩)
  have rightCorner := hsub (show (b.right,b.top)∈region b from ⟨⟨hv.1,le_rfl⟩,⟨hv.2,le_rfl⟩⟩)
  have height : v.bottom<v.top := leftCorner.2.1.trans_lt (hh.trans_le rightCorner.2.2)
  let A := touching P v.bottom v.top
  have atY (y : ℝ) (hy : y∈Ioo v.bottom v.top) :
      ∃ r∈A, y∈Icc r.bottom r.top := by
    have hp := hs (show (v.left,y)∈region v from ⟨⟨le_rfl,hv'.1⟩,hy.1.le,hy.2.le⟩)
    obtain ⟨r,hr,hmem⟩ := (show ∃ r∈P, (v.left,y)∈region r by simpa [shape] using hp)
    exact ⟨r,Finset.mem_filter.mpr ⟨hr,hmem.2.1.trans_lt hy.2,hy.1.trans_le hmem.2.2⟩,hmem.2⟩
  obtain ⟨y,hy⟩ := nonempty_Ioo.mpr height
  obtain ⟨r,hrA,_⟩ := atY y hy
  have ne : A.Nonempty := ⟨r,hrA⟩
  have bounds (w : Box) (hw : w∈A) : w.left ≤ v.left ∧ v.right ≤ w.right := by
    obtain ⟨hwP,hlo,hhi⟩ := Finset.mem_filter.mp hw
    have hy : max w.bottom v.bottom < min w.top v.top :=
      max_lt (lt_min (hr.1 w hwP) hlo) (lt_min hhi height)
    obtain ⟨y,h1,h2⟩ := exists_between hy
    have side (x : ℝ) (hx : x∈Icc v.left v.right) : x∈Icc w.left w.right := by
      have hp := hs (show (x,y)∈region v from
        ⟨hx,((le_max_right ..).trans_lt h1).le,(h2.trans_le (min_le_right ..)).le⟩)
      obtain ⟨t,ht,hm⟩ := (show ∃ t∈P, (x,y)∈region t by simpa [shape] using hp)
      by_cases e : t=w
      · exact e ▸ hm.1
      · rcases hr.2 t ht w hwP e with h|h
        · linarith [hm.2.2,((le_max_left ..).trans_lt h1 : w.bottom<y)]
        · linarith [hm.2.1,(h2.trans_le (min_le_left ..) : y<w.top)]
    exact ⟨(side _ ⟨le_rfl,hv'.1⟩).1,(side _ ⟨hv'.1,le_rfl⟩).2⟩
  refine ⟨wide P v.bottom v.top,Finset.mem_image.mpr ⟨(v.bottom,v.top),
    Finset.mem_product.mpr ⟨grid.2.2.1,grid.2.2.2⟩,rfl⟩,hsub.trans ?_,?_⟩
  · intro p hp
    simp only [wide,show (touching P v.bottom v.top).Nonempty from ne,dif_pos] 
    exact ⟨⟨((Finset.sup'_le_iff ne _).mpr (fun w hw => (bounds w hw).1)).trans hp.1.1,
      hp.1.2.trans ((Finset.le_inf'_iff ne _).mpr (fun w hw => (bounds w hw).2))⟩,hp.2⟩
  · intro p hp
    simp only [wide,show (touching P v.bottom v.top).Nonempty from ne,dif_pos] at hp
    let Y := (fun y : ℝ => (p.1,y)) ⁻¹' shape P
    have cl : IsClosed Y := (compact_shape P).isClosed.preimage (continuous_const.prodMk continuous_id)
    have sub : Ioo v.bottom v.top ⊆ Y := by
      intro y hy
      obtain ⟨w,hw,hy'⟩ := atY y hy
      apply mem_iUnion₂.mpr
      exact ⟨w,(Finset.mem_filter.mp hw).1,
        ⟨⟨(A.le_sup' Box.left hw).trans hp.1.1,hp.1.2.trans (A.inf'_le Box.right hw)⟩,hy'⟩⟩
    have h := closure_minimal sub cl
    rw [closure_Ioo height.ne] at h
    exact h hp.2
end
end OMA.S_mo_477503

namespace OMA.S_mo_477503
open Set MeasureTheory
noncomputable section
theorem aligned_wide {P : Finset Box} {l h : ℝ} (hl : l∈P.image Box.bottom) (hh : h∈P.image Box.top)
    (ne : (touching P l h).Nonempty) : aligned P (wide P l h) := by
  let A := touching P l h
  obtain ⟨i,hi,ei⟩ := Finset.exists_mem_eq_sup' ne Box.left
  obtain ⟨j,hj,ej⟩ := Finset.exists_mem_eq_inf' ne Box.right
  simp only [aligned,wide,dif_pos ne]
  exact ⟨ei ▸ Finset.mem_image_of_mem _ (Finset.mem_filter.mp hi).1,
    ej ▸ Finset.mem_image_of_mem _ (Finset.mem_filter.mp hj).1,hl,hh⟩

theorem row_options_dominate {P : Finset Box} (hr : rowLayout P) {b : Box} (hb : valid b)
    (hh : b.bottom<b.top) (hP : region b ⊆ shape P) :
    ∃ w∈rowOptions P, region b ⊆ region w := by
  classical
  obtain ⟨w,hw,cover,ins⟩ := row_dominates hr hb hh hP
  obtain ⟨⟨l,t⟩,hlh,rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨hl,ht⟩ := Finset.mem_product.mp hlh
  have corner := cover (show (b.left,b.bottom)∈region b from ⟨⟨le_rfl,hb.1⟩,⟨le_rfl,hb.2⟩⟩)
  have ne : (touching P l t).Nonempty := by
    by_contra hn; simp [wide,hn,region] at corner
  have al := aligned_wide hl ht ne
  have good : valid (wide P l t) := ⟨corner.1.1.trans corner.1.2,corner.2.1.trans corner.2.2⟩
  exact ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(l,t),hlh,rfl⟩,al,good,(test_iff al).mpr ins⟩,cover⟩

theorem efficient (P : Finset Box) (k : ℕ) (hr : rowLayout P) :
    (rowOptions P).card ≤ P.card^2 ∧ (rowWinning P k).Nonempty ∧
    ∀ F ∈ rowWinning P k, F.card ≤ k ∧ (∀ b∈F, valid b ∧ region b ⊆ shape P) ∧
      areaScore F = volume.real (shape F) ∧ ∀ G : Finset Box, G.card ≤ k →
      (∀ b∈G, valid b ∧ b.bottom<b.top ∧ region b ⊆ shape P) →
      volume.real (shape G) ≤ areaScore F := by
  classical
  have cap : (rowOptions P).card ≤ P.card^2 := by
    unfold rowOptions rowFrames
    grw [Finset.card_filter_le,Finset.card_image_le,Finset.card_product,Finset.card_image_le,Finset.card_image_le]
    rw [pow_two]
  have M {G : Finset Box} : G∈rowMenus P k ↔ G⊆rowOptions P ∧ G.card ≤ k := by simp [rowMenus]
  obtain ⟨W,hw,hmax⟩ := (rowMenus P k).exists_max_image areaScore
    (show (rowMenus P k).Nonempty from ⟨∅,M.mpr ⟨by simp,by simp⟩⟩)
  refine ⟨cap,⟨W,Finset.mem_filter.mpr ⟨hw,hmax⟩⟩,?_⟩
  intro F hF
  obtain ⟨hf,hm⟩ := Finset.mem_filter.mp hF
  obtain ⟨hs,hk⟩ := M.mp hf
  refine ⟨hk,?_,score_eq F,?_⟩
  · intro b hb; obtain ⟨_,ha,hv,ht⟩ := Finset.mem_filter.mp (hs hb)
    exact ⟨hv,(test_iff ha).mp ht⟩
  · intro G hG hg
    have chooseBox (b : G) := row_options_dominate hr (hg b b.2).1 (hg b b.2).2.1 (hg b b.2).2.2
    let f (b : G) := (chooseBox b).choose
    let H := G.attach.image f
    have adm : H∈rowMenus P k := M.mpr ⟨by
      intro w hw; obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hw
      exact (chooseBox b).choose_spec.1,
      (Finset.card_image_le.trans_eq G.card_attach).trans hG⟩
    have sub : shape G ⊆ shape H := by
      intro p hp; obtain ⟨b,hb,hpb⟩ := (show ∃ b∈G, p∈region b by simpa [shape] using hp)
      simp only [shape,Set.mem_iUnion,exists_prop]
      exact ⟨f ⟨b,hb⟩,Finset.mem_image_of_mem _ (G.mem_attach _),(chooseBox ⟨b,hb⟩).choose_spec.2 hpb⟩
    exact (measureReal_mono sub (compact_shape H).measure_lt_top.ne).trans ((score_eq H).symm.le.trans (hm H adm))
end
end OMA.S_mo_477503

open OMA.S_mo_477503 in
theorem OMA.solution : type_of% @OMA.S_mo_477503.main := by
  intro P k
  exact ⟨result P k,efficient P k⟩
