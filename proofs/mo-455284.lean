import OMAStatements.S_mo_455284
import Mathlib

namespace OMA.S_mo_455284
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

theorem line_sample (L : Finset Line) {x : ℝ} (hx : x ∈ Icc 0 1) :
    ∃ t ∈ samples (cuts L), ∀ l ∈ L, 0 ≤ val l t ↔ 0 ≤ val l x := by
  classical
  obtain ⟨t,ht,lo,hi⟩ := sample_point (C:=cuts L) (by simp [cuts]) (by simp [cuts]) hx
  refine ⟨t,ht,?_⟩
  intro l hl
  have hr : root l ∈ cuts L := by simp [cuts, Finset.mem_image_of_mem root hl]
  rcases lt_trichotomy l.1 0 with h|h|h
  · have side (s : ℝ) : 0 ≤ val l s ↔ s ≤ root l := by
      rw [root,le_div_iff_of_neg h]; unfold val; constructor <;> intro H <;> linarith [mul_comm s l.1]
    simpa only [side] using hi _ hr
  · simp [val,h]
  · have side (s : ℝ) : 0 ≤ val l s ↔ root l ≤ s := by
      rw [root,div_le_iff₀ h]; unfold val; constructor <;> intro H <;> linarith [mul_comm s l.1]
    simpa only [side] using lo _ hr

theorem root_edge (p : Plane) (x : ℝ) : root (vertical p x) = val (edge p) x := by
  unfold root vertical val edge; dsimp; ring

theorem val_along (p : Plane) (l : Line) (x : ℝ) :
    val (along p l) x = eval p x (val l x) := by unfold val along eval; dsimp; ring

theorem val_vert (p : Plane) (x y : ℝ) :
    val (vertical p x) y = eval p x y := by unfold val vertical eval; dsimp; ring

theorem probe_lift (P : Finset Plane) (x : ℝ) {s : ℝ}
    (hs : s ∈ samples (cuts (P.image (fun p => vertical p x)))) :
    ∃ l ∈ probes P, val l x = s := by
  classical
  have base (t : ℝ) (ht : t∈cuts (P.image (fun p => vertical p x))) :
      ∃ l ∈ boundaries P, val l x=t := by
    simp only [cuts,Finset.mem_insert,Finset.mem_image] at ht
    rcases ht with rfl|rfl|⟨_,⟨p,hp,rfl⟩,rfl⟩
    · exact ⟨(0,0),by simp [boundaries],by simp [val]⟩
    · exact ⟨(0,1),by simp [boundaries],by simp [val]⟩
    · exact ⟨edge p,by simp [boundaries, Finset.mem_image_of_mem edge hp],(root_edge p x).symm⟩
  rcases Finset.mem_union.mp hs with h|h
  · obtain ⟨l,hl,e⟩ := base _ h
    exact ⟨l,Finset.mem_union_left _ hl,e⟩
  · obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨l,hl,el⟩ := base a (Finset.mem_product.mp hab).1
    obtain ⟨r,hr,er⟩ := base b (Finset.mem_product.mp hab).2
    refine ⟨midpoint l r,Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(l,r),Finset.mem_product.mpr ⟨hl,hr⟩,rfl⟩),?_⟩
    rw [←el,←er]; unfold val midpoint; dsimp; ring

theorem points_complete (P : Finset Plane) {x y : ℝ} (hx : x∈Icc 0 1) (hy : y∈Icc 0 1) :
    ∃ z ∈ points P, ∀ p∈P, 0 ≤ eval p z.1 z.2 ↔ 0 ≤ eval p x y := by
  classical
  obtain ⟨s,hs,ys⟩ := line_sample (P.image (fun p => vertical p x)) hy
  obtain ⟨l,hl,eq⟩ := probe_lift P x hs
  obtain ⟨t,ht,xt⟩ := line_sample (P.image (fun p => along p l)) hx
  refine ⟨(t,val l t),Finset.mem_biUnion.mpr ⟨l,hl,Finset.mem_image_of_mem _ ht⟩,?_⟩
  intro p hp
  have X := xt _ (Finset.mem_image_of_mem (fun q => along q l) hp)
  have Y := ys _ (Finset.mem_image_of_mem (fun q => vertical q x) hp)
  simp only [val_along,eq,val_vert] at X Y
  exact X.trans Y

theorem wall_inside (r : Frame) (p : Pt) :
    inside r p ↔ ∀ i, 0≤eval (wall r i) p.1 p.2 := by
  constructor
  · rintro ⟨h1,h2,h3,h4⟩ i
    fin_cases i <;> simp [wall,eval,projX,projY] at * <;> linarith
  · intro h
    have a := h 0; have b := h 1; have c := h 2; have d := h 3
    simp [wall,eval] at a b c d
    unfold inside projX projY; simp only [neg_mul]; exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem pull_eval (t : Triangle) (p : Plane) (x y : ℝ) :
    eval (pull t p) x y = eval p (locate t x y).1 (locate t x y).2 := by
  dsimp [eval,pull,locate,xAt]; ring

theorem finite_exact {k : ℕ} (T : Finset Triangle) (R : Fin k → Frame) :
    finiteCover T R ↔ covers T R := by
  classical
  constructor
  · rintro H _ ⟨t,ht,x,y,hb,rfl⟩
    obtain ⟨z,hz,S⟩ := points_complete (planes t R)
      (show x∈Icc 0 1 from ⟨hb.1,by linarith [hb.2.1,hb.2.2]⟩)
      (show y∈Icc 0 1 from ⟨hb.2.1,by linarith [hb.1,hb.2.2]⟩)
    have A := S (1,0,0) (by simp [planes,sides])
    have B := S (0,1,0) (by simp [planes,sides])
    have C := S (-1,-1,1) (by simp [planes,sides])
    simp [eval] at A B C
    obtain ⟨i,hi⟩ := H t ht z hz ⟨A.mpr hb.1,B.mpr hb.2.1,by linarith [(C.mpr (by linarith [hb.2.2]))]⟩
    refine ⟨i,(wall_inside _ _).mpr (fun j => ?_)⟩
    have hm : pull t (wall (R i) j) ∈ planes t R :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩)
    have eq := S _ hm
    rw [pull_eval,pull_eval] at eq
    exact eq.mp ((wall_inside _ _).mp hi j)
  · intro H t ht z _ hz
    exact H _ ⟨t,ht,z.1,z.2,hz,rfl⟩

theorem clip_props {M : ℝ} (h : 0≤M) :
    (∀ x, |clip M x| ≤ M) ∧ (∀ x, |x|≤M → clip M x=x) ∧
    (∀ a b, a≤b → clip M a ≤ clip M b ∧ clip M b-clip M a ≤ b-a) := by
  unfold clip
  refine ⟨fun x => abs_le.mpr ⟨le_max_left ..,max_le (by linarith) (min_le_left ..)⟩,?_,?_⟩
  · intro x hx; obtain ⟨h1,h2⟩ := abs_le.mp hx; simp [min_eq_right h2,max_eq_right h1]
  · intro a b hab
    exact ⟨max_le_max_left _ (min_le_min_left _ hab),by
      rcases le_total a M with ha|ha <;> rcases le_total b M with hb|hb <;>
        simp only [min_eq_right, min_eq_left, ha,hb] <;>
        simp only [max_def] <;> split_ifs <;> linarith⟩

theorem dir_bounds {r : Frame} (h : valid r) : |r 0|≤1 ∧ |r 1|≤1 := by
  have e := h.1
  constructor <;> apply abs_le.mpr <;> constructor <;> nlinarith [sq_nonneg (r 0),sq_nonneg (r 1)]

theorem projection_bounds {D : ℝ} {r : Frame} {p : Pt} (h : valid r)
    (hx : |p.1|≤D) (hy : |p.2|≤D) : |projX r p|≤cutoff D ∧ |projY r p|≤cutoff D := by
  obtain ⟨u,v⟩ := dir_bounds h
  have mul {a b : ℝ} (ha : |a|≤1) (hb : |b|≤D) : |a*b|≤D := by
    rw [abs_mul]; simpa using mul_le_mul ha hb (abs_nonneg b) zero_le_one
  constructor
  · exact (abs_add_le ..).trans ((add_le_add (mul u hx) (mul v hy)).trans
      (by unfold cutoff; linarith [le_max_right (1:ℝ) (2*D)]))
  · exact (abs_add_le ..).trans ((add_le_add (mul (by simpa only [abs_neg] using v) hx) (mul u hy)).trans
      (by unfold cutoff; linarith [le_max_right (1:ℝ) (2*D)]))

theorem trimmed {T : Finset Triangle} {k : ℕ} {R : Fin k → Frame} {D : ℝ}
    (H : ∀ p ∈ polygon T, |p.1|≤D ∧ |p.2|≤D) (F : feasible T R) :
    let M := cutoff D
    let S := fun i => trim M (R i)
    feasible T S ∧ bounded M S ∧ total S ≤ total R := by
  let M := cutoff D
  have hm : 1≤M := le_max_left ..
  obtain ⟨hb,hid,hmono⟩ := clip_props (show 0≤M by linarith)
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro i
    obtain ⟨e,x,y⟩ := F.1 i
    exact ⟨e,(hmono _ _ x).1,(hmono _ _ y).1⟩
  · intro p hp
    obtain ⟨i,h1,h2,h3,h4⟩ := F.2 p hp
    obtain ⟨ux,uy⟩ := projection_bounds (F.1 i) (H p hp).1 (H p hp).2
    refine ⟨i,?_,?_,?_,?_⟩
    · change clip M (R i 2) ≤ projX (R i) p
      rw [← hid _ ux]; exact (hmono _ _ h1).1
    · change projX (R i) p ≤ clip M (R i 3)
      rw [← hid _ ux]; exact (hmono _ _ h2).1
    · change clip M (R i 4) ≤ projY (R i) p
      rw [← hid _ uy]; exact (hmono _ _ h3).1
    · change projY (R i) p ≤ clip M (R i 5)
      rw [← hid _ uy]; exact (hmono _ _ h4).1
  · intro i j
    obtain ⟨u,v⟩ := dir_bounds (F.1 i)
    fin_cases j
    exacts [u.trans hm,v.trans hm,hb _,hb _,hb _,hb _]
  · apply Finset.sum_le_sum
    intro i _
    obtain ⟨_,x,y⟩ := F.1 i
    exact mul_le_mul (hmono _ _ x).2 (hmono _ _ y).2
      (sub_nonneg.mpr (hmono _ _ y).1) (sub_nonneg.mpr x)

theorem closed_feasible (T : Finset Triangle) (k : ℕ) :
    IsClosed {R : Fin k → Frame | feasible T R} := by
  let get (i : Fin k) (j : Fin 6) := fun R : Fin k → Frame => R i j
  have ct (i : Fin k) (j : Fin 6) : Continuous (get i j) := by dsimp [get]; fun_prop
  have validC (i : Fin k) : IsClosed {R : Fin k → Frame | valid (R i)} :=
    (isClosed_eq ((ct i 0).pow 2 |>.add ((ct i 1).pow 2)) continuous_const).inter
      ((isClosed_le (ct i 2) (ct i 3)).inter (isClosed_le (ct i 4) (ct i 5)))
  have insideC (p : Pt) (i : Fin k) : IsClosed {R : Fin k → Frame | inside (R i) p} := by
    have X : Continuous (fun R : Fin k → Frame => projX (R i) p) := by unfold projX; fun_prop
    have Y : Continuous (fun R : Fin k → Frame => projY (R i) p) := by unfold projY; fun_prop
    exact (isClosed_le (ct i 2) X).inter ((isClosed_le X (ct i 3)).inter
      ((isClosed_le (ct i 4) Y).inter (isClosed_le Y (ct i 5))))
  have ex (p : Pt) : IsClosed {R : Fin k → Frame | ∃ i, inside (R i) p} := by
    simpa only [← ofPred_exists] using isClosed_iUnion_of_finite (insideC p)
  unfold feasible covers
  simp only [setOf_and,ofPred_forall]
  exact (isClosed_iInter validC).inter (isClosed_iInter (fun p =>
    isClosed_iInter (fun _ => ex p)))

theorem minimum (T : Finset Triangle) (k : ℕ) {D : ℝ} (hD : 0≤D)
    (H : ∀ p ∈ polygon T, |p.1|≤D ∧ |p.2|≤D) :
    ∃ R : Fin (k+1) → Frame, feasible T R ∧ bounded (cutoff D) R ∧
      ∀ S : Fin (k+1) → Frame, feasible T S → total R ≤ total S := by
  let M := cutoff D
  have hm : D ≤ M := (show D≤2*D by linarith).trans (le_max_right ..)
  let B : Set (Fin (k+1) → Frame) := Icc (fun _ _ => -M) (fun _ _ => M)
  have mem (R) : R∈B ↔ bounded M R := by
    constructor
    · intro h i j; exact abs_le.mpr ⟨h.1 i j,h.2 i j⟩
    · intro h; exact ⟨fun i j => (abs_le.mp (h i j)).1,fun i j => (abs_le.mp (h i j)).2⟩
  let W := B ∩ {R | feasible T R}
  have cp : IsCompact W := isCompact_Icc.inter_right (closed_feasible T _)
  let U : Fin (k+1) → Frame := fun _ => ![1,0,-D,D,-D,D]
  have UF : feasible T U := by
    constructor
    · intro i; simp [U,valid]; linarith
    · intro p hp
      obtain ⟨hx,hy⟩ := H p hp
      refine ⟨0,?_⟩; simpa [U,inside,projX,projY] using And.intro (abs_le.mp hx).1
        (And.intro (abs_le.mp hx).2 (abs_le.mp hy))
  obtain ⟨hu,hb,_⟩ := trimmed H UF
  have ne : W.Nonempty := ⟨_,(mem _).mpr hb,hu⟩
  have ct : Continuous (total (k:=k+1)) := by unfold total; fun_prop
  obtain ⟨R,hR,hr⟩ := cp.exists_isMinOn ne ct.continuousOn
  refine ⟨R,hR.2,(mem _).mp hR.1,?_⟩
  intro S hS
  obtain ⟨hs,hb,hle⟩ := trimmed H hS
  exact (hr ⟨(mem _).mpr hb,hs⟩).trans hle

theorem line_thin (a b c : ℝ) (h : a≠0 ∨ b≠0) :
    interior {p : Pt | a*p.1+b*p.2=c} = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨e,he,B⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  have hp0 := interior_subset hp
  change a*p.1+b*p.2=c at hp0
  rcases h with ha|hb
  · let q : Pt := (p.1+e/2,p.2)
    have H : q∈Metric.ball p e := by
      simp [q,Metric.mem_ball,Prod.dist_eq,abs_of_pos he,he]
    have E := B H
    change a*(p.1+e/2)+b*p.2=c at E
    exact (mul_ne_zero ha (half_pos he).ne') (by linarith [mul_add a p.1 (e/2)])
  · let q : Pt := (p.1,p.2+e/2)
    have H : q∈Metric.ball p e := by
      simp [q,Metric.mem_ball,Prod.dist_eq,abs_of_pos he,he]
    have E := B H
    change a*p.1+b*(p.2+e/2)=c at E
    exact (mul_ne_zero hb (half_pos he).ne') (by linarith [mul_add b p.2 (e/2)])

theorem rect_closed (r : Frame) : IsClosed {p : Pt | inside r p} := by
  have X : Continuous (projX r) := by unfold projX; fun_prop
  have Y : Continuous (projY r) := by unfold projY; fun_prop
  exact (isClosed_le continuous_const X).inter ((isClosed_le X continuous_const).inter
    ((isClosed_le continuous_const Y).inter (isClosed_le Y continuous_const)))

theorem flat_empty {r : Frame} (hv : valid r) (h : ¬solid r) :
    interior {p : Pt | inside r p} = ∅ := by
  have hn : r 0 ≠ 0 ∨ r 1 ≠ 0 := by
    by_contra! H
    have E := hv.1; simp [H.1,H.2] at E
  by_cases X : r 2 < r 3
  · have Y : r 4=r 5 := le_antisymm hv.2.2 (le_of_not_gt (fun y => h ⟨X,y⟩))
    apply subset_empty_iff.mp
    rw [←line_thin (-r 1) (r 0) (r 4) (by simpa using hn.symm)]
    apply interior_mono
    intro p hp; exact le_antisymm (hp.2.2.2.trans_eq Y.symm) hp.2.2.1
  · have E := le_antisymm hv.2.1 (le_of_not_gt X)
    apply subset_empty_iff.mp
    rw [←line_thin (r 0) (r 1) (r 2) hn]
    apply interior_mono
    intro p hp; exact le_antisymm (hp.2.1.trans_eq E.symm) hp.1

theorem union_closed {k} (R : Fin k → Frame) (I : Finset (Fin k)) :
    IsClosed (unionOf R I) := I.finite_toSet.isClosed_biUnion fun i _ => rect_closed (R i)

theorem discard {T : Finset Triangle} {k : ℕ} {R : Fin k → Frame}
    (F : feasible T R) (H : polygon T ⊆ closure (interior (polygon T))) :
    ∀ p ∈ polygon T, ∃ i, solid (R i) ∧ inside (R i) p := by
  classical
  let I := Finset.univ.filter (fun i => solid (R i))
  have closed := union_closed R I
  let J := Finset.univ.filter (fun i => ¬solid (R i))
  have thin (S : Finset (Fin k)) (hS : ∀ i ∈ S, ¬solid (R i)) :
      interior (unionOf R S)=∅ := by
    induction S using Finset.induction_on with
    | empty => simp [unionOf]
    | @insert a S ha ih =>
      have E : unionOf R (insert a S) = unionOf R S ∪ {p | inside (R a) p} := by
        ext p; simp [unionOf,or_comm]
      rw [E,interior_union_isClosed_of_interior_empty (union_closed R S)
        (flat_empty (F.1 a) (hS a (Finset.mem_insert_self ..)))]
      exact ih (fun j hj => hS j (Finset.mem_insert_of_mem hj))
  have sub : polygon T ⊆ unionOf R I ∪ unionOf R J := by
    intro p hp
    obtain ⟨i,hi⟩ := F.2 p hp
    by_cases h : solid (R i)
    · exact Or.inl (mem_iUnion₂.mpr ⟨i,by simp [I,h],hi⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨i,by simp [J,h],hi⟩)
  have hInt := interior_mono sub
  rw [interior_union_isClosed_of_interior_empty closed (thin J (by simp [J]))] at hInt
  intro p hp
  obtain ⟨i,hi,hp⟩ := mem_iUnion₂.mp (closed.closure_subset_iff.mpr (hInt.trans interior_subset) (H hp))
  exact ⟨i,(Finset.mem_filter.mp hi).2,hp⟩

theorem poly_bound (T : Finset Triangle) :
    0 ≤ radius T ∧ ∀ p ∈ polygon T, |p.1|≤radius T ∧ |p.2|≤radius T := by
  have nn (t : Triangle) : 0≤ size t := by unfold size; positivity
  refine ⟨Finset.sum_nonneg (fun t _ => nn t),?_⟩
  rintro _ ⟨t,ht,x,y,hb,rfl⟩
  have hs : size t ≤ radius T := Finset.single_le_sum (fun j _ => nn j) ht
  have axis (a b c : ℝ) (ha : |a|≤ size t) (hbb : |b|≤ size t) (hc : |c|≤ size t) :
      |xAt a b c x y| ≤ radius T := by
    apply le_trans _ hs
    have h0 : 0≤1-x-y := by linarith [hb.2.2]
    have e : xAt a b c x y = (1-x-y)*a+x*b+y*c := by unfold xAt; ring
    rw [e]
    calc
      _ ≤ |(1-x-y)*a| + |x*b| + |y*c| := (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)
      _ ≤ (1-x-y)*size t + x*size t + y*size t := by
        simp only [abs_mul,abs_of_nonneg h0,abs_of_nonneg hb.1,abs_of_nonneg hb.2.1]
        gcongr <;> first | exact hb.1 | exact hb.2.1
      _ = _ := by ring
  constructor <;> apply axis <;> unfold size <;> linarith [abs_nonneg t.1.1,abs_nonneg t.1.2,
    abs_nonneg t.2.1.1,abs_nonneg t.2.1.2,abs_nonneg t.2.2.1,abs_nonneg t.2.2.2]

theorem optimizer (T : Finset Triangle) (k : ℕ) :
    (∀ R : Fin (k+1) → Frame, finiteCover T R ↔ covers T R) ∧
    (∀ A : ℝ, (∃ R : Fin (k+1) → Frame, admissible T R ∧ total R ≤ A) ↔
      ∃ S : Fin (k+1) → Frame, feasible T S ∧ total S ≤ A) ∧
    ∃ R : Fin (k+1) → Frame, admissible T R ∧
      (∀ S : Fin (k+1) → Frame, feasible T S → total R ≤ total S) ∧
      (polygon T ⊆ closure (interior (polygon T)) →
        ∀ p ∈ polygon T, ∃ i, solid (R i) ∧ inside (R i) p) := by
  obtain ⟨d,H⟩ := poly_bound T
  obtain ⟨R,F,B,win⟩ := minimum T k d H
  have ad : admissible T R := ⟨F.1,B,(finite_exact T R).mpr F.2⟩
  refine ⟨finite_exact T,?_,R,ad,win,discard F⟩
  intro A
  constructor
  · rintro ⟨S,Sok,h⟩; exact ⟨S,⟨Sok.1,(finite_exact T S).mp Sok.2.2⟩,h⟩
  · rintro ⟨S,hS,hA⟩; exact ⟨R,ad,(win S hS).trans hA⟩
end
end OMA.S_mo_455284

theorem OMA.solution : type_of% @OMA.S_mo_455284.main := OMA.S_mo_455284.optimizer
