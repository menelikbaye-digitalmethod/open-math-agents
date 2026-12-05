import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R1_H3_R3

/-! Opposite transversals of rainbow triangles. Normalize the first three colors to 0, infinity, 1 on each real projective line. Cyclic relabeling permutes the three possible intervals of the fourth-point value. The identification of a four-point line with the line through two of its vertices uses the affine-span lemma as in the proof of the vertical-line step under #48920. -/

namespace OMA.Erdos101OppositeTransversals
open EuclideanGeometry

/-- The affine linear form that cuts out the line through its first two arguments. -/
def bracket (a b p : ℝ²) : ℝ :=
  (b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)

private theorem bracket_cycle (a b p : ℝ²) : bracket a b p = bracket b p a := by
  unfold bracket
  ring

/-- The directed value if the fourth point is on the opposite transversal. -/
noncomputable def rowValue (a b c d : ℝ) := (c-a)*(d-b)/((b-c)*(d-a))

noncomputable def nextValue (r : ℝ) := -1-1/r

noncomputable def sector (r : ℝ) : ℕ := if 0<r then 0 else if r < -1 then 1 else 2

theorem value_ne {a b c d : ℝ} (ab : a≠b) (ac : a≠c) (ad : a≠d)
    (bc : b≠c) (bd : b≠d) (cd : c≠d) :
    rowValue a b c d≠0 ∧ rowValue a b c d≠-1 := by
  unfold rowValue
  have den := mul_ne_zero (sub_ne_zero.mpr bc) (sub_ne_zero.mpr ad.symm)
  refine ⟨div_ne_zero (mul_ne_zero (sub_ne_zero.mpr ac.symm) (sub_ne_zero.mpr bd.symm)) den,?_⟩
  intro h
  have bad := (div_eq_iff den).mp h
  exact (mul_ne_zero (sub_ne_zero.mpr ab) (sub_ne_zero.mpr cd)) (by nlinarith)

theorem cyclic_value {a b c d : ℝ} (ac : a≠c) (bd : b≠d) :
    rowValue b c a d = nextValue (rowValue a b c d) := by
  unfold rowValue nextValue
  field_simp [sub_ne_zero.mpr ac.symm,sub_ne_zero.mpr bd.symm]
  ring

theorem sector_next {r : ℝ} (rz : r≠0) (ro : r≠-1) :
    sector (nextValue r) = (sector r+1)%3 := by
  unfold sector nextValue
  by_cases pos : 0<r
  · have h : -1-1/r < -1 := by linarith [one_div_pos.mpr pos]
    rw [if_neg (by linarith),if_pos h,if_pos pos]
  have neg : r<0 := lt_of_le_of_ne (le_of_not_gt pos) rz
  by_cases low : r < -1
  · have inv : -1 < 1/r := (lt_div_iff_of_neg neg).mpr (by linarith)
    have inv' : 1/r < 0 := one_div_neg.mpr neg
    rw [if_neg (by linarith),if_neg (by linarith),if_neg pos,if_pos low]
  have inv : 1/r < -1 := (div_lt_iff_of_neg neg).mpr (by rcases lt_or_eq_of_le (le_of_not_gt low) with h|h <;> first | linarith | exact (ro h.symm).elim)
  rw [if_pos (by linarith),if_neg pos,if_neg low]

/-- The three cyclic labelings have different sectors, and the sector changes
by a known three-cycle every time the three colors rotate. -/
theorem row_sectors {a b c d : ℝ} (ab : a≠b) (ac : a≠c) (ad : a≠d)
    (bc : b≠c) (bd : b≠d) (cd : c≠d) :
    sector (rowValue b c a d) = (sector (rowValue a b c d)+1)%3 ∧
    sector (rowValue c a b d) = (sector (rowValue a b c d)+2)%3 := by
  have n₁ := value_ne ab ac ad bc bd cd
  have n₂ := value_ne bc ab.symm bd ac.symm cd ad
  have t₁ := (congrArg sector (cyclic_value ac bd)).trans (sector_next n₁.1 n₁.2)
  have t₂ := (congrArg sector (cyclic_value ab.symm cd)).trans (sector_next n₂.1 n₂.2)
  exact ⟨t₁,by omega⟩

/-- Any family retains one third of its elements at a single sector. -/
theorem dense_sector {ι : Type*} (A : Finset ι) (f : ι → ℝ) :
    ∃ i < 3, A.card ≤ 3*(A.filter (fun l => sector (f l)=i)).card := by
  classical
  let C (i : ℕ) := A.filter fun l=>sector (f l)=i
  have cover : A ⊆ (C 0 ∪ C 1) ∪ C 2 := by
    intro l hl
    rw [Finset.mem_union,Finset.mem_union]
    by_cases h : 0<f l
    · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hl,by simp [sector,h]⟩))
    by_cases k : f l < -1
    · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hl,by simp [sector,h,k]⟩))
    exact Or.inr (Finset.mem_filter.mpr ⟨hl,by simp [sector,h,k]⟩)
  have bound := Finset.card_le_card cover
  have outer := Finset.card_union_le (C 0∪C 1) (C 2)
  have inner := Finset.card_union_le (C 0) (C 1)
  by_cases h : A.card ≤ 3*(C 0).card
  · exact ⟨0,by decide,h⟩
  by_cases k : A.card ≤ 3*(C 1).card
  · exact ⟨1,by decide,k⟩
  exact ⟨2,by decide,show A.card≤3*(C 2).card by omega⟩

/-- The coordinate expression for the fourth-point value is independent of the affine
coordinate chosen on the supporting line. -/
theorem row_of_affine {a b t s : ℝ} (ab : a≠b) (ht : 1-t≠0) (hs : s≠0) :
    rowValue a b ((1-t)*a+t*b) ((1-s)*a+s*b) = t*(s-1)/((1-t)*s) := by
  unfold rowValue
  have u : b-((1-t)*a+t*b) = (1-t)*(b-a) := by ring
  have v : (1-s)*a+s*b-a = s*(b-a) := by ring
  rw [u,v]
  field_simp [ht,hs,sub_ne_zero.mpr ab.symm]
  ring

/-- Three side witnesses have cyclic affine coordinates t,j,k. If the fourth
point d on the first edge is on the opposite transversal, the triangle has
exactly the corresponding oriented row value. -/
theorem transversal_fourth {x y z p q w d : ℝ²} {t j k s : ℝ}
    (tri : bracket x y z≠0) (xy : x 0≠y 0)
    (ht : 1-t≠0) (hj : 1-j≠0) (hk : 1-k≠0) (hs : s≠0)
    (hp : p=(1-k) • z+k • x) (hq : q=(1-j) • y+j • z)
    (hw : w=(1-t) • x+t • y) (hd : d=(1-s) • x+s • y)
    (hit : bracket p q d=0) :
    (t/(1-t))*(j/(1-j))*(k/(1-k)) = rowValue (x 0) (y 0) (w 0) (d 0) := by
  have det : bracket p q d = -((1-s)*(1-k)*(1-j)+s*j*k)*bracket x y z := by
    rw [hp,hq,hd]
    simp only [bracket,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  rw [det] at hit
  have scalar := neg_eq_zero.mp ((mul_eq_zero.mp hit).resolve_right tri)
  rw [hw,hd]
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  rw [row_of_affine xy ht hs]
  field_simp [ht,hj,hk,hs]
  linear_combination t*scalar

/-- Convert the affine description of a side in the opposite direction. -/
theorem invert_affine {x y z : ℝ²} {t : ℝ} (h : z=(1-t) • x+t • y) (ht : t≠0) :
    y=(1-((t-1)/t)) • z+((t-1)/t) • x ∧
    y=(1-1/t) • x+(1/t) • z := by
  rw [h]
  constructor <;> ext i
  all_goals simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  all_goals field_simp; ring

theorem rotate_last {x y z : ℝ²} {t : ℝ} (h : z=(1-t) • x+t • y) (ht : 1-t≠0) :
    x=(1-1/(1-t)) • y+(1/(1-t)) • z := by
  rw [h]
  ext i
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  field_simp
  ring

noncomputable def hitCount (p q r : Prop) : ℕ := by
  classical
  exact (if p then 1 else 0)+(if q then 1 else 0)+(if r then 1 else 0)

theorem distinct_hits {a b c r : ℝ} {i : ℕ}
    (ha : sector a=i) (hb : sector b=(i+1)%3) (hc : sector c=(i+2)%3)
    (P Q R : Prop) (pa : P → r=a) (qb : Q → r=b) (rc : R → r=c) :
    hitCount P Q R ≤ 1 := by
  classical
  have hPQ : P → Q → False := fun p q => by
    have := congrArg sector ((pa p).symm.trans (qb q))
    omega
  have hPR : P → R → False := fun p q => by
    have := congrArg sector ((pa p).symm.trans (rc q))
    omega
  have hQR : Q → R → False := fun p q => by
    have := congrArg sector ((qb p).symm.trans (rc q))
    omega
  unfold hitCount
  split_ifs <;> simp_all

/-- Within one of the three dense color classes at most one of the three opposite
transversals of a genuine triangle goes through the fourth point on its side. -/
theorem one_fourth_hit {x y z w p q d e f : ℝ²} {t j k s b c : ℝ} {i : ℕ}
    (tri : bracket x y z≠0)
    (xy : x 0≠y 0) (yz : y 0≠z 0) (zx : z 0≠x 0)
    (ht : 1-t≠0) (hj : 1-j≠0) (hk : 1-k≠0) (hs : s≠0) (hb : b≠0) (hc : c≠0)
    (hw : w=(1-t) • x+t • y) (hq : q=(1-j) • y+j • z) (hp : p=(1-k) • z+k • x)
    (hd : d=(1-s) • x+s • y) (he : e=(1-b) • y+b • z) (hf : f=(1-c) • z+c • x)
    (ha : sector (rowValue (x 0) (y 0) (w 0) (d 0))=i)
    (hB : sector (rowValue (y 0) (z 0) (q 0) (e 0))=(i+1)%3)
    (hC : sector (rowValue (z 0) (x 0) (p 0) (f 0))=(i+2)%3) :
    hitCount (bracket p q d=0) (bracket w p e=0) (bracket q w f=0)≤1 := by
  apply distinct_hits (r:=(t/(1-t))*(j/(1-j))*(k/(1-k))) ha hB hC
  · exact transversal_fourth tri xy ht hj hk hs hp hq hw hd
  · intro hit
    have tri' : bracket y z x≠0 := by rwa [←bracket_cycle x y z]
    have v := transversal_fourth tri' yz hj hk ht hb hw hp hq he hit
    convert v using 1
    ring
  · intro hit
    have tri' : bracket z x y≠0 := by rwa [bracket_cycle z x y]
    have v := transversal_fourth tri' zx hk ht hj hc hq hw hp hf hit
    convert v using 1
    ring

open Finset Nat EuclideanGeometry
open scoped Classical

abbrev PlaneLine := AffineSubspace ℝ ℝ²

structure Frame where
  S : Finset ℝ²
  V : Fin 4 → Finset ℝ²
  incl : ∀ i, V i ⊆ S
  disj : ∀ i j, i≠j → Disjoint (V i) (V j)
  noFive : NonCollinearFor 5 (S : Set ℝ²)

structure Good (C : Frame) (L : PlaneLine) : Prop where
  four : L ∈ linesWithPointsFor 4 (C.S : Set ℝ²)
  unique : ∀ i, ((C.V i).filter fun p=>p∈L).card=1
  axes : ∀ p∈C.S, ∀ q∈C.S, p∈L → q∈L → p≠q → p 0≠q 0 ∧ p 1≠q 1

noncomputable def pick (C : Frame) (L : PlaneLine) (i : Fin 4) : ℝ² :=
  if h : ∃ p, p∈C.V i ∧ p∈L then Classical.choose h else 0

theorem picked {C : Frame} {L : PlaneLine} (g : Good C L) (i : Fin 4) :
    pick C L i∈C.V i ∧ pick C L i∈L := by
  obtain ⟨p,hp⟩ := card_pos.mp (show 0<((C.V i).filter fun p=>p∈L).card by rw [g.unique]; decide)
  have ex : ∃ p, p∈C.V i ∧ p∈L := ⟨p,mem_filter.mp hp⟩
  simpa only [pick,dif_pos ex] using Classical.choose_spec ex

theorem pick_eq {C : Frame} {L : PlaneLine} (g : Good C L) {i : Fin 4} {x : ℝ²}
    (hx : x∈C.V i) (hl : x∈L) : pick C L i=x := by
  obtain ⟨p,hh⟩ := card_eq_one.mp (g.unique i)
  have hx' := mem_filter.mpr ⟨hx,hl⟩
  have hc := mem_filter.mpr (picked g i)
  rw [hh,mem_singleton] at hx' hc
  exact hc.trans hx'.symm

theorem first_ne {C : Frame} {L : PlaneLine} (g : Good C L) {i j : Fin 4} (ij : i≠j) :
    (pick C L i) 0 ≠ (pick C L j) 0 := by
  have a := picked g i
  have b := picked g j
  apply (g.axes _ (C.incl i a.1) _ (C.incl j b.1) a.2 b.2 ?_).1
  intro h
  exact (disjoint_left.mp (C.disj i j ij)) a.1 (h ▸ b.1)

noncomputable def value (C : Frame) (L : PlaneLine) (i j k : Fin 4) : ℝ :=
  rowValue ((pick C L i) 0) ((pick C L j) 0) ((pick C L k) 0) ((pick C L 3) 0)

noncomputable def color (C : Frame) (L : PlaneLine) := sector (value C L 0 1 2)

theorem rotations {C : Frame} {L : PlaneLine} (g : Good C L) :
    sector (value C L 1 2 0) = (color C L+1)%3 ∧
    sector (value C L 2 0 1) = (color C L+2)%3 := by
  apply row_sectors <;> apply first_ne g <;> decide

/-- The three rows are in cyclic order xy, yz, zx. Their point labels and affine
coefficients retain exactly the data used by the original triangle condition. -/
structure Witness (C : Frame) (L M N : PlaneLine) where
  x : ℝ²
  y : ℝ²
  z : ℝ²
  w : ℝ²
  p : ℝ²
  q : ℝ²
  xy : pick C L 0=x ∧ pick C L 1=y ∧ pick C L 2=w
  yz : pick C M 0=q ∧ pick C M 1=y ∧ pick C M 2=z
  zx : pick C N 0=x ∧ pick C N 1=p ∧ pick C N 2=z
  t : ℝ
  u : ℝ
  v : ℝ
  onXY : w=(1-t) • x+t • y
  onXZ : z=(1-u) • x+u • p
  onQY : z=(1-v) • q+v • y

noncomputable def kind {C : Frame} {L M N : PlaneLine} (T : Witness C L M N) : ℕ :=
  if bracket T.x T.y T.z=0 then 0 else
    hitCount (bracket T.p T.q (pick C L 3)=0) (bracket T.w T.p (pick C M 3)=0)
      (bracket T.q T.w (pick C N 3)=0)

theorem line_parameter {C : Frame} {L : PlaneLine} (g : Good C L) {i j : Fin 4}
    (ij : i≠j) (id : i≠3) :
    ∃ s : ℝ, s≠0 ∧ pick C L 3=(1-s) • pick C L i+s • pick C L j := by
  have hi := (picked g i).2
  have hj := (picked g j).2
  have hd := (picked g 3).2
  have ne : pick C L i≠pick C L j := fun h=>first_ne g ij (congrArg (fun x : ℝ²=>x 0) h)
  have line_of_four {U : Finset ℝ²} {K : PlaneLine} {a b : ℝ²}
      (gf : K∈linesWithPointsFor 4 (U : Set ℝ²)) (ha : a∈K) (hb : b∈K) (ab : a≠b) :
      line[ℝ,a,b]=K := by
    obtain ⟨⟨_,_,_,_,_,rfl⟩,_⟩ := gf
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne ha hb ab
  have lineEq := line_of_four g.four hi hj ne
  have dd := (congrArg (fun K : PlaneLine => pick C L 3∈K) lineEq).mpr hd
  obtain ⟨s,h⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp dd
  rw [AffineMap.lineMap_apply_module] at h
  refine ⟨s,?_,h.symm⟩
  rintro rfl
  simp only [sub_zero,one_smul,zero_smul,add_zero] at h
  exact first_ne g id (congrArg (fun x : ℝ²=>x 0) h)

theorem affine_exponents {a b w : ℝ²} {t : ℝ} (h : w=(1-t) • a+t • b)
    (ha : w 0≠a 0) (hb : w 0≠b 0) : t≠0 ∧ 1-t≠0 := by
  constructor
  · rintro rfl
    simpa using ha (congrArg (fun z : ℝ²=>z 0) (by simpa using h : w=a))
  · intro eq
    have e : t=1 := by linarith
    rw [e] at h
    simpa using hb (congrArg (fun z : ℝ²=>z 0) (by simpa using h : w=b))

theorem kind_le_one {C : Frame} {L M N : PlaneLine} (gl : Good C L) (gm : Good C M) (gn : Good C N)
    {i : ℕ} (cl : color C L=i) (cm : color C M=i) (cn : color C N=i)
    (T : Witness C L M N) : kind T≤1 := by
  unfold kind
  split_ifs with flat
  · decide
  obtain ⟨a,b,c⟩ := T.xy
  obtain ⟨d,e,f⟩ := T.yz
  obtain ⟨g,h,j⟩ := T.zx
  have each {A : PlaneLine} (ga : Good C A) (m n : Fin 4) (neq : m≠n) := first_ne ga neq
  have xy : T.x 0≠T.y 0 := by rw [←a,←b];exact each gl 0 1 (by decide)
  have yz : T.y 0≠T.z 0 := by rw [←e,←f];exact each gm 1 2 (by decide)
  have zx : T.z 0≠T.x 0 := by rw [←j,←g];exact each gn 2 0 (by decide)
  have tw := affine_exponents T.onXY
    (by rw [←c,←a];exact each gl 2 0 (by decide)) (by rw [←c,←b];exact each gl 2 1 (by decide))
  have uz := affine_exponents T.onXZ zx
    (by rw [←j,←h];exact each gn 2 1 (by decide))
  have vz := affine_exponents T.onQY
    (by rw [←f,←d];exact each gm 2 0 (by decide)) yz.symm
  obtain ⟨s,hs,sd⟩ := line_parameter gl (i:=0) (j:=1) (by decide) (by decide)
  obtain ⟨b',hb,be⟩ := line_parameter gm (i:=1) (j:=2) (by decide) (by decide)
  obtain ⟨c',hc,cf⟩ := line_parameter gn (i:=2) (j:=0) (by decide) (by decide)
  rw [a,b] at sd
  rw [e,f] at be
  rw [j,g] at cf
  have q := rotate_last T.onQY vz.2
  have p := (invert_affine T.onXZ uz.1).1
  have jend := (affine_exponents q (by rw [←d,←e];exact each gm 0 1 (by decide))
    (by rw [←d,←f];exact each gm 0 2 (by decide))).2
  have kend := (affine_exponents p (by rw [←h,←j];exact each gn 1 2 (by decide))
    (by rw [←h,←g];exact each gn 1 0 (by decide))).2
  apply one_fourth_hit flat xy yz zx tw.2 jend kend hs hb hc T.onXY q p sd be cf
  · simpa only [color,value,a,b,c] using cl
  · have eq := (rotations gm).1
    rw [cm] at eq
    simpa only [value,d,e,f] using eq
  · have eq := (rotations gn).2
    rw [cn] at eq
    simpa only [value,g,h,j] using eq
end OMA.Erdos101OppositeTransversals

open OMA.Erdos101OppositeTransversals EuclideanGeometry Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R1_H3_R3.H1 := by
  intro S V col incl dis A P good
  let C : Frame := ⟨S,V,incl,dis,col⟩
  have gg {L} (hl : L∈A) : Good C L :=
    ⟨(good L hl).1,fun i=>(good L hl).2.1 i |>.2.2,(good L hl).2.2⟩
  have eqP {L} (hl : L∈A) (i : Fin 4) : pick C L i = P L i :=
    pick_eq (gg hl) ((good L hl).2.1 i).1 ((good L hl).2.1 i).2.1
  obtain ⟨i,_,mass⟩ := dense_sector A (fun L=>value C L 0 1 2)
  let B := A.filter fun L=>color C L=i
  refine ⟨B,Finset.filter_subset _ _,mass,?_⟩
  intro L l M m N n
  have hL : L∈A ∧ color C L=i := mem_filter.mp l
  have hM : M∈A ∧ color C M=i := mem_filter.mp m
  have hN : N∈A ∧ color C N=i := mem_filter.mp n
  dsimp only
  intro yz zx zz t u v wt zu zv
  let T : Witness C L M N := {
    x := P L 0, y := P L 1, w := P L 2, q := P M 0, z := P M 2, p := P N 1
    xy := ⟨eqP hL.1 0,eqP hL.1 1,eqP hL.1 2⟩
    yz := ⟨eqP hM.1 0,(eqP hM.1 1).trans yz,eqP hM.1 2⟩
    zx := ⟨(eqP hN.1 0).trans zx,eqP hN.1 1,(eqP hN.1 2).trans zz⟩
    t := t, u := u, v := v, onXY := wt, onXZ := zu, onQY := zv
  }
  have result := kind_le_one (gg hL.1) (gg hM.1) (gg hN.1) hL.2 hM.2 hN.2 T
  simpa only [kind,T,bracket,hitCount,eqP hL.1,eqP hM.1,eqP hN.1] using result
