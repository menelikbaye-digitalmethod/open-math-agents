import OMAStatements.S_mo_72189

open OMA.S_mo_72189 Set
noncomputable section
namespace SplineCounterexample

private def pt (x y:ℝ) : P := WithLp.toLp 2 ![x,y]
private def vx : Fin 13 → ℤ := ![-660,-165,96,660,96,-165,44,0,-1320,-1320,0,1320,1320]
private def vy : Fin 13 → ℤ := ![0,220,112,0,-112,-220,0,880,880,-880,-880,-880,880]
private def vertex (i:Fin 13) : P := pt (vx i) (vy i)
private def ids : Fin 18 → Fin 3 → Fin 13 := ![![0,1,5],![1,2,6],![2,4,6],![2,3,4],![4,5,6],![5,1,6],![7,0,1],![7,1,2],![7,2,3],![10,3,4],![10,4,5],![10,5,0],![0,7,8],![0,8,9],![0,9,10],![3,10,11],![3,11,12],![3,12,7]]
private def t (i:Fin 18) (a:Fin 3) : P := vertex (ids i a)
private def cuts : Fin 18 → Fin 18 → ℤ × ℤ × ℤ := ![![(0,0,0),(-2,-1,-110),(-28,13,-264),(-2,0,-69),(-2,1,-110),(-1,0,-165),(4,-9,2640),(-1,-1,55),(-2,0,-165),(-2,0,-165),(-1,1,55),(4,9,2640),(1,-1,660),(1,0,660),(1,1,660),(-2,0,-165),(-2,0,495),(-2,0,-165)],![(2,1,110),(0,0,0),(-28,13,1232),(-3,1,176),(0,1,0),(20,19,-880),(28,-13,7480),(-108,-261,39600),(-20,-19,4048),(-28,13,2688),(0,1,56),(108,261,33264),(28,-13,9460),(28,-13,12980),(108,261,33264),(-28,13,6336),(-28,13,9856),(-108,-261,55440)],![(28,-13,264),(28,-13,-1232),(0,0,0),(-1,0,96),(28,13,-1232),(1,0,-44),(28,-13,3124),(0,-1,112),(-28,-13,4144),(-28,13,4144),(0,1,112),(28,13,3124),(28,-13,5104),(28,-13,8624),(28,13,5104),(-28,13,7792),(-28,13,11312),(-28,-13,7792)],![(2,0,69),(3,-1,-176),(1,0,-96),(0,0,0),(3,1,-176),(1,0,-70),(1,0,-48),(0,-1,112),(-28,-141,18480),(-28,141,18480),(0,1,112),(1,0,-48),(1,0,-48),(1,0,282),(1,0,-48),(-1,1,660),(-1,0,660),(-1,-1,660)],![(2,-1,110),(0,-1,0),(-28,-13,1232),(-3,-1,176),(0,0,0),(20,-19,-880),(108,-261,33264),(0,-1,56),(-28,-13,2688),(-20,19,4048),(-108,261,39600),(28,13,7480),(108,-261,33264),(28,13,12980),(28,13,9460),(-108,261,55440),(-28,-13,9856),(-28,-13,6336)],![(1,0,165),(-20,-19,880),(-1,0,44),(-1,0,70),(-20,19,880),(0,0,0),(20,-19,7480),(-1,-1,55),(-20,-19,2464),(-20,19,2464),(-1,1,55),(20,19,7480),(20,-19,10340),(2,0,825),(20,19,10340),(-20,19,7040),(-1,0,352),(-20,-19,7040)],![(-4,9,-2640),(-28,13,-7480),(-28,13,-3124),(-1,0,48),(-108,261,-33264),(-20,19,-7480),(0,0,0),(-12,3,-2640),(-1,0,0),(-2,2,-177),(0,1,56),(0,1,0),(4,-3,2640),(1,0,660),(0,1,0),(-2,2,275),(-1,0,330),(-1,0,0)],![(1,1,-55),(108,261,-39600),(0,1,-112),(0,1,-112),(0,1,-56),(1,1,-55),(12,-3,2640),(0,0,0),(-48,-6,5280),(0,1,-56),(0,1,0),(0,1,-56),(2,-1,880),(2,0,825),(0,1,-56),(0,1,-56),(-1,0,378),(-2,-1,880)],![(2,0,165),(20,19,-4048),(28,13,-4144),(28,141,-18480),(28,13,-2688),(20,19,-2464),(1,0,0),(48,6,-5280),(0,0,0),(0,1,0),(0,1,56),(2,2,177),(1,0,0),(1,0,330),(1,1,226),(0,1,0),(-1,0,660),(-4,-3,2640)],![(2,0,165),(28,-13,-2688),(28,-13,-4144),(28,-141,-18480),(20,-19,-4048),(20,-19,-2464),(2,-2,177),(0,-1,56),(0,-1,0),(0,0,0),(48,-6,-5280),(1,0,0),(1,-1,226),(1,0,330),(1,0,0),(-4,3,2640),(-1,0,660),(0,-1,0)],![(1,-1,-55),(0,-1,-56),(0,-1,-112),(0,-1,-112),(108,-261,-39600),(1,-1,-55),(0,-1,-56),(0,-1,0),(0,-1,-56),(-48,6,5280),(0,0,0),(12,3,2640),(0,-1,-56),(2,0,825),(2,1,880),(-2,1,880),(-1,0,378),(0,-1,-56)],![(-4,-9,-2640),(-108,-261,-33264),(-28,-13,-3124),(-1,0,48),(-28,-13,-7480),(-20,-19,-7480),(0,-1,0),(0,-1,56),(-2,-2,-177),(-1,0,0),(-12,-3,-2640),(0,0,0),(0,-1,0),(1,0,660),(4,3,2640),(-1,0,0),(-1,0,330),(-2,-2,275)],![(-1,1,-660),(-28,13,-9460),(-28,13,-5104),(-1,0,48),(-108,261,-33264),(-20,19,-10340),(-4,3,-2640),(-2,1,-880),(-1,0,0),(-1,1,-226),(0,1,56),(0,1,0),(0,0,0),(4,3,2640),(0,1,0),(-1,1,0),(-1,0,330),(-1,0,0)],![(-1,0,-660),(-28,13,-12980),(-28,13,-8624),(-1,0,-282),(-28,-13,-12980),(-2,0,-825),(-1,0,-660),(-2,0,-825),(-1,0,-330),(-1,0,-330),(-2,0,-825),(-1,0,-660),(-4,-3,-2640),(0,0,0),(-4,3,-2640),(-1,0,-330),(-1,0,0),(-1,0,-330)],![(-1,-1,-660),(-108,-261,-33264),(-28,-13,-5104),(-1,0,48),(-28,-13,-9460),(-20,-19,-10340),(0,-1,0),(0,-1,56),(-1,-1,-226),(-1,0,0),(-2,-1,-880),(-4,-3,-2640),(0,-1,0),(4,-3,2640),(0,0,0),(-1,0,0),(-1,0,330),(-1,-1,0)],![(2,0,165),(28,-13,-6336),(28,-13,-7792),(1,-1,-660),(108,-261,-55440),(20,-19,-7040),(2,-2,-275),(0,-1,56),(0,-1,0),(4,-3,-2640),(2,-1,-880),(1,0,0),(1,-1,0),(1,0,330),(1,0,0),(0,0,0),(-4,-3,2640),(0,-1,0)],![(2,0,-495),(28,-13,-9856),(28,-13,-11312),(1,0,-660),(28,13,-9856),(1,0,-352),(1,0,-330),(1,0,-378),(1,0,-660),(1,0,-660),(1,0,-378),(1,0,-330),(1,0,-330),(1,0,0),(1,0,-330),(4,3,-2640),(0,0,0),(4,-3,-2640)],![(2,0,165),(108,261,-55440),(28,13,-7792),(1,1,-660),(28,13,-6336),(20,19,-7040),(1,0,0),(2,1,-880),(4,3,-2640),(0,1,0),(0,1,56),(2,2,-275),(1,0,0),(1,0,330),(1,1,0),(0,1,0),(-4,3,2640),(0,0,0)]]
private def intEval (L:ℤ × ℤ × ℤ) (v:Fin 13) : ℤ :=
  L.1 * vx v + L.2.1 * vy v + L.2.2
private def af (L:ℤ × ℤ × ℤ) (x:P) : ℝ := L.1*x 0 + L.2.1*x 1 + L.2.2
private theorem af_v (L) (v:Fin 13) : af L (vertex v)=(intEval L v:ℤ) := by
  simp [intEval,af,vertex,pt]
private theorem af_mix (L) (a b:ℝ) (x y:P) (hab:a+b=1) :
    af L (a • x+b • y)=a*af L x+b*af L y := by
  simp [af]
  linear_combination -(L.2.2:ℝ)*hab
private theorem cut_cert : ∀ i j:Fin 18,i≠j → ∀ k:Fin 3,
    0 ≤ intEval (cuts i j) (ids i k) ∧ intEval (cuts i j) (ids j k) ≤ 0 ∧
    (intEval (cuts i j) (ids i k)=0 → ∃ l,ids i k=ids j l) := by decide +kernel

private theorem faceHull {u:Fin 3 → P} {S:Set P} (hS:Convex ℝ S) (L:ℤ × ℤ × ℤ)
    (hu:∀ k,0 ≤ af L (u k) ∧ (af L (u k)=0 → u k ∈ S)) :
    ∀ x∈tri u,0 ≤ af L x ∧ (af L x=0 → x∈S) := by
  apply convexHull_min (s:=Set.range u) (t:={x:P | 0≤af L x ∧ (af L x=0 → x∈S)})
  · rintro _ ⟨k,rfl⟩
    exact hu k
  · intro x hx y hy a b ha hb hsum
    change 0 ≤ af L (a • x+b • y) ∧ _
    rw [af_mix _ _ _ _ _ hsum]
    refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),?_⟩
    intro hz
    by_cases za:a=0
    · have zb:b=1 := by linarith
      simpa [za,zb] using hy.2 (by simpa [za,zb] using hz)
    by_cases zb:b=0
    · have za':a=1 := by linarith
      simpa [za',zb] using hx.2 (by simpa [za',zb] using hz)
    have zp := (add_eq_zero_iff_of_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1)).mp hz
    exact hS (hx.2 ((mul_eq_zero.mp zp.1).resolve_left za))
      (hy.2 ((mul_eq_zero.mp zp.2).resolve_left zb)) ha hb hsum

private def shared (i j:Fin 18) : Set P := t i '' {k | ∃ l,ids i k=ids j l}
private theorem intersect (i j:Fin 18) (hne:i≠j) :
    tri (t i) ∩ tri (t j)=convexHull ℝ (shared i j) := by
  let L := cuts i j
  have hc := cut_cert i j hne
  apply Set.Subset.antisymm
  · intro x hx
    have H := faceHull (u:=t i) (convex_convexHull ℝ (shared i j)) L (fun k => by
      change 0 ≤ af L (vertex _) ∧ _
      rw [af_v]
      refine ⟨by exact_mod_cast (hc k).1,fun hz => subset_convexHull _ _ ⟨k,?_,rfl⟩⟩
      change af L (vertex (ids i k))=0 at hz
      rw [af_v] at hz
      exact (hc k).2.2 (by exact_mod_cast hz)) x hx.1
    apply H.2
    apply le_antisymm _ H.1
    apply (convexHull_min (t:={y:P | af L y ≤ 0}) ?_ ?_ hx.2)
    · rintro _ ⟨k,rfl⟩
      change af L (vertex _) ≤ _
      rw [af_v]
      exact_mod_cast (hc k).2.1
    · intro p hp q hq a b ha hb hab
      change af L _ ≤ 0
      rw [af_mix _ _ _ _ _ hab]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hp) (mul_nonpos_of_nonneg_of_nonpos hb hq)
  · apply convexHull_min _ ((convex_convexHull ℝ _).inter (convex_convexHull ℝ _))
    rintro _ ⟨k,⟨l,hl⟩,rfl⟩
    exact ⟨subset_convexHull _ _ ⟨k,rfl⟩,subset_convexHull _ _ ⟨l,congrArg vertex hl.symm⟩⟩
private theorem share_cases : ∀ i j:Fin 18,i≠j →
    (∀ a b,ids i a≠ids j b) ∨
    (∃ a b,ids i a=ids j b ∧ ∀ k l,ids i k=ids j l → k=a) ∨
    ∃ a a' b b',a≠a' ∧ ids i a=ids j b ∧ ids i a'=ids j b' ∧
      ∀ k l,ids i k=ids j l → k=a ∨ k=a' := by decide +kernel

private theorem meets (i j:Fin 18) (hne:i≠j) :
    tri (t i) ∩ tri (t j)=∅ ∨
    (∃ a b,t i a=t j b ∧ tri (t i) ∩ tri (t j)={t i a}) ∨
    (∃ a a' b b',a≠a' ∧ t i a=t j b ∧ t i a'=t j b' ∧
      tri (t i) ∩ tri (t j)=segment ℝ (t i a) (t i a')) := by
  rw [intersect _ _ hne]
  rcases share_cases i j hne with h | ⟨a,b,hab,h⟩ | ⟨a,a',b,b',haa,hab,hab',h⟩
  · left
    have H : shared i j=∅ := by ext x; constructor <;> rintro ⟨k,⟨l,hl⟩,rfl⟩; exact (h _ _ hl).elim
    simp [H]
  · right; left
    refine ⟨a,b,congrArg vertex hab,?_⟩
    have H : shared i j={t i a} := by
      ext x
      constructor
      · rintro ⟨k,⟨l,hl⟩,rfl⟩
        rw [h k l hl]; rfl
      · rintro rfl; exact ⟨a,⟨b,hab⟩,rfl⟩
    simp [H]
  · right; right
    refine ⟨a,a',b,b',haa,congrArg vertex hab,congrArg vertex hab',?_⟩
    have H : shared i j={t i a,t i a'} := by
      ext x
      constructor
      · rintro ⟨k,⟨l,hl⟩,rfl⟩
        rcases h k l hl with rfl | rfl <;> simp
      · rintro (rfl | hx)
        · exact ⟨a,⟨b,hab⟩,rfl⟩
        · rcases hx with rfl; exact ⟨a',⟨b',hab'⟩,rfl⟩
    simp [H,convexHull_pair]

private def det (i:Fin 18) : ℤ :=
  (vx (ids i 0)-vx (ids i 2))*(vy (ids i 1)-vy (ids i 2)) -
  (vy (ids i 0)-vy (ids i 2))*(vx (ids i 1)-vx (ids i 2))
private theorem det_nonzero : ∀ i,det i≠0 := by decide +kernel
private theorem aff_ind (i:Fin 18) : AffineIndependent ℝ (t i) := by
  apply (affineIndependent_iff_eq_of_fintype_affineCombination_eq _ _).mpr
  intro w z hw hz h
  rw [affineCombination_eq_centerMass hw,affineCombination_eq_centerMass hz,
    Finset.centerMass_eq_of_sum_1 (t:=Finset.univ) (z:=t i) hw,Finset.centerMass_eq_of_sum_1 (t:=Finset.univ) (z:=t i) hz] at h
  let X := fun k:Fin 3 => (t i k) 0
  let Y := fun k:Fin 3 => (t i k) 1
  have D : (X 0-X 2)*(Y 1-Y 2)-(Y 0-Y 2)*(X 1-X 2)≠0 := by
    change ((vx (ids i 0):ℝ)-vx (ids i 2))*((vy (ids i 1):ℝ)-vy (ids i 2))-((vy (ids i 0):ℝ)-vy (ids i 2))*((vx (ids i 1):ℝ)-vx (ids i 2))≠0
    exact_mod_cast det_nonzero i
  have ex := congrArg (fun p:P => p 0) h
  have ey := congrArg (fun p:P => p 1) h
  simp only [Fin.sum_univ_succ,Fin.isValue,Fin.succ_zero_eq_one,Fin.succ_one_eq_two,
    Finset.univ_eq_empty,Finset.sum_empty,add_zero] at hw hz ex ey
  change w 0*X 0+(w 1*X 1+w 2*X 2)=z 0*X 0+(z 1*X 1+z 2*X 2) at ex
  change w 0*Y 0+(w 1*Y 1+w 2*Y 2)=z 0*Y 0+(z 1*Y 1+z 2*Y 2) at ey
  have w0 : w 0=z 0 := by
    apply sub_eq_zero.mp
    have hprod : ((X 0-X 2)*(Y 1-Y 2)-(Y 0-Y 2)*(X 1-X 2))*(w 0-z 0)=0 := by
      linear_combination (Y 1-Y 2)*(ex-X 2*(hw-hz))-(X 1-X 2)*(ey-Y 2*(hw-hz))
    exact (mul_eq_zero.mp hprod).resolve_left D
  have w1 : w 1=z 1 := by
    apply sub_eq_zero.mp
    have hprod : ((X 0-X 2)*(Y 1-Y 2)-(Y 0-Y 2)*(X 1-X 2))*(w 1-z 1)=0 := by
      linear_combination (X 0-X 2)*(ey-Y 2*(hw-hz))-(Y 0-Y 2)*(ex-X 2*(hw-hz))
    exact (mul_eq_zero.mp hprod).resolve_left D
  funext k
  fin_cases k
  · exact w0
  · exact w1
  · change w 2=z 2
    linarith
private def he : P ≃ₜ ℝ × ℝ :=
  (PiLp.homeomorph 2 (fun _:Fin 2 => ℝ)).trans Homeomorph.finTwoArrow
private def rect : Set P := he ⁻¹' (Icc (-1320) 1320 ×ˢ Icc (-880) 880)
private theorem inRect (p:P) : p∈rect ↔
    (-1320≤p 0 ∧ p 0≤1320) ∧ -880≤p 1 ∧ p 1≤880 := Iff.rfl
private theorem inRectInt (p:P) : p∈interior rect ↔
    (-1320<p 0 ∧ p 0<1320) ∧ -880<p 1 ∧ p 1<880 := by
  rw [rect,← he.preimage_interior,interior_prod_eq,interior_Icc,interior_Icc]
  rfl
private theorem rectConv : Convex ℝ rect := by
  intro x hx y hy a b ha hb hab
  rw [inRect] at hx hy ⊢
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  exact ⟨convex_Icc (-1320:ℝ) 1320 hx.1 hy.1 ha hb hab,convex_Icc (-880:ℝ) 880 hx.2 hy.2 ha hb hab⟩
private theorem disk : Nonempty (rect ≃ₜ Metric.closedBall (0:P) 1) := by
  have hc : IsCompact rect := he.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)
  have hn : (interior rect).Nonempty := ⟨0,(inRectInt _).mpr (by norm_num)⟩
  obtain ⟨h,_,hh,_⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall rectConv hn hc.isBounded
  rw [hc.isClosed.closure_eq] at hh
  exact ⟨(h.image rect).trans (Homeomorph.setCongr hh)⟩
private theorem vertex_in : ∀ i:Fin 13,
    (-1320≤vx i ∧ vx i≤1320) ∧ -880≤vy i ∧ vy i≤880 := by decide +kernel
private theorem domain_sub : dom t ⊆ rect := by
  intro p hp
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hp
  apply convexHull_min _ rectConv hi
  rintro _ ⟨k,rfl⟩
  rw [inRect]
  change ((-1320:ℝ)≤vx _ ∧ (vx _:ℝ)≤1320) ∧ (-880:ℝ)≤vy _ ∧ (vy _:ℝ)≤880
  exact_mod_cast vertex_in (ids i k)

private theorem interpolate {S:Set P} (hS:Convex ℝ S) (f:ℝ→P)
    (hf:∀ a b u v:ℝ,a+b=1 → f (a*u+b*v)=a • f u+b • f v)
    {l x r:ℝ} (hl:f l∈S) (hr:f r∈S) (hlx:l≤x) (hxr:x≤r) : f x∈S := by
  have hx : x∈segment ℝ l r := (segment_eq_Icc (hlx.trans hxr)).symm ▸ ⟨hlx,hxr⟩
  obtain ⟨a,b,ha,hb,hs,h⟩ := hx
  change a*l+b*r=x at h
  rw [← h,hf _ _ _ _ hs]
  exact hS hl hr ha hb hs

private theorem edgeGraph (i:Fin 18) (k l:Fin 3) (m b:ℝ)
    (hk:m*(vx (ids i k):ℝ)+b=vy (ids i k)) (hl:m*(vx (ids i l):ℝ)+b=vy (ids i l))
    (x:ℝ) (hx:(vx (ids i k):ℝ)≤x) (hy:x≤vx (ids i l)) :
    pt x (m*x+b) ∈ tri (t i) := by
  apply interpolate (convex_convexHull ℝ _) (fun z => pt z (m*z+b)) _ _ _ hx hy
  · intro a c u v h
    ext d
    fin_cases d <;> simp [pt] <;> linear_combination -b*h
  · rw [hk]; exact subset_convexHull _ _ ⟨k,rfl⟩
  · rw [hl]; exact subset_convexHull _ _ ⟨l,rfl⟩

private theorem vertical {i:Fin 18} (p:P) {v w:ℝ}
    (hv:pt (p 0) v∈tri (t i)) (hw:pt (p 0) w∈tri (t i)) (hy:v≤p 1) (hz:p 1≤w) :
    p∈dom t := by
  apply Set.mem_iUnion.mpr
  refine ⟨i,?_⟩
  have heq : p=pt (p 0) (p 1) := by ext k; fin_cases k <;> rfl
  have H := interpolate (convex_convexHull ℝ (range (t i))) (fun z => pt (p 0) z) (by
    intro a b u v h
    ext k
    fin_cases k <;> simp [pt] <;> linear_combination -(p 0)*h) hv hw hy hz
  exact heq.symm ▸ H

private theorem edge_14_9_10 (x:ℝ) (hl:(-1320)≤x) (hr:x≤(0)) :
    pt x ((0)*x+(-880))∈tri (t 14) :=
  edgeGraph 14 1 2 _ _ (by change (0)*((-1320:ℤ):ℝ)+(-880)=((-880:ℤ):ℝ); norm_num) (by change (0)*((0:ℤ):ℝ)+(-880)=((-880:ℤ):ℝ); norm_num) x (by change ((-1320:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((0:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_14_9_0 (x:ℝ) (hl:(-1320)≤x) (hr:x≤(-660)) :
    pt x ((4/3)*x+(880))∈tri (t 14) :=
  edgeGraph 14 1 0 _ _ (by change (4/3)*((-1320:ℤ):ℝ)+(880)=((-880:ℤ):ℝ); norm_num) (by change (4/3)*((-660:ℤ):ℝ)+(880)=((0:ℤ):ℝ); norm_num) x (by change ((-1320:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((-660:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_13_9_0 (x:ℝ) (hl:(-1320)≤x) (hr:x≤(-660)) :
    pt x ((4/3)*x+(880))∈tri (t 13) :=
  edgeGraph 13 2 0 _ _ (by change (4/3)*((-1320:ℤ):ℝ)+(880)=((-880:ℤ):ℝ); norm_num) (by change (4/3)*((-660:ℤ):ℝ)+(880)=((0:ℤ):ℝ); norm_num) x (by change ((-1320:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((-660:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_13_8_0 (x:ℝ) (hl:(-1320)≤x) (hr:x≤(-660)) :
    pt x ((-4/3)*x+(-880))∈tri (t 13) :=
  edgeGraph 13 1 0 _ _ (by change (-4/3)*((-1320:ℤ):ℝ)+(-880)=((880:ℤ):ℝ); norm_num) (by change (-4/3)*((-660:ℤ):ℝ)+(-880)=((0:ℤ):ℝ); norm_num) x (by change ((-1320:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((-660:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_12_8_0 (x:ℝ) (hl:(-1320)≤x) (hr:x≤(-660)) :
    pt x ((-4/3)*x+(-880))∈tri (t 12) :=
  edgeGraph 12 2 0 _ _ (by change (-4/3)*((-1320:ℤ):ℝ)+(-880)=((880:ℤ):ℝ); norm_num) (by change (-4/3)*((-660:ℤ):ℝ)+(-880)=((0:ℤ):ℝ); norm_num) x (by change ((-1320:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((-660:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_12_8_7 (x:ℝ) (hl:(-1320)≤x) (hr:x≤(0)) :
    pt x ((0)*x+(880))∈tri (t 12) :=
  edgeGraph 12 2 1 _ _ (by change (0)*((-1320:ℤ):ℝ)+(880)=((880:ℤ):ℝ); norm_num) (by change (0)*((0:ℤ):ℝ)+(880)=((880:ℤ):ℝ); norm_num) x (by change ((-1320:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((0:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_14_0_10 (x:ℝ) (hl:(-660)≤x) (hr:x≤(0)) :
    pt x ((-4/3)*x+(-880))∈tri (t 14) :=
  edgeGraph 14 0 2 _ _ (by change (-4/3)*((-660:ℤ):ℝ)+(-880)=((0:ℤ):ℝ); norm_num) (by change (-4/3)*((0:ℤ):ℝ)+(-880)=((-880:ℤ):ℝ); norm_num) x (by change ((-660:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((0:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_11_0_10 (x:ℝ) (hl:(-660)≤x) (hr:x≤(0)) :
    pt x ((-4/3)*x+(-880))∈tri (t 11) :=
  edgeGraph 11 2 0 _ _ (by change (-4/3)*((-660:ℤ):ℝ)+(-880)=((0:ℤ):ℝ); norm_num) (by change (-4/3)*((0:ℤ):ℝ)+(-880)=((-880:ℤ):ℝ); norm_num) x (by change ((-660:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((0:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_11_0_5 (x:ℝ) (hl:(-660)≤x) (hr:x≤(-165)) :
    pt x ((-4/9)*x+(-880/3))∈tri (t 11) :=
  edgeGraph 11 2 1 _ _ (by change (-4/9)*((-660:ℤ):ℝ)+(-880/3)=((0:ℤ):ℝ); norm_num) (by change (-4/9)*((-165:ℤ):ℝ)+(-880/3)=((-220:ℤ):ℝ); norm_num) x (by change ((-660:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((-165:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_0_0_5 (x:ℝ) (hl:(-660)≤x) (hr:x≤(-165)) :
    pt x ((-4/9)*x+(-880/3))∈tri (t 0) :=
  edgeGraph 0 0 2 _ _ (by change (-4/9)*((-660:ℤ):ℝ)+(-880/3)=((0:ℤ):ℝ); norm_num) (by change (-4/9)*((-165:ℤ):ℝ)+(-880/3)=((-220:ℤ):ℝ); norm_num) x (by change ((-660:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((-165:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_0_0_1 (x:ℝ) (hl:(-660)≤x) (hr:x≤(-165)) :
    pt x ((4/9)*x+(880/3))∈tri (t 0) :=
  edgeGraph 0 0 1 _ _ (by change (4/9)*((-660:ℤ):ℝ)+(880/3)=((0:ℤ):ℝ); norm_num) (by change (4/9)*((-165:ℤ):ℝ)+(880/3)=((220:ℤ):ℝ); norm_num) x (by change ((-660:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((-165:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_6_0_1 (x:ℝ) (hl:(-660)≤x) (hr:x≤(-165)) :
    pt x ((4/9)*x+(880/3))∈tri (t 6) :=
  edgeGraph 6 1 2 _ _ (by change (4/9)*((-660:ℤ):ℝ)+(880/3)=((0:ℤ):ℝ); norm_num) (by change (4/9)*((-165:ℤ):ℝ)+(880/3)=((220:ℤ):ℝ); norm_num) x (by change ((-660:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((-165:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_6_0_7 (x:ℝ) (hl:(-660)≤x) (hr:x≤(0)) :
    pt x ((4/3)*x+(880))∈tri (t 6) :=
  edgeGraph 6 1 0 _ _ (by change (4/3)*((-660:ℤ):ℝ)+(880)=((0:ℤ):ℝ); norm_num) (by change (4/3)*((0:ℤ):ℝ)+(880)=((880:ℤ):ℝ); norm_num) x (by change ((-660:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((0:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_12_0_7 (x:ℝ) (hl:(-660)≤x) (hr:x≤(0)) :
    pt x ((4/3)*x+(880))∈tri (t 12) :=
  edgeGraph 12 0 1 _ _ (by change (4/3)*((-660:ℤ):ℝ)+(880)=((0:ℤ):ℝ); norm_num) (by change (4/3)*((0:ℤ):ℝ)+(880)=((880:ℤ):ℝ); norm_num) x (by change ((-660:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((0:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_11_5_10 (x:ℝ) (hl:(-165)≤x) (hr:x≤(0)) :
    pt x ((-4)*x+(-880))∈tri (t 11) :=
  edgeGraph 11 1 0 _ _ (by change (-4)*((-165:ℤ):ℝ)+(-880)=((-220:ℤ):ℝ); norm_num) (by change (-4)*((0:ℤ):ℝ)+(-880)=((-880:ℤ):ℝ); norm_num) x (by change ((-165:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((0:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_10_5_10 (x:ℝ) (hl:(-165)≤x) (hr:x≤(0)) :
    pt x ((-4)*x+(-880))∈tri (t 10) :=
  edgeGraph 10 2 0 _ _ (by change (-4)*((-165:ℤ):ℝ)+(-880)=((-220:ℤ):ℝ); norm_num) (by change (-4)*((0:ℤ):ℝ)+(-880)=((-880:ℤ):ℝ); norm_num) x (by change ((-165:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((0:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_10_5_4 (x:ℝ) (hl:(-165)≤x) (hr:x≤(96)) :
    pt x ((12/29)*x+(-4400/29))∈tri (t 10) :=
  edgeGraph 10 2 1 _ _ (by change (12/29)*((-165:ℤ):ℝ)+(-4400/29)=((-220:ℤ):ℝ); norm_num) (by change (12/29)*((96:ℤ):ℝ)+(-4400/29)=((-112:ℤ):ℝ); norm_num) x (by change ((-165:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((96:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_4_5_4 (x:ℝ) (hl:(-165)≤x) (hr:x≤(96)) :
    pt x ((12/29)*x+(-4400/29))∈tri (t 4) :=
  edgeGraph 4 1 0 _ _ (by change (12/29)*((-165:ℤ):ℝ)+(-4400/29)=((-220:ℤ):ℝ); norm_num) (by change (12/29)*((96:ℤ):ℝ)+(-4400/29)=((-112:ℤ):ℝ); norm_num) x (by change ((-165:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((96:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_4_5_6 (x:ℝ) (hl:(-165)≤x) (hr:x≤(44)) :
    pt x ((20/19)*x+(-880/19))∈tri (t 4) :=
  edgeGraph 4 1 2 _ _ (by change (20/19)*((-165:ℤ):ℝ)+(-880/19)=((-220:ℤ):ℝ); norm_num) (by change (20/19)*((44:ℤ):ℝ)+(-880/19)=((0:ℤ):ℝ); norm_num) x (by change ((-165:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((44:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_5_5_6 (x:ℝ) (hl:(-165)≤x) (hr:x≤(44)) :
    pt x ((20/19)*x+(-880/19))∈tri (t 5) :=
  edgeGraph 5 0 2 _ _ (by change (20/19)*((-165:ℤ):ℝ)+(-880/19)=((-220:ℤ):ℝ); norm_num) (by change (20/19)*((44:ℤ):ℝ)+(-880/19)=((0:ℤ):ℝ); norm_num) x (by change ((-165:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((44:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_5_1_6 (x:ℝ) (hl:(-165)≤x) (hr:x≤(44)) :
    pt x ((-20/19)*x+(880/19))∈tri (t 5) :=
  edgeGraph 5 1 2 _ _ (by change (-20/19)*((-165:ℤ):ℝ)+(880/19)=((220:ℤ):ℝ); norm_num) (by change (-20/19)*((44:ℤ):ℝ)+(880/19)=((0:ℤ):ℝ); norm_num) x (by change ((-165:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((44:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_1_1_6 (x:ℝ) (hl:(-165)≤x) (hr:x≤(44)) :
    pt x ((-20/19)*x+(880/19))∈tri (t 1) :=
  edgeGraph 1 0 2 _ _ (by change (-20/19)*((-165:ℤ):ℝ)+(880/19)=((220:ℤ):ℝ); norm_num) (by change (-20/19)*((44:ℤ):ℝ)+(880/19)=((0:ℤ):ℝ); norm_num) x (by change ((-165:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((44:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_1_1_2 (x:ℝ) (hl:(-165)≤x) (hr:x≤(96)) :
    pt x ((-12/29)*x+(4400/29))∈tri (t 1) :=
  edgeGraph 1 0 1 _ _ (by change (-12/29)*((-165:ℤ):ℝ)+(4400/29)=((220:ℤ):ℝ); norm_num) (by change (-12/29)*((96:ℤ):ℝ)+(4400/29)=((112:ℤ):ℝ); norm_num) x (by change ((-165:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((96:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_7_1_2 (x:ℝ) (hl:(-165)≤x) (hr:x≤(96)) :
    pt x ((-12/29)*x+(4400/29))∈tri (t 7) :=
  edgeGraph 7 1 2 _ _ (by change (-12/29)*((-165:ℤ):ℝ)+(4400/29)=((220:ℤ):ℝ); norm_num) (by change (-12/29)*((96:ℤ):ℝ)+(4400/29)=((112:ℤ):ℝ); norm_num) x (by change ((-165:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((96:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_7_1_7 (x:ℝ) (hl:(-165)≤x) (hr:x≤(0)) :
    pt x ((4)*x+(880))∈tri (t 7) :=
  edgeGraph 7 1 0 _ _ (by change (4)*((-165:ℤ):ℝ)+(880)=((220:ℤ):ℝ); norm_num) (by change (4)*((0:ℤ):ℝ)+(880)=((880:ℤ):ℝ); norm_num) x (by change ((-165:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((0:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_6_1_7 (x:ℝ) (hl:(-165)≤x) (hr:x≤(0)) :
    pt x ((4)*x+(880))∈tri (t 6) :=
  edgeGraph 6 2 0 _ _ (by change (4)*((-165:ℤ):ℝ)+(880)=((220:ℤ):ℝ); norm_num) (by change (4)*((0:ℤ):ℝ)+(880)=((880:ℤ):ℝ); norm_num) x (by change ((-165:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((0:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_15_10_11 (x:ℝ) (hl:(0)≤x) (hr:x≤(1320)) :
    pt x ((0)*x+(-880))∈tri (t 15) :=
  edgeGraph 15 1 2 _ _ (by change (0)*((0:ℤ):ℝ)+(-880)=((-880:ℤ):ℝ); norm_num) (by change (0)*((1320:ℤ):ℝ)+(-880)=((-880:ℤ):ℝ); norm_num) x (by change ((0:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((1320:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_15_10_3 (x:ℝ) (hl:(0)≤x) (hr:x≤(660)) :
    pt x ((4/3)*x+(-880))∈tri (t 15) :=
  edgeGraph 15 1 0 _ _ (by change (4/3)*((0:ℤ):ℝ)+(-880)=((-880:ℤ):ℝ); norm_num) (by change (4/3)*((660:ℤ):ℝ)+(-880)=((0:ℤ):ℝ); norm_num) x (by change ((0:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((660:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_9_10_3 (x:ℝ) (hl:(0)≤x) (hr:x≤(660)) :
    pt x ((4/3)*x+(-880))∈tri (t 9) :=
  edgeGraph 9 0 1 _ _ (by change (4/3)*((0:ℤ):ℝ)+(-880)=((-880:ℤ):ℝ); norm_num) (by change (4/3)*((660:ℤ):ℝ)+(-880)=((0:ℤ):ℝ); norm_num) x (by change ((0:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((660:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_9_10_4 (x:ℝ) (hl:(0)≤x) (hr:x≤(96)) :
    pt x ((8)*x+(-880))∈tri (t 9) :=
  edgeGraph 9 0 2 _ _ (by change (8)*((0:ℤ):ℝ)+(-880)=((-880:ℤ):ℝ); norm_num) (by change (8)*((96:ℤ):ℝ)+(-880)=((-112:ℤ):ℝ); norm_num) x (by change ((0:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((96:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_10_10_4 (x:ℝ) (hl:(0)≤x) (hr:x≤(96)) :
    pt x ((8)*x+(-880))∈tri (t 10) :=
  edgeGraph 10 0 1 _ _ (by change (8)*((0:ℤ):ℝ)+(-880)=((-880:ℤ):ℝ); norm_num) (by change (8)*((96:ℤ):ℝ)+(-880)=((-112:ℤ):ℝ); norm_num) x (by change ((0:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((96:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_7_7_2 (x:ℝ) (hl:(0)≤x) (hr:x≤(96)) :
    pt x ((-8)*x+(880))∈tri (t 7) :=
  edgeGraph 7 0 2 _ _ (by change (-8)*((0:ℤ):ℝ)+(880)=((880:ℤ):ℝ); norm_num) (by change (-8)*((96:ℤ):ℝ)+(880)=((112:ℤ):ℝ); norm_num) x (by change ((0:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((96:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_8_7_2 (x:ℝ) (hl:(0)≤x) (hr:x≤(96)) :
    pt x ((-8)*x+(880))∈tri (t 8) :=
  edgeGraph 8 0 1 _ _ (by change (-8)*((0:ℤ):ℝ)+(880)=((880:ℤ):ℝ); norm_num) (by change (-8)*((96:ℤ):ℝ)+(880)=((112:ℤ):ℝ); norm_num) x (by change ((0:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((96:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_8_7_3 (x:ℝ) (hl:(0)≤x) (hr:x≤(660)) :
    pt x ((-4/3)*x+(880))∈tri (t 8) :=
  edgeGraph 8 0 2 _ _ (by change (-4/3)*((0:ℤ):ℝ)+(880)=((880:ℤ):ℝ); norm_num) (by change (-4/3)*((660:ℤ):ℝ)+(880)=((0:ℤ):ℝ); norm_num) x (by change ((0:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((660:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_17_7_3 (x:ℝ) (hl:(0)≤x) (hr:x≤(660)) :
    pt x ((-4/3)*x+(880))∈tri (t 17) :=
  edgeGraph 17 2 0 _ _ (by change (-4/3)*((0:ℤ):ℝ)+(880)=((880:ℤ):ℝ); norm_num) (by change (-4/3)*((660:ℤ):ℝ)+(880)=((0:ℤ):ℝ); norm_num) x (by change ((0:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((660:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_17_7_12 (x:ℝ) (hl:(0)≤x) (hr:x≤(1320)) :
    pt x ((0)*x+(880))∈tri (t 17) :=
  edgeGraph 17 2 1 _ _ (by change (0)*((0:ℤ):ℝ)+(880)=((880:ℤ):ℝ); norm_num) (by change (0)*((1320:ℤ):ℝ)+(880)=((880:ℤ):ℝ); norm_num) x (by change ((0:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((1320:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_4_6_4 (x:ℝ) (hl:(44)≤x) (hr:x≤(96)) :
    pt x ((-28/13)*x+(1232/13))∈tri (t 4) :=
  edgeGraph 4 2 0 _ _ (by change (-28/13)*((44:ℤ):ℝ)+(1232/13)=((0:ℤ):ℝ); norm_num) (by change (-28/13)*((96:ℤ):ℝ)+(1232/13)=((-112:ℤ):ℝ); norm_num) x (by change ((44:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((96:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_2_6_4 (x:ℝ) (hl:(44)≤x) (hr:x≤(96)) :
    pt x ((-28/13)*x+(1232/13))∈tri (t 2) :=
  edgeGraph 2 2 1 _ _ (by change (-28/13)*((44:ℤ):ℝ)+(1232/13)=((0:ℤ):ℝ); norm_num) (by change (-28/13)*((96:ℤ):ℝ)+(1232/13)=((-112:ℤ):ℝ); norm_num) x (by change ((44:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((96:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_2_6_2 (x:ℝ) (hl:(44)≤x) (hr:x≤(96)) :
    pt x ((28/13)*x+(-1232/13))∈tri (t 2) :=
  edgeGraph 2 2 0 _ _ (by change (28/13)*((44:ℤ):ℝ)+(-1232/13)=((0:ℤ):ℝ); norm_num) (by change (28/13)*((96:ℤ):ℝ)+(-1232/13)=((112:ℤ):ℝ); norm_num) x (by change ((44:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((96:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_1_6_2 (x:ℝ) (hl:(44)≤x) (hr:x≤(96)) :
    pt x ((28/13)*x+(-1232/13))∈tri (t 1) :=
  edgeGraph 1 2 1 _ _ (by change (28/13)*((44:ℤ):ℝ)+(-1232/13)=((0:ℤ):ℝ); norm_num) (by change (28/13)*((96:ℤ):ℝ)+(-1232/13)=((112:ℤ):ℝ); norm_num) x (by change ((44:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((96:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_9_4_3 (x:ℝ) (hl:(96)≤x) (hr:x≤(660)) :
    pt x ((28/141)*x+(-6160/47))∈tri (t 9) :=
  edgeGraph 9 2 1 _ _ (by change (28/141)*((96:ℤ):ℝ)+(-6160/47)=((-112:ℤ):ℝ); norm_num) (by change (28/141)*((660:ℤ):ℝ)+(-6160/47)=((0:ℤ):ℝ); norm_num) x (by change ((96:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((660:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_3_4_3 (x:ℝ) (hl:(96)≤x) (hr:x≤(660)) :
    pt x ((28/141)*x+(-6160/47))∈tri (t 3) :=
  edgeGraph 3 2 1 _ _ (by change (28/141)*((96:ℤ):ℝ)+(-6160/47)=((-112:ℤ):ℝ); norm_num) (by change (28/141)*((660:ℤ):ℝ)+(-6160/47)=((0:ℤ):ℝ); norm_num) x (by change ((96:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((660:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_3_2_3 (x:ℝ) (hl:(96)≤x) (hr:x≤(660)) :
    pt x ((-28/141)*x+(6160/47))∈tri (t 3) :=
  edgeGraph 3 0 1 _ _ (by change (-28/141)*((96:ℤ):ℝ)+(6160/47)=((112:ℤ):ℝ); norm_num) (by change (-28/141)*((660:ℤ):ℝ)+(6160/47)=((0:ℤ):ℝ); norm_num) x (by change ((96:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((660:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_8_2_3 (x:ℝ) (hl:(96)≤x) (hr:x≤(660)) :
    pt x ((-28/141)*x+(6160/47))∈tri (t 8) :=
  edgeGraph 8 1 2 _ _ (by change (-28/141)*((96:ℤ):ℝ)+(6160/47)=((112:ℤ):ℝ); norm_num) (by change (-28/141)*((660:ℤ):ℝ)+(6160/47)=((0:ℤ):ℝ); norm_num) x (by change ((96:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((660:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_15_3_11 (x:ℝ) (hl:(660)≤x) (hr:x≤(1320)) :
    pt x ((-4/3)*x+(880))∈tri (t 15) :=
  edgeGraph 15 0 2 _ _ (by change (-4/3)*((660:ℤ):ℝ)+(880)=((0:ℤ):ℝ); norm_num) (by change (-4/3)*((1320:ℤ):ℝ)+(880)=((-880:ℤ):ℝ); norm_num) x (by change ((660:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((1320:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_16_3_11 (x:ℝ) (hl:(660)≤x) (hr:x≤(1320)) :
    pt x ((-4/3)*x+(880))∈tri (t 16) :=
  edgeGraph 16 0 1 _ _ (by change (-4/3)*((660:ℤ):ℝ)+(880)=((0:ℤ):ℝ); norm_num) (by change (-4/3)*((1320:ℤ):ℝ)+(880)=((-880:ℤ):ℝ); norm_num) x (by change ((660:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((1320:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_16_3_12 (x:ℝ) (hl:(660)≤x) (hr:x≤(1320)) :
    pt x ((4/3)*x+(-880))∈tri (t 16) :=
  edgeGraph 16 0 2 _ _ (by change (4/3)*((660:ℤ):ℝ)+(-880)=((0:ℤ):ℝ); norm_num) (by change (4/3)*((1320:ℤ):ℝ)+(-880)=((880:ℤ):ℝ); norm_num) x (by change ((660:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((1320:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_17_3_12 (x:ℝ) (hl:(660)≤x) (hr:x≤(1320)) :
    pt x ((4/3)*x+(-880))∈tri (t 17) :=
  edgeGraph 17 0 1 _ _ (by change (4/3)*((660:ℤ):ℝ)+(-880)=((0:ℤ):ℝ); norm_num) (by change (4/3)*((1320:ℤ):ℝ)+(-880)=((880:ℤ):ℝ); norm_num) x (by change ((660:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((1320:ℤ):ℝ); norm_num at *; assumption)
private theorem strip_0 (p:P) (Xl:(-1320)≤p 0) (Xr:p 0≤(-660)) (Yl:-880≤p 1) (Yr:p 1≤880) : p∈dom t := by
  by_cases up0:p 1≤(4/3)*p 0+(880)
  · exact vertical p (edge_14_9_10 _ (by linarith) (by linarith)) (edge_14_9_0 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up1:p 1≤(-4/3)*p 0+(-880)
  · exact vertical p (edge_13_9_0 _ (by linarith) (by linarith)) (edge_13_8_0 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  exact vertical p (edge_12_8_0 _ (by linarith) (by linarith)) (edge_12_8_7 _ (by linarith) (by linarith)) (by linarith) (by linarith)
private theorem strip_1 (p:P) (Xl:(-660)≤p 0) (Xr:p 0≤(-165)) (Yl:-880≤p 1) (Yr:p 1≤880) : p∈dom t := by
  by_cases up0:p 1≤(-4/3)*p 0+(-880)
  · exact vertical p (edge_14_9_10 _ (by linarith) (by linarith)) (edge_14_0_10 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up1:p 1≤(-4/9)*p 0+(-880/3)
  · exact vertical p (edge_11_0_10 _ (by linarith) (by linarith)) (edge_11_0_5 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up2:p 1≤(4/9)*p 0+(880/3)
  · exact vertical p (edge_0_0_5 _ (by linarith) (by linarith)) (edge_0_0_1 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up3:p 1≤(4/3)*p 0+(880)
  · exact vertical p (edge_6_0_1 _ (by linarith) (by linarith)) (edge_6_0_7 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  exact vertical p (edge_12_0_7 _ (by linarith) (by linarith)) (edge_12_8_7 _ (by linarith) (by linarith)) (by linarith) (by linarith)
private theorem strip_2 (p:P) (Xl:(-165)≤p 0) (Xr:p 0≤(0)) (Yl:-880≤p 1) (Yr:p 1≤880) : p∈dom t := by
  by_cases up0:p 1≤(-4/3)*p 0+(-880)
  · exact vertical p (edge_14_9_10 _ (by linarith) (by linarith)) (edge_14_0_10 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up1:p 1≤(-4)*p 0+(-880)
  · exact vertical p (edge_11_0_10 _ (by linarith) (by linarith)) (edge_11_5_10 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up2:p 1≤(12/29)*p 0+(-4400/29)
  · exact vertical p (edge_10_5_10 _ (by linarith) (by linarith)) (edge_10_5_4 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up3:p 1≤(20/19)*p 0+(-880/19)
  · exact vertical p (edge_4_5_4 _ (by linarith) (by linarith)) (edge_4_5_6 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up4:p 1≤(-20/19)*p 0+(880/19)
  · exact vertical p (edge_5_5_6 _ (by linarith) (by linarith)) (edge_5_1_6 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up5:p 1≤(-12/29)*p 0+(4400/29)
  · exact vertical p (edge_1_1_6 _ (by linarith) (by linarith)) (edge_1_1_2 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up6:p 1≤(4)*p 0+(880)
  · exact vertical p (edge_7_1_2 _ (by linarith) (by linarith)) (edge_7_1_7 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up7:p 1≤(4/3)*p 0+(880)
  · exact vertical p (edge_6_1_7 _ (by linarith) (by linarith)) (edge_6_0_7 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  exact vertical p (edge_12_0_7 _ (by linarith) (by linarith)) (edge_12_8_7 _ (by linarith) (by linarith)) (by linarith) (by linarith)
private theorem strip_3 (p:P) (Xl:(0)≤p 0) (Xr:p 0≤(44)) (Yl:-880≤p 1) (Yr:p 1≤880) : p∈dom t := by
  by_cases up0:p 1≤(4/3)*p 0+(-880)
  · exact vertical p (edge_15_10_11 _ (by linarith) (by linarith)) (edge_15_10_3 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up1:p 1≤(8)*p 0+(-880)
  · exact vertical p (edge_9_10_3 _ (by linarith) (by linarith)) (edge_9_10_4 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up2:p 1≤(12/29)*p 0+(-4400/29)
  · exact vertical p (edge_10_10_4 _ (by linarith) (by linarith)) (edge_10_5_4 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up3:p 1≤(20/19)*p 0+(-880/19)
  · exact vertical p (edge_4_5_4 _ (by linarith) (by linarith)) (edge_4_5_6 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up4:p 1≤(-20/19)*p 0+(880/19)
  · exact vertical p (edge_5_5_6 _ (by linarith) (by linarith)) (edge_5_1_6 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up5:p 1≤(-12/29)*p 0+(4400/29)
  · exact vertical p (edge_1_1_6 _ (by linarith) (by linarith)) (edge_1_1_2 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up6:p 1≤(-8)*p 0+(880)
  · exact vertical p (edge_7_1_2 _ (by linarith) (by linarith)) (edge_7_7_2 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up7:p 1≤(-4/3)*p 0+(880)
  · exact vertical p (edge_8_7_2 _ (by linarith) (by linarith)) (edge_8_7_3 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  exact vertical p (edge_17_7_3 _ (by linarith) (by linarith)) (edge_17_7_12 _ (by linarith) (by linarith)) (by linarith) (by linarith)
private theorem strip_4 (p:P) (Xl:(44)≤p 0) (Xr:p 0≤(96)) (Yl:-880≤p 1) (Yr:p 1≤880) : p∈dom t := by
  by_cases up0:p 1≤(4/3)*p 0+(-880)
  · exact vertical p (edge_15_10_11 _ (by linarith) (by linarith)) (edge_15_10_3 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up1:p 1≤(8)*p 0+(-880)
  · exact vertical p (edge_9_10_3 _ (by linarith) (by linarith)) (edge_9_10_4 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up2:p 1≤(12/29)*p 0+(-4400/29)
  · exact vertical p (edge_10_10_4 _ (by linarith) (by linarith)) (edge_10_5_4 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up3:p 1≤(-28/13)*p 0+(1232/13)
  · exact vertical p (edge_4_5_4 _ (by linarith) (by linarith)) (edge_4_6_4 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up4:p 1≤(28/13)*p 0+(-1232/13)
  · exact vertical p (edge_2_6_4 _ (by linarith) (by linarith)) (edge_2_6_2 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up5:p 1≤(-12/29)*p 0+(4400/29)
  · exact vertical p (edge_1_6_2 _ (by linarith) (by linarith)) (edge_1_1_2 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up6:p 1≤(-8)*p 0+(880)
  · exact vertical p (edge_7_1_2 _ (by linarith) (by linarith)) (edge_7_7_2 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up7:p 1≤(-4/3)*p 0+(880)
  · exact vertical p (edge_8_7_2 _ (by linarith) (by linarith)) (edge_8_7_3 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  exact vertical p (edge_17_7_3 _ (by linarith) (by linarith)) (edge_17_7_12 _ (by linarith) (by linarith)) (by linarith) (by linarith)
private theorem strip_5 (p:P) (Xl:(96)≤p 0) (Xr:p 0≤(660)) (Yl:-880≤p 1) (Yr:p 1≤880) : p∈dom t := by
  by_cases up0:p 1≤(4/3)*p 0+(-880)
  · exact vertical p (edge_15_10_11 _ (by linarith) (by linarith)) (edge_15_10_3 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up1:p 1≤(28/141)*p 0+(-6160/47)
  · exact vertical p (edge_9_10_3 _ (by linarith) (by linarith)) (edge_9_4_3 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up2:p 1≤(-28/141)*p 0+(6160/47)
  · exact vertical p (edge_3_4_3 _ (by linarith) (by linarith)) (edge_3_2_3 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up3:p 1≤(-4/3)*p 0+(880)
  · exact vertical p (edge_8_2_3 _ (by linarith) (by linarith)) (edge_8_7_3 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  exact vertical p (edge_17_7_3 _ (by linarith) (by linarith)) (edge_17_7_12 _ (by linarith) (by linarith)) (by linarith) (by linarith)
private theorem strip_6 (p:P) (Xl:(660)≤p 0) (Xr:p 0≤(1320)) (Yl:-880≤p 1) (Yr:p 1≤880) : p∈dom t := by
  by_cases up0:p 1≤(-4/3)*p 0+(880)
  · exact vertical p (edge_15_10_11 _ (by linarith) (by linarith)) (edge_15_3_11 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up1:p 1≤(4/3)*p 0+(-880)
  · exact vertical p (edge_16_3_11 _ (by linarith) (by linarith)) (edge_16_3_12 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  exact vertical p (edge_17_3_12 _ (by linarith) (by linarith)) (edge_17_7_12 _ (by linarith) (by linarith)) (by linarith) (by linarith)
private theorem domain_eq : dom t=rect := by
  apply Set.Subset.antisymm domain_sub
  intro p hp
  obtain ⟨⟨xl,xr⟩,yl,yr⟩ := (inRect _).mp hp
  by_cases hx0:p 0≤(-660)
  · exact strip_0 p (by linarith) (by linarith) yl yr
  by_cases hx1:p 0≤(-165)
  · exact strip_1 p (by linarith) (by linarith) yl yr
  by_cases hx2:p 0≤(0)
  · exact strip_2 p (by linarith) (by linarith) yl yr
  by_cases hx3:p 0≤(44)
  · exact strip_3 p (by linarith) (by linarith) yl yr
  by_cases hx4:p 0≤(96)
  · exact strip_4 p (by linarith) (by linarith) yl yr
  by_cases hx5:p 0≤(660)
  · exact strip_5 p (by linarith) (by linarith) yl yr
  exact strip_6 p (by linarith) xr yl yr
private theorem injVertex : Function.Injective vertex := by
  have H : ∀ i j:Fin 13,vx i=vx j → vy i=vy j → i=j := by decide +kernel
  intro i j h
  apply H
  · have hh := congrArg (fun p:P => p 0) h
    change (vx i:ℝ)=vx j at hh
    exact_mod_cast hh
  · have hh := congrArg (fun p:P => p 1) h
    change (vy i:ℝ)=vy j at hh
    exact_mod_cast hh

private theorem vertices_eq : verts t=range vertex := by
  have H : ∀ v:Fin 13,∃ i k,ids i k=v := by decide +kernel
  ext p
  constructor
  · intro hp
    obtain ⟨i,k,rfl⟩ := Set.mem_iUnion.mp hp
    exact ⟨ids i k,rfl⟩
  · rintro ⟨v,rfl⟩
    obtain ⟨i,k,h⟩ := H v
    exact Set.mem_iUnion.mpr ⟨i,k,congrArg vertex h⟩
private theorem v_inside (v:Fin 13) : vertex v ∈ interior (dom t) ↔ v.val<7 := by
  have H : ∀ w:Fin 13,((-1320<vx w ∧ vx w<1320) ∧ -880<vy w ∧ vy w<880) ↔ w.val<7 := by decide +kernel
  rw [domain_eq,inRectInt]
  change ((-1320<(vx v:ℝ) ∧ (vx v:ℝ)<1320) ∧ -880<(vy v:ℝ) ∧ (vy v:ℝ)<880) ↔ _
  exact_mod_cast H v

private theorem cardI : (interiorVerts t).ncard=7 := by
  let f := Finset.univ.filter (fun v:Fin 13 => v.val<7)
  have he : interiorVerts t=vertex '' (f:Set (Fin 13)) := by
    ext x
    simp only [interiorVerts,vertices_eq,Set.mem_inter_iff]
    constructor
    · rintro ⟨⟨v,rfl⟩,h⟩
      exact ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(v_inside v).mp h⟩,rfl⟩
    · rintro ⟨v,h,rfl⟩
      exact ⟨⟨v,rfl⟩,(v_inside v).mpr (Finset.mem_filter.mp h).2⟩
  rw [he,Set.ncard_image_of_injective _ injVertex,Set.ncard_coe_finset]
  decide +kernel

private theorem cardB : (boundaryVerts t).ncard=6 := by
  let f := Finset.univ.filter (fun v:Fin 13 => ¬v.val<7)
  have he : boundaryVerts t=vertex '' (f:Set (Fin 13)) := by
    ext x
    simp only [boundaryVerts,vertices_eq,Set.mem_diff]
    constructor
    · rintro ⟨⟨v,rfl⟩,h⟩
      exact ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun hv => h ((v_inside _).mpr hv)⟩,rfl⟩
    · rintro ⟨v,h,rfl⟩
      exact ⟨⟨v,rfl⟩,fun hv => (Finset.mem_filter.mp h).2 ((v_inside _).mp hv)⟩
  rw [he,Set.ncard_image_of_injective _ injVertex,Set.ncard_coe_finset]
  decide +kernel

private def nbr (v w:Fin 13) : Prop := v≠w ∧ ∃ i a b,ids i a=v ∧ ids i b=w
private instance (v w:Fin 13) : Decidable (nbr v w) := inferInstanceAs (Decidable (_ ∧ ∃ i a b,ids i a=v ∧ ids i b=w))
private def cross (v w l:Fin 13) : ℤ :=
  (vx w-vx v)*(vy l-vy v) - (vy w-vy v)*(vx l-vx v)
private theorem nonflat : ∀ v:Fin 13,v.val<7 → ∃ w,nbr v w ∧
    ∀ l,nbr v l → l=w ∨ cross v w l≠0 := by decide +kernel
private theorem zeroCross {v w l:Fin 13} (h:vertex v∈openSegment ℝ (vertex w) (vertex l)) :
    cross v w l=0 := by
  obtain ⟨a,b,ha,hb,hs,h⟩ := h
  have ex := congrArg (fun p:P => p 0) h
  have ey := congrArg (fun p:P => p 1) h
  change a*(vx w:ℝ)+b*(vx l:ℝ)=vx v at ex
  change a*(vy w:ℝ)+b*(vy l:ℝ)=vy v at ey
  unfold cross
  apply Int.cast_injective (α:=ℝ)
  push_cast
  linear_combination ((vy l:ℝ)-vy w)*ex + ((vx w:ℝ)-vx l)*ey +
    ((vx l:ℝ)*(vy w:ℝ)-(vx w:ℝ)*(vy l:ℝ))*hs
private theorem noSing : singularVerts t=∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨⟨hv,hi⟩,_,hop⟩ := hp
  rw [vertices_eq] at hv
  obtain ⟨v,rfl⟩ := hv
  obtain ⟨w,⟨hne,i,a,b,ha,hb⟩,hw⟩ := nonflat v ((v_inside v).mp hi)
  have edge : IsEdge t (vertex v) (vertex w) :=
    ⟨fun h => hne (injVertex h),i,a,b,congrArg vertex ha,congrArg vertex hb⟩
  obtain ⟨p,⟨hn,j,c,d,hc,hd⟩,hs⟩ := hop _ edge
  subst p
  have hnbr : nbr v (ids j d) :=
    ⟨fun h => hn (congrArg vertex h),j,c,d,injVertex hc,rfl⟩
  rcases hw _ hnbr with hh | hh
  · change vertex v∈openSegment ℝ (vertex w) (vertex (ids j d)) at hs
    rw [hh,openSegment_same,Set.mem_singleton_iff] at hs
    exact hne (injVertex hs)
  · exact hh (zeroCross hs)
private def row0 : Array (Array ℤ) := #[#[-799622660811566592000,-3634648458234393600,-3504839584726022400,-5507043118536960,-10620726014321280,3982772255370480,-2781334908352,-8046004556304,6034503417228,22629387814605],#[-164284649334181376000,2447581333701504000,-1363019889094406400,4707151522993920,21085445670706560,4635121715693040,-123655169193920,-63721845716880,-73647293771220,12529809092645],#[-184584341644986286080,3546979496625438720,-1903955296954613760,-13809357467136000,39665735353221120,0,-32392319984640,-206592371631360,0,0],#[0,0,0,0,0,0,0,0,0,0],#[-176277765458995200000,3265293796756992000,-1922902606145664000,-13877222637358080,34519293278046720,-2374790435709120,17135544142080,-79840945753920,85668891487920,17408997461700],#[-163677162644835840000,2545287086537395200,-1367587133786016000,-675372401383680,15285364300103040,3982772255370480,-58924392246720,70457299426800,6034503417228,22629387814605],#[-3084258834558899712000,-14019358338904089600,10514518754178067200,-21241452028642560,31862178042963840,-11948316766111440,-10728006075072,24138013668912,-18103510251684,4525877562921],#[-389234311082878976000,5769283267038720000,1326935151418905600,-8391684752056320,-13112007425088000,-1507880853885120,-108074727867392,9536005400064,7450004218800,571166990108],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0]]
private def row1 : Array (Array ℤ) := #[#[-401190679495683248371200000,-1823593997707651128960000,-1802667509209366607808000,-2763021208647956256000,-5462628815785959417600,1696880033261869856400,-1395465256892907200,-4138355163474211680,2571030353427075540,10840019868503345520],#[-208309365776101319009280000,373293487304176158720000,-1689611394730532521248000,2520763636757215449600,-8189241999547130121600,-1324666711825239182400,-4816942911443819520,37392078921349829040,73669689783034679880,43881547999833085815],#[-208453477500659417383526400,393772771759536804096000,-1529159335398290294899200,1813200693370107148800,-15257687382022852166400,2109634635947189551200,2377660146873137280,115160435066334097440,-3196416115071499320,62085490561618356690],#[-243317179458351598279680000,1105987179356143628544000,-2646469322030772254016000,-1675738150539611558400,8019604006153855315200,2109634635947189551200,846332399262430080,-6075457580419587360,-3196416115071499320,62085490561618356690],#[-208233269454289375296000000,368105101726089087360000,-1673354453252526364320000,2638681490804648889600,-8478533801476833494400,5079157146855752360400,-5710259987560739520,35569712086071312240,-71871761550624218820,46547727256593709965],#[-208393331708294553300480000,373811846786677563264000,-1756864704982631340096000,2627314340331378297600,-4907443310007350112000,1696880033261869856400,-6520596733246115520,-2455974842932971360,2571030353427075540,10840019868503345520],#[-1314063897757992016796160000,-5973017717081781894528000,3551524047994573018368000,-9050026844063305900800,10762194084832039449600,-2981005463838420018000,-4570720628314800960,8153177336993969280,-4516674945209727300,729616721918494410],#[-499186435634792763137280000,1121061883836670776000000,1134514626442710825312000,4932672288881351414400,-2079060220933462166400,-644610583206085696200,-11056202600923640160,-277949227397521680,914916206850175530,0],#[-571795371727126255957248000,2599069871486937527078400,1299534935743468763539200,-3937984653768087162240,-3937984653768087162240,-738372122581516342920,1988881138266710688,2983321707400066032,1118745640275024762,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0]]
private def row2 : Array (Array ℤ) := #[#[33371652371814753887091801600000,151689328962794335850417280000,148615259192129087119970208000,229832316610294448258208000,450349270279179051878697600,-150240244711462777580108400,116076927580956792049600,341173689605438675665680,-227636734411307238757740,-917185702826138623322445],#[11522553561305020165920468480000,-71671567273071123337499520000,93924037869069223782334368000,-189126533948193394186233600,-167605461244672745460566400,-49481236282145612968623600,2968136676828446049501120,-1047947031969439296240,-986577940048758636540780,-1863380059293774788622765],#[12025424916663227541563999846400,-99238055167060333651556352000,101183585385113271038257459200,284652840326821265269555200,-355762587726299327103129600,-64251032472407604971347200,535957434023335905208320,525484103147535899727360,97350049200617583289920,-2236714877598996850838640],#[8967697966117006506195886080000,-40762263482350029573617664000,98423063076251057096848896000,61761005276287923596390400,-298251706291669869990451200,-64251032472407604971347200,-31192426907216123028480,225948262342174143932160,97350049200617583289920,-2236714877598996850838640],#[11791676497892036609799936000000,-90020858404004062692917760000,107505131486384631796917120000,227902809936646136618726400,-501283286263712886142809600,-119581107895467475823966400,-191176534420338274778880,567511290324620527354560,606600960254010973807920,-2082109406249531252952540],#[11494427329282250793191431680000,-73038175670363727068429184000,97168310758074081525775776000,-83423933209527461072121600,-173250104679063440172144000,-150240244711462777580108400,1601879709247523462877120,-1548521386025599179033840,-227636734411307238757740,-917185702826138623322445],#[116346045504556774958035944960000,528845661384348977081981568000,-347422714500136204263061728000,801281305127801480427244800,-1052796104545867285645641600,338876344275012131493906000,404687527842323980013760,-797572806474141883064880,513449006477291108324100,-107179602024743951087385],#[26464868071614173130486036480000,-170378088255990155199859200000,-60147427435486757114740992000,15849124488929316762777600,362368618996883924167142400,34174674679253839269739200,2840180573016121364789760,-300445696665137358054720,-191769494397298163826480,0],#[20209535618323550390552973312000,-91861525537834319957058969600,-34448072076687869983897113600,139184129602779272662210560,104388097202084454496657920,0,-70295014950898622556672,-79081891819760950376256,0,14827854716205178195548],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0]]
private def row3 : Array (Array ℤ) := #[#[255981541003382001372364800000,1163552459106281824419840000,1155598487217859976010720000,1762958271373154279424000,3501813597629878715184000,-1045895654159366430420000,890382965339976908800,2652889089113544481200,-1584690385089949137000,-6853785915514030017525],#[156311549181958666970073600000,-12966022667247739689600000,1252051272223077921154560000,-455450003522066865312000,9126251453740027134528000,1699619026368115686834000,-5450351187714615000000,-39382496773079510232000,-70320684784482677317500,-35932758446346273398250],#[154817544954800563941676032000,61078736082367835225856000,1081007807900495807521728000,-1506031660800920949696000,16313861592134184998304000,-1411021012273908703668000,-2281200517789755408000,-114388375784836138524000,-2721806556285073257000,-51466767713838189033750],#[169046334335831684302771200000,-207891260832146376925440000,2181362213569393995940800000,-534257435052942689088000,-6610188525967860593760000,-1411021012273908703668000,698738196435591312000,5007718580278682268000,-2721806556285073257000,-51466767713838189033750],#[155147802278925395459520000000,66380357085020772393600000,1210738648779978945026400000,-2258776816073623958112000,9829912403161740537648000,-4259163325468912498638000,8211215574039605400000,-34035626076517740402000,65106186848177054170500,-36246034509015646735875],#[156200251082185151915673600000,8218317059608386931200000,1319236152924489373173600000,-1245908472862353011712000,5485300454679932014128000,-1045895654159366430420000,2878850874112012800000,8663455322598554478000,-1584690385089949137000,-6853785915514030017525],#[809941594581013363717248000000,3681552702640969835078400000,-2055533592307874824585440000,5578110155516620962240000,-6228889673660226741168000,1533980292767070764616000,2817227351271020688000,-4718855813378959652400,2324212564798592067600,-277320817390741098975],#[379472635979622927815673600000,-295433241569954369481600000,-862437809044597563217440000,-3894347275240307597712000,315059925450475813608000,490021482411703160919000,1502521254011211033600,375630313502802758400,23476894593925172400,0],#[434668655758477171861589760000,-1317177744722658096550272000,-987883308541993572412704000,997861927820195527689600,1496792891730293291534400,561297334398859984325400,0,0,0,0],#[-40909991130209616175208448000,844543377498645485435174400,-139465878852987327870028800,-2277473105848446263197440,1919416767042376103261760,-158483953242031054397760,1654209612963960500448,-2588037620282325299088,1090577708546804604126,-60031800470466308484],#[0,107612560843354419652800000,0,978296007666858360480000,244574001916714590120000,0,2223400017424678092000,1111700008712339046000,138962501089042380750,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0]]
private def row4 : Array (Array ℤ) := #[#[-7438522426804159333996953600000,-33811465576382542427258880000,-33580332510918989891135040000,-51229493297549306707968000,-101758583366421181488288000,30392497244395706860440000,-25873481463408740761600,-77089835883652410218400,46049238249084404334000,199162955427290048744550],#[-4288648521657342053206195200000,3167549892503406105696000000,-37747983050127731909848320000,-7645977835564029369408000,-321890018495728003985664000,-64444541538716466082956000,189426648269207504937600,1309175011630025949427200,2295856060472190003114600,1130080142942992841663700],#[-4257987452646499513122306048000,1491459418510811302823424000,-32564590709703755263456896000,21027965696884690879104000,-548752526727105084576192000,34703489761331268117240000,43556028974632336377600,3787769031132409678555200,88636618870932676143600,1635170859010089986141700],#[-4391875089223246348948224000000,3675564059393583992194560000,-68931045948792850271729280000,19109000709986703804288000,208881957420584394762816000,34703489761331268117240000,-22114665592727297990400,-158243907136806359668800,88636618870932676143600,1635170859010089986141700],#[-4242702069856102518752486400000,34837269691619665670400000,-37337535920161771462808640000,63552036319249298812992000,-323054237191118853996576000,130325440597963116574068000,-349952246843014678262400,1123626712369301235295200,-2130734442634164148181400,1139651266788684730530450],#[-4270190108095919507583283200000,1706477316887707219215360000,-40542010105171472449231680000,30163498388565033203712000,-186142554205845212495520000,30392497244395706860440000,-131882121033075315302400,-332798838427361595088800,46049238249084404334000,199162955427290048744550],#[-23535949866060035392724736000000,-106981590300272888148748800000,59731387917652362549718080000,-162093318636777103255680000,181004205811067765302176000,-44575662625113703395312000,-81865312442816718816000,137124398341718004016800,-67538882765323793023200,8058616693589770758450],#[-11027028363172572137702515200000,8584942431503379913171200000,25061428098119482131142080000,113165150233453644309984000,-9155270774855003054256000,-14239447783022433029058000,-43661499969502250035200,-10915374992375562508800,-682210937023472656800,0],#[-12630959761452218994095608320000,38275635640764299982107904000,28706726730573224986580928000,-28996693667245681804627200,-43495040500868522706940800,-16310640187825696015102800,0,0,0,0],#[2526191952290443798819121664000,-30620508512611439985686323200,8612018019171967495974278400,75391403534838772692030720,-69592064801389636331105280,9786384112695417609061680,-52721261213173966917504,85672049471407696240944,-39540945909880475188128,3706963679051294548887],#[779688874163717221857753600000,0,2658030252830854165424160000,-48327822778742803007712000,0,3020488923671425187982000,-146447947814372130326400,-54917980430389548872400,0,1144124592299782268175],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0]]
private def row5 : Array (Array ℤ) := #[#[516206351232000,1564261670400,0,1185046720,0,-1999766340,0,0,0,0],#[382165308096000,105428294400,124429905600,-5120962080,-2827952400,-3343043730,0,0,0,0],#[376269244876800,373431168000,0,-8166449280,0,-3999532680,0,0,0,0],#[461290781952000,-1397850854400,0,1058977920,0,-3999532680,0,0,0,0],#[382165308096000,105428294400,-124429905600,-5120962080,2827952400,-3343043730,0,0,0,0],#[385046842752000,-25550553600,0,-3632566080,0,-1999766340,0,0,0,0],#[774309526848000,2346392505600,-1759794379200,1777570080,-2666355120,999883170,0,0,0,0],#[473189155296000,-391065417600,-1075429898400,-4443925200,444392520,611039715,0,0,0,0],#[542016668793600,-1642474753920,-1231856065440,1244299056,1866448584,699918219,0,0,0,0],#[542016668793600,-1642474753920,1231856065440,1244299056,-1866448584,699918219,0,0,0,0],#[473189155296000,-391065417600,1075429898400,-4443925200,-444392520,611039715,0,0,0,0],#[774309526848000,2346392505600,1759794379200,1777570080,2666355120,999883170,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0]]
private def row6 : Array (Array ℤ) := #[#[-20015242962227597999615500800000,-79164909310675184515559040000,-90477588792530172533620320000,-102047638667145201013984000,-274174511492515674344304000,80952855314547824137530000,-42499214669388185508800,-207707963251905813897200,76890857693687230693500,534490950066108843082275],#[-12747084668610567805988057600000,4706018321819363066918400000,-101802288211561003791684960000,12153242363750215439712000,-798273474119784315901248000,-152065994834012166081174000,500239782697117056048000,3362963353222767907158000,5945065751326993791318000,2987622047432864802744875],#[-12594680243606508072388780032000,-3173224761276486528116736000,-86887534962372334751328768000,134136773510576436289536000,-1423204498004559132006144000,111785632628034264707808000,8623450426996904576000,9862039697097469801920000,228129401990473303320000,4290167013505212717306000],#[-13527353768197867301691187200000,15641662631891653026109440000,-181618602077925840847219200000,45764615772489944698368000,550359400236138911658240000,111785632628034264707808000,-58196323424838062464000,-416938939572832508832000,228129401990473303320000,4290167013505212717306000],#[-12631066764909199415128320000000,-3204293294183027218972800000,-97877774480337311642582400000,191933051818349994664512000,-870635850655077314856048000,355876725231602695928808000,-861728470746820665352000,2980437958764709955148000,-5599086977436980345272500,2980973633213992546357500],#[-12734682592043077437509337600000,2632768798824459575280000000,-107600172376562108022780000000,87173763190754555226912000,-481720979177751256031088000,80952855314547824137530000,-279470325736333083352000,-836636653207165152342000,76890857693687230693500,534490950066108843082275],#[-62689891155585835012103232000000,-267233849021669313194611200000,155998309683221993845297440000,-378050980812318614280480000,432448964906265827327808000,-111683046972770149963086000,-177374843626102890768000,297102863073722342036400,-146334245991534884883600,17460336169444503309975],#[-31039042800041314165384857600000,24507442496770332401702400000,70543279091002986739511040000,312313134920736789071232000,-26548617620344562590848000,-40081408574433515192904000,-94599916600588208409600,-23649979150147052102400,-1478123696884190756400,0],#[-35553812661865505316713564160000,107738826248077288838525952000,80804119686057966628894464000,-81620322915210067301913600,-122430484372815100952870400,-45911431639805662857326400,0,0,0,0],#[4116757255584426931408939008000,-72581946103967857743849062400,14034399734946909993439564800,191592968527282579035018240,-164958968418108767599656960,15948181516985124992544960,-137986510829541740574208,217719282417366567085248,-93726686601198163408896,6040977847342850375964],#[0,0,0,-107395161730539562239360000,0,0,-325439884031938067392000,-122039956511976775272000,0,0],#[0,17720201685539027769494400000,0,53697580865269781119680000,40273185648952335839760000,0,40679985503992258424000,61019978255988387636000,22882491845995645363500,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0]]
private def row7 : Array (Array ℤ) := #[#[2856799406088013036718408140800000,12985451845854604712356400640000,15029130410683336236763393920000,19674927039173643503570304000,45542819426313140111404224000,-11812550595655131399757680000,9936831837966486617964800,34502135929025106145003200,-17897803932810805151148000,-88776023958497368895301900],#[1660179238223589266601683865600000,-1077547626909636597140025600000,16698592884477637860856889760000,4592446167178914205569408000,138199290894225342725671728000,29273351163370662477333204000,-81871980032369038900752000,-563653882154484265954446000,-993647496934625480805312000,-495205580261309629885275375],#[1646130868139146957797434591232000,-303964000816163099861965824000,14440902872412421995559377408000,-8801277408698534837675136000,236932964731908442752378624000,-13680115663916785891816008000,-12129547424975440669440000,-1641438818514422559279648000,-37948491401351854226904000,-713574297005949778089834000],#[1683703785244106806259746867200000,-885740892459161186355747840000,30207503933508968055788198400000,-8911692786240192040380288000,-91537890707602933502388480000,-13680115663916785891816008000,9679503650364412824960000,69346886899699192047264000,-37948491401351854226904000,-713574297005949778089834000],#[1640817851692613280339324672000000,242546909293271557111737600000,16494755914675670477476831200000,-25409702382887180209243392000,139687408827388617905677968000,-55249705623875121576004788000,145417024134798343029648000,-492187053258418524497946000,927331066411869611316006000,-497375330271357709621666125],#[1652804868937101182836230297600000,-484697944553576884728998400000,17888884877882427618524515200000,-10928041533166645399704192000,80206509937817278072145088000,-11812550595655131399757680000,51212254691175990860448000,139543622327522493904824000,-17897803932810805151148000,-88776023958497368895301900],#[9779187169347944705677127808000000,44450850769763385025805126400000,-24818391679784556639407862240000,67349773893580886402735040000,-75207247514498656483054128000,18521187820734743760752136000,34015037319990346668048000,-56975187510983830668980400,28062405788992036001139600,-3348355236186549750135975],#[4581730284898203723215395065600000,-3567043580289654353922633600000,-10413023374768644825489534240000,-47020119921999989210798352000,3804015006952253769043368000,5916490553845820923573599000,18141353237328184889625600,4535338309332046222406400,283458644333252888900400,0],#[5248163780883396992046725256960000,-15903526608737566642565834112000,-11927644956553174981924375584000,12048126218740580789822601600,18072189328110871184733902400,6777070998041576694275213400,0,0,0,0],#[-1350249598499242210468820529408000,14089261479365338823413919462400,-3849572054569869470700502444800,-33395492096566851734389146240,29737559190443808974735424960,-3518205088514002630457673960,22951322381468400264753408,-36219506453450515272325248,15598903161447847461716496,-1008294120701952117297264],#[-578918989066560037229382048000000,478445445509553749776348800000,-1315724975151272811884959200000,22834896262955974421143920000,543688006260856533836760000,-747571008608677734025545000,57114699647605130827296000,19770472954940237594064000,0,0],#[-631547988072610949704780416000000,-2870672673057322498658092800000,-1076502252396495936996784800000,-4349504050086852270694080000,-3262128037565139203020560000,0,-2196719217215581954896000,-2471309119367529699258000,0,463370459881411818610875],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0]]
private def row8 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[6969600,21120,-15840,16,-24,9,0,0,0,0],#[6969600,21120,-15840,16,-24,9,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0]]
private def row9 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,6969600,0,21120,-15840,0,16,-24,9,0],#[0,6969600,0,21120,-15840,0,16,-24,9,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0]]
private def row10 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[36799488000,167270400,-62726400,253440,-190080,0,128,-144,0,27],#[36799488000,167270400,-62726400,253440,-190080,0,128,-144,0,27],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0]]
private def row11 : Array (Array ℤ) := #[#[0,0,0,8295327040,0,0,0,0,0,0],#[-76774681984000,-1041206566400,-82953270400,6397023360,1885301600,895518260,0,0,0,0],#[-72843973171200,-1219875148800,0,8427348160,0,1333177560,0,0,0,0],#[-153763593984000,465950284800,0,-352992640,0,1333177560,0,0,0,0],#[-76774681984000,-1041206566400,82953270400,6397023360,-1885301600,895518260,0,0,0,0],#[-78695705088000,-953887334400,0,5404759360,0,0,0,0,0,0],#[0,0,0,8295327040,0,0,0,0,0,0],#[-100373457184000,-912485974400,228121493600,6221495280,1036915880,-129614485,0,0,0,0],#[-180672222931200,547491584640,410618688480,-414766352,-622149528,-233306073,0,0,0,0],#[-180672222931200,547491584640,-410618688480,-414766352,622149528,-233306073,0,0,0,0],#[-100373457184000,-912485974400,-228121493600,6221495280,-1036915880,-129614485,0,0,0,0],#[0,0,0,8295327040,0,0,0,0,0,0],#[0,0,0,8295327040,0,0,0,0,0,0],#[0,0,0,8295327040,0,0,0,0,0,0],#[0,0,0,8295327040,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0]]
private def row12 : Array (Array ℤ) := #[#[-7076203620947614872576000,85707087587143135027200,-31737490719555708172800,-120171548050931520000,-96174214301683964160,30324827952390834720,-78732439251395072,-316395719169060960,-228031815130211664,191870053402472874],#[-8322332272116274114560000,58675893760784057472000,-16612926868973429280000,-93346559997756848640,315834252996818350080,79681872575102260320,-1000727269591757760,-1027924970584552560,-870831790470694260,218342775714768315],#[-8202280450590309801738240,52592807711074194432000,-16040347388018382274560,-2873363821840005120,334173903917049630720,51664521696665866560,-1324169971687284480,-1740489082901300160,0,0],#[-5958788068367794243584000,18056933540508467404800,0,-13679495106445808640,0,51664521696665866560,0,0,0,0],#[-8413647858290606570496000,64901956454488543104000,-11377951706103535238400,-234847984854676976640,166612818430017273600,23873036795224119360,71253221748546240,-340544826953688240,397550840890172580,22460218075212255],#[-8433471016802079046656000,65226112495275399782400,-11870541825595604236800,-218864646040020963840,144637287443286992640,30324827952390834720,-226730568967119360,413336104300548000,-228031815130211664,191870053402472874],#[-23483546766331462407168000,34702585008233923123200,64902619429956482803200,-161732415746084451840,35940536832463211520,-56531469392728593120,-81683038255598208,-338077019446781472,-85653741504134232,14890137182010090],#[-12039747056126727125760000,102863147545503506304000,27363061491197107104000,-251417366453018113920,-105575326945360683840,-15547194029089265400,-822880977982322688,-205720244495580672,-12857515280973792,0],#[-7001575980332158236211200,21216896910097449200640,15912672682573086900480,-16073406750073825152,-24110110125110737728,-9041291296916526648,0,0,0,0],#[-7001575980332158236211200,21216896910097449200640,-15912672682573086900480,-16073406750073825152,24110110125110737728,-9041291296916526648,0,0,0,0],#[-9076117011541686602496000,58935824750270692224000,-20627538662594742278400,-187523078750861293440,66972528125307604800,-11720192421928830840,0,0,0,0],#[0,141445979400649661337600,0,0,160734067500738251520,0,0,0,0,0],#[0,70722989700324830668800,0,-214312090000984335360,0,0,-162357643940139648,-243536465910209472,-91326174716328552,0],#[0,141445979400649661337600,0,0,160734067500738251520,0,0,0,0,0],#[0,141445979400649661337600,0,0,160734067500738251520,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0]]
private def row13 : Array (Array ℤ) := #[#[7076203620947614872576000,-85707087587143135027200,31737490719555708172800,13015503050439352320,96174214301683964160,-30324827952390834720,78732439251395072,316395719169060960,228031815130211664,-191870053402472874],#[9314079943776001625088000,-45225962595205040563200,17684487318978350956800,10712117771671979520,-340187899587839297280,-91249854705837210240,1000727269591757760,1027924970584552560,870831790470694260,-218342775714768315],#[9143252642465188715888640,-36834900191638423142400,16040347388018382274560,-105988082425344345600,-334173903917049630720,-68886028928887822080,1324169971687284480,1740489082901300160,0,0],#[7945050757823725658112000,-24075911387344623206400,0,18239326808594411520,0,-68886028928887822080,0,0,0,0],#[9405395529950334081024000,-51452025288909526195200,10306391256098613561600,152213542628592107520,-142259171838996326400,-35441018925959069280,-71253221748546240,340544826953688240,-397550840890172580,-22460218075212255],#[9450033772567183690752000,-52904139698122616217600,11870541825595604236800,149047912546052382720,-144637287443286992640,-30324827952390834720,226730568967119360,-413336104300548000,228031815130211664,-191870053402472874],#[23483546766331462407168000,-34702585008233923123200,-64902619429956482803200,54576370745592284160,-35940536832463211520,56531469392728593120,81683038255598208,338077019446781472,85653741504134232,-14890137182010090],#[13336335200632682354688000,-91075982595449367859200,-30309852728710641715200,171050332702648988160,92180821320299162880,17221507232221955520,822880977982322688,205720244495580672,12857515280973792,0],#[9335434640442877648281600,-28289195880129932267520,-21216896910097449200640,21431209000098433536,32146813500147650304,12055055062555368864,0,0,0,0],#[9335434640442877648281600,-28289195880129932267520,21216896910097449200640,21431209000098433536,-32146813500147650304,12055055062555368864,0,0,0,0],#[10372705156047641831424000,-47148659800216553779200,23574329900108276889600,107156045000492167680,-53578022500246083840,13394505625061520960,0,0,0,0],#[0,-141445979400649661337600,0,-107156045000492167680,-160734067500738251520,0,0,0,0,0],#[-46677173202214388241408000,-212168969100974492006400,106084484550487246003200,0,160734067500738251520,-60275275312776844320,162357643940139648,243536465910209472,91326174716328552,0],#[0,-141445979400649661337600,212168969100974492006400,-107156045000492167680,160734067500738251520,0,0,0,0,0],#[46677173202214388241408000,0,106084484550487246003200,0,0,60275275312776844320,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0]]
private def row14 : Array (Array ℤ) := #[#[41071685352686246947674585600000,186689478875846577034884480000,185880513146724143158451040000,282862846781585722780128000,563274282262800433813488000,-164626026740476745494050000,2339579240842645451249600,426722941108182146828400,-249433373849207190142500,-1094245023893868157986675],#[27105067922958595399320691200000,-2918489862459897706780800000,215947874965106588039255520000,-249013115259851165487264000,1779966027476640621714096000,346651180352375740799958000,81769300447287798072000,-7163244776970098819730000,-13063654698913358049100500,-6452032847956747365234375],#[26728090308861822968588734464000,17542440984899978233777152000,182561104254051882922058496000,-594895900527078330039552000,3186918027584931683691648000,-232017617261471906840976000,1799530019482431486096000,-21894193792316225684304000,-495764139447589544532000,-9283620409052658943131000],#[28317253345362959007789158400000,-30989760765559144471802880000,392645198442490919269344000000,-101114040003560161433856000,-1189833934674214906876800000,-232017617261471906840976000,125849627770323352896000,901389344450162808240000,-495764139447589544532000,-9283620409052658943131000],#[26821824857281441927779840000000,16393537342800566261913600000,206641446567784030951948800000,-687922824470316255684864000,1981728526566547602619776000,-771516887955712463060496000,3406842855072023329872000,-6941716658495589559680000,12349255944452282947728000,-6382172285981477110944000],#[27072940273709165817152371200000,1833954528507939287049600000,228828476439683059417077600000,-415248734400802048210464000,1083855655510787297554416000,-164626026740476745494050000,1782232470804698384472000,2004242253980869612710000,-249433373849207190142500,-1094245023893868157986675],#[127486395107825191710592320000000,579483614126478144139056000000,-311583881749544786733230880000,878005475949209309301600000,-944193581059226626464336000,214267105572989733366102000,2640156326280839181816000,-715298167469111080654800,324647129656045050554700,-28205158427564197654575],#[66162170179035432826215091200000,-37641670661207127311596800000,-150368568588716892786852480000,-931136063724597359813184000,23413479358645581581376000,85436686698134598174348000,1408083374016447563635200,352020843504111890908800,22001302719006993181800,0],#[75785758568713313964573649920000,-229653813844585799892647424000,-172240360383439349919485568000,173980162003474090827763200,260970243005211136241644800,97863841126954176090616800,0,0,0,0],#[-10104767809161775195276486656000,160757669691210059924853196800,-34448072076687869983897113600,-417552388808337817986631680,365358340207295590738302720,-39145536450781670436246720,298753813541319145865856,-474491350918565702257536,207589966026872494737672,-14827854716205178195548],#[0,0,0,0,0,0,2196719217215581954896000,0,0,0],#[0,0,0,0,0,0,2196719217215581954896000,0,0,0],#[0,0,0,0,0,0,2196719217215581954896000,0,0,0],#[0,0,0,0,0,0,2196719217215581954896000,0,0,0],#[0,0,0,0,0,0,2196719217215581954896000,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0]]
private def row15 : Array (Array ℤ) := #[#[471866738086274005876732531200000,2144848809483063663076056960000,2128785061433346761815450080000,3249770923459187368297056000,6450863822525293217622576000,-1937521699330226312353050000,1641298446191508771867200,8182096873191019309330800,-2935638938379130776292500,-12650301362501599425603975],#[281509874215774490070014630400000,-40750696876101483301430400000,2072850212116428872311023840000,-1894919263061881798149408000,11195696327295654657795312000,1920653888761057754430126000,-1290260122456781660184000,-52766407464959686363866000,-100899229332958868508196500,-56118611818400176971300375],#[279742669390225221992216875008000,34628153895043268932399104000,1832746932171157721070223872000,-2582793432076827027066624000,21157434644047698694553856000,-2556159902991771691606992000,-3846376496050027543296000,-155149261799576828087304000,-4176437295952421011512000,-78700027728430107594738000],#[305718303302240449174486732800000,-461240893278686138847989760000,3333121462334034025797542400000,-707798280024921130036992000,-10100368067678890987265280000,-2556159902991771691606992000,1067902221389334274944000,7651793990665826505504000,-4176437295952421011512000,-78700027728430107594738000],#[280745874373933147323336192000000,11340201431262794881190400000,2006874280413876383003894400000,-3078803315501979029572608000,12290508043163842132472832000,-6566026755571966972441152000,7678558456634864032416000,-43570014797422372096656000,91979876220064420738878000,-56954745629664734409421500],#[281871037737142665260191142400000,-43328075080009312607414400000,2150500663126481403721183200000,-2337419925334937888853408000,6714083236987531301328432000,-1937521699330226312353050000,5858058831389080131816000,8979731462470528653894000,-2935638938379130776292500,-12650301362501599425603975],#[1500416803961327256286201920000000,6820076381642396619482736000000,-3843759388163554643777753760000,10333449063094540332549600000,-11647755721707741344781072000,2923251693290127071526654000,5218913668229565824520000,-5528978539106734147035600,4429169232257768290191900,-560073860204489067712275],#[648589759179332197553957030400000,-786512802763117344352838400000,-1474067634498482267168084160000,-6018164713608785450320608000,783000780859320507115632000,837538428692319469981866000,8055546744373165131494400,2013886686093291282873600,125867917880830705179600,0],#[719964706402776482663449674240000,-2181711231523565098980150528000,-1636283423642673824235112896000,1652811539033003862863750400,2479217308549505794295625600,929706490706064672860859600,0,0,0,0],#[-7578575856871331396457364992000,1125303687838470419473972377600,-97602870883948964954375155200,-3357817126667049952975829760,2774983583955411748702823040,-192465554216343212978213040,2530620538232350412040192,-3980455221594634502271552,1700260674124860433089504,-103794983013436247368836],#[35085999337367274983598912000000,318963630339702499850899200000,79740907584925624962724800000,724917341681142045115680000,362458670840571022557840000,45307333855071377819730000,0,3295078825823372932344000,0,0],#[0,0,0,0,0,0,0,3295078825823372932344000,0,0],#[0,0,0,0,0,0,0,3295078825823372932344000,0,0],#[0,0,0,0,0,0,0,3295078825823372932344000,0,0],#[0,0,0,0,0,0,0,3295078825823372932344000,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0]]
private def row16 : Array (Array ℤ) := #[#[-1045605272987685225931315200000,-8749789215034850250428160000,-4724945759293589546196480000,-12046032757876519898496000,-14318017452404816806656000,4240223090905666704840000,-7307313138866848307200,-10846982918488497580800,15715216227862137987000,27941154336098582178600],#[-423999514469763761399270400000,-968081429845131384182400000,-5100316832734888868943840000,2934371774844535753728000,-44882092837758262518432000,-9169030711132479683496000,36963548547605702568000,185056655600401264134000,315151245641389796320500,149414635634308633304625],#[-426140193389377537388279808000,-845476040999822436255744000,-4506967747423301728119552000,678567301938616616064000,-72345281612451883491456000,4067999480078717215032000,50032660939205553840000,502738071289932349872000,11709778033583986356000,220510396334543274531000],#[-500410136069495584040908800000,213140453244674362767360000,-9337761054577756754553600000,2800470638029193281152000,28296245619932596225920000,4067999480078717215032000,-2991859271076836160000,-21436549712070148656000,11709778033583986356000,220510396334543274531000],#[-418278325991303896390272000000,-1358162462467394907523200000,-5234504540905669175546400000,11799849788986888556928000,-39768203169238477725792000,16795754343622750047552000,-30199163680745455032000,138143723139610859034000,-274957505603047243021500,157977514680604837866375],#[-419372477839473504688742400000,-1272149549848328530579200000,-5560699811649442953292800000,9585655178465702464128000,-24448369602172736892672000,4240223090905666704840000,-11460146272550207232000,-41545019735967043296000,15715216227862137987000,27941154336098582178600],#[-3283628761597348296228096000000,-19722030849006029505561600000,8213540642101151562965760000,-29881864922736408341760000,30340023425705856294432000,-5946468550240162528584000,-16927038287048569680000,27114037692526890705600,-9009800833697215952400,969457647349145354400],#[-1295154504719858951238470400000,-623140702807214678486400000,2943532965272406707360160000,20491872550300998454608000,650562504832233361368000,-1672461912086594720091000,4185594921888373593600,1046398730472093398400,65399920654505837400,0],#[-1598655308153726965418115840000,4844410024708263531570048000,3633307518531197648677536000,-3670007594475957220886400,-5505011391713935831329600,-2064379271892725936748600,0,0,0,0],#[440025916501718907313105152000,-4422322814634672253571865600,1230288288453138213710611200,10370496707558793968722560,-9233157720359809206210240,1091463892268035297251240,-7091163788906439994752,11165279630358897755712,-4781580551758729142424,297300345187071242016],#[307771924011993640207008000000,-1998518987090867793552000000,699481645481803727743200000,-908417721404939906160000,-2271044303512349765400000,397432753114661208945000,-5505561947908726704000,-8258342921863090056000,0,0],#[0,-4796445569018082704524800000,0,-7267341771239519249280000,-5450506328429639436960000,0,-5505561947908726704000,-8258342921863090056000,0,0],#[0,-4796445569018082704524800000,0,-7267341771239519249280000,5450506328429639436960000,0,-5505561947908726704000,8258342921863090056000,0,0],#[0,-4796445569018082704524800000,0,-7267341771239519249280000,5450506328429639436960000,0,-5505561947908726704000,8258342921863090056000,0,0],#[0,-2398222784509041352262400000,0,0,0,0,0,0,3096878595698658771000,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0]]
private def row17 : Array (Array ℤ) := #[#[40217417542732956774160872960000,565562799783701894249083008000,182136157486214592073244832000,740926558336626203461920000,551927749958226036585590400,-160371077126261346533588400,315626153367496705173440,22717624202881639471440,-1132657763466646065268620,-1070069173813098845711325],#[4652603165894951351246722560000,97827040536098751162020736000,222388484451512966369598816000,-33684080370898834760083200,2812028368670121410092483200,619815819818529264695965200,-3391339738259691302535360,-10815996862341654784229520,-17025883386751354030739460,-7057549462296833699476095],#[5099817367430820503748550656000,75404011939945805965259980800,197052711292392296322536755200,292547279057743582496870400,4133938567715873985100032000,-64251032472407604971347200,-4473524833570915049410560,-27772750787389404398521920,-580494737825904848506560,-10929382592860038342269520],#[8967697966117006506195886080000,37417758251977051240900608000,462797807230882630178800128000,-175148151494400200083968000,-1402417597669341303572121600,-64251032472407604971347200,148284207009971849456640,1062437573991925229978880,-580494737825904848506560,-10929382592860038342269520],#[4219081583472768085309716480000,127385330246702155657725696000,243899925462038991813700032000,-705463391975521664207923200,2174803888181291762915520000,-758716874240221510815801600,1697897470866239223584640,-7444903819478804044722720,14304405114583890867255240,-7782783547376432976077970],#[4168748727554129712398845440000,126873693540796422458189952000,256126256273198244007410336000,-604212050097618957445651200,1448777432224694544878505600,-160371077126261346533588400,251877949628342357960640,2740443934101271058540880,-1132657763466646065268620,-1070069173813098845711325],#[124191362126576786755610856960000,1023813819173611539583526016000,-300350814768016133477612256000,1551233059353956878156857600,-1432094470155925707263932800,201502256730343536484717200,783451040077755999069120,-1875738971346038069871600,305306449591429600734420,-23369988411410335199505],#[40900250656130994838023874560000,157064823685289529119126016000,-92955115127570442813690624000,-1165631064685801569189734400,-158131037514544774064985600,52815406322483206144142400,-1480124848966126276193280,-370031212241531569048320,-23126950765095723065520,0],#[60628606854970651171658919936000,-183723051075668639914117939200,-137792288306751479935588454400,139184129602779272662210560,208776194404168908993315840,78291072901563340872493440,0,0,0,0],#[-40419071236647100781105946624000,275584576613502959871176908800,-103344216230063609951691340800,-556736518411117090648842240,521940486010422272483289600,-78291072901563340872493440,351475074754493112783360,-553573242738326652633792,237245675459282851128768,-14827854716205178195548],#[-33682559363872583984254955520000,153102542563057199928431616000,-76551271281528599964215808000,0,173980162003474090827763200,-43495040500868522706940800,351475074754493112783360,395409459098804751881280,0,0],#[0,459307627689171599785294848000,0,695920648013896363311052800,521940486010422272483289600,0,351475074754493112783360,395409459098804751881280,0,0],#[-101047678091617751952764866560000,-229653813844585799892647424000,172240360383439349919485568000,-695920648013896363311052800,521940486010422272483289600,0,-527212612131739669175040,0,-296557094324103563910960,-74139273581025890977740],#[-202095356183235503905529733120000,-459307627689171599785294848000,0,-695920648013896363311052800,521940486010422272483289600,0,-351475074754493112783360,395409459098804751881280,0,0],#[-101047678091617751952764866560000,0,-172240360383439349919485568000,0,0,0,0,0,0,74139273581025890977740],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0]]
private def row18 : Array (Array ℤ) := #[#[258103175616000,-3910654176000,-1759794379200,592523360,2666355120,2999649510,0,0,0,0],#[392144218752000,-2451820800000,-1884224284800,6898532160,5494307520,4342926900,0,0,0,0],#[398040281971200,-2719823673600,-1759794379200,9944019360,2666355120,4999415850,0,0,0,0],#[313018744896000,-948541651200,-1759794379200,718592160,2666355120,4999415850,0,0,0,0],#[392144218752000,-2451820800000,-1635364473600,6898532160,-161597280,4342926900,0,0,0,0],#[389262684096000,-2320841952000,-1759794379200,5410136160,2666355120,2999649510,0,0,0,0],#[0,-4692785011200,0,0,5332710240,0,0,0,0,0],#[301120371552000,-1955327088000,-684364480800,6221495280,2221962600,388843455,0,0,0,0],#[232292858054400,-703917751680,-527938313760,533271024,799906536,299964951,0,0,0,0],#[232292858054400,-703917751680,-2991650444640,533271024,4532803704,299964951,0,0,0,0],#[301120371552000,-1955327088000,-2835224277600,6221495280,3110747640,388843455,0,0,0,0],#[0,-4692785011200,-3519588758400,0,0,0,0,0,0,0],#[774309526848000,-2346392505600,-1759794379200,1777570080,2666355120,999883170,0,0,0,0],#[0,-4692785011200,-3519588758400,0,0,0,0,0,0,0],#[0,-4692785011200,-3519588758400,0,0,0,0,0,0,0],#[774309526848000,-2346392505600,-1759794379200,1777570080,2666355120,999883170,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0]]
private def row19 : Array (Array ℤ) := #[#[-471866738086274005876732531200000,-390548842614699913896111360000,-2128785061433346761815450080000,-3733049151246615398374176000,-7538239835047006285296096000,1937521699330226312353050000,-2007418315727439097683200,-6534557460279332843158800,1082157098853483501849000,12650301362501599425603975],#[-375190150225948293835421222400000,632812236482051917273382400000,-2138641952672035551860159040000,-172015189764839658068832000,-10654504592872543103452752000,-1328038954480399622507046000,944338530724476621552000,51384380602062693171168000,100280267384099829274521000,57811868937128139861163500],#[-369584827878653833623024089088000,360279785716593195459194496000,-1832746932171157721070223872000,3529890091989802326671424000,-22244810656569411762227376000,3255187339612872949397112000,-8221504105113982889976000,156796801212488514553476000,8324706174890774435266500,78700027728430107594738000],#[-386341450715765251264458700800000,776811293508391803594092160000,-3333121462334034025797542400000,306780176116204254015552000,9012992055157177919591760000,3255187339612872949397112000,-904316747766897320856000,-6004254577754140039332000,8324706174890774435266500,78700027728430107594738000],#[-374426150384106951088742784000000,580721338174687639090761600000,-1941082539858269703454759200000,1011868862675257573354368000,-15006451802630379822162432000,7158641689852625104364232000,-8024480048367169071048000,48247120486142738221698000,-92598838168923459972553500,55261488510936771519558375],#[-377159028243228330250677926400000,713466248847316225656595200000,-2150500663126481403721183200000,-787159320086714602259232000,-7801459249509244369001952000,1937521699330226312353050000,-3622005976324303215648000,-7332192049558842187722000,1082157098853483501849000,12650301362501599425603975],#[-1500416803961327256286201920000000,-4906294599604181620377340800000,3843759388163554643777753760000,-10333449063094540332549600000,9473003696664315209434032000,-2923251693290127071526654000,-5218913668229565824520000,5528978539106734147035600,-4429169232257768290191900,560073860204489067712275],#[-771390756860117659996553222400000,1583921878612373593980086400000,1753160811045721954537620960000,3480954017724788292415728000,-1689147457960748063510232000,-996114097185069292350921000,-8055546744373165131494400,-2013886686093291282873600,-125867917880830705179600,0],#[-814696904613668125119166736640000,2468778498829297348845959808000,1851583874121973011634469856000,-1870286741537346476398454400,-2805430112306019714597681600,-1052036292114757392974130600,0,0,0,0],#[-87153622354020311059259697408000,-838236420532738169608163097600,-117697579595350222444981804800,3140341924162707339441125760,-4623522805242323963747807040,70135752807650492864942040,-2530620538232350412040192,7275534047418007434615552,-1700260674124860433089504,103794983013436247368836],#[-157886997018152737426195104000000,478445445509553749776348800000,-358834084132165312332261600000,-3262128037565139203020560000,-1631064018782569601510280000,-203883002347821200188785000,0,0,0,0],#[0,1913781782038214999105395200000,0,0,0,0,0,0,0,0],#[0,1435336336528661249329046400000,0,-1449834683362284090231360000,-1087376012521713067673520000,0,-1098359608607790977448000,-1647539412911686466172000,-617827279841882424814500,0],#[0,1913781782038214999105395200000,0,0,0,0,0,0,0,0],#[0,1913781782038214999105395200000,0,0,0,0,0,0,0,0],#[0,478445445509553749776348800000,0,-1449834683362284090231360000,-1087376012521713067673520000,0,1098359608607790977448000,1647539412911686466172000,617827279841882424814500,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0]]
private def row20 : Array (Array ℤ) := #[#[23462807067412850097549388800000,-256309490801139105969999360000,-104076486770567201961950880000,-38387617351059643482816000,-90408945825857573971056000,-9082815268440096303120000,5861960644053542828800,101943486054869612353200,369717159965350073877000,382546107230432639969475],#[31027178083242454427772057600000,-141782614703169831998006400000,-122592981607778344617995040000,69853781847107384013888000,-1077134326701755010841152000,-329681774478176131287276000,1763475224059126213272000,4290306997380190721298000,6543157181926414812808500,2661705184665097611187875],#[30799229535979060729417270272000,-131125533160056392498897664000,-113621655698602251280752672000,-61332960923451283784256000,-1588011548540465674722096000,-64210003716039528595248000,1916256184922714930064000,11267203615007864209686000,-34190630306730313416000,4196234810059082658957375],#[29290647916909878341389747200000,-117975080359585691127325440000,-222160458544041557483143200000,155774018190825246244032000,673213510739519871161040000,-64210003716039528595248000,-67069653850859836176000,-510010235408727175122000,-34190630306730313416000,4196234810059082658957375],#[31226459708086013956096512000000,-155369998215230708929219200000,-133594953643568290317444000000,378657952575763677905088000,-783224049736352139787872000,214596354936167101749852000,-575950311764027528328000,3293364770785262711538000,-5826800304763204119853500,2976234351585148442163375],#[31262022616934429950415385600000,-155407402030586253618470400000,-137623139024059118437207200000,325250312702850428781888000,-497035033746971713065072000,-9082815268440096303120000,239696403830309698272000,-1130256780372748990962000,369717159965350073877000,382546107230432639969475],#[7033732143880010577136128000000,-363983341711273274621030400000,-26099819012911402884565440000,-251524115126033436086400000,370858334191384855207392000,32069324678569263101016000,-127032381376784563680000,621823506839360439213600,48589885876620095607600,-13060516710300662953350],#[20636789758037697699712857600000,-184655963334379065559430400000,-46901794904631131135711040000,535560051059098601503968000,195769602939762691087248000,26648747104904051781654000,1023034111354371686169600,255758527838592921542400,15984907989912057596400,0],#[11759859088248617684157980160000,-35635936631056417224721152000,-26726952473292312918540864000,26996921690194255473273600,40495382535291383209910400,15185768450734268703716400,0,0,0,0],#[49391408170644194273463516672000,-206688432460127219903382681600,12472577820869746028652403200,286167369916059108016700160,2699692169019425547327360,5736845859166279288070640,-130894165770638814415872,-32723541442659703603968,14316549381163620326736,-1022610670083115737624],#[47184619798528404288288192000000,-164981188106742672336672000000,8249059405337133616833600000,74991449139428487425760000,37495724569714243712880000,4686965571214280464110000,0,0,0,0],#[43555033660180065496881408000000,-197977425728091206804006400000,0,0,0,0,0,0,0,0],#[21777516830090032748440704000000,-197977425728091206804006400000,-37120767324017101275751200000,149982898278856974851520000,112487173709142731138640000,0,151497877049350479648000,255652667520778934406000,127826333760389467203000,15978291720048683400375],#[43555033660180065496881408000000,-197977425728091206804006400000,0,0,0,0,0,0,0,0],#[43555033660180065496881408000000,-197977425728091206804006400000,0,0,0,0,0,0,0,0],#[21777516830090032748440704000000,-98988712864045603402003200000,-37120767324017101275751200000,149982898278856974851520000,112487173709142731138640000,0,-75748938524675239824000,-85217555840259644802000,0,15978291720048683400375],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0]]
private def row21 : Array (Array ℤ) := #[#[-258103175616000,3910654176000,1759794379200,-592523360,-2666355120,-2999649510,0,0,0,0],#[-392144218752000,2451820800000,1884224284800,-6898532160,-5494307520,-4342926900,0,0,0,0],#[-398040281971200,2719823673600,1759794379200,-9944019360,-2666355120,-4999415850,0,0,0,0],#[-313018744896000,948541651200,1759794379200,-718592160,-2666355120,-4999415850,0,0,0,0],#[-392144218752000,2451820800000,1635364473600,-6898532160,161597280,-4342926900,0,0,0,0],#[-389262684096000,2320841952000,1759794379200,-5410136160,-2666355120,-2999649510,0,0,0,0],#[0,4692785011200,0,0,-5332710240,0,0,0,0,0],#[-301120371552000,1955327088000,684364480800,-6221495280,-2221962600,-388843455,0,0,0,0],#[-232292858054400,703917751680,527938313760,-533271024,-799906536,-299964951,0,0,0,0],#[-232292858054400,703917751680,2991650444640,-533271024,-4532803704,-299964951,0,0,0,0],#[-301120371552000,1955327088000,2835224277600,-6221495280,-3110747640,-388843455,0,0,0,0],#[0,4692785011200,3519588758400,0,0,0,0,0,0,0],#[-774309526848000,2346392505600,1759794379200,-1777570080,-2666355120,-999883170,0,0,0,0],#[0,4692785011200,3519588758400,0,0,0,0,0,0,0],#[0,4692785011200,3519588758400,0,0,0,0,0,0,0],#[0,0,3519588758400,0,-5332710240,0,0,0,0,0],#[774309526848000,-2346392505600,1759794379200,1777570080,-2666355120,999883170,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0]]
private def row22 : Array (Array ℤ) := #[#[471866738086274005876732531200000,390548842614699913896111360000,2128785061433346761815450080000,3733049151246615398374176000,7538239835047006285296096000,-1937521699330226312353050000,2007418315727439097683200,6534557460279332843158800,-1082157098853483501849000,-12650301362501599425603975],#[375190150225948293835421222400000,-632812236482051917273382400000,2138641952672035551860159040000,172015189764839658068832000,10654504592872543103452752000,1328038954480399622507046000,-944338530724476621552000,-51384380602062693171168000,-100280267384099829274521000,-57811868937128139861163500],#[369584827878653833623024089088000,-360279785716593195459194496000,1832746932171157721070223872000,-3529890091989802326671424000,22244810656569411762227376000,-3255187339612872949397112000,8221504105113982889976000,-156796801212488514553476000,-8324706174890774435266500,-78700027728430107594738000],#[386341450715765251264458700800000,-776811293508391803594092160000,3333121462334034025797542400000,-306780176116204254015552000,-9012992055157177919591760000,-3255187339612872949397112000,904316747766897320856000,6004254577754140039332000,-8324706174890774435266500,-78700027728430107594738000],#[374426150384106951088742784000000,-580721338174687639090761600000,1941082539858269703454759200000,-1011868862675257573354368000,15006451802630379822162432000,-7158641689852625104364232000,8024480048367169071048000,-48247120486142738221698000,92598838168923459972553500,-55261488510936771519558375],#[377159028243228330250677926400000,-713466248847316225656595200000,2150500663126481403721183200000,787159320086714602259232000,7801459249509244369001952000,-1937521699330226312353050000,3622005976324303215648000,7332192049558842187722000,-1082157098853483501849000,-12650301362501599425603975],#[1500416803961327256286201920000000,4906294599604181620377340800000,-3843759388163554643777753760000,10333449063094540332549600000,-9473003696664315209434032000,2923251693290127071526654000,5218913668229565824520000,-5528978539106734147035600,4429169232257768290191900,-560073860204489067712275],#[771390756860117659996553222400000,-1583921878612373593980086400000,-1753160811045721954537620960000,-3480954017724788292415728000,1689147457960748063510232000,996114097185069292350921000,8055546744373165131494400,2013886686093291282873600,125867917880830705179600,0],#[814696904613668125119166736640000,-2468778498829297348845959808000,-1851583874121973011634469856000,1870286741537346476398454400,2805430112306019714597681600,1052036292114757392974130600,0,0,0,0],#[87153622354020311059259697408000,838236420532738169608163097600,117697579595350222444981804800,-3140341924162707339441125760,4623522805242323963747807040,-70135752807650492864942040,2530620538232350412040192,-7275534047418007434615552,1700260674124860433089504,-103794983013436247368836],#[157886997018152737426195104000000,-478445445509553749776348800000,358834084132165312332261600000,3262128037565139203020560000,1631064018782569601510280000,203883002347821200188785000,0,0,0,0],#[0,-1913781782038214999105395200000,0,0,0,0,0,0,0,0],#[0,-1435336336528661249329046400000,0,1449834683362284090231360000,1087376012521713067673520000,0,1098359608607790977448000,1647539412911686466172000,617827279841882424814500,0],#[0,-1913781782038214999105395200000,0,0,0,0,0,0,0,0],#[0,-1913781782038214999105395200000,0,0,0,0,0,0,0,0],#[0,0,0,0,2174752025043426135347040000,0,0,-3295078825823372932344000,0,0],#[0,478445445509553749776348800000,0,-1449834683362284090231360000,1087376012521713067673520000,0,1098359608607790977448000,-1647539412911686466172000,617827279841882424814500,0],#[0,0,0,0,0,0,0,0,0,0]]
private def row23 : Array (Array ℤ) := #[#[-23462807067412850097549388800000,256309490801139105969999360000,104076486770567201961950880000,38387617351059643482816000,90408945825857573971056000,9082815268440096303120000,-5861960644053542828800,-101943486054869612353200,-369717159965350073877000,-382546107230432639969475],#[-31027178083242454427772057600000,141782614703169831998006400000,122592981607778344617995040000,-69853781847107384013888000,1077134326701755010841152000,329681774478176131287276000,-1763475224059126213272000,-4290306997380190721298000,-6543157181926414812808500,-2661705184665097611187875],#[-30799229535979060729417270272000,131125533160056392498897664000,113621655698602251280752672000,61332960923451283784256000,1588011548540465674722096000,64210003716039528595248000,-1916256184922714930064000,-11267203615007864209686000,34190630306730313416000,-4196234810059082658957375],#[-29290647916909878341389747200000,117975080359585691127325440000,222160458544041557483143200000,-155774018190825246244032000,-673213510739519871161040000,64210003716039528595248000,67069653850859836176000,510010235408727175122000,34190630306730313416000,-4196234810059082658957375],#[-31226459708086013956096512000000,155369998215230708929219200000,133594953643568290317444000000,-378657952575763677905088000,783224049736352139787872000,-214596354936167101749852000,575950311764027528328000,-3293364770785262711538000,5826800304763204119853500,-2976234351585148442163375],#[-31262022616934429950415385600000,155407402030586253618470400000,137623139024059118437207200000,-325250312702850428781888000,497035033746971713065072000,9082815268440096303120000,-239696403830309698272000,1130256780372748990962000,-369717159965350073877000,-382546107230432639969475],#[-7033732143880010577136128000000,363983341711273274621030400000,26099819012911402884565440000,251524115126033436086400000,-370858334191384855207392000,-32069324678569263101016000,127032381376784563680000,-621823506839360439213600,-48589885876620095607600,13060516710300662953350],#[-20636789758037697699712857600000,184655963334379065559430400000,46901794904631131135711040000,-535560051059098601503968000,-195769602939762691087248000,-26648747104904051781654000,-1023034111354371686169600,-255758527838592921542400,-15984907989912057596400,0],#[-11759859088248617684157980160000,35635936631056417224721152000,26726952473292312918540864000,-26996921690194255473273600,-40495382535291383209910400,-15185768450734268703716400,0,0,0,0],#[-49391408170644194273463516672000,206688432460127219903382681600,-12472577820869746028652403200,-286167369916059108016700160,-2699692169019425547327360,-5736845859166279288070640,130894165770638814415872,32723541442659703603968,-14316549381163620326736,1022610670083115737624],#[-47184619798528404288288192000000,164981188106742672336672000000,-8249059405337133616833600000,-74991449139428487425760000,-37495724569714243712880000,-4686965571214280464110000,0,0,0,0],#[-43555033660180065496881408000000,197977425728091206804006400000,0,0,0,0,0,0,0,0],#[-21777516830090032748440704000000,197977425728091206804006400000,37120767324017101275751200000,-149982898278856974851520000,-112487173709142731138640000,0,-151497877049350479648000,-255652667520778934406000,-127826333760389467203000,-15978291720048683400375],#[-43555033660180065496881408000000,197977425728091206804006400000,0,0,0,0,0,0,0,0],#[-43555033660180065496881408000000,197977425728091206804006400000,0,0,0,0,0,0,0,0],#[-43555033660180065496881408000000,197977425728091206804006400000,0,-299965796557713949703040000,0,0,151497877049350479648000,0,0,0],#[-21777516830090032748440704000000,98988712864045603402003200000,-37120767324017101275751200000,-149982898278856974851520000,112487173709142731138640000,0,75748938524675239824000,-85217555840259644802000,0,15978291720048683400375],#[0,0,0,0,0,0,0,0,0,0]]
private def row24 : Array (Array ℤ) := #[#[1,0,0,0,0,0,0,0,0,0],#[1,0,0,0,0,0,0,0,0,0],#[1,0,0,0,0,0,0,0,0,0],#[1,0,0,0,0,0,0,0,0,0],#[1,0,0,0,0,0,0,0,0,0],#[1,0,0,0,0,0,0,0,0,0],#[1,0,0,0,0,0,0,0,0,0],#[1,0,0,0,0,0,0,0,0,0],#[1,0,0,0,0,0,0,0,0,0],#[1,0,0,0,0,0,0,0,0,0],#[1,0,0,0,0,0,0,0,0,0],#[1,0,0,0,0,0,0,0,0,0],#[1,0,0,0,0,0,0,0,0,0],#[1,0,0,0,0,0,0,0,0,0],#[1,0,0,0,0,0,0,0,0,0],#[1,0,0,0,0,0,0,0,0,0],#[1,0,0,0,0,0,0,0,0,0],#[1,0,0,0,0,0,0,0,0,0]]
private def row25 : Array (Array ℤ) := #[#[0,1,0,0,0,0,0,0,0,0],#[0,1,0,0,0,0,0,0,0,0],#[0,1,0,0,0,0,0,0,0,0],#[0,1,0,0,0,0,0,0,0,0],#[0,1,0,0,0,0,0,0,0,0],#[0,1,0,0,0,0,0,0,0,0],#[0,1,0,0,0,0,0,0,0,0],#[0,1,0,0,0,0,0,0,0,0],#[0,1,0,0,0,0,0,0,0,0],#[0,1,0,0,0,0,0,0,0,0],#[0,1,0,0,0,0,0,0,0,0],#[0,1,0,0,0,0,0,0,0,0],#[0,1,0,0,0,0,0,0,0,0],#[0,1,0,0,0,0,0,0,0,0],#[0,1,0,0,0,0,0,0,0,0],#[0,1,0,0,0,0,0,0,0,0],#[0,1,0,0,0,0,0,0,0,0],#[0,1,0,0,0,0,0,0,0,0]]
private def row26 : Array (Array ℤ) := #[#[0,0,1,0,0,0,0,0,0,0],#[0,0,1,0,0,0,0,0,0,0],#[0,0,1,0,0,0,0,0,0,0],#[0,0,1,0,0,0,0,0,0,0],#[0,0,1,0,0,0,0,0,0,0],#[0,0,1,0,0,0,0,0,0,0],#[0,0,1,0,0,0,0,0,0,0],#[0,0,1,0,0,0,0,0,0,0],#[0,0,1,0,0,0,0,0,0,0],#[0,0,1,0,0,0,0,0,0,0],#[0,0,1,0,0,0,0,0,0,0],#[0,0,1,0,0,0,0,0,0,0],#[0,0,1,0,0,0,0,0,0,0],#[0,0,1,0,0,0,0,0,0,0],#[0,0,1,0,0,0,0,0,0,0],#[0,0,1,0,0,0,0,0,0,0],#[0,0,1,0,0,0,0,0,0,0],#[0,0,1,0,0,0,0,0,0,0]]
private def row27 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0],#[76774681984000,1041206566400,82953270400,1898303680,-1885301600,-895518260,0,0,0,0],#[72843973171200,1219875148800,0,-132021120,0,-1333177560,0,0,0,0],#[153763593984000,-465950284800,0,8648319680,0,-1333177560,0,0,0,0],#[76774681984000,1041206566400,-82953270400,1898303680,1885301600,-895518260,0,0,0,0],#[78695705088000,953887334400,0,2890567680,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[100373457184000,912485974400,-228121493600,2073831760,-1036915880,129614485,0,0,0,0],#[180672222931200,-547491584640,-410618688480,8710093392,622149528,233306073,0,0,0,0],#[180672222931200,-547491584640,410618688480,8710093392,-622149528,233306073,0,0,0,0],#[100373457184000,912485974400,228121493600,2073831760,1036915880,129614485,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,8295327040,0,0,0,0,0,0],#[0,0,0,8295327040,0,0,0,0,0,0],#[0,0,0,8295327040,0,0,0,0,0,0]]
private def row28 : Array (Array ℤ) := #[#[7076203620947614872576000,-85707087587143135027200,31737490719555708172800,120171548050931520000,256908281802422215680,-30324827952390834720,78732439251395072,316395719169060960,228031815130211664,-191870053402472874],#[8322332272116274114560000,-58675893760784057472000,16612926868973429280000,93346559997756848640,-155100185496080098560,-79681872575102260320,1000727269591757760,1027924970584552560,870831790470694260,-218342775714768315],#[8202280450590309801738240,-52592807711074194432000,16040347388018382274560,2873363821840005120,-173439836416311379200,-51664521696665866560,1324169971687284480,1740489082901300160,0,0],#[5958788068367794243584000,-18056933540508467404800,0,13679495106445808640,160734067500738251520,-51664521696665866560,0,0,0,0],#[8413647858290606570496000,-64901956454488543104000,11377951706103535238400,234847984854676976640,-5878750929279022080,-23873036795224119360,-71253221748546240,340544826953688240,-397550840890172580,-22460218075212255],#[8433471016802079046656000,-65226112495275399782400,11870541825595604236800,218864646040020963840,16096780057451258880,-30324827952390834720,226730568967119360,-413336104300548000,228031815130211664,-191870053402472874],#[23483546766331462407168000,-34702585008233923123200,-64902619429956482803200,161732415746084451840,124793530668275040000,56531469392728593120,81683038255598208,338077019446781472,85653741504134232,-14890137182010090],#[12039747056126727125760000,-102863147545503506304000,-27363061491197107104000,251417366453018113920,266309394446098935360,15547194029089265400,822880977982322688,205720244495580672,12857515280973792,0],#[7001575980332158236211200,-21216896910097449200640,-15912672682573086900480,16073406750073825152,184844177625848989248,9041291296916526648,0,0,0,0],#[7001575980332158236211200,-21216896910097449200640,15912672682573086900480,16073406750073825152,136623957375627513792,9041291296916526648,0,0,0,0],#[9076117011541686602496000,-58935824750270692224000,20627538662594742278400,187523078750861293440,93761539375430646720,11720192421928830840,0,0,0,0],#[0,-141445979400649661337600,0,0,0,0,0,0,0,0],#[0,-70722989700324830668800,0,214312090000984335360,160734067500738251520,0,162357643940139648,243536465910209472,91326174716328552,0],#[0,-141445979400649661337600,0,0,0,0,0,0,0,0],#[0,-141445979400649661337600,0,0,0,0,0,0,0,0],#[0,0,0,0,160734067500738251520,0,0,0,0,0],#[0,0,0,0,160734067500738251520,0,0,0,0,0],#[0,0,0,0,160734067500738251520,0,0,0,0,0]]
private def row29 : Array (Array ℤ) := #[#[-38194319089090540366848000,-8590232013289972531200,-31737490719555708172800,-84452866384100797440,-96174214301683964160,211150653890721367680,-78732439251395072,-316395719169060960,-228031815130211664,191870053402472874],#[-32351890611674917730304000,38870500615865505100800,-25185410469012802694400,297991347292441820160,510663425724985927680,353051555559312392640,-1000727269591757760,-1027924970584552560,-870831790470694260,218342775714768315],#[-31825634951870164646461440,14323603735301607014400,-16040347388018382274560,598280575637154516480,334173903917049630720,370262405492772043680,-1324169971687284480,-1740489082901300160,0,0],#[-35752728410206765461504000,108341601243050804428800,0,-82076970638674851840,0,370262405492772043680,0,0,0,0],#[-32443206197849250186240000,45096563309569990732800,-2805468106064161824000,156489922435521692160,-28216354298150304000,297242719779434251680,71253221748546240,-340544826953688240,397550840890172580,22460218075212255],#[-32661550029203739730944000,54444386297766714163200,-11870541825595604236800,69931591393247400960,144637287443286992640,211150653890721367680,-226730568967119360,413336104300548000,-228031815130211664,191870053402472874],#[-70160719968545850648576000,-106743394392415738214400,170987103980443728806400,-161732415746084451840,196674604333201463040,-56531469392728593120,-81683038255598208,-338077019446781472,-85653741504134232,14890137182010090],#[-41861274379763697391104000,114650312495557644748800,95139259954008403161600,96839779798581431040,-118969832570422204800,6218877611635706160,-822880977982322688,-205720244495580672,-12857515280973792,0],#[-42009455881992949417267200,127301381460584695203840,95476036095438521402880,-96440440500442950912,-144660660750664426368,6027527531277684432,0,0,0,0],#[-42009455881992949417267200,127301381460584695203840,-95476036095438521402880,-96440440500442950912,144660660750664426368,6027527531277684432,0,0,0,0],#[-38897644335178656867840000,70722989700324830668800,-88403737125406038336000,160734067500738251520,80367033750369125760,10045879218796140720,0,0,0,0],#[-46677173202214388241408000,0,-106084484550487246003200,0,0,0,0,0,0,0],#[0,70722989700324830668800,0,-107156045000492167680,0,60275275312776844320,-162357643940139648,-243536465910209472,-91326174716328552,0],#[-46677173202214388241408000,0,-106084484550487246003200,0,0,0,0,0,0,0],#[-46677173202214388241408000,0,-106084484550487246003200,0,0,0,0,0,0,0],#[-46677173202214388241408000,141445979400649661337600,-106084484550487246003200,-107156045000492167680,160734067500738251520,0,0,0,0,0],#[-46677173202214388241408000,141445979400649661337600,-106084484550487246003200,-107156045000492167680,160734067500738251520,0,0,0,0,0],#[0,0,0,0,0,60275275312776844320,0,0,0,0]]
private def row30 : Array (Array ℤ) := #[#[-41071685352686246947674585600000,-186689478875846577034884480000,-185880513146724143158451040000,-282862846781585722780128000,-563274282262800433813488000,164626026740476745494050000,-142860023627063496353600,-426722941108182146828400,249433373849207190142500,1094245023893868157986675],#[-27105067922958595399320691200000,2918489862459897706780800000,-215947874965106588039255520000,249013115259851165487264000,-1779966027476640621714096000,-346651180352375740799958000,2114949916768294156824000,7163244776970098819730000,13063654698913358049100500,6452032847956747365234375],#[-26728090308861822968588734464000,-17542440984899978233777152000,-182561104254051882922058496000,594895900527078330039552000,-3186918027584931683691648000,232017617261471906840976000,397189197733150468800000,21894193792316225684304000,495764139447589544532000,9283620409052658943131000],#[-28317253345362959007789158400000,30989760765559144471802880000,-392645198442490919269344000000,101114040003560161433856000,1189833934674214906876800000,232017617261471906840976000,2070869589445258602000000,-901389344450162808240000,495764139447589544532000,9283620409052658943131000],#[-26821824857281441927779840000000,-16393537342800566261913600000,-206641446567784030951948800000,687922824470316255684864000,-1981728526566547602619776000,771516887955712463060496000,-1210123637856441374976000,6941716658495589559680000,-12349255944452282947728000,6382172285981477110944000],#[-27072940273709165817152371200000,-1833954528507939287049600000,-228828476439683059417077600000,415248734400802048210464000,-1083855655510787297554416000,164626026740476745494050000,414486746410883570424000,-2004242253980869612710000,249433373849207190142500,1094245023893868157986675],#[-127486395107825191710592320000000,-579483614126478144139056000000,311583881749544786733230880000,-878005475949209309301600000,944193581059226626464336000,-214267105572989733366102000,-443437109065257226920000,715298167469111080654800,-324647129656045050554700,28205158427564197654575],#[-66162170179035432826215091200000,37641670661207127311596800000,150368568588716892786852480000,931136063724597359813184000,-23413479358645581581376000,-85436686698134598174348000,788635843199134391260800,-352020843504111890908800,-22001302719006993181800,0],#[-75785758568713313964573649920000,229653813844585799892647424000,172240360383439349919485568000,-173980162003474090827763200,-260970243005211136241644800,-97863841126954176090616800,2196719217215581954896000,0,0,0],#[10104767809161775195276486656000,-160757669691210059924853196800,34448072076687869983897113600,417552388808337817986631680,-365358340207295590738302720,39145536450781670436246720,1897965403674262809030144,474491350918565702257536,-207589966026872494737672,14827854716205178195548],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,2196719217215581954896000,0,0,0],#[0,0,0,0,0,0,2196719217215581954896000,0,0,0],#[0,0,0,0,0,0,2196719217215581954896000,0,0,0]]
private def row31 : Array (Array ℤ) := #[#[-471866738086274005876732531200000,-2144848809483063663076056960000,-2128785061433346761815450080000,-3249770923459187368297056000,-6450863822525293217622576000,1937521699330226312353050000,-1641298446191508771867200,-4887018047367646376986800,2935638938379130776292500,12650301362501599425603975],#[-281509874215774490070014630400000,40750696876101483301430400000,-2072850212116428872311023840000,1894919263061881798149408000,-11195696327295654657795312000,-1920653888761057754430126000,1290260122456781660184000,56061486290783059296210000,100899229332958868508196500,56118611818400176971300375],#[-279742669390225221992216875008000,-34628153895043268932399104000,-1832746932171157721070223872000,2582793432076827027066624000,-21157434644047698694553856000,2556159902991771691606992000,3846376496050027543296000,158444340625400201019648000,4176437295952421011512000,78700027728430107594738000],#[-305718303302240449174486732800000,461240893278686138847989760000,-3333121462334034025797542400000,707798280024921130036992000,10100368067678890987265280000,2556159902991771691606992000,-1067902221389334274944000,-4356715164842453573160000,4176437295952421011512000,78700027728430107594738000],#[-280745874373933147323336192000000,-11340201431262794881190400000,-2006874280413876383003894400000,3078803315501979029572608000,-12290508043163842132472832000,6566026755571966972441152000,-7678558456634864032416000,46865093623245745029000000,-91979876220064420738878000,56954745629664734409421500],#[-281871037737142665260191142400000,43328075080009312607414400000,-2150500663126481403721183200000,2337419925334937888853408000,-6714083236987531301328432000,1937521699330226312353050000,-5858058831389080131816000,-5684652636647155721550000,2935638938379130776292500,12650301362501599425603975],#[-1500416803961327256286201920000000,-6820076381642396619482736000000,3843759388163554643777753760000,-10333449063094540332549600000,11647755721707741344781072000,-2923251693290127071526654000,-5218913668229565824520000,8824057364930107079379600,-4429169232257768290191900,560073860204489067712275],#[-648589759179332197553957030400000,786512802763117344352838400000,1474067634498482267168084160000,6018164713608785450320608000,-783000780859320507115632000,-837538428692319469981866000,-8055546744373165131494400,1281192139730081649470400,-125867917880830705179600,0],#[-719964706402776482663449674240000,2181711231523565098980150528000,1636283423642673824235112896000,-1652811539033003862863750400,-2479217308549505794295625600,-929706490706064672860859600,0,3295078825823372932344000,0,0],#[7578575856871331396457364992000,-1125303687838470419473972377600,97602870883948964954375155200,3357817126667049952975829760,-2774983583955411748702823040,192465554216343212978213040,-2530620538232350412040192,7275534047418007434615552,-1700260674124860433089504,103794983013436247368836],#[-35085999337367274983598912000000,-318963630339702499850899200000,-79740907584925624962724800000,-724917341681142045115680000,-362458670840571022557840000,-45307333855071377819730000,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,3295078825823372932344000,0,0],#[0,0,0,0,0,0,0,3295078825823372932344000,0,0],#[0,0,0,0,0,0,0,3295078825823372932344000,0,0]]
private def row32 : Array (Array ℤ) := #[#[-335053133216713911251245593600000,-566077896329592097043873280000,-1513492331664693942615493440000,-2307528465679847873631168000,-4586340398983921038228768000,1362596959790407524243060000,-1165418417010024178601600,-3474500302260546241082400,2064540848167284127641000,8960030532315597973288050],#[-302326222447866157530480691200000,-164869282040333849311132800000,-1734714147442220841728351520000,-561411431285607297210816000,-11090887493422616257394016000,-1779911024475791648268828000,12023432070709058888616000,53451983479002547432266000,98380113715369734166327500,50098888159631575737802875],#[-296258073521495214742360602624000,-469335070184963766367997952000,-1433157922713793623675584256000,3874819238969870149402752000,-22491931308198438145707648000,2557151431270666870696056000,-2770388665835723867088000,156804102860050556230320000,11977210914381538314489000,69416407319377448651607000],#[-304275432428052424196688230400000,-302686571246189388259921920000,-2940476263891543106528198400000,3012792863473662224731776000,8910534133004676080388480000,2557151431270666870696056000,-2811600863589718968768000,-6750404646215663697264000,11977210914381538314489000,69416407319377448651607000],#[-300609954376314978334972032000000,-281887559646096067186723200000,-1543700937574580580040845600000,2098094877936261290870784000,-15161191505282706651383616000,6343702075755368606698416000,-8124342999153581930184000,47295044767330912952946000,-86247456744429362537473500,46882169548142450307069375],#[-303759719122702926717477043200000,-120534304816960878581337600000,-1761062271968761619529672000000,-355310176712525614996416000,-7587188160245347425067296000,1362596959790407524243060000,1267253071775835960816000,-12567978366689111049684000,2064540848167284127641000,8960030532315597973288050],#[-1055195085661691586773825664000000,-3839450407443126985782873600000,2654034952699269900156876480000,-7267183785548840129296320000,8042530159694757273202656000,-1944106740399845382172812000,-3670294841186282893584000,6092825878556634297880800,-2945616273333099063898200,330403284437180601096450],#[-630044302386723780776911891200000,314010778936912088362531200000,1431918869060735865402072480000,4139232995077477528415184000,668860068985923296906424000,-813590266511781741705723000,2289499904650774236220800,-2173524045356783884564800,70097173779161815486200,0],#[-675756347237693716184115045120000,1090855615761782549490075264000,1535809880085667536782079648000,1348346255526924203915164800,-152232641753039829474292800,-872619250048674736807999800,-2196719217215581954896000,-3295078825823372932344000,0,0],#[-34103591355920991284058142464000,-1825747820064457109146547020800,-8612018019171967495974278400,5767442370415166110940350080,-4475639667539370986544208320,112543417295997302504209320,-4428585941906613221070336,6801042696499441732358016,-1492670708097987938351832,88967128297231069173288],#[-122800997680785462442596192000000,-159481815169851249925449600000,-279093176547239687369536800000,-2537210695883997157904880000,-1268605347941998578952440000,-158575668492749822369055000,0,0,0,0],#[0,956890891019107499552697600000,0,0,0,0,0,0,0,0],#[0,956890891019107499552697600000,0,0,0,0,0,0,0,0],#[0,956890891019107499552697600000,0,0,0,0,0,0,0,0],#[0,956890891019107499552697600000,0,0,0,0,0,0,0,0],#[0,-956890891019107499552697600000,0,2899669366724568180462720000,-2174752025043426135347040000,0,-2196719217215581954896000,3295078825823372932344000,0,0],#[0,-956890891019107499552697600000,0,2899669366724568180462720000,-2174752025043426135347040000,0,-2196719217215581954896000,3295078825823372932344000,0,0],#[0,0,0,0,0,0,0,0,1235654559683764849629000,0]]
private def row33 : Array (Array ℤ) := #[#[-7505152510503307582341619200000,-70776815839139668721823360000,-66947180047579772390530080000,-96127755439319856828576000,-202870242568423552698576000,30188716132603781622870000,-42938338950690650667200,-115815108441013556374800,130958034829053253321500,391875047737790256364725],#[-2745685839713643697436966400000,-8622852489577217075184000000,-70956892789455578569503840000,12354563161282286232288000,-571299965572789868727312000,-141934188196898666915346000,519746803580042427480000,2341246473641953186218000,3997179164841917022832500,1994816086428297015940875],#[-2751979428135433552931094528000,-8394173590375731132463104000,-62853470100388625985879552000,11712529140434560779264000,-943867201812350080801536000,31181854839738045835392000,490101503069214930432000,6623031445477540349256000,40407108544317643128000,2911868976200592134083500],#[-3697824487939919983418572800000,6698807557905617217423360000,-126569154644808056224243200000,5167693956346063414272000,383542892863054715831040000,31181854839738045835392000,-10346008249374365568000,-290562797623526299872000,40407108544317643128000,2911868976200592134083500],#[-2672396289913783130810112000000,-13619867248658619345196800000,-71984232687902274632692800000,125923080413132337823488000,-533062380025519327855872000,197293298673054971539152000,-340620751358215539120000,2002861212467775637068000,-3712536445838847487497000,2082220107913052177138250],#[-2694974556129218390265638400000,-11982485787535680085468800000,-76585250960349696506541600000,86483633133941802446688000,-319695344541392329862352000,30188716132603781622870000,-24971663988066115320000,-469830568965161365962000,130958034829053253321500,391875047737790256364725],#[-33057038142017271932501952000000,-194254247777028069892060800000,74041712712128520432833760000,-294324617843981924078880000,274363125826675114140912000,-40214746832766503311314000,-148648796890899961656000,283599791423671538415600,-60931434595100762592900,5696608352365182777525],#[-13527409925145872194004966400000,-3795288431257020297600000000,25244740529349196211516160000,226606321443725981005248000,3150089397943326847008000,-4969671431065300555596000,118228985070673238361600,59015166805042013966400,1321293596419024628400,0],#[-17518802427761315233190077440000,67752274582502324106259968000,34316087126202475846027776000,-84657013695177048027302400,-76991221116479913757113600,-10123845633822845802477600,33666194899855662144000,37874469262337619912000,0,0],#[8885226866676733361363807232000,-52266040392216078596257689600,15442239206791114130712499200,97188918084699319703784960,-73791585953197631626947840,674923042254856386831840,-58175184786950584184832,76354930032872641742592,-16361770721329851801984,965798966189609307756],#[7259172276696677582813568000000,-21997491747565689644889600000,10998745873782844822444800000,-49994299426285658283840000,-24997149713142829141920000,-3124643714142853642740000,0,0,0,0],#[9678896368928903443751424000000,0,16498118810674267233667200000,0,0,0,0,0,0,0],#[0,-21997491747565689644889600000,0,0,0,0,16833097449927831072000,37874469262337619912000,28405851946753214934000,7101462986688303733500],#[9678896368928903443751424000000,0,16498118810674267233667200000,0,0,0,0,0,0,0],#[9678896368928903443751424000000,0,16498118810674267233667200000,0,0,0,0,0,0,0],#[9678896368928903443751424000000,-43994983495131379289779200000,16498118810674267233667200000,66659065901714211045120000,-49994299426285658283840000,0,-33666194899855662144000,37874469262337619912000,0,0],#[9678896368928903443751424000000,-43994983495131379289779200000,16498118810674267233667200000,66659065901714211045120000,-49994299426285658283840000,0,-33666194899855662144000,37874469262337619912000,0,0],#[0,0,0,0,0,0,0,0,0,7101462986688303733500]]
private def coeffTable : Array (Array (Array ℤ)) := #[row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13,row14,row15,row16,row17,row18,row19,row20,row21,row22,row23,row24,row25,row26,row27,row28,row29,row30,row31,row32,row33]
private def coeffI (n:Fin 34) (i:Fin 18) (k:Fin 10) : ℤ :=
  ((coeffTable.getD n.val #[]).getD i.val #[]).getD k.val 0
private def pivotT : Fin 34 → Fin 18 := ![7,8,8,10,10,11,11,11,13,13,13,14,14,14,14,14,14,14,15,15,15,16,16,16,17,17,17,17,17,17,17,17,17,17]
private def pivotK : Fin 34 → Fin 10 := ![9,8,9,8,9,5,8,9,5,8,9,3,4,5,6,7,8,9,5,8,9,5,8,9,0,1,2,3,4,5,6,7,8,9]
private def owner : Fin 13 → Fin 13 → Fin 18 := ![![0,0,0,0,0,0,0,6,12,13,11,0,0],![0,0,1,0,0,0,1,6,0,0,0,0,0],![0,1,1,3,2,0,1,7,0,0,0,0,0],![0,0,3,3,3,0,0,8,0,0,9,15,16],![0,0,2,3,2,4,2,0,0,0,9,0,0],![0,0,0,0,4,0,4,0,0,0,10,0,0],![0,1,1,0,2,4,1,0,0,0,0,0,0],![6,6,7,8,0,0,0,6,12,0,0,0,17],![12,0,0,0,0,0,0,12,12,13,0,0,0],![13,0,0,0,0,0,0,0,13,13,14,0,0],![11,0,0,9,9,10,0,0,0,14,9,15,0],![0,0,0,15,0,0,0,0,0,0,15,15,16],![0,0,0,16,0,0,0,17,0,0,0,16,16]]
open MvPolynomial
private def powX : Fin 10 → ℕ := ![0,1,0,2,1,0,3,2,1,0]
private def powY : Fin 10 → ℕ := ![0,0,1,0,1,2,0,1,2,3]
private def expn (k:Fin 10) : Fin 2 →₀ ℕ := Finsupp.single 0 (powX k)+Finsupp.single 1 (powY k)
private def poly (c:Fin 10 → ℝ) : MvPolynomial (Fin 2) ℝ := ∑ k, monomial (expn k) (c k)
private def cubic (n:Fin 34) (i:Fin 18) := poly (fun k => (coeffI n i k:ℝ))
private theorem degreePoly (c:Fin 10→ℝ) : (poly c).totalDegree≤3 := by
  apply totalDegree_finsetSum_le
  intro k _
  apply (totalDegree_monomial_le _ _).trans
  change Finsupp.degree (expn k) ≤ 3
  simp only [expn,map_add,Finsupp.degree_single]
  exact (by decide +kernel : ∀ i:Fin 10,powX i+powY i≤3) k
private theorem injExp : Function.Injective expn := by
  have H : ∀ i j:Fin 10,powX i=powX j → powY i=powY j → i=j := by decide +kernel
  intro i j h
  apply H
  · simpa [expn] using DFunLike.congr_fun h 0
  · simpa [expn] using DFunLike.congr_fun h 1
private theorem coeffPoly (c:Fin 10→ℝ) (k:Fin 10) : coeff (expn k) (poly c)=c k := by
  simp [poly,coeff_sum,coeff_monomial,injExp.eq_iff]

private def jet {R:Type*} [CommRing R] (d:Fin 3) (c:Fin 10→R) (x y:R) : R :=
  match d with
  | 0 => c 0+x*(c 1+x*(c 3+x*c 6+y*c 7)+y*(c 4+y*c 8))+y*(c 2+y*(c 5+y*c 9))
  | 1 => c 1+2*x*c 3+y*c 4+3*x^2*c 6+2*x*y*c 7+y^2*c 8
  | 2 => c 2+x*c 4+2*y*c 5+x^2*c 7+2*x*y*c 8+3*y^2*c 9
private def probe (d:Fin 3) (p:MvPolynomial (Fin 2) ℝ) :=
  match d with
  | 0 => p
  | 1 => pderiv 0 p
  | 2 => pderiv 1 p
private theorem evalJet (c:Fin 10→ℝ) (p:P) (d:Fin 3) :
    ev (probe d (poly c)) p=jet d c (p 0) (p 1) := by
  have M (k:Fin 10) : monomial (expn k) (c k)=C (c k)*X 0^powX k*X 1^powY k := by
    rw [expn,monomial_add_single,C_mul_X_pow_eq_monomial]
  fin_cases d <;>
    simp [ev,probe,poly,M,Fin.sum_univ_succ,powX,powY,jet,Derivation.leibniz,Derivation.leibniz_pow] <;> ring

private theorem castJet (d:Fin 3) (c:Fin 10→ℤ) (x y:ℤ) :
    ((jet d c x y:ℤ):ℝ)=jet d (fun k => (c k:ℝ)) (x:ℝ) (y:ℝ) := by
  fin_cases d <;> simp [jet]
private def shift {R:Type*} [CommRing R] (u v t:R) := u+t*(v-u)
private def along {R:Type*} [CommRing R] (d:Fin 3) (c:Fin 10→R) (x y X Y t:R) :=
  jet d c (shift x X t) (shift y Y t)
private theorem castAlong (d:Fin 3) (c:Fin 10→ℤ) (x y X Y t:ℤ) :
    ((along d c x y X Y t:ℤ):ℝ)=along d (fun k => (c k:ℝ)) (x:ℝ) (y:ℝ) (X:ℝ) (Y:ℝ) (t:ℝ) := by
  simp only [along,castJet,shift,Int.cast_add,Int.cast_mul,Int.cast_sub]

set_option maxHeartbeats 4000000 in
private theorem four_samples (d:Fin 3) (c:Fin 10→ℝ) (x y X Y t:ℝ) :
    let f := along d c x y X Y
    6*f t= -(t-1)*(t-2)*(t-3)*f 0+3*t*(t-2)*(t-3)*f 1-
      3*t*(t-1)*(t-3)*f 2+t*(t-1)*(t-2)*f 3 := by
  fin_cases d <;> simp [along,shift,jet] <;> ring
private def samples (n:Fin 34) (i:Fin 18) : Prop :=
  ∀ a b:Fin 3, let v := ids i a; let w := ids i b
    i ≠ owner v w → ∀ r:Fin 4,∀ d:Fin 3,
    along d (coeffI n i) (vx v) (vy v) (vx w) (vy w) (r.val:ℤ) =
    along d (coeffI n (owner v w)) (vx v) (vy v) (vx w) (vy w) (r.val:ℤ)
private instance (n:Fin 34) (i:Fin 18) : Decidable (samples n i) := by unfold samples; infer_instance

set_option maxHeartbeats 3000000 in
private theorem certified (n:Fin 34) (i:Fin 18) : samples n i := by
  fin_cases n
  · exact (by decide +kernel : ∀ j:Fin 18,samples 0 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 1 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 2 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 3 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 4 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 5 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 6 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 7 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 8 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 9 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 10 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 11 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 12 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 13 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 14 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 15 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 16 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 17 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 18 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 19 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 20 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 21 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 22 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 23 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 24 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 25 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 26 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 27 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 28 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 29 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 30 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 31 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 32 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 33 j) i

private theorem match_line (n:Fin 34) (i j:Fin 18) (a b a' b':Fin 3)
    (ha:t i a=t j a') (hb:t i b=t j b') (d:Fin 3) (z:ℝ) :
    let v := ids i a; let w := ids i b
    along d (fun k => (coeffI n i k:ℝ)) (vx v) (vy v) (vx w) (vy w) z =
    along d (fun k => (coeffI n j k:ℝ)) (vx v) (vy v) (vx w) (vy w) z := by
  dsimp only
  have coll (i:Fin 18) (a b:Fin 3) (r:Fin 4) :
      let v := ids i a; let w := ids i b
      along d (coeffI n i) (vx v) (vy v) (vx w) (vy w) (r.val:ℤ) =
      along d (coeffI n (owner v w)) (vx v) (vy v) (vx w) (vy w) (r.val:ℤ) := by
    dsimp only
    by_cases h:i=owner (ids i a) (ids i b)
    · rw [← h]
    · exact certified n i a b h r d
  let v := ids i a; let w := ids i b
  let f (i:Fin 18) := along d (fun k => (coeffI n i k:ℝ)) (vx v) (vy v) (vx w) (vy w)
  have he (r:Fin 4) : f i r.val=f j r.val := by
    have H := coll j a' b' r
    simp only [← injVertex ha,← injVertex hb] at H
    have Hr := congrArg (Int.cast (R:=ℝ)) ((coll i a b r).trans H.symm)
    simpa only [castAlong,Int.cast_natCast] using Hr
  have hi := four_samples d (fun k => (coeffI n i k:ℝ)) (vx v) (vy v) (vx w) (vy w) z
  have hj := four_samples d (fun k => (coeffI n j k:ℝ)) (vx v) (vy v) (vx w) (vy w) z
  change 6*f i z= -(z-1)*(z-2)*(z-3)*f i 0+3*z*(z-2)*(z-3)*f i 1-3*z*(z-1)*(z-3)*f i 2+z*(z-1)*(z-2)*f i 3 at hi
  change 6*f j z= -(z-1)*(z-2)*(z-3)*f j 0+3*z*(z-2)*(z-3)*f j 1-3*z*(z-1)*(z-3)*f j 2+z*(z-1)*(z-2)*f j 3 at hj
  have h0 : f i 0=f j 0 := by simpa using he 0
  have h1 : f i 1=f j 1 := by simpa using he 1
  have h2 : f i 2=f j 2 := he 2
  have h3 : f i 3=f j 3 := he 3
  rw [h0,h1,h2,h3] at hi
  change f i z=f j z
  linarith only [hi,hj]

private theorem match_segment (n:Fin 34) (i j:Fin 18) (a b a' b':Fin 3)
    (ha:t i a=t j a') (hb:t i b=t j b') {p:P} (hp:p∈segment ℝ (t i a) (t i b)) (d:Fin 3) :
    ev (probe d (cubic n i)) p=ev (probe d (cubic n j)) p := by
  obtain ⟨s,u,_,_,hs,hp⟩ := hp
  have ex := congrArg (fun q:P => q 0) hp
  have ey := congrArg (fun q:P => q 1) hp
  have X : p 0=shift (vx (ids i a):ℝ) (vx (ids i b):ℝ) u := by
    change s*(vx _:ℝ)+u*(vx _:ℝ)=p 0 at ex
    unfold shift
    linear_combination -ex+(vx (ids i a):ℝ)*hs
  have Y : p 1=shift (vy (ids i a):ℝ) (vy (ids i b):ℝ) u := by
    change s*(vy _:ℝ)+u*(vy _:ℝ)=p 1 at ey
    unfold shift
    linear_combination -ey+(vy (ids i a):ℝ)*hs
  simpa only [cubic,evalJet,X,Y,along] using (match_line n i j a b a' b' ha hb d u)

private theorem isSpline (n:Fin 34) : cubic n∈splineSet t := by
  refine ⟨fun i => degreePoly _,?_⟩
  intro i j p hp
  by_cases hij:i=j
  · subst j; exact ⟨rfl,fun _ => rfl⟩
  have match_all (d:Fin 3) : ev (probe d (cubic n i)) p=ev (probe d (cubic n j)) p := by
    rcases meets i j hij with h | ⟨a,b,he,h⟩ | ⟨a,b,a',b',_,ha,hb,h⟩
    · rw [h] at hp; exact hp.elim
    · rw [h,Set.mem_singleton_iff] at hp
      subst p
      exact match_segment n i j a a b b he he (left_mem_segment ..) d
    · exact match_segment n i j a b a' b' ha hb (h ▸ hp) d
  exact ⟨match_all 0,fun k => by fin_cases k; exact match_all 1; exact match_all 2⟩

private theorem pivots : ∀ n k:Fin 34,
    (n=k → coeffI n (pivotT k) (pivotK k)≠0) ∧ (n≠k → coeffI n (pivotT k) (pivotK k)=0) := by decide +kernel
private abbrev S := Submodule.span ℝ (splineSet t)
private def B (n:Fin 34) : S := ⟨cubic n,Submodule.subset_span (isSpline n)⟩
private theorem independentB : LinearIndependent ℝ B := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have E := congrArg (fun s:S => coeff (expn (pivotK k)) (s.val (pivotT k))) hc
  change coeff (expn (pivotK k)) (((∑ i,c i • B i):S).val (pivotT k))=coeff _ 0 at E
  simp only [Submodule.coe_sum,Finset.sum_apply,SetLike.val_smul,Pi.smul_apply,coeff_sum,coeff_smul,
    B,cubic,coeffPoly,coeff_zero,smul_eq_mul] at E
  have W (j:Fin 34) (h:j≠k) : c j*(coeffI j (pivotT k) (pivotK k):ℝ)=0 := by
    rw [(pivots j k).2 h]; simp
  rw [Finset.sum_eq_single k (fun j _ h => W j h) (by simp)] at E
  exact (mul_eq_zero.mp E).resolve_right (by exact_mod_cast (pivots k k).1 rfl)
end SplineCounterexample
open SplineCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_72189.main) := by
  intro h
  have ht : IsTriangulation t := ⟨aff_ind,meets,by
    change Nonempty (dom t ≃ₜ Metric.closedBall (0:P) 1)
    rw [domain_eq]
    exact disk⟩
  have he := h 18 t ht
  rw [cardB,cardI,noSing,Set.ncard_empty] at he
  change Module.finrank ℝ S=33 at he
  letI : Module.Finite ℝ S := Module.finite_of_finrank_pos (by omega)
  have hl := independentB.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hl
  omega

end
