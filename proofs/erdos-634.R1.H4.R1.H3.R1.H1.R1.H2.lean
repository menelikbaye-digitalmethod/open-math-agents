import OMAReductions.R_erdos_634_R1_H4_R1_H3_R1_H1_R1

/-!
# Erdos 634, Leaf R1.H4.R1.H3.R1.H1.R1.H2: Beeson-Zhang triquadratic
Built on shared geometry/fan infrastructure from merged sibling proofs of Erdos 634.
-/

section
open scoped ENNReal
namespace EM9
open MeasureTheory Set
abbrev Plane:Type:=EuclideanSpace ℝ (Fin 2)
structure Tri where
 pts:Fin 3→ Plane
 indep:AffineIndependent ℝ pts
namespace Tri
def carrier (T:Tri):Set Plane:=convexHull ℝ (Set.range T.pts)
theorem convex (T:Tri):Convex ℝ T.carrier:=convex_convexHull ℝ _
theorem isCompact (T:Tri):IsCompact T.carrier :=
 (Set.finite_range _).isCompact_convexHull ℝ
theorem measurableSet (T:Tri):MeasurableSet T.carrier:=T.isCompact.measurableSet
theorem nullMeasurableSet (T:Tri):NullMeasurableSet T.carrier volume :=
 T.measurableSet.nullMeasurableSet
theorem volume_frontier (T:Tri):volume (frontier T.carrier)=0 :=
 T.convex.addHaar_frontier volume
theorem affineSpan_eq_top (T:Tri):affineSpan ℝ T.carrier=⊤:=by
 have h:affineSpan ℝ T.carrier=affineSpan ℝ (Set.range T.pts) :=
   affineSpan_convexHull _
 rw[h];exact T.indep.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)
theorem interior_nonempty (T:Tri):(interior T.carrier).Nonempty :=
 T.convex.interior_nonempty_iff_affineSpan_eq_top.mpr T.affineSpan_eq_top
end Tri
structure Dissection (N:ℕ) where
 target:Tri
 tile:Fin N→ Tri
 covers:(⋃ i,(tile i).carrier)=target.carrier
 interiors_disjoint:
   Pairwise fun i j=>Disjoint (interior (tile i).carrier) (interior (tile j).carrier)
namespace Dissection
variable {N:ℕ}
end Dissection
noncomputable def cornerAngle (p q r:Plane):ℝ :=
 EuclideanGeometry.angle (V:=Plane) p q r
theorem cornerAngle_sum (T:Tri):
   cornerAngle (T.pts 1) (T.pts 0) (T.pts 2)
     + cornerAngle (T.pts 2) (T.pts 1) (T.pts 0)
     + cornerAngle (T.pts 0) (T.pts 2) (T.pts 1)=Real.pi:=by
 have h10:T.pts 1≠T.pts 0:=by intro h;have:(1:Fin 3)=0:=T.indep.injective h;exact absurd this (by decide)
 have key:=EuclideanGeometry.angle_add_angle_add_angle_eq_pi
   (V:=Plane) (p₁:=T.pts 0) (p₂:=T.pts 1) (T.pts 2) h10
 unfold cornerAngle;rw[EuclideanGeometry.angle_comm (V:=Plane) (T.pts 1) (T.pts 0) (T.pts 2),EuclideanGeometry.angle_comm (V:=Plane) (T.pts 2) (T.pts 1) (T.pts 0),EuclideanGeometry.angle_comm (V:=Plane) (T.pts 0) (T.pts 2) (T.pts 1)];linarith[key]
def HasAngleSums {N:ℕ} (D:Dissection N) (angleAt:Plane→ Fin N→ℝ):Prop :=
 (∀ v∈interior D.target.carrier,∑ i,angleAt v i=2*Real.pi) ∧
 (∀ v∈frontier D.target.carrier,v∉Set.range D.target.pts→∑ i,angleAt v i=Real.pi) ∧
 (∀ k:Fin 3,∑ i,angleAt (D.target.pts k) i
   = cornerAngle (D.target.pts (k+1)) (D.target.pts k) (D.target.pts (k+2)))
noncomputable def Tri.basis (T:Tri):AffineBasis (Fin 3) ℝ Plane :=
 AffineBasis.mk T.pts T.indep (by
   have:=T.affineSpan_eq_top
   rwa[Tri.carrier,affineSpan_convexHull] at this)
theorem Tri.carrier_eq_nonneg_coord (T:Tri):
   T.carrier={y | ∀ i,0 ≤ T.basis.coord i y}:=by
 have h:Set.range T.pts=Set.range (T.basis:Fin 3→ Plane):=rfl;rw[Tri.carrier,h];exact T.basis.convexHull_eq_nonneg_coord
theorem Tri.inter_ball_eq_halfplane (T:Tri) (k:Fin 3) {x:Plane} (h1:0 < T.basis.coord (k+1) x) (h2:0 < T.basis.coord (k+2) x):
   ∃ r > 0,T.carrier∩Metric.ball x r
          = {y | 0 ≤ T.basis.coord k y}∩Metric.ball x r:=by
 have hfin:∀ j i:Fin 3,i=j∨i=j+1∨i=j+2:=by decide
 have hc1:Continuous (T.basis.coord (k+1)):=AffineMap.continuous_of_finiteDimensional _;have hc2:Continuous (T.basis.coord (k+2)):=AffineMap.continuous_of_finiteDimensional _;have hopen:IsOpen {y | 0 < T.basis.coord (k+1) y∧0 < T.basis.coord (k+2) y} :=
   (isOpen_lt continuous_const hc1).inter (isOpen_lt continuous_const hc2)
 obtain⟨r,hr,hball⟩:=Metric.isOpen_iff.mp hopen x ⟨h1,h2⟩;refine⟨r,hr,?_⟩
 ext y;simp only[Set.mem_inter_iff,Set.mem_setOf_eq,T.carrier_eq_nonneg_coord];constructor
 · rintro⟨hy,hyb⟩;exact⟨hy k,hyb⟩
 · rintro⟨hyk,hyb⟩
   refine⟨fun i=>?_,hyb⟩
   obtain⟨hp1,hp2⟩:=hball hyb;rcases hfin k i with rfl | rfl | rfl
   · exact hyk
   · exact hp1.le
   · exact hp2.le
theorem Tri.ball_subset_of_pos (T:Tri) {x:Plane} (hpos:∀ i,0 < T.basis.coord i x):
   ∃ r > 0,Metric.ball x r⊆T.carrier:=by
 have hopen:IsOpen {y:Plane | ∀ i,0 < T.basis.coord i y}:=by
   have:{y:Plane | ∀ i,0 < T.basis.coord i y}=⋂ i,{y | 0 < T.basis.coord i y}:=by ext y;simp[Set.mem_iInter]
   rw[this];exact isOpen_iInter_of_finite fun i =>
     isOpen_lt continuous_const (AffineMap.continuous_of_finiteDimensional _)
 obtain⟨r,hr,hball⟩:=Metric.isOpen_iff.mp hopen x hpos;refine⟨r,hr,fun y hy=>?_⟩
 rw[T.carrier_eq_nonneg_coord];exact fun i=>(hball hy i).le
theorem Tri.ball_disjoint_of_neg (T:Tri) {x:Plane} {k:Fin 3} (hneg:T.basis.coord k x < 0):
   ∃ r > 0,Metric.ball x r∩T.carrier=∅:=by
 have hopen:IsOpen {y:Plane | T.basis.coord k y < 0} :=
   isOpen_lt (AffineMap.continuous_of_finiteDimensional _) continuous_const
 obtain⟨r,hr,hball⟩:=Metric.isOpen_iff.mp hopen x hneg;refine⟨r,hr,Set.eq_empty_iff_forall_notMem.mpr ?_⟩
 rintro y ⟨hy1,hy2⟩
 rw[T.carrier_eq_nonneg_coord] at hy2;exact absurd (hy2 k) (not_le.mpr (hball hy1))
theorem volume_halfspace_inter_ball (L:Plane →ₗ[ℝ] ℝ) (hL:L≠0) (r:ℝ):
   2*volume ({v:Plane | 0 ≤ L v}∩Metric.ball 0 r)=volume (Metric.ball (0:Plane) r):=by
 classical
 have hcont:Continuous L:=L.continuous_of_finiteDimensional;set A:Set Plane:={v | 0 ≤ L v}∩Metric.ball 0 r with hAdef;set B:Set Plane:={v | L v ≤ 0}∩Metric.ball 0 r with hBdef;have hBmeas:MeasurableSet B :=
   ((isClosed_le hcont continuous_const).measurableSet).inter Metric.isOpen_ball.measurableSet
 have hBA:B=(fun v:Plane=>(-1:ℝ)•v) ⁻¹' A:=by ext v;simp only[hAdef,hBdef,Set.mem_preimage,Set.mem_inter_iff,Set.mem_setOf_eq,Metric.mem_ball,dist_zero_right,neg_one_smul,map_neg,norm_neg,neg_nonneg]
 have hvolB:volume B=volume A:=by
   rw[hBA,Measure.addHaar_preimage_smul volume (by norm_num:(-1:ℝ)≠0)]
   simp
 have hunion:A∪B=Metric.ball (0:Plane) r:=by
   ext v;constructor
   · rintro (⟨_,h⟩ | ⟨_,h⟩)<;>exact h
   · intro hv;rcases le_total (0:ℝ) (L v) with h | h
     · exact Or.inl ⟨h,hv⟩
     · exact Or.inr ⟨h,hv⟩
 have hker:LinearMap.ker L≠⊤:=fun h=>hL (LinearMap.ker_eq_top.mp h);have hinter:volume (A∩B)=0:=by
   refine measure_mono_null (fun v hv=>?_) (Measure.addHaar_submodule volume _ hker)
   exact le_antisymm hv.2.1 hv.1.1
 have hie:=measure_union_add_inter (μ:=volume) A hBmeas;rw[hunion,hinter,hvolB,add_zero] at hie;rw[hie,two_mul]
theorem volume_halfplane_inter_ball_at (g:Plane →ᵃ[ℝ] ℝ) (hL:g.linear≠0) {x:Plane} (hx:g x=0) (r:ℝ):
   2*volume ({y:Plane | 0 ≤ g y}∩Metric.ball x r)=volume (Metric.ball x r):=by
 have hg:∀ v:Plane,g (x+v)=g.linear v:=by
   intro v;have h:=g.map_vadd x v
   simpa[add_comm,hx] using h
 have hballpre:(fun v:Plane=>x+v) ⁻¹' Metric.ball x r=Metric.ball 0 r:=by ext v;simp[Metric.mem_ball,dist_eq_norm,dist_zero_right]
 have hpre:(fun v:Plane=>x+v) ⁻¹' ({y:Plane | 0 ≤ g y}∩Metric.ball x r)
           = {v:Plane | 0 ≤ g.linear v}∩Metric.ball 0 r:=by
   rw[Set.preimage_inter,hballpre];congr 1;ext v;simp only[Set.mem_preimage,Set.mem_setOf_eq,hg]
 calc 2*volume ({y:Plane | 0 ≤ g y}∩Metric.ball x r)
     = 2*volume ((fun v:Plane=>x+v) ⁻¹' ({y:Plane | 0 ≤ g y}∩Metric.ball x r)):=by
       rw[measure_preimage_add]
   _ = 2*volume ({v:Plane | 0 ≤ g.linear v}∩Metric.ball 0 r):=by rw[hpre]
   _ = volume (Metric.ball (0:Plane) r):=volume_halfspace_inter_ball _ hL r
   _ = volume (Metric.ball x r):=by rw[←hballpre,measure_preimage_add]
theorem Tri.coord_linear_ne_zero (T:Tri) (k:Fin 3):(T.basis.coord k).linear≠0:=by
 intro h;have hne:∀ j:Fin 3,j≠j+1:=by decide
 have e1:T.basis.coord k (T.pts k)=1:=T.basis.coord_apply_eq k;have e2:T.basis.coord k (T.pts (k+1))=0:=T.basis.coord_apply_ne (hne k);have hdiff:T.basis.coord k (T.pts k) - T.basis.coord k (T.pts (k+1))=0:=by
   have hv:=(T.basis.coord k).linearMap_vsub (T.pts k) (T.pts (k+1));rw[h] at hv
   simpa using hv.symm
 rw[e1,e2] at hdiff;norm_num at hdiff
theorem inter_ball_mono {A B:Set Plane} {x:Plane} {r:ℝ} (h:A∩Metric.ball x r=B∩Metric.ball x r) {r' : ℝ} (hr' : r' ≤ r):
   A∩Metric.ball x r' = B∩Metric.ball x r' := by
 have hsub:Metric.ball x r' ⊆ Metric.ball x r:=Metric.ball_subset_ball hr';ext y;simp only[Set.mem_inter_iff];constructor
 · rintro⟨hy,hb⟩;exact⟨((Set.ext_iff.mp h y).mp ⟨hy,hsub hb⟩).1,hb⟩
 · rintro⟨hy,hb⟩;exact⟨((Set.ext_iff.mp h y).mpr ⟨hy,hsub hb⟩).1,hb⟩
theorem Tri.volume_inter_ball_edge (T:Tri) (k:Fin 3) {x:Plane} (h0:T.basis.coord k x=0) (h1:0 < T.basis.coord (k+1) x) (h2:0 < T.basis.coord (k+2) x):
   ∃ r > 0,∀ r', 0 < r' → r' ≤ r→2*volume (T.carrier∩Metric.ball x r')=volume (Metric.ball x r'):=by
 obtain⟨r,hr,hEq⟩:=T.inter_ball_eq_halfplane k h1 h2;refine⟨r,hr,fun r' _ hle=>?_⟩
 rw[inter_ball_mono hEq hle];exact volume_halfplane_inter_ball_at (T.basis.coord k) (T.coord_linear_ne_zero k) h0 r'
theorem Tri.volume_inter_ball_interior (T:Tri) {x:Plane} (hpos:∀ i,0 < T.basis.coord i x):
   ∃ r > 0,∀ r', 0 < r' → r' ≤ r→ volume (T.carrier∩Metric.ball x r')=volume (Metric.ball x r'):=by
 obtain⟨r,hr,hsub⟩:=T.ball_subset_of_pos hpos;refine⟨r,hr,fun r' _ hle=>?_⟩
 congr 1;exact Set.inter_eq_self_of_subset_right
   (fun y hy=>hsub (Metric.ball_subset_ball hle hy))
theorem Tri.volume_inter_ball_exterior (T:Tri) {x:Plane} {k:Fin 3} (hneg:T.basis.coord k x < 0):
   ∃ r > 0,∀ r', 0 < r' → r' ≤ r→ volume (T.carrier∩Metric.ball x r')=0:=by
 obtain⟨r,hr,hemp⟩:=T.ball_disjoint_of_neg hneg;refine⟨r,hr,fun r' _ hle=>?_⟩
 have:T.carrier∩Metric.ball x r' = ∅:=by
   rw[Set.eq_empty_iff_forall_notMem]
   rintro y ⟨hy1,hy2⟩
   have:y∈Metric.ball x r∩T.carrier:=⟨Metric.ball_subset_ball hle hy2,hy1⟩;rw[hemp] at this;exact this
 rw[this,measure_empty]
theorem Tri.eq_vertex_of_two_coords_zero (T:Tri) {x:Plane} {j k:Fin 3} (hjk:j≠k) (hj:T.basis.coord j x=0) (hk:T.basis.coord k x=0):
   ∃ m,x=T.pts m:=by
 classical
 have key:∀ u v:Fin 3,u≠v→∃ m:Fin 3,m≠u∧m≠v∧∀ b:Fin 3,b≠m→ b=u∨b=v:=by decide
 obtain⟨m,hmj,hmk,hall⟩:=key j k hjk;have hzero:∀ b:Fin 3,b≠m→ T.basis.coord b x=0:=by
   intro b hb;rcases hall b hb with rfl | rfl
   · exact hj
   · exact hk
 have hm:T.basis.coord m x=1:=by
   rw[←T.basis.sum_coord_apply_eq_one x];exact (Finset.sum_eq_single_of_mem m (Finset.mem_univ m)
     (fun b _ hb=>hzero b hb)).symm
 refine⟨m,T.basis.ext_elem (fun i=>?_)⟩
 by_cases hi:i=m
 · rw[hi,hm];exact (T.basis.coord_apply_eq m).symm
 · rw[hzero i hi];exact (T.basis.coord_apply_ne hi).symm
theorem Tri.classify (T:Tri) {x:Plane} (hx:∀ k,x≠T.pts k):
   (∀ i,0 < T.basis.coord i x)
 ∨ (∃ k,T.basis.coord k x=0∧∀ j,j≠k→0 < T.basis.coord j x)
 ∨ (∃ k,T.basis.coord k x < 0):=by
 classical
 by_cases hneg:∃ k,T.basis.coord k x < 0
 · exact Or.inr (Or.inr hneg)
 push_neg at hneg
 by_cases hpos:∀ i,0 < T.basis.coord i x
 · exact Or.inl hpos
 push_neg at hpos
 obtain⟨k,hk⟩:=hpos;have hk0:T.basis.coord k x=0:=le_antisymm hk (hneg k);refine Or.inr (Or.inl ⟨k,hk0,fun j hj=>?_⟩)
 rcases(hneg j).lt_or_eq with h | h
 · exact h
 · 
   exact absurd (T.eq_vertex_of_two_coords_zero hj h.symm hk0) (by rintro⟨m,rfl⟩;exact hx m rfl)
theorem exists_common_radius {N:ℕ} (hN:0 < N) (f:Fin N→ℝ) (hf:∀ i,0 < f i):
   ∃ r > 0,∀ i,r ≤ f i:=by
 have hne:(Finset.univ:Finset (Fin N)).Nonempty:=⟨⟨0,hN⟩,Finset.mem_univ _⟩;refine⟨Finset.univ.inf' hne f,?_,fun i=>Finset.inf'_le _ (Finset.mem_univ i)⟩
 rw[gt_iff_lt,Finset.lt_inf'_iff];exact fun i _=>hf i
noncomputable def Tri.det (T:Tri):ℝ :=
 (T.pts 1 - T.pts 0) 0*(T.pts 2 - T.pts 0) 1 - (T.pts 1 - T.pts 0) 1*(T.pts 2 - T.pts 0) 0
def cross (u v:Plane):ℝ:=u 0*v 1 - u 1*v 0
@[simp] theorem cross_neg_left (u v:Plane):cross (-u) v=- cross u v:=by simp only[cross];simp;ring
@[simp] theorem cross_self (u:Plane):cross u u=0:=by simp only[cross];ring
@[simp] theorem cross_zero_right (u:Plane):cross u 0=0:=by simp only[cross];simp
theorem cross_add_right (u v w:Plane):cross u (v+w)=cross u v+cross u w:=by simp only[cross];simp;ring
theorem cross_smul_right (t:ℝ) (u v:Plane):cross u (t•v)=t*cross u v:=by simp only[cross];simp;ring
theorem cross_sum_right {n:ℕ} (u:Plane) (g:Fin n→ Plane):
   cross u (∑ i,g i)=∑ i,cross u (g i):=by
 classical
 induction n with
 | zero=>simp
 | succ m ih =>
     rw[Fin.sum_univ_castSucc,cross_add_right,ih,Fin.sum_univ_castSucc]
theorem Tri.det_cyclic (T:Tri) (k:Fin 3):
   cross (T.pts (k+1) - T.pts k) (T.pts (k+2) - T.pts k)=T.det:=by
 fin_cases k<;>simp[cross,Tri.det]<;>ring
theorem Tri.coord_mul_det (T:Tri) (k:Fin 3) (y:Plane):
   T.basis.coord (k+2) y*T.det=cross (T.pts (k+1) - T.pts k) (y - T.pts k):=by
 have hsum:∑ i,T.basis.coord i y=1:=T.basis.sum_coord_apply_eq_one y;have hy:∑ i,T.basis.coord i y•T.pts i=y:=T.basis.linear_combination_coord_eq_self y;have hdec:y - T.pts k=∑ i,T.basis.coord i y•(T.pts i - T.pts k):=by simp only[smul_sub,Finset.sum_sub_distrib,hy,←Finset.sum_smul,hsum,one_smul]
 rw[hdec,cross_sum_right];have hk:cross (T.pts (k+1) - T.pts k) (T.pts k - T.pts k)=0:=by simp
 have hk1:cross (T.pts (k+1) - T.pts k) (T.pts (k+1) - T.pts k)=0:=cross_self _;have hk2:=T.det_cyclic k;have hfin:∀ j:Fin 3,j=k∨j=k+1∨j=k+2:=by
   have:∀ u v:Fin 3,v=u∨v=u+1∨v=u+2:=by decide
   exact fun j=>this k j
 rw[Finset.sum_eq_single (k+2)]
 · rw[cross_smul_right,hk2]
 · intro j _ hj;rcases hfin j with rfl | rfl | rfl
   · rw[cross_smul_right,hk,mul_zero]
   · rw[cross_smul_right,hk1,mul_zero]
   · exact absurd rfl hj
 · intro h;exact absurd (Finset.mem_univ _) h
theorem Tri.det_ne_zero (T:Tri):T.det≠0:=by
 intro h;have hall:∀ w:Plane,cross (T.pts 1 - T.pts 0) w=0:=by intro w;have hid:=T.coord_mul_det 0 (T.pts 0+w);simp only[h,mul_zero,add_sub_cancel_left] at hid;exact hid.symm
 have h0:(T.pts 1 - T.pts 0) 0=0:=by
   have hw:=hall (EuclideanSpace.single 1 (1:ℝ))
   simpa[cross] using hw
 have h1:(T.pts 1 - T.pts 0) 1=0:=by have hw:=hall (EuclideanSpace.single 0 (1:ℝ));simp[cross] at hw;simp only[PiLp.sub_apply];linarith
 have hzero:T.pts 1 - T.pts 0=0:=by
   ext i;fin_cases i
   · simpa using h0
   · simpa using h1
 have hne:(0:Fin 3)≠1:=by decide
 exact hne (T.indep.injective (sub_eq_zero.mp hzero).symm)
end EM9
end
section
namespace EM9
open MeasureTheory Set
theorem cross_sub_right (u a b:Plane):cross u (a - b)=cross u a - cross u b:=by simp only[cross,PiLp.sub_apply];ring
theorem cross_smul_left (t:ℝ) (u v:Plane):cross (t•u) v=t*cross u v:=by simp only[cross,PiLp.smul_apply,smul_eq_mul];ring
theorem parallel_of_cross_eq_zero {a b:Plane} (ha:a≠0) (h:cross a b=0):
   ∃ τ:ℝ,b=τ•a:=by
 have hcomp:a 0≠0∨a 1≠0:=by
   by_contra hc
   push_neg at hc
   exact ha (by ext i;fin_cases i<;>simp[hc.1,hc.2])
 simp only[cross] at h;rcases hcomp with h0 | h1
 · refine⟨b 0/a 0,?_⟩
   have key0:b 0=b 0/a 0*a 0:=by field_simp
   have key1:b 1=b 0/a 0*a 1:=by field_simp;linear_combination h
   ext i
   fin_cases i
   · simpa[smul_eq_mul] using key0
   · simpa[smul_eq_mul] using key1
 · refine⟨b 1/a 1,?_⟩
   have key0:b 0=b 1/a 1*a 0:=by field_simp;linear_combination -h
   have key1:b 1=b 1/a 1*a 1:=by field_simp
   ext i
   fin_cases i
   · simpa[smul_eq_mul] using key0
   · simpa[smul_eq_mul] using key1
theorem move_in_ball {x v:Plane} (hv:v≠0) {r:ℝ} (hr:0 < r):
   x+(r/(2*‖v‖))•v∈Metric.ball x r∧0 < r/(2*‖v‖):=by
 have hvpos:0 < ‖v‖:=norm_pos_iff.mpr hv;have htpos:0 < r/(2*‖v‖):=by positivity
 refine⟨?_,htpos⟩
 rw[Metric.mem_ball,dist_eq_norm];have hxy:x+(r/(2*‖v‖))•v - x=(r/(2*‖v‖))•v:=by abel
 rw[hxy,norm_smul,Real.norm_eq_abs,abs_of_pos htpos];have hval:r/(2*‖v‖)*‖v‖=r/2:=by field_simp
 rw[hval];linarith
theorem Tri.interior_coord_pos (T:Tri) {y:Plane} (hy:y∈interior T.carrier):
   ∀ j,0 < T.basis.coord j y:=by
 intro j;have hnn:0 ≤ T.basis.coord j y:=by have hmem:=interior_subset hy;rw[T.carrier_eq_nonneg_coord] at hmem;exact hmem j
 rcases hnn.lt_or_eq with h | h
 · exact h
 · exfalso;obtain⟨r,hr,hball⟩:=Metric.isOpen_iff.mp isOpen_interior y hy
   obtain⟨w,hw⟩:∃ w,(T.basis.coord j).linear w≠0:=by
     by_contra hc
     push_neg at hc
     exact T.coord_linear_ne_zero j (LinearMap.ext fun w=>by simpa using hc w)
   obtain⟨v,hv⟩:∃ v,(T.basis.coord j).linear v < 0:=by
     rcases lt_or_gt_of_ne hw with h' | h'
     · exact⟨w,h'⟩
     · exact⟨-w,by rw[map_neg];linarith⟩
   have hvne:v≠0:=by
     rintro rfl
     rw[map_zero] at hv;exact absurd hv (lt_irrefl 0)
   obtain⟨hmem,htpos⟩:=move_in_ball (x:=y) hvne hr;have hin:y+(r/(2*‖v‖))•v∈T.carrier:=interior_subset (hball hmem);rw[T.carrier_eq_nonneg_coord] at hin;have hcoord:T.basis.coord j (y+(r/(2*‖v‖))•v)
       = (T.basis.coord j).linear ((r/(2*‖v‖))•v)+T.basis.coord j y:=by
     have h1:=(T.basis.coord j).map_vadd y ((r/(2*‖v‖))•v);simp only[vadd_eq_add] at h1;rw[add_comm ((r/(2*‖v‖))•v) y] at h1;exact h1
   have hneg:T.basis.coord j (y+(r/(2*‖v‖))•v) < 0:=by rw[hcoord,map_smul,smul_eq_mul,h.symm,add_zero];exact mul_neg_of_pos_of_neg htpos hv
   exact absurd (hin j) (not_le.mpr hneg)
end EM9
end
section
open MeasureTheory Set
namespace Erdos634.SectorArea
def polarBox (θ:ℝ):Set (ℝ×ℝ):=Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) θ
def sector (θ:ℝ):Set (ℝ×ℝ):=polarCoord.symm '' polarBox θ
theorem polarBox_subset_target {θ:ℝ} (hθ' : θ < Real.pi):
   polarBox θ⊆polarCoord.target:=by
 rintro⟨r,φ⟩ ⟨⟨hr0,hr1⟩,hφ0,hφθ⟩
 exact⟨hr0,by linarith[Real.pi_pos],by linarith⟩
theorem lintegral_id_Ioo:∫⁻ r in Ioo (0:ℝ) 1,ENNReal.ofReal r=ENNReal.ofReal (1/2):=by
 have hmeas:MeasurableSet (Ioo (0:ℝ) 1):=measurableSet_Ioo;have hint:IntegrableOn (fun r:ℝ=>r) (Ioo (0:ℝ) 1) :=
   (continuous_id.integrableOn_Icc).mono_set Ioo_subset_Icc_self
 have hnn:0 ≤ᵐ[volume.restrict (Ioo (0:ℝ) 1)] fun r:ℝ=>r:=by filter_upwards [ae_restrict_mem hmeas] with r hr using le_of_lt hr.1
 rw[←ofReal_integral_eq_lintegral_ofReal hint hnn];congr 1;rw[←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by norm_num:(0:ℝ) ≤ 1),integral_id]
 norm_num
theorem lintegral_jacobian {θ:ℝ} (hθ:0 ≤ θ):
   ∫⁻ p in polarBox θ,ENNReal.ofReal p.1=ENNReal.ofReal (θ/2):=by
 have hprod:(volume:Measure (ℝ×ℝ)).restrict (polarBox θ)
     = ((volume.restrict (Ioo (0:ℝ) 1)).prod (volume.restrict (Ioo (0:ℝ) θ))):=by
   rw[Measure.prod_restrict,polarBox,←Measure.volume_eq_prod]
 rw[hprod,MeasureTheory.lintegral_prod _ (by fun_prop)]
 have hinner:∀ r:ℝ,∫⁻ _ in Ioo (0:ℝ) θ,ENNReal.ofReal r
     = ENNReal.ofReal r*ENNReal.ofReal θ:=by
   intro r;rw[MeasureTheory.setLIntegral_const,Real.volume_Ioo];congr 1;rw[ENNReal.ofReal_eq_ofReal_iff (by linarith) hθ]
   ring
 simp_rw [hinner]
 rw[MeasureTheory.lintegral_mul_const _ (by fun_prop),lintegral_id_Ioo,←ENNReal.ofReal_mul (by norm_num)]
 congr 1;ring
theorem volume_sector {θ:ℝ} (hθ:0 ≤ θ) (hθ' : θ < Real.pi):
   volume (sector θ)=ENNReal.ofReal (θ/2):=by
 have hsub:=polarBox_subset_target hθ';have hboxOpen:IsOpen (polarBox θ):=isOpen_Ioo.prod isOpen_Ioo;have hbox:MeasurableSet (polarBox θ):=hboxOpen.measurableSet;have hsec:MeasurableSet (sector θ) :=
   (OpenPartialHomeomorph.isOpen_image_symm_of_subset_target polarCoord hboxOpen hsub).measurableSet
 have key:=lintegral_comp_polarCoord_symm ((sector θ).indicator (fun _=>(1:ENNReal)));rw[lintegral_indicator hsec,setLIntegral_one] at key;have hpt:∀ p∈polarCoord.target,ENNReal.ofReal p.1•(sector θ).indicator (fun _=>(1:ENNReal)) (polarCoord.symm p)
       = (polarBox θ).indicator (fun q=>ENNReal.ofReal q.1) p:=by
   intro p hp
   by_cases hpb:p∈polarBox θ
   · have hmem:polarCoord.symm p∈sector θ:=mem_image_of_mem _ hpb;rw[Set.indicator_of_mem hmem,Set.indicator_of_mem hpb,smul_eq_mul,mul_one]
   · have hnot:polarCoord.symm p∉sector θ:=by
       rintro⟨q,hq,hqp⟩
       exact hpb (polarCoord.symm.injOn (hsub hq) hp hqp ▸ hq)
     rw[Set.indicator_of_notMem hnot,Set.indicator_of_notMem hpb,smul_zero]
 rw[setLIntegral_congr_fun polarCoord.open_target.measurableSet hpt,setLIntegral_indicator hbox,Set.inter_eq_self_of_subset_left hsub,lintegral_jacobian hθ] at key;exact key.symm
end Erdos634.SectorArea
end
section
open Set Real
namespace Erdos634.Wedge
def polarBox (θ:ℝ):Set (ℝ×ℝ):=Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) θ
def sector (θ:ℝ):Set (ℝ×ℝ):=polarCoord.symm '' polarBox θ
theorem symm_apply (r φ:ℝ):polarCoord.symm (r,φ)=(r*Real.cos φ,r*Real.sin φ):=rfl
theorem sector_subset_halfplanes {θ:ℝ} (hπ:θ < Real.pi):
   sector θ⊆{p:ℝ×ℝ | p.1^2+p.2^2 < 1}
            ∩ {p:ℝ×ℝ | 0 < p.2}
            ∩ {p:ℝ×ℝ | 0 < Real.sin θ*p.1 - Real.cos θ*p.2}:=by
 rintro _ ⟨⟨r,φ⟩,⟨hr,hφ⟩,rfl⟩
 obtain⟨hr0,hr1⟩:=hr;obtain⟨hφ0,hφθ⟩:=hφ;have hφπ:φ < Real.pi:=lt_trans hφθ hπ;have hsinφ:0 < Real.sin φ:=Real.sin_pos_of_pos_of_lt_pi hφ0 hφπ;rw[symm_apply];simp only[Set.mem_inter_iff,Set.mem_setOf_eq];refine⟨⟨?_,?_⟩,?_⟩
 · 
   have:(r*Real.cos φ)^2+(r*Real.sin φ)^2=r^2:=by have:=Real.sin_sq_add_cos_sq φ;nlinarith[this]
   rw[this];nlinarith
 · 
   exact mul_pos hr0 hsinφ
 · 
   have hexp:Real.sin θ*(r*Real.cos φ) - Real.cos θ*(r*Real.sin φ)
       = r*Real.sin (θ - φ):=by
     rw[Real.sin_sub];ring
   rw[hexp];have:0 < Real.sin (θ - φ) :=
     Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith[Real.pi_pos])
   exact mul_pos hr0 this
theorem pos_of_sin_pos {x:ℝ} (hlo:-Real.pi < x) (hs:0 < Real.sin x):0 < x:=by
 by_contra h
 simp only[not_lt] at h;have:Real.sin x ≤ 0:=by
   rcases eq_or_lt_of_le h with rfl | hneg
   · simp
   · have h1:0 < -x:=by linarith
     have h2:-x < Real.pi:=by linarith
     have:=Real.sin_pos_of_pos_of_lt_pi h1 h2;rw[Real.sin_neg] at this;linarith
 linarith
theorem halfplanes_subset_sector {θ:ℝ} (h0:0 < θ) (hπ:θ < Real.pi):
   {p:ℝ×ℝ | p.1^2+p.2^2 < 1}
     ∩ {p:ℝ×ℝ | 0 < p.2}
     ∩ {p:ℝ×ℝ | 0 < Real.sin θ*p.1 - Real.cos θ*p.2}⊆sector θ:=by
 rintro p ⟨⟨hball,hy⟩,hwedge⟩
 simp only[Set.mem_setOf_eq] at hball hy hwedge;have hsrc:p∈polarCoord.source:=Or.inr (by simpa using ne_of_gt hy)
 set q:=polarCoord p with hq;have hinv:polarCoord.symm q=p:=polarCoord.left_inv hsrc;have hqt:q∈polarCoord.target:=polarCoord.map_source hsrc;obtain⟨hr,hφ⟩:=hqt;simp only[Set.mem_Ioi] at hr;simp only[Set.mem_Ioo] at hφ;have hp1:p.1=q.1*Real.cos q.2:=by rw[←hinv];rfl
 have hp2:p.2=q.1*Real.sin q.2:=by rw[←hinv];rfl
 have hsinφ:0 < Real.sin q.2:=by
   by_contra h
   simp only[not_lt] at h;rw[hp2] at hy;nlinarith
 have hφpos:0 < q.2:=pos_of_sin_pos hφ.1 hsinφ;have hkey:Real.sin θ*p.1 - Real.cos θ*p.2=q.1*Real.sin (θ - q.2):=by rw[hp1,hp2,Real.sin_sub];ring
 have hsinsub:0 < Real.sin (θ - q.2):=by
   by_contra h
   simp only[not_lt] at h;rw[hkey] at hwedge;nlinarith
 have hφθ:q.2 < θ:=by
   have:=pos_of_sin_pos (by linarith[hφ.2]) hsinsub
   linarith
 have hrad:q.1 < 1:=by
   have hsq:q.1^2=p.1^2+p.2^2:=by rw[hp1,hp2];nlinarith[Real.sin_sq_add_cos_sq q.2]
   nlinarith
 exact⟨q,⟨⟨hr,hrad⟩,⟨hφpos,hφθ⟩⟩,hinv⟩
theorem sector_eq_halfplanes {θ:ℝ} (h0:0 < θ) (hπ:θ < Real.pi):
   sector θ={p:ℝ×ℝ | p.1^2+p.2^2 < 1}
            ∩ {p:ℝ×ℝ | 0 < p.2}
            ∩ {p:ℝ×ℝ | 0 < Real.sin θ*p.1 - Real.cos θ*p.2} :=
 Set.Subset.antisymm (sector_subset_halfplanes hπ) (halfplanes_subset_sector h0 hπ)
end Erdos634.Wedge
end
section
open MeasureTheory Set
namespace Erdos634.E2Join
theorem sector_agree (θ:ℝ):Wedge.sector θ=SectorArea.sector θ:=rfl
theorem volume_halfplane_wedge {θ:ℝ} (h0:0 < θ) (hπ:θ < Real.pi):
   volume ({p:ℝ×ℝ | p.1^2+p.2^2 < 1}
         ∩ {p:ℝ×ℝ | 0 < p.2}
         ∩ {p:ℝ×ℝ | 0 < Real.sin θ*p.1 - Real.cos θ*p.2})
     = ENNReal.ofReal (θ/2):=by
 rw[←Wedge.sector_eq_halfplanes h0 hπ,sector_agree];exact SectorArea.volume_sector (le_of_lt h0) hπ
def toPair (p:EuclideanSpace ℝ (Fin 2)):ℝ×ℝ :=
 MeasurableEquiv.finTwoArrow (WithLp.ofLp p)
theorem measurePreserving_toPair:MeasurePreserving toPair :=
 (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
def wedge (θ:ℝ):Set (EuclideanSpace ℝ (Fin 2)) :=
 toPair ⁻¹' ({p:ℝ×ℝ | p.1^2+p.2^2 < 1}
           ∩ {p:ℝ×ℝ | 0 < p.2}
           ∩ {p:ℝ×ℝ | 0 < Real.sin θ*p.1 - Real.cos θ*p.2})
theorem volume_wedge {θ:ℝ} (h0:0 < θ) (hπ:θ < Real.pi):
   volume (wedge θ)=ENNReal.ofReal (θ/2):=by
 have hopen:IsOpen ({p:ℝ×ℝ | p.1^2+p.2^2 < 1}
     ∩ {p:ℝ×ℝ | 0 < p.2}∩{p:ℝ×ℝ | 0 < Real.sin θ*p.1 - Real.cos θ*p.2}):=by
   refine IsOpen.inter (IsOpen.inter ?_ ?_) ?_
   · exact isOpen_lt (by fun_prop) continuous_const
   · exact isOpen_lt continuous_const (by fun_prop)
   · exact isOpen_lt continuous_const (by fun_prop)
 rw[wedge,measurePreserving_toPair.measure_preimage hopen.measurableSet.nullMeasurableSet];exact volume_halfplane_wedge h0 hπ
end Erdos634.E2Join
end
section
namespace EM9
open MeasureTheory Set Metric InnerProductGeometry
open scoped RealInnerProductSpace Pointwise
theorem inner_coords (x y:Plane):⟪x,y⟫=x 0*y 0+x 1*y 1:=by simp only[PiLp.inner_apply,RCLike.inner_apply,starRingEnd_apply,star_trivial,Fin.sum_univ_two];ring
theorem norm_sq_coords (x:Plane):‖x‖^2=x 0^2+x 1^2:=by rw[←real_inner_self_eq_norm_sq,inner_coords];ring
theorem cross_swap (u v:Plane):cross u v=- cross v u:=by simp only[cross];ring
theorem mem_ball_sq (y:Plane):y∈Metric.ball (0:Plane) 1↔y 0^2+y 1^2 < 1:=by
 rw[Metric.mem_ball,dist_zero_right,←norm_sq_coords];constructor
 · intro h;nlinarith[norm_nonneg y]
 · intro h;nlinarith[norm_nonneg y]
noncomputable def rot90 (u:Plane):Plane :=
 EuclideanSpace.single 0 (-(u 1))+EuclideanSpace.single 1 (u 0)
@[simp] theorem rot90_apply0 (u:Plane):rot90 u 0=-(u 1):=by simp[rot90]
@[simp] theorem rot90_apply1 (u:Plane):rot90 u 1=u 0:=by simp[rot90]
noncomputable def frame (u n:Plane):Plane →ₗ[ℝ] Plane where
 toFun q:=q 0•u+q 1•n
 map_add' a b:=by
   show ((a+b) 0)•u+((a+b) 1)•n=(a 0•u+a 1•n)+(b 0•u+b 1•n)
   simp only[PiLp.add_apply];module
 map_smul' c a:=by
   show ((c•a) 0)•u+((c•a) 1)•n=c•(a 0•u+a 1•n)
   simp only[PiLp.smul_apply,smul_eq_mul];module
theorem frame_apply (u n q:Plane) (i:Fin 2):
   frame u n q i=q 0*u i+q 1*n i:=by
 show (q 0•u+q 1•n) i=_
 simp[PiLp.add_apply,PiLp.smul_apply]
theorem frame_det (u n:Plane):LinearMap.det (frame u n)=u 0*n 1 - n 0*u 1:=by
 classical
 rw[←LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (frame u n),Matrix.det_fin_two];simp only[LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis,OrthonormalBasis.coe_toBasis_repr_apply,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply,frame_apply,PiLp.single_apply];norm_num
theorem inner_sq_add_cross_sq (u v:Plane):
   ⟪u,v⟫^2+cross u v^2=‖u‖^2*‖v‖^2:=by
 rw[inner_coords,norm_sq_coords,norm_sq_coords];simp only[cross];ring
theorem cos_angle_eq_inner (u v:Plane) (hu:‖u‖=1) (hv:‖v‖=1):
   Real.cos (angle u v)=⟪u,v⟫:=by
 rw[cos_angle,hu,hv];norm_num
theorem sin_angle_eq_cross (u v:Plane) (hu:‖u‖=1) (hv:‖v‖=1) (hpos:0 < cross u v):Real.sin (angle u v)=cross u v:=by
 have h:=sin_angle_mul_norm_mul_norm u v;rw[hu,hv] at h;have hlag:⟪u,u⟫*⟪v,v⟫ - ⟪u,v⟫*⟪u,v⟫=cross u v^2:=by
   have hl:=inner_sq_add_cross_sq u v;rw[hu,hv] at hl;have huu:⟪u,u⟫=(1:ℝ):=by rw[real_inner_self_eq_norm_sq,hu];norm_num
   have hvv:⟪v,v⟫=(1:ℝ):=by rw[real_inner_self_eq_norm_sq,hv];norm_num
   rw[huu,hvv];linear_combination - hl
 rw[hlag] at h;rw[Real.sqrt_sq hpos.le] at h
 simpa using h
theorem angle_mem_Ioo (u v:Plane) (hu:‖u‖=1) (hv:‖v‖=1) (hpos:0 < cross u v):0 < angle u v∧angle u v < Real.pi:=by
 have hsin:0 < Real.sin (angle u v):=by rw[sin_angle_eq_cross u v hu hv hpos];exact hpos
 constructor
 · rcases(angle_nonneg u v).lt_or_eq with h | h
   · exact h
   · exfalso;rw[←h,Real.sin_zero] at hsin;exact lt_irrefl 0 hsin
 · rcases(angle_le_pi u v).lt_or_eq with h | h
   · exact h
   · exfalso;rw[h,Real.sin_pi] at hsin;exact lt_irrefl 0 hsin
theorem mem_wedge_iff (θ:ℝ) (q:Plane):
   q∈Erdos634.E2Join.wedge θ↔q 0^2+q 1^2 < 1∧0 < q 1∧0 < Real.sin θ*q 0 - Real.cos θ*q 1:=by
 constructor
 · rintro⟨⟨h1,h2⟩,h3⟩
   exact⟨by simpa[pow_two,Erdos634.E2Join.toPair] using h1,h2,h3⟩
 · rintro⟨h1,h2,h3⟩
   exact⟨⟨by simpa[pow_two,Erdos634.E2Join.toPair] using h1,h2⟩,h3⟩
theorem frame_image_wedge (u v:Plane) (hu:‖u‖=1) (hv:‖v‖=1) (hpos:0 < cross u v):
   frame u (rot90 u) '' Erdos634.E2Join.wedge (angle u v)
     = {y:Plane | 0 < cross u y}∩{y:Plane | 0 < cross y v}
         ∩ Metric.ball (0:Plane) 1:=by
 have hu2:u 0^2+u 1^2=1:=by rw[←norm_sq_coords,hu];norm_num
 have hsin:=sin_angle_eq_cross u v hu hv hpos;have hcos:=cos_angle_eq_inner u v hu hv;have hF0:∀ q:Plane,frame u (rot90 u) q 0=q 0*u 0 - q 1*u 1:=by intro q;rw[frame_apply,rot90_apply0];ring
 have hF1:∀ q:Plane,frame u (rot90 u) q 1=q 0*u 1+q 1*u 0:=by intro q;rw[frame_apply,rot90_apply1]
 have hnorm:∀ q:Plane,(frame u (rot90 u) q) 0^2+(frame u (rot90 u) q) 1^2=q 0^2+q 1^2:=by intro q;rw[hF0,hF1];linear_combination (q 0^2+q 1^2)*hu2
 have hcru:∀ q:Plane,cross u (frame u (rot90 u) q)=q 1:=by intro q;simp only[cross];rw[hF0,hF1];linear_combination (q 1)*hu2
 have hcrv:∀ q:Plane,cross (frame u (rot90 u) q) v
     = Real.sin (angle u v)*q 0 - Real.cos (angle u v)*q 1:=by
   intro q;rw[hsin,hcos,inner_coords];simp only[cross];rw[hF0,hF1];ring
 ext y;constructor
 · rintro⟨q,hq,rfl⟩
   rw[mem_wedge_iff] at hq;obtain⟨h1,h2,h3⟩:=hq;refine⟨⟨?_,?_⟩,?_⟩
   · show 0 < cross u (frame u (rot90 u) q)
     rw[hcru];exact h2
   · show 0 < cross (frame u (rot90 u) q) v
     rw[hcrv];exact h3
   · rw[mem_ball_sq,hnorm];exact h1
 · rintro⟨⟨hy1,hy2⟩,hy3⟩
   set q:Plane:=EuclideanSpace.single (0:Fin 2) (u 0*y 0+u 1*y 1)
     + EuclideanSpace.single (1:Fin 2) (cross u y) with hqdef
   have hq0:q 0=u 0*y 0+u 1*y 1:=by rw[hqdef];simp
   have hq1:q 1=cross u y:=by rw[hqdef];simp
   have hcuy:cross u y=u 0*y 1 - u 1*y 0:=rfl;have hy2' : 0 < y 0*v 1 - y 1*v 0:=hy2;have hy1' : 0 < cross u y:=hy1;refine⟨q,?_,?_⟩
   · rw[mem_wedge_iff];rw[mem_ball_sq] at hy3;refine⟨?_,?_,?_⟩
     · rw[hq0,hq1,hcuy];have hid:(u 0*y 0+u 1*y 1)^2+(u 0*y 1 - u 1*y 0)^2
           = y 0^2+y 1^2:=by
         linear_combination (y 0^2+y 1^2)*hu2
       rw[hid];exact hy3
     · rw[hq1];exact hy1'
     · rw[hq0,hq1,hsin,hcos,inner_coords,hcuy];have hid:cross u v*(u 0*y 0+u 1*y 1)
           - (u 0*v 0+u 1*v 1)*(u 0*y 1 - u 1*y 0)
           = y 0*v 1 - y 1*v 0:=by
         simp only[cross];linear_combination (y 0*v 1 - y 1*v 0)*hu2
       rw[hid];exact hy2'
   · ext i
     fin_cases i
     · show frame u (rot90 u) q 0=y 0
       rw[hF0,hq0,hq1,hcuy];linear_combination (y 0)*hu2
     · show frame u (rot90 u) q 1=y 1
       rw[hF1,hq0,hq1,hcuy];linear_combination (y 1)*hu2
def vertexCone (u v:Plane):Set Plane :=
 {y | 0 ≤ cross u y*cross u v∧0 ≤ cross y v*cross u v}
theorem vertexCone_swap (u v:Plane):vertexCone v u=vertexCone u v:=by
 ext y;simp only[vertexCone,Set.mem_setOf_eq];constructor
 · rintro⟨h1,h2⟩
   constructor
   · calc (0:ℝ) ≤ cross y u*cross v u:=h2
       _ = cross u y*cross u v:=by rw[cross_swap y u,cross_swap v u];ring
   · calc (0:ℝ) ≤ cross v y*cross v u:=h1
       _ = cross y v*cross u v:=by rw[cross_swap v y,cross_swap v u];ring
 · rintro⟨h1,h2⟩
   constructor
   · calc (0:ℝ) ≤ cross y v*cross u v:=h2
       _ = cross v y*cross v u:=by rw[cross_swap v y,cross_swap v u];ring
   · calc (0:ℝ) ≤ cross u y*cross u v:=h1
       _ = cross y u*cross v u:=by rw[cross_swap y u,cross_swap v u];ring
theorem nonneg_of_mul_nonneg_left' {a c:ℝ} (h:0 ≤ c*a) (hc:0 < c):0 ≤ a:=by nlinarith
theorem vertexCone_smul (u v:Plane) {s t:ℝ} (hs:0 < s) (ht:0 < t):
   vertexCone (s•u) (t•v)=vertexCone u v:=by
 have e1:∀ y:Plane,cross (s•u) y*cross (s•u) (t•v)
     = (s*s*t)*(cross u y*cross u v):=by
   intro y;rw[cross_smul_left,cross_smul_left,cross_smul_right];ring
 have e2:∀ y:Plane,cross y (t•v)*cross (s•u) (t•v)
     = (s*t*t)*(cross y v*cross u v):=by
   intro y;rw[cross_smul_right,cross_smul_left,cross_smul_right];ring
 have h1:(0:ℝ) < s*s*t:=by positivity
 have h2:(0:ℝ) < s*t*t:=by positivity
 ext y;simp only[vertexCone,Set.mem_setOf_eq,e1,e2];constructor
 · rintro⟨ha,hb⟩
   exact⟨nonneg_of_mul_nonneg_left' ha h1,nonneg_of_mul_nonneg_left' hb h2⟩
 · rintro⟨ha,hb⟩
   exact⟨mul_nonneg h1.le ha,mul_nonneg h2.le hb⟩
theorem volume_cross_zero (u v:Plane) (hne:cross u v≠0):
   volume {y:Plane | cross u y=0}=0:=by
 have hu0:u≠0:=by
   rintro rfl
   apply hne;show (0:Plane) 0*v 1 - (0:Plane) 1*v 0=0
   simp
 have hsub:{y:Plane | cross u y=0}⊆(Submodule.span ℝ {u}:Submodule ℝ Plane):=by intro y hy;obtain⟨τ,hτ⟩:=parallel_of_cross_eq_zero hu0 hy;rw[SetLike.mem_coe,Submodule.mem_span_singleton];exact⟨τ,hτ.symm⟩
 have htop:(Submodule.span ℝ ({u}:Set Plane))≠⊤:=by
   intro htop;have hv:v∈Submodule.span ℝ ({u}:Set Plane):=by rw[htop];trivial
   obtain⟨τ,hτ⟩:=Submodule.mem_span_singleton.mp hv;apply hne;rw[←hτ,cross_smul_right,cross_self,mul_zero]
 have hnull:=MeasureTheory.Measure.addHaar_submodule (volume:Measure Plane) _ htop;have hle:volume {y:Plane | cross u y=0}
     ≤ volume ((Submodule.span ℝ ({u}:Set Plane):Submodule ℝ Plane):Set Plane) :=
   measure_mono hsub
 rw[hnull] at hle;exact nonpos_iff_eq_zero.mp hle
theorem volume_vertexCone_unit_pos (u v:Plane) (hu:‖u‖=1) (hv:‖v‖=1) (hpos:0 < cross u v):
   volume (vertexCone u v∩Metric.ball (0:Plane) 1)
     = ENNReal.ofReal (angle u v/2):=by
 set θ:=angle u v with hθ;obtain⟨hθ0,hθπ⟩:=angle_mem_Ioo u v hu hv hpos;have hopen:volume ({y:Plane | 0 < cross u y}∩{y:Plane | 0 < cross y v}
     ∩ Metric.ball (0:Plane) 1)=ENNReal.ofReal (θ/2):=by
   rw[←frame_image_wedge u v hu hv hpos,Measure.addHaar_image_linearMap volume (frame u (rot90 u))];have hdet:LinearMap.det (frame u (rot90 u))=1:=by
     rw[frame_det,rot90_apply0,rot90_apply1];have hu2:u 0^2+u 1^2=1:=by rw[←norm_sq_coords,hu];norm_num
     linear_combination hu2
   rw[hdet];simp only[abs_one,ENNReal.ofReal_one,one_mul];exact Erdos634.E2Join.volume_wedge hθ0 hθπ
 have hCpos:vertexCone u v={y:Plane | 0 ≤ cross u y∧0 ≤ cross y v}:=by
   ext y;simp only[vertexCone,Set.mem_setOf_eq];constructor
   · rintro⟨h1,h2⟩
     constructor
     · nlinarith[h1,hpos]
     · nlinarith[h2,hpos]
   · rintro⟨h1,h2⟩
     exact⟨mul_nonneg h1 hpos.le,mul_nonneg h2 hpos.le⟩
 have hsplit:vertexCone u v∩Metric.ball (0:Plane) 1
     ⊆ ({y:Plane | 0 < cross u y}∩{y:Plane | 0 < cross y v}
         ∩ Metric.ball (0:Plane) 1)
       ∪ ({y:Plane | cross u y=0}∪{y:Plane | cross y v=0}):=by
   rintro y ⟨hy,hyb⟩
   rw[hCpos] at hy;obtain⟨h1,h2⟩:=hy;rcases h1.lt_or_eq with h1' | h1'
   · rcases h2.lt_or_eq with h2' | h2'
     · exact Or.inl ⟨⟨h1', h2'⟩,hyb⟩
     · exact Or.inr (Or.inr h2'.symm)
   · exact Or.inr (Or.inl h1'.symm)
 have hnull1:volume {y:Plane | cross u y=0}=0 :=
   volume_cross_zero u v hpos.ne'
 have hnull2:volume {y:Plane | cross y v=0}=0:=by
   have hvu:cross v u≠0:=by
     rw[cross_swap v u]
     simpa using hpos.ne'
   have h:=volume_cross_zero v u hvu;have hEq:{y:Plane | cross y v=0}={y:Plane | cross v y=0}:=by ext y;simp only[Set.mem_setOf_eq];rw[cross_swap y v];constructor<;>intro h'<;>linarith
   rw[hEq];exact h
 have hle1:volume (vertexCone u v∩Metric.ball (0:Plane) 1)
     ≤ ENNReal.ofReal (θ/2):=by
   calc volume (vertexCone u v∩Metric.ball (0:Plane) 1)
       ≤ volume (({y:Plane | 0 < cross u y}∩{y:Plane | 0 < cross y v}
           ∩ Metric.ball (0:Plane) 1)
         ∪ ({y:Plane | cross u y=0}∪{y:Plane | cross y v=0})) :=
         measure_mono hsplit
     _ ≤ volume ({y:Plane | 0 < cross u y}∩{y:Plane | 0 < cross y v}
           ∩ Metric.ball (0:Plane) 1)
         + volume ({y:Plane | cross u y=0}∪{y:Plane | cross y v=0}) :=
         measure_union_le _ _
     _ ≤ ENNReal.ofReal (θ/2)+(volume {y:Plane | cross u y=0}
         + volume {y:Plane | cross y v=0}):=by
         rw[hopen];have hun:volume ({y:Plane | cross u y=0}∪{y:Plane | cross y v=0})
             ≤ volume {y:Plane | cross u y=0}+volume {y:Plane | cross y v=0} :=
           measure_union_le _ _
         exact add_le_add le_rfl hun
     _ = ENNReal.ofReal (θ/2):=by rw[hnull1,hnull2,add_zero,add_zero]
 have hle2:ENNReal.ofReal (θ/2)
     ≤ volume (vertexCone u v∩Metric.ball (0:Plane) 1):=by
   rw[←hopen];refine measure_mono ?_
   rintro y ⟨⟨h1,h2⟩,hyb⟩
   refine⟨?_,hyb⟩
   rw[hCpos];exact⟨h1.le,h2.le⟩
 exact le_antisymm hle1 hle2
theorem volume_vertexCone_unit (u v:Plane) (hu:‖u‖=1) (hv:‖v‖=1) (hne:cross u v≠0):
   volume (vertexCone u v∩Metric.ball (0:Plane) 1)
     = ENNReal.ofReal (angle u v/2):=by
 rcases lt_or_gt_of_ne hne with hneg | hpos
 · have hpos' : 0 < cross v u:=by
     rw[cross_swap v u];linarith
   rw[←vertexCone_swap,angle_comm];exact volume_vertexCone_unit_pos v u hv hu hpos'
 · exact volume_vertexCone_unit_pos u v hu hv hpos
theorem vertexCone_ball_smul (u v:Plane) {r:ℝ} (hr:0 < r):
   vertexCone u v∩Metric.ball (0:Plane) r
     = r•(vertexCone u v∩Metric.ball (0:Plane) 1):=by
 have hrinv:0 < r⁻¹:=inv_pos.mpr hr;ext y;rw[Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne'];simp only[vertexCone,Set.mem_inter_iff,Set.mem_setOf_eq,Metric.mem_ball,dist_zero_right,cross_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos hrinv];have hcl:∀ z:Plane,cross (r⁻¹•y) z=r⁻¹*cross y z:=fun z =>
   cross_smul_left r⁻¹ y z
 rw[hcl];constructor
 · rintro⟨⟨h1,h2⟩,h3⟩
   refine⟨⟨?_,?_⟩,?_⟩
   · calc (0:ℝ) ≤ r⁻¹*(cross u y*cross u v):=by positivity
       _ = r⁻¹*cross u y*cross u v:=by ring
   · calc (0:ℝ) ≤ r⁻¹*(cross y v*cross u v):=by positivity
       _ = r⁻¹*cross y v*cross u v:=by ring
   · calc r⁻¹*‖y‖ < r⁻¹*r:=mul_lt_mul_of_pos_left h3 hrinv
       _ = 1:=inv_mul_cancel₀ hr.ne'
 · rintro⟨⟨h1,h2⟩,h3⟩
   refine⟨⟨?_,?_⟩,?_⟩
   · have h1' : 0 ≤ r*(r⁻¹*cross u y*cross u v):=by positivity
     calc (0:ℝ) ≤ r*(r⁻¹*cross u y*cross u v):=h1'
       _ = cross u y*cross u v:=by
           field_simp
   · have h2' : 0 ≤ r*(r⁻¹*cross y v*cross u v):=by positivity
     calc (0:ℝ) ≤ r*(r⁻¹*cross y v*cross u v):=h2'
       _ = cross y v*cross u v:=by
           field_simp
   · have:=mul_lt_mul_of_pos_left h3 hr;rw[←mul_assoc,mul_inv_cancel₀ hr.ne', one_mul,mul_one] at this;exact this
theorem volume_vertexCone_ball (u v:Plane) (hu:‖u‖=1) (hv:‖v‖=1) (hne:cross u v≠0) {r:ℝ} (hr:0 < r):
   volume (vertexCone u v∩Metric.ball (0:Plane) r)
     = ENNReal.ofReal (angle u v/2*r^2):=by
 rw[vertexCone_ball_smul u v hr,Measure.addHaar_smul,volume_vertexCone_unit u v hu hv hne];have hfr:Module.finrank ℝ Plane=2:=finrank_euclideanSpace_fin;rw[hfr];rw[←ENNReal.ofReal_mul (by positivity)]
 congr 1;rw[abs_of_nonneg (by positivity:(0:ℝ) ≤ r^2)]
 ring
noncomputable def Tri.edgeVec (T:Tri) (j:Fin 3):Plane:=T.pts (j+1) - T.pts j
theorem Tri.edgeVec_ne_zero (T:Tri) (j:Fin 3):T.edgeVec j≠0:=by
 rw[Tri.edgeVec,sub_ne_zero];intro h;have h1:j+1=j:=T.indep.injective h;have h2:∀ m:Fin 3,m+1≠m:=by decide
 exact h2 j h1
noncomputable def Tri.edgeVec' (T:Tri) (j:Fin 3):Plane:=T.pts (j+2) - T.pts j
theorem Tri.edgeVec'_ne_zero (T:Tri) (j:Fin 3):T.edgeVec' j≠0:=by
 rw[Tri.edgeVec', sub_ne_zero];intro h;have h1:j+2=j:=T.indep.injective h;have h2:∀ m:Fin 3,m+2≠m:=by decide
 exact h2 j h1
theorem Tri.cross_edgeVec (T:Tri) (j:Fin 3):
   cross (T.edgeVec j) (T.edgeVec' j)=T.det:=T.det_cyclic j
theorem Tri.inter_ball_eq_vertexCone (T:Tri) (j:Fin 3):
   ∃ r > 0,T.carrier∩Metric.ball (T.pts j) r
     = {y:Plane | y - T.pts j∈vertexCone (T.edgeVec j) (T.edgeVec' j)}
       ∩ Metric.ball (T.pts j) r:=by
 have hcont:Continuous (T.basis.coord j):=AffineMap.continuous_of_finiteDimensional _;have hj1:T.basis.coord j (T.pts j)=1:=T.basis.coord_apply_eq j;have hopen:IsOpen {y:Plane | 0 < T.basis.coord j y} :=
   isOpen_lt continuous_const hcont
 obtain⟨r,hr,hball⟩:=Metric.isOpen_iff.mp hopen (T.pts j) (by rw[Set.mem_setOf_eq,hj1];norm_num)
 refine⟨r,hr,?_⟩
 have hfin:∀ m:Fin 3,(m+2)+2=m+1∧(m+2)+1=m:=by decide
 have hc2:∀ y:Plane,T.basis.coord (j+2) y*T.det
     = cross (T.edgeVec j) (y - T.pts j):=fun y=>T.coord_mul_det j y
 have hc1:∀ y:Plane,T.basis.coord (j+1) y*T.det
     = cross (y - T.pts j) (T.edgeVec' j):=by
   intro y;have h:=T.coord_mul_det (j+2) y;rw[(hfin j).1,(hfin j).2] at h;rw[h];have hsplit:y - T.pts (j+2)=(y - T.pts j) - T.edgeVec' j:=by rw[Tri.edgeVec'];abel
   have h1:T.pts j - T.pts (j+2)=-(T.edgeVec' j):=by rw[Tri.edgeVec'];abel
   rw[hsplit,cross_sub_right,h1,cross_neg_left,cross_neg_left,cross_self,neg_zero,sub_zero];rw[cross_swap (T.edgeVec' j) ((y - T.pts j))];ring
 have hsq:(0:ℝ) < T.det^2:=by have:=T.det_ne_zero;positivity
 ext y;simp only[Set.mem_inter_iff,Set.mem_setOf_eq,T.carrier_eq_nonneg_coord,vertexCone];constructor
 · rintro⟨hy,hyb⟩
   refine⟨⟨?_,?_⟩,hyb⟩
   · rw[T.cross_edgeVec j];have h:=hc2 y;have hcd:cross (T.edgeVec j) (y - T.pts j)*T.det
         = T.basis.coord (j+2) y*T.det^2:=by rw[←h];ring
     rw[hcd];exact mul_nonneg (hy (j+2)) hsq.le
   · rw[T.cross_edgeVec j];have h:=hc1 y;have hcd:cross (y - T.pts j) (T.edgeVec' j)*T.det
         = T.basis.coord (j+1) y*T.det^2:=by rw[←h];ring
     rw[hcd];exact mul_nonneg (hy (j+1)) hsq.le
 · rintro⟨⟨h1,h2⟩,hyb⟩
   rw[T.cross_edgeVec j] at h1 h2;refine⟨fun i=>?_,hyb⟩
   have hexh:∀ m i:Fin 3,i=m∨i=m+1∨i=m+2:=by decide
   rcases hexh j i with rfl | rfl | rfl
   · exact (hball hyb).le
   · have h:=hc1 y;have hcd:cross (y - T.pts j) (T.edgeVec' j)*T.det
         = T.basis.coord (j+1) y*T.det^2:=by rw[←h];ring
     rw[hcd] at h2;nlinarith[h2,hsq]
   · have h:=hc2 y;have hcd:cross (T.edgeVec j) (y - T.pts j)*T.det
         = T.basis.coord (j+2) y*T.det^2:=by rw[←h];ring
     rw[hcd] at h1;nlinarith[h1,hsq]
theorem Tri.cornerAngle_eq_angle (T:Tri) (j:Fin 3):
   cornerAngle (T.pts (j+1)) (T.pts j) (T.pts (j+2))
     = angle (T.edgeVec j) (T.edgeVec' j):=by
 rw[cornerAngle,EuclideanGeometry.angle,Tri.edgeVec,Tri.edgeVec'];simp[vsub_eq_sub]
theorem Tri.volume_inter_ball_vertex (T:Tri) (j:Fin 3):
   ∃ r > 0,∀ r', 0 < r' → r' ≤ r→ volume (T.carrier∩Metric.ball (T.pts j) r')
       = ENNReal.ofReal
           (cornerAngle (T.pts (j+1)) (T.pts j) (T.pts (j+2))/2*r' ^ 2):=by
 obtain⟨r,hr,hEq⟩:=T.inter_ball_eq_vertexCone j;refine⟨r,hr,fun r' hr' hle=>?_⟩
 rw[inter_ball_mono hEq hle];set u:=T.edgeVec j with hudef;set v:=T.edgeVec' j with hvdef;have hu0:u≠0:=T.edgeVec_ne_zero j;have hv0:v≠0:=T.edgeVec'_ne_zero j;have hun:(0:ℝ) < ‖u‖:=norm_pos_iff.mpr hu0;have hvn:(0:ℝ) < ‖v‖:=norm_pos_iff.mpr hv0;have hsupos:0 < ‖u‖⁻¹:=inv_pos.mpr hun;have hsvpos:0 < ‖v‖⁻¹:=inv_pos.mpr hvn;have hunorm:‖‖u‖⁻¹•u‖=1:=by rw[norm_smul,Real.norm_eq_abs,abs_of_pos hsupos,inv_mul_cancel₀ hun.ne']
 have hvnorm:‖‖v‖⁻¹•v‖=1:=by rw[norm_smul,Real.norm_eq_abs,abs_of_pos hsvpos,inv_mul_cancel₀ hvn.ne']
 have hcone:vertexCone u v=vertexCone (‖u‖⁻¹•u) (‖v‖⁻¹•v) :=
   (vertexCone_smul u v hsupos hsvpos).symm
 have hangle:angle (‖u‖⁻¹•u) (‖v‖⁻¹•v)=angle u v:=by rw[angle_smul_left_of_pos _ _ hsupos,angle_smul_right_of_pos _ _ hsvpos]
 have hcross:cross (‖u‖⁻¹•u) (‖v‖⁻¹•v)≠0:=by rw[cross_smul_left,cross_smul_right,T.cross_edgeVec j];have hd:=T.det_ne_zero;positivity
 have htrans:(fun z:Plane=>T.pts j+z) ⁻¹'
     ({y:Plane | y - T.pts j∈vertexCone u v}∩Metric.ball (T.pts j) r')
     = vertexCone u v∩Metric.ball (0:Plane) r' := by
   ext z;simp only[Set.mem_preimage,Set.mem_inter_iff,Set.mem_setOf_eq,Metric.mem_ball];rw[add_sub_cancel_left,dist_eq_norm,add_sub_cancel_left,dist_zero_right]
 calc volume ({y:Plane | y - T.pts j∈vertexCone u v}∩Metric.ball (T.pts j) r')
     = volume ((fun z:Plane=>T.pts j+z) ⁻¹'
         ({y:Plane | y - T.pts j∈vertexCone u v}∩Metric.ball (T.pts j) r')):=by
       rw[measure_preimage_add]
   _ = volume (vertexCone u v∩Metric.ball (0:Plane) r'):=by rw[htrans]
   _ = volume (vertexCone (‖u‖⁻¹•u) (‖v‖⁻¹•v)∩Metric.ball (0:Plane) r'):=by
       rw[←hcone]
   _ = ENNReal.ofReal (angle (‖u‖⁻¹•u) (‖v‖⁻¹•v)/2*r' ^ 2) :=
       volume_vertexCone_ball _ _ hunorm hvnorm hcross hr'
   _ = ENNReal.ofReal
         (cornerAngle (T.pts (j+1)) (T.pts j) (T.pts (j+2))/2*r' ^ 2):=by
       rw[hangle,hudef,hvdef,←T.cornerAngle_eq_angle j]
theorem volume_ball_plane (x:Plane) {r:ℝ} (hr:0 ≤ r):
   volume (Metric.ball x r)=ENNReal.ofReal (Real.pi*r^2):=by
 rw[EuclideanSpace.volume_ball];have hcard:Fintype.card (Fin 2)=2:=by simp
 rw[hcard];have hg:Real.Gamma (1+1)=1:=by
   have h:=Real.Gamma_add_one (s:=1) one_ne_zero;rw[Real.Gamma_one] at h
   simpa using h
 rw[←ENNReal.ofReal_pow hr,←ENNReal.ofReal_mul (by positivity)]
 congr 1;push_cast;rw[show (2:ℝ)/2+1=1+1 by norm_num,hg,Real.sq_sqrt Real.pi_pos.le]
 ring
end EM9
end
section
namespace EM9
open MeasureTheory Set Metric
open scoped ENNReal
open Classical in
noncomputable def Tri.localAngle (T:Tri) (p:Plane):ℝ :=
 if h:∃ j,p=T.pts j then
   cornerAngle (T.pts (h.choose+1)) (T.pts h.choose) (T.pts (h.choose+2))
 else if ∀ j,0 < T.basis.coord j p then 2*Real.pi
 else if ∃ k,T.basis.coord k p=0∧∀ j,j≠k→0 < T.basis.coord j p then Real.pi
 else 0
theorem Tri.localAngle_nonneg (T:Tri) (p:Plane):0 ≤ T.localAngle p:=by
 classical
 rw[Tri.localAngle]
 split
 · exact EuclideanGeometry.angle_nonneg _ _ _
 · split
   · positivity
   · split
     · exact Real.pi_pos.le
     · exact le_refl 0
theorem Tri.volume_inter_ball_localAngle (T:Tri) (p:Plane):
   ∃ r > 0,∀ r', 0 < r' → r' ≤ r→ volume (T.carrier∩Metric.ball p r')
       = ENNReal.ofReal (T.localAngle p/2*r' ^ 2):=by
 classical
 by_cases hv:∃ j,p=T.pts j
 · 
   obtain⟨r,hr,h⟩:=T.volume_inter_ball_vertex hv.choose;refine⟨r,hr,fun r' h1 h2=>?_⟩
   rw[Tri.localAngle,dif_pos hv];have hspec:=hv.choose_spec;set j0:=hv.choose with hj0;rw[hspec];exact h r' h1 h2
 · push_neg at hv
   rcases T.classify hv with hpos | ⟨k,hk0,hkpos⟩ | ⟨k,hkneg⟩
   · 
     obtain⟨r,hr,h⟩:=T.volume_inter_ball_interior hpos;refine⟨r,hr,fun r' h1 h2=>?_⟩
     rw[Tri.localAngle,dif_neg (not_exists.mpr hv),if_pos hpos,h r' h1 h2,volume_ball_plane p h1.le];congr 1;ring
   · 
     have hne:∀ j:Fin 3,j+1≠j∧j+2≠j:=by decide
     obtain⟨r,hr,h⟩:=T.volume_inter_ball_edge k hk0
       (hkpos _ (hne k).1) (hkpos _ (hne k).2)
     refine⟨r,hr,fun r' h1 h2=>?_⟩
     have hIn:¬ ∀ j,0 < T.basis.coord j p:=fun hI=>absurd hk0 (ne_of_gt (hI k));rw[Tri.localAngle,dif_neg (not_exists.mpr hv),if_neg hIn,if_pos ⟨k,hk0,hkpos⟩];have h2v:=h r' h1 h2;rw[volume_ball_plane p h1.le] at h2v;have hhalf:(2:ℝ≥0∞)*ENNReal.ofReal (Real.pi/2*r' ^ 2)
         = ENNReal.ofReal (Real.pi*r' ^ 2):=by
       rw[show ((2:ℝ≥0∞))=ENNReal.ofReal (2:ℝ) by simp,←ENNReal.ofReal_mul (by norm_num:(0:ℝ) ≤ 2)]
       congr 1;ring
     rw[←hhalf] at h2v;exact (ENNReal.mul_right_inj (by norm_num) (by norm_num)).mp h2v
   · 
     obtain⟨r,hr,h⟩:=T.volume_inter_ball_exterior hkneg;refine⟨r,hr,fun r' h1 h2=>?_⟩
     have hIn:¬ ∀ j,0 < T.basis.coord j p:=fun hI =>
       absurd (hI k) (not_lt.mpr hkneg.le)
     have hOn:¬ ∃ m,T.basis.coord m p=0∧∀ j,j≠m→0 < T.basis.coord j p:=by
       rintro⟨m,hm,hrest⟩
       by_cases hmk:k=m
       · rw[hmk] at hkneg;exact absurd hm (ne_of_lt hkneg)
       · exact absurd (hrest k hmk) (not_lt.mpr hkneg.le)
     rw[Tri.localAngle,dif_neg (not_exists.mpr hv),if_neg hIn,if_neg hOn,h r' h1 h2];simp
theorem Tri.mem_interior_iff_coord_pos (T:Tri) (p:Plane):
   p∈interior T.carrier↔∀ j,0 < T.basis.coord j p:=by
 constructor
 · exact fun hp=>T.interior_coord_pos hp
 · intro hpos;obtain⟨r,hr,hsub⟩:=T.ball_subset_of_pos hpos;exact mem_interior.mpr ⟨Metric.ball p r,hsub,Metric.isOpen_ball,Metric.mem_ball_self hr⟩
theorem Tri.localAngle_vertex (T:Tri) (k:Fin 3):
   T.localAngle (T.pts k)
     = cornerAngle (T.pts (k+1)) (T.pts k) (T.pts (k+2)):=by
 classical
 have hv:∃ j,T.pts k=T.pts j:=⟨k,rfl⟩;rw[Tri.localAngle,dif_pos hv];have hk:hv.choose=k:=T.indep.injective hv.choose_spec.symm;rw[hk]
end EM9
end
section
namespace EM9
def Tri.Congruent (T U:Tri):Prop :=
 ∃(f:Plane ≃ᵢ Plane) (σ:Equiv.Perm (Fin 3)),∀ k,f (T.pts k)=U.pts (σ k)
theorem Tri.det_pos_or_neg (T:Tri):0 < T.det∨T.det < 0 :=
 (lt_or_gt_of_ne T.det_ne_zero).symm
structure CD9 (N:ℕ) extends Dissection N where
 model:Tri
 tiles_congruent:∀ i,(tile i).Congruent model
namespace CD9
variable {N:ℕ}
end CD9
end EM9
end
section
namespace Erdos634.Subdivision
open EM9
variable (A B C:Plane)
theorem Tri.coord_eq_of_combo (T:Tri) (x:Plane) (w:Fin 3→ℝ) (hsum:w 0+w 1+w 2=1) (hx:x=w 0•T.pts 0+w 1•T.pts 1+w 2•T.pts 2) (k:Fin 3):
   T.basis.coord k x=w k:=by
 have hw:Finset.univ.sum w=1:=by rw[Fin.sum_univ_three];exact hsum
 have hcomb:Finset.univ.affineCombination ℝ T.pts w=x:=by rw[Finset.affineCombination_eq_linear_combination _ _ _ hw,Fin.sum_univ_three,hx]
 have hcoe:(⇑T.basis:Fin 3→ Plane)=T.pts:=rfl;have h2:=T.basis.coord_apply_combination_of_mem (i:=k) (Finset.mem_univ k) hw;rw[hcoe,hcomb] at h2;exact h2
end Erdos634.Subdivision
end
section
namespace Erdos634.CertGeom
open EM9 Metric
theorem mem_carrier_of_combo (T:Tri) (x:Plane) (w:Fin 3→ℝ) (hsum:w 0+w 1+w 2=1) (hnn:∀ k,0 ≤ w k) (hx:x=w 0•T.pts 0+w 1•T.pts 1+w 2•T.pts 2):
   x∈T.carrier:=by
 rw[T.carrier_eq_nonneg_coord];intro k;rw[Erdos634.Subdivision.Tri.coord_eq_of_combo T x w hsum hx k];exact hnn k
end Erdos634.CertGeom
end
section
namespace Erdos634.CertCoord
open EM9
noncomputable def mkPt (x y:ℝ):Plane:=(EuclideanSpace.equiv (Fin 2) ℝ).symm ![x,y]
@[simp] theorem mkPt_zero (x y:ℝ):mkPt x y 0=x:=by simp[mkPt,EuclideanSpace.equiv]
@[simp] theorem mkPt_one (x y:ℝ):mkPt x y 1=y:=by simp[mkPt,EuclideanSpace.equiv]
end Erdos634.CertCoord
end
section
open scoped Classical
namespace EM9
noncomputable def Tri.angleAt (T:Tri) (k:Fin 3):ℝ :=
 cornerAngle (T.pts (k+1)) (T.pts k) (T.pts (k+2))
noncomputable def Tri.oppLen (T:Tri) (k:Fin 3):ℝ:=dist (T.pts (k+1)) (T.pts (k+2))
end EM9
end
section
namespace Erdos634.PinPlumbing
open EM9
theorem localAngle_cases (T:Tri) (p:Plane):
   (∃ j:Fin 3,p=T.pts j∧T.localAngle p=cornerAngle (T.pts (j+1)) (T.pts j) (T.pts (j+2))) ∨
   T.localAngle p=2*Real.pi∨T.localAngle p=Real.pi∨T.localAngle p=0:=by
 classical
 by_cases h:∃ j,p=T.pts j
 · left;exact⟨h.choose,h.choose_spec,by rw[Tri.localAngle,dif_pos h]⟩
 · by_cases h2:∀ j,0 < T.basis.coord j p
   · right;left;rw[Tri.localAngle,dif_neg h,if_pos h2]
   · by_cases h3:∃ k,T.basis.coord k p=0∧∀ j,j≠k→0 < T.basis.coord j p
     · right;right;left;rw[Tri.localAngle,dif_neg h,if_neg h2,if_pos h3]
     · right;right;right;rw[Tri.localAngle,dif_neg h,if_neg h2,if_neg h3]
end Erdos634.PinPlumbing
end
section
namespace EP9
open EM9 Finset
theorem range_pts_eq (T:Tri) (j:Fin 3):
   Set.range T.pts={T.pts (j+1),T.pts j,T.pts (j+2)}:=by
 have hfin:∀ a b:Fin 3,a=b∨a=b+1∨a=b+2:=by decide
 have hfin' : ∀ i:Fin 3,i=j∨i=j+1∨i=j+2:=fun i=>hfin i j;ext x;constructor
 · rintro⟨i,rfl⟩
   rcases hfin' i with rfl | rfl | rfl
   · exact Or.inr (Or.inl rfl)
   · exact Or.inl rfl
   · exact Or.inr (Or.inr rfl)
 · rintro (rfl | rfl | rfl)
   · exact⟨j+1,rfl⟩
   · exact⟨j,rfl⟩
   · exact⟨j+2,rfl⟩
theorem strict_triangle (T:Tri) (j:Fin 3):
   dist (T.pts (j+1)) (T.pts (j+2))
     < dist (T.pts (j+1)) (T.pts j)+dist (T.pts j) (T.pts (j+2)):=by
 rcases lt_or_eq_of_le (dist_triangle (T.pts (j+1)) (T.pts j) (T.pts (j+2))) with h | h
 · exact h
 · exfalso;have hw:Wbtw ℝ (T.pts (j+1)) (T.pts j) (T.pts (j+2)) :=
     dist_add_dist_eq_iff.mp h.symm
   have hcol:Collinear ℝ (Set.range T.pts):=by rw[range_pts_eq T j];exact hw.collinear
   exact (affineIndependent_iff_not_collinear.mp T.indep) hcol
noncomputable def sideOpp (T:Tri) (j:Fin 3):ℝ:=dist (T.pts (j+1)) (T.pts (j+2))
noncomputable def angleAt (T:Tri) (j:Fin 3):ℝ :=
 cornerAngle (T.pts (j+1)) (T.pts j) (T.pts (j+2))
theorem strict_triangle_pts (T:Tri) (j:Fin 3):
   dist (T.pts j) (T.pts (j+1))
     < dist (T.pts (j+1)) (T.pts (j+2))+dist (T.pts j) (T.pts (j+2)):=by
 have hsh1:∀ x:Fin 3,x+2+1=x:=by decide
 have hsh2:∀ x:Fin 3,x+2+2=x+1:=by decide
 have h:=strict_triangle T (j+2);rw[hsh1 j,hsh2 j] at h;have e1:dist (T.pts j) (T.pts (j+2))=dist (T.pts (j+2)) (T.pts j):=dist_comm _ _;have e2:dist (T.pts (j+1)) (T.pts (j+2))=dist (T.pts (j+2)) (T.pts (j+1)) :=
   dist_comm _ _
 rw[e1,e2];have e3:dist (T.pts (j+2)) (T.pts (j+1))=dist (T.pts (j+1)) (T.pts (j+2)) :=
   dist_comm _ _
 linarith[h]
end EP9
end
section
namespace Erdos634.MarchFlank
open EM9 EP9
theorem cornerAngle_pos (T:Tri) (j:Fin 3):
   0 < cornerAngle (T.pts (j+1)) (T.pts j) (T.pts (j+2)):=by
 rcases eq_or_lt_of_le (EuclideanGeometry.angle_nonneg
   (T.pts (j+1)) (T.pts j) (T.pts (j+2))) with h | h
 · exfalso;have hz:cornerAngle (T.pts (j+1)) (T.pts j) (T.pts (j+2))=0:=h.symm;rw[EM9.cornerAngle] at hz;have hdeg:=EuclideanGeometry.dist_eq_abs_sub_dist_of_angle_eq_zero hz;have hstrict:=strict_triangle_pts T j
   rcases abs_cases (dist (T.pts (j+1)) (T.pts j) - dist (T.pts (j+2)) (T.pts j)) with
     ⟨he,_⟩ | ⟨he,_⟩
   · rw[he,dist_comm (T.pts (j+1)) (T.pts j),dist_comm (T.pts (j+2)) (T.pts j)] at hdeg;linarith
   · 
     have h2:=strict_triangle_pts T (j+2);have e1:∀ x:Fin 3,x+2+1=x:=by decide
     have e2:∀ x:Fin 3,x+2+2=x+1:=by decide
     rw[e1,e2] at h2;rw[he,dist_comm (T.pts (j+1)) (T.pts j),dist_comm (T.pts (j+2)) (T.pts j)] at hdeg;rw[dist_comm (T.pts (j+2)) (T.pts j),dist_comm (T.pts (j+2)) (T.pts (j+1))] at h2;linarith
 · exact h
private theorem third_index:∀ j k:Fin 3,j≠k→∃ m,m≠j∧m≠k:=by decide
private theorem index_trichotomy:
   ∀ i j k m:Fin 3,j≠k→ m≠j→ m≠k→ i≠m→ i=j∨i=k:=by decide
theorem localAngle_ne_zero_of_mem (T:Tri) {p:Plane} (hp:p∈T.carrier):
   T.localAngle p≠0:=by
 classical
 have hnn:∀ i,0 ≤ T.basis.coord i p:=by rw[T.carrier_eq_nonneg_coord] at hp;exact hp
 rw[Tri.localAngle]
 split
 · exact ne_of_gt (cornerAngle_pos T _)
 · rename_i hv
   split
   · positivity
   · rename_i hpos
     push_neg at hpos
     obtain⟨k,hk⟩:=hpos;have hk0:T.basis.coord k p=0:=le_antisymm hk (hnn k);have huniq:∀ j,j≠k→0 < T.basis.coord j p:=by
       intro j hj;rcases lt_or_eq_of_le (hnn j) with h | h
       · exact h
       · exfalso;have hsum:=T.basis.sum_coord_apply_eq_one (k:=ℝ) p;obtain⟨m,hmj,hmk⟩:=third_index j k hj
         have hm1:T.basis.coord m p=1:=by
           rw[Fin.sum_univ_three] at hsum
           fin_cases j<;>fin_cases k<;>fin_cases m<;>simp_all<;>linarith
         have hpm:p=T.pts m:=by
           refine T.basis.ext_elem fun i=>?_
           have hci:T.basis.coord i (T.pts m)=if i=m then 1 else 0 :=
             AffineBasis.coord_apply T.basis i m
           rw[hci]
           by_cases him:i=m
           · subst him;simp[hm1]
           · have hz:T.basis.coord i p=0:=by
               rcases index_trichotomy i j k m hj hmj hmk him with h' | h'
               · rw[h', ←h]
               · rw[h', hk0]
             simp[him,hz]
         exact hv ⟨m,hpm⟩
     split
     · exact Real.pi_ne_zero
     · rename_i hedge
       exact absurd ⟨k,hk0,huniq⟩ hedge
end Erdos634.MarchFlank
end
section
namespace Erdos634.RouteOneVertexKill
open EM9
theorem cornerAngle_lt_pi (T:Tri) (j:Fin 3):
   cornerAngle (T.pts (j+1)) (T.pts j) (T.pts (j+2)) < Real.pi:=by
 rw[EM9.cornerAngle];rcases lt_or_eq_of_le (EuclideanGeometry.angle_le_pi
   (T.pts (j+1)) (T.pts j) (T.pts (j+2))) with h | h
 · exact h
 · exfalso;have hcol:Collinear ℝ ({T.pts (j+1),T.pts j,T.pts (j+2)}:Set Plane) :=
     EuclideanGeometry.collinear_of_angle_eq_pi h
   have hidx:∀ i j:Fin 3,i=j∨i=j+1∨i=j+2:=by decide
   have hsub:Set.range T.pts⊆({T.pts (j+1),T.pts j,T.pts (j+2)}:Set Plane):=by
     rintro _ ⟨i,rfl⟩
     have:=hidx i j;rcases this with rfl | rfl | rfl<;>simp
   have hrange:Collinear ℝ (Set.range T.pts):=hcol.subset hsub;exact (affineIndependent_iff_not_collinear.mp T.indep) hrange
end Erdos634.RouteOneVertexKill
end
section
open Complex
namespace Erdos634.KConj
open EM9 Erdos634.CertCoord
variable {N:ℕ}
noncomputable def vc (T:Tri) (p:Plane):ℝ:=∑ v,if T.pts v=p then T.angleAt v else 0
theorem vc_of_vertex (T:Tri) (v0:Fin 3):vc T (T.pts v0)=T.localAngle (T.pts v0):=by rw[vc,Tri.localAngle_vertex];have:∀ v,(T.pts v=T.pts v0)↔v=v0:=fun v=>T.indep.injective.eq_iff;simp only[this];rw[Finset.sum_ite_eq'];simp;rfl
theorem vc_of_nonvertex (T:Tri) (p:Plane) (h:∀ v,p≠T.pts v):vc T p=0:=by rw[vc];exact Finset.sum_eq_zero (fun v _=>if_neg (fun h' => h v h'.symm))
end Erdos634.KConj
end
section
namespace EG9
abbrev V2:Type:=ℝ×ℝ
def crs (u v:V2):ℝ:=u.1*v.2 - u.2*v.1
def dt (u v:V2):ℝ:=u.1*v.1+u.2*v.2
def nsq (u:V2):ℝ:=u.1^2+u.2^2
def SecOK (p q:V2):Prop:=0 < crs p q∨(crs p q=0∧dt p q < 0)
def inCone (p q z:V2):Prop:=0 ≤ crs p z∧0 ≤ crs z q
def inInt (p q z:V2):Prop:=0 < crs p z∧0 < crs z q
def Par (u v:V2):Prop:=crs u v=0∧0 < dt u v
theorem nsq_nonneg (u:V2):0 ≤ nsq u:=by unfold nsq;positivity
theorem nsq_pos {u:V2} (h:u≠0):0 < nsq u:=by
 unfold nsq;rcases lt_or_ge 0 (u.1^2+u.2^2) with h1 | h1
 · exact h1
 · exfalso;apply h;have h1' : u.1^2+u.2^2=0:=le_antisymm h1 (by positivity)
   have:u.1=0:=by nlinarith[sq_nonneg u.1,sq_nonneg u.2]
   have h2:u.2=0:=by nlinarith[sq_nonneg u.1,sq_nonneg u.2]
   exact Prod.ext this h2
theorem crs_dt_sq (u v:V2):crs u v^2+dt u v^2=nsq u*nsq v:=by unfold crs dt nsq;ring
theorem id_crs (p q r:V2):nsq q*crs p r=dt q r*crs p q+crs q r*dt p q:=by unfold crs dt nsq;ring
theorem id_dt (p q r:V2):nsq q*dt p r=dt p q*dt q r - crs p q*crs q r:=by unfold crs dt nsq;ring
theorem SecOK.ne_p {p q:V2} (h:SecOK p q):p≠0:=by
 rintro rfl
 unfold SecOK crs dt at h;simp at h
theorem SecOK.ne_q {p q:V2} (h:SecOK p q):q≠0:=by
 rintro rfl
 unfold SecOK crs dt at h;simp at h
theorem eq_zero_of_crs_dt {u v:V2} (hv:v≠0) (h1:crs u v=0) (h2:dt u v=0):u=0:=by
 have:=crs_dt_sq u v;rw[h1,h2] at this;have hn:nsq u*nsq v=0:=by linarith
 rcases mul_eq_zero.mp hn with h | h
 · by_contra hu
   exact absurd h (nsq_pos hu).ne'
 · exact absurd h (nsq_pos hv).ne'
theorem Par.ne_left {u v:V2} (h:Par u v):u≠0:=by rintro rfl;unfold Par dt at h;simp at h
theorem Par.ne_right {u v:V2} (h:Par u v):v≠0:=by rintro rfl;unfold Par dt at h;simp at h
theorem Par.symm {u v:V2} (h:Par u v):Par v u:=by
 obtain⟨h1,h2⟩:=h;refine⟨?_,?_⟩
 · unfold crs at h1 ⊢;linarith
 · unfold dt at h2 ⊢;linarith
theorem Par.trans {u v w:V2} (h1:Par u v) (h2:Par v w):Par u w:=by
 have hv:0 < nsq v:=nsq_pos h1.ne_right;obtain⟨c1,d1⟩:=h1;obtain⟨c2,d2⟩:=h2;have e1:=id_crs u v w;have e2:=id_dt u v w;refine⟨?_,?_⟩
 · have:nsq v*crs u w=0:=by rw[e1,c1,c2];ring
   exact (mul_eq_zero.mp this).resolve_left hv.ne'
 · have:nsq v*dt u w=dt u v*dt v w:=by rw[e2,c1];ring
   have hpos:0 < nsq v*dt u w:=by rw[this];exact mul_pos d1 d2
   exact (mul_pos_iff_of_pos_left hv).mp hpos
theorem Par.smul {u v:V2} (h:Par u v):∃ c:ℝ,0 < c∧u=(c*v.1,c*v.2):=by
 have hv:0 < nsq v:=nsq_pos h.ne_right;refine⟨dt u v/nsq v,div_pos h.2 hv,?_⟩
 have h0:u.1*v.2 - u.2*v.1=0:=h.1;ext
 · show u.1=(dt u v/nsq v)*v.1
   rw[div_mul_eq_mul_div,eq_div_iff hv.ne'];unfold dt nsq;linear_combination v.2*h0
 · show u.2=(dt u v/nsq v)*v.2
   rw[div_mul_eq_mul_div,eq_div_iff hv.ne'];unfold dt nsq;linear_combination (-v.1)*h0
theorem smul_par {u v:V2} {c:ℝ} (hc:0 < c) (hv:v≠0) (h:u=(c*v.1,c*v.2)):Par u v:=by
 subst h;refine⟨?_,?_⟩
 · unfold crs;ring
 · unfold dt;have:=nsq_pos hv;unfold nsq at this;nlinarith[mul_pos hc this]
theorem inInt_smul {p q z:V2} {c:ℝ} (hc:0 < c) (h:inInt p q z):
   inInt p q (c*z.1,c*z.2):=by
 unfold inInt crs at *;constructor<;>nlinarith[h.1,h.2]
theorem inInt_smul_iff {p q z:V2} {c:ℝ} (hc:0 < c):
   inInt p q (c*z.1,c*z.2)↔inInt p q z:=by
 refine⟨fun h=>?_,inInt_smul hc⟩
 have:=inInt_smul (inv_pos.mpr hc) h;have e:((c⁻¹*(c*z.1),c⁻¹*(c*z.2)):V2)=z:=by ext<;>simp<;>field_simp
 simpa[e] using this
theorem affine_pos_small (A B:ℝ) (hA:0 < A):∃ δ > 0,∀ ε:ℝ,0 < ε→ε < δ→0 < A+ε*B:=by
 refine⟨A/(|B|+1),by positivity,fun ε hε hεδ=>?_⟩
 have h1:ε*(|B|+1) < A:=by
   have:=(lt_div_iff₀ (by positivity:(0:ℝ) < |B|+1)).mp hεδ
   linarith
 have h2:-(ε*|B|) ≤ ε*B:=by have:=neg_abs_le B;nlinarith
 nlinarith[abs_nonneg B]
def zplus (q:V2) (ε:ℝ):V2:=(q.1 - ε*q.2,q.2+ε*q.1)
def zminus (q:V2) (ε:ℝ):V2:=(q.1+ε*q.2,q.2 - ε*q.1)
theorem minus_ray_int {p q:V2} (hs:SecOK p q):
   ∃ δ > 0,∀ ε:ℝ,0 < ε→ε < δ→ inInt p q (zminus q ε):=by
 have hq:=nsq_pos hs.ne_q;have e1:∀ ε,crs p (zminus q ε)=crs p q - ε*dt p q:=by intro ε;unfold crs dt zminus;ring
 have e2:∀ ε,crs (zminus q ε) q=ε*nsq q:=by intro ε;unfold crs zminus nsq;ring
 rcases hs with h | ⟨h0,hd⟩
 · obtain⟨δ,hδ,H⟩:=affine_pos_small (crs p q) (-(dt p q)) h;refine⟨δ,hδ,fun ε hε hεδ=>⟨?_,?_⟩⟩
   · rw[e1];have:=H ε hε hεδ;linarith
   · rw[e2];positivity
 · refine⟨1,one_pos,fun ε hε _=>⟨?_,?_⟩⟩
   · rw[e1,h0];nlinarith
   · rw[e2];positivity
theorem minus_ray_int_of_int {p q r:V2} (h1:0 < crs p r) (h2:0 < crs r q):
   ∃ δ > 0,∀ ε:ℝ,0 < ε→ε < δ→ inInt p q (zminus r ε):=by
 have e1:∀ ε,crs p (zminus r ε)=crs p r+ε*(-(dt p r)):=by intro ε;unfold crs dt zminus;ring
 have e2:∀ ε,crs (zminus r ε) q=crs r q+ε*dt r q:=by intro ε;unfold crs dt zminus;ring
 obtain⟨d1,hd1,H1⟩:=affine_pos_small (crs p r) (-(dt p r)) h1;obtain⟨d2,hd2,H2⟩:=affine_pos_small (crs r q) (dt r q) h2;refine⟨min d1 d2,lt_min hd1 hd2,fun ε hε hεδ=>⟨?_,?_⟩⟩
 · rw[e1];exact H1 ε hε (lt_of_lt_of_le hεδ (min_le_left _ _))
 · rw[e2];exact H2 ε hε (lt_of_lt_of_le hεδ (min_le_right _ _))
theorem affine_limit (A B:ℝ) (h:∀ N:ℕ,∃ n:ℕ,N < n∧0 ≤ A+(1/((n:ℝ)+1))*B):0 ≤ A:=by
 by_contra hA
 push_neg at hA
 obtain⟨N,hN⟩:=exists_nat_gt (|B|/(-A));obtain⟨n,hnN,hn⟩:=h N;have hn1:(N:ℝ) < n:=by exact_mod_cast hnN
 have hpos:(0:ℝ) < n+1:=by positivity
 have h1:|B|/(-A) < (n:ℝ)+1:=by linarith
 have h2:|B| < ((n:ℝ)+1)*(-A):=by
   have:=(div_lt_iff₀ (by linarith:(0:ℝ) < -A)).mp h1
   linarith
 have h3:(1/((n:ℝ)+1))*B ≤ (1/((n:ℝ)+1))*|B| :=
   mul_le_mul_of_nonneg_left (le_abs_self B) (by positivity)
 have h4:(1/((n:ℝ)+1))*|B| < -A:=by rw[one_div,inv_mul_lt_iff₀ hpos];linarith
 linarith
theorem affine_interval {A B ε0:ℝ} (hA:0 ≤ A) (h0:0 ≤ A+ε0*B) (hε0:0 < ε0):
   ∀ ε:ℝ,0 < ε→ε ≤ ε0→0 ≤ A+ε*B:=by
 intro ε hε hle;rcases le_total 0 B with hB | hB
 · nlinarith
 · nlinarith
section Family
variable {ι:Type*} [Fintype ι] (p q:ι→ V2)
def Covers:Prop:=∀ z:V2,∃ s,inCone (p s) (q s) z
def Disjoint' : Prop:=∀ s t,s≠t→∀ z,¬ (inInt (p s) (q s) z∧inInt (p t) (q t) z)
def AllOK:Prop:=∀ s,SecOK (p s) (q s)
theorem end_cover (hcov:Covers p q) (r:V2):
   ∃ t,∃ δ > 0,0 ≤ crs (p t) r∧0 ≤ crs r (q t)∧∀ ε:ℝ,0 < ε→ε ≤ δ→ inCone (p t) (q t) (zplus r ε):=by
 classical
 choose s hs using fun n:ℕ=>hcov (zplus r (1/((n:ℝ)+1)))
 haveI:Nonempty ι:=⟨s 0⟩
 obtain⟨t,ht⟩:=Finite.exists_infinite_fiber s;have hinf:(s ⁻¹' {t}).Infinite:=Set.infinite_coe_iff.mp ht;have hmem:∀ N:ℕ,∃ n:ℕ,N < n∧inCone (p t) (q t) (zplus r (1/((n:ℝ)+1))):=by
   intro N;obtain⟨n,hn,hnN⟩:=hinf.exists_gt N;refine⟨n,hnN,?_⟩
   have:s n=t:=hn;rw[←this];exact hs n
 have f1:∀ ε:ℝ,crs (p t) (zplus r ε)=crs (p t) r+ε*dt (p t) r:=by intro ε;unfold crs dt zplus;ring
 have f2:∀ ε:ℝ,crs (zplus r ε) (q t)=crs r (q t)+ε*(-(dt r (q t))):=by intro ε;unfold crs dt zplus;ring
 have hA1:0 ≤ crs (p t) r:=affine_limit _ (dt (p t) r) (fun N=>by obtain⟨n,hn,h⟩:=hmem N;exact⟨n,hn,by rw[←f1];exact h.1⟩)
 have hA2:0 ≤ crs r (q t):=affine_limit _ (-(dt r (q t))) (fun N=>by obtain⟨n,hn,h⟩:=hmem N;exact⟨n,hn,by rw[←f2];exact h.2⟩)
 obtain⟨n0,-,h0⟩:=hmem 0;refine⟨t,1/((n0:ℝ)+1),by positivity,hA1,hA2,fun ε hε hle=>⟨?_,?_⟩⟩
 · rw[f1];have h01:0 ≤ crs (p t) r+(1/((n0:ℝ)+1))*dt (p t) r:=by rw[←f1];exact h0.1
   exact affine_interval hA1 h01 (by positivity) ε hε hle
 · rw[f2];have h02:0 ≤ crs r (q t)+(1/((n0:ℝ)+1))*(-(dt r (q t))):=by rw[←f2];exact h0.2
   exact affine_interval hA2 h02 (by positivity) ε hε hle
theorem succ_ray_aux {ps qs pt qt:V2} (hs:SecOK ps qs) (ht:SecOK pt qt) (hdisj:0 < crs qs qt→∀ z,¬ (inInt ps qs z∧inInt pt qt z)) (A1:0 ≤ crs pt qs) (A2:0 ≤ crs qs qt) (δ:ℝ) (hδ:0 < δ) (hmem:∀ ε:ℝ,0 < ε→ε ≤ δ→ inCone pt qt (zplus qs ε)):
   Par pt qs:=by
 have hq:qs≠0:=hs.ne_q;have hp:pt≠0:=ht.ne_p;have f1:∀ ε:ℝ,crs pt (zplus qs ε)=crs pt qs+ε*dt pt qs:=by intro ε;unfold crs dt zplus;ring
 have f2:∀ ε:ℝ,crs (zplus qs ε) qt=crs qs qt+ε*(-(dt qs qt)):=by intro ε;unfold crs dt zplus;ring
 have m1:=(hmem δ hδ le_rfl).1;have m2:=(hmem δ hδ le_rfl).2;rw[f1] at m1;rw[f2] at m2;rcases A1.eq_or_lt with hA1 | hA1
 · 
   refine⟨hA1.symm,?_⟩
   rw[←hA1] at m1;have hd0:0 ≤ dt pt qs:=by nlinarith
   rcases hd0.eq_or_lt with hd | hd
   · exfalso;exact hp (eq_zero_of_crs_dt hq hA1.symm hd.symm)
   · exact hd
 · exfalso;rcases A2.eq_or_lt with hA2 | hA2
   · have htq:=ht.ne_q;have hd:dt qs qt ≤ 0:=by rw[←hA2] at m2;nlinarith
     have e:=id_crs pt qs qt;rw[←hA2] at e;have hq' := nsq_pos hq;have hqt:crs qt qs=0:=by unfold crs at hA2 ⊢;linarith
     rcases ht with h | ⟨h0,_⟩
     · have:nsq qs*crs pt qt ≤ 0:=by rw[e];nlinarith
       nlinarith[mul_pos hq' h]
     · have h3:dt qs qt*crs pt qs=0:=by rw[h0,mul_zero] at e;linarith
       have h4:dt qs qt=0:=(mul_eq_zero.mp h3).resolve_right hA1.ne';have h5:dt qt qs=0:=by unfold dt at h4 ⊢;linarith
       exact htq (eq_zero_of_crs_dt hq hqt h5)
   · 
     have hst:=hdisj hA2;obtain⟨d1,hd1,H1⟩:=minus_ray_int hs;obtain⟨d2,hd2,H2⟩:=minus_ray_int_of_int hA1 hA2;set ε:=min d1 d2/2 with hε;have hεpos:0 < ε:=by have:=lt_min hd1 hd2;positivity
     have hε1:ε < d1:=by have:=min_le_left d1 d2;linarith[lt_min hd1 hd2]
     have hε2:ε < d2:=by have:=min_le_right d1 d2;linarith[lt_min hd1 hd2]
     exact hst (zminus qs ε) ⟨H1 ε hεpos hε1,H2 ε hεpos hε2⟩
theorem succ_exists (hok:AllOK p q) (hcov:Covers p q) (hdis:Disjoint' p q) (s:ι):
   ∃ t,Par (p t) (q s):=by
 obtain⟨t,δ,hδ,A1,A2,hmem⟩:=end_cover p q hcov (q s);refine⟨t,succ_ray_aux (hok s) (hok t) ?_ A1 A2 δ hδ hmem⟩
 intro hpos z;have hst:s≠t:=by
   rintro rfl
   unfold crs at hpos;linarith
 exact hdis s t hst z
theorem end_inj (hok:AllOK p q) (hdis:Disjoint' p q) {s s' : ι} (hss:s≠s'):
   ¬ Par (q s') (q s):=by
 intro hpar;obtain⟨c,hc,hcq⟩:=hpar.smul;obtain⟨d1,hd1,H1⟩:=minus_ray_int (hok s);obtain⟨d2,hd2,H2⟩:=minus_ray_int (hok s');set ε:=min d1 d2/2 with hε;have hεpos:0 < ε:=by have:=lt_min hd1 hd2;positivity
 have hε1:ε < d1:=by have:=min_le_left d1 d2;linarith[lt_min hd1 hd2]
 have hε2:ε < d2:=by have:=min_le_right d1 d2;linarith[lt_min hd1 hd2]
 have h1:=H1 ε hεpos hε1;have h2:=H2 ε hεpos hε2;have hz:zminus (q s') ε=(c*(zminus (q s) ε).1,c*(zminus (q s) ε).2):=by rw[hcq];unfold zminus;ext<;>simp<;>ring
 rw[hz] at h2;exact hdis s s' hss (zminus (q s) ε) ⟨h1,(inInt_smul_iff hc).mp h2⟩
theorem succ_map (hok:AllOK p q) (hcov:Covers p q) (hdis:Disjoint' p q):
   ∃ σ:ι→ι,(∀ s,Par (p (σ s)) (q s))∧Function.Bijective σ:=by
 choose σ hσ using succ_exists p q hok hcov hdis
 refine⟨σ,hσ,?_⟩
 have hinj:Function.Injective σ:=by
   intro s s' h
   by_contra hne
   apply end_inj p q hok hdis hne;have h1:=hσ s;have h2:=hσ s';rw[←h] at h2;exact h2.symm.trans h1
 exact⟨hinj,Finite.injective_iff_surjective.mp hinj⟩
end Family
noncomputable def wd (p q:V2):ℝ:=Complex.arg ⟨dt p q,crs p q⟩
theorem wd_pos {p q:V2} (h:SecOK p q):0 < wd p q:=by
 unfold wd;rcases h with h | ⟨h0,hd⟩
 · have h1:0 ≤ Complex.arg ⟨dt p q,crs p q⟩:=Complex.arg_nonneg_iff.mpr (le_of_lt h);rcases h1.eq_or_lt with h2 | h2
   · exfalso;have:=(Complex.arg_eq_zero_iff).mp h2.symm;simp at this;linarith[this.2]
   · exact h2
 · have:Complex.arg ⟨dt p q,crs p q⟩=Real.pi:=by
     rw[Complex.arg_eq_pi_iff];exact⟨hd,h0⟩
   rw[this];exact Real.pi_pos
theorem cycle_angle_sum (m:ℕ) (u v:ℕ→ V2) (hu:∀ j,u j≠0) (hpar:∀ j,Par (u (j+1)) (v j)) (hper:u m=u 0):
   ∃ k:ℤ,∑ j∈Finset.range m,wd (u j) (v j)=2*Real.pi*k:=by
 classical
 set U:ℕ→ℂ:=fun j=>⟨(u j).1,(u j).2⟩ with hU;set W:ℕ→ℂ:=fun j=>⟨dt (u j) (v j),crs (u j) (v j)⟩ with hW
 choose c hc hcu using fun j=>(hpar j).smul
 have hUne:∀ j,U j≠0:=by intro j h;apply hu j;have h1:=congrArg Complex.re h;have h2:=congrArg Complex.im h;simp[hU] at h1 h2;exact Prod.ext h1 h2
 have hstep:∀ j,(starRingEnd ℂ) (U j)*U (j+1)=(c j:ℂ)*W j:=by
   intro j;have h1:=congrArg Prod.fst (hcu j);have h2:=congrArg Prod.snd (hcu j);apply Complex.ext
   · simp[hU,hW,dt];rw[h1,h2];ring
   · simp[hU,hW,crs];rw[h1,h2];ring
 have hprod1:∏ j∈Finset.range m,(starRingEnd ℂ) (U j)*U (j+1)
     = ∏ j∈Finset.range m,(starRingEnd ℂ) (U j)*U j:=by
   rw[Finset.prod_mul_distrib,Finset.prod_mul_distrib];congr 1;have e1:=Finset.prod_range_succ (fun j=>U j) m;have e2:=Finset.prod_range_succ' (fun j=>U j) m;have hUm:U m=U 0:=by simp[hU,hper]
   have:(∏ j∈Finset.range m,U (j+1))*U 0=(∏ j∈Finset.range m,U j)*U 0:=by rw[←e2,←hUm,←e1]
   exact mul_right_cancel₀ (hUne 0) this
 have hnn:∀ j,(starRingEnd ℂ) (U j)*U j=((‖U j‖^2:ℝ):ℂ):=by intro j;rw[Complex.conj_mul'];push_cast;rfl
 simp only[hstep,hnn] at hprod1;rw[Finset.prod_mul_distrib] at hprod1;have hW' : ∀ j,((‖W j‖:ℝ):ℂ)*Complex.exp ((Complex.arg (W j):ℂ)*Complex.I)=W j:=fun j =>
   Complex.norm_mul_exp_arg_mul_I (W j)
 have hWprod:∏ j∈Finset.range m,W j
     = ((∏ j∈Finset.range m,‖W j‖:ℝ):ℂ)*Complex.exp (((∑ j∈Finset.range m,Complex.arg (W j):ℝ):ℂ)*Complex.I):=by
   conv_lhs=>rw[Finset.prod_congr rfl (fun j _=>(hW' j).symm)]
   rw[Finset.prod_mul_distrib,←Complex.exp_sum];push_cast;rw[Finset.sum_mul]
 have hargs:∀ j,Complex.arg (W j)=wd (u j) (v j):=fun j=>rfl;simp only[hargs] at hWprod;set S:ℝ:=∑ j∈Finset.range m,wd (u j) (v j) with hS;have hmain:((∏ j∈Finset.range m,c j:ℝ):ℂ)*(((∏ j∈Finset.range m,‖W j‖:ℝ):ℂ)*Complex.exp ((S:ℂ)*Complex.I))
     = ((∏ j∈Finset.range m,‖U j‖^2:ℝ):ℂ):=by
   rw[←hWprod];push_cast at hprod1 ⊢;exact hprod1
 have hcpos:0 < ∏ j∈Finset.range m,c j:=Finset.prod_pos (fun j _=>hc j);have hWpos:0 < ∏ j∈Finset.range m,‖W j‖:=by
   apply Finset.prod_pos;intro j _;have:W j≠0:=by intro h0;have h1:=congrArg Complex.re h0;have h2:=congrArg Complex.im h0;simp[hW] at h1 h2;exact hu j (eq_zero_of_crs_dt (hpar j).ne_right h2 h1)
   exact norm_pos_iff.mpr this
 set R1:ℝ:=(∏ j∈Finset.range m,c j)*∏ j∈Finset.range m,‖W j‖ with hR1def;set R2:ℝ:=∏ j∈Finset.range m,‖U j‖^2 with hR2def;have hR1:0 < R1:=mul_pos hcpos hWpos;have hR2:0 ≤ R2:=Finset.prod_nonneg (fun _ _=>by positivity)
 have hmain' : (R1:ℂ)*Complex.exp ((S:ℂ)*Complex.I)=(R2:ℂ):=by rw[←hmain,hR1def];push_cast;ring
 have hnorm:=congrArg (fun z:ℂ=>‖z‖) hmain';simp only[norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs] at hnorm;rw[abs_of_pos hR1,abs_of_nonneg hR2] at hnorm;have hexp:Complex.exp ((S:ℂ)*Complex.I)=1:=by
   have h1:(R1:ℂ)*Complex.exp ((S:ℂ)*Complex.I)=(R1:ℂ)*1:=by rw[hmain', ←hnorm];ring
   exact mul_left_cancel₀ (by exact_mod_cast hR1.ne') h1
 obtain⟨n,hn⟩:=Complex.exp_eq_one_iff.mp hexp;have him:=congrArg Complex.im hn;simp at him;exact⟨n,by linarith⟩
section Cycle
variable {ι:Type*} [Fintype ι] (p q:ι→ V2)
theorem fan_cycle [Nonempty ι] (hok:AllOK p q) (hcov:Covers p q) (hdis:Disjoint' p q) (hsum:∑ s,wd (p s) (q s)=2*Real.pi):
   ∃ e:ℕ→ι,(∀ n,Par (p (e (n+1))) (q (e n)))∧(∀ n,e (n+Fintype.card ι)=e n)∧Set.InjOn e (Set.Iio (Fintype.card ι))∧(∀ s,∃ j < Fintype.card ι,e j=s):=by
 classical
 obtain⟨σ,hσ,hb⟩:=succ_map p q hok hcov hdis;obtain⟨s0⟩:=‹Nonempty ι›;set σe:Equiv.Perm ι:=Equiv.ofBijective σ hb with hσe;have hfix:σ^[orderOf σe] s0=s0:=by
   have h1:(σe^orderOf σe) s0=s0:=by rw[pow_orderOf_eq_one];rfl
   have h2:=congrArg (fun g:ι→ι=>g s0) (Equiv.Perm.iterate_eq_pow σe (orderOf σe));exact h2.trans h1
 have hperiodic:Function.IsPeriodicPt σ (orderOf σe) s0:=hfix;have hmpos:0 < Function.minimalPeriod σ s0 :=
   hperiodic.minimalPeriod_pos (orderOf_pos σe)
 set m:=Function.minimalPeriod σ s0 with hm;set e:ℕ→ι:=fun j=>σ^[j] s0 with he;have hem:e m=e 0:=Function.isPeriodicPt_minimalPeriod σ s0;have hstep:∀ n,e (n+1)=σ (e n):=fun n=>Function.iterate_succ_apply' σ n s0;have hPar:∀ n,Par (p (e (n+1))) (q (e n)):=fun n=>by rw[hstep];exact hσ _
 have hshift:∀ n,e (n+m)=e n:=fun n=>by
   show σ^[n+m] s0=σ^[n] s0
   rw[Function.iterate_add_apply];exact congrArg (σ^[n]) (Function.isPeriodicPt_minimalPeriod σ s0)
 have hinj:Set.InjOn e (Set.Iio m):=Function.iterate_injOn_Iio_minimalPeriod;obtain⟨k,hk⟩:=cycle_angle_sum m (fun j=>p (e j)) (fun j=>q (e j)) (fun j=>(hok (e j)).ne_p)
   hPar (by show p (e m)=p (e 0);rw[hem])
 have hwpos:∀ s,0 < wd (p s) (q s):=fun s=>wd_pos (hok s);have hSpos:0 < ∑ j∈Finset.range m,wd (p (e j)) (q (e j)) :=
   Finset.sum_pos (fun j _=>hwpos _) ⟨0,Finset.mem_range.mpr hmpos⟩
 rw[hk] at hSpos;have hk1:1 ≤ k:=by
   by_contra h
   push_neg at h
   have:(k:ℝ) ≤ 0:=by exact_mod_cast (by omega:k ≤ 0)
   nlinarith[Real.pi_pos]
 have hk1' : (1:ℝ) ≤ k:=by exact_mod_cast hk1
 set O:Finset ι:=(Finset.range m).image e with hO;have hinjR:Set.InjOn e (↑(Finset.range m):Set ℕ):=by intro a ha b hb' h;exact hinj (by simpa using ha) (by simpa using hb') h
 have hOsum:∑ s∈O,wd (p s) (q s)=∑ j∈Finset.range m,wd (p (e j)) (q (e j)) :=
   Finset.sum_image hinjR
 have hsd:=Finset.sum_sdiff (f:=fun s=>wd (p s) (q s)) (Finset.subset_univ O);have hall:∀ s,s∈O:=by
   intro s
   by_contra hs
   have hsm:s∈Finset.univ \ O:=by simp[hs]
   have h1:wd (p s) (q s) ≤ ∑ x∈Finset.univ \ O,wd (p x) (q x) :=
     Finset.single_le_sum (f:=fun x=>wd (p x) (q x)) (fun x _=>(hwpos x).le) hsm
   have h2:=hwpos s;rw[hOsum,hk] at hsd;nlinarith[Real.pi_pos]
 have hcard:Fintype.card ι=m:=by have:O=Finset.univ:=Finset.eq_univ_iff_forall.mpr hall;rw[←Finset.card_univ,←this,hO,Finset.card_image_of_injOn hinjR,Finset.card_range]
 refine⟨e,hPar,?_,?_,?_⟩
 · intro n;rw[hcard];exact hshift n
 · rw[hcard];exact hinj
 · intro s;obtain⟨j,hj,hjs⟩:=Finset.mem_image.mp (hall s);exact⟨j,by rw[hcard];exact Finset.mem_range.mp hj,hjs⟩
end Cycle
end EG9
end
section
namespace EG9
open EM9
def toV2 (x:Plane):V2:=(x 0,x 1)
theorem crs_toV2 (u v:Plane):crs (toV2 u) (toV2 v)=cross u v:=rfl
theorem dt_toV2 (u v:Plane):dt (toV2 u) (toV2 v)=inner ℝ u v:=by rw[EM9.inner_coords];rfl
theorem toV2_ne_zero {u:Plane} (hu:u≠0):toV2 u≠0:=by intro h;apply hu;have h0:u 0=0:=congrArg Prod.fst h;have h1:u 1=0:=congrArg Prod.snd h;ext i;fin_cases i<;>simp[h0,h1]
theorem nsq_toV2 (u:Plane):nsq (toV2 u)=‖u‖^2:=by rw[EM9.norm_sq_coords];rfl
theorem wd_eq_angle {u w:Plane} (hu:u≠0) (hw:w≠0) (hc:0 ≤ cross u w):
   wd (toV2 u) (toV2 w)=InnerProductGeometry.angle u w:=by
 unfold wd;have hz:(⟨dt (toV2 u) (toV2 w),crs (toV2 u) (toV2 w)⟩:ℂ)≠0:=by intro h;have h1:=congrArg Complex.re h;have h2:=congrArg Complex.im h;simp at h1 h2;exact toV2_ne_zero hu (eq_zero_of_crs_dt (toV2_ne_zero hw) h2 h1)
 rw[Complex.arg_of_im_nonneg_of_ne_zero (by simpa[crs_toV2] using hc) hz]
 unfold InnerProductGeometry.angle;congr 1;have hn:‖(⟨dt (toV2 u) (toV2 w),crs (toV2 u) (toV2 w)⟩:ℂ)‖=‖u‖*‖w‖:=by
   have h1:‖(⟨dt (toV2 u) (toV2 w),crs (toV2 u) (toV2 w)⟩:ℂ)‖^2=(‖u‖*‖w‖)^2:=by rw[Complex.sq_norm,Complex.normSq_mk,mul_pow,←nsq_toV2,←nsq_toV2,←crs_dt_sq];ring
   exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h1
 rw[hn];show dt (toV2 u) (toV2 w)/(‖u‖*‖w‖)=_
 rw[dt_toV2]
theorem wd_eq_angle_swap {u w:Plane} (hu:u≠0) (hw:w≠0) (hc:cross u w ≤ 0):
   wd (toV2 w) (toV2 u)=InnerProductGeometry.angle u w:=by
 rw[InnerProductGeometry.angle_comm];exact wd_eq_angle hw hu (by rw[cross_swap];linarith)
def LocalCone (T:Tri) (V:Plane) (p q:V2):Prop :=
 ∃ r > 0,∀ y:Plane,dist y V < r→(y∈T.carrier↔inCone p q (toV2 (y - V)))
def SectorSpec (T:Tri) (V:Plane) (p q:V2):Prop :=
 (∃ k:Fin 3,T.pts k=V∧((p=toV2 (T.pts (k+1) - V)∧q=toV2 (T.pts (k+2) - V))∨(p=toV2 (T.pts (k+2) - V)∧q=toV2 (T.pts (k+1) - V)))) ∨
 ((∀ k,T.pts k≠V)∧∃ m:Fin 3,T.basis.coord m V=0∧(∀ j,j≠m→0 < T.basis.coord j V)∧q=(-p.1,-p.2)∧(p=toV2 (T.pts (m+2) - T.pts (m+1))∨p=toV2 (T.pts (m+1) - T.pts (m+2))))
theorem vertexCone_iff_pos {u w:Plane} (hc:0 < cross u w) (z:Plane):
   z∈vertexCone u w↔inCone (toV2 u) (toV2 w) (toV2 z):=by
 unfold vertexCone inCone;simp only[Set.mem_setOf_eq,crs_toV2];constructor
 · rintro⟨h1,h2⟩
   exact⟨(mul_nonneg_iff_of_pos_right hc).mp h1,(mul_nonneg_iff_of_pos_right hc).mp h2⟩
 · rintro⟨h1,h2⟩
   exact⟨mul_nonneg h1 hc.le,mul_nonneg h2 hc.le⟩
theorem vertexCone_iff_neg {u w:Plane} (hc:cross u w < 0) (z:Plane):
   z∈vertexCone u w↔inCone (toV2 w) (toV2 u) (toV2 z):=by
 unfold vertexCone inCone;simp only[Set.mem_setOf_eq,crs_toV2];have e1:cross w z=- cross z w:=cross_swap w z;have e2:cross z u=- cross u z:=cross_swap z u;constructor
 · rintro⟨h1,h2⟩
   constructor
   · rw[e1];nlinarith
   · rw[e2];nlinarith
 · rintro⟨h1,h2⟩
   rw[e1] at h1;rw[e2] at h2;constructor<;>nlinarith
theorem corner_sector (T:Tri) (j:Fin 3):
   ∃ p q:V2,SecOK p q∧LocalCone T (T.pts j) p q∧wd p q=T.localAngle (T.pts j)∧SectorSpec T (T.pts j) p q:=by
 obtain⟨r,hr,hEq⟩:=T.inter_ball_eq_vertexCone j;have hu:T.edgeVec j≠0:=T.edgeVec_ne_zero j;have hv:T.edgeVec' j≠0:=T.edgeVec'_ne_zero j;have hD:cross (T.edgeVec j) (T.edgeVec' j)=T.det:=T.cross_edgeVec j;have hdet:T.det≠0:=T.det_ne_zero;have hang:T.localAngle (T.pts j)=InnerProductGeometry.angle (T.edgeVec j) (T.edgeVec' j):=by rw[T.localAngle_vertex,T.cornerAngle_eq_angle]
 have hmem:∀ y:Plane,dist y (T.pts j) < r→(y∈T.carrier↔y - T.pts j∈vertexCone (T.edgeVec j) (T.edgeVec' j)):=by
   intro y hy;have h:y∈T.carrier∩Metric.ball (T.pts j) r↔y∈{y:Plane | y - T.pts j∈vertexCone (T.edgeVec j) (T.edgeVec' j)}∩Metric.ball (T.pts j) r:=by rw[hEq]
   have hb:y∈Metric.ball (T.pts j) r:=by simpa[Metric.mem_ball] using hy
   simpa[hb] using h
 rcases lt_or_gt_of_ne hdet with hneg | hpos
 · refine⟨toV2 (T.edgeVec' j),toV2 (T.edgeVec j),Or.inl ?_,⟨r,hr,fun y hy=>?_⟩,?_,Or.inl ⟨j,rfl,Or.inr ⟨rfl,rfl⟩⟩⟩
   · rw[crs_toV2,cross_swap,hD];linarith
   · rw[hmem y hy,vertexCone_iff_neg (by rw[hD];exact hneg)]
   · rw[hang];exact wd_eq_angle_swap hu hv (by rw[hD];exact hneg.le)
 · refine⟨toV2 (T.edgeVec j),toV2 (T.edgeVec' j),Or.inl ?_,⟨r,hr,fun y hy=>?_⟩,?_,Or.inl ⟨j,rfl,Or.inl ⟨rfl,rfl⟩⟩⟩
   · rw[crs_toV2,hD];exact hpos
   · rw[hmem y hy,vertexCone_iff_pos (by rw[hD];exact hpos)]
   · rw[hang];exact wd_eq_angle hu hv (by rw[hD];exact hpos.le)
theorem inCone_straight_iff (p:V2) (z:V2):inCone p (-p.1,-p.2) z↔0 ≤ crs p z:=by
 unfold inCone crs;constructor
 · rintro⟨h,_⟩;exact h
 · intro h;exact⟨h,by nlinarith⟩
theorem fin3_add_ne (j:Fin 3):j+1≠j+2:=by revert j;decide
theorem fin3_ne_one (j:Fin 3):j+1≠j:=by revert j;decide
theorem fin3_ne_two (j:Fin 3):j+2≠j:=by revert j;decide
theorem fin3_e1 (m:Fin 3):(m+1)+2=m:=by revert m;decide
theorem fin3_e2 (m:Fin 3):(m+1)+1=m+2:=by revert m;decide
theorem localAngle_of_edge_coords (T:Tri) (m:Fin 3) (V:Plane) (h0:T.basis.coord m V=0) (hpos:∀ j,j≠m→0 < T.basis.coord j V):T.localAngle V=Real.pi:=by
 classical
 have hv:¬ ∃ j,V=T.pts j:=by
   rintro⟨j,hj⟩
   have h1:T.basis.coord (j+1) V=0:=by rw[hj];exact T.basis.coord_apply_ne (fin3_ne_one j)
   have h2:T.basis.coord (j+2) V=0:=by rw[hj];exact T.basis.coord_apply_ne (fin3_ne_two j)
   by_cases hm1:j+1=m
   · have hm2:j+2≠m:=fun h=>fin3_add_ne j (hm1.trans h.symm);exact absurd h2 (hpos _ hm2).ne'
   · exact absurd h1 (hpos _ hm1).ne'
 have hIn:¬ ∀ j,0 < T.basis.coord j V:=fun h=>absurd h0 (ne_of_gt (h m));rw[Tri.localAngle,dif_neg hv,if_neg hIn,if_pos ⟨m,h0,hpos⟩]
theorem crs_straight (p:V2):crs p (-p.1,-p.2)=0:=by unfold crs;ring
theorem dt_straight_neg {p:V2} (hp:p≠0):dt p (-p.1,-p.2) < 0:=by have:=nsq_pos hp;unfold dt;unfold nsq at this;nlinarith
theorem wd_straight {p:V2} (hp:p≠0):wd p (-p.1,-p.2)=Real.pi:=by unfold wd;rw[Complex.arg_eq_pi_iff];exact⟨dt_straight_neg hp,crs_straight p⟩
theorem wd_ext {a:V2} (ha:a≠0):wd (-a.1,-a.2) a=Real.pi:=by
 have hp:((-a.1,-a.2):V2)≠0:=by intro h;apply ha;have h1:-a.1=0:=congrArg Prod.fst h;have h2:-a.2=0:=congrArg Prod.snd h;exact Prod.ext (show a.1=0 by linarith) (show a.2=0 by linarith)
 have:=wd_straight hp
 simpa using this
theorem straight_sector (T:Tri) (m:Fin 3) (V:Plane) (h0:T.basis.coord m V=0) (hpos:∀ j,j≠m→0 < T.basis.coord j V):
   ∃ p q:V2,SecOK p q∧LocalCone T V p q∧wd p q=T.localAngle V∧SectorSpec T V p q:=by
 classical
 set e:Plane:=T.pts (m+2) - T.pts (m+1) with hedef;have he:e≠0:=by rw[hedef,sub_ne_zero];intro h;exact (fin3_add_ne m) (T.indep.injective h).symm
 have hdet:T.det≠0:=T.det_ne_zero;have hcd:∀ y:Plane,T.basis.coord m y*T.det=cross e (y - T.pts (m+1)):=by intro y;have:=T.coord_mul_det (m+1) y;rw[fin3_e1,fin3_e2] at this;exact this
 have hcdV:cross e (V - T.pts (m+1))=0:=by rw[←hcd V,h0,zero_mul]
 have hcr:∀ y:Plane,cross e (y - V)=T.basis.coord m y*T.det:=by
   intro y;have:cross e (y - V)=cross e (y - T.pts (m+1)) - cross e (V - T.pts (m+1)):=by simp only[cross,PiLp.sub_apply];ring
   rw[this,hcdV,←hcd y];ring
 obtain⟨r,hr,hEq⟩:=T.inter_ball_eq_halfplane m (x:=V) (hpos _ (fin3_ne_one m))
   (hpos _ (fin3_ne_two m))
 have hmem:∀ y:Plane,dist y V < r→(y∈T.carrier↔0 ≤ T.basis.coord m y):=by
   intro y hy;have h:y∈T.carrier∩Metric.ball V r↔y∈{y | 0 ≤ T.basis.coord m y}∩Metric.ball V r:=by rw[hEq]
   have hb:y∈Metric.ball V r:=by simpa[Metric.mem_ball] using hy
   simpa[hb] using h
 have hang:T.localAngle V=Real.pi:=localAngle_of_edge_coords T m V h0 hpos;have hv:¬ ∃ j,V=T.pts j:=by
   rintro⟨j,hj⟩
   have h1:T.basis.coord (j+1) V=0:=by rw[hj];exact T.basis.coord_apply_ne (fin3_ne_one j)
   have h2:T.basis.coord (j+2) V=0:=by rw[hj];exact T.basis.coord_apply_ne (fin3_ne_two j)
   by_cases hm1:j+1=m
   · have hm2:j+2≠m:=fun h=>fin3_add_ne j (hm1.trans h.symm);exact absurd h2 (hpos _ hm2).ne'
   · exact absurd h1 (hpos _ hm1).ne'
 have hvne:∀ k,T.pts k≠V:=fun k hk=>hv ⟨k,hk.symm⟩;have hpne:toV2 e≠0:=toV2_ne_zero he;have hcrs0:∀ p:V2,crs p (-p.1,-p.2)=0:=by intro p;unfold crs;ring
 have hdtn:∀ p:V2,p≠0→ dt p (-p.1,-p.2) < 0:=by intro p hp;have:=nsq_pos hp;unfold dt;unfold nsq at this;nlinarith
 have hwd:∀ p:V2,p≠0→ wd p (-p.1,-p.2)=Real.pi:=by intro p hp;unfold wd;rw[Complex.arg_eq_pi_iff];exact⟨hdtn p hp,hcrs0 p⟩
 rcases lt_or_gt_of_ne hdet with hneg | hposd
 · set pp:V2:=toV2 (T.pts (m+1) - T.pts (m+2)) with hppdef;have hneg_e:T.pts (m+1) - T.pts (m+2)=-e:=by rw[hedef,neg_sub]
   have hpp:pp≠0:=by rw[hppdef,hneg_e];exact toV2_ne_zero (neg_ne_zero.mpr he)
   refine⟨pp,(-pp.1,-pp.2),Or.inr ⟨hcrs0 pp,hdtn pp hpp⟩,⟨r,hr,fun y hy=>?_⟩,?_,Or.inr ⟨hvne,m,h0,hpos,rfl,Or.inr rfl⟩⟩
   · rw[hmem y hy,inCone_straight_iff,hppdef,crs_toV2,hneg_e,cross_neg_left,hcr y];constructor
     · intro h;nlinarith[mul_nonneg h (neg_nonneg.mpr hneg.le)]
     · intro h;by_contra hc;push_neg at hc;nlinarith[mul_pos_of_neg_of_neg hc hneg]
   · rw[hang];exact hwd pp hpp
 · set pp:V2:=toV2 e with hppdef;have hpp:pp≠0:=hpne;refine⟨pp,(-pp.1,-pp.2),Or.inr ⟨hcrs0 pp,hdtn pp hpp⟩,⟨r,hr,fun y hy=>?_⟩,?_,Or.inr ⟨hvne,m,h0,hpos,rfl,Or.inl rfl⟩⟩
   · rw[hmem y hy,inCone_straight_iff,hppdef,crs_toV2,hcr y];constructor
     · intro h;nlinarith[mul_nonneg h hposd.le]
     · intro h;by_contra hc;push_neg at hc;nlinarith[mul_neg_of_neg_of_pos hc hposd]
   · rw[hang];exact hwd pp hpp
theorem Tri.localAngle_eq_zero_of_not_mem (T:Tri) {V:Plane} (h:V∉T.carrier):T.localAngle V=0:=by
 classical
 rw[Tri.localAngle]
 split
 · rename_i hv
   have hvmem:V∈Set.range T.pts:=⟨hv.choose,hv.choose_spec.symm⟩;exact absurd (subset_convexHull ℝ _ hvmem) h
 · split
   · rename_i hall
     have hint:V∈interior T.carrier:=(T.mem_interior_iff_coord_pos _).mpr hall;exact absurd (interior_subset hint) h
   · split
     · rename_i hedge
       obtain⟨kk,hkk1,hkk2⟩:=hedge;have hmem:V∈T.carrier:=by
         rw[T.carrier_eq_nonneg_coord];intro j;rcases eq_or_ne j kk with rfl | hne
         · exact hkk1.ge
         · exact (hkk2 j hne).le
       exact absurd hmem h
     · rfl
theorem local_sector (T:Tri) {V:Plane} (hV:V∈T.carrier) (hint:V∉interior T.carrier):
   ∃ p q:V2,SecOK p q∧LocalCone T V p q∧wd p q=T.localAngle V∧SectorSpec T V p q:=by
 classical
 by_cases hvert:∃ j,V=T.pts j
 · obtain⟨j,rfl⟩:=hvert;exact corner_sector T j
 · push_neg at hvert
   rcases T.classify (fun k h=>hvert k h) with hpos | ⟨k,hk0,hk⟩ | ⟨k,hkneg⟩
   · exact absurd ((T.mem_interior_iff_coord_pos V).mpr hpos) hint
   · exact straight_sector T k V hk0 hk
   · rw[T.carrier_eq_nonneg_coord] at hV;exact absurd (hV k) (not_le.mpr hkneg)
variable {N:ℕ}
theorem inCone_smul_iff {p q z:V2} {c:ℝ} (hc:0 < c):
   inCone p q (c*z.1,c*z.2)↔inCone p q z:=by
 unfold inCone crs;simp only;constructor
 · rintro⟨h1,h2⟩
   constructor
   · by_contra h;push_neg at h;nlinarith[mul_pos hc (neg_pos.mpr h)]
   · by_contra h;push_neg at h;nlinarith[mul_pos hc (neg_pos.mpr h)]
 · rintro⟨h1,h2⟩
   constructor<;>nlinarith[mul_nonneg hc.le h1,mul_nonneg hc.le h2]
open Erdos634.CertCoord in
noncomputable def ptOf (V:Plane) (z:V2) (ε:ℝ):Plane:=V+ε•mkPt z.1 z.2
open Erdos634.CertCoord in
theorem toV2_ptOf (V:Plane) (z:V2) (ε:ℝ):toV2 (ptOf V z ε - V)=(ε*z.1,ε*z.2):=by simp[toV2,ptOf]
open Erdos634.CertCoord in
theorem exists_ptOf_small (V:Plane) (z:V2) {r:ℝ} (hr:0 < r):
   ∃ ε > 0,dist (ptOf V z ε) V < r:=by
 refine⟨r/(2*(‖mkPt z.1 z.2‖+1)),by positivity,?_⟩
 rw[dist_eq_norm];have:ptOf V z (r/(2*(‖mkPt z.1 z.2‖+1))) - V=(r/(2*(‖mkPt z.1 z.2‖+1)))•mkPt z.1 z.2:=by simp[ptOf]
 rw[this,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
 have hn:=norm_nonneg (mkPt z.1 z.2);rw[div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
 nlinarith
theorem exists_min_pos {ι:Type*} [Finite ι] (r:ι→ℝ) (hr:∀ i,0 < r i):∃ r0 > 0,∀ i,r0 ≤ r i:=by
 by_cases hne:Nonempty ι
 · obtain⟨i0,hi0⟩:=Finite.exists_min r;exact⟨r i0,hr i0,hi0⟩
 · exact⟨1,one_pos,fun i=>absurd ⟨i⟩ hne⟩
theorem mem_interior_of_inInt {T:Tri} {V:Plane} {p q:V2} {r:ℝ} (hr:∀ y:Plane,dist y V < r→(y∈T.carrier↔inCone p q (toV2 (y - V)))) {y:Plane} (hy:dist y V < r) (hi:inInt p q (toV2 (y - V))):y∈interior T.carrier:=by
 have c0:Continuous (fun y:Plane=>y 0):=by fun_prop
 have c1:Continuous (fun y:Plane=>y 1):=by fun_prop
 have hc1:Continuous (fun y:Plane=>crs p (toV2 (y - V))):=by unfold crs toV2;simp only[PiLp.sub_apply];fun_prop
 have hc2:Continuous (fun y:Plane=>crs (toV2 (y - V)) q):=by unfold crs toV2;simp only[PiLp.sub_apply];fun_prop
 have hopen:IsOpen {y:Plane | dist y V < r∧(0 < crs p (toV2 (y - V))∧0 < crs (toV2 (y - V)) q)} :=
   (isOpen_lt (continuous_id.dist continuous_const) continuous_const).inter
     ((isOpen_lt continuous_const hc1).inter (isOpen_lt continuous_const hc2))
 refine interior_maximal ?_ hopen ⟨hy,hi.1,hi.2⟩
 intro y ⟨hy1,hy2,hy3⟩;exact (hr y hy1).mpr ⟨hy2.le,hy3.le⟩
end EG9
end
section
namespace EG9
open EM9
variable {N:ℕ}
theorem edge_coords_not_vertex (T:Tri) (m:Fin 3) (V:Plane) (h0:T.basis.coord m V=0) (hpos:∀ j,j≠m→0 < T.basis.coord j V):∀ k,T.pts k≠V:=by
 intro k hk;have h1:T.basis.coord (k+1) V=0:=by rw[←hk];exact T.basis.coord_apply_ne (fin3_ne_one k)
 have h2:T.basis.coord (k+2) V=0:=by rw[←hk];exact T.basis.coord_apply_ne (fin3_ne_two k)
 by_cases hm1:k+1=m
 · have hm2:k+2≠m:=fun h=>fin3_add_ne k (hm1.trans h.symm);exact absurd h2 (hpos _ hm2).ne'
 · exact absurd h1 (hpos _ hm1).ne'
theorem secOK_ext {a:V2} (ha:a≠0):SecOK (-a.1,-a.2) a:=by
 have hp:((-a.1,-a.2):V2)≠0:=by intro h;apply ha;have h1:-a.1=0:=congrArg Prod.fst h;have h2:-a.2=0:=congrArg Prod.snd h;exact Prod.ext (show a.1=0 by linarith) (show a.2=0 by linarith)
 right;have h1:=crs_straight (-a.1,-a.2);have h2:=dt_straight_neg hp;simp only[neg_neg] at h1 h2;exact⟨h1,h2⟩
end EG9
end
section
open EM9
namespace EG9
variable {N:ℕ}
theorem perm_opp (σ:Equiv.Perm (Fin 3)) (k:Fin 3):
   (σ (k+2)+1=σ k∧σ (k+2)+2=σ (k+1))∨(σ (k+2)+1=σ (k+1)∧σ (k+2)+2=σ k):=by
 revert σ k;decide
theorem fin3_p2p1 (k:Fin 3):k+2+1=k:=by revert k;decide
theorem fin3_p2p2 (k:Fin 3):k+2+2=k+1:=by revert k;decide
theorem nsq_toV2_sub (x y:Plane):nsq (toV2 (x - y))=dist x y^2:=by rw[nsq_toV2,←dist_eq_norm]
theorem perm_adj (σ:Equiv.Perm (Fin 3)) (k:Fin 3):
   (σ (k+1)=σ k+1∧σ (k+2)=σ k+2)∨(σ (k+1)=σ k+2∧σ (k+2)=σ k+1):=by
 revert σ k;decide
end EG9
end
section
open EM9
namespace EG9
variable {N:ℕ}
def armP (kk:Fin 3) (fl:Bool):Fin 3:=if fl then kk+2 else kk+1
def armQ (kk:Fin 3) (fl:Bool):Fin 3:=if fl then kk+1 else kk+2
theorem scd9 {T:Tri} {V:Plane} {p q:V2} (hspec:SectorSpec T V p q) (hv:∃ k,T.pts k=V):
   ∃(kk:Fin 3) (fl:Bool),T.pts kk=V∧p=toV2 (T.pts (armP kk fl) - V)∧q=toV2 (T.pts (armQ kk fl) - V):=by
 rcases hspec with ⟨k,hk,hpq⟩ | ⟨hnv,-⟩
 · rcases hpq with ⟨h1,h2⟩ | ⟨h1,h2⟩
   · exact⟨k,false,hk,by simp[armP,h1],by simp[armQ,h2]⟩
   · exact⟨k,true,hk,by simp[armP,h1],by simp[armQ,h2]⟩
 · obtain⟨k,hk⟩:=hv;exact absurd hk (hnv k)
theorem armP_ne (kk:Fin 3) (fl:Bool):armP kk fl≠kk:=by
 cases fl
 · exact fin3_ne_one kk
 · exact fin3_ne_two kk
theorem armQ_ne (kk:Fin 3) (fl:Bool):armQ kk fl≠kk:=by
 cases fl
 · exact fin3_ne_two kk
 · exact fin3_ne_one kk
theorem armPQ_ne (kk:Fin 3) (fl:Bool):armP kk fl≠armQ kk fl:=by
 cases fl
 · exact fin3_add_ne kk
 · exact (fin3_add_ne kk).symm
theorem fin3_arm (kk a:Fin 3) (h:a≠kk):a=kk+1∨a=kk+2:=by revert kk a;decide
theorem arm_unique (T:Tri) (V:Plane) (kk:Fin 3) (hk:T.pts kk=V) (a b:Fin 3) (ha:a≠kk) (hb:b≠kk) (d:V2) (h1:Par (toV2 (T.pts a - V)) d) (h2:Par (toV2 (T.pts b - V)) d):a=b:=by
 by_contra hab
 have hD:cross (T.pts (kk+1) - T.pts kk) (T.pts (kk+2) - T.pts kk)=T.det:=T.det_cyclic kk;have hdet:T.det≠0:=T.det_ne_zero;have hpar:=h1.trans h2.symm;have hcrs:=hpar.1;rw[crs_toV2] at hcrs;subst hk;rcases fin3_arm kk a ha with rfl | rfl<;>rcases fin3_arm kk b hb with rfl | rfl
 · exact hab rfl
 · exact hdet (hD ▸ hcrs)
 · rw[cross_swap,neg_eq_zero] at hcrs;exact hdet (hD ▸ hcrs)
 · exact hab rfl
end EG9
end
section
namespace EG9
open EM9
variable {N:ℕ}
theorem wd_neg_left {p q:V2} (h:0 < crs p q):wd (-q.1,-q.2) p=Real.pi - wd p q:=by
 unfold wd;have hz:(⟨dt p q,crs p q⟩:ℂ)≠0:=by intro h0;have:=congrArg Complex.im h0;simp at this;linarith
 have h2:(⟨dt (-q.1,-q.2) p,crs (-q.1,-q.2) p⟩:ℂ)=⟨-dt p q,crs p q⟩:=by
   apply Complex.ext
   · simp[dt];ring
   · simp[crs];ring
 rw[h2,Complex.arg_of_im_pos (by simpa using h),Complex.arg_of_im_pos (by simpa using h)]
 have hn:‖(⟨-dt p q,crs p q⟩:ℂ)‖=‖(⟨dt p q,crs p q⟩:ℂ)‖:=by
   have e:‖(⟨-dt p q,crs p q⟩:ℂ)‖^2=‖(⟨dt p q,crs p q⟩:ℂ)‖^2:=by rw[Complex.sq_norm,Complex.sq_norm,Complex.normSq_mk,Complex.normSq_mk];ring
   exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp e
 rw[hn];simp only[Complex.re_ofReal_mul];rw[show (-dt p q)/‖(⟨dt p q,crs p q⟩:ℂ)‖=-(dt p q/‖(⟨dt p q,crs p q⟩:ℂ)‖) by ring,Real.arccos_neg]
theorem crs_pos_of_corner {T:Tri} {V:Plane} {p q:V2} (hok:SecOK p q) (hspec:SectorSpec T V p q) (hv:∃ k,T.pts k=V):0 < crs p q:=by
 rcases hspec with ⟨k,hk,hpq⟩ | ⟨hnv,_⟩
 · have hD:cross (T.pts (k+1) - T.pts k) (T.pts (k+2) - T.pts k)=T.det:=T.det_cyclic k;have hdet:T.det≠0:=T.det_ne_zero;subst hk;rcases hpq with ⟨h1,h2⟩ | ⟨h1,h2⟩
   · subst h1 h2;rcases hok with h | ⟨h0,_⟩
     · exact h
     · rw[crs_toV2,hD] at h0;exact absurd h0 hdet
   · subst h1 h2;rcases hok with h | ⟨h0,_⟩
     · exact h
     · rw[crs_toV2,cross_swap,hD] at h0;exact absurd (neg_eq_zero.mp h0) hdet
 · obtain⟨k,hk⟩:=hv;exact absurd hk (hnv k)
end EG9
end
section
open EM9
namespace EG9
variable {N:ℕ}
def TriStep (T:Tri) (d:V2) (U U' : Plane):Prop :=
 ∃ kk f g:Fin 3,T.pts kk=U∧T.pts f=U' ∧ f≠kk∧g≠kk∧g≠f∧Par (toV2 (U' - U)) d∧0 < crs d (toV2 (T.pts g - U))
theorem arm_cases (kk:Fin 3) (fl:Bool) (f:Fin 3) (h:f≠kk):f=armP kk fl∨f=armQ kk fl:=by rcases fin3_arm kk f h with h1 | h1<;>cases fl<;>simp[armP,armQ,h1]
theorem triStep_start {T:Tri} {d:V2} {U U' : Plane} (hS:TriStep T d U U') {p q:V2} (kk' : Fin 3) (fl:Bool) (hk' : T.pts kk' = U) (hp:p=toV2 (T.pts (armP kk' fl) - U)) (hq:q=toV2 (T.pts (armQ kk' fl) - U)) (hok:SecOK p q):
   Par p d:=by
 obtain⟨kk,f,g,hk,hf,hfk,hgk,hgf,hpar,hleft⟩:=hS;have hkk:kk=kk' := T.indep.injective (hk.trans hk'.symm);subst hkk;rcases arm_cases kk fl f hfk with h | h
 · rw[hp,←h,hf];exact hpar
 · 
   have hg:g=armP kk fl:=by
     rcases arm_cases kk fl g hgk with h' | h'
     · exact h'
     · exact absurd (h'.trans h.symm) hgf
   exfalso;have hqpar:Par q d:=by rw[hq,←h,hf];exact hpar
   obtain⟨c,hc,hcq⟩:=hqpar.smul;have hpl:0 < crs d p:=by rw[hp,←hg];exact hleft
   have hcrs:crs p q=-(c*crs d p):=by rw[hcq];unfold crs;ring
   rcases hok with h1 | ⟨h1,_⟩
   · nlinarith[mul_pos hc hpl]
   · nlinarith[mul_pos hc hpl]
theorem triStep_end {T:Tri} {d:V2} {U U' : Plane} (hS:TriStep T d U U') {p q:V2} (kk' : Fin 3) (fl:Bool) (hk' : T.pts kk' = U') (hp:p=toV2 (T.pts (armP kk' fl) - U')) (hq:q=toV2 (T.pts (armQ kk' fl) - U')) (hok:SecOK p q):
   Par q (-d.1,-d.2):=by
 obtain⟨kk,f,g,hk,hf,hfk,hgk,hgf,hpar,hleft⟩:=hS;have hff:f=kk' := T.indep.injective (hf.trans hk'.symm);subst hff;obtain⟨c,hc,hcw⟩:=hpar.smul;have hd0:d≠0:=hpar.ne_right;have ha1:toV2 (T.pts kk - T.pts f)=(-(toV2 (U' - U)).1,-(toV2 (U' - U)).2):=by rw[←hk,←hf];unfold toV2;ext<;>simp
 have ha2:toV2 (T.pts g - T.pts f)=((toV2 (T.pts g - U)).1 - (toV2 (U' - U)).1,(toV2 (T.pts g - U)).2 - (toV2 (U' - U)).2):=by
   rw[←hf];unfold toV2;ext<;>simp[←hk]
   all_goals ring
 have hl2:0 < crs d (toV2 (T.pts g - T.pts f)):=by rw[ha2,hcw];unfold crs at hleft ⊢;simp only at hleft ⊢;nlinarith[hleft]
 rw[←hf] at hp hq;rcases arm_cases f fl kk hfk.symm with h1 | h1<;>rcases arm_cases f fl g hgf with h2 | h2
 · exact absurd (h1.trans h2.symm) hgk.symm
 · 
   exfalso;have hpq:crs p q=-(c*crs d (toV2 (T.pts g - T.pts f))):=by rw[hp,hq,←h1,←h2,ha1,hcw];unfold crs;simp only;ring
   rcases hok with h | ⟨h,_⟩
   · nlinarith[mul_pos hc hl2]
   · nlinarith[mul_pos hc hl2]
 · 
   rw[hq,←h1,ha1,hcw];apply smul_par hc (by intro h;apply hd0;have h1' : -d.1=0:=congrArg Prod.fst h;have h2' : -d.2=0:=congrArg Prod.snd h;exact Prod.ext (show d.1=0 by linarith) (show d.2=0 by linarith))
   ext<;>simp
 · exact absurd (h1.trans h2.symm) hgk.symm
theorem plus_ray_int {p q:V2} (hs:SecOK p q):
   ∃ δ > 0,∀ ε:ℝ,0 < ε→ε < δ→ inInt p q (zplus p ε):=by
 have hp:=nsq_pos hs.ne_p;have e1:∀ ε,crs p (zplus p ε)=ε*nsq p:=by intro ε;unfold crs zplus nsq;ring
 have e2:∀ ε,crs (zplus p ε) q=crs p q+ε*(-(dt p q)):=by intro ε;unfold crs dt zplus;ring
 rcases hs with h | ⟨h0,hd⟩
 · obtain⟨δ,hδ,H⟩:=affine_pos_small (crs p q) (-(dt p q)) h;refine⟨δ,hδ,fun ε hε hεδ=>⟨?_,?_⟩⟩
   · rw[e1];positivity
   · rw[e2];exact H ε hε hεδ
 · refine⟨1,one_pos,fun ε hε _=>⟨?_,?_⟩⟩
   · rw[e1];positivity
   · rw[e2,h0];nlinarith
theorem start_inj {ι:Type*} (p q:ι→ V2) (hok:∀ s,SecOK (p s) (q s)) (hdis:∀ s t,s≠t→∀ z,¬ (inInt (p s) (q s) z∧inInt (p t) (q t) z)) {s t:ι} (hst:s≠t):
   ¬ Par (p t) (p s):=by
 intro hpar;obtain⟨c,hc,hcq⟩:=hpar.smul;obtain⟨d1,hd1,H1⟩:=plus_ray_int (hok s);obtain⟨d2,hd2,H2⟩:=plus_ray_int (hok t);set ε:=min d1 d2/2 with hε;have hεpos:0 < ε:=by have:=lt_min hd1 hd2;positivity
 have hε1:ε < d1:=by have:=min_le_left d1 d2;linarith[lt_min hd1 hd2]
 have hε2:ε < d2:=by have:=min_le_right d1 d2;linarith[lt_min hd1 hd2]
 have h1:=H1 ε hεpos hε1;have h2:=H2 ε hεpos hε2;have hz:zplus (p t) ε=(c*(zplus (p s) ε).1,c*(zplus (p s) ε).2):=by rw[hcq];unfold zplus;ext<;>simp<;>ring
 rw[hz] at h2;exact hdis s t hst (zplus (p s) ε) ⟨h1,(inInt_smul_iff hc).mp h2⟩
theorem par_neg {u v:V2} (h:Par u v):Par (-u.1,-u.2) (-v.1,-v.2):=by
 obtain⟨h1,h2⟩:=h;refine⟨?_,?_⟩
 · unfold crs at h1 ⊢;simp only;linarith
 · unfold dt at h2 ⊢;simp only;linarith
theorem convex_leftHalf (d:V2) (X0:Plane):Convex ℝ {y:Plane | 0 ≤ crs d (toV2 (y - X0))}:=by
 intro x hx y hy a b ha hb hab;simp only[Set.mem_setOf_eq] at hx hy ⊢;unfold crs toV2 at *;simp only[PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul] at hx hy ⊢;have:a=1 - b:=by linarith
 subst this;nlinarith[mul_nonneg ha hx,mul_nonneg hb hy]
theorem fin3_three (kk f g:Fin 3) (h1:f≠kk) (h2:g≠kk) (h3:g≠f) (j:Fin 3):
   j=kk∨j=f∨j=g:=by
 revert kk f g j;decide
theorem triStep_left_half {T:Tri} {d:V2} {X0 Y0:Plane} (hS:TriStep T d X0 Y0):
   T.carrier⊆{y:Plane | 0 ≤ crs d (toV2 (y - X0))}:=by
 obtain⟨kk,f,g,hk,hf,hfk,hgk,hgf,hpar,hleft⟩:=hS;obtain⟨c,hc,hcw⟩:=hpar.smul;have hv:∀ j,T.pts j∈{y:Plane | 0 ≤ crs d (toV2 (y - X0))}:=by
   intro j;simp only[Set.mem_setOf_eq];rcases fin3_three kk f g hfk hgk hgf j with rfl | rfl | rfl
   · rw[hk];unfold crs toV2;simp
   · rw[hf,hcw];unfold crs;simp only;ring_nf;exact le_refl _
   · exact hleft.le
 exact convexHull_min (by rintro _ ⟨j,rfl⟩;exact hv j) (convex_leftHalf d X0)
theorem pT_par_d {T:Tri} {d:V2} {X0 Y0:Plane} (hS:TriStep T d X0 Y0) {V:Plane} (hV:crs d (toV2 (V - X0))=0) {pT:V2} (hpT:pT≠0) (hloc:LocalCone T V pT (-pT.1,-pT.2)):Par pT d:=by
 obtain⟨r,hr,hiff⟩:=hloc;have hd0:d≠0:=by obtain⟨-,-,-,-,-,-,-,-,hpar,-⟩:=hS;exact hpar.ne_right
 have key:∀ z:V2,0 ≤ crs pT z→0 ≤ crs d z:=by
   intro z hz;obtain⟨ε,hε,hdist⟩:=exists_ptOf_small V z hr;have h1:ptOf V z ε∈T.carrier:=by rw[hiff _ hdist,toV2_ptOf,inCone_straight_iff];unfold crs at hz ⊢;simp only;nlinarith[mul_nonneg hε.le hz]
   have h2:=triStep_left_half hS h1;simp only[Set.mem_setOf_eq] at h2;have h3:toV2 (ptOf V z ε - X0)=((toV2 (ptOf V z ε - V)).1+(toV2 (V - X0)).1,(toV2 (ptOf V z ε - V)).2+(toV2 (V - X0)).2):=by unfold toV2;ext<;>simp
   rw[h3,toV2_ptOf] at h2;unfold crs at h2 hV ⊢;simp only at h2 hV ⊢
   by_contra hcon
   push_neg at hcon
   nlinarith[mul_pos hε (neg_pos.mpr hcon)]
 have a1:=key pT (by unfold crs;ring_nf;exact le_refl _)
 have a2:=key (-pT.1,-pT.2) (by unfold crs;simp only;ring_nf;exact le_refl _)
 have hcr:crs pT d=0:=by unfold crs at a1 a2 ⊢;simp only at a1 a2;linarith
 have a3:=key (-pT.2,pT.1) (by have:=nsq_pos hpT;unfold crs nsq at *;simp only;nlinarith)
 refine⟨hcr,?_⟩
 have hnn:0 ≤ dt pT d:=by unfold crs dt at *;simp only at a3 ⊢;nlinarith
 rcases hnn.eq_or_lt with h | h
 · exfalso;exact hpT (eq_zero_of_crs_dt hd0 hcr h.symm)
 · exact h
theorem triStep_of_start {T:Tri} {d:V2} {U:Plane} (kk:Fin 3) (fl:Bool) (hk:T.pts kk=U) {p q:V2} (hp:p=toV2 (T.pts (armP kk fl) - U)) (hq:q=toV2 (T.pts (armQ kk fl) - U)) (hcrs:0 < crs p q) (hpar:Par p d):TriStep T d U (T.pts (armP kk fl)):=by
 obtain⟨c,hc,hcp⟩:=hpar.smul;refine⟨kk,armP kk fl,armQ kk fl,hk,rfl,armP_ne kk fl,armQ_ne kk fl,(armPQ_ne kk fl).symm,?_,?_⟩
 · rw[←hp];exact hpar
 · have h1:crs p q=c*crs d q:=by rw[hcp];unfold crs;ring
   rw[←hq];rw[h1] at hcrs;exact (mul_pos_iff_of_pos_left hc).mp hcrs
theorem dist_of_toV2 {x y:Plane} {c:ℝ} (hc:0 ≤ c) {d:V2} (h:toV2 (y - x)=(c*d.1,c*d.2)):
   dist y x=c*Real.sqrt (nsq d):=by
 have h1:dist y x^2=(c*Real.sqrt (nsq d))^2:=by rw[←nsq_toV2_sub,h,mul_pow,Real.sq_sqrt (nsq_nonneg d)];unfold nsq;simp only;ring
 exact (pow_left_inj₀ dist_nonneg (mul_nonneg hc (Real.sqrt_nonneg _)) two_ne_zero).mp h1
end EG9
end
section
open EM9
namespace EG9
variable {N:ℕ}
theorem inCone_convex {p q x y:V2} (hx:inCone p q x) (hy:inCone p q y) {a b:ℝ} (ha:0 ≤ a) (hb:0 ≤ b) (hab:a+b=1):inCone p q ((a*x.1+b*y.1,a*x.2+b*y.2):V2):=by unfold inCone crs at *;obtain⟨hx1,hx2⟩:=hx;obtain⟨hy1,hy2⟩:=hy;constructor<;>simp only<;>nlinarith[mul_nonneg ha hx1,mul_nonneg hb hy1,mul_nonneg ha hx2,mul_nonneg hb hy2]
namespace ExtFan
variable {D:Dissection N} {V:Plane} {κ:Type} [Fintype κ]
end ExtFan
end EG9
end
section
namespace ED9
open EM9
variable {M N:ℕ}
structure RD9 (N:ℕ) where
 region:Set Plane
 tile:Fin N→ Tri
 covers:(⋃ i,(tile i).carrier)=region
 interiors_disjoint:
   Pairwise fun i j=>Disjoint (interior (tile i).carrier) (interior (tile j).carrier)
def _root_.EM9.Dissection.toRegion (D:Dissection N):RD9 N where
 region:=D.target.carrier
 tile:=D.tile
 covers:=D.covers
 interiors_disjoint:=D.interiors_disjoint
namespace RD9
end RD9
structure CRD9 (N:ℕ) extends RD9 N where
 model:Tri
 tiles_congruent:∀ i,(tile i).Congruent model
def _root_.EM9.CD9.toRegion (D:CD9 N):
   CRD9 N where
 toRD9:=D.toDissection.toRegion
 model:=D.model
 tiles_congruent:=D.tiles_congruent
variable {N:ℕ}
end ED9
end
section
open MeasureTheory EM9 ED9 EG9
namespace ER9
variable {N:ℕ}
theorem not_interior_of_mem_other (D:RD9 N) {i j:Fin N} (hij:i≠j) {V:Plane} (hi:V∈(D.tile i).carrier):V∉interior (D.tile j).carrier:=by
 intro hj;have hcl:V∈closure (interior (D.tile i).carrier):=by
   rw[(D.tile i).convex.closure_interior_eq_closure_of_nonempty_interior (D.tile i).interior_nonempty,(D.tile i).isCompact.isClosed.closure_eq]
   exact hi
 obtain⟨y,hy1,hy2⟩:=mem_closure_iff.mp hcl _ isOpen_interior hj;exact Set.disjoint_left.mp (D.interiors_disjoint hij) hy2 hy1
theorem not_interior_of_vertex (D:RD9 N) {V:Plane} (hv:∃ i k,(D.tile i).pts k=V) (j:Fin N):V∉interior (D.tile j).carrier:=by
 obtain⟨i,k,hk⟩:=hv;have hmem:V∈(D.tile i).carrier:=hk ▸ subset_convexHull ℝ _ ⟨k,rfl⟩
 by_cases hij:i=j
 · subst hij;intro hint;have h1:=(D.tile i).mem_interior_iff_coord_pos V |>.mp hint
   have h2:(D.tile i).basis.coord (k+1) V=0:=by rw[←hk];exact (D.tile i).basis.coord_apply_ne (fin3_ne_one k)
   exact absurd h2 (h1 _).ne'
 · exact not_interior_of_mem_other D hij hmem
def AtV (D:RD9 N) (V:Plane):Type:={i:Fin N // V∈(D.tile i).carrier}
noncomputable instance (D:RD9 N) (V:Plane):Fintype (AtV D V):=by classical unfold AtV;exact Subtype.fintype _
theorem common_radius (D:RD9 N) (V:Plane) (p q:AtV D V→ V2) (hloc:∀ s:AtV D V,LocalCone (D.tile s.1) V (p s) (q s)):
   ∃ r > 0,(∀ s:AtV D V,∀ y:Plane,dist y V < r→(y∈(D.tile s.1).carrier↔inCone (p s) (q s) (toV2 (y - V))))∧(∀ i:Fin N,V∉(D.tile i).carrier→∀ y:Plane,dist y V < r→ y∉(D.tile i).carrier):=by
 classical
 choose rs hrs hiff using hloc
 have hρ:∀ i:Fin N,∃ ρ > 0,V∉(D.tile i).carrier→∀ y:Plane,dist y V < ρ→ y∉(D.tile i).carrier:=by
   intro i
   by_cases h:V∈(D.tile i).carrier
   · exact⟨1,one_pos,fun h' => absurd h h'⟩
   · have hopen:IsOpen ((D.tile i).carrier)ᶜ:=(D.tile i).isCompact.isClosed.isOpen_compl;obtain⟨ρ,hρ,hball⟩:=Metric.isOpen_iff.mp hopen V h;exact⟨ρ,hρ,fun _ y hy=>hball (by simpa[Metric.mem_ball] using hy)⟩
 choose ρ hρpos hρ' using hρ
 obtain⟨r1,hr1,hle1⟩:=exists_min_pos rs hrs;obtain⟨r2,hr2,hle2⟩:=exists_min_pos ρ hρpos;exact⟨min r1 r2,lt_min hr1 hr2,fun s y hy=>hiff s y (lt_of_lt_of_le hy ((min_le_left _ _).trans (hle1 s))),fun i hi y hy=>hρ' i hi y (lt_of_lt_of_le hy ((min_le_right _ _).trans (hle2 i)))⟩
theorem tiles_disjoint (D:RD9 N) (V:Plane) (p q:AtV D V→ V2) (hloc:∀ s:AtV D V,LocalCone (D.tile s.1) V (p s) (q s)):
   Disjoint' p q:=by
 intro s t hst z ⟨hzs,hzt⟩;obtain⟨rs,hrs,hs⟩:=hloc s;obtain⟨rt,hrt,ht⟩:=hloc t;obtain⟨ε,hε,hd⟩:=exists_ptOf_small V z (lt_min hrs hrt);have hds:dist (ptOf V z ε) V < rs:=lt_of_lt_of_le hd (min_le_left _ _);have hdt:dist (ptOf V z ε) V < rt:=lt_of_lt_of_le hd (min_le_right _ _);rw[←inInt_smul_iff hε,←toV2_ptOf V z ε] at hzs hzt;have h1:=mem_interior_of_inInt hs hds hzs;have h2:=mem_interior_of_inInt ht hdt hzt;have hne:s.1≠t.1:=fun h=>hst (Subtype.ext h);exact Set.disjoint_left.mp (D.interiors_disjoint hne) h1 h2
theorem tiles_cover (D:RD9 N) (V:Plane) (p q:AtV D V→ V2) (hloc:∀ s:AtV D V,LocalCone (D.tile s.1) V (p s) (q s)) (Tgt:Set V2) (R:ℝ) (hR:0 < R) (hT:∀ y:Plane,dist y V < R→(y∈D.region↔toV2 (y - V)∈Tgt)) (hTs:∀ z∈Tgt,∀ t:ℝ,0 < t→((t*z.1,t*z.2):V2)∈Tgt):
   ∀ z∈Tgt,∃ s:AtV D V,inCone (p s) (q s) z:=by
 intro z hz;obtain⟨r,hr,hiff,hout⟩:=common_radius D V p q hloc;obtain⟨ε,hε,hd⟩:=exists_ptOf_small V z (lt_min hr hR);have hd1:dist (ptOf V z ε) V < r:=lt_of_lt_of_le hd (min_le_left _ _);have hd2:dist (ptOf V z ε) V < R:=lt_of_lt_of_le hd (min_le_right _ _);have hy:ptOf V z ε∈D.region:=by rw[hT _ hd2,toV2_ptOf];exact hTs z hz ε hε
 rw[←D.covers] at hy;obtain⟨i,hi⟩:=Set.mem_iUnion.mp hy;have hVi:V∈(D.tile i).carrier:=by
   by_contra hnot
   exact hout i hnot _ hd1 hi
 refine⟨⟨i,hVi⟩,?_⟩
 have:=(hiff ⟨i,hVi⟩ _ hd1).mp hi;rw[toV2_ptOf] at this;exact (inCone_smul_iff hε).mp this
theorem tiles_angle_sum (D:RD9 N) (V:Plane) (p q:AtV D V→ V2) (hwd:∀ s:AtV D V,wd (p s) (q s)=(D.tile s.1).localAngle V):
   ∑ s:AtV D V,wd (p s) (q s)=∑ i,(D.tile i).localAngle V:=by
 classical
 simp only[hwd];have h1:=Finset.sum_subtype (Finset.univ.filter fun i:Fin N=>V∈(D.tile i).carrier)
   (p:=fun i=>V∈(D.tile i).carrier) (F:=(inferInstance:Fintype (AtV D V))) (by simp) (fun i=>(D.tile i).localAngle V)
 have h2:∑ s:AtV D V,(D.tile s.1).localAngle V
     = ∑ i∈Finset.univ.filter (fun i:Fin N=>V∈(D.tile i).carrier),(D.tile i).localAngle V:=h1.symm
 rw[h2];apply Finset.sum_filter_of_ne;intro i _ hne
 by_contra hmem
 exact hne (Tri.localAngle_eq_zero_of_not_mem _ hmem)
theorem aedisjoint (D:RD9 N) {i j:Fin N} (hij:i≠j):
   AEDisjoint volume (D.tile i).carrier (D.tile j).carrier:=by
 have hsub:(D.tile i).carrier∩(D.tile j).carrier ⊆
     frontier (D.tile i).carrier∪frontier (D.tile j).carrier:=by
   rintro x ⟨hxi,hxj⟩
   by_cases h1:x∈interior (D.tile i).carrier
   · by_cases h2:x∈interior (D.tile j).carrier
     · exact absurd h2 (Set.disjoint_left.mp (D.interiors_disjoint hij) h1)
     · exact Or.inr ⟨subset_closure hxj,h2⟩
   · exact Or.inl ⟨subset_closure hxi,h1⟩
 exact measure_mono_null hsub (measure_union_null (D.tile i).volume_frontier (D.tile j).volume_frontier)
theorem volume_inter_ball_eq_sum (D:RD9 N) (x:Plane) (r:ℝ):
   volume (D.region∩Metric.ball x r)=∑ i,volume ((D.tile i).carrier∩Metric.ball x r):=by
 have h:=measure_biUnion_finset₀ (μ:=volume)
   (s:=(Finset.univ:Finset (Fin N)))
   (f:=fun i=>(D.tile i).carrier∩Metric.ball x r)
   (fun i _ j _ hij=>measure_mono_null
     (Set.inter_subset_inter Set.inter_subset_left Set.inter_subset_left) (aedisjoint D hij))
   (fun i _=>((D.tile i).nullMeasurableSet).inter
     Metric.isOpen_ball.measurableSet.nullMeasurableSet)
 have hU:(⋃ i∈(Finset.univ:Finset (Fin N)),((D.tile i).carrier∩Metric.ball x r))
         = D.region∩Metric.ball x r:=by
   simp only[Finset.mem_univ,Set.iUnion_true];rw[←Set.iUnion_inter,D.covers]
 rw[hU] at h;exact h
theorem sum_localAngle_of_vol (D:RD9 N) (hN:0 < N) (V:Plane) (θ:ℝ) (hθ:0 ≤ θ) (ρ:ℝ) (hρ:0 < ρ) (hvol:∀ r,0 < r→ r ≤ ρ→ volume (D.region∩Metric.ball V r)=ENNReal.ofReal (θ/2*r^2)):
   ∑ i,(D.tile i).localAngle V=θ:=by
 classical
 choose ri hri hcontrib using fun i=>(D.tile i).volume_inter_ball_localAngle V
 obtain⟨r0,hr0,hr0le⟩:=exists_common_radius hN ri hri;set r:ℝ:=min ρ r0 with hrdef;have hrpos:0 < r:=lt_min hρ hr0;have hsum:=volume_inter_ball_eq_sum D V r;rw[hvol r hrpos (min_le_left _ _)] at hsum;have htiles:∀ i∈(Finset.univ:Finset (Fin N)),volume ((D.tile i).carrier∩Metric.ball V r)
       = ENNReal.ofReal ((D.tile i).localAngle V/2*r^2):=fun i _ =>
   hcontrib i r hrpos ((min_le_right _ _).trans (hr0le i))
 rw[Finset.sum_congr rfl htiles,←ENNReal.ofReal_sum_of_nonneg (fun i _=>by have:=(D.tile i).localAngle_nonneg V;positivity)] at hsum
 have hreal:=(ENNReal.ofReal_eq_ofReal_iff
   (by positivity)
   (Finset.sum_nonneg fun i _=>by have:=(D.tile i).localAngle_nonneg V;positivity)).mp hsum
 have hfact:∑ i,(D.tile i).localAngle V/2*r^2
     = (∑ i,(D.tile i).localAngle V)*(r^2/2):=by
   rw[Finset.sum_mul];exact Finset.sum_congr rfl fun i _=>by ring
 rw[hfact] at hreal;have hr2:(0:ℝ) < r^2/2:=by positivity
 have hkey:(∑ i,(D.tile i).localAngle V)*(r^2/2)=θ*(r^2/2):=by rw[←hreal];ring
 exact mul_right_cancel₀ hr2.ne' hkey
theorem sum_localAngle_interior (D:RD9 N) (hN:0 < N) {V:Plane} (hV:V∈interior D.region):
   ∑ i,(D.tile i).localAngle V=2*Real.pi:=by
 obtain⟨ρ,hρ,hball⟩:=Metric.isOpen_iff.mp isOpen_interior V hV;refine sum_localAngle_of_vol D hN V (2*Real.pi) (by positivity) ρ hρ (fun r hr hrρ=>?_)
 have:D.region∩Metric.ball V r=Metric.ball V r:=by apply Set.inter_eq_right.mpr;intro y hy;exact interior_subset (hball (Metric.ball_subset_ball hrρ hy))
 rw[this,volume_ball_plane V hr.le];congr 1;ring
theorem sum_localAngle_tri (D:RD9 N) (hN:0 < N) {V:Plane} (T:Tri) {ρ:ℝ} (hρ:0 < ρ) (hiff:∀ y,dist y V < ρ→(y∈D.region↔y∈T.carrier)):
   ∑ i,(D.tile i).localAngle V=T.localAngle V:=by
 obtain⟨rT,hrT,hT⟩:=T.volume_inter_ball_localAngle V;refine sum_localAngle_of_vol D hN V (T.localAngle V) (T.localAngle_nonneg V) (min ρ rT) (lt_min hρ hrT) (fun r hr hrle=>?_)
 have:D.region∩Metric.ball V r=T.carrier∩Metric.ball V r:=by
   ext y;simp only[Set.mem_inter_iff,Metric.mem_ball];constructor
   · rintro⟨h1,h2⟩;exact⟨(hiff y (lt_of_lt_of_le h2 (hrle.trans (min_le_left _ _)))).mp h1,h2⟩
   · rintro⟨h1,h2⟩;exact⟨(hiff y (lt_of_lt_of_le h2 (hrle.trans (min_le_left _ _)))).mpr h1,h2⟩
 rw[this];exact hT r hr (hrle.trans (min_le_right _ _))
end ER9
end
section
open MeasureTheory EM9 ED9 EP9
open scoped ENNReal
namespace ET9
def cross2 (u w:Plane):ℝ:=u 0*w 1 - u 1*w 0
end ET9
end
section
open MeasureTheory EM9 ED9 EP9
namespace ET9
structure ConvPoly (M:ℕ) [NeZero M] where
 v:Fin M→ Plane
 three_le:3 ≤ M
 left:∀ i j:Fin M,j≠i→ j≠i+1→0 < cross2 (v (i+1) - v i) (v j - v i)
namespace ConvPoly
variable {M:ℕ} [NeZero M] (P:ConvPoly M)
def carrier:Set Plane:={x | ∀ i:Fin M,0 ≤ cross2 (P.v (i+1) - P.v i) (x - P.v i)}
noncomputable def angle (i:Fin M):ℝ:=cornerAngle (P.v (i - 1)) (P.v i) (P.v (i+1))
end ConvPoly
section Concl
variable {N M:ℕ} [NeZero M]
end Concl
theorem cross2_add_right (a b c:Plane):cross2 a (b+c)=cross2 a b+cross2 a c:=by unfold cross2;simp;ring
theorem cross2_smul_left (r:ℝ) (a b:Plane):cross2 (r•a) b=r*cross2 a b:=by unfold cross2;simp;ring
theorem cross2_smul_right (r:ℝ) (a b:Plane):cross2 a (r•b)=r*cross2 a b:=by unfold cross2;simp;ring
theorem cross2_self (a:Plane):cross2 a a=0:=by unfold cross2;ring
end ET9
end
section
open MeasureTheory EM9
namespace ET9
theorem fin_val_two {M:ℕ} [NeZero M]:((2:Fin M):ℕ)=2 % M:=rfl
theorem fin_val_one {M:ℕ} [NeZero M]:((1:Fin M):ℕ)=1 % M:=rfl
theorem fin_val_zero {M:ℕ} [NeZero M]:((0:Fin M):ℕ)=0:=rfl
theorem fin_one_ne_zero' {M:ℕ} [NeZero M] (h:2 ≤ M):(1:Fin M)≠0:=by
 intro h1;have:=congrArg Fin.val h1;rw[fin_val_one,fin_val_zero,Nat.mod_eq_of_lt (by omega:1 < M)] at this
 omega
theorem fin_two_ne_zero' {M:ℕ} [NeZero M] (h:3 ≤ M):(2:Fin M)≠0:=by
 intro h1;have:=congrArg Fin.val h1;rw[fin_val_two,fin_val_zero,Nat.mod_eq_of_lt (by omega:2 < M)] at this
 omega
theorem fin_two_ne_one' {M:ℕ} [NeZero M] (h:3 ≤ M):(2:Fin M)≠1:=by
 intro h1;have:=congrArg Fin.val h1;rw[fin_val_two,fin_val_one,Nat.mod_eq_of_lt (by omega:1 < M),Nat.mod_eq_of_lt (by omega:2 < M)] at this
 omega
theorem fin_one_add_one {M:ℕ} [NeZero M]:(1+1:Fin M)=2:=by rw[Fin.ext_iff,Fin.val_add,fin_val_one,fin_val_two];exact (Nat.add_mod 1 1 M).symm
namespace ConvPoly
variable {M:ℕ} [NeZero M] (P:ConvPoly M)
def e (i:Fin M):Plane:=P.v (i+1) - P.v i
def c (i:Fin M) (x:Plane):ℝ:=cross2 (P.e i) (x - P.v i)
theorem c_vertex_pos {j m:Fin M} (h1:m≠j) (h2:m≠j+1):0 < P.c j (P.v m):=P.left j m h1 h2
theorem c_self (j:Fin M):P.c j (P.v j)=0:=by simp[c,cross2]
theorem c_next (j:Fin M):P.c j (P.v (j+1))=0:=by simp[c,e,cross2];ring
theorem c_comb (j:Fin M) (A B:Plane) (t:ℝ):P.c j ((1 - t)•A+t•B)=(1 - t)*P.c j A+t*P.c j B:=by unfold c cross2;simp;ring
theorem fin_facts (hM:3 ≤ M) (i:Fin M):i+1≠i∧i+2≠i∧i+2≠i+1∧i+1≠i - 1∧i - 1+1=i∧i+1+1=i+2:=by
 have h1:(1:Fin M)≠0:=fin_one_ne_zero' (by omega)
 have h2:(2:Fin M)≠0:=fin_two_ne_zero' hM;have h21:(2:Fin M)≠1:=fin_two_ne_one' hM;refine⟨fun h=>h1 (by simpa using h),fun h=>h2 (by simpa using h),fun h=>?_,fun h=>?_,sub_add_cancel i 1,(add_assoc i 1 1).trans (by rw[fin_one_add_one])⟩
 · apply h21;have:i+2=i+1:=h;exact add_left_cancel this
 · apply h2;have:i+1=i - 1:=h;have h3:(i+1) - (i - 1)=1+1:=by abel
   rw[fin_one_add_one] at h3;rw[←h3,this];simp
end ConvPoly
theorem affineIndependent_of_cross (a b c:Plane) (h:cross2 (b - a) (c - a)≠0):AffineIndependent ℝ ![a,b,c]:=by
 rw[affineIndependent_iff_not_collinear_of_ne (show (0:Fin 3)≠1 by decide) (show (0:Fin 3)≠2 by decide)
   (show (1:Fin 3)≠2 by decide)]
 intro hc;rw[collinear_iff_exists_forall_eq_smul_vadd] at hc;obtain⟨q,v,hv⟩:=hc;obtain⟨ra,ha⟩:=hv a (by simp)
 obtain⟨rb,hb⟩:=hv b (by simp)
 obtain⟨rc,hc⟩:=hv c (by simp)
 apply h;have e1:b - a=(rb - ra)•v:=by rw[hb,ha];simp[sub_smul]
 have e2:c - a=(rc - ra)•v:=by rw[hc,ha];simp[sub_smul]
 rw[e1,e2,cross2_smul_left,cross2_smul_right,cross2_self];ring
noncomputable def triOf (a b c:Plane) (h:0 < cross2 (b - a) (c - a)):Tri where
 pts:=![a,b,c]
 indep:=affineIndependent_of_cross a b c h.ne'
theorem halfplane_convex (u w:Plane):Convex ℝ {z:Plane | 0 ≤ cross2 u (z - w)}:=by
 intro z1 hz1 z2 hz2 a b ha hb hab;simp only[Set.mem_setOf_eq] at *;have:cross2 u (a•z1+b•z2 - w)=a*cross2 u (z1 - w)+b*cross2 u (z2 - w):=by
   have hb' : b=1 - a:=by linarith
   subst hb';unfold cross2;simp;ring
 rw[this];positivity
theorem triOf_carrier (a b c:Plane) (h:0 < cross2 (b - a) (c - a)) (y:Plane):
   y∈(triOf a b c h).carrier↔0 ≤ cross2 (b - a) (y - a)∧0 ≤ cross2 (c - b) (y - b)∧0 ≤ cross2 (a - c) (y - c):=by
 constructor
 · intro hy
   have hhull:(triOf a b c h).carrier⊆{z | 0 ≤ cross2 (b - a) (z - a)}∩{z | 0 ≤ cross2 (c - b) (z - b)}∩{z | 0 ≤ cross2 (a - c) (z - c)}:=by
     apply convexHull_min
     · rintro _ ⟨k,rfl⟩
       fin_cases k
       · refine⟨⟨?_,?_⟩,?_⟩<;>simp[triOf,cross2]<;>unfold cross2 at h<;>simp at h<;>nlinarith
       · refine⟨⟨?_,?_⟩,?_⟩<;>simp[triOf,cross2]<;>unfold cross2 at h<;>simp at h<;>nlinarith
       · refine⟨⟨?_,?_⟩,?_⟩<;>simp[triOf,cross2]<;>unfold cross2 at h<;>simp at h<;>nlinarith
     · exact ((halfplane_convex _ _).inter (halfplane_convex _ _)).inter (halfplane_convex _ _)
   exact⟨(hhull hy).1.1,(hhull hy).1.2,(hhull hy).2⟩
 · rintro⟨k1,k2,k3⟩
   set Ori:=cross2 (b - a) (c - a) with hOri;refine Erdos634.CertGeom.mem_carrier_of_combo (triOf a b c h) y
     ![cross2 (c - b) (y - b)/Ori,cross2 (a - c) (y - c)/Ori,cross2 (b - a) (y - a)/Ori] ?_ ?_ ?_
   · show _/Ori+_/Ori+_/Ori=1
     rw[←add_div,←add_div,div_eq_one_iff_eq h.ne'];rw[hOri];unfold cross2;simp;ring
   · intro k;fin_cases k
     · exact div_nonneg k2 h.le
     · exact div_nonneg k3 h.le
     · exact div_nonneg k1 h.le
   · show y=_•a+_•b+_•c
     have hOne:Ori≠0:=h.ne';ext j;fin_cases j
     · show y 0=_/Ori*a 0+_/Ori*b 0+_/Ori*c 0
       rw[div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,←add_div,eq_div_iff hOne,hOri];unfold cross2;simp;ring
     · show y 1=_/Ori*a 1+_/Ori*b 1+_/Ori*c 1
       rw[div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,←add_div,eq_div_iff hOne,hOri];unfold cross2;simp;ring
namespace ConvPoly
variable {M:ℕ} [NeZero M] (P:ConvPoly M)
theorem e_ne_zero (hM:3 ≤ M) (i:Fin M):P.e i≠0:=by obtain⟨-,h2,h3,-⟩:=fin_facts hM i;intro h;have:=P.c_vertex_pos (j:=i) (m:=i+2) h2 h3;unfold c at this;rw[h] at this;simp[cross2] at this
theorem c_prev_next (hM:3 ≤ M) (i:Fin M):P.c (i - 1) (P.v i)=0:=by
 have:=P.c_next (i - 1)
 rwa[(fin_facts hM i).2.2.2.2.1] at this
theorem edge_param (hM:3 ≤ M) {i:Fin M} {V:Plane} (hV:V∈P.carrier) (h0:P.c i V=0):
   ∃ t∈Set.Icc (0:ℝ) 1,V=(1 - t)•P.v i+t•P.v (i+1):=by
 obtain⟨hf1,hf2,hf3,hf4,hf5,hf6⟩:=fin_facts hM i;have hE:=P.e_ne_zero hM i;have hn:P.e i 0^2+P.e i 1^2≠0:=by
   intro h;apply hE;have h0' : P.e i 0=0:=by nlinarith[sq_nonneg (P.e i 0),sq_nonneg (P.e i 1)]
   have h1' : P.e i 1=0:=by nlinarith[sq_nonneg (P.e i 0),sq_nonneg (P.e i 1)]
   ext j;fin_cases j<;>simp[h0', h1']
 have hcr:P.e i 0*(V - P.v i) 1 - P.e i 1*(V - P.v i) 0=0:=h0;set t:=((V - P.v i) 0*P.e i 0+(V - P.v i) 1*P.e i 1)/(P.e i 0^2+P.e i 1^2) with ht;have hW:V=(1 - t)•P.v i+t•P.v (i+1):=by
   have hv1:P.v (i+1)=P.v i+P.e i:=by unfold e;abel
   rw[hv1];ext j;fin_cases j
   · show V 0=(1 - t)*P.v i 0+t*(P.v i 0+P.e i 0)
     have:t*P.e i 0=(V - P.v i) 0:=by rw[ht,div_mul_eq_mul_div,div_eq_iff hn];simp only[PiLp.sub_apply] at hcr ⊢;linear_combination (P.e i 1)*hcr
     simp only[PiLp.sub_apply] at this;linarith
   · show V 1=(1 - t)*P.v i 1+t*(P.v i 1+P.e i 1)
     have:t*P.e i 1=(V - P.v i) 1:=by rw[ht,div_mul_eq_mul_div,div_eq_iff hn];simp only[PiLp.sub_apply] at hcr ⊢;linear_combination (-(P.e i 0))*hcr
     simp only[PiLp.sub_apply] at this;linarith
 refine⟨t,⟨?_,?_⟩,hW⟩
 · by_contra hneg
   replace hneg:=not_le.mp hneg
   have h1:0 ≤ P.c (i - 1) V:=hV (i - 1);rw[hW,c_comb,P.c_prev_next hM i] at h1;have h2:=P.c_vertex_pos (j:=i - 1) (m:=i+1) hf4 (by rw[hf5];exact hf1)
   nlinarith
 · by_contra hneg
   replace hneg:=not_le.mp hneg
   have h1:0 ≤ P.c (i+1) V:=hV (i+1);rw[hW,c_comb,P.c_self] at h1;have h2:=P.c_vertex_pos (j:=i+1) (m:=i) (Ne.symm hf1) (by rw[hf6];exact Ne.symm hf2)
   nlinarith
theorem c_edge_pos (hM:3 ≤ M) (i:Fin M) {t:ℝ} (ht:t∈Set.Icc (0:ℝ) 1) {j:Fin M} (hj:j≠i) (h1:j=i+1→ t < 1) (h2:j=i - 1→0 < t):0 < P.c j ((1 - t)•P.v i+t•P.v (i+1)):=by
 obtain⟨hf1,hf2,hf3,hf4,hf5,hf6⟩:=fin_facts hM i;rw[c_comb]
 by_cases hA:j=i+1
 · subst hA;have hlt:=h1 rfl;have h:=P.c_vertex_pos (j:=i+1) (m:=i) (Ne.symm hf1) (by rw[hf6];exact Ne.symm hf2)
   rw[P.c_self];nlinarith
 by_cases hB:j=i - 1
 · subst hB;have hlt:=h2 rfl;have h:=P.c_vertex_pos (j:=i - 1) (m:=i+1) hf4 (by rw[hf5];exact hf1)
   rw[P.c_prev_next hM i];nlinarith[ht.1]
 have hA1:P.c j (P.v i) > 0:=P.c_vertex_pos (Ne.symm hj) (fun h=>hB (eq_sub_of_add_eq h.symm));have hA2:P.c j (P.v (i+1)) > 0:=P.c_vertex_pos (Ne.symm hA) (fun h=>hj (add_right_cancel h).symm)
 by_cases hh:t ≤ 1/2
 · nlinarith[mul_nonneg (sub_nonneg.2 hh) hA1.le,mul_nonneg ht.1 hA2.le]
 · have hh' := not_le.mp hh;nlinarith[mul_nonneg (sub_nonneg.2 ht.2) hA1.le,mul_pos (by linarith:(0:ℝ) < t) hA2]
theorem continuous_c (j:Fin M):Continuous (P.c j):=by unfold c cross2;fun_prop
theorem ori_pos (hM:3 ≤ M) (k:Fin M):0 < cross2 (P.v (k+1) - P.v k) (P.v (k+2) - P.v k):=by obtain⟨-,h2,h3,-⟩:=fin_facts hM k;exact P.c_vertex_pos (j:=k) (m:=k+2) h2 h3
noncomputable def locTri (hM:3 ≤ M) (k:Fin M):Tri:=triOf (P.v k) (P.v (k+1)) (P.v (k+2)) (P.ori_pos hM k)
def chord (k:Fin M) (y:Plane):ℝ:=cross2 (P.v k - P.v (k+2)) (y - P.v (k+2))
theorem continuous_chord (k:Fin M):Continuous (P.chord k):=by unfold chord cross2;fun_prop
theorem locTri_carrier (hM:3 ≤ M) (k:Fin M) (y:Plane):
   y∈(P.locTri hM k).carrier↔0 ≤ P.c k y∧0 ≤ P.c (k+1) y∧0 ≤ P.chord k y:=by
 have h6:=(fin_facts hM k).2.2.2.2.2;unfold locTri;rw[triOf_carrier];unfold c chord e;rw[h6]
theorem chord_vertex (hM:3 ≤ M) (k:Fin M):P.chord k (P.v (k+1))=cross2 (P.v (k+1) - P.v k) (P.v (k+2) - P.v k):=by unfold chord cross2;simp;ring
theorem chord_self (k:Fin M):P.chord k (P.v k)=0:=by unfold chord cross2;simp;ring
theorem chord_comb (k:Fin M) (A B:Plane) (t:ℝ):P.chord k ((1 - t)•A+t•B)=(1 - t)*P.chord k A+t*P.chord k B:=by unfold chord cross2;simp;ring
theorem local_equiv (hM:3 ≤ M) (k:Fin M) {V:Plane} (hstrict:∀ j,j≠k→ j≠k+1→0 < P.c j V) (hch:0 < P.chord k V):
   ∃ ρ > 0,∀ y,dist y V < ρ→(y∈P.carrier↔y∈(P.locTri hM k).carrier):=by
 have hev:∀ᶠ y in nhds V,(∀ j,j≠k→ j≠k+1→0 < P.c j y)∧0 < P.chord k y:=by
   refine Filter.Eventually.and ?_ ?_
   · refine Filter.eventually_all.2 fun j=>?_
     by_cases h1:j=k
     · exact Filter.Eventually.of_forall (fun y hy=>absurd h1 hy)
     by_cases h2:j=k+1
     · exact Filter.Eventually.of_forall (fun y _ hy=>absurd h2 hy)
     exact ((P.continuous_c j).continuousAt.eventually (lt_mem_nhds (hstrict j h1 h2))).mono (fun y hy _ _=>hy)
   · exact (P.continuous_chord k).continuousAt.eventually (lt_mem_nhds hch)
 obtain⟨ρ,hρ,hball⟩:=Metric.eventually_nhds_iff.mp hev;refine⟨ρ,hρ,fun y hy=>?_⟩
 obtain⟨hs,hc⟩:=hball hy;rw[locTri_carrier];constructor
 · intro hyP;exact⟨hyP k,hyP (k+1),hc.le⟩
 · rintro⟨h1,h2,-⟩ j
   by_cases hjk:j=k
   · subst hjk;exact h1
   by_cases hjk1:j=k+1
   · subst hjk1;exact h2
   exact (hs j hjk hjk1).le
theorem interior_of_pos {V:Plane} (h:∀ j,0 < P.c j V):V∈interior P.carrier:=by
 have hopen:IsOpen {y:Plane | ∀ j,0 < P.c j y}:=by
   have:{y:Plane | ∀ j,0 < P.c j y}=⋂ j,{y:Plane | 0 < P.c j y}:=by ext y;simp
   rw[this];exact isOpen_iInter_of_finite fun j=>isOpen_lt continuous_const (P.continuous_c j)
 have hsub:{y:Plane | ∀ j,0 < P.c j y}⊆P.carrier:=fun y hy j=>(hy j).le;exact interior_maximal hsub hopen h
theorem vertex_local' (hM:3 ≤ M) (k:Fin M):
   ∃ T:Tri,P.v (k+1)∈T.carrier∧∃ ρ > 0,∀ y,dist y (P.v (k+1)) < ρ→(y∈P.carrier↔y∈T.carrier):=by
 obtain⟨hf1,-⟩:=fin_facts hM k;have hstrict:∀ j,j≠k→ j≠k+1→0 < P.c j (P.v (k+1)):=by intro j h1 h2;exact P.c_vertex_pos (Ne.symm h2) (fun h=>h1 (add_right_cancel h).symm)
 have hch:0 < P.chord k (P.v (k+1)):=by rw[P.chord_vertex hM k];exact P.ori_pos hM k
 obtain⟨ρ,hρ,hiff⟩:=P.local_equiv hM k hstrict hch;refine⟨P.locTri hM k,?_,ρ,hρ,hiff⟩
 rw[locTri_carrier];exact⟨(P.c_next k).ge,(P.c_self (k+1)).ge,hch.le⟩
theorem vertex_local (hM:3 ≤ M) (m:Fin M):
   ∃ T:Tri,P.v m∈T.carrier∧∃ ρ > 0,∀ y,dist y (P.v m) < ρ→(y∈P.carrier↔y∈T.carrier):=by
 have hm:m - 1+1=m:=(fin_facts hM m).2.2.2.2.1;have:=P.vertex_local' hM (m - 1)
 rwa[hm] at this
theorem open_edge_local (hM:3 ≤ M) (i:Fin M) {t:ℝ} (ht0:0 < t) (ht1:t < 1):
   ∃ T:Tri,(1 - t)•P.v i+t•P.v (i+1)∈T.carrier∧∃ ρ > 0,∀ y,dist y ((1 - t)•P.v i+t•P.v (i+1)) < ρ→(y∈P.carrier↔y∈T.carrier):=by
 have htI:t∈Set.Icc (0:ℝ) 1:=⟨ht0.le,ht1.le⟩;have hstrict:∀ j,j≠i→ j≠i+1→0 < P.c j ((1 - t)•P.v i+t•P.v (i+1)):=by intro j h1 h2;exact P.c_edge_pos hM i htI h1 (fun h=>absurd h h2) (fun _=>ht0)
 have hch:0 < P.chord i ((1 - t)•P.v i+t•P.v (i+1)):=by rw[P.chord_comb,P.chord_self,P.chord_vertex hM i];have:=P.ori_pos hM i;nlinarith
 obtain⟨ρ,hρ,hiff⟩:=P.local_equiv hM i hstrict hch;refine⟨P.locTri hM i,?_,ρ,hρ,hiff⟩
 rw[locTri_carrier];refine⟨?_,?_,hch.le⟩
 · rw[P.c_comb,P.c_self,P.c_next];simp
 · exact (P.c_edge_pos hM i htI (fin_facts hM i).1 (fun _=>ht1) (fun _=>ht0)).le
theorem vertex_local_T (hM:3 ≤ M) (k:Fin M):
   ∃ ρ > 0,∀ y,dist y (P.v (k+1)) < ρ→(y∈P.carrier↔y∈(P.locTri hM k).carrier):=by
 have hstrict:∀ j,j≠k→ j≠k+1→0 < P.c j (P.v (k+1)):=by intro j h1 h2;exact P.c_vertex_pos (Ne.symm h2) (fun h=>h1 (add_right_cancel h).symm)
 have hch:0 < P.chord k (P.v (k+1)):=by rw[P.chord_vertex hM k];exact P.ori_pos hM k
 exact P.local_equiv hM k hstrict hch
theorem open_edge_local_T (hM:3 ≤ M) (i:Fin M) {t:ℝ} (ht0:0 < t) (ht1:t < 1):
   ∃ ρ > 0,∀ y,dist y ((1 - t)•P.v i+t•P.v (i+1)) < ρ→(y∈P.carrier↔y∈(P.locTri hM i).carrier):=by
 have htI:t∈Set.Icc (0:ℝ) 1:=⟨ht0.le,ht1.le⟩;have hstrict:∀ j,j≠i→ j≠i+1→0 < P.c j ((1 - t)•P.v i+t•P.v (i+1)):=by intro j h1 h2;exact P.c_edge_pos hM i htI h1 (fun h=>absurd h h2) (fun _=>ht0)
 have hch:0 < P.chord i ((1 - t)•P.v i+t•P.v (i+1)):=by rw[P.chord_comb,P.chord_self,P.chord_vertex hM i];have:=P.ori_pos hM i;nlinarith
 exact P.local_equiv hM i hstrict hch
theorem polygon_local (hM:3 ≤ M) {V:Plane} (hV:V∈P.carrier):
   V∈interior P.carrier∨∃ T:Tri,V∈T.carrier∧∃ ρ > 0,∀ y,dist y V < ρ→(y∈P.carrier↔y∈T.carrier):=by
 by_cases hpos:∀ j,0 < P.c j V
 · exact Or.inl (P.interior_of_pos hpos)
 right
 push Not at hpos
 obtain⟨i,hi⟩:=hpos;have h0:P.c i V=0:=le_antisymm hi (hV i);obtain⟨t,⟨ht0,ht1⟩,hVt⟩:=P.edge_param hM hV h0;rcases ht0.eq_or_lt with h | h
 · subst hVt;rw[←h] at *;have:=P.vertex_local hM i
   simpa using this
 rcases ht1.eq_or_lt with h' | h'
 · rw[hVt,h'];have:=P.vertex_local hM (i+1)
   simpa using this
 · rw[hVt];exact P.open_edge_local hM i h h'
end ConvPoly
end ET9
end
section
open EM9 ED9 EG9 ET9
namespace ER9
variable {N:ℕ}
structure ExtFan (D:RD9 N) (V:Plane) (κ:Type) [Fintype κ] where
 Tgt:Set V2
 R:ℝ
 hR:0 < R
 hT:∀ y:Plane,dist y V < R→(y∈D.region↔toV2 (y - V)∈Tgt)
 hTs:∀ z∈Tgt,∀ t:ℝ,0 < t→((t*z.1,t*z.2):V2)∈Tgt
 hTc:∀ x∈Tgt,∀ y∈Tgt,∀ a b:ℝ,0 ≤ a→0 ≤ b→ a+b=1→((a*x.1+b*y.1,a*x.2+b*y.2):V2)∈Tgt
 pe:κ→ V2
 qe:κ→ V2
 hokE:∀ j,SecOK (pe j) (qe j)
 hextT:∀ j z,inInt (pe j) (qe j) z→ z∉Tgt
 hdisjE:∀ j j', j≠j' → ∀ z,¬ (inInt (pe j) (qe j) z∧inInt (pe j') (qe j') z)
 p:AtV D V→ V2
 q:AtV D V→ V2
 e:ℕ→ AtV D V ⊕ κ
 hok:∀ s,SecOK (p s) (q s)
 hloc:∀ s,LocalCone (D.tile s.1) V (p s) (q s)
 hwd:∀ s,wd (p s) (q s)=(D.tile s.1).localAngle V
 hsum:∑ s,wd (p s) (q s)+∑ j,wd (pe j) (qe j)=2*Real.pi
 hspec:∀ s,SectorSpec (D.tile s.1) V (p s) (q s)
 hP:∀ n,Par (Sum.elim p pe (e (n+1))) (Sum.elim q qe (e n))
 hper:∀ n,e (n+Fintype.card (AtV D V ⊕ κ))=e n
 hinj:Set.InjOn e (Set.Iio (Fintype.card (AtV D V ⊕ κ)))
 hsurj:∀ o,∃ j < Fintype.card (AtV D V ⊕ κ),e j=o
theorem vertex_fan_ext (D:RD9 N) (V:Plane) (hvert:∃ i k,(D.tile i).pts k=V) (Tgt:Set V2) (R:ℝ) (hR:0 < R) (hT:∀ y:Plane,dist y V < R→(y∈D.region↔toV2 (y - V)∈Tgt)) (hTs:∀ z∈Tgt,∀ t:ℝ,0 < t→((t*z.1,t*z.2):V2)∈Tgt) {κ:Type} [Fintype κ] (pe qe:κ→ V2) (hokE:∀ j,SecOK (pe j) (qe j)) (hcovE:∀ z:V2,z∉Tgt→∃ j,inCone (pe j) (qe j) z) (hdisjE:∀ j j', j≠j' → ∀ z,¬ (inInt (pe j) (qe j) z∧inInt (pe j') (qe j') z)) (hextT:∀ j z,inInt (pe j) (qe j) z→ z∉Tgt) (hangle:∑ i,(D.tile i).localAngle V+∑ j,wd (pe j) (qe j)=2*Real.pi):
   ∃(p q:AtV D V→ V2) (e:ℕ→ AtV D V ⊕ κ),(∀ s,SecOK (p s) (q s))∧(∀ s,LocalCone (D.tile s.1) V (p s) (q s))∧(∀ s,wd (p s) (q s)=(D.tile s.1).localAngle V)∧(∀ s,SectorSpec (D.tile s.1) V (p s) (q s))∧(∀ n,Par (Sum.elim p pe (e (n+1))) (Sum.elim q qe (e n)))∧(∀ n,e (n+Fintype.card (AtV D V ⊕ κ))=e n)∧Set.InjOn e (Set.Iio (Fintype.card (AtV D V ⊕ κ)))∧(∀ o,∃ j < Fintype.card (AtV D V ⊕ κ),e j=o):=by
 classical
 have hex:∀ s:AtV D V,∃ pq:V2×V2,SecOK pq.1 pq.2∧LocalCone (D.tile s.1) V pq.1 pq.2∧wd pq.1 pq.2=(D.tile s.1).localAngle V∧SectorSpec (D.tile s.1) V pq.1 pq.2:=by intro s;obtain⟨p,q,h1,h2,h3,h4⟩:=local_sector (D.tile s.1) s.2 (not_interior_of_vertex D hvert s.1);exact⟨(p,q),h1,h2,h3,h4⟩
 choose pq hok hloc hwd hspec using hex
 set p:AtV D V→ V2:=fun s=>(pq s).1;set q:AtV D V→ V2:=fun s=>(pq s).2;obtain⟨i0,k0,hk0⟩:=hvert
 haveI:Nonempty (AtV D V):=⟨⟨i0,hk0 ▸ subset_convexHull ℝ _ ⟨k0,rfl⟩⟩⟩
 haveI:Nonempty (AtV D V ⊕ κ):=⟨Sum.inl (Classical.arbitrary _)⟩
 have hok' : AllOK (Sum.elim p pe) (Sum.elim q qe):=by
   intro o;rcases o with s | j
   · exact hok s
   · exact hokE j
 have hcov:Covers (Sum.elim p pe) (Sum.elim q qe):=by
   intro z
   by_cases hz:z∈Tgt
   · obtain⟨s,hs⟩:=tiles_cover D V p q hloc Tgt R hR hT hTs z hz;exact⟨Sum.inl s,hs⟩
   · obtain⟨j,hj⟩:=hcovE z hz;exact⟨Sum.inr j,hj⟩
 have hext:∀(t:AtV D V) (j:κ) (z:V2),inInt (pe j) (qe j) z→ inInt (p t) (q t) z→ False:=by
   intro t j z hz1 hz2;obtain⟨rt,hrt,ht⟩:=hloc t;obtain⟨ε,hε,hd⟩:=exists_ptOf_small V z (lt_min hrt hR);have hds:dist (ptOf V z ε) V < rt:=lt_of_lt_of_le hd (min_le_left _ _);have hdR:dist (ptOf V z ε) V < R:=lt_of_lt_of_le hd (min_le_right _ _);have hz2' := hz2;rw[←inInt_smul_iff hε,←toV2_ptOf V z ε] at hz2';have h1:=mem_interior_of_inInt ht hds hz2';have h2:ptOf V z ε∈D.region:=by rw[←D.covers];exact Set.mem_iUnion.mpr ⟨t.1,interior_subset h1⟩
   have h3:=(hT _ hdR).mp h2;rw[toV2_ptOf] at h3;apply hextT j z hz1;have hεi:=inv_pos.mpr hε;have:=hTs _ h3 ε⁻¹ hεi;have e:((ε⁻¹*(ε*z.1),ε⁻¹*(ε*z.2)):V2)=z:=by ext<;>simp<;>field_simp
   simpa[e] using this
 have hdisj:Disjoint' (Sum.elim p pe) (Sum.elim q qe):=by
   intro o1 o2 hne z ⟨hz1,hz2⟩;rcases o1 with s | j<;>rcases o2 with t | j'
   · exact tiles_disjoint D V p q hloc s t (fun h=>hne (by rw[h])) z ⟨hz1,hz2⟩
   · exact hext s j' z hz2 hz1
   · exact hext t j z hz1 hz2
   · exact hdisjE j j' (fun h=>hne (by rw[h])) z ⟨hz1,hz2⟩
 have hsum:∑ o,wd (Sum.elim p pe o) (Sum.elim q qe o)=2*Real.pi:=by rw[Fintype.sum_sum_type];have e1:∑ s:AtV D V,wd (Sum.elim p pe (Sum.inl s)) (Sum.elim q qe (Sum.inl s))=∑ s:AtV D V,wd (p s) (q s):=rfl;have e2:∑ j:κ,wd (Sum.elim p pe (Sum.inr j)) (Sum.elim q qe (Sum.inr j))=∑ j,wd (pe j) (qe j):=rfl;rw[e1,e2,tiles_angle_sum D V p q hwd];linarith
 obtain⟨e,h1,h2,h3,h4⟩:=fan_cycle (Sum.elim p pe) (Sum.elim q qe) hok' hcov hdisj hsum;exact⟨p,q,e,hok,hloc,hwd,hspec,h1,h2,h3,h4⟩
theorem extFan_of (D:RD9 N) (V:Plane) (hvert:∃ i k,(D.tile i).pts k=V) (Tgt:Set V2) (R:ℝ) (hR:0 < R) (hT:∀ y:Plane,dist y V < R→(y∈D.region↔toV2 (y - V)∈Tgt)) (hTs:∀ z∈Tgt,∀ t:ℝ,0 < t→((t*z.1,t*z.2):V2)∈Tgt) (hTc:∀ x∈Tgt,∀ y∈Tgt,∀ a b:ℝ,0 ≤ a→0 ≤ b→ a+b=1→((a*x.1+b*y.1,a*x.2+b*y.2):V2)∈Tgt) {κ:Type} [Fintype κ] (pe qe:κ→ V2) (hokE:∀ j,SecOK (pe j) (qe j)) (hcovE:∀ z:V2,z∉Tgt→∃ j,inCone (pe j) (qe j) z) (hdisjE:∀ j j', j≠j' → ∀ z,¬ (inInt (pe j) (qe j) z∧inInt (pe j') (qe j') z)) (hextT:∀ j z,inInt (pe j) (qe j) z→ z∉Tgt) (hangle:∑ i,(D.tile i).localAngle V+∑ j,wd (pe j) (qe j)=2*Real.pi):
   Nonempty (ExtFan D V κ):=by
 obtain⟨p,q,e,h1,h2,h3,h4,h5,h6,h7,h8⟩ :=
   vertex_fan_ext D V hvert Tgt R hR hT hTs pe qe hokE hcovE hdisjE hextT hangle
 have hsumT:∑ s:AtV D V,wd (p s) (q s)+∑ j,wd (pe j) (qe j)=2*Real.pi:=by rw[tiles_angle_sum D V p q h3];exact hangle
 exact⟨⟨Tgt,R,hR,hT,hTs,hTc,pe,qe,hokE,hextT,hdisjE,p,q,e,h1,h2,h3,hsumT,h4,h5,h6,h7,h8⟩⟩
theorem extFan_of' (D:RD9 N) (V:Plane) (hvert:∃ i k,(D.tile i).pts k=V) (Tgt:Set V2) (R:ℝ) (hR:0 < R) (hT:∀ y:Plane,dist y V < R→(y∈D.region↔toV2 (y - V)∈Tgt)) (hTs:∀ z∈Tgt,∀ t:ℝ,0 < t→((t*z.1,t*z.2):V2)∈Tgt) (hTc:∀ x∈Tgt,∀ y∈Tgt,∀ a b:ℝ,0 ≤ a→0 ≤ b→ a+b=1→((a*x.1+b*y.1,a*x.2+b*y.2):V2)∈Tgt) {κ:Type} [Fintype κ] (pe qe:κ→ V2) (hokE:∀ j,SecOK (pe j) (qe j)) (hcovE:∀ z:V2,z∉Tgt→∃ j,inCone (pe j) (qe j) z) (hdisjE:∀ j j', j≠j' → ∀ z,¬ (inInt (pe j) (qe j) z∧inInt (pe j') (qe j') z)) (hextT:∀ j z,inInt (pe j) (qe j) z→ z∉Tgt) (hangle:∑ i,(D.tile i).localAngle V+∑ j,wd (pe j) (qe j)=2*Real.pi):
   ∃ F:ExtFan D V κ,F.Tgt=Tgt∧F.pe=pe∧F.qe=qe:=by
 obtain⟨p,q,e,h1,h2,h3,h4,h5,h6,h7,h8⟩ :=
   vertex_fan_ext D V hvert Tgt R hR hT hTs pe qe hokE hcovE hdisjE hextT hangle
 have hsumT:∑ s:AtV D V,wd (p s) (q s)+∑ j,wd (pe j) (qe j)=2*Real.pi:=by rw[tiles_angle_sum D V p q h3];exact hangle
 exact⟨⟨Tgt,R,hR,hT,hTs,hTc,pe,qe,hokE,hextT,hdisjE,p,q,e,h1,h2,h3,hsumT,h4,h5,h6,h7,h8⟩,rfl,rfl,rfl⟩
theorem extFan_interior (D:RD9 N) (V:Plane) (hvert:∃ i k,(D.tile i).pts k=V) (hV:V∈interior D.region):Nonempty (ExtFan D V Empty):=by
 have hN:0 < N:=by obtain⟨i,_⟩:=hvert;exact Fin.pos i
 obtain⟨R,hR,hball⟩:=Metric.isOpen_iff.mp isOpen_interior V hV;refine extFan_of D V hvert Set.univ R hR ?_ (fun _ _ _ _=>Set.mem_univ _) (fun _ _ _ _ _ _ _ _ _=>Set.mem_univ _)
   (fun e=>e.elim) (fun e=>e.elim) (fun j=>j.elim) (fun z _=>?_) (fun j=>j.elim) (fun j=>j.elim) ?_
 · intro y hy;simp only[Set.mem_univ,iff_true];exact interior_subset (hball (by simpa[Metric.mem_ball] using hy))
 · exact absurd (Set.mem_univ z) ‹_›
 · simp[sum_localAngle_interior D hN hV]
theorem extFan_side_tri (D:RD9 N) (V:Plane) (T:Tri) (m:Fin 3) (h0:T.basis.coord m V=0) (hpos:∀ j,j≠m→0 < T.basis.coord j V) {ρ:ℝ} (hρ:0 < ρ) (hiff:∀ y,dist y V < ρ→(y∈D.region↔y∈T.carrier)) (hvert:∃ i k,(D.tile i).pts k=V):
   Nonempty (ExtFan D V Unit):=by
 classical
 have hN:0 < N:=by obtain⟨i,_⟩:=hvert;exact Fin.pos i
 obtain⟨pT,qT,hokT,hlocT,hwdT,hspecT⟩:=straight_sector T m V h0 hpos;have hqT:qT=(-pT.1,-pT.2):=by
   rcases hspecT with ⟨k,hk,_⟩ | ⟨_,m', _,_,hq,_⟩
   · exact absurd hk (edge_coords_not_vertex T m V h0 hpos k)
   · exact hq
 subst hqT;have hpT:pT≠0:=hokT.ne_p;obtain⟨R,hR,hRT⟩:=hlocT;refine extFan_of D V hvert {z | inCone pT (-pT.1,-pT.2) z} (min ρ R) (lt_min hρ hR)
   (fun y hy=>by rw[hiff y (lt_of_lt_of_le hy (min_le_left _ _))];simpa using hRT y (lt_of_lt_of_le hy (min_le_right _ _)))
   (fun z hz t ht=>(inCone_smul_iff ht).mpr hz)
   (fun x hx y hy a b ha hb hab=>inCone_convex hx hy ha hb hab)
   (fun _:Unit=>(-pT.1,-pT.2)) (fun _:Unit=>pT) (fun _=>secOK_ext hpT) ?_ ?_ ?_ ?_
 · intro z hz;simp only[Set.mem_setOf_eq,inCone_straight_iff,not_le] at hz;refine⟨(),?_,?_⟩
   · show 0 ≤ crs (-pT.1,-pT.2) z;unfold crs at hz ⊢;nlinarith
   · show 0 ≤ crs z pT;unfold crs at hz ⊢;nlinarith
 · intro j j' hne;exact absurd (Subsingleton.elim j j') hne
 · intro j z hz hin;simp only[Set.mem_setOf_eq,inCone_straight_iff] at hin;have:=hz.1;unfold crs at this hin;simp only at this hin;nlinarith
 · rw[sum_localAngle_tri D hN T hρ hiff,Fintype.sum_unique];show T.localAngle V+wd (-pT.1,-pT.2) pT=2*Real.pi
   rw[wd_ext hpT,localAngle_of_edge_coords T m V h0 hpos];ring
theorem extFan_corner_tri (D:RD9 N) (T:Tri) (j:Fin 3) {ρ:ℝ} (hρ:0 < ρ) (hiff:∀ y,dist y (T.pts j) < ρ→(y∈D.region↔y∈T.carrier)) (hvert:∃ i k,(D.tile i).pts k=T.pts j):
   Nonempty (ExtFan D (T.pts j) Bool):=by
 classical
 have hN:0 < N:=by obtain⟨i,_⟩:=hvert;exact Fin.pos i
 obtain⟨pT,qT,hokT,hlocT,hwdT,hspecT⟩:=corner_sector T j;have hcrs:0 < crs pT qT:=crs_pos_of_corner hokT hspecT ⟨j,rfl⟩;have hpT:pT≠0:=hokT.ne_p;have hqT:qT≠0:=hokT.ne_q;obtain⟨R,hR,hRT⟩:=hlocT;set pe:Bool→ V2:=fun b=>if b then (-qT.1,-qT.2) else qT with hpe
 set qe:Bool→ V2:=fun b=>if b then pT else (-qT.1,-qT.2) with hqe
 have hok1:SecOK qT (-qT.1,-qT.2):=Or.inr ⟨crs_straight qT,dt_straight_neg hqT⟩;have hok2:SecOK (-qT.1,-qT.2) pT:=by
   left;have:crs (-qT.1,-qT.2) pT=crs pT qT:=by unfold crs;ring
   rw[this];exact hcrs
 refine extFan_of D _ hvert {z | inCone pT qT z} (min ρ R) (lt_min hρ hR)
   (fun y hy=>by rw[hiff y (lt_of_lt_of_le hy (min_le_left _ _))];simpa using hRT y (lt_of_lt_of_le hy (min_le_right _ _)))
   (fun z hz t ht=>(inCone_smul_iff ht).mpr hz)
   (fun x hx y hy a b ha hb hab=>inCone_convex hx hy ha hb hab) pe qe
   (by intro b;cases b<;>simp[hpe,hqe,hok1,hok2]) ?_ ?_ ?_ ?_
 · intro z hz;simp only[Set.mem_setOf_eq,inCone,not_and_or,not_le] at hz
   by_cases h:0 ≤ crs qT z
   · exact⟨false,by
       simp only[hpe,hqe,Bool.false_eq_true,if_false];exact (inCone_straight_iff qT z).mpr h⟩
   · push Not at h
     refine⟨true,?_,?_⟩
     · simp only[hpe,hqe,if_true,eq_self_iff_true];unfold crs at h hz ⊢;rcases hz with hz | hz<;>nlinarith
     · simp only[hpe,hqe,if_true,eq_self_iff_true];unfold crs at h hz ⊢;rcases hz with hz | hz<;>nlinarith
 · intro b b' hbb z ⟨hz1,hz2⟩
   cases b<;>cases b'<;>simp only[hpe,hqe,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false,eq_self_iff_true] at hz1 hz2
   · exact hbb rfl
   · obtain⟨a1,a2⟩:=hz1;obtain⟨b1,b2⟩:=hz2;unfold crs at a1 a2 b1 b2;nlinarith
   · obtain⟨a1,a2⟩:=hz1;obtain⟨b1,b2⟩:=hz2;unfold crs at a1 a2 b1 b2;nlinarith
   · exact hbb rfl
 · intro b z hz hin;simp only[Set.mem_setOf_eq,inCone] at hin
   cases b<;>simp only[hpe,hqe,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false,eq_self_iff_true] at hz
   · obtain⟨a1,a2⟩:=hz;obtain⟨b1,b2⟩:=hin;unfold crs at a1 a2 b1 b2;nlinarith
   · obtain⟨a1,a2⟩:=hz;obtain⟨b1,b2⟩:=hin;unfold crs at a1 a2 b1 b2;nlinarith
 · rw[sum_localAngle_tri D hN T hρ hiff,Fintype.sum_bool];simp only[hpe,hqe,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false,eq_self_iff_true];rw[wd_straight hqT,wd_neg_left hcrs,←hwdT];ring
theorem extFan_exists_poly {M:ℕ} [NeZero M] (D:RD9 N) (P:ConvPoly M) (hreg:D.region=P.carrier) (V:Plane) (hvert:∃ i k,(D.tile i).pts k=V):
   ∃(κ:Type) (_:Fintype κ),Nonempty (ExtFan D V κ):=by
 classical
 have hVP:V∈P.carrier:=by obtain⟨i,k,hk⟩:=hvert;rw[←hreg,←D.covers];exact Set.mem_iUnion.mpr ⟨i,hk ▸ subset_convexHull ℝ _ ⟨k,rfl⟩⟩
 rcases P.polygon_local P.three_le hVP with hint | ⟨T,hVT,ρ,hρ,hiff'⟩
 · exact⟨Empty,inferInstance,extFan_interior D V hvert (hreg ▸ hint)⟩
 · have hiff:∀ y,dist y V < ρ→(y∈D.region↔y∈T.carrier):=by
     intro y hy;rw[hreg];exact hiff' y hy
   by_cases hcor:∃ j,V=T.pts j
   · obtain⟨j,rfl⟩:=hcor;exact⟨Bool,inferInstance,extFan_corner_tri D T j hρ hiff hvert⟩
   · push Not at hcor
     rcases T.classify (fun k h=>hcor k h) with hpos | ⟨k,hk0,hk⟩ | ⟨k,hkneg⟩
     · refine⟨Empty,inferInstance,extFan_interior D V hvert ?_⟩
       have hTint:V∈interior T.carrier:=(T.mem_interior_iff_coord_pos V).mpr hpos;obtain⟨r,hr,hball⟩:=Metric.isOpen_iff.mp isOpen_interior V hTint;rw[mem_interior];refine⟨Metric.ball V (min r ρ),fun y hy=>?_,Metric.isOpen_ball,Metric.mem_ball_self (lt_min hr hρ)⟩
       have hy1:dist y V < r:=lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_left _ _);have hy2:dist y V < ρ:=lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_right _ _);exact (hiff y hy2).mpr (interior_subset (hball (Metric.mem_ball.mpr hy1)))
     · exact⟨Unit,inferInstance,extFan_side_tri D V T k hk0 hk hρ hiff hvert⟩
     · rw[T.carrier_eq_nonneg_coord] at hVT;exact absurd (hVT k) (not_le.mpr hkneg)
class HasFansC (D:RD9 N):Prop where
 fans:∀ V:Plane,(∃ i k,(D.tile i).pts k=V)→∃(κ:Type) (_:Fintype κ),Nonempty (ExtFan D V κ)
theorem hasFansC_poly {M:ℕ} [NeZero M] (D:RD9 N) (P:ConvPoly M) (hreg:D.region=P.carrier):HasFansC D :=
 ⟨fun V hvert=>extFan_exists_poly D P hreg V hvert⟩
namespace ExtFan
variable {D:RD9 N} {V:Plane} {κ:Type} [Fintype κ]
theorem Tgt_inv (F:ExtFan D V κ) {z:V2} {c:ℝ} (hc:0 < c) (h:((c*z.1,c*z.2):V2)∈F.Tgt):z∈F.Tgt:=by
 have:=F.hTs _ h c⁻¹ (inv_pos.mpr hc);have e:((c⁻¹*(c*z.1),c⁻¹*(c*z.2)):V2)=z:=by ext<;>simp<;>field_simp
 simpa[e] using this
theorem tile_cone_sub (F:ExtFan D V κ) (s:AtV D V) {z:V2} (hz:inCone (F.p s) (F.q s) z):z∈F.Tgt:=by
 obtain⟨r,hr,hiff⟩:=F.hloc s;obtain⟨ε,hε,hd⟩:=exists_ptOf_small V z (lt_min hr F.hR);have hd1:dist (ptOf V z ε) V < r:=lt_of_lt_of_le hd (min_le_left _ _);have hd2:dist (ptOf V z ε) V < F.R:=lt_of_lt_of_le hd (min_le_right _ _);have h1:ptOf V z ε∈(D.tile s.1).carrier:=by rw[hiff _ hd1,toV2_ptOf];exact (inCone_smul_iff hε).mpr hz
 have h2:ptOf V z ε∈D.region:=by rw[←D.covers];exact Set.mem_iUnion.mpr ⟨s.1,h1⟩
 have h3:=(F.hT _ hd2).mp h2;rw[toV2_ptOf] at h3;exact F.Tgt_inv hε h3
theorem ray_left (F:ExtFan D V κ) {d:V2} (a b:AtV D V) (hcrsA:0 < crs (F.p a) (F.q a)) (hqa:Par (F.q a) (-d.1,-d.2)) (hqb:Par (F.q b) d):
   ∃ c:AtV D V,0 < crs (F.p c) (F.q c)∧Par (F.p c) d:=by
 classical
 have hd0:d≠0:=hqb.ne_right;obtain⟨δa,hδa,Ha⟩:=minus_ray_int (F.hok a);set zA:=zminus (F.q a) (δa/2) with hzA;have hzAint:inInt (F.p a) (F.q a) zA:=Ha _ (by positivity) (by linarith)
 have hzA_left:0 < crs d zA:=by
   obtain⟨c', hc', hq'⟩:=hqa.smul;have h:=hzAint.2;rw[hq'] at h
   by_contra hX;push Not at hX
   unfold crs at h hX
   try simp only at h hX
   nlinarith[mul_nonneg hc'.le (neg_nonneg.mpr hX)]
 obtain⟨n,hn,hen⟩:=F.hsurj (Sum.inl b);have hPn:=F.hP n;rw[hen] at hPn;simp only[Sum.elim_inl] at hPn;have hsucc:Par (Sum.elim F.p F.pe (F.e (n+1))) d:=hPn.trans hqb;rcases hnext:F.e (n+1) with c | j
 · rw[hnext] at hsucc;simp only[Sum.elim_inl] at hsucc;refine⟨c,?_,hsucc⟩
   by_contra hnot
   push Not at hnot
   have hcs:crs (F.p c) (F.q c)=0∧dt (F.p c) (F.q c) < 0:=by
     rcases F.hok c with h | h
     · linarith
     · exact h
   obtain⟨c1,hc1,hp1⟩:=hsucc.smul;have hpar:Par (F.q c) (-(F.p c).1,-(F.p c).2):=by
     refine⟨?_,?_⟩
     · unfold crs at hcs ⊢;simp only;linarith[hcs.1]
     · unfold dt at hcs ⊢;simp only;linarith[hcs.2]
   obtain⟨l,hl,hq1⟩:=hpar.smul;have hzC:inInt (F.p c) (F.q c) zA:=by
     constructor
     · rw[hp1];unfold crs at hzA_left ⊢;try simp only at hzA_left ⊢;nlinarith[mul_pos hc1 hzA_left]
     · rw[hq1,hp1];unfold crs at hzA_left ⊢;try simp only at hzA_left ⊢;nlinarith[mul_pos (mul_pos hl hc1) hzA_left]
   have hac:a≠c:=by rintro rfl;linarith
   exact tiles_disjoint D V F.p F.q F.hloc a c hac zA ⟨hzAint,hzC⟩
 · exfalso;rw[hnext] at hsucc;simp only[Sum.elim_inr] at hsucc;obtain⟨c2,hc2,hqb2⟩:=hqb.smul
   have hqbT:F.q b∈F.Tgt:=F.tile_cone_sub b ⟨(F.hok b).elim (fun h=>h.le) (fun h=>h.1.ge),by
     unfold crs;nlinarith[mul_comm (F.q b).1 (F.q b).2]⟩
   have hdT:d∈F.Tgt:=F.Tgt_inv hc2 (by rw[←hqb2];exact hqbT)
   have hzAT:zA∈F.Tgt:=F.tile_cone_sub a ⟨hzAint.1.le,hzAint.2.le⟩;obtain⟨c3,hc3,hp3⟩:=hsucc.smul;have hok:=F.hokE j;have key:∃ μ:ℝ,0 < μ∧μ < 1∧inInt (F.pe j) (F.qe j) ((1 - μ)*d.1+μ*zA.1,(1 - μ)*d.2+μ*zA.2):=by
     rcases hok with hs | ⟨hs0,hsd⟩
     · 
       have hdq:0 < crs d (F.qe j):=by
         rw[hp3] at hs;unfold crs at hs ⊢;try simp only at hs ⊢
         by_contra hX;push Not at hX
         nlinarith[mul_nonneg hc3.le (neg_nonneg.mpr hX)]
       obtain⟨δ,hδ,H⟩:=affine_pos_small (crs d (F.qe j)) (crs zA (F.qe j) - crs d (F.qe j)) hdq;refine⟨min (δ/2) (1/2),by positivity,by
         have:=min_le_right (δ/2) (1/2:ℝ);linarith,⟨?_,?_⟩⟩
       · rw[hp3];unfold crs at hzA_left ⊢;try simp only at hzA_left ⊢;have hμ:0 < min (δ/2) (1/2:ℝ):=by positivity
         nlinarith[mul_pos (mul_pos hc3 hμ) hzA_left]
       · have:=H (min (δ/2) (1/2)) (by positivity) (by
           have:=min_le_left (δ/2) (1/2:ℝ);linarith)
         unfold crs at this ⊢;try simp only at this ⊢;nlinarith[this]
     · 
       have hpar:Par (F.qe j) (-d.1,-d.2):=by
         rw[hp3] at hs0 hsd;refine⟨?_,?_⟩
         · unfold crs at hs0 ⊢;try simp only at hs0 ⊢;nlinarith[hs0,hc3]
         · unfold dt at hsd ⊢;try simp only at hsd ⊢;nlinarith[hsd,hc3]
       obtain⟨l,hl,hq1⟩:=hpar.smul;refine⟨1/2,by norm_num,by norm_num,⟨?_,?_⟩⟩
       · rw[hp3];unfold crs at hzA_left ⊢;try simp only at hzA_left ⊢;nlinarith[mul_pos hc3 hzA_left]
       · rw[hq1];unfold crs at hzA_left ⊢;try simp only at hzA_left ⊢;nlinarith[mul_pos hl hzA_left]
   obtain⟨μ,hμ0,hμ1,hμin⟩:=key;have hmemT:((1 - μ)*d.1+μ*zA.1,(1 - μ)*d.2+μ*zA.2)∈F.Tgt :=
     F.hTc d hdT zA hzAT (1 - μ) μ (by linarith) hμ0.le (by ring)
   exact F.hextT j _ hμin hmemT
end ExtFan
end ER9
end
section
open EM9 ED9 EG9
namespace ER9
variable {N:ℕ}
inductive WalkT (D:RD9 N) (d:V2):Plane→ Plane→ List (Fin N×Plane×Plane)→ Prop
 | nil (X:Plane):WalkT D d X X []
 | cons {i:Fin N} {X X' Y:Plane} {L:List (Fin N×Plane×Plane)}:
     TriStep (D.tile i) d X X' → WalkT D d X' Y L→ WalkT D d X Y ((i,X,X')::L)
theorem walkT_progress {D:RD9 N} {d:V2} {X Y:Plane} {L:List (Fin N×Plane×Plane)} (W:WalkT D d X Y L):∃ T:ℝ,0 ≤ T∧toV2 (Y - X)=(T*d.1,T*d.2)∧(L≠[]→0 < T):=by
 induction W with
 | nil X=>exact⟨0,le_rfl,by unfold toV2;ext<;>simp,fun h=>absurd rfl h⟩
 | @cons i X X' Y L hS W ih =>
   obtain⟨-,-,-,-,-,-,-,-,hpar,-⟩:=hS;obtain⟨c,hc,hcw⟩:=hpar.smul;obtain⟨T,hT,hTe,-⟩:=ih;refine⟨c+T,by positivity,?_,fun _=>by positivity⟩
   have:toV2 (Y - X)=((toV2 (Y - X')).1+(toV2 (X' - X)).1,(toV2 (Y - X')).2+(toV2 (X' - X)).2):=by unfold toV2;ext<;>simp
   rw[this,hTe,hcw];ext<;>simp<;>ring
theorem walkT_dist_sum {D:RD9 N} {d:V2} {X Y:Plane} {L:List (Fin N×Plane×Plane)} (W:WalkT D d X Y L):(L.map fun e=>dist e.2.1 e.2.2).sum=dist X Y:=by
 induction W with
 | nil X=>simp
 | @cons i X X' Y L hS W ih =>
   obtain⟨-,-,-,-,-,-,-,-,hpar,-⟩:=id hS;obtain⟨c,hc,hcw⟩:=hpar.smul;obtain⟨T,hT,hTe,-⟩:=walkT_progress W;have hXY:toV2 (Y - X)=((c+T)*d.1,(c+T)*d.2):=by
     have:toV2 (Y - X)=((toV2 (Y - X')).1+(toV2 (X' - X)).1,(toV2 (Y - X')).2+(toV2 (X' - X)).2):=by unfold toV2;ext<;>simp
     rw[this,hTe,hcw];ext<;>simp<;>ring
   have d1:=dist_of_toV2 hc.le hcw;have d2:=dist_of_toV2 hT hTe;have d3:=dist_of_toV2 (by positivity:0 ≤ c+T) hXY
   simp only[List.map_cons,List.sum_cons];rw[ih,dist_comm X X', d1,dist_comm X' Y,d2,dist_comm X Y,d3];ring
theorem wms9 {D:RD9 N} {d:V2} {X Y:Plane} {L:List (Fin N×Plane×Plane)} (W:WalkT D d X Y L):∀ e∈L,TriStep (D.tile e.1) d e.2.1 e.2.2:=by
 induction W with
 | nil X=>intro e he;exact absurd he (by simp)
 | @cons i X X' Y L hS W ih =>
   intro e he;rcases List.mem_cons.mp he with rfl | h
   · exact hS
   · exact ih e h
end ER9
end
section
open EM9
namespace EG9
variable {N:ℕ}
def neg2 (d:V2):V2:=(-d.1,-d.2)
theorem step_interior_pt {T:Tri} {d:V2} {A B:Plane} (hS:TriStep T d A B) {σ:ℝ} (h0:0 < σ) (h1:σ < 1):
   A+σ•(B - A)∈T.carrier∧(∀ k,T.pts k≠A+σ•(B - A))∧crs d (toV2 (A+σ•(B - A) - A))=0:=by
 obtain⟨kk,f,g,hk,hf,hfk,hgk,hgf,hpar,hleft⟩:=hS;obtain⟨c,hc,hcw⟩:=hpar.smul;have hAB:B≠A:=by intro h;apply hfk;apply T.indep.injective;rw[hf,hk];exact h
 have hAm:A∈T.carrier:=hk ▸ subset_convexHull ℝ _ ⟨kk,rfl⟩;have hBm:B∈T.carrier:=hf ▸ subset_convexHull ℝ _ ⟨f,rfl⟩;have hY:toV2 (A+σ•(B - A) - A)=(σ*(c*d.1),σ*(c*d.2)):=by
   have:toV2 (A+σ•(B - A) - A)=(σ*(toV2 (B - A)).1,σ*(toV2 (B - A)).2):=by unfold toV2;ext<;>simp
   rw[this,hcw]
 refine⟨T.convex.add_smul_sub_mem hAm hBm ⟨h0.le,h1.le⟩,?_,?_⟩
 · intro k hkY;rcases fin3_three kk f g hfk hgk hgf k with rfl | rfl | rfl
   · rw[hk] at hkY;have:σ•(B - A)=0:=by simpa using hkY.symm
     rcases smul_eq_zero.mp this with h | h
     · linarith
     · exact hAB (sub_eq_zero.mp h)
   · rw[hf] at hkY
     have h2:(σ - 1)•(B - A)=0:=by
       have:A+σ•(B - A) - B=0:=by rw[←hkY];simp
       rw[sub_smul,one_smul]
       calc σ•(B - A) - (B - A)=A+σ•(B - A) - B:=by abel
         _ = 0:=this
     rcases smul_eq_zero.mp h2 with h | h
     · linarith
     · exact hAB (sub_eq_zero.mp h)
   · have hline:=hY;have hg:crs d (toV2 (T.pts k - A)) > 0:=hleft;rw[hkY,hY] at hg;unfold crs at hg;try simp only at hg;nlinarith
 · rw[hY];unfold crs;ring
theorem coords_of_toV2 {P X:Plane} {t:ℝ} {d:V2} (h:toV2 (P - X)=(t*d.1,t*d.2)):
   P 0=X 0+t*d.1∧P 1=X 1+t*d.2:=by
 have h1:=congrArg Prod.fst h;have h2:=congrArg Prod.snd h;simp only[toV2] at h1 h2;simp only[PiLp.sub_apply] at h1 h2;constructor<;>linarith
theorem pt_ext {P Q:Plane} (h0:P 0=Q 0) (h1:P 1=Q 1):P=Q:=by
 ext i;fin_cases i
 · exact h0
 · exact h1
theorem neg2_neg2 (d:V2):((-(neg2 d).1,-(neg2 d).2):V2)=d:=by unfold neg2;ext<;>simp
end EG9
end
section
open EM9 ED9 EG9
namespace ER9
variable {N:ℕ}
inductive WalkR (D:RD9 N) (d:V2):Plane→ Plane→ List (Fin N×Plane×Plane)→ Prop
 | nil (X:Plane):WalkR D d X X []
 | cons {i:Fin N} {X X' Y:Plane} {L:List (Fin N×Plane×Plane)}:
     TriStep (D.tile i) (neg2 d) X' X→ WalkR D d X' Y L→ WalkR D d X Y ((i,X,X')::L)
theorem walkR_progress {D:RD9 N} {d:V2} {X Y:Plane} {L:List (Fin N×Plane×Plane)} (W:WalkR D d X Y L):∃ T:ℝ,0 ≤ T∧toV2 (Y - X)=(T*d.1,T*d.2)∧(L≠[]→0 < T):=by
 induction W with
 | nil X=>exact⟨0,le_rfl,by unfold toV2;ext<;>simp,fun h=>absurd rfl h⟩
 | @cons i X X' Y L hS W ih =>
   obtain⟨-,-,-,-,-,-,-,-,hpar,-⟩:=hS;obtain⟨c,hc,hcw⟩:=hpar.smul;obtain⟨T,hT,hTe,-⟩:=ih;refine⟨c+T,by positivity,?_,fun _=>by positivity⟩
   have h1:toV2 (X' - X)=(c*d.1,c*d.2):=by
     have:toV2 (X' - X)=(-(toV2 (X - X')).1,-(toV2 (X - X')).2):=by unfold toV2;ext<;>simp
     rw[this,hcw];unfold neg2;ext<;>simp
   have:toV2 (Y - X)=((toV2 (Y - X')).1+(toV2 (X' - X)).1,(toV2 (Y - X')).2+(toV2 (X' - X)).2):=by unfold toV2;ext<;>simp
   rw[this,hTe,h1];ext<;>simp<;>ring
theorem walkR_cover {D:RD9 N} {d:V2} {X Y:Plane} {L:List (Fin N×Plane×Plane)} (W:WalkR D d X Y L) {T:ℝ} (hT:toV2 (Y - X)=(T*d.1,T*d.2)) (hd:d≠0):
   ∀ s:ℝ,0 ≤ s→ s < T→∃ e∈L,∃ t0 t1:ℝ,toV2 (e.2.1 - X)=(t0*d.1,t0*d.2)∧toV2 (e.2.2 - X)=(t1*d.1,t1*d.2)∧t0 ≤ s∧s < t1:=by
 induction W generalizing T with
 | nil X =>
   intro s hs hsT;exfalso;have h1:T*d.1=0:=by have:=congrArg Prod.fst hT;simpa[toV2] using this.symm
   have h2:T*d.2=0:=by have:=congrArg Prod.snd hT;simpa[toV2] using this.symm
   have hT0:T=0:=by
     by_contra hne
     exact hd (Prod.ext ((mul_eq_zero.mp h1).resolve_left hne) ((mul_eq_zero.mp h2).resolve_left hne))
   linarith
 | @cons i X X' Y L hS W ih =>
   intro s hs hsT;obtain⟨-,-,-,-,-,-,-,-,hpar,-⟩:=id hS;obtain⟨c,hc,hcw⟩:=hpar.smul;have h1:toV2 (X' - X)=(c*d.1,c*d.2):=by
     have:toV2 (X' - X)=(-(toV2 (X - X')).1,-(toV2 (X - X')).2):=by unfold toV2;ext<;>simp
     rw[this,hcw];unfold neg2;ext<;>simp
   by_cases hsc:s < c
   · exact⟨(i,X,X'),List.mem_cons_self ..,0,c,by unfold toV2;ext<;>simp,h1,hs,hsc⟩
   · push_neg at hsc
     have hT' : toV2 (Y - X')=((T - c)*d.1,(T - c)*d.2):=by
       have:toV2 (Y - X')=((toV2 (Y - X)).1 - (toV2 (X' - X)).1,(toV2 (Y - X)).2 - (toV2 (X' - X)).2):=by unfold toV2;ext<;>simp
       rw[this,hT,h1];ext<;>simp<;>ring
     obtain⟨e,he,t0,t1,h0,h1', h2,h3⟩:=ih hT' (s - c) (by linarith) (by linarith)
     refine⟨e,List.mem_cons_of_mem _ he,t0+c,t1+c,?_,?_,by linarith,by linarith⟩
     · have:toV2 (e.2.1 - X)=((toV2 (e.2.1 - X')).1+(toV2 (X' - X)).1,(toV2 (e.2.1 - X')).2+(toV2 (X' - X)).2):=by
         unfold toV2;ext<;>simp
       rw[this,h0,h1];ext<;>simp<;>ring
     · have:toV2 (e.2.2 - X)=((toV2 (e.2.2 - X')).1+(toV2 (X' - X)).1,(toV2 (e.2.2 - X')).2+(toV2 (X' - X)).2):=by
         unfold toV2;ext<;>simp
       rw[this,h1', h1];ext<;>simp<;>ring
theorem walkT_last {D:RD9 N} {d:V2} {X Y:Plane} {L:List (Fin N×Plane×Plane)} (W:WalkT D d X Y L) (hL:L≠[]):∃ i U,(i,U,Y)∈L∧TriStep (D.tile i) d U Y:=by
 induction W with
 | nil X=>exact absurd rfl hL
 | @cons i X X' Y L hS W ih =>
   by_cases hL' : L=[]
   · subst hL'
     cases W
     exact⟨i,X,List.mem_cons_self ..,hS⟩
   · obtain⟨j,U,hmem,hSj⟩:=ih hL';exact⟨j,U,List.mem_cons_of_mem _ hmem,hSj⟩
theorem walkR_last {D:RD9 N} {d:V2} {X Y:Plane} {L:List (Fin N×Plane×Plane)} (W:WalkR D d X Y L) (hL:L≠[]):∃ i U,(i,U,Y)∈L∧TriStep (D.tile i) (neg2 d) Y U:=by
 induction W with
 | nil X=>exact absurd rfl hL
 | @cons i X X' Y L hS W ih =>
   by_cases hL' : L=[]
   · subst hL'
     cases W
     exact⟨i,X,List.mem_cons_self ..,hS⟩
   · obtain⟨j,U,hmem,hSj⟩:=ih hL';exact⟨j,U,List.mem_cons_of_mem _ hmem,hSj⟩
theorem walkR_mem_step {D:RD9 N} {d:V2} {X Y:Plane} {L:List (Fin N×Plane×Plane)} (W:WalkR D d X Y L):∀ e∈L,TriStep (D.tile e.1) (neg2 d) e.2.2 e.2.1:=by
 induction W with
 | nil X=>intro e he;exact absurd he (by simp)
 | @cons i X X' Y L hS W ih =>
   intro e he;rcases List.mem_cons.mp he with rfl | h
   · exact hS
   · exact ih e h
theorem straight_dir {D:RD9 N} {V:Plane} (b:AtV D V) {p q:V2} (hok:SecOK p q) (hloc:LocalCone (D.tile b.1) V p q) (hspec:SectorSpec (D.tile b.1) V p q) (hnv:∀ k,(D.tile b.1).pts k≠V) {d' : V2} {A B:Plane} (hS:TriStep (D.tile b.1) d' A B) (hline:crs d' (toV2 (V - A))=0):Par p d' ∧ q=(-p.1,-p.2):=by
 rcases hspec with ⟨k,hk,-⟩ | ⟨-,m', -,-,hq,-⟩
 · exact absurd hk (hnv k)
 · subst hq;exact⟨pT_par_d hS hline hok.ne_p hloc,rfl⟩
end ER9
end
section
open EM9 ED9 EG9
namespace ER9
variable {N:ℕ}
noncomputable def slen (D:CRD9 N) (t:Fin 3):ℝ:=dist (D.model.pts (t+1)) (D.model.pts (t+2))
theorem side_len_01 (D:CRD9 N) (idx:Fin N→ Equiv.Perm (Fin 3)) (hidx:∀ i k k', dist ((D.tile i).pts k) ((D.tile i).pts k')=dist (D.model.pts (idx i k)) (D.model.pts (idx i k'))) (i:Fin N) (k:Fin 3):
   dist ((D.tile i).pts k) ((D.tile i).pts (k+1))=slen D (idx i (k+2)):=by
 rw[hidx];unfold slen;rcases perm_opp (idx i) k with ⟨h1,h2⟩ | ⟨h1,h2⟩
 · rw[h1,h2,dist_comm]
 · rw[h1,h2,dist_comm]
theorem side_len_02 (D:CRD9 N) (idx:Fin N→ Equiv.Perm (Fin 3)) (hidx:∀ i k k', dist ((D.tile i).pts k) ((D.tile i).pts k')=dist (D.model.pts (idx i k)) (D.model.pts (idx i k'))) (i:Fin N) (k:Fin 3):
   dist ((D.tile i).pts k) ((D.tile i).pts (k+2))=slen D (idx i (k+1)):=by
 have:=side_len_01 D idx hidx i (k+2);rw[fin3_p2p1,fin3_p2p2] at this;rw[dist_comm];exact this
theorem exists_idx_both (D:CRD9 N):
   ∃ idx:Fin N→ Equiv.Perm (Fin 3),(∀ i k k', dist ((D.tile i).pts k) ((D.tile i).pts k')=dist (D.model.pts (idx i k)) (D.model.pts (idx i k')))∧(∀ i v,EP9.angleAt D.model (idx i v)=EP9.angleAt (D.tile i) v):=by
 choose f σ hf using fun i=>D.tiles_congruent i
 refine⟨σ,fun i k k' => by rw[←hf i k,←hf i k', (f i).dist_eq],fun i v=>?_⟩
 unfold EP9.angleAt cornerAngle;have hmap:EuclideanGeometry.angle ((D.tile i).pts (v+1)) ((D.tile i).pts v) ((D.tile i).pts (v+2))
     = EuclideanGeometry.angle (D.model.pts (σ i (v+1))) (D.model.pts (σ i v)) (D.model.pts (σ i (v+2))):=by
   rw[←hf i (v+1),←hf i v,←hf i (v+2)];have:=(f i).toRealAffineIsometryEquiv.toAffineIsometry.angle_map ((D.tile i).pts (v+1)) ((D.tile i).pts v) ((D.tile i).pts (v+2))
   simpa using this.symm
 rw[hmap];rcases perm_adj (σ i) v with ⟨h1,h2⟩ | ⟨h1,h2⟩
 · rw[h1,h2]
 · rw[h1,h2,EuclideanGeometry.angle_comm]
end ER9
end
section
open EM9 ED9 EG9
namespace ER9
variable {N:ℕ}
theorem slen_pos (D:CRD9 N) (t:Fin 3):0 < slen D t:=by unfold slen;apply dist_pos.mpr;intro h;exact fin3_add_ne t (D.model.indep.injective h)
end ER9
end
section
open EM9 ED9 EG9
namespace ER9
variable {N:ℕ}
theorem side_len_mem (D:CRD9 N) (idx:Fin N→ Equiv.Perm (Fin 3)) (hidx:∀ i k k', dist ((D.tile i).pts k) ((D.tile i).pts k')=dist (D.model.pts (idx i k)) (D.model.pts (idx i k'))) {i:Fin N} {d:V2} {U U' : Plane} (hS:TriStep (D.tile i) d U U'):
   dist U U' = slen D 0∨dist U U' = slen D 1∨dist U U' = slen D 2:=by
 obtain⟨kk,f,g,hk,hf,hfk,hgk,hgf,-⟩:=hS;rw[←hk,←hf];rcases fin3_arm kk f hfk with h | h
 · subst h;rw[side_len_01 D idx hidx]
   generalize idx i (kk+2)=t
   fin_cases t<;>simp
 · subst h;rw[side_len_02 D idx hidx]
   generalize idx i (kk+1)=t
   fin_cases t<;>simp
noncomputable def vtxSet (D:RD9 N):Finset Plane :=
 (Finset.univ:Finset (Fin N×Fin 3)).image (fun p=>(D.tile p.1).pts p.2)
theorem mem_vtxSet {D:RD9 N} {U:Plane}:U∈vtxSet D↔∃ j k,(D.tile j).pts k=U:=by
 unfold vtxSet;constructor
 · intro h;obtain⟨⟨j,k⟩,-,hjk⟩:=Finset.mem_image.mp h;exact⟨j,k,hjk⟩
 · rintro⟨j,k,h⟩
   exact Finset.mem_image.mpr ⟨(j,k),Finset.mem_univ _,h⟩
theorem exists_maxwalkT (D:RD9 N) {d:V2} (hd:d≠0) {X:Plane} (hX:∃ j k,(D.tile j).pts k=X):
   ∃ Y L,WalkT D d X Y L∧∀ i U', ¬ TriStep (D.tile i) d Y U' := by
 classical
 have hnd:0 < nsq d:=nsq_pos hd;set F:Plane→ Finset Plane:=fun U=>(vtxSet D).filter (fun v=>dt d (toV2 (v - X)) > dt d (toV2 (U - X))) with hF;have key:∀ n:ℕ,∀ U:Plane,(F U).card=n→(∃ j k,(D.tile j).pts k=U)→∃ Y L,WalkT D d U Y L∧∀ i U', ¬ TriStep (D.tile i) d Y U' := by
   intro n
   induction n using Nat.strong_induction_on with
   | _ n ih =>
     intro U hcard hvert
     by_cases hstep:∃ i U', TriStep (D.tile i) d U U'
     · obtain⟨i,U', hS⟩:=hstep;obtain⟨kk,f,g,hk,hf,-,-,-,hpar,-⟩:=id hS;obtain⟨c,hc,hcw⟩:=hpar.smul
       have hdec:toV2 (U' - X)=((toV2 (U' - U)).1+(toV2 (U - X)).1,(toV2 (U' - U)).2+(toV2 (U - X)).2):=by unfold toV2;ext<;>simp
       have hdt:dt d (toV2 (U' - X)) > dt d (toV2 (U - X)):=by rw[hdec,hcw];unfold dt nsq at *;try simp only;nlinarith[mul_pos hc hnd]
       have hvert' : ∃ j k,(D.tile j).pts k=U' := ⟨i,f,hf⟩;have hsub:F U' ⊂ F U:=by
         refine⟨?_,?_⟩
         · intro v hv;simp only[hF,Finset.mem_filter] at hv ⊢;exact⟨hv.1,lt_trans hdt hv.2⟩
         · intro hsub
           have hU'mem:U' ∈ F U:=by simp only[hF,Finset.mem_filter];exact⟨mem_vtxSet.mpr hvert', hdt⟩
           have:=hsub hU'mem;simp only[hF,Finset.mem_filter] at this;exact lt_irrefl _ this.2
       have hlt:(F U').card < n:=hcard ▸ Finset.card_lt_card hsub;obtain⟨Y,L,hW,hY⟩:=ih (F U').card hlt U' rfl hvert';exact⟨Y,(i,U,U')::L,WalkT.cons hS hW,hY⟩
     · push_neg at hstep
       exact⟨U,[],WalkT.nil U,hstep⟩
 exact key _ X rfl hX
theorem left_step_unique (D:RD9 N) [HasFansC D] {d:V2} {X:Plane} {i i' : Fin N} {U U' : Plane} (h1:TriStep (D.tile i) d X U) (h2:TriStep (D.tile i') d X U'):i=i' ∧ U=U' := by
 classical
 obtain⟨kk,f,g,hk,hf,hfk,hgk,hgf,hpar,hleft⟩:=id h1;obtain⟨kk', f', g', hk', hf', hfk', hgk', hgf', hpar', hleft'⟩:=id h2;have hvert:∃ j k,(D.tile j).pts k=X:=⟨i,kk,hk⟩;obtain⟨κ,_,⟨F⟩⟩:=HasFansC.fans (D:=D) X hvert;have hmem:X∈(D.tile i).carrier:=hk ▸ subset_convexHull ℝ _ ⟨kk,rfl⟩;have hmem' : X∈(D.tile i').carrier:=hk' ▸ subset_convexHull ℝ _ ⟨kk', rfl⟩;set s:AtV D X:=⟨i,hmem⟩;set s' : AtV D X:=⟨i', hmem'⟩;obtain⟨kk2,fl2,hk2,hp2,hq2⟩:=scd9 (F.hspec s) ⟨kk,hk⟩;obtain⟨kk3,fl3,hk3,hp3,hq3⟩:=scd9 (F.hspec s') ⟨kk', hk'⟩;have hps:Par (F.p s) d:=triStep_start h1 kk2 fl2 hk2 hp2 hq2 (F.hok s);have hps' : Par (F.p s') d:=triStep_start h2 kk3 fl3 hk3 hp3 hq3 (F.hok s');have hdis:=tiles_disjoint D X F.p F.q F.hloc;have hss:s=s' := by
   by_contra hne
   exact start_inj F.p F.q F.hok hdis hne (hps'.trans hps.symm)
 have hii:i=i' := congrArg Subtype.val hss;subst hii;refine⟨rfl,?_⟩
 have hkk:kk=kk' := (D.tile i).indep.injective (hk.trans hk'.symm);subst hkk;have hff:f=f' := by
   apply arm_unique (D.tile i) X kk hk f f' hfk hfk' d
   · rw[←hf] at hpar;exact hpar
   · rw[←hf'] at hpar';exact hpar'
 rw[←hf,←hf', hff]
end ER9
end
section
open EM9
namespace EG9
variable {N:ℕ}
theorem par_refl {v:V2} (hv:v≠0):Par v v:=by
 refine⟨by unfold crs;ring,?_⟩
 have:=nsq_pos hv;unfold dt;unfold nsq at this;nlinarith
end EG9
end
section
open EM9 ED9 EG9
namespace ER9
variable {N:ℕ}
theorem ExtFan.corner_of_crs {D:RD9 N} {V:Plane} {κ:Type} [Fintype κ] (F:ExtFan D V κ) (x:AtV D V) (hc:0 < crs (F.p x) (F.q x)):∃ k,(D.tile x.1).pts k=V:=by
 rcases F.hspec x with ⟨k,hk,-⟩ | ⟨-,m', -,-,hq,-⟩
 · exact⟨k,hk⟩
 · exfalso;rw[hq] at hc;unfold crs at hc;try simp only at hc;nlinarith
end ER9
end
section
open EM9 ED9
namespace ER9
variable {N:ℕ}
noncomputable def cnt (D:CRD9 N) (idx:Fin N→ Equiv.Perm (Fin 3)) (P:Plane) (l:Fin 3):ℕ :=
 (Finset.univ.filter (fun p:Fin N×Fin 3=>(D.tile p.1).pts p.2=P∧idx p.1 p.2=l)).card
theorem fiber_sum_P (D:CRD9 N) (idx:Fin N→ Equiv.Perm (Fin 3)) (P:Plane) (g:Fin 3→ℝ):
   ∑ i,∑ v,(if (D.tile i).pts v=P then g (idx i v) else 0)=∑ l,(cnt D idx P l:ℝ)*g l:=by
 have h1:∀ l,(cnt D idx P l:ℝ)*g l=∑ p:Fin N×Fin 3,(if (D.tile p.1).pts p.2=P∧idx p.1 p.2=l then g l else 0):=by intro l;rw[←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,cnt]
 calc ∑ i,∑ v,(if (D.tile i).pts v=P then g (idx i v) else 0)
     = ∑ p:Fin N×Fin 3,(if (D.tile p.1).pts p.2=P then g (idx p.1 p.2) else 0) :=
       by rw[Fintype.sum_prod_type]
   _ = ∑ p:Fin N×Fin 3,∑ l,(if (D.tile p.1).pts p.2=P∧idx p.1 p.2=l then g l else 0):=by
       refine Finset.sum_congr rfl (fun p _=>?_)
       by_cases hp:(D.tile p.1).pts p.2=P
       · simp only[hp,true_and,if_true];rw[Finset.sum_ite_eq];simp
       · simp[hp]
   _ = ∑ l,∑ p:Fin N×Fin 3,(if (D.tile p.1).pts p.2=P∧idx p.1 p.2=l then g l else 0) :=
       Finset.sum_comm
   _ = ∑ l,(cnt D idx P l:ℝ)*g l:=by simp_rw [h1]
end ER9
end
section
open EM9 ED9 EG9
namespace ER9
variable {N:ℕ}
theorem walkT_cover' {D:RD9 N} {d:V2} {X Y:Plane} {L:List (Fin N×Plane×Plane)} (W:WalkT D d X Y L) {T:ℝ} (hT:toV2 (Y - X)=(T*d.1,T*d.2)) (hd:d≠0):
   ∀ s:ℝ,0 < s→ s ≤ T→∃ e∈L,∃ t0 t1:ℝ,toV2 (e.2.1 - X)=(t0*d.1,t0*d.2)∧toV2 (e.2.2 - X)=(t1*d.1,t1*d.2)∧t0 < s∧s ≤ t1:=by
 induction W generalizing T with
 | nil X =>
   intro s hs hsT;exfalso;have h1:T*d.1=0:=by have:=congrArg Prod.fst hT;simpa[toV2] using this.symm
   have h2:T*d.2=0:=by have:=congrArg Prod.snd hT;simpa[toV2] using this.symm
   have hT0:T=0:=by
     by_contra hne
     exact hd (Prod.ext ((mul_eq_zero.mp h1).resolve_left hne) ((mul_eq_zero.mp h2).resolve_left hne))
   linarith
 | @cons i X X' Y L hS W ih =>
   intro s hs hsT;obtain⟨-,-,-,-,-,-,-,-,hpar,-⟩:=id hS;obtain⟨c,hc,hcw⟩:=hpar.smul
   by_cases hsc:s ≤ c
   · exact⟨(i,X,X'),List.mem_cons_self ..,0,c,by unfold toV2;ext<;>simp,hcw,hs,hsc⟩
   · push_neg at hsc
     have hT' : toV2 (Y - X')=((T - c)*d.1,(T - c)*d.2):=by
       have:toV2 (Y - X')=((toV2 (Y - X)).1 - (toV2 (X' - X)).1,(toV2 (Y - X)).2 - (toV2 (X' - X)).2):=by unfold toV2;ext<;>simp
       rw[this,hT,hcw];ext<;>simp<;>ring
     obtain⟨e,he,t0,t1,h0,h1,h2,h3⟩:=ih hT' (s - c) (by linarith) (by linarith)
     refine⟨e,List.mem_cons_of_mem _ he,t0+c,t1+c,?_,?_,by linarith,by linarith⟩
     · have:toV2 (e.2.1 - X)=((toV2 (e.2.1 - X')).1+(toV2 (X' - X)).1,(toV2 (e.2.1 - X')).2+(toV2 (X' - X)).2):=by
         unfold toV2;ext<;>simp
       rw[this,h0,hcw];ext<;>simp<;>ring
     · have:toV2 (e.2.2 - X)=((toV2 (e.2.2 - X')).1+(toV2 (X' - X)).1,(toV2 (e.2.2 - X')).2+(toV2 (X' - X)).2):=by
         unfold toV2;ext<;>simp
       rw[this,h1,hcw];ext<;>simp<;>ring
end ER9
end
section
open scoped Classical
open EM9 Erdos634.KConj
namespace EG9
variable {N:ℕ}
theorem vertex_mem {T:Tri} {k:Fin 3} {H:Plane} (h:T.pts k=H):H∈T.carrier :=
 h ▸ subset_convexHull ℝ _ ⟨k,rfl⟩
end EG9
end
section
open EM9 ED9 EG9
namespace ER9
variable {N:ℕ}
open scoped Classical
open EM9 Erdos634.KConj
noncomputable def Strn (D:RD9 N) (H:Plane):Finset (Fin N) :=
 Finset.univ.filter (fun i=>H∈(D.tile i).carrier∧∀ k,(D.tile i).pts k≠H)
theorem sum_vc_eq (D:CRD9 N) (idx:Fin N→ Equiv.Perm (Fin 3)) (hidxA:∀ i v,D.model.angleAt (idx i v)=(D.tile i).angleAt v) (P:Plane):
   ∑ l,(cnt D idx P l:ℝ)*D.model.angleAt l=∑ i,vc (D.tile i) P:=by
 rw[←fiber_sum_P D idx P D.model.angleAt];refine Finset.sum_congr rfl (fun i _=>?_)
 unfold vc;refine Finset.sum_congr rfl (fun v _=>?_)
 split_ifs
 · exact hidxA i v
 · rfl
theorem head_angle_sum_gen (D:CRD9 N) (idx:Fin N→ Equiv.Perm (Fin 3)) (hidxA:∀ i v,D.model.angleAt (idx i v)=(D.tile i).angleAt v) {H:Plane} {κ:Type} [Fintype κ] (F:ExtFan D.toRD9 H κ):
   ∑ l,(cnt D idx H l:ℝ)*D.model.angleAt l+Real.pi*(Strn D.toRD9 H).card+∑ j,wd (F.pe j) (F.qe j)=2*Real.pi:=by
 classical
 have hsum:=F.hsum;set g:Fin N→ℝ:=fun i=>vc (D.tile i) H+if i∈Strn D.toRD9 H then Real.pi else 0 with hg
 have per:∀ x:AtV D.toRD9 H,wd (F.p x) (F.q x)=g x.1:=by
   intro x;rcases F.hspec x with ⟨k,hk,-⟩ | ⟨hnv,m,-,-,hq,-⟩
   · have hloc:(D.tile x.1).localAngle H=vc (D.tile x.1) H:=by
       have e:=vc_of_vertex (D.tile x.1) k;rw[hk] at e;exact e.symm
     have hnS:x.1∉Strn D.toRD9 H:=by simp only[Strn,Finset.mem_filter,Finset.mem_univ,true_and,not_and,not_forall,not_not];intro _;exact⟨k,hk⟩
     rw[F.hwd x,hloc,hg];simp[hnS]
   · have hvc:vc (D.tile x.1) H=0:=vc_of_nonvertex _ _ (fun v h=>hnv v h.symm)
     have hS:x.1∈Strn D.toRD9 H:=by simp only[Strn,Finset.mem_filter,Finset.mem_univ,true_and];exact⟨x.2,hnv⟩
     have hw:wd (F.p x) (F.q x)=Real.pi:=by rw[hq];exact wd_straight (F.hok x).ne_p
     rw[hw,hg];simp[hvc,hS]
 have h1:∑ x:AtV D.toRD9 H,wd (F.p x) (F.q x)=∑ i,g i:=by
   calc ∑ x:AtV D.toRD9 H,wd (F.p x) (F.q x)=∑ x:AtV D.toRD9 H,g x.1 :=
         Finset.sum_congr rfl (fun x _=>per x)
     _ = ∑ i∈Finset.univ.filter (fun i=>H∈(D.tile i).carrier),g i:=by
         symm
         exact Finset.sum_subtype (Finset.univ.filter (fun i=>H∈(D.tile i).carrier)) (by simp)
           (fun i=>g i)
     _ = ∑ i,g i:=by
         rw[Finset.sum_filter_of_ne];intro i _ hne
         by_contra hnm
         apply hne;have hvc:vc (D.tile i) H=0:=vc_of_nonvertex _ _ (fun v h=>hnm (vertex_mem h.symm));have hS:i∉Strn D.toRD9 H:=fun h=>hnm (by simp[Strn] at h;exact h.1)
         simp[hg,hvc,hS]
 have h2:∑ i,g i=∑ i,vc (D.tile i) H+Real.pi*(Strn D.toRD9 H).card:=by rw[hg];simp only;rw[Finset.sum_add_distrib];congr 1;rw[Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,mul_comm]
 rw[sum_vc_eq D idx hidxA H,←h2,←h1];exact hsum
theorem head_angle_sum (D:CRD9 N) (idx:Fin N→ Equiv.Perm (Fin 3)) (hidxA:∀ i v,D.model.angleAt (idx i v)=(D.tile i).angleAt v) {H:Plane} {κ:Type} [Fintype κ] (F:ExtFan D.toRD9 H κ) (hemp:IsEmpty κ):
   ∑ l,(cnt D idx H l:ℝ)*D.model.angleAt l+Real.pi*(Strn D.toRD9 H).card=2*Real.pi:=by
 have h:=head_angle_sum_gen D idx hidxA F;have hv:∑ j,wd (F.pe j) (F.qe j)=0:=by haveI:=hemp;simp
 rw[hv,add_zero] at h;exact h
end ER9
end
section
open scoped Classical
open EM9 ED9 EG9
namespace ER9
variable {N:ℕ}
section Fan
variable {D:RD9 N} {H:Plane} {κ:Type} [Fintype κ]
end Fan
section Fan2
variable {D:RD9 N} {H:Plane} {κ:Type} [Fintype κ]
theorem par_or_par_neg_of_crs_zero {u w:V2} (hu:u≠0) (hw:w≠0) (h:crs u w=0):
   Par w u∨Par w (-u.1,-u.2):=by
 have hdt:dt u w≠0:=fun h2=>hu (eq_zero_of_crs_dt hw h h2);rcases lt_or_gt_of_ne hdt with hlt | hgt
 · right;refine⟨?_,?_⟩
   · unfold crs at h ⊢;linarith
   · unfold dt at hlt ⊢;linarith
 · left;refine⟨?_,?_⟩
   · unfold crs at h ⊢;linarith
   · unfold dt at hgt ⊢;linarith
end Fan2
end ER9
end
section
open EM9 ED9 EG9
namespace ER9
variable {N:ℕ}
theorem extFan_side_shape (D:RD9 N) (V:Plane) (T:Tri) (m:Fin 3) (h0:T.basis.coord m V=0) (hpos:∀ j,j≠m→0 < T.basis.coord j V) {ρ:ℝ} (hρ:0 < ρ) (hiff:∀ y,dist y V < ρ→(y∈D.region↔y∈T.carrier)) (hvert:∃ i k,(D.tile i).pts k=V):
   ∃(pT:V2) (F:ExtFan D V Unit),pT≠0∧F.pe ()=(-pT.1,-pT.2)∧F.qe ()=pT∧F.Tgt={z | inCone pT (-pT.1,-pT.2) z}:=by
 classical
 have hN:0 < N:=by obtain⟨i,_⟩:=hvert;exact Fin.pos i
 obtain⟨pT,qT,hokT,hlocT,hwdT,hspecT⟩:=straight_sector T m V h0 hpos;have hqT:qT=(-pT.1,-pT.2):=by
   rcases hspecT with ⟨k,hk,_⟩ | ⟨_,m', _,_,hq,_⟩
   · exact absurd hk (edge_coords_not_vertex T m V h0 hpos k)
   · exact hq
 subst hqT;have hpT:pT≠0:=hokT.ne_p;obtain⟨R,hR,hRT⟩:=hlocT
 suffices h:∃ F:ExtFan D V Unit,F.Tgt={z | inCone pT (-pT.1,-pT.2) z}∧F.pe=(fun _:Unit=>(-pT.1,-pT.2))∧F.qe=(fun _:Unit=>pT) by
   obtain⟨F,h1,h2,h3⟩:=h;exact⟨pT,F,hpT,by rw[h2],by rw[h3],h1⟩
 refine extFan_of' D V hvert {z | inCone pT (-pT.1,-pT.2) z} (min ρ R) (lt_min hρ hR)
   (fun y hy=>by rw[hiff y (lt_of_lt_of_le hy (min_le_left _ _))];simpa using hRT y (lt_of_lt_of_le hy (min_le_right _ _)))
   (fun z hz t ht=>(inCone_smul_iff ht).mpr hz)
   (fun x hx y hy a b ha hb hab=>inCone_convex hx hy ha hb hab)
   (fun _:Unit=>(-pT.1,-pT.2)) (fun _:Unit=>pT) (fun _=>secOK_ext hpT) ?_ ?_ ?_ ?_
 · intro z hz;simp only[Set.mem_setOf_eq,inCone_straight_iff,not_le] at hz;refine⟨(),?_,?_⟩
   · show 0 ≤ crs (-pT.1,-pT.2) z;unfold crs at hz ⊢;nlinarith
   · show 0 ≤ crs z pT;unfold crs at hz ⊢;nlinarith
 · intro j j' hne;exact absurd (Subsingleton.elim j j') hne
 · intro j z hz hin;simp only[Set.mem_setOf_eq,inCone_straight_iff] at hin;have:=hz.1;unfold crs at this hin;simp only at this hin;nlinarith
 · rw[sum_localAngle_tri D hN T hρ hiff,Fintype.sum_unique];show T.localAngle V+wd (-pT.1,-pT.2) pT=2*Real.pi
   rw[wd_ext hpT,localAngle_of_edge_coords T m V h0 hpos];ring
theorem extFan_corner_shape (D:RD9 N) (T:Tri) (j:Fin 3) {ρ:ℝ} (hρ:0 < ρ) (hiff:∀ y,dist y (T.pts j) < ρ→(y∈D.region↔y∈T.carrier)) (hvert:∃ i k,(D.tile i).pts k=T.pts j):
   ∃(pT qT:V2) (F:ExtFan D (T.pts j) Bool),0 < crs pT qT∧F.pe true=(-qT.1,-qT.2)∧F.qe true=pT∧F.pe false=qT∧F.qe false=(-qT.1,-qT.2)∧F.Tgt={z | inCone pT qT z}∧SectorSpec T (T.pts j) pT qT:=by
 classical
 have hN:0 < N:=by obtain⟨i,_⟩:=hvert;exact Fin.pos i
 obtain⟨pT,qT,hokT,hlocT,hwdT,hspecT⟩:=corner_sector T j;have hcrs:0 < crs pT qT:=crs_pos_of_corner hokT hspecT ⟨j,rfl⟩;have hpT:pT≠0:=hokT.ne_p;have hqT:qT≠0:=hokT.ne_q;obtain⟨R,hR,hRT⟩:=hlocT;set pe:Bool→ V2:=fun b=>if b then (-qT.1,-qT.2) else qT with hpe
 set qe:Bool→ V2:=fun b=>if b then pT else (-qT.1,-qT.2) with hqe
 have hok1:SecOK qT (-qT.1,-qT.2):=Or.inr ⟨crs_straight qT,dt_straight_neg hqT⟩;have hok2:SecOK (-qT.1,-qT.2) pT:=by
   left;have:crs (-qT.1,-qT.2) pT=crs pT qT:=by unfold crs;ring
   rw[this];exact hcrs
 suffices h:∃ F:ExtFan D (T.pts j) Bool,F.Tgt={z | inCone pT qT z}∧F.pe=pe∧F.qe=qe by
   obtain⟨F,h1,h2,h3⟩:=h;exact⟨pT,qT,F,hcrs,by rw[h2];simp[hpe],by rw[h3];simp[hqe],by rw[h2];simp[hpe],by rw[h3];simp[hqe],h1,hspecT⟩
 refine extFan_of' D _ hvert {z | inCone pT qT z} (min ρ R) (lt_min hρ hR)
   (fun y hy=>by rw[hiff y (lt_of_lt_of_le hy (min_le_left _ _))];simpa using hRT y (lt_of_lt_of_le hy (min_le_right _ _)))
   (fun z hz t ht=>(inCone_smul_iff ht).mpr hz)
   (fun x hx y hy a b ha hb hab=>inCone_convex hx hy ha hb hab) pe qe
   (by intro b;cases b<;>simp[hpe,hqe,hok1,hok2]) ?_ ?_ ?_ ?_
 · intro z hz;simp only[Set.mem_setOf_eq,inCone,not_and_or,not_le] at hz
   by_cases h:0 ≤ crs qT z
   · exact⟨false,by
       simp only[hpe,hqe,Bool.false_eq_true,if_false];exact (inCone_straight_iff qT z).mpr h⟩
   · push Not at h
     refine⟨true,?_,?_⟩
     · simp only[hpe,hqe,if_true,eq_self_iff_true];unfold crs at h hz ⊢;rcases hz with hz | hz<;>nlinarith
     · simp only[hpe,hqe,if_true,eq_self_iff_true];unfold crs at h hz ⊢;rcases hz with hz | hz<;>nlinarith
 · intro b b' hbb z ⟨hz1,hz2⟩
   cases b<;>cases b'<;>simp only[hpe,hqe,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false,eq_self_iff_true] at hz1 hz2
   · exact hbb rfl
   · obtain⟨a1,a2⟩:=hz1;obtain⟨b1,b2⟩:=hz2;unfold crs at a1 a2 b1 b2;nlinarith
   · obtain⟨a1,a2⟩:=hz1;obtain⟨b1,b2⟩:=hz2;unfold crs at a1 a2 b1 b2;nlinarith
   · exact hbb rfl
 · intro b z hz hin;simp only[Set.mem_setOf_eq,inCone] at hin
   cases b<;>simp only[hpe,hqe,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false,eq_self_iff_true] at hz
   · obtain⟨a1,a2⟩:=hz;obtain⟨b1,b2⟩:=hin;unfold crs at a1 a2 b1 b2;nlinarith
   · obtain⟨a1,a2⟩:=hz;obtain⟨b1,b2⟩:=hin;unfold crs at a1 a2 b1 b2;nlinarith
 · rw[sum_localAngle_tri D hN T hρ hiff,Fintype.sum_bool];simp only[hpe,hqe,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false,eq_self_iff_true];rw[wd_straight hqT,wd_neg_left hcrs,←hwdT];ring
end ER9
end
section
open EM9 ED9 EG9 ET9
namespace ER9
variable {N M:ℕ} [NeZero M]
theorem par_of_halfplanes {a b:V2} (ha:a≠0) (hb:b≠0) (h:∀ z:V2,0 ≤ crs a z↔0 ≤ crs b z):Par a b:=by
 have h1:0 ≤ crs a b:=(h b).mpr (by unfold crs;ring_nf;exact le_rfl)
 have h2:0 ≤ crs a (-b.1,-b.2):=(h _).mpr (by unfold crs;ring_nf;exact le_rfl)
 have h3:crs b a=0:=by unfold crs at h1 h2 ⊢;simp only at h2;linarith
 rcases par_or_par_neg_of_crs_zero hb ha h3 with hp | hp
 · exact hp
 · exfalso;obtain⟨c,hc,hca⟩:=hp.smul;have hn:=nsq_pos hb;unfold nsq at hn;have hz:=(h (-b.2,b.1)).mpr ?_
   · rw[hca] at hz;unfold crs at hz;simp only at hz;nlinarith[mul_pos hc hn]
   · unfold crs;simp only;nlinarith
open Erdos634.CertCoord in
theorem crs_toV2_mkPt (u:Plane) (z:V2):crs (toV2 u) z=cross2 u (mkPt z.1 z.2):=by unfold crs toV2 cross2 mkPt;simp
theorem poly_near_edge (P:ConvPoly M) (i:Fin M) {t:ℝ} (ht0:0 < t) (ht1:t < 1):
   ∃ ρ > 0,∀ y,dist y ((1 - t)•P.v i+t•P.v (i+1)) < ρ→(y∈P.carrier↔0 ≤ cross2 (P.e i) (y - ((1 - t)•P.v i+t•P.v (i+1)))):=by
 set V:Plane:=(1 - t)•P.v i+t•P.v (i+1) with hV;have htI:t∈Set.Icc (0:ℝ) 1:=⟨ht0.le,ht1.le⟩;have hstrict:∀ j,j≠i→0 < P.c j V:=fun j hj=>P.c_edge_pos P.three_le i htI hj (fun _=>ht1) (fun _=>ht0);have hev:∀ᶠ y in nhds V,∀ j,j≠i→0 < P.c j y:=by
   refine Filter.eventually_all.2 fun j=>?_
   by_cases hj:j=i
   · exact Filter.Eventually.of_forall (fun y hy=>absurd hj hy)
   · exact ((P.continuous_c j).continuousAt.eventually (lt_mem_nhds (hstrict j hj))).mono (fun y hy _=>hy)
 obtain⟨ρ,hρ,hball⟩:=Metric.eventually_nhds_iff.mp hev;refine⟨ρ,hρ,fun y hy=>?_⟩
 have hci:P.c i y=cross2 (P.e i) (y - V):=by
   have e1:y - P.v i=(y - V)+t•P.e i:=by unfold ConvPoly.e;rw[hV];module
   unfold ConvPoly.c
   rw[e1,cross2_add_right,cross2_smul_right,cross2_self];ring
 constructor
 · intro hyP;rw[←hci];exact hyP i
 · intro h j
   by_cases hj:j=i
   · subst hj;show 0 ≤ P.c j y;rw[hci];exact h
   · exact (hball hy j hj).le
theorem fan_open_edge (D:RD9 N) (P:ConvPoly M) (hreg:D.region=P.carrier) (i:Fin M) {t:ℝ} (ht0:0 < t) (ht1:t < 1) (hvert:∃ j k,(D.tile j).pts k=(1 - t)•P.v i+t•P.v (i+1)):
   ∃(pT:V2) (F:ExtFan D ((1 - t)•P.v i+t•P.v (i+1)) Unit),Par pT (toV2 (P.e i))∧F.pe ()=(-pT.1,-pT.2)∧F.qe ()=pT∧F.Tgt={z | inCone pT (-pT.1,-pT.2) z}:=by
 set V:Plane:=(1 - t)•P.v i+t•P.v (i+1) with hV;obtain⟨ρ,hρ,hiff⟩:=P.open_edge_local_T P.three_le i ht0 ht1;have hiffD:∀ y,dist y V < ρ→(y∈D.region↔y∈(P.locTri P.three_le i).carrier):=by intro y hy;rw[hreg];exact hiff y hy
 set T:=P.locTri P.three_le i with hT;have hco:∀ k,T.basis.coord k V=![1 - t,t,0] k:=by
   intro k;refine Erdos634.Subdivision.Tri.coord_eq_of_combo T V ![1 - t,t,0] ?_ ?_ k
   · simp
   · simp[hT,ConvPoly.locTri,triOf,hV]
 have h0:T.basis.coord 2 V=0:=by rw[hco];rfl
 have hpos:∀ j,j≠2→0 < T.basis.coord j V:=by
   intro j hj;rw[hco]
   fin_cases j
   · show 0 < 1 - t;linarith
   · show 0 < t;exact ht0
   · exact absurd rfl hj
 obtain⟨pT,F,hpT,hpe,hqe,hTgt⟩:=extFan_side_shape D V T 2 h0 hpos hρ hiffD hvert;refine⟨pT,F,?_,hpe,hqe,hTgt⟩
 obtain⟨ρ2,hρ2,hnear⟩:=poly_near_edge P i ht0 ht1;apply par_of_halfplanes hpT (toV2_ne_zero (P.e_ne_zero P.three_le i));intro z;obtain⟨ε,hε,hd⟩:=exists_ptOf_small V z (lt_min hρ2 F.hR);have hd1:dist (ptOf V z ε) V < ρ2:=lt_of_lt_of_le hd (min_le_left _ _);have hd2:dist (ptOf V z ε) V < F.R:=lt_of_lt_of_le hd (min_le_right _ _);have ha:=F.hT _ hd2;rw[hTgt,toV2_ptOf,Set.mem_setOf_eq,inCone_straight_iff] at ha;have hb:=hnear _ hd1;rw[←hreg] at hb;have hyV:ptOf V z ε - V=ε•Erdos634.CertCoord.mkPt z.1 z.2:=by simp[ptOf]
 rw[hyV,cross2_smul_right,←crs_toV2_mkPt] at hb;have hc:crs pT (ε*z.1,ε*z.2)=ε*crs pT z:=by unfold crs;simp only;ring
 rw[hc] at ha;have:=ha.symm.trans hb;constructor
 · intro h;exact (mul_nonneg_iff_of_pos_left hε).mp (this.mp ((mul_nonneg_iff_of_pos_left hε).mpr h))
 · intro h;exact (mul_nonneg_iff_of_pos_left hε).mp (this.mpr ((mul_nonneg_iff_of_pos_left hε).mpr h))
theorem fan_vertex_poly (D:RD9 N) (P:ConvPoly M) (hreg:D.region=P.carrier) (k:Fin M) (hvert:∃ j k', (D.tile j).pts k' = P.v (k+1)):
   ∃(pT qT:V2) (F:ExtFan D (P.v (k+1)) Bool),Par pT (toV2 (P.e (k+1)))∧Par qT (toV2 (P.v k - P.v (k+1)))∧0 < crs pT qT∧F.pe true=(-qT.1,-qT.2)∧F.qe true=pT∧F.pe false=qT∧F.qe false=(-qT.1,-qT.2)∧F.Tgt={z | inCone pT qT z}:=by
 obtain⟨ρ,hρ,hiff⟩:=P.vertex_local_T P.three_le k;have hiffD:∀ y,dist y ((P.locTri P.three_le k).pts 1) < ρ→(y∈D.region↔y∈(P.locTri P.three_le k).carrier):=by intro y hy;rw[hreg];exact hiff y hy
 obtain⟨pT,qT,F,hcrs,h1,h2,h3,h4,h5,hspec⟩:=extFan_corner_shape D (P.locTri P.three_le k) 1 hρ hiffD hvert;have hfacts:=(ConvPoly.fin_facts P.three_le k)
 have hk2:k+1+1=k+2:=hfacts.2.2.2.2.2;rcases hspec with ⟨k0,hk0,halt⟩ | ⟨hnv,-⟩
 · have hk01:k0=1:=(P.locTri P.three_le k).indep.injective hk0;subst hk01;have hori:=P.ori_pos P.three_le k;have e1:(P.locTri P.three_le k).pts (1+1)=P.v (k+2):=rfl;have e2:(P.locTri P.three_le k).pts (1+2)=P.v k:=rfl;have e3:(P.locTri P.three_le k).pts 1=P.v (k+1):=rfl;rcases halt with ⟨hp,hq⟩ | ⟨hp,hq⟩
   · rw[e1,e3] at hp;rw[e2,e3] at hq;have hpe:pT=toV2 (P.e (k+1)):=by rw[hp];unfold ConvPoly.e;rw[hk2]
     have hv1:toV2 (P.e (k+1))≠0:=toV2_ne_zero (P.e_ne_zero P.three_le (k+1));refine⟨pT,qT,F,?_,?_,hcrs,h1,h2,h3,h4,h5⟩
     · rw[hpe];exact par_refl hv1
     · rw[hq]
       have:toV2 (P.v k - P.v (k+1))≠0:=by
         apply toV2_ne_zero;intro h;apply P.e_ne_zero P.three_le k;unfold ConvPoly.e
         rw[←neg_sub,h];simp
       exact par_refl this
   · exfalso;rw[e2,e3] at hp;rw[e1,e3] at hq;rw[hp,hq] at hcrs;rw[crs_toV2] at hcrs
     have:cross (P.v k - P.v (k+1)) (P.v (k+2) - P.v (k+1))=- cross2 (P.v (k+1) - P.v k) (P.v (k+2) - P.v k):=by unfold cross cross2;simp;ring
     rw[this] at hcrs;linarith
 · exact absurd rfl (hnv 1)
end ER9
end
section
open EM9 ED9 EG9
namespace ER9
variable {N:ℕ}
theorem wd_lt_pi_of_crs_pos {p q:V2} (h:0 < crs p q):wd p q < Real.pi:=by
 unfold wd;rw[Complex.arg_lt_pi_iff];right
 simpa using h.ne'
theorem corner_tile_sum (D:RD9 N) {V:Plane} (F:ExtFan D V Bool) {pT qT:V2} (hcr:0 < crs pT qT) (h1:F.pe true=(-qT.1,-qT.2)) (h2:F.qe true=pT) (h3:F.pe false=qT) (h4:F.qe false=(-qT.1,-qT.2)):
   ∑ x:AtV D V,wd (F.p x) (F.q x)=wd pT qT:=by
 have hqT:qT≠0:=by intro h;rw[h] at hcr;unfold crs at hcr;simp at hcr
 have:=F.hsum;rw[Fintype.sum_bool,h1,h2,h3,h4,wd_straight hqT,wd_neg_left hcr] at this;linarith
end ER9
end
section
open EM9 ED9 EG9 ET9
namespace ER9
variable {N M:ℕ} [NeZero M]
theorem poly_vertex_is_tile_vertex (D:RD9 N) (P:ConvPoly M) (hreg:D.region=P.carrier) (m:Fin M):
   ∃ i k,(D.tile i).pts k=P.v m:=by
 classical
 set k1:=m - 1 with hk1;have hm:k1+1=m:=(ConvPoly.fin_facts P.three_le m).2.2.2.2.1
 have hV:P.v m∈P.carrier:=by
   intro j
   by_cases hj:j=m
   · subst hj;rw[←P.c_self j];rfl
   · by_cases hj' : j+1=m
     · rw[←hj'];exact (P.c_next j).symm ▸ le_rfl
     · exact (P.c_vertex_pos (Ne.symm hj) (Ne.symm hj')).le
 have hcov:P.v m∈⋃ i,(D.tile i).carrier:=by rw[D.covers,hreg];exact hV
 obtain⟨i0,hi0⟩:=Set.mem_iUnion.mp hcov;have hN:0 < N:=Fin.pos i0;obtain⟨ρ,hρ,hiff⟩:=P.vertex_local_T P.three_le k1;have hT1:(P.locTri P.three_le k1).pts 1=P.v m:=by rw[←hm];rfl
 have hiffD:∀ y,dist y (P.v m) < ρ→(y∈D.region↔y∈(P.locTri P.three_le k1).carrier):=by intro y hy;rw[hreg];exact hiff y (by rw[hm];exact hy)
 have hsum:=sum_localAngle_tri D hN (P.locTri P.three_le k1) hρ hiffD;have hT1' : (P.locTri P.three_le k1).localAngle (P.v m) < Real.pi:=by rw[←hT1,Tri.localAngle_vertex];exact Erdos634.RouteOneVertexKill.cornerAngle_lt_pi _ 1
 have hle:(D.tile i0).localAngle (P.v m) ≤ ∑ i', (D.tile i').localAngle (P.v m) :=
   Finset.single_le_sum (f:=fun i' => (D.tile i').localAngle (P.v m)) (fun i' _=>(D.tile i').localAngle_nonneg _) (Finset.mem_univ i0)
 rw[hsum] at hle;rcases Erdos634.PinPlumbing.localAngle_cases (D.tile i0) (P.v m) with ⟨j,hj,-⟩ | h2 | h1 | h0
 · exact⟨i0,j,hj.symm⟩
 · exfalso;have:=Real.pi_pos;linarith
 · exfalso;linarith
 · exact absurd h0 (Erdos634.MarchFlank.localAngle_ne_zero_of_mem _ hi0)
theorem vertex_on_edge (D:RD9 N) (P:ConvPoly M) (hreg:D.region=P.carrier) (i:Fin M) {U:Plane} (hU:∃ j k,(D.tile j).pts k=U) (hline:crs (toV2 (P.e i)) (toV2 (U - P.v i))=0):
   ∃ t∈Set.Icc (0:ℝ) 1,U=(1 - t)•P.v i+t•P.v (i+1):=by
 have hUP:U∈P.carrier:=by obtain⟨j,k,hjk⟩:=hU;rw[←hreg,←D.covers];exact Set.mem_iUnion.mpr ⟨j,hjk ▸ subset_convexHull ℝ _ ⟨k,rfl⟩⟩
 have h0:P.c i U=0:=by have:P.c i U=crs (toV2 (P.e i)) (toV2 (U - P.v i)):=rfl;rw[this];exact hline
 exact P.edge_param P.three_le hUP h0
end ER9
end
section
open scoped Classical
open EM9 ED9 EG9 ET9 EP9
namespace ER9
variable {N:ℕ}
noncomputable def Tri.relabel (M:Tri) (σ:Equiv.Perm (Fin 3)):Tri where
 pts:=fun k=>M.pts (σ k)
 indep:=M.indep.comp_embedding σ.toEmbedding
noncomputable def relabel (D:CRD9 N) (σ:Equiv.Perm (Fin 3)):CRD9 N where
 toRD9:=D.toRD9
 model:=Tri.relabel D.model σ
 tiles_congruent:=by
   intro i;obtain⟨f,τ,hf⟩:=D.tiles_congruent i;exact⟨f,τ.trans σ.symm,fun k=>by
     show f ((D.tile i).pts k)=D.model.pts (σ (σ.symm (τ k)))
     rw[Equiv.apply_symm_apply];exact hf k⟩
theorem relabel_slen (D:CRD9 N) (σ:Equiv.Perm (Fin 3)) (t:Fin 3):
   slen (relabel D σ) t=slen D (σ t):=by
 unfold slen;show dist (D.model.pts (σ (t+1))) (D.model.pts (σ (t+2)))=dist (D.model.pts (σ t+1)) (D.model.pts (σ t+2))
 rcases perm_adj σ t with ⟨h1,h2⟩ | ⟨h1,h2⟩
 · rw[h1,h2]
 · rw[h1,h2,dist_comm]
theorem relabel_angleAt (D:CRD9 N) (σ:Equiv.Perm (Fin 3)) (j:Fin 3):
   angleAt (relabel D σ).model j=angleAt D.model (σ j):=by
 unfold angleAt cornerAngle;show EuclideanGeometry.angle (D.model.pts (σ (j+1))) (D.model.pts (σ j)) (D.model.pts (σ (j+2)))=_
 rcases perm_adj σ j with ⟨h1,h2⟩ | ⟨h1,h2⟩
 · rw[h1,h2]
 · rw[h1,h2,EuclideanGeometry.angle_comm]
end ER9
end
section
open scoped Classical
open EM9 ED9 EG9 ET9 EP9
namespace ER9
variable {N:ℕ}
theorem model_angle_pos' (D:CRD9 N) (l:Fin 3):0 < D.model.angleAt l :=
 Erdos634.MarchFlank.cornerAngle_pos D.model l
end ER9
end
section
open scoped Classical
open EM9 Erdos634.KConj
namespace EG9
variable {N:ℕ}
theorem par_not_neg {u v:V2} (h1:Par u v) (h2:Par u (neg2 v)):False:=by have a:=h1.2;have b:=h2.2;unfold dt neg2 at b;unfold dt at a;simp only at b;nlinarith
end EG9
end
section
open scoped Classical
open EM9 ED9 EG9 ET9 EP9
namespace ER9
variable {N M:ℕ} [NeZero M]
theorem poly_c_continuous (P:ConvPoly M) (i:Fin M):Continuous (fun x:Plane=>P.c i x):=by
 unfold ConvPoly.c cross2
 fun_prop
theorem interior_of_c_pos (P:ConvPoly M) {X:Plane} (h:∀ i,0 < P.c i X):X∈interior P.carrier:=by
 rw[mem_interior];refine⟨{x | ∀ i,0 < P.c i x},fun x hx i=>(hx i).le,?_,h⟩
 have:{x:Plane | ∀ i,0 < P.c i x}=⋂ i,{x:Plane | 0 < P.c i x}:=by ext x;simp
 rw[this];exact isOpen_iInter_of_finite (fun i=>isOpen_lt continuous_const (poly_c_continuous P i))
theorem point_cases (D:RD9 N) (P:ConvPoly M) (hreg:D.region=P.carrier) {X:Plane} (hvert:∃ j k,(D.tile j).pts k=X):
   X∈interior D.region∨(∃(i:Fin M) (t:ℝ),0 < t∧t < 1∧X=(1 - t)•P.v i+t•P.v (i+1))∨(∃ k:Fin M,X=P.v (k+1)):=by
 classical
 have hXP:X∈P.carrier:=by obtain⟨j,k,hjk⟩:=hvert;rw[←hreg,←D.covers];exact Set.mem_iUnion.mpr ⟨j,hjk ▸ subset_convexHull ℝ _ ⟨k,rfl⟩⟩
 by_cases hall:∀ i,0 < P.c i X
 · left;rw[hreg];exact interior_of_c_pos P hall
 · right
   push Not at hall
   obtain⟨i,hi⟩:=hall;have h0:P.c i X=0:=le_antisymm hi (hXP i);have hline:crs (toV2 (P.e i)) (toV2 (X - P.v i))=0:=h0;obtain⟨t,ht,hXt⟩:=vertex_on_edge D P hreg i hvert hline;rcases ht.1.eq_or_lt with h0t | h0t
   · right;refine⟨i - 1,?_⟩
     rw[(ConvPoly.fin_facts P.three_le i).2.2.2.2.1,hXt,←h0t];simp
   · rcases ht.2.eq_or_lt with h1t | h1t
     · right;refine⟨i,?_⟩
       rw[hXt,h1t];simp
     · left;exact⟨i,t,h0t,h1t,hXt⟩
end ER9
end
section
open scoped Classical
open EM9 ED9 EG9 ET9 EP9
namespace ER9
variable {N M:ℕ} [NeZero M]
noncomputable def Asum (D:CRD9 N) (idx:Fin N→ Equiv.Perm (Fin 3)) (X:Plane):ℝ :=
 ∑ l,(cnt D idx X l:ℝ)*D.model.angleAt l
theorem Asum_pos (D:CRD9 N) (idx:Fin N→ Equiv.Perm (Fin 3)) {X:Plane} (hvert:∃ j k,(D.tile j).pts k=X):0 < Asum D idx X:=by
 obtain⟨j,k,hk⟩:=hvert;have hc:1 ≤ cnt D idx X (idx j k):=by unfold cnt;exact Finset.card_pos.mpr ⟨(j,k),by simp[hk]⟩
 unfold Asum;refine Finset.sum_pos' (fun l _=>mul_nonneg (Nat.cast_nonneg _) (model_angle_pos' D l).le) ⟨idx j k,Finset.mem_univ _,?_⟩
 exact mul_pos (by exact_mod_cast hc) (model_angle_pos' D _)
theorem corner_A (D:CRD9 N) [HasFansC D.toRD9] (P:ConvPoly M) (hreg:D.region=P.carrier) (idx:Fin N→ Equiv.Perm (Fin 3)) (hidxA:∀ i v,D.model.angleAt (idx i v)=(D.tile i).angleAt v) (k:Fin M) (hvert:∃ j k', (D.tile j).pts k' = P.v (k+1)):Asum D idx (P.v (k+1))=P.angle (k+1):=by
 classical
 have hpi:=Real.pi_pos;set V:=P.v (k+1) with hVdef;obtain⟨pT,qT,F,hpd,hqd,hcr,h1,h2,h3,h4,h5⟩:=fan_vertex_poly D.toRD9 P hreg k hvert;have hqT:qT≠0:=by intro h;rw[h] at hcr;unfold crs at hcr;simp at hcr
 obtain⟨i0,k0,hk0⟩:=hvert;have hmem0:V∈(D.tile i0).carrier:=hk0 ▸ subset_convexHull ℝ _ ⟨k0,rfl⟩;have hsumT:=corner_tile_sum D.toRD9 F hcr h1 h2 h3 h4;have hwlt:=wd_lt_pi_of_crs_pos hcr;have hwpos:=wd_pos (Or.inl hcr:SecOK pT qT);have hnostr:∀ x:AtV D.toRD9 V,∃ k,(D.tile x.1).pts k=V:=by
   intro x;rcases F.hspec x with ⟨k,hk,-⟩ | ⟨hnv,m', -,-,hq,-⟩
   · exact⟨k,hk⟩
   · exfalso;have hw:wd (F.p x) (F.q x)=Real.pi:=by rw[hq];exact wd_straight (F.hok x).ne_p
     have hle:wd (F.p x) (F.q x) ≤ ∑ y:AtV D.toRD9 V,wd (F.p y) (F.q y) :=
       Finset.single_le_sum (f:=fun y=>wd (F.p y) (F.q y)) (fun y _=>(wd_pos (F.hok y)).le) (Finset.mem_univ x)
     linarith
 have hStrn:Strn D.toRD9 V=∅:=by ext j;simp only[Strn,Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false,not_and,not_forall,not_not];intro hj;exact hnostr ⟨j,hj⟩
 have hang:=head_angle_sum_gen D idx hidxA F;have hvirt:∑ j:Bool,wd (F.pe j) (F.qe j)=Real.pi+(Real.pi - wd pT qT):=by rw[Fintype.sum_bool,h1,h2,h3,h4,wd_straight hqT,wd_neg_left hcr];ring
 rw[hStrn,hvirt] at hang;simp only[Finset.card_empty,Nat.cast_zero,mul_zero,add_zero] at hang;have hAsum:Asum D idx V=wd pT qT:=by unfold Asum;linarith
 have hθ:P.angle (k+1)=wd pT qT:=by
   obtain⟨c1,hc1,he1⟩:=hpd.smul;obtain⟨c2,hc2,he2⟩:=hqd.smul;have hwd_eq:wd pT qT=wd (toV2 (P.e (k+1))) (toV2 (P.v k - P.v (k+1))):=by
     unfold wd;rw[he1,he2];have hz:(⟨dt (c1*(toV2 (P.e (k+1))).1,c1*(toV2 (P.e (k+1))).2)
         (c2*(toV2 (P.v k - P.v (k+1))).1,c2*(toV2 (P.v k - P.v (k+1))).2),
         crs (c1*(toV2 (P.e (k+1))).1,c1*(toV2 (P.e (k+1))).2)
         (c2*(toV2 (P.v k - P.v (k+1))).1,c2*(toV2 (P.v k - P.v (k+1))).2)⟩:ℂ) =
         ((c1*c2:ℝ):ℂ)*⟨dt (toV2 (P.e (k+1))) (toV2 (P.v k - P.v (k+1))),crs (toV2 (P.e (k+1))) (toV2 (P.v k - P.v (k+1)))⟩:=by
       apply Complex.ext<;>simp[dt,crs]<;>ring
     rw[hz,Complex.arg_real_mul _ (mul_pos hc1 hc2)]
   rw[hwd_eq];have hcr' : 0 ≤ cross (P.e (k+1)) (P.v k - P.v (k+1)):=by
     rw[←crs_toV2];rw[he1,he2] at hcr;have:crs (c1*(toV2 (P.e (k+1))).1,c1*(toV2 (P.e (k+1))).2)
         (c2*(toV2 (P.v k - P.v (k+1))).1,c2*(toV2 (P.v k - P.v (k+1))).2) =
         c1*c2*crs (toV2 (P.e (k+1))) (toV2 (P.v k - P.v (k+1))):=by unfold crs;ring
     rw[this] at hcr;exact (pos_of_mul_pos_right hcr (mul_pos hc1 hc2).le).le
   have hu:P.e (k+1)≠0:=P.e_ne_zero P.three_le (k+1);have hw:P.v k - P.v (k+1)≠0:=by intro h;exact hqd.ne_right (by rw[h];unfold toV2;ext<;>simp)
   rw[wd_eq_angle hu hw hcr'];unfold ConvPoly.angle cornerAngle EuclideanGeometry.angle ConvPoly.e
   have e1:k+1 - 1=k:=by simp
   have e2:k+1+1=k+2:=(ConvPoly.fin_facts P.three_le k).2.2.2.2.2
   rw[e1,e2,vsub_eq_sub,vsub_eq_sub,InnerProductGeometry.angle_comm]
 rw[hAsum,hθ]
theorem vertex_A (D:CRD9 N) [HasFansC D.toRD9] (P:ConvPoly M) (hreg:D.region=P.carrier) (idx:Fin N→ Equiv.Perm (Fin 3)) (hidxA:∀ i v,D.model.angleAt (idx i v)=(D.tile i).angleAt v) {X:Plane} (hvert:∃ j k,(D.tile j).pts k=X):
   (X∈interior D.region∧(Asum D idx X=2*Real.pi∨Asum D idx X=Real.pi)) ∨
   ((X∉interior D.region)∧(Asum D idx X=Real.pi∨∃ k:Fin M,X=P.v (k+1)∧Asum D idx X=P.angle (k+1))):=by
 classical
 have hpi:=Real.pi_pos;have hA:=Asum_pos D idx hvert
 by_cases hint:X∈interior D.region
 · left;refine⟨hint,?_⟩
   obtain⟨F⟩:=extFan_interior D.toRD9 X hvert hint;have hang:=head_angle_sum D idx hidxA F inferInstance;have hAe:Asum D idx X+Real.pi*((Strn D.toRD9 X).card:ℝ)=2*Real.pi:=hang;rcases Nat.lt_or_ge (Strn D.toRD9 X).card 2 with hlt | hge
   · interval_cases hc:(Strn D.toRD9 X).card
     · left;simpa using hAe
     · right;simp at hAe;linarith
   · exfalso;have:(2:ℝ) ≤ (Strn D.toRD9 X).card:=by exact_mod_cast hge
     nlinarith
 · right;refine⟨hint,?_⟩
   rcases point_cases D.toRD9 P hreg hvert with h | ⟨i,t,ht0,ht1,hXt⟩ | ⟨k,hXk⟩
   · exact absurd h hint
   · left;subst hXt;obtain⟨pT,F,hpd,hpe,hqe,hTgt⟩:=fan_open_edge D.toRD9 P hreg i ht0 ht1 hvert;have hpT:pT≠0:=hpd.ne_left;have hang:=head_angle_sum_gen D idx hidxA F
     have hvirt:∑ j:Unit,wd (F.pe j) (F.qe j)=Real.pi:=by
       rw[Fintype.sum_unique];show wd (F.pe ()) (F.qe ())=Real.pi
       rw[hpe,hqe,wd_ext hpT]
     rw[hvirt] at hang;have hAe:Asum D idx ((1 - t)•P.v i+t•P.v (i+1))+Real.pi*((Strn D.toRD9 ((1 - t)•P.v i+t•P.v (i+1))).card:ℝ)=Real.pi:=by unfold Asum;linarith
     rcases Nat.eq_zero_or_pos (Strn D.toRD9 ((1 - t)•P.v i+t•P.v (i+1))).card with h0 | h0
     · rw[h0] at hAe;simpa using hAe
     · exfalso;have:(1:ℝ) ≤ (Strn D.toRD9 ((1 - t)•P.v i+t•P.v (i+1))).card:=by exact_mod_cast h0
       nlinarith
   · right;refine⟨k,hXk,?_⟩
     subst hXk;exact corner_A D P hreg idx hidxA k hvert
end ER9
end
section
open scoped Classical
open EM9 ED9 EG9 ET9 EP9
namespace ER9
variable {N:ℕ}
noncomputable def convPoly3 (a b c:Plane) (h:0 < cross2 (b - a) (c - a)):ConvPoly 3 where
 v:=![a,b,c]
 three_le:=le_refl _
 left:=by
   intro i j hji hji1;unfold cross2 at h ⊢;simp only[PiLp.sub_apply] at h
   fin_cases i<;>fin_cases j<;>simp at hji hji1 ⊢<;>nlinarith[h]
theorem convPoly3_carrier (a b c:Plane) (h:0 < cross2 (b - a) (c - a)):(convPoly3 a b c h).carrier=(triOf a b c h).carrier:=by
 ext y;rw[triOf_carrier];unfold ConvPoly.carrier convPoly3
 simp only[Set.mem_setOf_eq];constructor
 · intro hh;exact⟨by simpa using hh 0,by simpa using hh 1,by simpa using hh 2⟩
 · rintro⟨h1,h2,h3⟩ i
   fin_cases i
   · simpa using h1
   · simpa using h2
   · simpa using h3
theorem convPoly3_angle (a b c:Plane) (h:0 < cross2 (b - a) (c - a)) (i:Fin 3):
   (convPoly3 a b c h).angle i=(triOf a b c h).angleAt i:=by
 unfold ConvPoly.angle Tri.angleAt cornerAngle
 have e:i - 1=i+2:=by fin_cases i<;>decide
 rw[e,EuclideanGeometry.angle_comm];rfl
end ER9
end
section
open scoped Classical
open EM9 ED9 EG9 ET9 EP9
namespace ER9
variable {N M:ℕ} [NeZero M]
theorem irr_coeff {α:ℝ} (hα:¬ ∃ r:ℚ,α=(r:ℝ)*Real.pi) (A B:ℤ) (h:(A:ℝ)*α=(B:ℝ)*(Real.pi/3)):A=0∧B=0:=by
 have hpi:=Real.pi_pos
 by_cases hA:A=0
 · subst hA;refine⟨rfl,?_⟩
   have:(B:ℝ)*(Real.pi/3)=0:=by rw[←h];simp
   rcases mul_eq_zero.mp this with h1 | h1
   · exact_mod_cast h1
   · exfalso;linarith
 · exfalso;apply hα;have hA' : (A:ℝ)≠0:=by exact_mod_cast hA
   refine⟨(B:ℚ)/(3*(A:ℚ)),?_⟩
   push_cast;field_simp;linarith
end ER9
end
section
namespace Erdos634.SssCongruent
open EM9 RealInnerProductSpace
noncomputable def ev (T : Tri) : Fin 2 → Plane := ![T.pts 1 - T.pts 0, T.pts 2 - T.pts 0]
theorem ev_indep (T : Tri) : LinearIndependent ℝ (ev T) := by
 rw [ev, LinearIndependent.pair_iff]
 intro s t hst
 have haff := affineIndependent_iff.mp T.indep Finset.univ ![-s - t, s, t]
 have hw : ∑ i, (![-s - t, s, t] : Fin 3 → ℝ) i = 0 := by
   simp [Fin.sum_univ_three]; ring
 have hp : ∑ i, (![-s - t, s, t] : Fin 3 → ℝ) i • T.pts i = 0 := by
   simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
     Matrix.cons_val_two, Matrix.tail_cons]
   have h : s • (T.pts 1 - T.pts 0) + t • (T.pts 2 - T.pts 0) = 0 := hst
   rw [smul_sub, smul_sub] at h
   rw [sub_smul, neg_smul]
   linear_combination (norm := module) h
 have hz := haff hw hp
 have h1 := hz 1 (Finset.mem_univ _)
 have h2 := hz 2 (Finset.mem_univ _)
 simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons] at h1 h2
 exact ⟨h1, h2⟩
noncomputable def evBasis (T : Tri) : Module.Basis (Fin 2) ℝ Plane :=
 basisOfLinearIndependentOfCardEqFinrank (ev_indep T) (by simp)
@[simp] theorem evBasis_apply (T : Tri) (i : Fin 2) : evBasis T i = ev T i := by
 simp [evBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
theorem inner_ev_eq {T U : Tri} (hd : ∀ i j, dist (T.pts i) (T.pts j) = dist (U.pts i) (U.pts j))
   (i j : Fin 2) : ⟪ev T i, ev T j⟫ = ⟪ev U i, ev U j⟫ := by
 have hnorm : ∀ (V : Tri) (a b : Fin 3), ‖V.pts a - V.pts b‖ = dist (V.pts a) (V.pts b) :=
   fun V a b => (dist_eq_norm _ _).symm
 have key : ∀ (V : Tri) (a b : Fin 2),
     ⟪ev V a, ev V b⟫
       = (dist (V.pts a.succ) (V.pts 0) ^ 2 + dist (V.pts b.succ) (V.pts 0) ^ 2
           - dist (V.pts a.succ) (V.pts b.succ) ^ 2) / 2 := by
   intro V a b
   have hsub : ev V a - ev V b = V.pts a.succ - V.pts b.succ := by
     fin_cases a <;> fin_cases b <;> simp [ev] <;> abel
   have hpol : ⟪ev V a, ev V b⟫ = (‖ev V a‖ ^ 2 + ‖ev V b‖ ^ 2 - ‖ev V a - ev V b‖ ^ 2) / 2 := by
     rw [@norm_sub_sq_real]; ring
   rw [hpol, hsub]
   have hea : ev V a = V.pts a.succ - V.pts 0 := by fin_cases a <;> simp [ev]
   have heb : ev V b = V.pts b.succ - V.pts 0 := by fin_cases b <;> simp [ev]
   rw [hea, heb, hnorm, hnorm, hnorm]
 rw [key T, key U, hd, hd, hd]
noncomputable def evMap (T U : Tri) : Plane →ₗ[ℝ] Plane := (evBasis T).constr ℝ (ev U)
theorem evMap_basis (T U : Tri) (i : Fin 2) : evMap T U (ev T i) = ev U i := by
 rw [evMap, ← evBasis_apply T i, Module.Basis.constr_basis]
theorem expand (T : Tri) (x : Plane) :
   x = (evBasis T).repr x 0 • ev T 0 + (evBasis T).repr x 1 • ev T 1 := by
 conv_lhs => rw [← (evBasis T).sum_repr x]
 rw [Fin.sum_univ_two, evBasis_apply, evBasis_apply]
theorem evMap_expand (T U : Tri) (x : Plane) :
   evMap T U x = (evBasis T).repr x 0 • ev U 0 + (evBasis T).repr x 1 • ev U 1 := by
 conv_lhs => rw [expand T x]
 rw [map_add, map_smul, map_smul, evMap_basis, evMap_basis]
theorem evMap_inner {T U : Tri} (hd : ∀ i j, dist (T.pts i) (T.pts j) = dist (U.pts i) (U.pts j))
   (x y : Plane) : ⟪evMap T U x, evMap T U y⟫ = ⟪x, y⟫ := by
 conv_lhs => rw [evMap_expand, evMap_expand]
 conv_rhs => rw [expand T x, expand T y]
 simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
   ← inner_ev_eq hd]
noncomputable def evEquiv (T U : Tri) : Plane ≃ₗ[ℝ] Plane :=
 (evBasis T).equiv (evBasis U) (Equiv.refl (Fin 2))
theorem evEquiv_eq (T U : Tri) (x : Plane) : evEquiv T U x = evMap T U x := by
 have hb : ∀ i, (evEquiv T U).toLinearMap (evBasis T i) = evMap T U (evBasis T i) := by
   intro i
   show evEquiv T U (evBasis T i) = evMap T U (evBasis T i)
   rw [evEquiv, Module.Basis.equiv_apply]
   simp only [Equiv.refl_apply, evBasis_apply, evMap_basis]
 exact congrFun (congrArg DFunLike.coe ((evBasis T).ext hb)) x
noncomputable def evIso {T U : Tri}
   (hd : ∀ i j, dist (T.pts i) (T.pts j) = dist (U.pts i) (U.pts j)) : Plane ≃ₗᵢ[ℝ] Plane :=
 (evEquiv T U).isometryOfInner (by
   intro x y
   rw [evEquiv_eq, evEquiv_eq]
   exact evMap_inner hd x y)
@[simp] theorem evIso_apply {T U : Tri}
   (hd : ∀ i j, dist (T.pts i) (T.pts j) = dist (U.pts i) (U.pts j)) (x : Plane) :
   evIso hd x = evMap T U x := by
 rw [evIso, LinearEquiv.coe_isometryOfInner, evEquiv_eq]
noncomputable def sssIso {T U : Tri}
   (hd : ∀ i j, dist (T.pts i) (T.pts j) = dist (U.pts i) (U.pts j)) : Plane ≃ᵢ Plane :=
 ((IsometryEquiv.addRight (-T.pts 0)).trans (evIso hd).toIsometryEquiv).trans
   (IsometryEquiv.addRight (U.pts 0))
theorem sssIso_apply {T U : Tri}
   (hd : ∀ i j, dist (T.pts i) (T.pts j) = dist (U.pts i) (U.pts j)) (x : Plane) :
   sssIso hd x = evMap T U (x + -T.pts 0) + U.pts 0 := by
 show evIso hd (x + -T.pts 0) + U.pts 0 = _
 rw [evIso_apply]
theorem congruent_of_dist {T U : Tri}
   (hd : ∀ i j, dist (T.pts i) (T.pts j) = dist (U.pts i) (U.pts j)) : T.Congruent U := by
 refine ⟨sssIso hd, Equiv.refl _, ?_⟩
 have htri : ∀ y : Fin 3, y = 0 ∨ y = 1 ∨ y = 2 := by decide
 intro k
 show sssIso hd (T.pts k) = U.pts k
 rcases htri k with rfl | rfl | rfl
 · rw [sssIso_apply]
   have h0 : T.pts 0 + -T.pts 0 = (0 : Plane) := by abel
   rw [h0, map_zero, zero_add]
 · rw [sssIso_apply]
   have h1 : T.pts 1 + -T.pts 0 = ev T 0 := by simp [ev]; abel
   rw [h1, evMap_basis]
   show U.pts 1 - U.pts 0 + U.pts 0 = U.pts 1
   abel
 · rw [sssIso_apply]
   have h2 : T.pts 2 + -T.pts 0 = ev T 1 := by simp [ev]; abel
   rw [h2, evMap_basis]
   show U.pts 2 - U.pts 0 + U.pts 0 = U.pts 2
   abel
end Erdos634.SssCongruent
end
namespace OMA.E634S
open EM9
abbrev Tr:=Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))
def ofS (s:Tr):Tri:=⟨s.points,s.independent⟩
theorem carrier_ofS (s:Tr):(ofS s).carrier=s.closedInterior:=by simp[Tri.carrier,ofS]
noncomputable def basisOf (s:Tr):AffineBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2)) :=
 ⟨s.points,s.independent,s.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)⟩
theorem basisOf_coe (s:Tr):⇑(basisOf s)=s.points:=rfl
theorem interior_carrier_subset (s:Tr):interior (ofS s).carrier⊆s.interior:=by
 intro x hx;have hx' : x∈interior (convexHull ℝ (Set.range (basisOf s))):=by rw[basisOf_coe];exact hx
 rw[AffineBasis.interior_convexHull] at hx';have hpos:∀ i,0 < (basisOf s).coord i x:=hx';have hsum:∑ i,(basisOf s).coord i x=1:=(basisOf s).sum_coord_apply_eq_one x;have hx_eq:Finset.univ.affineCombination ℝ s.points (fun i=>(basisOf s).coord i x)=x:=by
   have:=(basisOf s).affineCombination_coord_eq_self x
   rwa[basisOf_coe] at this
 rw[←hx_eq,Affine.Simplex.affineCombination_mem_interior_iff hsum];intro i;refine⟨hpos i,?_⟩
 have h0:=hpos 0;have h1:=hpos 1;have h2:=hpos 2;rw[Fin.sum_univ_three] at hsum
 fin_cases i<;>simp<;>linarith
theorem congruent_of_cong {s t:Tr} (h:Congruent s.points t.points):(ofS s).Congruent (ofS t):=by apply Erdos634.SssCongruent.congruent_of_dist;intro i j;have:=h i j;simp only[edist_dist] at this;exact (ENNReal.ofReal_eq_ofReal_iff dist_nonneg dist_nonneg).mp this
noncomputable def mk {p:ℕ} (T:Tr) (Ts:Fin p→ Tr) (hc:∀ i j,Congruent (Ts i).points (Ts j).points) (hd:Pairwise (fun i j=>Disjoint (Ts i).interior (Ts j).interior)) (hu:⋃ i,(Ts i).closedInterior=T.closedInterior) (t:Fin p):CD9 p :=
 { target:=ofS T
   tile:=fun i=>ofS (Ts i)
   covers:=by simp only[carrier_ofS];exact hu
   interiors_disjoint:=fun i j hij =>
     (hd hij).mono (interior_carrier_subset _) (interior_carrier_subset _)
   model:=ofS (Ts t)
   tiles_congruent:=fun i=>congruent_of_cong (hc i t) }
theorem target_angleAt {p:ℕ} (T:Tr) (Ts:Fin p→ Tr) (hc:∀ i j,Congruent (Ts i).points (Ts j).points) (hd:Pairwise (fun i j=>Disjoint (Ts i).interior (Ts j).interior)) (hu:⋃ i,(Ts i).closedInterior=T.closedInterior) (t:Fin p) (k:Fin 3):
   (mk T Ts hc hd hu t).target.angleAt k =
     EuclideanGeometry.angle (T.points (k+1)) (T.points k) (T.points (k+2)):=rfl
theorem model_angleAt {p:ℕ} (T:Tr) (Ts:Fin p→ Tr) (hc:∀ i j,Congruent (Ts i).points (Ts j).points) (hd:Pairwise (fun i j=>Disjoint (Ts i).interior (Ts j).interior)) (hu:⋃ i,(Ts i).closedInterior=T.closedInterior) (t:Fin p) (k:Fin 3):
   (mk T Ts hc hd hu t).model.angleAt k =
     EuclideanGeometry.angle ((Ts t).points (k+1)) ((Ts t).points k) ((Ts t).points (k+2)):=rfl
end OMA.E634S
namespace OMA.E634H
theorem comp_vec {f:Fin 3→ℝ} {σ:Equiv.Perm (Fin 3)} {x y z:ℝ} (h0:f (σ 0)=x) (h1:f (σ 1)=y) (h2:f (σ 2)=z):f ∘ σ=![x,y,z]:=by funext k;fin_cases k<;>simp[h0,h1,h2]
theorem vec_comp {f:Fin 3→ℝ} {σ:Equiv.Perm (Fin 3)} {x y z:ℝ} (h:f ∘ σ=![x,y,z]):
   f (σ 0)=x∧f (σ 1)=y∧f (σ 2)=z :=
 ⟨by simpa using congrFun h 0,by simpa using congrFun h 1,by simpa using congrFun h 2⟩
theorem eq_vec {f:Fin 3→ℝ} {x y z:ℝ} (h0:f 0=x) (h1:f 1=y) (h2:f 2=z):
   f=![x,y,z]:=by
 funext k;fin_cases k<;>simp[h0,h1,h2]
end OMA.E634H
namespace OMA.E634S
open EM9
def toS (t:Tri):Tr:=⟨t.pts,t.indep⟩
theorem toS_ci (t:Tri):(toS t).closedInterior=t.carrier:=(carrier_ofS (toS t)).symm
noncomputable def mkM {p:ℕ} (T M:Tr) (Ts:Fin p→ Tr) (hc:∀ i,∃(f:EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)) (σ:Equiv.Perm (Fin 3)),∀ k,f ((Ts i).points k)=M.points (σ k)) (hd:Pairwise (fun i j=>Disjoint (interior (Ts i).closedInterior) (interior (Ts j).closedInterior))) (hu:⋃ i,(Ts i).closedInterior=T.closedInterior):CD9 p :=
 { target:=ofS T
   tile:=fun i=>ofS (Ts i)
   covers:=by simp only[carrier_ofS];exact hu
   interiors_disjoint:=fun i j hij=>by simpa only[carrier_ofS] using hd hij
   model:=ofS M
   tiles_congruent:=hc }
theorem toS_hc {N:ℕ} (D:CD9 N):∀ i,∃(f:EuclideanSpace ℝ (Fin 2) ≃ᵢ
   EuclideanSpace ℝ (Fin 2)) (σ:Equiv.Perm (Fin 3)),∀ k,f ((toS (D.tile i)).points k)=(toS D.model).points (σ k):=D.tiles_congruent
theorem toS_hd {N:ℕ} (D:CD9 N):Pairwise (fun i j =>
   Disjoint (interior (toS (D.tile i)).closedInterior) (interior (toS (D.tile j)).closedInterior)) :=
 fun i j hij=>by simpa only[toS_ci] using D.interiors_disjoint hij
theorem toS_hu {N:ℕ} (D:CD9 N):
   ⋃ i,(toS (D.tile i)).closedInterior=(toS D.target).closedInterior:=by
 simp only[toS_ci];exact D.covers
end OMA.E634S
namespace OMA.HalfFan
open scoped Classical
open EM9 ED9 EG9
 ET9 ER9 EP9
theorem dod9 (M:Tri) {u v w:Fin 3} (huv:u≠v) (huw:u≠w) (hvw:v≠w):
   dist (M.pts u) (M.pts v)=M.oppLen w:=by
 fin_cases u<;>fin_cases v<;>fin_cases w <;>
   simp[Tri.oppLen] at huv huw hvw ⊢<;>exact dist_comm _ _
theorem open_edge_not_interior_and_Asum {N M:ℕ} [NeZero M] (D:CRD9 N) [HasFansC D.toRD9] (P:ConvPoly M) (hreg:D.region=P.carrier) (idx:Fin N→ Equiv.Perm (Fin 3)) (hidxA:∀ i v,D.model.angleAt (idx i v)=(D.tile i).angleAt v) (i:Fin M) {t:ℝ} (ht0:0 < t) (ht1:t < 1) (hvert:∃ j k,(D.tile j).pts k=(1 - t)•P.v i+t•P.v (i+1)):
   ((1 - t)•P.v i+t•P.v (i+1))∉interior D.region∧Asum D idx ((1 - t)•P.v i+t•P.v (i+1))=Real.pi:=by
 set X:=(1 - t)•P.v i+t•P.v (i+1);have hnotint:X∉interior D.region:=by
   rw[hreg];intro hint;obtain⟨ε,hε,hball⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint);set e:=P.e i;have he0:e≠0:=P.e_ne_zero P.three_le i
   let n:Plane:=!₂[e 1,-e 0]
   have hn_pos:0 < ‖n‖:=norm_pos_iff.mpr fun h=>he0 (by
     ext k;fin_cases k
     · have:=congrArg (fun v:Plane=>v 1) h;simp[n] at this;exact this
     · have:=congrArg (fun v:Plane=>v 0) h;simp[n] at this;exact this)
   let y:=X+(ε/(2*‖n‖))•n
   have hyball:y∈Metric.ball X ε:=by
     rw[Metric.mem_ball,dist_eq_norm];simp only[y,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (by positivity:0 ≤ ε/(2*‖n‖))]
     have hmul:ε/(2*‖n‖)*‖n‖=ε/2:=by field_simp
     linarith
   have hyP:0 ≤ P.c i y:=hball hyball i;have hcy:P.c i y=(ε/(2*‖n‖))*cross2 e n:=by
     unfold ConvPoly.c
     have:y - P.v i=t•e+(ε/(2*‖n‖))•n:=by simp only[y,X,e,ConvPoly.e];module
     rw[this,cross2_add_right,cross2_smul_right,cross2_self,mul_zero,zero_add,cross2_smul_right]
   have hcross:cross2 e n < 0:=by
     unfold cross2;simp only[n,Matrix.cons_val_zero,Matrix.cons_val_one];have:e 0^2+e 1^2 > 0:=by
       by_contra hle;push Not at hle
       exact he0 (by ext k;fin_cases k<;>simp<;>nlinarith[sq_nonneg (e 0),sq_nonneg (e 1)])
     nlinarith
   rw[hcy] at hyP;linarith[mul_neg_of_pos_of_neg (by positivity:0 < ε/(2*‖n‖)) hcross]
 refine⟨hnotint,?_⟩
 rcases vertex_A D P hreg idx hidxA hvert with ⟨hi,-⟩ | ⟨-,hπ | ⟨k,hXk,-⟩⟩
 · exact absurd hi hnotint
 · exact hπ
 · exfalso
   by_cases hki:k+1=i
   · rw[hki] at hXk
     have:t•P.e i=0:=by
       have:X - P.v i=t•P.e i:=by simp only[X,ConvPoly.e];module
       rw[←this,hXk,sub_self]
     exact absurd ((smul_eq_zero.mp this).resolve_left ht0.ne') (P.e_ne_zero P.three_le i)
   · by_cases hki2:k+1=i+1
     · rw[hki2] at hXk
       have:(1 - t)•P.e i=0:=by
         have:P.v (i+1) - X=(1 - t)•P.e i:=by simp only[X,ConvPoly.e];module
         rw[←this,hXk,sub_self]
       exact absurd ((smul_eq_zero.mp this).resolve_left (by linarith)) (P.e_ne_zero P.three_le i)
     · have:=P.c_vertex_pos (j:=i) (m:=k+1) hki hki2;rw[←hXk] at this
       have h0:P.c i X=0:=by
         unfold ConvPoly.c
         have:X - P.v i=t•P.e i:=by simp only[X,ConvPoly.e];module
         rw[this,cross2_smul_right,cross2_self,mul_zero]
       linarith
theorem side_walkT {N M:ℕ} [NeZero M] (D:RD9 N) [HasFansC D] (P:ConvPoly M) (hreg:D.region=P.carrier) (i:Fin M):
   ∃ L,WalkT D (toV2 (P.e i)) (P.v i) (P.v (i+1)) L∧L≠[]:=by
 have hVi:∃ j k,(D.tile j).pts k=P.v i:=poly_vertex_is_tile_vertex D P hreg i;set d:=toV2 (P.e i);have hd:d≠0:=toV2_ne_zero (P.e_ne_zero P.three_le i);obtain⟨Y,L,W,hno⟩:=exists_maxwalkT D hd hVi;obtain⟨T,-,hTY,-⟩:=walkT_progress W;have hYvert:∃ j k,(D.tile j).pts k=Y:=by
   cases W with
   | nil _=>exact hVi
   | cons hS W' =>
     obtain⟨j,U,-,hSl⟩:=walkT_last (WalkT.cons hS W') (by simp)
     obtain⟨-,f,-,-,hf,-⟩:=id hSl;exact⟨j,f,hf⟩
 obtain⟨t,ht,hYt⟩:=vertex_on_edge D P hreg i hYvert (by rw[hTY];unfold crs;ring)
 have hneq0:t≠0:=by
   rintro rfl;have hYeq:Y=P.v i:=by simpa using hYt
   subst hYeq;have hi1:(i - 1)+1=i:=(ConvPoly.fin_facts P.three_le i).2.2.2.2.1
   obtain⟨pT,qT,F,hpTd,-,hcr,h1,h2,h3,h4,-⟩:=fan_vertex_poly D P hreg (i - 1) (by rw[hi1];exact hVi)
   have hVeq:P.v ((i - 1)+1)=P.v i:=by rw[hi1]
   have hpTd' : Par pT d:=by rw[hi1] at hpTd;exact hpTd
   obtain⟨j0,-,hej0⟩:=F.hsurj (Sum.inr true);have hP0:=F.hP j0;rw[hej0] at hP0;simp only[Sum.elim_inr,h2] at hP0;rcases hn:F.e (j0+1) with x | b
   · rw[hn] at hP0;simp only[Sum.elim_inl] at hP0
     have hcorx:0 < crs (F.p x) (F.q x):=by
       rcases F.hspec x with ⟨k,hk,-⟩ | ⟨-,-,-,-,hq,-⟩
       · exact crs_pos_of_corner (F.hok x) (F.hspec x) ⟨k,hk⟩
       · exfalso;have hsumT:=corner_tile_sum D F hcr h1 h2 h3 h4;have hwx:wd (F.p x) (F.q x)=Real.pi:=by rw[hq];exact wd_straight (F.hok x).ne_p
         have hle:wd (F.p x) (F.q x) ≤ ∑ y:AtV D (P.v ((i - 1)+1)),wd (F.p y) (F.q y) :=
           Finset.single_le_sum (fun y _=>(wd_pos (F.hok y)).le) (Finset.mem_univ x)
         linarith[wd_lt_pi_of_crs_pos hcr]
     obtain⟨k0,hk0⟩:=F.corner_of_crs x hcorx;obtain⟨kx,flx,hkx,hpx', hqx'⟩:=scd9 (F.hspec x) ⟨k0,hk0⟩;have hSt:=triStep_of_start kx flx hkx hpx' hqx' hcorx (hP0.trans hpTd')
     generalize x.1=jx at hSt
     rw[hVeq] at hSt;exact hno jx _ hSt
   · rw[hn] at hP0;simp only[Sum.elim_inr] at hP0
     cases b
     · rw[h3] at hP0;have:=hP0.1;unfold crs at this hcr;linarith
     · rw[h1] at hP0;have:=hP0.1;unfold crs at this hcr;linarith
 have hneq_open:¬ (0 < t∧t < 1):=by
   rintro⟨ht0,ht1⟩
   have hYvert' : ∃ j k,(D.tile j).pts k=(1 - t)•P.v i+t•P.v (i+1):=by rw[←hYt];exact hYvert
   obtain⟨pT,F,hpTd,hpe,hqe,-⟩:=fan_open_edge D P hreg i ht0 ht1 hYvert';obtain⟨j0,-,hej0⟩:=F.hsurj (Sum.inr ());have hP0:=F.hP j0;rw[hej0] at hP0;simp only[Sum.elim_inr,hqe] at hP0;rcases hn:F.e (j0+1) with x | u
   · rw[hn] at hP0;simp only[Sum.elim_inl] at hP0
     have hcorx:0 < crs (F.p x) (F.q x):=by
       rcases F.hspec x with ⟨k,hk,-⟩ | ⟨-,-,-,-,hq,-⟩
       · exact crs_pos_of_corner (F.hok x) (F.hspec x) ⟨k,hk⟩
       · exfalso;have hwx:wd (F.p x) (F.q x)=Real.pi:=by rw[hq];exact wd_straight (F.hok x).ne_p
         have hsum:=F.hsum;have hv:∑ u:Unit,wd (F.pe u) (F.qe u)=Real.pi:=by rw[Fintype.sum_unique,hpe,hqe,wd_ext hpTd.ne_left]
         rw[hv] at hsum;obtain⟨j', k', hjk'⟩:=hYvert';set y:AtV D ((1 - t)•P.v i+t•P.v (i+1)):=⟨j', vertex_mem hjk'⟩;have hxy:x≠y:=by
           intro heq;have hxk' : (D.tile x.1).pts k' = (1 - t)•P.v i+t•P.v (i+1):=by rw[congrArg Subtype.val heq];exact hjk'
           have:=crs_pos_of_corner (F.hok x) (F.hspec x) ⟨k', hxk'⟩;rw[hq,crs_straight] at this;linarith
         have hle:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({x,y}))
           (fun z _ _=>(wd_pos (F.hok z)).le)
         rw[Finset.sum_pair hxy,hwx] at hle;linarith[wd_pos (F.hok y)]
     obtain⟨k0,hk0⟩:=F.corner_of_crs x hcorx;obtain⟨kx,flx,hkx,hpx', hqx'⟩:=scd9 (F.hspec x) ⟨k0,hk0⟩;have hSt:=triStep_of_start kx flx hkx hpx' hqx' hcorx (hP0.trans hpTd)
     generalize x.1=jx at hSt
     rw[←hYt] at hSt;exact hno jx _ hSt
   · cases u;rw[hn] at hP0;simp only[Sum.elim_inr,hpe] at hP0
     exact par_not_neg (par_refl hpTd.ne_left) (by simpa[neg2] using hP0.symm)
 have ht1:t=1:=by
   by_contra hne
   exact hneq_open ⟨lt_of_le_of_ne ht.1 (Ne.symm hneq0),lt_of_le_of_ne ht.2 hne⟩
 have hY1:Y=P.v (i+1):=by rw[hYt,ht1];simp
 subst hY1;refine⟨L,W,?_⟩
 rintro rfl
 have hnil_eq:∀ {A B:Plane},WalkT D d A B []→ A=B:=fun h=>by cases h;rfl
 exact P.e_ne_zero P.three_le i (sub_eq_zero.mpr (hnil_eq W).symm)
theorem walkT_mid_param {N M:ℕ} [NeZero M] {D:RD9 N} (P:ConvPoly M) (i:Fin M) {j1 j2:Fin N} {A B B2:Plane} {L3:List (Fin N×Plane×Plane)} {s:ℝ} (hs0:0 ≤ s) (hAs:A=(1 - s)•P.v i+s•P.v (i+1)) (hS1:TriStep (D.tile j1) (toV2 (P.e i)) A B) (hS2:TriStep (D.tile j2) (toV2 (P.e i)) B B2) (W3:WalkT D (toV2 (P.e i)) B2 (P.v (i+1)) L3):
   ∃ t:ℝ,0 < t∧t < 1∧B=(1 - t)•P.v i+t•P.v (i+1):=by
 obtain⟨-,-,-,-,-,-,-,-,hpar1,-⟩:=id hS1;obtain⟨c1,hc1,hcw1⟩:=hpar1.smul;obtain⟨-,-,-,-,-,-,-,-,hpar2,-⟩:=id hS2;obtain⟨c2,hc2,hcw2⟩:=hpar2.smul;obtain⟨T3,hT30,hT3e,-⟩:=walkT_progress W3;have hBA:B - A=c1•P.e i:=by
   ext k;fin_cases k
   · have:=congrArg Prod.fst hcw1;simpa[toV2] using this
   · have:=congrArg Prod.snd hcw1;simpa[toV2] using this
 have hB2B:B2 - B=c2•P.e i:=by
   ext k;fin_cases k
   · have:=congrArg Prod.fst hcw2;simpa[toV2] using this
   · have:=congrArg Prod.snd hcw2;simpa[toV2] using this
 have hCB2:P.v (i+1) - B2=T3•P.e i:=by
   ext k;fin_cases k
   · have:=congrArg Prod.fst hT3e;simpa[toV2] using this
   · have:=congrArg Prod.snd hT3e;simpa[toV2] using this
 have hB:B=(1 - (s+c1))•P.v i+(s+c1)•P.v (i+1):=by
   have:B=A+c1•P.e i:=by rw[←hBA];abel
   rw[this,hAs];unfold ConvPoly.e;module
 have hsum1:s+c1+c2+T3=1:=by
   have h1:P.v (i+1) - B=(1 - (s+c1))•P.e i:=by rw[hB];unfold ConvPoly.e;module
   have h2:P.v (i+1) - B=(c2+T3)•P.e i:=by rw[add_smul,←hB2B,←hCB2];abel
   have h3:(1 - (s+c1) - (c2+T3))•P.e i=0:=by rw[sub_smul,←h1,←h2,sub_self]
   have:=(smul_eq_zero.mp h3).resolve_right (P.e_ne_zero P.three_le i);linarith
 exact⟨s+c1,by linarith,by linarith,hB⟩
theorem side_pigeonhole_obtuse {N M:ℕ} [NeZero M] (D:CRD9 N) [HasFansC D.toRD9] (P:ConvPoly M) (hreg:D.region=P.carrier) (idx:Fin N→ Equiv.Perm (Fin 3)) (hidxA:∀ i v,D.model.angleAt (idx i v)=(D.tile i).angleAt v) {l0:Fin 3} (hobt:Real.pi/2 < D.model.angleAt l0) (i:Fin M) (hc_start:cnt D idx (P.v i) l0=0) (hc_end:cnt D idx (P.v (i+1)) l0=0) {L:List (Fin N×Plane×Plane)} (W:WalkT D.toRD9 (toV2 (P.e i)) (P.v i) (P.v (i+1)) L) (hLne:L≠[]) (hhas0:∀ e∈L,(∃ k,(D.tile e.1).pts k=e.2.1∧idx e.1 k=l0)∨(∃ k,(D.tile e.1).pts k=e.2.2∧idx e.1 k=l0)):False:=by
 have hstep_ne:∀ {j1 j2:Fin N} {A B C:Plane},TriStep (D.tile j1) (toV2 (P.e i)) A B→ TriStep (D.tile j2) (toV2 (P.e i)) B C→ j1≠j2:=by
   intro j1 j2 A B C hS1 hS2 heq;subst heq;obtain⟨k1,f1,g1,hk1,hf1,hfk1,hgk1,hgf1,hpar1,hleft1⟩:=id hS1;obtain⟨k2,f2,-,hk2,hf2,hfk2,-,-,hpar2,-⟩:=id hS2;have hf1k2:f1=k2:=(D.tile j1).indep.injective (hf1.trans hk2.symm);subst hf1k2;obtain⟨c1,hc1,h1⟩:=hpar1.smul;obtain⟨c2,hc2,h2⟩:=hpar2.smul;have hfk:f2=k1∨f2=g1:=by
     have aux:∀ a b c d:Fin 3,a≠b→ c≠b→ c≠a→ d≠a→ d=b∨d=c:=by decide
     exact aux f1 k1 g1 f2 hfk1 hgk1 hgf1 hfk2
   rcases hfk with hf2k1 | hf2g1
   · have hAC:C=A:=by rw[←hf2,hf2k1,hk1]
     rw[hAC] at h2;have h1x:=congrArg Prod.fst h1;have h1y:=congrArg Prod.snd h1;have h2x:=congrArg Prod.fst h2;have h2y:=congrArg Prod.snd h2;simp only[toV2,PiLp.sub_apply] at h1x h1y h2x h2y;have hx0:(c1+c2)*(P.e i 0)=0:=by linarith
     have hy0:(c1+c2)*(P.e i 1)=0:=by linarith
     have hd0:=toV2_ne_zero (P.e_ne_zero P.three_le i);exact hd0 (Prod.ext ((mul_eq_zero.mp hx0).resolve_left (by linarith))
                         ((mul_eq_zero.mp hy0).resolve_left (by linarith)))
   · have hCg:C=(D.tile j1).pts g1:=by rw[←hf2,hf2g1]
     rw[hCg] at h2;have h1x:=congrArg Prod.fst h1;have h1y:=congrArg Prod.snd h1;have h2x:=congrArg Prod.fst h2;have h2y:=congrArg Prod.snd h2;simp only[toV2,PiLp.sub_apply] at h1x h1y h2x h2y;unfold crs toV2 at hleft1;simp only[PiLp.sub_apply] at hleft1;have hg0:(D.tile j1).pts g1 0 - A 0=(c1+c2)*(P.e i 0):=by linarith
     have hg1' : (D.tile j1).pts g1 1 - A 1=(c1+c2)*(P.e i 1):=by linarith
     rw[hg0,hg1'] at hleft1;nlinarith
 have hpush:∀ {X Z:Plane} {L' : List (Fin N×Plane×Plane)} (s:ℝ),0 ≤ s→ X=(1 - s)•P.v i+s•P.v (i+1)→ Z=P.v (i+1)→ WalkT D.toRD9 (toV2 (P.e i)) X Z L' → L' ≠ []→(∀ e∈L', (∃ k,(D.tile e.1).pts k=e.2.1∧idx e.1 k=l0)∨(∃ k,(D.tile e.1).pts k=e.2.2∧idx e.1 k=l0))→(∀ j k,(∃ e∈L', e.1=j∧e.2.1=X)→(D.tile j).pts k=X→ idx j k≠l0)→ False:=by
   intro X Z L' s hs0 hXs hZ W' hne h0 hnoleft
   induction W' generalizing s with
   | nil _=>exact hne rfl
   | @cons j1 A B C L'' hS1 W'' ih =>
     subst hZ;have hA_no:¬ (∃ k,(D.tile j1).pts k=A∧idx j1 k=l0):=by
       rintro⟨k,hk,hidx0⟩
       exact hnoleft j1 k ⟨(j1,A,B),List.mem_cons_self ..,rfl,rfl⟩ hk hidx0
     obtain⟨k1,hk1,hidx1⟩:=(h0 (j1,A,B) (List.mem_cons_self ..)).resolve_left hA_no
     cases W'' with
     | nil _ =>
       have hge:1 ≤ cnt D idx (P.v (i+1)) l0:=by unfold cnt;exact Finset.card_pos.mpr ⟨(j1,k1),by simp[hk1,hidx1]⟩
       omega
     | @cons j2 _ B2 _ L3 hS2 W3 =>
       obtain⟨t,ht0,ht1,hB⟩:=walkT_mid_param P i hs0 hXs hS1 hS2 W3;have hBv:∃ j k,(D.tile j).pts k=(1 - t)•P.v i+t•P.v (i+1):=by rw[←hB];exact⟨j1,k1,hk1⟩
       have hAsB:Asum D idx B=Real.pi:=by rw[hB];exact (open_edge_not_interior_and_Asum D P hreg idx hidxA i ht0 ht1 hBv).2
       have hcntB:cnt D idx B l0 ≤ 1:=by
         by_contra hgt;push Not at hgt
         have hge2:(2:ℝ) ≤ cnt D idx B l0:=by exact_mod_cast hgt
         have hle:(cnt D idx B l0:ℝ)*D.model.angleAt l0 ≤ Asum D idx B:=by unfold Asum;exact Finset.single_le_sum (fun l _=>mul_nonneg (Nat.cast_nonneg _) (model_angle_pos' D l).le) (Finset.mem_univ l0)
         rw[hAsB] at hle;nlinarith[Real.pi_pos]
       refine ih t ht0.le hB rfl (by simp) (fun e he=>h0 e (List.mem_cons_of_mem _ he)) ?_
       intro j k ⟨e,he,hje,heB⟩ hjk hidx0;have hjne:j≠j1:=by have hSe:=wms9 (WalkT.cons hS2 W3) e he;rw[hje,heB] at hSe;exact (hstep_ne hS1 hSe).symm
       have hpair:({(j1,k1),(j,k)}:Finset (Fin N×Fin 3)) ⊆
           Finset.univ.filter (fun p:Fin N×Fin 3=>(D.tile p.1).pts p.2=B∧idx p.1 p.2=l0):=by
         intro p hp;simp only[Finset.mem_insert,Finset.mem_singleton] at hp;rcases hp with rfl | rfl<;>simp[hk1,hidx1,hjk,hidx0]
       have h2:=Finset.card_le_card hpair;rw[Finset.card_pair (fun h=>hjne (congrArg Prod.fst h).symm)] at h2;change 2 ≤ cnt D idx B l0 at h2;omega
 refine hpush 0 le_rfl (by simp) rfl W hLne hhas0 ?_
 intro j k _ hjk hidx0;have hge:1 ≤ cnt D idx (P.v i) l0:=by unfold cnt;exact Finset.card_pos.mpr ⟨(j,k),by simp[hjk,hidx0]⟩
 omega
theorem exists_convpoly_of_tri_pts (T:Tri):
   ∃ P:ConvPoly 3,P.carrier=T.carrier∧∃ τ:Equiv.Perm (Fin 3),(∀ i,P.angle i=T.angleAt (τ i))∧(∀ i,P.v i=T.pts (τ i)):=by
 have hdet:T.det=cross2 (T.pts 1 - T.pts 0) (T.pts 2 - T.pts 0):=rfl;rcases T.det_pos_or_neg with hpos | hneg
 · have h:0 < cross2 (T.pts 1 - T.pts 0) (T.pts 2 - T.pts 0):=by rw[←hdet];exact hpos
   refine⟨convPoly3 (T.pts 0) (T.pts 1) (T.pts 2) h,?_,1,fun i=>?_,fun i=>?_⟩
   · rw[convPoly3_carrier]
     show convexHull ℝ (Set.range ![T.pts 0,T.pts 1,T.pts 2])=convexHull ℝ (Set.range T.pts)
     have:(![T.pts 0,T.pts 1,T.pts 2]:Fin 3→ Plane)=T.pts:=by funext k;fin_cases k<;>rfl
     rw[this]
   · rw[convPoly3_angle];fin_cases i<;>rfl
   · fin_cases i<;>rfl
 · have h:0 < cross2 (T.pts 2 - T.pts 0) (T.pts 1 - T.pts 0):=by
     have:cross2 (T.pts 2 - T.pts 0) (T.pts 1 - T.pts 0)=- T.det:=by rw[hdet];unfold cross2;ring
     rw[this];linarith
   refine⟨convPoly3 (T.pts 0) (T.pts 2) (T.pts 1) h,?_,Equiv.swap 1 2,fun i=>?_,fun i=>?_⟩
   · rw[convPoly3_carrier]
     show convexHull ℝ (Set.range ![T.pts 0,T.pts 2,T.pts 1])=convexHull ℝ (Set.range T.pts)
     congr 1;ext x;simp only[Set.mem_range];constructor
     · rintro⟨k,rfl⟩;fin_cases k;exact⟨0,rfl⟩;exact⟨2,rfl⟩;exact⟨1,rfl⟩
     · rintro⟨k,rfl⟩;fin_cases k;exact⟨0,rfl⟩;exact⟨2,rfl⟩;exact⟨1,rfl⟩
   · rw[convPoly3_angle]
     fin_cases i
     · show cornerAngle _ _ _ = cornerAngle _ _ _
       simp[triOf,cornerAngle];rw[EuclideanGeometry.angle_comm];rfl
     · show cornerAngle _ _ _ = cornerAngle _ _ _;simp[triOf,cornerAngle];rw[EuclideanGeometry.angle_comm]
     · show cornerAngle _ _ _ = cornerAngle _ _ _;simp[triOf,cornerAngle];rw[EuclideanGeometry.angle_comm]
   · fin_cases i<;>rfl
end OMA.HalfFan
section
open scoped ENNReal
namespace EM9
open MeasureTheory Set
namespace Tri
theorem volume_pos (T:Tri):0 < volume T.carrier :=
 (isOpen_interior.measure_pos volume T.interior_nonempty).trans_le
   (measure_mono interior_subset)
end Tri
namespace Dissection
variable {N:ℕ}
theorem aedisjoint (D:Dissection N) {i j:Fin N} (hij:i≠j):
   AEDisjoint volume (D.tile i).carrier (D.tile j).carrier:=by
 have hsub:(D.tile i).carrier∩(D.tile j).carrier ⊆
     frontier (D.tile i).carrier∪frontier (D.tile j).carrier:=by
   rintro x ⟨hxi,hxj⟩
   by_cases h1:x∈interior (D.tile i).carrier
   · by_cases h2:x∈interior (D.tile j).carrier
     · exfalso;have hd:Disjoint (interior (D.tile i).carrier) (interior (D.tile j).carrier) :=
         D.interiors_disjoint hij
       exact Set.disjoint_left.mp hd h1 h2
     · exact Or.inr ⟨subset_closure hxj,h2⟩
   · exact Or.inl ⟨subset_closure hxi,h1⟩
 refine measure_mono_null hsub ?_
 exact measure_union_null (D.tile i).volume_frontier (D.tile j).volume_frontier
theorem volume_target (D:Dissection N):
   volume D.target.carrier=∑ i,volume (D.tile i).carrier:=by
 have h:=measure_biUnion_finset₀ (μ:=volume)
   (s:=(Finset.univ:Finset (Fin N))) (f:=fun i=>(D.tile i).carrier)
   (fun _ _ _ _ hij=>D.aedisjoint hij)
   (fun i _=>(D.tile i).nullMeasurableSet)
 have hU:(⋃ i∈(Finset.univ:Finset (Fin N)),(D.tile i).carrier)=D.target.carrier:=by rw[←D.covers];simp
 rw[hU] at h;exact h
theorem volume_target_of_congruent (D:Dissection N) (v:ℝ≥0∞) (hv:∀ i,volume (D.tile i).carrier=v):
   volume D.target.carrier=(N:ℝ≥0∞)*v:=by
 rw[D.volume_target];simp[hv]
end Dissection
def HasEdgeChains {N:ℕ} (D:Dissection N) (edgeOf:Fin N→ Fin 3→ Set Plane):Prop :=
 ∀ i:Fin 3,∃(part:Finset (Fin N×Fin 3)),(⋃ e∈part,edgeOf e.1 e.2)=segment ℝ (D.target.pts i) (D.target.pts (i+1))
end EM9
end
section
namespace EM9
open MeasureTheory Set
noncomputable def rotVec (f:Plane →ₗ[ℝ] ℝ):Plane :=
 EuclideanSpace.single (0:Fin 2) (f (EuclideanSpace.single (1:Fin 2) (1:ℝ)))
   + EuclideanSpace.single (1:Fin 2) (-(f (EuclideanSpace.single (0:Fin 2) (1:ℝ))))
end EM9
end
section
open scoped Classical
namespace EM9
theorem Tri.angleAt_sum (T:Tri):T.angleAt 0+T.angleAt 1+T.angleAt 2=Real.pi:=by
 have h:=cornerAngle_sum T;unfold Tri.angleAt;simp only[show (0:Fin 3)+1=1 from rfl,show (0:Fin 3)+2=2 from rfl,show (1:Fin 3)+1=2 from rfl,show (1:Fin 3)+2=0 from rfl,show (2:Fin 3)+1=0 from rfl,show (2:Fin 3)+2=1 from rfl]
 exact h
end EM9
end
section
namespace EM9
theorem Tri.angleAt_pos' (T:Tri) (j:Fin 3):0 < T.angleAt j:=Erdos634.MarchFlank.cornerAngle_pos T j
end EM9
end
section
namespace Erdos634.CongruentArea
open EM9 MeasureTheory
open scoped ENNReal
theorem measurePreserving_isometryEquiv (f:Plane ≃ᵢ Plane):
   MeasurePreserving f volume volume:=by
 have hdecomp:(f:Plane→ Plane)=(fun y=>y+f 0) ∘ (f.toRealLinearIsometryEquiv):=by
   funext x
   simp
 have hlin:MeasurePreserving (f.toRealLinearIsometryEquiv) volume volume :=
   LinearIsometryEquiv.measurePreserving _
 have htr:MeasurePreserving (fun y:Plane=>y+f 0) volume volume :=
   measurePreserving_add_right volume (f 0)
 rw[show (f:Plane→ Plane)=(fun y=>y+f 0) ∘ (f.toRealLinearIsometryEquiv) from hdecomp]
 exact htr.comp hlin
theorem volume_image_isometryEquiv (f:Plane ≃ᵢ Plane) (s:Set Plane) (hs:NullMeasurableSet s volume):
   volume (f '' s)=volume s:=by
 have himg:f '' s=(f.symm) ⁻¹' s:=by
   ext y;constructor
   · rintro⟨x,hx,rfl⟩;simpa using hx
   · intro hy;exact⟨f.symm y,hy,by simp⟩
 rw[himg];exact (measurePreserving_isometryEquiv f.symm).measure_preimage hs
theorem image_carrier_of_congruent {T U:Tri} {f:Plane ≃ᵢ Plane} {σ:Equiv.Perm (Fin 3)} (hf:∀ k,f (T.pts k)=U.pts (σ k)):
   f '' T.carrier=U.carrier:=by
 have hpts:f '' (Set.range T.pts)=Set.range U.pts:=by
   ext y;constructor
   · rintro⟨x,⟨k,rfl⟩,rfl⟩
     exact⟨σ k,(hf k).symm⟩
   · rintro⟨j,rfl⟩
     refine⟨T.pts (σ.symm j),⟨σ.symm j,rfl⟩,?_⟩
     rw[hf (σ.symm j),Equiv.apply_symm_apply]
 have haff:⇑f.toRealAffineIsometryEquiv.toAffineMap=⇑f:=rfl;rw[EM9.Tri.carrier,EM9.Tri.carrier,←hpts,←haff,AffineMap.image_convexHull]
theorem volume_congruent {T U:Tri} (h:T.Congruent U):
   volume T.carrier=volume U.carrier:=by
 obtain⟨f,σ,hf⟩:=h;rw[←image_carrier_of_congruent hf,volume_image_isometryEquiv f _ T.nullMeasurableSet]
theorem congruentDissection_volume_target {N:ℕ} (D:CD9 N):
   volume D.target.carrier=(N:ℝ≥0∞)*volume D.model.carrier :=
 D.toDissection.volume_target_of_congruent (volume D.model.carrier)
   (fun i=>volume_congruent (D.tiles_congruent i))
end Erdos634.CongruentArea
end
section
namespace Erdos634.AreaDet
open EM9 MeasureTheory
noncomputable def pb:Module.Basis (Fin 2) ℝ Plane:=(EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
noncomputable def edgeMap (T:Tri):Plane →ₗ[ℝ] Plane :=
 pb.constr ℝ (fun i:Fin 2=>T.pts i.succ - T.pts 0)
noncomputable def detTri (T:Tri):ℝ:=LinearMap.det (edgeMap T)
noncomputable def stdCarrier:Set Plane :=
 convexHull ℝ (Set.range ![(0:Plane),pb 0,pb 1])
noncomputable def placeMap (T:Tri):Plane →ᵃ[ℝ] Plane :=
 (AffineEquiv.constVAdd ℝ Plane (T.pts 0)).toAffineMap.comp (edgeMap T).toAffineMap
theorem placeMap_apply (T:Tri) (x:Plane):placeMap T x=T.pts 0+edgeMap T x:=by rfl
theorem edgeMap_basis (T:Tri) (i:Fin 2):edgeMap T (pb i)=T.pts i.succ - T.pts 0:=by simp[edgeMap,Module.Basis.constr_basis]
theorem placeMap_range (T:Tri):
   (placeMap T) '' (Set.range ![(0:Plane),pb 0,pb 1])=Set.range T.pts:=by
 have htri:∀ y:Fin 3,y=0∨y=1∨y=2:=by decide
 have hv:∀ i:Fin 3,placeMap T (![(0:Plane),pb 0,pb 1] i)=T.pts i:=by
   intro i;rcases htri i with rfl | rfl | rfl
   · show placeMap T 0=T.pts 0
     simp[placeMap_apply]
   · show placeMap T (pb 0)=T.pts 1
     rw[placeMap_apply,edgeMap_basis];show T.pts 0+(T.pts 1 - T.pts 0)=T.pts 1
     abel
   · show placeMap T (pb 1)=T.pts 2
     rw[placeMap_apply,edgeMap_basis];show T.pts 0+(T.pts 2 - T.pts 0)=T.pts 2
     abel
 rw[←Set.range_comp];exact congrArg Set.range (funext hv)
theorem placeMap_stdCarrier (T:Tri):(placeMap T) '' stdCarrier=T.carrier:=by rw[stdCarrier,AffineMap.image_convexHull,placeMap_range,EM9.Tri.carrier]
theorem volume_eq_det_mul (T:Tri):
   volume T.carrier=ENNReal.ofReal |detTri T| * volume stdCarrier:=by
 rw[←placeMap_stdCarrier T];have hcomp:(placeMap T) '' stdCarrier
     = (fun h=>T.pts 0+h) '' (edgeMap T '' stdCarrier):=by
   rw[←Set.image_comp];exact congrArg (· '' stdCarrier) (funext fun x=>placeMap_apply T x)
 have hpre:(fun h:Plane=>T.pts 0+h) '' (edgeMap T '' stdCarrier)
     = (fun h:Plane=>(-T.pts 0)+h) ⁻¹' (edgeMap T '' stdCarrier):=by
   ext y;constructor
   · rintro⟨x,hx,rfl⟩;simpa using hx
   · intro hy;exact⟨(-T.pts 0)+y,hy,by abel⟩
 rw[hcomp,hpre,measure_preimage_add,Measure.addHaar_image_linearMap];rfl
theorem pb_repr (v:Plane) (i:Fin 2):pb.repr v i=v i:=by simp[pb]
theorem detTri_eq (T:Tri):
   detTri T=(T.pts 1 - T.pts 0) 0*(T.pts 2 - T.pts 0) 1
            - (T.pts 2 - T.pts 0) 0*(T.pts 1 - T.pts 0) 1:=by
 rw[detTri,←LinearMap.det_toMatrix pb,Matrix.det_fin_two];simp[LinearMap.toMatrix_apply,edgeMap_basis,pb_repr]
theorem isCompact_stdCarrier:IsCompact stdCarrier :=
 (Set.finite_range _).isCompact_convexHull ℝ
end Erdos634.AreaDet
end
section
namespace Erdos634.TriLawSin
open EM9 EP9
theorem sin_angleAt_mul_sideOpp (T:Tri) (j:Fin 3):
   Real.sin (angleAt T (j+1))*sideOpp T j
     = Real.sin (angleAt T j)*sideOpp T (j+1):=by
 fin_cases j
 · simpa[angleAt,sideOpp,cornerAngle,EuclideanGeometry.angle_comm] using
     EuclideanGeometry.law_sin (T.pts 0) (T.pts 1) (T.pts 2)
 · simpa[angleAt,sideOpp,cornerAngle,EuclideanGeometry.angle_comm] using
     EuclideanGeometry.law_sin (T.pts 1) (T.pts 2) (T.pts 0)
 · simpa[angleAt,sideOpp,cornerAngle,EuclideanGeometry.angle_comm] using
     EuclideanGeometry.law_sin (T.pts 2) (T.pts 0) (T.pts 1)
end Erdos634.TriLawSin
end
section
namespace EK9
open EM9
noncomputable def mirrorPt (p:Plane):Plane:=WithLp.toLp 2 ![p 0,- p 1]
@[simp] theorem mirrorPt_zero (p:Plane):mirrorPt p 0=p 0:=rfl
@[simp] theorem mirrorPt_one (p:Plane):mirrorPt p 1=- p 1:=rfl
@[simp] theorem mirrorPt_involutive (p:Plane):mirrorPt (mirrorPt p)=p:=by ext i;fin_cases i<;>simp
theorem mirrorPt_injective:Function.Injective mirrorPt:=fun p q h=>by have:=congrArg mirrorPt h;simpa using this
noncomputable def mirrorL:Plane →ₗ[ℝ] Plane where
 toFun:=mirrorPt
 map_add' := by intro x y;ext i;fin_cases i<;>simp;ring
 map_smul' := by intro c x;ext i;fin_cases i<;>simp
theorem mirrorPt_dist (p q:Plane):dist (mirrorPt p) (mirrorPt q)=dist p q:=by
 rw[EuclideanSpace.dist_eq,EuclideanSpace.dist_eq];congr 1;refine Finset.sum_congr rfl fun i _=>?_
 fin_cases i
 · simp
 · show dist (mirrorPt p 1) (mirrorPt q 1)^2=dist (p 1) (q 1)^2
   rw[mirrorPt_one,mirrorPt_one,dist_neg_neg]
noncomputable def mirrorIso:Plane ≃ᵢ Plane where
 toFun:=mirrorPt
 invFun:=mirrorPt
 left_inv:=mirrorPt_involutive
 right_inv:=mirrorPt_involutive
 isometry_toFun:=Isometry.of_dist_eq mirrorPt_dist
@[simp] theorem mirrorIso_apply (p : Plane) : mirrorIso p = mirrorPt p := rfl
noncomputable def mirrorHomeo:Homeomorph Plane Plane:=mirrorIso.toHomeomorph
noncomputable def Tri.mirror (T:Tri):Tri where
 pts:=mirrorPt ∘ T.pts
 indep:=T.indep.map' mirrorL.toAffineMap mirrorPt_injective
@[simp] theorem Tri.mirror_pts (T:Tri) (k:Fin 3):(Tri.mirror T).pts k=mirrorPt (T.pts k) :=
 rfl
theorem Tri.carrier_mirror (T:Tri):
   (Tri.mirror T).carrier=mirrorPt '' T.carrier:=by
 have hcomp:⇑(mirrorL.toAffineMap)=mirrorPt:=rfl;rw[EM9.Tri.carrier,EM9.Tri.carrier,←hcomp,AffineMap.image_convexHull];congr 1;rw[Tri.mirror,←Set.range_comp];rfl
end EK9
end
section
namespace TriangleTiling
open EM9 EuclideanGeometry MeasureTheory
noncomputable def heron16 (a b c:ℝ):ℝ :=
 2*a^2*b^2+2*b^2*c^2+2*c^2*a^2 - a^4 - b^4 - c^4
theorem dist_sq_plane (x y:Plane):dist x y^2=(x 0 - y 0)^2+(x 1 - y 1)^2:=by
 rw[EuclideanSpace.dist_eq,Real.sq_sqrt (by positivity)]
 simp[Fin.sum_univ_two,Real.dist_eq,sq_abs]
theorem four_detTri_sq (T:Tri):
   4*Erdos634.AreaDet.detTri T^2 =
     heron16 (dist (T.pts 1) (T.pts 2)) (dist (T.pts 2) (T.pts 0)) (dist (T.pts 0) (T.pts 1)):=by
 rw[Erdos634.AreaDet.detTri_eq,heron16];have e0:=dist_sq_plane (T.pts 1) (T.pts 2);have e1:=dist_sq_plane (T.pts 2) (T.pts 0);have e2:=dist_sq_plane (T.pts 0) (T.pts 1);have q:∀ x:ℝ,x^4=(x^2)^2:=fun x=>by ring
 simp only[q,e0,e1,e2];simp only[PiLp.sub_apply];ring
theorem area_heron {N:ℕ} (D:CD9 N):
   (N:ℝ)^2*heron16 (dist (D.model.pts 1) (D.model.pts 2))
       (dist (D.model.pts 2) (D.model.pts 0)) (dist (D.model.pts 0) (D.model.pts 1)) =
     heron16 (dist (D.target.pts 1) (D.target.pts 2))
       (dist (D.target.pts 2) (D.target.pts 0)) (dist (D.target.pts 0) (D.target.pts 1)):=by
 have hv:=Erdos634.CongruentArea.congruentDissection_volume_target D;rw[Erdos634.AreaDet.volume_eq_det_mul,Erdos634.AreaDet.volume_eq_det_mul] at hv;have hM:=D.model.volume_pos;rw[Erdos634.AreaDet.volume_eq_det_mul] at hM;have hc0:volume Erdos634.AreaDet.stdCarrier≠0:=by intro h;rw[h,mul_zero] at hM;exact lt_irrefl _ hM
 have hct:volume Erdos634.AreaDet.stdCarrier≠⊤ :=
   (Erdos634.AreaDet.isCompact_stdCarrier.measure_lt_top).ne
 rw[←mul_assoc] at hv;have h2:=(ENNReal.mul_left_inj hc0 hct).1 hv;have h3:ENNReal.ofReal |Erdos634.AreaDet.detTri D.target| =
     ENNReal.ofReal ((N:ℝ)*|Erdos634.AreaDet.detTri D.model|):=by
   rw[h2,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
 have h4:=(ENNReal.ofReal_eq_ofReal_iff (abs_nonneg _) (by positivity)).1 h3
 rw[←four_detTri_sq,←four_detTri_sq];have:Erdos634.AreaDet.detTri D.target^2 =
     ((N:ℝ)*|Erdos634.AreaDet.detTri D.model|)^2:=by
   rw[←h4,sq_abs]
 rw[this,mul_pow,sq_abs];ring
end TriangleTiling
end
namespace OMA.Leaf7Proof
open scoped Classical
open EM9 ED9 EG9
 ET9 ER9 EP9
 OMA.HalfFan
theorem lemma_lattice {m k:ℤ} (hm:0 < m) (hmk:m < k) (hcop:IsCoprime m k) (x y z:ℤ) (h:x*(m*k)+y*(k^2 - m^2)+z*k^2=0):
   ∃ ξ η:ℤ,x=ξ*k+η*m∧y=η*k∧z=-ξ*m - η*k:=by
 have hk:0 < k:=lt_trans hm hmk;have hky:k ∣ y:=by
   have h1:k ∣ y*m^2:=⟨x*m+y*k+z*k,by linear_combination -h⟩
   exact (hcop.symm.pow_right (n:=2)).dvd_of_dvd_mul_right h1
 obtain⟨η,rfl⟩:=hky;have h2:(x - η*m)*m=-(z+η*k)*k:=by
   have:k*((x - η*m)*m+(z+η*k)*k)=0:=by linear_combination h
   have h0:=(mul_eq_zero.mp this).resolve_left hk.ne';linarith
 have hkx:k ∣ x - η*m:=by
   have h1:k ∣ (x - η*m)*m:=⟨-(z+η*k),by linarith⟩
   exact hcop.symm.dvd_of_dvd_mul_right h1
 obtain⟨ξ,hξ⟩:=hkx;have hz:z+η*k=-ξ*m:=by
   have:k*(z+η*k+ξ*m)=0:=by linear_combination h2 - m*hξ
   have h0:=(mul_eq_zero.mp this).resolve_left hk.ne';linarith
 exact⟨ξ,η,by linarith,by ring,by linarith⟩
theorem edge_decomp_A {m k:ℤ} (hm:0 < m) (hmk:m < k) (hcop:IsCoprime m k) {n p q r:ℕ} (hn:(n:ℤ) < k) (h:(p:ℤ)*(m*k)+(q:ℤ)*(k^2 - m^2)+(r:ℤ)*k^2=(n:ℤ)*(m*k)):
   p=n∧q=0∧r=0:=by
 obtain⟨ξ,η,hx,hy,hz⟩:=lemma_lattice hm hmk hcop ((p:ℤ) - n) q r (by linear_combination h)
 have hη0:0 ≤ η:=by nlinarith
 have hξ0:ξ ≤ 0:=by nlinarith
 by_cases hη:η=0
 · subst hη;have hξ0' : ξ=0:=by nlinarith
   subst hξ0';omega
 · exfalso;have hη1:1 ≤ η:=by omega
   have hξle:ξ ≤ -η - 1:=by nlinarith
   nlinarith
theorem edge_decomp_B {m k:ℤ} (hm:0 < m) (hmk:m < k) (hcop:IsCoprime m k) {n p q r:ℕ} (hn:(n:ℤ) < k) (h:(p:ℤ)*(m*k)+(q:ℤ)*(k^2 - m^2)+(r:ℤ)*k^2=(n:ℤ)*(k^2 - m^2)):
   p=0∧q=n∧r=0:=by
 obtain⟨ξ,η,hx,hy,hz⟩:=lemma_lattice hm hmk hcop p ((q:ℤ) - n) r (by linear_combination h)
 have hη0:0 ≤ η:=by nlinarith
 by_cases hη:η=0
 · subst hη;have hqn:q=n:=by omega
   have hpr:(p:ℤ)*(m*k)+(r:ℤ)*k^2=0:=by
     have:(q:ℤ)=n:=by exact_mod_cast hqn
     rw[this] at h;linarith
   have hp0:p=0:=by nlinarith
   have hr0:r=0:=by nlinarith
   exact⟨hp0,hqn,hr0⟩
 · exfalso;have hη1:1 ≤ η:=by omega
   have hqgt:(n:ℤ) < q:=by nlinarith
   have hbpos:0 < k^2 - m^2:=by nlinarith
   nlinarith
theorem edge_decomp_C {m k:ℤ} (hm:0 < m) (hmk:m < k) (hcop:IsCoprime m k) {n p q r:ℕ} (hn:(n:ℤ) < k) (h:(p:ℤ)*(m*k)+(q:ℤ)*(k^2 - m^2)+(r:ℤ)*k^2=(n:ℤ)*k^2):
   q=0:=by
 obtain⟨ξ,η,hx,hy,hz⟩:=lemma_lattice hm hmk hcop p q ((r:ℤ) - n) (by linear_combination h)
 by_contra hqne
 have hq1:(1:ℤ) ≤ q:=by omega
 have hη1:1 ≤ η:=by nlinarith
 by_cases hξ:ξ ≤ 0
 ·
   have hηge:η ≥ -ξ+1:=by
     by_cases hξ0:ξ=0
     · subst hξ0;omega
     · nlinarith
   have hnr:(n:ℤ) - r ≥ k:=by nlinarith
   omega
 ·
   have hnr:(n:ℤ) - r ≥ k:=by nlinarith
   omega
theorem edge_decomp_D {m k:ℤ} (hm:0 < m) (hmk:m < k) (hcop:IsCoprime m k) {p q r:ℕ} (hr:k ≤ (r:ℤ)) (h:(p:ℤ)*(m*k)+(q:ℤ)*(k^2 - m^2)+(r:ℤ)*k^2 =
        m*((k^2 - m^2)+2*k^2)):
   p=0∧(q:ℤ)=m∧(r:ℤ)=2*m:=by
 obtain⟨ξ,η,hx,hy,hz⟩:=lemma_lattice hm hmk hcop p ((q:ℤ) - m) ((r:ℤ) - 2*m)
   (by linear_combination h)
 have hη0:0 ≤ η:=by nlinarith
 by_cases hξ:ξ ≤ -1
 · exfalso;have hηge:η ≥ -ξ+1:=by nlinarith
   nlinarith
 · have hξ0:0 ≤ ξ:=by omega
   by_cases hη1:1 ≤ η
   · exfalso;nlinarith
   · have hηz:η=0:=by omega
     subst hηz
     by_cases hξ1:1 ≤ ξ
     · exfalso;nlinarith
     · have hξz:ξ=0:=by omega
       subst hξz;omega
theorem edge_decomp_kc_nob {m k:ℤ} (hm:0 < m) (hmk:m < k) (hcop:IsCoprime m k) {p q r:ℕ} (hr:1 ≤ r) (h:(p:ℤ)*(m*k)+(q:ℤ)*(k^2 - m^2)+(r:ℤ)*k^2=k*k^2):
   q=0:=by
 have hkpos:0 < k:=lt_trans hm hmk;have hrle:(r:ℤ) ≤ k:=by
   by_contra hgt;push Not at hgt
   have hbpos:0 < k^2 - m^2:=by nlinarith
   have hp0:(0:ℤ) ≤ p:=Nat.cast_nonneg p;have hq0:(0:ℤ) ≤ q:=Nat.cast_nonneg q;have hmk0:0 < m*k:=mul_pos hm hkpos;have hk2:0 < k^2:=by positivity
   nlinarith
 have hksub:(k - r:ℤ) < k:=by omega
 have hnn:0 ≤ k - r:=by omega
 lift (k - r) to ℕ using hnn with n hn
 have hnlt:(n:ℤ) < k:=by omega
 exact edge_decomp_C hm hmk hcop hnlt (p:=p) (q:=q) (r:=0) (by push_cast;linear_combination h - k^2*hn)
theorem sides_distinct_mk {m k:ℤ} (hm:0 < m) (hmk:m < k) (hcop:IsCoprime m k):
   (m*k:ℝ)≠(k^2 - m^2:ℝ) ∧
   (k^2 - m^2:ℝ)≠(k^2:ℝ) ∧
   (m*k:ℝ)≠(k^2:ℝ):=by
 refine⟨?_,?_,?_⟩
 · intro heq;have hZ:m*k=k^2 - m^2:=by exact_mod_cast heq
   have hdvd:k ∣ m^2:=⟨k - m,by linear_combination hZ⟩
   have h1:k ∣ 1:=by obtain⟨u,v,huv⟩:=hcop.symm.pow_right (n:=2);obtain⟨t,ht⟩:=hdvd;exact⟨u+v*t,by linear_combination huv.symm+v*ht⟩
   have:=Int.le_of_dvd one_pos h1;omega
 · intro heq;have hZ:k^2 - m^2=k^2:=by exact_mod_cast heq
   nlinarith
 · intro heq;have hZ:m*k=k^2:=by exact_mod_cast heq
   nlinarith
set_option maxHeartbeats 400000 in
theorem isobetasides {N:ℕ} (D:CD9 N) {α β γ a b c:ℝ} (hrel:3*α+2*β=Real.pi) (hT:∃ σ:Equiv.Perm (Fin 3),D.model.angleAt (σ 0)=α∧D.model.angleAt (σ 1)=β∧D.model.angleAt (σ 2)=γ∧D.model.oppLen (σ 0)=a∧D.model.oppLen (σ 1)=b∧D.model.oppLen (σ 2)=c) {m k:ℤ} (hm:0 < m) (hmk:m < k) (ha:a=m*k) (hb:b=k^2 - m^2) (hc:c=k^2) (hA0:D.target.angleAt 0=β) (hA1:D.target.angleAt 1=3*α) (hA2:D.target.angleAt 2=β) (hN:(N:ℝ)=3*k^2 - m^2):
   dist (D.target.pts 1) (D.target.pts 2)=k*c ∧
   dist (D.target.pts 0) (D.target.pts 1)=k*c ∧
   dist (D.target.pts 2) (D.target.pts 0)=m*(b+2*c):=by
 have hmR:(0:ℝ) < m:=by exact_mod_cast hm
 have hkR:(m:ℝ) < k:=by exact_mod_cast hmk
 have hkpos:(0:ℝ) < k:=lt_trans hmR hkR;have hcpos:0 < c:=by rw[hc];positivity
 have hbpos:0 < b:=by rw[hb];nlinarith
 have hsh:D.target.angleAt 0=β∧D.target.angleAt 1=3*α∧D.target.angleAt 2=β:=⟨hA0,hA1,hA2⟩;obtain⟨σ,m0,m1,m2,l0,l1,l2⟩:=hT;have hα:0 < α:=m0 ▸ D.model.angleAt_pos' _;have hβ:0 < β:=m1 ▸ D.model.angleAt_pos' _;have hsum:D.model.angleAt (σ 0)+D.model.angleAt (σ 1)+D.model.angleAt (σ 2)=Real.pi:=by have e:=Equiv.sum_comp σ (fun j=>D.model.angleAt j);simp only[Fin.sum_univ_three] at e;rw[e,D.model.angleAt_sum]
 have hγ:γ=2*α+β:=by rw[m0,m1,m2] at hsum;linarith
 have hS:0 < Real.sin (α+β):=Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
 have hsc:=Real.sin_sq_add_cos_sq (α+β);set S:=Real.sin (α+β);set t:=2*Real.cos (α+β);have hSα:Real.sin α=t*S:=by
   conv_lhs=>rw[show α=Real.pi - 2*(α+β) by linarith,Real.sin_pi_sub,Real.sin_two_mul]
   simp only[t,S];ring
 have hSβ:Real.sin β=(1 - t^2)*S:=by
   conv_lhs=>rw[show β=3*(α+β) - Real.pi by linarith,Real.sin_sub_pi,Real.sin_three_mul]
   simp only[t,S];linear_combination 4*S*hsc
 have hSγ:Real.sin γ=S:=by rw[hγ,show 2*α+β=Real.pi - (α+β) by linarith,Real.sin_pi_sub]
 have hS3α:Real.sin (3*α)=t*(1 - t^2)*(3 - t^2)*S:=by have hS3:Real.sin (3*α)=3*Real.sin α - 4*Real.sin α^3:=Real.sin_three_mul α;rw[hS3,hSα];simp only[t,S];linear_combination (-32*S*Real.cos (α+β)^3)*hsc
 have hcd_pos:∀ T:Tri,0 < T.oppLen 0/Real.sin (T.angleAt 0):=fun T=>by
   have hlt:T.angleAt 0 < Real.pi:=by have:=T.angleAt_sum;have:=T.angleAt_pos' 1;have:=T.angleAt_pos' 2;linarith
   have ho0:0 < T.oppLen 0:=dist_pos.mpr (T.indep.injective.ne (by decide))
   exact div_pos ho0 (Real.sin_pos_of_pos_of_lt_pi (T.angleAt_pos' 0) hlt)
 have hls:∀(T:Tri) (j:Fin 3),T.oppLen j=(T.oppLen 0/Real.sin (T.angleAt 0))*Real.sin (T.angleAt j):=by
   intro T j;have hlt:T.angleAt 0 < Real.pi:=by have:=T.angleAt_sum;have:=T.angleAt_pos' 1;have:=T.angleAt_pos' 2;linarith
   have hs0:=(Real.sin_pos_of_pos_of_lt_pi (T.angleAt_pos' 0) hlt).ne';rw[div_mul_eq_mul_div,eq_div_iff hs0];have l0' := Erdos634.TriLawSin.sin_angleAt_mul_sideOpp T 0;have l2' := Erdos634.TriLawSin.sin_angleAt_mul_sideOpp T 2;have hj:j=0∨j=1∨j=2:=by fin_cases j<;>simp
   rcases hj with rfl | rfl | rfl
   · ring
   · change Real.sin (T.angleAt 1)*T.oppLen 0=Real.sin (T.angleAt 0)*T.oppLen 1 at l0';linarith
   · change Real.sin (T.angleAt 0)*T.oppLen 2=Real.sin (T.angleAt 2)*T.oppLen 0 at l2';linarith
 set dM:=D.model.oppLen 0/Real.sin (D.model.angleAt 0);set dT:=D.target.oppLen 0/Real.sin (D.target.angleAt 0);have hdM:0 < dM:=hcd_pos D.model;have hdT:0 < dT:=hcd_pos D.target;have hla:=hls D.model (σ 0);rw[l0,m0,hSα] at hla;have hlc:=hls D.model (σ 2);rw[l2,m2,hSγ] at hlc;have ht_eq:t=(m:ℝ)/k:=by
   have:dM*S=c:=hlc.symm;have:t*c=a:=by rw[←this];linarith
   rw[ha,hc] at this;field_simp;nlinarith
 have hdMS:dM*S=c:=hlc.symm;have heron_eq:∀ T:Tri,TriangleTiling.heron16 (T.oppLen 0) (T.oppLen 1) (T.oppLen 2) =
     4*((T.oppLen 0/Real.sin (T.angleAt 0))^2*(Real.sin (T.angleAt 0)*Real.sin (T.angleAt 1)*Real.sin (T.angleAt 2)))^2:=by
   intro T;have lc:=EuclideanGeometry.law_cos (T.pts 1) (T.pts 0) (T.pts 2);rw[dist_comm (T.pts 1) (T.pts 0),dist_comm (T.pts 2) (T.pts 0)] at lc;have hsc0:=Real.sin_sq_add_cos_sq (T.angleAt 0);have h1:TriangleTiling.heron16 (T.oppLen 0) (T.oppLen 1) (T.oppLen 2) =
       4*(T.oppLen 1*T.oppLen 2*Real.sin (T.angleAt 0))^2:=by
     unfold Tri.angleAt cornerAngle at hsc0;unfold TriangleTiling.heron16 Tri.oppLen Tri.angleAt cornerAngle;simp only[show (0:Fin 3)+1=1 from rfl,show (0:Fin 3)+2=2 from rfl,show (1:Fin 3)+1=2 from rfl,show (1:Fin 3)+2=0 from rfl,show (2:Fin 3)+1=0 from rfl,show (2:Fin 3)+2=1 from rfl] at hsc0 ⊢
     rw[dist_comm (T.pts 2) (T.pts 0)];set d0:=dist (T.pts 1) (T.pts 2);set d1:=dist (T.pts 0) (T.pts 2);set d2:=dist (T.pts 0) (T.pts 1);set s0:=Real.sin (EuclideanGeometry.angle (T.pts 1) (T.pts 0) (T.pts 2));set c0:=Real.cos (EuclideanGeometry.angle (T.pts 1) (T.pts 0) (T.pts 2));have hx:d0^2=d2^2+d1^2 - 2*d2*d1*c0:=by simpa only[sq] using lc
     have hsc' : s0^2+c0^2=1:=hsc0;have hpoly:2*d0^2*d1^2+2*d1^2*d2^2+2*d2^2*d0^2 -
         d0^4 - d1^4 - d2^4=4*(d1*d2*s0)^2:=by
       rw[show d0^4=(d0^2)^2 by ring,hx]
       linear_combination (-4*d2^2*d1^2)*hsc'
     exact hpoly
   rw[h1,hls T 1,hls T 2];ring
 have hA:=TriangleTiling.area_heron D;change (N:ℝ)^2*TriangleTiling.heron16 (D.model.oppLen 0) (D.model.oppLen 1) (D.model.oppLen 2) =
   TriangleTiling.heron16 (D.target.oppLen 0) (D.target.oppLen 1) (D.target.oppLen 2) at hA
 have hAm:=heron_eq D.model;have hAt:=heron_eq D.target;have hPm:Real.sin (D.model.angleAt 0)*Real.sin (D.model.angleAt 1)*Real.sin (D.model.angleAt 2) =
     t*(1 - t^2)*S^3:=by
   have e:=Equiv.prod_comp σ (fun j=>Real.sin (D.model.angleAt j));simp only[Fin.prod_univ_three] at e;rw[←e,m0,m1,m2,hSα,hSβ,hSγ];ring
 have hPt:Real.sin (D.target.angleAt 0)*Real.sin (D.target.angleAt 1)*Real.sin (D.target.angleAt 2) =
     t*(1 - t^2)^3*(3 - t^2)*S^3:=by
   rw[hA0,hA1,hA2,hSβ,hS3α];ring
 rw[hPm] at hAm;rw[hPt] at hAt;change TriangleTiling.heron16 (D.model.oppLen 0) (D.model.oppLen 1) (D.model.oppLen 2) =
   4*(dM^2*(t*(1 - t^2)*S^3))^2 at hAm
 change TriangleTiling.heron16 (D.target.oppLen 0) (D.target.oppLen 1) (D.target.oppLen 2) =
   4*(dT^2*(t*(1 - t^2)^3*(3 - t^2)*S^3))^2 at hAt
 rw[hAm,hAt] at hA;have h1t:0 < 1 - t^2:=by rw[ht_eq,div_pow,sub_pos,div_lt_one (sq_pos_of_pos hkpos)];exact pow_lt_pow_left₀ hkR hmR.le two_ne_zero
 have h3t:0 < 3 - t^2:=by linarith
 have htpos:0 < t:=by rw[ht_eq];exact div_pos hmR hkpos
 have hsq:((N:ℝ)*(dM^2*(t*(1 - t^2)*S^3)))^2 =
     (dT^2*(t*(1 - t^2)^3*(3 - t^2)*S^3))^2:=by
   linear_combination hA/4
 have hS3:0 < S^3:=pow_pos hS 3;have h1t3:0 < (1 - t^2)^3:=pow_pos h1t 3;have hNnn:(0:ℝ) ≤ N:=Nat.cast_nonneg N;have hLnn:0 ≤ (N:ℝ)*(dM^2*(t*(1 - t^2)*S^3)) :=
   mul_nonneg hNnn (mul_nonneg (sq_nonneg dM) (mul_nonneg (mul_nonneg htpos.le h1t.le) hS3.le))
 have hRnn:0 ≤ dT^2*(t*(1 - t^2)^3*(3 - t^2)*S^3) :=
   mul_nonneg (sq_nonneg dT) (mul_nonneg (mul_nonneg (mul_nonneg htpos.le h1t3.le) h3t.le) hS3.le)
 have harea_eq:(N:ℝ)*(dM^2*(t*(1 - t^2)*S^3)) =
     dT^2*(t*(1 - t^2)^3*(3 - t^2)*S^3) :=
   (sq_eq_sq₀ hLnn hRnn).mp hsq
 have hdT_eq:dT*(1 - t^2)=k*dM:=by
   have hsq2:(dT*(1 - t^2))^2=(k*dM)^2:=by
     have hN3:(N:ℝ)=k^2*(3 - t^2):=by rw[hN,ht_eq];field_simp
     have hfac:t*(1 - t^2)*(3 - t^2)*S^3≠0 :=
       (mul_pos (mul_pos (mul_pos htpos h1t) h3t) hS3).ne'
     apply mul_right_cancel₀ hfac;rw[hN3] at harea_eq;linear_combination -harea_eq
   exact (sq_eq_sq₀ (mul_nonneg hdT.le h1t.le) (mul_nonneg hkpos.le hdM.le)).mp hsq2
 have hdTS:dT*(1 - t^2)*S=k*c:=by rw[hdT_eq,←hdMS];ring
 have hO0:D.target.oppLen 0=dT*((1 - t^2)*S):=by
   calc D.target.oppLen 0=dT*Real.sin (D.target.angleAt 0):=hls D.target 0
     _ = dT*((1 - t^2)*S):=by rw[hA0,hSβ]
 have hO1:D.target.oppLen 1=dT*(t*(1 - t^2)*(3 - t^2)*S):=by
   calc D.target.oppLen 1=dT*Real.sin (D.target.angleAt 1):=hls D.target 1
     _ = dT*(t*(1 - t^2)*(3 - t^2)*S):=by rw[hA1,hS3α]
 have hO2:D.target.oppLen 2=dT*((1 - t^2)*S):=by
   calc D.target.oppLen 2=dT*Real.sin (D.target.angleAt 2):=hls D.target 2
     _ = dT*((1 - t^2)*S):=by rw[hA2,hSβ]
 refine⟨?_,?_,?_⟩
 · show D.target.oppLen 0=k*c;rw[hO0,←mul_assoc,hdTS]
 · show D.target.oppLen 2=k*c;rw[hO2,←mul_assoc,hdTS]
 · show D.target.oppLen 1=m*(b+2*c)
   rw[hO1,show dT*(t*(1 - t^2)*(3 - t^2)*S)=(dT*(1 - t^2)*S)*(t*(3 - t^2)) by ring,hdTS,ht_eq,hb,hc]
   field_simp;ring
theorem pt_eq_of_dist_crs_pos {A B C₁ C₂:Plane} (hAB:A≠B) (hdA:dist A C₁=dist A C₂) (hdB:dist B C₁=dist B C₂) (hc1:0 < crs (toV2 (B - A)) (toV2 (C₁ - A))) (hc2:0 < crs (toV2 (B - A)) (toV2 (C₂ - A))):C₁=C₂:=by
 set u:=B - A;set w₁:=C₁ - A;set w₂:=C₂ - A;have hu:u≠0:=sub_ne_zero.mpr hAB.symm;have hnorm_w:‖w₁‖=‖w₂‖:=by rw[←dist_eq_norm,←dist_eq_norm,dist_comm,dist_comm C₂];exact hdA
 have hnorm_wu:‖w₁ - u‖=‖w₂ - u‖:=by
   have e1:w₁ - u=C₁ - B:=by simp only[w₁,u];abel
   have e2:w₂ - u=C₂ - B:=by simp only[w₂,u];abel
   rw[e1,e2,←dist_eq_norm,←dist_eq_norm,dist_comm,dist_comm C₂];exact hdB
 have hdot:inner ℝ u w₁=inner ℝ u w₂:=by have s1:=norm_sub_sq_real w₁ u;have s2:=norm_sub_sq_real w₂ u;rw[hnorm_w,hnorm_wu] at s1;rw[real_inner_comm u w₁] at s1;rw[real_inner_comm u w₂] at s2;linarith
 have hcr:cross u w₁=cross u w₂:=by
   have q1:=inner_sq_add_cross_sq u w₁;have q2:=inner_sq_add_cross_sq u w₂;rw[hnorm_w,hdot] at q1;have hsq:cross u w₁^2=cross u w₂^2:=by linarith
   have hc1' : 0 < cross u w₁:=hc1;have hc2' : 0 < cross u w₂:=hc2;exact (sq_eq_sq₀ hc1'.le hc2'.le).mp hsq
 have hdiff_dot:u 0*(w₁ - w₂) 0+u 1*(w₁ - w₂) 1=0:=by
   have h1:inner ℝ u w₁=u 0*w₁ 0+u 1*w₁ 1:=by rw[EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_two];simp[mul_comm]
   have h2:inner ℝ u w₂=u 0*w₂ 0+u 1*w₂ 1:=by rw[EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_two];simp[mul_comm]
   simp only[PiLp.sub_apply];linarith
 have hdiff_cr:u 0*(w₁ - w₂) 1 - u 1*(w₁ - w₂) 0=0:=by unfold cross at hcr;simp only[PiLp.sub_apply];linarith
 have hu2:u 0^2+u 1^2 > 0:=by
   by_contra hle;push Not at hle
   exact hu (by ext k;fin_cases k<;>simp<;>nlinarith[sq_nonneg (u 0),sq_nonneg (u 1)])
 have hw0:(w₁ - w₂) 0=0:=by
   have:(u 0^2+u 1^2)*(w₁ - w₂) 0=0:=by linear_combination u 0*hdiff_dot - u 1*hdiff_cr
   exact (mul_eq_zero.mp this).resolve_left hu2.ne'
 have hw1:(w₁ - w₂) 1=0:=by
   have:(u 0^2+u 1^2)*(w₁ - w₂) 1=0:=by linear_combination u 1*hdiff_dot+u 0*hdiff_cr
   exact (mul_eq_zero.mp this).resolve_left hu2.ne'
 have heq:w₁=w₂:=sub_eq_zero.mp (by ext k;fin_cases k<;>assumption)
 have:C₁ - A=C₂ - A:=heq;exact sub_left_inj.mp this
end OMA.Leaf7Proof
namespace OMA.Leaf7Proof
open scoped Classical
open EM9 ED9 EG9
 ET9 ER9 EP9
 OMA.HalfFan
theorem walkT_ge_walkR {N:ℕ} (D:RD9 N) [HasFansC D] {d:V2} (hd:d≠0) {X Y1 Y2:Plane} {L1 L2:List (Fin N×Plane×Plane)} (hL1:L1≠[]) (hL2:L2≠[]) (W1:WalkT D d X Y1 L1) (W2:WalkR D d X Y2 L2) (hno1:∀ i U', ¬ TriStep (D.tile i) d Y1 U') {T1 T2:ℝ} (hT1e:toV2 (Y1 - X)=(T1*d.1,T1*d.2)) (hT2e:toV2 (Y2 - X)=(T2*d.1,T2*d.2)):T2 ≤ T1:=by
 by_contra hlt;push Not at hlt
 obtain⟨T1', hT1', hT1e', -⟩:=walkT_progress W1;obtain⟨T2', hT2', hT2e', -⟩:=walkR_progress W2;have hT1eq:T1=T1' := by
   have h1:=congrArg Prod.fst (hT1e.symm.trans hT1e');have h2:=congrArg Prod.snd (hT1e.symm.trans hT1e')
   by_contra hne;apply hd;exact Prod.ext
     ((mul_eq_zero.mp (by linear_combination h1:(T1 - T1')*d.1=0)).resolve_left (sub_ne_zero.mpr hne))
     ((mul_eq_zero.mp (by linear_combination h2:(T1 - T1')*d.2=0)).resolve_left (sub_ne_zero.mpr hne))
 subst hT1eq;have hT1:0 ≤ T1:=hT1';have c1:=coords_of_toV2 hT1e;obtain⟨e,he,t0,t1,h0,h1,h2,h3⟩:=walkR_cover W2 hT2e hd T1 hT1 hlt;have hSe:=walkR_mem_step W2 e he;obtain⟨i1,U1,hmem1,hS1⟩:=walkT_last W1 hL1;obtain⟨kkL,fL,gL,hkL,hfL,-⟩:=id hS1;have hvert:∃ j k,(D.tile j).pts k=Y1:=⟨i1,fL,hfL⟩;obtain⟨κ,_,⟨F⟩⟩:=HasFansC.fans (D:=D) Y1 hvert;have hmemA:Y1∈(D.tile i1).carrier:=hfL ▸ subset_convexHull ℝ _ ⟨fL,rfl⟩;set a:AtV D Y1:=⟨i1,hmemA⟩;obtain⟨kk', fl', hk', hpa,hqa⟩:=scd9 (F.hspec a) ⟨fL,hfL⟩;have hqa' : Par (F.q a) (-d.1,-d.2):=triStep_end hS1 kk' fl' hk' hpa hqa (F.hok a);have hcrsA:0 < crs (F.p a) (F.q a):=crs_pos_of_corner (F.hok a) (F.hspec a) ⟨kk', hk'⟩;have hlt01:t0 < t1:=lt_of_le_of_lt h2 h3;set σ:ℝ:=(T1 - t0)/(t1 - t0);have hσ0:0 ≤ σ:=div_nonneg (by linarith) (by linarith)
 have hσ1:σ < 1:=by simp only[σ];rw[div_lt_one (by linarith)];linarith
 have hσm:σ*(t1 - t0)=T1 - t0:=div_mul_cancel₀ _ (by linarith)
 have hY1:Y1=e.2.1+σ•(e.2.2 - e.2.1):=by
   have d0:=coords_of_toV2 h0;have d1:=coords_of_toV2 h1;apply pt_ext
   · simp only[PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul];rw[c1.1,d0.1,d1.1];linear_combination (-d.1)*hσm
   · simp only[PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul];rw[c1.2,d0.2,d1.2];linear_combination (-d.2)*hσm
 have hqb:∃ b:AtV D Y1,Par (F.q b) d:=by
   obtain⟨kkS,fS,gS,hkS,hfS,hfkS,hgkS,hgfS,hparS,hleftS⟩:=id hSe;rcases hσ0.eq_or_lt with h00 | hpos
   · have hY1e:Y1=e.2.1:=by rw[hY1,←h00];simp
     subst hY1e;have hmemb:e.2.1∈(D.tile e.1).carrier:=by rw[←hfS];exact subset_convexHull ℝ _ ⟨fS,rfl⟩
     set b:AtV D e.2.1:=⟨e.1,hmemb⟩;obtain⟨kk2,fl2,hk2,hpb,hqb'⟩:=scd9 (F.hspec b) ⟨fS,hfS⟩;have:=triStep_end hSe kk2 fl2 hk2 hpb hqb' (F.hok b);exact⟨b,by rw[neg2_neg2] at this;exact this⟩
   · have hσ1' : 0 < 1 - σ:=by linarith
     have hσ2' : 1 - σ < 1:=by linarith
     obtain⟨hmemb,hnv,hline⟩:=step_interior_pt hSe hσ1' hσ2';have hYe:e.2.2+(1 - σ)•(e.2.1 - e.2.2)=Y1:=by rw[hY1];ext i;simp;ring
     rw[hYe] at hmemb hnv hline;set b:AtV D Y1:=⟨e.1,hmemb⟩;obtain⟨hpar,hq⟩:=straight_dir b (F.hok b) (F.hloc b) (F.hspec b) hnv hSe hline;refine⟨b,?_⟩;rw[hq];have:=par_neg hpar;rw[neg2_neg2] at this;exact this
 obtain⟨b,hb⟩:=hqb;obtain⟨c,hcrs,hcp⟩:=F.ray_left a b hcrsA hqa' hb;have hcorner:∃ k,(D.tile c.1).pts k=Y1:=by
   rcases F.hspec c with ⟨k,hk,-⟩ | ⟨-,m', -,-,hq,-⟩
   · exact⟨k,hk⟩
   · exfalso;rw[hq] at hcrs;unfold crs at hcrs;simp only at hcrs;nlinarith
 obtain⟨kk3,fl3,hk3,hp3,hq3⟩:=scd9 (F.hspec c) hcorner;exact hno1 c.1 _ (triStep_of_start kk3 fl3 hk3 hp3 hq3 hcrs hcp)
theorem walkT_split_at_step {N:ℕ} {D:RD9 N} {d:V2} {X Y:Plane} {L:List (Fin N×Plane×Plane)} (W:WalkT D d X Y L) {e:Fin N×Plane×Plane} (he:e∈L):
   ∃ L1 L2,L=L1 ++ L2∧L1≠[]∧WalkT D d X e.2.2 L1∧WalkT D d e.2.2 Y L2∧(∀ e0,L.head?=some e0→ L1.head?=some e0):=by
 induction W with
 | nil _=>simp at he
 | @cons i X X' Y L' hS W' ih =>
   rcases List.mem_cons.mp he with rfl | he'
   · exact⟨[(i,X,X')],L', rfl,by simp,WalkT.cons hS (WalkT.nil X'),W', fun e0 h=>h⟩
   · obtain⟨L1,L2,hL', hL1ne,W1,W2,-⟩:=ih he';refine⟨(i,X,X')::L1,L2,by rw[hL'];rfl,by simp,WalkT.cons hS W1,W2,fun e0 h=>h⟩
theorem wak9 {N M:ℕ} [NeZero M] (D:CRD9 N) [HasFansC D.toRD9] (P:ConvPoly M) (hreg:D.region=P.carrier) {d:V2} (hd:d≠0) {U V:Plane} {LR:List (Fin N×Plane×Plane)} (WR:WalkR D.toRD9 d U V LR) (hLR:LR≠[]) {i0:Fin N} {U1:Plane} (hS0:TriStep (D.tile i0) d U U1):
   (∃ LT,LT≠[]∧WalkT D.toRD9 d U V LT∧LT.head?=some (i0,U,U1)) ∨
   (V∈interior D.region∧∃ j A B,∃ σ:ℝ,TriStep (D.tile j) d A B∧0 < σ∧σ < 1∧V=A+σ•(B - A)∧V∈(D.tile j).carrier∧(∀ k,(D.tile j).pts k≠V)∧crs d (toV2 (V - A))=0):=by
 obtain⟨kk0,-,-,hk0,-⟩:=id hS0;have hU:∃ j k,(D.tile j).pts k=U:=⟨i0,kk0,hk0⟩;obtain⟨Y,LT,WT,hnoT⟩:=exists_maxwalkT D.toRD9 hd hU;have hLTne:LT≠[]:=by rintro rfl;cases WT;exact hnoT i0 U1 hS0
 have hhead:LT.head?=some (i0,U,U1):=by
   cases WT with
   | nil=>exact absurd rfl hLTne
   | @cons i1 _ U1' _ _ hS1 _ =>
     obtain⟨hi,hU1⟩:=left_step_unique D.toRD9 hS1 hS0;subst hi;subst hU1;rfl
 obtain⟨TY,hTY0,hTYe,hTYp⟩:=walkT_progress WT;obtain⟨TV,hTV0,hTVe,hTVp⟩:=walkR_progress WR;have hTVpos:0 < TV:=hTVp hLR;have hTVle:TV ≤ TY:=walkT_ge_walkR D.toRD9 hd hLTne hLR WT WR hnoT hTYe hTVe;obtain⟨e,he,t0,t1,h0,h1,hlt0,hle1⟩:=walkT_cover' WT hTYe hd TV hTVpos hTVle;have cV:=coords_of_toV2 hTVe;have d0:=coords_of_toV2 h0;have d1:=coords_of_toV2 h1;rcases hle1.eq_or_lt with heq | hlt1
 · left
   have hVe:V=e.2.2:=by
     apply pt_ext
     · rw[cV.1,d1.1,heq]
     · rw[cV.2,d1.2,heq]
   obtain⟨L1,-,-,hL1ne,W1,-,hhd⟩:=walkT_split_at_step WT he;rw[←hVe] at W1;exact⟨L1,hL1ne,W1,hhd _ hhead⟩
 · right;set σ:ℝ:=(TV - t0)/(t1 - t0);have hσ0:0 < σ:=div_pos (by linarith) (by linarith)
   have hσ1:σ < 1:=by simp only[σ];rw[div_lt_one (by linarith)];linarith
   have hσm:σ*(t1 - t0)=TV - t0:=div_mul_cancel₀ _ (by linarith)
   have hV:V=e.2.1+σ•(e.2.2 - e.2.1):=by
     apply pt_ext
     · simp only[PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul];rw[cV.1,d0.1,d1.1];linear_combination (-d.1)*hσm
     · simp only[PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul];rw[cV.2,d0.2,d1.2];linear_combination (-d.2)*hσm
   have hSe:=wms9 WT e he;obtain⟨hmem,hnv,hline⟩:=step_interior_pt hSe hσ0 hσ1;rw[←hV] at hmem hnv hline;have hVvert:∃ j k,(D.tile j).pts k=V:=by obtain⟨iR,U', -,hSR⟩:=walkR_last WR hLR;obtain⟨kkR,-,-,hkR,-⟩:=id hSR;exact⟨iR,kkR,hkR⟩
   have hVint:V∈interior D.region:=by
     by_contra hnotint
     obtain⟨idx,-,hidxA⟩:=exists_idx_both D;have hAspos:=Asum_pos D idx hVvert;rcases point_cases D.toRD9 P hreg hVvert with
       hint | ⟨i,t,ht0,ht1,hXt⟩ | ⟨k,hXk⟩
     · exact hnotint hint
     · obtain⟨pT,F,hpTd,hpe,hqe,-⟩:=fan_open_edge D.toRD9 P hreg i ht0 ht1 (hXt ▸ hVvert);have hStr:1 ≤ (Strn D.toRD9 V).card :=
         Finset.card_pos.mpr ⟨e.1,by simp[Strn,hmem,hnv]⟩
       have hang:=head_angle_sum_gen D idx hidxA F;have hvirt:∑ u:Unit,wd (F.pe u) (F.qe u)=Real.pi:=by rw[Fintype.sum_unique,hpe,hqe,wd_ext hpTd.ne_left]
       rw[hvirt,←hXt] at hang;have h1' : (1:ℝ) ≤ (Strn D.toRD9 V).card:=by exact_mod_cast hStr
       unfold Asum at hAspos;nlinarith[Real.pi_pos]
     · obtain⟨pT,qT,F,-,-,hcr,h1,h2,h3,h4,-⟩ :=
         fan_vertex_poly D.toRD9 P hreg k (hXk ▸ hVvert)
       have hct:=corner_tile_sum D.toRD9 F hcr h1 h2 h3 h4;change ExtFan D.toRD9 (P.v (k+1)) Bool at F
       generalize P.v (k+1)=W at F hct hXk
       subst hXk;have hwd_e:wd (F.p ⟨e.1,hmem⟩) (F.q ⟨e.1,hmem⟩)=Real.pi:=by
         rcases F.hspec ⟨e.1,hmem⟩ with ⟨k', hk', -⟩ | ⟨-,-,-,-,hq', -⟩
         · exact absurd hk' (hnv k')
         · rw[hq'];exact wd_straight (F.hok ⟨e.1,hmem⟩).ne_p
       have hle:=Finset.single_le_sum (f:=fun s:AtV D.toRD9 V=>wd (F.p s) (F.q s))
         (fun s _=>(wd_pos (F.hok s)).le) (Finset.mem_univ ⟨e.1,hmem⟩)
       rw[hwd_e,hct] at hle;linarith[wd_lt_pi_of_crs_pos hcr]
   exact⟨hVint,e.1,e.2.1,e.2.2,σ,hSe,hσ0,hσ1,hV,hmem,hnv,hline⟩
theorem walkT_counts {N:ℕ} (D:CRD9 N) (idx:Fin N→ Equiv.Perm (Fin 3)) (hidx:∀ i k k', dist ((D.tile i).pts k) ((D.tile i).pts k') =
     dist (D.model.pts (idx i k)) (D.model.pts (idx i k')))
   {a b c:ℝ} (hS0:slen D 0=a) (hS1:slen D 1=b) (hS2:slen D 2=c)
   (hab:a≠b) (hbc:b≠c) (hac:a≠c)
   {d:V2} {U V:Plane} {L:List (Fin N×Plane×Plane)}
   (W:WalkT D.toRD9 d U V L):
   let p:=(L.filter (fun e=>decide (dist e.2.1 e.2.2=a))).length
   let q:=(L.filter (fun e=>decide (dist e.2.1 e.2.2=b))).length
   let r:=(L.filter (fun e=>decide (dist e.2.1 e.2.2=c))).length
   L.length=p+q+r ∧
   dist U V=(p:ℝ)*a+(q:ℝ)*b+(r:ℝ)*c:=by
 have hmem:∀ e∈L,dist e.2.1 e.2.2=a∨dist e.2.1 e.2.2=b∨dist e.2.1 e.2.2=c:=by
   intro e he;have:=side_len_mem D idx hidx (wms9 W e he)
   rwa[hS0,hS1,hS2] at this
 rw[←walkT_dist_sum W];clear W
 induction L with
 | nil=>simp
 | cons e L ih =>
   have ih' := ih (fun x hx=>hmem x (List.mem_cons_of_mem _ hx));rcases hmem e List.mem_cons_self with ha | hb | hc
   · simp only[List.length_cons,List.filter_cons,List.map_cons,List.sum_cons,ha,decide_true,↓reduceIte,decide_eq_true_iff,hab,hac];refine⟨by omega,?_⟩;push_cast;linarith[ih'.2]
   · simp only[List.length_cons,List.filter_cons,List.map_cons,List.sum_cons,hb,decide_true,↓reduceIte,decide_eq_true_iff,hab.symm,hbc];refine⟨by omega,?_⟩;push_cast;linarith[ih'.2]
   · simp only[List.length_cons,List.filter_cons,List.map_cons,List.sum_cons,hc,decide_true,↓reduceIte,decide_eq_true_iff,hac.symm,hbc.symm];refine⟨by omega,?_⟩;push_cast;linarith[ih'.2]
theorem sector_complement {N:ℕ} (D:CRD9 N) (idx:Fin N→ Equiv.Perm (Fin 3)) (hidxA:∀ i v,D.model.angleAt (idx i v)=(D.tile i).angleAt v) {α β:ℝ} (hα:¬ ∃ r:ℚ,α=(r:ℝ)*Real.pi) (hrel:3*α+2*β=Real.pi) (hA0:D.model.angleAt 0=α) (hA1:D.model.angleAt 1=β) (hA2:D.model.angleAt 2=2*α+β) {X:Plane} {κ:Type} [Fintype κ] (F:ExtFan D.toRD9 X κ) (Sout:Finset (AtV D.toRD9 X ⊕ κ)) (hvirt:∀ u:κ,Sum.inr u∈Sout) (hΘlt:2*Real.pi - ∑ s∈Sout,wd (Sum.elim F.p F.pe s) (Sum.elim F.q F.qe s) < Real.pi):
   let Sin:=(Finset.univ:Finset (AtV D.toRD9 X ⊕ κ)) \ Sout
   (∀ s∈Sin,∃ x:AtV D.toRD9 X,s=Sum.inl x∧0 < crs (F.p x) (F.q x)) ∧
   ∃ c0 c1 c2:ℕ,Sin.card=c0+c1+c2∧(c0:ℝ)*α+(c1:ℝ)*β+(c2:ℝ)*(2*α+β) =
       2*Real.pi - ∑ s∈Sout,wd (Sum.elim F.p F.pe s) (Sum.elim F.q F.qe s) ∧
     (∀ s∈Sin,∀ x:AtV D.toRD9 X,s=Sum.inl x→∃ k:Fin 3,(D.tile x.1).pts k=X∧((idx x.1 k=0∧1 ≤ c0)∨(idx x.1 k=1∧1 ≤ c1)∨(idx x.1 k=2∧1 ≤ c2))) ∧
     (c0=0→∀ s∈Sin,∀ x:AtV D.toRD9 X,s=Sum.inl x→∀ k,(D.tile x.1).pts k=X→ idx x.1 k≠0) ∧
     (c1=0→∀ s∈Sin,∀ x:AtV D.toRD9 X,s=Sum.inl x→∀ k,(D.tile x.1).pts k=X→ idx x.1 k≠1) ∧
     (c2=0→∀ s∈Sin,∀ x:AtV D.toRD9 X,s=Sum.inl x→∀ k,(D.tile x.1).pts k=X→ idx x.1 k≠2) ∧
     (c0=1→∀ s1∈Sin,∀ s2∈Sin,s1≠s2→∀ x1 x2:AtV D.toRD9 X,s1=Sum.inl x1→ s2=Sum.inl x2→∀ k1 k2,(D.tile x1.1).pts k1=X→(D.tile x2.1).pts k2=X→ idx x1.1 k1≠0∨idx x2.1 k2≠0):=by
 intro Sin;have hsum_in:∑ s∈Sin,wd (Sum.elim F.p F.pe s) (Sum.elim F.q F.qe s) =
     2*Real.pi - ∑ s∈Sout,wd (Sum.elim F.p F.pe s) (Sum.elim F.q F.qe s):=by
   have hsplit:=Finset.sum_sdiff (s₁:=Sout) (s₂:=Finset.univ)
     (f:=fun s=>wd (Sum.elim F.p F.pe s) (Sum.elim F.q F.qe s)) (Finset.subset_univ Sout)
   rw[Fintype.sum_sum_type] at hsplit;simp only[Sum.elim_inl,Sum.elim_inr] at hsplit;rw[F.hsum] at hsplit;linarith
 have hok_all:∀ s:AtV D.toRD9 X ⊕ κ,SecOK (Sum.elim F.p F.pe s) (Sum.elim F.q F.qe s):=by rintro (x | u);exact F.hok x;exact F.hokE u
 have hall_cor:∀ s∈Sin,∃ x:AtV D.toRD9 X,s=Sum.inl x∧0 < crs (F.p x) (F.q x):=by
   intro s hs;rcases s with x | u
   · refine⟨x,rfl,?_⟩
     rcases F.hspec x with ⟨k,hk,-⟩ | ⟨-,m', -,-,hq,-⟩
     · exact crs_pos_of_corner (F.hok x) (F.hspec x) ⟨k,hk⟩
     · exfalso;have hwd:wd (F.p x) (F.q x)=Real.pi:=by rw[hq];exact wd_straight (F.hok x).ne_p
       have hle:=Finset.single_le_sum (f:=fun s=>wd (Sum.elim F.p F.pe s) (Sum.elim F.q F.qe s))
         (fun t _=>(wd_pos (hok_all t)).le) hs
       simp only[Sum.elim_inl] at hle;linarith
   · exfalso;exact (Finset.mem_sdiff.mp hs).2 (hvirt u)
 have hlbl_ex:∀ s:AtV D.toRD9 X ⊕ κ,s∈Sin→∃(x:AtV D.toRD9 X) (k:Fin 3),s=Sum.inl x∧(D.tile x.1).pts k=X∧wd (F.p x) (F.q x)=D.model.angleAt (idx x.1 k):=by
   intro s hs;obtain⟨x,rfl,hcr⟩:=hall_cor s hs;rcases F.hspec x with ⟨k,hk,-⟩ | ⟨-,-,-,-,hq,-⟩
   · obtain⟨kk,fl,hkk,hp,hq⟩:=scd9 (F.hspec x) ⟨k,hk⟩
     have hwd:wd (F.p x) (F.q x)=D.model.angleAt (idx x.1 kk):=by
       rw[hidxA x.1 kk,hp,hq];have hcr' : 0 < crs (toV2 ((D.tile x.1).pts (armP kk fl) - X))
           (toV2 ((D.tile x.1).pts (armQ kk fl) - X)):=by rw[←hp,←hq];exact hcr
       set t:=x.1;have hneP:(D.tile t).pts (armP kk fl) - (D.tile t).pts kk≠0 :=
         sub_ne_zero.mpr (fun e=>armP_ne kk fl ((D.tile t).indep.injective e))
       have hneQ:(D.tile t).pts (armQ kk fl) - (D.tile t).pts kk≠0 :=
         sub_ne_zero.mpr (fun e=>armQ_ne kk fl ((D.tile t).indep.injective e))
       have hcr'' : 0 < crs (toV2 ((D.tile t).pts (armP kk fl) - (D.tile t).pts kk))
           (toV2 ((D.tile t).pts (armQ kk fl) - (D.tile t).pts kk)):=by rw[hkk];exact hcr'
       have hwdeq:wd (toV2 ((D.tile t).pts (armP kk fl) - X)) (toV2 ((D.tile t).pts (armQ kk fl) - X)) =
           wd (toV2 ((D.tile t).pts (armP kk fl) - (D.tile t).pts kk))
              (toV2 ((D.tile t).pts (armQ kk fl) - (D.tile t).pts kk)):=by rw[hkk]
       rw[hwdeq,wd_eq_angle hneP hneQ hcr''.le];unfold Tri.angleAt cornerAngle EuclideanGeometry.angle;simp only[vsub_eq_sub,armP,armQ]
       cases fl
       · simp
       · simp;exact InnerProductGeometry.angle_comm _ _
     exact⟨x,kk,rfl,hkk,hwd⟩
   · exfalso;rw[hq] at hcr;unfold crs at hcr;simp only at hcr;nlinarith
 let lbl:(AtV D.toRD9 X ⊕ κ)→ Fin 3:=fun s =>
   if hs:s∈Sin then idx (Classical.choose (hlbl_ex s hs)).1 (Classical.choose (Classical.choose_spec (hlbl_ex s hs))) else 0
 have hlbl_eq:∀ s (hs:s∈Sin) (x:AtV D.toRD9 X),s=Sum.inl x→∀ k,(D.tile x.1).pts k=X→ lbl s=idx x.1 k∧wd (F.p x) (F.q x)=D.model.angleAt (idx x.1 k):=by intro s hs x hsx k hk;dsimp only[lbl];rw[dif_pos hs];set x' := Classical.choose (hlbl_ex s hs);set k' := Classical.choose (Classical.choose_spec (hlbl_ex s hs));obtain⟨hsx', hk', hwd'⟩:=Classical.choose_spec (Classical.choose_spec (hlbl_ex s hs));have hxx:x' = x:=Sum.inl.inj (hsx'.symm.trans hsx);subst hxx;have hkk:k' = k:=(D.tile x'.1).indep.injective (hk'.trans hk.symm);subst hkk;exact⟨rfl,hwd'⟩
 set S0:=Sin.filter (fun s=>lbl s=0);set S1:=Sin.filter (fun s=>lbl s=1);set S2:=Sin.filter (fun s=>lbl s=2);refine⟨hall_cor,S0.card,S1.card,S2.card,?_,?_,?_,?_,?_,?_,?_⟩
 · have hpart:Sin=S0∪(S1∪S2):=by
     ext s;simp only[S0,S1,S2,Finset.mem_union,Finset.mem_filter];constructor
     · intro hs;generalize lbl s=w;fin_cases w<;>simp[hs]
     · rintro (⟨hs,-⟩ | ⟨hs,-⟩ | ⟨hs,-⟩)<;>exact hs
   have hd0:Disjoint S0 (S1∪S2):=by rw[Finset.disjoint_left];intro s h0 h12;simp only[S0,S1,S2,Finset.mem_union,Finset.mem_filter] at h0 h12;rcases h12 with ⟨-,h1⟩ | ⟨-,h2⟩<;>rw[h0.2] at*<;> simp at *
   have hd12:Disjoint S1 S2:=by rw[Finset.disjoint_left];intro s h1 h2;simp only[S1,S2,Finset.mem_filter] at h1 h2;rw[h1.2] at h2;simp at h2
   rw[hpart,Finset.card_union_of_disjoint hd0,Finset.card_union_of_disjoint hd12];omega
 · rw[←hsum_in]
   have hpart:Sin=S0∪(S1∪S2):=by
     ext s;simp only[S0,S1,S2,Finset.mem_union,Finset.mem_filter];constructor
     · intro hs;generalize lbl s=w;fin_cases w<;>simp[hs]
     · rintro (⟨hs,-⟩ | ⟨hs,-⟩ | ⟨hs,-⟩)<;>exact hs
   have hd0:Disjoint S0 (S1∪S2):=by rw[Finset.disjoint_left];intro s h0 h12;simp only[S0,S1,S2,Finset.mem_union,Finset.mem_filter] at h0 h12;rcases h12 with ⟨-,h1⟩ | ⟨-,h2⟩<;>rw[h0.2] at*<;> simp at *
   have hd12:Disjoint S1 S2:=by rw[Finset.disjoint_left];intro s h1 h2;simp only[S1,S2,Finset.mem_filter] at h1 h2;rw[h1.2] at h2;simp at h2
   have hsum_val:∀(l:Fin 3),∑ s∈Sin.filter (fun s=>lbl s=l),wd (Sum.elim F.p F.pe s) (Sum.elim F.q F.qe s) =
       ((Sin.filter (fun s=>lbl s=l)).card:ℝ)*D.model.angleAt l:=by
     intro l;rw[←nsmul_eq_mul,←Finset.sum_const];refine Finset.sum_congr rfl fun s hs=>?_
     obtain⟨hsSin,hls⟩:=Finset.mem_filter.mp hs;obtain⟨x,k,hsx,hk,hwd⟩:=hlbl_ex s hsSin;obtain⟨hlx,hwdx⟩:=hlbl_eq s hsSin x hsx k hk;rw[hsx];simp only[Sum.elim_inl];rw[hwdx,←hlx,hls]
   conv_rhs=>rw[hpart,Finset.sum_union hd0,Finset.sum_union hd12]
   rw[hsum_val 0,hsum_val 1,hsum_val 2,hA0,hA1,hA2];ring
 · intro s hs x hsx;obtain⟨x', k,hsx', hk,-⟩:=hlbl_ex s hs;have hxx:x' = x:=Sum.inl.inj (hsx'.symm.trans hsx);subst hxx;obtain⟨hlx,-⟩:=hlbl_eq s hs x' hsx k hk;refine⟨k,hk,?_⟩
   have hw' : idx x'.1 k=0∨idx x'.1 k=1∨idx x'.1 k=2:=by generalize idx x'.1 k=w;fin_cases w<;>simp
   rcases hw' with h0 | h1 | h2
   · exact Or.inl ⟨h0,Finset.card_pos.mpr ⟨s,Finset.mem_filter.mpr ⟨hs,hlx.trans h0⟩⟩⟩
   · exact Or.inr (Or.inl ⟨h1,Finset.card_pos.mpr ⟨s,Finset.mem_filter.mpr ⟨hs,hlx.trans h1⟩⟩⟩)
   · exact Or.inr (Or.inr ⟨h2,Finset.card_pos.mpr ⟨s,Finset.mem_filter.mpr ⟨hs,hlx.trans h2⟩⟩⟩)
 · intro hc0 s hs x hsx k hk hidx0;have hlx:=(hlbl_eq s hs x hsx k hk).1;have:0 < S0.card:=Finset.card_pos.mpr ⟨s,Finset.mem_filter.mpr ⟨hs,hlx.trans hidx0⟩⟩;omega
 · intro hc1 s hs x hsx k hk hidx1;have hlx:=(hlbl_eq s hs x hsx k hk).1;have:0 < S1.card:=Finset.card_pos.mpr ⟨s,Finset.mem_filter.mpr ⟨hs,hlx.trans hidx1⟩⟩;omega
 · intro hc2 s hs x hsx k hk hidx2;have hlx:=(hlbl_eq s hs x hsx k hk).1;have:0 < S2.card:=Finset.card_pos.mpr ⟨s,Finset.mem_filter.mpr ⟨hs,hlx.trans hidx2⟩⟩;omega
 · intro hc01 s1 hs1 s2 hs2 hne x1 x2 hsx1 hsx2 k1 k2 hk1 hk2
   by_contra hboth;push Not at hboth
   have hm1:s1∈S0:=Finset.mem_filter.mpr ⟨hs1,(hlbl_eq s1 hs1 x1 hsx1 k1 hk1).1.trans hboth.1⟩;have hm2:s2∈S0:=Finset.mem_filter.mpr ⟨hs2,(hlbl_eq s2 hs2 x2 hsx2 k2 hk2).1.trans hboth.2⟩;have hle:S0.card ≤ 1:=by omega
   exact hne (Finset.card_le_one.mp hle s1 hm1 s2 hm2)
end OMA.Leaf7Proof
namespace OMA.Leaf7Proof
open scoped Classical
open EM9 ED9 EG9
 ET9 ER9 EP9
 OMA.HalfFan
structure RunCtx (N:ℕ) where
 D:CRD9 N
 hF:HasFansC D.toRD9
 P:ConvPoly 3
 hreg:D.region=P.carrier
 idx:Fin N→ Equiv.Perm (Fin 3)
 hidx:∀ i k k', dist ((D.tile i).pts k) ((D.tile i).pts k') =
   dist (D.model.pts (idx i k)) (D.model.pts (idx i k'))
 hidxA:∀ i v,D.model.angleAt (idx i v)=(D.tile i).angleAt v
 α:ℝ
 β:ℝ
 a:ℝ
 b:ℝ
 c:ℝ
 hα:¬ ∃ r:ℚ,α=(r:ℝ)*Real.pi
 hrel:3*α+2*β=Real.pi
 hA0:D.model.angleAt 0=α
 hA1:D.model.angleAt 1=β
 hA2:D.model.angleAt 2=2*α+β
 hS0:slen D 0=a
 hS1:slen D 1=b
 hS2:slen D 2=c
 m:ℤ
 k:ℤ
 hm:0 < m
 hmk:m < k
 hcop:IsCoprime m k
 ha:a=m*k
 hb:b=k^2 - m^2
 hc:c=k^2
 hcorn_nogam:∀ j:Fin 3,cnt D idx (P.v j) 2=0
namespace RunCtx
variable {N:ℕ} (C:RunCtx N)
def xPt (U vC vB:Plane) (u v:ℕ):Plane:=U+(u:ℝ)•vC+(v:ℝ)•vB
def Lat (U vC vB:Plane):Prop :=
 0 < crs (toV2 vC) (toV2 vB)∧‖vC‖=C.c∧‖vB‖=C.b∧‖vC - vB‖=C.a
def HD9 (U vC vB:Plane) (i j:ℕ):Prop :=
 ∃(t:Fin N) (v0 v1 v2:Fin 3),C.idx t v0=0∧C.idx t v1=1∧C.idx t v2=2∧(C.D.tile t).pts v0=xPt U vC vB i j∧(C.D.tile t).pts v1=xPt U vC vB (i+1) j∧(C.D.tile t).pts v2=xPt U vC vB i (j+1)
def HN9 (U vC vB:Plane) (i j:ℕ):Prop :=
 ∃(t:Fin N) (v0 v1 v2:Fin 3),C.idx t v0=0∧C.idx t v1=1∧C.idx t v2=2∧(C.D.tile t).pts v0=xPt U vC vB (i+1) (j+1)∧(C.D.tile t).pts v1=xPt U vC vB i (j+1)∧(C.D.tile t).pts v2=xPt U vC vB (i+1) j
def HT9 (U vC vB:Plane) (s r:ℕ):Prop :=
 (∀ i j,j < r→ i+j < s→ C.HD9 U vC vB i j) ∧
 (∀ i j,j < r→ i+j+1 < s→ C.HN9 U vC vB i j)
def IS9 (sideIdx:Fin 3) (V:Plane):Prop :=
 V=C.P.v (sideIdx+1) ∨
 ∃(t:Fin N) (u2:Plane) (v0:Fin 3),TriStep (C.D.tile t) (toV2 (C.P.e sideIdx)) V u2∧(C.D.tile t).pts v0=V∧C.idx t v0=2
def IR9 (sideIdx:Fin 3) (U vC vB:Plane) (n:ℕ):Prop :=
 C.Lat U vC vB∧0 < n∧(n:ℤ) < C.k ∧
 Par (toV2 vC) (toV2 (C.P.e sideIdx)) ∧
 (∀ j ≤ n,xPt U vC vB j 0∈segment ℝ (C.P.v sideIdx) (C.P.v (sideIdx+1))) ∧
 (∀ j < n,∃ t:Fin N,TriStep (C.D.tile t) (toV2 (C.P.e sideIdx)) (xPt U vC vB j 0) (xPt U vC vB (j+1) 0)) ∧
 C.HD9 U vC vB 0 0 ∧
 C.IS9 sideIdx (xPt U vC vB n 0)
theorem hα_pos : 0 < C.α := by rw [← C.hA0]; exact model_angle_pos' C.D 0
theorem hβ_pos : 0 < C.β := by rw [← C.hA1]; exact model_angle_pos' C.D 1
theorem hγ_gt_half_pi : Real.pi / 2 < 2 * C.α + C.β := by linarith [C.hrel, C.hα_pos]
theorem ha_pos:0 < C.a:=by rw[←C.hS0];exact slen_pos C.D 0
theorem hb_pos:0 < C.b:=by rw[←C.hS1];exact slen_pos C.D 1
theorem hc_pos:0 < C.c:=by rw[←C.hS2];exact slen_pos C.D 2
theorem sides_ne:C.a≠C.b∧C.b≠C.c∧C.a≠C.c:=by rw[C.ha,C.hb,C.hc];exact sides_distinct_mk C.hm C.hmk C.hcop
theorem int_indep (x y:ℤ) (h:(x:ℝ)*C.α+(y:ℝ)*C.β=0):x=0∧y=0:=by
 have heq:(((2*x - 3*y:ℤ):ℝ))*C.α=(((-3*y:ℤ):ℝ))*(Real.pi/3):=by push_cast;linear_combination 2*h - (y:ℝ)*C.hrel
 have:=irr_coeff C.hα (2*x - 3*y) (-3*y) heq;omega
theorem xPt_sub (U vC vB:Plane) (u1 v1 u2 v2:ℕ):
   xPt U vC vB u1 v1 - xPt U vC vB u2 v2 =
     ((u1:ℝ) - u2)•vC+((v1:ℝ) - v2)•vB:=by
 unfold xPt;module
theorem xPt_inj {U vC vB:Plane} (hL:C.Lat U vC vB) {u1 v1 u2 v2:ℕ} (h:xPt U vC vB u1 v1=xPt U vC vB u2 v2):u1=u2∧v1=v2:=by
 have h0:((u1:ℝ) - u2)•vC+((v1:ℝ) - v2)•vB=0:=by rw[←xPt_sub,h,sub_self]
 have hcrC:((v1:ℝ) - v2)*crs (toV2 vC) (toV2 vB)=0:=by have hx:=congrArg (fun w:Plane=>crs (toV2 vC) (toV2 w)) h0;simp only[crs,toV2,PiLp.add_apply,PiLp.smul_apply,PiLp.zero_apply,smul_eq_mul] at hx ⊢;linear_combination hx
 have hv:(v1:ℝ)=v2:=sub_eq_zero.mp ((mul_eq_zero.mp hcrC).resolve_right hL.1.ne');have hcrB:((u1:ℝ) - u2)*crs (toV2 vC) (toV2 vB)=0:=by have hx:=congrArg (fun w:Plane=>crs (toV2 w) (toV2 vB)) h0;simp only[crs,toV2,PiLp.add_apply,PiLp.smul_apply,PiLp.zero_apply,smul_eq_mul] at hx ⊢;linear_combination hx
 have hu:(u1:ℝ)=u2:=sub_eq_zero.mp ((mul_eq_zero.mp hcrB).resolve_right hL.1.ne');exact⟨by exact_mod_cast hu,by exact_mod_cast hv⟩
theorem vC_ne_zero {U vC vB:Plane} (hL:C.Lat U vC vB):toV2 vC≠0:=by intro h;have h1:=hL.1;rw[h] at h1;unfold crs at h1;simp at h1
theorem vB_ne_zero {U vC vB:Plane} (hL:C.Lat U vC vB):toV2 vB≠0:=by intro h;have h1:=hL.1;rw[h] at h1;unfold crs at h1;simp at h1
theorem vCB_ne_zero {U vC vB:Plane} (hL:C.Lat U vC vB):toV2 (vC - vB)≠0:=by
 intro h;have h1:crs (toV2 (vC - vB)) (toV2 vB)=crs (toV2 vC) (toV2 vB):=by unfold crs toV2;simp only[PiLp.sub_apply];ring
 rw[h] at h1;unfold crs at h1;simp at h1;have hpos:=hL.1;unfold crs at hpos;linarith
theorem tse9 (t:Fin N) {u v w:Fin 3} (huv:u≠v) (huw:u≠w) (hvw:v≠w):
   dist ((C.D.tile t).pts u) ((C.D.tile t).pts v)=slen C.D (C.idx t w):=by
 rw[C.hidx];exact dod9 C.D.model ((C.idx t).injective.ne huv)
   ((C.idx t).injective.ne huw) ((C.idx t).injective.ne hvw)
theorem delta_of_alpha_step {U vC vB:Plane} (hL:C.Lat U vC vB) {i j:ℕ} {t:Fin N} (hS:TriStep (C.D.tile t) (toV2 vC) (xPt U vC vB i j) (xPt U vC vB (i+1) j)) {v0:Fin 3} (hv0:(C.D.tile t).pts v0=xPt U vC vB i j) (hi0:C.idx t v0=0):
   C.HD9 U vC vB i j:=by
 obtain⟨kk,f,g,hk,hf,hfk,hgk,hgf,-,hleft⟩:=id hS;have hk_eq:kk=v0:=(C.D.tile t).indep.injective (hk.trans hv0.symm);subst hk_eq;have hdist_c:dist (xPt U vC vB i j) (xPt U vC vB (i+1) j)=C.c:=by rw[dist_comm,dist_eq_norm,xPt_sub];push_cast;simp[hL.2.1]
 have hg2:C.idx t g=2:=by
   have hd:=C.tse9 t hfk.symm hgk.symm hgf.symm;rw[hk,hf,hdist_c] at hd;have hne:=C.sides_ne;have hw:C.idx t g=0∨C.idx t g=1∨C.idx t g=2:=by generalize C.idx t g=w;fin_cases w<;>simp
   rcases hw with h0 | h1 | h2
   · rw[h0,C.hS0] at hd;exact absurd hd.symm hne.2.2
   · rw[h1,C.hS1] at hd;exact absurd hd.symm hne.2.1
   · exact h2
 have hf1:C.idx t f=1:=by
   have h1:=(C.idx t).injective.ne hfk;have h2:=(C.idx t).injective.ne hgf;rw[hi0] at h1;rw[hg2] at h2
   generalize C.idx t f=w at h1 h2;fin_cases w<;>simp_all
 have hg_pt:(C.D.tile t).pts g=xPt U vC vB i (j+1):=by
   apply pt_eq_of_dist_crs_pos (A:=xPt U vC vB i j) (B:=xPt U vC vB (i+1) j)
   · intro heq;have:=(C.xPt_inj hL heq).1;omega
   · have hd:=C.tse9 t hgk.symm hfk.symm hgf;rw[hk,hf1,C.hS1] at hd;rw[hd,dist_comm,dist_eq_norm,xPt_sub];push_cast;simp[hL.2.2.1]
   · have hd:=C.tse9 t hgf.symm hfk hgk;rw[hf,hi0,C.hS0] at hd;rw[hd,dist_comm,dist_eq_norm,xPt_sub];push_cast;have hsub:((i:ℝ) - ((i:ℝ)+1))•vC+(((j:ℝ)+1) - (j:ℝ))•vB=-(vC - vB):=by module
     rw[hsub,norm_neg,hL.2.2.2]
   · have hsub:xPt U vC vB (i+1) j - xPt U vC vB i j=vC:=by rw[xPt_sub];push_cast;module
     rw[hsub];exact hleft
   · have h1:xPt U vC vB (i+1) j - xPt U vC vB i j=vC:=by rw[xPt_sub];push_cast;module
     have h2:xPt U vC vB i (j+1) - xPt U vC vB i j=vB:=by rw[xPt_sub];push_cast;module
     rw[h1,h2];exact hL.1
 exact⟨t,kk,f,g,hi0,hf1,hg2,hk,hf,hg_pt⟩
theorem nabla_of_slant_step {U vC vB:Plane} (hL:C.Lat U vC vB) {i j:ℕ} {t:Fin N} (hS:TriStep (C.D.tile t) (toV2 (vC - vB)) (xPt U vC vB i (j+1)) (xPt U vC vB (i+1) j)) {v1 v2:Fin 3} (hv1:(C.D.tile t).pts v1=xPt U vC vB i (j+1)) (hi1:C.idx t v1=1) (hv2:(C.D.tile t).pts v2=xPt U vC vB (i+1) j) (hi2:C.idx t v2=2):
   C.HN9 U vC vB i j:=by
 obtain⟨kk,f,g,hk,hf,hfk,hgk,hgf,-,hleft⟩:=id hS;have hk_eq:kk=v1:=(C.D.tile t).indep.injective (hk.trans hv1.symm);have hf_eq:f=v2:=(C.D.tile t).indep.injective (hf.trans hv2.symm);subst hk_eq;subst hf_eq;have hg0:C.idx t g=0:=by
   have h1:=(C.idx t).injective.ne hgk;have h2:=(C.idx t).injective.ne hgf;rw[hi1] at h1;rw[hi2] at h2
   generalize C.idx t g=w at h1 h2;fin_cases w<;>simp_all
 have hg_pt:(C.D.tile t).pts g=xPt U vC vB (i+1) (j+1):=by
   apply pt_eq_of_dist_crs_pos (A:=xPt U vC vB i (j+1)) (B:=xPt U vC vB (i+1) j)
   · intro heq;have:=(C.xPt_inj hL heq).1;omega
   · have hd:=C.tse9 t hgk.symm hfk.symm hgf;rw[hk,hi2,C.hS2] at hd;rw[hd,dist_comm,dist_eq_norm,xPt_sub];push_cast;simp[hL.2.1]
   · have hd:=C.tse9 t hgf.symm hfk hgk;rw[hf,hi1,C.hS1] at hd;rw[hd,dist_comm,dist_eq_norm,xPt_sub];push_cast;simp[hL.2.2.1]
   · have hsub:xPt U vC vB (i+1) j - xPt U vC vB i (j+1)=vC - vB:=by rw[xPt_sub];push_cast;module
     rw[hsub];exact hleft
   · have h1:xPt U vC vB (i+1) j - xPt U vC vB i (j+1)=vC - vB:=by rw[xPt_sub];push_cast;module
     have h2:xPt U vC vB (i+1) (j+1) - xPt U vC vB i (j+1)=vC:=by rw[xPt_sub];push_cast;module
     rw[h1,h2];unfold crs toV2;simp only[PiLp.sub_apply];have:=hL.1;unfold crs toV2 at this;linarith
 exact⟨t,g,kk,f,hg0,hi1,hi2,hg_pt,hk,hf⟩
theorem delta_step_slant_R {U vC vB:Plane} (hL:C.Lat U vC vB) {i j:ℕ} (h:C.HD9 U vC vB i j):
   ∃ t,TriStep (C.D.tile t) (neg2 (toV2 (vC - vB))) (xPt U vC vB (i+1) j) (xPt U vC vB i (j+1)):=by
 obtain⟨t,v0,v1,v2,i0,i1,i2,p0,p1,p2⟩:=h;have h12:v2≠v1:=fun e=>by rw[e,i1] at i2;simp at i2
 have h01:v0≠v1:=fun e=>by rw[e,i1] at i0;simp at i0
 have h02:v0≠v2:=fun e=>by rw[e,i2] at i0;simp at i0
 refine⟨t,v1,v2,v0,p1,p2,h12,h01,h02,?_,?_⟩
 · have hsub:xPt U vC vB i (j+1) - xPt U vC vB (i+1) j=-(vC - vB):=by rw[xPt_sub];push_cast;module
   rw[hsub];have e:toV2 (-(vC - vB))=neg2 (toV2 (vC - vB)):=by unfold toV2 neg2;ext<;>simp
   rw[e];exact par_refl (fun h0=>C.vCB_ne_zero hL (by
     have a:=congrArg Prod.fst h0;have b:=congrArg Prod.snd h0;simp only[neg2,Prod.fst_zero,Prod.snd_zero,neg_eq_zero] at a b;exact Prod.ext a b))
 · rw[p0];have hsub:xPt U vC vB i j - xPt U vC vB (i+1) j=-vC:=by rw[xPt_sub];push_cast;module
   rw[hsub];unfold crs neg2 toV2;simp only[PiLp.sub_apply,PiLp.neg_apply];have:=hL.1;unfold crs toV2 at this;linarith
theorem delta_step_b_R {U vC vB:Plane} (hL:C.Lat U vC vB) {i j:ℕ} (h:C.HD9 U vC vB i j):
   ∃ t,TriStep (C.D.tile t) (neg2 (toV2 vB)) (xPt U vC vB i (j+1)) (xPt U vC vB i j):=by
 obtain⟨t,v0,v1,v2,i0,i1,i2,p0,p1,p2⟩:=h;have h02:v0≠v2:=fun e=>by rw[e,i2] at i0;simp at i0
 have h12:v1≠v2:=fun e=>by rw[e,i2] at i1;simp at i1
 have h10:v1≠v0:=fun e=>by rw[e,i0] at i1;simp at i1
 refine⟨t,v2,v0,v1,p2,p0,h02,h12,h10,?_,?_⟩
 · have hsub:xPt U vC vB i j - xPt U vC vB i (j+1)=-vB:=by rw[xPt_sub];push_cast;module
   rw[hsub];have e:toV2 (-vB)=neg2 (toV2 vB):=by unfold toV2 neg2;ext<;>simp
   rw[e];exact par_refl (fun h0=>C.vB_ne_zero hL (by
     have a:=congrArg Prod.fst h0;have b:=congrArg Prod.snd h0;simp only[neg2,Prod.fst_zero,Prod.snd_zero,neg_eq_zero] at a b;exact Prod.ext a b))
 · rw[p1];have hsub:xPt U vC vB (i+1) j - xPt U vC vB i (j+1)=vC - vB:=by rw[xPt_sub];push_cast;module
   rw[hsub];unfold crs neg2 toV2;simp only[PiLp.sub_apply];have:=hL.1;unfold crs toV2 at this;linarith
theorem nabla_step_c_R {U vC vB:Plane} (hL:C.Lat U vC vB) {i j:ℕ} (h:C.HN9 U vC vB i j):
   ∃ t,TriStep (C.D.tile t) (neg2 (toV2 vC)) (xPt U vC vB (i+1) (j+1)) (xPt U vC vB i (j+1)):=by
 obtain⟨t,v0,v1,v2,i0,i1,i2,p0,p1,p2⟩:=h;have h10:v1≠v0:=fun e=>by rw[e,i0] at i1;simp at i1
 have h20:v2≠v0:=fun e=>by rw[e,i0] at i2;simp at i2
 have h21:v2≠v1:=fun e=>by rw[e,i1] at i2;simp at i2
 refine⟨t,v0,v1,v2,p0,p1,h10,h20,h21,?_,?_⟩
 · have hsub:xPt U vC vB i (j+1) - xPt U vC vB (i+1) (j+1)=-vC:=by rw[xPt_sub];push_cast;module
   rw[hsub];have e:toV2 (-vC)=neg2 (toV2 vC):=by unfold toV2 neg2;ext<;>simp
   rw[e];exact par_refl (fun h0=>C.vC_ne_zero hL (by
     have a:=congrArg Prod.fst h0;have b:=congrArg Prod.snd h0;simp only[neg2,Prod.fst_zero,Prod.snd_zero,neg_eq_zero] at a b;exact Prod.ext a b))
 · rw[p2];have hsub:xPt U vC vB (i+1) j - xPt U vC vB (i+1) (j+1)=-vB:=by rw[xPt_sub];push_cast;module
   rw[hsub];unfold crs neg2 toV2;simp only[PiLp.neg_apply];have:=hL.1;unfold crs toV2 at this;linarith
theorem walkR_of_delta_slant {U vC vB:Plane} (hL:C.Lat U vC vB) (s:ℕ):
   ∀(r:ℕ),r ≤ s→(∀ j < r,C.HD9 U vC vB (s - 1 - j) j) →
   ∃ LR,WalkR C.D.toRD9 (toV2 (vC - vB)) (xPt U vC vB (s - r) r) (xPt U vC vB s 0) LR∧(0 < r→ LR≠[]):=by
 intro r
 induction r with
 | zero=>intro _ _;exact⟨[],WalkR.nil _,fun h=>absurd h (lt_irrefl 0)⟩
 | succ r ih =>
   intro hrs hdel;obtain⟨LR', WR', -⟩:=ih (by omega) (fun j hj=>hdel j (by omega))
   obtain⟨t,hS⟩:=C.delta_step_slant_R hL (hdel r (by omega))
   have e1:s - 1 - r+1=s - r:=by omega
   have e2:s - 1 - r=s - (r+1):=by omega
   rw[e1,e2] at hS;exact⟨(t,xPt U vC vB (s - (r+1)) (r+1),xPt U vC vB (s - r) r)::LR', WalkR.cons hS WR', fun _=>List.cons_ne_nil _ _⟩
theorem walkR_of_nabla_row {U vC vB:Plane} (hL:C.Lat U vC vB) (r:ℕ) (hr:1 ≤ r) (mEnd:ℕ):
   ∀(len:ℕ),len ≤ mEnd→(∀ i,mEnd - len ≤ i→ i < mEnd→ C.HN9 U vC vB i (r - 1)) →
   ∃ LR,WalkR C.D.toRD9 (toV2 vC) (xPt U vC vB (mEnd - len) r) (xPt U vC vB mEnd r) LR∧(0 < len→ LR≠[]):=by
 intro len
 induction len with
 | zero=>intro _ _;exact⟨[],WalkR.nil _,fun h=>absurd h (lt_irrefl 0)⟩
 | succ len ih =>
   intro hle hnab;obtain⟨LR', WR', -⟩:=ih (by omega) (fun i hi1 hi2=>hnab i (by omega) hi2)
   obtain⟨t,hS⟩:=C.nabla_step_c_R hL (hnab (mEnd - (len+1)) (by omega) (by omega))
   have e1:mEnd - (len+1)+1=mEnd - len:=by omega
   have e2:r - 1+1=r:=by omega
   rw[e1,e2] at hS;exact⟨(t,xPt U vC vB (mEnd - (len+1)) r,xPt U vC vB (mEnd - len) r)::LR', WalkR.cons hS WR', fun _=>List.cons_ne_nil _ _⟩
theorem walkR_of_delta_b {U vC vB:Plane} (hL:C.Lat U vC vB) (w:ℕ):
   ∀(len:ℕ),len ≤ w→(∀ j,w - len ≤ j→ j < w→ C.HD9 U vC vB 0 j) →
   ∃ LR,WalkR C.D.toRD9 (toV2 vB) (xPt U vC vB 0 (w - len)) (xPt U vC vB 0 w) LR∧(0 < len→ LR≠[]):=by
 intro len
 induction len with
 | zero=>intro _ _;exact⟨[],WalkR.nil _,fun h=>absurd h (lt_irrefl 0)⟩
 | succ len ih =>
   intro hle hdel;obtain⟨LR', WR', -⟩:=ih (by omega) (fun j hj1 hj2=>hdel j (by omega) hj2)
   obtain⟨t,hS⟩:=C.delta_step_b_R hL (hdel (w - (len+1)) (by omega) (by omega))
   have e1:w - (len+1)+1=w - len:=by omega
   rw[e1] at hS;exact⟨(t,xPt U vC vB 0 (w - (len+1)),xPt U vC vB 0 (w - len))::LR', WalkR.cons hS WR', fun _=>List.cons_ne_nil _ _⟩
end RunCtx
end OMA.Leaf7Proof
namespace OMA.Leaf7Proof
open scoped Classical
open EM9 ED9 EG9
 ET9 ER9 EP9
 OMA.HalfFan
namespace RunCtx
variable {N:ℕ} (C:RunCtx N)
theorem pt_eq_of_par_dist {A B v:Plane} (hpar:Par (toV2 (B - A)) (toV2 v)) (hd:dist A B=‖v‖):B=A+v:=by
 obtain⟨c,hc,hce⟩:=hpar.smul;have hBA:B - A=c•v:=by
   apply pt_ext
   · have:=congrArg Prod.fst hce;simpa[toV2] using this
   · have:=congrArg Prod.snd hce;simpa[toV2] using this
 have hv0:‖v‖≠0:=by intro h0;have hvz:v=0:=norm_eq_zero.mp h0;have hne:=hpar.ne_right;apply hne;rw[hvz];rfl
 have hc1:c=1:=by
   have hn:‖B - A‖=‖v‖:=by rw[←dist_eq_norm,dist_comm];exact hd
   rw[hBA,norm_smul,Real.norm_of_nonneg hc.le] at hn;exact mul_right_cancel₀ hv0 (by linarith)
 rw[hc1,one_smul] at hBA
 calc B=A+(B - A):=by abel
   _ = A+v:=by rw[hBA]
theorem woc9 {X:Plane} {κ:Type} [Fintype κ] (F:ExtFan C.D.toRD9 X κ) {t:Fin N} {v:Fin 3} (hv:(C.D.tile t).pts v=X):
   wd (F.p ⟨t,vertex_mem hv⟩) (F.q ⟨t,vertex_mem hv⟩)=C.D.model.angleAt (C.idx t v):=by
 set x:AtV C.D.toRD9 X:=⟨t,vertex_mem hv⟩;obtain⟨kk,fl,hkk,hp,hq⟩:=scd9 (F.hspec x) ⟨v,hv⟩;have hkv:kk=v:=(C.D.tile t).indep.injective (hkk.trans hv.symm);subst hkv;have hcr:0 < crs (F.p x) (F.q x):=crs_pos_of_corner (F.hok x) (F.hspec x) ⟨kk,hkk⟩;rw[C.hidxA t kk,hp,hq];have hcr' : 0 < crs (toV2 ((C.D.tile t).pts (armP kk fl) - X)) (toV2 ((C.D.tile t).pts (armQ kk fl) - X)):=by rw[←hp,←hq];exact hcr
 have hcr'' : 0 < crs (toV2 ((C.D.tile t).pts (armP kk fl) - (C.D.tile t).pts kk))
     (toV2 ((C.D.tile t).pts (armQ kk fl) - (C.D.tile t).pts kk)):=by rw[hkk];exact hcr'
 have hwdeq:wd (toV2 ((C.D.tile t).pts (armP kk fl) - X)) (toV2 ((C.D.tile t).pts (armQ kk fl) - X)) =
     wd (toV2 ((C.D.tile t).pts (armP kk fl) - (C.D.tile t).pts kk))
        (toV2 ((C.D.tile t).pts (armQ kk fl) - (C.D.tile t).pts kk)):=by rw[hkk]
 have hneP:(C.D.tile t).pts (armP kk fl) - (C.D.tile t).pts kk≠0 :=
   sub_ne_zero.mpr (fun e=>armP_ne kk fl ((C.D.tile t).indep.injective e))
 have hneQ:(C.D.tile t).pts (armQ kk fl) - (C.D.tile t).pts kk≠0 :=
   sub_ne_zero.mpr (fun e=>armQ_ne kk fl ((C.D.tile t).indep.injective e))
 rw[hwdeq,wd_eq_angle hneP hneQ hcr''.le];unfold Tri.angleAt cornerAngle EuclideanGeometry.angle;simp only[vsub_eq_sub,armP,armQ]
 cases fl
 · simp
 · simp;exact InnerProductGeometry.angle_comm _ _
theorem wd_of_straddle {X:Plane} {κ:Type} [Fintype κ] (F:ExtFan C.D.toRD9 X κ) {t:Fin N} (hmem:X∈(C.D.tile t).carrier) (hnv:∀ k,(C.D.tile t).pts k≠X):
   wd (F.p ⟨t,hmem⟩) (F.q ⟨t,hmem⟩)=Real.pi:=by
 set x:AtV C.D.toRD9 X:=⟨t,hmem⟩;rcases F.hspec x with ⟨k,hk,-⟩ | ⟨-,-,-,-,hq,-⟩
 · exact absurd hk (hnv k)
 · rw[hq];exact wd_straight (F.hok x).ne_p
theorem cpq9 {X:Plane} {κ:Type} [Fintype κ] (F:ExtFan C.D.toRD9 X κ) {t:Fin N} {v0 v1 v2:Fin 3} (h01:v0≠v1) (h02:v0≠v2) (h12:v1≠v2) {u w:Plane} (hv0:(C.D.tile t).pts v0=X) (hv1:(C.D.tile t).pts v1 - X=u) (hv2:(C.D.tile t).pts v2 - X=w) (hcr:0 < crs (toV2 u) (toV2 w)):
   F.p ⟨t,vertex_mem hv0⟩=toV2 u∧F.q ⟨t,vertex_mem hv0⟩=toV2 w:=by
 set x:AtV C.D.toRD9 X:=⟨t,vertex_mem hv0⟩;obtain⟨kk,fl,hkk,hp,hq⟩:=scd9 (F.hspec x) ⟨v0,hv0⟩;have hkv:kk=v0:=(C.D.tile t).indep.injective (hkk.trans hv0.symm);subst hkv;have hcrF:0 < crs (F.p x) (F.q x):=crs_pos_of_corner (F.hok x) (F.hspec x) ⟨kk,hkk⟩;have hcases:(armP kk fl=v1∧armQ kk fl=v2)∨(armP kk fl=v2∧armQ kk fl=v1):=by
   have haP:armP kk fl≠kk:=armP_ne kk fl;have haQ:armQ kk fl≠kk:=armQ_ne kk fl;have haPQ:armP kk fl≠armQ kk fl:=armPQ_ne kk fl;have h1:(armP kk fl).val≠kk.val:=fun e=>haP (Fin.ext e);have h2:(armQ kk fl).val≠kk.val:=fun e=>haQ (Fin.ext e);have h3:(armP kk fl).val≠(armQ kk fl).val:=fun e=>haPQ (Fin.ext e);have h4:kk.val≠v1.val:=fun e=>h01 (Fin.ext e);have h5:kk.val≠v2.val:=fun e=>h02 (Fin.ext e);have h6:v1.val≠v2.val:=fun e=>h12 (Fin.ext e);have hor:((armP kk fl).val=v1.val∧(armQ kk fl).val=v2.val)∨((armP kk fl).val=v2.val∧(armQ kk fl).val=v1.val):=by omega
   rcases hor with ⟨e1,e2⟩ | ⟨e1,e2⟩
   · exact Or.inl ⟨Fin.ext e1,Fin.ext e2⟩
   · exact Or.inr ⟨Fin.ext e1,Fin.ext e2⟩
 rcases hcases with ⟨eP,eQ⟩ | ⟨eP,eQ⟩
 · rw[eP,hv1] at hp;rw[eQ,hv2] at hq;exact⟨hp,hq⟩
 · exfalso;rw[eP,hv2] at hp;rw[eQ,hv1] at hq;rw[hp,hq] at hcrF;unfold crs at hcr hcrF;linarith
theorem next_in_sin {X:Plane} {κ:Type} [Fintype κ] (F:ExtFan C.D.toRD9 X κ) (Sout:Finset (AtV C.D.toRD9 X ⊕ κ)) (hvirt:∀ u:κ,Sum.inr u∈Sout) {sPrev:AtV C.D.toRD9 X ⊕ κ} {d:V2} (hq:Par (Sum.elim F.q F.qe sPrev) d) (hno:∀ s∈Sout,¬ Par (Sum.elim F.p F.pe s) d):
   ∃ x:AtV C.D.toRD9 X,Sum.inl x∈(Finset.univ:Finset (AtV C.D.toRD9 X ⊕ κ)) \ Sout∧Par (F.p x) d:=by
 obtain⟨j0,-,hj0⟩:=F.hsurj sPrev;have hP:=F.hP j0;rw[hj0] at hP;have hpd:Par (Sum.elim F.p F.pe (F.e (j0+1))) d:=hP.trans hq;have hnotout:F.e (j0+1)∉Sout:=fun hm=>hno _ hm hpd;rcases hn:F.e (j0+1) with x | u
 · rw[hn] at hpd hnotout;exact⟨x,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hnotout⟩,hpd⟩
 · rw[hn] at hnotout;exact absurd (hvirt u) hnotout
theorem par_ne_crs {u v:V2} (h:crs u v≠0):¬ Par u v:=fun hp=>h hp.1
theorem step_ne_of_adj {d:V2} {t1 t2:Fin N} {A B C' : Plane} (hS1:TriStep (C.D.tile t1) d A B) (hS2:TriStep (C.D.tile t2) d B C'):t1≠t2:=by
 rintro rfl
 obtain⟨k1,f1,g1,hk1,hf1,hfk1,hgk1,hgf1,hpar1,hleft1⟩:=id hS1;obtain⟨k2,f2,-,hk2,hf2,hfk2,-,-,hpar2,-⟩:=id hS2;have hf1k2:f1=k2:=(C.D.tile t1).indep.injective (hf1.trans hk2.symm);subst hf1k2;obtain⟨c1,hc1,h1⟩:=hpar1.smul;obtain⟨c2,hc2,h2⟩:=hpar2.smul;have hfk:f2=k1∨f2=g1:=by
   have e1:f1.val≠k1.val:=fun e=>hfk1 (Fin.ext e);have e2:g1.val≠k1.val:=fun e=>hgk1 (Fin.ext e);have e3:g1.val≠f1.val:=fun e=>hgf1 (Fin.ext e);have e4:f2.val≠f1.val:=fun e=>hfk2 (Fin.ext e);have hor:f2.val=k1.val∨f2.val=g1.val:=by omega
   rcases hor with h | h;exact Or.inl (Fin.ext h);exact Or.inr (Fin.ext h)
 rcases hfk with hf2k1 | hf2g1
 · have hCA:C' = A:=by rw[←hf2,hf2k1,hk1]
   rw[hCA] at h2;have h1x:=congrArg Prod.fst h1;have h1y:=congrArg Prod.snd h1;have h2x:=congrArg Prod.fst h2;have h2y:=congrArg Prod.snd h2;simp only[toV2,PiLp.sub_apply] at h1x h1y h2x h2y;have hd0:=hpar1.ne_right;exact hd0 (Prod.ext ((mul_eq_zero.mp (by linarith:(c1+c2)*d.1=0)).resolve_left (by linarith))
                       ((mul_eq_zero.mp (by linarith:(c1+c2)*d.2=0)).resolve_left (by linarith)))
 · have hCg:C' = (C.D.tile t1).pts g1:=by rw[←hf2,hf2g1]
   rw[hCg] at h2;have h1x:=congrArg Prod.fst h1;have h1y:=congrArg Prod.snd h1;have h2x:=congrArg Prod.fst h2;have h2y:=congrArg Prod.snd h2;simp only[toV2,PiLp.sub_apply] at h1x h1y h2x h2y;unfold crs toV2 at hleft1;simp only[PiLp.sub_apply] at hleft1;have hg0:(C.D.tile t1).pts g1 0 - A 0=(c1+c2)*d.1:=by linarith
   have hg1' : (C.D.tile t1).pts g1 1 - A 1=(c1+c2)*d.2:=by linarith
   rw[hg0,hg1'] at hleft1;nlinarith
theorem nti9 {t1 t2:Fin N} {v1 v2:Fin 3} {X:Plane} (h1:(C.D.tile t1).pts v1=X) (h2:(C.D.tile t2).pts v2=X) (hne:C.idx t1 v1≠C.idx t2 v2):t1≠t2:=by rintro rfl;exact hne (congrArg (C.idx t1) ((C.D.tile t1).indep.injective (h1.trans h2.symm)))
theorem ne_tile_of_crs {t1 t2:Fin N} {X:Plane} {d:V2} {v1 v2:Fin 3} (h1:(C.D.tile t1).pts v1=X) (h2:(C.D.tile t2).pts v2=X) (hl1:∀ k,0 ≤ crs d (toV2 ((C.D.tile t1).pts k - X))) (hl2:∃ k,crs d (toV2 ((C.D.tile t2).pts k - X)) < 0):t1≠t2:=by rintro rfl;obtain⟨k,hk⟩:=hl2;linarith[hl1 k]
theorem ne_tile_of_straddle {t1 t2:Fin N} {X:Plane} {v:Fin 3} (h1:(C.D.tile t1).pts v=X) (h2:∀ k,(C.D.tile t2).pts k≠X):t1≠t2:=by rintro rfl;exact h2 v h1
theorem seg_not_interior (sideIdx:Fin 3) {X:Plane} (hseg:X∈segment ℝ (C.P.v sideIdx) (C.P.v (sideIdx+1))):
   X∉interior C.D.region:=by
 intro hint;rw[C.hreg] at hint;obtain⟨r,hr,hball⟩:=Metric.isOpen_iff.mp isOpen_interior X hint;set e:=C.P.e sideIdx;have hene:e≠0:=C.P.e_ne_zero C.P.three_le sideIdx;have henorm:0 < ‖e‖:=norm_pos_iff.mpr hene;set nrm:Plane:=WithLp.toLp 2 ![e 1,-e 0];have hnrm:‖nrm‖=‖e‖:=by rw[EuclideanSpace.norm_eq,EuclideanSpace.norm_eq];congr 1;simp only[Fin.sum_univ_two,nrm,Real.norm_eq_abs,sq_abs,Matrix.cons_val_zero,Matrix.cons_val_one];ring
 set Y:Plane:=X+(r/(2*‖e‖))•nrm;have hdist:dist Y X < r:=by
   rw[dist_eq_norm,show Y - X=(r/(2*‖e‖))•nrm by simp[Y],norm_smul,Real.norm_of_nonneg (by positivity),hnrm]
   have:r/(2*‖e‖)*‖e‖=r/2:=by field_simp
   linarith
 have hYcar:Y∈C.P.carrier:=interior_subset (hball hdist);have hcrY:0 ≤ cross2 e (Y - C.P.v sideIdx):=hYcar sideIdx;obtain⟨s,t,hs,ht,hst,hXeq⟩:=hseg;have hXsub:X - C.P.v sideIdx=t•e:=by rw[←hXeq,show s=1 - t by linarith];simp only[e];unfold ConvPoly.e;module
 have hYsub:Y - C.P.v sideIdx=t•e+(r/(2*‖e‖))•nrm:=by rw[show Y - C.P.v sideIdx=(X - C.P.v sideIdx)+(r/(2*‖e‖))•nrm by simp[Y];abel,hXsub]
 rw[hYsub,cross2_add_right,cross2_smul_right,cross2_smul_right] at hcrY;have hself:cross2 e e=0:=by unfold cross2;ring
 have hneg:cross2 e nrm=-(e 0^2+e 1^2):=by unfold cross2;simp[nrm];ring
 have hpos2:0 < e 0^2+e 1^2:=by
   by_contra hle;push Not at hle
   exact hene (by ext k;fin_cases k<;>simp<;>nlinarith[sq_nonneg (e 0),sq_nonneg (e 1)])
 rw[hself,hneg] at hcrY;have:0 < r/(2*‖e‖)*(e 0^2+e 1^2):=by positivity
 linarith
theorem alpha_step_or_b {U vC vB:Plane} (hL:C.Lat U vC vB) {i j:ℕ} {κ:Type} [Fintype κ] (F:ExtFan C.D.toRD9 (xPt U vC vB i j) κ) {x:AtV C.D.toRD9 (xPt U vC vB i j)} (hcr:0 < crs (F.p x) (F.q x)) (hpar:Par (F.p x) (toV2 vC)) {v0:Fin 3} (hv0:(C.D.tile x.1).pts v0=xPt U vC vB i j) (hi0:C.idx x.1 v0=0):
   C.HD9 U vC vB i j ∨
   ∃ uB,TriStep (C.D.tile x.1) (toV2 vC) (xPt U vC vB i j) uB∧dist (xPt U vC vB i j) uB=C.b:=by
 obtain⟨kk,fl,hkk,hp,hq⟩:=scd9 (F.hspec x) ⟨v0,hv0⟩;have hkv:kk=v0:=(C.D.tile x.1).indep.injective (hkk.trans hv0.symm);subst hkv;have hS:=triStep_of_start kk fl hkk hp hq hcr hpar;set uEnd:=(C.D.tile x.1).pts (armP kk fl);have hd_eq:dist (xPt U vC vB i j) uEnd=slen C.D (C.idx x.1 (armQ kk fl)):=by
   have h1:dist (xPt U vC vB i j) uEnd=dist ((C.D.tile x.1).pts kk) ((C.D.tile x.1).pts (armP kk fl)):=by rw[hkk]
   rw[h1];exact C.tse9 x.1 (armP_ne kk fl).symm (armQ_ne kk fl).symm (armPQ_ne kk fl)
 have hne0:C.idx x.1 (armQ kk fl)≠0:=by rw[←hi0];exact (C.idx x.1).injective.ne (armQ_ne kk fl)
 have hcases:C.idx x.1 (armQ kk fl)=1∨C.idx x.1 (armQ kk fl)=2:=by
   have h1:(C.idx x.1 (armQ kk fl)).val≠0:=fun e=>hne0 (Fin.ext e);have hor:(C.idx x.1 (armQ kk fl)).val=1∨(C.idx x.1 (armQ kk fl)).val=2:=by omega
   rcases hor with h | h;exact Or.inl (Fin.ext h);exact Or.inr (Fin.ext h)
 rcases hcases with h1 | h2
 · right;rw[h1,C.hS1] at hd_eq;exact⟨uEnd,hS,hd_eq⟩
 · left;rw[h2,C.hS2] at hd_eq
   have hu_eq:uEnd=xPt U vC vB (i+1) j:=by
     have hpar' : Par (toV2 (uEnd - xPt U vC vB i j)) (toV2 vC):=by rw[←hp];exact hpar
     have he:=pt_eq_of_par_dist hpar' (hd_eq.trans hL.2.1.symm);rw[he];unfold xPt;push_cast;module
   rw[hu_eq] at hS;exact C.delta_of_alpha_step hL hS hkk hi0
theorem alpha_tile_at_alpha_gap {X:Plane} {κ:Type} [Fintype κ] (F:ExtFan C.D.toRD9 X κ) (Sout:Finset (AtV C.D.toRD9 X ⊕ κ)) (hvirt:∀ u:κ,Sum.inr u∈Sout) (hsum:∑ s∈Sout,wd (Sum.elim F.p F.pe s) (Sum.elim F.q F.qe s)=2*Real.pi - C.α) {x:AtV C.D.toRD9 X} (hx:Sum.inl x∈(Finset.univ:Finset (AtV C.D.toRD9 X ⊕ κ)) \ Sout):
   0 < crs (F.p x) (F.q x)∧∃ v0,(C.D.tile x.1).pts v0=X∧C.idx x.1 v0=0:=by
 have hΘlt:2*Real.pi - ∑ s∈Sout,wd (Sum.elim F.p F.pe s) (Sum.elim F.q F.qe s) < Real.pi:=by rw[hsum];linarith[C.hrel,C.hα_pos,C.hβ_pos]
 obtain⟨hall,c0,c1,c2,-,hlin,hmem,-,hc1z,hc2z,-⟩ :=
   sector_complement C.D C.idx C.hidxA C.hα C.hrel C.hA0 C.hA1 C.hA2 F Sout hvirt hΘlt
 rw[hsum] at hlin;have hind:=C.int_indep ((c0:ℤ)+2*c2 - 1) ((c1:ℤ)+c2) (by push_cast;linear_combination hlin)
 have hc10:c1=0:=by omega
 have hc20:c2=0:=by omega
 obtain⟨x', hx', hcr⟩:=hall (Sum.inl x) hx;rcases Sum.inl.inj hx' with rfl
 obtain⟨v0,hv0,⟨hi0,-⟩ | ⟨hi1,-⟩ | ⟨hi2,-⟩⟩:=hmem (Sum.inl x) hx x rfl
 · exact⟨hcr,v0,hv0,hi0⟩
 · exact absurd hi1 (hc1z hc10 (Sum.inl x) hx x rfl v0 hv0)
 · exact absurd hi2 (hc2z hc20 (Sum.inl x) hx x rfl v0 hv0)
theorem asr9 {sideIdx:Fin 3} {U vC vB:Plane} {n s:ℕ} (hRun:C.IR9 sideIdx U vC vB n) (hs1:1 ≤ s) (hsn:s < n) (hDel:C.HD9 U vC vB (s - 1) 0) (hNab:C.HN9 U vC vB (s - 1) 0):
   C.HD9 U vC vB s 0:=by
 haveI:HasFansC C.D.toRD9:=C.hF
 have hL:=hRun.1;set X:=xPt U vC vB s 0;have hXseg:X∈segment ℝ (C.P.v sideIdx) (C.P.v (sideIdx+1)):=hRun.2.2.2.2.1 s hsn.le;obtain⟨t_run,hS_run⟩:=hRun.2.2.2.2.2.1 s hsn;have hS_run_vC:TriStep (C.D.tile t_run) (toV2 vC) X (xPt U vC vB (s+1) 0):=by
   obtain⟨k1,f1,g1,hk1,hf1,hfk1,hgk1,hgf1,hpar1,hleft1⟩:=id hS_run;have hpar_e:=hRun.2.2.2.1;refine⟨k1,f1,g1,hk1,hf1,hfk1,hgk1,hgf1,hpar1.trans hpar_e.symm,?_⟩
   obtain⟨c0,hc0,hce⟩:=hpar_e.smul;have:crs (toV2 vC) (toV2 ((C.D.tile t_run).pts g1 - X)) =
       c0*crs (toV2 (C.P.e sideIdx)) (toV2 ((C.D.tile t_run).pts g1 - X)):=by
     have h1:(toV2 vC).1=c0*(toV2 (C.P.e sideIdx)).1:=congrArg Prod.fst hce;have h2:(toV2 vC).2=c0*(toV2 (C.P.e sideIdx)).2:=congrArg Prod.snd hce;unfold crs at *;rw[h1,h2];ring
   rw[this];exact mul_pos hc0 hleft1
 obtain⟨u,t,hu,ht,hut,hXeq⟩:=hXseg;have hu_eq:u=1 - t:=by linarith
 have hXt:X=(1 - t)•C.P.v sideIdx+t•C.P.v (sideIdx+1):=by rw[←hu_eq];exact hXeq.symm
 have ht0:0 < t:=by
   rcases ht.eq_or_lt with h0 | hp
   · exfalso;have hXv:X=C.P.v sideIdx:=by rw[←h0] at hXt;simpa using hXt
     obtain⟨u0,t0', hu0,ht0', hut0,hUeq⟩:=hRun.2.2.2.2.1 0 (Nat.zero_le n);have hUsub:xPt U vC vB 0 0 - C.P.v sideIdx=t0' • C.P.e sideIdx:=by rw[←hUeq,show u0=1 - t0' by linarith];unfold ConvPoly.e;module
     have hdiff:xPt U vC vB 0 0 - X=-(s:ℝ)•vC:=by rw[xPt_sub];push_cast;module
     rw[hXv] at hdiff;obtain⟨c0,hc0,hce⟩:=hRun.2.2.2.1.smul;have hvC:vC=c0•C.P.e sideIdx:=by
       apply pt_ext
       · have:=congrArg Prod.fst hce;simpa[toV2] using this
       · have:=congrArg Prod.snd hce;simpa[toV2] using this
     have hdiff' : (-(s:ℝ)*c0)•C.P.e sideIdx=xPt U vC vB 0 0 - C.P.v sideIdx:=by rw[hdiff,hvC];module
     have heq' : (t0' + (s:ℝ)*c0)•C.P.e sideIdx=0:=by
       calc (t0' + (s:ℝ)*c0)•C.P.e sideIdx=t0' • C.P.e sideIdx - (-(s:ℝ)*c0)•C.P.e sideIdx:=by module
         _ = (xPt U vC vB 0 0 - C.P.v sideIdx) - (xPt U vC vB 0 0 - C.P.v sideIdx):=by rw[←hUsub,hdiff']
         _ = 0:=sub_self _
     have hpos' : 0 < t0' + (s:ℝ)*c0:=by
       have hspos:(0:ℝ) < s:=by exact_mod_cast hs1
       nlinarith
     exact C.P.e_ne_zero C.P.three_le sideIdx ((smul_eq_zero.mp heq').resolve_left hpos'.ne')
   · exact hp
 have ht1:t < 1:=by
   have htle:t ≤ 1:=by linarith
   rcases htle.eq_or_lt with h1 | hl
   · exfalso;have hXv:X=C.P.v (sideIdx+1):=by rw[h1] at hXt;simpa using hXt
     obtain⟨tN,v0,v1,v2,-,-,i2,-,-,p2⟩:=hNab;have e1:s - 1+1=s:=by omega
     rw[e1] at p2;have hcnt:1 ≤ cnt C.D C.idx (C.P.v (sideIdx+1)) 2 :=
       Finset.card_pos.mpr ⟨(tN,v2),by simp[p2,←hXv,i2,X]⟩
     have:=C.hcorn_nogam (sideIdx+1);omega
   · exact hl
 obtain⟨tD,d0,d1,d2,di0,di1,di2,dp0,dp1,dp2⟩:=hDel;obtain⟨tN,n0,n1,n2,ni0,ni1,ni2,np0,np1,np2⟩:=hNab;have es1:s - 1+1=s:=by omega
 have hvert:∃ j k,(C.D.tile j).pts k=(1 - t)•C.P.v sideIdx+t•C.P.v (sideIdx+1) :=
   ⟨tD,d1,by rw[dp1,es1,←hXt]⟩
 obtain⟨pT,F,hpTd,hpe,hqe,-⟩:=fan_open_edge C.D.toRD9 C.P C.hreg sideIdx ht0 ht1 hvert;have hXt' : (1 - t)•C.P.v sideIdx+t•C.P.v (sideIdx+1)=X:=hXt.symm
 generalize (1 - t)•C.P.v sideIdx+t•C.P.v (sideIdx+1)=Y at F hpe hqe hXt'
 subst hXt';have hpTvC:Par pT (toV2 vC):=hpTd.trans hRun.2.2.2.1.symm;have hd1X:(C.D.tile tD).pts d1=X:=by rw[dp1,es1]
 have hn2X:(C.D.tile tN).pts n2=X:=by rw[np2,es1]
 have hDN_ne:tD≠tN:=C.nti9 hd1X hn2X (by rw[di1,ni2];decide)
 set sU:AtV C.D.toRD9 X ⊕ Unit:=Sum.inr ();set sD:AtV C.D.toRD9 X ⊕ Unit:=Sum.inl ⟨tD,vertex_mem hd1X⟩;set sN:AtV C.D.toRD9 X ⊕ Unit:=Sum.inl ⟨tN,vertex_mem hn2X⟩;set Sout:Finset (AtV C.D.toRD9 X ⊕ Unit):={sU,sD,sN};have hU_D:sU≠sD:=by simp[sU,sD]
 have hU_N:sU≠sN:=by simp[sU,sN]
 have hD_N:sD≠sN:=fun e=>hDN_ne (congrArg Subtype.val (Sum.inl.inj e));have hsumOut:∑ s∈Sout,wd (Sum.elim F.p F.pe s) (Sum.elim F.q F.qe s)=2*Real.pi - C.α:=by
   have hnot1:sU∉({sD,sN}:Finset _):=by intro hm;simp only[Finset.mem_insert,Finset.mem_singleton] at hm;rcases hm with h | h;exact hU_D h;exact hU_N h
   have hnot2:sD∉({sN}:Finset _):=by intro hm;exact hD_N (Finset.mem_singleton.mp hm)
   rw[Finset.sum_insert hnot1,Finset.sum_insert hnot2,Finset.sum_singleton];dsimp only[sU,sD,sN,Sum.elim];rw[hpe,hqe,wd_ext hpTd.ne_left,C.woc9 F hd1X,C.woc9 F hn2X,di1,ni2,C.hA1,C.hA2];linarith[C.hrel]
 have hD_p:F.p ⟨tD,vertex_mem hd1X⟩=toV2 (vB - vC):=by
   have hdp2' : (C.D.tile tD).pts d2 - X=vB - vC:=by rw[dp2,xPt_sub,Nat.cast_sub hs1];push_cast;module
   have hdp0' : (C.D.tile tD).pts d0 - X=-vC:=by rw[dp0,xPt_sub,Nat.cast_sub hs1];push_cast;module
   have:=C.cpq9 F (fun e=>by rw[e,di2] at di1;simp at di1)
     (fun e=>by rw[e,di0] at di1;simp at di1) (fun e=>by rw[e,di0] at di2;simp at di2)
     hd1X hdp2' hdp0'
     (by unfold crs toV2;simp only[PiLp.sub_apply,PiLp.neg_apply];have:=hL.1;unfold crs toV2 at this;linarith)
   exact this.1
 have hN_p:F.p ⟨tN,vertex_mem hn2X⟩=toV2 vB:=by
   have hnp0' : (C.D.tile tN).pts n0 - X=vB:=by rw[np0,es1,xPt_sub];push_cast;module
   have hnp1' : (C.D.tile tN).pts n1 - X=vB - vC:=by rw[np1,xPt_sub,Nat.cast_sub hs1];push_cast;module
   have:=C.cpq9 F (fun e=>by rw[e,ni0] at ni2;simp at ni2)
     (fun e=>by rw[e,ni1] at ni2;simp at ni2) (fun e=>by rw[e,ni1] at ni0;simp at ni0)
     hn2X hnp0' hnp1'
     (by unfold crs toV2;simp only[PiLp.sub_apply];have:=hL.1;unfold crs toV2 at this;linarith)
   exact this.1
 have hnoOut:∀ s∈Sout,¬ Par (Sum.elim F.p F.pe s) (toV2 vC):=by
   intro s hs;simp only[Sout,Finset.mem_insert,Finset.mem_singleton] at hs;rcases hs with rfl | rfl | rfl
   · dsimp only[sU,Sum.elim];rw[hpe];intro hp;exact par_not_neg (par_refl hpTvC.ne_left) (hpTvC.trans hp.symm)
   · dsimp only[sD,Sum.elim];rw[hD_p];exact par_ne_crs (by unfold crs toV2;simp only[PiLp.sub_apply];have:=hL.1;unfold crs toV2 at this;linarith)
   · dsimp only[sN,Sum.elim];rw[hN_p];exact par_ne_crs (by unfold crs toV2;have:=hL.1;unfold crs toV2 at this;linarith)
 obtain⟨x,hxSin,hxPar⟩:=C.next_in_sin F Sout (fun u=>by cases u;simp[Sout,sU])
   (sPrev:=sU) (by dsimp only[sU,Sum.elim];rw[hqe];exact hpTvC) hnoOut
 obtain⟨hxCr,v0,hv0,hi0⟩:=C.alpha_tile_at_alpha_gap F Sout (fun u=>by cases u;simp[Sout,sU]) hsumOut hxSin
 obtain⟨kk,fl,hkk,hp,hq⟩:=scd9 (F.hspec x) ⟨v0,hv0⟩;have hkv:kk=v0:=(C.D.tile x.1).indep.injective (hkk.trans hv0.symm);subst hkv;have hSx:=triStep_of_start kk fl hkk hp hq hxCr hxPar;obtain⟨hteq,hueq⟩:=left_step_unique C.D.toRD9 hSx hS_run_vC;rw[hueq] at hSx;exact C.delta_of_alpha_step hL hSx hkk hi0
theorem walkT_const_steps {d:V2} {v:Plane} (hd:toV2 v=d) (hv:0 < ‖v‖):
   ∀ {L:List (Fin N×Plane×Plane)} {U Z:Plane},WalkT C.D.toRD9 d U Z L→(∀ e∈L,dist e.2.1 e.2.2=‖v‖)→∀(m:ℕ) (hm:m < L.length),L[m].2.1=U+(m:ℝ)•v∧L[m].2.2=U+((m+1:ℕ):ℝ)•v∧TriStep (C.D.tile L[m].1) d (U+(m:ℝ)•v) (U+((m+1:ℕ):ℝ)•v):=by
 intro L U Z W
 induction W with
 | nil _=>intro _ m hm;simp at hm
 | @cons j A B Z' L' hS W' ih =>
   intro hall m hm;have hAB_dist:dist A B=‖v‖:=hall (j,A,B) List.mem_cons_self;obtain⟨-,-,-,-,-,-,-,-,hpar,-⟩:=id hS;rw[←hd] at hpar;have hBeq:B=A+v:=pt_eq_of_par_dist hpar hAB_dist
   cases m with
   | zero =>
     rw[List.getElem_cons_zero];exact⟨by simp,by simp[hBeq],by simpa[hBeq] using hS⟩
   | succ m' =>
     have hm' : m' < L'.length:=by simp at hm;omega
     obtain⟨h1,h2,h3⟩:=ih (fun e he=>hall e (List.mem_cons_of_mem _ he)) m' hm';simp only[List.getElem_cons_succ];have e1:B+(m' : ℝ)•v=A+((m' + 1:ℕ):ℝ)•v:=by rw[hBeq];push_cast;module
     have e2:B+((m' + 1:ℕ):ℝ)•v=A+((m' + 1+1:ℕ):ℝ)•v:=by rw[hBeq];push_cast;module
     rw[e1] at h1 h3;rw[e2] at h2 h3;exact⟨h1,h2,h3⟩
theorem san9 {U vC vB:Plane} (hL:C.Lat U vC vB) {s r:ℕ} (hr0:0 < r) (hrs:r ≤ s) (hrk:(r:ℤ) < C.k) (hdel:∀ j < r,C.HD9 U vC vB (s - 1 - j) j) (hnab:∀ j < r - 1,C.HN9 U vC vB (s - 2 - j) j) (hV_bnd:xPt U vC vB s 0∉interior C.D.region) {t0:Fin N} {U1:Plane} (hS0:TriStep (C.D.tile t0) (toV2 (vC - vB)) (xPt U vC vB (s - r) r) U1) (hno_gam0:∀ v,(C.D.tile t0).pts v=xPt U vC vB (s - r) r→ C.idx t0 v≠2):
   ∀ j < r,C.HN9 U vC vB (s - 1 - j) j:=by
 haveI:HasFansC C.D.toRD9:=C.hF
 obtain⟨LR,WR,hLRne⟩:=C.walkR_of_delta_slant hL s r hrs hdel;have hWT_or:=wak9 C.D C.P C.hreg (C.vCB_ne_zero hL) WR (hLRne hr0) hS0;rcases hWT_or with ⟨LT,hLTne,WT,hhd⟩ | ⟨hint,-⟩
 ·
   have hcnt:=walkT_counts C.D C.idx C.hidx C.hS0 C.hS1 C.hS2
     C.sides_ne.1 C.sides_ne.2.1 C.sides_ne.2.2 WT
   have hdist_sig:dist (xPt U vC vB (s - r) r) (xPt U vC vB s 0)=(r:ℝ)*C.a:=by
     rw[dist_comm,dist_eq_norm,xPt_sub];have hsub:((s:ℝ) - ((s - r:ℕ):ℝ))•vC+(((0:ℕ):ℝ) - (r:ℝ))•vB=(r:ℝ)•(vC - vB):=by rw[Nat.cast_sub hrs];push_cast;module
     rw[hsub,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg r),hL.2.2.2]
   set pa:=(LT.filter (fun e=>decide (dist e.2.1 e.2.2=C.a))).length;set pb:=(LT.filter (fun e=>decide (dist e.2.1 e.2.2=C.b))).length;set pc:=(LT.filter (fun e=>decide (dist e.2.1 e.2.2=C.c))).length;have heqZ:(pa:ℤ)*(C.m*C.k)+(pb:ℤ)*(C.k^2 - C.m^2)+(pc:ℤ)*C.k^2 =
       (r:ℤ)*(C.m*C.k):=by
     have hR:((pa:ℤ)*(C.m*C.k)+(pb:ℤ)*(C.k^2 - C.m^2)+(pc:ℤ)*C.k^2:ℝ) =
         ((r:ℤ)*(C.m*C.k):ℝ):=by
       have h2:=hcnt.2;rw[hdist_sig,C.ha,C.hb,C.hc] at h2;push_cast;linarith
     exact_mod_cast hR
   obtain⟨hpa,hpb,hpc⟩:=edge_decomp_A C.hm C.hmk C.hcop hrk heqZ;have hlen:LT.length=r:=by have:=hcnt.1;omega
   have hall_a:∀ e∈LT,dist e.2.1 e.2.2=C.a:=by
     have hflen:(LT.filter (fun e=>decide (dist e.2.1 e.2.2=C.a))).length=LT.length:=by omega
     intro e he;have:=(List.length_filter_eq_length_iff.mp hflen) e he;exact of_decide_eq_true this
   have hsteps:=C.walkT_const_steps (v:=vC - vB) rfl (by rw[hL.2.2.2];exact C.ha_pos) WT
     (fun e he=>(hall_a e he).trans hL.2.2.2.symm)
   have hpt_m:∀(m:ℕ),m ≤ r→ xPt U vC vB (s - r) r+(m:ℝ)•(vC - vB)=xPt U vC vB (s - r+m) (r - m):=by intro m hm;unfold xPt;rw[Nat.cast_sub hm];push_cast;module
   have hind:∀(m:ℕ),m < r→ C.HN9 U vC vB (s - r+m) (r - 1 - m):=by
     intro m
     induction m with
     | zero =>
       intro hm;have hlt:0 < LT.length:=by omega
       obtain⟨hA0,hB0,hSt0⟩:=hsteps 0 hlt;have hhead0:LT[0]=(t0,xPt U vC vB (s - r) r,U1):=by
         have haux:∀(l:List (Fin N×Plane×Plane)) (hl:0 < l.length) (x:Fin N×Plane×Plane),l.head?=some x→ l[0]=x:=by
           intro l hl x hx;cases l with
           | nil=>simp at hl
           | cons a as=>simp at hx;exact hx
         exact haux LT hlt _ hhd
       have ht_eq:LT[0].1=t0:=by rw[hhead0]
       rw[hpt_m 0 (by omega),hpt_m 1 (by omega),ht_eq] at hSt0
       have e1:s - r+0=s - r:=by omega
       have e2:r - 0=r - 1+1:=by omega
       rw[e1,e2] at hSt0;obtain⟨kk,f,g,hk,hf,hfk,hgk,hgf,-,-⟩:=id hSt0;have hd_a:dist ((C.D.tile t0).pts kk) ((C.D.tile t0).pts f)=C.a:=by
         rw[hk,hf,dist_comm,dist_eq_norm,xPt_sub];push_cast;have:(((s - r:ℕ)+1:ℝ) - (s - r:ℕ))•vC+((r - 1:ℕ) - ((r - 1:ℕ)+1:ℝ))•vB =
             vC - vB:=by module
         rw[this,hL.2.2.2]
       have hg0:C.idx t0 g=0:=by
         have hd:=C.tse9 t0 hfk.symm hgk.symm hgf.symm;rw[hd_a] at hd;have hne:=C.sides_ne;have hw:C.idx t0 g=0∨C.idx t0 g=1∨C.idx t0 g=2:=by generalize C.idx t0 g=w;fin_cases w<;>simp
         rcases hw with h0 | h1 | h2
         · exact h0
         · rw[h1,C.hS1] at hd;exact absurd hd hne.1
         · rw[h2,C.hS2] at hd;exact absurd hd hne.2.2
       have hkk_ne2:C.idx t0 kk≠2:=hno_gam0 kk (by rw[hk,←e2,Nat.sub_zero])
       have hkk_ne0:C.idx t0 kk≠0:=by rw[←hg0];exact (C.idx t0).injective.ne hgk.symm
       have hkk1:C.idx t0 kk=1:=by have a1:(C.idx t0 kk).val≠0:=fun e=>hkk_ne0 (Fin.ext e);have a2:(C.idx t0 kk).val≠2:=fun e=>hkk_ne2 (Fin.ext e);exact Fin.ext (by omega)
       have hf2:C.idx t0 f=2:=by
         have a1:(C.idx t0 f).val≠0:=fun e=>((C.idx t0).injective.ne hgf.symm) (by rw[hg0];exact Fin.ext e)
         have a2:(C.idx t0 f).val≠1:=fun e=>((C.idx t0).injective.ne hfk) (by rw[hkk1];exact Fin.ext e)
         exact Fin.ext (by omega)
       simpa[Nat.sub_zero,add_zero] using C.nabla_of_slant_step hL hSt0 hk hkk1 hf hf2
     | succ m ih =>
       intro hm;have hprev:=ih (by omega)
       have hlt_p:m < LT.length:=by omega
       have hlt_c:m+1 < LT.length:=by omega
       obtain⟨-,-,hSt_p⟩:=hsteps m hlt_p;obtain⟨-,-,hSt_c⟩:=hsteps (m+1) hlt_c;rw[hpt_m m (by omega),hpt_m (m+1) (by omega)] at hSt_p
       rw[hpt_m (m+1) (by omega),hpt_m (m+2) (by omega)] at hSt_c
       set u:=s - r+m+1;set v:=r - 1 - m;have eu1:s - r+(m+1)=u:=by omega
       have ev1:r - (m+1)=v:=by omega
       have ev0:r - m=v+1:=by omega
       have ev2:r - (m+2)=v - 1:=by omega
       have hv1:1 ≤ v:=by omega
       set X:=xPt U vC vB u v;have hSt_p' : TriStep (C.D.tile LT[m].1) (toV2 (vC - vB)) (xPt U vC vB (s - r+m) (v+1)) X:=by rw[ev0,eu1,ev1] at hSt_p;exact hSt_p
       have hSt_c' : TriStep (C.D.tile LT[m+1].1) (toV2 (vC - vB)) X (xPt U vC vB (u+1) (v - 1)):=by
         have eu2:s - r+(m+2)=u+1:=by omega
         rw[eu1,ev1,eu2,ev2] at hSt_c;exact hSt_c
       have htn_ne:LT[m].1≠LT[m+1].1:=C.step_ne_of_adj hSt_p' hSt_c';have hDel_up:C.HD9 U vC vB (u - 1) v:=by
         have h1:=hdel v (by omega)
         have e:s - 1 - v=u - 1:=by omega
         rw[e] at h1;exact h1
       have hDel_lo:C.HD9 U vC vB u (v - 1):=by
         have h1:=hdel (v - 1) (by omega)
         have e:s - 1 - (v - 1)=u:=by omega
         rw[e] at h1;exact h1
       have hNab_w:C.HN9 U vC vB (u - 1) (v - 1):=by
         have h1:=hnab (v - 1) (by omega)
         have e:s - 2 - (v - 1)=u - 1:=by omega
         rw[e] at h1;exact h1
       obtain⟨tDu,du0,du1,du2,dui0,dui1,dui2,dup0,dup1,dup2⟩:=hDel_up;obtain⟨tDl,dl0,dl1,dl2,dli0,dli1,dli2,dlp0,dlp1,dlp2⟩:=hDel_lo;obtain⟨tNw,nw0,nw1,nw2,nwi0,nwi1,nwi2,nwp0,nwp1,nwp2⟩:=hNab_w;obtain⟨tNp,np0,np1,np2,npi0,npi1,npi2,npp0,npp1,npp2⟩:=hprev;have hSt_np:TriStep (C.D.tile tNp) (toV2 (vC - vB)) (xPt U vC vB (s - r+m) (v+1)) X:=by
         have h12:np2≠np1:=fun e=>by rw[e,npi1] at npi2;simp at npi2
         have h01:np0≠np1:=fun e=>by rw[e,npi1] at npi0;simp at npi0
         have h02:np0≠np2:=fun e=>by rw[e,npi2] at npi0;simp at npi0
         refine⟨np1,np2,np0,npp1,npp2,h12,h01,h02,?_,?_⟩
         · have hsub:X - xPt U vC vB (s - r+m) (v+1)=vC - vB:=by
             rw[xPt_sub];push_cast;simp only[u];push_cast;module
           rw[hsub];exact par_refl (C.vCB_ne_zero hL)
         · have hsub:(C.D.tile tNp).pts np0 - xPt U vC vB (s - r+m) (v+1)=vC:=by
             rw[npp0,xPt_sub];push_cast;module
           rw[hsub];unfold crs toV2;simp only[PiLp.sub_apply];have:=hL.1;unfold crs toV2 at this;linarith
       have hNp_eq:LT[m].1=tNp:=(left_step_unique C.D.toRD9 hSt_p' hSt_np).1;obtain⟨kk,f,g,hk,hf,hfk,hgk,hgf,-,hleft_c⟩:=id hSt_c';have hkk_ne2:C.idx LT[m+1].1 kk≠2:=by
         intro hkk2;have hDuX:(C.D.tile tDu).pts du1=X:=by
           have e:u - 1+1=u:=by omega
           rw[e] at dup1;exact dup1
         have hDlX:(C.D.tile tDl).pts dl2=X:=by
           have e:v - 1+1=v:=by omega
           rw[e] at dlp2;exact dlp2
         have hNwX:(C.D.tile tNw).pts nw0=X:=by
           have e1:u - 1+1=u:=by omega
           have e2:v - 1+1=v:=by omega
           rw[e1,e2] at nwp0;exact nwp0
         have hNpX:(C.D.tile tNp).pts np2=X:=npp2;obtain⟨κ,_,⟨F⟩⟩:=C.hF.fans X ⟨tDu,du1,hDuX⟩;have h12:tDu≠tDl:=C.nti9 hDuX hDlX (by rw[dui1,dli2];decide)
         have h13:tDu≠tNw:=C.nti9 hDuX hNwX (by rw[dui1,nwi0];decide)
         have h14:tDu≠tNp:=C.nti9 hDuX hNpX (by rw[dui1,npi2];decide)
         have h15:tDu≠LT[m+1].1:=C.nti9 hDuX hk (by rw[dui1,hkk2];decide)
         have h23:tDl≠tNw:=C.nti9 hDlX hNwX (by rw[dli2,nwi0];decide)
         have h34:tNw≠tNp:=C.nti9 hNwX hNpX (by rw[nwi0,npi2];decide)
         have h35:tNw≠LT[m+1].1:=C.nti9 hNwX hk (by rw[nwi0,hkk2];decide)
         have h45:tNp≠LT[m+1].1:=hNp_eq ▸ htn_ne;have h24:tDl≠tNp:=by
           refine (C.ne_tile_of_crs (d:=toV2 (vC - vB)) hNpX hDlX ?_ ?_).symm
           · intro k'
             have:k' = np0∨k' = np1∨k' = np2:=by
               have a1:np0.val≠np1.val:=fun e=>by rw[Fin.ext e,npi1] at npi0;simp at npi0
               have a2:np0.val≠np2.val:=fun e=>by rw[Fin.ext e,npi2] at npi0;simp at npi0
               have a3:np1.val≠np2.val:=fun e=>by rw[Fin.ext e,npi2] at npi1;simp at npi1
               have hor:k'.val=np0.val∨k'.val=np1.val∨k'.val=np2.val:=by omega
               rcases hor with h | h | h;exact Or.inl (Fin.ext h);exact Or.inr (Or.inl (Fin.ext h));exact Or.inr (Or.inr (Fin.ext h))
             rcases this with rfl | rfl | rfl
             · rw[npp0,xPt_sub];push_cast
               have hsub:(((s - r:ℕ)+(m:ℝ)+1) - u)•vC+(((v:ℝ)+1) - v)•vB=vB:=by simp only[u];push_cast;module
               rw[hsub];unfold crs toV2;simp only[PiLp.sub_apply];have:=hL.1;unfold crs toV2 at this;linarith
             · rw[npp1,xPt_sub];push_cast
               have hsub:(((s - r:ℕ)+(m:ℝ)) - u)•vC+(((v:ℝ)+1) - v)•vB=-(vC - vB):=by simp only[u];push_cast;module
               rw[hsub];unfold crs toV2;simp only[PiLp.sub_apply,PiLp.neg_apply];ring_nf;exact le_rfl
             · rw[hNpX,sub_self];unfold crs toV2;simp
           · refine⟨dl0,?_⟩
             rw[dlp0,xPt_sub,Nat.cast_sub hv1];have hsub:((u:ℝ) - u)•vC+(((v:ℝ) - (1:ℕ)) - v)•vB=-vB:=by push_cast;module
             rw[hsub];unfold crs toV2;simp only[PiLp.sub_apply,PiLp.neg_apply];have:=hL.1;unfold crs toV2 at this;linarith
         have h25:tDl≠LT[m+1].1:=by
           refine (C.ne_tile_of_crs (d:=toV2 (vC - vB)) hk hDlX ?_ ?_).symm
           · intro k'
             have:k' = kk∨k' = f∨k' = g:=by
               have a1:f.val≠kk.val:=fun e=>hfk (Fin.ext e);have a2:g.val≠kk.val:=fun e=>hgk (Fin.ext e);have a3:g.val≠f.val:=fun e=>hgf (Fin.ext e);have hor:k'.val=kk.val∨k'.val=f.val∨k'.val=g.val:=by omega
               rcases hor with h | h | h;exact Or.inl (Fin.ext h);exact Or.inr (Or.inl (Fin.ext h));exact Or.inr (Or.inr (Fin.ext h))
             rcases this with rfl | rfl | rfl
             · rw[hk,sub_self];unfold crs toV2;simp
             · rw[hf,xPt_sub,Nat.cast_sub hv1];have hsub:(((u+1:ℕ):ℝ) - u)•vC+(((v:ℝ) - (1:ℕ)) - v)•vB=vC - vB:=by push_cast;module
               rw[hsub];unfold crs toV2;ring_nf;exact le_rfl
             · exact hleft_c.le
           · refine⟨dl0,?_⟩
             rw[dlp0,xPt_sub,Nat.cast_sub hv1];have hsub:((u:ℝ) - u)•vC+(((v:ℝ) - (1:ℕ)) - v)•vB=-vB:=by push_cast;module
             rw[hsub];unfold crs toV2;simp only[PiLp.sub_apply,PiLp.neg_apply];have:=hL.1;unfold crs toV2 at this;linarith
         set x1:AtV C.D.toRD9 X ⊕ κ:=Sum.inl ⟨tDu,vertex_mem hDuX⟩;set x2:AtV C.D.toRD9 X ⊕ κ:=Sum.inl ⟨tDl,vertex_mem hDlX⟩;set x3:AtV C.D.toRD9 X ⊕ κ:=Sum.inl ⟨tNw,vertex_mem hNwX⟩;set x4:AtV C.D.toRD9 X ⊕ κ:=Sum.inl ⟨tNp,vertex_mem hNpX⟩;set x5:AtV C.D.toRD9 X ⊕ κ:=Sum.inl ⟨LT[m+1].1,vertex_mem hk⟩;set S5:Finset (AtV C.D.toRD9 X ⊕ κ):={x1,x2,x3,x4,x5};have hle:=Finset.sum_le_sum_of_subset_of_nonneg (s:=S5) (t:=Finset.univ)
           (f:=fun s=>wd (Sum.elim F.p F.pe s) (Sum.elim F.q F.qe s))
           (Finset.subset_univ S5) (fun s _ _=>by rcases s with a | b;exact (wd_pos (F.hok a)).le;exact (wd_pos (F.hokE b)).le)
         rw[Fintype.sum_sum_type] at hle;simp only[Sum.elim_inl,Sum.elim_inr] at hle;rw[F.hsum] at hle;have hneq:∀ {a b:Fin N} {ha:X∈(C.D.tile a).carrier} {hb:X∈(C.D.tile b).carrier},a≠b→(Sum.inl ⟨a,ha⟩:AtV C.D.toRD9 X ⊕ κ)≠Sum.inl ⟨b,hb⟩ :=
           fun h e=>h (congrArg Subtype.val (Sum.inl.inj e))
         have hS5:∑ s∈S5,wd (Sum.elim F.p F.pe s) (Sum.elim F.q F.qe s) =
             C.α+C.β+3*(2*C.α+C.β):=by
           have hn1:x1∉({x2,x3,x4,x5}:Finset _):=by intro h;simp only[Finset.mem_insert,Finset.mem_singleton] at h;rcases h with h | h | h | h;exact hneq h12 h;exact hneq h13 h;exact hneq h14 h;exact hneq h15 h
           have hn2:x2∉({x3,x4,x5}:Finset _):=by intro h;simp only[Finset.mem_insert,Finset.mem_singleton] at h;rcases h with h | h | h;exact hneq h23 h;exact hneq h24 h;exact hneq h25 h
           have hn3:x3∉({x4,x5}:Finset _):=by intro h;simp only[Finset.mem_insert,Finset.mem_singleton] at h;rcases h with h | h;exact hneq h34 h;exact hneq h35 h
           have hn4:x4∉({x5}:Finset _):=by intro h;exact hneq h45 (Finset.mem_singleton.mp h)
           rw[Finset.sum_insert hn1,Finset.sum_insert hn2,Finset.sum_insert hn3,Finset.sum_insert hn4,Finset.sum_singleton];dsimp only[x1,x2,x3,x4,x5,Sum.elim];rw[C.woc9 F hDuX,C.woc9 F hDlX,C.woc9 F hNwX,C.woc9 F hNpX,C.woc9 F hk,dui1,dli2,nwi0,npi2,hkk2,C.hA0,C.hA1,C.hA2];ring
         rw[hS5] at hle;linarith[C.hrel,C.hα_pos]
       have hd_a:dist ((C.D.tile LT[m+1].1).pts kk) ((C.D.tile LT[m+1].1).pts f)=C.a:=by
         rw[hk,hf,dist_comm,dist_eq_norm,xPt_sub,Nat.cast_sub hv1];have hsub:(((u+1:ℕ):ℝ) - u)•vC+(((v:ℝ) - (1:ℕ)) - v)•vB=vC - vB:=by push_cast;module
         rw[hsub,hL.2.2.2]
       have hg0:C.idx LT[m+1].1 g=0:=by
         have hd:=C.tse9 LT[m+1].1 hfk.symm hgk.symm hgf.symm;rw[hd_a] at hd;have hne:=C.sides_ne;have hw:C.idx LT[m+1].1 g=0∨C.idx LT[m+1].1 g=1∨C.idx LT[m+1].1 g=2:=by generalize C.idx LT[m+1].1 g=w;fin_cases w<;>simp
         rcases hw with h0 | h1 | h2
         · exact h0
         · rw[h1,C.hS1] at hd;exact absurd hd hne.1
         · rw[h2,C.hS2] at hd;exact absurd hd hne.2.2
       have hkk_ne0:C.idx LT[m+1].1 kk≠0:=by rw[←hg0];exact (C.idx LT[m+1].1).injective.ne hgk.symm
       have hkk1:C.idx LT[m+1].1 kk=1:=by have a1:(C.idx LT[m+1].1 kk).val≠0:=fun e=>hkk_ne0 (Fin.ext e);have a2:(C.idx LT[m+1].1 kk).val≠2:=fun e=>hkk_ne2 (Fin.ext e);exact Fin.ext (by omega)
       have hf2:C.idx LT[m+1].1 f=2:=by
         have a1:(C.idx LT[m+1].1 f).val≠0:=fun e=>((C.idx LT[m+1].1).injective.ne hgf.symm) (by rw[hg0];exact Fin.ext e)
         have a2:(C.idx LT[m+1].1 f).val≠1:=fun e=>((C.idx LT[m+1].1).injective.ne hfk) (by rw[hkk1];exact Fin.ext e)
         exact Fin.ext (by omega)
       have hv_eq:v - 1+1=v:=by omega
       have hSt_c'' : TriStep (C.D.tile LT[m+1].1) (toV2 (vC - vB))
           (xPt U vC vB (s - r+(m+1)) (r - 1 - (m+1)+1))
           (xPt U vC vB (s - r+(m+1)+1) (r - 1 - (m+1))):=by
         have eu:s - r+(m+1)=u:=by omega
         have ev:r - 1 - (m+1)=v - 1:=by omega
         simpa[eu,ev,hv_eq] using hSt_c'
       have hk' : (C.D.tile LT[m+1].1).pts kk=xPt U vC vB (s - r+(m+1)) (r - 1 - (m+1)+1):=by
         have eu:s - r+(m+1)=u:=by omega
         have ev:r - 1 - (m+1)+1=v:=by omega
         simpa[eu,ev] using hk
       have hf' : (C.D.tile LT[m+1].1).pts f=xPt U vC vB (s - r+(m+1)+1) (r - 1 - (m+1)):=by
         have eu:s - r+(m+1)+1=u+1:=by omega
         have ev:r - 1 - (m+1)=v - 1:=by omega
         simpa[eu,ev] using hf
       exact C.nabla_of_slant_step hL hSt_c'' hk' hkk1 hf' hf2
   intro j hj;have:=hind (r - 1 - j) (by omega)
   have e1:s - r+(r - 1 - j)=s - 1 - j:=by omega
   have e2:r - 1 - (r - 1 - j)=j:=by omega
   rwa[e1,e2] at this
 · exact absurd hint hV_bnd
theorem slb9 {sideIdx:Fin 3} {U vC vB:Plane} {n s:ℕ} (hRun:C.IR9 sideIdx U vC vB n) (hs1:1 ≤ s) (hsn:s ≤ n) (hNab:C.HN9 U vC vB (s - 1) 0):s < n:=by
 haveI:HasFansC C.D.toRD9:=C.hF
 have hL:=hRun.1;rcases hsn.eq_or_lt with rfl | hlt
 · exfalso;obtain⟨tN,n0,n1,n2,ni0,ni1,ni2,np0,np1,np2⟩:=hNab;have es1:s - 1+1=s:=by omega
   rw[es1] at np0 np2;set V:=xPt U vC vB s 0;rcases hRun.2.2.2.2.2.2.2 with hVcorn | ⟨tS,u2,vS,hStS,hvS,hiS⟩
   · have h1:1 ≤ cnt C.D C.idx (C.P.v (sideIdx+1)) 2 :=
       Finset.card_pos.mpr ⟨(tN,n2),by simp[np2,←hVcorn,ni2,V]⟩
     have:=C.hcorn_nogam (sideIdx+1);omega
   ·
     have hVseg:V∈segment ℝ (C.P.v sideIdx) (C.P.v (sideIdx+1)):=hRun.2.2.2.2.1 s le_rfl;obtain⟨u,t,hu,ht,hut,hVeq⟩:=hVseg;have hu_eq:u=1 - t:=by linarith
     have hVt:V=(1 - t)•C.P.v sideIdx+t•C.P.v (sideIdx+1):=by rw[←hu_eq];exact hVeq.symm
     have ht0:0 < t:=by
       rcases ht.eq_or_lt with h0 | hp
       · exfalso;have hVv:V=C.P.v sideIdx:=by rw[←h0] at hVt;simpa using hVt
         have h1:1 ≤ cnt C.D C.idx (C.P.v sideIdx) 2 :=
           Finset.card_pos.mpr ⟨(tN,n2),by simp[np2,←hVv,ni2,V]⟩
         have:=C.hcorn_nogam sideIdx;omega
       · exact hp
     have ht1:t < 1:=by
       have htle:t ≤ 1:=by linarith
       rcases htle.eq_or_lt with h1 | hl
       · exfalso;have hVv:V=C.P.v (sideIdx+1):=by rw[h1] at hVt;simpa using hVt
         have h1' : 1 ≤ cnt C.D C.idx (C.P.v (sideIdx+1)) 2 :=
           Finset.card_pos.mpr ⟨(tN,n2),by simp[np2,←hVv,ni2,V]⟩
         have:=C.hcorn_nogam (sideIdx+1);omega
       · exact hl
     have hAs:=(open_edge_not_interior_and_Asum C.D C.P C.hreg C.idx C.hidxA sideIdx ht0 ht1
       ⟨tN,n2,by rw[np2,←hVt]⟩).2
     rw[←hVt] at hAs;have ht_ne:tS≠tN:=by
       rintro rfl
       obtain⟨kk,f,-,hk,hf,hfk,-,-,hpar,-⟩:=id hStS;have hpar_vC:Par (toV2 ((C.D.tile tS).pts f - V)) (toV2 vC):=by rw[hf];exact hpar.trans hRun.2.2.2.1.symm
       have hcr0:crs (toV2 vC) (toV2 ((C.D.tile tS).pts f - V))=0:=by have:=hpar_vC.1;unfold crs at *;linarith
       have hf_ne_n2:f≠n2:=fun e=>hfk (e.trans ((C.D.tile tS).indep.injective (np2.trans hk.symm)));have hf_or:f=n0∨f=n1:=by
         have a1:n0.val≠n1.val:=fun e=>by rw[Fin.ext e,ni1] at ni0;simp at ni0
         have a2:n0.val≠n2.val:=fun e=>by rw[Fin.ext e,ni2] at ni0;simp at ni0
         have a3:n1.val≠n2.val:=fun e=>by rw[Fin.ext e,ni2] at ni1;simp at ni1
         have a4:f.val≠n2.val:=fun e=>hf_ne_n2 (Fin.ext e);have hor:f.val=n0.val∨f.val=n1.val:=by omega
         rcases hor with h | h;exact Or.inl (Fin.ext h);exact Or.inr (Fin.ext h)
       rcases hf_or with rfl | rfl
       · rw[np0,xPt_sub] at hcr0;push_cast at hcr0;have:((s:ℝ) - s)•vC+((1:ℝ) - 0)•vB=vB:=by module
         rw[this] at hcr0;linarith[hL.1]
       · rw[np1,xPt_sub,Nat.cast_sub hs1] at hcr0;have:(((s:ℝ) - (1:ℕ)) - s)•vC+(((1:ℕ):ℝ) - (0:ℕ))•vB=vB - vC:=by push_cast;module
         rw[this] at hcr0;unfold crs toV2 at hcr0;simp only[PiLp.sub_apply] at hcr0;have:=hL.1;unfold crs toV2 at this;linarith
     have hpair:({(tS,vS),(tN,n2)}:Finset (Fin N×Fin 3)) ⊆
         Finset.univ.filter (fun p:Fin N×Fin 3=>(C.D.tile p.1).pts p.2=V∧C.idx p.1 p.2=2):=by
       intro p hp;simp only[Finset.mem_insert,Finset.mem_singleton] at hp;rcases hp with rfl | rfl<;>simp[hvS,hiS,np2,ni2,V]
     have h2:=Finset.card_le_card hpair;rw[Finset.card_pair (fun h=>ht_ne (congrArg Prod.fst h))] at h2;have h2R:(2:ℝ) ≤ cnt C.D C.idx V 2:=by exact_mod_cast h2
     have hle:(cnt C.D C.idx V 2:ℝ)*C.D.model.angleAt 2 ≤ Asum C.D C.idx V:=by unfold Asum;exact Finset.single_le_sum (fun l _=>mul_nonneg (Nat.cast_nonneg _) (model_angle_pos' C.D l).le) (Finset.mem_univ 2)
     rw[hAs,C.hA2] at hle;nlinarith[C.hγ_gt_half_pi,Real.pi_pos]
 · exact hlt
theorem gai9 {U vC vB:Plane} (hL:C.Lat U vC vB) {s j:ℕ} (hj1:1 ≤ j) (hjs:j < s) (hDu:C.HD9 U vC vB (s - j - 1) j) (hDl:C.HD9 U vC vB (s - j) (j - 1)) (hNw:C.HN9 U vC vB (s - j - 1) (j - 1)) (hNu:C.HN9 U vC vB (s - j - 1) j) (hNl:C.HN9 U vC vB (s - j) (j - 1)):
   C.HD9 U vC vB (s - j) j ∨
   ∃(t:Fin N) (uB:Plane),TriStep (C.D.tile t) (toV2 vC) (xPt U vC vB (s - j) j) uB∧dist (xPt U vC vB (s - j) j) uB=C.b:=by
 set u:=s - j;have hu1:1 ≤ u:=by omega
 set X:=xPt U vC vB u j;obtain⟨t1,a0,a1,a2,ai0,ai1,ai2,ap0,ap1,ap2⟩:=hDu;obtain⟨t2,b0,b1,b2,bi0,bi1,bi2,bp0,bp1,bp2⟩:=hDl;obtain⟨t3,c0,c1,c2,ci0,ci1,ci2,cp0,cp1,cp2⟩:=hNw;obtain⟨t4,d0,d1,d2,di0,di1,di2,dp0,dp1,dp2⟩:=hNu;obtain⟨t5,e0,e1,e2,ei0,ei1,ei2,ep0,ep1,ep2⟩:=hNl;have eu:u - 1+1=u:=by omega
 have ej:j - 1+1=j:=by omega
 have h1X:(C.D.tile t1).pts a1=X:=by simpa[u,eu] using ap1
 have h2X:(C.D.tile t2).pts b2=X:=by simpa[u,ej] using bp2
 have h3X:(C.D.tile t3).pts c0=X:=by simpa[u,eu,ej] using cp0
 have h4X:(C.D.tile t4).pts d2=X:=by simpa[u,eu] using dp2
 have h5X:(C.D.tile t5).pts e1=X:=by simpa[u,ej] using ep1
 have h12:t1≠t2:=C.nti9 h1X h2X (by rw[ai1,bi2];decide)
 have h13:t1≠t3:=C.nti9 h1X h3X (by rw[ai1,ci0];decide)
 have h14:t1≠t4:=C.nti9 h1X h4X (by rw[ai1,di2];decide)
 have h15:t1≠t5:=by
   rintro rfl
   have heq:a0=e0:=(C.D.tile t1).indep.injective (by have:=(C.idx t1).injective (ai0.trans ei0.symm);rw[this])
   have hpt:=ap0.symm.trans (heq ▸ ep0);have:=(C.xPt_inj hL hpt).1;omega
 have h23:t2≠t3:=C.nti9 h2X h3X (by rw[bi2,ci0];decide)
 have h24:t2≠t4:=by
   rintro rfl
   have heq:b0=d0:=(C.idx t2).injective (bi0.trans di0.symm);have hpt:=bp0.symm.trans (heq ▸ dp0);have:=(C.xPt_inj hL hpt).2;omega
 have h25:t2≠t5:=C.nti9 h2X h5X (by rw[bi2,ei1];decide)
 have h34:t3≠t4:=C.nti9 h3X h4X (by rw[ci0,di2];decide)
 have h35:t3≠t5:=C.nti9 h3X h5X (by rw[ci0,ei1];decide)
 have h45:t4≠t5:=C.nti9 h4X h5X (by rw[di2,ei1];decide)
 have hXint:X∈interior C.D.region:=by
   haveI:HasFansC C.D.toRD9:=C.hF
   have hAs_ge:2*Real.pi - C.α ≤ Asum C.D C.idx X:=by
     have hcard_ge:∀(l:Fin 3) (S:Finset (Fin N×Fin 3)),(∀ p∈S,(C.D.tile p.1).pts p.2=X∧C.idx p.1 p.2=l)→ S.card ≤ cnt C.D C.idx X l:=fun l S hS =>
       Finset.card_le_card (fun p hp=>by simp[hS p hp])
     have hc0:1 ≤ cnt C.D C.idx X 0:=Finset.card_pos.mpr ⟨(t3,c0),by simp[h3X,ci0]⟩
     have hc1:2 ≤ cnt C.D C.idx X 1:=by
       have h:=hcard_ge 1 {(t1,a1),(t5,e1)} (by intro p hp;simp only[Finset.mem_insert,Finset.mem_singleton] at hp;rcases hp with rfl | rfl<;>exact⟨by assumption,by assumption⟩)
       rwa[Finset.card_pair (fun h=>h15 (congrArg Prod.fst h))] at h
     have hc2:2 ≤ cnt C.D C.idx X 2:=by
       have h:=hcard_ge 2 {(t2,b2),(t4,d2)} (by intro p hp;simp only[Finset.mem_insert,Finset.mem_singleton] at hp;rcases hp with rfl | rfl<;>exact⟨by assumption,by assumption⟩)
       rwa[Finset.card_pair (fun h=>h24 (congrArg Prod.fst h))] at h
     unfold Asum;rw[Fin.sum_univ_three,C.hA0,C.hA1,C.hA2];have h0R:(1:ℝ) ≤ cnt C.D C.idx X 0:=by exact_mod_cast hc0
     have h1R:(2:ℝ) ≤ cnt C.D C.idx X 1:=by exact_mod_cast hc1
     have h2R:(2:ℝ) ≤ cnt C.D C.idx X 2:=by exact_mod_cast hc2
     nlinarith[C.hrel,C.hα_pos,C.hβ_pos]
   rcases point_cases C.D.toRD9 C.P C.hreg ⟨t1,a1,h1X⟩ with hint | ⟨i,t,ht0,ht1,hXt⟩ | ⟨k,hXk⟩
   · exact hint
   · exfalso;have hAs:=(open_edge_not_interior_and_Asum C.D C.P C.hreg C.idx C.hidxA i ht0 ht1 ⟨t1,a1,h1X.trans hXt⟩).2;rw[←hXt] at hAs;linarith[C.hrel,C.hα_pos,C.hβ_pos]
   · exfalso;obtain⟨pT', qT', F', -,-,hcr', h1', h2', h3', h4', -⟩ :=
       fan_vertex_poly C.D.toRD9 C.P C.hreg k ⟨t1,a1,h1X.trans hXk⟩
     generalize hXk' : C.P.v (k+1)=Y at F' hcr' h1' h2' h3' h4' hXk
     have hYX:Y=X:=hXk.symm;subst hYX;have hct:=corner_tile_sum C.D.toRD9 F' hcr' h1' h2' h3' h4';have hlt' := wd_lt_pi_of_crs_pos hcr';have hge' := head_angle_sum_gen C.D C.idx C.hidxA F';have hvirt' : ∑ b:Bool,wd (F'.pe b) (F'.qe b)=2*Real.pi - wd pT' qT' := by have:=F'.hsum;rw[hct] at this;linarith
     rw[hvirt'] at hge';have hstr0:(0:ℝ) ≤ Real.pi*((Strn C.D.toRD9 X).card:ℝ) :=
       mul_nonneg Real.pi_pos.le (Nat.cast_nonneg _)
     unfold Asum at hAs_ge;linarith[C.hrel,C.hα_pos,C.hβ_pos]
 obtain⟨F0⟩:=extFan_interior C.D.toRD9 X ⟨t1,a1,h1X⟩ hXint;have pq1' : F0.p ⟨t1,vertex_mem h1X⟩=toV2 (vB - vC):=by
   have h1a:(C.D.tile t1).pts a2 - X=vB - vC:=by rw[ap2,xPt_sub,Nat.cast_sub hu1];push_cast;module
   have h1b:(C.D.tile t1).pts a0 - X=-vC:=by rw[ap0,xPt_sub,Nat.cast_sub hu1];push_cast;module
   exact (C.cpq9 F0 (fun e=>by rw[e,ai2] at ai1;simp at ai1)
     (fun e=>by rw[e,ai0] at ai1;simp at ai1) (fun e=>by rw[e,ai0] at ai2;simp at ai2)
     h1X h1a h1b
     (by unfold crs toV2;simp only[PiLp.sub_apply,PiLp.neg_apply];have:=hL.1;unfold crs toV2 at this;linarith)).1
 have pq2' : F0.p ⟨t2,vertex_mem h2X⟩=toV2 (-vB):=by
   have h2a:(C.D.tile t2).pts b0 - X=-vB:=by rw[bp0,xPt_sub,Nat.cast_sub hj1];push_cast;module
   have h2b:(C.D.tile t2).pts b1 - X=vC - vB:=by rw[bp1,xPt_sub,Nat.cast_sub hj1];push_cast;module
   exact (C.cpq9 F0 (fun e=>by rw[e,bi0] at bi2;simp at bi2)
     (fun e=>by rw[e,bi1] at bi2;simp at bi2) (fun e=>by rw[e,bi1] at bi0;simp at bi0)
     h2X h2a h2b
     (by unfold crs toV2;simp only[PiLp.sub_apply,PiLp.neg_apply];have:=hL.1;unfold crs toV2 at this;linarith)).1
 have pq3' : F0.p ⟨t3,vertex_mem h3X⟩=toV2 (-vC):=by
   have h3a:(C.D.tile t3).pts c1 - X=-vC:=by rw[cp1,ej,xPt_sub,Nat.cast_sub hu1];push_cast;module
   have h3b:(C.D.tile t3).pts c2 - X=-vB:=by rw[cp2,eu,xPt_sub,Nat.cast_sub hj1];push_cast;module
   exact (C.cpq9 F0 (fun e=>by rw[e,ci1] at ci0;simp at ci0)
     (fun e=>by rw[e,ci2] at ci0;simp at ci0) (fun e=>by rw[e,ci2] at ci1;simp at ci1)
     h3X h3a h3b
     (by unfold crs toV2;simp only[PiLp.neg_apply];have:=hL.1;unfold crs toV2 at this;linarith)).1
 have pq4' : F0.p ⟨t4,vertex_mem h4X⟩=toV2 vB:=by
   have h4a:(C.D.tile t4).pts d0 - X=vB:=by rw[dp0,eu,xPt_sub];push_cast;module
   have h4b:(C.D.tile t4).pts d1 - X=vB - vC:=by rw[dp1,xPt_sub,Nat.cast_sub hu1];push_cast;module
   exact (C.cpq9 F0 (fun e=>by rw[e,di0] at di2;simp at di2)
     (fun e=>by rw[e,di1] at di2;simp at di2) (fun e=>by rw[e,di1] at di0;simp at di0)
     h4X h4a h4b
     (by unfold crs toV2;simp only[PiLp.sub_apply];have:=hL.1;unfold crs toV2 at this;linarith)).1
 have pq5' : F0.p ⟨t5,vertex_mem h5X⟩=toV2 (vC - vB)∧F0.q ⟨t5,vertex_mem h5X⟩=toV2 vC:=by
   have h5a:(C.D.tile t5).pts e2 - X=vC - vB:=by rw[ep2,xPt_sub,Nat.cast_sub hj1];push_cast;module
   have h5b:(C.D.tile t5).pts e0 - X=vC:=by rw[ep0,ej,xPt_sub];push_cast;module
   exact C.cpq9 F0 (fun e=>by rw[e,ei2] at ei1;simp at ei1)
     (fun e=>by rw[e,ei0] at ei1;simp at ei1) (fun e=>by rw[e,ei0] at ei2;simp at ei2)
     h5X h5a h5b
     (by unfold crs toV2;simp only[PiLp.sub_apply];have:=hL.1;unfold crs toV2 at this;linarith)
 set s1:AtV C.D.toRD9 X ⊕ Empty:=Sum.inl ⟨t1,vertex_mem h1X⟩;set s2:AtV C.D.toRD9 X ⊕ Empty:=Sum.inl ⟨t2,vertex_mem h2X⟩;set s3:AtV C.D.toRD9 X ⊕ Empty:=Sum.inl ⟨t3,vertex_mem h3X⟩;set s4:AtV C.D.toRD9 X ⊕ Empty:=Sum.inl ⟨t4,vertex_mem h4X⟩;set s5:AtV C.D.toRD9 X ⊕ Empty:=Sum.inl ⟨t5,vertex_mem h5X⟩;set Sout:Finset (AtV C.D.toRD9 X ⊕ Empty):={s1,s2,s3,s4,s5};have hneq:∀ {ta tb:Fin N} {ha:X∈(C.D.tile ta).carrier} {hb:X∈(C.D.tile tb).carrier},ta≠tb→(Sum.inl ⟨ta,ha⟩:AtV C.D.toRD9 X ⊕ Empty)≠Sum.inl ⟨tb,hb⟩ :=
   fun h e=>h (congrArg Subtype.val (Sum.inl.inj e))
 have hsumOut:∑ s∈Sout,wd (Sum.elim F0.p F0.pe s) (Sum.elim F0.q F0.qe s)=2*Real.pi - C.α:=by
   have hn1:s1∉({s2,s3,s4,s5}:Finset _):=by intro h;simp only[Finset.mem_insert,Finset.mem_singleton] at h;rcases h with h | h | h | h;exact hneq h12 h;exact hneq h13 h;exact hneq h14 h;exact hneq h15 h
   have hn2:s2∉({s3,s4,s5}:Finset _):=by intro h;simp only[Finset.mem_insert,Finset.mem_singleton] at h;rcases h with h | h | h;exact hneq h23 h;exact hneq h24 h;exact hneq h25 h
   have hn3:s3∉({s4,s5}:Finset _):=by intro h;simp only[Finset.mem_insert,Finset.mem_singleton] at h;rcases h with h | h;exact hneq h34 h;exact hneq h35 h
   have hn4:s4∉({s5}:Finset _):=by intro h;exact hneq h45 (Finset.mem_singleton.mp h)
   rw[Finset.sum_insert hn1,Finset.sum_insert hn2,Finset.sum_insert hn3,Finset.sum_insert hn4,Finset.sum_singleton];dsimp only[s1,s2,s3,s4,s5,Sum.elim];rw[C.woc9 F0 h1X,C.woc9 F0 h2X,C.woc9 F0 h3X,C.woc9 F0 h4X,C.woc9 F0 h5X,ai1,bi2,ci0,di2,ei1,C.hA0,C.hA1,C.hA2];linarith[C.hrel]
 have hnoOut:∀ s∈Sout,¬ Par (Sum.elim F0.p F0.pe s) (toV2 vC):=by
   intro s hs;simp only[Sout,Finset.mem_insert,Finset.mem_singleton] at hs;rcases hs with rfl | rfl | rfl | rfl | rfl
   · dsimp only[s1,Sum.elim];rw[pq1'];exact par_ne_crs (by unfold crs toV2;simp only[PiLp.sub_apply];have:=hL.1;unfold crs toV2 at this;linarith)
   · dsimp only[s2,Sum.elim];rw[pq2'];exact par_ne_crs (by unfold crs toV2;simp only[PiLp.neg_apply];have:=hL.1;unfold crs toV2 at this;linarith)
   · dsimp only[s3,Sum.elim];rw[pq3'];have e:toV2 (-vC)=neg2 (toV2 vC):=by unfold toV2 neg2;ext<;>simp
     rw[e];intro hp;exact par_not_neg (par_refl (C.vC_ne_zero hL)) hp.symm
   · dsimp only[s4,Sum.elim];rw[pq4'];exact par_ne_crs (by unfold crs toV2;have:=hL.1;unfold crs toV2 at this;linarith)
   · dsimp only[s5,Sum.elim];rw[pq5'.1];exact par_ne_crs (by unfold crs toV2;simp only[PiLp.sub_apply];have:=hL.1;unfold crs toV2 at this;linarith)
 obtain⟨x,hxSin,hxPar⟩:=C.next_in_sin F0 Sout (fun u=>u.elim)
   (sPrev:=s5) (by dsimp only[s5,Sum.elim];rw[pq5'.2];exact par_refl (C.vC_ne_zero hL)) hnoOut
 obtain⟨hxCr,v0,hv0,hi0⟩:=C.alpha_tile_at_alpha_gap F0 Sout (fun u=>u.elim) hsumOut hxSin;rcases C.alpha_step_or_b hL F0 hxCr hxPar hv0 hi0 with hdel | ⟨uB,hSB,hdB⟩
 · exact Or.inl hdel
 · exact Or.inr ⟨x.1,uB,hSB,hdB⟩
theorem lbk9 {sideIdx:Fin 3} {U vC vB:Plane} {n:ℕ} (hRun:C.IR9 sideIdx U vC vB n):
   ∀(d s r i0:ℕ),n - s=d→1 ≤ r→ r < s→ s ≤ n→ C.HT9 U vC vB s r→ i0 < s - r→(∃(tB:Fin N) (uB:Plane),TriStep (C.D.tile tB) (toV2 vC) (xPt U vC vB i0 r) uB∧dist (xPt U vC vB i0 r) uB=C.b)→ False:=by
 intro d
 induction d using Nat.strong_induction_on with
 | h d ih =>
   intro s r i0 hd hr1 hrs hsn hTrap hi0 ⟨tB,uB,hSB,hdB⟩
   haveI:HasFansC C.D.toRD9:=C.hF
   have hL:=hRun.1;have hnk:(n:ℤ) < C.k:=hRun.2.2.1;set R:=xPt U vC vB (s - r) r;have hlen_pos:0 < s - r - i0:=by omega
   obtain⟨LR,WR,hLRne⟩:=C.walkR_of_nabla_row hL r hr1 (s - r) (s - r - i0) (by omega)
     (fun i hi1 hi2=>hTrap.2 i (r - 1) (by omega) (by omega))
   have hi0_eq:s - r - (s - r - i0)=i0:=by omega
   rw[hi0_eq] at WR;have hWT_or:=wak9 C.D C.P C.hreg (C.vC_ne_zero hL) WR (hLRne hlen_pos) hSB;have hRstr:R∈interior C.D.region∧∃ j A B,∃ σ:ℝ,TriStep (C.D.tile j) (toV2 vC) A B∧0 < σ∧σ < 1∧R=A+σ•(B - A)∧R∈(C.D.tile j).carrier∧(∀ k,(C.D.tile j).pts k≠R)∧crs (toV2 vC) (toV2 (R - A))=0:=by
     rcases hWT_or with ⟨LT,hLTne,WT,hhd⟩ | hstr
     · exfalso;have hcnt:=walkT_counts C.D C.idx C.hidx C.hS0 C.hS1 C.hS2
         C.sides_ne.1 C.sides_ne.2.1 C.sides_ne.2.2 WT
       have hdist_r:dist (xPt U vC vB i0 r) R=((s - r - i0:ℕ):ℝ)*C.c:=by
         rw[dist_comm,dist_eq_norm,xPt_sub];have hsub:(((s - r:ℕ):ℝ) - (i0:ℝ))•vC+((r:ℝ) - (r:ℝ))•vB =
             ((s - r - i0:ℕ):ℝ)•vC:=by
           have:((s - r - i0:ℕ):ℝ)=((s - r:ℕ):ℝ) - i0:=Nat.cast_sub (by omega:i0 ≤ s - r)
           rw[this];module
         rw[hsub,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _),hL.2.1]
       set pa:=(LT.filter (fun e=>decide (dist e.2.1 e.2.2=C.a))).length;set pb:=(LT.filter (fun e=>decide (dist e.2.1 e.2.2=C.b))).length;set pc:=(LT.filter (fun e=>decide (dist e.2.1 e.2.2=C.c))).length;have heqZ:(pa:ℤ)*(C.m*C.k)+(pb:ℤ)*(C.k^2 - C.m^2)+(pc:ℤ)*C.k^2 =
           ((s - r - i0:ℕ):ℤ)*C.k^2:=by
         have hR' : ((pa:ℤ)*(C.m*C.k)+(pb:ℤ)*(C.k^2 - C.m^2)+(pc:ℤ)*C.k^2:ℝ) =
             (((s - r - i0:ℕ):ℤ)*C.k^2:ℝ):=by
           have h2:=hcnt.2;rw[hdist_r,C.ha,C.hb,C.hc] at h2;push_cast;linarith
         exact_mod_cast hR'
       have hpb0:pb=0:=edge_decomp_C C.hm C.hmk C.hcop (by omega) heqZ
       have hmem_head:(tB,xPt U vC vB i0 r,uB)∈LT:=by
         cases hLT:LT with
         | nil=>exact absurd hLT hLTne
         | cons e' rest=>simp[hLT] at hhd;rw[hhd];exact List.mem_cons_self
       have hmem_filt:(tB,xPt U vC vB i0 r,uB)∈LT.filter (fun e=>decide (dist e.2.1 e.2.2=C.b)) :=
         List.mem_filter.mpr ⟨hmem_head,decide_eq_true hdB⟩
       have hpos_pb:0 < pb:=List.length_pos_of_mem hmem_filt;omega
     · exact hstr
   obtain⟨hRint,tStr,A_str,B_str,σ_str,hS_str,hσ0,hσ1,hR_str,hRmem,hRnv,hRline⟩:=hRstr;obtain⟨tN,n0,n1,n2,ni0,ni1,ni2,np0,np1,np2⟩:=hTrap.2 (s - r - 1) (r - 1) (by omega) (by omega)
   obtain⟨tD,d0,d1,d2,di0,di1,di2,dp0,dp1,dp2⟩:=hTrap.1 (s - r) (r - 1) (by omega) (by omega)
   have esr:s - r - 1+1=s - r:=by omega
   have er1:r - 1+1=r:=by omega
   have hNR:(C.D.tile tN).pts n0=R:=by simpa[R,esr,er1] using np0
   have hDR:(C.D.tile tD).pts d2=R:=by simpa[R,er1] using dp2
   obtain⟨F0⟩:=extFan_interior C.D.toRD9 R ⟨tN,n0,hNR⟩ hRint;have hSN_ne:tStr≠tN:=(C.ne_tile_of_straddle hNR hRnv).symm;have hSD_ne:tStr≠tD:=(C.ne_tile_of_straddle hDR hRnv).symm;have hND_ne:tN≠tD:=C.nti9 hNR hDR (by rw[ni0,di2];decide)
   set sS:AtV C.D.toRD9 R ⊕ Empty:=Sum.inl ⟨tStr,hRmem⟩;set sN:AtV C.D.toRD9 R ⊕ Empty:=Sum.inl ⟨tN,vertex_mem hNR⟩;set sD:AtV C.D.toRD9 R ⊕ Empty:=Sum.inl ⟨tD,vertex_mem hDR⟩;set Sout:Finset (AtV C.D.toRD9 R ⊕ Empty):={sS,sN,sD};have hneq:∀ {ta tb:Fin N} {ha:R∈(C.D.tile ta).carrier} {hb:R∈(C.D.tile tb).carrier},ta≠tb→(Sum.inl ⟨ta,ha⟩:AtV C.D.toRD9 R ⊕ Empty)≠Sum.inl ⟨tb,hb⟩ :=
     fun h e=>h (congrArg Subtype.val (Sum.inl.inj e))
   have hsumOut:∑ s∈Sout,wd (Sum.elim F0.p F0.pe s) (Sum.elim F0.q F0.qe s)=2*Real.pi - C.β:=by
     have hn1:sS∉({sN,sD}:Finset _):=by intro h;simp only[Finset.mem_insert,Finset.mem_singleton] at h;rcases h with h | h;exact hneq hSN_ne h;exact hneq hSD_ne h
     have hn2:sN∉({sD}:Finset _):=by intro h;exact hneq hND_ne (Finset.mem_singleton.mp h)
     rw[Finset.sum_insert hn1,Finset.sum_insert hn2,Finset.sum_singleton];dsimp only[sS,sN,sD,Sum.elim];rw[C.wd_of_straddle F0 hRmem hRnv,C.woc9 F0 hNR,C.woc9 F0 hDR,ni0,di2,C.hA0,C.hA2];linarith[C.hrel]
   have hS_par:=(straight_dir ⟨tStr,hRmem⟩ (F0.hok _) (F0.hloc _) (F0.hspec _) hRnv hS_str hRline).1;have hN_p:F0.p ⟨tN,vertex_mem hNR⟩=toV2 (-vC):=by
     have hNa:(C.D.tile tN).pts n1 - R=-vC:=by rw[np1,er1,xPt_sub,Nat.cast_sub (by omega:1 ≤ s - r)];push_cast;module
     have hNb:(C.D.tile tN).pts n2 - R=-vB:=by rw[np2,esr,xPt_sub,Nat.cast_sub hr1];push_cast;module
     exact (C.cpq9 F0 (fun e=>by rw[e,ni1] at ni0;simp at ni0)
       (fun e=>by rw[e,ni2] at ni0;simp at ni0) (fun e=>by rw[e,ni2] at ni1;simp at ni1)
       hNR hNa hNb
       (by unfold crs toV2;simp only[PiLp.neg_apply];have:=hL.1;unfold crs toV2 at this;linarith)).1
   have hD_pq:F0.p ⟨tD,vertex_mem hDR⟩=toV2 (-vB)∧F0.q ⟨tD,vertex_mem hDR⟩=toV2 (vC - vB):=by
     have hDa:(C.D.tile tD).pts d0 - R=-vB:=by rw[dp0,xPt_sub,Nat.cast_sub hr1];push_cast;module
     have hDb:(C.D.tile tD).pts d1 - R=vC - vB:=by rw[dp1,xPt_sub,Nat.cast_sub hr1];push_cast;module
     exact C.cpq9 F0 (fun e=>by rw[e,di0] at di2;simp at di2)
       (fun e=>by rw[e,di1] at di2;simp at di2) (fun e=>by rw[e,di1] at di0;simp at di0)
       hDR hDa hDb
       (by unfold crs toV2;simp only[PiLp.sub_apply,PiLp.neg_apply];have:=hL.1;unfold crs toV2 at this;linarith)
   have hnoOut:∀ s∈Sout,¬ Par (Sum.elim F0.p F0.pe s) (toV2 (vC - vB)):=by
     intro s hs;simp only[Sout,Finset.mem_insert,Finset.mem_singleton] at hs;rcases hs with rfl | rfl | rfl
     · dsimp only[sS,Sum.elim];intro hp;have h1:=hS_par.symm.trans hp;have:=h1.1;unfold crs toV2 at this;simp only[PiLp.sub_apply] at this;have:=hL.1;unfold crs toV2 at this;linarith
     · dsimp only[sN,Sum.elim];rw[hN_p];exact par_ne_crs (by unfold crs toV2;simp only[PiLp.sub_apply,PiLp.neg_apply];have:=hL.1;unfold crs toV2 at this;linarith)
     · dsimp only[sD,Sum.elim];rw[hD_pq.1];exact par_ne_crs (by unfold crs toV2;simp only[PiLp.sub_apply,PiLp.neg_apply];have:=hL.1;unfold crs toV2 at this;linarith)
   obtain⟨xR,hxRSin,hxRPar⟩:=C.next_in_sin F0 Sout (fun u=>u.elim)
     (sPrev:=sD) (by dsimp only[sD,Sum.elim];rw[hD_pq.2];exact par_refl (C.vCB_ne_zero hL)) hnoOut
   have hΘlt:2*Real.pi - ∑ s∈Sout,wd (Sum.elim F0.p F0.pe s) (Sum.elim F0.q F0.qe s) < Real.pi:=by rw[hsumOut];linarith[C.hrel,C.hα_pos,C.hβ_pos]
   obtain⟨hall,c0,c1,c2,-,hlin,hmem,-,-,hc2z,-⟩ :=
     sector_complement C.D C.idx C.hidxA C.hα C.hrel C.hA0 C.hA1 C.hA2 F0 Sout (fun u=>u.elim) hΘlt
   rw[hsumOut] at hlin;have hind:=C.int_indep ((c0:ℤ)+2*c2) ((c1:ℤ)+c2 - 1) (by push_cast;linear_combination hlin)
   have hc20:c2=0:=by omega
   obtain⟨xR', hxR', hcrR⟩:=hall (Sum.inl xR) hxRSin;rcases Sum.inl.inj hxR' with rfl
   obtain⟨vR,hvR,-⟩:=hmem (Sum.inl xR) hxRSin xR rfl;obtain⟨kkR,flR,hkkR,hpR,hqR⟩:=scd9 (F0.hspec xR) ⟨vR,hvR⟩;have hSR:=triStep_of_start kkR flR hkkR hpR hqR hcrR hxRPar;have hno_gamR:∀ v,(C.D.tile xR.1).pts v=R→ C.idx xR.1 v≠2 :=
     fun v hv=>hc2z hc20 (Sum.inl xR) hxRSin xR rfl v hv
   have hNab_slant:∀ j < r,C.HN9 U vC vB (s - 1 - j) j :=
     C.san9 hL hr1 hrs.le (by omega)
       (fun j hj=>hTrap.1 (s - 1 - j) j hj (by omega))
       (fun j hj=>hTrap.2 (s - 2 - j) j (by omega) (by omega))
       (C.seg_not_interior sideIdx (hRun.2.2.2.2.1 s hsn)) hSR hno_gamR
   have hslt:s < n:=C.slb9 hRun (by omega) hsn (hNab_slant 0 hr1)
   have hDel_s0:C.HD9 U vC vB s 0 :=
     C.asr9 hRun (by omega) hslt (hTrap.1 (s - 1) 0 hr1 (by omega)) (hNab_slant 0 hr1)
   have hG:∀ j,1 ≤ j→ j < r→ C.HD9 U vC vB (s - j) j∨∃(t:Fin N) (uB:Plane),TriStep (C.D.tile t) (toV2 vC) (xPt U vC vB (s - j) j) uB∧dist (xPt U vC vB (s - j) j) uB=C.b:=by
     intro j hj1 hjr;have hDu:=hTrap.1 (s - j - 1) j hjr (by omega)
     have hDl:=hTrap.1 (s - j) (j - 1) (by omega) (by omega)
     have hNw:=hTrap.2 (s - j - 1) (j - 1) (by omega) (by omega)
     have hNu:C.HN9 U vC vB (s - j - 1) j:=by
       have h1:=hNab_slant j hjr;have e:s - 1 - j=s - j - 1:=by omega
       rwa[e] at h1
     have hNl:C.HN9 U vC vB (s - j) (j - 1):=by
       have h1:=hNab_slant (j - 1) (by omega)
       have e:s - 1 - (j - 1)=s - j:=by omega
       rwa[e] at h1
     exact C.gai9 hL hj1 (by omega) hDu hDl hNw hNu hNl
   by_cases hallD:∀ j,1 ≤ j→ j < r→ C.HD9 U vC vB (s - j) j
   · refine ih (n - (s+1)) (by omega) (s+1) r i0 rfl hr1 (by omega) (by omega) ?_ (by omega) ⟨tB,uB,hSB,hdB⟩
     refine⟨fun i j hj hij=>?_,fun i j hj hij=>?_⟩
     · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hlt' | heq'
       · exact hTrap.1 i j hj hlt'
       · cases j with
         | zero =>
           have hi:i=s:=by omega
           subst hi;exact hDel_s0
         | succ j' =>
           have hi:i=s - (j' + 1):=by omega
           subst hi;exact hallD (j' + 1) (by omega) hj
     · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hlt' | heq'
       · exact hTrap.2 i j hj hlt'
       · have hi:i=s - 1 - j:=by omega
         subst hi;exact hNab_slant j hj
   · push Not at hallD
     have hex:∃ j,1 ≤ j∧j < r∧¬ C.HD9 U vC vB (s - j) j:=by obtain⟨j,hj1,hjr,hnd⟩:=hallD;exact⟨j,hj1,hjr,hnd⟩
     set jStar:=Nat.find hex;have hjSpec:=Nat.find_spec hex;have hjMin:∀ j,1 ≤ j→ j < jStar→ C.HD9 U vC vB (s - j) j:=by
       intro j hj1 hlt'
       by_contra hnd
       exact Nat.find_min hex hlt' ⟨hj1,by omega,hnd⟩
     have hBstar:=(hG jStar hjSpec.1 hjSpec.2.1).resolve_left hjSpec.2.2;refine ih (n - (s+1)) (by omega) (s+1) jStar (s - jStar) rfl hjSpec.1 (by omega) (by omega) ?_ (by omega) hBstar
     refine⟨fun i j hj hij=>?_,fun i j hj hij=>?_⟩
     · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hlt' | heq'
       · exact hTrap.1 i j (by omega) hlt'
       · cases j with
         | zero =>
           have hi:i=s:=by omega
           subst hi;exact hDel_s0
         | succ j' =>
           have hi:i=s - (j' + 1):=by omega
           subst hi;exact hjMin (j' + 1) (by omega) hj
     · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hlt' | heq'
       · exact hTrap.2 i j (by omega) hlt'
       · have hi:i=s - 1 - j:=by omega
         subst hi;exact hNab_slant j (by omega)
set_option maxHeartbeats 800000 in
theorem lrb9 {sideIdx:Fin 3} {U vC vB:Plane} {n:ℕ} (hRun:C.IR9 sideIdx U vC vB n) {t0:Fin N} {u0:Plane} (hS0:TriStep (C.D.tile t0) (toV2 vB) (xPt U vC vB 0 0) u0) (hd0:dist (xPt U vC vB 0 0) u0≠C.b):False:=by
 haveI:HasFansC C.D.toRD9:=C.hF
 have hL:=hRun.1;have hnk:(n:ℤ) < C.k:=hRun.2.2.1;have hstep:∀ w,1 ≤ w→ w ≤ n→ C.HT9 U vC vB w w→ w < n∧C.HT9 U vC vB (w+1) (w+1):=by
   intro w hw1 hwn hTrap;set Ppt:=xPt U vC vB 0 w;obtain⟨LR,WR,hLRne⟩:=C.walkR_of_delta_b hL w w le_rfl (fun j _ hj=>hTrap.1 0 j hj (by omega))
   have hw0:w - w=0:=Nat.sub_self w;rw[hw0] at WR;have hWT_or:=wak9 C.D C.P C.hreg (C.vB_ne_zero hL) WR (hLRne hw1) hS0;have hPstr:Ppt∈interior C.D.region∧∃ j A B,∃ σ:ℝ,TriStep (C.D.tile j) (toV2 vB) A B∧0 < σ∧σ < 1∧Ppt=A+σ•(B - A)∧Ppt∈(C.D.tile j).carrier∧(∀ k,(C.D.tile j).pts k≠Ppt)∧crs (toV2 vB) (toV2 (Ppt - A))=0:=by
     rcases hWT_or with ⟨LT,hLTne,WT,hhd⟩ | hstr
     · exfalso;have hcnt:=walkT_counts C.D C.idx C.hidx C.hS0 C.hS1 C.hS2
         C.sides_ne.1 C.sides_ne.2.1 C.sides_ne.2.2 WT
       have hdist_w:dist (xPt U vC vB 0 0) Ppt=(w:ℝ)*C.b:=by
         rw[dist_comm,dist_eq_norm,xPt_sub];push_cast;have:((0:ℝ) - 0)•vC+((w:ℝ) - 0)•vB=(w:ℝ)•vB:=by module
         rw[this,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg w),hL.2.2.1]
       set pa:=(LT.filter (fun e=>decide (dist e.2.1 e.2.2=C.a))).length;set pb:=(LT.filter (fun e=>decide (dist e.2.1 e.2.2=C.b))).length;set pc:=(LT.filter (fun e=>decide (dist e.2.1 e.2.2=C.c))).length;have heqZ:(pa:ℤ)*(C.m*C.k)+(pb:ℤ)*(C.k^2 - C.m^2)+(pc:ℤ)*C.k^2 =
           (w:ℤ)*(C.k^2 - C.m^2):=by
         have hR' : ((pa:ℤ)*(C.m*C.k)+(pb:ℤ)*(C.k^2 - C.m^2)+(pc:ℤ)*C.k^2:ℝ) =
             ((w:ℤ)*(C.k^2 - C.m^2):ℝ):=by
           have h2:=hcnt.2;rw[hdist_w,C.ha,C.hb,C.hc] at h2;push_cast;linarith
         exact_mod_cast hR'
       obtain⟨hpa0,hpbw,hpc0⟩:=edge_decomp_B C.hm C.hmk C.hcop (by omega) heqZ
       have hall_b:∀ e∈LT,dist e.2.1 e.2.2=C.b:=by
         have hflen:(LT.filter (fun e=>decide (dist e.2.1 e.2.2=C.b))).length=LT.length:=by have:=hcnt.1;omega
         intro e he;exact of_decide_eq_true ((List.length_filter_eq_length_iff.mp hflen) e he)
       have hmem_head:(t0,xPt U vC vB 0 0,u0)∈LT:=by
         have haux:∀(l:List (Fin N×Plane×Plane)) (x:Fin N×Plane×Plane),l.head?=some x→ x∈l:=by
           intro l x hx;cases l with
           | nil=>simp at hx
           | cons a as=>simp at hx;rw[hx];exact List.mem_cons_self
         exact haux LT _ hhd
       exact hd0 (hall_b (t0,xPt U vC vB 0 0,u0) hmem_head)
     · exact hstr
   obtain⟨hPint,tStr,A_str,B_str,σ_str,hS_str,hσ0,hσ1,hP_str,hPmem,hPnv,hPline⟩:=hPstr;obtain⟨tD,d0,d1,d2,di0,di1,di2,dp0,dp1,dp2⟩:=hTrap.1 0 (w - 1) (by omega) (by omega)
   have ew1:w - 1+1=w:=by omega
   have hDP:(C.D.tile tD).pts d2=Ppt:=by simpa[Ppt,ew1] using dp2
   obtain⟨F0⟩:=extFan_interior C.D.toRD9 Ppt ⟨tD,d2,hDP⟩ hPint;have hSD_ne:tStr≠tD:=(C.ne_tile_of_straddle hDP hPnv).symm;set sS:AtV C.D.toRD9 Ppt ⊕ Empty:=Sum.inl ⟨tStr,hPmem⟩;set sD:AtV C.D.toRD9 Ppt ⊕ Empty:=Sum.inl ⟨tD,vertex_mem hDP⟩;set Sout:Finset (AtV C.D.toRD9 Ppt ⊕ Empty):={sS,sD};have hneq:∀ {ta tb:Fin N} {ha:Ppt∈(C.D.tile ta).carrier} {hb:Ppt∈(C.D.tile tb).carrier},ta≠tb→(Sum.inl ⟨ta,ha⟩:AtV C.D.toRD9 Ppt ⊕ Empty)≠Sum.inl ⟨tb,hb⟩ :=
     fun h e=>h (congrArg Subtype.val (Sum.inl.inj e))
   have hsumOut:∑ s∈Sout,wd (Sum.elim F0.p F0.pe s) (Sum.elim F0.q F0.qe s)=Real.pi+(2*C.α+C.β):=by
     have hn1:sS∉({sD}:Finset _):=by intro h;exact hneq hSD_ne (Finset.mem_singleton.mp h)
     rw[Finset.sum_insert hn1,Finset.sum_singleton];dsimp only[sS,sD,Sum.elim];rw[C.wd_of_straddle F0 hPmem hPnv,C.woc9 F0 hDP,di2,C.hA2]
   have hS_par:=(straight_dir ⟨tStr,hPmem⟩ (F0.hok _) (F0.hloc _) (F0.hspec _) hPnv hS_str hPline).1;have hD_pq:F0.p ⟨tD,vertex_mem hDP⟩=toV2 (-vB)∧F0.q ⟨tD,vertex_mem hDP⟩=toV2 (vC - vB):=by
     have hDa:(C.D.tile tD).pts d0 - Ppt=-vB:=by rw[dp0,xPt_sub,Nat.cast_sub hw1];push_cast;module
     have hDb:(C.D.tile tD).pts d1 - Ppt=vC - vB:=by rw[dp1,xPt_sub,Nat.cast_sub hw1];push_cast;module
     exact C.cpq9 F0 (fun e=>by rw[e,di0] at di2;simp at di2)
       (fun e=>by rw[e,di1] at di2;simp at di2) (fun e=>by rw[e,di1] at di0;simp at di0)
       hDP hDa hDb
       (by unfold crs toV2;simp only[PiLp.sub_apply,PiLp.neg_apply];have:=hL.1;unfold crs toV2 at this;linarith)
   have hnoOut:∀ s∈Sout,¬ Par (Sum.elim F0.p F0.pe s) (toV2 (vC - vB)):=by
     intro s hs;simp only[Sout,Finset.mem_insert,Finset.mem_singleton] at hs;rcases hs with rfl | rfl
     · dsimp only[sS,Sum.elim];intro hp;have h1:=hS_par.symm.trans hp;have:=h1.1;unfold crs toV2 at this;simp only[PiLp.sub_apply] at this;have:=hL.1;unfold crs toV2 at this;linarith
     · dsimp only[sD,Sum.elim];rw[hD_pq.1];exact par_ne_crs (by unfold crs toV2;simp only[PiLp.sub_apply,PiLp.neg_apply];have:=hL.1;unfold crs toV2 at this;linarith)
   obtain⟨xP,hxPSin,hxPPar⟩:=C.next_in_sin F0 Sout (fun u=>u.elim)
     (sPrev:=sD) (by dsimp only[sD,Sum.elim];rw[hD_pq.2];exact par_refl (C.vCB_ne_zero hL)) hnoOut
   have hΘlt:2*Real.pi - ∑ s∈Sout,wd (Sum.elim F0.p F0.pe s) (Sum.elim F0.q F0.qe s) < Real.pi:=by rw[hsumOut];linarith[C.hrel,C.hα_pos,C.hβ_pos]
   obtain⟨hall,c0,c1,c2,-,hlin,hmem,-,-,hc2z,-⟩ :=
     sector_complement C.D C.idx C.hidxA C.hα C.hrel C.hA0 C.hA1 C.hA2 F0 Sout (fun u=>u.elim) hΘlt
   rw[hsumOut] at hlin;have hind:=C.int_indep ((c0:ℤ)+2*c2 - 1) ((c1:ℤ)+c2 - 1) (by push_cast;linear_combination hlin - C.hrel)
   have hc20:c2=0:=by omega
   obtain⟨xP', hxP', hcrP⟩:=hall (Sum.inl xP) hxPSin;rcases Sum.inl.inj hxP' with rfl
   obtain⟨vP,hvP,-⟩:=hmem (Sum.inl xP) hxPSin xP rfl;obtain⟨kkP,flP,hkkP,hpP,hqP⟩:=scd9 (F0.hspec xP) ⟨vP,hvP⟩;have hSP:=triStep_of_start kkP flP hkkP hpP hqP hcrP hxPPar;have hno_gamP:∀ v,(C.D.tile xP.1).pts v=Ppt→ C.idx xP.1 v≠2 :=
     fun v hv=>hc2z hc20 (Sum.inl xP) hxPSin xP rfl v hv
   have hSP' : TriStep (C.D.tile xP.1) (toV2 (vC - vB)) (xPt U vC vB (w - w) w) ((C.D.tile xP.1).pts (armP kkP flP)):=by simpa[Ppt,hw0] using hSP
   have hNab_slant:∀ j < w,C.HN9 U vC vB (w - 1 - j) j :=
     C.san9 hL hw1 le_rfl (by omega)
       (fun j hj=>hTrap.1 (w - 1 - j) j hj (by omega))
       (fun j hj=>hTrap.2 (w - 2 - j) j (by omega) (by omega))
       (C.seg_not_interior sideIdx (hRun.2.2.2.2.1 w hwn)) hSP'
       (fun v hv=>hno_gamP v (by simpa[Ppt,hw0] using hv))
   have hwlt:w < n:=C.slb9 hRun hw1 hwn (hNab_slant 0 hw1);have hDel_w0:C.HD9 U vC vB w 0 :=
     C.asr9 hRun hw1 hwlt (hTrap.1 (w - 1) 0 hw1 (by omega)) (hNab_slant 0 hw1)
   have hG_top:C.HD9 U vC vB 0 w∨∃(t:Fin N) (uB:Plane),TriStep (C.D.tile t) (toV2 vC) Ppt uB∧dist Ppt uB=C.b:=by
     have hNab_top:=hNab_slant (w - 1) (by omega)
     have e0:w - 1 - (w - 1)=0:=Nat.sub_self (w - 1);rw[e0] at hNab_top;obtain⟨tN,n0,n1,n2,ni0,ni1,ni2,np0,np1,np2⟩:=hNab_top;have hNP:(C.D.tile tN).pts n1=Ppt:=by simpa[Ppt,ew1] using np1
     have hSN_ne:tStr≠tN:=(C.ne_tile_of_straddle hNP hPnv).symm;have hDN_ne:tD≠tN:=C.nti9 hDP hNP (by rw[di2,ni1];decide)
     set sN:AtV C.D.toRD9 Ppt ⊕ Empty:=Sum.inl ⟨tN,vertex_mem hNP⟩;set Sout' : Finset (AtV C.D.toRD9 Ppt ⊕ Empty):={sS,sD,sN};have hsumOut' : ∑ s∈Sout', wd (Sum.elim F0.p F0.pe s) (Sum.elim F0.q F0.qe s)=2*Real.pi - C.α:=by
       have hn1' : sS∉({sD,sN}:Finset _):=by intro h;simp only[Finset.mem_insert,Finset.mem_singleton] at h;rcases h with h | h;exact hneq hSD_ne h;exact hneq hSN_ne h
       have hn2' : sD∉({sN}:Finset _):=by intro h;exact hneq hDN_ne (Finset.mem_singleton.mp h)
       rw[Finset.sum_insert hn1', Finset.sum_insert hn2', Finset.sum_singleton];dsimp only[sS,sD,sN,Sum.elim];rw[C.wd_of_straddle F0 hPmem hPnv,C.woc9 F0 hDP,C.woc9 F0 hNP,di2,ni1,C.hA1,C.hA2];linarith[C.hrel]
     have hN_pq:F0.p ⟨tN,vertex_mem hNP⟩=toV2 (vC - vB)∧F0.q ⟨tN,vertex_mem hNP⟩=toV2 vC:=by
       have hNa:(C.D.tile tN).pts n2 - Ppt=vC - vB:=by rw[np2,xPt_sub,Nat.cast_sub hw1];push_cast;module
       have hNb:(C.D.tile tN).pts n0 - Ppt=vC:=by rw[np0,ew1,xPt_sub];push_cast;module
       exact C.cpq9 F0 (fun e=>by rw[e,ni2] at ni1;simp at ni1)
         (fun e=>by rw[e,ni0] at ni1;simp at ni1) (fun e=>by rw[e,ni0] at ni2;simp at ni2)
         hNP hNa hNb
         (by unfold crs toV2;simp only[PiLp.sub_apply];have:=hL.1;unfold crs toV2 at this;linarith)
     have hnoOut' : ∀ s∈Sout', ¬ Par (Sum.elim F0.p F0.pe s) (toV2 vC):=by
       intro s hs;simp only[Sout', Finset.mem_insert,Finset.mem_singleton] at hs;rcases hs with rfl | rfl | rfl
       · dsimp only[sS,Sum.elim];intro hp;have h1:=hS_par.symm.trans hp;have:=h1.1;unfold crs toV2 at this;have:=hL.1;unfold crs toV2 at this;linarith
       · dsimp only[sD,Sum.elim];rw[hD_pq.1];exact par_ne_crs (by unfold crs toV2;simp only[PiLp.neg_apply];have:=hL.1;unfold crs toV2 at this;linarith)
       · dsimp only[sN,Sum.elim];rw[hN_pq.1];exact par_ne_crs (by unfold crs toV2;simp only[PiLp.sub_apply];have:=hL.1;unfold crs toV2 at this;linarith)
     obtain⟨xT,hxTSin,hxTPar⟩:=C.next_in_sin F0 Sout' (fun u=>u.elim)
       (sPrev:=sN) (by dsimp only[sN,Sum.elim];rw[hN_pq.2];exact par_refl (C.vC_ne_zero hL)) hnoOut'
     obtain⟨hxTCr,v0,hv0,hi0⟩:=C.alpha_tile_at_alpha_gap F0 Sout' (fun u=>u.elim) hsumOut' hxTSin;rcases C.alpha_step_or_b hL F0 hxTCr hxTPar hv0 hi0 with hdel | ⟨uB,hSB,hdB⟩
     · exact Or.inl hdel
     · exact Or.inr ⟨xT.1,uB,hSB,hdB⟩
   have hG_all:∀ j,1 ≤ j→ j ≤ w→ C.HD9 U vC vB (w - j) j∨∃(t:Fin N) (uB:Plane),TriStep (C.D.tile t) (toV2 vC) (xPt U vC vB (w - j) j) uB∧dist (xPt U vC vB (w - j) j) uB=C.b:=by
     intro j hj1 hjw;rcases hjw.eq_or_lt with rfl | hjlt
     · simpa[hw0] using hG_top
     · have hDu:=hTrap.1 (w - j - 1) j hjlt (by omega)
       have hDl:=hTrap.1 (w - j) (j - 1) (by omega) (by omega)
       have hNw:=hTrap.2 (w - j - 1) (j - 1) (by omega) (by omega)
       have hNu:C.HN9 U vC vB (w - j - 1) j:=by
         have h1:=hNab_slant j hjlt;have e:w - 1 - j=w - j - 1:=by omega
         rwa[e] at h1
       have hNl:C.HN9 U vC vB (w - j) (j - 1):=by
         have h1:=hNab_slant (j - 1) (by omega)
         have e:w - 1 - (j - 1)=w - j:=by omega
         rwa[e] at h1
       exact C.gai9 hL hj1 hjlt hDu hDl hNw hNu hNl
   have hallD:∀ j,1 ≤ j→ j ≤ w→ C.HD9 U vC vB (w - j) j:=by
     by_contra hnot;push Not at hnot
     have hex:∃ j,1 ≤ j∧j ≤ w∧¬ C.HD9 U vC vB (w - j) j:=by obtain⟨j,hj1,hjw,hnd⟩:=hnot;exact⟨j,hj1,hjw,hnd⟩
     set jStar:=Nat.find hex;have hjSpec:=Nat.find_spec hex;have hjMin:∀ j,1 ≤ j→ j < jStar→ C.HD9 U vC vB (w - j) j:=by
       intro j hj1 hlt'
       by_contra hnd;exact Nat.find_min hex hlt' ⟨hj1,by omega,hnd⟩
     have hBstar:=(hG_all jStar hjSpec.1 hjSpec.2.1).resolve_left hjSpec.2.2;refine C.lbk9 hRun (n - (w+1)) (w+1) jStar (w - jStar) rfl hjSpec.1 (by omega) (by omega) ?_ (by omega) hBstar
     refine⟨fun i j hj hij=>?_,fun i j hj hij=>?_⟩
     · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hlt' | heq'
       · exact hTrap.1 i j (by omega) hlt'
       · cases j with
         | zero =>
           have hi:i=w:=by omega
           subst hi;exact hDel_w0
         | succ j' =>
           have hi:i=w - (j' + 1):=by omega
           subst hi;exact hjMin (j' + 1) (by omega) hj
     · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hlt' | heq'
       · exact hTrap.2 i j (by omega) hlt'
       · have hi:i=w - 1 - j:=by omega
         subst hi;exact hNab_slant j (by omega)
   refine⟨hwlt,fun i j hj hij=>?_,fun i j hj hij=>?_⟩
   · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hlt' | heq'
     · exact hTrap.1 i j (by omega) hlt'
     · cases j with
       | zero =>
         have hi:i=w:=by omega
         subst hi;exact hDel_w0
       | succ j' =>
         have hi:i=w - (j' + 1):=by omega
         subst hi;exact hallD (j' + 1) (by omega) (by omega)
   · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hlt' | heq'
     · exact hTrap.2 i j (by omega) hlt'
     · have hi:i=w - 1 - j:=by omega
       subst hi;exact hNab_slant j (by omega)
 have hbase:C.HT9 U vC vB 1 1 :=
   ⟨fun i j hj hij=>by
      have hi:i=0:=by omega
      have hj0:j=0:=by omega
      subst hi;subst hj0;exact hRun.2.2.2.2.2.2.1,
    fun i j hj hij=>by omega⟩
 have hind:∀ w,1 ≤ w→ w ≤ n→ C.HT9 U vC vB w w:=by
   intro w hw1
   induction w with
   | zero=>omega
   | succ w ih =>
     intro hwn;rcases Nat.eq_or_lt_of_le hw1 with heq | hlt
     · have hw0' : w=0:=by omega
       subst hw0';exact hbase
     · exact (hstep w (by omega) (by omega) (ih (by omega) (by omega))).2
 exact lt_irrefl n (hstep n hRun.2.1 le_rfl (hind n hRun.2.1 le_rfl)).1
end RunCtx
end OMA.Leaf7Proof
namespace OMA.Leaf7Proof
open scoped Classical
open EM9 ED9 EG9
 ET9 ER9 EP9
 EK9 OMA.HalfFan
def revSide (i:Fin 3):Fin 3 :=
 match i with
 | ⟨0,_⟩=>2
 | ⟨1,_⟩=>1
 | ⟨2,_⟩=>0
theorem cross2_mirrorPt (u v:Plane):
   cross2 (mirrorPt u) (mirrorPt v)=-cross2 u v:=by
 unfold cross2;simp only[mirrorPt_zero,mirrorPt_one];ring
theorem mps9 (u v:Plane):mirrorPt (u - v)=mirrorPt u - mirrorPt v:=by ext i;fin_cases i<;>simp[mirrorPt]<;>ring
theorem mirrorPt_smul (r:ℝ) (u:Plane):mirrorPt (r•u)=r•mirrorPt u:=by ext i;fin_cases i<;>simp[mirrorPt]
noncomputable def mirrorPoly (P:ConvPoly 3):ConvPoly 3 where
 v:=fun j=>mirrorPt (P.v (Equiv.swap (1:Fin 3) 2 j))
 three_le:=P.three_le
 left:=by
   intro i j hi1 hi2;have hi:i=0∨i=1∨i=2:=by fin_cases i<;>simp
   have hj:j=0∨j=1∨j=2:=by fin_cases j<;>simp
   have s0:Equiv.swap (1:Fin 3) 2 0=0:=by decide
   have s1:Equiv.swap (1:Fin 3) 2 1=2:=by decide
   have s2:Equiv.swap (1:Fin 3) 2 2=1:=by decide
   rcases hi with rfl | rfl | rfl<;>rcases hj with rfl | rfl | rfl <;>
     first | exact absurd rfl hi1 | exact absurd rfl hi2 |
     (simp only[show (0:Fin 3)+1=1 from rfl,show (1:Fin 3)+1=2 from rfl,show (2:Fin 3)+1=0 from rfl,s0,s1,s2];
      rw[←mps9,←mps9,cross2_mirrorPt])
   · have h:=P.left 0 2 (by decide) (by decide)
     simp only[show (0:Fin 3)+1=1 from rfl] at h
     unfold cross2 at h ⊢;linarith
   · have h:=P.left 2 1 (by decide) (by decide)
     simp only[show (2:Fin 3)+1=0 from rfl] at h
     unfold cross2 at h ⊢;simp only[PiLp.sub_apply] at h ⊢;linarith
   · have h:=P.left 1 0 (by decide) (by decide)
     simp only[show (1:Fin 3)+1=2 from rfl] at h
     unfold cross2 at h ⊢;simp only[PiLp.sub_apply] at h ⊢;linarith
theorem mirrorPoly_carrier (P:ConvPoly 3):
   (mirrorPoly P).carrier=mirrorPt '' P.carrier:=by
 have s0:Equiv.swap (1:Fin 3) 2 0=0:=by decide
 have s1:Equiv.swap (1:Fin 3) 2 1=2:=by decide
 have s2:Equiv.swap (1:Fin 3) 2 2=1:=by decide
 have hmem:∀ x:Plane,x∈(mirrorPoly P).carrier↔mirrorPt x∈P.carrier:=by
   intro x;unfold ConvPoly.carrier;simp only[Set.mem_setOf_eq,mirrorPoly]
   constructor
   · intro h i;have hi:i=0∨i=1∨i=2:=by fin_cases i<;>simp
     rcases hi with rfl | rfl | rfl
     · have h' := h 2;simp only[show (2:Fin 3)+1=0 from rfl,show (0:Fin 3)+1=1 from rfl,s0,s2] at h' ⊢
       rw[←mirrorPt_involutive x,←mps9,←mps9,cross2_mirrorPt] at h';unfold cross2 at h' ⊢;simp only[PiLp.sub_apply] at h' ⊢;linarith
     · have h' := h 1;simp only[show (1:Fin 3)+1=2 from rfl,s1,s2] at h' ⊢
       rw[←mirrorPt_involutive x,←mps9,←mps9,cross2_mirrorPt] at h';unfold cross2 at h' ⊢;simp only[PiLp.sub_apply] at h' ⊢;linarith
     · have h' := h 0;simp only[show (0:Fin 3)+1=1 from rfl,show (2:Fin 3)+1=0 from rfl,s0,s1] at h' ⊢
       rw[←mirrorPt_involutive x,←mps9,←mps9,cross2_mirrorPt] at h';unfold cross2 at h' ⊢;simp only[PiLp.sub_apply] at h' ⊢;linarith
   · intro h i;have hi:i=0∨i=1∨i=2:=by fin_cases i<;>simp
     rcases hi with rfl | rfl | rfl
     · have h' := h 2;simp only[show (0:Fin 3)+1=1 from rfl,show (2:Fin 3)+1=0 from rfl,s0,s1] at h' ⊢
       rw[←mirrorPt_involutive x,←mps9,←mps9,cross2_mirrorPt];unfold cross2 at h' ⊢;simp only[PiLp.sub_apply] at h' ⊢;linarith
     · have h' := h 1;simp only[show (1:Fin 3)+1=2 from rfl,s1,s2] at h' ⊢
       rw[←mirrorPt_involutive x,←mps9,←mps9,cross2_mirrorPt];unfold cross2 at h' ⊢;simp only[PiLp.sub_apply] at h' ⊢;linarith
     · have h' := h 0;simp only[show (2:Fin 3)+1=0 from rfl,show (0:Fin 3)+1=1 from rfl,s0,s2] at h' ⊢
       rw[←mirrorPt_involutive x,←mps9,←mps9,cross2_mirrorPt];unfold cross2 at h' ⊢;simp only[PiLp.sub_apply] at h' ⊢;linarith
 ext x;constructor
 · intro hx;exact⟨mirrorPt x,(hmem x).mp hx,mirrorPt_involutive x⟩
 · rintro⟨y,hy,rfl⟩;exact (hmem _).mpr (by simpa using hy)
theorem mirrorPoly_e (P:ConvPoly 3) (i:Fin 3):
   (mirrorPoly P).e (revSide i)=mirrorPt (-(P.e i)):=by
 have hi:i=0∨i=1∨i=2:=by fin_cases i<;>simp
 have s0:Equiv.swap (1:Fin 3) 2 0=0:=by decide
 have s1:Equiv.swap (1:Fin 3) 2 1=2:=by decide
 have s2:Equiv.swap (1:Fin 3) 2 2=1:=by decide
 rcases hi with rfl | rfl | rfl <;>
   (simp only[ConvPoly.e,mirrorPoly,revSide,show (0:Fin 3)+1=1 from rfl,show (1:Fin 3)+1=2 from rfl,show (2:Fin 3)+1=0 from rfl,s0,s1,s2];
    rw[←mps9];congr 1;abel)
theorem mirrorPoly_v_start (P:ConvPoly 3) (i:Fin 3):
   (mirrorPoly P).v (revSide i)=mirrorPt (P.v (i+1)):=by
 have hi:i=0∨i=1∨i=2:=by fin_cases i<;>simp
 rcases hi with rfl | rfl | rfl <;>
   simp[mirrorPoly,revSide,show (0:Fin 3)+1=1 from rfl,show (1:Fin 3)+1=2 from rfl,show (2:Fin 3)+1=0 from rfl,show Equiv.swap (1:Fin 3) 2 0=0 from by decide,show Equiv.swap (1:Fin 3) 2 1=2 from by decide,show Equiv.swap (1:Fin 3) 2 2=1 from by decide]
theorem mirrorPoly_v_end (P:ConvPoly 3) (i:Fin 3):
   (mirrorPoly P).v (revSide i+1)=mirrorPt (P.v i):=by
 have hi:i=0∨i=1∨i=2:=by fin_cases i<;>simp
 rcases hi with rfl | rfl | rfl <;>
   simp[mirrorPoly,revSide,show (0:Fin 3)+1=1 from rfl,show (1:Fin 3)+1=2 from rfl,show (2:Fin 3)+1=0 from rfl,show Equiv.swap (1:Fin 3) 2 0=0 from by decide,show Equiv.swap (1:Fin 3) 2 1=2 from by decide,show Equiv.swap (1:Fin 3) 2 2=1 from by decide]
noncomputable def mirrorCRD {N:ℕ} (D:CRD9 N):CRD9 N where
 region:=mirrorPt '' D.region
 tile:=fun i=>Tri.mirror (D.tile i)
 covers:=by
   have h1:(⋃ i,(Tri.mirror (D.tile i)).carrier)=mirrorPt '' (⋃ i,(D.tile i).carrier):=by simp only[Tri.carrier_mirror,Set.image_iUnion]
   rw[h1,D.covers]
 interiors_disjoint:=by
   intro i j hij;have hdis:=D.interiors_disjoint hij;rw[Tri.carrier_mirror,Tri.carrier_mirror];have hi:interior (mirrorPt '' (D.tile i).carrier)=mirrorPt '' interior (D.tile i).carrier :=
     (mirrorHomeo.image_interior (D.tile i).carrier).symm
   have hj:interior (mirrorPt '' (D.tile j).carrier)=mirrorPt '' interior (D.tile j).carrier :=
     (mirrorHomeo.image_interior (D.tile j).carrier).symm
   rw[hi,hj];exact Set.disjoint_image_of_injective mirrorPt_injective hdis
 model:=D.model
 tiles_congruent:=fun i=>by
   obtain⟨f,σ,hf⟩:=D.tiles_congruent i;refine⟨mirrorIso.trans f,σ,fun k=>?_⟩
   simp[Tri.mirror_pts,hf k]
theorem triStep_mirror {T:Tri} {u A B:Plane} (hS:TriStep T (toV2 u) A B):
   TriStep (Tri.mirror T) (toV2 (mirrorPt (-u))) (mirrorPt B) (mirrorPt A):=by
 obtain⟨k,f,g,hk,hf,hfk,hgk,hgf,hpar,hleft⟩:=id hS;obtain⟨c,hc,hce⟩:=hpar.smul;refine⟨f,k,g,by simp[Tri.mirror_pts,hf],by simp[Tri.mirror_pts,hk],hfk.symm,hgf,hgk,?_,?_⟩
 · have hAB:B - A=c•u:=by
     apply pt_ext
     · have:=congrArg Prod.fst hce;simpa[toV2] using this
     · have:=congrArg Prod.snd hce;simpa[toV2] using this
   have hBA:mirrorPt A - mirrorPt B=c•mirrorPt (-u):=by rw[←mps9,show A - B=-(B - A) by abel,hAB,←smul_neg,mirrorPt_smul]
   refine⟨?_,?_⟩
   · rw[hBA];unfold crs toV2;simp only[PiLp.smul_apply,smul_eq_mul];ring
   · rw[hBA];unfold dt toV2;simp only[PiLp.smul_apply,smul_eq_mul]
     have hu2:0 < mirrorPt (-u) 0^2+mirrorPt (-u) 1^2:=by
       have hne:=hpar.ne_right
       by_contra hle;push Not at hle
       apply hne;unfold toV2;simp only[mirrorPt_zero,mirrorPt_one,PiLp.neg_apply,neg_neg,neg_sq] at hle;ext
       · change u 0=0;nlinarith[sq_nonneg (u 0),sq_nonneg (u 1)]
       · change u 1=0;nlinarith[sq_nonneg (u 0),sq_nonneg (u 1)]
     nlinarith
 · simp only[Tri.mirror_pts];rw[←mps9];have hcr:crs (toV2 (mirrorPt (-u))) (toV2 (mirrorPt (T.pts g - B))) =
       crs (toV2 u) (toV2 (T.pts g - A)):=by
     have hAB:B - A=c•u:=by
       apply pt_ext
       · have:=congrArg Prod.fst hce;simpa[toV2] using this
       · have:=congrArg Prod.snd hce;simpa[toV2] using this
     have hsub:T.pts g - B=(T.pts g - A) - c•u:=by rw[←hAB];abel
     rw[hsub];unfold crs toV2;simp only[mirrorPt_zero,mirrorPt_one,PiLp.neg_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul];ring
   rw[hcr];exact hleft
namespace RunCtx
variable {N:ℕ} (C:RunCtx N)
noncomputable def mirror:RunCtx N where
 D:=mirrorCRD C.D
 hF:=hasFansC_poly (mirrorCRD C.D).toRD9 (mirrorPoly C.P) (by
   show mirrorPt '' C.D.region=(mirrorPoly C.P).carrier
   rw[C.hreg,mirrorPoly_carrier])
 P:=mirrorPoly C.P
 hreg:=by show mirrorPt '' C.D.region=(mirrorPoly C.P).carrier;rw[C.hreg,mirrorPoly_carrier]
 idx:=C.idx
 hidx:=fun i k k' => by simp only[mirrorCRD,Tri.mirror_pts,mirrorPt_dist];exact C.hidx i k k'
 hidxA:=fun i v=>by
   show C.D.model.angleAt (C.idx i v)=(Tri.mirror (C.D.tile i)).angleAt v
   rw[C.hidxA i v];unfold Tri.angleAt cornerAngle EuclideanGeometry.angle InnerProductGeometry.angle;simp only[Tri.mirror_pts,vsub_eq_sub,←mps9];have hnorm:∀ w:Plane,‖mirrorPt w‖=‖w‖:=fun w=>by
     have:=mirrorPt_dist w 0
     simpa[dist_eq_norm,show mirrorPt 0=0 by ext k;fin_cases k<;>simp[mirrorPt]] using this
   have hinner:∀ u w:Plane,inner ℝ (mirrorPt u) (mirrorPt w)=inner ℝ u w:=fun u w=>by rw[EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,dotProduct,Fin.sum_univ_two,Fin.sum_univ_two];simp[mirrorPt_zero,mirrorPt_one]
   rw[hinner,hnorm,hnorm]
 α:=C.α
 β:=C.β
 a:=C.a
 b:=C.b
 c:=C.c
 hα:=C.hα
 hrel:=C.hrel
 hA0:=C.hA0
 hA1:=C.hA1
 hA2:=C.hA2
 hS0:=C.hS0
 hS1:=C.hS1
 hS2:=C.hS2
 m:=C.m
 k:=C.k
 hm:=C.hm
 hmk:=C.hmk
 hcop:=C.hcop
 ha:=C.ha
 hb:=C.hb
 hc:=C.hc
 hcorn_nogam:=fun j=>by
   have heq:cnt (mirrorCRD C.D) C.idx ((mirrorPoly C.P).v j) 2 =
       cnt C.D C.idx (C.P.v (Equiv.swap (1:Fin 3) 2 j)) 2:=by
     unfold cnt;congr 1;ext p;simp[mirrorCRD,mirrorPoly,mirrorPt_injective.eq_iff]
   rw[heq];exact C.hcorn_nogam _
theorem eds9 {L:ℕ} (isC gL gR:ℕ→ Prop) (hhasC:∃ i < L,isC i) (hnonC:∀ i < L,¬ isC i→ gL i∨gR i) (hnoL0:¬ gL 0) (hnoRL:∀ h:0 < L,¬ gR (L - 1)) (hnoadj:∀ i,i+1 < L→¬ (gR i∧gL (i+1))):
   ∃ p q:ℕ,p < q∧q ≤ L∧(∀ i,p ≤ i→ i < q→ isC i)∧(p=0∨gR (p - 1))∧(q=L∨gL q):=by
 have hLpos:0 < L:=by obtain⟨i,hi,-⟩:=hhasC;omega
 have hpropR:∀ a b:ℕ,a ≤ b→ b ≤ L→(a=0∨gR (a - 1))→(∀ j,a ≤ j→ j < b→¬ isC j)→(b=0∨gR (b - 1)):=by
   intro a b hab hbL hstart hnc
   induction b with
   | zero=>exact Or.inl rfl
   | succ b ih =>
     rcases hab.eq_or_lt with rfl | hlt
     · exact hstart
     · right;have hprev:=ih (by omega) (by omega) (fun j hj1 hj2=>hnc j hj1 (by omega))
       have hgb:=hnonC b (by omega) (hnc b (by omega) (by omega))
       rcases hgb with hgl | hgr
       · exfalso
         cases b with
         | zero=>exact hnoL0 hgl
         | succ b' =>
           rcases hprev with h0 | hgr'
           · omega
           · exact hnoadj b' (by omega) ⟨hgr', hgl⟩
       · exact hgr
 let Good:ℕ→ Prop:=fun p=>p < L∧isC p∧(p=0∨gR (p - 1))
 have hGood_ne:∃ p,Good p:=by
   set p0:=Nat.find hhasC;obtain⟨hp0L,hp0C⟩:=Nat.find_spec hhasC;have hnone:∀ j,0 ≤ j→ j < p0→¬ isC j:=fun j _ hj hc=>Nat.find_min hhasC hj ⟨by omega,hc⟩
   exact⟨p0,hp0L,hp0C,hpropR 0 p0 (Nat.zero_le _) hp0L.le (Or.inl rfl) hnone⟩
 set S:Finset ℕ:=(Finset.range L).filter (fun p=>Good p);have hSne:S.Nonempty:=by obtain⟨p,hp⟩:=hGood_ne;exact⟨p,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp.1,hp⟩⟩
 set pMax:=S.max' hSne;have hpMax_mem:pMax∈S:=Finset.max'_mem S hSne;obtain⟨hpMaxL,hpMaxC,hpMaxW⟩:=(Finset.mem_filter.mp hpMax_mem).2;have hpMax_ge:∀ p,Good p→ p ≤ pMax:=fun p hp =>
   Finset.le_max' S p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp.1,hp⟩)
 have hqex:∃ q,pMax < q∧(q=L∨¬ isC q):=⟨L,hpMaxL,Or.inl rfl⟩;set qMax:=Nat.find hqex;obtain⟨hpq,hqend⟩:=Nat.find_spec hqex;have hqL:qMax ≤ L:=Nat.find_min' hqex ⟨hpMaxL,Or.inl rfl⟩;have hallC:∀ i,pMax ≤ i→ i < qMax→ isC i:=by
   intro i hi1 hi2;rcases hi1.eq_or_lt with rfl | hlt
   · exact hpMaxC
   · by_contra hnc;exact Nat.find_min hqex hi2 ⟨hlt,Or.inr hnc⟩
 refine⟨pMax,qMax,hpq,hqL,hallC,hpMaxW,?_⟩
 rcases hqend with hqeq | hqnc
 · exact Or.inl hqeq
 · by_cases hqL' : qMax=L
   · exact Or.inl hqL'
   · right;rcases hnonC qMax (by omega) hqnc with hgl | hgr
     · exact hgl
     · exfalso
       have hex2:∃ j,qMax < j∧j < L∧isC j:=by
         by_contra hno;push Not at hno
         have hnc_all:∀ j,qMax+1 ≤ j→ j < L→¬ isC j:=fun j hj1 hj2=>hno j (by omega) hj2
         have hfin:=hpropR (qMax+1) L (by omega) le_rfl (Or.inr (by simpa using hgr)) hnc_all
         rcases hfin with h0 | hgrL
         · omega
         · exact hnoRL hLpos hgrL
       set pNext:=Nat.find hex2;obtain⟨hqp,hpNL,hpNC⟩:=Nat.find_spec hex2;have hnc_gap:∀ j,qMax+1 ≤ j→ j < pNext→¬ isC j :=
         fun j hj1 hj2 hc=>Nat.find_min hex2 hj2 ⟨by omega,by omega,hc⟩
       have hWnext:=hpropR (qMax+1) pNext (by omega) hpNL.le (Or.inr (by simpa using hgr)) hnc_gap
       have hle:=hpMax_ge pNext ⟨hpNL,hpNC,hWnext⟩;omega
def CHS9 (sideIdx:Fin 3):Prop :=
 (∀(t:Fin N) (v0 v1 v2:Fin 3),C.idx t v0=0→ C.idx t v1=1→ C.idx t v2=2→(C.D.tile t).pts v0=C.P.v sideIdx→ Par (toV2 ((C.D.tile t).pts v1 - C.P.v sideIdx)) (toV2 (C.P.e sideIdx))→∃(t0:Fin N) (u0:Plane),TriStep (C.D.tile t0) (toV2 ((C.D.tile t).pts v2 - C.P.v sideIdx)) (C.P.v sideIdx) u0∧dist (C.P.v sideIdx) u0≠C.b) ∧
 (∀(t:Fin N) (v0 v1 v2:Fin 3),C.mirror.idx t v0=0→ C.mirror.idx t v1=1→ C.mirror.idx t v2=2→(C.mirror.D.tile t).pts v0=C.mirror.P.v (revSide sideIdx)→ Par (toV2 ((C.mirror.D.tile t).pts v1 - C.mirror.P.v (revSide sideIdx))) (toV2 (C.mirror.P.e (revSide sideIdx)))→∃(t0:Fin N) (u0:Plane),TriStep (C.mirror.D.tile t0) (toV2 ((C.mirror.D.tile t).pts v2 - C.mirror.P.v (revSide sideIdx)))
       (C.mirror.P.v (revSide sideIdx)) u0 ∧
     dist (C.mirror.P.v (revSide sideIdx)) u0≠C.b)
theorem wd_congr_par {p1 q1 p2 q2:V2} (hp:Par p1 p2) (hq:Par q1 q2):wd p1 q1=wd p2 q2:=by
 obtain⟨c1,hc1,h1⟩:=hp.smul;obtain⟨c2,hc2,h2⟩:=hq.smul;unfold wd dt crs;have harg:(⟨p1.1*q1.1+p1.2*q1.2,p1.1*q1.2 - p1.2*q1.1⟩:ℂ) =
     ((c1*c2:ℝ):ℂ)*⟨p2.1*q2.1+p2.2*q2.2,p2.1*q2.2 - p2.2*q2.1⟩:=by
   have hp1:=congrArg Prod.fst h1;have hp2:=congrArg Prod.snd h1;have hq1:=congrArg Prod.fst h2;have hq2:=congrArg Prod.snd h2;dsimp only at hp1 hp2 hq1 hq2;apply Complex.ext <;>
     simp only[Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero] <;>
     (rw[hp1,hp2,hq1,hq2];ring)
 rw[harg,Complex.arg_real_mul _ (mul_pos hc1 hc2)]
theorem kas9 {sideIdx:Fin 3} {L:List (Fin N×Plane×Plane)} (W:WalkT C.D.toRD9 (toV2 (C.P.e sideIdx)) (C.P.v sideIdx) (C.P.v (sideIdx+1)) L) {p q:ℕ} (hpq:p < q) (hqL:q ≤ L.length) (hhk:((q - p:ℕ):ℤ) < C.k) (hallC:∀ i (hi1:p ≤ i) (hi2:i < q),dist (L[i]'(by omega)).2.1 (L[i]'(by omega)).2.2=C.c)
   (hstopE:q=L.length∨∃(hq' : q < L.length) (v:Fin 3),(C.D.tile (L[q]'hq').1).pts v=(L[q]'hq').2.1∧C.idx (L[q]'hq').1 v=2)
   {v0:Fin 3} (hv0:(C.D.tile (L[p]'(by omega)).1).pts v0=(L[p]'(by omega)).2.1) (hi0:C.idx (L[p]'(by omega)).1 v0=0)
   (hRoot:∀(v1 v2:Fin 3),C.idx (L[p]'(by omega)).1 v1=1→ C.idx (L[p]'(by omega)).1 v2=2→(C.D.tile (L[p]'(by omega)).1).pts v1=(L[p]'(by omega)).2.2→∃(t0:Fin N) (u0:Plane),TriStep (C.D.tile t0) (toV2 ((C.D.tile (L[p]'(by omega)).1).pts v2 - (L[p]'(by omega)).2.1)) (L[p]'(by omega)).2.1 u0∧dist (L[p]'(by omega)).2.1 u0≠C.b):False:=by
 revert hstopE;have hpL:p < L.length:=by omega
 have hSp:=wms9 W L[p] (List.getElem_mem hpL);obtain⟨kk,f,g,hk,hf,hfk,hgk,hgf,hpar,hleft⟩:=id hSp;have hkv:kk=v0:=(C.D.tile L[p].1).indep.injective (hk.trans hv0.symm);subst hkv;have hdist_c:dist L[p].2.1 L[p].2.2=C.c:=hallC p le_rfl hpq;have hg2:C.idx L[p].1 g=2:=by
   have hd:=C.tse9 L[p].1 hfk.symm hgk.symm hgf.symm;rw[hk,hf,hdist_c] at hd;have hne:=C.sides_ne;have hw:C.idx L[p].1 g=0∨C.idx L[p].1 g=1∨C.idx L[p].1 g=2:=by generalize C.idx L[p].1 g=w;fin_cases w<;>simp
   rcases hw with h0 | h1 | h2
   · rw[h0,C.hS0] at hd;exact absurd hd.symm hne.2.2
   · rw[h1,C.hS1] at hd;exact absurd hd.symm hne.2.1
   · exact h2
 have hf1:C.idx L[p].1 f=1:=by
   have a1:(C.idx L[p].1 f).val≠0:=fun e=>((C.idx L[p].1).injective.ne hfk) (by rw[hi0];exact Fin.ext e)
   have a2:(C.idx L[p].1 f).val≠2:=fun e=>((C.idx L[p].1).injective.ne hgf.symm) (by rw[hg2];exact Fin.ext e)
   exact Fin.ext (by omega)
 set U:=L[p].2.1;set vC:=L[p].2.2 - L[p].2.1;set vB:=(C.D.tile L[p].1).pts g - L[p].2.1;have hLat:C.Lat U vC vB:=by
   refine⟨?_,?_,?_,?_⟩
   · obtain⟨c0,hc0,hce⟩:=hpar.smul
     have hvCe:crs (toV2 vC) (toV2 vB)=c0*crs (toV2 (C.P.e sideIdx)) (toV2 vB):=by have h1:=congrArg Prod.fst hce;have h2:=congrArg Prod.snd hce;unfold crs at *;rw[h1,h2];ring
     rw[hvCe];exact mul_pos hc0 hleft
   · rw[←dist_eq_norm,dist_comm];exact hdist_c
   · simp only[vB];rw[←dist_eq_norm,dist_comm];simp only[U] at hk;rw[←hk];have hd:=C.tse9 L[p].1 hgk.symm hfk.symm hgf;rw[hf1,C.hS1] at hd;exact hd
   · have hsub:vC - vB=L[p].2.2 - (C.D.tile L[p].1).pts g:=by simp only[vC,vB];abel
     rw[hsub,←dist_eq_norm,←hf];have hd:=C.tse9 L[p].1 hgf.symm hfk hgk;rw[hi0,C.hS0] at hd;exact hd
 have hchain:∀ i (hi:i+1 < L.length),L[i].2.2=L[i+1].2.1:=by
   have haux:∀ {A Z:Plane} {L' : List (Fin N×Plane×Plane)},WalkT C.D.toRD9 (toV2 (C.P.e sideIdx)) A Z L' → ∀ i (hi:i+1 < L'.length),L'[i].2.2=L'[i+1].2.1:=by
     intro A Z L' W'
     induction W' with
     | nil _=>intro i hi;simp at hi
     | @cons j1 A1 B1 Z1 L'' hS1 W'' ih =>
       intro i hi
       cases i with
       | zero =>
         cases W'' with
         | nil _=>simp at hi
         | cons _ _=>rfl
       | succ i' => exact ih i' (by simp at hi;omega)
   exact haux W
 have hpts_run:∀ j (hjle:j ≤ q - p),(∀(hj:p+j < L.length),L[p+j].2.1=xPt U vC vB j 0)∧(∀(hj:0 < j),(L[p+j - 1]'(by omega)).2.2=xPt U vC vB j 0):=by
   intro j
   induction j with
   | zero =>
     intro _;refine⟨fun _=>by simp[xPt,U],fun h=>absurd h (lt_irrefl 0)⟩
   | succ j ih =>
     intro hjle;have ih' := ih (by omega)
     have hlt:p+j < L.length:=by omega
     have hSj:=wms9 W L[p+j] (List.getElem_mem hlt);obtain⟨-,-,-,-,-,-,-,-,hpar_j,-⟩:=id hSj;have hpar_vC:Par (toV2 (L[p+j].2.2 - L[p+j].2.1)) (toV2 vC):=hpar_j.trans hpar.symm;have hBj:L[p+j].2.2=L[p+j].2.1+vC :=
       pt_eq_of_par_dist hpar_vC ((hallC (p+j) (by omega) (by omega)).trans hLat.2.1.symm)
     have hEnd:L[p+j].2.2=xPt U vC vB (j+1) 0:=by rw[hBj,ih'.1 hlt];unfold xPt;push_cast;module
     refine⟨fun hlt1=>?_,fun _=>by simpa[Nat.add_sub_cancel] using hEnd⟩
     have e:p+(j+1)=(p+j)+1:=by omega
     have hch:=hchain (p+j) (by omega)
     simpa[e] using hch.symm.trans hEnd
 have hseg_all:∀ i (hi:i < L.length),L[i].2.1∈segment ℝ (C.P.v sideIdx) (C.P.v (sideIdx+1))∧L[i].2.2∈segment ℝ (C.P.v sideIdx) (C.P.v (sideIdx+1)):=by
   have haux:∀ {A Z:Plane} {L' : List (Fin N×Plane×Plane)}
       (W' : WalkT C.D.toRD9 (toV2 (C.P.e sideIdx)) A Z L'),
       Z=C.P.v (sideIdx+1) →
       ∀(s0:ℝ),0 ≤ s0→ A=(1 - s0)•C.P.v sideIdx+s0•C.P.v (sideIdx+1) →
       ∀ i (hi:i < L'.length),L'[i].2.1∈segment ℝ (C.P.v sideIdx) (C.P.v (sideIdx+1))∧L'[i].2.2∈segment ℝ (C.P.v sideIdx) (C.P.v (sideIdx+1)):=by
     intro A Z L' W'
     induction W' with
     | nil _=>intro _ _ _ _ i hi;simp at hi
     | @cons j1 A1 B1 Z1 L'' hS1 W'' ih =>
       intro hZeq s0 hs0 hAs0 i hi;subst hZeq;obtain⟨-,-,-,-,-,-,-,-,hpar1,-⟩:=id hS1;obtain⟨c1,hc1,hce1⟩:=hpar1.smul;obtain⟨T', hT'0,hT'e,-⟩:=walkT_progress W'';have hB1:B1=(1 - (s0+c1))•C.P.v sideIdx+(s0+c1)•C.P.v (sideIdx+1):=by
         have hBA:B1 - A1=c1•C.P.e sideIdx:=by
           apply pt_ext
           · have:=congrArg Prod.fst hce1;simpa[toV2] using this
           · have:=congrArg Prod.snd hce1;simpa[toV2] using this
         calc B1=A1+(B1 - A1):=by abel
           _ = (1 - s0)•C.P.v sideIdx+s0•C.P.v (sideIdx+1)+c1•(C.P.v (sideIdx+1) - C.P.v sideIdx):=by
             rw[hBA,hAs0];rfl
           _ = (1 - (s0+c1))•C.P.v sideIdx+(s0+c1)•C.P.v (sideIdx+1):=by module
       have hEnd_e:C.P.v (sideIdx+1) - B1=T' • C.P.e sideIdx:=by
         apply pt_ext
         · have:=congrArg Prod.fst hT'e;simpa[toV2] using this
         · have:=congrArg Prod.snd hT'e;simpa[toV2] using this
       have hsum1:(1 - (s0+c1) - T')•C.P.e sideIdx=0:=by
         have h1:C.P.v (sideIdx+1) - B1=(1 - (s0+c1))•C.P.e sideIdx:=by rw[hB1];unfold ConvPoly.e;module
         calc (1 - (s0+c1) - T')•C.P.e sideIdx=(1 - (s0+c1))•C.P.e sideIdx - T' • C.P.e sideIdx:=by module
           _ = (C.P.v (sideIdx+1) - B1) - (C.P.v (sideIdx+1) - B1):=by rw[←h1,←hEnd_e]
           _ = 0:=sub_self _
       have hsc1:s0+c1 ≤ 1:=by have h0:=(smul_eq_zero.mp hsum1).resolve_right (C.P.e_ne_zero C.P.three_le sideIdx);linarith
       cases i with
       | zero =>
         simp only[List.getElem_cons_zero];exact⟨⟨1 - s0,s0,by linarith,hs0,by ring,hAs0.symm⟩,⟨1 - (s0+c1),s0+c1,by linarith,by linarith,by ring,hB1.symm⟩⟩
       | succ i' => exact ih rfl (s0+c1) (by linarith) hB1 i' (by simp at hi;omega)
   exact haux W rfl 0 le_rfl (by simp)
 have hLast:∀ {A Z:Plane} {L' : List (Fin N×Plane×Plane)}
     (W' : WalkT C.D.toRD9 (toV2 (C.P.e sideIdx)) A Z L') (hne:L' ≠ []),
     L'[L'.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne) one_pos) |>.2.2=Z:=by
   intro A Z L' W'
   induction W' with
   | nil _=>intro h;exact absurd rfl h
   | @cons _ _ _ _ L'' _ W'' ih =>
     intro _
     cases L'' with
     | nil=>cases W'';simp
     | cons _ _=>simpa using ih (List.cons_ne_nil _ _)
 intro hstopE;have hRun:C.IR9 sideIdx U vC vB (q - p):=by
   refine⟨hLat,by omega,hhk,hpar,?_,?_,?_,?_⟩
   · intro j hj
     cases j with
     | zero=>rw[←(hpts_run 0 (by omega)).1 hpL];exact (hseg_all p hpL).1
     | succ j' =>
       have hlt:p+(j' + 1) - 1 < L.length:=by omega
       rw[←(hpts_run (j' + 1) hj).2 (by omega)];exact (hseg_all _ hlt).2
   · intro j hj;have hlt:p+j < L.length:=by omega
     refine⟨L[p+j].1,?_⟩
     have hS:=wms9 W L[p+j] (List.getElem_mem hlt);rw[(hpts_run j (by omega)).1 hlt,show L[p+j].2.2=xPt U vC vB (j+1) 0 by simpa[Nat.add_sub_cancel] using (hpts_run (j+1) (by omega)).2 (by omega)] at hS
     exact hS
   · exact⟨L[p].1,kk,f,g,hi0,hf1,hg2,by simp[xPt,U,hk],by simp[xPt,U,vC,hf],by simp[xPt,U,vB]⟩
   · rcases hstopE with hqeq | ⟨hq', v,hv,hiv⟩
     · left;have hne:L≠[]:=List.ne_nil_of_length_pos (by omega)
       have hlast:=hLast W hne;have e:p+(q - p) - 1=L.length - 1:=by omega
       have h1:=(hpts_run (q - p) le_rfl).2 (by omega)
       rw[←h1];simpa[e] using hlast
     · right;have hSq:=wms9 W L[q] (List.getElem_mem hq')
       have hqpt:L[q].2.1=xPt U vC vB (q - p) 0:=by
         have e:p+(q - p)=q:=by omega
         simpa[e] using (hpts_run (q - p) le_rfl).1 (by omega)
       rw[hqpt] at hSq hv;exact⟨L[q].1,L[q].2.2,v,hSq,hv,hiv⟩
 obtain⟨t0,u0,hS0,hd0⟩:=hRoot f g hf1 hg2 hf;exact C.lrb9 hRun (by simpa[xPt,U,vB] using hS0) (by simpa[xPt,U] using hd0)
theorem ros9 {sideIdx:Fin 3} {L:List (Fin N×Plane×Plane)} (W:WalkT C.D.toRD9 (toV2 (C.P.e sideIdx)) (C.P.v sideIdx) (C.P.v (sideIdx+1)) L) {p:ℕ} (hp0:0 < p) (hpL:p < L.length) {vW:Fin 3} (hvW:(C.D.tile L[p - 1].1).pts vW=L[p - 1].2.2) (hiW:C.idx L[p - 1].1 vW=2) {v0 v1 v2:Fin 3} (hi0:C.idx L[p].1 v0=0) (hi1:C.idx L[p].1 v1=1) (hi2:C.idx L[p].1 v2=2) (hp0' : (C.D.tile L[p].1).pts v0=L[p].2.1) (hp1' : (C.D.tile L[p].1).pts v1=L[p].2.2):
   ∃(t0:Fin N) (u0:Plane),TriStep (C.D.tile t0) (toV2 ((C.D.tile L[p].1).pts v2 - L[p].2.1)) L[p].2.1 u0∧dist L[p].2.1 u0≠C.b:=by
 have hchain:L[p - 1].2.2=L[p].2.1:=by
   have haux:∀ {A Z:Plane} {L' : List (Fin N×Plane×Plane)},WalkT C.D.toRD9 (toV2 (C.P.e sideIdx)) A Z L' → ∀ i (hi:i+1 < L'.length),L'[i].2.2=L'[i+1].2.1:=by
     intro A Z L' W'
     induction W' with
     | nil _=>intro i hi;simp at hi
     | @cons _ _ _ _ _ _ W'' ih =>
       intro i hi;cases i with
       | zero=>cases W'' with | nil _=>simp at hi | cons _ _=>rfl
       | succ i' => exact ih i' (by simp at hi;omega)
   have:=haux W (p - 1) (by omega);simpa[Nat.sub_add_cancel hp0] using this
 set X:=L[p].2.1;rw[hchain] at hvW;have hSw:=wms9 W L[p - 1] (List.getElem_mem (by omega))
 have hSp:=wms9 W L[p] (List.getElem_mem hpL);obtain⟨L1,L2,hLcat,hL1ne,W1,W2,-⟩:=walkT_split_at_step W (List.getElem_mem (by omega:p - 1 < L.length))
 rw[hchain] at W1 W2;have hXne_end:X≠C.P.v (sideIdx+1):=by
   intro heq;have h1:1 ≤ cnt C.D C.idx (C.P.v (sideIdx+1)) 2 :=
     Finset.card_pos.mpr ⟨(L[p - 1].1,vW),by simp[hvW,heq,hiW]⟩
   have:=C.hcorn_nogam (sideIdx+1);omega
 have hXne_start:X≠C.P.v sideIdx:=by
   intro heq;have h1:1 ≤ cnt C.D C.idx (C.P.v sideIdx) 2 :=
     Finset.card_pos.mpr ⟨(L[p - 1].1,vW),by simp[hvW,heq,hiW]⟩
   have:=C.hcorn_nogam sideIdx;omega
 obtain⟨t1,ht10,ht1e,ht1p⟩:=walkT_progress W1;obtain⟨t2,ht20,ht2e,ht2p⟩:=walkT_progress W2;have hL2ne' : L2≠[]:=by intro h;rw[h] at W2;generalize hZ:C.P.v (sideIdx+1)=Z at W2;cases W2;exact hXne_end hZ.symm
 have ht1pos:0 < t1:=ht1p hL1ne;have ht2pos:0 < t2:=ht2p hL2ne';have hsum:t1+t2=1:=by
   have h1:X - C.P.v sideIdx=t1•C.P.e sideIdx:=by
     apply pt_ext
     · have:=congrArg Prod.fst ht1e;simpa[toV2] using this
     · have:=congrArg Prod.snd ht1e;simpa[toV2] using this
   have h2:C.P.v (sideIdx+1) - X=t2•C.P.e sideIdx:=by
     apply pt_ext
     · have:=congrArg Prod.fst ht2e;simpa[toV2] using this
     · have:=congrArg Prod.snd ht2e;simpa[toV2] using this
   have h3:(t1+t2 - 1)•C.P.e sideIdx=0:=by
     calc (t1+t2 - 1)•C.P.e sideIdx=t1•C.P.e sideIdx+t2•C.P.e sideIdx - C.P.e sideIdx:=by module
       _ = (X - C.P.v sideIdx)+(C.P.v (sideIdx+1) - X) - (C.P.v (sideIdx+1) - C.P.v sideIdx):=by rw[h1,h2];rfl
       _ = 0:=by abel
   linarith[(smul_eq_zero.mp h3).resolve_right (C.P.e_ne_zero C.P.three_le sideIdx)]
 have hXt:X=(1 - t1)•C.P.v sideIdx+t1•C.P.v (sideIdx+1):=by
   have h1:X - C.P.v sideIdx=t1•C.P.e sideIdx:=by
     apply pt_ext
     · have:=congrArg Prod.fst ht1e;simpa[toV2] using this
     · have:=congrArg Prod.snd ht1e;simpa[toV2] using this
   calc X=C.P.v sideIdx+(X - C.P.v sideIdx):=by abel
     _ = C.P.v sideIdx+t1•(C.P.v (sideIdx+1) - C.P.v sideIdx):=by rw[h1];rfl
     _ = (1 - t1)•C.P.v sideIdx+t1•C.P.v (sideIdx+1):=by module
 obtain⟨pT,F,hpTd,hpe,hqe,-⟩ :=
   fan_open_edge C.D.toRD9 C.P C.hreg sideIdx ht1pos (by linarith) ⟨L[p].1,v0,by rw[hp0', ←hXt]⟩
 change ExtFan C.D.toRD9 ((1 - t1)•C.P.v sideIdx+t1•C.P.v (sideIdx+1)) Unit at F
 generalize hXt' : (1 - t1)•C.P.v sideIdx+t1•C.P.v (sideIdx+1)=Y at F hpTd hpe hqe
 have hYX:Y=X:=hXt'.symm.trans hXt.symm;subst hYX;have htWP_ne:L[p - 1].1≠L[p].1:=C.nti9 hvW hp0' (by rw[hiW,hi0];decide)
 set sU:AtV C.D.toRD9 X ⊕ Unit:=Sum.inr ();set sW:AtV C.D.toRD9 X ⊕ Unit:=Sum.inl ⟨L[p - 1].1,vertex_mem hvW⟩;set sP:AtV C.D.toRD9 X ⊕ Unit:=Sum.inl ⟨L[p].1,vertex_mem hp0'⟩;set Sout:Finset (AtV C.D.toRD9 X ⊕ Unit):={sU,sW,sP};have hU_W:sU≠sW:=by simp[sU,sW]
 have hU_P:sU≠sP:=by simp[sU,sP]
 have hW_P:sW≠sP:=fun e=>htWP_ne (congrArg Subtype.val (Sum.inl.inj e));have hsumOut:∑ s∈Sout,wd (Sum.elim F.p F.pe s) (Sum.elim F.q F.qe s)=2*Real.pi - C.β:=by
   rw[Finset.sum_insert (by simp[hU_W,hU_P]),Finset.sum_insert (by simp[hW_P]),Finset.sum_singleton]
   dsimp only[sU,sW,sP,Sum.elim];rw[hpe,hqe,wd_ext hpTd.ne_left,C.woc9 F hvW,C.woc9 F hp0', hiW,hi0,C.hA0,C.hA2];linarith[C.hrel]
 set vB:=(C.D.tile L[p].1).pts v2 - X;have hSp_pq:F.p ⟨L[p].1,vertex_mem hp0'⟩=toV2 (L[p].2.2 - X)∧F.q ⟨L[p].1,vertex_mem hp0'⟩=toV2 vB:=by
   obtain⟨kk,f,g,hk,hf,hfk,hgk,hgf,hparP,hleftP⟩:=id hSp;have hkv:kk=v0:=(C.D.tile L[p].1).indep.injective (hk.trans hp0'.symm);have hfv:f=v1:=(C.D.tile L[p].1).indep.injective (hf.trans hp1'.symm);have hgv:g=v2:=by
     have a1:v0.val≠v1.val:=fun e=>by rw[Fin.ext e,hi1] at hi0;simp at hi0
     have a2:v0.val≠v2.val:=fun e=>by rw[Fin.ext e,hi2] at hi0;simp at hi0
     have a3:v1.val≠v2.val:=fun e=>by rw[Fin.ext e,hi2] at hi1;simp at hi1
     have a4:g.val≠v0.val:=fun e=>hgk (hkv ▸ Fin.ext e);have a5:g.val≠v1.val:=fun e=>hgf (hfv ▸ Fin.ext e);exact Fin.ext (by omega)
   subst hkv;subst hfv;subst hgv;obtain⟨c0,hc0,hce⟩:=hparP.smul;have hcr:0 < crs (toV2 (L[p].2.2 - X)) (toV2 vB):=by
     have:crs (toV2 (L[p].2.2 - X)) (toV2 vB)=c0*crs (toV2 (C.P.e sideIdx)) (toV2 vB):=by have h1:=congrArg Prod.fst hce;have h2:=congrArg Prod.snd hce;unfold crs at *;rw[h1,h2];ring
     rw[this];exact mul_pos hc0 hleftP
   exact C.cpq9 F hfk.symm hgk.symm hgf.symm hp0' (by rw[hp1']) rfl hcr
 have hvB_crs:0 < crs (toV2 (C.P.e sideIdx)) (toV2 vB):=by
   obtain⟨kk,f,g,hk,hf,hfk,hgk,hgf,-,hleftP⟩:=id hSp;have hkv:kk=v0:=(C.D.tile L[p].1).indep.injective (hk.trans hp0'.symm);have hfv:f=v1:=(C.D.tile L[p].1).indep.injective (hf.trans hp1'.symm);have hgv:g=v2:=by
     have a1:v0.val≠v1.val:=fun e=>by rw[Fin.ext e,hi1] at hi0;simp at hi0
     have a2:v0.val≠v2.val:=fun e=>by rw[Fin.ext e,hi2] at hi0;simp at hi0
     have a3:v1.val≠v2.val:=fun e=>by rw[Fin.ext e,hi2] at hi1;simp at hi1
     have a4:g.val≠v0.val:=fun e=>hgk (hkv ▸ Fin.ext e);have a5:g.val≠v1.val:=fun e=>hgf (hfv ▸ Fin.ext e);exact Fin.ext (by omega)
   subst hgv;exact hleftP
 have hvB_ne:toV2 vB≠0:=fun h=>by rw[h] at hvB_crs;unfold crs at hvB_crs;simp at hvB_crs
 have hnoOut:∀ s∈Sout,¬ Par (Sum.elim F.p F.pe s) (toV2 vB):=by
   intro s hs;simp only[Sout,Finset.mem_insert,Finset.mem_singleton] at hs;rcases hs with rfl | rfl | rfl
   · dsimp only[sU,Sum.elim];rw[hpe];intro hp;obtain⟨c0,hc0,hce⟩:=hpTd.smul
     have h1:crs (-pT.1,-pT.2) (toV2 vB)=-c0*crs (toV2 (C.P.e sideIdx)) (toV2 vB):=by have e1:=congrArg Prod.fst hce;have e2:=congrArg Prod.snd hce;unfold crs at *;dsimp only at e1 e2 ⊢;rw[e1,e2];ring
     rw[hp.1] at h1;nlinarith
   · dsimp only[sW,Sum.elim];intro hp;obtain⟨kkW,flW,hkW,hpW,hqW⟩:=scd9 (F.hspec ⟨L[p - 1].1,vertex_mem hvW⟩) ⟨vW,hvW⟩
     have hqW_neg:Par (F.q ⟨L[p - 1].1,vertex_mem hvW⟩) (-(toV2 (C.P.e sideIdx)).1,-(toV2 (C.P.e sideIdx)).2):=by
       have hSw' : TriStep (C.D.tile L[p - 1].1) (toV2 (C.P.e sideIdx)) L[p - 1].2.1 X:=by rw[←hchain];exact hSw
       exact triStep_end hSw' kkW flW hkW hpW hqW (F.hok _)
     obtain⟨-,-,-,-,-,-,-,-,hparP,-⟩:=id hSp;have hwd_p:wd (toV2 (C.P.e sideIdx)) (toV2 vB)=C.α:=by
       have h1:wd (F.p ⟨L[p].1,vertex_mem hp0'⟩) (F.q ⟨L[p].1,vertex_mem hp0'⟩)=C.α:=by rw[C.woc9 F hp0', hi0,C.hA0]
       rw[hSp_pq.1,hSp_pq.2] at h1;rw[←h1];exact wd_congr_par hparP.symm (par_refl hvB_ne)
     have hwd_w:wd (toV2 vB) (-(toV2 (C.P.e sideIdx)).1,-(toV2 (C.P.e sideIdx)).2)=2*C.α+C.β:=by
       have h1:wd (F.p ⟨L[p - 1].1,vertex_mem hvW⟩) (F.q ⟨L[p - 1].1,vertex_mem hvW⟩)=2*C.α+C.β:=by rw[C.woc9 F hvW,hiW,C.hA2]
       rw[←h1];exact wd_congr_par hp.symm hqW_neg.symm
     have hcr2:0 < crs (toV2 vB) (-(toV2 (C.P.e sideIdx)).1,-(toV2 (C.P.e sideIdx)).2):=by unfold crs at hvB_crs ⊢;simp only;linarith
     have hadd2:=wd_neg_left hcr2;simp only[neg_neg] at hadd2;rw[hwd_p,hwd_w] at hadd2;linarith[C.hrel,C.hβ_pos]
   · dsimp only[sP,Sum.elim];rw[hSp_pq.1];intro hp;obtain⟨-,-,-,-,-,-,-,-,hparP,-⟩:=id hSp;have:=(hparP.symm.trans hp).1;linarith
 obtain⟨x0,hx0Sin,hx0Par⟩:=C.next_in_sin F Sout (fun u=>by cases u;simp[Sout,sU])
   (sPrev:=sP) (by dsimp only[sP,Sum.elim];rw[hSp_pq.2];exact par_refl hvB_ne) hnoOut
 have hΘlt:2*Real.pi - ∑ s∈Sout,wd (Sum.elim F.p F.pe s) (Sum.elim F.q F.qe s) < Real.pi:=by rw[hsumOut];linarith[C.hrel,C.hα_pos,C.hβ_pos]
 obtain⟨hall,c0,c1,c2,-,hlin,hmem,hc0z,-,hc2z,-⟩ :=
   sector_complement C.D C.idx C.hidxA C.hα C.hrel C.hA0 C.hA1 C.hA2 F Sout (fun u=>by cases u;simp[Sout,sU]) hΘlt
 rw[hsumOut] at hlin;have hind:=C.int_indep ((c0:ℤ)+2*c2) ((c1:ℤ)+c2 - 1) (by push_cast;linear_combination hlin)
 have hc00:c0=0:=by omega
 have hc20:c2=0:=by omega
 obtain⟨x0', hx0', hcr0⟩:=hall (Sum.inl x0) hx0Sin;rcases Sum.inl.inj hx0' with rfl
 obtain⟨v0', hv0', ⟨h0,-⟩ | ⟨h1,-⟩ | ⟨h2,-⟩⟩:=hmem (Sum.inl x0) hx0Sin x0 rfl
 · exact absurd h0 (hc0z hc00 (Sum.inl x0) hx0Sin x0 rfl v0' hv0')
 · obtain⟨kk0,fl0,hkk0,hp0'', hq0''⟩:=scd9 (F.hspec x0) ⟨v0', hv0'⟩;have hkv:kk0=v0' := (C.D.tile x0.1).indep.injective (hkk0.trans hv0'.symm);subst hkv;have hS0:=triStep_of_start kk0 fl0 hkk0 hp0'' hq0'' hcr0 hx0Par;refine⟨x0.1,(C.D.tile x0.1).pts (armP kk0 fl0),hS0,?_⟩
   have hd:=C.tse9 x0.1 (armP_ne kk0 fl0).symm (armQ_ne kk0 fl0).symm (armPQ_ne kk0 fl0);have hd' : dist X ((C.D.tile x0.1).pts (armP kk0 fl0))=slen C.D (C.idx x0.1 (armQ kk0 fl0)):=by rw[hkk0] at hd;exact hd
   rw[hd'];have hne1:C.idx x0.1 (armQ kk0 fl0)≠1:=by rw[←h1];exact (C.idx x0.1).injective.ne (armQ_ne kk0 fl0)
   have hne:=C.sides_ne;have hw:C.idx x0.1 (armQ kk0 fl0)=0∨C.idx x0.1 (armQ kk0 fl0)=1∨C.idx x0.1 (armQ kk0 fl0)=2:=by generalize C.idx x0.1 (armQ kk0 fl0)=w;fin_cases w<;>simp
   rcases hw with h0' | h1' | h2'
   · rw[h0', C.hS0];exact hne.1
   · exact absurd h1' hne1
   · rw[h2', C.hS2];exact hne.2.1.symm
 · exact absurd h2 (hc2z hc20 (Sum.inl x0) hx0Sin x0 rfl v0' hv0')
theorem walkT_mirror {sideIdx:Fin 3} {A B:Plane} {L:List (Fin N×Plane×Plane)} (W:WalkT C.D.toRD9 (toV2 (C.P.e sideIdx)) A B L):
   WalkT C.mirror.D.toRD9 (toV2 (C.mirror.P.e (revSide sideIdx)))
     (mirrorPt B) (mirrorPt A) (L.reverse.map (fun e=>(e.1,mirrorPt e.2.2,mirrorPt e.2.1))):=by
 have happend:∀ {X Y Z:Plane} {L1 L2:List (Fin N×Plane×Plane)},WalkT C.mirror.D.toRD9 (toV2 (C.mirror.P.e (revSide sideIdx))) X Y L1→ WalkT C.mirror.D.toRD9 (toV2 (C.mirror.P.e (revSide sideIdx))) Y Z L2→ WalkT C.mirror.D.toRD9 (toV2 (C.mirror.P.e (revSide sideIdx))) X Z (L1 ++ L2):=by
   intro X Y Z L1 L2 W1 W2
   induction W1 with
   | nil _=>exact W2
   | cons hS W1' ih=>exact WalkT.cons hS (ih W2)
 induction W with
 | nil _=>exact WalkT.nil _
 | @cons j A1 B1 Z1 L' hS W' ih =>
   simp only[List.reverse_cons,List.map_append,List.map_cons,List.map_nil];have hSm:TriStep (C.mirror.D.tile j) (toV2 (C.mirror.P.e (revSide sideIdx))) (mirrorPt B1) (mirrorPt A1):=by dsimp only[RunCtx.mirror,mirrorCRD];rw[mirrorPoly_e];exact triStep_mirror hS
   exact happend ih (WalkT.cons hSm (WalkT.nil _))
set_option maxHeartbeats 800000 in
theorem llr9 {sideIdx:Fin 3} (hCH:C.CHS9 sideIdx) {L:List (Fin N×Plane×Plane)} (W:WalkT C.D.toRD9 (toV2 (C.P.e sideIdx)) (C.P.v sideIdx) (C.P.v (sideIdx+1)) L) (hLne:L≠[]):
   (C.k:ℤ) ≤ ((L.filter (fun e=>decide (dist e.2.1 e.2.2=C.c))).length:ℤ):=by
 haveI:HasFansC C.D.toRD9:=C.hF
 let isC:ℕ→ Prop:=fun i=>∃ hi:i < L.length,dist L[i].2.1 L[i].2.2=C.c
 let gL:ℕ→ Prop:=fun i=>∃(hi:i < L.length) (v:Fin 3),(C.D.tile L[i].1).pts v=L[i].2.1∧C.idx L[i].1 v=2
 let gR:ℕ→ Prop:=fun i=>∃(hi:i < L.length) (v:Fin 3),(C.D.tile L[i].1).pts v=L[i].2.2∧C.idx L[i].1 v=2
 have hstep_nonC:∀ i (hi:i < L.length),dist L[i].2.1 L[i].2.2≠C.c→ gL i∨gR i:=by
   intro i hi hnec;have hS:=wms9 W L[i] (List.getElem_mem hi);obtain⟨kk,f,g,hk,hf,hfk,hgk,hgf,-,-⟩:=id hS;have hd:=C.tse9 L[i].1 hfk.symm hgk.symm hgf.symm;rw[hk,hf] at hd;have hg_ne2:C.idx L[i].1 g≠2:=fun h2=>hnec (by rw[hd,h2,C.hS2])
   have hor:C.idx L[i].1 kk=2∨C.idx L[i].1 f=2:=by
     have a1:(C.idx L[i].1 kk).val≠(C.idx L[i].1 f).val:=fun e=>((C.idx L[i].1).injective.ne hfk.symm) (Fin.ext e);have a2:(C.idx L[i].1 kk).val≠(C.idx L[i].1 g).val:=fun e=>((C.idx L[i].1).injective.ne hgk.symm) (Fin.ext e);have a3:(C.idx L[i].1 f).val≠(C.idx L[i].1 g).val:=fun e=>((C.idx L[i].1).injective.ne hgf.symm) (Fin.ext e);have a4:(C.idx L[i].1 g).val≠2:=fun e=>hg_ne2 (Fin.ext e);have h:(C.idx L[i].1 kk).val=2∨(C.idx L[i].1 f).val=2:=by omega
     rcases h with h1 | h2;exact Or.inl (Fin.ext h1);exact Or.inr (Fin.ext h2)
   rcases hor with h1 | h2
   · exact Or.inl ⟨hi,kk,hk,h1⟩
   · exact Or.inr ⟨hi,f,hf,h2⟩
 have hhasC:∃ i < L.length,isC i:=by
   by_contra hno;push Not at hno
   apply side_pigeonhole_obtuse C.D C.P C.hreg C.idx C.hidxA (l0:=2)
     (by rw[C.hA2];exact C.hγ_gt_half_pi) sideIdx (C.hcorn_nogam sideIdx) (C.hcorn_nogam (sideIdx+1)) W hLne
   intro e he;obtain⟨i,hi,rfl⟩:=List.getElem_of_mem he;rcases hstep_nonC i hi (fun hc=>hno i hi ⟨hi,hc⟩) with ⟨_,v,hv,hi2⟩ | ⟨_,v,hv,hi2⟩
   · exact Or.inl ⟨v,hv,hi2⟩
   · exact Or.inr ⟨v,hv,hi2⟩
 have hFirst:∀(h0:0 < L.length),L[0].2.1=C.P.v sideIdx:=by
   intro _;generalize hZ:C.P.v (sideIdx+1)=Z at W
   cases W with | nil=>exact absurd rfl hLne | cons _ _=>rfl
 have hLast:∀(h0:0 < L.length),L[L.length - 1].2.2=C.P.v (sideIdx+1):=by
   have haux:∀ {A Z:Plane} {L' : List (Fin N×Plane×Plane)}
       (W' : WalkT C.D.toRD9 (toV2 (C.P.e sideIdx)) A Z L') (hne:L' ≠ []),
       L'[L'.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne) one_pos) |>.2.2=Z:=by
     intro A Z L' W'
     induction W' with
     | nil _=>intro h;exact absurd rfl h
     | @cons _ _ _ _ L'' _ W'' ih =>
       intro _;cases L'' with | nil=>cases W'';simp | cons _ _=>simpa using ih (List.cons_ne_nil _ _)
   intro _;exact haux W hLne
 have hnoL0:¬ gL 0:=by
   rintro⟨h0,v,hv,hi2⟩
   rw[hFirst h0] at hv;have:1 ≤ cnt C.D C.idx (C.P.v sideIdx) 2:=Finset.card_pos.mpr ⟨(L[0].1,v),by simp[hv,hi2]⟩
   have:=C.hcorn_nogam sideIdx;omega
 have hnoRL:∀ h:0 < L.length,¬ gR (L.length - 1):=by
   intro h0;rintro⟨h1,v,hv,hi2⟩;rw[hLast h0] at hv;have:1 ≤ cnt C.D C.idx (C.P.v (sideIdx+1)) 2:=Finset.card_pos.mpr ⟨(L[L.length - 1].1,v),by simp[hv,hi2]⟩
   have:=C.hcorn_nogam (sideIdx+1);omega
 have hchain:∀ i (hi:i+1 < L.length),L[i].2.2=L[i+1].2.1:=by
   have haux:∀ {A Z:Plane} {L' : List (Fin N×Plane×Plane)},WalkT C.D.toRD9 (toV2 (C.P.e sideIdx)) A Z L' → ∀ i (hi:i+1 < L'.length),L'[i].2.2=L'[i+1].2.1:=by
     intro A Z L' W'
     induction W' with
     | nil _=>intro i hi;simp at hi
     | @cons _ _ _ _ _ _ W'' ih =>
       intro i hi;cases i with
       | zero=>cases W'' with | nil _=>simp at hi | cons _ _=>rfl
       | succ i' => exact ih i' (by simp at hi;omega)
   exact haux W
 have hnoadj:∀ i,i+1 < L.length→¬ (gR i∧gL (i+1)):=by
   intro i hi ⟨⟨hi0,v1,hv1,hi1⟩,⟨hi1', v2,hv2,hi2⟩⟩;set X:=L[i].2.2;have hXeq:L[i+1].2.1=X:=(hchain i hi).symm;rw[hXeq] at hv2;have hS1:=wms9 W L[i] (List.getElem_mem hi0);have hS2:=wms9 W L[i+1] (List.getElem_mem hi1');rw[hXeq] at hS2;have hne:L[i].1≠L[i+1].1:=C.step_ne_of_adj hS1 hS2;obtain⟨L1,L2,-,hL1ne,W1,W2,-⟩:=walkT_split_at_step W (List.getElem_mem hi0);have hXne_end:X≠C.P.v (sideIdx+1):=by
     intro heq;have:1 ≤ cnt C.D C.idx (C.P.v (sideIdx+1)) 2 :=
       Finset.card_pos.mpr ⟨(L[i].1,v1),by simp[hv1,heq,hi1]⟩
     have:=C.hcorn_nogam (sideIdx+1);omega
   have hL2ne:L2≠[]:=by intro h;rw[h] at W2;generalize hZ:C.P.v (sideIdx+1)=Z at W2;cases W2;exact hXne_end hZ.symm
   obtain⟨t1,_,ht1e,ht1p⟩:=walkT_progress W1;obtain⟨t2,_,ht2e,ht2p⟩:=walkT_progress W2;have ht1pos:0 < t1:=ht1p hL1ne;have ht2pos:0 < t2:=ht2p hL2ne;have hsum:t1+t2=1:=by
     have h1:X - C.P.v sideIdx=t1•C.P.e sideIdx:=by
       apply pt_ext
       · simpa[toV2] using congrArg Prod.fst ht1e
       · simpa[toV2] using congrArg Prod.snd ht1e
     have h2:C.P.v (sideIdx+1) - X=t2•C.P.e sideIdx:=by
       apply pt_ext
       · simpa[toV2] using congrArg Prod.fst ht2e
       · simpa[toV2] using congrArg Prod.snd ht2e
     have h3:(t1+t2 - 1)•C.P.e sideIdx=0:=by
       calc (t1+t2 - 1)•C.P.e sideIdx=t1•C.P.e sideIdx+t2•C.P.e sideIdx - C.P.e sideIdx:=by module
         _ = (X - C.P.v sideIdx)+(C.P.v (sideIdx+1) - X) - (C.P.v (sideIdx+1) - C.P.v sideIdx):=by rw[h1,h2];rfl
         _ = 0:=by abel
     linarith[(smul_eq_zero.mp h3).resolve_right (C.P.e_ne_zero C.P.three_le sideIdx)]
   have hXt:X=(1 - t1)•C.P.v sideIdx+t1•C.P.v (sideIdx+1):=by
     have h1:X - C.P.v sideIdx=t1•C.P.e sideIdx:=by
       apply pt_ext
       · simpa[toV2] using congrArg Prod.fst ht1e
       · simpa[toV2] using congrArg Prod.snd ht1e
     calc X=C.P.v sideIdx+(X - C.P.v sideIdx):=by abel
       _ = C.P.v sideIdx+t1•(C.P.v (sideIdx+1) - C.P.v sideIdx):=by rw[h1];rfl
       _ = (1 - t1)•C.P.v sideIdx+t1•C.P.v (sideIdx+1):=by module
   have hAs:=(open_edge_not_interior_and_Asum C.D C.P C.hreg C.idx C.hidxA sideIdx ht1pos (by linarith)
     ⟨L[i].1,v1,by rw[hv1,←hXt]⟩).2
   rw[←hXt] at hAs;have hpair:({(L[i].1,v1),(L[i+1].1,v2)}:Finset (Fin N×Fin 3)) ⊆
       Finset.univ.filter (fun p:Fin N×Fin 3=>(C.D.tile p.1).pts p.2=X∧C.idx p.1 p.2=2):=by
     intro p hp;simp only[Finset.mem_insert,Finset.mem_singleton] at hp;rcases hp with rfl | rfl<;>simp[hv1,hi1,hv2,hi2]
   have h2:=Finset.card_le_card hpair;rw[Finset.card_pair (fun h=>hne (congrArg (Prod.fst:Fin N×Fin 3→ Fin N) h))] at h2;have h2R:(2:ℝ) ≤ cnt C.D C.idx X 2:=by exact_mod_cast h2
   have hle:(cnt C.D C.idx X 2:ℝ)*C.D.model.angleAt 2 ≤ Asum C.D C.idx X:=by unfold Asum;exact Finset.single_le_sum (fun l _=>mul_nonneg (Nat.cast_nonneg _) (model_angle_pos' C.D l).le) (Finset.mem_univ 2)
   rw[hAs,C.hA2] at hle;have hγpos:0 < 2*C.α+C.β:=by linarith[C.hγ_gt_half_pi,Real.pi_pos]
   nlinarith[C.hγ_gt_half_pi]
 obtain⟨p,q,hpq,hqL,hallC,hstopW,hstopE⟩ :=
   eds9 isC gL gR hhasC (fun i hi hnc=>hstep_nonC i hi (fun hc=>hnc ⟨hi,hc⟩)) hnoL0 hnoRL hnoadj
 have hge_run:q - p ≤ (L.filter (fun e=>decide (dist e.2.1 e.2.2=C.c))).length:=by
   have hsub:((Finset.Ico p q).image (fun i=>i)).card ≤ ((Finset.range L.length).filter (fun i=>∃ hi:i < L.length,dist L[i].2.1 L[i].2.2=C.c)).card:=by
     refine Finset.card_le_card fun i hi=>?_
     simp only[Finset.mem_image,Finset.mem_Ico] at hi;obtain⟨j,⟨hj1,hj2⟩,rfl⟩:=hi;exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hallC j hj1 hj2⟩
   have hcard_flt:((Finset.range L.length).filter (fun i=>∃ hi:i < L.length,dist L[i].2.1 L[i].2.2=C.c)).card =
       (L.filter (fun e=>decide (dist e.2.1 e.2.2=C.c))).length:=by
     have haux:∀ L' : List (Fin N×Plane×Plane),((Finset.range L'.length).filter (fun i=>∃ hi:i < L'.length,dist L'[i].2.1 L'[i].2.2=C.c)).card =
         (L'.filter (fun e=>decide (dist e.2.1 e.2.2=C.c))).length:=by
       intro L'
       induction L' with
       | nil=>simp
       | cons e rest ih =>
         have hshift:((Finset.range (rest.length+1)).filter
             (fun i=>∃ hi:i < rest.length+1,dist (e::rest)[i].2.1 (e::rest)[i].2.2=C.c)).card =
             (if dist e.2.1 e.2.2=C.c then 1 else 0) +
             ((Finset.range rest.length).filter (fun i=>∃ hi:i < rest.length,dist rest[i].2.1 rest[i].2.2=C.c)).card:=by
           have hdisj:Disjoint (({0}:Finset ℕ).filter (fun _=>dist e.2.1 e.2.2=C.c))
               (((Finset.range rest.length).filter (fun i=>∃ hi:i < rest.length,dist rest[i].2.1 rest[i].2.2=C.c)).image Nat.succ):=by
             rw[Finset.disjoint_left];intro x hx1 hx2;simp only[Finset.mem_filter,Finset.mem_singleton,Finset.mem_image] at hx1 hx2;rcases hx1 with ⟨rfl,-⟩;obtain⟨a,-,ha⟩:=hx2;exact Nat.succ_ne_zero a ha
           have heq:(Finset.range (rest.length+1)).filter
               (fun i=>∃ hi:i < rest.length+1,dist (e::rest)[i].2.1 (e::rest)[i].2.2=C.c) =
               (({0}:Finset ℕ).filter (fun _=>dist e.2.1 e.2.2=C.c)) ∪
               (((Finset.range rest.length).filter (fun i=>∃ hi:i < rest.length,dist rest[i].2.1 rest[i].2.2=C.c)).image Nat.succ):=by
             ext x;simp only[Finset.mem_filter,Finset.mem_range,Finset.mem_union,Finset.mem_singleton,Finset.mem_image]
             cases x with
             | zero=>simp
             | succ x' =>
               constructor
               · rintro⟨hx,⟨h1,h2⟩⟩;right;exact⟨x', ⟨by omega,⟨by omega,h2⟩⟩,rfl⟩
               · rintro (⟨h0,-⟩ | ⟨a,⟨ha1,⟨ha2,ha3⟩⟩,hax⟩)
                 · omega
                 · cases hax;exact⟨by omega,⟨by omega,ha3⟩⟩
           rw[heq,Finset.card_union_of_disjoint hdisj,Finset.card_image_of_injective _ Nat.succ_injective]
           split_ifs with h<;>simp[h]
         have hEq' : ((Finset.range (e::rest).length).filter
             (fun i=>∃ hi:i < (e::rest).length,dist (e::rest)[i].2.1 (e::rest)[i].2.2=C.c)).card =
             ((Finset.range (rest.length+1)).filter
             (fun i=>∃ hi:i < rest.length+1,dist (e::rest)[i].2.1 (e::rest)[i].2.2=C.c)).card:=rfl
         rw[hEq', hshift,ih,List.filter_cons]
         by_cases hc:dist e.2.1 e.2.2=C.c<;>simp[hc]<;>omega
     exact haux L
   have hIco:((Finset.Ico p q).image (fun i=>i)).card=q - p:=by simp
   omega
 by_contra hlt;push Not at hlt
 have hhk:((q - p:ℕ):ℤ) < C.k:=by omega
 have hc_ang:∀ i (hi1:p ≤ i) (hi2:i < q),∃(hi:i < L.length) (vA vB:Fin 3),(C.D.tile L[i].1).pts vA=L[i].2.1∧(C.D.tile L[i].1).pts vB=L[i].2.2∧((C.idx L[i].1 vA=0∧C.idx L[i].1 vB=1)∨(C.idx L[i].1 vA=1∧C.idx L[i].1 vB=0)):=by
   intro i hi1 hi2;have hi:i < L.length:=by omega
   have hS:=wms9 W L[i] (List.getElem_mem hi);obtain⟨kk,f,g,hk,hf,hfk,hgk,hgf,-,-⟩:=id hS;have hdc:=(hallC i hi1 hi2).2;have hg2:C.idx L[i].1 g=2:=by
     have hd:=C.tse9 L[i].1 hfk.symm hgk.symm hgf.symm;rw[hk,hf,hdc] at hd;have hne:=C.sides_ne;have hw:C.idx L[i].1 g=0∨C.idx L[i].1 g=1∨C.idx L[i].1 g=2:=by generalize C.idx L[i].1 g=w;fin_cases w<;>simp
     rcases hw with h0 | h1 | h2
     · rw[h0,C.hS0] at hd;exact absurd hd.symm hne.2.2
     · rw[h1,C.hS1] at hd;exact absurd hd.symm hne.2.1
     · exact h2
   have a1:(C.idx L[i].1 kk).val≠(C.idx L[i].1 f).val:=fun e=>((C.idx L[i].1).injective.ne hfk.symm) (Fin.ext e);have a2:(C.idx L[i].1 kk).val≠2:=fun e=>((C.idx L[i].1).injective.ne hgk.symm) (by rw[hg2];exact Fin.ext e)
   have a3:(C.idx L[i].1 f).val≠2:=fun e=>((C.idx L[i].1).injective.ne hgf.symm) (by rw[hg2];exact Fin.ext e)
   have hor:((C.idx L[i].1 kk).val=0∧(C.idx L[i].1 f).val=1)∨((C.idx L[i].1 kk).val=1∧(C.idx L[i].1 f).val=0):=by omega
   refine⟨hi,kk,f,hk,hf,?_⟩
   rcases hor with ⟨e1,e2⟩ | ⟨e1,e2⟩
   · exact Or.inl ⟨Fin.ext e1,Fin.ext e2⟩
   · exact Or.inr ⟨Fin.ext e1,Fin.ext e2⟩
 set Lm:=L.reverse.map (fun e=>(e.1,mirrorPt e.2.2,mirrorPt e.2.1));have hWm:WalkT C.mirror.D.toRD9 (toV2 (C.mirror.P.e (revSide sideIdx)))
     (C.mirror.P.v (revSide sideIdx)) (C.mirror.P.v (revSide sideIdx+1)) Lm:=by
   dsimp only[RunCtx.mirror];rw[mirrorPoly_v_start,mirrorPoly_v_end];exact C.walkT_mirror W
 have hLm_len:Lm.length=L.length:=by simp[Lm]
 have hLm_get:∀ i (hi:i < L.length),Lm[i]'(by omega)=(L[L.length - 1 - i].1,mirrorPt L[L.length - 1 - i].2.2,mirrorPt L[L.length - 1 - i].2.1):=by intro i hi;simp only[Lm,List.getElem_map,List.getElem_reverse]
 obtain⟨hpL,vpA,vpB,hvpA,hvpB,hp_case⟩:=hc_ang p le_rfl hpq;rcases hp_case with ⟨hpA0,hpB1⟩ | ⟨hpA1,hpB0⟩
 · refine C.kas9 W hpq hqL hhk (fun i hi1 hi2=>(hallC i hi1 hi2).2) hstopE hvpA hpA0 ?_
   intro v1 v2 hi1 hi2 hp1'
   by_cases hp0:p=0
   · subst hp0;have h0:L[0].2.1=C.P.v sideIdx:=hFirst hpL;rw[h0] at hvpA ⊢;have hSp:=wms9 W L[0] (List.getElem_mem hpL);obtain⟨-,-,-,-,-,-,-,-,hpar0,-⟩:=id hSp;rw[h0,←hp1'] at hpar0;exact hCH.1 L[0].1 vpA v1 v2 hpA0 hi1 hi2 hvpA hpar0
   · obtain⟨_,vW,hvW,hiW⟩:=hstopW.resolve_left hp0;exact C.ros9 W (by omega) hpL hvW hiW hpA0 hi1 hi2 hvpA hp1'
 ·
   obtain⟨hq1L,vqA,vqB,hvqA,hvqB,hq_case⟩:=hc_ang (q - 1) (by omega) (by omega)
   rcases hq_case with ⟨hqA0,hqB1⟩ | ⟨hqA1,hqB0⟩
   ·
     have hge2:p+2 ≤ q:=by
       by_contra hlt2
       have hqp1:q - 1=p:=by omega
       have hEq1:(C.D.tile L[p].1).pts vqA=(C.D.tile L[p].1).pts vpA:=by
         have h1:(C.D.tile L[p].1).pts vqA=L[p].2.1:=by simpa[hqp1] using hvqA
         exact h1.trans hvpA.symm
       have heq:=(C.D.tile L[p].1).indep.injective hEq1;have h0' : C.idx L[p].1 vpA=0:=by rw[←heq];simpa[hqp1] using hqA0
       rw[hpA1] at h0';simp at h0'
     let HasA:ℕ→ Prop:=fun i=>∃(hi:i < L.length) (v:Fin 3),(C.D.tile L[i].1).pts v=L[i].2.2∧C.idx L[i].1 v=0
     set SA:Finset ℕ:=(Finset.Ico p (q - 1)).filter (fun i=>HasA i);have hSAne:SA.Nonempty:=⟨p,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩,⟨hpL,vpB,hvpB,hpB0⟩⟩⟩
     set iM:=SA.max' hSAne;have hiM_mem:iM∈SA:=Finset.max'_mem SA hSAne;obtain⟨hiM_ico,⟨hiML,vL0,hvL0,hiL0⟩⟩:=Finset.mem_filter.mp hiM_mem;obtain⟨hiMp,hiMq1⟩:=Finset.mem_Ico.mp hiM_ico;obtain⟨hiM1L,vR0,vR1,hvR0,hvR1,hR_case⟩:=hc_ang (iM+1) (by omega) (by omega)
     have hiR0:C.idx L[iM+1].1 vR0=0∧C.idx L[iM+1].1 vR1=1:=by
       rcases hR_case with h | ⟨h1,h0⟩
       · exact h
       · exfalso
         by_cases heq:iM+1=q - 1
         · have hEq2:(C.D.tile L[q - 1].1).pts vR1=(C.D.tile L[q - 1].1).pts vqB:=by
             have h1' : (C.D.tile L[q - 1].1).pts vR1=L[q - 1].2.2:=by simpa[heq] using hvR1
             exact h1'.trans hvqB.symm
           have hveq:=(C.D.tile L[q - 1].1).indep.injective hEq2;have h0' : C.idx L[q - 1].1 vqB=0:=by rw[←hveq];simpa[heq] using h0
           rw[hqB1] at h0';simp at h0'
         · have hmem' : iM+1∈SA:=Finset.mem_filter.mpr
             ⟨Finset.mem_Ico.mpr ⟨by omega,by omega⟩,⟨hiM1L,vR1,hvR1,h0⟩⟩
           have hle:=Finset.le_max' SA (iM+1) hmem';omega
     set X:=L[iM].2.2;have hXeq:L[iM+1].2.1=X:=(hchain iM (by omega)).symm
     rw[hXeq] at hvR0;obtain⟨L1,L2,-,hL1ne,W1,W2,-⟩:=walkT_split_at_step W (List.getElem_mem hiML);have hSL:=wms9 W L[iM] (List.getElem_mem hiML);have hSR:=wms9 W L[iM+1] (List.getElem_mem hiM1L);rw[hXeq] at hSR;have hLR_ne:L[iM].1≠L[iM+1].1:=C.step_ne_of_adj hSL hSR;have hXne_end:X≠C.P.v (sideIdx+1):=by
       intro heq;have hmem_car:L[iM+1].2.2∈C.P.carrier:=by rw[←C.hreg,←C.D.covers];obtain⟨-,fR,-,-,hfR,-⟩:=id hSR;exact Set.mem_iUnion.mpr ⟨L[iM+1].1,vertex_mem hfR⟩
       have hcr:=hmem_car (sideIdx+1);obtain⟨-,-,-,-,-,-,-,-,hparR,-⟩:=id hSR;obtain⟨cR,hcR,hceR⟩:=hparR.smul;have hsub:L[iM+1].2.2 - C.P.v (sideIdx+1)=cR•C.P.e sideIdx:=by
         apply pt_ext
         · have:=congrArg Prod.fst hceR;rw[heq] at this;simpa[toV2] using this
         · have:=congrArg Prod.snd hceR;rw[heq] at this;simpa[toV2] using this
       rw[hsub,cross2_smul_right] at hcr;have hpos:=C.P.left (sideIdx+1) sideIdx (by generalize sideIdx=z;fin_cases z<;>decide)
         (by generalize sideIdx=z;fin_cases z<;>decide)
       have hconv:cross2 (C.P.e (sideIdx+1)) (C.P.e sideIdx) =
           -cross2 (C.P.v (sideIdx+1+1) - C.P.v (sideIdx+1)) (C.P.v sideIdx - C.P.v (sideIdx+1)):=by
         unfold ConvPoly.e cross2;simp only[PiLp.sub_apply];ring
       have hcr' : 0 ≤ cR*cross2 (C.P.e (sideIdx+1)) (C.P.e sideIdx):=hcr;rw[hconv] at hcr';nlinarith
     have hL2ne:L2≠[]:=by intro h;rw[h] at W2;generalize hZ:C.P.v (sideIdx+1)=Z at W2;cases W2;exact hXne_end hZ.symm
     obtain⟨t1,_,ht1e,ht1p⟩:=walkT_progress W1;obtain⟨t2,_,ht2e,ht2p⟩:=walkT_progress W2;have ht1pos:0 < t1:=ht1p hL1ne;have ht2pos:0 < t2:=ht2p hL2ne;have hsum:t1+t2=1:=by
       have h1:X - C.P.v sideIdx=t1•C.P.e sideIdx:=by
         apply pt_ext
         · simpa[toV2] using congrArg Prod.fst ht1e
         · simpa[toV2] using congrArg Prod.snd ht1e
       have h2:C.P.v (sideIdx+1) - X=t2•C.P.e sideIdx:=by
         apply pt_ext
         · simpa[toV2] using congrArg Prod.fst ht2e
         · simpa[toV2] using congrArg Prod.snd ht2e
       have h3:(t1+t2 - 1)•C.P.e sideIdx=0:=by
         calc (t1+t2 - 1)•C.P.e sideIdx=t1•C.P.e sideIdx+t2•C.P.e sideIdx - C.P.e sideIdx:=by module
           _ = (X - C.P.v sideIdx)+(C.P.v (sideIdx+1) - X) - (C.P.v (sideIdx+1) - C.P.v sideIdx):=by rw[h1,h2];rfl
           _ = 0:=by abel
       linarith[(smul_eq_zero.mp h3).resolve_right (C.P.e_ne_zero C.P.three_le sideIdx)]
     have hXt:X=(1 - t1)•C.P.v sideIdx+t1•C.P.v (sideIdx+1):=by
       have h1:X - C.P.v sideIdx=t1•C.P.e sideIdx:=by
         apply pt_ext
         · simpa[toV2] using congrArg Prod.fst ht1e
         · simpa[toV2] using congrArg Prod.snd ht1e
       calc X=C.P.v sideIdx+(X - C.P.v sideIdx):=by abel
         _ = C.P.v sideIdx+t1•(C.P.v (sideIdx+1) - C.P.v sideIdx):=by rw[h1];rfl
         _ = (1 - t1)•C.P.v sideIdx+t1•C.P.v (sideIdx+1):=by module
     obtain⟨pT,F,hpTd,hpe,hqe,-⟩ :=
       fan_open_edge C.D.toRD9 C.P C.hreg sideIdx ht1pos (by linarith) ⟨L[iM].1,vL0,by rw[hvL0,←hXt]⟩
     change ExtFan C.D.toRD9 ((1 - t1)•C.P.v sideIdx+t1•C.P.v (sideIdx+1)) Unit at F
     generalize hXt' : (1 - t1)•C.P.v sideIdx+t1•C.P.v (sideIdx+1)=Y at F hpTd hpe hqe
     have hYX:Y=X:=hXt'.symm.trans hXt.symm;subst hYX;set sU:AtV C.D.toRD9 X ⊕ Unit:=Sum.inr ();set sL:AtV C.D.toRD9 X ⊕ Unit:=Sum.inl ⟨L[iM].1,vertex_mem hvL0⟩;set sR:AtV C.D.toRD9 X ⊕ Unit:=Sum.inl ⟨L[iM+1].1,vertex_mem hvR0⟩;set Sout:Finset (AtV C.D.toRD9 X ⊕ Unit):={sU,sL,sR};have hU_L:sU≠sL:=by simp[sU,sL]
     have hU_R:sU≠sR:=by simp[sU,sR]
     have hL_R:sL≠sR:=fun e=>hLR_ne (congrArg Subtype.val (Sum.inl.inj e));have hsumOut:∑ s∈Sout,wd (Sum.elim F.p F.pe s) (Sum.elim F.q F.qe s)=Real.pi+2*C.α:=by
       rw[Finset.sum_insert (by simp[hU_L,hU_R]),Finset.sum_insert (by simp[hL_R]),Finset.sum_singleton]
       dsimp only[sU,sL,sR,Sum.elim];rw[hpe,hqe,wd_ext hpTd.ne_left,C.woc9 F hvL0,C.woc9 F hvR0,hiL0,hiR0.1,C.hA0];ring
     have hΘlt:2*Real.pi - ∑ s∈Sout,wd (Sum.elim F.p F.pe s) (Sum.elim F.q F.qe s) < Real.pi:=by rw[hsumOut];linarith[C.hα_pos]
     obtain⟨hall,c0,c1,c2,hcard_in,hlin,hmem,-,-,hc2z,hc01⟩ :=
       sector_complement C.D C.idx C.hidxA C.hα C.hrel C.hA0 C.hA1 C.hA2 F Sout
         (fun u=>by cases u;simp[Sout,sU]) hΘlt
     rw[hsumOut] at hlin;have hind:=C.int_indep ((c0:ℤ)+2*c2 - 1) ((c1:ℤ)+c2 - 2) (by push_cast;linear_combination hlin - C.hrel)
     have hc0_eq:c0=1:=by omega
     have hc1_eq:c1=2:=by omega
     have hc2_eq:c2=0:=by omega
     set K:=Fintype.card (AtV C.D.toRD9 X ⊕ Unit);have hK6:K=6:=by
       have h1:(Finset.univ:Finset (AtV C.D.toRD9 X ⊕ Unit)).card =
           Sout.card+((Finset.univ:Finset (AtV C.D.toRD9 X ⊕ Unit)) \ Sout).card:=by
         rw[Finset.card_sdiff,Finset.inter_univ];have hle:=Finset.card_le_card (Finset.subset_univ Sout);omega
       have hSin3:((Finset.univ:Finset (AtV C.D.toRD9 X ⊕ Unit)) \ Sout).card=3:=by
         have hce:((Finset.univ:Finset (AtV C.D.toRD9 X ⊕ Unit)) \ Sout).card=c0+c1+c2:=by convert hcard_in using 1;congr 1;ext z;simp
         omega
       have hS3:Sout.card=3:=by rw[Finset.card_insert_of_notMem (by simp[hU_L,hU_R]),Finset.card_insert_of_notMem (by simp[hL_R]),Finset.card_singleton]
       change (Finset.univ:Finset _).card=6;omega
     obtain⟨jL,-,hjL⟩:=F.hsurj sL;have hmod:∀ n,F.e n=F.e (n % K):=by
       intro n;induction n using Nat.strong_induction_on with
       | h n ih =>
         by_cases hlt' : n < K
         · rw[Nat.mod_eq_of_lt hlt']
         · have hsub:n=(n - K)+K:=by omega
           have hmod_eq:(n - K) % K=n % K:=by rw[←Nat.add_mod_right (n - K) K,Nat.sub_add_cancel (by omega)]
           conv_lhs=>rw[hsub,F.hper]
           rw[ih (n - K) (by omega),hmod_eq]
     have hinj_mod:∀ a b,a < 6→ b < 6→ F.e (jL+a)=F.e (jL+b)→ a=b:=by
       intro a b ha hb heq;have h1:(jL+a) % K=(jL+b) % K :=
         F.hinj (show (jL+a) % K∈Set.Iio K from Nat.mod_lt (jL+a) (by omega))
           (show (jL+b) % K∈Set.Iio K from Nat.mod_lt (jL+b) (by omega))
           (by rw[←hmod,←hmod];exact heq)
       have h2:jL+a ≡ jL+b [MOD K]:=h1;have h3:a % K=b % K:=Nat.ModEq.add_left_cancel' jL h2;rw[hK6,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at h3;exact h3
     have hjL1:F.e (jL+1)=sU:=by
       have hP:=F.hP jL;rw[hjL] at hP;obtain⟨kkL,flL,hkL,hpL', hqL'⟩:=scd9 (F.hspec ⟨L[iM].1,vertex_mem hvL0⟩) ⟨vL0,hvL0⟩;have hqL_neg:Par (F.q ⟨L[iM].1,vertex_mem hvL0⟩) (-(toV2 (C.P.e sideIdx)).1,-(toV2 (C.P.e sideIdx)).2) :=
         triStep_end hSL kkL flL hkL hpL' hqL' (F.hok _)
       have hP_neg:Par (Sum.elim F.p F.pe (F.e (jL+1))) (-(toV2 (C.P.e sideIdx)).1,-(toV2 (C.P.e sideIdx)).2) :=
         hP.trans hqL_neg
       rcases hn:F.e (jL+1) with x | u
       · exfalso;rw[hn] at hP_neg;simp only[Sum.elim_inl] at hP_neg;have hsec:=F.hok x;rcases hsec with hcr | ⟨hcr0,hdt⟩
         ·
           obtain⟨kkx,flx,hkx,hpx,hqx⟩:=scd9 (F.hspec x) (F.corner_of_crs x hcr);have hqmem:(C.D.tile x.1).pts (armQ kkx flx)∈C.P.carrier:=by rw[←C.hreg,←C.D.covers];exact Set.mem_iUnion.mpr ⟨x.1,vertex_mem rfl⟩
           have hge0:0 ≤ crs (toV2 (C.P.e sideIdx)) (toV2 ((C.D.tile x.1).pts (armQ kkx flx) - X)):=by
             have h1:=hqmem sideIdx;have hXsub:X - C.P.v sideIdx=t1•C.P.e sideIdx:=by
               apply pt_ext
               · simpa[toV2] using congrArg Prod.fst ht1e
               · simpa[toV2] using congrArg Prod.snd ht1e
             have hsub:(C.D.tile x.1).pts (armQ kkx flx) - C.P.v sideIdx =
                 ((C.D.tile x.1).pts (armQ kkx flx) - X)+t1•C.P.e sideIdx:=by rw[←hXsub];abel
             rw[hsub,cross2_add_right,cross2_smul_right] at h1;change 0 ≤ cross2 (C.P.e sideIdx) ((C.D.tile x.1).pts (armQ kkx flx) - X)+t1*cross2 (C.P.e sideIdx) (C.P.e sideIdx) at h1;have hself:cross2 (C.P.e sideIdx) (C.P.e sideIdx)=0:=by unfold cross2;ring
             rw[hself,mul_zero,add_zero] at h1;exact h1
           obtain⟨c0,hc0,hce⟩:=hP_neg.smul;have hcr' : crs (F.p x) (F.q x)=-c0*crs (toV2 (C.P.e sideIdx)) (F.q x):=by have e1:=congrArg Prod.fst hce;have e2:=congrArg Prod.snd hce;unfold crs at *;rw[e1,e2];ring
           rw[hcr', hqx] at hcr;nlinarith
         ·
           have hstr:1 ≤ (Strn C.D.toRD9 X).card:=by
             rcases F.hspec x with ⟨k,hk,-⟩ | ⟨hnv,-⟩
             · exfalso;linarith[crs_pos_of_corner (F.hok x) (F.hspec x) ⟨k,hk⟩]
             · exact Finset.card_pos.mpr ⟨x.1,by simp[Strn,x.2,hnv]⟩
           have hang:=head_angle_sum_gen C.D C.idx C.hidxA F;have hvirt' : ∑ u:Unit,wd (F.pe u) (F.qe u)=Real.pi:=by rw[Fintype.sum_unique,hpe,hqe,wd_ext hpTd.ne_left]
           rw[hvirt'] at hang;have hpos:=Asum_pos C.D C.idx ⟨L[iM].1,vL0,hvL0⟩;unfold Asum at hpos;have h1R:(1:ℝ) ≤ (Strn C.D.toRD9 X).card:=by exact_mod_cast hstr
           have hpi_le:Real.pi ≤ Real.pi*(Strn C.D.toRD9 X).card :=
             le_mul_of_one_le_right Real.pi_pos.le h1R
           linarith[Real.pi_pos]
       · cases u;rfl
     have hjL2:F.e (jL+2)=sR:=by
       have hP:=F.hP (jL+1);rw[hjL1] at hP;simp only[sU,Sum.elim_inr,hqe] at hP;have hP_pos:Par (Sum.elim F.p F.pe (F.e (jL+2))) (toV2 (C.P.e sideIdx)):=hP.trans hpTd;rcases hn:F.e (jL+2) with x | u
       · rw[hn] at hP_pos;simp only[Sum.elim_inl] at hP_pos
         have hcr:0 < crs (F.p x) (F.q x):=by
           rcases F.hspec x with ⟨k,hk,-⟩ | ⟨hnv,-⟩
           · exact crs_pos_of_corner (F.hok x) (F.hspec x) ⟨k,hk⟩
           · exfalso;have hstr:1 ≤ (Strn C.D.toRD9 X).card :=
               Finset.card_pos.mpr ⟨x.1,by simp[Strn,x.2,hnv]⟩
             have hang:=head_angle_sum_gen C.D C.idx C.hidxA F;have hvirt' : ∑ u:Unit,wd (F.pe u) (F.qe u)=Real.pi:=by rw[Fintype.sum_unique,hpe,hqe,wd_ext hpTd.ne_left]
             rw[hvirt'] at hang;have hpos:=Asum_pos C.D C.idx ⟨L[iM].1,vL0,hvL0⟩;unfold Asum at hpos;have h1R:(1:ℝ) ≤ (Strn C.D.toRD9 X).card:=by exact_mod_cast hstr
             have hpi_le:Real.pi ≤ Real.pi*(Strn C.D.toRD9 X).card :=
               le_mul_of_one_le_right Real.pi_pos.le h1R
             linarith[Real.pi_pos]
         obtain⟨kkx,flx,hkx,hpx,hqx⟩:=scd9 (F.hspec x) (F.corner_of_crs x hcr);have hSx:=triStep_of_start kkx flx hkx hpx hqx hcr hP_pos;have hteq:=(left_step_unique C.D.toRD9 hSx hSR).1;exact congrArg Sum.inl (Subtype.ext hteq)
       · exfalso;rw[hn] at hP_pos;cases u;dsimp only[Sum.elim] at hP_pos;rw[hpe] at hP_pos
         exact par_not_neg (par_refl hpTd.ne_left) (hP_pos.trans hpTd.symm).symm
     have hs1_in:F.e (jL+3)∈(Finset.univ:Finset _) \ Sout:=by
       rw[Finset.mem_sdiff];refine⟨Finset.mem_univ _,fun hm=>?_⟩
       simp only[Sout,Finset.mem_insert,Finset.mem_singleton] at hm;rcases hm with h | h | h
       · have:=hinj_mod 3 1 (by omega) (by omega) (h.trans hjL1.symm);omega
       · have:=hinj_mod 3 0 (by omega) (by omega) (by simpa using h.trans hjL.symm);omega
       · have:=hinj_mod 3 2 (by omega) (by omega) (h.trans hjL2.symm);omega
     have hs3_in:F.e (jL+5)∈(Finset.univ:Finset _) \ Sout:=by
       rw[Finset.mem_sdiff];refine⟨Finset.mem_univ _,fun hm=>?_⟩
       simp only[Sout,Finset.mem_insert,Finset.mem_singleton] at hm;rcases hm with h | h | h
       · have:=hinj_mod 5 1 (by omega) (by omega) (h.trans hjL1.symm);omega
       · have:=hinj_mod 5 0 (by omega) (by omega) (by simpa using h.trans hjL.symm);omega
       · have:=hinj_mod 5 2 (by omega) (by omega) (h.trans hjL2.symm);omega
     have hs1_ne_s3:F.e (jL+3)≠F.e (jL+5):=fun h=>by have:=hinj_mod 3 5 (by omega) (by omega) h;omega
     obtain⟨x1,hx1_eq,hx1_cr⟩:=hall (F.e (jL+3)) (by convert hs1_in)
     obtain⟨x3,hx3_eq,hx3_cr⟩:=hall (F.e (jL+5)) (by convert hs3_in)
     obtain⟨v1', hv1', -⟩:=hmem (F.e (jL+3)) (by convert hs1_in) x1 hx1_eq
     obtain⟨v3', hv3', -⟩:=hmem (F.e (jL+5)) (by convert hs3_in) x3 hx3_eq
     have hor_ne0:=hc01 hc0_eq _ (by convert hs1_in) _ (by convert hs3_in) hs1_ne_s3 x1 x3 hx1_eq hx3_eq v1' v3' hv1' hv3'
     rcases hor_ne0 with hx1_ne0 | hx3_ne0
     ·
       have hx1_ne2:=hc2z hc2_eq _ (by convert hs1_in) x1 hx1_eq v1' hv1'
       have hx1_1:C.idx x1.1 v1' = 1:=by have a1:(C.idx x1.1 v1').val≠0:=fun e=>hx1_ne0 (Fin.ext e);have a2:(C.idx x1.1 v1').val≠2:=fun e=>hx1_ne2 (Fin.ext e);exact Fin.ext (by omega)
       refine C.kas9 W (p:=iM+1) (q:=q) (by omega) hqL (by omega)
         (fun i hi1 hi2=>(hallC i (by omega) hi2).2) hstopE (by rw[hXeq];exact hvR0) hiR0.1 ?_
       intro v1R v2R hi1R hi2R hp1R;have hP2:=F.hP (jL+2);rw[hjL2,show jL+2+1=jL+3 by omega,hx1_eq] at hP2
       dsimp only[sR,Sum.elim] at hP2;have hqR_eq:F.q ⟨L[iM+1].1,vertex_mem hvR0⟩=toV2 ((C.D.tile L[iM+1].1).pts v2R - X):=by
         obtain⟨kkR,fR,gR,hkR,hfR,hfkR,hgkR,hgfR,hparR,hleftR⟩:=id hSR;have hkv:kkR=vR0:=(C.D.tile L[iM+1].1).indep.injective (hkR.trans hvR0.symm);have hfv:fR=v1R:=(C.D.tile L[iM+1].1).indep.injective (hfR.trans hp1R.symm);have hgv:gR=v2R:=by
           have a1:vR0.val≠v1R.val:=fun e=>by rw[Fin.ext e,hi1R] at hiR0;simp at hiR0
           have a2:vR0.val≠v2R.val:=fun e=>by rw[Fin.ext e,hi2R] at hiR0;simp at hiR0
           have a3:v1R.val≠v2R.val:=fun e=>by rw[Fin.ext e,hi2R] at hi1R;simp at hi1R
           have a4:gR.val≠vR0.val:=fun e=>hgkR (hkv ▸ Fin.ext e);have a5:gR.val≠v1R.val:=fun e=>hgfR (hfv ▸ Fin.ext e);exact Fin.ext (by omega)
         subst hkv;subst hfv;subst hgv;obtain⟨c0,hc0,hce⟩:=hparR.smul;have hcr:0 < crs (toV2 (L[iM+1].2.2 - X)) (toV2 ((C.D.tile L[iM+1].1).pts gR - X)):=by
           have:crs (toV2 (L[iM+1].2.2 - X)) (toV2 ((C.D.tile L[iM+1].1).pts gR - X)) =
               c0*crs (toV2 (C.P.e sideIdx)) (toV2 ((C.D.tile L[iM+1].1).pts gR - X)):=by
             have e1:=congrArg Prod.fst hce;have e2:=congrArg Prod.snd hce;unfold crs at *;rw[e1,e2];ring
           rw[this];exact mul_pos hc0 hleftR
         exact (C.cpq9 F hfkR.symm hgkR.symm hgfR.symm hvR0 (by rw[hp1R]) rfl hcr).2
       rw[hqR_eq] at hP2;obtain⟨kk1,fl1,hkk1,hp1'', hq1''⟩:=scd9 (F.hspec x1) ⟨v1', hv1'⟩;have hkv:kk1=v1' := (C.D.tile x1.1).indep.injective (hkk1.trans hv1'.symm);subst hkv;have hS1:=triStep_of_start kk1 fl1 hkk1 hp1'' hq1'' hx1_cr hP2;have hS1' : TriStep (C.D.tile x1.1) (toV2 ((C.D.tile L[iM+1].1).pts v2R - L[iM+1].2.1))
           L[iM+1].2.1 ((C.D.tile x1.1).pts (armP kk1 fl1)):=by
         rw[hXeq];exact hS1
       refine⟨x1.1,(C.D.tile x1.1).pts (armP kk1 fl1),hS1', ?_⟩
       have hd:=C.tse9 x1.1 (armP_ne kk1 fl1).symm (armQ_ne kk1 fl1).symm (armPQ_ne kk1 fl1);have hd' : dist L[iM+1].2.1 ((C.D.tile x1.1).pts (armP kk1 fl1))=slen C.D (C.idx x1.1 (armQ kk1 fl1)):=by rw[hXeq];rw[hkk1] at hd;exact hd
       rw[hd'];have hne1:C.idx x1.1 (armQ kk1 fl1)≠1:=by rw[←hx1_1];exact (C.idx x1.1).injective.ne (armQ_ne kk1 fl1)
       have hne:=C.sides_ne;have hw:C.idx x1.1 (armQ kk1 fl1)=0∨C.idx x1.1 (armQ kk1 fl1)=1∨C.idx x1.1 (armQ kk1 fl1)=2:=by generalize C.idx x1.1 (armQ kk1 fl1)=w;fin_cases w<;>simp
       rcases hw with h0' | h1' | h2'
       · rw[h0', C.hS0];exact hne.1
       · exact absurd h1' hne1
       · rw[h2', C.hS2];exact hne.2.1.symm
     ·
       have hx3_ne2:=hc2z hc2_eq _ (by convert hs3_in) x3 hx3_eq v3' hv3'
       have hx3_1:C.idx x3.1 v3' = 1:=by have a1:(C.idx x3.1 v3').val≠0:=fun e=>hx3_ne0 (Fin.ext e);have a2:(C.idx x3.1 v3').val≠2:=fun e=>hx3_ne2 (Fin.ext e);exact Fin.ext (by omega)
       set pm:=L.length - 1 - iM;set qm:=L.length - p;have hpm_lt:pm < qm:=by omega
       have hqm_le:qm ≤ Lm.length:=by omega
       have hpm_lt_L:pm < L.length:=by omega
       have hpm_lt_Lm:pm < Lm.length:=by omega
       have epm:L.length - 1 - pm=iM:=by omega
       have hqm_pm_k:((qm - pm:ℕ):ℤ) < C.k:=by omega
       have hLpm_eq:(Lm[pm]'hpm_lt_Lm).1=L[iM].1:=by rw[hLm_get pm hpm_lt_L];simp[epm]
       have hLpm_21:(Lm[pm]'hpm_lt_Lm).2.1=mirrorPt X:=by rw[hLm_get pm hpm_lt_L];simp[epm,X]
       have hLpm_22:(Lm[pm]'hpm_lt_Lm).2.2=mirrorPt L[iM].2.1:=by rw[hLm_get pm hpm_lt_L];simp[epm]
       have hm_start:(C.mirror.D.tile (Lm[pm]'hpm_lt_Lm).1).pts vL0=(Lm[pm]'hpm_lt_Lm).2.1:=by dsimp only[RunCtx.mirror,mirrorCRD];rw[hLm_get pm hpm_lt_L];simp only[epm,Tri.mirror_pts,hvL0,X]
       have hm_idx0:C.mirror.idx (Lm[pm]'hpm_lt_Lm).1 vL0=0:=by
         rw[hLm_get pm hpm_lt_L]
         simpa[epm,mirror] using hiL0
       have hstopEm:qm=Lm.length∨∃(hq' : qm < Lm.length) (v:Fin 3),(C.mirror.D.tile (Lm[qm]'hq').1).pts v=(Lm[qm]'hq').2.1∧C.mirror.idx (Lm[qm]'hq').1 v=2:=by
         by_cases hp0:p=0
         · left;omega
         · obtain⟨_,vW,hvW,hiW⟩:=hstopW.resolve_left hp0;right;have hq' : qm < Lm.length:=by omega
           have e:L.length - 1 - qm=p - 1:=by omega
           refine⟨hq', vW,?_,?_⟩
           · rw[hLm_get qm (by omega)];dsimp only[RunCtx.mirror,mirrorCRD];simp only[e,Tri.mirror_pts,hvW]
           · rw[hLm_get qm (by omega)];dsimp only[RunCtx.mirror];simpa[e] using hiW
       refine C.mirror.kas9 hWm (p:=pm) (q:=qm) hpm_lt hqm_le hqm_pm_k ?_ hstopEm hm_start hm_idx0 ?_
       · intro i hi1 hi2;have hiL:i < L.length:=by omega
         rw[hLm_get i hiL];simp only[dist_comm,mirrorPt_dist];exact (hallC (L.length - 1 - i) (by omega) (by omega)).2
       · intro v1L v2L hi1L hi2L hp1L;have hP5:=F.hP (jL+5);rw[show jL+5+1=jL+K by omega,F.hper,hjL,hx3_eq] at hP5
         dsimp only[sL,Sum.elim] at hP5;have hv1L_orig:(C.D.tile L[iM].1).pts v1L=L[iM].2.1:=by dsimp only[RunCtx.mirror,mirrorCRD] at hp1L;rw[hLpm_eq,hLpm_22] at hp1L;exact mirrorPt_injective hp1L
         have hpL_eq:F.p ⟨L[iM].1,vertex_mem hvL0⟩=toV2 ((C.D.tile L[iM].1).pts v2L - X):=by
           obtain⟨kkL,fL,gL,hkL,hfL,hfkL,hgkL,hgfL,hparL,hleftL⟩:=id hSL;have hfv:fL=vL0:=(C.D.tile L[iM].1).indep.injective (hfL.trans hvL0.symm);have hkv:kkL=v1L:=(C.D.tile L[iM].1).indep.injective (hkL.trans hv1L_orig.symm);have hgv:gL=v2L:=by
             have a1:vL0.val≠v1L.val:=fun e=>by rw[Fin.ext e] at hiL0;rw[hLpm_eq] at hi1L;simp[mirror] at hi1L;rw[hi1L] at hiL0;simp at hiL0
             have a2:vL0.val≠v2L.val:=fun e=>by rw[Fin.ext e] at hiL0;rw[hLpm_eq] at hi2L;simp[mirror] at hi2L;rw[hi2L] at hiL0;simp at hiL0
             have a3:v1L.val≠v2L.val:=fun e=>by rw[Fin.ext e] at hi1L;rw[hi2L] at hi1L;simp at hi1L
             have a4:gL.val≠vL0.val:=fun e=>hgfL (hfv ▸ Fin.ext e);have a5:gL.val≠v1L.val:=fun e=>hgkL (hkv ▸ Fin.ext e);exact Fin.ext (by omega)
           subst hfv;subst hkv;subst hgv;obtain⟨c0,hc0,hce⟩:=hparL.smul;have hcr:0 < crs (toV2 ((C.D.tile L[iM].1).pts gL - X)) (toV2 (L[iM].2.1 - X)):=by
             have hAB:X - L[iM].2.1=c0•C.P.e sideIdx:=by
               apply pt_ext
               · simpa[toV2] using congrArg Prod.fst hce
               · simpa[toV2] using congrArg Prod.snd hce
             have hsub:(C.D.tile L[iM].1).pts gL - X=((C.D.tile L[iM].1).pts gL - L[iM].2.1) - c0•C.P.e sideIdx:=by rw[←hAB];abel
             have hsub2:L[iM].2.1 - X=-(c0•C.P.e sideIdx):=by rw[←hAB];abel
             rw[hsub,hsub2];unfold crs toV2;simp only[PiLp.sub_apply,PiLp.neg_apply,PiLp.smul_apply,smul_eq_mul];have:0 < c0*crs (toV2 (C.P.e sideIdx)) (toV2 ((C.D.tile L[iM].1).pts gL - L[iM].2.1)):=mul_pos hc0 hleftL;unfold crs toV2 at this;simp only[PiLp.sub_apply] at this;linarith
           exact (C.cpq9 F hgfL.symm hfkL hgkL hvL0 rfl (by rw[hv1L_orig]) hcr).1
         rw[hpL_eq] at hP5;obtain⟨kk3,fl3,hkk3,hp3'', hq3''⟩:=scd9 (F.hspec x3) ⟨v3', hv3'⟩;have hkv:kk3=v3' := (C.D.tile x3.1).indep.injective (hkk3.trans hv3'.symm);subst hkv;set u3:=(C.D.tile x3.1).pts (armQ kk3 fl3);have hS3_rev:TriStep (C.D.tile x3.1) (toV2 (-((C.D.tile L[iM].1).pts v2L - X))) u3 X:=by
           refine⟨armQ kk3 fl3,kk3,armP kk3 fl3,rfl,hkk3,(armQ_ne kk3 fl3).symm,armPQ_ne kk3 fl3,armP_ne kk3 fl3,?_,?_⟩
           · have e1:X - u3=-(u3 - X):=by abel
             have e2:toV2 (-(u3 - X))=neg2 (toV2 (u3 - X)):=by unfold toV2 neg2;ext<;>simp
             have e3:toV2 (-((C.D.tile L[iM].1).pts v2L - X))=neg2 (toV2 ((C.D.tile L[iM].1).pts v2L - X)):=by unfold toV2 neg2;ext<;>simp
             rw[e1,e2,e3];exact par_neg (by rw[←hq3''];exact hP5.symm)
           · obtain⟨c3,hc3,hce3⟩:=hP5.smul;have hsub:(C.D.tile x3.1).pts (armP kk3 fl3) - u3=((C.D.tile x3.1).pts (armP kk3 fl3) - X) - (u3 - X):=by abel
             rw[hsub];rw[hp3'', hq3''] at hx3_cr;have e3:toV2 (-((C.D.tile L[iM].1).pts v2L - X))=(-(c3*(toV2 (u3 - X)).1),-(c3*(toV2 (u3 - X)).2)):=by have a1:=congrArg Prod.fst hce3;have a2:=congrArg Prod.snd hce3;rw[hq3''] at a1 a2;dsimp only[toV2] at a1 a2 ⊢;simp only[PiLp.neg_apply];ext<;>dsimp only<;>linarith
             rw[e3];unfold crs toV2 at hx3_cr ⊢;simp only[PiLp.sub_apply] at hx3_cr ⊢;have:0 < c3*(((C.D.tile x3.1).pts (armP kk3 fl3) 0 - X 0)*(u3 1 - X 1) -
                 ((C.D.tile x3.1).pts (armP kk3 fl3) 1 - X 1)*(u3 0 - X 0)):=mul_pos hc3 hx3_cr
             linarith
         have hS3_m:=triStep_mirror hS3_rev;rw[neg_neg] at hS3_m;have hvec_eq:(C.mirror.D.tile (Lm[pm]'(by omega)).1).pts v2L - (Lm[pm]'(by omega)).2.1 =
             mirrorPt ((C.D.tile L[iM].1).pts v2L - X):=by
           dsimp only[RunCtx.mirror,mirrorCRD];rw[hLpm_eq,hLpm_21];simp only[Tri.mirror_pts,mps9]
         refine⟨x3.1,mirrorPt u3,by rw[hvec_eq,hLpm_21];exact hS3_m,?_⟩
         rw[hLpm_21,mirrorPt_dist];have hd:=C.tse9 x3.1 (armQ_ne kk3 fl3).symm (armP_ne kk3 fl3).symm (armPQ_ne kk3 fl3).symm;have hd' : dist X u3=slen C.D (C.idx x3.1 (armP kk3 fl3)):=by have h1:dist ((C.D.tile x3.1).pts kk3) u3=slen C.D (C.idx x3.1 (armP kk3 fl3)):=hd;rw[hkk3] at h1;exact h1
         rw[hd'];have hne1:C.idx x3.1 (armP kk3 fl3)≠1:=by rw[←hx3_1];exact (C.idx x3.1).injective.ne (armP_ne kk3 fl3)
         have hne:=C.sides_ne;have hw:C.idx x3.1 (armP kk3 fl3)=0∨C.idx x3.1 (armP kk3 fl3)=1∨C.idx x3.1 (armP kk3 fl3)=2:=by generalize C.idx x3.1 (armP kk3 fl3)=w;fin_cases w<;>simp
         rcases hw with h0' | h1' | h2'
         · rw[h0', C.hS0];exact hne.1
         · exact absurd h1' hne1
         · rw[h2', C.hS2];exact hne.2.1.symm
   ·
     set pm:=L.length - q;set qm:=L.length - p;have hpm_lt:pm < qm:=by omega
     have hqm_le:qm ≤ Lm.length:=by omega
     have hpm_lt_L:pm < L.length:=by omega
     have hpm_lt_Lm:pm < Lm.length:=by omega
     have epm:L.length - 1 - pm=q - 1:=by omega
     have hqm_pm_k:((qm - pm:ℕ):ℤ) < C.k:=by omega
     have hpm_pos_of:q < L.length→0 < pm:=fun _=>by omega
     have eprev_of:q < L.length→ L.length - 1 - (pm - 1)=q:=fun _=>by omega
     have hpm1_lt_L:q < L.length→ pm - 1 < L.length:=fun _=>by omega
     have hpm1_lt_Lm:q < L.length→ pm - 1 < Lm.length:=fun _=>by omega
     have hm_start:(C.mirror.D.tile (Lm[pm]'hpm_lt_Lm).1).pts vqB=(Lm[pm]'hpm_lt_Lm).2.1:=by dsimp only[RunCtx.mirror,mirrorCRD];rw[hLm_get pm hpm_lt_L];simp only[epm,Tri.mirror_pts,hvqB]
     have hm_idx0:C.mirror.idx (Lm[pm]'hpm_lt_Lm).1 vqB=0:=by rw[hLm_get pm hpm_lt_L];simpa[epm,mirror] using hqB0
     have hstopEm:qm=Lm.length∨∃(hq' : qm < Lm.length) (v:Fin 3),(C.mirror.D.tile (Lm[qm]'hq').1).pts v=(Lm[qm]'hq').2.1∧C.mirror.idx (Lm[qm]'hq').1 v=2:=by
       by_cases hp0:p=0
       · left;omega
       · obtain⟨_,vW,hvW,hiW⟩:=hstopW.resolve_left hp0;right;have hq' : qm < Lm.length:=by omega
         have e:L.length - 1 - qm=p - 1:=by omega
         refine⟨hq', vW,?_,?_⟩
         · rw[hLm_get qm (by omega)];dsimp only[RunCtx.mirror,mirrorCRD];simp only[e,Tri.mirror_pts,hvW]
         · rw[hLm_get qm (by omega)];dsimp only[RunCtx.mirror];simpa[e] using hiW
     refine C.mirror.kas9 hWm (p:=pm) (q:=qm) hpm_lt hqm_le hqm_pm_k ?_ hstopEm hm_start hm_idx0 ?_
     · intro i hi1 hi2;have hiL:i < L.length:=by omega
       rw[hLm_get i hiL];simp only[dist_comm,mirrorPt_dist];exact (hallC (L.length - 1 - i) (by omega) (by omega)).2
     · intro v1 v2 hi1 hi2 hp1'
       by_cases hqlen:q=L.length
       · have hpm0:pm=0:=by omega
         have hLm0_eq:(Lm[pm]'hpm_lt_Lm)=(Lm[0]'(by omega)):=by congr 1
         have h0:(Lm[0]'(by omega)).2.1=C.mirror.P.v (revSide sideIdx):=by
           dsimp only[RunCtx.mirror];have h1:=hLm_get 0 (by omega)
           have hLend:(L[L.length - 1 - 0]'(by omega))=(L[L.length - 1]'(by omega)):=by congr 1
           rw[h1];dsimp only;rw[hLend,hLast (by omega),mirrorPoly_v_start]
         have hSm:=wms9 hWm (Lm[0]'(by omega)) (List.getElem_mem (by omega))
         obtain⟨-,-,-,-,-,-,-,-,hpar0,-⟩:=id hSm;rw[hLm0_eq] at hm_start hm_idx0 hi1 hi2 hp1' ⊢;rw[h0,←hp1'] at hpar0;rw[h0] at hm_start ⊢;exact hCH.2 (Lm[0]'(by omega)).1 vqB v1 v2 hm_idx0 hi1 hi2 hm_start hpar0
       · obtain⟨hq', vE,hvE,hiE⟩:=hstopE.resolve_left hqlen;have hpm_pos:0 < pm:=hpm_pos_of hq';have eprev:L.length - 1 - (pm - 1)=q:=eprev_of hq'
         have hvW' : (C.mirror.D.tile (Lm[pm - 1]'(hpm1_lt_Lm hq')).1).pts vE=(Lm[pm - 1]'(hpm1_lt_Lm hq')).2.2:=by dsimp only[RunCtx.mirror,mirrorCRD];rw[hLm_get (pm - 1) (hpm1_lt_L hq')];simp only[eprev,Tri.mirror_pts,hvE]
         have hiW' : C.mirror.idx (Lm[pm - 1]'(hpm1_lt_Lm hq')).1 vE=2:=by dsimp only[RunCtx.mirror];rw[hLm_get (pm - 1) (hpm1_lt_L hq')];simpa[eprev] using hiE
         exact C.mirror.ros9 hWm hpm_pos hpm_lt_Lm hvW' hiW' hm_idx0 hi1 hi2 hm_start hp1'
end RunCtx
theorem abs_det_eq_abs_cross2 (T:Tri) {a b c:Fin 3} (hab:a≠b) (hac:a≠c) (hbc:b≠c):
   |T.det|=|cross2 (T.pts b - T.pts a) (T.pts c - T.pts a)|:=by
 have hor:(b=a+1∧c=a+2)∨(b=a+2∧c=a+1):=by
   have ha:a=0∨a=1∨a=2:=by fin_cases a<;>simp
   have hb:b=0∨b=1∨b=2:=by fin_cases b<;>simp
   have hc:c=0∨c=1∨c=2:=by fin_cases c<;>simp
   rcases ha with rfl | rfl | rfl<;>rcases hb with rfl | rfl | rfl<;>rcases hc with rfl | rfl | rfl <;>
     first | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc | (left;exact⟨rfl,rfl⟩) | (right;exact⟨rfl,rfl⟩)
 have hcyc:cross2 (T.pts (a+1) - T.pts a) (T.pts (a+2) - T.pts a)=T.det:=T.det_cyclic a;rcases hor with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
 · rw[hcyc]
 · have hswap:cross2 (T.pts (a+2) - T.pts a) (T.pts (a+1) - T.pts a)=-T.det:=by
     rw[←hcyc];unfold cross2;ring
   rw[hswap,abs_neg]
set_option maxHeartbeats 800000 in
theorem ibc9 {N:ℕ} (D:CD9 N) {α β γ a b c:ℝ} (hα:¬ ∃ r:ℚ,α=(r:ℝ)*Real.pi) (hrel:3*α+2*β=Real.pi) (hT:∃ σ:Equiv.Perm (Fin 3),D.model.angleAt (σ 0)=α∧D.model.angleAt (σ 1)=β∧D.model.angleAt (σ 2)=γ∧D.model.oppLen (σ 0)=a∧D.model.oppLen (σ 1)=b∧D.model.oppLen (σ 2)=c) {m k:ℤ} (hm:0 < m) (hmk:m < k) (hcop:IsCoprime m k) (ha:a=m*k) (hb:b=k^2 - m^2) (hc:c=k^2) (hA0:D.target.angleAt 0=β) (hA1:D.target.angleAt 1=3*α) (hA2:D.target.angleAt 2=β) (hN:(N:ℝ)=3*k^2 - m^2):False:=by
 obtain⟨hlegBC,hlegAB,hbaseCA⟩:=isobetasides D hrel hT hm hmk ha hb hc hA0 hA1 hA2 hN;obtain⟨σM,hM0,hM1,hM2,o0,o1,o2⟩:=hT;have hγ:γ=2*α+β:=by have e:=Equiv.sum_comp σM (fun j=>D.model.angleAt j);simp only[Fin.sum_univ_three] at e;have hs:=D.model.angleAt_sum;rw[hM0,hM1,hM2] at e;linarith
 obtain⟨P,hPc,τ,hτ,hτv⟩:=exists_convpoly_of_tri_pts D.target;set Dr:=relabel D.toRegion σM;have hreg:Dr.region=P.carrier:=by rw[hPc];rfl
 have hF:HasFansC Dr.toRD9:=hasFansC_poly _ P hreg
 haveI:HasFansC Dr.toRD9:=hF
 obtain⟨idx,hidx,hidxA⟩:=exists_idx_both Dr;have hang:∀ j,Dr.model.angleAt j=D.model.angleAt (σM j):=fun j=>relabel_angleAt D.toRegion σM j;have hsl:∀ j,slen Dr j=D.model.oppLen (σM j):=fun j=>relabel_slen D.toRegion σM j;have hA0' : Dr.model.angleAt 0=α:=by rw[hang];exact hM0
 have hA1' : Dr.model.angleAt 1=β:=by rw[hang];exact hM1
 have hA2' : Dr.model.angleAt 2=2*α+β:=by rw[hang,←hγ];exact hM2
 have hS0' : slen Dr 0=a:=by rw[hsl];exact o0
 have hS1' : slen Dr 1=b:=by rw[hsl];exact o1
 have hS2' : slen Dr 2=c:=by rw[hsl];exact o2
 have int_ind:∀ x y:ℤ,(x:ℝ)*α+(y:ℝ)*β=0→ x=0∧y=0:=by
   intro x y h;have heq:(((2*x - 3*y:ℤ):ℝ))*α=(((-3*y:ℤ):ℝ))*(Real.pi/3):=by push_cast;linear_combination 2*h - (y:ℝ)*hrel
   have:=irr_coeff hα (2*x - 3*y) (-3*y) heq;omega
 have hcnt_corner:∀(j:Fin 3) (pa qb:ℤ),D.target.angleAt j=(pa:ℝ)*α+(qb:ℝ)*β→(cnt Dr idx (D.target.pts j) 0:ℤ)+2*cnt Dr idx (D.target.pts j) 2=pa∧(cnt Dr idx (D.target.pts j) 1:ℤ)+cnt Dr idx (D.target.pts j) 2=qb:=by
   intro j pa qb hEq;set i:=τ.symm j;have hv:=poly_vertex_is_tile_vertex Dr.toRD9 P hreg ((i - 1)+1);have hcA:=corner_A Dr P hreg idx hidxA (i - 1) hv;have hi1:(i - 1)+1=i:=by simp
   rw[hi1,hτ,Equiv.apply_symm_apply,hτv,Equiv.apply_symm_apply,hEq] at hcA;unfold Asum at hcA;rw[Fin.sum_univ_three,hA0', hA1', hA2'] at hcA;have:=int_ind ((cnt Dr idx (D.target.pts j) 0:ℤ)+2*cnt Dr idx (D.target.pts j) 2 - pa)
     ((cnt Dr idx (D.target.pts j) 1:ℤ)+cnt Dr idx (D.target.pts j) 2 - qb)
     (by push_cast;linear_combination hcA)
   omega
 have hcA0:=hcnt_corner 0 0 1 (by rw[hA0];push_cast;ring)
 have hcA1:=hcnt_corner 1 3 0 (by rw[hA1];push_cast;ring)
 have hcA2:=hcnt_corner 2 0 1 (by rw[hA2];push_cast;ring)
 have hcorn0:cnt Dr idx (D.target.pts 0) 0=0∧cnt Dr idx (D.target.pts 0) 1=1∧cnt Dr idx (D.target.pts 0) 2=0:=by omega
 have hcorn1:cnt Dr idx (D.target.pts 1) 0=3∧cnt Dr idx (D.target.pts 1) 1=0∧cnt Dr idx (D.target.pts 1) 2=0:=by omega
 have hcorn2:cnt Dr idx (D.target.pts 2) 0=0∧cnt Dr idx (D.target.pts 2) 1=1∧cnt Dr idx (D.target.pts 2) 2=0:=by omega
 let C:RunCtx N:={
   D:=Dr,hF:=hF,P:=P,hreg:=hreg,idx:=idx,hidx:=hidx,hidxA:=hidxA,
   α:=α,β:=β,a:=a,b:=b,c:=c,
   hα:=hα,hrel:=hrel,hA0:=hA0', hA1:=hA1', hA2:=hA2',
   hS0:=hS0', hS1:=hS1', hS2:=hS2',
   m:=m,k:=k,hm:=hm,hmk:=hmk,hcop:=hcop,ha:=ha,hb:=hb,hc:=hc,
   hcorn_nogam:=fun j=>by
     rw[hτv];have hw:τ j=0∨τ j=1∨τ j=2:=by generalize τ j=w;fin_cases w<;>simp
     rcases hw with h0 | h1 | h2
     · rw[h0];exact hcorn0.2.2
     · rw[h1];exact hcorn1.2.2
     · rw[h2];exact hcorn2.2.2
 }
 set iB:=τ.symm 1;have hPvB:P.v iB=D.target.pts 1:=by rw[hτv,Equiv.apply_symm_apply]
 have hsub_add:(iB - 1)+1=iB:=by simp
 have hbase_ends:(P.v (iB+1)=D.target.pts 0∧P.v (iB - 1)=D.target.pts 2)∨(P.v (iB+1)=D.target.pts 2∧P.v (iB - 1)=D.target.pts 0):=by
   have hne1:∀ z:Fin 3,z+1≠z:=by decide
   have hne2:∀ z:Fin 3,z - 1≠z:=by decide
   have hne3:∀ z:Fin 3,z+1≠z - 1:=by decide
   have h1:τ (iB+1)≠1:=fun h=>hne1 iB (τ.injective (h.trans (Equiv.apply_symm_apply τ 1).symm));have h2:τ (iB - 1)≠1:=fun h=>hne2 iB (τ.injective (h.trans (Equiv.apply_symm_apply τ 1).symm));have h12:τ (iB+1)≠τ (iB - 1):=τ.injective.ne (hne3 iB);rw[hτv,hτv];have a1:(τ (iB+1)).val≠1:=fun e=>h1 (Fin.ext e);have a2:(τ (iB - 1)).val≠1:=fun e=>h2 (Fin.ext e);have a3:(τ (iB+1)).val≠(τ (iB - 1)).val:=fun e=>h12 (Fin.ext e);have hor:((τ (iB+1)).val=0∧(τ (iB - 1)).val=2)∨((τ (iB+1)).val=2∧(τ (iB - 1)).val=0):=by omega
   rcases hor with ⟨e1,e2⟩ | ⟨e1,e2⟩
   · have h1' : τ (iB+1)=0:=Fin.ext e1;have h2' : τ (iB - 1)=2:=Fin.ext e2;exact Or.inl ⟨by rw[h1'],by rw[h2']⟩
   · have h1' : τ (iB+1)=2:=Fin.ext e1;have h2' : τ (iB - 1)=0:=Fin.ext e2;exact Or.inr ⟨by rw[h1'],by rw[h2']⟩
 have hbase_add:(iB+1)+1=iB - 1:=by generalize iB=z;fin_cases z<;>decide
 have hdist_base:dist (P.v (iB+1)) (P.v ((iB+1)+1))=m*(b+2*c):=by
   rw[hbase_add];rcases hbase_ends with ⟨e1,e2⟩ | ⟨e1,e2⟩
   · rw[e1,e2,dist_comm];exact hbaseCA
   · rw[e1,e2];exact hbaseCA
 have hdist_legR:dist (P.v iB) (P.v (iB+1))=k*c:=by
   rw[hPvB];rcases hbase_ends with ⟨e1,-⟩ | ⟨e1,-⟩
   · rw[e1,dist_comm];exact hlegAB
   · rw[e1];exact hlegBC
 have hdist_legL:dist (P.v (iB - 1)) (P.v ((iB - 1)+1))=k*c:=by
   rw[hsub_add,hPvB];rcases hbase_ends with ⟨-,e2⟩ | ⟨-,e2⟩
   · rw[e2,dist_comm];exact hlegBC
   · rw[e2];exact hlegAB
 obtain⟨Lbase,Wbase,hLbase_ne⟩:=side_walkT Dr.toRD9 P hreg (iB+1);obtain⟨LlegR,WlegR,hLlegR_ne⟩:=side_walkT Dr.toRD9 P hreg iB;obtain⟨LlegL,WlegL,hLlegL_ne⟩:=side_walkT Dr.toRD9 P hreg (iB - 1);have hno_alpha_β:∀ v,(v=P.v (iB+1)∨v=P.v (iB - 1))→ cnt Dr idx v 0=0:=by
   intro v hv;rcases hv with rfl | rfl<;>rcases hbase_ends with ⟨e1,e2⟩ | ⟨e1,e2⟩
   · rw[e1];exact hcorn0.1
   · rw[e1];exact hcorn2.1
   · rw[e2];exact hcorn2.1
   · rw[e2];exact hcorn0.1
 have hbase_no_a:∀ e∈Lbase,dist e.2.1 e.2.2≠a:=by
   have hCH_base:C.CHS9 (iB+1):=by
     constructor
     · intro t v0 _ _ hi0 _ _ hp0 _;exfalso;have:1 ≤ cnt Dr idx (P.v (iB+1)) 0 :=
         Finset.card_pos.mpr ⟨(t,v0),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp0,hi0⟩⟩
       have:=hno_alpha_β _ (Or.inl rfl);omega
     · intro t v0 _ _ hi0 _ _ hp0 _;exfalso;dsimp only[RunCtx.mirror,mirrorCRD,Tri.mirror_pts] at hp0;rw[mirrorPoly_v_start,hbase_add] at hp0;have hp0' : (Dr.tile t).pts v0=P.v (iB - 1):=mirrorPt_injective hp0;have:1 ≤ cnt Dr idx (P.v (iB - 1)) 0 :=
         Finset.card_pos.mpr ⟨(t,v0),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp0', hi0⟩⟩
       have:=hno_alpha_β _ (Or.inr rfl);omega
   have hrk:=C.llr9 hCH_base Wbase hLbase_ne;have hcnt:=walkT_counts Dr idx hidx hS0' hS1' hS2' C.sides_ne.1 C.sides_ne.2.1 C.sides_ne.2.2 Wbase;set pa:=(Lbase.filter (fun e=>decide (dist e.2.1 e.2.2=a))).length;set pb:=(Lbase.filter (fun e=>decide (dist e.2.1 e.2.2=b))).length;set pc:=(Lbase.filter (fun e=>decide (dist e.2.1 e.2.2=c))).length;have heqZ:(pa:ℤ)*(m*k)+(pb:ℤ)*(k^2 - m^2)+(pc:ℤ)*k^2 =
       m*((k^2 - m^2)+2*k^2):=by
     have hR:((pa:ℤ)*(m*k)+(pb:ℤ)*(k^2 - m^2)+(pc:ℤ)*k^2:ℝ) =
         (m*((k^2 - m^2)+2*k^2):ℝ):=by
       have h2:=hcnt.2;rw[hdist_base,ha,hb,hc] at h2;push_cast;linarith
     exact_mod_cast hR
   have hpa0:pa=0:=(edge_decomp_D hm hmk hcop hrk heqZ).1;intro e he hae;have:0 < pa:=List.length_pos_of_mem (List.mem_filter.mpr ⟨he,decide_eq_true hae⟩);omega
 have hleg_no_b:∀(sIdx:Fin 3) {Ls:List (Fin N×Plane×Plane)}
     (Ws:WalkT Dr.toRD9 (toV2 (P.e sIdx)) (P.v sIdx) (P.v (sIdx+1)) Ls),
     Ls≠[]→ dist (P.v sIdx) (P.v (sIdx+1))=k*c →
     ∀ e∈Ls,dist e.2.1 e.2.2≠b:=by
   intro sIdx Ls Ws hLsne hdist_kc;have hhasC:1 ≤ (Ls.filter (fun e=>decide (dist e.2.1 e.2.2=c))).length:=by
     by_contra hlt;push Not at hlt
     have hnoc:∀ e∈Ls,dist e.2.1 e.2.2≠c:=fun e he hc' => by
       have hmem:e∈Ls.filter (fun e=>decide (dist e.2.1 e.2.2=c)) :=
         List.mem_filter.mpr ⟨he,decide_eq_true hc'⟩
       have:=List.length_pos_of_mem hmem;omega
     apply side_pigeonhole_obtuse Dr P hreg idx hidxA (l0:=2) (by rw[hA2'];exact C.hγ_gt_half_pi)
       sIdx (C.hcorn_nogam sIdx) (C.hcorn_nogam (sIdx+1)) Ws hLsne
     intro e he;obtain⟨kk,f,g,hk,hf,hfk,hgk,hgf,-,-⟩:=id (wms9 Ws e he);have hd:=C.tse9 e.1 hfk.symm hgk.symm hgf.symm;rw[hk,hf] at hd;have hg_ne2:idx e.1 g≠2:=fun h2=>hnoc e he (by rw[hd,h2,hS2'])
     have a1:(idx e.1 kk).val≠(idx e.1 f).val:=fun e' => ((idx e.1).injective.ne hfk.symm) (Fin.ext e');have a2:(idx e.1 kk).val≠(idx e.1 g).val:=fun e' => ((idx e.1).injective.ne hgk.symm) (Fin.ext e');have a3:(idx e.1 f).val≠(idx e.1 g).val:=fun e' => ((idx e.1).injective.ne hgf.symm) (Fin.ext e');have a4:(idx e.1 g).val≠2:=fun e' => hg_ne2 (Fin.ext e');have hor:(idx e.1 kk).val=2∨(idx e.1 f).val=2:=by omega
     rcases hor with h1 | h2
     · exact Or.inl ⟨kk,hk,Fin.ext h1⟩
     · exact Or.inr ⟨f,hf,Fin.ext h2⟩
   have hcnt:=walkT_counts Dr idx hidx hS0' hS1' hS2' C.sides_ne.1 C.sides_ne.2.1 C.sides_ne.2.2 Ws;set pa:=(Ls.filter (fun e=>decide (dist e.2.1 e.2.2=a))).length;set pb:=(Ls.filter (fun e=>decide (dist e.2.1 e.2.2=b))).length;set pc:=(Ls.filter (fun e=>decide (dist e.2.1 e.2.2=c))).length;have heqZ:(pa:ℤ)*(m*k)+(pb:ℤ)*(k^2 - m^2)+(pc:ℤ)*k^2=k*k^2:=by
     have hR:((pa:ℤ)*(m*k)+(pb:ℤ)*(k^2 - m^2)+(pc:ℤ)*k^2:ℝ)=(k*k^2:ℝ):=by have h2:=hcnt.2;rw[hdist_kc,ha,hb,hc] at h2;push_cast;linarith
     exact_mod_cast hR
   have hpb0:pb=0:=edge_decomp_kc_nob hm hmk hcop hhasC heqZ;intro e he hbe;have:0 < pb:=List.length_pos_of_mem (List.mem_filter.mpr ⟨he,decide_eq_true hbe⟩);omega
 have hlegR_no_b:=hleg_no_b iB WlegR hLlegR_ne hdist_legR;have hlegL_no_b:=hleg_no_b (iB - 1) WlegL hLlegL_ne hdist_legL;have hor_CH:C.CHS9 iB∨C.CHS9 (iB - 1):=by
   have hvB:=poly_vertex_is_tile_vertex Dr.toRD9 P hreg ((iB - 1)+1);obtain⟨pT,qT,F,hpTd,hqTd,hcr,h1,h2,h3,h4,-⟩ :=
     fan_vertex_poly Dr.toRD9 P hreg (iB - 1) hvB
   change ExtFan Dr.toRD9 (P.v ((iB - 1)+1)) Bool at F
   generalize hiB' : (iB - 1)+1=iB' at F hpTd hqTd hcr h1 h2 h3 h4
   have hiBeq:iB' = iB:=hiB'.symm.trans hsub_add;subst hiBeq;have hct:=corner_tile_sum Dr.toRD9 F hcr h1 h2 h3 h4;set Sout:Finset (AtV Dr.toRD9 (P.v iB) ⊕ Bool):={Sum.inr true,Sum.inr false};have hsumOut:∑ s∈Sout,wd (Sum.elim F.p F.pe s) (Sum.elim F.q F.qe s)=2*Real.pi - 3*α:=by
     have htot:=F.hsum;rw[hct] at htot;have hwd_B:wd pT qT=3*α:=by
       have hcA:=corner_A Dr P hreg idx hidxA (iB - 1) hvB;rw[hsub_add,hτ,Equiv.apply_symm_apply,hA1] at hcA;unfold Asum at hcA;have hang:=head_angle_sum_gen Dr idx hidxA F;have hStr0:(Strn Dr.toRD9 (P.v iB)).card=0:=by
         by_contra hne;have h1' : 1 ≤ (Strn Dr.toRD9 (P.v iB)).card:=Nat.pos_of_ne_zero hne
         have h1R:(1:ℝ) ≤ (Strn Dr.toRD9 (P.v iB)).card:=by exact_mod_cast h1'
         have hpi_le:Real.pi ≤ Real.pi*(Strn Dr.toRD9 (P.v iB)).card :=
           le_mul_of_one_le_right Real.pi_pos.le h1R
         have:∑ b:Bool,wd (F.pe b) (F.qe b)=2*Real.pi - wd pT qT:=by linarith
         rw[this,hcA] at hang;linarith[wd_lt_pi_of_crs_pos hcr,C.hα_pos,Real.pi_pos]
       have:∑ b:Bool,wd (F.pe b) (F.qe b)=2*Real.pi - wd pT qT:=by linarith
       rw[this,hcA,hStr0] at hang;simp at hang;linarith
     rw[Finset.sum_insert (by simp),Finset.sum_singleton]
     simp only[Sum.elim_inr];have:∑ b:Bool,wd (F.pe b) (F.qe b)=wd (F.pe true) (F.qe true)+wd (F.pe false) (F.qe false):=by rw[Fintype.sum_bool]
     linarith
   have hΘlt:2*Real.pi - ∑ s∈Sout,wd (Sum.elim F.p F.pe s) (Sum.elim F.q F.qe s) < Real.pi:=by rw[hsumOut];linarith[C.hrel,C.hβ_pos]
   obtain⟨hall,c0,c1,c2,hcard_in,hlin,hmem,-,hc1z,hc2z,-⟩ :=
     sector_complement Dr idx hidxA hα hrel hA0' hA1' hA2' F Sout (fun b=>by cases b<;>simp[Sout]) hΘlt
   rw[hsumOut] at hlin;have hind:=int_ind ((c0:ℤ)+2*c2 - 3) ((c1:ℤ)+c2) (by push_cast;linear_combination hlin)
   have hc0_3:c0=3:=by omega
   have hc1_0:c1=0:=by omega
   have hc2_0:c2=0:=by omega
   set K:=Fintype.card (AtV Dr.toRD9 (P.v iB) ⊕ Bool);have hK5:K=5:=by
     have h1' : (Finset.univ:Finset (AtV Dr.toRD9 (P.v iB) ⊕ Bool)).card =
         Sout.card+((Finset.univ:Finset _) \ Sout).card:=by
       rw[Finset.card_sdiff,Finset.inter_univ];have:=Finset.card_le_card (Finset.subset_univ Sout);omega
     have hSin3:((Finset.univ:Finset (AtV Dr.toRD9 (P.v iB) ⊕ Bool)) \ Sout).card=3:=by
       have hce:((Finset.univ:Finset (AtV Dr.toRD9 (P.v iB) ⊕ Bool)) \ Sout).card=c0+c1+c2:=by convert hcard_in using 1;congr 1;ext z;simp
       omega
     have hS2:Sout.card=2:=by rw[Finset.card_insert_of_notMem (by simp),Finset.card_singleton]
     change (Finset.univ:Finset _).card=5;omega
   obtain⟨jF,-,hjF⟩:=F.hsurj (Sum.inr false);have hmod:∀ n,F.e n=F.e (n % K):=by
     intro n;induction n using Nat.strong_induction_on with
     | h n ih =>
       by_cases hlt' : n < K
       · rw[Nat.mod_eq_of_lt hlt']
       · have hsub:n=(n - K)+K:=by omega
         have hmod_eq:(n - K) % K=n % K:=by rw[←Nat.add_mod_right (n - K) K,Nat.sub_add_cancel (by omega)]
         conv_lhs=>rw[hsub,F.hper]
         rw[ih (n - K) (by omega),hmod_eq]
   have hinj_mod:∀ a b,a < 5→ b < 5→ F.e (jF+a)=F.e (jF+b)→ a=b:=by
     intro a b ha hb heq;have h1' : (jF+a) % K=(jF+b) % K :=
       F.hinj (show (jF+a) % K∈Set.Iio K from Nat.mod_lt (jF+a) (by omega))
         (show (jF+b) % K∈Set.Iio K from Nat.mod_lt (jF+b) (by omega))
         (by rw[←hmod,←hmod];exact heq)
     have h2' : jF+a ≡ jF+b [MOD K]:=h1';have h3' : a % K=b % K:=Nat.ModEq.add_left_cancel' jF h2';rw[hK5,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at h3';exact h3'
   have hjF1:F.e (jF+1)=Sum.inr true:=by
     have hP:=F.hP jF;rw[hjF] at hP;simp only[Sum.elim_inr,h4] at hP;rcases hn:F.e (jF+1) with x | b
     · exfalso;rw[hn] at hP;simp only[Sum.elim_inl] at hP;have hxSin:Sum.inl x∈(Finset.univ:Finset _) \ Sout:=by simp[Sout]
       obtain⟨x', hx', hcrx⟩:=hall (Sum.inl x) (by convert hxSin)
       rcases Sum.inl.inj hx' with rfl
       obtain⟨kkx,flx,hkx,hpx,-⟩:=scd9 (F.hspec x) (F.corner_of_crs x hcrx);have hmemP:(Dr.tile x.1).pts (armP kkx flx)∈P.carrier:=by rw[←hreg,←Dr.covers];exact Set.mem_iUnion.mpr ⟨x.1,vertex_mem rfl⟩
       have hge:=hmemP iB;have hpar_e:Par (F.p x) (toV2 (P.e (iB - 1))):=by
         have hqneg:Par (-qT.1,-qT.2) (toV2 (P.e (iB - 1))):=by
           have:=par_neg hqTd;have e:(-(toV2 (P.v (iB - 1) - P.v iB)).1,-(toV2 (P.v (iB - 1) - P.v iB)).2)=toV2 (P.e (iB - 1)):=by unfold toV2 ConvPoly.e;rw[hsub_add];ext<;>simp<;>ring
           rwa[e] at this
         exact hP.trans hqneg
       obtain⟨c0,hc0,hce⟩:=hpar_e.smul;have hsub:(Dr.tile x.1).pts (armP kkx flx) - P.v iB=c0•P.e (iB - 1):=by
         apply pt_ext
         · have:=congrArg Prod.fst hce;rw[hpx] at this;simpa[toV2] using this
         · have:=congrArg Prod.snd hce;rw[hpx] at this;simpa[toV2] using this
       rw[hsub,cross2_smul_right] at hge;have hpos:=P.left (iB - 1) (iB+1) (by generalize iB=z;fin_cases z<;>decide)
         (by rw[hsub_add];generalize iB=z;fin_cases z<;>decide)
       have hconv:cross2 (P.e iB) (P.e (iB - 1))=-cross2 (P.v iB - P.v (iB - 1)) (P.v (iB+1) - P.v (iB - 1)):=by unfold ConvPoly.e cross2;rw[hsub_add];simp only[PiLp.sub_apply];ring
       rw[hsub_add] at hpos;change 0 ≤ c0*cross2 (P.e iB) (P.e (iB - 1)) at hge;rw[hconv] at hge;nlinarith
     · cases b
       · exfalso;have:=hinj_mod 1 0 (by omega) (by omega) (by simpa using hn.trans hjF.symm);omega
       · rfl
   have hR_in:∀ m,2 ≤ m→ m ≤ 4→ F.e (jF+m)∈(Finset.univ:Finset _) \ Sout:=by
     intro m hm1 hm2;rw[Finset.mem_sdiff];refine⟨Finset.mem_univ _,fun hm=>?_⟩
     simp only[Sout,Finset.mem_insert,Finset.mem_singleton] at hm;rcases hm with h | h
     · have:=hinj_mod m 1 (by omega) (by omega) (h.trans hjF1.symm);omega
     · have:=hinj_mod m 0 (by omega) (by omega) (by simpa using h.trans hjF.symm);omega
   obtain⟨x1,hx1_eq,hx1_cr⟩:=hall (F.e (jF+2)) (by convert hR_in 2 le_rfl (by omega))
   obtain⟨x2,hx2_eq,hx2_cr⟩:=hall (F.e (jF+3)) (by convert hR_in 3 (by omega) (by omega))
   obtain⟨x3,hx3_eq,hx3_cr⟩:=hall (F.e (jF+4)) (by convert hR_in 4 (by omega) le_rfl)
   have hidx0:∀ {m:ℕ} (hm1:2 ≤ m) (hm2:m ≤ 4) {x:AtV Dr.toRD9 (P.v iB)},F.e (jF+m)=Sum.inl x→∃ v,(Dr.tile x.1).pts v=P.v iB∧idx x.1 v=0:=by
     intro m hm1 hm2 x hx;obtain⟨v,hv,⟨h0,-⟩ | ⟨h1', -⟩ | ⟨h2', -⟩⟩:=hmem _ (by convert hR_in m hm1 hm2) x hx
     · exact⟨v,hv,h0⟩
     · exact absurd h1' (hc1z hc1_0 _ (by convert hR_in m hm1 hm2) x hx v hv)
     · exact absurd h2' (hc2z hc2_0 _ (by convert hR_in m hm1 hm2) x hx v hv)
   obtain⟨v1,hv1,hi1⟩:=hidx0 (by omega) (by omega) hx1_eq
   obtain⟨v2,hv2,hi2⟩:=hidx0 (by omega) (by omega) hx2_eq
   obtain⟨v3,hv3,hi3⟩:=hidx0 (by omega) (by omega) hx3_eq
   obtain⟨kk2,fl2,hkk2,hp2,hq2⟩:=scd9 (F.hspec x2) ⟨v2,hv2⟩;have hkv2:kk2=v2:=(Dr.tile x2.1).indep.injective (hkk2.trans hv2.symm);subst hkv2;have hdp2:=C.tse9 x2.1 (armP_ne kk2 fl2).symm (armQ_ne kk2 fl2).symm (armPQ_ne kk2 fl2);have hdq2:=C.tse9 x2.1 (armQ_ne kk2 fl2).symm (armP_ne kk2 fl2).symm (armPQ_ne kk2 fl2).symm;have hdp2' : dist (P.v iB) ((Dr.tile x2.1).pts (armP kk2 fl2))=slen Dr (idx x2.1 (armQ kk2 fl2)):=by dsimp only[C] at hdp2;rw[hkk2] at hdp2;exact hdp2
   have hdq2' : dist (P.v iB) ((Dr.tile x2.1).pts (armQ kk2 fl2))=slen Dr (idx x2.1 (armP kk2 fl2)):=by dsimp only[C] at hdq2;rw[hkk2] at hdq2;exact hdq2
   have hor_c2:dist (P.v iB) ((Dr.tile x2.1).pts (armP kk2 fl2))=c∨dist (P.v iB) ((Dr.tile x2.1).pts (armQ kk2 fl2))=c:=by
     rw[hdp2', hdq2'];have a1:(idx x2.1 (armP kk2 fl2)).val≠0:=fun e=>((idx x2.1).injective.ne (armP_ne kk2 fl2)) (by rw[hi2];exact Fin.ext e)
     have a2:(idx x2.1 (armQ kk2 fl2)).val≠0:=fun e=>((idx x2.1).injective.ne (armQ_ne kk2 fl2)) (by rw[hi2];exact Fin.ext e)
     have a3:(idx x2.1 (armP kk2 fl2)).val≠(idx x2.1 (armQ kk2 fl2)).val:=fun e=>((idx x2.1).injective.ne (armPQ_ne kk2 fl2)) (Fin.ext e);have hor:(idx x2.1 (armQ kk2 fl2)).val=2∨(idx x2.1 (armP kk2 fl2)).val=2:=by omega
     rcases hor with e | e
     · have h2' : idx x2.1 (armQ kk2 fl2)=2:=Fin.ext e;exact Or.inl (by rw[h2', hS2'])
     · have h2' : idx x2.1 (armP kk2 fl2)=2:=Fin.ext e;exact Or.inr (by rw[h2', hS2'])
   rcases hor_c2 with hcP2 | hcQ2
   ·
     left;constructor
     · intro t tv0 tv1 tv2 ti0 ti1 ti2 tp0 tpar;dsimp only[C] at ti0 ti1 ti2 tp0 tpar ⊢;have hP1:=F.hP (jF+1);rw[hjF1,show jF+1+1=jF+2 by omega,hx1_eq] at hP1
       simp only[Sum.elim_inr,Sum.elim_inl,h2] at hP1;obtain⟨kk1,fl1,hkk1,hp1,hq1⟩:=scd9 (F.hspec x1) ⟨v1,hv1⟩;have hSx1:=triStep_of_start kk1 fl1 hkk1 hp1 hq1 hx1_cr (hP1.trans hpTd);have hcr_t:0 < crs (toV2 (P.e iB)) (toV2 ((Dr.tile t).pts tv2 - P.v iB)):=by
         have hmemP:(Dr.tile t).pts tv2∈P.carrier:=by rw[←hreg,←Dr.covers];exact Set.mem_iUnion.mpr ⟨t,vertex_mem rfl⟩
         have hge:=hmemP iB;have hne0:crs (toV2 (P.e iB)) (toV2 ((Dr.tile t).pts tv2 - P.v iB))≠0:=by
           intro h0;obtain⟨c0,hc0,hce⟩:=tpar.smul;have hcol:cross2 ((Dr.tile t).pts tv1 - P.v iB) ((Dr.tile t).pts tv2 - P.v iB)=0:=by have e1:=congrArg Prod.fst hce;have e2:=congrArg Prod.snd hce;unfold cross2 crs toV2 at *;dsimp only at e1 e2;rw[e1,e2];linear_combination c0*h0
           have h1:=abs_det_eq_abs_cross2 (Dr.tile t) (a:=tv0) (b:=tv1) (c:=tv2)
             (fun e=>by rw[e,ti1] at ti0;simp at ti0)
             (fun e=>by rw[e,ti2] at ti0;simp at ti0) (fun e=>by rw[e,ti2] at ti1;simp at ti1)
           rw[tp0,hcol,abs_zero] at h1;exact (Dr.tile t).det_ne_zero (abs_eq_zero.mp h1)
         exact lt_of_le_of_ne hge hne0.symm
       have hSt:TriStep (Dr.tile t) (toV2 (P.e iB)) (P.v iB) ((Dr.tile t).pts tv1) :=
         ⟨tv0,tv1,tv2,tp0,rfl,fun e=>by rw[e,ti0] at ti1;simp at ti1,fun e=>by rw[e,ti0] at ti2;simp at ti2,fun e=>by rw[e,ti1] at ti2;simp at ti2,tpar,hcr_t⟩
       have hteq:t=x1.1:=(left_step_unique Dr.toRD9 hSt hSx1).1;subst hteq;have hkv:kk1=tv0:=(Dr.tile x1.1).indep.injective (hkk1.trans tp0.symm);subst hkv;have hpq1:=C.cpq9 F (fun e=>by rw[e,ti1] at ti0;simp at ti0)
         (fun e=>by rw[e,ti2] at ti0;simp at ti0) (fun e=>by rw[e,ti2] at ti1;simp at ti1)
         tp0 rfl rfl (by
           obtain⟨c0,hc0,hce⟩:=tpar.smul;have:crs (toV2 ((Dr.tile x1.1).pts tv1 - P.v iB)) (toV2 ((Dr.tile x1.1).pts tv2 - P.v iB)) =
               c0*crs (toV2 (P.e iB)) (toV2 ((Dr.tile x1.1).pts tv2 - P.v iB)):=by
             have e1:=congrArg Prod.fst hce;have e2:=congrArg Prod.snd hce;unfold crs at *;dsimp only at e1 e2;rw[e1,e2];ring
           rw[this];exact mul_pos hc0 hcr_t)
       have hP2:=F.hP (jF+2);rw[hx1_eq,show jF+2+1=jF+3 by omega,hx2_eq] at hP2
       dsimp only[Sum.elim] at hP2;have hq1_eq:F.q x1=toV2 ((Dr.tile x1.1).pts tv2 - P.v iB):=hpq1.2;rw[hq1_eq] at hP2;have hSx2:=triStep_of_start kk2 fl2 hkk2 hp2 hq2 hx2_cr hP2;exact⟨x2.1,(Dr.tile x2.1).pts (armP kk2 fl2),hSx2,by rw[hcP2];exact C.sides_ne.2.1.symm⟩
     ·
       intro t v0 _ _ hi0 _ _ hp0 _;exfalso;dsimp only[RunCtx.mirror,mirrorCRD,Tri.mirror_pts] at hp0;rw[mirrorPoly_v_start] at hp0;have hp0' : (Dr.tile t).pts v0=P.v (iB+1):=mirrorPt_injective hp0;have:1 ≤ cnt Dr idx (P.v (iB+1)) 0 :=
         Finset.card_pos.mpr ⟨(t,v0),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp0', hi0⟩⟩
       have:=hno_alpha_β _ (Or.inl rfl);omega
   ·
     right;constructor
     ·
       intro t v0 _ _ hi0 _ _ hp0 _;exfalso;have:1 ≤ cnt Dr idx (P.v (iB - 1)) 0 :=
         Finset.card_pos.mpr ⟨(t,v0),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp0,hi0⟩⟩
       have:=hno_alpha_β _ (Or.inr rfl);omega
     · intro t tv0 tv1 tv2 ti0 ti1 ti2 tp0 tpar;dsimp only[RunCtx.mirror] at tp0 tpar;rw[mirrorPoly_v_start,hsub_add] at tp0 tpar;rw[mirrorPoly_e] at tpar;have tp0' : (Dr.tile t).pts tv0=P.v iB:=mirrorPt_injective tp0;have hP4:=F.hP (jF+4);rw[show jF+4+1=jF+K by omega,F.hper,hjF,hx3_eq] at hP4
       simp only[Sum.elim_inl,Sum.elim_inr,h3] at hP4;have hpar_qT:Par (toV2 ((Dr.tile t).pts tv1 - P.v iB)) qT:=by
         have h1:Par (toV2 ((Dr.tile t).pts tv1 - P.v iB)) (toV2 (-(P.e (iB - 1)))):=by
           obtain⟨c0,hc0,hce⟩:=tpar.smul;have hsub:mirrorPt ((Dr.tile t).pts tv1 - P.v iB)=c0•mirrorPt (-(P.e (iB - 1))):=by
             apply pt_ext
             · have:=congrArg Prod.fst hce;rw[mps9];simpa[toV2,mirrorCRD,Tri.mirror_pts] using this
             · have:=congrArg Prod.snd hce;rw[mps9];simpa[toV2,mirrorCRD,Tri.mirror_pts] using this
           have hsub' : (Dr.tile t).pts tv1 - P.v iB=c0•(-(P.e (iB - 1))) :=
             mirrorPt_injective (by rw[mirrorPt_smul];exact hsub)
           refine⟨?_,?_⟩
           · rw[hsub'];unfold crs toV2;simp only[PiLp.smul_apply,smul_eq_mul];ring
           · rw[hsub'];unfold dt toV2;simp only[PiLp.smul_apply,smul_eq_mul];have hne:-(P.e (iB - 1))≠0:=neg_ne_zero.mpr (P.e_ne_zero P.three_le (iB - 1))
             have hpos2:0 < (-(P.e (iB - 1))) 0^2+(-(P.e (iB - 1))) 1^2:=by
               have hns:0 < ‖-(P.e (iB - 1))‖^2:=sq_pos_of_pos (norm_pos_iff.mpr hne);rw[EuclideanSpace.norm_eq,Real.sq_sqrt (by positivity),Fin.sum_univ_two] at hns
               simpa[Real.norm_eq_abs,sq_abs] using hns
             nlinarith
         have h2:toV2 (-(P.e (iB - 1)))=toV2 (P.v (iB - 1) - P.v iB):=by unfold ConvPoly.e;rw[hsub_add];congr 1;abel
         rw[h2] at h1;exact h1.trans hqTd.symm
       obtain⟨kk3,fl3,hkk3,hp3,hq3⟩:=scd9 (F.hspec x3) ⟨v3,hv3⟩;have hSx3_rev:TriStep (Dr.tile x3.1) (toV2 (P.e (iB - 1))) ((Dr.tile x3.1).pts (armQ kk3 fl3)) (P.v iB):=by
         refine⟨armQ kk3 fl3,kk3,armP kk3 fl3,rfl,hkk3,(armQ_ne kk3 fl3).symm,armPQ_ne kk3 fl3,armP_ne kk3 fl3,?_,?_⟩
         · have hq3_par:Par (toV2 ((Dr.tile x3.1).pts (armQ kk3 fl3) - P.v iB)) (toV2 (-(P.e (iB - 1)))):=by
             rw[←hq3];have h2:toV2 (P.v (iB - 1) - P.v iB)=toV2 (-(P.e (iB - 1))):=by unfold ConvPoly.e;rw[hsub_add];congr 1;abel
             exact hP4.symm.trans (h2 ▸ hqTd)
           have e1:P.v iB - (Dr.tile x3.1).pts (armQ kk3 fl3)=-((Dr.tile x3.1).pts (armQ kk3 fl3) - P.v iB):=by abel
           have e2:toV2 (-( (Dr.tile x3.1).pts (armQ kk3 fl3) - P.v iB))=neg2 (toV2 ((Dr.tile x3.1).pts (armQ kk3 fl3) - P.v iB)):=by unfold toV2 neg2;ext<;>simp
           have e3:toV2 (P.e (iB - 1))=neg2 (toV2 (-(P.e (iB - 1)))):=by unfold toV2 neg2;ext<;>simp
           rw[e1,e2,e3];exact par_neg hq3_par
         · have hq3_par:Par (toV2 ((Dr.tile x3.1).pts (armQ kk3 fl3) - P.v iB)) (toV2 (-(P.e (iB - 1)))):=by
             rw[←hq3];have h2:toV2 (P.v (iB - 1) - P.v iB)=toV2 (-(P.e (iB - 1))):=by unfold ConvPoly.e;rw[hsub_add];congr 1;abel
             exact hP4.symm.trans (h2 ▸ hqTd)
           obtain⟨c3,hc3,hce3⟩:=hq3_par.smul;rw[hp3,hq3] at hx3_cr;have hsub:(Dr.tile x3.1).pts (armP kk3 fl3) - (Dr.tile x3.1).pts (armQ kk3 fl3) =
               ((Dr.tile x3.1).pts (armP kk3 fl3) - P.v iB) - ((Dr.tile x3.1).pts (armQ kk3 fl3) - P.v iB):=by abel
           rw[hsub];have h1:=congrArg Prod.fst hce3;have h2:=congrArg Prod.snd hce3;dsimp only[toV2] at h1 h2;simp only[PiLp.sub_apply,PiLp.neg_apply] at h1 h2;unfold crs toV2 at hx3_cr ⊢;simp only[PiLp.sub_apply] at hx3_cr ⊢;have hcr_eq:c3*(((P.e (iB - 1)) 0)*((Dr.tile x3.1).pts (armP kk3 fl3) 1 - P.v iB 1) -
               ((P.e (iB - 1)) 1)*((Dr.tile x3.1).pts (armP kk3 fl3) 0 - P.v iB 0)) =
               ((Dr.tile x3.1).pts (armP kk3 fl3) 0 - P.v iB 0)*((Dr.tile x3.1).pts (armQ kk3 fl3) 1 - P.v iB 1) -
               ((Dr.tile x3.1).pts (armP kk3 fl3) 1 - P.v iB 1)*((Dr.tile x3.1).pts (armQ kk3 fl3) 0 - P.v iB 0):=by
             rw[h1,h2];ring
           have hpos' : 0 < c3*(((P.e (iB - 1)) 0)*((Dr.tile x3.1).pts (armP kk3 fl3) 1 - P.v iB 1) -
               ((P.e (iB - 1)) 1)*((Dr.tile x3.1).pts (armP kk3 fl3) 0 - P.v iB 0)):=by linarith
           have hpos'' : 0 < ((P.e (iB - 1)) 0)*((Dr.tile x3.1).pts (armP kk3 fl3) 1 - P.v iB 1) -
               ((P.e (iB - 1)) 1)*((Dr.tile x3.1).pts (armP kk3 fl3) 0 - P.v iB 0) :=
             pos_of_mul_pos_right hpos' hc3.le
           have hcol:((P.e (iB - 1)) 0)*((Dr.tile x3.1).pts (armQ kk3 fl3) 1 - P.v iB 1) -
               ((P.e (iB - 1)) 1)*((Dr.tile x3.1).pts (armQ kk3 fl3) 0 - P.v iB 0)=0:=by rw[h1,h2];ring
           linarith
       have hSm_x3:=triStep_mirror hSx3_rev;have hcr_t:0 < crs (toV2 (mirrorPt (-(P.e (iB - 1))))) (toV2 ((C.mirror.D.tile t).pts tv2 - mirrorPt (P.v iB))):=by
         have hmemP:(Dr.tile t).pts tv2∈P.carrier:=by rw[←hreg,←Dr.covers];exact Set.mem_iUnion.mpr ⟨t,vertex_mem rfl⟩
         have hge:=hmemP (iB - 1);have hsub:(Dr.tile t).pts tv2 - P.v (iB - 1)=((Dr.tile t).pts tv2 - P.v iB)+P.e (iB - 1):=by unfold ConvPoly.e;rw[hsub_add];abel
         rw[hsub,cross2_add_right] at hge;change 0 ≤ cross2 (P.e (iB - 1)) ((Dr.tile t).pts tv2 - P.v iB)+cross2 (P.e (iB - 1)) (P.e (iB - 1)) at hge;have hself:cross2 (P.e (iB - 1)) (P.e (iB - 1))=0:=by unfold cross2;ring
         rw[hself,add_zero] at hge;have heq_cr:crs (toV2 (mirrorPt (-(P.e (iB - 1))))) (toV2 ((C.mirror.D.tile t).pts tv2 - mirrorPt (P.v iB))) =
             cross2 (P.e (iB - 1)) ((Dr.tile t).pts tv2 - P.v iB):=by
           dsimp only[RunCtx.mirror,mirrorCRD];simp only[Tri.mirror_pts,←mps9];unfold crs toV2 cross2;simp only[mirrorPt_zero,mirrorPt_one,PiLp.neg_apply];ring
         rw[heq_cr];refine lt_of_le_of_ne hge (fun h0=>?_)
         have hpar_e:Par (toV2 ((Dr.tile t).pts tv1 - P.v iB)) (toV2 (-(P.e (iB - 1)))):=by
           have h2:toV2 (P.v (iB - 1) - P.v iB)=toV2 (-(P.e (iB - 1))):=by unfold ConvPoly.e;rw[hsub_add];congr 1;abel
           exact hpar_qT.trans (h2 ▸ hqTd)
         obtain⟨c0,hc0,hce⟩:=hpar_e.smul;have hcol:cross2 ((Dr.tile t).pts tv1 - P.v iB) ((Dr.tile t).pts tv2 - P.v iB)=0:=by have e1:=congrArg Prod.fst hce;have e2:=congrArg Prod.snd hce;unfold cross2 toV2 at *;simp only[PiLp.neg_apply] at e1 e2;rw[e1,e2];linear_combination c0*h0
         have h1:=abs_det_eq_abs_cross2 (Dr.tile t) (a:=tv0) (b:=tv1) (c:=tv2)
           (fun e=>by rw[e,ti1] at ti0;simp at ti0)
           (fun e=>by rw[e,ti2] at ti0;simp at ti0) (fun e=>by rw[e,ti2] at ti1;simp at ti1)
         rw[tp0', hcol,abs_zero] at h1;exact (Dr.tile t).det_ne_zero (abs_eq_zero.mp h1)
       have hSm_t:TriStep (C.mirror.D.tile t) (toV2 (mirrorPt (-(P.e (iB - 1))))) (mirrorPt (P.v iB)) ((C.mirror.D.tile t).pts tv1) :=
         ⟨tv0,tv1,tv2,tp0,rfl,fun e=>by rw[e,ti0] at ti1;simp at ti1,fun e=>by rw[e,ti0] at ti2;simp at ti2,fun e=>by rw[e,ti1] at ti2;simp at ti2,tpar,hcr_t⟩
       have hteq:t=x3.1:=(@left_step_unique _ C.mirror.D.toRD9 C.mirror.hF _ _ _ _ _ _ hSm_t hSm_x3).1;subst hteq;have hpq3:=C.cpq9 F (fun e=>by rw[e,ti2] at ti0;simp at ti0)
         (fun e=>by rw[e,ti1] at ti0;simp at ti0) (fun e=>by rw[e,ti1] at ti2;simp at ti2)
         tp0' rfl rfl (by
           have hpar_e:Par (toV2 ((Dr.tile x3.1).pts tv1 - P.v iB)) (toV2 (-(P.e (iB - 1)))):=by
             have h2:toV2 (P.v (iB - 1) - P.v iB)=toV2 (-(P.e (iB - 1))):=by unfold ConvPoly.e;rw[hsub_add];congr 1;abel
             exact hpar_qT.trans (h2 ▸ hqTd)
           obtain⟨c0,hc0,hce⟩:=hpar_e.smul;have heq_cr:crs (toV2 (mirrorPt (-(P.e (iB - 1))))) (toV2 ((C.mirror.D.tile x3.1).pts tv2 - mirrorPt (P.v iB))) =
               cross2 (P.e (iB - 1)) ((Dr.tile x3.1).pts tv2 - P.v iB):=by
             dsimp only[RunCtx.mirror,mirrorCRD];simp only[Tri.mirror_pts,←mps9];unfold crs toV2 cross2;simp only[mirrorPt_zero,mirrorPt_one,PiLp.neg_apply];ring
           rw[heq_cr] at hcr_t;have e1:=congrArg Prod.fst hce;have e2:=congrArg Prod.snd hce;dsimp only[toV2] at e1 e2;simp only[PiLp.sub_apply,PiLp.neg_apply] at e1 e2;unfold cross2 at hcr_t;simp only[PiLp.sub_apply] at hcr_t;unfold crs toV2;simp only[PiLp.sub_apply];rw[e1,e2];have:0 < c0*((P.e (iB - 1)) 0*((Dr.tile x3.1).pts tv2 1 - P.v iB 1) -
               (P.e (iB - 1)) 1*((Dr.tile x3.1).pts tv2 0 - P.v iB 0)):=mul_pos hc0 hcr_t
           linarith)
       have hP3:=F.hP (jF+3);rw[hx2_eq,show jF+3+1=jF+4 by omega,hx3_eq] at hP3
       dsimp only[Sum.elim] at hP3;have hp3_eq:F.p x3=toV2 ((Dr.tile x3.1).pts tv2 - P.v iB):=hpq3.1;rw[hp3_eq] at hP3;set u2:=(Dr.tile x2.1).pts (armQ kk2 fl2);have hSx2_rev:TriStep (Dr.tile x2.1) (toV2 (-((Dr.tile x3.1).pts tv2 - P.v iB))) u2 (P.v iB):=by
         refine⟨armQ kk2 fl2,kk2,armP kk2 fl2,rfl,hkk2,(armQ_ne kk2 fl2).symm,armPQ_ne kk2 fl2,armP_ne kk2 fl2,?_,?_⟩
         · have e1:P.v iB - u2=-(u2 - P.v iB):=by abel
           have e2:toV2 (-(u2 - P.v iB))=neg2 (toV2 (u2 - P.v iB)):=by unfold toV2 neg2;ext<;>simp
           have e3:toV2 (-((Dr.tile x3.1).pts tv2 - P.v iB))=neg2 (toV2 ((Dr.tile x3.1).pts tv2 - P.v iB)):=by unfold toV2 neg2;ext<;>simp
           rw[e1,e2,e3];exact par_neg (by rw[←hq2];exact hP3.symm)
         · obtain⟨c2,hc2,hce2⟩:=hP3.smul;have hsub:(Dr.tile x2.1).pts (armP kk2 fl2) - u2=((Dr.tile x2.1).pts (armP kk2 fl2) - P.v iB) - (u2 - P.v iB):=by abel
           rw[hsub];rw[hp2,hq2] at hx2_cr;have e3:toV2 (-((Dr.tile x3.1).pts tv2 - P.v iB))=(-(c2*(toV2 (u2 - P.v iB)).1),-(c2*(toV2 (u2 - P.v iB)).2)):=by have a1:=congrArg Prod.fst hce2;have a2:=congrArg Prod.snd hce2;rw[hq2] at a1 a2;dsimp only[toV2] at a1 a2 ⊢;simp only[PiLp.neg_apply];ext<;>dsimp only<;>linarith
           rw[e3];unfold crs toV2 at hx2_cr ⊢;simp only[PiLp.sub_apply] at hx2_cr ⊢;have:0 < c2*(((Dr.tile x2.1).pts (armP kk2 fl2) 0 - P.v iB 0)*(u2 1 - P.v iB 1) -
               ((Dr.tile x2.1).pts (armP kk2 fl2) 1 - P.v iB 1)*(u2 0 - P.v iB 0)):=mul_pos hc2 hx2_cr
           linarith
       have hSm_x2:=triStep_mirror hSx2_rev;rw[neg_neg] at hSm_x2;have hvec_eq:((mirrorCRD C.D).tile x3.1).pts tv2 - mirrorPt (C.P.v iB) =
           mirrorPt ((Dr.tile x3.1).pts tv2 - P.v iB):=by
         dsimp only[mirrorCRD];simp only[Tri.mirror_pts,mps9];rfl
       dsimp only[RunCtx.mirror];rw[mirrorPoly_v_start,hsub_add];refine⟨x2.1,mirrorPt u2,by rw[hvec_eq];exact hSm_x2,?_⟩
       rw[mirrorPt_dist,hcQ2];exact C.sides_ne.2.1.symm
 have hleg_no_a_of_CH:∀(sIdx:Fin 3) {Ls:List (Fin N×Plane×Plane)}
     (Ws:WalkT Dr.toRD9 (toV2 (P.e sIdx)) (P.v sIdx) (P.v (sIdx+1)) Ls),
     Ls≠[]→ dist (P.v sIdx) (P.v (sIdx+1))=k*c→ C.CHS9 sIdx →
     ∀ e∈Ls,dist e.2.1 e.2.2≠a:=by
   intro sIdx Ls Ws hLsne hdist_kc hCH;have hrk:=C.llr9 hCH Ws hLsne;have hcnt:=walkT_counts Dr idx hidx hS0' hS1' hS2' C.sides_ne.1 C.sides_ne.2.1 C.sides_ne.2.2 Ws;set pa:=(Ls.filter (fun e=>decide (dist e.2.1 e.2.2=a))).length;set pb:=(Ls.filter (fun e=>decide (dist e.2.1 e.2.2=b))).length;set pc:=(Ls.filter (fun e=>decide (dist e.2.1 e.2.2=c))).length;have hpa0:pa=0:=by
     have h2:=hcnt.2;rw[hdist_kc] at h2;have ha0:0 < a:=C.ha_pos;have hb0:0 < b:=C.hb_pos;have hc0:0 < c:=C.hc_pos;have hrkR:(k:ℝ) ≤ (pc:ℝ):=by exact_mod_cast hrk
     have hpa_nn:(0:ℝ) ≤ pa:=Nat.cast_nonneg _;have hpb_nn:(0:ℝ) ≤ pb:=Nat.cast_nonneg _;have hkc:(k:ℝ)*c ≤ (pc:ℝ)*c:=mul_le_mul_of_nonneg_right hrkR hc0.le;have hpb0:0 ≤ (pb:ℝ)*b:=mul_nonneg hpb_nn hb0.le;have hpa_le:(pa:ℝ)*a ≤ 0:=by linarith
     have hpa_ge:0 ≤ (pa:ℝ)*a:=mul_nonneg hpa_nn ha0.le;have hpa0R:(pa:ℝ)=0:=(mul_eq_zero.mp (le_antisymm hpa_le hpa_ge)).resolve_right ha0.ne';exact_mod_cast hpa0R
   intro e he hae;have:0 < pa:=List.length_pos_of_mem (List.mem_filter.mpr ⟨he,decide_eq_true hae⟩);omega
 have hkill_beta:∀(s1 s2:Fin 3) (h12:s1+1=s2)
     {L1 L2:List (Fin N×Plane×Plane)}
     (W1:WalkT Dr.toRD9 (toV2 (P.e s1)) (P.v s1) (P.v (s1+1)) L1)
     (W2:WalkT Dr.toRD9 (toV2 (P.e s2)) (P.v s2) (P.v (s2+1)) L2),
     L1≠[]→ L2≠[] →
     (∀ e∈L1,dist e.2.1 e.2.2≠a)→(∀ e∈L2,dist e.2.1 e.2.2≠a) →
     (cnt Dr idx (P.v s2) 0=0∧cnt Dr idx (P.v s2) 1=1∧cnt Dr idx (P.v s2) 2=0)→ False:=by
   intro s1 s2 h12 L1 L2 W1 W2 hL1ne hL2ne hno1 hno2 hcntV;set V:=P.v s2;have hlast1:∃ e1∈L1,e1.2.2=V:=by
     refine⟨L1.getLast hL1ne,List.getLast_mem hL1ne,?_⟩
     have haux:∀ {A Z:Plane} {L' : List (Fin N×Plane×Plane)}
         (W' : WalkT Dr.toRD9 (toV2 (P.e s1)) A Z L') (hne:L' ≠ []),(L'.getLast hne).2.2=Z:=by
       intro A Z L' W'
       induction W' with
       | nil _=>intro h;exact absurd rfl h
       | @cons _ _ _ _ L'' _ W'' ih =>
         intro _;cases L'' with | nil=>cases W'';simp | cons _ _=>exact ih (List.cons_ne_nil _ _)
     rw[haux W1 hL1ne,h12]
   have hfirst2:∃ e2∈L2,e2.2.1=V:=by
     generalize hZ:P.v (s2+1)=Z at W2
     cases W2 with | nil=>exact absurd rfl hL2ne | cons _ _=>exact⟨_,List.mem_cons_self,rfl⟩
   obtain⟨e1,he1L,he1Z⟩:=hlast1;obtain⟨e2,he2L,he2A⟩:=hfirst2;obtain⟨k1,f1,g1,hk1,hf1,hfk1,hgk1,hgf1,hdir1,-⟩:=id (wms9 W1 e1 he1L);obtain⟨k2,f2,g2,hk2,hf2,hfk2,hgk2,hgf2,hdir2,-⟩:=id (wms9 W2 e2 he2L);rw[he1Z] at hf1;rw[he2A] at hk2;have huniq:∀ j v,(Dr.tile j).pts v=V→ idx j v=1∧(j,v)=(e1.1,f1):=by
     intro j v hjv;have hi1:idx j v=1:=by
       have a0:(idx j v).val≠0:=fun e=>by have:1 ≤ cnt Dr idx V 0:=Finset.card_pos.mpr ⟨(j,v),by simp[hjv,(Fin.ext e:idx j v=0)]⟩;omega
       have a2:(idx j v).val≠2:=fun e=>by have:1 ≤ cnt Dr idx V 2:=Finset.card_pos.mpr ⟨(j,v),by simp[hjv,(Fin.ext e:idx j v=2)]⟩;omega
       exact Fin.ext (by omega)
     have hi1' : idx e1.1 f1=1:=by
       have a0:(idx e1.1 f1).val≠0:=fun e=>by have:1 ≤ cnt Dr idx V 0:=Finset.card_pos.mpr ⟨(e1.1,f1),by simp[hf1,(Fin.ext e:idx e1.1 f1=0)]⟩;omega
       have a2:(idx e1.1 f1).val≠2:=fun e=>by have:1 ≤ cnt Dr idx V 2:=Finset.card_pos.mpr ⟨(e1.1,f1),by simp[hf1,(Fin.ext e:idx e1.1 f1=2)]⟩;omega
       exact Fin.ext (by omega)
     have hcard:(Finset.univ.filter (fun p:Fin N×Fin 3=>(Dr.tile p.1).pts p.2=V∧idx p.1 p.2=1)).card=1:=hcntV.2.1;exact⟨hi1,Finset.card_le_one.mp (le_of_eq hcard) (j,v) (by simp[hjv,hi1]) (e1.1,f1) (by simp[hf1,hi1'])⟩
   obtain⟨hif1,-⟩:=huniq e1.1 f1 hf1;obtain⟨-,hpair⟩:=huniq e2.1 k2 hk2;have hej:e2.1=e1.1:=congrArg (Prod.fst:Fin N×Fin 3→ Fin N) hpair;have hvk:k2=f1:=congrArg (Prod.snd:Fin N×Fin 3→ Fin 3) hpair;have hk1_ne_f2:k1≠f2:=by
     intro heq;have hpts:(Dr.tile e1.1).pts k1=(Dr.tile e2.1).pts f2:=by rw[hej,heq]
     have hvec:e1.2.2 - e1.2.1=-(e2.2.2 - e2.2.1):=by rw[he1Z,he2A,←hk1,←hf2,hpts];abel
     obtain⟨t1,ht1,hte1⟩:=hdir1.smul;obtain⟨t2,ht2,hte2⟩:=hdir2.smul;have hcr0:cross2 (P.e s1) (P.e s2)=0:=by
       have h1:toV2 (e1.2.2 - e1.2.1)=(-(toV2 (e2.2.2 - e2.2.1)).1,-(toV2 (e2.2.2 - e2.2.1)).2):=by rw[hvec];simp[toV2]
       rw[hte1,hte2] at h1;have hc1:=congrArg Prod.fst h1;have hc2:=congrArg Prod.snd h1;dsimp only[toV2] at hc1 hc2;unfold cross2;have:t1*t2*((P.e s1) 0*(P.e s2) 1 - (P.e s1) 1*(P.e s2) 0)=0:=by linear_combination (t2*(P.e s2) 1)*hc1 - (t2*(P.e s2) 0)*hc2
       exact (mul_eq_zero.mp this).resolve_left (mul_pos ht1 ht2).ne'
     have hpos:=P.left s1 (s2+1) (by rw[←h12];generalize s1=z;fin_cases z<;>decide)
       (by rw[h12];generalize s2=z;fin_cases z<;>decide)
     have hconv:cross2 (P.e s1) (P.e s2)=cross2 (P.v (s1+1) - P.v s1) (P.v (s2+1) - P.v s1):=by unfold ConvPoly.e cross2;rw[h12];simp only[PiLp.sub_apply];ring
     linarith
   have h0_eq:idx e1.1 g1=0∨idx e2.1 g2=0:=by
     rw[hej];have a2:(idx e1.1 k1).val≠1:=fun h=>(idx e1.1).injective.ne hfk1.symm (by rw[hif1];exact Fin.ext h)
     have a3:(idx e1.1 g1).val≠1:=fun h=>(idx e1.1).injective.ne hgf1 (by rw[hif1];exact Fin.ext h)
     have a4:(idx e1.1 f2).val≠1:=fun h=>(idx e1.1).injective.ne hfk2 (by rw[hvk,hif1];exact Fin.ext h)
     have a5:(idx e1.1 g2).val≠1:=fun h=>(idx e1.1).injective.ne hgk2 (by rw[hvk,hif1];exact Fin.ext h)
     have a6:(idx e1.1 k1).val≠(idx e1.1 f2).val:=fun h=>(idx e1.1).injective.ne hk1_ne_f2 (Fin.ext h);have a7:(idx e1.1 g1).val≠(idx e1.1 k1).val:=fun h=>(idx e1.1).injective.ne hgk1 (Fin.ext h);have a8:(idx e1.1 g2).val≠(idx e1.1 f2).val:=fun h=>(idx e1.1).injective.ne hgf2 (Fin.ext h);have hor:(idx e1.1 g1).val=0∨(idx e1.1 g2).val=0:=by omega
     rcases hor with h0 | h0;exact Or.inl (Fin.ext h0);exact Or.inr (Fin.ext h0)
   rcases h0_eq with hg1 | hg2
   · apply hno1 e1 he1L;rw[he1Z,←hk1,←hf1,C.tse9 e1.1 hfk1.symm hgk1.symm hgf1.symm,hg1,hS0']
   · apply hno2 e2 he2L;rw[he2A,←hk2,←hf2,C.tse9 e2.1 hfk2.symm hgk2.symm hgf2.symm,hg2,hS0']
 rcases hor_CH with hCHR | hCHL
 · have hnoR:=hleg_no_a_of_CH iB WlegR hLlegR_ne hdist_legR hCHR;refine hkill_beta iB (iB+1) rfl WlegR Wbase hLlegR_ne hLbase_ne hnoR hbase_no_a ?_
   rcases hbase_ends with ⟨e1,-⟩ | ⟨e1,-⟩
   · rw[e1];exact hcorn0
   · rw[e1];exact hcorn2
 · have hnoL:=hleg_no_a_of_CH (iB - 1) WlegL hLlegL_ne hdist_legL hCHL;refine hkill_beta (iB+1) (iB - 1) hbase_add Wbase WlegL hLbase_ne hLlegL_ne hbase_no_a hnoL ?_
   rcases hbase_ends with ⟨-,e2⟩ | ⟨-,e2⟩
   · rw[e2];exact hcorn2
   · rw[e2];exact hcorn0
end OMA.Leaf7Proof
namespace OMA.Leaf11Proof
open scoped Classical
open EM9 EP9 OMA.Leaf7Proof
set_option maxHeartbeats 400000 in
theorem triquad_sides {N:ℕ} (D:CD9 N) {α β γ a b c:ℝ} (hrel:3*α+2*β=Real.pi) (hT:∃ σ:Equiv.Perm (Fin 3),D.model.angleAt (σ 0)=α∧D.model.angleAt (σ 1)=β∧D.model.angleAt (σ 2)=γ∧D.model.oppLen (σ 0)=a∧D.model.oppLen (σ 1)=b∧D.model.oppLen (σ 2)=c) {m k:ℤ} (hm:0 < m) (hmk:m < k) (ha:a=m*k) (hb:b=k^2 - m^2) (hc:c=k^2) (hA0:D.target.angleAt 0=2*α) (hA1:D.target.angleAt 1=β) (hA2:D.target.angleAt 2=α+β) (hN:(N:ℝ)=2*k^2 - m^2):
   dist (D.target.pts 1) (D.target.pts 2)=m*(b+c) ∧
   dist (D.target.pts 2) (D.target.pts 0)=k*b ∧
   dist (D.target.pts 0) (D.target.pts 1)=k*c:=by
 have hmR:(0:ℝ) < m:=by exact_mod_cast hm
 have hkR:(m:ℝ) < k:=by exact_mod_cast hmk
 have hkpos:(0:ℝ) < k:=lt_trans hmR hkR;have hcpos:0 < c:=by rw[hc];positivity
 obtain⟨σ,m0,m1,m2,l0,l1,l2⟩:=hT;have hα:0 < α:=m0 ▸ D.model.angleAt_pos' _;have hβ:0 < β:=m1 ▸ D.model.angleAt_pos' _;have hsum:D.model.angleAt (σ 0)+D.model.angleAt (σ 1)+D.model.angleAt (σ 2)=Real.pi:=by have e:=Equiv.sum_comp σ (fun j=>D.model.angleAt j);simp only[Fin.sum_univ_three] at e;rw[e,D.model.angleAt_sum]
 have hγ:γ=2*α+β:=by rw[m0,m1,m2] at hsum;linarith
 have hS:0 < Real.sin (α+β):=Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
 have hsc:=Real.sin_sq_add_cos_sq (α+β);set S:=Real.sin (α+β);set t:=2*Real.cos (α+β);have hSα:Real.sin α=t*S:=by
   conv_lhs=>rw[show α=Real.pi - 2*(α+β) by linarith,Real.sin_pi_sub,Real.sin_two_mul]
   simp only[t,S];ring
 have hSβ:Real.sin β=(1 - t^2)*S:=by
   conv_lhs=>rw[show β=3*(α+β) - Real.pi by linarith,Real.sin_sub_pi,Real.sin_three_mul]
   simp only[t,S] at hsc ⊢;linear_combination (4*Real.sin (α+β))*hsc
 have hSγ:Real.sin γ=S:=by rw[hγ,show 2*α+β=Real.pi - (α+β) by linarith,Real.sin_pi_sub]
 have hS2α:Real.sin (2*α)=t*(2 - t^2)*S:=by
   have hCα:Real.cos α=1 - t^2/2:=by
     conv_lhs=>rw[show α=Real.pi - 2*(α+β) by linarith,Real.cos_pi_sub,Real.cos_two_mul]
     simp only[t];ring
   rw[Real.sin_two_mul,hSα,hCα];ring
 have hcd_pos:∀ T:Tri,0 < T.oppLen 0/Real.sin (T.angleAt 0):=fun T=>by
   have hlt:T.angleAt 0 < Real.pi:=by have:=T.angleAt_sum;have:=T.angleAt_pos' 1;have:=T.angleAt_pos' 2;linarith
   exact div_pos (dist_pos.mpr (T.indep.injective.ne (by decide)))
     (Real.sin_pos_of_pos_of_lt_pi (T.angleAt_pos' 0) hlt)
 have hls:∀(T:Tri) (j:Fin 3),T.oppLen j=(T.oppLen 0/Real.sin (T.angleAt 0))*Real.sin (T.angleAt j):=by
   intro T j;have hlt:T.angleAt 0 < Real.pi:=by have:=T.angleAt_sum;have:=T.angleAt_pos' 1;have:=T.angleAt_pos' 2;linarith
   have hs0:=(Real.sin_pos_of_pos_of_lt_pi (T.angleAt_pos' 0) hlt).ne';rw[div_mul_eq_mul_div,eq_div_iff hs0];have l0' := Erdos634.TriLawSin.sin_angleAt_mul_sideOpp T 0;have l2' := Erdos634.TriLawSin.sin_angleAt_mul_sideOpp T 2;have hj:j=0∨j=1∨j=2:=by fin_cases j<;>simp
   rcases hj with rfl | rfl | rfl
   · ring
   · change Real.sin (T.angleAt 1)*T.oppLen 0=Real.sin (T.angleAt 0)*T.oppLen 1 at l0';linarith
   · change Real.sin (T.angleAt 0)*T.oppLen 2=Real.sin (T.angleAt 2)*T.oppLen 0 at l2';linarith
 set dM:=D.model.oppLen 0/Real.sin (D.model.angleAt 0);set dT:=D.target.oppLen 0/Real.sin (D.target.angleAt 0);have hdM:0 < dM:=hcd_pos D.model;have hdT:0 < dT:=hcd_pos D.target;have hla:=hls D.model (σ 0);rw[l0,m0,hSα] at hla;have hlc:=hls D.model (σ 2);rw[l2,m2,hSγ] at hlc;have ht_eq:t=(m:ℝ)/k:=by
   have htc:t*c=a:=by rw[hla,hlc];ring
   rw[ha,hc] at htc;have htk:t*(k:ℝ)=m:=mul_right_cancel₀ hkpos.ne' (by linear_combination htc)
   exact eq_div_of_mul_eq hkpos.ne' htk
 have hdMS:dM*S=c:=hlc.symm;have heron_eq:∀ T:Tri,TriangleTiling.heron16 (T.oppLen 0) (T.oppLen 1) (T.oppLen 2) =
     4*((T.oppLen 0/Real.sin (T.angleAt 0))^2*(Real.sin (T.angleAt 0)*Real.sin (T.angleAt 1)*Real.sin (T.angleAt 2)))^2:=by
   intro T;have lc:=EuclideanGeometry.law_cos (T.pts 1) (T.pts 0) (T.pts 2);rw[dist_comm (T.pts 1) (T.pts 0),dist_comm (T.pts 2) (T.pts 0)] at lc;have hsc0:=Real.sin_sq_add_cos_sq (T.angleAt 0);have h1:TriangleTiling.heron16 (T.oppLen 0) (T.oppLen 1) (T.oppLen 2) =
       4*(T.oppLen 1*T.oppLen 2*Real.sin (T.angleAt 0))^2:=by
     unfold Tri.angleAt cornerAngle at hsc0;unfold TriangleTiling.heron16 Tri.oppLen Tri.angleAt cornerAngle;simp only[show (0:Fin 3)+1=1 from rfl,show (0:Fin 3)+2=2 from rfl,show (1:Fin 3)+1=2 from rfl,show (1:Fin 3)+2=0 from rfl,show (2:Fin 3)+1=0 from rfl,show (2:Fin 3)+2=1 from rfl] at hsc0 ⊢
     rw[dist_comm (T.pts 2) (T.pts 0)];set d0:=dist (T.pts 1) (T.pts 2);set d1:=dist (T.pts 0) (T.pts 2);set d2:=dist (T.pts 0) (T.pts 1);set s0:=Real.sin (EuclideanGeometry.angle (T.pts 1) (T.pts 0) (T.pts 2));set c0:=Real.cos (EuclideanGeometry.angle (T.pts 1) (T.pts 0) (T.pts 2));have hx:d0^2=d2^2+d1^2 - 2*d2*d1*c0:=by simpa only[sq] using lc
     have hsc' : s0^2+c0^2=1:=hsc0;rw[show d0^4=(d0^2)^2 by ring,hx]
     linear_combination (-4*d2^2*d1^2)*hsc'
   rw[h1,hls T 1,hls T 2];ring
 have hA:=TriangleTiling.area_heron D;change (N:ℝ)^2*TriangleTiling.heron16 (D.model.oppLen 0) (D.model.oppLen 1) (D.model.oppLen 2) =
   TriangleTiling.heron16 (D.target.oppLen 0) (D.target.oppLen 1) (D.target.oppLen 2) at hA
 rw[heron_eq D.model,heron_eq D.target] at hA;have hPm:Real.sin (D.model.angleAt 0)*Real.sin (D.model.angleAt 1)*Real.sin (D.model.angleAt 2) =
     t*(1 - t^2)*S^3:=by
   have e:=Equiv.prod_comp σ (fun j=>Real.sin (D.model.angleAt j));simp only[Fin.prod_univ_three] at e;rw[←e,m0,m1,m2,hSα,hSβ,hSγ];ring
 have hPt:Real.sin (D.target.angleAt 0)*Real.sin (D.target.angleAt 1)*Real.sin (D.target.angleAt 2) =
     t*(1 - t^2)*(2 - t^2)*S^3:=by
   rw[hA0,hA1,hA2,hS2α,hSβ];ring
 have hmk2:(m:ℝ)^2 < (k:ℝ)^2:=pow_lt_pow_left₀ hkR hmR.le two_ne_zero;have h1t:0 < 1 - t^2:=by rw[ht_eq,div_pow,sub_pos,div_lt_one (pow_pos hkpos 2)];exact hmk2
 have h2t:0 < 2 - t^2:=by linarith
 have htpos:0 < t:=by rw[ht_eq];positivity
 have hS3:0 < S^3:=pow_pos hS 3;have hsq:((N:ℝ)*(dM^2*(t*(1 - t^2)*S^3)))^2 =
     (dT^2*(t*(1 - t^2)*(2 - t^2)*S^3))^2:=by
   rw[hPm,hPt] at hA;linear_combination hA/4
 have hLnn:0 ≤ (N:ℝ)*(dM^2*(t*(1 - t^2)*S^3)) :=
   mul_nonneg (Nat.cast_nonneg N) (mul_nonneg (sq_nonneg dM) (mul_nonneg (mul_nonneg htpos.le h1t.le) hS3.le))
 have hRnn:0 ≤ dT^2*(t*(1 - t^2)*(2 - t^2)*S^3) :=
   mul_nonneg (sq_nonneg dT) (mul_nonneg (mul_nonneg (mul_nonneg htpos.le h1t.le) h2t.le) hS3.le)
 have harea_eq:(N:ℝ)*(dM^2*(t*(1 - t^2)*S^3)) =
     dT^2*(t*(1 - t^2)*(2 - t^2)*S^3) :=
   (sq_eq_sq₀ hLnn hRnn).mp hsq
 have hdT_eq:dT=k*dM:=by
   have hsq2:dT^2=(k*dM)^2:=by
     have hN2:(N:ℝ)=k^2*(2 - t^2):=by rw[hN,ht_eq];field_simp
     have hfac:t*(1 - t^2)*(2 - t^2)*S^3≠0 :=
       (mul_pos (mul_pos (mul_pos htpos h1t) h2t) hS3).ne'
     apply mul_right_cancel₀ hfac;rw[hN2] at harea_eq;linear_combination -harea_eq
   exact (sq_eq_sq₀ hdT.le (mul_nonneg hkpos.le hdM.le)).mp hsq2
 have hO0:D.target.oppLen 0=dT*(t*(2 - t^2)*S):=by
   calc D.target.oppLen 0=dT*Real.sin (D.target.angleAt 0):=hls D.target 0
     _ = dT*(t*(2 - t^2)*S):=by rw[hA0,hS2α]
 have hO1:D.target.oppLen 1=dT*((1 - t^2)*S):=by
   calc D.target.oppLen 1=dT*Real.sin (D.target.angleAt 1):=hls D.target 1
     _ = dT*((1 - t^2)*S):=by rw[hA1,hSβ]
 have hO2:D.target.oppLen 2=dT*S:=by
   calc D.target.oppLen 2=dT*Real.sin (D.target.angleAt 2):=hls D.target 2
     _ = dT*S:=by rw[hA2]
 refine⟨?_,?_,?_⟩
 · show D.target.oppLen 0=m*(b+c)
   rw[hO0,hdT_eq,show (k:ℝ)*dM*(t*(2 - t^2)*S)=(dM*S)*((k:ℝ)*t*(2 - t^2)) by ring,hdMS,ht_eq,hb,hc];field_simp;ring
 · show D.target.oppLen 1=k*b
   rw[hO1,hdT_eq,show (k:ℝ)*dM*((1 - t^2)*S)=(k:ℝ)*(dM*S)*(1 - t^2) by ring,hdMS,ht_eq,hb,hc];field_simp
 · show D.target.oppLen 2=k*c
   rw[hO2,hdT_eq,show (k:ℝ)*dM*S=(k:ℝ)*(dM*S) by ring,hdMS]
theorem sss_angle_eq {P1 Q1 R1 P2 Q2 R2:Plane} (hPQ:dist P1 Q1=dist P2 Q2) (hQR:dist Q1 R1=dist Q2 R2) (hRP:dist R1 P1=dist R2 P2) (hP1Q1:P1≠Q1) (hR1Q1:R1≠Q1):
   EuclideanGeometry.angle P1 Q1 R1=EuclideanGeometry.angle P2 Q2 R2:=by
 have h1:=EuclideanGeometry.law_cos P1 Q1 R1;have h2:=EuclideanGeometry.law_cos P2 Q2 R2;rw[hPQ,dist_comm R1 Q1,hQR,dist_comm Q2 R2,dist_comm P1 R1,hRP,dist_comm R2 P2] at h1;have hd1:0 < dist P2 Q2:=by rw[←hPQ];exact dist_pos.mpr hP1Q1
 have hd2:0 < dist R2 Q2:=by rw[dist_comm R2 Q2,←hQR,dist_comm];exact dist_pos.mpr hR1Q1
 have hcos:Real.cos (EuclideanGeometry.angle P1 Q1 R1)=Real.cos (EuclideanGeometry.angle P2 Q2 R2):=by
   have hmul:2*dist P2 Q2*dist R2 Q2*(Real.cos (EuclideanGeometry.angle P1 Q1 R1) - Real.cos (EuclideanGeometry.angle P2 Q2 R2))=0:=by linarith
   exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (by positivity))
 exact Real.strictAntiOn_cos.injOn
   ⟨EuclideanGeometry.angle_nonneg _ _ _,EuclideanGeometry.angle_le_pi _ _ _⟩
   ⟨EuclideanGeometry.angle_nonneg _ _ _,EuclideanGeometry.angle_le_pi _ _ _⟩ hcos
theorem tcd9 {T M : Tri} (σ : Equiv.Perm (Fin 3)) (h01 : dist (T.pts 0) (T.pts 1) = dist (M.pts (σ 0)) (M.pts (σ 1))) (h12 : dist (T.pts 1) (T.pts 2) = dist (M.pts (σ 1)) (M.pts (σ 2))) (h20 : dist (T.pts 2) (T.pts 0) = dist (M.pts (σ 2)) (M.pts (σ 0))) : T.Congruent M := by
 let U : Tri := { pts := M.pts ∘ σ, indep := M.indep.comp_embedding σ.toEmbedding }
 have hd : ∀ i j : Fin 3, dist (T.pts i) (T.pts j) = dist (U.pts i) (U.pts j) := by
  intro i j; fin_cases i <;> fin_cases j <;> simp only [U, Function.comp, dist_self]
  · exact h01
  · rw [dist_comm]; (conv_rhs => rw [dist_comm]); exact h20
  · rw [dist_comm]; (conv_rhs => rw [dist_comm]); exact h01
  · exact h12
  · exact h20
  · rw [dist_comm]; (conv_rhs => rw [dist_comm]); exact h12
 obtain ⟨f, τ, hf⟩ := Erdos634.SssCongruent.congruent_of_dist hd
 exact ⟨f, τ.trans σ, fun k => hf k⟩
private theorem dod9 (T:Tri) {a b c:Fin 3} (hab:a≠b) (hac:a≠c) (hbc:b≠c):
   dist (T.pts b) (T.pts c)=T.oppLen a:=by
 unfold Tri.oppLen
 fin_cases a<;>fin_cases b<;>fin_cases c <;>
   first | contradiction | rfl | exact dist_comm _ _
set_option maxHeartbeats 800000 in
theorem tqc9 {N:ℕ} (D:CD9 N) {α β γ a b c:ℝ} (hα:¬ ∃ r:ℚ,α=(r:ℝ)*Real.pi) (hrel:3*α+2*β=Real.pi) (hT:∃ σ:Equiv.Perm (Fin 3),D.model.angleAt (σ 0)=α∧D.model.angleAt (σ 1)=β∧D.model.angleAt (σ 2)=γ∧D.model.oppLen (σ 0)=a∧D.model.oppLen (σ 1)=b∧D.model.oppLen (σ 2)=c) {m k:ℤ} (hm:0 < m) (hmk:m < k) (hcop:IsCoprime m k) (ha:a=m*k) (hb:b=k^2 - m^2) (hc:c=k^2) (hA0:D.target.angleAt 0=2*α) (hA1:D.target.angleAt 1=β) (hA2:D.target.angleAt 2=α+β) (hN:(N:ℝ)=2*k^2 - m^2):False:=by
 obtain⟨hBC,hCA,hAB⟩:=triquad_sides D hrel hT hm hmk ha hb hc hA0 hA1 hA2 hN;obtain⟨σM,hM0,hM1,hM2,o0,o1,o2⟩:=hT;have hγ:γ=2*α+β:=by have e:=Equiv.sum_comp σM (fun j=>D.model.angleAt j);simp only[Fin.sum_univ_three] at e;rw[D.model.angleAt_sum,hM0,hM1,hM2] at e;linarith
 have hmR:(0:ℝ) < m:=by exact_mod_cast hm
 have hkR:(m:ℝ) < k:=by exact_mod_cast hmk
 have hkpos:(0:ℝ) < k:=lt_trans hmR hkR;have ha_pos:0 < a:=by rw[ha];positivity
 have hb_pos:0 < b:=by rw[hb];linarith[pow_lt_pow_left₀ hkR hmR.le two_ne_zero]
 have hc_pos:0 < c:=by rw[hc];positivity
 set kN:ℕ:=k.toNat;have hkN_eq:(kN:ℝ)=k:=by
   have:(kN:ℤ)=k:=Int.toNat_of_nonneg (by omega)
   exact_mod_cast this
 have hkN_pos:0 < kN:=by omega
 set A:=D.target.pts 0;set B:=D.target.pts 1;set C:=D.target.pts 2;set lam:ℝ:=(k*a)/(m*(b+c));have hlam_pos:0 < lam:=div_pos (mul_pos hkpos ha_pos) (mul_pos hmR (add_pos hb_pos hc_pos));set Dpt:Plane:=C+lam•(C - B);have hCD:dist C Dpt=k*a:=by
   rw[dist_comm,dist_eq_norm,show Dpt - C=lam•(C - B) by simp[Dpt],norm_smul,Real.norm_of_nonneg hlam_pos.le,←dist_eq_norm,dist_comm C B,hBC]
   simp only[lam];field_simp
 have hBD:dist B Dpt=m*(b+2*c):=by
   have hsub:Dpt - B=(1+lam)•(C - B):=by simp only[Dpt];module
   have hmbc:(m:ℝ)*(b+c)≠0:=(mul_pos hmR (add_pos hb_pos hc_pos)).ne';rw[dist_comm,dist_eq_norm,hsub,norm_smul,Real.norm_of_nonneg (by linarith),←dist_eq_norm,dist_comm C B,hBC]
   simp only[lam];rw[one_add_div hmbc,div_mul_cancel₀ _ hmbc,ha,hb,hc];ring
 have hACD:EuclideanGeometry.angle A C Dpt=γ:=by
   have h1:EuclideanGeometry.angle A C B=α+β:=by
     have:=hA2;unfold Tri.angleAt cornerAngle at this
     simpa[A,B,C,show (2:Fin 3)+1=0 from rfl,show (2:Fin 3)+2=1 from rfl] using this
   have hDsub:Dpt -ᵥ C=(-lam)•(B -ᵥ C):=by simp only[vsub_eq_sub,Dpt];module
   have hpi:=EuclideanGeometry.angle_add_angle_eq_pi_of_angle_eq_pi A (p₂:=Dpt) (p₃:=C) (p₄:=B) (by unfold EuclideanGeometry.angle;rw[hDsub,InnerProductGeometry.angle_smul_left_of_neg _ _ (by linarith),InnerProductGeometry.angle_neg_left,vsub_eq_sub,InnerProductGeometry.angle_self (sub_ne_zero.mpr (D.target.indep.injective.ne (by decide)))];ring)
   rw[h1] at hpi;linarith
 have hAD:dist A Dpt=k*c:=by
   have lc1:=EuclideanGeometry.law_cos A C Dpt;have lc2:=EuclideanGeometry.law_cos (D.model.pts (σM 0)) (D.model.pts (σM 2)) (D.model.pts (σM 1));have hMγ:EuclideanGeometry.angle (D.model.pts (σM 0)) (D.model.pts (σM 2)) (D.model.pts (σM 1))=γ:=by
     have h01:σM 0≠σM 1:=σM.injective.ne (by decide)
     have h02:σM 0≠σM 2:=σM.injective.ne (by decide)
     have h12:σM 1≠σM 2:=σM.injective.ne (by decide)
     have hcase:(σM 0=σM 2+1∧σM 1=σM 2+2)∨(σM 0=σM 2+2∧σM 1=σM 2+1):=by
       have a1:(σM 0).val≠(σM 1).val:=fun e=>h01 (Fin.ext e);have a2:(σM 0).val≠(σM 2).val:=fun e=>h02 (Fin.ext e);have a3:(σM 1).val≠(σM 2).val:=fun e=>h12 (Fin.ext e);have h:σM 0=σM 2+1∧σM 1=σM 2+2∨σM 0=σM 2+2∧σM 1=σM 2+1:=by
         generalize σM 2=z at h02 h12;fin_cases z <;>
           (have u0:=(show σM 0=0∨σM 0=1∨σM 0=2 by generalize σM 0=w;fin_cases w<;>simp);
            have u1:=(show σM 1=0∨σM 1=1∨σM 1=2 by generalize σM 1=w;fin_cases w<;>simp);
            rcases u0 with e0 | e0 | e0<;>rcases u1 with e1 | e1 | e1<;>simp_all)
       exact h
     rw[←hM2];unfold Tri.angleAt cornerAngle;rcases hcase with ⟨e0,e1⟩ | ⟨e0,e1⟩
     · rw[e0,e1]
     · rw[e0,e1,EuclideanGeometry.angle_comm]
   have hd_a:dist (D.model.pts (σM 1)) (D.model.pts (σM 2))=a:=by rw[←o0];exact dod9 D.model (σM.injective.ne (by decide)) (σM.injective.ne (by decide)) (σM.injective.ne (by decide))
   have hd_b:dist (D.model.pts (σM 0)) (D.model.pts (σM 2))=b:=by rw[←o1];exact dod9 D.model (σM.injective.ne (by decide)) (σM.injective.ne (by decide)) (σM.injective.ne (by decide))
   have hd_c:dist (D.model.pts (σM 0)) (D.model.pts (σM 1))=c:=by rw[←o2];exact dod9 D.model (σM.injective.ne (by decide)) (σM.injective.ne (by decide)) (σM.injective.ne (by decide))
   rw[hMγ,hd_a,hd_b,hd_c] at lc2;rw[hACD,dist_comm A C,hCA,dist_comm Dpt C,hCD] at lc1;have hsq:dist A Dpt^2=(k*c)^2:=by linear_combination lc1 - (k:ℝ)^2*lc2
   exact (sq_eq_sq₀ dist_nonneg (mul_nonneg hkpos.le hc_pos.le)).mp hsq
 set e1:Plane:=((kN:ℝ)⁻¹)•(Dpt - C);set e2:Plane:=((kN:ℝ)⁻¹)•(A - C);have he1_norm:‖e1‖=a:=by rw[norm_smul,norm_inv,Real.norm_of_nonneg (Nat.cast_nonneg kN),←dist_eq_norm,dist_comm,hCD,hkN_eq];field_simp
 have he2_norm:‖e2‖=b:=by rw[norm_smul,norm_inv,Real.norm_of_nonneg (Nat.cast_nonneg kN),←dist_eq_norm,dist_comm,hCA,hkN_eq];field_simp
 have he12_norm:‖e1 - e2‖=c:=by
   have hsub:e1 - e2=((kN:ℝ)⁻¹)•(Dpt - A):=by simp only[e1,e2];module
   rw[hsub,norm_smul,norm_inv,Real.norm_of_nonneg (Nat.cast_nonneg kN),←dist_eq_norm,dist_comm,hAD,hkN_eq];field_simp
 have hcr_pos_ne:cross e1 e2≠0:=by
   have hcr_rel:cross (Dpt - C) (A - C)=lam*D.target.det:=by
     have h1:Dpt - C=lam•(C - B):=by simp[Dpt]
     rw[h1];unfold cross Tri.det;simp only[A,B,C,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul];ring
   have hcr_e:cross e1 e2=(kN:ℝ)⁻¹^2*cross (Dpt - C) (A - C):=by unfold cross;simp only[e1,e2,PiLp.smul_apply,smul_eq_mul];ring
   rw[hcr_e,hcr_rel];have hk2:(kN:ℝ)⁻¹^2≠0:=by positivity
   exact mul_ne_zero hk2 (mul_ne_zero hlam_pos.ne' D.target.det_ne_zero)
 let φ:ℝ×ℝ→ Plane:=fun p=>C+p.1•e1+p.2•e2
 have hφ_inj:Function.Injective φ:=by
   intro p q hpq;have h0:(p.1 - q.1)•e1+(p.2 - q.2)•e2=0:=by have:φ p - φ q=0:=sub_eq_zero.mpr hpq;simp only[φ] at this;convert this using 1;module
   have h1:(p.2 - q.2)*cross e1 e2=0:=by have:=congrArg (cross e1) h0;unfold cross at this ⊢;simp only[PiLp.add_apply,PiLp.smul_apply,PiLp.zero_apply,smul_eq_mul] at this;linear_combination this
   have h2:(p.1 - q.1)*cross e1 e2=0:=by have:=congrArg (fun w=>cross w e2) h0;unfold cross at this ⊢;simp only[PiLp.add_apply,PiLp.smul_apply,PiLp.zero_apply,smul_eq_mul] at this;linear_combination this
   exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hcr_pos_ne))
                  (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hcr_pos_ne))
 let hφ_homeo:Homeomorph (ℝ×ℝ) Plane:=by
   have hden:e1 0*e2 1 - e1 1*e2 0≠0:=hcr_pos_ne
   let Lin:(ℝ×ℝ) →ₗ[ℝ] Plane:={
     toFun:=fun p=>p.1•e1+p.2•e2,
     map_add' := fun p q=>by simp[add_smul];abel,
     map_smul' := fun r p=>by simp[smul_add,smul_smul]
   }
   let invL:Plane →ₗ[ℝ] (ℝ×ℝ):={
     toFun:=fun w=>((cross w e2)/cross e1 e2,(cross e1 w)/cross e1 e2),
     map_add' := fun u v=>by ext<;>(simp only[Prod.fst_add,Prod.snd_add];unfold cross;simp only[PiLp.add_apply];field_simp[hden];ring),
     map_smul' := fun r u=>by ext<;>(simp only[Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply];rw[←mul_div_assoc];congr 1;unfold cross;simp only[PiLp.smul_apply,smul_eq_mul];ring)
   }
   have hLI:Function.LeftInverse invL Lin:=fun p=>by
     ext
     · simp only[invL,Lin,LinearMap.coe_mk,AddHom.coe_mk];unfold cross;simp only[PiLp.add_apply,PiLp.smul_apply,smul_eq_mul];rw[div_eq_iff hden];ring
     · simp only[invL,Lin,LinearMap.coe_mk,AddHom.coe_mk];unfold cross;simp only[PiLp.add_apply,PiLp.smul_apply,smul_eq_mul];rw[div_eq_iff hden];ring
   have hRI:Function.RightInverse invL Lin:=fun w=>by
     have h0:Lin (invL w) 0=w 0:=by simp only[invL,Lin,LinearMap.coe_mk,AddHom.coe_mk,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul];unfold cross;rw[div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,div_eq_iff hden];ring
     have h1:Lin (invL w) 1=w 1:=by simp only[invL,Lin,LinearMap.coe_mk,AddHom.coe_mk,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul];unfold cross;rw[div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,div_eq_iff hden];ring
     ext k;fin_cases k;exact h0;exact h1
   let Leq:(ℝ×ℝ) ≃L[ℝ] Plane:=(LinearEquiv.ofLinear Lin invL (LinearMap.ext hRI) (LinearMap.ext hLI)).toContinuousLinearEquiv
   exact Leq.toHomeomorph.trans (Homeomorph.addLeft C)
 have hφ_eq_homeo:∀ p,hφ_homeo p=φ p:=fun p=>by simp[hφ_homeo,φ];abel
 have hindep_grid:∀(p0 p1 p2:ℝ×ℝ),(p1.1 - p0.1)*(p2.2 - p0.2) - (p2.1 - p0.1)*(p1.2 - p0.2)≠0→ AffineIndependent ℝ ![φ p0,φ p1,φ p2]:=by
   intro p0 p1 p2 hdet;rw[affineIndependent_iff_linearIndependent_vsub ℝ _ (0:Fin 3)];rw[Fintype.linearIndependent_iff];intro g hg i;have hsum:(g ⟨1,by decide⟩•(φ p1 - φ p0)+g ⟨2,by decide⟩•(φ p2 - φ p0))=0:=by
     have hfin:(Finset.univ:Finset {x:Fin 3 // x≠0})={⟨1,by decide⟩,⟨2,by decide⟩}:=by decide
     rw[hfin,Finset.sum_pair (by decide)] at hg
     simpa[vsub_eq_sub] using hg
   have h1:g ⟨1,by decide⟩*(p1.1 - p0.1)+g ⟨2,by decide⟩*(p2.1 - p0.1)=0:=by
     have:=congrArg (fun w=>cross w e2) hsum;unfold cross at this;simp only[φ,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,PiLp.zero_apply,smul_eq_mul] at this;have hfact:(g ⟨1,by decide⟩*(p1.1 - p0.1)+g ⟨2,by decide⟩*(p2.1 - p0.1))*cross e1 e2=0:=by unfold cross;linear_combination this
     exact (mul_eq_zero.mp hfact).resolve_right hcr_pos_ne
   have h2:g ⟨1,by decide⟩*(p1.2 - p0.2)+g ⟨2,by decide⟩*(p2.2 - p0.2)=0:=by
     have:=congrArg (cross e1) hsum;unfold cross at this;simp only[φ,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,PiLp.zero_apply,smul_eq_mul] at this;have hfact:(g ⟨1,by decide⟩*(p1.2 - p0.2)+g ⟨2,by decide⟩*(p2.2 - p0.2))*cross e1 e2=0:=by unfold cross;linear_combination this
     exact (mul_eq_zero.mp hfact).resolve_right hcr_pos_ne
   have hg1:g ⟨1,by decide⟩=0:=by
     have:g ⟨1,by decide⟩*((p1.1 - p0.1)*(p2.2 - p0.2) - (p2.1 - p0.1)*(p1.2 - p0.2))=0:=by linear_combination (p2.2 - p0.2)*h1 - (p2.1 - p0.1)*h2
     exact (mul_eq_zero.mp this).resolve_right hdet
   have hg2:g ⟨2,by decide⟩=0:=by
     have:g ⟨2,by decide⟩*((p1.1 - p0.1)*(p2.2 - p0.2) - (p2.1 - p0.1)*(p1.2 - p0.2))=0:=by linear_combination (p1.1 - p0.1)*h2 - (p1.2 - p0.2)*h1
     exact (mul_eq_zero.mp this).resolve_right hdet
   rcases i with ⟨v,hv⟩;fin_cases v
   · exact absurd rfl hv
   · exact hg1
   · exact hg2
 let gridTri:Fin kN×Fin kN→ Tri:=fun rs =>
   if rs.1.val+rs.2.val < kN then
     let r:ℝ:=rs.1.val;let s:ℝ:=rs.2.val
     ⟨![φ (r,s),φ (r+1,s),φ (r,s+1)],hindep_grid _ _ _ (by ring_nf;norm_num)⟩
   else
     let r' : ℝ:=(kN - 1 - rs.1.val:ℕ);let s' : ℝ:=(kN - 1 - rs.2.val:ℕ)
     ⟨![φ (r' + 1,s' + 1),φ (r', s' + 1),φ (r' + 1,s')],hindep_grid _ _ _ (by ring_nf;norm_num)⟩
 have hcar_up:∀(r s:ℝ) (h:AffineIndependent ℝ ![φ (r,s),φ (r+1,s),φ (r,s+1)]),(Tri.mk ![φ (r,s),φ (r+1,s),φ (r,s+1)] h).carrier =
       φ '' {p:ℝ×ℝ | r ≤ p.1∧s ≤ p.2∧p.1+p.2 ≤ r+s+1}:=by
   intro r s h;set T0:Tri:=⟨![φ (r,s),φ (r+1,s),φ (r,s+1)],h⟩;ext x;constructor
   · intro hx;rw[T0.carrier_eq_nonneg_coord] at hx;set w:=fun i=>T0.basis.coord i x;have hw:w 0+w 1+w 2=1:=by have hs:=T0.basis.sum_coord_apply_eq_one x;rw[Fin.sum_univ_three] at hs;exact hs
     have hcomb:w 0•φ (r,s)+w 1•φ (r+1,s)+w 2•φ (r,s+1)=x:=by have hc' := T0.basis.linear_combination_coord_eq_self x;rw[Fin.sum_univ_three] at hc';exact hc'
     have hxe:x=φ (r+w 1,s+w 2):=by
       rw[←hcomb];dsimp only[φ];have:w 0•(C+r•e1+s•e2)+w 1•(C+(r+1)•e1+s•e2)+w 2•(C+r•e1+(s+1)•e2) =
           (w 0+w 1+w 2)•C+((w 0+w 1+w 2)*r+w 1)•e1+((w 0+w 1+w 2)*s+w 2)•e2:=by module
       rw[this,hw,one_smul,one_mul,one_mul]
     refine⟨(r+w 1,s+w 2),⟨by linarith[hx 1],by linarith[hx 2],by linarith[hx 0]⟩,hxe.symm⟩
   · rintro⟨⟨px,py⟩,⟨h1,h2,h3⟩,rfl⟩
     exact mem_convexHull_of_exists_fintype ![r+s+1 - px - py,px - r,py - s] T0.pts
       (fun i=>by fin_cases i<;>simp<;>linarith)
       (by rw[Fin.sum_univ_three];change (r+s+1 - px - py)+(px - r)+(py - s)=1;ring)
       (fun i=>⟨i,rfl⟩)
       (by rw[Fin.sum_univ_three];change (r+s+1 - px - py)•φ (r,s)+(px - r)•φ (r+1,s)+(py - s)•φ (r,s+1)=φ (px,py);dsimp only[φ];module)
 have hcar_dn:∀(r s:ℝ) (h:AffineIndependent ℝ ![φ (r+1,s+1),φ (r,s+1),φ (r+1,s)]),(Tri.mk ![φ (r+1,s+1),φ (r,s+1),φ (r+1,s)] h).carrier =
       φ '' {p:ℝ×ℝ | p.1 ≤ r+1∧p.2 ≤ s+1∧r+s+1 ≤ p.1+p.2}:=by
   intro r s h;set T0:Tri:=⟨![φ (r+1,s+1),φ (r,s+1),φ (r+1,s)],h⟩;ext x;constructor
   · intro hx;rw[T0.carrier_eq_nonneg_coord] at hx;set w:=fun i=>T0.basis.coord i x;have hw:w 0+w 1+w 2=1:=by have hs:=T0.basis.sum_coord_apply_eq_one x;rw[Fin.sum_univ_three] at hs;exact hs
     have hcomb:w 0•φ (r+1,s+1)+w 1•φ (r,s+1)+w 2•φ (r+1,s)=x:=by have hc' := T0.basis.linear_combination_coord_eq_self x;rw[Fin.sum_univ_three] at hc';exact hc'
     have hxe:x=φ (r+1 - w 1,s+1 - w 2):=by
       rw[←hcomb];dsimp only[φ];have:w 0•(C+(r+1)•e1+(s+1)•e2)+w 1•(C+r•e1+(s+1)•e2)+w 2•(C+(r+1)•e1+s•e2) =
           (w 0+w 1+w 2)•C+((w 0+w 1+w 2)*(r+1) - w 1)•e1+((w 0+w 1+w 2)*(s+1) - w 2)•e2:=by module
       rw[this,hw,one_smul,one_mul,one_mul]
     refine⟨(r+1 - w 1,s+1 - w 2),⟨by linarith[hx 1],by linarith[hx 2],by linarith[hx 0]⟩,hxe.symm⟩
   · rintro⟨⟨px,py⟩,⟨h1,h2,h3⟩,rfl⟩
     exact mem_convexHull_of_exists_fintype ![px+py - (r+s+1),r+1 - px,s+1 - py] T0.pts
       (fun i=>by fin_cases i<;>simp<;>linarith)
       (by rw[Fin.sum_univ_three];change (px+py - (r+s+1))+(r+1 - px)+(s+1 - py)=1;ring)
       (fun i=>⟨i,rfl⟩)
       (by rw[Fin.sum_univ_three];change (px+py - (r+s+1))•φ (r+1,s+1)+(r+1 - px)•φ (r,s+1)+(s+1 - py)•φ (r+1,s)=φ (px,py);dsimp only[φ];module)
 have hint_sub_up:∀(r s:ℝ) (h:AffineIndependent ℝ ![φ (r,s),φ (r+1,s),φ (r,s+1)]),interior (Tri.mk ![φ (r,s),φ (r+1,s),φ (r,s+1)] h).carrier ⊆
       φ '' {p:ℝ×ℝ | r < p.1∧s < p.2∧p.1+p.2 < r+s+1}:=by
   intro r s h x hx;rw[hcar_up,show φ '' _ = hφ_homeo '' _ by congr 1;funext p;exact (hφ_eq_homeo p).symm,←hφ_homeo.image_interior] at hx
   obtain⟨⟨px,py⟩,hp,rfl⟩:=hx;refine⟨(px,py),?_,(hφ_eq_homeo _).symm⟩
   rw[mem_interior_iff_mem_nhds,Metric.mem_nhds_iff] at hp;obtain⟨ε,hε,hball⟩:=hp;have h1:(px - ε/2,py)∈Metric.ball (px,py) ε:=by rw[Metric.mem_ball,Prod.dist_eq,dist_self,max_eq_left dist_nonneg,Real.dist_eq,show px - ε/2 - px=-(ε/2) by ring,abs_neg,abs_of_pos (by linarith)];linarith
   have h2:(px,py - ε/2)∈Metric.ball (px,py) ε:=by rw[Metric.mem_ball,Prod.dist_eq,dist_self,max_eq_right dist_nonneg,Real.dist_eq,show py - ε/2 - py=-(ε/2) by ring,abs_neg,abs_of_pos (by linarith)];linarith
   have h3:(px+ε/2,py+ε/2)∈Metric.ball (px,py) ε:=by rw[Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,show px+ε/2 - px=ε/2 by ring,show py+ε/2 - py=ε/2 by ring,abs_of_pos (by linarith),max_self];linarith
   exact⟨by linarith[(hball h1).1],by linarith[(hball h2).2.1],by linarith[(hball h3).2.2]⟩
 have hint_sub_dn:∀(r s:ℝ) (h:AffineIndependent ℝ ![φ (r+1,s+1),φ (r,s+1),φ (r+1,s)]),interior (Tri.mk ![φ (r+1,s+1),φ (r,s+1),φ (r+1,s)] h).carrier ⊆
       φ '' {p:ℝ×ℝ | p.1 < r+1∧p.2 < s+1∧r+s+1 < p.1+p.2}:=by
   intro r s h x hx;rw[hcar_dn,show φ '' _ = hφ_homeo '' _ by congr 1;funext p;exact (hφ_eq_homeo p).symm,←hφ_homeo.image_interior] at hx
   obtain⟨⟨px,py⟩,hp,rfl⟩:=hx;refine⟨(px,py),?_,(hφ_eq_homeo _).symm⟩
   rw[mem_interior_iff_mem_nhds,Metric.mem_nhds_iff] at hp;obtain⟨ε,hε,hball⟩:=hp;have h1:(px+ε/2,py)∈Metric.ball (px,py) ε:=by rw[Metric.mem_ball,Prod.dist_eq,dist_self,max_eq_left dist_nonneg,Real.dist_eq,show px+ε/2 - px=ε/2 by ring,abs_of_pos (by linarith)];linarith
   have h2:(px,py+ε/2)∈Metric.ball (px,py) ε:=by rw[Metric.mem_ball,Prod.dist_eq,dist_self,max_eq_right dist_nonneg,Real.dist_eq,show py+ε/2 - py=ε/2 by ring,abs_of_pos (by linarith)];linarith
   have h3:(px - ε/2,py - ε/2)∈Metric.ball (px,py) ε:=by rw[Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,show px - ε/2 - px=-(ε/2) by ring,show py - ε/2 - py=-(ε/2) by ring,abs_neg,abs_of_pos (by linarith),max_self];linarith
   exact⟨by linarith[(hball h1).1],by linarith[(hball h2).2.1],by linarith[(hball h3).2.2]⟩
 have hCD_eq:φ (kN,0)=Dpt:=by simp only[φ,e1,zero_smul,add_zero,smul_smul];rw[mul_inv_cancel₀ (by exact_mod_cast hkN_pos.ne'),one_smul];abel
 have hCA_eq:φ (0,kN)=A:=by simp only[φ,e2,zero_smul,add_zero,smul_smul];rw[mul_inv_cancel₀ (by exact_mod_cast hkN_pos.ne'),one_smul];abel
 have hC0_eq:φ (0,0)=C:=by simp[φ]
 let triACD:Tri:=⟨![C,Dpt,A],by
   rw[←hC0_eq,←hCD_eq,←hCA_eq];exact hindep_grid (0,0) (kN,0) (0,kN) (by ring_nf;positivity)⟩
 have hcar_ACD:triACD.carrier=φ '' {p:ℝ×ℝ | 0 ≤ p.1∧0 ≤ p.2∧p.1+p.2 ≤ kN}:=by
   ext x;constructor
   · intro hx;rw[triACD.carrier_eq_nonneg_coord] at hx;set w:=fun i=>triACD.basis.coord i x;have hw:w 0+w 1+w 2=1:=by have hs:=triACD.basis.sum_coord_apply_eq_one x;rw[Fin.sum_univ_three] at hs;exact hs
     have hcomb:w 0•C+w 1•Dpt+w 2•A=x:=by have hc' := triACD.basis.linear_combination_coord_eq_self x;rw[Fin.sum_univ_three] at hc';exact hc'
     have hxe:x=φ (w 1*kN,w 2*kN):=by
       rw[←hcomb,←hC0_eq,←hCD_eq,←hCA_eq];dsimp only[φ];have:w 0•(C+(0:ℝ)•e1+(0:ℝ)•e2)+w 1•(C+(kN:ℝ)•e1+(0:ℝ)•e2)+w 2•(C+(0:ℝ)•e1+(kN:ℝ)•e2) =
           (w 0+w 1+w 2)•C+(w 1*kN)•e1+(w 2*kN)•e2:=by module
       rw[this,hw,one_smul]
     refine⟨(w 1*kN,w 2*kN),⟨mul_nonneg (hx 1) (Nat.cast_nonneg _),mul_nonneg (hx 2) (Nat.cast_nonneg _),?_⟩,hxe.symm⟩
     have hle1:w 1+w 2 ≤ 1:=by linarith[hx 0]
     rw[show w 1*(kN:ℝ)+w 2*(kN:ℝ)=(w 1+w 2)*kN by ring]
     exact mul_le_of_le_one_left (Nat.cast_nonneg _) hle1
   · rintro⟨⟨px,py⟩,⟨h1,h2,h3⟩,rfl⟩
     have hkR' : (0:ℝ) < kN:=by exact_mod_cast hkN_pos
     refine mem_convexHull_of_exists_fintype ![1 - px/kN - py/kN,px/kN,py/kN] triACD.pts
       (fun i=>by
         fin_cases i
         · change 0 ≤ 1 - px/kN - py/kN;rw[show 1 - px/kN - py/kN=(kN - (px+py))/kN by field_simp;ring]
           exact div_nonneg (by linarith) hkR'.le
         · change 0 ≤ px/kN;exact div_nonneg h1 hkR'.le
         · change 0 ≤ py/kN;exact div_nonneg h2 hkR'.le)
       (by rw[Fin.sum_univ_three];change (1 - px/kN - py/kN)+(px/kN)+(py/kN)=1;ring)
       (fun i=>⟨i,rfl⟩) ?_
     rw[Fin.sum_univ_three];change (1 - px/kN - py/kN)•C+(px/kN)•Dpt+(py/kN)•A=φ (px,py);rw[←hC0_eq,←hCD_eq,←hCA_eq];dsimp only[φ];have h1' : (px/kN)•((kN:ℝ)•e1)=px•e1:=by rw[smul_smul,div_mul_cancel₀ _ hkR'.ne']
     have h2' : (py/kN)•((kN:ℝ)•e2)=py•e2:=by rw[smul_smul,div_mul_cancel₀ _ hkR'.ne']
     have:(1 - px/kN - py/kN)•(C+(0:ℝ)•e1+(0:ℝ)•e2)+(px/kN)•(C+(kN:ℝ)•e1+(0:ℝ)•e2)+(py/kN)•(C+(0:ℝ)•e1+(kN:ℝ)•e2) =
         C+(px/kN)•((kN:ℝ)•e1)+(py/kN)•((kN:ℝ)•e2):=by module
     rw[this,h1', h2']
 have hgrid_covers:(⋃ rs:Fin kN×Fin kN,(gridTri rs).carrier)=triACD.carrier:=by
   ext x;rw[Set.mem_iUnion,hcar_ACD];constructor
   · rintro⟨rs,hx⟩
     by_cases hlt:rs.1.val+rs.2.val < kN
     · simp only[gridTri,if_pos hlt] at hx;rw[hcar_up] at hx;obtain⟨⟨px,py⟩,⟨h1,h2,h3⟩,rfl⟩:=hx;exact⟨(px,py),⟨by linarith[Nat.cast_nonneg (α:=ℝ) rs.1.val],by linarith[Nat.cast_nonneg (α:=ℝ) rs.2.val],by have:((rs.1.val+rs.2.val+1:ℕ):ℝ) ≤ kN:=(by exact_mod_cast hlt);push_cast at this;linarith⟩,rfl⟩
     · simp only[gridTri,if_neg hlt] at hx;rw[hcar_dn] at hx;obtain⟨⟨px,py⟩,⟨h1,h2,h3⟩,rfl⟩:=hx;have hr1:kN - 1 - rs.1.val+1 ≤ kN:=by omega
       have hs1:kN - 1 - rs.2.val+1 ≤ kN:=by omega
       have hrs:kN - 1 - rs.1.val+(kN - 1 - rs.2.val)+1 < kN:=by omega
       have hpx0:0 ≤ px:=by
         have:((kN - 1 - rs.1.val:ℕ):ℝ) ≤ px:=by linarith
         linarith[Nat.cast_nonneg (α:=ℝ) (kN - 1 - rs.1.val)]
       have hpy0:0 ≤ py:=by
         have:((kN - 1 - rs.2.val:ℕ):ℝ) ≤ py:=by linarith
         linarith[Nat.cast_nonneg (α:=ℝ) (kN - 1 - rs.2.val)]
       have hsumle:px+py ≤ kN:=by
         have h1' : (((kN - 1 - rs.1.val)+(kN - 1 - rs.2.val)+2:ℕ):ℝ) ≤ kN:=by exact_mod_cast hrs
         push_cast at h1';linarith
       exact⟨(px,py),⟨hpx0,hpy0,hsumle⟩,rfl⟩
   · rintro⟨⟨px,py⟩,⟨hpx0,hpy0,hsumle⟩,rfl⟩
     rcases hsumle.eq_or_lt with hsum_eq | hsum_lt
     ·
       by_cases hpxk:px=kN
       · refine⟨(⟨kN - 1,by omega⟩,⟨0,hkN_pos⟩),?_⟩
         have hlt:kN - 1+0 < kN:=by omega
         simp only[gridTri,if_pos hlt];rw[hcar_up];refine⟨(px,py),⟨?_,by push_cast;exact hpy0,?_⟩,rfl⟩
         · rw[Nat.cast_sub hkN_pos];push_cast;linarith
         · rw[Nat.cast_sub hkN_pos];push_cast;linarith
       · set u:=Nat.floor px
         have hu_lt:u < kN:=by
           by_contra hge;push Not at hge
           have:(kN:ℝ) ≤ px:=le_trans (by exact_mod_cast hge) (Nat.floor_le hpx0)
           exact hpxk (le_antisymm (by linarith) this)
         have hpx_ge:(u:ℝ) ≤ px:=Nat.floor_le hpx0;have hpx_lt:px < (u:ℝ)+1:=Nat.lt_floor_add_one px;set v:=kN - 1 - u;have hlt:u+v < kN:=by omega
         refine⟨(⟨u,hu_lt⟩,⟨v,by omega⟩),?_⟩
         simp only[gridTri,if_pos hlt];rw[hcar_up];refine⟨(px,py),⟨hpx_ge,?_,?_⟩,rfl⟩
         · have hv_eq:(v:ℝ)=(kN:ℝ) - 1 - u:=by
             have:u+1 ≤ kN:=by omega
             have h1:(v:ℝ)=((kN - (u+1):ℕ):ℝ):=by congr 1;omega
             rw[h1,Nat.cast_sub this];push_cast;ring
           linarith
         · have huv:(u:ℝ)+(v:ℝ)+1=kN:=by
             have:u+v+1=kN:=by omega
             exact_mod_cast this
           linarith
     ·
       set u:=Nat.floor px;set v:=Nat.floor py;have hu_le:(u:ℝ) ≤ px:=Nat.floor_le hpx0;have hv_le:(v:ℝ) ≤ py:=Nat.floor_le hpy0;have hu_lt:px < (u:ℝ)+1:=Nat.lt_floor_add_one px;have hv_lt:py < (v:ℝ)+1:=Nat.lt_floor_add_one py;have huv_lt:u+v < kN:=by
         have:((u+v:ℕ):ℝ) < kN:=by push_cast;linarith
         exact_mod_cast this
       by_cases hfrac:px+py ≤ (u:ℝ)+v+1
       · refine⟨(⟨u,by omega⟩,⟨v,by omega⟩),?_⟩
         simp only[gridTri,if_pos huv_lt];rw[hcar_up];exact⟨(px,py),⟨hu_le,hv_le,hfrac⟩,rfl⟩
       · push Not at hfrac
         have huv1_lt:u+v+1 < kN:=by
           have:((u+v+1:ℕ):ℝ) < kN:=by push_cast;linarith
           exact_mod_cast this
         have hr_lt:kN - 1 - u < kN:=by omega
         have hs_lt:kN - 1 - v < kN:=by omega
         have hge:¬ ((kN - 1 - u)+(kN - 1 - v) < kN):=by omega
         refine⟨(⟨kN - 1 - u,hr_lt⟩,⟨kN - 1 - v,hs_lt⟩),?_⟩
         simp only[gridTri,if_neg hge];rw[hcar_dn];have eu:kN - 1 - (kN - 1 - u)=u:=by omega
         have ev:kN - 1 - (kN - 1 - v)=v:=by omega
         rw[eu,ev];exact⟨(px,py),⟨hu_lt.le,hv_lt.le,hfrac.le⟩,rfl⟩
 have hgrid_disj:Pairwise (fun rs1 rs2:Fin kN×Fin kN =>
     Disjoint (interior (gridTri rs1).carrier) (interior (gridTri rs2).carrier)):=by
   have hnat:∀(u v:ℕ) (x:ℝ),(u:ℝ) < x→ x < u+1→(v:ℝ) < x→ x < v+1→ u=v:=by
     intro u v x h1 h2 h3 h4;have n1:u < v+1:=by exact_mod_cast (by linarith:(u:ℝ) < (v:ℝ)+1)
     have n2:v < u+1:=by exact_mod_cast (by linarith:(v:ℝ) < (u:ℝ)+1)
     omega
   intro rs1 rs2 hne;rw[Set.disjoint_left];intro x hx1 hx2
   by_cases h1:rs1.1.val+rs1.2.val < kN<;>by_cases h2:rs2.1.val+rs2.2.val < kN
   · simp only[gridTri,if_pos h1] at hx1;simp only[gridTri,if_pos h2] at hx2;obtain⟨p1,⟨a1,b1,c1⟩,hp1⟩:=hint_sub_up _ _ _ hx1;obtain⟨p2,⟨a2,b2,c2⟩,hp2⟩:=hint_sub_up _ _ _ hx2;have hp:p1=p2:=hφ_inj (hp1.trans hp2.symm);subst hp;exact hne (Prod.ext (Fin.ext (hnat _ _ p1.1 a1 (by linarith) a2 (by linarith)))
       (Fin.ext (hnat _ _ p1.2 b1 (by linarith) b2 (by linarith))))
   · simp only[gridTri,if_pos h1] at hx1;simp only[gridTri,if_neg h2] at hx2;obtain⟨p1,⟨a1,b1,c1⟩,hp1⟩:=hint_sub_up _ _ _ hx1;obtain⟨p2,⟨a2,b2,c2⟩,hp2⟩:=hint_sub_dn _ _ _ hx2;have hp:p1=p2:=hφ_inj (hp1.trans hp2.symm);subst hp;have er:=hnat _ _ p1.1 a1 (by linarith) (by linarith) a2
     have es:=hnat _ _ p1.2 b1 (by linarith) (by linarith) b2
     rw[←er,←es] at c2;linarith
   · simp only[gridTri,if_neg h1] at hx1;simp only[gridTri,if_pos h2] at hx2;obtain⟨p1,⟨a1,b1,c1⟩,hp1⟩:=hint_sub_dn _ _ _ hx1;obtain⟨p2,⟨a2,b2,c2⟩,hp2⟩:=hint_sub_up _ _ _ hx2;have hp:p1=p2:=hφ_inj (hp1.trans hp2.symm);subst hp;have er:=hnat _ _ p1.1 (by linarith) a1 a2 (by linarith)
     have es:=hnat _ _ p1.2 (by linarith) b1 b2 (by linarith)
     rw[er,es] at c1;linarith
   · simp only[gridTri,if_neg h1] at hx1;simp only[gridTri,if_neg h2] at hx2;obtain⟨p1,⟨a1,b1,c1⟩,hp1⟩:=hint_sub_dn _ _ _ hx1;obtain⟨p2,⟨a2,b2,c2⟩,hp2⟩:=hint_sub_dn _ _ _ hx2;have hp:p1=p2:=hφ_inj (hp1.trans hp2.symm);subst hp;have er:=hnat _ _ p1.1 (by linarith) a1 (by linarith) a2
     have es:=hnat _ _ p1.2 (by linarith) b1 (by linarith) b2
     exact hne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
 have hgrid_cong:∀ rs:Fin kN×Fin kN,(gridTri rs).Congruent D.model:=by
   intro rs;have hM_a:dist (D.model.pts (σM 2)) (D.model.pts (σM 1))=a:=by rw[←o0];exact dod9 D.model (σM.injective.ne (by decide)) (σM.injective.ne (by decide)) (σM.injective.ne (by decide))
   have hM_c:dist (D.model.pts (σM 1)) (D.model.pts (σM 0))=c:=by rw[←o2];exact dod9 D.model (σM.injective.ne (by decide)) (σM.injective.ne (by decide)) (σM.injective.ne (by decide))
   have hM_b:dist (D.model.pts (σM 0)) (D.model.pts (σM 2))=b:=by rw[←o1];exact dod9 D.model (σM.injective.ne (by decide)) (σM.injective.ne (by decide)) (σM.injective.ne (by decide))
   let τ:Equiv.Perm (Fin 3):=(Equiv.swap (0:Fin 3) 2).trans σM
   have hτ0:τ 0=σM 2:=by simp[τ]
   have hτ1:τ 1=σM 1:=by simp[τ,Equiv.swap_apply_of_ne_of_ne]
   have hτ2:τ 2=σM 0:=by simp[τ]
   by_cases hlt:rs.1.val+rs.2.val < kN
   · simp only[gridTri,if_pos hlt];refine tcd9 τ ?_ ?_ ?_
     · rw[hτ0,hτ1,hM_a];change dist (φ (rs.1.val,rs.2.val)) (φ ((rs.1.val:ℝ)+1,rs.2.val))=a;dsimp only[φ];rw[dist_comm,dist_eq_norm,show (C+((rs.1.val:ℝ)+1)•e1+(rs.2.val:ℝ)•e2) -
           (C+(rs.1.val:ℝ)•e1+(rs.2.val:ℝ)•e2)=e1 by module,he1_norm]
     · rw[hτ1,hτ2,hM_c];change dist (φ ((rs.1.val:ℝ)+1,rs.2.val)) (φ (rs.1.val,(rs.2.val:ℝ)+1))=c;dsimp only[φ];rw[dist_eq_norm,show (C+((rs.1.val:ℝ)+1)•e1+(rs.2.val:ℝ)•e2) -
           (C+(rs.1.val:ℝ)•e1+((rs.2.val:ℝ)+1)•e2)=e1 - e2 by module,he12_norm]
     · rw[hτ2,hτ0,hM_b];change dist (φ (rs.1.val,(rs.2.val:ℝ)+1)) (φ (rs.1.val,rs.2.val))=b;dsimp only[φ];rw[dist_eq_norm,show (C+(rs.1.val:ℝ)•e1+((rs.2.val:ℝ)+1)•e2) -
           (C+(rs.1.val:ℝ)•e1+(rs.2.val:ℝ)•e2)=e2 by module,he2_norm]
   · simp only[gridTri,if_neg hlt];refine tcd9 τ ?_ ?_ ?_
     · rw[hτ0,hτ1,hM_a];change dist (φ (((kN - 1 - rs.1.val:ℕ):ℝ)+1,((kN - 1 - rs.2.val:ℕ):ℝ)+1))
           (φ ((kN - 1 - rs.1.val:ℕ),((kN - 1 - rs.2.val:ℕ):ℝ)+1))=a;dsimp only[φ]
       rw[dist_eq_norm,show (C+(((kN - 1 - rs.1.val:ℕ):ℝ)+1)•e1+(((kN - 1 - rs.2.val:ℕ):ℝ)+1)•e2) -
           (C+((kN - 1 - rs.1.val:ℕ):ℝ)•e1+(((kN - 1 - rs.2.val:ℕ):ℝ)+1)•e2)=e1 by module,he1_norm]
     · rw[hτ1,hτ2,hM_c];change dist (φ ((kN - 1 - rs.1.val:ℕ),((kN - 1 - rs.2.val:ℕ):ℝ)+1))
           (φ (((kN - 1 - rs.1.val:ℕ):ℝ)+1,(kN - 1 - rs.2.val:ℕ)))=c;dsimp only[φ]
       rw[dist_comm,dist_eq_norm,show (C+(((kN - 1 - rs.1.val:ℕ):ℝ)+1)•e1+((kN - 1 - rs.2.val:ℕ):ℝ)•e2) -
           (C+((kN - 1 - rs.1.val:ℕ):ℝ)•e1+(((kN - 1 - rs.2.val:ℕ):ℝ)+1)•e2)=e1 - e2 by module,he12_norm]
     · rw[hτ2,hτ0,hM_b];change dist (φ (((kN - 1 - rs.1.val:ℕ):ℝ)+1,(kN - 1 - rs.2.val:ℕ)))
           (φ (((kN - 1 - rs.1.val:ℕ):ℝ)+1,((kN - 1 - rs.2.val:ℕ):ℝ)+1))=b;dsimp only[φ]
       rw[dist_comm,dist_eq_norm,show (C+(((kN - 1 - rs.1.val:ℕ):ℝ)+1)•e1+(((kN - 1 - rs.2.val:ℕ):ℝ)+1)•e2) -
           (C+(((kN - 1 - rs.1.val:ℕ):ℝ)+1)•e1+((kN - 1 - rs.2.val:ℕ):ℝ)•e2)=e2 by module,he2_norm]
 have hBAD_indep:AffineIndependent ℝ ![B,A,Dpt]:=by
   have hdet_ne:cross (A - B) (Dpt - B)≠0:=by
     have h1:Dpt - B=(1+lam)•(C - B):=by simp only[Dpt];module
     rw[h1];unfold cross;simp only[PiLp.smul_apply,smul_eq_mul];have:(A - B) 0*((1+lam)*(C - B) 1) - (A - B) 1*((1+lam)*(C - B) 0) =
         -(1+lam)*D.target.det:=by unfold Tri.det;simp only[A,B,C,PiLp.sub_apply];ring
     rw[this];exact mul_ne_zero (by linarith) D.target.det_ne_zero
   rw[affineIndependent_iff_linearIndependent_vsub ℝ _ (0:Fin 3),Fintype.linearIndependent_iff];intro g hg i;have hsum:g ⟨1,by decide⟩•(A - B)+g ⟨2,by decide⟩•(Dpt - B)=0:=by
     have hfin:(Finset.univ:Finset {x:Fin 3 // x≠0})={⟨1,by decide⟩,⟨2,by decide⟩}:=by decide
     rw[hfin,Finset.sum_pair (by decide)] at hg;simpa[vsub_eq_sub] using hg
   have hg1:g ⟨1,by decide⟩=0:=by
     have:=congrArg (fun w=>cross w (Dpt - B)) hsum;unfold cross at this;simp only[PiLp.add_apply,PiLp.smul_apply,PiLp.zero_apply,smul_eq_mul] at this;have h:g ⟨1,by decide⟩*cross (A - B) (Dpt - B)=0:=by unfold cross;linear_combination this
     exact (mul_eq_zero.mp h).resolve_right hdet_ne
   have hg2:g ⟨2,by decide⟩=0:=by
     have:=congrArg (cross (A - B)) hsum;unfold cross at this;simp only[PiLp.add_apply,PiLp.smul_apply,PiLp.zero_apply,smul_eq_mul] at this;have h:g ⟨2,by decide⟩*cross (A - B) (Dpt - B)=0:=by unfold cross;linear_combination this
     exact (mul_eq_zero.mp h).resolve_right hdet_ne
   rcases i with ⟨v,hv⟩;fin_cases v
   · exact absurd rfl hv
   · exact hg1
   · exact hg2
 let triBAD:Tri:=⟨![B,A,Dpt],hBAD_indep⟩
 have hC_conv:C=(lam/(1+lam))•B+(1/(1+lam))•Dpt:=by
   have h1:(1+lam)•C=lam•B+Dpt:=by simp only[Dpt];module
   have hden:1+lam≠0:=by linarith
   have h2:=congrArg ((1+lam)⁻¹•·) h1;rw[smul_smul,inv_mul_cancel₀ hden,one_smul,smul_add,smul_smul] at h2;rw[h2];simp[div_eq_inv_mul,mul_comm]
 have hBAD_union:D.target.carrier∪triACD.carrier=triBAD.carrier:=by
   have hC_in_BAD:C∈triBAD.carrier:=by
     refine mem_convexHull_of_exists_fintype ![lam/(1+lam),0,1/(1+lam)] triBAD.pts
       (fun i=>by fin_cases i<;>simp<;>positivity)
       (by simp[Fin.sum_univ_three];field_simp[show 1+lam≠0 by linarith];ring)
       (fun i=>⟨i,rfl⟩) ?_
     simp only[triBAD,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,zero_smul,add_zero];exact hC_conv.symm
   ext x;constructor
   · rintro (hx | hx)
     · have hsub:Set.range D.target.pts⊆triBAD.carrier:=by
         rintro y ⟨j,rfl⟩
         have hj:j=0∨j=1∨j=2:=by fin_cases j<;>simp
         rcases hj with rfl | rfl | rfl
         · exact subset_convexHull ℝ _ ⟨1,rfl⟩
         · exact subset_convexHull ℝ _ ⟨0,rfl⟩
         · exact hC_in_BAD
       exact convexHull_min hsub (convex_convexHull ℝ _) hx
     · have hsub:Set.range triACD.pts⊆triBAD.carrier:=by
         rintro y ⟨j,rfl⟩
         have hj:j=0∨j=1∨j=2:=by fin_cases j<;>simp
         rcases hj with rfl | rfl | rfl
         · exact hC_in_BAD
         · exact subset_convexHull ℝ _ ⟨2,rfl⟩
         · exact subset_convexHull ℝ _ ⟨1,rfl⟩
       exact convexHull_min hsub (convex_convexHull ℝ _) hx
   · intro hx;rw[triBAD.carrier_eq_nonneg_coord] at hx;set w:=fun i=>triBAD.basis.coord i x;have hw:w 0+w 1+w 2=1:=by have hs:=triBAD.basis.sum_coord_apply_eq_one x;rw[Fin.sum_univ_three] at hs;exact hs
     have hxe:x=w 0•B+w 1•A+w 2•Dpt:=by have hcomb:=triBAD.basis.linear_combination_coord_eq_self x;rw[Fin.sum_univ_three] at hcomb;exact hcomb.symm
     have hDpt:Dpt=(1+lam)•C - lam•B:=by simp only[Dpt];module
     have hBpt:B=((1+lam)/lam)•C - (1/lam)•Dpt:=by
       have h1:lam•B=(1+lam)•C - Dpt:=by simp only[Dpt];module
       have h2:=congrArg (lam⁻¹•·) h1;rw[smul_smul,inv_mul_cancel₀ hlam_pos.ne', one_smul,smul_sub,smul_smul] at h2;rw[h2];simp[div_eq_inv_mul]
     by_cases hcmp:w 0 ≥ lam*w 2
     · left;refine mem_convexHull_of_exists_fintype ![w 1,w 0 - lam*w 2,(1+lam)*w 2] D.target.pts
         (fun i=>by
           fin_cases i
           · change 0 ≤ w 1;exact hx 1
           · change 0 ≤ w 0 - lam*w 2;linarith
           · change 0 ≤ (1+lam)*w 2;exact mul_nonneg (by linarith) (hx 2))
         (by rw[Fin.sum_univ_three];change w 1+(w 0 - lam*w 2)+(1+lam)*w 2=1;linarith)
         (fun i=>⟨i,rfl⟩) ?_
       rw[Fin.sum_univ_three];change w 1•A+(w 0 - lam*w 2)•B+((1+lam)*w 2)•C=x;rw[hxe,hDpt];module
     · right;refine mem_convexHull_of_exists_fintype ![((1+lam)/lam)*w 0,w 2 - w 0/lam,w 1] triACD.pts
         (fun i=>by
           fin_cases i
           · change 0 ≤ ((1+lam)/lam)*w 0;exact mul_nonneg (by positivity) (hx 0)
           · change 0 ≤ w 2 - w 0/lam;rw[sub_nonneg,div_le_iff₀ hlam_pos];linarith
           · change 0 ≤ w 1;exact hx 1)
         (by rw[Fin.sum_univ_three];change ((1+lam)/lam)*w 0+(w 2 - w 0/lam)+w 1=1;field_simp[hlam_pos.ne'];linear_combination lam*hw)
         (fun i=>⟨i,rfl⟩) ?_
       rw[Fin.sum_univ_three];change (((1+lam)/lam)*w 0)•C+(w 2 - w 0/lam)•Dpt+w 1•A=x;rw[hxe,hBpt];simp only[div_eq_inv_mul];module
 have hdisj_halves:Disjoint (interior D.target.carrier) (interior triACD.carrier):=by
   rw[Set.disjoint_left];intro x hx1 hx2;rw[D.target.mem_interior_iff_coord_pos] at hx1;rw[triACD.mem_interior_iff_coord_pos] at hx2;have hcr1:cross (A - C) (x - C)=D.target.basis.coord 1 x*D.target.det:=by
     have:=D.target.coord_mul_det 2 x
     simpa[A,C,show (2:Fin 3)+1=0 from rfl,show (2:Fin 3)+2=1 from rfl] using this.symm
   have hcr2:cross (A - C) (x - C)=-(lam*triACD.basis.coord 1 x)*D.target.det:=by
     have h1:=triACD.basis.linear_combination_coord_eq_self x;have h2:=triACD.basis.sum_coord_apply_eq_one x;have hsub:x - C=triACD.basis.coord 1 x•(Dpt - C)+triACD.basis.coord 2 x•(A - C):=by
       have hx' : x=triACD.basis.coord 0 x•C+triACD.basis.coord 1 x•Dpt+triACD.basis.coord 2 x•A:=by rw[Fin.sum_univ_three] at h1;exact h1.symm
       have hs:triACD.basis.coord 0 x+triACD.basis.coord 1 x+triACD.basis.coord 2 x=1:=by rw[Fin.sum_univ_three] at h2;exact h2
       conv_lhs=>rw[hx']
       rw[show triACD.basis.coord 0 x=1 - triACD.basis.coord 1 x - triACD.basis.coord 2 x by linarith];module
     have hDsub:Dpt - C=(-lam)•(B - C):=by simp only[Dpt];module
     rw[hsub,hDsub];unfold cross Tri.det;simp only[A,B,C,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul];ring
   have hpos_sum:0 < D.target.basis.coord 1 x+lam*triACD.basis.coord 1 x :=
     add_pos (hx1 1) (mul_pos hlam_pos (hx2 1))
   have hzero:(D.target.basis.coord 1 x+lam*triACD.basis.coord 1 x)*D.target.det=0:=by linarith
   exact hpos_sum.ne' ((mul_eq_zero.mp hzero).resolve_right D.target.det_ne_zero)
 let eqv:Fin (kN*kN) ≃ Fin kN×Fin kN:=finProdFinEquiv.symm
 let bigTile:Fin (N+kN*kN)→ Tri :=
   Fin.addCases D.tile (fun j=>gridTri (eqv j))
 let D_big:CD9 (N+kN*kN):={
   target:=triBAD,
   tile:=bigTile,
   covers:=by
     have h1:(⋃ i:Fin (N+kN*kN),(bigTile i).carrier) =
         (⋃ i:Fin N,(D.tile i).carrier)∪(⋃ j:Fin (kN*kN),(gridTri (eqv j)).carrier):=by
       ext x;simp only[Set.mem_iUnion,Set.mem_union];constructor
       · rintro⟨i,hi⟩
         refine Fin.addCases (fun a=>?_) (fun b=>?_) i hi
         · intro h;left;exact⟨a,by simpa[bigTile] using h⟩
         · intro h;right;exact⟨b,by simpa[bigTile] using h⟩
       · rintro (⟨a,ha⟩ | ⟨b,hb⟩)
         · exact⟨Fin.castAdd _ a,by simpa[bigTile] using ha⟩
         · exact⟨Fin.natAdd N b,by simpa[bigTile] using hb⟩
     have h2:(⋃ j:Fin (kN*kN),(gridTri (eqv j)).carrier)=⋃ rs:Fin kN×Fin kN,(gridTri rs).carrier:=by ext x;simp only[Set.mem_iUnion];exact⟨fun⟨j,hj⟩=>⟨eqv j,hj⟩,fun⟨rs,hrs⟩=>⟨eqv.symm rs,by simpa using hrs⟩⟩
     rw[h1,h2,D.covers,hgrid_covers,hBAD_union]
   interiors_disjoint:=by
     intro i1 i2 hne
     induction i1 using Fin.addCases with
     | left a1 =>
       induction i2 using Fin.addCases with
       | left a2 =>
         simp only[bigTile,Fin.addCases_left];exact D.interiors_disjoint (fun e=>hne (by rw[e]))
       | right b2 =>
         simp only[bigTile,Fin.addCases_left,Fin.addCases_right];have hsub1:interior (D.tile a1).carrier⊆interior D.target.carrier :=
           interior_mono (by rw[←D.covers];exact Set.subset_iUnion (fun i=>(D.tile i).carrier) a1)
         have hsub2:interior (gridTri (eqv b2)).carrier⊆interior triACD.carrier :=
           interior_mono (by rw[←hgrid_covers];exact Set.subset_iUnion (fun rs=>(gridTri rs).carrier) (eqv b2))
         exact hdisj_halves.mono hsub1 hsub2
     | right b1 =>
       induction i2 using Fin.addCases with
       | left a2 =>
         simp only[bigTile,Fin.addCases_left,Fin.addCases_right];have hsub1:interior (gridTri (eqv b1)).carrier⊆interior triACD.carrier :=
           interior_mono (by rw[←hgrid_covers];exact Set.subset_iUnion (fun rs=>(gridTri rs).carrier) (eqv b1))
         have hsub2:interior (D.tile a2).carrier⊆interior D.target.carrier :=
           interior_mono (by rw[←D.covers];exact Set.subset_iUnion (fun i=>(D.tile i).carrier) a2)
         exact hdisj_halves.symm.mono hsub1 hsub2
       | right b2 =>
         simp only[bigTile,Fin.addCases_right];exact hgrid_disj (fun e=>hne (by rw[eqv.injective e]))
   model:=D.model,
   tiles_congruent:=fun i =>
     Fin.addCases (fun a=>by simpa[bigTile] using D.tiles_congruent a)
       (fun b=>by simpa[bigTile] using hgrid_cong (eqv b)) i
 }
 have hB_ang:D_big.target.angleAt 0=β:=by
   show EuclideanGeometry.angle A B Dpt=β
   have hDsub:Dpt -ᵥ B=(1+lam)•(C -ᵥ B):=by simp only[vsub_eq_sub,Dpt];module
   unfold EuclideanGeometry.angle;rw[hDsub,InnerProductGeometry.angle_smul_right_of_pos _ _ (by linarith)]
   have:=hA1;unfold Tri.angleAt cornerAngle EuclideanGeometry.angle at this
   simpa[A,B,C,show (1:Fin 3)+1=2 from rfl,show (1:Fin 3)+2=0 from rfl,InnerProductGeometry.angle_comm] using this
 have hD_ang:D_big.target.angleAt 2=β:=by
   show EuclideanGeometry.angle B Dpt A=β
   have hBsub:B -ᵥ Dpt=((1+lam)/lam)•(C -ᵥ Dpt):=by
     simp only[vsub_eq_sub,Dpt];have:lam•(B - (C+lam•(C - B)))=(1+lam)•(C - (C+lam•(C - B))):=by module
     have h2:=congrArg (lam⁻¹•·) this;rw[smul_smul,inv_mul_cancel₀ hlam_pos.ne', one_smul,smul_smul] at h2;rw[h2];congr 1;ring
   have h1:EuclideanGeometry.angle B Dpt A=EuclideanGeometry.angle C Dpt A:=by unfold EuclideanGeometry.angle;rw[hBsub,InnerProductGeometry.angle_smul_left_of_pos _ _ (by positivity)]
   rw[h1];have hM_ang:EuclideanGeometry.angle (D.model.pts (σM 2)) (D.model.pts (σM 1)) (D.model.pts (σM 0))=β:=by
     rw[←hM1];unfold Tri.angleAt cornerAngle;have h01:σM 0≠σM 1:=σM.injective.ne (by decide)
     have h02:σM 0≠σM 2:=σM.injective.ne (by decide)
     have h12:σM 1≠σM 2:=σM.injective.ne (by decide)
     have a01:(σM 0).val≠(σM 1).val:=fun e=>h01 (Fin.ext e);have a02:(σM 0).val≠(σM 2).val:=fun e=>h02 (Fin.ext e);have a12:(σM 1).val≠(σM 2).val:=fun e=>h12 (Fin.ext e);have hcase:(σM 2=σM 1+1∧σM 0=σM 1+2)∨(σM 2=σM 1+2∧σM 0=σM 1+1):=by
       have h1:=(σM 1).isLt;have h0:=(σM 0).isLt;have h2:=(σM 2).isLt
       by_cases e:(σM 2).val=((σM 1).val+1) % 3
       · left;exact⟨Fin.ext e,Fin.ext (by show (σM 0).val=((σM 1).val+2) % 3;omega)⟩
       · right;exact⟨Fin.ext (by show (σM 2).val=((σM 1).val+2) % 3;omega),Fin.ext (by show (σM 0).val=((σM 1).val+1) % 3;omega)⟩
     rcases hcase with ⟨e2,e0⟩ | ⟨e2,e0⟩
     · rw[e2,e0]
     · rw[e2,e0,EuclideanGeometry.angle_comm]
   have hcd1:dist (φ (0,0)) (φ (1,0))=a:=by simp only[φ,zero_smul,add_zero,one_smul];rw[dist_comm,dist_eq_norm];simp[he1_norm]
   have hda1:dist (φ (1,0)) (φ (0,1))=c:=by simp only[φ,zero_smul,add_zero,one_smul];rw[dist_eq_norm,show (C+e1) - (C+e2)=e1 - e2 by abel,he12_norm]
   have hac1:dist (φ (0,1)) (φ (0,0))=b:=by simp only[φ,zero_smul,add_zero,one_smul];rw[dist_eq_norm];simp[he2_norm]
   have hsame:EuclideanGeometry.angle C Dpt A=EuclideanGeometry.angle (φ (0,0)) (φ (1,0)) (φ (0,1)):=by
     unfold EuclideanGeometry.angle;have eA:A -ᵥ Dpt=(kN:ℝ)•(φ (0,1) -ᵥ φ (1,0)):=by rw[←hCA_eq,←hCD_eq];simp only[vsub_eq_sub,φ];module
     have eC:C -ᵥ Dpt=(kN:ℝ)•(φ (0,0) -ᵥ φ (1,0)):=by rw[←hC0_eq,←hCD_eq];simp only[vsub_eq_sub,φ];module
     rw[eA,eC,InnerProductGeometry.angle_smul_left_of_pos _ _ (by exact_mod_cast hkN_pos),InnerProductGeometry.angle_smul_right_of_pos _ _ (by exact_mod_cast hkN_pos)]
   rw[hsame,←hM_ang];refine sss_angle_eq ?_ ?_ ?_ ?_ ?_
   · rw[hcd1,←o0];exact (dod9 D.model (σM.injective.ne (by decide)) (σM.injective.ne (by decide)) (σM.injective.ne (by decide))).symm
   · rw[hda1,←o2];exact (dod9 D.model (σM.injective.ne (by decide)) (σM.injective.ne (by decide)) (σM.injective.ne (by decide))).symm
   · rw[hac1,←o1];exact (dod9 D.model (σM.injective.ne (by decide)) (σM.injective.ne (by decide)) (σM.injective.ne (by decide))).symm
   · intro e;rw[e,dist_self] at hcd1;linarith
   · intro e;rw[←e,dist_self] at hda1;linarith
 have hA_ang:D_big.target.angleAt 1=3*α:=by have hsum:=D_big.target.angleAt_sum;rw[hB_ang,hD_ang] at hsum;linarith
 have hN_big:((N+kN*kN:ℕ):ℝ)=3*k^2 - m^2:=by push_cast;rw[hN,hkN_eq];ring
 exact ibc9 D_big hα hrel ⟨σM,hM0,hM1,hM2,o0,o1,o2⟩ hm hmk hcop ha hb hc hB_ang hA_ang hD_ang hN_big
end OMA.Leaf11Proof
theorem OMA.solution:OMA.R_erdos_634_R1_H4_R1_H3_R1_H1_R1.H2:=by
 intro p T M Ts hc hd hu A B L hA hB hL α β γ a b c hα hrel hT m k hm hmk hcop ha hb hc' hAvec hpN
 let D:EM9.CD9 p:=OMA.E634S.mkM T M Ts hc hd hu
 obtain⟨σ,hσB,hσL⟩:=hT;obtain⟨hM0,hM1,hM2⟩:=OMA.E634H.vec_comp hσB;obtain⟨o0,o1,o2⟩:=OMA.E634H.vec_comp hσL;have hT' : ∃ σ:Equiv.Perm (Fin 3),D.model.angleAt (σ 0)=α∧D.model.angleAt (σ 1)=β∧D.model.angleAt (σ 2)=γ∧D.model.oppLen (σ 0)=a∧D.model.oppLen (σ 1)=b∧D.model.oppLen (σ 2)=c :=
   ⟨σ,(hB (σ 0)).symm.trans hM0,(hB (σ 1)).symm.trans hM1,(hB (σ 2)).symm.trans hM2,(hL (σ 0)).symm.trans o0,(hL (σ 1)).symm.trans o1,(hL (σ 2)).symm.trans o2⟩
 have hA0:D.target.angleAt 0=2*α:=(hA 0).symm.trans (by rw[hAvec];rfl)
 have hA1:D.target.angleAt 1=β:=(hA 1).symm.trans (by rw[hAvec];rfl)
 have hA2:D.target.angleAt 2=α+β:=(hA 2).symm.trans (by rw[hAvec];rfl)
 exact OMA.Leaf11Proof.tqc9 D hα hrel hT' hm hmk hcop ha hb hc' hA0 hA1 hA2 hpN
