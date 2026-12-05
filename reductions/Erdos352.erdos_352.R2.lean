import FormalConjectures.ErdosProblems.«352»
import Mathlib

/-! A packing formulation of the unit-area triangle problem.
H1 merges intersecting polygons while maintaining triangle avoidance.
H2 is a uniform area bound with separation tests on the finite vertex sets.
The compact approximation uses squares and the product sup metric.
The coordinate witness and measure-preserving change of coordinates follow
the project's Grid352 digitization proof in Erdos352 R1.H1.R1.H3. -/
open MeasureTheory Affine EuclideanGeometry Set
open scoped ENNReal EuclideanGeometry ProbabilityTheory
namespace OMA.R_Erdos352_erdos_352_R2

/-- Convexifying a connected union of two intersecting polygons does not
change the signed-area spectrum when their vertices are varied independently. -/
def H1 : Prop :=
  let D := fun (p q r : (ℝ × ℝ)) => (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let U := fun (F : Finset (Finset (ℝ × ℝ))) => {p : (ℝ × ℝ) | ∃ s ∈ F, p ∈ convexHull ℝ (s : Set (ℝ × ℝ))}
  ∀ F : Finset (Finset (ℝ × ℝ)), (∀ p ∈ U F, ∀ q ∈ U F, ∀ r ∈ U F, D p q r ≠ 2) →
    ∃ T : Finset (Finset (ℝ × ℝ)), U F ⊆ U T ∧ (∀ s ∈ T, ∀ t ∈ T, s ≠ t → Disjoint (convexHull ℝ (s : Set (ℝ × ℝ))) (convexHull ℝ (t : Set (ℝ × ℝ)))) ∧ (∀ p ∈ U T, ∀ q ∈ U T, ∀ r ∈ U T, D p q r ≠ 2)

/-- The area bound for disjoint polygons. All three labels may coincide. -/
def H2 : Prop :=
  let D := fun (p q r : (ℝ × ℝ)) => (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let U := fun (F : Finset (Finset (ℝ × ℝ))) => {p : (ℝ × ℝ) | ∃ s ∈ F, p ∈ convexHull ℝ (s : Set (ℝ × ℝ))}
  ∃ b : ℕ, ∀ T : Finset (Finset (ℝ × ℝ)), (∀ s ∈ T, ∀ t ∈ T, s ≠ t → Disjoint (convexHull ℝ (s : Set (ℝ × ℝ))) (convexHull ℝ (t : Set (ℝ × ℝ)))) →
    (∀ s ∈ T, ∀ t ∈ T, ∀ u ∈ T,
    (∀ p ∈ s, ∀ q ∈ t, ∀ r ∈ u, D p q r < 2) ∨
    (∀ p ∈ s, ∀ q ∈ t, ∀ r ∈ u, 2 < D p q r)) → volume (U T) ≤ (b : ℝ≥0∞)

lemma square_description (z : ℝ × ℝ) {r : ℝ} (hr : 0 ≤ r) :
    let corners := ({z.1-r,z.1+r} : Finset ℝ) ×ˢ ({z.2-r,z.2+r} : Finset ℝ)
    convexHull ℝ (corners : Set (ℝ × ℝ)) = Metric.closedBall z r := by
  classical
  dsimp only
  rw [Finset.coe_product,Finset.coe_pair,Finset.coe_pair,convexHull_prod,
    convexHull_pair,convexHull_pair,segment_eq_Icc (by linarith),segment_eq_Icc (by linarith)]
  ext x
  change (_ ∧ _) ↔ max (dist x.1 z.1) (dist x.2 z.2) ≤ r
  simp only [Set.mem_Icc,Real.dist_eq,max_le_iff,abs_le]
  constructor <;> rintro ⟨⟨a,b⟩,c,d⟩ <;> exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

lemma polygon_cover {K : Set (ℝ × ℝ)} (kc : IsCompact K)
    (D : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (ct : Continuous (fun v : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) => D v.1 v.2.1 v.2.2))
    (avoid : ∀ p ∈ K, ∀ q ∈ K, ∀ r ∈ K, D p q r ≠ 2) :
    let U := fun (F : Finset (Finset (ℝ × ℝ))) => {p : (ℝ × ℝ) | ∃ s ∈ F, p ∈ convexHull ℝ (s : Set (ℝ × ℝ))}
    ∃ F : Finset (Finset (ℝ × ℝ)), K ⊆ U F ∧ (∀ p ∈ U F, ∀ q ∈ U F, ∀ r ∈ U F, D p q r ≠ 2) := by
  classical
  dsimp only
  let C := K ×ˢ (K ×ˢ K)
  let good := {v : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) | D v.1 v.2.1 v.2.2 ≠ 2}
  have sub : C ⊆ good := fun v hv => avoid _ hv.1 _ hv.2.1 _ hv.2.2
  obtain ⟨ε,he,thick⟩ := (kc.prod (kc.prod kc)).exists_thickening_subset_open
    (isOpen_ne_fun ct continuous_const) sub
  let r := ε/2
  have hr : 0 < r := half_pos he
  obtain ⟨L,hLK,fin,cover⟩ := kc.finite_cover_balls hr
  let corners (z : ℝ × ℝ) := ({z.1-r,z.1+r} : Finset ℝ) ×ˢ ({z.2-r,z.2+r} : Finset ℝ)
  let F := fin.toFinset.image corners
  let U := fun (F : Finset (Finset (ℝ × ℝ))) => {p : (ℝ × ℝ) | ∃ s ∈ F, p ∈ convexHull ℝ (s : Set (ℝ × ℝ))}
  refine ⟨F,?_,?_⟩
  · intro x hx
    obtain ⟨z,hz⟩ := Set.mem_iUnion.mp (cover hx)
    obtain ⟨hzL,hxz⟩ := Set.mem_iUnion.mp hz
    refine ⟨corners z,Finset.mem_image.mpr ⟨z,fin.mem_toFinset.mpr hzL,rfl⟩,?_⟩
    rw [show convexHull ℝ (corners z : Set (ℝ × ℝ)) = Metric.closedBall z r from square_description z hr.le]
    exact Metric.ball_subset_closedBall hxz
  · have near (x : ℝ × ℝ) (hx : x ∈ U F) : ∃ z ∈ K, dist x z ≤ r := by
      obtain ⟨t,ht,hxt⟩ := hx
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ht
      rw [show convexHull ℝ (corners z : Set (ℝ × ℝ)) = Metric.closedBall z r from square_description z hr.le] at hxt
      exact ⟨z,hLK (fin.mem_toFinset.mp hz),hxt⟩
    intro x hx y hy z hz
    obtain ⟨a,ha,da⟩ := near x hx
    obtain ⟨b,hb,db⟩ := near y hy
    obtain ⟨c,hc,dc⟩ := near z hz
    apply thick (a := (x,y,z))
    apply Metric.mem_thickening_iff.mpr
    refine ⟨(a,b,c),⟨ha,hb,hc⟩,lt_of_le_of_lt (max_le da (max_le db dc)) ?_⟩
    dsimp [r]; linarith

lemma vertex_separation (T : Finset (Finset (ℝ × ℝ)))
    (D : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (ct : Continuous (fun v : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) => D v.1 v.2.1 v.2.2)) :
    let U := fun (F : Finset (Finset (ℝ × ℝ))) => {p : (ℝ × ℝ) | ∃ s ∈ F, p ∈ convexHull ℝ (s : Set (ℝ × ℝ))}
    (∀ p ∈ U T, ∀ q ∈ U T, ∀ r ∈ U T, D p q r ≠ 2) → ∀ s ∈ T, ∀ t ∈ T, ∀ u ∈ T,
    (∀ p ∈ s, ∀ q ∈ t, ∀ r ∈ u, D p q r < 2) ∨
    (∀ p ∈ s, ∀ q ∈ t, ∀ r ∈ u, 2 < D p q r) := by
  classical
  dsimp only
  intro avoid s hs t ht u hu
  by_contra! bad
  obtain ⟨⟨p,hp,q,hq,r,hr,hhi⟩,⟨p',hp',q',hq',r',hr',hlo⟩⟩ := bad
  let P := convexHull ℝ (s : Set (ℝ × ℝ))
  let Q := convexHull ℝ (t : Set (ℝ × ℝ))
  let S := convexHull ℝ (u : Set (ℝ × ℝ))
  have conn : IsPreconnected (P ×ˢ (Q ×ˢ S)) :=
    ((convex_convexHull ℝ _).isPreconnected).prod
      (((convex_convexHull ℝ _).isPreconnected).prod (convex_convexHull ℝ _).isPreconnected)
  have ha : (p',q',r') ∈ P ×ˢ (Q ×ˢ S) :=
    ⟨subset_convexHull ℝ _ hp',subset_convexHull ℝ _ hq',subset_convexHull ℝ _ hr'⟩
  have hb : (p,q,r) ∈ P ×ˢ (Q ×ˢ S) :=
    ⟨subset_convexHull ℝ _ hp,subset_convexHull ℝ _ hq,subset_convexHull ℝ _ hr⟩
  obtain ⟨v,hv,hit⟩ := conn.intermediate_value ha hb ct.continuousOn (show 2 ∈ Set.Icc _ _ from ⟨hlo,hhi⟩)
  exact avoid v.1 ⟨s,hs,hv.1⟩ v.2.1 ⟨t,ht,hv.2.1⟩ v.2.2 ⟨u,hu,hv.2.2⟩ hit

lemma point_witness {A : Set ℝ²} (p q r : ℝ × ℝ) :
    let φ := fun (p : (ℝ × ℝ)) => WithLp.toLp 2 ![p.1,p.2]
    let D := fun (p q r : (ℝ × ℝ)) => (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
    φ p ∈ A → φ q ∈ A → φ r ∈ A → D p q r = 2 →
    ∃ t : Affine.Triangle ℝ ℝ², (∀ i : Fin 3, t.points i ∈ A) ∧
      triangle_area (t.points 0) (t.points 1) (t.points 2) = 1 := by
  dsimp only
  let φ := fun (p : (ℝ × ℝ)) => WithLp.toLp 2 ![p.1,p.2]
  let D := fun (p q r : (ℝ × ℝ)) => (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  intro hp hq hr hd
  have coord (a b c : ℝ × ℝ) : triangle_area (φ a) (φ b) (φ c) = D a b c/2 := by
    rw [triangle_area_eq_det,Matrix.det_fin_three]
    change (a.1*b.2*1-a.1*c.2*1-b.1*a.2*1+b.1*c.2*1+c.1*a.2*1-c.1*b.2*1)/2 = _
    dsimp [D]; ring
  have ai : AffineIndependent ℝ ![φ p,φ q,φ r] := by
    apply affineIndependent_iff_not_collinear_set.mpr
    intro col
    obtain ⟨w,hw⟩ := (collinear_iff_of_mem (p₀ := φ p)
      (by simp : φ p ∈ ({φ p,φ q,φ r}:Set ℝ²))).mp col
    obtain ⟨k,hk⟩ := hw (φ q) (by simp)
    obtain ⟨l,hl⟩ := hw (φ r) (by simp)
    have hz : triangle_area (φ q) (φ r) (φ p) = 0 := by unfold triangle_area; rw [hk,hl]; simp
    rw [coord] at hz
    change D p q r = 2 at hd
    have cyc : D q r p = D p q r := by dsimp [D]; ring
    rw [cyc,hd] at hz
    norm_num at hz
  refine ⟨⟨![φ p,φ q,φ r],ai⟩,?_,?_⟩
  · intro i
    fin_cases i
    · exact hp
    · exact hq
    · exact hr
  · change triangle_area (φ p) (φ q) (φ r) = 1
    change D p q r = 2 at hd
    rw [coord,hd]; norm_num

theorem main : H1 → H2 → type_of% @Erdos352.erdos_352 := by
  classical
  intro merge packing
  obtain ⟨b,bound⟩ := packing
  refine ⟨(b:ℝ)+1,by positivity,?_⟩
  intro A meas large
  by_contra avoids
  have big : (b : ℝ≥0∞) < volume A := by
    apply EReal.coe_ennreal_lt_coe_ennreal_iff.mp
    have h : ((b:ℝ):EReal) < (volume A : EReal) :=
      (EReal.coe_lt_coe_iff.mpr (by linarith : (b:ℝ)<b+1)).trans_le large
    rw [← ENNReal.ofReal_natCast b, EReal.coe_ennreal_ofReal, max_eq_left (Nat.cast_nonneg b)]
    exact h
  let φ := fun (p : (ℝ × ℝ)) => WithLp.toLp 2 ![p.1,p.2]
  let D := fun (p q r : (ℝ × ℝ)) => (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let U := fun (F : Finset (Finset (ℝ × ℝ))) => {p : (ℝ × ℝ) | ∃ s ∈ F, p ∈ convexHull ℝ (s : Set (ℝ × ℝ))}
  have mp : MeasurePreserving φ volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  rw [←mp.measure_preimage meas.nullMeasurableSet] at big
  obtain ⟨K,sub,kc,hK⟩ := (mp.measurable meas).exists_lt_isCompact big
  have ct : Continuous (fun v : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) => D v.1 v.2.1 v.2.2) := by
    dsimp [D]; fun_prop
  obtain ⟨F,hF,avoidF⟩ := polygon_cover kc D ct (fun p hp q hq r hr h =>
    avoids (point_witness p q r (sub hp) (sub hq) (sub hr) h))
  obtain ⟨T,inc,disj,avoidT⟩ := merge F avoidF
  have upper := bound T disj (vertex_separation T D ct avoidT)
  exact hK.not_ge ((measure_mono (μ:=volume) (hF.trans inc)).trans upper)
end OMA.R_Erdos352_erdos_352_R2
