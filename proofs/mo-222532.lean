import OMAStatements.S_mo_222532
import Mathlib

/-! Lower singular values of unequal Haar frames, MO-222532.
The projection distortion factor refines the bound of Dasgupta and Gupta, Lemma 2.2.
The final integral identity applies to the real Jacobi density of Edelman and Sutton.
Formalization credit: @brownjasonlee. -/

open MeasureTheory Set Real Metric
open scoped Pointwise ENNReal RealInnerProductSpace
namespace SphericalProjection
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (V : Submodule ℝ E)

def stretch (a b : ℝ) : E →ₗ[ℝ] E :=
  a • V.starProjection.toLinearMap + b • Vᗮ.starProjection.toLinearMap

theorem stretch_det (a b : ℝ) :
    (stretch V a b).det = a ^ Module.finrank ℝ V * b ^ Module.finrank ℝ Vᗮ := by
  let e := V.prodEquivOfIsCompl Vᗮ V.isCompl_orthogonal
  let A := (a • (LinearMap.id : V →ₗ[ℝ] V)).prodMap (b • (LinearMap.id : Vᗮ →ₗ[ℝ] Vᗮ))
  have h : stretch V a b = e.toLinearMap ∘ₗ A ∘ₗ e.symm.toLinearMap := by
    ext x
    obtain ⟨⟨v,w⟩,rfl⟩ := e.surjective x
    change a • V.starProjection ((v:E)+(w:E)) + b • Vᗮ.starProjection ((v:E)+(w:E)) = e (A (e.symm (e (v,w))))
    rw [e.symm_apply_apply,map_add,map_add]
    have hv : (v:E) ∈ (Vᗮ)ᗮ := by simp
    simp [A,e,(V.starProjection_apply_eq_zero_iff).mpr w.property,
      (Vᗮ.starProjection_apply_eq_zero_iff).mpr hv,Submodule.starProjection_eq_self_iff.mpr v.property,
      Submodule.starProjection_eq_self_iff.mpr w.property]
  rw [h,LinearMap.det_conj,LinearMap.det_prodMap]
  simp

theorem stretch_norm (a b : ℝ) (x : E) :
    ‖stretch V a b x‖^2 = a^2 * ‖V.starProjection x‖^2 + b^2 * ‖Vᗮ.starProjection x‖^2 := by
  change ‖a • V.starProjection x + b • Vᗮ.starProjection x‖^2 = _
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_real (x:=a • V.starProjection x)
    (y:=b • Vᗮ.starProjection x) ((V.mem_orthogonal _).mp
      (Vᗮ.smul_mem b (Vᗮ.orthogonalProjectionOnto x).property) _ (V.smul_mem a (V.orthogonalProjectionOnto x).property))
  simp only [←sq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at h
  exact h

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem cap_distortion (f : E →ₗ[ℝ] E) (s : Set (sphere (0:E) 1)) (hs : MeasurableSet s)
    (hc : ∀ u ∈ s, ‖f (u:E)‖ ≤ 1) :
    ENNReal.ofReal |f.det| * μ.toSphere s ≤ μ.toSphere univ := by
  rw [Measure.toSphere_apply' _ hs,Measure.toSphere_apply_univ]
  rw [mul_left_comm]
  apply mul_le_mul_right
  rw [←Measure.addHaar_image_linearMap]
  apply measure_mono
  rintro _ ⟨_,⟨r,hr,_,⟨u,hu,rfl⟩,rfl⟩,rfl⟩
  rw [mem_ball_zero_iff,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hr.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_right hr.1.le (hc u hu)) hr.2

/-- Both tails at once for the actual Haar surface measure of any finite-dimensional
real inner product space. Dividing by total area and the displayed factor gives
the optimized projection tail when p is the dimension fraction. -/
theorem spherical_tail (p q : ℝ) (hp : 0 < p) (hp' : p < 1) (hq : 0 < q) (hq' : q < 1) :
    ENNReal.ofReal (sqrt (p/q) ^ Module.finrank ℝ V *
      sqrt ((1-p)/(1-q)) ^ Module.finrank ℝ Vᗮ) *
      μ.toSphere {u : sphere (0:E) 1 | (q-p)*(q-‖V.starProjection (u:E)‖^2) ≤ 0} ≤
      μ.toSphere univ := by
  let a := sqrt (p/q)
  let b := sqrt ((1-p)/(1-q))
  have ha : a^2 = p/q := Real.sq_sqrt (by positivity)
  have hb : b^2 = (1-p)/(1-q) := Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
  have hh := cap_distortion μ (stretch V a b)
    {u : sphere (0:E) 1 | (q-p)*(q-‖V.starProjection (u:E)‖^2) ≤ 0}
    (isClosed_le (by fun_prop) continuous_const).measurableSet (by
      intro u hu
      change (q-p)*(q-‖V.starProjection (u:E)‖^2) ≤ 0 at hu
      have hn := V.norm_sq_eq_add_norm_sq_starProjection (u:E)
      rw [mem_sphere_zero_iff_norm.mp u.property,one_pow] at hn
      have h1 : 0 < 1-q := by linarith
      have hle : p/q * ‖V.starProjection (u:E)‖^2 +
          (1-p)/(1-q) * ‖Vᗮ.starProjection (u:E)‖^2 ≤ 1 := by
        rw [show ‖Vᗮ.starProjection (u:E)‖^2 = 1-‖V.starProjection (u:E)‖^2 by linarith]
        field_simp [hq,h1]
        nlinarith
      rw [←ha,←hb,←stretch_norm] at hle
      nlinarith [norm_nonneg (stretch V a b (u:E))])
  rw [stretch_det,abs_of_nonneg (by dsimp [a,b]; positivity)] at hh
  exact hh
end
end SphericalProjection

open MeasureTheory Set Real Metric
open scoped ENNReal
namespace PrincipalNet
noncomputable section
abbrev Space (k : ℕ) := EuclideanSpace ℝ (Fin k)
abbrev UnitS (k : ℕ) := Metric.sphere (0 : Space k) 1
variable {k : ℕ}
theorem separated_card (δ : ℝ) (hδ : 0 < δ) (s : Finset (Space k)) (hs : ∀ x ∈ s, ‖x‖ = 1)
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → δ ≤ dist x y) :
    (s.card : ℝ) ≤ (1+2/δ)^k := by
  let μ : Measure (Space k) := volume
  let r := δ/2
  let R := 1+r
  have hr : 0 < r := by dsimp [r]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hd : Set.PairwiseDisjoint (s : Set (Space k)) (fun x => ball x r) := by
    intro x hx y hy hxy
    apply ball_disjoint_ball
    have := h x hx y hy hxy
    dsimp [r]; linarith
  have hsub : (⋃ x ∈ s, ball x r) ⊆ ball (0:Space k) R := by
    refine iUnion₂_subset fun x hx => ball_subset_ball' ?_
    rw [dist_zero_right,hs x hx]; dsimp [R]; linarith
  have hm := measure_mono (μ:=μ) hsub
  rw [measure_biUnion_finset hd fun _ _ => measurableSet_ball] at hm
  simp only [μ.addHaar_ball_of_pos _ hr, μ.addHaar_ball_of_pos _ hR,finrank_euclideanSpace,
    Fintype.card_fin,Finset.sum_const,nsmul_eq_mul,←mul_assoc] at hm
  have hh := (ENNReal.mul_le_mul_iff_left (measure_ball_pos μ (0:Space k) zero_lt_one).ne'
    (measure_ball_lt_top (μ:=μ)).ne).1 hm
  have hh' := ENNReal.toReal_le_of_le_ofReal (pow_nonneg hR.le _) hh
  simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _)] at hh'
  have he : 1+2/δ = R/r := by dsimp [R,r]; field_simp; ring
  rw [he,div_pow,le_div_iff₀ (pow_pos hr _)]; exact hh'

set_option maxHeartbeats 1000000 in
theorem net (k : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ s : Finset (Space k), (∀ x ∈ s, ‖x‖ = 1) ∧ (s.card : ℝ) ≤ (1+2/δ)^k ∧
      ∀ u : Space k, ‖u‖ = 1 → ∃ v ∈ s, dist u v ≤ δ := by
  classical
  let P (s : Finset (Space k)) := (∀ x ∈ s, ‖x‖ = 1) ∧
    (∀ x ∈ s, ∀ y ∈ s, x ≠ y → δ ≤ dist x y)
  let C : Set ℕ := {n | ∃ s : Finset (Space k), P s ∧ s.card = n}
  have hne : C.Nonempty := ⟨0,∅,by simp [P],rfl⟩
  have hb : BddAbove C := by
    refine ⟨⌈(1+2/δ)^k⌉₊, ?_⟩
    rintro n ⟨s,hs,rfl⟩
    exact_mod_cast (separated_card δ hδ s hs.1 hs.2).trans (Nat.le_ceil _) 
  obtain ⟨s,hs,hmax⟩ := Nat.sSup_mem hne hb
  refine ⟨s,hs.1,separated_card δ hδ s hs.1 hs.2,?_⟩
  intro u hu
  by_contra! hf
  have hnot : u ∉ s := fun h => by have hh := hf u h; simp at hh; linarith
  have hnew : P (insert u s) := by
    constructor
    · intro x hx; rcases Finset.mem_insert.mp hx with rfl|hx
      · exact hu
      · exact hs.1 _ hx
    · intro x hx y hy hxy
      by_cases hxu : x = u
      · subst x
        exact (hf y (Finset.mem_of_mem_insert_of_ne hy (Ne.symm hxy))).le
      · have hx' := Finset.mem_of_mem_insert_of_ne hx hxu
        by_cases hyu : y = u
        · subst y; rw [dist_comm]; exact (hf x hx').le
        · exact hs.2 x hx' y (Finset.mem_of_mem_insert_of_ne hy hyu) hxy
  have hi := le_csSup hb (show (insert u s).card ∈ C from ⟨_,hnew,rfl⟩)
  rw [Finset.card_insert_of_notMem hnot,←hmax] at hi
  omega
end
end PrincipalNet

open Set MeasureTheory Real Metric OMA.S_mo_222532
open scoped ENNReal
namespace PrincipalBounds
noncomputable section
variable {k d : ℕ} {Ω : Type} [MeasurableSpace Ω]

theorem fixed (P : Measure Ω) (V : Submodule ℝ (Space d))
    (Z : Ω → UnitS d) (hZ : MeasurePreserving Z P (((surface d) univ)⁻¹ • surface d))
    {p q : ℝ} (hp : 0 < p) (hp' : p < 1) (hq : 0 < q) (hq' : q < 1) :
    P {ω | (q-p)*(q-‖V.starProjection (Z ω : Space d)‖^2) ≤ 0} ≤
      tailFactor (Module.finrank ℝ V) (Module.finrank ℝ Vᗮ) p q := by
  let S : Set (UnitS d) := {u | (q-p)*(q-‖V.starProjection (u : Space d)‖^2) ≤ 0}
  have hS : MeasurableSet S := (isClosed_le (by fun_prop) continuous_const).measurableSet
  change P (Z ⁻¹' S) ≤ _
  rw [hZ.measure_preimage hS.nullMeasurableSet,Measure.smul_apply,smul_eq_mul]
  let D := ENNReal.ofReal (sqrt (p/q)^Module.finrank ℝ V * sqrt ((1-p)/(1-q))^Module.finrank ℝ Vᗮ)
  have hD : D ≠ 0 := by dsimp [D]; apply ne_of_gt; apply ENNReal.ofReal_pos.mpr; positivity
  have hd' : D ≠ ⊤ := ENNReal.ofReal_ne_top
  have h := SphericalProjection.spherical_tail V (volume : Measure (Space d)) p q hp hp' hq hq'
  change D * surface d S ≤ surface d univ at h
  change _ ≤ D⁻¹
  rw [←one_div D,ENNReal.le_div_iff_mul_le (Or.inl hD) (Or.inl hd')]
  calc
    _ = ((surface d) univ)⁻¹ * (D * surface d S) := by ac_rfl
    _ ≤ ((surface d) univ)⁻¹ * surface d univ := by gcongr
    _ ≤ 1 := ENNReal.inv_mul_le_one _

theorem deterministic (A : Space k →L[ℝ] Space d) (s : Finset (Space k)) {lo hi δ : ℝ}
    (_hlo : 0 ≤ lo) (hhi : 0 ≤ hi) (hδ : 0 < δ) (hδ' : δ < 1)
    (hnet : ∀ u : Space k, ‖u‖ = 1 → ∃ v ∈ s, dist u v ≤ δ)
    (hgood : ∀ v ∈ s, lo ≤ ‖A v‖ ∧ ‖A v‖ ≤ hi) :
    ∀ u : Space k, ‖u‖=1 → lo - δ * hi / (1-δ) ≤ ‖A u‖ := by
  have close (u : Space k) (hu : ‖u‖=1) :
      ∃ v ∈ s, |‖A u‖ - ‖A v‖| ≤ ‖A‖ * δ := by
    obtain ⟨v,hv,huv⟩ := hnet u hu
    refine ⟨v,hv,(abs_norm_sub_norm_le (A u) (A v)).trans ?_⟩
    rw [←map_sub]; exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using huv) (norm_nonneg _))
  have hA : ‖A‖ ≤ hi + ‖A‖*δ := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro u hu
    obtain ⟨v,hv,hab⟩ := close u hu
    linarith [(abs_le.mp hab).2,(hgood v hv).2]
  have hh : 0 < 1-δ := by linarith
  have hA' : ‖A‖ ≤ hi/(1-δ) := (le_div_iff₀ hh).mpr (by linarith)
  intro u hu
  obtain ⟨v,hv,hab⟩ := close u hu
  have step := mul_le_mul_of_nonneg_right hA' hδ.le
  rw [show δ*hi/(1-δ) = hi/(1-δ)*δ by ring]
  linarith [(abs_le.mp hab).1,(hgood v hv).1]

end
end PrincipalBounds

open Set MeasureTheory Metric OMA.S_mo_222532
open scoped Pointwise ENNReal
namespace PrincipalHaar
noncomputable def sphereMap {n : ℕ} (T : Space n ≃ₗᵢ[ℝ] Space n) (z : UnitS n) : UnitS n :=
  ⟨T z, mem_sphere_zero_iff_norm.mpr (T.norm_map _ |>.trans (mem_sphere_zero_iff_norm.mp z.property))⟩

theorem sphereMap_preserving {n : ℕ} (T : Space n ≃ₗᵢ[ℝ] Space n) :
    MeasurePreserving (sphereMap T) (volume : Measure (Space n)).toSphere
      (volume : Measure (Space n)).toSphere := by
  have hm : Measurable (sphereMap T) := by
    apply Continuous.measurable
    exact (T.continuous.comp continuous_subtype_val).subtype_mk _
  refine ⟨hm, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs, Measure.toSphere_apply' _ (hm hs), Measure.toSphere_apply' _ hs]
  congr 1
  have hcone : Ioo (0 : ℝ) 1 • (Subtype.val '' (sphereMap T ⁻¹' s)) =
      T ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext v
    constructor
    · rintro ⟨r,hr,_,⟨u,hu,rfl⟩,rfl⟩
      exact ⟨r,hr,_,⟨sphereMap T u,hu,rfl⟩,(T.map_smul r u).symm⟩
    · rintro ⟨r,hr,_,⟨u,hu,rfl⟩,he⟩
      refine ⟨r,hr,_,⟨sphereMap T.symm u,?_,rfl⟩,T.injective ?_⟩
      · change sphereMap T (sphereMap T.symm u) ∈ s
        convert hu using 1
        apply Subtype.ext
        exact T.apply_symm_apply _
      · simpa [sphereMap] using he
  rw [hcone]
  exact T.measurePreserving.measure_preimage_emb T.toHomeomorph.measurableEmbedding _

abbrev Rot (d : ℕ) := Space d ≃ₗᵢ[ℝ] Space d

/-- Right Haar invariance makes the evaluation law independent of the input
unit vector. Averaging that input over surface measure identifies the law. -/
theorem direction_law {d : ℕ} [MeasurableSpace (Rot d)] [MeasurableMul (Rot d)]
    (P : Measure (Rot d)) [IsProbabilityMeasure P] [P.IsMulRightInvariant]
    (hm : Measurable (fun pair : Rot d × UnitS d => sphereMap pair.1 pair.2))
    (u : UnitS d) :
    MeasurePreserving (fun R : Rot d => sphereMap R u) P (((surface d) univ)⁻¹ • surface d) := by
  let σ := surface d
  let : IsFiniteMeasure σ := by dsimp [σ,surface]; infer_instance
  have hσ : σ univ ≠ 0 := by
    have : Nontrivial (Space d) := ⟨⟨(u:Space d),0, fun h => by
      have hh := mem_sphere_zero_iff_norm.mp u.property; simp [h] at hh⟩⟩
    change (volume : Measure (Space d)).toSphere univ ≠ 0
    rw [Measure.toSphere_apply_univ]
    exact mul_ne_zero (by exact_mod_cast (Module.finrank_pos (R:=ℝ) (M:=Space d)).ne') (measure_ball_pos _ _ zero_lt_one).ne'
  have hev (z : UnitS d) : Measurable (fun R : Rot d => sphereMap R z) := hm.comp (measurable_id.prodMk measurable_const)
  refine ⟨hev u,Measure.ext fun S hS => ?_⟩
  rw [Measure.map_apply (hev u) hS,Measure.smul_apply,smul_eq_mul]
  let A := (fun pair : Rot d × UnitS d => sphereMap pair.1 pair.2) ⁻¹' S
  have hA : MeasurableSet A := hm hS
  let C := P ((fun R : Rot d => sphereMap R u) ⁻¹' S)
  have same (z : UnitS d) : P ((fun R : Rot d => sphereMap R z) ⁻¹' S) = C := by
    let Q : Rot d := (ℝ ∙ ((u:Space d)-(z:Space d)))ᗮ.reflection
    have hQ : Q (u:Space d) = z := Submodule.reflection_sub ((mem_sphere_zero_iff_norm.mp u.property).trans (mem_sphere_zero_iff_norm.mp z.property).symm)
    have hset : ((fun R : Rot d => sphereMap R z) ⁻¹' S) =
        (fun R : Rot d => R*Q) ⁻¹' ((fun R : Rot d => sphereMap R u) ⁻¹' S) := by
      ext R; change sphereMap R z ∈ S ↔ sphereMap (R*Q) u ∈ S
      have heq : sphereMap (R*Q) u = sphereMap R z := by
        apply Subtype.ext; change R (Q (u:Space d)) = R (z:Space d); rw [hQ]
      rw [heq]
    rw [hset]; exact (measurePreserving_mul_right P Q).measure_preimage ((hev u hS).nullMeasurableSet)
  have hh : σ S = C * σ univ := calc
    σ S = (P.prod σ) A := by
      rw [Measure.prod_apply hA]
      have he (R : Rot d) : σ (Prod.mk R ⁻¹' A) = σ S :=
        (sphereMap_preserving R).measure_preimage hS.nullMeasurableSet
      simp_rw [he]; simp
    _ = C * σ univ := by
      rw [Measure.prod_apply_symm hA]
      have he (z : UnitS d) : P ((fun R => (R,z)) ⁻¹' A) = C := same z
      simp_rw [he]; rw [lintegral_const]
  change C = (σ univ)⁻¹ * σ S
  rw [hh,mul_left_comm,ENNReal.inv_mul_cancel hσ (measure_ne_top _ _),mul_one]
end PrincipalHaar

open Real MeasureTheory Set
open scoped Pointwise
namespace JacobiGap
noncomputable section
abbrev Coords (r : ℕ) := Fin r → ℝ
def box (r : ℕ) (c : ℝ) : Set (Coords r) := {x | ∀ i, x i ∈ Icc 0 c}
def weight {r : ℕ} (b : ℝ) (x : Coords r) :=
  (∏ i, (x i)^b) * ∏ i, ∏ j ∈ Finset.Iio i, |x i - x j|

theorem weight_scale {r : ℕ} (b : ℝ) (x : Coords r) (hx : x ∈ box r 1) {c : ℝ} (hc : 0 < c) :
    weight b (c • x) = ((c^b)^r * ∏ i : Fin r, c^(i:ℕ)) * weight b x := by
  have h (i : Fin r) : ((c • x) i)^b = c^b * (x i)^b := Real.mul_rpow hc.le (hx i).1
  have g (i j : Fin r) : |(c • x) i - (c • x) j| = c * |x i-x j| := by
    change |c*x i-c*x j| = _; rw [←mul_sub,abs_mul,abs_of_pos hc]
  simp only [weight,h,g,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Fin.card_Iio]
  ring

/-- Exact tail-to-total mass identity for the real Jacobi law with zero
exponent at the lower endpoint. In the variables x = 1 - eigenvalue,
the smallest-eigenvalue event is a box of side c. -/
theorem gap_one_mass (r : ℕ) (b : ℝ) {c : ℝ} (hc : 0 < c) :
    (∫ x in box r c, weight b x) =
      (c^r * (c^b)^r * ∏ i : Fin r, c^(i:ℕ)) * ∫ x in box r 1, weight b x := by
  have hbox : c • box r 1 = box r c := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩ i
      change 0 ≤ c*y i ∧ c*y i ≤ c
      exact ⟨mul_nonneg hc.le (hy i).1,mul_le_of_le_one_right hc.le (hy i).2⟩
    · intro hx
      refine ⟨c⁻¹ • x,?_,by simp [smul_smul,hc.ne']⟩
      intro i
      change 0 ≤ c⁻¹*x i ∧ c⁻¹*x i ≤ 1
      exact ⟨mul_nonneg (inv_nonneg.mpr hc.le) (hx i).1, by rw [←div_eq_inv_mul]; exact (div_le_one hc).mpr (hx i).2⟩
  have he := (volume : Measure (Coords r)).setIntegral_comp_smul_of_pos (weight (r:=r) b) (box r 1) hc
  rw [hbox] at he
  have hmeas : MeasurableSet (box r 1) := by
    change MeasurableSet {x : Coords r | ∀ i, x i ∈ Icc 0 1}
    rw [show {x : Coords r | ∀ i, x i ∈ Icc 0 1} = ⋂ i, (fun x : Coords r => x i) ⁻¹' Icc 0 1 by ext x; simp]
    exact MeasurableSet.iInter (fun i => (measurable_pi_apply i) measurableSet_Icc)
  rw [setIntegral_congr_fun hmeas (fun x hx => weight_scale b x hx hc),integral_const_mul] at he
  simp only [Module.finrank_pi,Fintype.card_fin,smul_eq_mul] at he
  field_simp [hc.ne'] at he
  linear_combination -he
end
end JacobiGap

open Set MeasureTheory Real Metric OMA.S_mo_222532
open scoped ENNReal
theorem PrincipalBounds.sampled : ∀ (k d : ℕ) (V : Submodule ℝ (Space d)) (Ω : Type) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (U : Ω → Space k →ₗᵢ[ℝ] Space d),
    0 < k → k ≤ Module.finrank ℝ V →
    (∀ u : UnitS k, MeasurePreserving (fun ω => point (U ω) u) P
      (((surface d) univ)⁻¹ • surface d)) →
    ∀ p lo hi δ : ℝ, 0 < lo → lo < p → p < hi → hi < 1 → 0 < δ → δ < 1 →
    P {ω | ∃ u : UnitS k, ‖V.starProjection (U ω (u:Space k))‖ <
      sqrt lo - δ * sqrt hi / (1-δ)} ≤
      ENNReal.ofReal ((1+2/δ)^k) * (tailFactor (Module.finrank ℝ V) (Module.finrank ℝ Vᗮ) p lo +
        tailFactor (Module.finrank ℝ V) (Module.finrank ℝ Vᗮ) p hi) := by
  intro k d V Ω _ P _ U _ _ hU p lo hi δ hlo hlp hph hhi hδ hδ'
  classical
  obtain ⟨N,hNs,hcard,hnet⟩ := PrincipalNet.net k δ hδ
  let B (v : Space k) (q : ℝ) := {ω | (q-p)*(q-‖V.starProjection (U ω v)‖^2) ≤ 0}
  let T := fun q => tailFactor (Module.finrank ℝ V) (Module.finrank ℝ Vᗮ) p q
  have hfixed (v : Space k) (hv : v ∈ N) (q : ℝ) (hq : 0 < q) (hq' : q < 1) :
      P (B v q) ≤ T q := by
    let u : UnitS k := ⟨v,mem_sphere_zero_iff_norm.mpr (hNs v hv)⟩
    exact PrincipalBounds.fixed P V _ (hU u) (hlo.trans hlp) (hph.trans hhi) hq hq'
  have hsub : {ω | ∃ u : UnitS k, ‖V.starProjection (U ω (u:Space k))‖ <
        sqrt lo - δ * sqrt hi / (1-δ)} ⊆ ⋃ v ∈ N, B v lo ∪ B v hi := by
    rintro ω ⟨u,hu⟩
    by_contra h
    have hgood (v : Space k) (hv : v ∈ N) : sqrt lo ≤ ‖V.starProjection (U ω v)‖ ∧
        ‖V.starProjection (U ω v)‖ ≤ sqrt hi := by
      have hvb : ω ∉ B v lo ∪ B v hi := fun hh => h (mem_iUnion₂.mpr ⟨v,hv,hh⟩)
      have hl : 0 < (lo-p)*(lo-‖V.starProjection (U ω v)‖^2) := lt_of_not_ge fun bad => hvb (Or.inl bad)
      have hr : 0 < (hi-p)*(hi-‖V.starProjection (U ω v)‖^2) := lt_of_not_ge fun bad => hvb (Or.inr bad)
      have h1 := (mul_pos_iff.mp hl).resolve_left (fun w => (by linarith : ¬0<lo-p) w.1)
      have h2 := (mul_pos_iff.mp hr).resolve_right (fun w => (by linarith : ¬hi-p<0) w.1)
      constructor
      · exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _,by linarith [h1.2]⟩
      · exact Real.le_sqrt_of_sq_le (by linarith [h2.2])
    exact hu.not_ge (PrincipalBounds.deterministic (V.starProjection.comp (U ω).toContinuousLinearMap)
      N (Real.sqrt_nonneg lo) (Real.sqrt_nonneg hi) hδ hδ' hnet hgood u (mem_sphere_zero_iff_norm.mp u.property))
  calc
    _ ≤ P (⋃ v ∈ N, B v lo ∪ B v hi) := measure_mono hsub
    _ ≤ ∑ v ∈ N, P (B v lo ∪ B v hi) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _v ∈ N, (T lo + T hi) := Finset.sum_le_sum fun v hv =>
      (measure_union_le _ _).trans (add_le_add (hfixed v hv lo hlo (hlp.trans (hph.trans hhi)))
        (hfixed v hv hi (hlo.trans (hlp.trans hph)) hhi))
    _ = N.card * (T lo + T hi) := by simp [mul_add]
    _ ≤ _ := by
      apply mul_le_mul_left
      simpa using ENNReal.ofReal_le_ofReal hcard

theorem OMA.solution : type_of% @OMA.S_mo_222532.main := by
  intro k d V _ _ P _ _ U hk hkm hm
  apply PrincipalBounds.sampled k d V (Rot d) P (fun R => R.toLinearIsometry.comp U) hk hkm
  intro u
  exact PrincipalHaar.direction_law P hm (point U u)
