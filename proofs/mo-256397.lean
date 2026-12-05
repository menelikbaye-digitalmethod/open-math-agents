import OMAStatements.S_mo_256397
import Mathlib

namespace OMA.S_mo_256397
open Set MeasureTheory Real Filter Metric
open scoped ENNReal Topology InnerProductSpace Pointwise
noncomputable section
variable {d n : ℕ}

def north (d : ℕ) : Sphere d := ⟨EuclideanSpace.single 0 1,by simp [mem_sphere_zero_iff_norm]⟩

def direction (x : Space d) : Sphere d :=
  if hx : x = 0 then north d else ⟨‖x‖⁻¹ • x,by simp [mem_sphere_zero_iff_norm,norm_smul,hx]⟩

theorem direction_meas : Measurable (@direction d) := by
  apply Measurable.subtype_mk
  change Measurable (fun x : Space d => ((direction x : Sphere d) : Space d))
  have e : (fun x : Space d => ((direction x : Sphere d) : Space d)) =
      (fun x => if x = 0 then (north d : Space d) else ‖x‖⁻¹ • x) := by
    funext x; by_cases h : x = 0 <;> simp [direction,h]
  rw [e]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)

theorem cone (s : Set (Sphere d)) :
    Ioo (0:ℝ) 1 • (Subtype.val '' s) =
      (direction ⁻¹' s ∩ ball (0:Space d) 1) \ {0} := by
  ext x
  constructor
  · rintro ⟨r,hr,_,⟨u,hu,rfl⟩,rfl⟩
    have hn : ‖(u : Space d)‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
    have hl : ‖r • (u : Space d)‖ = r := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr.1,hn,mul_one]
    have hne : r • (u : Space d) ≠ 0 := by intro h; rw [h,norm_zero] at hl; linarith [hr.1]
    refine ⟨⟨?_,by simpa [mem_ball,dist_zero_right,hl] using hr.2⟩,hne⟩
    suffices direction (r • (u:Space d)) = u by simpa [this] using hu
    apply Subtype.ext
    simp [direction,hne,hl,smul_smul,hr.1.ne']
  · rintro ⟨⟨hs,hx⟩,hne⟩
    have hn : x ≠ 0 := hne
    have hp : 0 < ‖x‖ := norm_pos_iff.mpr hn
    refine ⟨‖x‖,⟨hp,by simpa [mem_ball] using hx⟩,_,⟨direction x,hs,rfl⟩,?_⟩
    simp [direction,hn,smul_smul]

theorem radial_measure (s : Set (Sphere d)) (hs : MeasurableSet s) :
    (volume : Measure (Space d)).toSphere s =
      Module.finrank ℝ (Space d) * (volume.restrict (ball 0 1)).map direction s := by
  rw [Measure.toSphere_apply' _ hs, cone,measure_sdiff_null (measure_singleton _),
    Measure.map_apply direction_meas hs,Measure.restrict_apply (direction_meas hs)]

def slot {q : ℕ} (hq : 0 < q) (x : ℝ) : Fin q :=
  ⟨min (q-1) ⌊(q:ℝ)*((x+1)/2)⌋₊,lt_of_le_of_lt (min_le_left ..) (by omega)⟩

theorem slot_meas {q : ℕ} (hq : 0 < q) : Measurable (slot hq) := by
  let clip (i : ℕ) : Fin q := ⟨min (q-1) i, lt_of_le_of_lt (min_le_left ..) (by omega)⟩
  exact (measurable_of_countable (f := clip)).comp (by fun_prop :
    Measurable (fun x : ℝ => ⌊(q:ℝ)*((x+1)/2)⌋₊))

theorem cell_mass {q : ℕ} (hq : 0 < q) (i : Fin q) :
    coordinateLaw (slot hq ⁻¹' {i}) = ENNReal.ofReal (2 / (q:ℝ)) := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  have box : Ico (-1:ℝ) 1 =ᵐ[volume] Icc (-1) 1 := Ico_ae_eq_Icc
  have eqn : slot hq ⁻¹' {i} ∩ Ico (-1:ℝ) 1 =
      Ico (2*(i:ℝ)/q-1) (2*((i:ℝ)+1)/q-1) := by
    ext x
    have hi : (i:ℝ) + 1 ≤ q := by exact_mod_cast i.isLt
    have hi0 : 0 ≤ (i:ℝ) := by positivity
    have local_cell (hx : x ∈ Ico (-1:ℝ) 1) :
        slot hq x = i ↔ (i:ℝ) ≤ (q:ℝ)*((x+1)/2) ∧ (q:ℝ)*((x+1)/2) < (i:ℝ)+1 := by
      have h0 : 0 ≤ (q:ℝ)*((x+1)/2) := mul_nonneg hp.le (by linarith [hx.1])
      have h1 : (q:ℝ)*((x+1)/2) < q := by nlinarith [mul_pos hp (sub_pos.mpr hx.2)]
      have hf := (Nat.floor_lt h0).mpr h1
      rw [← Nat.floor_eq_iff h0,Fin.ext_iff]
      simp [slot,min_eq_right (show ⌊(q:ℝ)*((x+1)/2)⌋₊ ≤ q-1 by omega)]
    constructor
    · rintro ⟨hx,hb⟩
      obtain ⟨hl,hu⟩ := (local_cell hb).mp hx
      constructor
      · apply sub_le_iff_le_add.mpr; apply (div_le_iff₀ hp).mpr; linarith
      · apply lt_sub_iff_add_lt.mpr; apply (lt_div_iff₀ hp).mpr; linarith
    · rintro ⟨hl,hu⟩
      have a := (div_le_iff₀ hp).mp (sub_le_iff_le_add.mp hl)
      have b := (lt_div_iff₀ hp).mp (lt_sub_iff_add_lt.mp hu)
      have hb : x ∈ Ico (-1:ℝ) 1 := by
        constructor
        · by_contra! hh; nlinarith [mul_neg_of_neg_of_pos (show x+1 < 0 by linarith) hp]
        · by_contra! hh; nlinarith [mul_nonneg (show 0 ≤ x-1 by linarith) hp.le]
      exact ⟨(local_cell hb).mpr ⟨by linarith,by linarith⟩,hb⟩
  rw [show coordinateLaw = volume.restrict (Ico (-1:ℝ) 1) from Measure.restrict_congr_set box.symm,
    Measure.restrict_apply ((slot_meas hq) (measurableSet_singleton _)),eqn,Real.volume_Ico]
  congr 1
  ring

def encode {d q : ℕ} (hq : 0 < q) (x : Coordinates d) : Grid d q := fun j => slot hq (x j)

theorem encode_meas {d q : ℕ} (hq : 0 < q) : Measurable (encode (d:=d) hq) :=
  measurable_pi_lambda _ fun j => (slot_meas hq).comp (measurable_pi_apply j)

theorem vector_mass {d q : ℕ} (hq : 0 < q) (a : Grid d q) :
    cube d (encode hq ⁻¹' {a}) = (ENNReal.ofReal (2 / (q:ℝ)))^(d+1) := by
  have pre : encode hq ⁻¹' {a} = pi univ fun j => slot hq ⁻¹' {a j} := by
    ext x; simp [encode,funext_iff]
  rw [pre,Measure.pi_pi]
  simp [cell_mass hq]

theorem midpoint_close {q : ℕ} (hq : 0 < q) {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    |x - midpoint (slot hq x)| ≤ 1/(q:ℝ) := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  let z := (q:ℝ)*((x+1)/2)
  have hz : 0 ≤ z := mul_nonneg hp.le (by linarith [hx.1])
  have hz' : z ≤ q := by dsimp [z]; nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hx.2)]
  have b : (slot hq x : ℝ) ≤ z ∧ z ≤ (slot hq x : ℝ)+1 := by
    unfold slot
    simp only [Nat.cast_min, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    constructor
    · exact (min_le_right ..).trans (Nat.floor_le hz)
    · rw [← min_add_add_right]; exact le_min (by linarith) (Nat.lt_floor_add_one z).le
  rcases b with ⟨hl,hu⟩
  dsimp [z] at hl hu
  rw [abs_le]; unfold midpoint; constructor <;> field_simp <;> linarith

theorem midpoint_range {q : ℕ} (a : Fin q) : midpoint a ∈ Icc (-1:ℝ) 1 := by
  have hp : (0:ℝ) < q := by exact_mod_cast (Nat.zero_lt_of_lt a.isLt)
  have hi : (a:ℝ)+1 ≤ q := by exact_mod_cast a.isLt
  constructor <;> dsimp [midpoint]
  · linarith [div_nonneg (show 0 ≤ 2*(a:ℝ)+1 by positivity) hp.le]
  · apply sub_le_iff_le_add.mpr; apply (div_le_iff₀ hp).mpr; linarith

abbrev radius (d : ℕ) : ℝ := √(d+1:ℝ)

theorem norm_coords {d : ℕ} {x : Space d} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ j, |x j| ≤ c) : ‖x‖ ≤ radius d * c := by
  have bound : ∑ j, (x j)^2 ≤ ∑ _ : Fin (d+1), c^2 :=
    Finset.sum_le_sum fun j _ => sq_le_sq.mpr ((h j).trans_eq (abs_of_nonneg hc).symm)
  rw [← EuclideanSpace.real_norm_sq_eq] at bound
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at bound
  have hh := Real.sq_sqrt (show 0 ≤ (d:ℝ)+1 by positivity)
  apply le_of_sq_le_sq _ (by positivity : 0 ≤ radius d * c)
  simpa only [mul_pow,radius,hh] using bound

theorem vec_norm {d : ℕ} {x : Coordinates d} (hx : ∀ j, x j ∈ Icc (-1:ℝ) 1) :
    ‖vec x‖ ≤ radius d := by
  simpa using norm_coords (x:=vec x) zero_le_one (fun j => abs_le.mpr (hx j))

theorem center_norm {d q : ℕ} (a : Grid d q) : ‖center a‖ ≤ radius d :=
  vec_norm fun j => midpoint_range (a j)

theorem vec_error {d q : ℕ} (hq : 0 < q) {x : Coordinates d} (hx : ∀ j, x j ∈ Icc (-1:ℝ) 1) :
    ‖vec x - center (encode hq x)‖ ≤ radius d * (1/(q:ℝ)) :=
  norm_coords (by positivity) fun j => midpoint_close hq (hx j)

theorem bilinear_errors {d : ℕ} {x y u v : Space d} {R e : ℝ}
    (hx : ‖x‖ ≤ R) (hv : ‖v‖ ≤ R) (hu : ‖x-u‖ ≤ e) (hy : ‖y-v‖ ≤ e) :
    |⟪x,y⟫_ℝ-⟪u,v⟫_ℝ| ≤ 2*R*e ∧ |‖x‖*‖y‖-‖u‖*‖v‖| ≤ 2*R*e := by
  have hR := (norm_nonneg x).trans hx
  have he := (norm_nonneg (x-u)).trans hu
  have a := mul_le_mul hx hy (norm_nonneg _) hR
  have b := mul_le_mul hu hv (norm_nonneg _) he
  constructor
  · rw [show ⟪x,y⟫_ℝ-⟪u,v⟫_ℝ = ⟪x,y-v⟫_ℝ + ⟪x-u,v⟫_ℝ by rw [inner_sub_right,inner_sub_left]; ring]
    linarith [abs_add_le ⟪x,y-v⟫_ℝ ⟪x-u,v⟫_ℝ,abs_real_inner_le_norm x (y-v),abs_real_inner_le_norm (x-u) v]
  · rw [show ‖x‖*‖y‖-‖u‖*‖v‖ = ‖x‖*(‖y‖-‖v‖)+(‖x‖-‖u‖)*‖v‖ by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (norm_nonneg x),abs_of_nonneg (norm_nonneg v)]
    linarith [mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le y v) (norm_nonneg x),
      mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le x u) (norm_nonneg v)]

theorem measure_converges {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (S : Set X) (T : ℕ → Set X) (hs : MeasurableSet S) (ht : ∀ q, MeasurableSet (T q))
    (h : ∀ᵐ x ∂μ, ∀ᶠ q in atTop, x ∈ T q ↔ x ∈ S) :
    Tendsto (fun q => μ.real (T q)) atTop (𝓝 (μ.real S)) := by
  let one : X → ℝ := fun _ => 1
  have dc := tendsto_integral_of_dominated_convergence (μ:=μ)
    (F:=fun q => (T q).indicator one) (f:=S.indicator one) one
    (fun q => (stronglyMeasurable_const.indicator (ht q)).aestronglyMeasurable)
    (integrable_const 1)
    (fun q => ae_of_all _ fun x => by by_cases hx : x ∈ T q <;> simp [hx,one])
    (by
      filter_upwards [h] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [hx] with q hq
      by_cases hsx : x ∈ S <;> simp [hsx,hq,Set.indicator_apply])
  simpa [one,integral_indicator_const,ht,hs] using dc

theorem test_eventually {ι : Type*} (v : ι → ℝ) (w : ℕ → ι → ℝ) (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0))
    (err : ∀ q i, |v i - w q i| ≤ e q) :
    ∀ᶠ q in atTop, (∀ i, w q i ≤ e q) ↔ (∀ i, v i ≤ 0) := by
  by_cases good : ∀ i, v i ≤ 0
  · exact Eventually.of_forall fun q => ⟨fun _ => good, fun _ i => by
      linarith [(abs_le.mp (err q i)).1,good i]⟩
  · obtain ⟨i,hi⟩ := not_forall.mp good
    have hp : 0 < v i := lt_of_not_ge hi
    filter_upwards [he.eventually (gt_mem_nhds (show 0 < v i / 2 by linarith))] with q hq
    refine ⟨fun all => ?_,fun hh => (good hh).elim⟩
    exfalso
    linarith [(abs_le.mp (err q i)).2,all i]

theorem ball_error {d q : ℕ} (hq : 0 < q) {x : Coordinates d} (hx : ∀ j, x j ∈ Icc (-1:ℝ) 1) :
    |‖vec x‖ ^ 2 - ‖center (encode hq x)‖ ^ 2| ≤ slack d q := by
  have h := (bilinear_errors (vec_norm hx) (center_norm (encode hq x))
    (vec_error hq hx) (vec_error hq hx)).2
  rw [show 2*radius d*(radius d*(1/(q:ℝ))) = 2*(radius d)^2/q by ring, radius,
    Real.sq_sqrt (by positivity)] at h
  simpa only [pow_two,slack] using h

def region (d : ℕ) : Set (Coordinates d) := vec ⁻¹' closedBall (0:Space d) 1

def ballMass (d : ℕ) := (cube d).restrict (region d)

def ray {d : ℕ} (x : Coordinates d) := direction (vec x)

theorem vec_meas : Measurable (@vec d) := (PiLp.volume_preserving_toLp (Fin (d+1))).measurable

theorem region_meas (d : ℕ) : MeasurableSet (region d) := vec_meas measurableSet_closedBall

theorem ray_meas : Measurable (@ray d) := direction_meas.comp vec_meas

theorem ball_pushforward (d : ℕ) :
    (ballMass d).map vec = (volume : Measure (Space d)).restrict (ball 0 1) := by
  have sub : region d ⊆ pi univ fun _ : Fin (d+1) => Icc (-1:ℝ) 1 := by
    intro x hx
    have h : ‖vec x‖ ≤ 1 := by simpa [region,mem_closedBall,dist_zero_right] using hx
    exact mem_univ_pi.mpr fun j => abs_le.mp ((PiLp.norm_apply_le (vec x) j).trans h)
  have eqLaw : ballMass d = (volume : Measure (Coordinates d)).restrict (region d) := by
    unfold ballMass cube coordinateLaw
    rw [← Measure.restrict_pi_pi, Measure.restrict_restrict (region_meas d), inter_eq_left.mpr sub]
    rfl
  have ae : (closedBall (0:Space d) 1 : Set _) =ᵐ[volume] ball 0 1 := by
    apply ae_eq_set.mpr
    exact ⟨by rw [closedBall_sdiff_ball]; exact Measure.addHaar_sphere _ _ _,
      by rw [sdiff_eq_empty.mpr ball_subset_closedBall,measure_empty]⟩
  rw [eqLaw,region,← Measure.restrict_map vec_meas measurableSet_closedBall,
    show Measure.map (@vec d) volume = volume from (PiLp.volume_preserving_toLp (Fin (d+1))).map_eq]
  exact Measure.restrict_congr_set ae

theorem area_ray (d : ℕ) : area d =
    (Module.finrank ℝ (Space d) : ℝ≥0∞) • (ballMass d).map ray := by
  have comp : (ballMass d).map ray = ((ballMass d).map vec).map direction :=
    (Measure.map_map direction_meas vec_meas).symm
  rw [comp,ball_pushforward]
  exact Measure.ext fun s hs => (radial_measure s hs)

instance ball_finite : IsFiniteMeasure (ballMass d) := by unfold ballMass; infer_instance

instance area_finite : IsFiniteMeasure (area d) := by unfold area; infer_instance

theorem area_nonzero (d : ℕ) : area d univ ≠ 0 := by
  rw [Ne,Measure.measure_univ_eq_zero]; exact Measure.toSphere_ne_zero _

instance uniform_prob : IsProbabilityMeasure (uniform d) :=
  ⟨by simp [uniform,ENNReal.inv_mul_cancel (area_nonzero d) (measure_ne_top _ _)]⟩

theorem center_iff {L s x : ℝ} (hL : 0 < L) :
    index L s x = 0 ↔ -s ≤ x ∧ x < L-s := by
  rw [index,Int.floor_eq_zero_iff]
  constructor
  · rintro ⟨hl,hu⟩
    exact ⟨by linarith [(le_div_iff₀ hL).mp hl],by linarith [(div_lt_iff₀ hL).mp hu]⟩
  · rintro ⟨hl,hu⟩
    exact ⟨(le_div_iff₀ hL).mpr (by linarith),(div_lt_iff₀ hL).mpr (by linarith)⟩

theorem reflected_coordinate {L s x : ℝ} (hL : 2 ≤ L) (hs : s ∈ Ioo 0 L)
    (hx : x ∈ Icc (-1:ℝ) 1) (h : index L s x ≠ 0) : index L s (-x) = 0 := by
  have hp : 0 < L := by linarith
  have outside : ¬(-s ≤ x ∧ x < L-s) := fun hh => h ((center_iff hp).mpr hh)
  rw [center_iff hp]
  by_cases left : x < -s
  · constructor <;> linarith [hs.1,hx.1]
  · have hh : L-s ≤ x := le_of_not_gt fun hh => outside ⟨le_of_not_gt left,hh⟩
    constructor <;> linarith [hs.2,hx.2]

def flipCell {D : ℕ} (a : Fin D → ℤ) (x : Fin D → ℝ) : Fin D → ℝ :=
  fun j => if a j = 0 then x j else -x j

theorem reflected_cell {D : ℕ} {L : ℝ} (hL : 2 ≤ L) (s : Fin D → ℝ)
    (hs : ∀ j, s j ∈ Ioo 0 L) (a : Fin D → ℤ) (x : Fin D → ℝ)
    (hx : ∀ j, x j ∈ Icc (-1:ℝ) 1) (ha : ∀ j, index L (s j) (x j) = a j) :
    ∀ j, index L (s j) (flipCell a x j) = 0 := by
  intro j
  by_cases h : a j = 0
  · simpa [flipCell,h] using (ha j).trans h
  · simpa [flipCell,h] using reflected_coordinate hL (hs j) (hx j) (fun hh => h ((ha j).symm.trans hh))

def scal (L : ℝ) (y x : Coordinates d) (j : Fin (d+1)) :=
  ((unitVec (vec x)) j + shift L y j)/L

theorem floor_stable {v : ℕ → ℝ} {z : ℝ} (h : Tendsto v atTop (𝓝 z)) (hz : ∀ m : ℤ, z ≠ m) :
    ∀ᶠ q in atTop, ⌊v q⌋ = ⌊z⌋ := by
  have lo := lt_of_le_of_ne (Int.floor_le z) (hz ⌊z⌋).symm
  have hi := Int.lt_floor_add_one z
  filter_upwards [h.eventually (lt_mem_nhds lo),h.eventually (gt_mem_nhds hi)] with q a b
  exact Int.floor_eq_iff.mpr ⟨a.le,b⟩

theorem avoids_grid {L : ℝ} (hL : 0 < L) :
    ∀ᵐ y ∂cube d, ∀ᵐ x ∂cube d, ∀ j, ∀ m : ℤ, scal L y x j ≠ m := by
  have hm (j : Fin (d+1)) (m : ℤ) :
      MeasurableSet {p : Coordinates d × Coordinates d | scal L p.2 p.1 j ≠ m} := by
    apply MeasurableSet.compl
    exact measurableSet_eq_fun (by unfold scal unitVec vec shift; fun_prop) measurable_const
  have ha (j : Fin (d+1)) (m : ℤ) : ∀ᵐ y ∂cube d, ∀ᵐ x ∂cube d, scal L y x j ≠ m := by
    apply (Measure.ae_ae_comm (μ:=cube d) (ν:=cube d) (hm j m)).mp
    apply ae_of_all; intro x
    let v := 2*((m:ℝ) - (unitVec (vec x)) j/L)-1
    have h0 : ∀ᵐ a ∂coordinateLaw, a ≠ v := ae_restrict_of_ae (volume.ae_ne v)
    filter_upwards [(Measure.quasiMeasurePreserving_eval (fun _ : Fin (d+1) => coordinateLaw) j).ae h0] with y hy
    intro eqn
    apply hy
    change y j = v
    unfold scal shift at eqn
    dsimp [v]
    field_simp [hL.ne'] at eqn ⊢
    linarith
  have e : ∀ᵐ y ∂cube d, ∀ j, ∀ m : ℤ, ∀ᵐ x ∂cube d, scal L y x j ≠ m :=
    eventually_all.mpr fun j => ae_all_iff.mpr (ha j)
  filter_upwards [e] with y hy
  exact eventually_all.mpr fun j => ae_all_iff.mpr (hy j)

theorem vec_converges {x : Coordinates d} (hx : ∀ j, x j ∈ Icc (-1:ℝ) 1) :
    Tendsto (fun k => center (encode (Nat.zero_lt_succ k) x)) atTop (𝓝 (vec x)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hlim := (tendsto_const_div_atTop_nhds_zero_nat (radius d)).comp (tendsto_add_atTop_nat 1)
  apply squeeze_zero (fun _ => dist_nonneg) _ hlim
  intro k
  rw [dist_comm,dist_eq_norm]
  simpa only [Function.comp_apply,div_eq_mul_inv,one_mul,Nat.succ_eq_add_one] using vec_error (Nat.zero_lt_succ k) hx

theorem unitVec_cont {x : Space d} (hx : x ≠ 0) : ContinuousAt unitVec x := by
  unfold unitVec
  exact (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hx)).smul continuousAt_id

def rounded {d : ℕ} (k : ℕ) (y : Coordinates d) : Coordinates d :=
  fun j => midpoint (slot (Nat.zero_lt_succ k) (y j))

def cellSet {d : ℕ} (L : ℝ) (s : Coordinates d) (a : Label d) : Set (Coordinates d) :=
  {x | ‖vec x‖^2 ≤ 1 ∧ labelAt L s (vec x) = a}

theorem rounded_tendsto {d : ℕ} {y : Coordinates d} (hy : ∀ j, y j ∈ Icc (-1:ℝ) 1) :
    Tendsto (fun k => rounded k y) atTop (𝓝 y) := by
  apply tendsto_pi_nhds.mpr; intro j
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h := (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp (tendsto_add_atTop_nat 1)
  apply squeeze_zero (fun k => dist_nonneg) _ h
  intro k
  rw [dist_comm,Real.dist_eq]
  simpa only [Function.comp_apply,rounded,Nat.succ_eq_add_one] using midpoint_close (Nat.zero_lt_succ k) (hy j)

theorem label_eventually {d : ℕ} {L : ℝ} (hL : 0 < L) {s x : Coordinates d}
    (hs : ∀ j, s j ∈ Icc (-1:ℝ) 1) (hx : ∀ j, x j ∈ Icc (-1:ℝ) 1)
    (h0 : vec x ≠ 0) (hb : ∀ j, ∀ m : ℤ, scal L s x j ≠ m) :
    ∀ᶠ k in atTop, labelAt L (rounded k s) (center (encode (Nat.zero_lt_succ k) x)) =
      labelAt L s (vec x) := by
  have hu := (unitVec_cont h0).tendsto.comp (vec_converges hx)
  have h (j : Fin (d+1)) : ∀ᶠ k in atTop,
      labelAt L (rounded k s) (center (encode (Nat.zero_lt_succ k) x)) j = labelAt L s (vec x) j := by
    apply floor_stable (hz:=hb j)
    have hj := ((PiLp.continuous_apply 2 (fun _ : Fin (d+1) => ℝ) j).tendsto _).comp hu
    have hj' := tendsto_pi_nhds.mp (rounded_tendsto hs) j
    unfold scal
    exact (hj.add (((hj'.add_const 1).div_const 2).const_mul L)).div_const L
  exact (eventually_all.mpr h).mono fun k hk => funext hk

theorem cube_support (d : ℕ) : ∀ᵐ x ∂cube d, ∀ j, x j ∈ Icc (-1:ℝ) 1 :=
  eventually_all.mpr fun j =>
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin (d+1) => coordinateLaw) j).ae
      (ae_restrict_mem measurableSet_Icc)

theorem cube_nonzero (d : ℕ) : ∀ᵐ x ∂cube d, vec x ≠ 0 := by
  have h : ∀ᵐ t ∂coordinateLaw, t ≠ 0 := ae_restrict_of_ae (volume.ae_ne 0)
  filter_upwards [(Measure.quasiMeasurePreserving_eval (fun _ : Fin (d+1) => coordinateLaw) 0).ae h] with x hx
  intro eqn; apply hx
  exact congrArg (fun y : Space d => y (0:Fin (d+1))) eqn

theorem cell_meas {d : ℕ} (L : ℝ) (s : Coordinates d) (a : Label d) : MeasurableSet (cellSet L s a) := by
  change MeasurableSet ({x : Coordinates d | ‖vec x‖^2 ≤ 1} ∩ {x : Coordinates d | labelAt L s (vec x) = a})
  apply MeasurableSet.inter
  · exact measurableSet_le (by unfold vec; fun_prop) measurable_const
  · apply measurableSet_eq_fun _ measurable_const
    apply measurable_pi_lambda; intro j
    unfold labelAt index unitVec vec; fun_prop

theorem grid_mass {d q : ℕ} (hq : 0 < q) (A : Finset (Grid d q)) :
    (cube d).real (encode hq ⁻¹' (A : Set _)) = A.card * (2/(q:ℝ))^(d+1) := by
  have hm := encode_meas (d:=d) hq
  have mass (a : Grid d q) : ((cube d).map (encode hq)) {a} = (ENNReal.ofReal (2/(q:ℝ)))^(d+1) := by
    rw [Measure.map_apply hm (measurableSet_singleton _),vector_mass]
  rw [Measure.real, ← Measure.map_apply hm A.measurableSet,← sum_measure_singleton]
  simp [mass, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 / (q:ℝ))]

theorem cell_converges {d : ℕ} {L : ℝ} (hL : 0 < L) :
    ∀ᵐ s ∂cube d, ∀ a : Label d, Tendsto (fun k =>
      ((nodeCell (q:=k+1) L (rounded k s) a).card:ℝ)*(2/((k+1:ℕ):ℝ))^(d+1))
      atTop (𝓝 ((cube d).real (cellSet L s a))) := by
  filter_upwards [cube_support d,avoids_grid (d:=d) hL] with s hs bs
  intro a
  let T (k : ℕ) : Set (Coordinates d) := encode (Nat.zero_lt_succ k) ⁻¹' (nodeCell (q:=k+1) L (rounded k s) a : Set _)
  have ht (k : ℕ) : MeasurableSet (T k) := encode_meas (Nat.zero_lt_succ k) (Finset.measurableSet _)
  have he : Tendsto (fun k : ℕ => slack d (k+1)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (2*((d:ℝ)+1))).comp (tendsto_add_atTop_nat 1)
  have h := measure_converges (cube d) (cellSet L s a) T (cell_meas ..) ht (by
    filter_upwards [cube_support d,cube_nonzero d,bs] with x hx h0 hb
    have e := test_eventually (fun _ : Unit => ‖vec x‖^2-1)
      (fun k _ => ‖center (encode (Nat.zero_lt_succ k) x)‖^2-1) _ he
      (fun k _ => by simpa using ball_error (Nat.zero_lt_succ k) hx)
    filter_upwards [e,label_eventually hL hs hx h0 hb] with k hk hl
    simp only [T,mem_preimage,Finset.mem_coe,nodeCell,Finset.mem_filter,Finset.mem_univ,true_and,
      cellSet,mem_ofPred_eq,hl]
    simpa using and_congr (show ‖center (encode (Nat.zero_lt_succ k) x)‖^2-1 ≤ slack d (k+1) ↔
      ‖vec x‖^2 ≤ 1 by simpa only [forall_const,sub_nonpos] using hk) (Iff.rfl (a:=labelAt L s (vec x) = a)))
  simpa only [T,grid_mass] using h

theorem surface_meas (L : ℝ) (s : Coordinates d) (a : Label d) : MeasurableSet (surfaceCell L s a) := by
  let f : Sphere d → Label d := fun u j => index L (shift L s j) ((u : Space d) j)
  have hm : Measurable f := measurable_pi_lambda _ fun j => by dsimp [f,index]; fun_prop
  have eqn : surfaceCell L s a = f ⁻¹' {a} := by ext x; simp [surfaceCell,f,funext_iff]
  rw [eqn]; exact hm (measurableSet_singleton _)

theorem area_cell (L : ℝ) (s : Coordinates d) (a : Label d) :
    (area d) (surfaceCell L s a) = (Module.finrank ℝ (Space d) : ℝ≥0∞) * cube d (cellSet L s a) := by
  rw [area_ray,Measure.smul_apply,smul_eq_mul,Measure.map_apply ray_meas (surface_meas ..)]
  congr 1
  let A := {x : Coordinates d | labelAt L s (vec x) = a}
  have ha : MeasurableSet A := by
    apply measurableSet_eq_fun (g:=fun _ => a) _ measurable_const
    apply measurable_pi_lambda; intro j
    unfold labelAt index unitVec vec; fun_prop
  have hr : ray ⁻¹' surfaceCell L s a =ᵐ[ballMass d] A := by
    have hh : ∀ᵐ x ∂ballMass d, vec x ≠ 0 := ae_restrict_of_ae (cube_nonzero d)
    filter_upwards [hh] with x hx
    apply propext
    change (∀ j, index L (shift L s j) (((direction (vec x) : Sphere d) : Space d) j) = a j) ↔ labelAt L s (vec x) = a
    simp [direction,hx,labelAt,unitVec,funext_iff]
  rw [measure_congr hr,ballMass,Measure.restrict_apply ha]
  congr 1
  ext x; simp [A,region,mem_closedBall,dist_zero_right,cellSet,and_comm]

theorem ball_volume_limit (d : ℕ) : Tendsto (fun k =>
    ((ballNodes d (k+1)).card:ℝ)*(2/((k+1:ℕ):ℝ))^(d+1)) atTop (𝓝 ((cube d).real (region d))) := by
  let T (k : ℕ) : Set (Coordinates d) := encode (Nat.zero_lt_succ k) ⁻¹' (ballNodes d (k+1) : Set _)
  have h := measure_converges (cube d) (region d) T (region_meas d)
    (fun k => encode_meas (Nat.zero_lt_succ k) (Finset.measurableSet _)) (by
    filter_upwards [cube_support d] with x hx
    have he : Tendsto (fun k : ℕ => slack d (k+1)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (2*((d:ℝ)+1))).comp (tendsto_add_atTop_nat 1)
    have e := test_eventually (fun _ : Unit => ‖vec x‖^2-1)
      (fun k _ => ‖center (encode (Nat.zero_lt_succ k) x)‖^2-1) _ he
      (fun k _ => by simpa using ball_error (Nat.zero_lt_succ k) hx)
    simpa [T,ballNodes,region,mem_closedBall,dist_zero_right] using e)
  simpa only [T,grid_mass] using h

theorem scale_area_total (d : ℕ) : (area d).real univ =
    (Module.finrank ℝ (Space d):ℝ)*((cube d).real (region d)) := by
  rw [Measure.real, area_ray,Measure.smul_apply,smul_eq_mul,Measure.map_apply ray_meas MeasurableSet.univ,
    preimage_univ,ballMass,Measure.restrict_apply_univ,ENNReal.toReal_mul,ENNReal.toReal_natCast]
  rfl

theorem fraction_limit {L : ℝ} (hL : 0 < L) : ∀ᵐ s ∂cube d, ∀ a : Label d,
    Tendsto (fun k => ratio (q:=k+1) L (rounded k s) a) atTop (𝓝 ((uniform d).real (surfaceCell L s a))) := by
  have hc : (Module.finrank ℝ (Space d):ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R:=ℝ) (M:=Space d)).ne'
  have hp : (area d).real univ ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨area_nonzero d,measure_ne_top _ _⟩
  have hv : (cube d).real (region d) ≠ 0 := fun h => hp (by rw [scale_area_total,h,mul_zero])
  filter_upwards [cell_converges (d:=d) hL] with s hs
  intro a
  have h := (hs a).div (ball_volume_limit d) hv
  have eqn : (uniform d).real (surfaceCell L s a) =
      (cube d).real (cellSet L s a) / (cube d).real (region d) := by
    rw [uniform,Measure.real,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,
      area_cell,ENNReal.toReal_mul,ENNReal.toReal_natCast]
    rw [← Measure.real,scale_area_total]
    change _ = _ / _
    simp only [← div_eq_inv_mul,mul_div_mul_left _ _ hc,Measure.real]
  rw [eqn]
  apply h.congr; intro k
  exact mul_div_mul_right _ _ (by positivity)

def maxTrue (J : Finset (Label d)) (hJ : J.Nonempty) (L : ℝ) (s : Coordinates d) :=
  J.sup' hJ fun a => (uniform d).real (surfaceCell L s a)

theorem ratio_bound {q : ℕ} (L : ℝ) (s : Coordinates d) (a : Label d) :
    ratio (q:=q) L s a ∈ Icc 0 1 := by
  have inc : nodeCell (q:=q) L s a ⊆ ballNodes d q := by
    intro b hb
    simp only [nodeCell,Finset.mem_filter] at hb
    simp only [ballNodes,Finset.mem_filter]
    exact ⟨hb.1,hb.2.1⟩
  constructor
  · unfold ratio; positivity
  · exact div_le_one_of_le₀ (by exact_mod_cast Finset.card_le_card inc) (by positivity)

theorem max_bound {q : ℕ} (J : Finset (Label d)) (hJ : J.Nonempty) (L : ℝ) (s : Coordinates d) :
    maxGrid (q:=q) J hJ L s ∈ Icc 0 1 := by
  have w := hJ.choose_spec
  exact ⟨(ratio_bound (q:=q) L s hJ.choose).1.trans (Finset.le_sup' _ w),
    Finset.sup'_le _ _ fun a _ => (ratio_bound (q:=q) L s a).2⟩

theorem grid_integral {q : ℕ} (hq : 0 < q) (f : Grid d q → ℝ) :
    (∫ x, f (encode hq x) ∂cube d) = ((2/(q:ℝ))^(d+1)) * ∑ b, f b := by
  have hm := encode_meas (d:=d) hq
  have hi : Integrable f ((cube d).map (encode hq)) := Integrable.of_finite
  rw [← integral_map hm.aemeasurable hi.aestronglyMeasurable,integral_fintype hi]
  have mass (a : Grid d q) : ((cube d).map (encode hq)) {a} = (ENNReal.ofReal (2/(q:ℝ)))^(d+1) := by
    rw [Measure.map_apply hm (measurableSet_singleton _),vector_mass]
  simp only [Measure.real,mass,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity : 0 ≤ 2/(q:ℝ)),smul_eq_mul,Finset.mul_sum]

theorem max_integral_limit {L : ℝ} (hL : 0 < L) (J : Finset (Label d)) (hJ : J.Nonempty) :
    Tendsto (fun k : ℕ => (2/((k+1:ℕ):ℝ))^(d+1) * ∑ b : Grid d (k+1),
      maxGrid (q:=k+1) J hJ L (fun j => midpoint (b j))) atTop
      (𝓝 (∫ s, maxTrue J hJ L s ∂cube d)) := by
  let F (k : ℕ) (s : Coordinates d) := maxGrid (q:=k+1) J hJ L (rounded k s)
  have hm (k : ℕ) : Measurable (F k) := by
    let f (b : Grid d (k+1)) := maxGrid (q:=k+1) J hJ L (fun j => midpoint (b j))
    exact (measurable_of_finite f).comp (encode_meas (Nat.zero_lt_succ k))
  have h := tendsto_integral_of_dominated_convergence (μ:=cube d) (F:=F) (f:=maxTrue J hJ L)
    (fun _ => 1) (fun k => (hm k).aestronglyMeasurable) (integrable_const 1)
    (fun k => ae_of_all _ fun s => by
      have b := max_bound (q:=k+1) J hJ L (rounded k s)
      exact (abs_of_nonneg b.1).le.trans b.2)
    (by
      filter_upwards [fraction_limit (d:=d) hL] with s hs
      exact Tendsto.finset_sup'_nhds_apply hJ fun a _ => hs a)
  apply h.congr
  intro k
  exact grid_integral (Nat.zero_lt_succ k) (fun b => maxGrid (q:=k+1) J hJ L (fun j => midpoint (b j)))

theorem zero_label (d : ℕ) (L : ℝ) : (0 : Label d) ∈ labels d L := by
  apply Finset.mem_Icc.mpr
  constructor <;> intro j <;> change _ ≤ _ <;> simp [Pi.zero_apply,bound] <;> omega

theorem active_label {d : ℕ} {L : ℝ} (hL : 0 < L) (s : Coordinates d)
    (hs : ∀ j, s j ∈ Icc (-1:ℝ) 1) (u : Sphere d) :
    (fun j => index L (shift L s j) ((u : Space d) j)) ∈ labels d L := by
  have hc : 1/L ≤ (⌈1/L⌉₊ : ℝ) := Nat.le_ceil _
  have h (j : Fin (d+1)) :
      -bound L ≤ index L (shift L s j) ((u : Space d) j) ∧
      index L (shift L s j) ((u : Space d) j) ≤ bound L := by
    have hn := (PiLp.norm_apply_le (u:Space d) j).trans (mem_sphere_zero_iff_norm.mp u.property).le
    rw [Real.norm_eq_abs,abs_le] at hn
    have sl : 0 ≤ shift L s j := mul_nonneg hL.le (by linarith [(hs j).1])
    have su : shift L s j ≤ L := by
      dsimp [shift]; nlinarith [mul_nonneg hL.le (sub_nonneg.mpr (hs j).2)]
    let z := (((u:Space d) j)+shift L s j)/L
    have zl : -(1/L) ≤ z := by
      dsimp [z]; rw [← neg_div]; apply (div_le_div_iff_of_pos_right hL).mpr; linarith [hn.1]
    have zu : z ≤ 1/L+1 := by
      dsimp [z]; apply (div_le_iff₀ hL).mpr; field_simp; nlinarith [mul_nonneg hL.le (show 0 ≤ 1+L-((u:Space d) j+shift L s j) by linarith [hn.2])]
    change -bound L ≤ ⌊z⌋ ∧ ⌊z⌋ ≤ bound L
    have hl := Int.lt_floor_add_one z
    have hu := Int.floor_le z
    unfold bound
    constructor
    · exact_mod_cast (show -((⌈1/L⌉₊:ℝ)+2) ≤ (⌊z⌋:ℝ) by linarith)
    · exact_mod_cast (show (⌊z⌋:ℝ) ≤ (⌈1/L⌉₊:ℝ)+2 by linarith)
  exact Finset.mem_Icc.mpr ⟨fun j => (h j).1,fun j => (h j).2⟩

theorem outside_empty {d : ℕ} {L : ℝ} (hL : 0 < L) (s : Coordinates d)
    (hs : ∀ j, s j ∈ Icc (-1:ℝ) 1) {a : Label d} (ha : a ∉ labels d L) :
    surfaceCell L s a = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro u hu
  exact ha ((funext hu) ▸ active_label hL s hs u)

theorem largest_eq {L : ℝ} (hL : 0 < L) (s : Coordinates d) (hs : ∀ j, s j ∈ Icc (-1:ℝ) 1) :
    largest d L s = maxTrue (labels d L) ⟨0,zero_label d L⟩ L s := by
  let J := labels d L
  let f (a : Label d) := (uniform d).real (surfaceCell L s a)
  have ne : J.Nonempty := ⟨0,zero_label d L⟩
  have nonnegative : 0 ≤ J.sup' ne f :=
    le_trans ENNReal.toReal_nonneg (Finset.le_sup' f ne.choose_spec)
  have bd : ∀ a, f a ≤ J.sup' ne f := by
    intro a
    by_cases h : a ∈ J
    · exact Finset.le_sup' f h
    · simpa [f,outside_empty hL s hs h] using nonnegative
  have bdd : BddAbove (range f) := ⟨_,forall_mem_range.mpr bd⟩
  change sSup (range f) = J.sup' ne f
  exact le_antisymm (csSup_le (range_nonempty f) (forall_mem_range.mpr bd))
    (Finset.sup'_le ne f fun a _ => le_csSup bdd (mem_range_self a))

theorem all_sizes (d : ℕ) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun k : ℕ => gridAverage d (k+1) L) atTop
      (𝓝 ((∫ s, largest d L s ∂cube d) / (cube d).real univ)) := by
  let J := labels d L
  let ne : J.Nonempty := ⟨0,zero_label d L⟩
  have h := (max_integral_limit hL J ne).div_const ((2:ℝ)^(d+1))
  have he : (cube d).real univ = (2:ℝ)^(d+1) := by
    norm_num [cube,Measure.real,Measure.pi_univ,coordinateLaw,Measure.restrict_apply_univ,Real.volume_Icc]
  have eqint : (∫ s,largest d L s ∂cube d) = ∫ s,maxTrue J ne L s ∂cube d :=
    integral_congr_ae ((cube_support d).mono fun s hs => largest_eq hL s hs)
  rw [he,eqint]
  apply h.congr
  intro k
  unfold gridAverage
  rw [div_pow]
  dsimp only [J,ne]
  field_simp

def reflect1 (a : ℤ) (x : ℝ) := if a = 0 then x else -x

theorem reflect1_cases (a : ℤ) : reflect1 a = if a = 0 then id else Neg.neg := by
  funext x; by_cases h : a = 0 <;> simp [reflect1,h]

theorem mref (a : ℤ) : Measurable (reflect1 a) := by
  rw [reflect1_cases]; split <;> fun_prop

theorem preserve_reflect1 (a : ℤ) : coordinateLaw.map (reflect1 a) = coordinateLaw := by
  by_cases ha : a = 0
  · simp [reflect1_cases,ha]
  · have hs : Neg.neg ⁻¹' Icc (-1:ℝ) 1 = Icc (-1:ℝ) 1 := by
      ext x; change (-1 ≤ -x ∧ -x ≤ 1) ↔ (-1 ≤ x ∧ x ≤ 1); constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
    simp only [reflect1_cases,ha,if_false,coordinateLaw]
    rw [← hs,← Measure.restrict_map measurable_neg measurableSet_Icc,Measure.map_neg_eq_self,hs]

theorem flip_preserving (a : Label d) : MeasurePreserving (flipCell a) (cube d) (cube d) := by
  have hm (j : Fin (d+1)) := mref (a j)
  refine ⟨measurable_pi_lambda _ (fun j => (hm j).comp (measurable_pi_apply j)),?_⟩
  change (cube d).map (fun (x : Coordinates d) j => reflect1 (a j) (x j)) = cube d
  rw [Measure.pi_map_pi (fun j => (hm j).aemeasurable)]
  simp [preserve_reflect1,cube]

theorem flip_norm (a : Label d) (x : Coordinates d) : ‖vec (flipCell a x)‖ = ‖vec x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_congr rfl; intro j _
  by_cases h : a j = 0 <;> simp [vec,flipCell,h]

theorem flip_unit (a : Label d) (x : Coordinates d) (j : Fin (d+1)) :
    (unitVec (vec (flipCell a x))) j = flipCell a (fun i => unitVec (vec x) i) j := by
  unfold unitVec
  rw [flip_norm]
  by_cases h : a j = 0 <;> simp [vec,flipCell,h]

theorem unit_bounds (x : Space d) (j : Fin (d+1)) : unitVec x j ∈ Icc (-1:ℝ) 1 := by
  apply abs_le.mp
  calc
    _ ≤ ‖unitVec x‖ := PiLp.norm_apply_le (unitVec x) j
    _ ≤ 1 := by by_cases h : x = 0 <;> simp [unitVec,h,norm_smul]

theorem maximal_center {L : ℝ} (hL : 2 ≤ L) (s : Coordinates d)
    (hs : ∀ j, shift L s j ∈ Ioo 0 L) :
    largest d L s = (uniform d).real (surfaceCell L s 0) := by
  have bound (a : Label d) : cube d (cellSet L s a) ≤ cube d (cellSet L s 0) := by
    have incl : cellSet L s a ⊆ flipCell a ⁻¹' cellSet L s 0 := by
      intro x hx
      obtain ⟨hb,hi⟩ := hx
      refine ⟨by simpa [flip_norm] using hb,?_⟩
      apply funext; intro j
      change index L (shift L s j) (unitVec (vec (flipCell a x)) j) = 0
      rw [flip_unit]
      exact reflected_cell hL (shift L s) hs a _ (unit_bounds (vec x)) (fun l => congrFun hi l) j
    exact (measure_mono incl).trans_eq ((flip_preserving a).measure_preimage (cell_meas L s 0).nullMeasurableSet)
  have ub (a : Label d) : (uniform d).real (surfaceCell L s a) ≤ (uniform d).real (surfaceCell L s 0) := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    simp only [uniform,Measure.smul_apply,smul_eq_mul,area_cell]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (bound a) zero_le) zero_le
  exact le_antisymm (csSup_le (range_nonempty _) (forall_mem_range.mpr ub))
    (le_csSup ⟨_,forall_mem_range.mpr ub⟩ (mem_range_self 0))

theorem shift_length {L x : ℝ} (hL : 2 ≤ L) (hx : |x| ≤ 1) :
    coordinateLaw.real {y | index L (L*((y+1)/2)) x = 0} = 2*(1-|x|/L) := by
  have hp : 0 < L := by linarith
  have he : Ico (-1:ℝ) 1 =ᵐ[volume] Icc (-1:ℝ) 1 := Ico_ae_eq_Icc
  have hm : MeasurableSet {y : ℝ | index L (L*((y+1)/2)) x = 0} :=
    measurableSet_eq_fun (by unfold index; fun_prop) measurable_const
  rw [Measure.real,show coordinateLaw = volume.restrict (Ico (-1:ℝ) 1) from Measure.restrict_congr_set he.symm,
    Measure.restrict_apply hm]
  by_cases pos : 0 ≤ x
  · have hset : {y : ℝ | index L (L*((y+1)/2)) x = 0} ∩ Ico (-1:ℝ) 1 = Ico (-1) (1-2*x/L) := by
      ext y
      simp only [mem_inter_iff,mem_ofPred_eq,mem_Ico,center_iff hp]
      have iff : y < 1-2*x/L ↔ x < L-L*((y+1)/2) := by
        rw [lt_sub_comm,div_lt_iff₀ hp]; constructor <;> intro <;> linarith
      rw [iff]
      constructor
      · rintro ⟨⟨_,a⟩,b,_⟩; exact ⟨b,a⟩
      · rintro ⟨a,b⟩
        exact ⟨⟨by nlinarith [mul_nonneg hp.le (show 0 ≤ y+1 by linarith)],b⟩,
          a,by by_contra! h; nlinarith [mul_nonneg hp.le (show 0 ≤ y-1 by linarith)]⟩
    rw [hset,Real.volume_Ico,ENNReal.toReal_ofReal,abs_of_nonneg pos]
    · ring
    · have h := (div_le_iff₀ hp).mpr (show 2*x ≤ 2*L by linarith [(abs_le.mp hx).2])
      linarith
  · have hset : {y : ℝ | index L (L*((y+1)/2)) x = 0} ∩ Ico (-1:ℝ) 1 = Ico (-1-2*x/L) 1 := by
      ext y
      simp only [mem_inter_iff,mem_ofPred_eq,mem_Ico,center_iff hp]
      have iff : -1-2*x/L ≤ y ↔ -(L*((y+1)/2)) ≤ x := by
        rw [sub_le_comm,le_div_iff₀ hp]; constructor <;> intro <;> linarith
      rw [iff]
      constructor
      · rintro ⟨⟨a,_⟩,_,b⟩; exact ⟨a,b⟩
      · rintro ⟨a,b⟩
        exact ⟨⟨a,by nlinarith [mul_pos hp (sub_pos.mpr b)]⟩,
          by by_contra! h; nlinarith [mul_neg_of_pos_of_neg hp (show y+1 < 0 by linarith)],b⟩
    rw [hset,Real.volume_Ico,ENNReal.toReal_ofReal,abs_of_neg (lt_of_not_ge pos)]
    · ring
    · have h := (le_div_iff₀ hp).mpr (show -2*L ≤ 2*x by linarith [(abs_le.mp hx).1])
      linarith

theorem central_mass {L : ℝ} (hL : 2 ≤ L) (u : Sphere d) :
    (cube d).real {s | u ∈ surfaceCell L s 0} = (2:ℝ)^(d+1) * ∏ j, (1-|((u:Space d) j)|/L) := by
  let S (j : Fin (d+1)) := {y : ℝ | index L (L*((y+1)/2)) ((u:Space d) j) = 0}
  have eqn : {s : Coordinates d | u ∈ surfaceCell L s 0} = pi univ S := by ext s; simp [surfaceCell,shift,S]
  rw [eqn,Measure.real,Measure.pi_pi,ENNReal.toReal_prod]
  have term (j : Fin (d+1)) : (coordinateLaw (S j)).toReal = 2*(1-|((u:Space d) j)|/L) := by
    apply shift_length hL
    exact (PiLp.norm_apply_le (u:Space d) j).trans (mem_sphere_zero_iff_norm.mp u.property).le
  calc
    _ = ∏ j, (2:ℝ)*(1-|((u:Space d) j)|/L) := Finset.prod_congr rfl fun j _ => term j
    _ = _ := by simp [Finset.prod_mul_distrib]

theorem large_value {L : ℝ} (hL : 2 ≤ L) :
    (∫ s, largest d L s ∂cube d) / (cube d).real univ =
      ∫ u : Sphere d, ∏ j, (1-|((u:Space d) j)|/L) ∂uniform d := by
  let A : Set (Coordinates d × Sphere d) := {p | p.2 ∈ surfaceCell L p.1 0}
  have measA : MeasurableSet A := by
    let f (p : Coordinates d × Sphere d) (j : Fin (d+1)) :=
      index L (shift L p.1 j) ((p.2:Space d) j)
    have hm : Measurable f := measurable_pi_lambda _ fun j => by dsimp [f,index,shift]; fun_prop
    have eqn : A = f ⁻¹' {0} := by ext p; simp [A,f,surfaceCell,funext_iff]
    rw [eqn]; exact hm (measurableSet_singleton _)
  have hs : ∀ᵐ s ∂cube d, ∀ j, shift L s j ∈ Ioo 0 L := by
    apply eventually_all.mpr; intro j
    have ht : ∀ᵐ t ∂coordinateLaw, t ∈ Ioo (-1:ℝ) 1 := by
      filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae (volume.ae_ne (-1:ℝ)),
        ae_restrict_of_ae (volume.ae_ne (1:ℝ))] with t ht hl hu
      exact ⟨lt_of_le_of_ne ht.1 hl.symm,lt_of_le_of_ne ht.2 hu⟩
    filter_upwards [(Measure.quasiMeasurePreserving_eval (fun _ : Fin (d+1) => coordinateLaw) j).ae ht] with s hh
    have hp : 0 < L := by linarith
    dsimp [shift]
    exact ⟨mul_pos hp (by linarith [hh.1]),by nlinarith [mul_pos hp (sub_pos.mpr hh.2)]⟩
  have eqint : (∫ s, largest d L s ∂cube d) = ∫ s, (uniform d (Prod.mk s ⁻¹' A)).toReal ∂cube d :=
    integral_congr_ae (hs.mono fun s h => maximal_center hL s h)
  have tot : (cube d).real univ = (2:ℝ)^(d+1) := by
    norm_num [cube,Measure.real,Measure.pi_univ,coordinateLaw,Real.volume_Icc]
  rw [eqint,integral_toReal (measurable_measure_prodMk_left measA).aemeasurable (ae_of_all _ fun _ => measure_lt_top _ _),
    ← Measure.prod_apply measA,Measure.prod_apply_symm measA,
    ← integral_toReal (measurable_measure_prodMk_right measA).aemeasurable (ae_of_all _ fun _ => measure_lt_top _ _),tot]
  have term (u : Sphere d) : ((cube d) ((fun x => (x,u)) ⁻¹' A)).toReal =
      (2:ℝ)^(d+1) * ∏ j, (1-|((u:Space d) j)|/L) := central_mass hL u
  simp_rw [term]
  rw [integral_const_mul,mul_div_cancel_left₀ _ (by positivity)]


end
end OMA.S_mo_256397

theorem OMA.solution : type_of% @OMA.S_mo_256397.main := by
  intro d L hL
  exact ⟨OMA.S_mo_256397.all_sizes d hL, OMA.S_mo_256397.large_value⟩
