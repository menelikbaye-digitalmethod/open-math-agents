import OMAStatements.S_mo_330255

/-!
# Projectively countable subsets of the Hilbert cube

Taras Banakh asked this question on MathOverflow (330255). Anton Lipin's
*Relatively functionally countable subsets of products*, arXiv:2403.09785v4,
Theorem 4.1 and Corollary 4.2, imply the positive answer. The proof below
constructs a planar map tailored to the given subset of the Hilbert cube.

Coordinate tests separate points of the subset and never vanish there. At each
stage, a near-identity staircase flattens a countable family of scalar values.
Tangent disks distinguish the signs of the next test. The maps converge
uniformly, and nested disk closures preserve each separation in the limit.
Both real coordinates of the limit have countable image on the given set.
-/

section

open Set MeasureTheory
open scoped ENNReal Topology

namespace Lipin.Coding

/-- A monotone near-identity contraction can be made constant on a neighborhood of
every prescribed point of a countable set, by deleting a short open set from length. -/
theorem staircase (P : Set ℝ) (hP : P.Countable) {ε : ℝ} (he : 0 < ε) :
    ∃ c : ℝ → ℝ, Continuous c ∧ Monotone c ∧ (∀ t, |c t - t| < ε) ∧
      ∀ t ∈ P, ∃ r > 0, ∀ x ∈ Metric.ball t r, c x = c t := by
  have hzero : volume P < ENNReal.ofReal ε := by
    rw [hP.measure_zero volume]
    exact ENNReal.ofReal_pos.mpr he
  obtain ⟨U, hPU, ho, hsmall⟩ := P.exists_isOpen_lt_of_lt _ hzero
  have hfin : volume U ≠ ∞ := ne_top_of_lt (lt_trans hsmall ENNReal.ofReal_lt_top)
  have hsubfin {V : Set ℝ} (hV : V ⊆ U) : volume V ≠ ∞ :=
    ne_top_of_le_ne_top hfin (measure_mono hV)
  let F (t : ℝ) := volume.real (U ∩ Iic t)
  let c (t : ℝ) := t - F t
  have increments {a b : ℝ} (hab : a ≤ b) :
      F b = F a + volume.real (U ∩ Ioc a b) := by
    have hun : (U ∩ Iic a) ∪ (U ∩ Ioc a b) = U ∩ Iic b := by
      ext t
      simp only [mem_union, mem_inter_iff, mem_Iic, mem_Ioc]
      constructor
      · rintro (⟨ht, ha⟩ | ⟨ht, _, hb⟩)
        · exact ⟨ht, ha.trans hab⟩
        · exact ⟨ht, hb⟩
      · rintro ⟨ht, hb⟩
        by_cases ha : t ≤ a
        · exact Or.inl ⟨ht, ha⟩
        · exact Or.inr ⟨ht, lt_of_not_ge ha, hb⟩
    change volume.real (U ∩ Iic b) = _
    rw [← hun]
    exact measureReal_union (Set.disjoint_left.mpr fun _ hx hy => hy.2.1.not_ge hx.2)
      (ho.measurableSet.inter measurableSet_Ioc) (hsubfin inter_subset_left)
      (hsubfin inter_subset_left)
  have bounds {a b : ℝ} (h : a ≤ b) : c a ≤ c b ∧ c b - c a ≤ b - a := by
    have hlen := measureReal_mono (μ := volume) (inter_subset_right (s := U) (t := Ioc a b))
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    rw [Real.volume_real_Ioc_of_le h] at hlen
    have hn := measureReal_nonneg (μ := volume) (s := U ∩ Ioc a b)
    dsimp only [c]
    rw [increments h]
    constructor <;> linarith
  have hm : Monotone c := fun _ _ h => (bounds h).1
  have hd (a b : ℝ) (h : a ≤ b) : dist (c a) (c b) ≤ dist a b := by
    simpa only [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h),
      abs_of_nonpos (sub_nonpos.mpr (hm h)), neg_sub] using (bounds h).2
  have hcont : LipschitzWith 1 c := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simp only [NNReal.coe_one, one_mul]
    rcases le_total a b with h | h
    · exact hd a b h
    · simpa only [dist_comm] using hd b a h
  refine ⟨c, hcont.continuous, hm, ?_, ?_⟩
  · intro t
    have hn : 0 ≤ F t := ENNReal.toReal_nonneg
    have ht : F t ≤ volume.real U := measureReal_mono inter_subset_left hfin
    have he' : volume.real U < ε := by
      simpa only [Measure.real, ENNReal.toReal_ofReal he.le] using
        (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).mpr hsmall
    change |t - F t - t| < ε
    rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_nonneg hn]
    exact ht.trans_lt he'
  · intro t ht
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho t (hPU ht)
    refine ⟨r, hr, fun x hx => ?_⟩
    have flat {a b : ℝ} (hab : a ≤ b) (hI : Ioc a b ⊆ U) : c a = c b := by
      have hi := increments hab
      rw [inter_eq_right.mpr hI, Real.volume_real_Ioc_of_le hab] at hi
      dsimp only [c]
      linarith
    have hx' := Metric.mem_ball.mp hx
    rw [Real.dist_eq, abs_lt] at hx'
    have inside {a : ℝ} (ha : t - r < a) (hb : a < t + r) : a ∈ U := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    rcases le_total x t with h | h
    · exact flat h fun a ha => inside (by linarith [ha.1, hx'.1]) (by linarith [ha.2])
    · exact (flat h fun a ha => inside (by linarith [ha.1]) (by linarith [ha.2, hx'.2])).symm

end Lipin.Coding

end

section

open Set Function Filter Metric
open scoped Topology
namespace Lipin.Coding

private theorem sigmoid_lipschitz : LipschitzWith 1 Real.sigmoid := by
  apply lipschitzWith_of_nnnorm_deriv_le (𝕜 := ℝ) (fun x => (Real.hasDerivAt_sigmoid x).differentiableAt)
  intro x
  change ‖deriv Real.sigmoid x‖ ≤ (1 : ℝ)
  rw [Real.deriv_sigmoid, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.sigmoid_nonneg x)
    (sub_nonneg.mpr (Real.sigmoid_le_one x)))]
  exact (mul_le_mul_of_nonneg_left (by linarith [Real.sigmoid_nonneg x] : 1 - Real.sigmoid x ≤ 1)
    (Real.sigmoid_nonneg x)).trans (by simpa using Real.sigmoid_le_one x)

private theorem sigmoid_shift_le_double {x y : ℝ} (h : y ≤ x + Real.log 2) :
    Real.sigmoid y ≤ 2 * Real.sigmoid x := by
  apply (Real.sigmoid_monotone h).trans
  simp only [Real.sigmoid_def, neg_add, Real.exp_add, Real.exp_neg (Real.log 2),
    Real.exp_log (by norm_num : (0:ℝ) < 2), inv_eq_one_div, mul_one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  ring_nf
  norm_num

/-- Flatten a neighborhood of each prescribed interior point, with both endpoints
fixed, the open interval preserved, and uniformly small displacement. -/
theorem interval_staircase {a b η : ℝ} (hab : a < b) (hη : 0 < η)
    (C : Set ℝ) (hC : C.Countable) :
    ∃ f : ℝ → ℝ, Continuous f ∧ Monotone f ∧ f a = a ∧ f b = b ∧
      MapsTo f (Ioo a b) (Ioo a b) ∧ (∀ x, |f x - x| < η) ∧
      (∀ x ∈ Ioo a b, |f x - x| ≤ min (x-a) (b-x)) ∧
      ∀ x ∈ C ∩ Ioo a b, ∀ᶠ y in 𝓝 x, f y = f x := by
  classical
  have hlen : 0 < b - a := sub_pos.mpr hab
  let q (t : ℝ) : Ioo a b := ⟨a + (b-a) * Real.sigmoid t, by
    constructor
    · linarith [mul_pos hlen (Real.sigmoid_pos t)]
    · linarith [mul_lt_mul_of_pos_left (Real.sigmoid_lt_one t) hlen]⟩
  have qm : StrictMono q := fun x y h => by
    change a + (b-a) * _ < a + (b-a) * _
    exact add_lt_add_right (mul_lt_mul_of_pos_left (Real.sigmoid_strictMono h) hlen) _
  have qs : Surjective q := by
    intro y
    have hr : (y.val - a) / (b-a) ∈ Ioo (0:ℝ) 1 :=
      ⟨div_pos (sub_pos.mpr y.property.1) hlen, (div_lt_one hlen).mpr (by linarith [y.property.2])⟩
    rw [← Real.range_sigmoid] at hr
    obtain ⟨x,hx⟩ := hr
    refine ⟨x, Subtype.ext ?_⟩
    change a + (b-a) * Real.sigmoid x = y.val
    linarith [(eq_div_iff hlen.ne').mp hx]
  let e : ℝ ≃o Ioo a b := qm.orderIsoOfSurjective q qs
  have eqv (x : ℝ) : (e x).val = a + (b-a) * Real.sigmoid x := rfl
  let δ := min (η / (b-a)) (Real.log 2)
  have hδ : 0 < δ := lt_min (div_pos hη hlen) (Real.log_pos (by norm_num))
  let D := (fun t : ℝ => (e t).val) ⁻¹' C
  have hD : D.Countable := hC.preimage (Subtype.val_injective.comp e.injective)
  obtain ⟨c,hc,hm,hclose,hflat⟩ := staircase D hD hδ
  have hsur : Surjective c := hc.surjective (tendsto_atTop.mpr fun M => by
    filter_upwards [eventually_ge_atTop (M+δ)] with x hx
    linarith [(abs_lt.mp (hclose x)).1]) (tendsto_atBot.mpr fun M => by
    filter_upwards [eventually_le_atBot (M-δ)] with x hx
    linarith [(abs_lt.mp (hclose x)).2])
  let F (x : Ioo a b) : Ioo a b := e (c (e.symm x))
  have hFm : Monotone F := e.monotone.comp (hm.comp e.symm.monotone)
  have hFs : Surjective F := e.surjective.comp (hsur.comp e.symm.surjective)
  let f (x : ℝ) : ℝ := if hx : x ∈ Ioo a b then (F ⟨x,hx⟩).val else x
  have hfi (z : Ioo a b) : f z.val = (F z).val := dif_pos z.property
  have hfo {x : ℝ} (hx : x ∉ Ioo a b) : f x = x := dif_neg hx
  have hfm : Monotone f := by
    intro x y hxy
    by_cases hx : x ∈ Ioo a b <;> by_cases hy : y ∈ Ioo a b
    · exact (hfi ⟨x,hx⟩) ▸ (hfi ⟨y,hy⟩) ▸ hFm (show (⟨x,hx⟩ : Ioo a b) ≤ ⟨y,hy⟩ from hxy)
    · rw [hfo hy, hfi ⟨x,hx⟩]
      exact (F ⟨x,hx⟩).property.2.le.trans (le_of_not_gt fun hyb => hy ⟨hx.1.trans_le hxy, hyb⟩)
    · rw [hfo hx, hfi ⟨y,hy⟩]
      exact (le_of_not_gt fun hax => hx ⟨hax, hxy.trans_lt hy.2⟩).trans (F ⟨y,hy⟩).property.1.le
    · simpa only [hfo hx, hfo hy] using hxy
  have hfs : Surjective f := by
    intro y
    by_cases hy : y ∈ Ioo a b
    · obtain ⟨z,hz⟩ := hFs ⟨y,hy⟩
      exact ⟨z.val, (hfi z).trans (congrArg Subtype.val hz)⟩
    · exact ⟨y,hfo hy⟩
  refine ⟨f,hfm.continuous_of_surjective hfs,hfm,hfo (by simp),hfo (by simp),
    fun x hx => (hfi ⟨x,hx⟩) ▸ (F ⟨x,hx⟩).property,?_,?_,?_⟩
  · intro x
    by_cases hx : x ∈ Ioo a b
    · let z : Ioo a b := ⟨x,hx⟩
      let t := e.symm z
      have hval : (e t).val = x := congrArg Subtype.val (e.apply_symm_apply z)
      have hd := sigmoid_lipschitz.dist_le_mul (c t) t
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at hd
      change |f z.val - x| < η
      rw [hfi, show (F z).val = a + (b-a) * Real.sigmoid (c t) from eqv _, ← hval, eqv t]
      rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos hlen]
      exact (mul_le_mul_of_nonneg_left hd hlen.le).trans_lt
        ((lt_div_iff₀ hlen).mp ((hclose t).trans_le (min_le_left _ _)) |> fun h => by simpa [mul_comm] using h)
    · simpa only [hfo hx, sub_self, abs_zero] using hη
  · intro x hx
    let z : Ioo a b := ⟨x,hx⟩
    let t := e.symm z
    have hval : (e t).val = x := congrArg Subtype.val (e.apply_symm_apply z)
    have hshift := abs_lt.mp ((hclose t).trans_le (min_le_right _ _))
    have h1 := sigmoid_shift_le_double (x := t) (y := c t) (by linarith [hshift.2])
    have h2 := sigmoid_shift_le_double (x := -t) (y := -c t) (by linarith [hshift.1])
    rw [Real.sigmoid_neg, Real.sigmoid_neg] at h2
    have h3 := Real.sigmoid_nonneg (c t)
    have h4 := Real.sigmoid_le_one (c t)
    have hlo : |Real.sigmoid (c t) - Real.sigmoid t| ≤ Real.sigmoid t :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hhi : |Real.sigmoid (c t) - Real.sigmoid t| ≤ 1-Real.sigmoid t :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    change |f z.val - x| ≤ min (x-a) (b-x)
    rw [hfi, show (F z).val = a + (b-a) * Real.sigmoid (c t) from eqv _, ← hval, eqv t,
      add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos hlen]
    exact le_min (by linarith [mul_le_mul_of_nonneg_left hlo hlen.le])
      (by linarith [mul_le_mul_of_nonneg_left hhi hlen.le])
  · rintro x ⟨hx,hxi⟩
    let z : Ioo a b := ⟨x,hxi⟩
    let t := e.symm z
    have ht : t ∈ D := by
      change (e (e.symm z)).val ∈ C
      simpa only [e.apply_symm_apply] using hx
    obtain ⟨r,hr,hconst⟩ := hflat t ht
    let V := e.symm ⁻¹' Metric.ball t r
    have hVo : IsOpen V := Metric.isOpen_ball.preimage e.symm.continuous
    have hopen := isOpen_Ioo.isOpenMap_subtype_val V hVo
    have hmem : x ∈ Subtype.val '' V := ⟨z, Metric.mem_ball_self hr, rfl⟩
    filter_upwards [hopen.mem_nhds hmem] with y hy
    obtain ⟨w,hw,rfl⟩ := hy
    rw [hfi w, hfi z]
    exact congrArg (fun v : ℝ => (e v).val) (hconst _ hw)

end Lipin.Coding

end

section

open Set Metric
namespace Lipin.Coding

/-- A continuous displacement that is strictly positive on the chosen plateaus,
bounded by the prescribed budget of that plateau, and vanishes elsewhere. -/
theorem plateau_height {ι : Type*} (V : ι → Set ℝ) (ho : ∀ i, IsOpen (V i))
    (hd : Pairwise fun i j => Disjoint (V i) (V j)) (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) {η : ℝ} (hη : ∀ i, r i ≤ η) :
    ∃ h : ℝ → ℝ, Continuous h ∧
      (∀ i t, t ∈ V i → 0 < h t ∧ h t ≤ r i) ∧
      ∀ t, (∀ i, t ∉ V i) → h t = 0 := by
  let W : Set (ℝ × ℝ) := ⋃ i, V i ×ˢ Set.Ioo (-(r i)) (r i)
  have hW : IsOpen W := isOpen_iUnion (fun i => (ho i).prod isOpen_Ioo)
  have hc : Wᶜ.Nonempty := by
    refine ⟨(0,η), ?_⟩
    intro h
    obtain ⟨i, _, hu⟩ := mem_iUnion.mp h
    exact (hη i).not_gt hu.2
  refine ⟨fun t => infDist (t,0) Wᶜ, (continuous_infDist_pt _).comp
    (continuous_id.prodMk continuous_const), ?_, ?_⟩
  · intro i t ht
    have hinside : (t,(0:ℝ)) ∈ W := mem_iUnion.mpr ⟨i, ht, neg_lt_zero.mpr (hr i), hr i⟩
    have hout : (t,r i) ∈ Wᶜ := by
      rintro hm
      obtain ⟨j,hj,hv⟩ := mem_iUnion.mp hm
      by_cases eq : i = j
      · subst j
        exact hv.2.false
      · exact Set.disjoint_left.mp (hd eq) ht hj
    constructor
    · apply (infDist_pos_iff_notMem_closure hc).mp
      rw [hW.isClosed_compl.closure_eq]
      exact fun h => h hinside
    · simpa [dist_prod_same_left, Real.dist_eq, abs_of_pos (hr i)] using
        (infDist_le_dist_of_mem (x := (t,(0:ℝ))) hout)
  · intro t ht
    apply infDist_zero_of_mem
    intro hm
    obtain ⟨i,hi,_⟩ := mem_iUnion.mp hm
    exact ht i hi

end Lipin.Coding

end

section

open Set Filter
open scoped Topology
namespace Lipin.Coding

/-- Prepare the roots of the child segments before allocating their protective tangent
disks. The vertical displacement is built only after their radii have been chosen. -/
theorem scalar_split {R η : ℝ} (hR : 0 < R) (hη : 0 < η)
    (C : Set ℝ) (hC : C.Countable) :
    ∃ (Q : Set ℝ), Q.Countable ∧ (∀ q ∈ Q, |q| < R) ∧
    ∀ (r : Q → ℝ), (∀ q, 0 < r q) → (∀ q, r q ≤ η) →
      ∃ c h : ℝ → ℝ, Continuous c ∧ Continuous h ∧
        (∀ t, |t| < R → |c t| < R) ∧ (∀ t, |c t - t| ≤ η) ∧
        (∀ t, |t| < R → |c t - t| ≤ R - |t|) ∧
        (∀ t, h t = 0 ∨ ∃ q : Q, (q : ℝ) = c t ∧ 0 < h t ∧ h t ≤ r q) ∧
        (∀ t ∈ C, |t| < R → 0 < h t) := by
  classical
  obtain ⟨c,hc,_,_,_,hcmap,hclose,hrel,hflat⟩ :=
    interval_staircase (a := -R) (b := R) (by linarith) hη C hC
  let Q := c '' (C ∩ Ioo (-R) R)
  have hQI : ∀ q ∈ Q, |q| < R := by
    rintro _ ⟨x, hx, rfl⟩
    exact abs_lt.mpr (hcmap hx.2)
  refine ⟨Q, (hC.mono inter_subset_left).image _, hQI, ?_⟩
  intro r hr hsmall
  let V (q : Q) := interior (c ⁻¹' {q.val})
  have hv (q : Q) {x : ℝ} (hx : x ∈ V q) : c x = q.val := by
    have hmem : x ∈ c ⁻¹' ({q.val} : Set ℝ) := interior_subset hx
    exact hmem
  have hd : Pairwise fun i j : Q => Disjoint (V i) (V j) := by
    intro i j hij
    exact disjoint_left.mpr fun x hxi hxj => hij (Subtype.ext ((hv i hxi).symm.trans (hv j hxj)))
  obtain ⟨h,hh,hpos,hzero⟩ := plateau_height V (fun _ => isOpen_interior) hd r hr hsmall
  refine ⟨c,h,hc,hh, fun t ht => abs_lt.mpr (hcmap (abs_lt.mp ht)),
    fun t => (hclose t).le, ?_, ?_, ?_⟩
  · intro t ht
    have he := hrel t (abs_lt.mp ht)
    have h₁ := he.trans (min_le_left _ _)
    have h₂ := he.trans (min_le_right _ _)
    by_cases ht' : 0 ≤ t
    · simpa [abs_of_nonneg ht'] using h₂
    · rw [abs_of_neg (lt_of_not_ge ht')]
      linarith
  · intro t
    by_cases ht : ∃ q, t ∈ V q
    · obtain ⟨q,hq⟩ := ht
      exact Or.inr ⟨q, (hv q hq).symm, hpos q t hq⟩
    · exact Or.inl (hzero t fun i hi => ht ⟨i,hi⟩)
  · intro t ht htR
    have htC : t ∈ C ∩ Ioo (-R) R := ⟨ht, abs_lt.mp htR⟩
    let q : Q := ⟨c t, mem_image_of_mem c htC⟩
    have hl : t ∈ V q := mem_interior_iff_mem_nhds.mpr (hflat t htC)
    exact (hpos q t hl).1

end Lipin.Coding

end

section

open Set

namespace TangentPatch

def centerHeight (r : ℝ) (b : Bool) : ℝ := if b then r else -r

/-- The Euclidean disk of radius r centered at (q, centerHeight r b). -/
def disk (q r : ℝ) (b : Bool) : Set (ℝ × ℝ) :=
  {x | (x.1 - q)^2 + (x.2 - centerHeight r b)^2 < r^2}

def closedDisk (q r : ℝ) (b : Bool) : Set (ℝ × ℝ) :=
  {x | (x.1 - q)^2 + (x.2 - centerHeight r b)^2 ≤ r^2}

theorem isOpen_disk (q r : ℝ) (b : Bool) : IsOpen (disk q r b) := by
  exact isOpen_lt (by fun_prop) (by fun_prop)

theorem isClosed_closedDisk (q r : ℝ) (b : Bool) : IsClosed (closedDisk q r b) := by
  exact isClosed_le (by fun_prop) (by fun_prop)

theorem disk_subset_closedDisk (q r : ℝ) (b : Bool) : disk q r b ⊆ closedDisk q r b :=
  fun _ h => le_of_lt (show _ < r^2 from h)

theorem closure_disk_subset (q r : ℝ) (b : Bool) : closure (disk q r b) ⊆ closedDisk q r b :=
  closure_minimal (disk_subset_closedDisk q r b) (isClosed_closedDisk q r b)

@[simp] theorem centerHeight_sq (r : ℝ) (b : Bool) : (centerHeight r b)^2 = r^2 := by
  cases b <;> simp [centerHeight]

@[simp] theorem abs_centerHeight {r : ℝ} (hr : 0 ≤ r) (b : Bool) : |centerHeight r b| = r := by
  cases b <;> simp [centerHeight, abs_of_nonneg hr]

@[simp] theorem axis_mem_closedDisk (q r t : ℝ) (b : Bool) :
    (t, 0) ∈ closedDisk q r b ↔ t = q := by
  change (t - q)^2 + (0 - centerHeight r b)^2 ≤ r^2 ↔ _
  simp [sub_eq_zero]

@[simp] theorem axis_notMem_disk (q r t : ℝ) (b : Bool) : (t, 0) ∉ disk q r b := by
  change ¬ (t - q)^2 + (0 - centerHeight r b)^2 < r^2
  simp [sq_nonneg]

@[simp] theorem upper_diameter {q r y : ℝ} (hr : 0 < r) :
    (q, y) ∈ disk q r true ↔ 0 < y ∧ y < 2*r := by
  change (q-q)^2 + (y-r)^2 < r^2 ↔ _
  constructor
  · intro h
    have hpos : 0 < y * (2*r-y) := by nlinarith
    rcases (mul_pos_iff.mp hpos) with h'|h'
    · constructor <;> linarith [h'.1,h'.2]
    · exfalso; linarith [h'.1,h'.2]
  · rintro ⟨hy, h⟩
    nlinarith [mul_pos hy (sub_pos.mpr h)]

theorem lower_diameter {q r y : ℝ} (hr : 0 < r) :
    (q, y) ∈ disk q r false ↔ -2*r < y ∧ y < 0 := by
  change (q-q)^2 + (y- -r)^2 < r^2 ↔ _
  constructor
  · intro h
    have hpos : 0 < (-y)*(2*r+y) := by nlinarith
    rcases (mul_pos_iff.mp hpos) with h'|h'
    · constructor <;> linarith [h'.1,h'.2]
    · exfalso; linarith [h'.1,h'.2]
  · rintro ⟨hy, h⟩
    nlinarith [mul_pos (neg_pos.mpr h) (show 0 < 2*r+y by linarith)]

theorem ordinate_pos {x : ℝ × ℝ} {q r : ℝ} (hr : 0 < r) (h : x ∈ disk q r true) : 0 < x.2 := by
  change (x.1-q)^2 + (x.2-r)^2 < r^2 at h
  by_contra! hz
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hz hr.le, sq_nonneg (x.1-q), sq_nonneg x.2]

theorem ordinate_neg {x : ℝ × ℝ} {q r : ℝ} (hr : 0 < r) (h : x ∈ disk q r false) : x.2 < 0 := by
  change (x.1-q)^2 + (x.2- -r)^2 < r^2 at h
  by_contra! hz
  nlinarith [mul_nonneg hz hr.le, sq_nonneg (x.1-q), sq_nonneg x.2]

theorem disk_mono {q r R : ℝ} (hr : 0 < r) (hR : r ≤ R) (b : Bool) :
    disk q r b ⊆ disk q R b := by
  intro x hx
  cases b with
  | false =>
    have hy := ordinate_neg hr hx
    change (x.1-q)^2 + (x.2- -r)^2 < r^2 at hx
    change (x.1-q)^2 + (x.2- -R)^2 < R^2
    nlinarith [mul_nonneg (sub_nonneg.mpr hR) (neg_nonneg.mpr hy.le)]
  | true =>
    have hy := ordinate_pos hr hx
    change (x.1-q)^2 + (x.2-r)^2 < r^2 at hx
    change (x.1-q)^2 + (x.2-R)^2 < R^2
    nlinarith [mul_nonneg (sub_nonneg.mpr hR) hy.le]

theorem closedDisk_dist {q r : ℝ} (hr : 0 ≤ r) (b : Bool) {x : ℝ × ℝ}
    (hx : x ∈ closedDisk q r b) : dist x (q, 0) ≤ 2*r := by
  change (x.1-q)^2 + (x.2-centerHeight r b)^2 ≤ r^2 at hx
  have hh {a : ℝ} (h : a^2 ≤ r^2) : |a| ≤ r := (abs_of_nonneg hr) ▸ (sq_le_sq.mp h)
  have h₁ := hh (show (x.1-q)^2 ≤ r^2 by nlinarith [sq_nonneg (x.2-centerHeight r b)])
  have h₂ := hh (show (x.2-centerHeight r b)^2 ≤ r^2 by nlinarith [sq_nonneg (x.1-q)])
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
  refine max_le (by linarith) ?_
  have ht := abs_add_le (x.2-centerHeight r b) (centerHeight r b)
  rw [sub_add_cancel, abs_centerHeight hr] at ht
  linarith

/-- Half of the remaining vertical radius controls a ball for the ambient sup metric. -/
theorem diameter_margin {q r y : ℝ} (hr : 0 < r) (b : Bool) :
    r - |y-centerHeight r b| ≤ 2 * Metric.infDist (q,y) (disk q r b)ᶜ := by
  have hn : ((disk q r b)ᶜ).Nonempty := ⟨(q,0), axis_notMem_disk q r q b⟩
  suffices h : (r-|y-centerHeight r b|)/2 ≤ Metric.infDist (q,y) (disk q r b)ᶜ by linarith
  apply (Metric.le_infDist hn).mpr
  intro z hz
  by_contra! hh
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hh
  have hx := (max_lt_iff.mp hh).1
  have hy := (max_lt_iff.mp hh).2
  have ha := abs_add_le (z.2-y) (y-centerHeight r b)
  rw [sub_add_sub_cancel, abs_sub_comm z.2 y] at ha
  rw [abs_sub_comm q z.1] at hx
  have hsum : |z.1-q| + |z.2-centerHeight r b| < r := by linarith
  have hs := (sq_lt_sq₀ (add_nonneg (abs_nonneg _) (abs_nonneg _)) hr.le).mpr hsum
  have hp := mul_nonneg (abs_nonneg (z.1-q)) (abs_nonneg (z.2-centerHeight r b))
  apply hz
  change (z.1-q)^2 + (z.2-centerHeight r b)^2 < r^2
  nlinarith [sq_abs (z.1-q), sq_abs (z.2-centerHeight r b)]

/-- Root-dependent size budgets.  Only finitely many envelopes constrain each root. -/
theorem allocate_budget (Q : Set ℝ) (hQ : Q.Countable)
    (U : Set (ℝ × ℝ)) (hU : IsOpen U) (hroots : ∀ q : Q, ((q:ℝ),0) ∈ U)
    (budget : Q → ℝ) (hbudget : ∀ q, 0 < budget q) :
    ∃ r : Q → ℝ, (∀ q, 0 < r q ∧ r q < budget q) ∧
      (∀ (q : Q) b, closedDisk (q:ℝ) (r q) b ⊆ U) ∧
      Pairwise (fun i j : Q × Bool => Disjoint (disk (i.1:ℝ) (r i.1) i.2)
        (disk (j.1:ℝ) (r j.1) j.2)) := by
  classical
  have : Countable Q := hQ
  obtain ⟨code, hcode⟩ := exists_injective_nat Q
  let earlier (q : Q) : Set Q := code ⁻¹' (Finset.range (code q) : Set ℕ)
  have finiteEarlier (q : Q) : (earlier q).Finite :=
    (Finset.finite_toSet _).preimage hcode.injOn
  let env (q : Q) := closedDisk (q:ℝ) (budget q) false ∪ closedDisk (q:ℝ) (budget q) true
  have enclosed (q : Q) (b : Bool) : closedDisk (q:ℝ) (budget q) b ⊆ env q := by
    cases b
    · exact subset_union_left
    · exact subset_union_right
  let W (q : Q) := U ∩ (⋃ p ∈ earlier q, env p)ᶜ
  have opened (q : Q) : IsOpen (W q) := hU.inter <|
    ((finiteEarlier q).isClosed_biUnion fun p _ =>
      (isClosed_closedDisk _ _ false).union (isClosed_closedDisk _ _ true)).isOpen_compl
  have owns (q : Q) : ((q:ℝ),0) ∈ W q := by
    refine ⟨hroots q, ?_⟩
    intro h
    obtain ⟨p, hp, he⟩ := mem_iUnion₂.mp h
    have hpq : code p < code q := Finset.mem_range.mp hp
    have heq : (q:ℝ) = (p:ℝ) := by
      rcases he with h|h
      · exact (axis_mem_closedDisk _ _ _ false).mp h
      · exact (axis_mem_closedDisk _ _ _ true).mp h
    have hqp : q = p := Subtype.ext heq
    exact hpq.ne (congrArg code hqp.symm)
  choose δ hδ hball using fun q => Metric.isOpen_iff.mp (opened q) _ (owns q)
  let r (q : Q) := min (budget q / 2) (δ q / 3)
  have rpos (q : Q) : 0 < r q := lt_min (by linarith [hbudget q]) (by linarith [hδ q])
  have rbudget (q : Q) : r q < budget q := lt_of_le_of_lt (min_le_left _ _) (by linarith [hbudget q])
  have rδ (q : Q) : 2 * r q < δ q := by
    have h : r q ≤ δ q / 3 := min_le_right _ _
    linarith [hδ q]
  have fitted (q : Q) (b : Bool) : closedDisk (q:ℝ) (r q) b ⊆ W q := by
    intro x hx
    apply hball q
    exact (closedDisk_dist (rpos q).le b hx).trans_lt (rδ q)
  refine ⟨r, fun q => ⟨rpos q, rbudget q⟩, fun q b => (fitted q b).trans inter_subset_left, ?_⟩
  have ordered {p q : Q} {a b : Bool} (hpq : code p < code q) :
      Disjoint (disk (p:ℝ) (r p) a) (disk (q:ℝ) (r q) b) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have h := (fitted q b (disk_subset_closedDisk _ _ _ hy)).2
    apply h
    apply mem_iUnion₂.mpr
    refine ⟨p, Finset.mem_range.mpr hpq, enclosed p a ?_⟩
    exact disk_subset_closedDisk _ _ _ (disk_mono (rpos p) (rbudget p).le a hx)
  intro i j hij
  obtain ⟨p,a⟩ := i
  obtain ⟨q,b⟩ := j
  rcases lt_trichotomy (code p) (code q) with h|h|h
  · exact ordered h
  · obtain rfl := hcode h
    cases a <;> cases b
    · exact (hij rfl).elim
    · apply Set.disjoint_left.mpr
      intro x hx hy
      exact (ordinate_neg (rpos p) hx).not_gt (ordinate_pos (rpos p) hy)
    · apply Set.disjoint_left.mpr
      intro x hx hy
      exact (ordinate_neg (rpos p) hy).not_gt (ordinate_pos (rpos p) hx)
    · exact (hij rfl).elim
  · exact (ordered h).symm

theorem allocate (Q : Set ℝ) (hQ : Q.Countable)
    (U : Set (ℝ × ℝ)) (hU : IsOpen U) (hroots : ∀ q : Q, ((q:ℝ),0) ∈ U)
    (η : ℝ) (hη : 0 < η) :
    ∃ r : Q → ℝ, (∀ q, 0 < r q ∧ r q < η) ∧
      (∀ (q : Q) b, closure (disk (q:ℝ) (r q) b) ⊆ U) ∧
      Pairwise (fun i j : Q × Bool => Disjoint (disk (i.1:ℝ) (r i.1) i.2)
        (disk (j.1:ℝ) (r j.1) j.2)) := by
  obtain ⟨r, hr, hc, hd⟩ := allocate_budget Q hQ U hU hroots (fun _ => η) (fun _ => hη)
  exact ⟨r, hr, fun q b => (closure_disk_subset _ _ _).trans (hc q b), hd⟩

end TangentPatch

end

section

open Set
namespace Lipin.Coding

abbrev Plane := ℝ × ℝ

structure Patch where
  chart : Plane ≃ᵢ Plane
  r : ℝ
  hr : 0 < r

def Patch.carrier (p : Patch) : Set Plane :=
  {z | (p.chart z).1 ^ 2 + (p.chart z).2 ^ 2 < p.r ^ 2}

noncomputable def recenterSwap (q h : ℝ) : Plane ≃ᵢ Plane where
  toFun z := (z.2 - h, z.1 - q)
  invFun z := (z.2 + q, z.1 + h)
  left_inv z := by simp
  right_inv z := by simp
  isometry_toFun := by
    apply isometry_iff_dist_eq.mpr
    intro z w
    change max |(z.2-h) - (w.2-h)| |(z.1-q) - (w.1-q)| = max |z.1-w.1| |z.2-w.2|
    rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, max_comm]

noncomputable def Patch.child (p : Patch) (q s : ℝ) (hs : 0 < s) (b : Bool) : Patch where
  chart := p.chart.trans (recenterSwap q (TangentPatch.centerHeight s b))
  r := s
  hr := hs

@[simp] theorem Patch.child_chart (p : Patch) (q s : ℝ) (hs : 0 < s) (b : Bool) (z : Plane) :
    (p.child q s hs b).chart z =
      ((p.chart z).2 - TangentPatch.centerHeight s b, (p.chart z).1 - q) := rfl

theorem Patch.child_carrier (p : Patch) (q s : ℝ) (hs : 0 < s) (b : Bool) :
    (p.child q s hs b).carrier = p.chart ⁻¹' TangentPatch.disk q s b := by
  ext z
  change ((p.chart z).2 - TangentPatch.centerHeight s b)^2 + ((p.chart z).1-q)^2 < s^2 ↔
    ((p.chart z).1 - q)^2 + ((p.chart z).2 - TangentPatch.centerHeight s b)^2 < s^2
  rw [add_comm]

@[simp] theorem Patch.child_axis (p : Patch) (q s : ℝ) (hs : 0 < s) (b : Bool) (y : ℝ) :
    (p.child q s hs b).chart (p.chart.symm (q,y)) = (y - TangentPatch.centerHeight s b, 0) := by
  simp

theorem Patch.isOpen_carrier (p : Patch) : IsOpen p.carrier := by
  have hc := p.chart.continuous
  exact isOpen_lt ((hc.fst.pow 2).add (hc.snd.pow 2)) continuous_const

@[simp] theorem Patch.axis_mem (p : Patch) (t : ℝ) :
    p.chart.symm (t,0) ∈ p.carrier ↔ |t| < p.r := by
  change (p.chart (p.chart.symm (t,0))).1 ^ 2 + (p.chart (p.chart.symm (t,0))).2 ^ 2 <
    p.r ^ 2 ↔ |t| < p.r
  rw [IsometryEquiv.apply_symm_apply]
  change t ^ 2 + (0 : ℝ) ^ 2 < p.r ^ 2 ↔ |t| < p.r
  rw [show (0 : ℝ) ^ 2 = 0 by simp, add_zero, ← sq_abs t, sq_lt_sq₀ (abs_nonneg _) p.hr.le]

theorem Patch.axis_margin (p : Patch) (t : ℝ) :
    p.r - |t| ≤ 2 * Metric.infDist (p.chart.symm (t,0)) p.carrierᶜ := by
  have hn : p.carrierᶜ.Nonempty := by
    refine ⟨p.chart.symm (p.r, 0), ?_⟩
    change ¬ p.chart.symm (p.r, 0) ∈ p.carrier
    rw [p.axis_mem, abs_of_pos p.hr]
    exact lt_irrefl _
  suffices b : (p.r - |t|) / 2 ≤ Metric.infDist (p.chart.symm (t,0)) p.carrierᶜ by linarith
  apply (Metric.le_infDist hn).mpr
  intro w hw
  by_contra! h
  rw [← p.chart.dist_eq, IsometryEquiv.apply_symm_apply, Prod.dist_eq, Real.dist_eq,
    Real.dist_eq, zero_sub, abs_neg] at h
  have h₁ := (max_lt_iff.mp h).1
  have h₂ := (max_lt_iff.mp h).2
  have hab := abs_add_le ((p.chart w).1 - t) t
  rw [sub_add_cancel, abs_sub_comm (p.chart w).1 t] at hab
  have hnorm : |(p.chart w).1| + |(p.chart w).2| < p.r := by linarith
  have sq := (sq_lt_sq₀ (add_nonneg (abs_nonneg _) (abs_nonneg _)) p.hr.le).mpr hnorm
  have hp := mul_nonneg (abs_nonneg (p.chart w).1) (abs_nonneg (p.chart w).2)
  apply hw
  change (p.chart w).1 ^ 2 + (p.chart w).2 ^ 2 < p.r ^ 2
  nlinarith [sq_abs (p.chart w).1, sq_abs (p.chart w).2]

end Lipin.Coding

end

section

open Set
namespace Lipin.Coding

/-- Allocate all children for one chart while retaining both size budgets. -/
theorem Patch.allocate_children (p : Patch) (Q : Set ℝ) (hQ : Q.Countable)
    (hroots : ∀ q ∈ Q, |q| < p.r) (η : ℝ) (hη : 0 < η) :
    ∃ (r : Q → ℝ) (hr : ∀ q : Q, 0 < r q ∧ r q < min η (p.r - |(q:ℝ)|)),
      (∀ (q : Q) (b : Bool), closure (p.child q (r q) (hr q).1 b).carrier ⊆ p.carrier) ∧
      Pairwise (fun i j : Q × Bool =>
        Disjoint (p.child i.1 (r i.1) (hr i.1).1 i.2).carrier
          (p.child j.1 (r j.1) (hr j.1).1 j.2).carrier) := by
  let U := p.chart.symm ⁻¹' p.carrier
  have hU : IsOpen U := p.isOpen_carrier.preimage p.chart.symm.continuous
  have hq (q : Q) : ((q:ℝ), 0) ∈ U := (p.axis_mem _).mpr (hroots q q.property)
  obtain ⟨r, hr, hsub, hdis⟩ := TangentPatch.allocate_budget Q hQ U hU hq
    (fun q : Q => min η (p.r - |(q:ℝ)|))
    (fun q => lt_min hη (sub_pos.mpr (hroots q q.property)))
  refine ⟨r, hr, ?_, ?_⟩
  · intro q b z hz
    rw [Patch.child_carrier] at hz
    have hz' := p.chart.continuous.closure_preimage_subset _ hz
    have h := hsub q b (TangentPatch.closure_disk_subset _ _ _ hz')
    change p.chart.symm (p.chart z) ∈ p.carrier at h
    simpa using h
  · intro i j hij
    rw [Patch.child_carrier, Patch.child_carrier]
    exact (hdis hij).preimage _

end Lipin.Coding

end

section

open Set Metric
namespace Lipin.Coding

/-- Refine a single active patch simultaneously at every relevant scalar value. -/
theorem lift_parent {X : Type} [TopologicalSpace X] (A : Set X)
    (pc : ∀ f : X → ℝ, Continuous f → (f '' A).Countable)
    (p : Patch) (f : C(X, Plane))
    (sign : C(X, ℝ)) (bounded : ∀ x, |sign x| ≤ 1)
    (nz : ∀ x ∈ A, sign x ≠ 0) {η : ℝ} (hη : 0 < η)
    (axis : ∀ x, f x ∈ p.carrier → (p.chart (f x)).2 = 0) :
    ∃ (I : Type) (kids : I → Patch) (side : I → Bool) (g : C(X,Plane)),
      Pairwise (fun i j => Disjoint (kids i).carrier (kids j).carrier) ∧
      (∀ i, closure (kids i).carrier ⊆ p.carrier) ∧
      (∀ x, f x ∈ p.carrier → g x ∈ p.carrier ∧ dist (g x) (f x) ≤ η ∧
        dist (g x) (f x) ≤ 4 * infDist (f x) p.carrierᶜ) ∧
      (∀ i x, f x ∈ p.carrier → g x ∈ (kids i).carrier →
        ((kids i).chart (g x)).2 = 0 ∧ (side i = true ↔ 0 < sign x)) ∧
      (∀ x ∈ A, f x ∈ p.carrier → ∃ i, g x ∈ (kids i).carrier) := by
  classical
  let t (x : X) := (p.chart (f x)).1
  have htc : Continuous t := (p.chart.continuous.comp f.continuous).fst
  let C := t '' A
  obtain ⟨Q,hQ,hQI,start⟩ := scalar_split p.hr hη C (pc t htc)
  obtain ⟨r,hr,hsub,hdis⟩ := p.allocate_children Q hQ hQI η hη
  obtain ⟨c,h,hc,hh,hinside,hclose,hrel,hsupport,hpositive⟩ :=
    start r (fun q => (hr q).1) (fun q => (hr q).2.le.trans (min_le_left _ _))
  let kids (i : Q × Bool) := p.child i.1 (r i.1) (hr i.1).1 i.2
  let y (x : X) := h (t x) * sign x
  let g : C(X,Plane) := ⟨fun x => p.chart.symm (c (t x), y x),
    p.chart.symm.continuous.comp ((hc.comp htc).prodMk ((hh.comp htc).mul sign.continuous))⟩
  have g_eq (x : X) : g x = p.chart.symm (c (t x), y x) := rfl
  have g_mem (i : Q × Bool) (x : X) : g x ∈ (kids i).carrier ↔
      (c (t x),y x) ∈ TangentPatch.disk (i.1:ℝ) (r i.1) i.2 := by
    dsimp only [kids]
    rw [p.child_carrier]
    change p.chart (p.chart.symm (c (t x), y x)) ∈ TangentPatch.disk (i.1:ℝ) (r i.1) i.2 ↔ _
    rw [IsometryEquiv.apply_symm_apply]
  have old_eq (x : X) (hx : f x ∈ p.carrier) : f x = p.chart.symm (t x,0) := by
    apply p.chart.injective
    rw [IsometryEquiv.apply_symm_apply]
    exact Prod.ext rfl (axis x hx)
  have old_bound (x : X) (hx : f x ∈ p.carrier) : |t x| < p.r := (p.axis_mem _).mp
    (by simpa only [← old_eq x hx] using hx)
  have hgt (x : X) (q : Q) (hq : (q:ℝ) = c (t x)) (ha : 0 < h (t x))
      (hb : h (t x) ≤ r q) (hy : y x ≠ 0) :
      ∃ i : Q × Bool, g x ∈ (kids i).carrier ∧ (i.1:ℝ) = c (t x) ∧
        (i.2 = true ↔ 0 < sign x) := by
    have hyb : |y x| ≤ r q := by
      rw [show |y x| = |h (t x)| * |sign x| by exact abs_mul .., abs_of_pos ha]
      exact (mul_le_of_le_one_right ha.le (bounded x)).trans hb
    rcases lt_or_gt_of_ne hy with hneg | hpos
    · have hn : sign x < 0 := lt_of_not_ge fun hn => (mul_nonneg ha.le hn).not_gt hneg
      refine ⟨(q,false), (g_mem _ x).mpr ?_, hq, by simp [hn.not_gt]⟩
      rw [← hq, TangentPatch.lower_diameter (hr q).1]
      constructor
      · linarith [(abs_le.mp hyb).1,(hr q).1]
      · exact hneg
    · have hp : 0 < sign x := (mul_pos_iff_of_pos_left ha).mp hpos
      refine ⟨(q,true), (g_mem _ x).mpr ?_, hq, by simp [hp]⟩
      rw [← hq, TangentPatch.upper_diameter (hr q).1]
      exact ⟨hpos, by linarith [(abs_le.mp hyb).2,(hr q).1]⟩
  have classify (x : X) : y x = 0 ∨ ∃ i : Q × Bool,
      g x ∈ (kids i).carrier ∧ (i.1:ℝ) = c (t x) ∧ (i.2 = true ↔ 0 < sign x) := by
    by_cases hy : y x = 0
    · exact Or.inl hy
    · rcases hsupport (t x) with hz | ⟨q,hq,ha,hb⟩
      · exact (hy (by simp [y,hz])).elim
      · exact Or.inr (hgt x q hq ha hb hy)
  refine ⟨Q × Bool, kids, Prod.snd, g, hdis, (fun i => hsub i.1 i.2), ?_, ?_, ?_⟩
  · intro x hx
    have ht := old_bound x hx
    have hxy : g x ∈ p.carrier := by
      rcases classify x with hz | ⟨i,hi,_⟩
      · rw [g_eq, hz, p.axis_mem]
        exact hinside _ ht
      · exact hsub i.1 i.2 (subset_closure hi)
    have hsize : |y x| ≤ η ∧ |y x| ≤ 2 * (p.r - |t x|) := by
      rcases hsupport (t x) with hz | ⟨q,hq,ha,hb⟩
      · simp only [y,hz,zero_mul,abs_zero]
        exact ⟨hη.le, by linarith⟩
      · have hmul : |y x| ≤ r q := by
          have habs := abs_mul (h (t x)) (sign x)
          change |h (t x) * sign x| ≤ r q
          rw [habs, abs_of_pos ha]
          exact (mul_le_of_le_one_right ha.le (bounded x)).trans hb
        have hbud := hmul.trans (hr q).2.le
        have hrad := hbud.trans (min_le_right _ _)
        rw [hq] at hrad
        have hd := abs_sub_abs_le_abs_sub (t x) (c (t x))
        rw [abs_sub_comm (t x) (c (t x))] at hd
        exact ⟨hbud.trans (min_le_left _ _), by linarith [hrel _ ht]⟩
    have hd : dist (g x) (f x) = max |c (t x) - t x| |y x| := by
      rw [g_eq, old_eq x hx, p.chart.symm.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq,
        sub_zero]
    refine ⟨hxy, hd.trans_le (max_le (hclose _) hsize.1), ?_⟩
    have margin := p.axis_margin (t x)
    rw [← old_eq x hx] at margin
    rw [hd]
    exact max_le (by linarith [hrel _ ht]) (by linarith [hsize.2])
  · intro i x _ hi
    rcases classify x with hz | ⟨j,hj,hq,hs⟩
    · have hh' := (g_mem i x).mp hi
      rw [hz] at hh'
      exact (TangentPatch.axis_notMem_disk _ _ _ _ hh').elim
    · have he : i = j := by
        by_contra hne
        exact Set.disjoint_left.mp (hdis hne) hi hj
      subst j
      refine ⟨?_, hs⟩
      rw [g_eq, ← hq]
      simp [kids]
  · intro x hx hfx
    have hnon := (hpositive _ (mem_image_of_mem _ hx) (old_bound x hfx)).ne'
    have hy : y x ≠ 0 := mul_ne_zero hnon (nz x hx)
    obtain ⟨i,hi,_⟩ := (classify x).resolve_left hy
    exact ⟨i,hi⟩

end Lipin.Coding

end

section

open Filter Set Topology

namespace Lipin

/-- Paste local deformations of a continuous map on disjoint target patches.
At a point outside the patches the distance to the complement controls each
deformation, including those on patches accumulating there. -/
theorem paste_disjoint_patches {X Y ι : Type*} [TopologicalSpace X] [MetricSpace Y]
    (f : X → Y) (hf : Continuous f) (U : ι → Set Y) (hopen : ∀ i, IsOpen (U i))
    (hdis : Pairwise (fun i j => Disjoint (U i) (U j)))
    (h : ι → X → Y) (hc : ∀ i, ContinuousOn (h i) (f ⁻¹' U i))
    (K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ i x, f x ∈ U i → dist (h i x) (f x) ≤ K * Metric.infDist (f x) (U i)ᶜ) :
    ∃ g : X → Y, Continuous g ∧
      (∀ i x, f x ∈ U i → g x = h i x) ∧
      ∀ x, (∀ i, f x ∉ U i) → g x = f x := by
  classical
  let g (x : X) := if e : ∃ i, f x ∈ U i then h e.choose x else f x
  have inside (i : ι) (x : X) (hx : f x ∈ U i) : g x = h i x := by
    have e : ∃ j, f x ∈ U j := ⟨i, hx⟩
    have hi : e.choose = i := by
      by_contra ne
      exact Set.disjoint_left.mp (hdis ne) e.choose_spec hx
    simp [g, e, hi]
  have outside (x : X) (hx : ∀ i, f x ∉ U i) : g x = f x := by
    have he : ¬ ∃ i, f x ∈ U i := fun ⟨i, hi⟩ => hx i hi
    simp [g, he]
  refine ⟨g, continuous_iff_continuousAt.mpr ?_, inside, outside⟩
  intro x
  by_cases existsPatch : ∃ i, f x ∈ U i
  · obtain ⟨i, hi⟩ := existsPatch
    have hN : f ⁻¹' U i ∈ 𝓝 x := (hf.isOpen_preimage _ (hopen i)).mem_nhds hi
    apply ((hc i x hi).continuousAt hN).congr
    filter_upwards [hN] with y hy
    exact (inside i y hy).symm
  · have hx : ∀ i, f x ∉ U i := fun i hi => existsPatch ⟨i, hi⟩
    have control (y : X) : dist (g y) (g x) ≤ (K + 1) * dist (f y) (f x) := by
      rw [outside x hx, add_mul, one_mul]
      by_cases patches : ∃ i, f y ∈ U i
      · obtain ⟨i, hi⟩ := patches
        rw [inside i y hi]
        exact (dist_triangle _ (f y) _).trans (add_le_add_left
          ((hb i y hi).trans (mul_le_mul_of_nonneg_left
            (Metric.infDist_le_dist_of_mem (x := f y) (show f x ∈ (U i)ᶜ from hx i)) hK)) _)
      · rw [outside y (fun i hi => patches ⟨i, hi⟩)]
        exact le_add_of_nonneg_left (mul_nonneg hK dist_nonneg)
    refine Metric.continuousAt_iff'.mpr (fun ε hε => ?_)
    have hpos : 0 < K + 1 := add_pos_of_nonneg_of_pos hK zero_lt_one
    filter_upwards [Metric.continuousAt_iff'.mp hf.continuousAt (ε / (K + 1))
      (div_pos hε hpos)] with y hy
    exact (control y).trans_lt ((mul_comm _ _).trans_lt ((lt_div_iff₀ hpos).mp hy))

end Lipin

end

section

open Set Filter Topology
namespace Lipin

/-- Uniformly small changes give a continuous separating map when distinct points
eventually have disjoint cells and the closure of each next cell stays inside its parent. -/
theorem separating_limit {X Y : Type*} [TopologicalSpace X] [MetricSpace Y] [CompleteSpace Y]
    (A : Set X) (f : ℕ → C(X, Y)) (cell : ℕ → X → Set Y)
    (inside : ∀ n x, x ∈ A → f n x ∈ cell n x)
    (nest : ∀ n x, x ∈ A → closure (cell (n + 1) x) ⊆ cell n x)
    (motion : ∀ n x, dist (f (n + 1) x) (f n x) ≤ (1 / 2 : ℝ) ^ n)
    (apart : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ n, Disjoint (cell n x) (cell n y)) :
    ∃ g : C(X, Y), InjOn g A := by
  classical
  have step (x : X) (n : ℕ) :
      dist (f n x) (f (n + 1) x) ≤ 1 * (1 / 2 : ℝ) ^ n := by
    simpa only [one_mul, dist_comm] using motion n x
  have conv (x : X) := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (f := fun n => f n x) (1/2 : ℝ) 1 (by norm_num) (step x))
  choose g hg using conv
  have unif : TendstoUniformly (fun n x => f n x) g atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    have hlim : Tendsto (fun n : ℕ => (1 : ℝ) * (1/2 : ℝ)^n / (1 - 1/2)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)) |>.div_const (1-1/2)
    filter_upwards [hlim.eventually_lt_const hε] with n hn x
    have h := dist_le_of_le_geometric_of_tendsto (1/2 : ℝ) 1 (by norm_num) (step x) (hg x) n
    exact (dist_comm _ _).trans_le h |>.trans_lt hn
  let G : C(X, Y) := ⟨g, unif.continuous (Eventually.of_forall fun n => (f n).continuous).frequently⟩
  have land (x : X) (hx : x ∈ A) (n : ℕ) : g x ∈ cell n x := by
    have down : Antitone (fun m => cell m x) :=
      antitone_nat_of_succ_le fun i => Set.Subset.trans subset_closure (nest i x hx)
    apply nest n x hx
    apply isClosed_closure.mem_of_tendsto (hg x)
    filter_upwards [eventually_ge_atTop (n+1)] with k hk
    exact subset_closure (down hk (inside k x hx))
  refine ⟨G, fun {x} hx {y} hy hxy => ?_⟩
  by_contra hne
  obtain ⟨n, hn⟩ := apart x hx y hy hne
  change g x = g y at hxy
  exact Set.disjoint_left.mp hn (land x hx n) (hxy.symm ▸ land y hy n)

/-- Specialize the separating-map criterion to the two real coordinates used in Lipin's argument. -/
theorem countable_of_coding_stages {X : Type*} [TopologicalSpace X]
    (A : Set X) (hA : ∀ f : X → ℝ, Continuous f → (f '' A).Countable)
    (f : ℕ → C(X, ℝ × ℝ)) (cell : ℕ → X → Set (ℝ × ℝ))
    (inside : ∀ n x, x ∈ A → f n x ∈ cell n x)
    (nest : ∀ n x, x ∈ A → closure (cell (n + 1) x) ⊆ cell n x)
    (motion : ∀ n x, dist (f (n + 1) x) (f n x) ≤ (1 / 2 : ℝ) ^ n)
    (apart : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ n, Disjoint (cell n x) (cell n y)) :
    A.Countable := by
  obtain ⟨G, hG⟩ := separating_limit A f cell inside nest motion apart
  have hx := hA _ (continuous_fst.comp G.continuous)
  have hy := hA _ (continuous_snd.comp G.continuous)
  exact (show MapsTo G A (((Prod.fst ∘ G) '' A) ×ˢ ((Prod.snd ∘ G) '' A)) from
    fun x h => ⟨mem_image_of_mem _ h, mem_image_of_mem _ h⟩).countable_of_injOn hG (hx.prod hy)

end Lipin

end

section

open Set
namespace Lipin.Coding

/-- A planar map with disjoint active patches. Within each active patch the
image is on its horizontal axis in local coordinates. -/
structure State (X : Type) [TopologicalSpace X] (A : Set X) where
  f : C(X, Plane)
  idx : Type
  patch : idx → Patch
  disjoint : ∀ i j, i ≠ j → Disjoint (patch i).carrier (patch j).carrier
  on_axis : ∀ i x, f x ∈ (patch i).carrier → ((patch i).chart (f x)).2 = 0
  covers : ∀ x ∈ A, ∃ i, f x ∈ (patch i).carrier

variable {X : Type} [TopologicalSpace X] {A : Set X}

/-- Start with the origin on a single horizontal diameter. -/
noncomputable def initial (X : Type) [TopologicalSpace X] (A : Set X) : State X A where
  f := ContinuousMap.const X 0
  idx := Unit
  patch := fun _ => ⟨IsometryEquiv.refl _, 1, zero_lt_one⟩
  disjoint := fun _ _ h => (h (Subsingleton.elim _ _)).elim
  on_axis := by intros; rfl
  covers := by
    intro x _
    refine ⟨(), ?_⟩
    change (0 : ℝ)^2 + 0^2 < 1^2
    norm_num

def State.cell (S : State X A) (x : X) : Set Plane :=
  {z | ∃ i, S.f x ∈ (S.patch i).carrier ∧ z ∈ (S.patch i).carrier}

theorem State.cell_eq (S : State X A) {x : X} {i : S.idx}
    (hi : S.f x ∈ (S.patch i).carrier) : S.cell x = (S.patch i).carrier := by
  ext z
  constructor
  · rintro ⟨j, hj, hz⟩
    by_cases h : j = i
    · subst j
      exact hz
    · exact (Set.disjoint_left.mp (S.disjoint j i h) hj hi).elim
  · exact fun hz => ⟨i, hi, hz⟩

theorem State.mem_cell (S : State X A) {x : X} (hx : x ∈ A) : S.f x ∈ S.cell x := by
  obtain ⟨i, hi⟩ := S.covers x hx
  exact ⟨i, hi, hi⟩

def GoodStep (S T : State X A) (test : C(X,ℝ)) (η : ℝ) : Prop :=
  (∀ x, dist (T.f x) (S.f x) ≤ η) ∧
  (∀ x ∈ A, closure (T.cell x) ⊆ S.cell x) ∧
  ∀ x ∈ A, ∀ y ∈ A, test x < 0 → 0 < test y → Disjoint (T.cell x) (T.cell y)

theorem countable_of_step (S₀ : State X A)
    (hA : ∀ f : X → ℝ, Continuous f → (f '' A).Countable)
    (t : ℕ → C(X,ℝ)) (bounded : ∀ n x, |t n x| ≤ 1)
    (nz : ∀ n x, x ∈ A → t n x ≠ 0)
    (sep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ n, t n x < 0 ∧ 0 < t n y)
    (next : ∀ (S : State X A) (test : C(X,ℝ)), (∀ x, |test x| ≤ 1) →
      (∀ x ∈ A, test x ≠ 0) → ∀ η : ℝ, 0 < η → ∃ T, GoodStep S T test η) :
    A.Countable := by
  classical
  let upd (n : ℕ) (S : State X A) :=
    next S (t n) (bounded n) (nz n) ((1/2 : ℝ)^n) (pow_pos (by norm_num) n)
  let S : ℕ → State X A := fun n => Nat.rec S₀ (fun k s => (upd k s).choose) n
  have ok (n : ℕ) : GoodStep (S n) (S (n+1)) (t n) ((1/2:ℝ)^n) :=
    (upd n (S n)).choose_spec
  apply Lipin.countable_of_coding_stages A hA (fun n => (S n).f) (fun n => (S n).cell)
    (fun n _ hx => (S n).mem_cell hx) (fun n => (ok n).2.1) (fun n => (ok n).1)
  intro x hx y hy hne
  obtain ⟨n, hn, hn'⟩ := sep x hx y hy hne
  exact ⟨n+1, (ok n).2.2 x hx y hy hn hn'⟩

end Lipin.Coding

end

section

namespace Lipin.Coding
open Set

/-- Glue independently refined patches, retaining the parent and the sign of
the separating test on each new patch. -/
theorem assemble_global_step {X : Type} [TopologicalSpace X] {A : Set X}
    (S : State X A) (test : C(X, ℝ)) (η : ℝ) (hη : 0 ≤ η)
    (localData : ∀ i : S.idx,
      ∃ (I : Type) (kids : I → Patch) (side : I → Bool) (g : C(X, Plane)),
        Pairwise (fun j k => Disjoint (kids j).carrier (kids k).carrier) ∧
        (∀ j, closure (kids j).carrier ⊆ (S.patch i).carrier) ∧
        (∀ x, S.f x ∈ (S.patch i).carrier → g x ∈ (S.patch i).carrier ∧
          dist (g x) (S.f x) ≤ η ∧
          dist (g x) (S.f x) ≤ 4 * Metric.infDist (S.f x) (S.patch i).carrierᶜ) ∧
        (∀ j x, S.f x ∈ (S.patch i).carrier → g x ∈ (kids j).carrier →
          ((kids j).chart (g x)).2 = 0 ∧ (side j = true ↔ 0 < test x)) ∧
        ∀ x ∈ A, S.f x ∈ (S.patch i).carrier → ∃ j, g x ∈ (kids j).carrier) :
    ∃ T : State X A, GoodStep S T test η := by
  classical
  choose I kids side deform hd hnest hm ha hv using localData
  obtain ⟨g, hg, hin, hout⟩ := Lipin.paste_disjoint_patches S.f S.f.continuous
    (fun i => (S.patch i).carrier) (fun i => (S.patch i).isOpen_carrier)
    (fun {i j} h => S.disjoint i j h) (fun i => deform i)
    (fun i => (deform i).continuous.continuousOn) 4 (by norm_num)
    (fun i x hx => (hm i x hx).2.2)
  have parent_iff (i : S.idx) (x : X) : g x ∈ (S.patch i).carrier ↔ S.f x ∈ (S.patch i).carrier := by
    constructor
    · intro h
      by_cases he : ∃ j, S.f x ∈ (S.patch j).carrier
      · obtain ⟨j, hj⟩ := he
        by_contra hi
        have hne : i ≠ j := by rintro rfl; exact hi hj
        rw [hin j x hj] at h
        exact Set.disjoint_left.mp (S.disjoint i j hne) h (hm j x hj).1
      · rwa [hout x (fun j hj => he ⟨j, hj⟩)] at h
    · intro hx
      rw [hin i x hx]
      exact (hm i x hx).1
  let patch (ij : Σ i, I i) := kids ij.1 ij.2
  have belongs {ij : Σ i, I i} {z : Plane} (hz : z ∈ (patch ij).carrier) :
      z ∈ (S.patch ij.1).carrier := hnest ij.1 ij.2 (subset_closure hz)
  have dis (a b : Σ i, I i) (hne : a ≠ b) : Disjoint (patch a).carrier (patch b).carrier := by
    rcases a with ⟨i,j⟩
    rcases b with ⟨k,l⟩
    by_cases hij : i = k
    · subst k
      exact hd i (show j ≠ l from fun h => hne (h ▸ rfl))
    · apply Set.disjoint_left.mpr
      exact fun _ h₁ h₂ => Set.disjoint_left.mp (S.disjoint i k hij)
        (belongs (ij := ⟨i,j⟩) h₁) (belongs (ij := ⟨k,l⟩) h₂)
  have track (ij : Σ i, I i) (x : X) (hx : g x ∈ (patch ij).carrier) :
      ((patch ij).chart (g x)).2 = 0 ∧ (side ij.1 ij.2 = true ↔ 0 < test x) := by
    have hp := (parent_iff ij.1 x).mp (belongs hx)
    rw [hin ij.1 x hp] at hx ⊢
    exact ha ij.1 ij.2 x hp hx
  have cover (x : X) (hx : x ∈ A) : ∃ j : Σ i, I i, g x ∈ (patch j).carrier := by
    obtain ⟨i, hi⟩ := S.covers x hx
    obtain ⟨j, hj⟩ := hv i x hx hi
    exact ⟨⟨i,j⟩, (hin i x hi).symm ▸ hj⟩
  let T : State X A := {
    f := ⟨g, hg⟩
    idx := Σ i, I i
    patch := patch
    disjoint := dis
    on_axis := fun j x hx => (track j x hx).1
    covers := cover }
  refine ⟨T, ?_, ?_, ?_⟩
  · intro x
    change dist (g x) (S.f x) ≤ η
    by_cases he : ∃ i, S.f x ∈ (S.patch i).carrier
    · obtain ⟨i, hi⟩ := he
      rw [hin i x hi]
      exact (hm i x hi).2.1
    · simpa [hout x (fun i hi => he ⟨i, hi⟩)] using hη
  · intro x hx
    obtain ⟨ij, hij⟩ := cover x hx
    have hp := (parent_iff ij.1 x).mp (belongs hij)
    rw [T.cell_eq (i := ij) hij, S.cell_eq hp]
    exact hnest ij.1 ij.2
  · intro x hx y hy hneg hpos
    obtain ⟨ij, hij⟩ := cover x hx
    obtain ⟨kl, hkl⟩ := cover y hy
    rw [T.cell_eq (i := ij) hij, T.cell_eq (i := kl) hkl]
    apply dis
    rintro rfl
    exact (not_lt_of_ge hneg.le) ((track ij x hij).2.mp ((track ij y hkl).2.mpr hpos))

end Lipin.Coding

end

section

namespace OMA.S_mo_330255

open Set Topology

/-- Countably many bounded continuous tests that cut in both orientations and
never vanish on the given projectively countable part of the Hilbert cube. -/
theorem exists_separating_tests (A : Set (ℕ → unitInterval)) (hA : ProjectivelyCountable A) :
    ∃ t : ℕ → C((ℕ → unitInterval), ℝ), (∀ n x, |t n x| ≤ 1) ∧
      (∀ n x, x ∈ A → t n x ≠ 0) ∧
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ n, t n x < 0 ∧ 0 < t n y := by
  classical
  let J := {p : ℕ × ℚ × ℚ // 0 ≤ p.2.1 ∧ p.2.1 < p.2.2 ∧ p.2.2 ≤ 1}
  let : Nonempty J := ⟨⟨(0, 0, 1), by norm_num⟩⟩
  have pick (p : J) : ∃ s ∈ Ioo (p.1.2.1 : ℝ) (p.1.2.2 : ℝ),
      s ∉ (fun x : ℕ → unitInterval => (x p.1.1 : ℝ)) '' A := by
    have hc := hA (fun x => (x p.1.1 : ℝ))
      (continuous_subtype_val.comp (continuous_apply p.1.1))
    apply not_subset.mp
    intro h
    have hle := Cardinal.Real.Ioo_countable_iff.mp (hc.mono h)
    exact (not_le_of_gt (Rat.cast_lt.mpr p.2.2.1)) hle
  choose s hs havoid using pick
  let f (p : J) : C((ℕ → unitInterval), ℝ) :=
    ⟨fun x => (x p.1.1 : ℝ) - s p,
      (continuous_subtype_val.comp (continuous_apply p.1.1)).sub continuous_const⟩
  have bound (p : J) (x : ℕ → unitInterval) : |f p x| ≤ 1 := by
    have hlo : (0 : ℝ) ≤ p.1.2.1 := by exact_mod_cast p.2.1
    have hhi : (p.1.2.2 : ℝ) ≤ 1 := by exact_mod_cast p.2.2.2
    have hsp := hs p
    change |(x p.1.1 : ℝ) - s p| ≤ 1
    exact abs_le.mpr ⟨by linarith [(x p.1.1).2.1, hsp.2], by linarith [(x p.1.1).2.2, hsp.1]⟩
  have nzero (p : J) (x : ℕ → unitInterval) (hx : x ∈ A) : f p x ≠ 0 := by
    intro h
    exact havoid p ⟨x, hx, sub_eq_zero.mp h⟩
  have cut (x y : ℕ → unitInterval) (i : ℕ) (hxy : (x i : ℝ) < (y i : ℝ)) :
      ∃ p : J, f p x < 0 ∧ 0 < f p y := by
    obtain ⟨q, hxq, hqy⟩ := exists_rat_btwn hxy
    obtain ⟨r, hqr, hry⟩ := exists_rat_btwn hqy
    have hq : 0 ≤ q := by exact_mod_cast ((x i).2.1.trans hxq.le)
    have hr : r ≤ 1 := by exact_mod_cast (hry.le.trans (y i).2.2)
    let p : J := ⟨(i, q, r), hq, Rat.cast_lt.mp hqr, hr⟩
    exact ⟨p, sub_neg.mpr (hxq.trans (hs p).1), sub_pos.mpr ((hs p).2.trans hry)⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (Bool × J)
  let g (p : Bool × J) : C((ℕ → unitInterval), ℝ) :=
    if p.1 then f p.2 else ⟨fun x => -(f p.2 x), (f p.2).continuous.neg⟩
  refine ⟨g ∘ e, ?_, ?_, ?_⟩
  · intro n x
    rcases hn : e n with ⟨b,p⟩
    cases b <;> simpa [g, Function.comp_def, hn] using bound p x
  · intro n x hx
    rcases hn : e n with ⟨b,p⟩
    cases b <;> simpa [g, Function.comp_def, hn] using nzero p x hx
  · intro x _ y _ hne
    obtain ⟨i, hi⟩ : ∃ i, (x i : ℝ) ≠ (y i : ℝ) := by
      by_contra! h
      exact hne (funext fun i => Subtype.ext (h i))
    rcases lt_or_gt_of_ne hi with h | h
    · obtain ⟨p, hpx, hpy⟩ := cut x y i h
      obtain ⟨n, hn⟩ := he (true,p)
      exact ⟨n, by simpa [Function.comp_def, hn, g] using hpx,
        by simpa [Function.comp_def, hn, g] using hpy⟩
    · obtain ⟨p, hpy, hpx⟩ := cut y x i h
      obtain ⟨n, hn⟩ := he (false,p)
      exact ⟨n, by simpa [Function.comp_def, hn, g] using neg_lt_zero.mpr hpx,
        by simpa [Function.comp_def, hn, g] using neg_pos.mpr hpy⟩

end OMA.S_mo_330255

end

/-- The Hilbert-cube case of Lipin's theorem on relatively functionally countable sets. -/
theorem OMA.solution : type_of% @OMA.S_mo_330255.main := by
  intro A hA
  obtain ⟨t, bound, nz, sep⟩ := OMA.S_mo_330255.exists_separating_tests A hA
  apply Lipin.Coding.countable_of_step (Lipin.Coding.initial _ A) hA t bound nz sep
  intro S test bounded nonzero η hη
  apply Lipin.Coding.assemble_global_step S test η hη.le
  intro i
  exact Lipin.Coding.lift_parent A hA (S.patch i) S.f test bounded nonzero hη (S.on_axis i)
