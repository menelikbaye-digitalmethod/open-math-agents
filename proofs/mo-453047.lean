import OMAStatements.S_mo_453047

/- Rotations on alternating pairs of coordinates. -/

open scoped Topology
open Set Filter
noncomputable section

namespace MO453047Proof

def rotate (b : ℕ) (θ : ℂ) (v : ℕ → ℂ) (j : ℕ) : ℂ :=
  if j < b then v j
  else if (j - b) % 2 = 0 then Complex.cos θ * v j + Complex.sin θ * v (j + 1)
  else Complex.cos θ * v j - Complex.sin θ * v (j - 1)

lemma rotate_even {b j : ℕ} (h : b ≤ j) (he : (j-b)%2 = 0) (θ : ℂ) (v : ℕ → ℂ) :
    rotate b θ v j = Complex.cos θ * v j + Complex.sin θ * v (j+1) := by
  simp [rotate, Nat.not_lt.mpr h, he]

lemma rotate_odd {b j : ℕ} (h : b ≤ j) (ho : (j-b)%2 ≠ 0) (θ : ℂ) (v : ℕ → ℂ) :
    rotate b θ v j = Complex.cos θ * v j - Complex.sin θ * v (j-1) := by
  simp [rotate, Nat.not_lt.mpr h, ho]

lemma rotate_neg_cancel (b : ℕ) (θ : ℂ) (v : ℕ → ℂ) :
    rotate b (-θ) (rotate b θ v) = v := by
  funext j
  by_cases h : j < b
  · simp [rotate, h]
  have hb : b ≤ j := by omega
  by_cases he : (j - b) % 2 = 0
  · have hs : b ≤ j + 1 := by omega
    have ho : ((j+1)-b)%2 ≠ 0 := by omega
    rw [rotate_even hb he, rotate_even hb he, rotate_odd hs ho]
    simp only [Complex.cos_neg, Complex.sin_neg, Nat.add_sub_cancel]
    calc
      _ = (Complex.sin θ ^ 2 + Complex.cos θ ^ 2) * v j := by ring
      _ = v j := by rw [Complex.sin_sq_add_cos_sq, one_mul]
  · have hs : b ≤ j - 1 := by omega
    have he' : ((j-1)-b)%2 = 0 := by omega
    have hj : j - 1 + 1 = j := by omega
    rw [rotate_odd hb he, rotate_odd hb he, rotate_even hs he', hj]
    simp only [Complex.cos_neg, Complex.sin_neg]
    calc
      _ = (Complex.sin θ ^ 2 + Complex.cos θ ^ 2) * v j := by ring
      _ = v j := by rw [Complex.sin_sq_add_cos_sq, one_mul]

def rotation (b : ℕ) (θ : ℂ) : (ℕ → ℂ) ≃ₗ[ℂ] (ℕ → ℂ) where
  toFun := rotate b θ
  invFun := rotate b (-θ)
  left_inv := rotate_neg_cancel b θ
  right_inv v := by simpa using rotate_neg_cancel b (-θ) v
  map_add' v w := by
    funext j
    by_cases h : j < b <;> by_cases he : (j-b)%2 = 0 <;>
      simp [rotate, Pi.add_apply, h, he] <;> ring
  map_smul' a v := by
    funext j
    by_cases h : j < b <;> by_cases he : (j-b)%2 = 0 <;>
      simp [rotate, Pi.smul_apply, smul_eq_mul, h, he] <;> ring

lemma rotate_tail {b N : ℕ} {θ : ℂ} {v : ℕ → ℂ} (hv : ∀ j ≥ N, v j = 0) :
    ∀ j ≥ N + 1, rotate b θ v j = 0 := by
  intro j hj
  have h₀ := hv j (by omega)
  have h₁ := hv (j+1) (by omega)
  have h₂ := hv (j-1) (by omega)
  simp [rotate, h₀, h₁, h₂]

lemma analyticAt_rotate {b j : ℕ} {θ : ℂ → ℂ} {v : ℂ → ℕ → ℂ} {z : ℂ}
    (ha : AnalyticAt ℂ θ z) (hv : ∀ k, AnalyticAt ℂ (fun w ↦ v w k) z) :
    AnalyticAt ℂ (fun w ↦ rotate b (θ w) (v w) j) z := by
  by_cases h : j < b
  · simpa [rotate,h] using hv j
  by_cases he : (j-b)%2 = 0
  · simp only [rotate, h, he, if_false, if_true]
    exact ((Complex.analyticAt_cos.comp ha).mul (hv j)).add
      ((Complex.analyticAt_sin.comp ha).mul (hv (j + 1)))
  · simp only [rotate, h, he, if_false]
    exact ((Complex.analyticAt_cos.comp ha).mul (hv j)).sub
      ((Complex.analyticAt_sin.comp ha).mul (hv (j - 1)))

end MO453047Proof

/- Sections in two frames on overlapping half-planes. -/

namespace MO453047Proof

open OMA.S_mo_453047
open CategoryTheory TopologicalSpace Opposite Limits Set
open scoped ContDiff Manifold Topology

noncomputable section

abbrev Plane := TopCat.of ℂ
abbrev planeRing := holomorphicRing (E := ℂ) (X := ℂ)
abbrev planeTopology := Opens.grothendieckTopology Plane
abbrev Vec := ℕ → ℂ

def offset (side : Bool) : ℕ := if side then 1 else 0

def pole (a : ℝ) (side : Bool) : ℂ := if side then (a : ℂ) else -(a : ℂ)

def direction (side : Bool) : ℂ := if side then -1 else 1

def angle (a : ℝ) (side : Bool) (z : ℂ) : ℂ :=
  (Real.pi : ℂ) * (direction side / (z - pole a side))

def chart (a : ℝ) : Bool → Opens Plane
  | false => ⟨{z | z.re < a}, isOpen_lt Complex.continuous_re continuous_const⟩
  | true => ⟨{z | -a < z.re}, isOpen_lt continuous_const Complex.continuous_re⟩

def frame (a : ℝ) (side : Bool) (z : ℂ) : Vec ≃ₗ[ℂ] Vec :=
  (rotation (offset side) (angle a side z)).symm

lemma angle_analytic {a : ℝ} {side : Bool} {z : ℂ} (h : z ≠ pole a side) :
    AnalyticAt ℂ (angle a side) z := by
  unfold angle
  exact analyticAt_const.mul (analyticAt_const.div (analyticAt_id.sub analyticAt_const)
    (sub_ne_zero.mpr h))

lemma pole_not_mem_other (a : ℝ) (side : Bool) : pole a side ∉ chart a (!side) := by
  cases side <;> simp [pole,chart]

lemma analytic_extension {U : Opens Plane} {f : U → ℂ}
    (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f) :
    AnalyticOnNhd ℂ (Function.extend Subtype.val f 0) (U : Set ℂ) := by
  intro z hz
  let x : U := ⟨z,hz⟩
  apply ContDiffAt.analyticAt
  apply ContMDiffAt.contDiffAt
  apply (contMDiffAt_subtype_iff (x := x)).mp
  have h : (fun y : U ↦ Function.extend Subtype.val f 0 y.val) = f := by
    funext y
    exact Subtype.val_injective.extend_apply f 0 y
  rw [h]
  exact hf x

lemma contMDiffAt_rotate {U : Opens Plane} {b j : ℕ} {θ : ℂ → ℂ} {v : U → Vec} {x : U}
    (ha : AnalyticAt ℂ θ (x : ℂ))
    (hv : ∀ k, ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun w : U ↦ v w k)) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun w : U ↦ rotate b (θ w) (v w) j) x := by
  let extended : ℂ → Vec := fun z k ↦ Function.extend Subtype.val (fun w : U ↦ v w k) 0 z
  have hex : ∀ k, AnalyticAt ℂ (fun w ↦ extended w k) (x : ℂ) :=
    fun k ↦ analytic_extension (hv k) x x.2
  have heq : ∀ w : U, extended w = v w := fun w ↦
    funext fun k ↦ Subtype.val_injective.extend_apply (fun y : U ↦ v y k) 0 w
  have h := analyticAt_rotate (b := b) (j := j) ha hex
  have hh := (contMDiffAt_subtype_iff (n := ω) (x := x)).mpr h.contDiffAt.contMDiffAt
  simpa only [heq] using hh

def finiteTail {U : Opens Plane} (f : U → Vec) : Prop :=
  ∃ N : ℕ, ∀ (x : U) (j : ℕ), N ≤ j → f x j = 0

def frameRegular (a : ℝ) {U : Opens Plane} (f : U → Vec) : Prop :=
  ∀ (side : Bool) (V : Opens Plane) (hVU : V ≤ U), V ≤ chart a side →
    ∀ j, ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω
      (fun z : V ↦ frame a side z (f (Opens.inclusion hVU z)) j)

def framedPrelocal (a : ℝ) : TopCat.PrelocalPredicate (X := Plane) (fun _ ↦ Vec) where
  pred {_} f := finiteTail f ∧ frameRegular a f
  res {_ _} i _ h :=
    ⟨⟨h.1.choose, fun z j hj ↦ h.1.choose_spec (Opens.inclusion i.le z) j hj⟩,
      fun side V hV hc j ↦ h.2 side V (hV.trans i.le) hc j⟩

lemma frameRegular_of_local (a : ℝ) {U : Opens Plane} {f : U → Vec}
    (h : (framedPrelocal a).sheafify.pred f) : frameRegular a f := by
  intro side V hVU hV j
  apply (holomorphicPredicate (E := ℂ) (X := ℂ)).locality
  intro x
  obtain ⟨W, hxW, i, hW⟩ := h (Opens.inclusion hVU x)
  refine ⟨V ⊓ W, ⟨x.2,hxW⟩, Opens.infLELeft V W, ?_⟩
  exact hW.2 side _ inf_le_right (inf_le_left.trans hV) j

abbrev Holo (U : Opens Plane) := C^ω⟮𝓘(ℂ), U; 𝓘(ℂ), ℂ⟯

abbrev asHolo {U : Opens Plane} (r : planeRing.obj.obj (op U)) : Holo U := r

local instance (U : Opens Plane) : Module (planeRing.obj.obj (op U)) (U → Vec) :=
  letI (x : U) : Module (planeRing.obj.obj (op U)) Vec :=
    Module.compHom Vec (ContMDiffMap.evalRingHom (I := 𝓘(ℂ)) (I' := 𝓘(ℂ)) (n := ω) x)
  inferInstance

def framedSubmodule (a : ℝ) (U : Opens Plane) :
    Submodule (planeRing.obj.obj (op U)) (U → Vec) where
  carrier := {f | (framedPrelocal a).sheafify.pred f}
  zero_mem' := TopCat.PrelocalPredicate.sheafifyOf (P := framedPrelocal a) <| by
    exact ⟨⟨0, fun _ _ _ ↦ rfl⟩, fun side V hV hc j ↦ by simp; exact contMDiff_const⟩
  add_mem' {f g} hf hg := by
    apply (framedPrelocal a).sheafify_inductionOn₂' (framedPrelocal a) (framedPrelocal a) (fun x y ↦ x+y)
      (ha := hf) (hb := hg)
    intro U V f g hf hg
    obtain ⟨N, hN⟩ := hf.1
    obtain ⟨M, hM⟩ := hg.1
    refine ⟨⟨N+M, fun z j hj ↦ ?_⟩, ?_⟩
    · simp [hN _ j (by omega),hM _ j (by omega)]
    · intro side W hW hc j
      simp only [map_add, Pi.add_apply]
      exact (hf.2 side W (hW.trans inf_le_left) hc j).add
        (hg.2 side W (hW.trans inf_le_right) hc j)
  smul_mem' r f hf := by
    intro x
    rcases hf x with ⟨V, hxV, i, hf⟩
    refine ⟨V,hxV,i, ?_⟩
    obtain ⟨N,hN⟩ := hf.1
    refine ⟨⟨N,fun z j hj ↦ ?_⟩, ?_⟩
    · change (asHolo r (Opens.inclusion i.le z) • f (Opens.inclusion i.le z)) j = 0
      have hz : f (Opens.inclusion i.le z) j = 0 := hN z j hj
      rw [Pi.smul_apply, hz, smul_zero]
    · intro side W hW hc j
      change ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun z : W ↦
        frame a side z (asHolo r (Opens.inclusion i.le (Opens.inclusion hW z)) • f (Opens.inclusion i.le (Opens.inclusion hW z))) j)
      simp only [map_smul, Pi.smul_apply, smul_eq_mul]
      exact ((asHolo r).contMDiff.comp (contMDiff_inclusion (hW.trans i.le))).mul
        (hf.2 side W hW hc j)

def framedPresheaf (a : ℝ) : PresheafOfModules planeRing.obj where
  obj U := ModuleCat.of _ (framedSubmodule a (unop U))
  map {U V} i := by
    letI : Module (planeRing.obj.obj U) (framedSubmodule a (unop V)) :=
      Module.compHom (framedSubmodule a (unop V)) (planeRing.obj.map i).hom
    exact ModuleCat.ofHom (X := framedSubmodule a (unop U)) (Y := framedSubmodule a (unop V))
      { toFun f := ⟨fun z ↦ f.val (Opens.inclusion i.unop.le z), (framedPrelocal a).sheafify.res i.unop f.val f.prop⟩
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

def framedSheaf (a : ℝ) : SheafOfModules planeRing where
  val := framedPresheaf a
  isSheaf := by
    rw [CategoryTheory.Presheaf.isSheaf_iff_isSheaf_forget _ _ (CategoryTheory.forget AddCommGrpCat)]
    exact (TopCat.subsheafToTypes (framedPrelocal a).sheafify).property

end

end MO453047Proof

/- Vanishing on disks containing the two marked points. -/

namespace MO453047Proof

open CategoryTheory TopologicalSpace Opposite Limits Set Filter
open scoped ContDiff Manifold Topology
noncomputable section

abbrev disk (r : ℝ) : Opens Plane := ⟨Metric.ball (0 : ℂ) r, Metric.isOpen_ball⟩

abbrev overlap (a : ℝ) (U : Opens Plane) : Opens Plane :=
  (U ⊓ chart a false) ⊓ chart a true

lemma overlap_chart (a : ℝ) (U : Opens Plane) (side : Bool) :
    overlap a U ≤ chart a side := by
  cases side
  · exact inf_le_left.trans inf_le_right
  · exact inf_le_right

lemma chart_cover {a : ℝ} (ha : 0 < a) (z : ℂ) : ∃ side, z ∈ chart a side := by
  by_cases hz : z.re < a
  · exact ⟨false, hz⟩
  · exact ⟨true, by change -a < z.re; linarith⟩

lemma chart_convex (a : ℝ) (side : Bool) : Convex ℝ (chart a side : Set ℂ) := by
  cases side
  · exact convex_halfSpace_re_lt a
  · exact convex_halfSpace_re_gt (-a)

lemma disk_convex (r : ℝ) : Convex ℝ (disk r : Set ℂ) := convex_ball 0 r

lemma pole_mem_disk {a r : ℝ} (ha : 0 < a) (har : a < r) (side : Bool) :
    pole a side ∈ disk r := by
  change dist (pole a side) (0 : ℂ) < r
  rw [dist_zero_right]
  cases side <;> simp [pole,abs_of_pos ha,har]

lemma pole_mem_chart {a : ℝ} (ha : 0 < a) (side : Bool) : pole a side ∈ chart a side := by
  cases side <;> simp [pole,chart] <;> linarith

lemma zero_mem_overlap {a r : ℝ} (ha : 0 < a) (har : a < r) : (0 : ℂ) ∈ overlap a (disk r) := by
  have hr : 0 < r := ha.trans har
  change ((0 : ℂ) ∈ Metric.ball 0 r ∧ (0 : ℂ).re < a) ∧ -a < (0 : ℂ).re
  simp [hr,ha]

def sample (a : ℝ) (side : Bool) (shift : ℝ) (n : ℕ) : ℂ :=
  pole a side + direction side * ((((n : ℝ) + shift)⁻¹ : ℝ) : ℂ)

lemma sample_tendsto (a : ℝ) (side : Bool) (shift : ℝ) :
    Tendsto (sample a side shift) atTop (𝓝 (pole a side)) := by
  have h₀ : Tendsto (fun n : ℕ ↦ (n : ℝ) + shift) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h₁ : Tendsto (fun n : ℕ ↦ ((((n : ℝ) + shift)⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp h₀)
  unfold sample
  simpa only [Complex.ofReal_zero, mul_zero, add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.mul h₁ :
    Tendsto (fun n : ℕ ↦ direction side * ((((n : ℝ) + shift)⁻¹ : ℝ) : ℂ)) atTop
      (𝓝 (direction side * ((0 : ℝ) : ℂ))))

lemma sample_angle {a : ℝ} {side : Bool} {shift : ℝ} (hshift : 0 < shift) (n : ℕ) :
    angle a side (sample a side shift n) = (Real.pi : ℂ) * ((n : ℂ) + (shift : ℂ)) := by
  have h : ((n : ℂ) + (shift : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_add]
    exact_mod_cast (show (n : ℝ) + shift ≠ 0 by positivity)
  have hd : direction side ≠ 0 := by cases side <;> simp [direction]
  unfold angle sample
  rw [add_sub_cancel_left, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_natCast]
  congr 1
  field_simp

lemma sample_other {a : ℝ} {side : Bool} {shift : ℝ} (hshift : 0 < shift) (n : ℕ) :
    sample a side shift n ∈ chart a (!side) := by
  have hi : 0 < ((n : ℝ)+shift)⁻¹ := by positivity
  cases side
  · change -a < (sample a false shift n).re
    simp only [sample, pole, direction, Bool.false_eq_true, if_false, one_mul, Complex.add_re, Complex.neg_re, Complex.ofReal_re]
    linarith
  · change (sample a true shift n).re < a
    simp only [sample, pole, direction, if_true, neg_one_mul, Complex.add_re, Complex.neg_re, Complex.ofReal_re]
    linarith

lemma sample_in_overlap {a r shift : ℝ} (ha : 0 < a) (har : a < r) (hshift : 0 < shift)
    (side : Bool) :
    ∀ᶠ n : ℕ in atTop, sample a side shift n ∈ overlap a (disk r) := by
  have h := (sample_tendsto a side shift).eventually
    ((disk r ⊓ chart a side).isOpen.mem_nhds ⟨pole_mem_disk ha har side, pole_mem_chart ha side⟩)
  filter_upwards [h] with n hn
  have hh := sample_other (side := side) (a := a) hshift n
  cases side
  · exact ⟨hn,hh⟩
  · exact ⟨⟨hn.1,hh⟩,hn.2⟩

lemma sample_punctured {a shift : ℝ} (hshift : 0 < shift) (side : Bool) :
    Tendsto (sample a side shift) atTop (𝓝[≠] (pole a side)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨sample_tendsto a side shift, Eventually.of_forall fun n ↦ ?_⟩
  change sample a side shift n ≠ pole a side
  intro h
  exact pole_not_mem_other a side (h ▸ sample_other hshift n)

lemma freq_sample_zero {a r shift : ℝ} {f : ℂ → ℂ}
    (ha : 0 < a) (har : a < r) (hshift : 0 < shift) (side : Bool)
    (hf : ∀ n, sample a side shift n ∈ overlap a (disk r) → f (sample a side shift n) = 0) :
    ∃ᶠ z : ℂ in 𝓝[≠] (pole a side), f z = 0 :=
  (sample_punctured hshift side).frequently
    (((sample_in_overlap ha har hshift side).mono hf).frequently)

lemma sample_sin_zero (a : ℝ) (side : Bool) (n : ℕ) :
    Complex.sin (angle a side (sample a side 1 n)) = 0 := by
  rw [sample_angle (by norm_num), Complex.ofReal_one, mul_comm]
  exact_mod_cast Complex.sin_nat_mul_pi (n+1)

lemma sample_cos_zero (a : ℝ) (side : Bool) (n : ℕ) :
    Complex.cos (angle a side (sample a side (3/2) n)) = 0 := by
  rw [sample_angle (by norm_num)]
  have h : (Real.pi : ℂ) * ((n : ℂ) + ((3/2 : ℝ) : ℂ)) =
      (↑(n+1) : ℂ) * (Real.pi : ℂ) + (Real.pi : ℂ) / 2 := by push_cast; ring
  rw [h, Complex.cos_add, Complex.cos_pi_div_two, Complex.sin_nat_mul_pi]
  ring

def frameExt {U : Opens Plane} (a : ℝ) (side : Bool) (f : U → Vec) (j : ℕ) : ℂ → ℂ :=
  Function.extend Subtype.val (fun z : ↥(U ⊓ chart a side) ↦ frame a side z (f ⟨z,z.2.1⟩) j) 0

lemma frameExt_eq {U : Opens Plane} (a : ℝ) (side : Bool) (f : U → Vec) (j : ℕ)
    (z : ℂ) (hz : z ∈ U ⊓ chart a side) :
    frameExt a side f j z = frame a side z (f ⟨z,hz.1⟩) j :=
  Subtype.val_injective.extend_apply _ _ ⟨z,hz⟩

lemma frameExt_analyticOn {U : Opens Plane} {a : ℝ} {side : Bool} {f : U → Vec} (j : ℕ)
    (hf : frameRegular a f) :
    AnalyticOnNhd ℂ (frameExt a side f j) (↑(U ⊓ chart a side) : Set ℂ) :=
  analytic_extension (hf side _ inf_le_left inf_le_right j)

lemma raw_eq_rotate {U : Opens Plane} {a : ℝ} {side : Bool} {f : U → Vec}
    {z : ℂ} (hz : z ∈ U ⊓ chart a side) :
    rotate (offset side) (angle a side z) (fun k ↦ frameExt a side f k z) = f ⟨z,hz.1⟩ := by
  have h : (fun k ↦ frameExt a side f k z) = frame a side z (f ⟨z,hz.1⟩) :=
    funext fun k ↦ frameExt_eq a side f k z hz
  rw [h]
  exact (frame a side z).symm_apply_apply _

def rawExt {U : Opens Plane} (f : U → Vec) (j : ℕ) : ℂ → ℂ :=
  Function.extend Subtype.val (fun z : U ↦ f z j) 0

lemma rawExt_eq {U : Opens Plane} (f : U → Vec) (j : ℕ) {z : ℂ} (hz : z ∈ U) :
    rawExt f j z = f ⟨z,hz⟩ j :=
  Subtype.val_injective.extend_apply _ _ ⟨z,hz⟩

lemma rawExt_analyticOn {U : Opens Plane} {a : ℝ} {f : U → Vec}
    (j : ℕ) (hf : frameRegular a f) :
    AnalyticOnNhd ℂ (rawExt f j) (overlap a U : Set ℂ) := by
  intro z hz
  have hn : z ≠ pole a false := fun h ↦ pole_not_mem_other a false (h ▸ hz.2)
  have h := analyticAt_rotate (b := offset false) (j := j) (angle_analytic hn)
    (fun k ↦ frameExt_analyticOn (side := false) k hf z hz.1)
  apply h.congr
  filter_upwards [(overlap a U).isOpen.mem_nhds hz] with w hw
  rw [rawExt_eq f j hw.1.1]
  exact congrFun (raw_eq_rotate (side := false) (f := f) hw.1) j

lemma adjacent_vanish {a r : ℝ} (ha : 0 < a) (har : a < r)
    {side : Bool} {j : ℕ} (hb : offset side ≤ j) (he : (j - offset side) % 2 = 0)
    {f : disk r → Vec} (hf : frameRegular a f)
    (hz : EqOn (rawExt f (j+1)) 0 (overlap a (disk r) : Set ℂ)) :
    EqOn (rawExt f j) 0 (overlap a (disk r) : Set ℂ) := by
  let h₀ := frameExt a side f j
  let h₁ := frameExt a side f (j+1)
  have hD (z : ℂ) (hz : z ∈ overlap a (disk r)) : z ∈ disk r ⊓ chart a side :=
    ⟨hz.1.1, overlap_chart a _ side hz⟩
  have hmem : pole a side ∈ disk r ⊓ chart a side :=
    ⟨pole_mem_disk ha har side,pole_mem_chart ha side⟩
  have hconn : IsPreconnected (↑(disk r ⊓ chart a side) : Set ℂ) :=
    ((disk_convex r).inter (chart_convex a side)).isPreconnected
  have hsum (z : ℂ) (h : z ∈ overlap a (disk r)) :
      Complex.cos (angle a side z) * h₁ z - Complex.sin (angle a side z) * h₀ z = 0 := by
    have hh := congrFun (raw_eq_rotate (side := side) (f := f) (hD z h)) (j+1)
    rw [rotate_odd (by omega) (by omega), Nat.add_sub_cancel] at hh
    rw [hh, ← rawExt_eq f (j+1) h.1.1]
    exact hz h
  have f₁zero : EqOn h₁ 0 (↑(disk r ⊓ chart a side) : Set ℂ) := by
    apply (frameExt_analyticOn (side := side) (j+1) hf).eqOn_zero_of_preconnected_of_frequently_eq_zero hconn hmem
    apply freq_sample_zero ha har (by norm_num : (0:ℝ) < 1) side
    intro n hn
    have hsin := sample_sin_zero a side n
    have hc : Complex.cos (angle a side (sample a side 1 n)) ≠ 0 := by
      intro h
      simpa [h,hsin] using Complex.sin_sq_add_cos_sq (angle a side (sample a side 1 n))
    exact (mul_eq_zero.mp (by simpa [hsin] using hsum _ hn)).resolve_left hc
  have f₀zero : EqOn h₀ 0 (↑(disk r ⊓ chart a side) : Set ℂ) := by
    apply (frameExt_analyticOn (side := side) j hf).eqOn_zero_of_preconnected_of_frequently_eq_zero hconn hmem
    apply freq_sample_zero ha har (by norm_num : (0:ℝ) < 3/2) side
    intro n hn
    have hcos := sample_cos_zero a side n
    have hs : Complex.sin (angle a side (sample a side (3/2) n)) ≠ 0 := by
      intro h
      simpa [h,hcos] using Complex.sin_sq_add_cos_sq (angle a side (sample a side (3/2) n))
    exact (mul_eq_zero.mp (by simpa [hcos] using hsum _ hn)).resolve_left hs
  intro z hz'
  rw [rawExt_eq f j hz'.1.1, ← congrFun (raw_eq_rotate (side := side) (f := f) (hD z hz')) j]
  rw [rotate_even hb he]
  change _ * h₀ z + _ * h₁ z = 0
  simp only [f₀zero (hD z hz'), f₁zero (hD z hz'), Pi.zero_apply, mul_zero, add_zero]

end

end MO453047Proof

namespace MO453047Proof

open CategoryTheory TopologicalSpace Opposite Limits Set Filter
open scoped ContDiff Manifold Topology
noncomputable section

lemma framedDisk_zero {a r : ℝ} (ha : 0 < a) (har : a < r)
    (s : framedSubmodule a (disk r)) : s = 0 := by
  let f := s.val
  have hlocal : (framedPrelocal a).sheafify.pred f := s.prop
  have hf := frameRegular_of_local a hlocal
  let W := overlap a (disk r)
  have hW₀ : (0 : ℂ) ∈ W := zero_mem_overlap ha har
  have hWconn : IsPreconnected (W : Set ℂ) :=
    (((disk_convex r).inter (chart_convex a false)).inter (chart_convex a true)).isPreconnected
  obtain ⟨V, hV₀, i, hV⟩ := hlocal ⟨0,hW₀.1.1⟩
  obtain ⟨N, hN⟩ := hV.1
  let ZeroOnOverlap (j : ℕ) := EqOn (rawExt f j) 0 (W : Set ℂ)
  have hlarge (j : ℕ) (hj : N ≤ j) : ZeroOnOverlap j := by
    apply (rawExt_analyticOn j hf).eqOn_zero_of_preconnected_of_eventuallyEq_zero hWconn hW₀
    filter_upwards [V.isOpen.mem_nhds hV₀] with z hz
    rw [rawExt_eq f j (i.le hz)]
    exact hN ⟨z,hz⟩ j hj
  have hprev (j : ℕ) (h : ZeroOnOverlap (j+1)) : ZeroOnOverlap j := by
    by_cases he : j % 2 = 0
    · exact adjacent_vanish ha har (side := false) (by simp [offset]) (by simpa [offset] using he) hf h
    · exact adjacent_vanish ha har (side := true) (by simp [offset]; omega)
        (by simp [offset]; omega) hf h
  have hdown (k : ℕ) : ZeroOnOverlap (N-k) := by
    induction k with
    | zero => exact hlarge N le_rfl
    | succ k ih =>
      by_cases hk : k < N
      · apply hprev
        have h : N - (k+1) + 1 = N-k := by omega
        rwa [h]
      · have h : N - (k+1) = N-k := by omega
        rwa [h]
  have hall (j : ℕ) : ZeroOnOverlap j := by
    by_cases hj : N ≤ j
    · exact hlarge j hj
    · have h : N-(N-j) = j := by omega
      simpa only [h] using hdown (N-j)
  apply Subtype.ext
  funext z
  obtain ⟨side,hz⟩ := chart_cover ha (z : ℂ)
  apply (frame a side z).injective
  change frame a side z (f z) = frame a side z 0
  rw [map_zero]
  funext j
  have hD := ((disk_convex r).inter (chart_convex a side)).isPreconnected
  have hD₀ : (0 : ℂ) ∈ disk r ⊓ chart a side := ⟨hW₀.1.1, overlap_chart a _ side hW₀⟩
  have hzero := (frameExt_analyticOn (side := side) j hf).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hD hD₀ (by
      filter_upwards [W.isOpen.mem_nhds hW₀] with w hw
      rw [frameExt_eq a side f j w ⟨hw.1.1,overlap_chart a _ side hw⟩]
      have hwzero : f ⟨w,hw.1.1⟩ = 0 := by
        funext l
        have hl := hall l hw
        rw [rawExt_eq f l hw.1.1] at hl
        exact hl
      rw [hwzero,map_zero]
      rfl)
  have heq := hzero (x := (z : ℂ)) (show (z : ℂ) ∈ disk r ⊓ chart a side from ⟨z.2,hz⟩)
  rw [frameExt_eq a side f j z ⟨z.2,hz⟩] at heq
  exact heq

lemma disk_sections_subsingleton {a r : ℝ} (ha : 0 < a) (har : a < r) :
    Subsingleton ((framedSheaf a).over (disk r)).sections := by
  constructor
  intro s t
  let q := Over.mk (𝟙 (disk r))
  have hs : s.val (op q) = 0 := framedDisk_zero ha har _
  have ht : t.val (op q) = 0 := framedDisk_zero ha har _
  apply PresheafOfModules.sections_ext
  intro U
  let i : unop U ⟶ q := Over.homMk (unop U).hom (by simp [q])
  rw [← s.property i.op, ← t.property i.op, hs, ht]

end

end MO453047Proof

/- Identifying each chart restriction with a free sheaf of modules. -/

namespace MO453047Proof

open CategoryTheory TopologicalSpace Opposite Limits Set
open scoped ContDiff Manifold Topology
noncomputable section

def assemble (a : ℝ) (side : Bool) {U : Opens Plane} (hU : U ≤ chart a side)
    (c : ℕ → Holo U) (hc : ∃ N : ℕ, ∀ j ≥ N, c j = 0) : framedSubmodule a U := by
  refine ⟨fun z ↦ (frame a side z).symm (fun j ↦ c j z), ?_⟩
  change (framedPrelocal a).sheafify.pred (U := U)
    (fun z : U ↦ (frame a side z).symm (fun j ↦ c j z))
  apply TopCat.PrelocalPredicate.sheafifyOf (P := framedPrelocal a)
  obtain ⟨N,hN⟩ := hc
  refine ⟨⟨N+1, fun z j hj ↦ ?_⟩, ?_⟩
  · change rotate (offset side) (angle a side z) (fun k ↦ c k z) j = 0
    apply rotate_tail (N := N) (v := fun k ↦ c k z) _ j hj
    intro k hk
    rw [hN k hk]
    rfl
  · intro t V hVU hV j
    by_cases ht : t = side
    · subst t
      change ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun z : V ↦
        frame a side z ((frame a side z).symm (fun k ↦ c k (Opens.inclusion hVU z))) j)
      simp only [LinearEquiv.apply_symm_apply]
      exact (c j).contMDiff.comp (contMDiff_inclusion hVU)
    · intro z
      have hts : t = !side := by cases t <;> cases side <;> first | rfl | contradiction
      have hst : side = !t := by cases t <;> cases side <;> first | rfl | contradiction
      have hne₂ : (z : ℂ) ≠ pole a t := by
        intro h
        apply pole_not_mem_other a t
        rw [← h, ← hst]
        exact hU (hVU z.2)
      change ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun w : V ↦
        rotate (offset t) (-angle a t w)
          (rotate (offset side) (angle a side w) (fun k ↦ c k (Opens.inclusion hVU w))) j) z
      apply contMDiffAt_rotate (angle_analytic hne₂).neg
      intro k w
      apply contMDiffAt_rotate (x := w)
      · apply angle_analytic
        intro h
        apply pole_not_mem_other a side
        rw [← h, ← hts]
        exact hV w.2
      · intro l
        exact (c l).contMDiff.comp (contMDiff_inclusion hVU)

lemma frame_assemble (a : ℝ) (side : Bool) {U : Opens Plane} (hU : U ≤ chart a side)
    (c : ℕ → Holo U) (hc : ∃ N : ℕ, ∀ j ≥ N, c j = 0) (z : U) :
    frame a side z ((assemble a side hU c hc).val z) = fun j ↦ c j z := by
  exact (frame a side z).apply_symm_apply _

def basisSection (a : ℝ) (side : Bool) {U : Opens Plane} (hU : U ≤ chart a side)
    (j : ℕ) : framedSubmodule a U :=
  assemble a side hU (fun k ↦ ⟨fun _ ↦ if k = j then 1 else 0, contMDiff_const⟩)
    ⟨j+1, fun k hk ↦ by
      apply ContMDiffMap.ext
      intro x
      have h : k ≠ j := by omega
      simp [h]⟩

lemma frame_basisSection (a : ℝ) (side : Bool) {U : Opens Plane} (hU : U ≤ chart a side)
    (j k : ℕ) (z : U) :
    frame a side z ((basisSection a side hU j).val z) k = if k = j then 1 else 0 :=
  congrFun (frame_assemble a side hU _ _ z) k

def overBasis (a : ℝ) (side : Bool) (V : Opens Plane) (hV : V ≤ chart a side) (j : ℕ) :
    ((framedSheaf a).over V).sections :=
  PresheafOfModules.sectionsMk
    (fun U ↦ basisSection a side ((unop U).hom.le.trans hV) j)
    (by intros; rfl)

section FreeModel

variable {C : Type} [Category.{0} C] {J : GrothendieckTopology C}
    (R : CategoryTheory.Sheaf J RingCat.{0})

abbrev preFree : PresheafOfModules R.obj :=
  PresheafOfModules.freeObj ((Functor.const Cᵒᵖ).obj (ℕ : Type))

def constHomSections {M : PresheafOfModules R.obj} :
    (((Functor.const Cᵒᵖ).obj (ℕ : Type)) ⟶ M.presheaf ⋙ CategoryTheory.forget _) ≃
      (ℕ → M.sections) where
  toFun φ j := PresheafOfModules.sectionsMk (fun U ↦ φ.app U j)
    (fun {_ _} i ↦ (NatTrans.naturality_apply φ i j).symm)
  invFun s :=
    { app U := ↾fun j ↦ (s j).val U
      naturality := by
        intro X Y i
        ext j
        exact ((s j).property i).symm }
  left_inv φ := by ext; rfl
  right_inv s := rfl

def preFreeEquiv (M : PresheafOfModules R.obj) :
    (preFree R ⟶ M) ≃ (ℕ → M.sections) :=
  PresheafOfModules.freeHomEquiv.trans (constHomSections R)

lemma preFreeEquiv_apply {M : PresheafOfModules R.obj} (f : preFree R ⟶ M)
    (j : ℕ) (U : Cᵒᵖ) :
    (preFreeEquiv R M f j).val U = f.app U (ModuleCat.freeMk j) := rfl

lemma preFreeEquiv_comp {M N : PresheafOfModules R.obj} (f : preFree R ⟶ M) (g : M ⟶ N) :
    preFreeEquiv R N (f ≫ g) = fun j ↦ PresheafOfModules.sectionsMap g (preFreeEquiv R M f j) := by
  funext j
  apply PresheafOfModules.sections_ext
  intro U
  rw [preFreeEquiv_apply]
  change g.app U (f.app U (ModuleCat.freeMk j)) = g.app U ((preFreeEquiv R M f j).val U)
  rw [preFreeEquiv_apply]

variable [HasWeakSheafify J AddCommGrpCat.{0}] [J.WEqualsLocallyBijective AddCommGrpCat.{0}]

abbrev shFreeModel : SheafOfModules R :=
  (PresheafOfModules.sheafification (𝟙 R.obj)).obj (preFree R)

def shFreeEquiv (M : SheafOfModules R) :
    (shFreeModel R ⟶ M) ≃ (ℕ → M.sections) :=
  ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv _ _).trans (preFreeEquiv R M.val)

lemma shFreeEquiv_comp {M N : SheafOfModules R} (f : shFreeModel R ⟶ M) (g : M ⟶ N) :
    shFreeEquiv R N (f ≫ g) = fun j ↦ SheafOfModules.sectionsMap g (shFreeEquiv R M f j) := by
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)
  have h := adj.homEquiv_naturality_right f g
  change preFreeEquiv R N.val (adj.homEquiv _ _ (f ≫ g)) =
    (fun j ↦ PresheafOfModules.sectionsMap g.val (preFreeEquiv R M.val (adj.homEquiv _ _ f) j))
  change adj.homEquiv _ _ (f ≫ g) = (adj.homEquiv _ _ f) ≫ g.val at h
  erw [h]
  exact preFreeEquiv_comp R (adj.homEquiv _ _ f) g.val

def shFreeToFree : shFreeModel R ⟶ SheafOfModules.free (R := R) ℕ :=
  (shFreeEquiv R _).symm SheafOfModules.freeSection

lemma shFreeToFree_isIso : IsIso (shFreeToFree R) := by
  rw [isIso_iff_coyoneda_map_bijective]
  intro M
  apply ((shFreeEquiv R M).bijective.of_comp_iff' _).mp
  convert (SheafOfModules.freeHomEquiv M (I := ℕ)).bijective using 1
  funext f
  change shFreeEquiv R M (shFreeToFree R ≫ f) = SheafOfModules.freeHomEquiv M f
  rw [shFreeEquiv_comp]
  funext j
  have h := (shFreeEquiv R _).apply_symm_apply (SheafOfModules.freeSection (R := R) (I := ℕ))
  change shFreeEquiv R _ (shFreeToFree R) = _ at h
  rw [h]
  exact (SheafOfModules.freeHomEquiv_apply f j).symm

end FreeModel

end

end MO453047Proof

namespace MO453047Proof

open CategoryTheory TopologicalSpace Opposite Limits Set
open scoped ContDiff Manifold Topology
noncomputable section

abbrev overVal {a : ℝ} {V : Opens Plane} {U : (Over V)ᵒᵖ}
    (s : ((framedSheaf a).over V).val.obj U) : framedSubmodule a (unop U).left := s

abbrev overCoeff {V : Opens Plane} {U : (Over V)ᵒᵖ}
    (r : (planeRing.over V).obj.obj U) : Holo (unop U).left := r

def framedFromPre (a : ℝ) (side : Bool) (V : Opens Plane) (hV : V ≤ chart a side) :
    preFree (planeRing.over V) ⟶ ((framedSheaf a).over V).val :=
  (preFreeEquiv (planeRing.over V) _).symm (overBasis a side V hV)

lemma framedFromPre_basis {a : ℝ} {side : Bool} {V : Opens Plane} (hV : V ≤ chart a side)
    (U : (Over V)ᵒᵖ) (j : ℕ) :
    (framedFromPre a side V hV).app U (ModuleCat.freeMk j) =
      (overBasis a side V hV j).val U := by
  have h := (preFreeEquiv (planeRing.over V) _).apply_symm_apply (overBasis a side V hV)
  exact (preFreeEquiv_apply (planeRing.over V) _ j U).symm.trans
    (congrArg (fun s ↦ (s j).val U) h)

lemma framedFromPre_eval {a : ℝ} {side : Bool} {V : Opens Plane} (hV : V ≤ chart a side)
    (U : (Over V)ᵒᵖ) (c : ℕ →₀ (planeRing.over V).obj.obj U) (z : (unop U).left) (k : ℕ) :
    frame a side z ((overVal ((framedFromPre a side V hV).app U c)).val z) k =
      overCoeff (c k) z := by
  induction c using Finsupp.induction_linear with
  | zero =>
    rw [show (0 : ℕ →₀ (planeRing.over V).obj.obj U) =
      (0 : (preFree (planeRing.over V)).obj U) from rfl, map_zero]
    change frame a side z 0 k = 0
    rw [map_zero]
    rfl
  | add c d hc hd =>
    have hmap : (framedFromPre a side V hV).app U (c+d) =
        (framedFromPre a side V hV).app U c + (framedFromPre a side V hV).app U d :=
      map_add ((framedFromPre a side V hV).app U).hom c d
    rw [hmap]
    change frame a side z (((overVal ((framedFromPre a side V hV).app U c)).val z) +
      ((overVal ((framedFromPre a side V hV).app U d)).val z)) k =
      overCoeff ((c+d) k) z
    rw [map_add, Pi.add_apply, hc, hd]
    rfl
  | single j r =>
    have hh : (framedFromPre a side V hV).app U (Finsupp.single j r) =
        r • (framedFromPre a side V hV).app U (ModuleCat.freeMk j) := by
      have hsingle : (Finsupp.single j r : ℕ →₀ (planeRing.over V).obj.obj U) =
          r • Finsupp.single j 1 := (Finsupp.smul_single_one _ _).symm
      calc
        _ = (framedFromPre a side V hV).app U (r • ModuleCat.freeMk j) :=
          congrArg (fun c : (preFree (planeRing.over V)).obj U ↦
            (framedFromPre a side V hV).app U c) hsingle
        _ = _ := map_smul ((framedFromPre a side V hV).app U).hom r _
    rw [hh, framedFromPre_basis]
    change frame a side z (overCoeff r z • ((basisSection a side ((unop U).hom.le.trans hV) j).val z)) k =
      overCoeff (Finsupp.single j r k) z
    rw [map_smul, Pi.smul_apply, frame_basisSection]
    by_cases h : k = j
    · subst k
      simp [Finsupp.single_eq_same, smul_eq_mul]
    · rw [if_neg h, smul_zero, Finsupp.single_eq_of_ne h]
      rfl

def localFreeIso (a : ℝ) (side : Bool) (V : Opens Plane) (hV : V ≤ chart a side) :
    SheafOfModules.free (R := planeRing.over V) ℕ ≅ (framedSheaf a).over V := by
  let R := planeRing.over V
  let J := planeTopology.over V
  let M := (framedSheaf a).over V
  let f := framedFromPre a side V hV
  let g := (PresheafOfModules.toPresheaf R.obj).map f
  have hinj : Presheaf.IsLocallyInjective J g := by
    apply Presheaf.isLocallyInjective_of_injective
    intro U c d hcd
    change (f.app U) c = (f.app U) d at hcd
    apply Finsupp.ext
    intro j
    apply ContMDiffMap.ext
    intro z
    have hc := framedFromPre_eval hV U c z j
    have hd := framedFromPre_eval hV U d z j
    rw [show (framedFromPre a side V hV).app U c =
      (framedFromPre a side V hV).app U d from hcd] at hc
    exact hc.symm.trans hd
  have hsurj : Presheaf.IsLocallySurjective J g := by
    constructor
    intro U s
    rw [planeTopology.mem_over_iff, Opens.mem_grothendieckTopology]
    intro z hz
    let t : framedSubmodule a U.left := s
    obtain ⟨W, hzW, i, hi⟩ := t.prop ⟨z,hz⟩
    refine ⟨W,i,(Sieve.overEquiv_iff _ _).2 ?_, hzW⟩
    let A : Over V := Over.mk (i ≫ U.hom)
    let e : A ⟶ U := Over.homMk i
    change ∃ c : ℕ →₀ R.obj.obj (op A), f.app (op A) c = M.val.map e.op s
    obtain ⟨N,hN⟩ := hi.1
    have hw : W ≤ chart a side := i.le.trans (U.hom.le.trans hV)
    let cj (j : ℕ) : Holo W :=
      ⟨fun x ↦ frame a side x (t.val (Opens.inclusion i.le x)) j, hi.2 side W le_rfl hw j⟩
    have hzero (k : ℕ) (hk : N+1 ≤ k) : cj k = 0 := by
      apply ContMDiffMap.ext
      intro x
      exact rotate_tail (b := offset side) (θ := -angle a side x)
        (v := t.val (Opens.inclusion i.le x)) (hN x) k hk
    let c : ℕ →₀ R.obj.obj (op A) := Finsupp.onFinset (Finset.range (N+1)) cj (by
      intro j hj
      exact Finset.mem_range.mpr (lt_of_not_ge fun h ↦ hj (hzero j h)))
    refine ⟨c, ?_⟩
    apply Subtype.ext
    funext x
    apply (frame a side x).injective
    funext k
    have hk := framedFromPre_eval hV (op A) c x k
    exact hk
  have hw : J.W g := (J.W_iff_isLocallyBijective g).mpr ⟨hinj,hsurj⟩
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)
  let f' := (PresheafOfModules.sheafification (𝟙 R.obj)).map f
  have hIso : IsIso ((SheafOfModules.toSheaf R).map f') := (J.W_iff g).mp hw
  have hIso' : IsIso f' := isIso_of_reflects_iso _ (SheafOfModules.toSheaf R)
  have hFree : IsIso (shFreeToFree R) := shFreeToFree_isIso R
  have hcounit : IsIso (adj.counit.app M) := by
    dsimp only [adj]
    infer_instance
  exact (asIso (shFreeToFree R)).symm ≪≫ asIso f' ≪≫ @asIso _ _ _ _ (adj.counit.app M) hcounit

lemma framed_quasicoherent {a : ℝ} (ha : 0 < a) : (framedSheaf a).IsQuasicoherent := by
  apply SheafOfModules.QuasicoherentData.isQuasicoherent
  refine { I := Bool, X := chart a, coversTop := ?_, presentation := ?_ }
  · apply (Opens.coversTop_iff Plane _).mpr
    apply top_unique
    intro z _
    exact Opens.mem_iSup.mpr (chart_cover ha z)
  · intro side
    let iso := localFreeIso a side (chart a side) le_rfl
    let f : SheafOfModules.free (R := planeRing.over (chart a side)) PEmpty ⟶
        SheafOfModules.free (R := planeRing.over (chart a side)) ℕ := 0
    have hf : f ≫ iso.hom = 0 := by simp [f]
    apply SheafOfModules.presentationOfIsCokernelFree f iso.hom hf
    exact CokernelCofork.IsColimit.ofπ iso.hom hf (fun g _ ↦ iso.inv ≫ g)
      (by intros; simp) (by intro Z g h m hm; rw [← hm, Iso.inv_hom_id_assoc])

end

end MO453047Proof

/- A countable family of pairs of marked points converging to zero. -/

namespace MO453047Proof

open CategoryTheory TopologicalSpace Opposite Limits Set
open scoped ContDiff Manifold Topology
noncomputable section

def nearZero (n : ℕ) : ℝ := ((n : ℝ) + 2)⁻¹

lemma nearZero_pos (n : ℕ) : 0 < nearZero n := by
  unfold nearZero
  positivity

lemma exists_nearZero_lt {r : ℝ} (hr : 0 < r) : ∃ n, nearZero n < r := by
  obtain ⟨n, hn⟩ := exists_nat_gt r⁻¹
  refine ⟨n, ?_⟩
  have h := one_div_lt_one_div_of_lt (inv_pos.mpr hr)
    (show r⁻¹ < (n : ℝ) + 2 by linarith)
  simpa [nearZero, one_div] using h

lemma disk_no_free_epi {a r : ℝ} (ha : 0 < a) (har : a < r)
    {I : Type} (g : SheafOfModules.free I ⟶ (framedSheaf a).over (disk r)) : ¬ Epi g := by
  intro hg
  let M := (framedSheaf a).over (disk r)
  have hsub := disk_sections_subsingleton ha har
  have hzero : g = 0 := by
    apply M.freeHomEquiv.injective
    funext j
    exact hsub.elim _ _
  have hid : 𝟙 M = 0 := (cancel_epi g).mp (by simp [hzero])
  let T := disk r ⊓ chart a false
  let v := Over.mk (homOfLE (inf_le_left : T ≤ disk r))
  let m : M.val.obj (op v) := basisSection a false (inf_le_right : T ≤ chart a false) 0
  have hy := congrArg (fun (f : M ⟶ M) ↦ f.val.app (op v) m) hid
  change m = 0 at hy
  have hz : (0 : ℂ) ∈ T := (zero_mem_overlap ha har).1
  let z : T := ⟨0,hz⟩
  have he := frame_basisSection a false (inf_le_right : T ≤ chart a false) 0 0 z
  change frame a false z ((overVal m).val z) 0 = 1 at he
  rw [hy] at he
  change frame a false z 0 0 = 1 at he
  simp at he

end

end MO453047Proof

open CategoryTheory TopologicalSpace Opposite Limits Set in
open scoped ContDiff Manifold Topology in
open MO453047Proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_453047.main) := by
  classical
  intro h
  let F : ℕ → SheafOfModules planeRing := fun n ↦ framedSheaf (nearZero n)
  have hS : (∐ F).IsQuasicoherent := h ℂ ℂ ℕ F (fun n ↦ framed_quasicoherent (nearZero_pos n))
  obtain ⟨q⟩ := hS.nonempty_quasicoherentData
  have hcover := (Opens.coversTop_iff Plane q.X).mp q.coversTop
  have h0 : (0 : ℂ) ∈ iSup q.X := by rw [hcover.iSup_eq_top]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp h0
  let U := q.X i
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp (U.isOpen.mem_nhds hi)
  obtain ⟨n, hn⟩ := exists_nearZero_lt hr
  let b : disk r ⟶ U := homOfLE hB
  let p : ∐ F ⟶ F n :=
    Sigma.desc (fun k ↦ if hk : k = n then eqToHom (congrArg F hk) else 0)
  have hp : Sigma.ι F n ≫ p = 𝟙 (F n) := by simp [p]
  have hp' : (Sigma.ι F n).over U ≫ p.over U = 𝟙 ((F n).over U) := by
    rw [← Functor.map_comp, hp]
    exact (SheafOfModules.overFunctor planeRing U).map_id _
  have : Epi (p.over U) := epi_of_epi_fac hp'
  let P := q.presentation i
  let g := P.generators.π ≫ p.over U
  have : Epi g := by dsimp [g]; infer_instance
  let A := SheafOfModules.overMap planeRing b
  let freeIso := SheafOfModules.mapFreeIso A P.generators.I
    (SheafOfModules.overMapUnitIso (R := planeRing) b).symm
  let resIso := (SheafOfModules.overFunctorMap planeRing b).app (F n)
  let g' := freeIso.hom ≫ A.map g ≫ resIso.hom
  have : Epi g' := by dsimp [g']; infer_instance
  exact disk_no_free_epi (nearZero_pos n) hn g' inferInstance
