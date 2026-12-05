import OMAStatements.S_mo_238368
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.UniformSpace.HeineCantor

namespace OMA.S_mo_238368

open Set

private noncomputable def flatHalf (a b c : ℝ) : ℝ :=
  ((c + a - b) / 2 / a) * ((c + b - a) / 2 / b)

private lemma flatComparison (a b c : ℝ) :
    comparisonAngle 0 a b c = Real.arccos (1 - 2 * flatHalf a b c) := by
  simp [comparisonAngle, modelHalfAngleSq, modelFactor, flatHalf]

private lemma flatHalf_formula {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) :
    flatHalf a b c = (c ^ 2 - (a - b) ^ 2) / (4 * a * b) := by
  unfold flatHalf
  field_simp [ha.ne', hb.ne']
  ring

private lemma flatHalf_bounds {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hl : |a - b| ≤ c) (hu : c ≤ a + b) :
    0 ≤ flatHalf a b c ∧ flatHalf a b c ≤ 1 := by
  obtain ⟨hl₁, hl₂⟩ := abs_le.mp hl
  have h₁ : ((c + a - b) / 2 / a) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) ha.le, (div_le_one ha).mpr (by linarith)⟩
  have h₂ : ((c + b - a) / 2 / b) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hb.le, (div_le_one hb).mpr (by linarith)⟩
  exact ⟨mul_nonneg h₁.1 h₂.1, mul_le_one₀ h₁.2 h₂.1 h₂.2⟩

/-- Uniform continuity on an interval containing the flat and nearby curved inputs. -/
private lemma comparison_modulus {ε : ℝ} (hε : 0 < ε) :
    ∃ τ > 0, ∀ ⦃u v : ℝ⦄, u ∈ Icc (-1 : ℝ) 2 → v ∈ Icc (-1 : ℝ) 2 →
      |u - v| < τ →
      |Real.arccos (1 - 2 * u) - Real.arccos (1 - 2 * v)| < ε := by
  have hc : Continuous (fun x : ℝ => Real.arccos (1 - 2 * x)) :=
    Real.continuous_arccos.comp' (by fun_prop)
  obtain ⟨τ, hτ, hmod⟩ :=
    Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hc.continuousOn :
        UniformContinuousOn _ (Icc (-1 : ℝ) 2)) ε hε
  refine ⟨τ, hτ, ?_⟩
  intro u v hu hv huv
  simpa only [Real.dist_eq] using hmod u hu v hv (by simpa only [Real.dist_eq] using huv)

private lemma modelFactor_zero (κ : ℝ) : modelFactor κ 0 = 1 := by
  have hd : deriv Real.sinh 0 = 1 := by simp
  simp [modelFactor, dslope_same, hd]

private lemma modelFactor_continuousAt (κ : ℝ) : ContinuousAt (modelFactor κ) 0 := by
  by_cases hκ : 0 < κ
  · have hfun : modelFactor κ = fun t => Real.sinc (Real.sqrt κ * t) := by
      funext t
      simp only [modelFactor, if_pos hκ]
    rw [hfun]
    exact (Real.continuous_sinc.comp' (continuous_const.mul continuous_id)).continuousAt
  · by_cases hk : κ < 0
    · have hfun : modelFactor κ = fun t => dslope Real.sinh 0 (Real.sqrt (-κ) * t) := by
        funext t
        simp only [modelFactor, if_neg hκ, if_pos hk]
      rw [hfun]
      have hd : ContinuousAt (dslope Real.sinh 0) 0 :=
        continuousAt_dslope_same.mpr (Real.differentiable_sinh 0)
      have hscale : ContinuousAt (fun t : ℝ => Real.sqrt (-κ) * t) 0 :=
        continuousAt_const.mul continuousAt_id
      exact hd.comp_of_eq hscale (mul_zero _)
    · have hfun : modelFactor κ = fun _ => 1 := by
        funext t
        simp only [modelFactor, if_neg hκ, if_neg hk]
      rw [hfun]
      exact continuousAt_const

/-- The model half-angle correction approaches one as its four arguments approach zero. -/
private lemma modelRatio_close (κ : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ ⦃u v a b : ℝ⦄,
      0 ≤ u → u < δ → 0 ≤ v → v < δ → 0 ≤ a → a < δ → 0 ≤ b → b < δ →
      |modelFactor κ u * modelFactor κ v / (modelFactor κ a * modelFactor κ b) - 1| < η := by
  let F : ℝ × ℝ × ℝ × ℝ → ℝ := fun x =>
    modelFactor κ x.1 * modelFactor κ x.2.1 /
      (modelFactor κ x.2.2.1 * modelFactor κ x.2.2.2)
  let z : ℝ × ℝ × ℝ × ℝ := (0, 0, 0, 0)
  have hFz : F z = 1 := by simp [F, z, modelFactor_zero]
  have hc₁ : ContinuousAt (fun x : ℝ × ℝ × ℝ × ℝ => modelFactor κ x.1) z :=
    (modelFactor_continuousAt κ).comp_of_eq
      (show ContinuousAt (fun x : ℝ × ℝ × ℝ × ℝ => x.1) z from continuousAt_fst) rfl
  have hc₂ : ContinuousAt (fun x : ℝ × ℝ × ℝ × ℝ => modelFactor κ x.2.1) z :=
    (modelFactor_continuousAt κ).comp_of_eq
      (show ContinuousAt (fun x : ℝ × ℝ × ℝ × ℝ => x.2.1) z by fun_prop) rfl
  have hc₃ : ContinuousAt (fun x : ℝ × ℝ × ℝ × ℝ => modelFactor κ x.2.2.1) z :=
    (modelFactor_continuousAt κ).comp_of_eq
      (show ContinuousAt (fun x : ℝ × ℝ × ℝ × ℝ => x.2.2.1) z by fun_prop) rfl
  have hc₄ : ContinuousAt (fun x : ℝ × ℝ × ℝ × ℝ => modelFactor κ x.2.2.2) z :=
    (modelFactor_continuousAt κ).comp_of_eq
      (show ContinuousAt (fun x : ℝ × ℝ × ℝ × ℝ => x.2.2.2) z by fun_prop) rfl
  have hc : ContinuousAt F z :=
    (hc₁.mul hc₂).div (hc₃.mul hc₄) (by simp [z, modelFactor_zero])
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hc η hη
  refine ⟨δ, hδ, ?_⟩
  intro u v a b hu0 hu hv0 hv ha0 ha hb0 hb
  have hd : dist (u, v, a, b) z < δ := by
    simpa [z, Prod.dist_eq, Real.dist_eq, abs_of_nonneg, hu0, hv0, ha0, hb0] using
      (max_lt_iff.mpr ⟨hu, max_lt_iff.mpr ⟨hv, max_lt_iff.mpr ⟨ha, hb⟩⟩⟩)
  simpa [Real.dist_eq, hFz, F] using hclose hd

/-- The flat limit is uniform in triangles, including arbitrarily unequal adjacent sides. -/
private lemma model_close (κ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ⦃a b c : ℝ⦄, 0 < a → 0 < b → a < δ → b < δ →
      |a - b| ≤ c → c ≤ a + b →
      |comparisonAngle κ a b c - comparisonAngle 0 a b c| < ε := by
  obtain ⟨τ, hτ, hmod⟩ := comparison_modulus hε
  obtain ⟨δ, hδ, hratio⟩ := modelRatio_close κ (lt_min (show (0 : ℝ) < 1 from zero_lt_one) hτ)
  refine ⟨δ, hδ, ?_⟩
  intro a b c ha hb haδ hbδ hl hu
  obtain ⟨hl₁, hl₂⟩ := abs_le.mp hl
  let q := flatHalf a b c
  let u := (c + a - b) / 2
  let v := (c + b - a) / 2
  let R := modelFactor κ u * modelFactor κ v / (modelFactor κ a * modelFactor κ b)
  have hR : |R - 1| < min 1 τ :=
    hratio (by dsimp [u]; linarith) (by dsimp [u]; linarith)
      (by dsimp [v]; linarith) (by dsimp [v]; linarith) ha.le haδ hb.le hbδ
  obtain ⟨hq₀, hq₁⟩ := flatHalf_bounds ha hb hl hu
  have hdiff : |q * R - q| < min 1 τ := calc
    |q * R - q| = q * |R - 1| := by
      rw [show q * R - q = q * (R - 1) by ring, abs_mul, abs_of_nonneg hq₀]
    _ ≤ |R - 1| := mul_le_of_le_one_left (abs_nonneg _) hq₁
    _ < min 1 τ := hR
  obtain ⟨hdiffLower, hdiffUpper⟩ := abs_lt.mp (hdiff.trans_le (min_le_left _ _))
  have hqr : q * R ∈ Icc (-1 : ℝ) 2 :=
    ⟨by linarith only [hdiffLower, hq₀], by linarith only [hdiffUpper, hq₁]⟩
  have hq : q ∈ Icc (-1 : ℝ) 2 := ⟨by linarith, by linarith⟩
  change |Real.arccos (1 - 2 * (q * R)) - comparisonAngle 0 a b c| < ε
  rw [flatComparison]
  exact hmod hqr hq (hdiff.trans_le (min_le_right _ _))

private lemma flat_perturbation {ε : ℝ} (hε : 0 < ε) :
    ∃ τ > 0, ∀ ⦃a b c d : ℝ⦄, 0 < a → a ≤ b →
      |a - b| ≤ c → c ≤ a + b → |a - b| ≤ d → d ≤ a + b →
      |c - d| < a * τ →
      |comparisonAngle 0 a b c - comparisonAngle 0 a b d| < ε := by
  obtain ⟨τ, hτ, hmod⟩ := comparison_modulus hε
  refine ⟨τ, hτ, ?_⟩
  intro a b c d ha hab hcl hcu hdl hdu hdist
  have hb : 0 < b := ha.trans_le hab
  have hc : 0 ≤ c := (abs_nonneg _).trans hcl
  have hd : 0 ≤ d := (abs_nonneg _).trans hdl
  have hden : 0 < 4 * a * b := by positivity
  have hdiff : |flatHalf a b c - flatHalf a b d| < τ := by
    rw [flatHalf_formula ha hb, flatHalf_formula ha hb, ← sub_div, abs_div,
      abs_of_pos hden, div_lt_iff₀ hden]
    have hfactor : c ^ 2 - (a - b) ^ 2 - (d ^ 2 - (a - b) ^ 2) =
        (c - d) * (c + d) := by ring
    rw [hfactor, abs_mul, abs_of_nonneg (add_nonneg hc hd)]
    calc
      |c - d| * (c + d) ≤ |c - d| * (4 * b) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ < (a * τ) * (4 * b) := mul_lt_mul_of_pos_right hdist (by positivity)
      _ = τ * (4 * a * b) := by ring
  obtain ⟨hc₀, hc₁⟩ := flatHalf_bounds ha hb hcl hcu
  obtain ⟨hd₀, hd₁⟩ := flatHalf_bounds ha hb hdl hdu
  rw [flatComparison, flatComparison]
  exact hmod ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hdiff

/-- In the flat isosceles hinge the chord is at most the radius times the angle. -/
private lemma flat_isosceles {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c) (hcu : c ≤ r + r) :
    c ≤ r * comparisonAngle 0 r r c := by
  let q := flatHalf r r c
  let θ := comparisonAngle 0 r r c
  obtain ⟨hq₀, hq₁⟩ := flatHalf_bounds hr hr (by simpa using hc) hcu
  have hq : q = (c / (2 * r)) ^ 2 := by
    dsimp [q, flatHalf]
    field_simp [hr.ne']
    ring
  have hθ : θ = Real.arccos (1 - 2 * q) := flatComparison r r c
  have hθ₀ : 0 ≤ θ := by rw [hθ]; exact Real.arccos_nonneg _
  have hθ₁ : θ ≤ Real.pi := by rw [hθ]; exact Real.arccos_le_pi _
  have hcos : Real.cos θ = 1 - 2 * q := by
    rw [hθ, Real.cos_arccos] <;> linarith
  have hhalf := Real.cos_two_mul_eq_one_sub (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring, hcos, hq] at hhalf
  have hsin₀ : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsin : c / (2 * r) = Real.sin (θ / 2) :=
    (sq_eq_sq₀ (by positivity) hsin₀).mp (by linarith)
  have hle : c / (2 * r) ≤ θ / 2 := by
    rw [hsin]
    exact Real.sin_le (by linarith)
  have := (div_le_iff₀ (show 0 < 2 * r by positivity)).mp hle
  linarith only [this, show θ / 2 * (2 * r) = r * θ by ring]

private lemma comparison_symm (κ a b c : ℝ) :
    comparisonAngle κ a b c = comparisonAngle κ b a c := by
  simp [comparisonAngle, modelHalfAngleSq, mul_comm]

variable {X : Type*} [MetricSpace X] {p : X}

private lemma angle_symm (κ : ℝ) (g h : Segment X p) : angle κ g h = angle κ h g := by
  have heq : angleSamples κ g h = angleSamples κ h g := by
    unfold angleSamples
    apply congrArg (insert (0 : ℝ))
    ext θ
    constructor <;>
      rintro ⟨r, hr, h₁, h₂, hadm, heq⟩ <;>
      exact ⟨r, hr, h₂, h₁, by rwa [dist_comm], by rwa [dist_comm]⟩
  simp only [angle, heq]

private lemma angleSamples_bdd (κ : ℝ) (g h : Segment X p) :
    BddAbove (angleSamples κ g h) := by
  refine ⟨Real.pi, ?_⟩
  intro θ hθ
  rcases mem_insert_iff.mp hθ with heq | heq
  · rw [heq]
    exact Real.pi_pos.le
  · obtain ⟨r, _, _, _, _, rfl⟩ := heq
    exact Real.arccos_le_pi _

private lemma sample_le_angle (κ : ℝ) (g h : Segment X p) {r : ℝ}
    (hr : 0 < r) (hg : r ≤ g.length) (hh : r ≤ h.length)
    (hadm : ModelAdmissible κ r r (dist (g.point r) (h.point r))) :
    comparisonAngle κ r r (dist (g.point r) (h.point r)) ≤ angle κ g h :=
  le_csSup (angleSamples_bdd κ g h) (mem_insert_of_mem _ ⟨r, hr, hg, hh, hadm, rfl⟩)

private lemma radialDist (g : Segment X p) {r : ℝ} (hr : 0 ≤ r) (hg : r ≤ g.length) :
    dist p (g.point r) = r := calc
  dist p (g.point r) = dist (g.point 0) (g.point r) :=
    congrArg (fun z => dist z (g.point r)) g.start.symm
  _ = |0 - r| := g.dist_eq 0 ⟨le_rfl, g.positive.le⟩ r ⟨hr, hg⟩
  _ = r := by simp [abs_of_nonneg hr]

private lemma metric_sides {x y : X} {r s : ℝ} (hx : dist p x = r) (hy : dist p y = s) :
    |r - s| ≤ dist x y ∧ dist x y ≤ r + s := by
  have h₁ := dist_triangle p x y
  have h₂ := dist_triangle p y x
  have h₃ := dist_triangle x p y
  rw [dist_comm y x] at h₂
  rw [dist_comm x p] at h₃
  rw [hx, hy] at h₁ h₂
  rw [hx, hy] at h₃
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, h₃⟩

private lemma model_radius (κ : ℝ) :
    ∃ δ > 0, ∀ ⦃a b c : ℝ⦄, a < δ → b < δ → c ≤ a + b → ModelAdmissible κ a b c := by
  let δ := Real.pi / (Real.sqrt κ + 1) / 4
  have hsqrt := Real.sqrt_nonneg κ
  have hden : 0 < Real.sqrt κ + 1 := by positivity
  have hδ : 0 < δ := div_pos (div_pos Real.pi_pos hden) (by norm_num)
  refine ⟨δ, hδ, ?_⟩
  intro a b c ha hb hc
  right
  calc
    Real.sqrt κ * (a + b + c) ≤ Real.sqrt κ * (4 * δ) :=
      mul_le_mul_of_nonneg_left (by linarith) hsqrt
    _ ≤ (Real.sqrt κ + 1) * (4 * δ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = Real.pi := by dsimp [δ]; field_simp [hden.ne']
    _ < 2 * Real.pi := by linarith [Real.pi_pos]

private lemma fixed_pair {κ : ℝ} (H : FiniteAlexandrov X κ) (g h : Segment X p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R > 0, ∀ t, 0 < t → t < R →
      angle κ g h - comparisonAngle κ t t (dist (g.point t) (h.point t)) < ε := by
  have hlt : angle κ g h - ε < sSup (angleSamples κ g h) := by
    change angle κ g h - ε < angle κ g h
    linarith
  obtain ⟨θ, hθ, hθlt⟩ :=
    exists_lt_of_lt_csSup (show (angleSamples κ g h).Nonempty from
      ⟨0, mem_insert _ _⟩) hlt
  rcases mem_insert_iff.mp hθ with heq | hs
  · refine ⟨1, zero_lt_one, ?_⟩
    intro t _ _
    have hn : 0 ≤ comparisonAngle κ t t (dist (g.point t) (h.point t)) :=
      Real.arccos_nonneg _
    linarith
  · obtain ⟨r, hr, hg, hh, hadm, rfl⟩ := hs
    refine ⟨r, hr, ?_⟩
    intro t ht htr
    have hm := H.monotoneComparison p g h ht htr.le hg ht htr.le hh hadm
    linarith

private lemma finite_radius {ι : Type*} (s : Finset ι) (P : ι → ℝ → Prop)
    (h : ∀ i ∈ s, ∃ R > 0, ∀ t, 0 < t → t < R → P i t) :
    ∃ R > 0, ∀ t, 0 < t → t < R → ∀ i ∈ s, P i t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨R, hR, hlocal⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨S, hS, hrest⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    refine ⟨min R S, lt_min hR hS, ?_⟩
    intro t ht hts j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hlocal t ht (hts.trans_le (min_le_left _ _))
    · exact hrest t ht (hts.trans_le (min_le_right _ _)) j hj

end OMA.S_mo_238368

open OMA.S_mo_238368

theorem OMA.solution : type_of% @OMA.S_mo_238368.main := by
  intro X _ κ H p ε hε
  classical
  let e := ε / 16
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨τ, hτ, hflat⟩ := flat_perturbation he
  let η := min e (τ / 3)
  have hη : 0 < η := lt_min he (by positivity)
  have hηe : η ≤ e := min_le_left _ _
  have hητ : η ≤ τ / 3 := min_le_right _ _
  obtain ⟨M, hM, hmodel⟩ := model_close κ hη
  obtain ⟨V, hV, hvalid⟩ := model_radius κ
  obtain ⟨net, hnet⟩ := H.directionNets p η hη
  obtain ⟨L, hL, hlengths⟩ :=
    finite_radius net (fun a t => t ≤ a.length)
      (fun a _ => ⟨a.length, a.positive, fun _ _ ht => ht.le⟩)
  obtain ⟨U, hU, hpairs⟩ :=
    finite_radius (net ×ˢ net) (fun ab t =>
      angle κ ab.1 ab.2 -
        comparisonAngle κ t t (dist (ab.1.point t) (ab.2.point t)) < e)
      (fun ab _ => fixed_pair H ab.1 ab.2 he)
  let δ := min (min M V) (min L U)
  have hδ : 0 < δ := lt_min (lt_min hM hV) (lt_min hL hU)
  have hδM : δ ≤ M := (min_le_left _ _).trans (min_le_left _ _)
  have hδV : δ ≤ V := (min_le_left _ _).trans (min_le_right _ _)
  have hδL : δ ≤ L := (min_le_right _ _).trans (min_le_left _ _)
  have hδU : δ ≤ U := (min_le_right _ _).trans (min_le_right _ _)
  -- Nearby directions have close points at the same radius.
  have near {g a : Segment X p} {t : ℝ} (ht : 0 < t) (htδ : t < δ)
      (hg : t ≤ g.length) (ha : t ≤ a.length) (hga : angle κ g a < η) :
      dist (g.point t) (a.point t) < t * τ := by
    obtain ⟨hl, hu⟩ := metric_sides (radialDist g ht.le hg) (radialDist a ht.le ha)
    have htM := htδ.trans_le hδM
    have htV := htδ.trans_le hδV
    have hcurved := hmodel ht ht htM htM hl hu
    have hcomp := sample_le_angle κ g a ht hg ha (hvalid htV htV hu)
    have hchord := flat_isosceles ht (dist_nonneg (x := g.point t) (y := a.point t)) hu
    exact hchord.trans_lt (mul_lt_mul_of_pos_left
      (by linarith only [(abs_lt.mp hcurved).1, hcomp, hga, hητ, hτ]) ht)
  -- Moving an endpoint by less than its radius times τ changes the comparison angle little.
  have perturb {r s : ℝ} {x a y : X} (hx : dist p x = r) (ha : dist p a = r)
      (hy : dist p y = s) (hr : 0 < r) (hrs : r ≤ s) (hsδ : s < δ)
      (hnear : dist x a < r * τ) :
      |comparisonAngle κ r s (dist x y) - comparisonAngle κ r s (dist a y)| < 3 * e := by
    obtain ⟨hxl, hxu⟩ := metric_sides hx hy
    obtain ⟨hal, hau⟩ := metric_sides ha hy
    have hs := hr.trans_le hrs
    have hsM := hsδ.trans_le hδM
    have hrM := hrs.trans_lt hsM
    have hxmodel := hmodel hr hs hrM hsM hxl hxu
    have hamodel := hmodel hr hs hrM hsM hal hau
    have hdist : |dist x y - dist a y| < r * τ :=
      ((metric_sides (dist_comm y x) (dist_comm y a)).1).trans_lt hnear
    have hm := hflat hr hrs hxl hxu hal hau hdist
    rcases abs_lt.mp hxmodel with ⟨hx₁, hx₂⟩
    rcases abs_lt.mp hamodel with ⟨ha₁, ha₂⟩
    rcases abs_lt.mp hm with ⟨hm₁, hm₂⟩
    exact abs_lt.mpr
      ⟨by linarith only [hx₁, ha₂, hm₁, hηe], by linarith only [hx₂, ha₁, hm₂, hηe]⟩
  have ordered (g h : Segment X p) (hgδ : g.length < δ) (hhδ : h.length < δ)
      (horder : g.length ≤ h.length) :
      angle κ g h -
        comparisonAngle κ g.length h.length
          (dist (g.point g.length) (h.point h.length)) < ε := by
    let r := g.length
    let s := h.length
    have hr : 0 < r := g.positive
    have hs : 0 < s := h.positive
    obtain ⟨a, ha, hga⟩ := hnet g
    obtain ⟨b, hb, hhb⟩ := hnet h
    have hsa := hlengths s hs (hhδ.trans_le hδL) a ha
    have hsb := hlengths s hs (hhδ.trans_le hδL) b hb
    have hra := horder.trans hsa
    have hpair := hpairs s hs (hhδ.trans_le hδU) (a, b) (Finset.mem_product.mpr ⟨ha, hb⟩)
    change angle κ a b -
      comparisonAngle κ s s (dist (a.point s) (b.point s)) < e at hpair
    have hfirst := perturb
      (radialDist g hr.le (le_refl r)) (radialDist a hr.le hra)
      (radialDist h hs.le (le_refl s)) hr horder hhδ
      (near hr hgδ (le_refl r) hra hga)
    have hsecond := perturb
      (radialDist h hs.le (le_refl s)) (radialDist b hs.le hsb)
      (radialDist a hs.le hsa) hs (le_refl s) hhδ
      (near hs hhδ (le_refl s) hsb hhb)
    rw [dist_comm (h.point s) (a.point s), dist_comm (b.point s) (a.point s)] at hsecond
    have hadm := hvalid (hhδ.trans_le hδV) (hhδ.trans_le hδV)
      (metric_sides (radialDist a hs.le hsa) (radialDist h hs.le (le_refl s))).2
    -- Extend the reference for the shorter arm to the radius of the longer arm.
    have hmono := H.monotoneComparison p a h hr horder hsa hs (le_refl s) (le_refl s) hadm
    have htri₁ := H.angleTriangle p g a h
    have htri₂ := H.angleTriangle p a b h
    rw [angle_symm κ b h] at htri₂
    change angle κ g h -
      comparisonAngle κ r s (dist (g.point r) (h.point s)) < ε
    have hεe : 16 * e = ε := by dsimp [e]; ring
    linarith only [hpair, (abs_lt.mp hfirst).1, (abs_lt.mp hsecond).1, hmono, htri₁,
      htri₂, hga, hhb, he, hηe, hεe]
  refine ⟨δ, hδ, ?_⟩
  intro g h hg hh
  refine ⟨hvalid (hg.trans_le hδV) (hh.trans_le hδV) ?_, ?_⟩
  · exact (metric_sides (radialDist g g.positive.le le_rfl)
      (radialDist h h.positive.le le_rfl)).2
  · rcases le_total g.length h.length with horder | horder
    · exact ordered g h hg hh horder
    · rw [angle_symm κ g h, comparison_symm κ g.length h.length,
        dist_comm (g.point g.length) (h.point h.length)]
      exact ordered h g hh hg horder
