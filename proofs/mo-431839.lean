import OMAStatements.S_mo_431839
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

/- The uniform escape estimate comes from a positive-mass arc of directions near perpendicular to the current position. Value iteration then has a geometric error bound. A one-step residual inequality compares the resulting rule with every admissible policy on the original product probability spaces. -/

open OMA.S_mo_431839
open MeasureTheory
open scoped ENNReal

def radiusSq (p : Point) : ℝ := p.1 ^ 2 + p.2 ^ 2

theorem inside_radius_bound {r : ℝ} {p : Point} (hp : p ∈ square r) :
    radiusSq p < r ^ 2 / 2 := by
  change |p.1| < r / 2 ∧ |p.2| < r / 2 at hp
  have h1 : p.1 ^ 2 < (r / 2) ^ 2 := by
    rw [← sq_abs p.1]
    exact pow_lt_pow_left₀ hp.1 (abs_nonneg _) (by decide)
  have h2 : p.2 ^ 2 < (r / 2) ^ 2 := by
    rw [← sq_abs p.2]
    exact pow_lt_pow_left₀ hp.2 (abs_nonneg _) (by decide)
  unfold radiusSq
  nlinarith only [h1, h2]

theorem near_perpendicular_increases_radius (p : Point) (θ : ℝ) (sign : Bool)
    (h : |p.1 * Real.cos θ + p.2 * Real.sin θ| ≤ 1 / 4) :
    radiusSq p + 1 / 2 ≤ radiusSq (move p θ sign) := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  cases sign <;> simp [radiusSq, move] <;>
    nlinarith only [Real.sin_sq_add_cos_sq θ, hlo, hhi]

theorem angleLaw_univ : angleLaw Set.univ = 1 := by
  simp only [angleLaw, Measure.smul_apply, MeasurableSet.univ, Measure.restrict_apply,
    Set.univ_inter, smul_eq_mul, Real.volume_Ico, sub_zero]
  rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ (by positivity), ENNReal.ofReal_one]

noncomputable def projection (p : Point) (θ : ℝ) : ℝ :=
  p.1 * Real.cos θ + p.2 * Real.sin θ

theorem exists_perpendicular (p : Point) :
    ∃ θ ∈ Set.Icc (Real.pi / 2) (Real.pi / 2 + Real.pi), projection p θ = 0 := by
  have hends : Real.pi / 2 ≤ Real.pi / 2 + Real.pi := by linarith [Real.pi_pos]
  have hcont : Continuous (projection p) :=
    (continuous_const.mul Real.continuous_cos).add (continuous_const.mul Real.continuous_sin)
  have ha : projection p (Real.pi / 2) = p.2 := by simp [projection]
  have hb : projection p (Real.pi / 2 + Real.pi) = -p.2 := by
    simp [projection, Real.cos_add_pi, Real.sin_add_pi]
  rcases le_total p.2 0 with hy | hy
  · apply intermediate_value_Icc hends hcont.continuousOn
    have hy' : 0 ≤ -p.2 := neg_nonneg.mpr hy
    simpa [ha, hb] using (show 0 ∈ Set.Icc p.2 (-p.2) from ⟨hy, hy'⟩)
  · apply intermediate_value_Icc' hends hcont.continuousOn
    have hy' : -p.2 ≤ 0 := neg_nonpos.mpr hy
    simpa [ha, hb] using (show 0 ∈ Set.Icc (-p.2) p.2 from ⟨hy', hy⟩)

theorem projection_lipschitz (p : Point) (θ φ : ℝ) :
    |projection p θ - projection p φ| ≤ (|p.1| + |p.2|) * |θ - φ| := by
  unfold projection
  rw [show p.1 * Real.cos θ + p.2 * Real.sin θ -
      (p.1 * Real.cos φ + p.2 * Real.sin φ) =
      p.1 * (Real.cos θ - Real.cos φ) + p.2 * (Real.sin θ - Real.sin φ) by ring]
  calc
    _ ≤ |p.1 * (Real.cos θ - Real.cos φ)| + |p.2 * (Real.sin θ - Real.sin φ)| :=
      abs_add_le _ _
    _ ≤ |p.1| * |θ - φ| + |p.2| * |θ - φ| := by
      rw [abs_mul, abs_mul]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le θ φ) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le θ φ) (abs_nonneg _))
    _ = _ := by ring

noncomputable def arcWidth (r : ℝ) : ℝ := 1 / (4 * (r + 1))

theorem forced_angles_have_mass {r : ℝ} (hr : 2 ≤ r) {p : Point} (hp : p ∈ square r) :
    ENNReal.ofReal (1 / (16 * (r + 1))) ≤
      angleLaw {θ | ∀ sign : Bool, radiusSq p + 1 / 2 ≤ radiusSq (move p θ sign)} := by
  obtain ⟨φ, hφ, hzero⟩ := exists_perpendicular p
  have hδpos : 0 < arcWidth r := by unfold arcWidth; positivity
  have hδsmall : arcWidth r < 1 := by
    unfold arcWidth
    exact (div_lt_one (by positivity)).2 (by linarith)
  have hφlo : Real.pi / 2 ≤ φ := hφ.1
  have hφhi : φ ≤ Real.pi / 2 + Real.pi := hφ.2
  have harc : Set.Icc (φ - arcWidth r) (φ + arcWidth r) ⊆ Set.Ico 0 (2 * Real.pi) := by
    intro θ hθ
    exact ⟨by linarith [hθ.1, Real.two_le_pi], by linarith [hθ.2, Real.two_le_pi]⟩
  have hgood : Set.Icc (φ - arcWidth r) (φ + arcWidth r) ⊆
      {θ | ∀ sign : Bool, radiusSq p + 1 / 2 ≤ radiusSq (move p θ sign)} := by
    intro θ hθ sign
    have hdist : |θ - φ| ≤ arcWidth r :=
      abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hcoord : |p.1| + |p.2| ≤ r := by
      change |p.1| < r / 2 ∧ |p.2| < r / 2 at hp
      linarith [hp.1, hp.2]
    apply near_perpendicular_increases_radius
    change |projection p θ| ≤ 1 / 4
    calc
      _ = |projection p θ - projection p φ| := by rw [hzero, sub_zero]
      _ ≤ (|p.1| + |p.2|) * |θ - φ| := projection_lipschitz p θ φ
      _ ≤ r * arcWidth r :=
        mul_le_mul hcoord hdist (abs_nonneg _) (by positivity)
      _ ≤ 1 / 4 := by
        unfold arcWidth
        have hden : 0 < 4 * (r + 1) := by positivity
        field_simp
        linarith
  refine le_trans ?_ (measure_mono hgood)
  simp only [angleLaw, Measure.smul_apply, Measure.restrict_apply measurableSet_Icc,
    Set.inter_eq_left.mpr harc, smul_eq_mul, Real.volume_Icc]
  rw [show φ + arcWidth r - (φ - arcWidth r) = 2 * arcWidth r by ring,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold arcWidth
  have hpip : 0 < Real.pi := Real.pi_pos
  have hr1 : 0 < r + 1 := by linarith
  field_simp
  nlinarith only [Real.pi_le_four, hr1]

open OMA.S_mo_431839
open MeasureTheory
open scoped ENNReal

namespace Runner

instance angleLaw_isProbability : IsProbabilityMeasure angleLaw :=
  ⟨angleLaw_univ⟩

theorem square_measurable (r : ℝ) : MeasurableSet (square r) :=
  (measurableSet_lt continuous_fst.abs.measurable measurable_const).inter
    (measurableSet_lt continuous_snd.abs.measurable measurable_const)

theorem move_joint_measurable (sign : Bool) :
    Measurable (fun x : Point × ℝ => move x.1 x.2 sign) := by
  cases sign <;> simp only [move, Bool.false_eq_true, if_false, if_true] <;> fun_prop

theorem move_measurable (p : Point) (sign : Bool) :
    Measurable (fun θ : ℝ => move p θ sign) :=
  (move_joint_measurable sign).comp (measurable_const.prodMk measurable_id)

noncomputable def branchMax (v : Point → ℝ) (p : Point) (θ : ℝ) : ℝ :=
  max (v (move p θ true)) (v (move p θ false))

theorem branchMax_measurable {v : Point → ℝ} (hv : Measurable v) (p : Point) :
    Measurable (branchMax v p) :=
  (hv.comp (move_measurable p true)).max (hv.comp (move_measurable p false))

theorem branchMax_joint_measurable {v : Point → ℝ} (hv : Measurable v) :
    Measurable (fun x : Point × ℝ => branchMax v x.1 x.2) :=
  (hv.comp (move_joint_measurable true)).max (hv.comp (move_joint_measurable false))

theorem branchMax_bounds {v : Point → ℝ} {C : ℝ} (hn : ∀ p, 0 ≤ v p)
    (hu : ∀ p, v p ≤ C) (p : Point) (θ : ℝ) :
    0 ≤ branchMax v p θ ∧ branchMax v p θ ≤ C :=
  ⟨(hn _).trans (le_max_left _ _), max_le (hu _) (hu _)⟩

theorem branchMax_integrable {v : Point → ℝ} {C : ℝ} (hv : Measurable v)
    (hn : ∀ p, 0 ≤ v p) (hu : ∀ p, v p ≤ C) (p : Point) :
    Integrable (branchMax v p) angleLaw := by
  apply Integrable.of_bound (branchMax_measurable hv p).aestronglyMeasurable C
  filter_upwards [] with θ
  obtain ⟨h0, hC⟩ := branchMax_bounds hn hu p θ
  simpa [Real.norm_eq_abs, abs_of_nonneg h0] using hC

noncomputable def inside (r : ℝ) (p : Point) : ℝ := by
  classical
  exact if p ∈ square r then 1 else 0

noncomputable def kill (r : ℝ) (v : Point → ℝ) (p : Point) : ℝ := by
  classical
  exact if p ∈ square r then ∫ θ, branchMax v p θ ∂angleLaw else 0

theorem inside_measurable (r : ℝ) : Measurable (inside r) := by
  classical
  unfold inside
  exact Measurable.ite (square_measurable r) measurable_const measurable_const

theorem kill_measurable {r : ℝ} {v : Point → ℝ} (hv : Measurable v) :
    Measurable (kill r v) := by
  classical
  unfold kill
  apply Measurable.ite (square_measurable r) _ measurable_const
  exact (branchMax_joint_measurable hv).stronglyMeasurable.integral_prod_right'.measurable

theorem bellman_eq (r : ℝ) (v : Point → ℝ) (p : Point) :
    bellman r v p = inside r p + kill r v p := by
  classical
  by_cases hp : p ∈ square r <;> simp [bellman, inside, kill, branchMax, hp]

theorem kill_nonneg {r : ℝ} {v : Point → ℝ} (hn : ∀ p, 0 ≤ v p) (p : Point) :
    0 ≤ kill r v p := by
  classical
  unfold kill
  split
  · apply integral_nonneg
    exact fun θ => (hn _).trans (le_max_left _ _)
  · rfl

theorem kill_upper {r : ℝ} {v : Point → ℝ} {C : ℝ} (hC : 0 ≤ C) (hv : Measurable v)
    (hn : ∀ p, 0 ≤ v p) (hu : ∀ p, v p ≤ C) (p : Point) :
    kill r v p ≤ C := by
  classical
  unfold kill
  split
  · have h := integral_mono (branchMax_integrable hv hn hu p) (integrable_const C)
      (fun θ => (branchMax_bounds hn hu p θ).2)
    simpa using h
  · exact hC

theorem iterate_measurable (r : ℝ) (n : ℕ) : Measurable (iterate r n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
      rw [show iterate r (n + 1) = fun p => inside r p + kill r (iterate r n) p from
        funext (bellman_eq r (iterate r n))]
      exact (inside_measurable r).add (kill_measurable ih)

theorem inside_bounds (r : ℝ) (p : Point) :
    0 ≤ inside r p ∧ inside r p ≤ 1 := by
  classical
  by_cases hp : p ∈ square r <;> simp [inside, hp]

theorem iterate_bounds (r : ℝ) (n : ℕ) (p : Point) :
    0 ≤ iterate r n p ∧ iterate r n p ≤ n := by
  induction n generalizing p with
  | zero => simp [iterate]
  | succ n ih =>
      rw [iterate, bellman_eq]
      constructor
      · exact add_nonneg (inside_bounds r p).1 (kill_nonneg (fun x => (ih x).1) p)
      · push_cast
        have h := add_le_add (inside_bounds r p).2
          (kill_upper (r := r) (Nat.cast_nonneg n) (iterate_measurable r n)
            (fun x => (ih x).1) (fun x => (ih x).2) p)
        simpa [add_comm] using h

noncomputable def survive (r : ℝ) : ℕ → Point → ℝ
  | 0 => inside r
  | n + 1 => kill r (survive r n)

theorem survive_measurable (r : ℝ) (n : ℕ) : Measurable (survive r n) := by
  induction n with
  | zero => exact inside_measurable r
  | succ n ih => exact kill_measurable ih

theorem survive_bounds (r : ℝ) (n : ℕ) (p : Point) :
    0 ≤ survive r n p ∧ survive r n p ≤ 1 := by
  induction n generalizing p with
  | zero => exact inside_bounds r p
  | succ n ih =>
      exact ⟨kill_nonneg (fun x => (ih x).1) p,
        kill_upper zero_le_one (survive_measurable r n) (fun x => (ih x).1)
          (fun x => (ih x).2) p⟩

theorem survive_outside (r : ℝ) (n : ℕ) (p : Point) (hp : p ∉ square r) :
    survive r n p = 0 := by
  cases n <;> simp [survive, inside, kill, hp]

end Runner

open OMA.S_mo_431839
open MeasureTheory
open scoped ENNReal

namespace Runner

noncomputable def c (r : ℝ) : ℝ := 1 / (16 * (r + 1))

theorem c_pos {r : ℝ} (hr : 2 ≤ r) : 0 < c r := by
  unfold c
  positivity

theorem c_le_one {r : ℝ} (hr : 2 ≤ r) : c r ≤ 1 := by
  unfold c
  exact (div_le_one (by positivity)).mpr (by linarith)

theorem blockChance_eq (r : ℝ) : blockChance r = c r ^ blockLength r := rfl

def forced (p : Point) : Set ℝ :=
  {θ | ∀ sign : Bool, radiusSq p + 1 / 2 ≤ radiusSq (move p θ sign)}

theorem radiusSq_measurable : Measurable radiusSq := by
  unfold radiusSq
  fun_prop

theorem forced_measurable (p : Point) : MeasurableSet (forced p) := by
  rw [show forced p = ⋂ sign : Bool, {θ | radiusSq p + 1 / 2 ≤ radiusSq (move p θ sign)} by
    ext θ
    simp [forced]]
  apply MeasurableSet.iInter
  intro sign
  exact measurableSet_le measurable_const (radiusSq_measurable.comp (move_measurable p sign))

theorem forced_mass_real {r : ℝ} (hr : 2 ≤ r) {p : Point} (hp : p ∈ square r) :
    c r ≤ angleLaw.real (forced p) := by
  have hm : (ENNReal.ofReal (c r)).toReal ≤ (angleLaw (forced p)).toReal :=
    ENNReal.toReal_mono (measure_ne_top angleLaw (forced p)) (forced_angles_have_mass hr hp)
  rwa [ENNReal.toReal_ofReal (c_pos hr).le] at hm

theorem survive_le_of_radius {r : ℝ} (hr : 2 ≤ r) (n : ℕ) (p : Point)
    (hRadius : r ^ 2 / 2 ≤ radiusSq p + (n : ℝ) / 2) :
    survive r n p ≤ 1 - c r ^ n := by
  classical
  induction n generalizing p with
  | zero =>
      have hout : p ∉ square r := fun hp => by
        have hbound := inside_radius_bound hp
        push_cast at hRadius
        linarith
      simp [survive_outside r 0 p hout]
  | succ n ih =>
      by_cases hp : p ∈ square r
      · change kill r (survive r n) p ≤ _
        simp only [kill, if_pos hp]
        let bonus : ℝ → ℝ := (forced p).indicator (fun _ => c r ^ n)
        have hib : Integrable bonus angleLaw := (integrable_const _).indicator (forced_measurable p)
        have hf : Integrable (branchMax (survive r n) p) angleLaw :=
          branchMax_integrable (survive_measurable r n) (fun a => (survive_bounds r n a).1)
            (fun a => (survive_bounds r n a).2) p
        have hInt := integral_mono hf ((integrable_const (1 : ℝ)).sub hib) (fun θ => by
          by_cases hθ : θ ∈ forced p
          · have hforced : ∀ sign : Bool, radiusSq p + 1 / 2 ≤ radiusSq (move p θ sign) := hθ
            have hd (sign : Bool) : r ^ 2 / 2 ≤
                radiusSq (move p θ sign) + (n : ℝ) / 2 := by
              push_cast at hRadius
              linarith [hforced sign]
            simpa only [bonus, Set.indicator_of_mem hθ, Pi.sub_apply, branchMax] using
              max_le (ih _ (hd true)) (ih _ (hd false))
          · simpa only [bonus, Set.indicator_of_notMem hθ, Pi.sub_apply, sub_zero] using
              (branchMax_bounds (fun a => (survive_bounds r n a).1)
                (fun a => (survive_bounds r n a).2) p θ).2)
        calc
          _ ≤ ∫ θ, (1 : ℝ) - bonus θ ∂angleLaw := hInt
          _ = 1 - angleLaw.real (forced p) * c r ^ n := by
            rw [integral_sub (integrable_const _) hib]
            simp [bonus, integral_indicator (forced_measurable p), smul_eq_mul]
          _ ≤ 1 - c r ^ (n + 1) := by
            rw [pow_succ']
            exact sub_le_sub_left (mul_le_mul_of_nonneg_right (forced_mass_real hr hp)
              (pow_nonneg (c_pos hr).le n)) 1
      · rw [survive_outside r (n + 1) p hp]
        exact sub_nonneg.mpr (pow_le_one₀ (c_pos hr).le (c_le_one hr))

theorem survive_block {r : ℝ} (hr : 2 ≤ r) (p : Point) :
    survive r (blockLength r) p ≤ 1 - blockChance r := by
  rw [blockChance_eq]
  apply survive_le_of_radius hr
  have hceil : r * r ≤ (⌈r * r⌉₊ : ℝ) := Nat.le_ceil _
  have hradius : 0 ≤ radiusSq p := by unfold radiusSq; positivity
  unfold blockLength
  push_cast
  linarith only [hceil, hradius]

end Runner

open OMA.S_mo_431839
open MeasureTheory

namespace Runner

theorem blockLength_pos (r : ℝ) : 0 < blockLength r := by
  simp [blockLength]

theorem blockChance_pos {r : ℝ} (hr : 2 ≤ r) : 0 < blockChance r := by
  rw [blockChance_eq]
  exact pow_pos (c_pos hr) _

theorem blockChance_le_one {r : ℝ} (hr : 2 ≤ r) : blockChance r ≤ 1 := by
  rw [blockChance_eq]
  exact pow_le_one₀ (c_pos hr).le (c_le_one hr)

theorem kill_mono {r : ℝ} {v w : Point → ℝ} {C D : ℝ}
    (hv : Measurable v) (h0v : ∀ x, 0 ≤ v x) (hCv : ∀ x, v x ≤ C)
    (hw : Measurable w) (h0w : ∀ x, 0 ≤ w x) (hDw : ∀ x, w x ≤ D)
    (hvw : ∀ x, v x ≤ w x) (p : Point) :
    kill r v p ≤ kill r w p := by
  classical
  by_cases hp : p ∈ square r
  · simp only [kill, if_pos hp]
    exact integral_mono (branchMax_integrable hv h0v hCv p)
      (branchMax_integrable hw h0w hDw p) (fun θ => max_le_max (hvw _) (hvw _))
  · simp [kill, hp]

theorem kill_scale (r : ℝ) {a : ℝ} (ha : 0 ≤ a) (v : Point → ℝ) (p : Point) :
    kill r (fun x => a * v x) p = a * kill r v p := by
  classical
  by_cases hp : p ∈ square r
  · simp only [kill, if_pos hp, branchMax, ← mul_max_of_nonneg _ _ ha, integral_const_mul]
  · simp [kill, hp]

theorem survive_succ_le (r : ℝ) (n : ℕ) (p : Point) :
    survive r (n + 1) p ≤ survive r n p := by
  classical
  induction n generalizing p with
  | zero =>
      by_cases hp : p ∈ square r
      · simpa [show survive r 0 p = 1 by simp [survive, inside, hp]] using
          (survive_bounds r 1 p).2
      · simp [survive_outside r 1 p hp, survive_outside r 0 p hp]
  | succ n ih =>
      change kill r (survive r (n + 1)) p ≤ kill r (survive r n) p
      exact kill_mono (survive_measurable r (n + 1)) (fun x => (survive_bounds r (n + 1) x).1)
        (fun x => (survive_bounds r (n + 1) x).2) (survive_measurable r n)
        (fun x => (survive_bounds r n x).1) (fun x => (survive_bounds r n x).2) ih p

theorem survive_antitone (r : ℝ) (p : Point) : Antitone (fun n => survive r n p) :=
  antitone_nat_of_succ_le (fun n => survive_succ_le r n p)

theorem survive_add_block {r : ℝ} (hr : 2 ≤ r) (n : ℕ) (p : Point) :
    survive r (blockLength r + n) p ≤ (1 - blockChance r) * survive r n p := by
  classical
  have ha : 0 ≤ 1 - blockChance r := sub_nonneg.mpr (blockChance_le_one hr)
  induction n generalizing p with
  | zero =>
      rw [Nat.add_zero]
      by_cases hp : p ∈ square r
      · simpa [survive, inside, hp] using survive_block hr p
      · simp [survive_outside _ _ _ hp]
  | succ n ih =>
      rw [Nat.add_succ]
      change kill r (survive r (blockLength r + n)) p ≤
        (1 - blockChance r) * kill r (survive r n) p
      rw [← kill_scale r ha (survive r n) p]
      exact kill_mono (survive_measurable r _) (fun x => (survive_bounds r _ x).1)
        (fun x => (survive_bounds r _ x).2)
        ((measurable_const : Measurable fun _ : Point => 1 - blockChance r).mul
          (survive_measurable r n))
        (fun x => mul_nonneg ha (survive_bounds r n x).1)
        (fun x => mul_le_of_le_one_right ha (survive_bounds r n x).2) ih p

theorem survive_bin_bound {r : ℝ} (hr : 2 ≤ r) (n : ℕ) (p : Point) :
    survive r n p ≤ (1 - blockChance r) ^ (n / blockLength r) := by
  have ha : 0 ≤ 1 - blockChance r := sub_nonneg.mpr (blockChance_le_one hr)
  have haux (k t : ℕ) :
      survive r (blockLength r * k + t) p ≤ (1 - blockChance r) ^ k := by
    induction k with
    | zero => simpa using (survive_bounds r t p).2
    | succ k ih =>
        rw [Nat.mul_succ, show blockLength r * k + blockLength r + t =
          blockLength r + (blockLength r * k + t) by omega, pow_succ']
        exact (survive_add_block hr _ p).trans (mul_le_mul_of_nonneg_left ih ha)
  have h := haux (n / blockLength r) (n % blockLength r)
  rwa [Nat.div_add_mod] at h

end Runner

open OMA.S_mo_431839
open MeasureTheory

namespace Runner

theorem kill_add_bound {r : ℝ} {f g h : Point → ℝ}
    (hf : ∀ p, Integrable (branchMax f p) angleLaw)
    (hg : ∀ p, Integrable (branchMax g p) angleLaw)
    (hh : ∀ p, Integrable (branchMax h p) angleLaw)
    (hfg : ∀ p, f p ≤ g p + h p) (p : Point) :
    kill r f p ≤ kill r g p + kill r h p := by
  classical
  by_cases hp : p ∈ square r
  · simp only [kill, if_pos hp]
    rw [← integral_add (hg p) (hh p)]
    apply integral_mono (hf p) ((hg p).add (hh p))
    intro θ
    unfold branchMax
    apply max_le
    · exact (hfg _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
    · exact (hfg _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))
  · simp [kill, hp]

theorem iterate_integrable (r : ℝ) (n : ℕ) (p : Point) :
    Integrable (branchMax (iterate r n) p) angleLaw :=
  branchMax_integrable (iterate_measurable r n) (fun x => (iterate_bounds r n x).1)
    (fun x => (iterate_bounds r n x).2) p

theorem survive_integrable (r : ℝ) (n : ℕ) (p : Point) :
    Integrable (branchMax (survive r n) p) angleLaw :=
  branchMax_integrable (survive_measurable r n) (fun x => (survive_bounds r n x).1)
    (fun x => (survive_bounds r n x).2) p

theorem iterate_succ_ge (r : ℝ) (n : ℕ) (p : Point) :
    iterate r n p ≤ iterate r (n + 1) p := by
  induction n generalizing p with
  | zero => exact (iterate_bounds r 1 p).1
  | succ n ih =>
      change bellman r (iterate r n) p ≤ bellman r (iterate r (n + 1)) p
      simp only [bellman_eq]
      apply add_le_add le_rfl
      exact kill_mono (iterate_measurable r n) (fun x => (iterate_bounds r n x).1)
        (fun x => (iterate_bounds r n x).2) (iterate_measurable r (n + 1))
        (fun x => (iterate_bounds r (n + 1) x).1) (fun x => (iterate_bounds r (n + 1) x).2) ih p

theorem iterate_monotone (r : ℝ) (p : Point) : Monotone (fun n => iterate r n p) :=
  monotone_nat_of_le_succ (fun n => iterate_succ_ge r n p)

theorem iterate_succ_diff_le (r : ℝ) (n : ℕ) (p : Point) :
    iterate r (n + 1) p - iterate r n p ≤ survive r n p := by
  induction n generalizing p with
  | zero =>
      have hkill : kill r (iterate r 0) p = 0 := by
        classical
        by_cases hp : p ∈ square r <;> simp [kill, hp, iterate, branchMax]
      change bellman r (iterate r 0) p - 0 ≤ inside r p
      simp [bellman_eq, hkill]
  | succ n ih =>
      change bellman r (iterate r (n + 1)) p - bellman r (iterate r n) p ≤
        kill r (survive r n) p
      simp only [bellman_eq]
      have hkill := kill_add_bound (r := r) (iterate_integrable r (n + 1))
        (iterate_integrable r n) (survive_integrable r n)
        (fun x => by linarith [ih x]) p
      linarith

theorem iterate_jump_le (r : ℝ) (n k : ℕ) (p : Point) :
    iterate r (n + k) p - iterate r n p ≤ (k : ℝ) * survive r n p := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hstep := iterate_succ_diff_le r (n + k) p
      have hsurv := survive_antitone r p (Nat.le_add_right n k)
      rw [Nat.add_succ]
      push_cast
      linarith only [hstep, hsurv, ih]

noncomputable def tailBound (r : ℝ) (n : ℕ) : ℝ :=
  (blockLength r : ℝ) / blockChance r * (1 - blockChance r) ^ (n / blockLength r)

theorem tailBound_nonneg {r : ℝ} (hr : 2 ≤ r) (n : ℕ) :
    0 ≤ tailBound r n := by
  unfold tailBound
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (blockChance_pos hr).le)
    (pow_nonneg (sub_nonneg.mpr (blockChance_le_one hr)) _)

theorem iterate_blocks_diff {r : ℝ} (hr : 2 ≤ r) (n k : ℕ) (p : Point) :
    iterate r (n + blockLength r * k) p - iterate r n p ≤
      tailBound r n * (1 - (1 - blockChance r) ^ k) := by
  let m := blockLength r
  let d := blockChance r
  have hpos : 0 < d := blockChance_pos hr
  have hd : d ≤ 1 := blockChance_le_one hr
  have hm : 0 < m := blockLength_pos r
  have hlink : tailBound r n * d =
      (m : ℝ) * (1 - d) ^ (n / m) := by
    change ((m : ℝ) / d * (1 - d) ^ (n / m)) * d = _
    field_simp
  change iterate r (n + m * k) p - iterate r n p ≤
    tailBound r n * (1 - (1 - d) ^ k)
  induction k with
  | zero => simp
  | succ k ih =>
      have hb := survive_bin_bound hr (n + m * k) p
      change survive r (n + m * k) p ≤ (1 - d) ^ ((n + m*k) / m) at hb
      rw [Nat.add_mul_div_left n k hm] at hb
      have hstep := iterate_jump_le r (n + m * k) m p
      rw [Nat.mul_succ, ← Nat.add_assoc]
      calc
        _ = (iterate r (n + m*k + m) p - iterate r (n+m*k) p) +
            (iterate r (n + m*k) p - iterate r n p) := by ring
        _ ≤ (m : ℝ) * (1 - d) ^ (n / m + k) + tailBound r n * (1 - (1 - d) ^ k) :=
          add_le_add (hstep.trans (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg m))) ih
        _ = _ := by
          rw [pow_add, pow_succ, ← mul_assoc, ← hlink]
          ring

theorem iterate_uniform_le {r : ℝ} (hr : 2 ≤ r) (n t : ℕ) (p : Point) :
    iterate r t p ≤ iterate r n p + tailBound r n := by
  let m := blockLength r
  let d := blockChance r
  have hm : 0 < m := blockLength_pos r
  have hmultiple : t ≤ n + m * t := by
    have : t ≤ t * m := Nat.le_mul_of_pos_right t hm
    rw [Nat.mul_comm] at this
    omega
  have hbig := iterate_blocks_diff hr n t p
  have hpow : 0 ≤ (1 - d) ^ t := pow_nonneg (sub_nonneg.mpr (blockChance_le_one hr)) _
  have hlo : 0 ≤ tailBound r n := tailBound_nonneg hr n
  have hscale : tailBound r n * (1 - (1 - d) ^ t) ≤ tailBound r n := by
    exact mul_le_of_le_one_right hlo (by linarith)
  have hmono := iterate_monotone r p hmultiple
  change iterate r t p ≤ iterate r (n + blockLength r * t) p at hmono
  linarith only [hscale, hbig, hmono]

theorem bdd_iterate {r : ℝ} (hr : 2 ≤ r) (p : Point) :
    BddAbove (Set.range fun n => iterate r n p) := by
  refine ⟨tailBound r 0, ?_⟩
  rintro _ ⟨n, rfl⟩
  simpa [iterate] using iterate_uniform_le hr 0 n p

theorem value_bounds {r : ℝ} (hr : 2 ≤ r) (p : Point) (n : ℕ) :
    0 ≤ value r p - iterate r n p ∧
      value r p - iterate r n p ≤ tailBound r n := by
  constructor
  · apply sub_nonneg.mpr
    exact le_csSup (bdd_iterate hr p) ⟨n, rfl⟩
  · apply sub_le_iff_le_add.mpr
    rw [add_comm]
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨t, rfl⟩
    exact iterate_uniform_le hr n t p

theorem value_measurable (r : ℝ) : Measurable (value r) := by
  change Measurable fun p => ⨆ n, iterate r n p
  exact Measurable.iSup (iterate_measurable r)

end Runner

open OMA.S_mo_431839
open MeasureTheory Filter

namespace Runner

theorem value_nonneg {r : ℝ} (hr : 2 ≤ r) (p : Point) : 0 ≤ value r p := by
  simpa [iterate] using (value_bounds hr p 0).1

theorem value_upper {r : ℝ} (hr : 2 ≤ r) (p : Point) : value r p ≤ tailBound r 0 := by
  simpa [iterate] using (value_bounds hr p 0).2

theorem value_integrable {r : ℝ} (hr : 2 ≤ r) (p : Point) :
    Integrable (branchMax (value r) p) angleLaw :=
  branchMax_integrable (value_measurable r) (value_nonneg hr) (value_upper hr) p

theorem tailBound_tendsto {r : ℝ} (hr : 2 ≤ r) :
    Tendsto (tailBound r) atTop (nhds 0) := by
  have hm := blockLength_pos r
  have hdiv : Tendsto (fun n : ℕ => n / blockLength r) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop (blockLength r * k)] with n hn
    exact (Nat.le_div_iff_mul_le hm).2 (by simpa [Nat.mul_comm] using hn)
  have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (sub_nonneg.mpr (blockChance_le_one hr)) (by linarith [blockChance_pos hr])).comp hdiv
  have hc := (tendsto_const_nhds (x := (blockLength r : ℝ) / blockChance r)).mul hpow
  change Tendsto (fun n : ℕ => (blockLength r : ℝ) / blockChance r *
    (1 - blockChance r) ^ (n / blockLength r)) atTop (nhds 0)
  simpa [Function.comp_def] using hc

theorem value_fixed {r : ℝ} (hr : 2 ≤ r) (p : Point) :
    value r p = bellman r (value r) p := by
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨n, rfl⟩
    cases n with
    | zero =>
        change 0 ≤ bellman r (value r) p
        rw [bellman_eq]
        exact add_nonneg (inside_bounds r p).1 (kill_nonneg (value_nonneg hr) p)
    | succ n =>
        change bellman r (iterate r n) p ≤ bellman r (value r) p
        simp only [bellman_eq]
        apply add_le_add le_rfl
        exact kill_mono (iterate_measurable r n) (fun x => (iterate_bounds r n x).1)
          (fun x => (iterate_bounds r n x).2) (value_measurable r)
          (value_nonneg hr) (value_upper hr)
          (fun x => sub_nonneg.mp (value_bounds hr x n).1) p
  · let err := fun n => tailBound r n
    suffices h : ∀ n, bellman r (value r) p - value r p ≤ err n by
      have hlim : Tendsto (fun _ : ℕ => (bellman r (value r) p - value r p : ℝ)) atTop
          (nhds (bellman r (value r) p - value r p)) := tendsto_const_nhds
      exact sub_nonpos.mp (le_of_tendsto_of_tendsto' hlim (tailBound_tendsto hr) h)
    intro n
    have hconst (x : Point) :
        Integrable (branchMax (fun _ => err n) x) angleLaw := by
      change Integrable (fun _ : ℝ => max (err n) (err n)) angleLaw
      rw [max_self]
      exact integrable_const _
    have hc := kill_add_bound (r := r) (value_integrable hr) (iterate_integrable r n) hconst
      (fun x => by linarith [(value_bounds hr x n).2]) p
    have hc0 : kill r (fun _ => err n) p ≤ err n :=
      kill_upper (tailBound_nonneg hr n) measurable_const (fun _ => tailBound_nonneg hr n)
        (fun _ => le_rfl) p
    have hle : iterate r (n + 1) p ≤ value r p :=
      sub_nonneg.mp (value_bounds hr p (n + 1)).1
    rw [show iterate r (n + 1) p = bellman r (iterate r n) p from rfl, bellman_eq] at hle
    rw [bellman_eq]
    linarith only [hc, hc0, hle]

theorem chooseSign_measurable (r : ℝ) :
    Measurable fun x : Point × ℝ => chooseSign r x.1 x.2 := by
  unfold chooseSign
  exact Measurable.ite (measurableSet_le
    ((value_measurable r).comp (move_joint_measurable false))
    ((value_measurable r).comp (move_joint_measurable true))) measurable_const measurable_const

theorem move_with_sign_measurable {α : Type*} [MeasurableSpace α]
    {p : α → Point} {θ : α → ℝ} {b : α → Bool}
    (hp : Measurable p) (hθ : Measurable θ) (hb : Measurable b) :
    Measurable fun x => move (p x) (θ x) (b x) := by
  have hCases : (fun x => move (p x) (θ x) (b x)) =
      fun x => if b x = true then move (p x) (θ x) true else move (p x) (θ x) false := by
    funext x
    cases b x <;> rfl
  rw [hCases]
  exact Measurable.ite (hb (measurableSet_singleton true))
    ((move_joint_measurable true).comp (hp.prodMk hθ))
    ((move_joint_measurable false).comp (hp.prodMk hθ))

theorem optimal_admissible (r : ℝ) : Admissible (optimal r) := by
  let follow : (t : ℕ) → (Fin t → ℝ) → Point :=
    fun t => Nat.rec (motive := fun k => (Fin k → ℝ) → Point)
      (fun _ => (0, 0))
      (fun k past angles =>
        let p := past (fun i => angles i.castSucc)
        let θ := angles (Fin.last k)
        move p θ (chooseSign r p θ)) t
  have htrim (t : ℕ) : Measurable (fun angles : Fin (t + 1) → ℝ =>
      fun i : Fin t => angles i.castSucc) :=
    measurable_pi_lambda _ (fun i => measurable_pi_apply i.castSucc)
  have hfollow : ∀ t, Measurable (follow t) := by
    intro t
    induction t with
    | zero => exact measurable_const
    | succ t ih =>
      have hp := ih.comp (htrim t)
      have hθ : Measurable (fun angles : Fin (t + 1) → ℝ => angles (Fin.last t)) :=
        measurable_pi_apply (Fin.last t)
      exact move_with_sign_measurable hp hθ ((chooseSign_measurable r).comp (hp.prodMk hθ))
  intro t
  exact (chooseSign_measurable r).comp ((hfollow t).comp (htrim t) |>.prodMk
      (measurable_pi_apply (Fin.last t)))

end Runner

open OMA.S_mo_431839
open MeasureTheory

namespace Runner

noncomputable def anglePi (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => angleLaw)

instance anglePi_isProbability (n : ℕ) : IsProbabilityMeasure (anglePi n) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n => angleLaw)))

theorem position_snoc (p : Point) (policy : Policy) (n : ℕ) (past : Fin n → ℝ) (θ : ℝ) :
    position p policy (n + 1) (Fin.snoc past θ) =
      move (position p policy n past) θ (policy n (Fin.snoc past θ)) := by
  rw [position, Fin.snoc_last]
  congr 2
  funext i
  exact Fin.snoc_castSucc (α := fun _ => ℝ) θ past i

theorem position_measurable (p : Point) {policy : Policy} (hp : Admissible policy) (n : ℕ) :
    Measurable (position p policy n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
      rw [show position p policy (n + 1) = fun angles => move
        (position p policy n (fun i => angles i.castSucc))
        (angles (Fin.last n)) (policy n angles) from rfl]
      exact move_with_sign_measurable
        (ih.comp (measurable_pi_lambda _ (fun i => measurable_pi_apply i.castSucc)))
        (measurable_pi_apply (Fin.last n)) (hp n)

theorem survival_measurable (r : ℝ) (p : Point) {policy : Policy} (hp : Admissible policy)
    (n : ℕ) : MeasurableSet (survives r p policy n) := by
  rw [show survives r p policy n = ⋂ j : Fin (n + 1),
      (fun angles => position p policy j.val (fun i =>
        angles ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ j.isLt)⟩)) ⁻¹' square r by
    ext angles
    simp [survives]]
  apply MeasurableSet.iInter
  intro j
  exact ((position_measurable p hp j.val).comp
    (measurable_pi_lambda _ (fun _ => measurable_pi_apply _))) (square_measurable r)

theorem survival_snoc (r : ℝ) (p : Point) (policy : Policy) (n : ℕ)
    (past : Fin n → ℝ) (θ : ℝ) :
    Fin.snoc past θ ∈ survives r p policy (n + 1) ↔
      past ∈ survives r p policy n ∧
      position p policy (n + 1) (Fin.snoc past θ) ∈ square r := by
  let h : Fin (n + 1) → ℝ := Fin.snoc past θ
  have hlast : (fun i : Fin (n + 1) => h ⟨i.val, i.isLt⟩) = h := by
    funext i
    exact congrArg h (Fin.eta i i.isLt)
  have hold (j : Fin (n + 1)) :
      (fun i : Fin j.val => h ⟨i.val, lt_trans (lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ j.isLt)) (Nat.lt_succ_self n)⟩) =
        fun i => past ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ j.isLt)⟩ := by
    funext i
    let i' : Fin n := ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ j.isLt)⟩
    exact Fin.snoc_castSucc (α := fun _ => ℝ) θ past i'
  constructor
  · intro hs
    constructor
    · intro j
      have hj := hs j.castSucc
      change position p policy j.val (fun i => h ⟨i.val, _⟩) ∈ square r at hj
      rw [hold j] at hj
      exact hj
    · have hj := hs (Fin.last (n + 1))
      change position p policy (n + 1) (fun i => h ⟨i.val, i.isLt⟩) ∈ square r at hj
      change position p policy (n + 1) h ∈ square r
      simpa only [hlast] using hj
  · rintro ⟨hpast, hfinal⟩
    intro j
    induction j using Fin.lastCases with
    | last =>
      change position p policy (n + 1) (fun i => h ⟨i.val, i.isLt⟩) ∈ square r
      simpa only [hlast] using hfinal
    | cast j =>
      change position p policy j.val (fun i => h ⟨i.val, _⟩) ∈ square r
      rw [hold j]
      exact hpast j

theorem splitAngles (n : ℕ) :
    MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ)
      (Fin.last n)).symm (angleLaw.prod (anglePi n)) (anglePi (n + 1)) :=
  (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => angleLaw) (Fin.last n)).symm _

theorem splitAngles_apply (n : ℕ) (θ : ℝ) (past : Fin n → ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm (θ, past)
      = Fin.snoc past θ := by
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.snocEquiv]

theorem survival_final {r : ℝ} {p : Point} {policy : Policy} {n : ℕ}
    {past : Fin n → ℝ} (h : past ∈ survives r p policy n) :
    position p policy n past ∈ square r := by
  have hf := h (Fin.last n)
  change position p policy n (fun i => past ⟨i.val, i.isLt⟩) ∈ square r at hf
  have he : (fun i : Fin n => past ⟨i.val, i.isLt⟩) = past := by
    funext i
    exact congrArg past (Fin.eta i i.isLt)
  simpa only [he] using hf

theorem survival_zero (r : ℝ) (p : Point) (policy : Policy) (past : Fin 0 → ℝ) :
    past ∈ survives r p policy 0 ↔ p ∈ square r := by
  constructor
  · exact fun h => h (Fin.last 0)
  · intro h j
    have hj : j = Fin.last 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt))
    subst j
    exact h

theorem value_outside {r : ℝ} (hr : 2 ≤ r) (p : Point) (hp : p ∉ square r) :
    value r p = 0 := by
  rw [value_fixed hr p]
  classical
  simp [bellman, hp]

noncomputable def greedyStep (r : ℝ) : (t : ℕ) → (Fin t → ℝ) → Point :=
  fun t => Nat.rec (motive := fun k => (Fin k → ℝ) → Point)
    (fun _ => (0, 0))
    (fun k past angles =>
      let p := past (fun i => angles i.castSucc)
      let θ := angles (Fin.last k)
      move p θ (chooseSign r p θ)) t

theorem optimal_as_rule (r : ℝ) (t : ℕ) (angles : Fin (t + 1) → ℝ) :
    optimal r t angles =
      chooseSign r (greedyStep r t (fun i => angles i.castSucc)) (angles (Fin.last t)) := rfl

theorem greedyStep_eq_position (r : ℝ) (t : ℕ) (angles : Fin t → ℝ) :
    greedyStep r t angles = position (0, 0) (optimal r) t angles := by
  induction t with
  | zero => rfl
  | succ t ih =>
      change move (greedyStep r t (fun i => angles i.castSucc))
        (angles (Fin.last t))
        (chooseSign r (greedyStep r t (fun i => angles i.castSucc)) (angles (Fin.last t))) = _
      rw [position, optimal_as_rule, ih]

theorem chooseSign_attains (r : ℝ) (p : Point) (θ : ℝ) :
    value r (move p θ (chooseSign r p θ)) = branchMax (value r) p θ := by
  unfold chooseSign branchMax
  split
  · next h => rw [max_eq_left h]
  · next h => rw [max_eq_right (le_of_not_ge h)]

theorem optimal_snoc (r : ℝ) (t : ℕ) (past : Fin t → ℝ) (θ : ℝ) :
    value r (position (0, 0) (optimal r) (t + 1) (Fin.snoc past θ)) =
      branchMax (value r) (position (0, 0) (optimal r) t past) θ := by
  rw [position_snoc, optimal_as_rule, ← greedyStep_eq_position]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, chooseSign_attains]

end Runner

open OMA.S_mo_431839
open MeasureTheory Filter
open scoped ENNReal

namespace Runner

theorem bounded_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} {C : ℝ} (hf : Measurable f) (hn : ∀ a, 0 ≤ f a)
    (hC : ∀ a, f a ≤ C) : Integrable f μ := by
  apply Integrable.of_bound hf.aestronglyMeasurable C
  filter_upwards [] with a
  simpa [Real.norm_eq_abs, abs_of_nonneg (hn a)] using hC a

theorem snoc_measurable (n : ℕ) (past : Fin n → ℝ) :
    Measurable fun θ : ℝ => Fin.snoc (α := fun _ => ℝ) past θ := by
  simpa only [Function.comp_def, splitAngles_apply, id_eq] using
    (splitAngles n).measurable.comp (measurable_id.prodMk measurable_const :
      Measurable fun θ : ℝ => (θ, past))

theorem integrable_snocOuter {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : Integrable f (anglePi (n + 1))) :
    Integrable (fun past => ∫ θ, f (Fin.snoc past θ) ∂angleLaw) (anglePi n) := by
  have hcomp := ((splitAngles n).integrable_comp hf.aestronglyMeasurable).2 hf
  simpa only [Function.comp_def, splitAngles_apply, id_eq] using hcomp.integral_prod_right

theorem integral_snoc {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : Integrable f (anglePi (n + 1))) :
    (∫ angles, f angles ∂anglePi (n + 1)) =
      ∫ past, ∫ θ, f (Fin.snoc past θ) ∂angleLaw ∂anglePi n := by
  have hcomp := ((splitAngles n).integrable_comp hf.aestronglyMeasurable).2 hf
  rw [← (splitAngles n).integral_comp' f]
  simpa only [Function.comp_def, splitAngles_apply, id_eq] using integral_prod_symm _ hcomp

noncomputable def tailProb (r : ℝ) (p : Point) (policy : Policy) (n : ℕ) : ℝ :=
  (anglePi n).real (survives r p policy n)

noncomputable def paid (r : ℝ) (p : Point) (policy : Policy) (n : ℕ) (past : Fin n → ℝ) : ℝ :=
  (survives r p policy n).indicator (fun _ => 1) past

noncomputable def live (r : ℝ) (p : Point) (policy : Policy) (n : ℕ) (past : Fin n → ℝ) : ℝ :=
  (survives r p policy n).indicator (fun angles => value r (position p policy n angles)) past

noncomputable def rem (r : ℝ) (p : Point) (policy : Policy) (n : ℕ) : ℝ :=
  ∫ past, live r p policy n past ∂anglePi n

theorem tailProb_nonneg (r : ℝ) (p : Point) (policy : Policy) (n : ℕ) :
    0 ≤ tailProb r p policy n :=
  ENNReal.toReal_nonneg

theorem paid_integrable (r : ℝ) (p : Point) {policy : Policy} (hp : Admissible policy) (n : ℕ) :
    Integrable (paid r p policy n) (anglePi n) :=
  (integrable_const 1).indicator (survival_measurable r p hp n)

theorem integral_paid (r : ℝ) (p : Point) {policy : Policy} (hp : Admissible policy) (n : ℕ) :
    (∫ past, paid r p policy n past ∂anglePi n) = tailProb r p policy n := by
  simp [paid, tailProb, integral_indicator (survival_measurable r p hp n), smul_eq_mul]

theorem live_measurable (r : ℝ) (p : Point) {policy : Policy} (hp : Admissible policy) (n : ℕ) :
    Measurable (live r p policy n) :=
  ((value_measurable r).comp (position_measurable p hp n)).indicator (survival_measurable r p hp n)

theorem live_nonneg {r : ℝ} (hr : 2 ≤ r) (p : Point) (policy : Policy) (n : ℕ) (past : Fin n → ℝ) :
    0 ≤ live r p policy n past := by
  classical
  by_cases h : past ∈ survives r p policy n
  · simpa [live, h] using value_nonneg hr (position p policy n past)
  · simp [live, h]

theorem live_upper {r : ℝ} (hr : 2 ≤ r) (p : Point) (policy : Policy) (n : ℕ) (past : Fin n → ℝ) :
    live r p policy n past ≤ tailBound r 0 := by
  classical
  by_cases h : past ∈ survives r p policy n
  · simpa [live, h] using value_upper hr (position p policy n past)
  · simpa [live, h] using tailBound_nonneg hr 0

theorem live_integrable {r : ℝ} (hr : 2 ≤ r) (p : Point)
    {policy : Policy} (hp : Admissible policy) (n : ℕ) :
    Integrable (live r p policy n) (anglePi n) :=
  bounded_integrable (live_measurable r p hp n) (live_nonneg hr p policy n)
    (live_upper hr p policy n)

theorem live_snoc {r : ℝ} (hr : 2 ≤ r) (p : Point) (policy : Policy)
    (n : ℕ) (past : Fin n → ℝ) (θ : ℝ) :
    live r p policy (n + 1) (Fin.snoc past θ) =
      (survives r p policy n).indicator
        (fun _ => value r (position p policy (n + 1) (Fin.snoc past θ))) past := by
  classical
  by_cases hs : past ∈ survives r p policy n
  · by_cases hpos : position p policy (n + 1) (Fin.snoc past θ) ∈ square r
    · simp [live, hs, hpos, survival_snoc]
    · simp [live, hs, hpos, survival_snoc, value_outside hr _ hpos]
  · simp [live, hs, survival_snoc]

theorem nextBound_eq {r : ℝ} (hr : 2 ≤ r) (p : Point) (policy : Policy)
    (n : ℕ) (past : Fin n → ℝ) :
    (∫ θ, (survives r p policy n).indicator
      (fun _ => branchMax (value r) (position p policy n past) θ) past ∂angleLaw) =
      live r p policy n past - paid r p policy n past := by
  classical
  by_cases h : past ∈ survives r p policy n
  · simp only [live, paid, Set.indicator_of_mem h]
    have hb := value_fixed hr (position p policy n past)
    rw [bellman, if_pos (survival_final h)] at hb
    unfold branchMax
    linarith only [hb]
  · simp [live, paid, h]

theorem rem_step_le {r : ℝ} (hr : 2 ≤ r) (p : Point)
    {policy : Policy} (hp : Admissible policy) (n : ℕ) :
    tailProb r p policy n + rem r p policy (n + 1) ≤ rem r p policy n := by
  have hInner (past : Fin n → ℝ) :
      (∫ θ, live r p policy (n+1) (Fin.snoc past θ) ∂angleLaw) ≤
        live r p policy n past - paid r p policy n past := by
    classical
    rw [← nextBound_eq hr p policy n past]
    have hSlice : Integrable (fun θ => live r p policy (n+1) (Fin.snoc past θ)) angleLaw :=
      bounded_integrable ((live_measurable r p hp (n+1)).comp (snoc_measurable n past))
        (fun θ => live_nonneg hr p policy (n+1) (Fin.snoc past θ))
        (fun θ => live_upper hr p policy (n+1) (Fin.snoc past θ))
    have hUpper : Integrable (fun θ => (survives r p policy n).indicator
        (fun _ => branchMax (value r) (position p policy n past) θ) past) angleLaw := by
      by_cases h : past ∈ survives r p policy n
      · simpa only [Set.indicator_of_mem h] using value_integrable hr (position p policy n past)
      · simp [h]
    apply integral_mono hSlice hUpper
    intro θ
    change live r p policy (n + 1) (Fin.snoc past θ) ≤
      (survives r p policy n).indicator
        (fun _ => branchMax (value r) (position p policy n past) θ) past
    rw [live_snoc hr p policy n past θ]
    by_cases h : past ∈ survives r p policy n
    · simp only [Set.indicator_of_mem h]
      rw [position_snoc]
      cases policy n (Fin.snoc past θ)
      · exact le_max_right _ _
      · exact le_max_left _ _
    · simp [h]
  have hle := integral_mono (integrable_snocOuter (live_integrable hr p hp (n+1)))
    ((live_integrable hr p hp n).sub (paid_integrable r p hp n)) hInner
  change (∫ past, ∫ θ, live r p policy (n+1) (Fin.snoc past θ) ∂angleLaw ∂anglePi n) ≤
    ∫ past, live r p policy n past - paid r p policy n past ∂anglePi n at hle
  rw [integral_sub (live_integrable hr p hp n) (paid_integrable r p hp n),
    integral_paid r p hp n, ← integral_snoc (live_integrable hr p hp (n+1))] at hle
  unfold rem
  linarith only [hle]

theorem rem_step_eq {r : ℝ} (hr : 2 ≤ r) (n : ℕ) :
    tailProb r (0, 0) (optimal r) n + rem r (0, 0) (optimal r) (n + 1) =
      rem r (0, 0) (optimal r) n := by
  let p : Point := (0, 0)
  let policy := optimal r
  have hp : Admissible policy := optimal_admissible r
  have hInner (past : Fin n → ℝ) :
      (∫ θ, live r p policy (n+1) (Fin.snoc past θ) ∂angleLaw) =
        live r p policy n past - paid r p policy n past := by
    rw [← nextBound_eq hr p policy n past]
    congr 1
    funext θ
    rw [live_snoc hr p policy n past θ, optimal_snoc r n past θ]
  have heq : (∫ past, ∫ θ, live r p policy (n+1) (Fin.snoc past θ) ∂angleLaw ∂anglePi n) =
      ∫ past, live r p policy n past - paid r p policy n past ∂anglePi n := by
    simp_rw [hInner]
  rw [integral_sub (live_integrable hr p hp n) (paid_integrable r p hp n),
    integral_paid r p hp n, ← integral_snoc (live_integrable hr p hp (n+1))] at heq
  change tailProb r p policy n + rem r p policy (n+1) = rem r p policy n
  unfold rem
  linarith only [heq]

end Runner

open OMA.S_mo_431839
open MeasureTheory Filter
open scoped ENNReal

namespace Runner

theorem rem_zero {r : ℝ} (hr : 2 ≤ r) (p : Point) (policy : Policy) :
    rem r p policy 0 = value r p := by
  have he (past : Fin 0 → ℝ) : live r p policy 0 past = value r p := by
    classical
    by_cases h : p ∈ square r
    · simp [live, (survival_zero r p policy past).2 h, position]
    · simp [live, (survival_zero r p policy past).not.mpr h, value_outside hr p h]
  unfold rem
  simp_rw [he]
  simp

theorem rem_nonneg {r : ℝ} (hr : 2 ≤ r) (p : Point) (policy : Policy) (n : ℕ) :
    0 ≤ rem r p policy n :=
  integral_nonneg (live_nonneg hr p policy n)

theorem rem_le {r : ℝ} (hr : 2 ≤ r) (p : Point)
    {policy : Policy} (hp : Admissible policy) (n : ℕ) :
    rem r p policy n ≤ tailBound r 0 * tailProb r p policy n := by
  unfold rem
  calc
    _ ≤ ∫ past, tailBound r 0 * paid r p policy n past ∂anglePi n := by
      apply integral_mono (live_integrable hr p hp n) ((paid_integrable r p hp n).const_mul _)
      intro past
      classical
      by_cases h : past ∈ survives r p policy n
      · simpa [live, paid, h] using value_upper hr (position p policy n past)
      · simp [live, paid, h]
    _ = _ := by rw [integral_const_mul, integral_paid r p hp n]

theorem sums_with_rem_le {r : ℝ} (hr : 2 ≤ r) (p : Point)
    {policy : Policy} (hp : Admissible policy) (n : ℕ) :
    (∑ t ∈ Finset.range n, tailProb r p policy t) + rem r p policy n ≤ value r p := by
  induction n with
  | zero => simp [rem_zero hr p policy]
  | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith only [rem_step_le hr p hp n, ih]

theorem sums_greedy_eq {r : ℝ} (hr : 2 ≤ r) (n : ℕ) :
    (∑ t ∈ Finset.range n, tailProb r (0, 0) (optimal r) t) +
      rem r (0, 0) (optimal r) n = value r (0, 0) := by
  induction n with
  | zero => simp [rem_zero hr (0, 0) (optimal r)]
  | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith only [rem_step_eq hr n, ih]

theorem tailProb_summable {r : ℝ} (hr : 2 ≤ r) (p : Point)
    {policy : Policy} (hp : Admissible policy) :
    Summable (tailProb r p policy) := by
  apply summable_of_sum_range_le (tailProb_nonneg r p policy) (c := value r p)
  intro n
  linarith only [sums_with_rem_le hr p hp n, rem_nonneg hr p policy n]

theorem exit_eq_ofReal_tsum {r : ℝ} (hr : 2 ≤ r) (p : Point)
    {policy : Policy} (hp : Admissible policy) :
    expectedExit r p policy = ENNReal.ofReal (∑' t : ℕ, tailProb r p policy t) := by
  rw [ENNReal.ofReal_tsum_of_nonneg (tailProb_nonneg r p policy) (tailProb_summable hr p hp)]
  apply tsum_congr
  intro t
  exact (ENNReal.ofReal_toReal (measure_ne_top (anglePi t) (survives r p policy t))).symm

theorem expected_le {r : ℝ} (hr : 2 ≤ r) (p : Point)
    {policy : Policy} (hp : Admissible policy) :
    expectedExit r p policy ≤ ENNReal.ofReal (value r p) := by
  rw [exit_eq_ofReal_tsum hr p hp]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_tendsto' (tailProb_summable hr p hp).hasSum.tendsto_sum_nat
  intro n
  linarith only [sums_with_rem_le hr p hp n, rem_nonneg hr p policy n]

theorem expected_greedy {r : ℝ} (hr : 2 ≤ r) :
    expectedExit r (0, 0) (optimal r) = ENNReal.ofReal (value r (0, 0)) := by
  let p : Point := (0, 0)
  let policy := optimal r
  have hp := optimal_admissible r
  have hs : Summable (tailProb r p policy) := tailProb_summable hr p hp
  have hlim1 : Tendsto (fun n => tailBound r 0 * tailProb r p policy n) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := tailBound r 0)).mul hs.tendsto_atTop_zero
  have hlim2 : Tendsto (rem r p policy) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim1
      (Eventually.of_forall (rem_nonneg hr p policy))
      (Eventually.of_forall (rem_le hr p hp))
  have hlim3 := hs.hasSum.tendsto_sum_nat.add hlim2
  have hlim4 : Tendsto (fun n : ℕ =>
      (∑ t ∈ Finset.range n, tailProb r p policy t) + rem r p policy n)
      atTop (nhds (value r p)) := by
    simpa only [p, policy, sums_greedy_eq hr] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => value r p) atTop (nhds (value r p)))
  have he : (∑' t, tailProb r p policy t) = value r p :=
    tendsto_nhds_unique (by simpa using hlim3) hlim4
  change expectedExit r p policy = ENNReal.ofReal (value r p)
  rw [exit_eq_ofReal_tsum hr p hp, he]

end Runner

theorem OMA.solution : type_of% @OMA.S_mo_431839.main := by
  intro r hr
  refine ⟨Runner.value_measurable r, Runner.value_fixed hr, ?_, Runner.optimal_admissible r,
    Runner.expected_greedy hr, ?_⟩
  · exact fun p n => Runner.value_bounds hr p n
  · intro policy hp
    rw [Runner.expected_greedy hr]
    exact Runner.expected_le hr (0, 0) hp
