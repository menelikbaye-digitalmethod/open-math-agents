import OMAStatements.S_mo_484945
import Mathlib

/-
Truncated Riesz integrals of an integrable function need not converge almost everywhere for the Hausdorff
measure of codimension one (MathOverflow 484945): a counterexample in the plane (`d = 1`, `j = 0`).

1. Let `K n` be the `n`-th stage of the Cantor set of the numbers in `[0, 1]` with the digits 0 and 3 in
   base 4 (it consists of `2 ^ n` intervals of length `4 ^ (-n)`). Let `F n = K n × K n`, the stage of the
   four corner Cantor set, and let `h n` be `4 ^ n` on `F n` and 0 elsewhere. The integral of `h n` is 1.
2. Let `x` be in all `F n`, let `n ≥ k + M` and suppose that the digits of `x_0` at the places from `k + 1`
   to `k + 2 * M` are 0. Then the integral of `h n (y) (y_0 - x_0) / |x - y| ^ 2` over the ring
   `4 ^ (-k-M) < |y - x| ≤ 4 ^ (-k)` is at least `(M - 1) / 16 - 3`: for `0 < i < M` the points `y` of
   `F n` whose coordinates have the first `k + i` digits of those of `x`, and for which the next digit
   of `y_0` is 3, lie in the ring, and they contribute at least `1 / 16`, since `y_0 - x_0` is at least
   `4 ^ (-k-i) / 2` and `|y - x|` at most `2 * 4 ^ (-k-i)`. A point of `F n` in the ring has the first
   `k` digits of `x`, so `y_0 - x_0` is at least `- 3 * 4 ^ (-k-2*M)` and the negative part is at most 3.
   For `n < k - M` the integral is at least `-1`, since `h n` is at most `4 ^ n`.
3. Let `f` be the sum of the functions `2 ^ (-i) * h (n i)` with a rapidly growing sequence `n i`. It is
   integrable. Let `M i` be the number with `2 ^ (-i) * ((M i - 1) / 16 - 3) = 8`. If `x_0` has a run of
   `2 * M i` digits 0 after a place `k` with `n (i-1) + M i < k` and `k + M i ≤ n i`, then the integral of
   `f (y) (y_0 - x_0) / |x - y| ^ 2` over the ring of step 2 (with `M = M i`) is at least `8 - 3 * 2 = 2`.
   If there are such runs for all `i`, then the truncated integrals at `x` have no limit.
4. The map `g(x) = x_0 + 2 * x_1` sends the Cantor set onto `[0, 3]`: for `t` in `[0, 1)` with the digits
   `b + 2 * c` in base 4 the point `x` with the digits `3 * b` of `x_0` and `3 * c` of `x_1` satisfies
   `g(x) = 3 * t`. If `n i` is large compared with `n (i-1)` and `M i`, then the digits of `t` have a run of
   `2 * M i` zeros in the range of step 3, except for a set of numbers `t` of measure at most
   `2 ^ (-i-2)`. So for a set of numbers `t` of measure at least `1 / 2` there are such runs for all `i`.
5. The map `g` is Lipschitz, so a set of points with Hausdorff measure 0 (in dimension 1) has an image
   of measure 0. Hence the set of the points where there is no limit has positive Hausdorff measure.

Credit: the Lean proof is by yohann-bearzi (Claude Opus 5.5 in Claude Code).
-/
namespace M1.Riesz

open Set MeasureTheory Filter

/-! Part 1: the Cantor set on the line. -/

/-- The stages of the Cantor set. -/
def K : ℕ → Set ℝ
  | 0 => Icc 0 1
  | n + 1 => {t | 4 * t ∈ K n ∨ 4 * t - 3 ∈ K n}

lemma K_sub (n : ℕ) : K n ⊆ Icc 0 1 := by
  induction n with
  | zero => exact Subset.refl _
  | succ n ih =>
    rintro t (h | h)
    · have := ih h
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · have := ih h
      exact ⟨by linarith [this.1], by linarith [this.2]⟩

lemma K_side {n : ℕ} {t : ℝ} (h : t ∈ K (n + 1)) :
    (t ≤ 1 / 4 ∧ 4 * t ∈ K n) ∨ (3 / 4 ≤ t ∧ 4 * t - 3 ∈ K n) := by
  rcases h with h | h
  · have := K_sub n h
    exact Or.inl ⟨by linarith [this.2], h⟩
  · have := K_sub n h
    exact Or.inr ⟨by linarith [this.1], h⟩

lemma vol_aff (A : Set ℝ) (a b : ℝ) (ha : 0 < a) :
    volume ((fun t : ℝ => a * t + b) ⁻¹' A) = ENNReal.ofReal a⁻¹ * volume A := by
  have h1 : (fun t : ℝ => a * t + b) ⁻¹' A = (fun t : ℝ => a * t) ⁻¹' ((fun t : ℝ => t + b) ⁻¹' A) := rfl
  rw [h1, Real.volume_preimage_mul_left ha.ne', abs_of_pos (inv_pos.2 ha),
    measure_preimage_add_right]

lemma K_succ (n : ℕ) : K (n + 1) = (fun t : ℝ => 4 * t + 0) ⁻¹' K n ∪
    (fun t : ℝ => 4 * t + (-3)) ⁻¹' K n := by
  ext t
  simp only [K, mem_ofPred_eq, mem_union, mem_preimage, add_zero, sub_eq_add_neg]

lemma K_closed (n : ℕ) : IsClosed (K n) := by
  induction n with
  | zero => exact isClosed_Icc
  | succ n ih =>
    rw [K_succ]
    exact (ih.preimage (by fun_prop)).union (ih.preimage (by fun_prop))

lemma K_meas (n : ℕ) : MeasurableSet (K n) := (K_closed n).measurableSet

lemma vol_K (n : ℕ) : volume (K n) = ENNReal.ofReal ((1 / 2) ^ n) := by
  induction n with
  | zero =>
    show volume (Icc (0 : ℝ) 1) = _
    rw [Real.volume_Icc]
    norm_num
  | succ n ih =>
    have hdis : Disjoint ((fun t : ℝ => 4 * t + 0) ⁻¹' K n) ((fun t : ℝ => 4 * t + (-3)) ⁻¹' K n) := by
      rw [disjoint_left]
      intro t h1 h2
      have h3 := (K_sub n h1).2
      have h4 := (K_sub n h2).1
      linarith
    rw [K_succ, measure_union hdis ((K_meas n).preimage (by fun_prop)), vol_aff _ _ _ (by norm_num),
      vol_aff _ _ _ (by norm_num), ih, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring

/-- The shift. -/
noncomputable def sh (t : ℝ) : ℝ := if t < 1 / 2 then 4 * t else 4 * t - 3

lemma sh_mem {n : ℕ} {t : ℝ} (h : t ∈ K (n + 1)) : sh t ∈ K n := by
  unfold sh
  rcases K_side h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [if_pos (by linarith)]; exact h2
  · rw [if_neg (by linarith)]; exact h2

lemma near {k m : ℕ} : ∀ {x y : ℝ}, x ∈ K (k + m) → y ∈ K (k + m) → |y - x| ≤ (1 / 4) ^ k →
    sh^[k] y - sh^[k] x = 4 ^ k * (y - x) ∧ sh^[k] y ∈ K m := by
  induction k with
  | zero =>
    intro x y hx hy _
    rw [zero_add] at hy
    exact ⟨by simp, hy⟩
  | succ k ih =>
    intro x y hx hy h
    rw [show k + 1 + m = (k + m) + 1 by ring] at hx hy
    have hp : ((1 : ℝ) / 4) ^ (k + 1) ≤ 1 / 4 := by
      rw [pow_succ]
      have : ((1 : ℝ) / 4) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have h4 := abs_le.1 (h.trans hp)
    have hsh : sh y - sh x = 4 * (y - x) := by
      unfold sh
      rcases K_side hx with ⟨a1, -⟩ | ⟨a1, -⟩ <;> rcases K_side hy with ⟨b1, -⟩ | ⟨b1, -⟩
      · rw [if_pos (by linarith), if_pos (by linarith)]; ring
      · linarith [h4.2]
      · linarith [h4.1]
      · rw [if_neg (by linarith), if_neg (by linarith)]; ring
    have h5 : |sh y - sh x| ≤ (1 / 4) ^ k := by
      rw [hsh, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      rw [pow_succ] at h
      linarith
    obtain ⟨g1, g2⟩ := ih (sh_mem hx) (sh_mem hy) h5
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    refine ⟨?_, g2⟩
    rw [g1, hsh]
    ring

lemma paste {k m : ℕ} : ∀ {x v : ℝ}, x ∈ K (k + m) → v ∈ K m →
    x + (v - sh^[k] x) / 4 ^ k ∈ K (k + m) := by
  induction k with
  | zero =>
    intro x v _ hv
    rw [zero_add]
    simpa using hv
  | succ k ih =>
    intro x v hx hv
    rw [show k + 1 + m = (k + m) + 1 by ring] at hx ⊢
    have h1 := ih (sh_mem hx) hv
    rw [Function.iterate_succ_apply]
    have hpow : (4 : ℝ) ^ (k + 1) = 4 ^ k * 4 := pow_succ 4 k
    have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
    rcases K_side hx with ⟨a1, -⟩ | ⟨a1, -⟩
    · left
      have h2 : sh x = 4 * x := by unfold sh; rw [if_pos (by linarith)]
      rw [h2] at h1 ⊢
      have h3 : 4 * (x + (v - sh^[k] (4 * x)) / 4 ^ (k + 1)) =
          4 * x + (v - sh^[k] (4 * x)) / 4 ^ k := by
        rw [hpow]; field_simp
      rw [h3]
      exact h1
    · right
      have h2 : sh x = 4 * x - 3 := by unfold sh; rw [if_neg (by linarith)]
      rw [h2] at h1 ⊢
      have h3 : 4 * (x + (v - sh^[k] (4 * x - 3)) / 4 ^ (k + 1)) - 3 =
          4 * x - 3 + (v - sh^[k] (4 * x - 3)) / 4 ^ k := by
        rw [hpow]; field_simp; ring
      rw [h3]
      exact h1

/-- A part of the stage near a point. -/
lemma vol_near {k m : ℕ} {x : ℝ} (hx : x ∈ K (k + m)) :
    volume {y | y ∈ K (k + m) ∧ |y - x| ≤ (1 / 4) ^ k} ≤ ENNReal.ofReal ((1 / 4) ^ k * (1 / 2) ^ m) := by
  have hsub : {y | y ∈ K (k + m) ∧ |y - x| ≤ (1 / 4) ^ k} ⊆
      (fun y : ℝ => 4 ^ k * y + (sh^[k] x - 4 ^ k * x)) ⁻¹' K m := by
    rintro y ⟨hy, hyx⟩
    obtain ⟨h1, h2⟩ := near hx hy hyx
    show 4 ^ k * y + (sh^[k] x - 4 ^ k * x) ∈ K m
    rw [show 4 ^ k * y + (sh^[k] x - 4 ^ k * x) = sh^[k] y by linear_combination -h1]
    exact h2
  refine (measure_mono hsub).trans ?_
  rw [vol_aff _ _ _ (by positivity), vol_K, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have h4 : ((4 : ℝ) ^ k)⁻¹ = (1 / 4) ^ k := by rw [one_div, inv_pow]
  rw [h4]

/-- The part of the stage with a given position at the stage `k`. -/
def cell (k m : ℕ) (x : ℝ) (A : Set ℝ) : Set ℝ :=
  (fun y : ℝ => 4 ^ k * y + (sh^[k] x - 4 ^ k * x)) ⁻¹' (K m ∩ A)

lemma cell_sub {k m : ℕ} {x : ℝ} (hx : x ∈ K (k + m)) (A : Set ℝ) : cell k m x A ⊆ K (k + m) := by
  intro y hy
  have h1 := paste hx hy.1
  have h2 : x + (4 ^ k * y + (sh^[k] x - 4 ^ k * x) - sh^[k] x) / 4 ^ k = y := by
    have : (4 : ℝ) ^ k ≠ 0 := by positivity
    field_simp
    ring
  rwa [h2] at h1

lemma vol_cell (k m : ℕ) (x : ℝ) (A : Set ℝ) :
    volume (cell k m x A) = ENNReal.ofReal ((1 / 4) ^ k) * volume (K m ∩ A) := by
  unfold cell
  rw [vol_aff _ _ _ (by positivity), one_div, inv_pow]

lemma vol_right (m : ℕ) : volume (K (m + 1) ∩ Ici (3 / 4)) = ENNReal.ofReal ((1 / 2) ^ m / 4) := by
  have h1 : K (m + 1) ∩ Ici (3 / 4) = (fun t : ℝ => 4 * t + (-3)) ⁻¹' K m := by
    ext t
    constructor
    · rintro ⟨h, h2⟩
      rcases K_side h with ⟨a1, -⟩ | ⟨-, a2⟩
      · have : (3 : ℝ) / 4 ≤ t := h2
        linarith
      · exact a2
    · intro h
      have h3 := (K_sub m h).1
      refine ⟨Or.inr h, ?_⟩
      show (3 : ℝ) / 4 ≤ t
      linarith
  rw [h1, vol_aff _ _ _ (by norm_num), vol_K, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

lemma iter_small {i : ℕ} : ∀ {t : ℝ}, 0 ≤ t → 4 ^ i * t < 2 → sh^[i] t = 4 ^ i * t := by
  induction i with
  | zero => intro t _ _; simp
  | succ i ih =>
    intro t ht h
    have h1 : (1 : ℝ) ≤ 4 ^ i := one_le_pow₀ (by norm_num)
    have h2 : t < 1 / 2 := by
      rw [pow_succ] at h
      nlinarith
    rw [Function.iterate_succ_apply]
    have h3 : sh t = 4 * t := by unfold sh; rw [if_pos h2]
    rw [h3, ih (by linarith) (by rw [pow_succ] at h; linarith), pow_succ]
    ring

end M1.Riesz

namespace M1.Riesz

open Set MeasureTheory Filter OMA.S_mo_484945

/-! Part 2: the estimate in the plane. -/

/-- The plane. -/
abbrev Sp : Type := Space 1

lemma vol_rect {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    volume {y : Sp | y 0 ∈ A ∧ y 1 ∈ B} = volume A * volume B := by
  have hmp := PiLp.volume_preserving_ofLp (Fin 2)
  have h1 : {y : Sp | y 0 ∈ A ∧ y 1 ∈ B} = (WithLp.ofLp) ⁻¹' (Set.pi univ ![A, B]) := by
    ext y
    constructor
    · intro h i _
      fin_cases i
      · exact h.1
      · exact h.2
    · intro h
      exact ⟨h 0 trivial, h 1 trivial⟩
  have hm : MeasurableSet (Set.pi univ ![A, B] : Set (Fin 2 → ℝ)) := by
    refine MeasurableSet.univ_pi fun i => ?_
    fin_cases i
    · exact hA
    · exact hB
  rw [h1, hmp.measure_preimage hm.nullMeasurableSet, volume_pi, Measure.pi_pi, Fin.prod_univ_two]
  rfl

lemma coord_cont (i : Fin 2) : Continuous fun y : Sp => y i := by fun_prop

/-- The stages in the plane. -/
def FF (n : ℕ) : Set Sp := {y | y 0 ∈ K n ∧ y 1 ∈ K n}

lemma FF_meas (n : ℕ) : MeasurableSet (FF n) :=
  ((K_meas n).preimage (coord_cont 0).measurable).inter
    ((K_meas n).preimage (coord_cont 1).measurable)

lemma vol_FF (n : ℕ) : volume (FF n) = ENNReal.ofReal ((1 / 4) ^ n) := by
  unfold FF
  rw [vol_rect (K_meas n) (K_meas n), vol_K, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [← mul_pow]
  norm_num

/-- The normalized density of a stage. -/
noncomputable def hh (n : ℕ) : Sp → ℝ := (FF n).indicator fun _ => (4 : ℝ) ^ n

lemma hh_nonneg (n : ℕ) (y : Sp) : 0 ≤ hh n y :=
  indicator_nonneg (fun _ _ => by positivity) y

lemma hh_meas (n : ℕ) : Measurable (hh n) := measurable_const.indicator (FF_meas n)

lemma hh_int (n : ℕ) : Integrable (hh n) := by
  refine (integrable_indicator_iff (FF_meas n)).2 (integrableOn_const ?_)
  rw [vol_FF]
  exact ENNReal.ofReal_ne_top

lemma hh_integral (n : ℕ) : ∫ y, hh n y = 1 := by
  unfold hh
  rw [integral_indicator_const _ (FF_meas n), Measure.real, vol_FF,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, ← mul_pow]
  norm_num

lemma coord_le (z : Sp) (i : Fin 2) : |z i| ≤ ‖z‖ := by
  have := PiLp.norm_apply_le z i
  rwa [Real.norm_eq_abs] at this

lemma norm_le_add (z : Sp) : ‖z‖ ≤ |z 0| + |z 1| := by
  have h : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Fin.sum_univ_two _
  have h1 : 0 ≤ |z 0| + |z 1| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  refine abs_le_of_sq_le_sq' ?_ h1 |>.2
  rw [h]
  nlinarith [sq_abs (z 0), sq_abs (z 1), mul_nonneg (abs_nonneg (z 0)) (abs_nonneg (z 1))]

/-- The annulus. -/
def Ann (x : Sp) (r' r : ℝ) : Set Sp := {y | r' < ‖y - x‖ ∧ ‖y - x‖ ≤ r}

lemma Ann_meas (x : Sp) (r' r : ℝ) : MeasurableSet (Ann x r' r) :=
  (measurableSet_lt measurable_const (continuous_id.sub continuous_const).norm.measurable).inter
    (measurableSet_le (continuous_id.sub continuous_const).norm.measurable measurable_const)

lemma Ann_fin (x : Sp) (r' r : ℝ) : volume (Ann x r' r) ≠ ⊤ := by
  have h : Ann x r' r ⊆ Metric.closedBall x r := fun y hy => by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact hy.2
  exact ((measure_mono h).trans_lt measure_closedBall_lt_top).ne

/-- The kernel times a density. -/
noncomputable def gg (f : Sp → ℝ) (x y : Sp) : ℝ := f y * (y 0 - x 0) / ‖x - y‖ ^ 2

lemma gg_bound (f : Sp → ℝ) (x y : Sp) {r : ℝ} (hr : 0 < r) (h : r < ‖y - x‖) :
    ‖gg f x y‖ ≤ ‖f y‖ * r⁻¹ := by
  have hpos : 0 < ‖y - x‖ := hr.trans h
  unfold gg
  rw [norm_div, norm_mul, norm_pow, norm_norm, norm_sub_rev x y]
  have h1 : ‖y 0 - x 0‖ ≤ ‖y - x‖ := coord_le (y - x) 0
  have h2 : ‖f y‖ * ‖y 0 - x 0‖ / ‖y - x‖ ^ 2 ≤ ‖f y‖ * ‖y - x‖ / ‖y - x‖ ^ 2 := by
    gcongr
  have h3 : ‖f y‖ * ‖y - x‖ / ‖y - x‖ ^ 2 = ‖f y‖ * ‖y - x‖⁻¹ := by
    field_simp
  rw [h3] at h2
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact inv_anti₀ hr h.le

lemma gg_meas {f : Sp → ℝ} (hf : Measurable f) (x : Sp) : Measurable (gg f x) := by
  unfold gg
  have h1 : Measurable fun y : Sp => y 0 - x 0 :=
    ((coord_cont 0).sub continuous_const).measurable
  have h2 : Measurable fun y : Sp => ‖x - y‖ ^ 2 :=
    ((continuous_const.sub continuous_id).norm.pow 2).measurable
  exact (hf.mul h1).div h2

lemma gg_int {f : Sp → ℝ} (hf : Measurable f) (hi : Integrable f) (x : Sp) {r : ℝ} (hr : 0 < r)
    {S : Set Sp} (hSm : MeasurableSet S) (hS : ∀ y ∈ S, r < ‖y - x‖) : IntegrableOn (gg f x) S := by
  refine Integrable.mono' (hi.norm.mul_const r⁻¹).integrableOn
    (gg_meas hf x).aestronglyMeasurable ?_
  refine (ae_restrict_iff' hSm).2 (Eventually.of_forall fun y hy => ?_)
  exact gg_bound f x y hr (hS y hy)

lemma iter_mem {k m : ℕ} {x : ℝ} (hx : x ∈ K (k + m)) : sh^[k] x ∈ K m :=
  (near hx hx (by rw [sub_self, abs_zero]; positivity)).2

/-- The cells on the right hand side. -/
def RR (k m : ℕ) (x : Sp) (i : ℕ) : Set Sp :=
  {y | y 0 ∈ cell (k + i) (m - i) (x 0) (Ici (3 / 4)) ∧ y 1 ∈ cell (k + i) (m - i) (x 1) univ}

/-- The part of the stage near the point. -/
def NN (k m : ℕ) (x : Sp) : Set Sp :=
  {y | y 0 ∈ {t | t ∈ K (k + m) ∧ |t - x 0| ≤ (1 / 4) ^ k} ∧
    y 1 ∈ {t | t ∈ K (k + m) ∧ |t - x 1| ≤ (1 / 4) ^ k}}

lemma near_meas (n k : ℕ) (a : ℝ) : MeasurableSet {t : ℝ | t ∈ K n ∧ |t - a| ≤ (1 / 4) ^ k} :=
  (K_meas n).inter (measurableSet_le (continuous_id.sub continuous_const).abs.measurable
    measurable_const)

lemma cell_meas (k m : ℕ) (x : ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    MeasurableSet (cell k m x A) :=
  ((K_meas m).inter hA).preimage (by fun_prop)

lemma RR_meas (k m : ℕ) (x : Sp) (i : ℕ) : MeasurableSet (RR k m x i) :=
  ((cell_meas _ _ _ measurableSet_Ici).preimage (coord_cont 0).measurable).inter
    ((cell_meas _ _ _ MeasurableSet.univ).preimage (coord_cont 1).measurable)

lemma NN_meas (k m : ℕ) (x : Sp) : MeasurableSet (NN k m x) :=
  ((near_meas _ _ _).preimage (coord_cont 0).measurable).inter
    ((near_meas _ _ _).preimage (coord_cont 1).measurable)

lemma vol_RR {k m i : ℕ} (x : Sp) (hi : i < m) :
    volume.real (RR k m x i) = (1 / 4) ^ (2 * k + m + i) / 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = i + (j + 1) := ⟨m - i - 1, by omega⟩
  unfold RR
  rw [Measure.real, vol_rect (cell_meas _ _ _ measurableSet_Ici) (cell_meas _ _ _ MeasurableSet.univ),
    vol_cell, vol_cell, show i + (j + 1) - i = j + 1 by omega, vol_right, inter_univ, vol_K,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity)]
  have h2 : ((1 : ℝ) / 4) ^ j = (1 / 2) ^ j * (1 / 2) ^ j := by rw [← mul_pow]; norm_num
  have h3 : ((1 : ℝ) / 4) ^ (2 * k + (i + (j + 1)) + i) =
      (1 / 4) ^ (k + i) * (1 / 4) ^ (k + i) * ((1 / 4) ^ j * (1 / 4)) := by
    rw [← pow_succ, ← pow_add, ← pow_add]
    congr 1
    ring
  rw [h3, h2, pow_succ]
  ring

lemma vol_NN {k m : ℕ} {x : Sp} (hx0 : x 0 ∈ K (k + m)) (hx1 : x 1 ∈ K (k + m)) :
    volume.real (NN k m x) ≤ (1 / 4) ^ (2 * k + m) := by
  unfold NN
  rw [Measure.real, vol_rect (near_meas _ _ _) (near_meas _ _ _)]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  refine (mul_le_mul' (vol_near hx0) (vol_near hx1)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have h2 : ((1 : ℝ) / 4) ^ m = (1 / 2) ^ m * (1 / 2) ^ m := by rw [← mul_pow]; norm_num
  rw [pow_add, h2, two_mul, pow_add]
  ring

end M1.Riesz

namespace M1.Riesz

open Set MeasureTheory Filter OMA.S_mo_484945

/-! Part 3: the lower estimate in a good block. -/

lemma pow4 (j : ℕ) : ((1 : ℝ) / 4) ^ j * 4 ^ j = 1 := by
  rw [← mul_pow]; norm_num

lemma RR_est {k M m i : ℕ} (hM : 2 ≤ M) (hi1 : 1 ≤ i) (hiM : i < M) (hm : M ≤ m) {x : Sp}
    (hx0 : x 0 ∈ K (k + m)) (hx1 : x 1 ∈ K (k + m)) (hs : 0 ≤ sh^[k] (x 0))
    (hs' : sh^[k] (x 0) ≤ 3 * (1 / 4) ^ (2 * M)) {y : Sp} (hy : y ∈ RR k m x i) :
    (1 / 4) ^ (k + i) / 2 ≤ y 0 - x 0 ∧ y 0 - x 0 ≤ (1 / 4) ^ (k + i) ∧
    ‖y - x‖ ≤ 2 * (1 / 4) ^ (k + i) ∧ y ∈ FF (k + m) := by
  have hkm : k + m = k + i + (m - i) := by omega
  have hx0' := hx0
  have hx1' := hx1
  rw [hkm] at hx0' hx1'
  have p : (0 : ℝ) < (1 / 4) ^ (k + i) := by positivity
  have e := pow4 (k + i)
  -- the first coordinate
  have hsi : sh^[k + i] (x 0) = 4 ^ i * sh^[k] (x 0) := by
    rw [add_comm k i, Function.iterate_add_apply]
    refine iter_small hs ?_
    have h1 : (4 : ℝ) ^ i * sh^[k] (x 0) ≤ 4 ^ i * (3 * (1 / 4) ^ (2 * M)) :=
      mul_le_mul_of_nonneg_left hs' (by positivity)
    have h2 : (4 : ℝ) ^ i * (3 * (1 / 4) ^ (2 * M)) ≤ 3 / 16 := by
      obtain ⟨d, rfl⟩ : ∃ d, M = i + d := ⟨M - i, by omega⟩
      have h3 : (4 : ℝ) ^ i * (3 * (1 / 4) ^ (2 * (i + d))) = 3 * (1 / 4) ^ (i + 2 * d) := by
        have := pow4 i
        rw [show 2 * (i + d) = i + (i + 2 * d) by ring, pow_add]
        linear_combination 3 * (1 / 4) ^ (i + 2 * d) * this
      rw [h3]
      have h4 : ((1 : ℝ) / 4) ^ (i + 2 * d) ≤ (1 / 4) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith
    linarith
  have hsb : 4 ^ i * sh^[k] (x 0) ≤ 1 / 4 := by
    have h1 : (4 : ℝ) ^ i * sh^[k] (x 0) ≤ 4 ^ i * (3 * (1 / 4) ^ (2 * M)) :=
      mul_le_mul_of_nonneg_left hs' (by positivity)
    obtain ⟨d, rfl⟩ : ∃ d, M = i + d := ⟨M - i, by omega⟩
    have h3 : (4 : ℝ) ^ i * (3 * (1 / 4) ^ (2 * (i + d))) = 3 * (1 / 4) ^ (i + 2 * d) := by
      have := pow4 i
      rw [show 2 * (i + d) = i + (i + 2 * d) by ring, pow_add]
      linear_combination 3 * (1 / 4) ^ (i + 2 * d) * this
    have h4 : ((1 : ℝ) / 4) ^ (i + 2 * d) ≤ (1 / 4) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  have hv := hy.1
  have hv1 : (3 : ℝ) / 4 ≤ 4 ^ (k + i) * y 0 + (sh^[k + i] (x 0) - 4 ^ (k + i) * x 0) := hv.2
  have hv2 := (K_sub _ hv.1).2
  rw [hsi] at hv1 hv2
  have hs4 : 0 ≤ 4 ^ i * sh^[k] (x 0) := by positivity
  have q1 : (1 : ℝ) / 2 ≤ 4 ^ (k + i) * (y 0 - x 0) := by
    rw [mul_sub]; linarith
  have q2 : 4 ^ (k + i) * (y 0 - x 0) ≤ 1 := by
    have : 4 ^ (k + i) * y 0 + (4 ^ i * sh^[k] (x 0) - 4 ^ (k + i) * x 0) ≤ 1 := hv2
    rw [mul_sub]; linarith
  have r1 : (1 / 4) ^ (k + i) / 2 ≤ y 0 - x 0 := by
    have := mul_le_mul_of_nonneg_left q1 p.le
    rw [← mul_assoc, e, one_mul] at this
    linarith
  have r2 : y 0 - x 0 ≤ (1 / 4) ^ (k + i) := by
    have := mul_le_mul_of_nonneg_left q2 p.le
    rw [← mul_assoc, e, one_mul, mul_one] at this
    exact this
  -- the second coordinate
  have hw := K_sub _ hy.2.1
  have hw1 : 0 ≤ 4 ^ (k + i) * y 1 + (sh^[k + i] (x 1) - 4 ^ (k + i) * x 1) := hw.1
  have hw2 : 4 ^ (k + i) * y 1 + (sh^[k + i] (x 1) - 4 ^ (k + i) * x 1) ≤ 1 := hw.2
  have hz := K_sub _ (iter_mem hx1')
  have r3 : |y 1 - x 1| ≤ (1 / 4) ^ (k + i) := by
    have h1 : |4 ^ (k + i) * (y 1 - x 1)| ≤ 1 := by
      rw [abs_le, mul_sub]
      constructor <;> linarith [hz.1, hz.2]
    rw [abs_mul, abs_of_pos (by positivity)] at h1
    have := mul_le_mul_of_nonneg_left h1 p.le
    rw [← mul_assoc, e, one_mul, mul_one] at this
    exact this
  refine ⟨r1, r2, ?_, ?_, ?_⟩
  · refine (norm_le_add (y - x)).trans ?_
    have h1 : |(y - x) 0| ≤ (1 / 4) ^ (k + i) := by
      show |y 0 - x 0| ≤ _
      rw [abs_of_nonneg (by linarith)]
      exact r2
    have h2 : |(y - x) 1| ≤ (1 / 4) ^ (k + i) := r3
    linarith
  · rw [hkm]; exact cell_sub hx0' _ hy.1
  · rw [hkm]; exact cell_sub hx1' _ hy.2

lemma RR_ann {k M m i : ℕ} (hM : 2 ≤ M) (hi1 : 1 ≤ i) (hiM : i < M) (hm : M ≤ m) {x : Sp}
    (hx0 : x 0 ∈ K (k + m)) (hx1 : x 1 ∈ K (k + m)) (hs : 0 ≤ sh^[k] (x 0))
    (hs' : sh^[k] (x 0) ≤ 3 * (1 / 4) ^ (2 * M)) :
    RR k m x i ⊆ Ann x ((1 / 4) ^ (k + M)) ((1 / 4) ^ k) := by
  intro y hy
  obtain ⟨h1, h2, h3, -⟩ := RR_est hM hi1 hiM hm hx0 hx1 hs hs' hy
  constructor
  · have h4 := coord_le (y - x) 0
    have h5 : |(y - x) 0| = y 0 - x 0 := by
      show |y 0 - x 0| = _
      have : (0 : ℝ) < (1 / 4) ^ (k + i) := by positivity
      rw [abs_of_nonneg (by linarith)]
    rw [h5] at h4
    have h6 : ((1 : ℝ) / 4) ^ (k + M) ≤ (1 / 4) ^ (k + i) / 4 := by
      have : ((1 : ℝ) / 4) ^ (k + M) ≤ (1 / 4) ^ (k + i + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      rw [pow_succ] at this
      linarith
    have : (0 : ℝ) < (1 / 4) ^ (k + i) := by positivity
    linarith
  · have h6 : ((1 : ℝ) / 4) ^ (k + i) ≤ (1 / 4) ^ k / 4 := by
      have : ((1 : ℝ) / 4) ^ (k + i) ≤ (1 / 4) ^ (k + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      rw [pow_succ] at this
      linarith
    have : (0 : ℝ) < (1 / 4) ^ k := by positivity
    linarith

lemma pointwise {k M m : ℕ} (hM : 2 ≤ M) (hm : M ≤ m) {x : Sp}
    (hx0 : x 0 ∈ K (k + m)) (hx1 : x 1 ∈ K (k + m)) (hs : 0 ≤ sh^[k] (x 0))
    (hs' : sh^[k] (x 0) ≤ 3 * (1 / 4) ^ (2 * M)) {y : Sp}
    (hy : y ∈ Ann x ((1 / 4) ^ (k + M)) ((1 / 4) ^ k)) :
    (∑ i ∈ Finset.Ico 1 M, (RR k m x i).indicator (fun _ => (4 : ℝ) ^ (k + m) * 4 ^ (k + i) / 8) y) -
      (NN k m x).indicator (fun _ => 3 * (4 : ℝ) ^ (k + m) * 4 ^ k) y ≤ gg (hh (k + m)) x y := by
  have hpos : 0 < ‖y - x‖ := lt_trans (by positivity) hy.1
  by_cases hF : y ∈ FF (k + m)
  · have hN : y ∈ NN k m x := by
      refine ⟨⟨hF.1, ?_⟩, ⟨hF.2, ?_⟩⟩
      · exact (coord_le (y - x) 0).trans hy.2
      · exact (coord_le (y - x) 1).trans hy.2
    rw [indicator_of_mem hN]
    have hg : gg (hh (k + m)) x y = 4 ^ (k + m) * (y 0 - x 0) / ‖y - x‖ ^ 2 := by
      unfold gg hh
      rw [indicator_of_mem hF, norm_sub_rev]
    rw [hg]
    by_cases hex : ∃ i ∈ Finset.Ico 1 M, y ∈ RR k m x i
    · obtain ⟨i, hi, hyi⟩ := hex
      rw [Finset.mem_Ico] at hi
      obtain ⟨h1, h2, h3, -⟩ := RR_est hM hi.1 hi.2 hm hx0 hx1 hs hs' hyi
      have hsum : ∑ i ∈ Finset.Ico 1 M,
          (RR k m x i).indicator (fun _ => (4 : ℝ) ^ (k + m) * 4 ^ (k + i) / 8) y =
          4 ^ (k + m) * 4 ^ (k + i) / 8 := by
        rw [Finset.sum_eq_single i]
        · rw [indicator_of_mem hyi]
        · intro j hj hji
          rw [Finset.mem_Ico] at hj
          refine indicator_of_notMem (fun hyj => ?_) _
          obtain ⟨g1, g2, -, -⟩ := RR_est hM hj.1 hj.2 hm hx0 hx1 hs hs' hyj
          have aux : ∀ u v : ℕ, u < v → (1 / 4 : ℝ) ^ (k + u) / 2 ≤ y 0 - x 0 →
              y 0 - x 0 ≤ (1 / 4) ^ (k + v) → False := by
            intro u v huv a1 a2
            have : ((1 : ℝ) / 4) ^ (k + v) ≤ (1 / 4) ^ (k + u + 1) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            rw [pow_succ] at this
            have : (0 : ℝ) < (1 / 4) ^ (k + u) := by positivity
            linarith
          rcases lt_or_gt_of_ne hji with h | h
          · exact aux j i h g1 h2
          · exact aux i j h h1 g2
        · intro hni
          exact absurd (Finset.mem_Ico.2 hi) hni
      rw [hsum]
      have hneg : 0 ≤ 3 * (4 : ℝ) ^ (k + m) * 4 ^ k := by positivity
      refine (sub_le_self _ hneg).trans ?_
      rw [le_div_iff₀ (by positivity)]
      have e := pow4 (k + i)
      have p : (0 : ℝ) < (1 / 4) ^ (k + i) := by positivity
      have h4 : ‖y - x‖ ^ 2 ≤ 4 * ((1 / 4) ^ (k + i) * (1 / 4) ^ (k + i)) := by
        nlinarith
      have h5 : (4 : ℝ) ^ (k + m) * 4 ^ (k + i) / 8 * ‖y - x‖ ^ 2 ≤
          4 ^ (k + m) * 4 ^ (k + i) / 8 * (4 * ((1 / 4) ^ (k + i) * (1 / 4) ^ (k + i))) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      have h6 : (4 : ℝ) ^ (k + m) * 4 ^ (k + i) / 8 * (4 * ((1 / 4) ^ (k + i) * (1 / 4) ^ (k + i))) =
          4 ^ (k + m) * ((1 / 4) ^ (k + i) / 2) := by
        linear_combination (4 : ℝ) ^ (k + m) * (1 / 4) ^ (k + i) / 2 * e
      rw [h6] at h5
      exact h5.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    · have hsum : ∑ i ∈ Finset.Ico 1 M,
          (RR k m x i).indicator (fun _ => (4 : ℝ) ^ (k + m) * 4 ^ (k + i) / 8) y = 0 := by
        refine Finset.sum_eq_zero fun i hi => indicator_of_notMem (fun h => hex ⟨i, hi, h⟩) _
      rw [hsum, zero_sub, neg_le_iff_add_nonneg, ← sub_nonneg, sub_zero]
      have hq : -(3 * (1 / 4) ^ (2 * M) * (1 / 4) ^ k) ≤ y 0 - x 0 := by
        have hn := near hx0 hF.1 hN.1.2
        have hz := (K_sub _ hn.2).1
        have e := pow4 k
        have p : (0 : ℝ) < (1 / 4) ^ k := by positivity
        have h1 : -(3 * (1 / 4) ^ (2 * M)) ≤ 4 ^ k * (y 0 - x 0) := by linarith [hn.1]
        have := mul_le_mul_of_nonneg_left h1 p.le
        rw [← mul_assoc, e, one_mul] at this
        linarith
      rw [add_comm]
      have hr : ((1 : ℝ) / 4) ^ (k + M) * (1 / 4) ^ (k + M) ≤ ‖y - x‖ ^ 2 := by
        have := hy.1
        have p : (0 : ℝ) < (1 / 4) ^ (k + M) := by positivity
        nlinarith
      have key : -(3 * (4 : ℝ) ^ (k + m) * 4 ^ k) ≤ 4 ^ (k + m) * (y 0 - x 0) / ‖y - x‖ ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have h1 : 3 * (4 : ℝ) ^ k * (((1 : ℝ) / 4) ^ (k + M) * (1 / 4) ^ (k + M)) ≤
            3 * (4 : ℝ) ^ k * ‖y - x‖ ^ 2 := mul_le_mul_of_nonneg_left hr (by positivity)
        have h2 : 3 * (4 : ℝ) ^ k * (((1 : ℝ) / 4) ^ (k + M) * (1 / 4) ^ (k + M)) =
            3 * (1 / 4) ^ (2 * M) * (1 / 4) ^ k := by
          have e := pow4 k
          rw [pow_add, show 2 * M = M + M by ring, pow_add]
          linear_combination 3 * ((1 : ℝ) / 4) ^ k * (1 / 4) ^ M * (1 / 4) ^ M * e
        rw [h2] at h1
        have h3 : -(3 * (4 : ℝ) ^ k * ‖y - x‖ ^ 2) ≤ y 0 - x 0 := by linarith
        have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 4 ^ (k + m))
        linarith
      linarith
  · have h1 : (NN k m x).indicator (fun _ => 3 * (4 : ℝ) ^ (k + m) * 4 ^ k) y = 0 :=
      indicator_of_notMem (fun h => hF ⟨h.1.1, h.2.1⟩) _
    have h2 : ∑ i ∈ Finset.Ico 1 M,
        (RR k m x i).indicator (fun _ => (4 : ℝ) ^ (k + m) * 4 ^ (k + i) / 8) y = 0 := by
      refine Finset.sum_eq_zero fun i hi => indicator_of_notMem (fun h => ?_) _
      rw [Finset.mem_Ico] at hi
      exact hF (RR_est hM hi.1 hi.2 hm hx0 hx1 hs hs' h).2.2.2
    have h3 : gg (hh (k + m)) x y = 0 := by
      unfold gg hh
      rw [indicator_of_notMem hF, zero_mul, zero_div]
    rw [h1, h2, h3, sub_zero]

theorem LB {k M m : ℕ} (hM : 2 ≤ M) (hm : M ≤ m) {x : Sp}
    (hx0 : x 0 ∈ K (k + m)) (hx1 : x 1 ∈ K (k + m)) (hs : 0 ≤ sh^[k] (x 0))
    (hs' : sh^[k] (x 0) ≤ 3 * (1 / 4) ^ (2 * M)) :
    ((M : ℝ) - 1) / 16 - 3 ≤ ∫ y in Ann x ((1 / 4) ^ (k + M)) ((1 / 4) ^ k), gg (hh (k + m)) x y := by
  set A := Ann x ((1 / 4) ^ (k + M)) ((1 / 4) ^ k) with hA
  have hAm : MeasurableSet A := Ann_meas _ _ _
  have hfin : volume A ≠ ⊤ := Ann_fin _ _ _
  have : IsFiniteMeasure (volume.restrict A) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hfin.lt_top⟩
  have i1 : ∀ i ∈ Finset.Ico 1 M, Integrable
      ((RR k m x i).indicator (fun _ => (4 : ℝ) ^ (k + m) * 4 ^ (k + i) / 8)) (volume.restrict A) :=
    fun i _ => (integrable_const _).indicator (RR_meas k m x i)
  have i2 : Integrable ((NN k m x).indicator (fun _ => 3 * (4 : ℝ) ^ (k + m) * 4 ^ k))
      (volume.restrict A) := (integrable_const _).indicator (NN_meas k m x)
  have i3 : IntegrableOn (gg (hh (k + m)) x) A :=
    gg_int (hh_meas _) (hh_int _) x (by positivity) hAm fun y hy => hy.1
  have hmono := setIntegral_mono_on (μ := volume) (s := A)
    (f := fun y => (∑ i ∈ Finset.Ico 1 M,
      (RR k m x i).indicator (fun _ => (4 : ℝ) ^ (k + m) * 4 ^ (k + i) / 8) y) -
      (NN k m x).indicator (fun _ => 3 * (4 : ℝ) ^ (k + m) * 4 ^ k) y)
    (g := gg (hh (k + m)) x) ((integrable_finsetSum _ i1).sub i2) i3 hAm
    (fun y hy => pointwise hM hm hx0 hx1 hs hs' hy)
  refine le_trans ?_ hmono
  rw [integral_sub (integrable_finsetSum _ i1) i2, integral_finsetSum _ i1,
    integral_indicator_const _ (NN_meas k m x)]
  have h1 : ∀ i ∈ Finset.Ico 1 M, ∫ y in A,
      (RR k m x i).indicator (fun _ => (4 : ℝ) ^ (k + m) * 4 ^ (k + i) / 8) y = 1 / 16 := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    rw [integral_indicator_const _ (RR_meas k m x i), measureReal_restrict_apply (RR_meas k m x i),
      inter_eq_left.2 (RR_ann hM hi.1 hi.2 hm hx0 hx1 hs hs'), vol_RR x (by omega), smul_eq_mul]
    have e1 := pow4 (k + m)
    have e2 := pow4 (k + i)
    rw [show 2 * k + m + i = (k + m) + (k + i) by ring, pow_add _ (k + m)]
    linear_combination ((1 : ℝ) / 4) ^ (k + i) * 4 ^ (k + i) / 16 * e1 + (1 / 16 : ℝ) * e2
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, smul_eq_mul]
  have h2 : (volume.restrict A).real (NN k m x) ≤ (1 / 4) ^ (2 * k + m) := by
    rw [measureReal_restrict_apply (NN_meas k m x)]
    refine (measureReal_mono inter_subset_left ?_).trans (vol_NN hx0 hx1)
    have h3 : volume (NN k m x) ≤ volume {t : ℝ | t ∈ K (k + m) ∧ |t - x 0| ≤ (1 / 4) ^ k} *
        volume {t : ℝ | t ∈ K (k + m) ∧ |t - x 1| ≤ (1 / 4) ^ k} :=
      (vol_rect (near_meas _ _ _) (near_meas _ _ _)).le
    refine (h3.trans (mul_le_mul' (vol_near hx0) (vol_near hx1))).trans_lt ?_ |>.ne
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have h4 : (volume.restrict A).real (NN k m x) * (3 * (4 : ℝ) ^ (k + m) * 4 ^ k) ≤ 3 := by
    have h5 := mul_le_mul_of_nonneg_right h2
      (by positivity : (0 : ℝ) ≤ 3 * (4 : ℝ) ^ (k + m) * 4 ^ k)
    refine h5.trans (le_of_eq ?_)
    have e1 := pow4 (k + m)
    have e2 := pow4 k
    rw [show 2 * k + m = (k + m) + k by ring, pow_add _ (k + m)]
    linear_combination 3 * ((1 : ℝ) / 4) ^ k * 4 ^ k * e1 + 3 * e2
  have h6 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  rw [h6]
  linarith

/-- The trivial upper bound. -/
theorem UB {f : Sp → ℝ} (hf : Measurable f) (hi : Integrable f) (hf0 : ∀ y, 0 ≤ f y) (x : Sp) {c r : ℝ}
    (hr : 0 < r) {S : Set Sp} (hSm : MeasurableSet S) (hS : ∀ y ∈ S, r < ‖y - x‖)
    (hfin : volume S ≠ ⊤) (hc : ∀ y, f y ≤ c) (hc0 : 0 ≤ c) (hv : c * r⁻¹ * volume.real S ≤ 1) :
    -1 ≤ ∫ y in S, gg f x y := by
  have h1 : ∀ y ∈ S, -(c * r⁻¹) ≤ gg f x y := by
    intro y hy
    have h2 := gg_bound f x y hr (hS y hy)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hf0 y)] at h2
    have h3 := (abs_le.1 (h2.trans (mul_le_mul_of_nonneg_right (hc y) (inv_nonneg.2 hr.le)))).1
    exact h3
  have h2 := setIntegral_mono_on (μ := volume) (s := S) (f := fun _ => -(c * r⁻¹)) (g := gg f x)
    (integrableOn_const hfin) (gg_int hf hi x hr hSm hS) hSm h1
  rw [setIntegral_const, smul_eq_mul] at h2
  linarith

end M1.Riesz

namespace M1.Riesz

open Set MeasureTheory Filter OMA.S_mo_484945

/-! Part 4: the points of the Cantor set. -/

/-- The shift of the digits in base 4. -/
noncomputable def Sh (θ : ℝ) : ℝ := Int.fract (4 * θ)

lemma Sh_mem (θ : ℝ) : Sh θ ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

lemma Sh_iter_mem {θ : ℝ} (h : θ ∈ Ico (0 : ℝ) 1) (k : ℕ) : Sh^[k] θ ∈ Ico (0 : ℝ) 1 := by
  cases k with
  | zero => exact h
  | succ k => rw [Function.iterate_succ_apply']; exact Sh_mem _

lemma fract_mul_fract (N : ℕ) (t : ℝ) : Int.fract (N * Int.fract t) = Int.fract (N * t) := by
  have h : (N : ℝ) * t = N * Int.fract t + ((N * ⌊t⌋ : ℤ) : ℝ) := by
    push_cast
    have := Int.fract_add_floor t
    linear_combination -(N : ℝ) * this
  rw [h, Int.fract_add_intCast]

lemma Sh_iter {θ : ℝ} (h : θ ∈ Ico (0 : ℝ) 1) (k : ℕ) : Sh^[k] θ = Int.fract (4 ^ k * θ) := by
  induction k with
  | zero =>
    rw [Function.iterate_zero_apply, pow_zero, one_mul]
    exact (Int.fract_eq_self.2 ⟨h.1, h.2⟩).symm
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Sh]
    have := fract_mul_fract 4 (4 ^ k * θ)
    push_cast at this
    rw [this, pow_succ]
    congr 1
    ring

/-- A series in base 4 whose digits are 0 and 3. -/
noncomputable def ser (d : ℝ → ℝ) (θ : ℝ) : ℝ := ∑' i : ℕ, 3 * d (Sh^[i] θ) / 4 ^ (i + 1)

lemma geo : HasSum (fun i : ℕ => (3 : ℝ) / 4 ^ (i + 1)) 1 := by
  have h := (hasSum_geometric_of_lt_one (r := (1 : ℝ) / 4) (by norm_num) (by norm_num)).mul_left (3 / 4)
  have h1 : (fun i : ℕ => (3 : ℝ) / 4 ^ (i + 1)) = fun i : ℕ => 3 / 4 * (1 / 4 : ℝ) ^ i := by
    funext i
    rw [pow_succ, one_div_pow]
    field_simp
  have h2 : (3 / 4 : ℝ) * (1 - 1 / 4)⁻¹ = 1 := by norm_num
  rw [h2] at h
  rw [h1]
  exact h

lemma ser_summable {d : ℝ → ℝ} (h0 : ∀ t, 0 ≤ d t) (h1 : ∀ t, d t ≤ 1) (θ : ℝ) :
    Summable fun i : ℕ => 3 * d (Sh^[i] θ) / 4 ^ (i + 1) := by
  refine Summable.of_nonneg_of_le (fun i => by have := h0 (Sh^[i] θ); positivity) (fun i => ?_)
    geo.summable
  have := h1 (Sh^[i] θ)
  have := h0 (Sh^[i] θ)
  gcongr
  linarith

lemma ser_mem {d : ℝ → ℝ} (h0 : ∀ t, 0 ≤ d t) (h1 : ∀ t, d t ≤ 1) (θ : ℝ) :
    ser d θ ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact tsum_nonneg fun i => by have := h0 (Sh^[i] θ); positivity
  · have h2 := (ser_summable h0 h1 θ).tsum_le_tsum (g := fun i : ℕ => (3 : ℝ) / 4 ^ (i + 1))
      (fun i => by
        have := h1 (Sh^[i] θ)
        have := h0 (Sh^[i] θ)
        gcongr
        linarith) geo.summable
    rw [geo.tsum_eq] at h2
    exact h2

lemma ser_shift {d : ℝ → ℝ} (h0 : ∀ t, 0 ≤ d t) (h1 : ∀ t, d t ≤ 1) (θ : ℝ) :
    4 * ser d θ = 3 * d θ + ser d (Sh θ) := by
  have h := (ser_summable h0 h1 θ).tsum_eq_zero_add
  unfold ser
  rw [h, mul_add, ← tsum_mul_left]
  congr 1
  · simp; ring
  · refine tsum_congr fun i => ?_
    rw [Function.iterate_succ_apply, pow_succ (4 : ℝ) (i + 1)]
    field_simp

lemma ser_K {d : ℝ → ℝ} (h0 : ∀ t, d t = 0 ∨ d t = 1) (n : ℕ) : ∀ θ, ser d θ ∈ K n := by
  have a0 : ∀ t, 0 ≤ d t := fun t => by rcases h0 t with h | h <;> rw [h] <;> norm_num
  have a1 : ∀ t, d t ≤ 1 := fun t => by rcases h0 t with h | h <;> rw [h] <;> norm_num
  induction n with
  | zero => exact fun θ => ser_mem a0 a1 θ
  | succ n ih =>
    intro θ
    have h := ser_shift a0 a1 θ
    rcases h0 θ with h2 | h2
    · left
      rw [h, h2, mul_zero, zero_add]
      exact ih _
    · right
      rw [h, h2, mul_one, add_sub_cancel_left]
      exact ih _

lemma ser_sh {d : ℝ → ℝ} (h0 : ∀ t, d t = 0 ∨ d t = 1) (θ : ℝ) : sh (ser d θ) = ser d (Sh θ) := by
  have a0 : ∀ t, 0 ≤ d t := fun t => by rcases h0 t with h | h <;> rw [h] <;> norm_num
  have a1 : ∀ t, d t ≤ 1 := fun t => by rcases h0 t with h | h <;> rw [h] <;> norm_num
  have h := ser_shift a0 a1 θ
  have h3 := ser_mem a0 a1 (Sh θ)
  unfold sh
  rcases h0 θ with h2 | h2
  · rw [h2] at h
    rw [if_pos (by linarith [h3.2])]
    linarith
  · rw [h2] at h
    rw [if_neg (by linarith [h3.1])]
    linarith

lemma ser_iter {d : ℝ → ℝ} (h0 : ∀ t, d t = 0 ∨ d t = 1) (k : ℕ) :
    ∀ θ, sh^[k] (ser d θ) = ser d (Sh^[k] θ) := by
  induction k with
  | zero => exact fun θ => rfl
  | succ k ih =>
    intro θ
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ser_sh h0, ih]

/-- The first bit of a digit. -/
noncomputable def d0 (θ : ℝ) : ℝ := ((⌊4 * θ⌋ % 2 : ℤ) : ℝ)

/-- The second bit of a digit. -/
noncomputable def d1 (θ : ℝ) : ℝ := ((⌊4 * θ⌋ / 2 % 2 : ℤ) : ℝ)

lemma d0_val (θ : ℝ) : d0 θ = 0 ∨ d0 θ = 1 := by
  unfold d0
  rcases Int.emod_two_eq_zero_or_one ⌊4 * θ⌋ with h | h <;> rw [h]
  · left; norm_num
  · right; norm_num

lemma d1_val (θ : ℝ) : d1 θ = 0 ∨ d1 θ = 1 := by
  unfold d1
  rcases Int.emod_two_eq_zero_or_one (⌊4 * θ⌋ / 2) with h | h <;> rw [h]
  · left; norm_num
  · right; norm_num

lemma d_sum {θ : ℝ} (h : θ ∈ Ico (0 : ℝ) 1) : d0 θ + 2 * d1 θ = 4 * θ - Sh θ := by
  have h1 : 0 ≤ ⌊4 * θ⌋ := Int.floor_nonneg.2 (by linarith [h.1])
  have h2 : ⌊4 * θ⌋ < 4 := Int.floor_lt.2 (by push_cast; linarith [h.2])
  have h3 : ⌊4 * θ⌋ % 2 + 2 * (⌊4 * θ⌋ / 2 % 2) = ⌊4 * θ⌋ := by omega
  have h4 : (4 : ℝ) * θ - Sh θ = (⌊4 * θ⌋ : ℝ) := by
    unfold Sh
    linarith [Int.fract_add_floor (4 * θ)]
  rw [h4]
  unfold d0 d1
  exact_mod_cast h3

lemma ser_total {θ : ℝ} (h : θ ∈ Ico (0 : ℝ) 1) : ser d0 θ + 2 * ser d1 θ = 3 * θ := by
  have a0 : ∀ t, 0 ≤ d0 t := fun t => by rcases d0_val t with h | h <;> rw [h] <;> norm_num
  have a1 : ∀ t, d0 t ≤ 1 := fun t => by rcases d0_val t with h | h <;> rw [h] <;> norm_num
  have b0 : ∀ t, 0 ≤ d1 t := fun t => by rcases d1_val t with h | h <;> rw [h] <;> norm_num
  have b1 : ∀ t, d1 t ≤ 1 := fun t => by rcases d1_val t with h | h <;> rw [h] <;> norm_num
  -- the difference is multiplied by 4 under the shift
  have hit : ∀ k : ℕ, (ser d0 (Sh^[k] θ) + 2 * ser d1 (Sh^[k] θ) - 3 * Sh^[k] θ) =
      4 ^ k * (ser d0 θ + 2 * ser d1 θ - 3 * θ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hm := Sh_iter_mem h k
      have e0 := ser_shift a0 a1 (Sh^[k] θ)
      have e1 := ser_shift b0 b1 (Sh^[k] θ)
      have e2 := d_sum hm
      rw [Function.iterate_succ_apply', pow_succ]
      linear_combination 4 * ih - e0 - 2 * e1 - 3 * e2
  have hb : ∀ k : ℕ, 4 ^ k * |ser d0 θ + 2 * ser d1 θ - 3 * θ| ≤ 6 := by
    intro k
    rw [← abs_of_pos (by positivity : (0 : ℝ) < 4 ^ k), ← abs_mul, ← hit k, abs_le]
    have m0 := ser_mem a0 a1 (Sh^[k] θ)
    have m1 := ser_mem b0 b1 (Sh^[k] θ)
    have m2 := Sh_iter_mem h k
    constructor <;> linarith [m0.1, m0.2, m1.1, m1.2, m2.1, m2.2]
  by_contra hne
  have hpos : 0 < |ser d0 θ + 2 * ser d1 θ - 3 * θ| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (6 / |ser d0 θ + 2 * ser d1 θ - 3 * θ|)
    (by norm_num : (1 : ℝ) < 4)
  rw [div_lt_iff₀ hpos] at hk
  linarith [hb k]

/-! Part 5: the measure of the exceptional angles. -/

lemma fract_vol {N : ℕ} (hN : 0 < N) (B : Set ℝ) (T : Finset ℕ)
    {U : Set ℝ} (hU : ∀ t ∈ U, 0 ≤ t ∧ (⌊(N : ℝ) * t⌋₊ ∈ T) ∧ Int.fract ((N : ℝ) * t) ∈ B) :
    volume U ≤ ENNReal.ofReal ((T.card : ℝ) / N) * volume (B ∩ Ico 0 1) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hsub : U ⊆ ⋃ m ∈ T, (fun t : ℝ => (N : ℝ) * t + (-(m : ℝ))) ⁻¹' (B ∩ Ico 0 1) := by
    intro t ht
    obtain ⟨h0, h1, h2⟩ := hU t ht
    refine mem_iUnion₂.2 ⟨⌊(N : ℝ) * t⌋₊, h1, ?_⟩
    have h3 : (N : ℝ) * t + (-((⌊(N : ℝ) * t⌋₊ : ℕ) : ℝ)) = Int.fract ((N : ℝ) * t) := by
      have h4 : 0 ≤ (N : ℝ) * t := by positivity
      rw [natCast_floor_eq_intCast_floor h4]
      unfold Int.fract
      ring
    show (N : ℝ) * t + (-((⌊(N : ℝ) * t⌋₊ : ℕ) : ℝ)) ∈ B ∩ Ico 0 1
    rw [h3]
    exact ⟨h2, Int.fract_nonneg _, Int.fract_lt_one _⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have hc : ∀ m ∈ T, volume ((fun t : ℝ => (N : ℝ) * t + (-((m : ℕ) : ℝ))) ⁻¹' (B ∩ Ico 0 1)) =
      ENNReal.ofReal ((N : ℝ)⁻¹) * volume (B ∩ Ico 0 1) :=
    fun m _ => vol_aff (B ∩ Ico 0 1) (N : ℝ) (-((m : ℕ) : ℝ)) hN'
  rw [Finset.sum_congr rfl hc, Finset.sum_const,
    nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    div_eq_mul_inv]

/-- The numbers without a run in the first `q` blocks of length `L`. -/
def Av (L : ℕ) : ℕ → Set ℝ
  | 0 => Ico 0 1
  | q + 1 => {t | t ∈ Ico (0 : ℝ) 1 ∧ (1 / 4) ^ L ≤ t ∧ Int.fract (((4 ^ L : ℕ) : ℝ) * t) ∈ Av L q}

lemma Av_vol (L q : ℕ) : volume (Av L q) ≤ ENNReal.ofReal ((1 - (1 / 4) ^ L) ^ q) := by
  have hle : (1 / 4 : ℝ) ^ L ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  induction q with
  | zero =>
    show volume (Ico (0 : ℝ) 1) ≤ _
    rw [Real.volume_Ico, pow_zero, sub_zero]
  | succ q ih =>
    have hpos : 0 < 4 ^ L := by positivity
    have e := pow4 L
    have h := fract_vol (N := 4 ^ L) hpos (Av L q) (Finset.Ico 1 (4 ^ L)) (U := Av L (q + 1)) (by
      intro t ht
      refine ⟨ht.1.1, ?_, ht.2.2⟩
      rw [Finset.mem_Ico]
      have h4 : (0 : ℝ) < 4 ^ L := by positivity
      constructor
      · rw [Nat.le_floor_iff (by have := ht.1.1; positivity)]
        push_cast
        have := mul_le_mul_of_nonneg_left ht.2.1 h4.le
        linarith
      · rw [Nat.floor_lt (by have := ht.1.1; positivity)]
        push_cast
        have := mul_lt_mul_of_pos_left ht.1.2 h4
        linarith)
    refine h.trans ?_
    have h2 : volume (Av L q ∩ Ico 0 1) ≤ ENNReal.ofReal ((1 - (1 / 4) ^ L) ^ q) :=
      (measure_mono inter_subset_left).trans ih
    refine (mul_le_mul_right h2 _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [Nat.card_Ico, Nat.cast_sub (by omega), pow_succ]
    push_cast
    have h4 : (4 : ℝ) ^ L ≠ 0 := by positivity
    have h5 : ((4 : ℝ) ^ L - 1) / 4 ^ L = 1 - (1 / 4) ^ L := by
      field_simp
      linear_combination e
    rw [h5]
    ring

lemma Av_run (L : ℕ) : ∀ (q : ℕ) (t : ℝ), t ∈ Ico (0 : ℝ) 1 → t ∉ Av L q →
    ∃ j < q, Int.fract (4 ^ (j * L) * t) < (1 / 4) ^ L := by
  intro q
  induction q with
  | zero => intro t ht h; exact absurd ht h
  | succ q ih =>
    intro t ht h
    by_cases h1 : t < (1 / 4) ^ L
    · refine ⟨0, by omega, ?_⟩
      rw [zero_mul, pow_zero, one_mul, Int.fract_eq_self.2 ⟨ht.1, ht.2⟩]
      exact h1
    · have h2 : Int.fract (((4 ^ L : ℕ) : ℝ) * t) ∉ Av L q := fun h3 =>
        h ⟨ht, not_lt.1 h1, h3⟩
      obtain ⟨j, hj, hlt⟩ := ih _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ h2
      refine ⟨j + 1, by omega, ?_⟩
      have h3 := fract_mul_fract (4 ^ (j * L)) (((4 ^ L : ℕ) : ℝ) * t)
      push_cast at h3 hlt
      rw [h3] at hlt
      rw [add_mul, one_mul, pow_add, mul_assoc]
      exact hlt

end M1.Riesz

namespace M1.Riesz

open Set MeasureTheory Filter OMA.S_mo_484945
open scoped Topology ENNReal

/-! Part 6: the density. -/

/-- The number of scales of a run. -/
def MM (i : ℕ) : ℕ := 16 * (2 ^ (i + 3) + 3) + 1

lemma MM_ge (i : ℕ) : 2 ≤ MM i := by
  show 2 ≤ 16 * (2 ^ (i + 3) + 3) + 1
  linarith [Nat.zero_le (2 ^ (i + 3))]

lemma MM_val (i : ℕ) : (1 / 2 : ℝ) ^ i * (((MM i : ℝ) - 1) / 16 - 3) = 8 := by
  unfold MM
  push_cast
  have h : (1 / 2 : ℝ) ^ i * 2 ^ i = 1 := by rw [← mul_pow]; norm_num
  rw [pow_add]
  linear_combination 8 * h

lemma MM_big (i : ℕ) : (-3 : ℝ) ≤ ((MM i : ℝ) - 1) / 16 - 3 := by
  have : (2 : ℝ) ≤ MM i := by exact_mod_cast MM_ge i
  linarith

lemma exists_q (L i : ℕ) : ∃ q : ℕ, (1 - (1 / 4 : ℝ) ^ L) ^ q ≤ (1 / 2) ^ (i + 2) := by
  have h1 : (1 - (1 / 4 : ℝ) ^ L) < 1 := by
    have : (0 : ℝ) < (1 / 4) ^ L := by positivity
    linarith
  obtain ⟨q, hq⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < (1 / 2) ^ (i + 2)) h1
  exact ⟨q, hq.le⟩

/-- The number of blocks. -/
noncomputable def qq (i : ℕ) : ℕ := Classical.choose (exists_q (2 * MM i) i)

lemma qq_spec (i : ℕ) : (1 - (1 / 4 : ℝ) ^ (2 * MM i)) ^ qq i ≤ (1 / 2) ^ (i + 2) :=
  Classical.choose_spec (exists_q (2 * MM i) i)

/-- The beginnings of the ranges. -/
noncomputable def st : ℕ → ℕ
  | 0 => 0
  | i + 1 => st i + MM i + 1 + qq i * (2 * MM i)

lemma st_succ (i : ℕ) : st (i + 1) = st i + MM i + 1 + qq i * (2 * MM i) := rfl

lemma st_mono : Monotone st := monotone_nat_of_le_succ fun i => by
  rw [st_succ]; omega

lemma st_ge (i : ℕ) : i ≤ st i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => rw [st_succ]; omega

/-- The stage of a summand. -/
noncomputable def nn (i : ℕ) : ℕ := st (i + 1)

/-- The density with values in the extended numbers. -/
noncomputable def fE (y : Sp) : ℝ≥0∞ := ∑' i : ℕ, ENNReal.ofReal ((1 / 2) ^ i * hh (nn i) y)

lemma term_meas (i : ℕ) : Measurable fun y : Sp => ENNReal.ofReal ((1 / 2) ^ i * hh (nn i) y) :=
  ENNReal.measurable_ofReal.comp ((hh_meas (nn i)).const_mul _)

lemma term_nonneg (i : ℕ) (y : Sp) : 0 ≤ (1 / 2 : ℝ) ^ i * hh (nn i) y :=
  mul_nonneg (by positivity) (hh_nonneg _ _)

lemma fE_meas : Measurable fE := Measurable.tsum term_meas

lemma geo2 : HasSum (fun i : ℕ => (1 / 2 : ℝ) ^ i) 2 := by
  exact hasSum_geometric_two

lemma fE_int : ∫⁻ y, fE y ≠ ⊤ := by
  unfold fE
  rw [lintegral_tsum fun i => (term_meas i).aemeasurable]
  have h : ∀ i : ℕ, ∫⁻ y, ENNReal.ofReal ((1 / 2) ^ i * hh (nn i) y) = ENNReal.ofReal ((1 / 2) ^ i) := by
    intro i
    rw [← ofReal_integral_eq_lintegral_ofReal ((hh_int _).const_mul _)
      (ae_of_all _ fun y => term_nonneg i y), integral_const_mul, hh_integral, mul_one]
  simp only [h]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) geo2.summable]
  exact ENNReal.ofReal_ne_top

/-- The density. -/
noncomputable def ff (y : Sp) : ℝ := (fE y).toReal

lemma ff_meas : Measurable ff := fE_meas.ennreal_toReal

lemma ff_int : Integrable ff := integrable_toReal_of_lintegral_ne_top fE_meas.aemeasurable fE_int

lemma ff_sum : ∀ᵐ y : Sp, HasSum (fun i : ℕ => (1 / 2 : ℝ) ^ i * hh (nn i) y) (ff y) := by
  filter_upwards [ae_lt_top fE_meas fE_int] with y hy
  have h1 := ENNReal.hasSum_toReal hy.ne
  have h2 : ∀ i : ℕ, (ENNReal.ofReal ((1 / 2) ^ i * hh (nn i) y)).toReal =
      (1 / 2 : ℝ) ^ i * hh (nn i) y := fun i => ENNReal.toReal_ofReal (term_nonneg i y)
  rw [← ENNReal.tsum_toReal_eq fun i => ENNReal.ofReal_ne_top] at h1
  simp only [h2] at h1
  exact h1

lemma vol_Ann (x : Sp) (k : ℕ) (r' : ℝ) : volume.real (Ann x r' ((1 / 4) ^ k)) ≤ 4 * (1 / 4) ^ (2 * k) := by
  have hsub : Ann x r' ((1 / 4) ^ k) ⊆ {y : Sp | y 0 ∈ Icc (x 0 - (1 / 4) ^ k) (x 0 + (1 / 4) ^ k) ∧
      y 1 ∈ Icc (x 1 - (1 / 4) ^ k) (x 1 + (1 / 4) ^ k)} := by
    intro y hy
    have h0 := abs_le.1 ((coord_le (y - x) 0).trans hy.2)
    have h1 := abs_le.1 ((coord_le (y - x) 1).trans hy.2)
    have a1 : -(1 / 4 : ℝ) ^ k ≤ y 0 - x 0 := h0.1
    have a2 : y 0 - x 0 ≤ (1 / 4 : ℝ) ^ k := h0.2
    have b1 : -(1 / 4 : ℝ) ^ k ≤ y 1 - x 1 := h1.1
    have b2 : y 1 - x 1 ≤ (1 / 4 : ℝ) ^ k := h1.2
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono hsub).trans ?_)
  rw [vol_rect measurableSet_Icc measurableSet_Icc, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by
      have : (0 : ℝ) < (1 / 4) ^ k := by positivity
      linarith)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [two_mul, pow_add]
  ring

/-- The estimate in a good block. -/
theorem ann_bound {i k : ℕ} {x : Sp} (hx0 : ∀ n, x 0 ∈ K n) (hx1 : ∀ n, x 1 ∈ K n)
    (hs : 0 ≤ sh^[k] (x 0)) (hs' : sh^[k] (x 0) ≤ 3 * (1 / 4) ^ (2 * MM i))
    (hk : st i + MM i + 1 ≤ k) (hk' : k + MM i ≤ nn i) :
    2 ≤ ∫ y in Ann x ((1 / 4) ^ (k + MM i)) ((1 / 4) ^ k), gg ff x y := by
  set A := Ann x ((1 / 4) ^ (k + MM i)) ((1 / 4) ^ k) with hA
  have hAm : MeasurableSet A := Ann_meas _ _ _
  have hr : (0 : ℝ) < (1 / 4) ^ (k + MM i) := by positivity
  have hAr : ∀ y ∈ A, (1 / 4 : ℝ) ^ (k + MM i) < ‖y - x‖ := fun y hy => hy.1
  have ei : ∀ l : ℕ, Integrable fun y : Sp => (1 / 2 : ℝ) ^ l * hh (nn l) y :=
    fun l => (hh_int _).const_mul _
  have em : ∀ l : ℕ, Measurable fun y : Sp => (1 / 2 : ℝ) ^ l * hh (nn l) y :=
    fun l => (hh_meas _).const_mul _
  have h1 : ∀ l : ℕ, Integrable (gg (fun y => (1 / 2 : ℝ) ^ l * hh (nn l) y) x) (volume.restrict A) :=
    fun l => gg_int (em l) (ei l) x hr hAm hAr
  have hbd : ∀ l : ℕ, ∫ y in A, ‖gg (fun y => (1 / 2 : ℝ) ^ l * hh (nn l) y) x y‖ ≤
      (1 / 2) ^ l * ((1 / 4 : ℝ) ^ (k + MM i))⁻¹ := by
    intro l
    have a1 := setIntegral_mono_on (μ := volume) (s := A)
      (f := fun y => ‖gg (fun y => (1 / 2 : ℝ) ^ l * hh (nn l) y) x y‖)
      (g := fun y => ((1 / 2 : ℝ) ^ l * hh (nn l) y) * ((1 / 4 : ℝ) ^ (k + MM i))⁻¹)
      (h1 l).norm ((ei l).mul_const _).integrableOn hAm (fun y hy => by
        have := gg_bound (fun y => (1 / 2 : ℝ) ^ l * hh (nn l) y) x y hr (hAr y hy)
        rwa [Real.norm_eq_abs ((1 / 2 : ℝ) ^ l * hh (nn l) y), abs_of_nonneg (term_nonneg l y)] at this)
    refine a1.trans ?_
    rw [integral_mul_const]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine (setIntegral_le_integral (ei l) (ae_of_all _ fun y => term_nonneg l y)).trans (le_of_eq ?_)
    rw [integral_const_mul, hh_integral, mul_one]
  have h2 : Summable fun l : ℕ => ∫ y in A, ‖gg (fun y => (1 / 2 : ℝ) ^ l * hh (nn l) y) x y‖ :=
    Summable.of_nonneg_of_le (fun l => integral_nonneg fun y => norm_nonneg _) hbd
      (geo2.summable.mul_right _)
  have hsum := hasSum_integral_of_summable_integral_norm h1 h2
  have h3 : ∫ y in A, ∑' l : ℕ, gg (fun y => (1 / 2 : ℝ) ^ l * hh (nn l) y) x y =
      ∫ y in A, gg ff x y := by
    refine setIntegral_congr_ae hAm ?_
    filter_upwards [ff_sum] with y hy _
    have := (hy.mul_right (y 0 - x 0)).div_const (‖x - y‖ ^ 2)
    exact this.tsum_eq
  rw [h3] at hsum
  have hconst : ∀ l : ℕ, ∫ y in A, gg (fun y => (1 / 2 : ℝ) ^ l * hh (nn l) y) x y =
      (1 / 2) ^ l * ∫ y in A, gg (hh (nn l)) x y := by
    intro l
    rw [← integral_const_mul]
    congr 1
    funext y
    unfold gg
    ring
  have hb : HasSum (fun l : ℕ => -3 * (1 / 2 : ℝ) ^ l + if l = i then (8 : ℝ) else 0) (-3 * 2 + 8) :=
    (geo2.mul_left (-3)).add (hasSum_ite_eq i 8)
  have hfinal := hasSum_le (fun l => ?_) hb hsum
  · linarith
  · have hp : (0 : ℝ) < (1 / 2) ^ l := by positivity
    rw [hconst l]
    rcases lt_trichotomy l i with hl | hl | hl
    · rw [if_neg hl.ne, add_zero]
      have hn : nn l + MM i + 1 ≤ k := by
        have : nn l ≤ st i := st_mono (by omega)
        omega
      have hu := UB (hh_meas (nn l)) (hh_int (nn l)) (hh_nonneg (nn l)) x (c := 4 ^ nn l) hr hAm hAr
        (Ann_fin _ _ _) (fun y => by
          unfold hh
          exact indicator_le_self' (fun _ _ => by positivity) y |>.trans le_rfl) (by positivity) (by
          have hv := vol_Ann x k ((1 / 4) ^ (k + MM i))
          have hv2 : (4 : ℝ) ^ nn l * ((1 / 4 : ℝ) ^ (k + MM i))⁻¹ * volume.real A ≤
              4 ^ nn l * ((1 / 4 : ℝ) ^ (k + MM i))⁻¹ * (4 * (1 / 4) ^ (2 * k)) :=
            mul_le_mul_of_nonneg_left hv (by positivity)
          refine hv2.trans ?_
          have hinv : ((1 / 4 : ℝ) ^ (k + MM i))⁻¹ = 4 ^ (k + MM i) := by
            rw [one_div, inv_pow, inv_inv]
          rw [hinv]
          obtain ⟨d, hd⟩ : ∃ d, k = nn l + MM i + 1 + d := ⟨k - (nn l + MM i + 1), by omega⟩
          have e := pow4 k
          have e2 : (4 : ℝ) ^ nn l * 4 ^ (k + MM i) * (4 * (1 / 4) ^ (2 * k)) =
              4 ^ (nn l + MM i + 1) * (1 / 4) ^ k := by
            rw [pow_add 4 k, two_mul, pow_add, pow_add 4 (nn l + MM i), pow_add 4 (nn l)]
            linear_combination (4 : ℝ) ^ nn l * 4 ^ MM i * 4 * (1 / 4) ^ k * e
          rw [e2]
          have e3 : (4 : ℝ) ^ (nn l + MM i + 1) * (1 / 4) ^ k ≤ 4 ^ k * (1 / 4) ^ k :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (by positivity)
          rw [mul_comm] at e
          linarith)
      nlinarith
    · subst hl
      rw [if_pos rfl]
      obtain ⟨m, hm⟩ : ∃ m, nn l = k + m := ⟨nn l - k, by omega⟩
      have hL := LB (MM_ge l) (by omega : MM l ≤ m) (hx0 (k + m)) (hx1 (k + m)) hs hs'
      rw [← hm] at hL
      have hv := MM_val l
      have := mul_le_mul_of_nonneg_left hL hp.le
      rw [hv] at this
      linarith
    · rw [if_neg hl.ne', add_zero]
      have hn : nn i ≤ nn l := st_mono (by omega)
      obtain ⟨m, hm⟩ : ∃ m, nn l = k + m := ⟨nn l - k, by omega⟩
      have hL := LB (MM_ge i) (by omega : MM i ≤ m) (hx0 (k + m)) (hx1 (k + m)) hs hs'
      rw [← hm] at hL
      have hbig := (MM_big i).trans hL
      have := mul_le_mul_of_nonneg_left hbig hp.le
      linarith

/-- The points with good blocks at all ranges are bad. -/
theorem no_limit {x : Sp} (hx0 : ∀ n, x 0 ∈ K n) (hx1 : ∀ n, x 1 ∈ K n)
    (hgood : ∀ i : ℕ, ∃ k : ℕ, st i + MM i + 1 ≤ k ∧ k + MM i ≤ nn i ∧ 0 ≤ sh^[k] (x 0) ∧
      sh^[k] (x 0) ≤ 3 * (1 / 4) ^ (2 * MM i)) :
    ¬ ∃ l : ℝ, Tendsto (truncated (d := 1) 0 ff x) (𝓝[>] (0 : ℝ)) (𝓝 l) := by
  rintro ⟨l, hl⟩
  rw [Metric.tendsto_nhdsWithin_nhds] at hl
  obtain ⟨δ, hδ, hd⟩ := hl (1 / 2) (by norm_num)
  obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 4 : ℝ) < 1)
  obtain ⟨k, k1, k2, k3, k4⟩ := hgood i
  have hki : i ≤ k := (st_ge i).trans (by omega)
  have p1 : (0 : ℝ) < (1 / 4) ^ k := by positivity
  have p2 : (0 : ℝ) < (1 / 4) ^ (k + MM i) := by positivity
  have c1 : (1 / 4 : ℝ) ^ k < δ :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hki) hi
  have c2 : (1 / 4 : ℝ) ^ (k + MM i) < δ :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hi
  have c3 : (1 / 4 : ℝ) ^ (k + MM i) ≤ (1 / 4) ^ k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have t1 := hd (x := (1 / 4 : ℝ) ^ k) p1 (by rw [Real.dist_eq, sub_zero, abs_of_pos p1]; exact c1)
  have t2 := hd (x := (1 / 4 : ℝ) ^ (k + MM i)) p2
    (by rw [Real.dist_eq, sub_zero, abs_of_pos p2]; exact c2)
  rw [Real.dist_eq] at t1 t2
  have hb := ann_bound hx0 hx1 k3 k4 k1 k2
  have out : ∀ r : ℝ, MeasurableSet {y : Sp | r < ‖y - x‖} := fun r =>
    measurableSet_lt measurable_const (continuous_id.sub continuous_const).norm.measurable
  have hun : {y : Sp | (1 / 4 : ℝ) ^ (k + MM i) < ‖y - x‖} =
      {y : Sp | (1 / 4 : ℝ) ^ k < ‖y - x‖} ∪ Ann x ((1 / 4) ^ (k + MM i)) ((1 / 4) ^ k) := by
    ext y
    constructor
    · intro h
      rcases lt_or_ge ((1 / 4 : ℝ) ^ k) ‖y - x‖ with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨h, h1⟩
    · rintro (h | h)
      · exact lt_of_le_of_lt c3 h
      · exact h.1
  have hdis : Disjoint {y : Sp | (1 / 4 : ℝ) ^ k < ‖y - x‖}
      (Ann x ((1 / 4) ^ (k + MM i)) ((1 / 4) ^ k)) := by
    rw [disjoint_left]
    intro y h1 h2
    have h1' : (1 / 4 : ℝ) ^ k < ‖y - x‖ := h1
    exact absurd h2.2 (not_le.2 h1')
  have htr : ∀ r : ℝ, truncated (d := 1) 0 ff x r = ∫ y in {y : Sp | r < ‖y - x‖}, gg ff x y :=
    fun r => rfl
  have hsplit : truncated (d := 1) 0 ff x ((1 / 4) ^ (k + MM i)) =
      truncated (d := 1) 0 ff x ((1 / 4) ^ k) +
        ∫ y in Ann x ((1 / 4) ^ (k + MM i)) ((1 / 4) ^ k), gg ff x y := by
    rw [htr, htr, hun]
    refine setIntegral_union hdis (Ann_meas _ _ _) ?_ ?_
    · exact gg_int ff_meas ff_int x p1 (out _) fun y hy => hy
    · exact gg_int ff_meas ff_int x p2 (Ann_meas _ _ _) fun y hy => hy.1
  have a1 := abs_lt.1 t1
  have a2 := abs_lt.1 t2
  linarith [a1.1, a1.2, a2.1, a2.2]

/-! Part 7: the conclusion. -/

/-- The points of the Cantor set. -/
noncomputable def pt (θ : ℝ) : Sp := WithLp.toLp 2 ![ser d0 θ, ser d1 θ]

/-- The exceptional angles of a range. -/
noncomputable def Bad (i : ℕ) : Set ℝ :=
  {t | t ∈ Ico (0 : ℝ) 1 ∧
    Int.fract (((4 ^ (st i + MM i + 1) : ℕ) : ℝ) * t) ∈ Av (2 * MM i) (qq i)}

lemma Bad_vol (i : ℕ) : volume (Bad i) ≤ ENNReal.ofReal ((1 / 2) ^ (i + 2)) := by
  have hpos : 0 < 4 ^ (st i + MM i + 1) := by positivity
  have h := fract_vol hpos (Av (2 * MM i) (qq i)) (Finset.range (4 ^ (st i + MM i + 1)))
    (U := Bad i) (by
      intro t ht
      refine ⟨ht.1.1, ?_, ht.2⟩
      rw [Finset.mem_range, Nat.floor_lt (by have := ht.1.1; positivity)]
      have h4 : (0 : ℝ) < ((4 ^ (st i + MM i + 1) : ℕ) : ℝ) := by exact_mod_cast hpos
      have := mul_lt_mul_of_pos_left ht.1.2 h4
      linarith)
  refine h.trans ?_
  rw [Finset.card_range, div_self (by positivity), ENNReal.ofReal_one, one_mul]
  refine (measure_mono inter_subset_left).trans ((Av_vol _ _).trans ?_)
  exact ENNReal.ofReal_le_ofReal (qq_spec i)

lemma good_pt {θ : ℝ} (h : θ ∈ Ico (0 : ℝ) 1) (hb : ∀ i, θ ∉ Bad i) :
    ¬ ∃ l : ℝ, Tendsto (truncated (d := 1) 0 ff (pt θ)) (𝓝[>] (0 : ℝ)) (𝓝 l) := by
  have x0 : pt θ 0 = ser d0 θ := rfl
  have x1 : pt θ 1 = ser d1 θ := rfl
  refine no_limit (fun n => by rw [x0]; exact ser_K d0_val n θ)
    (fun n => by rw [x1]; exact ser_K d1_val n θ) fun i => ?_
  have h1 : Int.fract (((4 ^ (st i + MM i + 1) : ℕ) : ℝ) * θ) ∉ Av (2 * MM i) (qq i) :=
    fun h2 => hb i ⟨h, h2⟩
  obtain ⟨j, hj, hlt⟩ := Av_run _ _ _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ h1
  have h3 := fract_mul_fract (4 ^ (j * (2 * MM i))) (((4 ^ (st i + MM i + 1) : ℕ) : ℝ) * θ)
  push_cast at h3 hlt
  rw [h3, ← mul_assoc, ← pow_add] at hlt
  refine ⟨j * (2 * MM i) + (st i + MM i + 1), by omega, ?_, ?_, ?_⟩
  · have h4 : j * (2 * MM i) + 2 * MM i ≤ qq i * (2 * MM i) := by
      have := Nat.mul_le_mul_right (2 * MM i) (Nat.succ_le_of_lt hj)
      rw [Nat.succ_mul] at this
      exact this
    unfold nn
    rw [st_succ]
    omega
  · rw [x0, ser_iter d0_val]
    have a0 : ∀ t, 0 ≤ d0 t := fun t => by rcases d0_val t with h | h <;> rw [h] <;> norm_num
    have a1 : ∀ t, d0 t ≤ 1 := fun t => by rcases d0_val t with h | h <;> rw [h] <;> norm_num
    exact (ser_mem a0 a1 _).1
  · rw [x0, ser_iter d0_val]
    have b0 : ∀ t, 0 ≤ d1 t := fun t => by rcases d1_val t with h | h <;> rw [h] <;> norm_num
    have b1 : ∀ t, d1 t ≤ 1 := fun t => by rcases d1_val t with h | h <;> rw [h] <;> norm_num
    have hm := Sh_iter_mem h (j * (2 * MM i) + (st i + MM i + 1))
    have ht := ser_total hm
    have h5 := (ser_mem b0 b1 (Sh^[j * (2 * MM i) + (st i + MM i + 1)] θ)).1
    rw [Sh_iter h] at ht h5 ⊢
    linarith

theorem refute : ¬ (∀ (d : ℕ) (j : Fin (d + 1)) (f : Space d → ℝ), Integrable f →
    ∀ᵐ x ∂(Measure.hausdorffMeasure (d : ℝ)),
      ∃ l : ℝ, Tendsto (truncated j f x) (𝓝[>] (0 : ℝ)) (𝓝 l)) := by
  intro hmain
  have h := hmain 1 0 ff ff_int
  rw [ae_iff, Nat.cast_one] at h
  set Z : Set Sp := {x | ¬ ∃ l : ℝ, Tendsto (truncated (d := 1) 0 ff x) (𝓝[>] (0 : ℝ)) (𝓝 l)} with hZ
  let g : Sp → ℝ := fun x => x 0 + 2 * x 1
  have hlip : LipschitzWith 3 g := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, dist_eq_norm]
    have e0 := coord_le (x - y) 0
    have e1 := coord_le (x - y) 1
    have e0' : |x 0 - y 0| ≤ ‖x - y‖ := e0
    have e1' : |x 1 - y 1| ≤ ‖x - y‖ := e1
    have : g x - g y = (x 0 - y 0) + 2 * (x 1 - y 1) := by
      show x 0 + 2 * x 1 - (y 0 + 2 * y 1) = _
      ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    push_cast
    linarith
  have h1 : volume (g '' Z) = 0 := by
    have h2 := hlip.hausdorffMeasure_image_le (d := 1) (by norm_num) Z
    rw [hausdorffMeasure_real, h, mul_zero] at h2
    exact le_antisymm h2 (zero_le)
  have hcov : Ico (0 : ℝ) 1 ⊆ (⋃ i, Bad i) ∪ (fun t : ℝ => 3 * t + 0) ⁻¹' (g '' Z) := by
    intro θ hθ
    by_cases hb : ∃ i, θ ∈ Bad i
    · exact Or.inl (mem_iUnion.2 hb)
    · right
      push Not at hb
      refine ⟨pt θ, good_pt hθ hb, ?_⟩
      show ser d0 θ + 2 * ser d1 θ = 3 * θ + 0
      rw [ser_total hθ, add_zero]
  have h3 := (measure_mono (μ := volume) hcov).trans (measure_union_le _ _)
  rw [vol_aff _ _ _ (by norm_num), h1, mul_zero, add_zero, Real.volume_Ico, sub_zero] at h3
  have h4 := h3.trans ((measure_iUnion_le Bad).trans (ENNReal.tsum_le_tsum Bad_vol))
  have hs : HasSum (fun i : ℕ => (1 / 2 : ℝ) ^ (i + 2)) (1 / 2) := by
    have h5 := geo2.mul_left (1 / 4)
    have h6 : (fun i : ℕ => (1 / 2 : ℝ) ^ (i + 2)) = fun i : ℕ => 1 / 4 * (1 / 2 : ℝ) ^ i := by
      funext i
      rw [pow_add]
      ring
    have h7 : (1 / 4 : ℝ) * 2 = 1 / 2 := by norm_num
    rw [h7] at h5
    rw [h6]
    exact h5
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) hs.summable, hs.tsum_eq,
    ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h4
  norm_num at h4

end M1.Riesz

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_484945.main) := by
  exact M1.Riesz.refute
