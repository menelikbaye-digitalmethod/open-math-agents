import OMAStatements.S_mo_514628

section Mod_AreaShell

/-! A shell with enough squared section length to pay for a subdivision.
The radius at level j is (1/2)4⁻ʲ; its square root makes the cost summable. -/

open MeasureTheory Set
open scoped BigOperators

namespace PermutationStrips.AreaShell

noncomputable def radius (j : ℕ) : ℝ := (1/2)*(1/4)^j

theorem radius_pos (j : ℕ) : 0 < radius j := by unfold radius; positivity

theorem radius_le_half (j : ℕ) : radius j ≤ 1/2 := by
  unfold radius
  have h := pow_le_one₀ (show (0:ℝ) ≤ 1/4 by norm_num) (by norm_num : (1/4:ℝ) ≤ 1) (n := j)
  linarith

theorem radius_succ (j : ℕ) : radius (j+1) = radius j / 4 := by unfold radius; rw [pow_succ]; ring

private theorem sum_weights (n : ℕ) :
    ∑ j ∈ Finset.range n, ((j:ℝ)+1)*(1/2)^j = 4-2*(n+2)*(1/2)^n := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; push_cast; ring

/-- One dyadic shell in the lower half contains a definite amount of section mass. -/
theorem exists_shell_mass {f : ℝ → ℝ} {A : ℝ} (hA : 0 < A)
    (hi : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, IntervalIntegrable f volume a b)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, f t ≤ 1)
    (hhalf : A ≤ 2 * ∫ t in (0:ℝ)..(1/2), f t) :
    ∃ j : ℕ, A/16*((j:ℝ)+1)*(1/2)^j ≤ ∫ t in radius (j+1)..radius j, f t := by
  have hr (j : ℕ) : radius j ∈ Icc (0:ℝ) 1 :=
    ⟨(radius_pos j).le, (radius_le_half j).trans (by norm_num)⟩
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (show 0 < A/4 by positivity) (by norm_num : (1/4:ℝ) < 1)
  have hend : radius n < A/8 := by unfold radius; linarith
  have left : (∫ t in (0:ℝ)..radius n, f t) ≤ radius n := by
    calc
      _ ≤ ∫ _ in (0:ℝ)..radius n, (1:ℝ) := by
        apply intervalIntegral.integral_mono_on (radius_pos n).le (hi 0 (by norm_num) _ (hr n)) intervalIntegrable_const
        intro t ht; exact hb t ⟨ht.1,ht.2.trans (hr n).2⟩
      _ = _ := by simp
  have telescope : (∑ j ∈ Finset.range n, ∫ t in radius (j+1)..radius j, f t) =
      ∫ t in radius n..(1/2), f t := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (a := radius) (n := n)
      (fun j _ => hi _ (hr j) _ (hr (j+1)))
    calc
      _ = -(∑ j ∈ Finset.range n, ∫ t in radius j..radius (j+1), f t) := by
        rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl
        intro j _; exact intervalIntegral.integral_symm ..
      _ = _ := by rw [h, ← intervalIntegral.integral_symm]; simp [radius]
  by_contra! h
  have sum_bound : (∑ j ∈ Finset.range n, ∫ t in radius (j+1)..radius j, f t) ≤ A/4 := by
    calc
      _ ≤ ∑ j ∈ Finset.range n, A/16*(((j:ℝ)+1)*(1/2)^j) := by
        exact Finset.sum_le_sum fun j _ => by simpa [mul_assoc] using (h j).le
      _ = (A/16) * (4-2*(n+2)*(1/2)^n) := by rw [← Finset.mul_sum, sum_weights]
      _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ A/16 by positivity)
                                 (show (0:ℝ) ≤ 2*(n+2)*(1/2)^n by positivity)]
  rw [telescope] at sum_bound
  have add := intervalIntegral.integral_add_adjacent_intervals
    (hi 0 (by norm_num) _ (hr n)) (hi _ (hr n) _ (by norm_num : (1/2:ℝ) ∈ Icc 0 1))
  linarith

/-- From the mass on a shell to its quadratic gain. Pointwise positivity of (f−v)²
is the interval form of Cauchy–Schwarz used here. -/
theorem shell_energy {f : ℝ → ℝ} {A : ℝ} (hA : 0 < A) {j : ℕ}
    (hi : IntervalIntegrable f volume (radius (j+1)) (radius j))
    (hi2 : IntervalIntegrable (fun t => (f t)^2) volume (radius (j+1)) (radius j))
    (hm : A/16*((j:ℝ)+1)*(1/2)^j ≤ ∫ t in radius (j+1)..radius j, f t) :
    (A/16*((j:ℝ)+1))^2 ≤ ∫ t in radius (j+1)..radius j, (f t)^2 := by
  let b := (1/2:ℝ)^j
  let s := A/16*((j:ℝ)+1)
  have hb : 0 < b := by dsimp [b]; positivity
  have hs : 0 < s := by dsimp [s]; positivity
  let v := s/b
  have hv : 0 < v := div_pos hs hb
  have hvb : v*b = s := div_mul_cancel₀ s hb.ne'
  have order : radius (j+1) ≤ radius j := by rw [radius_succ]; linarith [radius_pos j]
  have width : radius j - radius (j+1) ≤ b^2 := by
    rw [radius_succ]; dsimp [radius,b]
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
    linarith [show (0:ℝ) ≤ (1/4)^j by positivity]
  have tangent : (∫ t in radius (j+1)..radius j, (2*v*f t - v^2)) ≤
      ∫ t in radius (j+1)..radius j, (f t)^2 := by
    apply intervalIntegral.integral_mono_on order ((hi.const_mul _).sub intervalIntegrable_const) hi2
    intro t _; nlinarith [sq_nonneg (f t-v)]
  rw [intervalIntegral.integral_sub (hi.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at tangent
  have hmass : s*b ≤ ∫ t in radius (j+1)..radius j, f t := hm
  have hmul := mul_le_mul_of_nonneg_left hmass (show 0 ≤ 2*v by positivity)
  have hlen := mul_le_mul_of_nonneg_right width (sq_nonneg v)
  have e₁ : 2*v*(s*b) = 2*s^2 := by rw [show 2*v*(s*b) = 2*(v*b)*s by ring, hvb]; ring
  have e₂ : b^2*v^2 = s^2 := by rw [← mul_pow, mul_comm b v, hvb]
  change s^2 ≤ _
  linarith

end PermutationStrips.AreaShell
end Mod_AreaShell

section Mod_Crossings

/-!
# Crossings of strips with equal horizontal width

Lengths in this file are initially measured in grid units: a single base interval
has width one.  Dividing horizontal coordinates by the grid size recovers the
unit-square normalization.
-/

open MeasureTheory Set
open scoped Interval BigOperators

namespace PermutationStrips.Crossings

noncomputable section

/-- Horizontal position of a particle with bottom position `a` and top position `b`. -/
def path (a b t : ℝ) : ℝ := (1 - t) * a + t * b

/-- The actual closed section of a parallelogram at height `t`, in grid units. -/
def slice (a b t : ℝ) : Set ℝ := Icc (path a b t) (path a b t + 1)

/-- The overlap length of two width-one intervals at displacement `x`. -/
def tent (x : ℝ) : ℝ := max (1 - |x|) 0

theorem continuous_tent : Continuous tent := by
  unfold tent
  fun_prop

theorem length_inter_slice (a b c d t : ℝ) :
    volume.real (slice a b t ∩ slice c d t) =
      tent (path c d t - path a b t) := by
  rw [slice, slice, Icc_inter_Icc, Real.volume_real_Icc]
  unfold tent
  rcases le_total (path a b t) (path c d t) with h | h
  · rw [max_eq_right h, min_eq_left (by linarith), abs_of_nonneg (sub_nonneg.mpr h)]
    congr 1
    ring
  · rw [max_eq_left h, min_eq_right (by linarith), abs_of_nonpos (sub_nonpos.mpr h)]
    congr 1
    ring

/-- Two strictly ordered starting points cross at an interior height exactly when their
top endpoints have the opposite order. The height is unique. -/
theorem existsUnique_cross_iff {a b c d : ℝ} (h : a < c) :
    (∃! t : ℝ, t ∈ Ioo (0 : ℝ) 1 ∧ path a b t = path c d t) ↔ d < b := by
  constructor
  · rintro ⟨t, ⟨⟨ht0, ht1⟩, heq⟩, _⟩
    unfold path at heq
    by_contra! hn
    nlinarith [mul_pos (sub_pos.mpr ht1) (sub_pos.mpr h),
      mul_nonneg ht0.le (sub_nonneg.mpr hn)]
  · intro htop
    let v := (c - a) + (b - d)
    have hv : 0 < v := by dsimp [v]; linarith
    refine ⟨(c - a) / v, ⟨⟨div_pos (sub_pos.mpr h) hv, (div_lt_one hv).2 ?_⟩, ?_⟩, ?_⟩
    · dsimp [v]; linarith
    · unfold path
      field_simp [ne_of_gt hv]
      dsimp [v]
      ring
    · rintro t ⟨_, heq⟩
      apply (eq_div_iff hv.ne').2
      dsimp [v]
      unfold path at heq
      linarith only [heq]

theorem integral_tent (a b : ℝ) (ha : a ≤ -1) (hb : 1 ≤ b) :
    ∫ x in a..b, tent x = 1 := by
  have intg (u v : ℝ) : IntervalIntegrable tent volume u v :=
    continuous_tent.intervalIntegrable _ _
  have left : (∫ x in a..(-1 : ℝ), tent x) = 0 := by
    calc
      _ = ∫ _ in a..(-1 : ℝ), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le ha] at hx
        simp [tent, abs_of_nonpos (by linarith [hx.2] : x ≤ 0),
          max_eq_right (by linarith [hx.2] : 1 + x ≤ 0)]
      _ = 0 := by simp
  have right : (∫ x in (1 : ℝ)..b, tent x) = 0 := by
    calc
      _ = ∫ _ in (1 : ℝ)..b, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hb] at hx
        simp [tent, abs_of_nonneg (by linarith [hx.1] : 0 ≤ x),
          max_eq_right (by linarith [hx.1] : 1 - x ≤ 0)]
      _ = 0 := by simp
  have rise : (∫ x in (-1 : ℝ)..0, tent x) = 1 / 2 := by
    calc
      _ = ∫ x in (-1 : ℝ)..0, (1 + x) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hx
        simp [tent, abs_of_nonpos hx.2, sub_neg_eq_add,
          max_eq_left (by linarith [hx.1] : 0 ≤ 1 + x)]
      _ = _ := by
        rw [intervalIntegral.integral_add (f := fun _ : ℝ => (1 : ℝ)) (g := fun x : ℝ => x) (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _)]
        norm_num
  have fall : (∫ x in (0 : ℝ)..1, tent x) = 1 / 2 := by
    calc
      _ = ∫ x in (0 : ℝ)..1, (1 - x) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
        simp [tent, abs_of_nonneg hx.1, max_eq_left (sub_nonneg.mpr hx.2)]
      _ = _ := by
        rw [intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun x : ℝ => x) (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _)]
        norm_num
  rw [← intervalIntegral.integral_add_adjacent_intervals (intg a (-1)) (intg (-1) b),
    ← intervalIntegral.integral_add_adjacent_intervals (intg (-1) 0) (intg 0 b),
    ← intervalIntegral.integral_add_adjacent_intervals (intg 0 1) (intg 1 b),
    left, rise, fall, right]
  norm_num

/-- The area of intersection of a crossing pair, computed by integrating its actual
Lebesgue section lengths. The two base gaps can be arbitrary reals at least one. -/
theorem crossing_pair_area {a b c d : ℝ} (hp : 1 ≤ c - a) (hq : 1 ≤ b - d) :
    (∫ t in (0 : ℝ)..1, volume.real (slice a b t ∩ slice c d t)) =
      1 / ((c - a) + (b - d)) := by
  let p := c - a
  let q := b - d
  have hv : 0 < p + q := by dsimp [p, q]; linarith
  have shape (t : ℝ) : volume.real (slice a b t ∩ slice c d t) =
      tent (p - (p + q) * t) := by
    rw [length_inter_slice]
    congr 1
    unfold p q path
    ring
  simp_rw [shape]
  rw [intervalIntegral.integral_comp_sub_mul tent hv.ne' p]
  simp only [mul_one, mul_zero, sub_zero, sub_add_cancel_left, smul_eq_mul]
  rw [integral_tent (-q) p (by dsimp [q]; linarith) hp]
  simp [p, q, one_div]

/-- A non-inverted pair with disjoint bases on both edges contributes zero area. -/
theorem ordered_pair_area {a b c d : ℝ} (h0 : 1 ≤ c - a) (h1 : 1 ≤ d - b) :
    (∫ t in (0 : ℝ)..1, volume.real (slice a b t ∩ slice c d t)) = 0 := by
  calc
    _ = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have hgap : 1 ≤ path c d t - path a b t := by
        unfold path
        nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h0),
          mul_nonneg ht.1 (sub_nonneg.mpr h1)]
      change volume.real (slice a b t ∩ slice c d t) = 0
      rw [length_inter_slice, tent, abs_of_nonneg (by linarith),
        max_eq_right (by linarith)]
    _ = 0 := by simp

def gapWeight (i j : ℕ) : ℝ := |(i : ℝ) - (j : ℝ)|⁻¹

theorem gapWeight_comm (i j : ℕ) : gapWeight i j = gapWeight j i := by
  simp [gapWeight, abs_sub_comm]

private theorem gap_last (n : ℕ) :
    ∑ i ∈ Finset.range n, gapWeight n i = (harmonic n : ℝ) := by
  calc
    _ = ∑ i ∈ Finset.range n, (((n - 1 - i : ℕ) : ℝ) + 1)⁻¹ := by
      apply Finset.sum_congr rfl
      intro i hi
      have h : i < n := Finset.mem_range.mp hi
      have he : n - 1 - i + 1 + i = n := by omega
      have hc : ((n - 1 - i : ℕ) : ℝ) + 1 + i = n := by exact_mod_cast he
      have hii : (i : ℝ) ≤ n := by exact_mod_cast h.le
      simp only [gapWeight, abs_of_nonneg (sub_nonneg.mpr hii)]
      congr 1
      linarith
    _ = ∑ i ∈ Finset.range n, ((i : ℝ) + 1)⁻¹ := Finset.sum_range_reflect (fun i : ℕ => ((i : ℝ) + 1)⁻¹) n
    _ = _ := by simp [harmonic]

/-- Exact distribution count for reciprocal distances of all ordered pairs on one grid. -/
theorem sum_gapWeight (n : ℕ) :
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, |(i : ℝ) - (j : ℝ)|⁻¹ =
      2 * ((n : ℝ) * (harmonic n : ℝ) - n) := by
  change ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, gapWeight i j = _
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    simp_rw [Finset.sum_range_succ, Finset.sum_add_distrib]
    rw [ih]
    have col : ∑ i ∈ Finset.range n, gapWeight i n = (harmonic n : ℝ) := by
      simpa only [gapWeight_comm n] using gap_last n
    rw [col, gap_last]
    have hd : gapWeight n n = 0 := by simp [gapWeight]
    rw [hd, harmonic_succ]
    push_cast
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

private theorem inv_add_bound {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    1 / (p + q) ≤ (p⁻¹ + q⁻¹) / 4 := by
  field_simp
  nlinarith [sq_nonneg (p-q)]

/-- Lebesgue height measure on the unit interval. -/
def timeMeasure : Measure ℝ := volume.restrict (Ioc 0 1)
/-- Lebesgue horizontal measure on the unit interval. -/
def spaceMeasure : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsFiniteMeasure timeMeasure := ⟨by simp [timeMeasure]⟩
instance : IsFiniteMeasure spaceMeasure := ⟨by simp [spaceMeasure]⟩

/-- Lebesgue area restricted to the unit square. The coordinates are (height, position).
The choice to omit the bottom edge has no effect on area. -/
def squareMeasure : Measure (ℝ × ℝ) := timeMeasure.prod spaceMeasure

instance : IsFiniteMeasure squareMeasure := by
  unfold squareMeasure
  infer_instance

/-- Region between the two straight sides of a strip. The horizontal grid unit is `w`. -/
def strip (w a b : ℝ) : Set (ℝ × ℝ) := {z |
  w * path a b z.1 ≤ z.2 ∧ z.2 ≤ w * (path a b z.1 + 1)}

theorem measurable_strip (w a b : ℝ) : MeasurableSet (strip w a b) := by
  change MeasurableSet ({z : ℝ × ℝ | w * path a b z.1 ≤ z.2} ∩
    {z : ℝ × ℝ | z.2 ≤ w * (path a b z.1 + 1)})
  unfold path
  exact (measurableSet_le (by fun_prop) (by fun_prop)).inter
    (measurableSet_le (by fun_prop) (by fun_prop))

/-- Length of a fiber of the physical intersection, in unit-square coordinates. -/
theorem section_pair {w a b c d t : ℝ} (hw : 0 < w)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (haw : w*(a+1) ≤ 1) (hbw : w*(b+1) ≤ 1)
    (ht : t ∈ Ioc (0 : ℝ) 1) :
    spaceMeasure.real ((Prod.mk t) ⁻¹' (strip w a b ∩ strip w c d)) =
      w * volume.real (slice a b t ∩ slice c d t) := by
  let A := Icc (w * path a b t) (w * (path a b t + 1))
  let B := Icc (w * path c d t) (w * (path c d t + 1))
  have hsub : A ∩ B ⊆ Icc (0 : ℝ) 1 := by
    rintro x ⟨⟨hl, hr⟩, _⟩
    refine ⟨le_trans ?_ hl, le_trans hr ?_⟩
    · exact mul_nonneg hw.le (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ha)
        (mul_nonneg ht.1.le hb))
    · dsimp [path]
      nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr haw),
        mul_nonneg ht.1.le (sub_nonneg.mpr hbw)]
  change (volume.restrict (Icc (0 : ℝ) 1)).real (A ∩ B) = _
  rw [measureReal_restrict_apply (measurableSet_Icc.inter measurableSet_Icc)]
  change volume.real ((A ∩ B) ∩ Icc (0 : ℝ) 1) = _
  rw [inter_eq_left.mpr hsub]
  dsimp [A, B, slice]
  rw [Icc_inter_Icc, Icc_inter_Icc, Real.volume_real_Icc, Real.volume_real_Icc]
  rw [← mul_min_of_nonneg _ _ hw.le, ← mul_max_of_nonneg _ _ hw.le, ← mul_sub]
  rw [mul_max_of_nonneg _ _ hw.le, mul_zero]

/-- Fubini's formula for the area of any measurable set inside the unit square. -/
theorem area_sections {T : Set (ℝ × ℝ)} (mT : MeasurableSet T) :
    squareMeasure.real T = ∫ t, spaceMeasure.real ((Prod.mk t) ⁻¹' T) ∂timeMeasure := by
  rw [← integral_indicator_one mT]
  change (∫ z : ℝ × ℝ, T.indicator (fun _ => (1 : ℝ)) z ∂timeMeasure.prod spaceMeasure) = _
  rw [integral_prod _ ((integrable_const (1 : ℝ)).indicator mT)]
  apply integral_congr_ae
  filter_upwards with t
  have e : (fun x : ℝ => T.indicator (fun _ => (1 : ℝ)) (t,x)) =
      (((Prod.mk t) ⁻¹' T).indicator (1 : ℝ → ℝ)) := by
    funext x
    by_cases h : (t, x) ∈ T
    · simp [h, Set.indicator, Set.mem_preimage]
    · simp [h, Set.indicator, Set.mem_preimage]
  rw [e, integral_indicator_one (measurable_prodMk_left mT)]

theorem measure_pair {w a b c d : ℝ} (hw : 0 < w)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (haw : w*(a+1) ≤ 1) (hbw : w*(b+1) ≤ 1) :
    squareMeasure.real (strip w a b ∩ strip w c d) =
      w * (∫ t in (0 : ℝ)..1, volume.real (slice a b t ∩ slice c d t)) := by
  rw [area_sections ((measurable_strip ..).inter (measurable_strip ..)),
    ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one]
  exact setIntegral_congr_fun measurableSet_Ioc fun t ht => section_pair hw ha hb haw hbw ht

/-- A finite second-moment inequality for actual measures of unions and intersections.
It follows by integrating the nonnegative square of `1 - c Z` on the covered set. -/
theorem union_lower {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsFiniteMeasure μ] (S : ι → Set Ω) (hm : ∀ i, MeasurableSet (S i))
    (c : ℝ) :
    2*c*(∑ i, μ.real (S i)) - c^2*(∑ i, ∑ j, μ.real (S i ∩ S j))
      ≤ μ.real (⋃ i, S i) := by
  classical
  let χ (A : Set Ω) := A.indicator (1 : Ω → ℝ)
  have hi {A : Set Ω} (hA : MeasurableSet A) : Integrable (χ A) μ :=
    (integrable_const (1 : ℝ)).indicator hA
  have val {A : Set Ω} (hA : MeasurableSet A) : (∫ x, χ A x ∂μ) = μ.real A :=
    integral_indicator_one hA
  have hi₁ : Integrable (fun x => ∑ i, χ (S i) x) μ :=
    integrable_finset_sum _ fun i _ => hi (hm i)
  have hi₂ (i : ι) : Integrable (fun x => ∑ j, χ (S i ∩ S j) x) μ :=
    integrable_finset_sum _ fun j _ => hi ((hm i).inter (hm j))
  have hi₃ : Integrable (fun x => ∑ i, ∑ j, χ (S i ∩ S j) x) μ :=
    integrable_finset_sum _ fun i _ => hi₂ i
  have mulχ (i j : ι) (x : Ω) : χ (S i ∩ S j) x = χ (S i) x * χ (S j) x := by
    by_cases h : x ∈ S i <;> by_cases h' : x ∈ S j <;> simp [χ, h, h']
  have pt (x : Ω) : 2*c*(∑ i, χ (S i) x) - c^2*(∑ i, ∑ j, χ (S i ∩ S j) x)
      ≤ χ (⋃ i, S i) x := by
    simp_rw [mulχ, ← Finset.mul_sum, ← Finset.sum_mul]
    by_cases hx : x ∈ ⋃ i, S i
    · simp only [χ, indicator_of_mem hx, Pi.one_apply]
      nlinarith [sq_nonneg (1 - c * (∑ i, χ (S i) x))]
    · have hn (i : ι) : x ∉ S i := fun hx' => hx (mem_iUnion.mpr ⟨i,hx'⟩)
      simp [χ, hx, hn]
  have h := integral_mono ((hi₁.const_mul (2*c)).sub (hi₃.const_mul (c^2)))
    (hi (MeasurableSet.iUnion hm)) pt
  simp only [Pi.sub_apply] at h
  rw [integral_sub (hi₁.const_mul _) (hi₃.const_mul _), integral_const_mul, integral_const_mul,
    integral_finset_sum _ (fun i _ => hi (hm i)), integral_finset_sum _ (fun i _ => hi₂ i),
    val (MeasurableSet.iUnion hm)] at h
  simpa only [integral_finset_sum _ (fun j _ => hi ((hm _).inter (hm j))),
    val (hm _), val ((hm _).inter (hm _))] using h

theorem measure_strip {w a b : ℝ} (hw : 0 < w)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (haw : w*(a+1) ≤ 1) (hbw : w*(b+1) ≤ 1) :
    squareMeasure.real (strip w a b) = w := by
  have h := measure_pair (c := a) (d := b) hw ha hb haw hbw
  simp_rw [length_inter_slice] at h
  simpa [tent] using h

theorem fin_sum_gapWeight (n : ℕ) :
    (∑ i : Fin n, ∑ j : Fin n, gapWeight i.val j.val) =
      2 * ((n:ℝ) * (harmonic n:ℝ) - n) := by
  have row (i : ℕ) : (∑ j : Fin n, gapWeight i j.val) =
      ∑ j ∈ Finset.range n, gapWeight i j := Fin.sum_univ_eq_sum_range (gapWeight i) n
  simp_rw [row]
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range n, gapWeight i j) n]
  exact sum_gapWeight n

private theorem grid_end_bound {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (n : ℝ)⁻¹ * ((i.val : ℝ) + 1) ≤ 1 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hi : (i.val : ℝ)+1 ≤ n := by exact_mod_cast i.isLt
  simpa [← div_eq_inv_mul] using (div_le_one hn').2 hi

/-- Area in the unit square of the strips specified by the permutation `σ`. -/
def permutationArea {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℝ :=
  squareMeasure.real (⋃ i : Fin n, strip (n : ℝ)⁻¹ i.val (σ i).val)

/-- The harmonic lower bound for every permutation, in genuine two-dimensional
Lebesgue area. This counts both orientations of every off-diagonal intersection. -/
theorem harmonic_lower {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    1 / (harmonic n : ℝ) ≤ permutationArea σ := by
  classical
  let w := (n : ℝ)⁻¹
  have npos : (0 : ℝ) < n := by exact_mod_cast hn
  have wpos : 0 < w := inv_pos.mpr npos
  let S (i : Fin n) := strip w i.val (σ i).val
  have single (i : Fin n) : squareMeasure.real (S i) = w :=
    measure_strip wpos (Nat.cast_nonneg _) (Nat.cast_nonneg _) (grid_end_bound hn i)
      (grid_end_bound hn (σ i))
  have wi : (n:ℝ) * w = 1 := by dsimp [w]; field_simp
  have G (i j : Fin n) (h : i < j) : 1 ≤ (j.val:ℝ) - i.val := by
    have aux : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast h
    linarith
  have off (i j : Fin n) (ltij : i < j) :
      squareMeasure.real (S i ∩ S j) ≤ w / 4 *
        (gapWeight i.val j.val + gapWeight (σ i).val (σ j).val) := by
    change squareMeasure.real (strip w i.val (σ i).val ∩ strip w j.val (σ j).val) ≤ _
    rw [measure_pair wpos (Nat.cast_nonneg _) (Nat.cast_nonneg _) (grid_end_bound hn i)
      (grid_end_bound hn (σ i))]
    have p := G i j ltij
    rcases lt_or_gt_of_ne (σ.injective.ne ltij.ne) with htop | htop
    · rw [ordered_pair_area p (G _ _ htop), mul_zero]
      unfold gapWeight
      positivity
    · have q := G _ _ htop
      rw [crossing_pair_area p q]
      have bound := inv_add_bound (by linarith : 0 < (j.val:ℝ) - i.val)
        (by linarith : 0 < ((σ i).val:ℝ) - (σ j).val)
      have gap₁ : gapWeight i.val j.val = ((j.val:ℝ) - i.val)⁻¹ := by
        rw [gapWeight, abs_sub_comm, abs_of_nonneg (by linarith)]
      have gap₂ : gapWeight (σ i).val (σ j).val = (((σ i).val:ℝ) - (σ j).val)⁻¹ := by
        rw [gapWeight, abs_of_nonneg (by linarith)]
      rw [gap₁, gap₂]
      linarith only [mul_le_mul_of_nonneg_left bound wpos.le]
  have pairs (i j : Fin n) :
      squareMeasure.real (S i ∩ S j) ≤
        (if i = j then w else 0) + w/4*(gapWeight i.val j.val + gapWeight (σ i).val (σ j).val) := by
    rcases lt_trichotomy i j with h | h | h
    · simpa [h.ne] using off i j h
    · subst j
      simp [single, gapWeight]
    · simpa only [if_neg h.ne', zero_add, inter_comm (S i), gapWeight_comm i.val j.val,
        gapWeight_comm (σ i).val (σ j).val] using off j i h
  have permG :
      (∑ i : Fin n, ∑ j : Fin n, gapWeight (σ i).val (σ j).val) =
        2 * ((n:ℝ) * (harmonic n:ℝ) - n) := by
    calc
      _ = ∑ i : Fin n, ∑ j : Fin n, gapWeight (σ i).val j.val := by
        apply Finset.sum_congr rfl
        intro i _
        exact Equiv.sum_comp σ (fun j : Fin n => gapWeight (σ i).val j.val)
      _ = ∑ i : Fin n, ∑ j : Fin n, gapWeight i.val j.val :=
        Equiv.sum_comp σ (fun i : Fin n => ∑ j : Fin n, gapWeight i.val j.val)
      _ = _ := fin_sum_gapWeight n
  have energy : ∑ i, ∑ j, squareMeasure.real (S i ∩ S j) ≤ (harmonic n : ℝ) := by
    calc
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, ((if i = j then w else 0) +
          w/4*(gapWeight i.val j.val + gapWeight (σ i).val (σ j).val)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => pairs i j
      _ = _ := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        simp_rw [Finset.sum_add_distrib]
        rw [fin_sum_gapWeight, permG]
        dsimp [w]
        field_simp
        ring
  have mass : ∑ i, squareMeasure.real (S i) = 1 := by simpa [single] using wi
  have Hpos : 0 < (harmonic n : ℝ) := lt_of_lt_of_le
    (Real.log_pos (by exact_mod_cast (show 1 < n+1 by omega))) (log_add_one_le_harmonic n)
  have h := union_lower squareMeasure S (fun i => measurable_strip ..) (1/(harmonic n : ℝ))
  rw [mass, mul_one] at h
  calc
    1 / (harmonic n : ℝ) =
        2*(1/(harmonic n:ℝ)) - (1/(harmonic n:ℝ))^2 * (harmonic n:ℝ) := by
      field_simp
      ring
    _ ≤ _ := (sub_le_sub_left (mul_le_mul_of_nonneg_left energy (sq_nonneg _)) _).trans h

/-- In particular the minimum permitted area cannot decay faster than logarithmically. -/
theorem logarithmic_lower {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    1 / (1 + Real.log n) ≤ permutationArea σ := by
  have hpos : 0 < (harmonic n : ℝ) := lt_of_lt_of_le
    (Real.log_pos (by exact_mod_cast (show 1 < n+1 by omega))) (log_add_one_le_harmonic n)
  exact (one_div_le_one_div_of_le hpos (harmonic_le_one_add_log n)).trans (harmonic_lower hn σ)


end
end PermutationStrips.Crossings
end Mod_Crossings

section Mod_Iteration

/-! A deterministic subdivision budget. The reciprocal of the area pays for each
chosen subdivision; the final step has a separate bound on its cost. -/

namespace PermutationStrips.Iteration

theorem reach {S : Type*} (area logSize : S → ℝ) (start : S) (hstart : logSize start = 0)
    {C : ℝ} (hC : 0 < C)
    (step : ∀ s, 0 < area s → ∃ s' d, 1 ≤ d ∧ d*area s ≤ C ∧
        logSize s' ≤ logSize s+d ∧ (area s)^2*d ≤ C*(area s-area s'))
    {k : ℝ} (hk : 0 < k) :
    ∃ s, area s ≤ 1/k ∧ logSize s ≤ 2*C*k := by
  by_contra! no
  have threshold : ∀ s, logSize s ≤ 2*C*k → 1/k < area s := by
    intro s hs
    by_contra! h
    exact (no s h).not_ge hs
  have recur : ∀ m : ℕ, ∃ s, 1/k < area s ∧ logSize s ≤ C/(area s) ∧
      (m:ℝ)/C ≤ 1/(area s) := by
    intro m
    induction m with
    | zero =>
      have ha := threshold start (by rw [hstart]; positivity)
      have hp := (one_div_pos.mpr hk).trans ha
      exact ⟨start, ha, by rw [hstart]; positivity, by simp [hp.le]⟩
    | succ m ih =>
      obtain ⟨s,ha,hl,hm⟩ := ih
      have hp := (one_div_pos.mpr hk).trans ha
      have small : 1/(area s) ≤ k := (div_le_iff₀ hp).mpr (by
        have h := (div_lt_iff₀ hk).mp ha; nlinarith)
      obtain ⟨s',d,hd,hcost,hs',hg⟩ := step s hp
      have hd0 : 0 < d := lt_of_lt_of_le zero_lt_one hd
      have old : C/(area s) ≤ C*k := by
        simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left small hC.le
      have dcost := (le_div_iff₀ hp).mpr hcost
      have ha' := threshold s' (by linarith)
      have hp' := (one_div_pos.mpr hk).trans ha'
      have mono : area s' ≤ area s := by
        by_contra! hn
        have := mul_neg_of_pos_of_neg hC (sub_neg.mpr hn)
        linarith [mul_nonneg (sq_nonneg (area s)) hd0.le]
      have q : d ≤ C/(area s') - C/(area s) := by
        rw [div_sub_div _ _ hp'.ne' hp.ne', le_div_iff₀ (mul_pos hp' hp)]
        nlinarith [mul_nonneg (mul_nonneg hd0.le hp.le) (sub_nonneg.mpr mono)]
      refine ⟨s',ha',by linarith,?_⟩
      have hh := (div_le_div_iff_of_pos_right hC).mpr (show 1 ≤ C/area s' - C/area s by linarith)
      have ident : (C/area s' - C/area s)/C = 1/area s' - 1/area s := by
        field_simp
      rw [ident] at hh
      push_cast
      rw [add_div]
      linarith
  obtain ⟨m,hm⟩ := exists_nat_gt (C*k)
  obtain ⟨s,ha,_,hb⟩ := recur m
  have hp := (one_div_pos.mpr hk).trans ha
  have h₁ := (div_lt_iff₀ hk).mp ha
  have h₂ : 1/area s < k := (div_lt_iff₀ hp).mpr (by nlinarith)
  have h₃ := (div_lt_iff₀ hC).mp (hb.trans_lt h₂)
  nlinarith

end PermutationStrips.Iteration
end Mod_Iteration

section Mod_Matching

/-!
# Equal-grid matching from uniform coordinate marginals

Hall's condition follows by counting the mass in any collection of rows twice.
We apply this to genuine rectangular cell masses for a coupling of two copies
of Lebesgue measure on the unit interval. The partition uses right-closed cells,
with the point zero included in the first cell. The selected endpoint squares
are closed and lie within a grid width of the given full-measure set.
-/

open Finset Set MeasureTheory
open scoped BigOperators

namespace PermutationStrips

noncomputable section

/-- Hall's matching for a nonnegative matrix with a common positive row and
column mass. Entries along the selected permutation are strictly positive. -/
theorem exists_perm_positive_of_balanced {ι : Type*} [Fintype ι]
    (a : ι → ι → ℝ) {w : ℝ} (hw : 0 < w) (hn : ∀ i j, 0 ≤ a i j)
    (hr : ∀ i, ∑ j, a i j = w) (hc : ∀ j, ∑ i, a i j = w) :
    ∃ σ : Equiv.Perm ι, ∀ i, 0 < a i (σ i) := by
  classical
  let f (i : ι) := Finset.univ.filter fun j => a i j ≠ 0
  have hall (s : Finset ι) : s.card ≤ (s.biUnion f).card := by
    have row (i : ι) : ∑ j ∈ f i, a i j = w := by
      rw [← hr i]
      exact Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => by
        simpa [f] using hj
    have hs : ∑ i ∈ s, ∑ j ∈ f i, a i j = (s.card : ℝ) * w := by simp [row]
    have ht : ∑ i, ∑ j ∈ s.biUnion f, a i j = ((s.biUnion f).card : ℝ) * w := by
      rw [Finset.sum_comm]; simp [hc]
    suffices (s.card : ℝ) * w ≤ ((s.biUnion f).card : ℝ) * w by
      exact_mod_cast (le_of_mul_le_mul_right this hw)
    rw [← hs, ← ht]
    trans ∑ i ∈ s, ∑ j ∈ s.biUnion f, a i j
    · exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_biUnion_of_mem f hi) (fun j _ _ => hn i j)
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
        Finset.sum_nonneg fun j _ => hn i j
  obtain ⟨g, hg, hpos⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' f).1 hall
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg), fun i => ?_⟩
  exact lt_of_le_of_ne (hn i (g i)) (Ne.symm (Finset.mem_filter.mp (hpos i)).2)

private def gridEdge (n k : ℕ) (hk : k ≤ n) : unitInterval :=
  ⟨(k : ℝ) / n, by positivity, by
    by_cases hn : n = 0
    · simp [hn]
    · have hp : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      exact (div_le_one hp).2 (by exact_mod_cast hk)⟩

/-- The closed interval `[i/n, (i+1)/n]` in the unit interval. -/
def closedGridInterval {n : ℕ} (i : Fin n) : Set unitInterval :=
  Icc (gridEdge n i.val i.isLt.le) (gridEdge n (i.val + 1) i.isLt)

theorem mem_closedGridInterval {n : ℕ} {i : Fin n} {x : unitInterval} :
    x ∈ closedGridInterval i ↔ (i.val : ℝ) / n ≤ x ∧ (x : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) / n :=
  Iff.rfl

private def bin {n : ℕ} (i : Fin n) : Set unitInterval :=
  if i.val = 0 then closedGridInterval i
  else Ioc (gridEdge n i.val i.isLt.le) (gridEdge n (i.val + 1) i.isLt)

private theorem bin_measurable {n : ℕ} (i : Fin n) : MeasurableSet (bin i) := by
  unfold bin closedGridInterval
  split <;> first | exact measurableSet_Icc | exact measurableSet_Ioc

private theorem bin_subset_closed {n : ℕ} (i : Fin n) : bin i ⊆ closedGridInterval i := by
  unfold bin
  split
  · exact Subset.rfl
  · exact Ioc_subset_Icc_self

private theorem bin_cover {n : ℕ} (hn : 0 < n) (x : unitInterval) : ∃ i : Fin n, x ∈ bin i := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  by_cases hx : (x : ℝ) = 0
  · refine ⟨⟨0, hn⟩, ?_⟩
    simp only [bin, ↓reduceIte, closedGridInterval, Set.mem_Icc]
    change ((0 : ℕ) : ℝ) / n ≤ (x : ℝ) ∧ (x : ℝ) ≤ ((0 + 1 : ℕ) : ℝ) / n
    rw [hx]
    norm_num
  · have hx' : (x : ℝ) ∈ Ioc (((0 : ℕ) : ℝ) / n) ((n : ℝ) / n) := by
      simpa [hn'] using And.intro (lt_of_le_of_ne x.property.1 (Ne.symm hx)) x.property.2
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp
      (Ioc_subset_biUnion_Ioc n (fun k : ℕ => (k : ℝ) / n) hx')
    obtain ⟨hk, mem⟩ := Set.mem_iUnion.mp hk
    let i : Fin n := ⟨k, Finset.mem_range.mp hk⟩
    refine ⟨i, ?_⟩
    unfold bin
    split
    · exact ⟨mem.1.le, mem.2⟩
    · exact mem

private theorem bins_disjoint {n : ℕ} : Pairwise (fun i j : Fin n => Disjoint (bin i) (bin j)) := by
  suffices h : ∀ i j : Fin n, i < j → Disjoint (bin i) (bin j) by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact h i j hlt
    · exact (h j i hgt).symm
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  have hj' : j.val ≠ 0 := by change i.val < j.val at hij; omega
  have hix := (bin_subset_closed i hi).2
  rw [bin, if_neg hj'] at hj
  have hsep : (gridEdge n (i.val + 1) i.isLt : ℝ) ≤ (gridEdge n j.val j.isLt.le : ℝ) := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast Nat.succ_le_of_lt hij
  change (x : ℝ) ≤ (gridEdge n (i.val + 1) i.isLt : ℝ) at hix
  exact (not_lt_of_ge (hix.trans hsep)) hj.1

private theorem bin_volume_real {n : ℕ} (i : Fin n) : volume.real (bin i) = 1 / (n : ℝ) := by
  have hwidth : (gridEdge n (i.val + 1) i.isLt : ℝ) - (gridEdge n i.val i.isLt.le : ℝ) =
      1 / (n : ℝ) := by simp [gridEdge, add_div]
  unfold bin closedGridInterval
  split <;> simp [measureReal_def, hwidth]

private theorem sum_mass_inter_partition {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsFiniteMeasure μ] (s : Set Ω) (hs : MeasurableSet s)
    (f : ι → Set Ω) (hf : ∀ i, MeasurableSet (f i))
    (hd : Pairwise (fun i j => Disjoint (f i) (f j))) (hu : ∀ x, ∃ i, x ∈ f i) :
    ∑ i, μ.real (s ∩ f i) = μ.real s := by
  have hdis : Pairwise (fun i j => Disjoint (s ∩ f i) (s ∩ f j)) :=
    fun i j hij => (hd hij).mono inter_subset_right inter_subset_right
  rw [← measureReal_iUnion_fintype hdis (fun i => hs.inter (hf i))]
  congr 1
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact hi.1
  · intro hx
    obtain ⟨i, hi⟩ := hu x
    exact Set.mem_iUnion.mpr ⟨i, hx, hi⟩

private theorem closedGridInterval_dist {n : ℕ} {i : Fin n} {x y : unitInterval}
    (hx : x ∈ closedGridInterval i) (hy : y ∈ closedGridInterval i) : dist x y ≤ 1 / (n : ℝ) := by
  change |(x : ℝ) - (y : ℝ)| ≤ _
  have hwidth : (gridEdge n (i.val + 1) i.isLt : ℝ) - (gridEdge n i.val i.isLt.le : ℝ) =
      1 / (n : ℝ) := by simp [gridEdge, add_div]
  apply abs_le.mpr
  obtain ⟨hx₁, hx₂⟩ := hx
  obtain ⟨hy₁, hy₂⟩ := hy
  change (gridEdge n i.val _ : ℝ) ≤ (x : ℝ) at hx₁
  change (x : ℝ) ≤ (gridEdge n (i.val + 1) _ : ℝ) at hx₂
  change (gridEdge n i.val _ : ℝ) ≤ (y : ℝ) at hy₁
  change (y : ℝ) ≤ (gridEdge n (i.val + 1) _ : ℝ) at hy₂
  constructor <;> linarith

/-- If a coupling of two uniform marginals gives full measure to `K`, some
permutation of the equal grid has every closed selected square within sup-distance
`1/n` of `K`. The witness is a point of `K` in the very same grid cell. -/
theorem uniform_marginals_grid_matching {n : ℕ} (hn : 0 < n)
    (μ : Measure (unitInterval × unitInterval)) [IsProbabilityMeasure μ]
    (hx : μ.map Prod.fst = volume) (hy : μ.map Prod.snd = volume)
    (K : Set (unitInterval × unitInterval)) (hK : μ Kᶜ = 0) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, ∃ z ∈ K,
      z ∈ (closedGridInterval i ×ˢ closedGridInterval (σ i)) ∧
      ∀ p ∈ (closedGridInterval i ×ˢ closedGridInterval (σ i)), dist p z ≤ 1 / (n : ℝ) := by
  classical
  let r (i : Fin n) : Set (unitInterval × unitInterval) := Prod.fst ⁻¹' bin i
  let c (i : Fin n) : Set (unitInterval × unitInterval) := Prod.snd ⁻¹' bin i
  have mr i : MeasurableSet (r i) := (bin_measurable i).preimage measurable_fst
  have mc i : MeasurableSet (c i) := (bin_measurable i).preimage measurable_snd
  have dr : Pairwise (fun i j => Disjoint (r i) (r j)) :=
    fun _ _ h => (bins_disjoint h).preimage _
  have dc : Pairwise (fun i j => Disjoint (c i) (c j)) :=
    fun _ _ h => (bins_disjoint h).preimage _
  let a (i j : Fin n) := μ.real (r i ∩ c j)
  have row (i : Fin n) : ∑ j, a i j = 1 / (n : ℝ) := by
    change ∑ j, μ.real (r i ∩ c j) = _
    rw [sum_mass_inter_partition μ (r i) (mr i) c mc dc (fun p => bin_cover hn p.2)]
    calc μ.real (r i) = (μ.map Prod.fst).real (bin i) := by
           simp [r, measureReal_def, Measure.map_apply measurable_fst (bin_measurable i)]
         _ = _ := by rw [hx, bin_volume_real]
  have col (j : Fin n) : ∑ i, a i j = 1 / (n : ℝ) := by
    change ∑ i, μ.real (r i ∩ c j) = _
    simp_rw [inter_comm (r _) (c j)]
    rw [sum_mass_inter_partition μ (c j) (mc j) r mr dr (fun p => bin_cover hn p.1)]
    calc μ.real (c j) = (μ.map Prod.snd).real (bin j) := by
           simp [c, measureReal_def, Measure.map_apply measurable_snd (bin_measurable j)]
         _ = _ := by rw [hy, bin_volume_real]
  have hnp : 0 < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨σ, hσ⟩ := exists_perm_positive_of_balanced a (w := 1 / (n : ℝ)) (by positivity)
    (fun _ _ => ENNReal.toReal_nonneg) row col
  refine ⟨σ, fun i => ?_⟩
  have hit : ∃ z ∈ K, z ∈ r i ∩ c (σ i) := by
    by_contra h
    have hsub : r i ∩ c (σ i) ⊆ Kᶜ := fun z hz hmem => h ⟨z, hmem, hz⟩
    have hz := measure_mono_null hsub hK
    simpa [a, measureReal_def, hz] using hσ i
  obtain ⟨z, hz, hr, hc⟩ := hit
  have hcell : z ∈ (closedGridInterval i ×ˢ closedGridInterval (σ i)) :=
    ⟨bin_subset_closed i hr, bin_subset_closed (σ i) hc⟩
  refine ⟨z, hz, hcell, fun p hp => ?_⟩
  rw [Prod.dist_eq]
  exact max_le (closedGridInterval_dist hp.1 hcell.1) (closedGridInterval_dist hp.2 hcell.2)

/-- The endpoint set of an equal-grid permutation: one closed square in each
row and column of the unit square. -/
def permutationGrid {n : ℕ} (σ : Equiv.Perm (Fin n)) : Set (unitInterval × unitInterval) :=
  ⋃ i, closedGridInterval i ×ˢ closedGridInterval (σ i)

/-- The equal-grid transfer in set-inclusion form, with the sup metric on the square. -/
theorem exists_permutationGrid_subset_cthickening {n : ℕ} (hn : 0 < n)
    (μ : Measure (unitInterval × unitInterval)) [IsProbabilityMeasure μ]
    (hx : μ.map Prod.fst = volume) (hy : μ.map Prod.snd = volume)
    (K : Set (unitInterval × unitInterval)) (hK : μ Kᶜ = 0) :
    ∃ σ : Equiv.Perm (Fin n), permutationGrid σ ⊆ Metric.cthickening (1 / (n : ℝ)) K := by
  obtain ⟨σ, hσ⟩ := uniform_marginals_grid_matching hn μ hx hy K hK
  refine ⟨σ, fun p hp => ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
  obtain ⟨z, hz, _, hd⟩ := hσ i
  exact Metric.mem_cthickening_of_dist_le p z _ K hz (hd p hi)

end

end PermutationStrips
end Mod_Matching

section Mod_Shuffle

/-!
# The moving overlaps in the red–blue shuffle

Coordinates below are in units of a paired square's side.  The offset `h` pairs
red square `i` with blue square `i+h`.  The shell lemmas count parameter windows
*and* control the mass of the pairs in each window.  The overlap estimate is for
arbitrary measurable sections of the unit interval.
-/

open Set MeasureTheory
open scoped ENNReal

namespace PermutationStrips.Shuffle

/-- Signed separation of the blue and red sections at height `t`. -/
def displacement (t u h : ℝ) : ℝ := (2 - t) * h + 1 - (u + 1) * t

/-- The parameter giving the displacement `-s` for offset `h`. -/
noncomputable def sweep (t h s : ℝ) : ℝ := ((2 - t) * h + 1 + s) / t - 1

theorem displacement_sweep {t : ℝ} (ht : t ≠ 0) (h s : ℝ) :
    displacement t (sweep t h s) h = -s := by
  unfold displacement sweep
  field_simp
  ring

/-- Integer offsets for which the full shift window `0 ≤ s ≤ 1` fits in the shell. -/
noncomputable def offsets (U t : ℝ) : Finset ℤ :=
  Finset.Icc ⌈((U + 1) * t - 1) / (2 - t)⌉ ⌊((2 * U + 1) * t - 2) / (2 - t)⌋

theorem mem_offsets {U t : ℝ} {h : ℤ} (ht : 0 < t) (ht' : t ≤ 1/2) :
    h ∈ offsets U t ↔ U ≤ sweep t h 0 ∧ sweep t h 1 ≤ 2 * U := by
  have hden : 0 < 2 - t := by linarith
  rw [offsets, Finset.mem_Icc, Int.ceil_le, Int.le_floor]
  unfold sweep
  constructor
  · rintro ⟨h₁, h₂⟩
    have h₁' := (div_le_iff₀ hden).mp h₁
    have h₂' := (le_div_iff₀ hden).mp h₂
    constructor
    · apply le_sub_iff_add_le.mpr
      apply (le_div_iff₀ ht).mpr
      nlinarith
    · apply sub_le_iff_le_add.mpr
      apply (div_le_iff₀ ht).mpr
      nlinarith
  · rintro ⟨h₁, h₂⟩
    have h₁' := (le_div_iff₀ ht).mp (le_sub_iff_add_le.mp h₁)
    have h₂' := (div_le_iff₀ ht).mp (sub_le_iff_le_add.mp h₂)
    exact ⟨(div_le_iff₀ hden).mpr (by nlinarith),
      (le_div_iff₀ hden).mpr (by nlinarith)⟩

theorem sweep_mem_shell {U t : ℝ} {h : ℤ} (ht : 0 < t) (ht' : t ≤ 1/2)
    (hh : h ∈ offsets U t) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    sweep t h s ∈ Icc U (2*U) := by
  obtain ⟨hl, hr⟩ := (mem_offsets ht ht').mp hh
  have mono : Monotone (sweep t (h : ℝ)) := by
    intro x y hxy
    unfold sweep
    gcongr
  exact ⟨hl.trans (mono hs.1), (mono hs.2).trans hr⟩

theorem sweep_windows_separated {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2)
    {h j : ℤ} (hh : h < j) : sweep t h 1 < sweep t j 0 := by
  have hj : (h : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (show h + 1 ≤ j by omega)
  unfold sweep
  apply sub_lt_sub_right
  apply (div_lt_div_iff_of_pos_right ht).mpr
  nlinarith [mul_nonneg (show 0 ≤ 2 - t by linarith) (sub_nonneg.mpr hj)]

/-- At least `Ut/4` entire, mutually separated windows are available. -/
theorem offsets_card {U t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) (hUt : 8 ≤ U*t) :
    U*t/4 ≤ ((offsets U t).card : ℝ) := by
  let a := ((U+1)*t-1)/(2-t)
  let b := ((2*U+1)*t-2)/(2-t)
  have hden : 0 < 2-t := by linarith
  have hspan : U*t/4 ≤ b-a-1 := by
    dsimp [a,b]
    rw [div_sub_div_same]
    apply le_sub_iff_add_le.mpr
    apply (le_div_iff₀ hden).mpr
    nlinarith [mul_nonneg (show 0 ≤ U*t by linarith) ht.le]
  have hceil : (⌈a⌉ : ℝ) < a+1 := Int.ceil_lt_add_one a
  have hfloor : b < (⌊b⌋ : ℝ)+1 := Int.lt_floor_add_one b
  have hn : (0 : ℤ) ≤ ⌊b⌋+1-⌈a⌉ := by
    have : (0 : ℝ) ≤ (⌊b⌋ : ℝ)+1-(⌈a⌉ : ℝ) := by linarith
    exact_mod_cast this
  change U*t/4 ≤ ((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ)
  rw [Int.card_Icc]
  have hc : (((⌊b⌋+1-⌈a⌉).toNat : ℕ) : ℝ) = (⌊b⌋ : ℝ)+1-(⌈a⌉ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hn
  rw [hc]
  linarith

/-- The total rescaled red width participating at a given integer offset. -/
noncomputable def pairedWidth (u : ℝ) (h : ℤ) : ℝ := ((⌊u⌋ : ℝ)-h-1)/(2*u)

theorem pairedWidth_sweep {t U : ℝ} {h : ℤ} (ht : 0 < t) (ht' : t ≤ 1/2)
    (hU : 16 ≤ U) (hUt : 8 ≤ U*t) (hh : h ∈ offsets U t) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    1 ≤ h ∧ 1/8 ≤ pairedWidth (sweep t h s) h := by
  have hu := (sweep_mem_shell ht ht' hh hs).1
  have hl := ((mem_offsets ht ht').mp hh).1
  have hbase : (U+1)*t ≤ (2-t)*(h:ℝ)+1+0 := by
    exact (le_div_iff₀ ht).mp (le_sub_iff_add_le.mp hl)
  have hpos : 0 < (h : ℝ) := by
    by_contra! hneg
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2-t by linarith) hneg]
  have hi : (0:ℤ) < h := by exact_mod_cast hpos
  have hthree : 3*(h:ℝ) ≤ sweep t h s := by
    unfold sweep
    apply le_sub_iff_add_le.mpr
    apply (le_div_iff₀ ht).mpr
    nlinarith [mul_nonneg (show 0 ≤ 2-4*t by linarith) hpos.le, hs.1]
  refine ⟨by omega, ?_⟩
  unfold pairedWidth
  apply (le_div_iff₀ (show 0 < 2 * sweep t h s by linarith)).mpr
  linarith [Int.lt_floor_add_one (sweep t h s)]


/-- The overlap of a section with its translate by `-s`. -/
noncomputable def overlap (F : Set ℝ) (s : ℝ) : ℝ≥0∞ :=
  volume {x : ℝ | x ∈ F ∧ x+s ∈ F}

/-- The area under the positive-shift overlap curve counts the upper triangle
of pairs of section points. Lebesgue measure is unchanged by the shear
`(s,x) ↦ (x,x+s)`. -/
theorem overlap_pairs {F : Set ℝ} (hF : MeasurableSet F) (hunit : F ⊆ Icc 0 1) :
    (volume F)^2 ≤ 2 * ∫⁻ s in Icc (0 : ℝ) 1, overlap F s := by
  classical
  let μ : Measure ℝ := volume
  let A : Set (ℝ × ℝ) := {p | p.1 ∈ F ∧ p.2 ∈ F ∧ p.1 ≤ p.2}
  have hA : MeasurableSet A :=
    (hF.preimage measurable_fst).inter ((hF.preimage measurable_snd).inter
      (measurableSet_le measurable_fst measurable_snd))
  let T := fun z : ℝ × ℝ => (z.2, z.2+z.1)
  have hT := measurePreserving_prod_add_swap μ μ
  have hpre : MeasurableSet (T ⁻¹' A) := hA.preimage hT.measurable
  have heq : μ.prod μ A = ∫⁻ s in Icc (0 : ℝ) 1, overlap F s := by
    calc
      μ.prod μ A = μ.prod μ (T ⁻¹' A) :=
        (hT.measure_preimage hA.nullMeasurableSet).symm
      _ = ∫⁻ s, μ (Prod.mk s ⁻¹' (T ⁻¹' A)) := Measure.prod_apply hpre
      _ = ∫⁻ s, (Icc (0 : ℝ) 1).indicator (overlap F) s := by
        apply lintegral_congr
        intro s
        by_cases hs : s ∈ Icc (0 : ℝ) 1
        · rw [indicator_of_mem hs]
          apply congrArg μ
          ext x
          change (x ∈ F ∧ x+s ∈ F ∧ x ≤ x+s) ↔ x ∈ F ∧ x+s ∈ F
          constructor
          · rintro ⟨hx,hy,-⟩
            exact ⟨hx,hy⟩
          · rintro ⟨hx,hy⟩
            exact ⟨hx,hy,by linarith [hs.1]⟩
        · rw [indicator_of_notMem hs]
          have he : Prod.mk s ⁻¹' (T ⁻¹' A) = ∅ := by
            apply Set.eq_empty_iff_forall_notMem.mpr
            intro x hx
            change x ∈ F ∧ x+s ∈ F ∧ x ≤ x+s at hx
            exact hs ⟨by linarith [hx.2.2], by linarith [(hunit hx.1).1, (hunit hx.2.1).2]⟩
          rw [he, measure_empty]
      _ = _ := lintegral_indicator measurableSet_Icc _
  have hcover : F ×ˢ F ⊆ A ∪ Prod.swap ⁻¹' A := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    rcases le_total x y with h|h
    · exact Or.inl ⟨hx,hy,h⟩
    · exact Or.inr ⟨hy,hx,h⟩
  calc
    (volume F)^2 = μ.prod μ (F ×ˢ F) := by simp [μ, pow_two]
    _ ≤ μ.prod μ (A ∪ Prod.swap ⁻¹' A) := measure_mono hcover
    _ ≤ μ.prod μ A + μ.prod μ (Prod.swap ⁻¹' A) := measure_union_le _ _
    _ = 2 * ∫⁻ s in Icc (0 : ℝ) 1, overlap F s := by
      rw [Measure.measurePreserving_swap.measure_preimage hA.nullMeasurableSet, heq, two_mul]


theorem measurable_overlap {F : Set ℝ} (hF : MeasurableSet F) : Measurable (overlap F) := by
  let A : Set (ℝ × ℝ) := {p | p.2 ∈ F ∧ p.2+p.1 ∈ F}
  have hA : MeasurableSet A :=
    (hF.preimage measurable_snd).inter (hF.preimage (measurable_snd.add measurable_fst))
  exact measurable_measure_prodMk_left hA

theorem overlap_interval {F : Set ℝ} (hF : MeasurableSet F) (hunit : F ⊆ Icc 0 1) :
    (volume F).toReal^2 ≤ 2 * ∫ s in (0 : ℝ)..1, (overlap F s).toReal := by
  have hbound (s : ℝ) : overlap F s ≤ 1 := by
    calc
      overlap F s ≤ volume F := measure_mono (fun x hx => hx.1)
      _ ≤ volume (Icc (0:ℝ) 1) := measure_mono hunit
      _ = 1 := by simp
  have hint : (∫⁻ s in Icc (0:ℝ) 1, overlap F s) ≤ 1 := by
    calc
      _ ≤ ∫⁻ s in Icc (0:ℝ) 1, (1 : ℝ≥0∞) := lintegral_mono hbound
      _ = 1 := by simp
  have hp := ENNReal.toReal_mono (show 2 * (∫⁻ s in Icc (0:ℝ) 1, overlap F s) ≠ ∞ by
    exact ENNReal.mul_ne_top (by norm_num) (ne_top_of_le_ne_top (by norm_num) hint))
      (overlap_pairs hF hunit)
  rw [intervalIntegral.integral_of_le (by norm_num), restrict_Ioc_eq_restrict_Icc,
    integral_toReal (measurable_overlap hF).aemeasurable
      (Filter.Eventually.of_forall fun s => lt_of_le_of_lt (hbound s) (by norm_num))]
  simpa using hp

/-- Exact integral of translated overlap in one full scale sweep. -/
theorem sweep_integral (F : Set ℝ) {t : ℝ} (ht : 0 < t) (h : ℤ) :
    t * (∫ u in sweep t h 0..sweep t h 1, (overlap F (-displacement t u h)).toReal) =
      ∫ s in (0:ℝ)..1, (overlap F s).toReal := by
  let c := t-(2-t)*(h:ℝ)-1
  have harg (u : ℝ) : -displacement t u h = t*u+c := by
    dsimp [displacement, c]; ring
  have hlim (s : ℝ) : t*sweep t h s+c=s := by
    dsimp [sweep,c]
    field_simp
    ring
  simp_rw [harg]
  simpa only [hlim] using intervalIntegral.mul_integral_comp_mul_add
    (a := sweep t h 0) (b := sweep t h 1) (f := fun s => (overlap F s).toReal) t c

/-- The average overlap certified by the disjoint windows.  The factor `1/8`
is a lower bound on the total red width in each of these windows. The factor
`1/U` is the density of the uniform distribution on `[U,2U]`. -/
noncomputable def certifiedSaving (F : Set ℝ) (U t : ℝ) : ℝ :=
  (∑ h ∈ offsets U t, ∫ u in sweep t h 0..sweep t h 1,
    (overlap F (-displacement t u h)).toReal) / (8*U)

/-- The paper's quadratic scale-averaging estimate for the certified pairs.
Only measurability and containment in the unit interval are required of `F`. -/
theorem certifiedSaving_lower {F : Set ℝ} (hF : MeasurableSet F) (hunit : F ⊆ Icc 0 1)
    {U t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) (hU : 16 ≤ U) (hUt : 8 ≤ U*t) :
    (volume F).toReal^2 / 64 ≤ certifiedSaving F U t := by
  let I := ∫ s in (0:ℝ)..1, (overlap F s).toReal
  have hI : (volume F).toReal^2 ≤ 2*I := overlap_interval hF hunit
  have hIn : 0 ≤ I := by nlinarith [sq_nonneg (volume F).toReal]
  have hn := offsets_card ht ht' hUt
  have hs (h : ℤ) : (∫ u in sweep t h 0..sweep t h 1,
      (overlap F (-displacement t u h)).toReal) = I/t := by
    apply (eq_div_iff ht.ne').mpr
    rw [mul_comm]
    exact sweep_integral F ht h
  unfold certifiedSaving
  simp_rw [hs]
  rw [Finset.sum_const, nsmul_eq_mul]
  apply (le_div_iff₀ (by positivity : 0 < 8*U)).mpr
  rw [← mul_div_assoc]
  apply (le_div_iff₀ ht).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hn) hIn,
    mul_nonneg (sub_nonneg.mpr hI) (show 0 ≤ U*t by linarith)]

/-- Positions of the unit-width children before rescaling the outer square.
Only the final, possibly longer, red and blue children are excluded. -/
def redStart (t u i : ℝ) : ℝ := (1-t)*(2*i)+t*(u+i)
def blueStart (t i : ℝ) : ℝ := (1-t)*(2*i+1)+t*i

def translated (F : Set ℝ) (a : ℝ) : Set ℝ := {x | x-a ∈ F}

theorem blue_sub_red (t u i h : ℝ) :
    blueStart t (i+h) - redStart t u i = displacement t u h := by
  unfold blueStart redStart displacement; ring

/-- The full red/blue intersection of the unit-width children. The omitted
last child in each color can only enlarge the geometric saving. -/
noncomputable def regularIntersection (F : Set ℝ) (t u : ℝ) : Set ℝ :=
  (⋃ i ∈ Finset.Icc (0:ℤ) (⌊u⌋-2), translated F (redStart t u i)) ∩
  (⋃ i ∈ Finset.Icc (0:ℤ) (⌊u⌋-2), translated F (blueStart t i))

private theorem translated_pair (F : Set ℝ) (t u : ℝ) (i h : ℤ) :
    volume (translated F (redStart t u i) ∩ translated F (blueStart t (i+h))) =
      overlap F (-displacement t u h) := by
  let r := redStart t u i
  have he : translated F (redStart t u i) ∩ translated F (blueStart t (i+h)) =
      (fun x : ℝ => x + (-r)) ⁻¹' {x : ℝ | x ∈ F ∧ x+(-displacement t u h) ∈ F} := by
    ext x
    have hb := blue_sub_red t u i h
    have hdiff : x - blueStart t (↑i+↑h) = x + (-r) + -displacement t u h := by dsimp [r]; linarith
    simp only [translated, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage, sub_eq_add_neg] at *
    rw [← hdiff]
  rw [he,measure_preimage_add_right]
  rfl

private theorem red_disjoint {F : Set ℝ} (hunit : F ⊆ Icc 0 1) {t : ℝ}
    (ht' : t ≤ 1/2) (u : ℝ) {i j : ℤ} (hij : i < j) :
    Disjoint (translated F (redStart t u i)) (translated F (redStart t u j)) := by
  apply Set.disjoint_left.mpr
  intro x hi hj
  have hx := (hunit hi).2
  have hy := (hunit hj).1
  have hgap : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast (show i+1≤j by omega)
  dsimp [redStart] at hx hy
  nlinarith [mul_nonneg (show 0 ≤ 2-t by linarith) (sub_nonneg.mpr hgap)]

/-- Disjoint matched pairs give a lower bound for the actual red/blue
intersection, not only for the overlap function of a single pair. -/
theorem regular_intersection_lower {F : Set ℝ} (hF : MeasurableSet F)
    (hunit : F ⊆ Icc 0 1) {t u : ℝ} (ht' : t ≤ 1/2) {h : ℤ} (hh : 1 ≤ h) :
    (((⌊u⌋-h-1).toNat : ℕ) : ℝ≥0∞) * overlap F (-displacement t u h) ≤
      volume (regularIntersection F t u) := by
  classical
  let inds := Finset.Icc (0:ℤ) (⌊u⌋-h-2)
  let pair := fun i : ℤ => translated F (redStart t u i) ∩ translated F (blueStart t (i+h))
  have hd : (inds : Set ℤ).PairwiseDisjoint pair := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact (red_disjoint hunit ht' u hlt).mono inter_subset_left inter_subset_left
    · exact (red_disjoint hunit ht' u hgt).symm.mono inter_subset_left inter_subset_left
  have hm : ∀ i ∈ inds, MeasurableSet (pair i) := by
    intro i _
    exact (hF.preimage (measurable_id.sub_const _)).inter (hF.preimage (measurable_id.sub_const _))
  have hsub : (⋃ i ∈ inds, pair i) ⊆ regularIntersection F t u := by
    intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨i,hi,hr,hb⟩
    have hi' := Finset.mem_Icc.mp hi
    refine ⟨Set.mem_iUnion₂.mpr ⟨i,Finset.mem_Icc.mpr ⟨hi'.1, by omega⟩,hr⟩,
      Set.mem_iUnion₂.mpr ⟨i+h,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩⟩
    simpa using hb
  have hc : inds.card = (⌊u⌋-h-1).toNat := by
    dsimp [inds]
    rw [Int.card_Icc]
    congr 1
    omega
  calc
    _ = (∑ i ∈ inds, volume (pair i)) := by
      simp [pair, translated_pair, hc, nsmul_eq_mul]
    _ = volume (⋃ i ∈ inds, pair i) := (measure_biUnion_finset hd hm).symm
    _ ≤ _ := measure_mono hsub

/-- Length of the common regular red and blue sections after rescaling by
the side factor `1/(2u)`. -/
noncomputable def regularSaving (F : Set ℝ) (t u : ℝ) : ℝ :=
  (volume (regularIntersection F t u)).toReal / (2*u)

/-- Joint measurability when the inner section, height and scale all vary. -/
theorem measurable_regularSaving_family {α : Type*} [MeasurableSpace α]
    {F : α → Set ℝ} (hF : MeasurableSet {p : α × ℝ | p.2 ∈ F p.1})
    {T U : α → ℝ} (hT : Measurable T) (hU : Measurable U) :
    Measurable (fun a => regularSaving (F a) (T a) (U a)) := by
  have hc (f : ℤ → α × ℝ → ℝ) (hf : ∀ i, Measurable (f i)) :
      MeasurableSet {z : α × ℝ | z.2 ∈
        ⋃ i ∈ Finset.Icc (0:ℤ) (⌊U z.1⌋-2), translated (F z.1) (f i z)} := by
    have he : {z : α × ℝ | z.2 ∈ ⋃ i ∈ Finset.Icc (0:ℤ) (⌊U z.1⌋-2),
        translated (F z.1) (f i z)} =
        ⋃ i : ℤ, {z : α × ℝ | 0 ≤ i ∧ (i+2 : ℤ) ≤ ⌊U z.1⌋ ∧ z.2-f i z ∈ F z.1} := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_Icc, translated]
      constructor
      · rintro ⟨i,⟨hi,hi'⟩,hx⟩
        exact ⟨i,hi,by omega,hx⟩
      · rintro ⟨i,hi,hi',hx⟩
        exact ⟨i,⟨hi,by omega⟩,hx⟩
    rw [he]
    apply MeasurableSet.iUnion
    intro i
    exact (MeasurableSet.const _).inter ((measurableSet_le measurable_const
      (Int.measurable_floor.comp (hU.comp measurable_fst))).inter
        (hF.preimage (measurable_fst.prodMk (measurable_snd.sub (hf i)))))
  have hreg : MeasurableSet {z : α × ℝ | z.2 ∈ regularIntersection (F z.1) (T z.1) (U z.1)} :=
    (hc (fun i z => redStart (T z.1) (U z.1) i) (by intro i; unfold redStart; fun_prop)).inter
      (hc (fun i z => blueStart (T z.1) i) (by intro i; unfold blueStart; fun_prop))
  have hm : Measurable (fun a => volume (regularIntersection (F a) (T a) (U a))) :=
    measurable_measure_prodMk_left hreg
  exact hm.ennreal_toReal.div (measurable_const.mul hU)

private theorem measurable_regularSaving {F : Set ℝ} (hF : MeasurableSet F) (t : ℝ) :
    Measurable (regularSaving F t) :=
  measurable_regularSaving_family (F := fun _ : ℝ => F) (T := fun _ => t) (U := id)
    (hF.preimage measurable_snd) measurable_const measurable_id

private theorem regular_measure_bound {F : Set ℝ} (hunit : F ⊆ Icc 0 1) (t u : ℝ) :
    volume (regularIntersection F t u) ≤ ((Finset.Icc (0:ℤ) (⌊u⌋-2)).card : ℝ≥0∞) := by
  let K := Finset.Icc (0:ℤ) (⌊u⌋-2)
  calc
    _ ≤ volume (⋃ i ∈ K, translated F (redStart t u i)) := measure_mono inter_subset_left
    _ ≤ ∑ i ∈ K, volume (translated F (redStart t u i)) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ K, (1:ℝ≥0∞) := by
      apply Finset.sum_le_sum
      intro i _
      have he : translated F (redStart t u i) = (fun x : ℝ => x + -redStart t u i) ⁻¹' F := by
        ext x
        simp only [translated, sub_eq_add_neg, Set.mem_preimage, Set.mem_setOf_eq]
      rw [he, measure_preimage_add_right]
      exact (measure_mono hunit).trans (by simp)
    _ = _ := by simp [K]

private theorem integrableOn_regularSaving {F : Set ℝ} (hF : MeasurableSet F)
    (hunit : F ⊆ Icc 0 1) (t : ℝ) {U : ℝ} (hU : 16 ≤ U) :
    IntegrableOn (regularSaving F t) (Icc U (2*U)) := by
  let N := (Finset.Icc (0:ℤ) (⌊2*U⌋-2)).card
  refine IntegrableOn.of_bound (measure_Icc_lt_top) (measurable_regularSaving hF t).aestronglyMeasurable
    (N:ℝ) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with u hu
  have hc : (Finset.Icc (0:ℤ) (⌊u⌋-2)).card ≤ N :=
    Finset.card_le_card (Finset.Icc_subset_Icc_right (sub_le_sub_right (Int.floor_mono hu.2) 2))
  have hm : (volume (regularIntersection F t u)).toReal ≤ N := by
    simpa using ENNReal.toReal_mono (by simp : (N:ℝ≥0∞) ≠ ∞)
      ((regular_measure_bound hunit t u).trans (by exact_mod_cast hc))
  have hu' : 1 ≤ 2*u := by linarith [hu.1]
  simp only [regularSaving, Real.norm_eq_abs, abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg (by linarith : 0 ≤ 2*u))]
  exact (div_le_self ENNReal.toReal_nonneg hu').trans hm

theorem saving_on_window {F : Set ℝ} (hF : MeasurableSet F) (hunit : F ⊆ Icc 0 1)
    {U t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) (hU : 16 ≤ U) (hUt : 8 ≤ U*t)
    {h : ℤ} (hh : h ∈ offsets U t) {u : ℝ} (hu : u ∈ Icc (sweep t h 0) (sweep t h 1)) :
    (overlap F (-displacement t u h)).toReal / 8 ≤ regularSaving F t u := by
  let s := -displacement t u h
  have hs : s ∈ Icc (0:ℝ) 1 := by
    have h₀ := (div_le_iff₀ ht).mp (sub_le_iff_le_add.mp hu.1)
    have h₁ := (le_div_iff₀ ht).mp (le_sub_iff_add_le.mp hu.2)
    dsimp [s,displacement]
    constructor <;> nlinarith
  have he : sweep t h s = u := by dsimp [s, sweep, displacement]; field_simp; ring
  have hp := pairedWidth_sweep ht ht' hU hUt hh hs
  rw [he] at hp
  have hu' : 0 < u := by
    have hz := (sweep_mem_shell ht ht' hh hs).1
    rw [he] at hz
    linarith
  have hgeom := regular_intersection_lower hF hunit ht' hp.1 (u := u)
  have hreal := ENNReal.toReal_mono (ne_top_of_le_ne_top (by simp) (regular_measure_bound hunit t u)) hgeom
  have hfloor : (0:ℤ) ≤ ⌊u⌋-h-1 := by
    have hx := (le_div_iff₀ (by linarith : 0 < 2*u)).mp hp.2
    exact_mod_cast (show (0:ℝ) ≤ (⌊u⌋:ℝ)-(h:ℝ)-1 by linarith)
  have hcast : ((((⌊u⌋-h-1).toNat):ℕ):ℝ) = (⌊u⌋:ℝ)-(h:ℝ)-1 := by
    exact_mod_cast Int.toNat_of_nonneg hfloor
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, hcast] at hreal
  have hx := (le_div_iff₀ (by linarith : 0 < 2*u)).mp hp.2
  unfold regularSaving
  apply (le_div_iff₀ (by linarith : 0 < 2*u)).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (ENNReal.toReal_nonneg (a:=overlap F s))]

/-- The actual mean red/blue intersection in the complete parameter shell.
This counts only the regular children, so it already gives the required saving
before including the two possibly longer final children. -/
theorem shell_average {F : Set ℝ} (hF : MeasurableSet F) (hunit : F ⊆ Icc 0 1)
    {U t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) (hU : 16 ≤ U) (hUt : 8 ≤ U*t) :
    (volume F).toReal^2 / 64 ≤
      (∫ u in Icc U (2*U), regularSaving F t u) / U := by
  classical
  let W := fun h : ℤ => Icc (sweep t h 0) (sweep t h 1)
  have hw (h : ℤ) (hh : h ∈ offsets U t) : W h ⊆ Icc U (2*U) := by
    obtain ⟨hl,hr⟩ := (mem_offsets ht ht').mp hh
    exact fun _ hx => ⟨hl.trans hx.1,hx.2.trans hr⟩
  have hi := integrableOn_regularSaving hF hunit t hU
  have hwi (h : ℤ) (hh : h ∈ offsets U t) := hi.mono_set (hw h hh)
  have hd : ((offsets U t):Set ℤ).PairwiseDisjoint W := by
    intro h _ j _ hne
    apply Set.disjoint_left.mpr
    intro u hu hv
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · linarith [(sweep_windows_separated ht ht' hlt), hu.2, hv.1]
    · linarith [(sweep_windows_separated ht ht' hgt), hv.2, hu.1]
  have hsum : (∑ h ∈ offsets U t, ∫ u in W h,
      (overlap F (-displacement t u h)).toReal / 8) ≤
      ∫ u in Icc U (2*U), regularSaving F t u := by
    calc
      _ ≤ ∑ h ∈ offsets U t, ∫ u in W h, regularSaving F t u := by
        apply Finset.sum_le_sum
        intro h hh
        refine setIntegral_mono_on ?_ (hwi h hh) measurableSet_Icc ?_
        · refine IntegrableOn.of_bound measure_Icc_lt_top ?_ 1 ?_
          · have hm : Measurable (fun u : ℝ => -displacement t u h) := by unfold displacement; fun_prop
            exact ((measurable_overlap hF).ennreal_toReal.comp hm).div_const 8 |>.aestronglyMeasurable
          · filter_upwards with u
            have hm : overlap F (-displacement t u h) ≤ 1 :=
              (measure_mono (show {x:ℝ | x∈F ∧ x+-displacement t u h ∈ F} ⊆ Icc 0 1 from
                fun _ hx => hunit hx.1)).trans (by simp)
            have hx := ENNReal.toReal_mono (by simp) hm
            simp only [Real.norm_eq_abs, abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg (by norm_num : (0:ℝ)≤8))]
            simpa using (show (overlap F (-displacement t u h)).toReal/8 ≤ (1:ℝ) by
              simp at hx; linarith)
        · exact fun u hu => saving_on_window hF hunit ht ht' hU hUt hh hu
      _ = ∫ u in ⋃ h ∈ offsets U t, W h, regularSaving F t u :=
        (integral_biUnion_finset _ (fun _ _ => measurableSet_Icc) hd hwi).symm
      _ ≤ _ := setIntegral_mono_set hi (by
        filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with u hu
        exact div_nonneg ENNReal.toReal_nonneg (by linarith [hu.1] : 0≤2*u))
        (Filter.Eventually.of_forall (by
          intro u hu
          obtain ⟨h,hh,hz⟩ := Set.mem_iUnion₂.mp hu
          exact hw h hh hz))
  have he (h : ℤ) : (∫ u in W h, (overlap F (-displacement t u h)).toReal / 8) =
      (∫ u in sweep t h 0..sweep t h 1, (overlap F (-displacement t u h)).toReal)/8 := by
    have horder : sweep t h 0 ≤ sweep t h 1 := by unfold sweep; gcongr; norm_num
    rw [intervalIntegral.integral_of_le horder, restrict_Ioc_eq_restrict_Icc, ← integral_div]
  simp_rw [he] at hsum
  rw [← Finset.sum_div] at hsum
  have H := certifiedSaving_lower hF hunit ht ht' hU hUt
  unfold certifiedSaving at H
  apply (le_div_iff₀ (by linarith : 0 < U)).mpr
  have H' := (le_div_iff₀ (by linarith : 0 < 8*U)).mp H
  linarith

end PermutationStrips.Shuffle
end Mod_Shuffle

section Mod_Pattern

/-!
# Finite permutation patterns

Each component matches two intervals of the same positive width. Right-closed
intervals encode exact partitions of `(0,1]`, while the planar carrier includes
all edges of its squares.
-/

open Set MeasureTheory
open scoped Interval BigOperators

namespace PermutationStrips

structure Pattern (ι : Type*) where
  x : ι → ℝ
  y : ι → ℝ
  w : ι → ℝ
  wpos : ∀ i, 0 < w i
  x_cover : (⋃ i, Ioc (x i) (x i + w i)) = Ioc 0 1
  y_cover : (⋃ i, Ioc (y i) (y i + w i)) = Ioc 0 1
  x_disjoint : Pairwise fun i j => Disjoint (Ioc (x i) (x i + w i)) (Ioc (x j) (x j + w j))
  y_disjoint : Pairwise fun i j => Disjoint (Ioc (y i) (y i + w i)) (Ioc (y j) (y j + w j))

/-- Horizontal position of the segment with endpoint pair `p` at height `t`. -/
def projection (t : ℝ) (p : ℝ × ℝ) : ℝ := (1-t)*p.1 + t*p.2

namespace Pattern

def carrier {ι : Type*} (P : Pattern ι) : Set (ℝ × ℝ) :=
  ⋃ i, Icc (P.x i) (P.x i + P.w i) ×ˢ Icc (P.y i) (P.y i + P.w i)

def sectionAt {ι : Type*} (P : Pattern ι) (t : ℝ) : Set ℝ := projection t '' P.carrier

/-- Area computed by the horizontal sections of the strip union. -/
noncomputable def area {ι : Type*} (P : Pattern ι) : ℝ :=
  ∫ t in (0 : ℝ)..1, volume.real (P.sectionAt t)

def start {ι : Type*} (P : Pattern ι) (t : ℝ) (i : ι) := projection t (P.x i,P.y i)

theorem sectionAt_eq {ι : Type*} (P : Pattern ι) {t : ℝ} (ht : t ∈ Icc 0 1) :
    P.sectionAt t = ⋃ i, Icc (P.start t i) (P.start t i + P.w i) := by
  ext z
  constructor
  · rintro ⟨⟨a,b⟩, hp, rfl⟩
    obtain ⟨i, ⟨⟨ha,ha'⟩, hb,hb'⟩⟩ := Set.mem_iUnion.mp hp
    refine Set.mem_iUnion.mpr ⟨i, ?_, ?_⟩ <;> unfold start projection
    · exact add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left hb ht.1)
    · have h := add_le_add (mul_le_mul_of_nonneg_left ha' (sub_nonneg.mpr ht.2))
          (mul_le_mul_of_nonneg_left hb' ht.1)
      dsimp at *
      linarith
  · intro hz
    obtain ⟨i, hl,hr⟩ := Set.mem_iUnion.mp hz
    let e := z - P.start t i
    have h₁ : 0 ≤ e := sub_nonneg.mpr hl
    have h₂ : e ≤ P.w i := by dsimp [e]; linarith
    refine ⟨(P.x i+e, P.y i+e), Set.mem_iUnion.mpr ⟨i, ⟨by constructor <;> linarith,
      by constructor <;> linarith⟩⟩, ?_⟩
    dsimp [e, start, projection]
    ring

/-- Finite union of closed intervals for the section, hence measurability. -/
theorem measurableSet_sectionAt {ι : Type*} [Finite ι] (P : Pattern ι) {t : ℝ}
    (ht : t ∈ Icc 0 1) : MeasurableSet (P.sectionAt t) := by
  classical
  rw [P.sectionAt_eq ht]
  exact MeasurableSet.iUnion fun _ => measurableSet_Icc

/-- Equal-grid intervals start at these coordinates. -/
noncomputable def gridStart {n : ℕ} (i : Fin n) : ℝ := i.val / (n : ℝ)

private theorem grid_cover {n : ℕ} (hn : 0 < n) :
    (⋃ i : Fin n, Ioc (gridStart i) (gridStart i + 1 / n)) = Ioc 0 1 := by
  have npos : 0 < (n : ℝ) := by exact_mod_cast hn
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    have h : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    exact ⟨lt_of_le_of_lt (by unfold gridStart; positivity) hi.1, hi.2.trans (by
      rw [gridStart, ← add_div]; exact (div_le_one npos).2 h)⟩
  · intro hx
    have hx' : x ∈ Ioc (((0 : ℕ) : ℝ)/n) ((n : ℝ)/n) := by simpa [npos.ne'] using hx
    obtain ⟨k, h⟩ := Set.mem_iUnion.mp (Ioc_subset_biUnion_Ioc n (fun k : ℕ => (k : ℝ)/n) hx')
    obtain ⟨hk, hi⟩ := Set.mem_iUnion.mp h
    exact Set.mem_iUnion.mpr ⟨⟨k,Finset.mem_range.mp hk⟩, by simpa [gridStart, add_div] using hi⟩

private theorem grid_disjoint {n : ℕ} :
    Pairwise fun i j : Fin n => Disjoint (Ioc (gridStart i) (gridStart i + 1/n))
      (Ioc (gridStart j) (gridStart j + 1/n)) := by
  have h {i j : Fin n} (hij : i < j) : gridStart i + 1/n ≤ gridStart j := by
    rw [gridStart, gridStart, ← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast hij
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  rcases lt_or_gt_of_ne hij with hlt|hgt
  · exact (not_lt_of_ge (hi.2.trans (h hlt))) hj.1
  · exact (not_lt_of_ge (hj.2.trans (h hgt))) hi.1

/-- The pattern selected by an equal-grid permutation. -/
noncomputable def equalGrid {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) : Pattern (Fin n) where
  x := gridStart
  y := fun i => gridStart (σ i)
  w := fun _ => 1 / (n : ℝ)
  wpos := fun _ => by positivity
  x_cover := grid_cover hn
  y_cover := (σ.surjective.iUnion_comp (fun i => Ioc (gridStart i) (gridStart i + 1/n))).trans (grid_cover hn)
  x_disjoint := grid_disjoint
  y_disjoint := fun _ _ h => grid_disjoint (σ.injective.ne h)

theorem axis_subset {ι : Type*} (a w : ι → ℝ)
    (cover : (⋃ i, Ioc (a i) (a i + w i)) = Ioc 0 1) (i : ι) :
    Ioc (a i) (a i + w i) ⊆ Ioc 0 1 := by
  rw [← cover]
  exact subset_iUnion (fun j => Ioc (a j) (a j + w j)) i

theorem axis_bounds {ι : Type*} (a w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (cover : (⋃ i, Ioc (a i) (a i + w i)) = Ioc 0 1) (i : ι) :
    0 ≤ a i ∧ a i + w i ≤ 1 :=
  ((Ioc_subset_Ioc_iff (by linarith [hw i] : a i < a i + w i)).mp
    (axis_subset a w cover i)).symm

theorem sum_overlap {ι : Type*} [Fintype ι] (a w : ι → ℝ)
    (cover : (⋃ i, Ioc (a i) (a i + w i)) = Ioc 0 1)
    (disj : Pairwise (fun i j => Disjoint (Ioc (a i) (a i + w i)) (Ioc (a j) (a j + w j))))
    {l r : ℝ} (hB : Ioc l r ⊆ Ioc 0 1) :
    ∑ i, volume.real (Ioc l r ∩ Ioc (a i) (a i + w i)) = volume.real (Ioc l r) := by
  have hd : Pairwise fun i j => Disjoint (Ioc l r ∩ Ioc (a i) (a i + w i))
      (Ioc l r ∩ Ioc (a j) (a j + w j)) :=
    fun _ _ h => (disj h).mono inter_subset_right inter_subset_right
  rw [← measureReal_iUnion_fintype hd (fun _ => measurableSet_Ioc.inter measurableSet_Ioc)
      (fun _ => ne_top_of_le_ne_top measure_Ioc_lt_top.ne (measure_mono inter_subset_right)),
    ← inter_iUnion, cover, inter_eq_left.mpr hB]

/-- At every height the projected pattern is contained in the unit interval. -/
theorem sectionAt_subset_unit {ι : Type*} (P : Pattern ι) {t : ℝ} (ht : t ∈ Icc 0 1) :
    P.sectionAt t ⊆ Icc 0 1 := by
  rintro z ⟨⟨a,b⟩, hp, rfl⟩
  obtain ⟨i, ⟨ha, hb⟩⟩ := mem_iUnion.mp hp
  have x := axis_bounds P.x P.w P.wpos P.x_cover i
  have y := axis_bounds P.y P.w P.wpos P.y_cover i
  have ba : a ∈ Icc (0 : ℝ) 1 := ⟨x.1.trans ha.1,ha.2.trans x.2⟩
  have bb : b ∈ Icc (0 : ℝ) 1 := ⟨y.1.trans hb.1,hb.2.trans y.2⟩
  unfold projection
  constructor
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ba.1) (mul_nonneg ht.1 bb.1)
  · dsimp
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ba.2),
      mul_nonneg ht.1 (sub_nonneg.mpr bb.2)]

theorem section_length_le_one {ι : Type*} (P : Pattern ι) {t : ℝ} (ht : t ∈ Icc 0 1) :
    volume.real (P.sectionAt t) ≤ 1 := by
  calc
    _ ≤ volume.real (Icc (0:ℝ) 1) := measureReal_mono (P.sectionAt_subset_unit ht) measure_Icc_lt_top.ne
    _ = _ := by simp

theorem isCompact_sectionAt {ι : Type*} [Finite ι] (P : Pattern ι) {t : ℝ}
    (ht : t ∈ Icc 0 1) : IsCompact (P.sectionAt t) := by
  rw [P.sectionAt_eq ht]
  exact isCompact_iUnion fun _ => isCompact_Icc

theorem sum_width {ι : Type*} [Fintype ι] (P : Pattern ι) : ∑ i, P.w i = 1 := by
  have len i : volume.real (Ioc (P.x i) (P.x i + P.w i)) = P.w i := by
    rw [Real.volume_real_Ioc_of_le (by linarith [P.wpos i])]; ring
  rw [← (by simp : volume.real (Ioc (0:ℝ) 1) = 1), ← P.x_cover,
    measureReal_iUnion_fintype P.x_disjoint (fun _ => measurableSet_Ioc) (fun _ => measure_Ioc_lt_top.ne)]
  simp [len]

theorem measurable_length_Icc_indicator {ι : Type*} [Finite ι] (P : Pattern ι) :
    Measurable ((Icc (0:ℝ) 1).indicator (fun t => volume.real (P.sectionAt t))) := by
  let V (t : ℝ) := ⋃ i, Icc (P.start t i) (P.start t i + P.w i)
  have hB : MeasurableSet {z : ℝ × ℝ | z.2 ∈ V z.1} := by
    have he : {z : ℝ × ℝ | z.2 ∈ V z.1} =
        ⋃ i, {z : ℝ × ℝ | P.start z.1 i ≤ z.2 ∧ z.2 ≤ P.start z.1 i + P.w i} := by
      ext z; simp [V]
    rw [he]; apply MeasurableSet.iUnion; intro i
    exact (measurableSet_le (by unfold start projection; fun_prop) measurable_snd).inter
      (measurableSet_le measurable_snd (by unfold start projection; fun_prop))
  have hm : Measurable (fun t => volume.real (V t)) :=
    (measurable_measure_prodMk_left hB).ennreal_toReal
  have he : (Icc (0:ℝ) 1).indicator (fun t => volume.real (P.sectionAt t)) =
      (Icc (0:ℝ) 1).indicator (fun t => volume.real (V t)) := by
    ext t
    by_cases ht : t ∈ Icc (0:ℝ) 1 <;> simp [ht, V, P.sectionAt_eq]
  rw [he]
  exact hm.indicator measurableSet_Icc

theorem intervalIntegrable_length {ι : Type*} [Finite ι] (P : Pattern ι) :
    IntervalIntegrable (fun t => volume.real (P.sectionAt t)) volume 0 1 := by
  let f := (Icc (0:ℝ) 1).indicator (fun t => volume.real (P.sectionAt t))
  have he (t : ℝ) (ht : t ∈ Ioc 0 1) : f t = volume.real (P.sectionAt t) :=
    indicator_of_mem (Ioc_subset_Icc_self ht) _
  have hi : IntegrableOn f (Ioc (0:ℝ) 1) := by
    apply IntegrableOn.of_bound measure_Ioc_lt_top P.measurable_length_Icc_indicator.aestronglyMeasurable 1
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    change ‖f t‖ ≤ 1
    rw [he t ht, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact P.section_length_le_one ⟨ht.1.le,ht.2⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact hi.congr_fun he measurableSet_Ioc

end Pattern
end PermutationStrips
end Mod_Pattern

section Mod_GridTransfer

/-!
# Transfer from an unequal permutation pattern to the equal grid

The mass assigned to a pair of grid intervals is the sum, over the original
squares, of the product of its two one-dimensional overlaps divided by the side
length. Summing along either grid axis recovers the grid width exactly.
-/

open Set MeasureTheory
open scoped Interval BigOperators

namespace PermutationStrips.Pattern

noncomputable section

/-- Every selected equal-grid square actually meets the original closed pattern. -/
theorem exists_grid_meets {ι : Type*} [Fintype ι] (P : Pattern ι) {n : ℕ} (hn : 0 < n) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n,
      ((Icc (gridStart i) (gridStart i + 1/n) ×ˢ
        Icc (gridStart (σ i)) (gridStart (σ i) + 1/n)) ∩ P.carrier).Nonempty := by
  classical
  let G := equalGrid hn (Equiv.refl (Fin n))
  let L (i : Fin n) (k : ι) := volume.real
    (Ioc (G.x i) (G.x i + G.w i) ∩ Ioc (P.x k) (P.x k + P.w k))
  let R (j : Fin n) (k : ι) := volume.real
    (Ioc (G.x j) (G.x j + G.w j) ∩ Ioc (P.y k) (P.y k + P.w k))
  have length {l d : ℝ} (hd : 0 ≤ d) : volume.real (Ioc l (l+d)) = d := by
    rw [Real.volume_real_Ioc_of_le (by linarith)]; ring
  have Lrow i : ∑ k, L i k = G.w i :=
    (sum_overlap P.x P.w P.x_cover P.x_disjoint (axis_subset G.x G.w G.x_cover i)).trans
      (length (G.wpos i).le)
  have Rrow j : ∑ k, R j k = G.w j :=
    (sum_overlap P.y P.w P.y_cover P.y_disjoint (axis_subset G.x G.w G.x_cover j)).trans
      (length (G.wpos j).le)
  have Lcol k : ∑ i, L i k = P.w k := by
    simpa only [L, inter_comm] using
      (sum_overlap G.x G.w G.x_cover G.x_disjoint (axis_subset P.x P.w P.x_cover k)).trans
        (length (P.wpos k).le)
  have Rcol k : ∑ j, R j k = P.w k := by
    simpa only [R, inter_comm] using
      (sum_overlap G.x G.w G.x_cover G.x_disjoint (axis_subset P.y P.w P.y_cover k)).trans
        (length (P.wpos k).le)
  let A (i j : Fin n) := ∑ k, L i k * R j k / P.w k
  have row i : ∑ j, A i j = 1 / (n : ℝ) := by
    unfold A
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_div, ← Finset.mul_sum, Rcol, mul_div_cancel_right₀ _ (P.wpos _).ne']
    exact Lrow i
  have col j : ∑ i, A i j = 1 / (n : ℝ) := by
    unfold A
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_div, ← Finset.sum_mul, Lcol, mul_div_cancel_left₀ _ (P.wpos _).ne']
    exact Rrow j
  obtain ⟨σ,hσ⟩ := exists_perm_positive_of_balanced A (w := 1/(n:ℝ)) (by positivity)
    (fun i j => Finset.sum_nonneg (fun k _ =>
      div_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) (P.wpos k).le)) row col
  refine ⟨σ, fun i => ?_⟩
  have hex : ∃ k, 0 < L i k ∧ 0 < R (σ i) k := by
    by_contra! h
    have hz : A i (σ i) ≤ 0 := Finset.sum_nonpos fun k _ => by
      by_cases hl : 0 < L i k
      · have hr := h k hl
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hl.le hr) (P.wpos k).le
      · exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hl) measureReal_nonneg) (P.wpos k).le
    exact (not_lt_of_ge hz) (hσ i)
  obtain ⟨k,hl,hr⟩ := hex
  have hit {B : Set ℝ} (h : 0 < volume.real B) : B.Nonempty :=
    nonempty_iff_ne_empty.mpr fun he => by simp [he] at h
  obtain ⟨x,hx,hx'⟩ := hit hl
  obtain ⟨y,hy,hy'⟩ := hit hr
  refine ⟨(x,y), ⟨⟨hx.1.le,hx.2⟩,hy.1.le,hy.2⟩, mem_iUnion.mpr ⟨k,?_,?_⟩⟩
  · exact ⟨hx'.1.le,hx'.2⟩
  · exact ⟨hy'.1.le,hy'.2⟩


/-- Inflating each of a finite family of intervals by `δ` on both ends adds
at most `2 N δ` to the length of their union, with no separation assumption. -/
theorem length_inflate_intervals {ι : Type*} [Fintype ι] (l r : ι → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    volume.real (⋃ i, Icc (l i-δ) (r i+δ)) ≤
      volume.real (⋃ i, Icc (l i) (r i)) + 2 * Fintype.card ι * δ := by
  let E := ⋃ i, Icc (l i) (r i)
  let B i := Icc (l i-δ) (l i) ∪ Icc (r i) (r i+δ)
  have hs : (⋃ i, Icc (l i-δ) (r i+δ)) ⊆ E ∪ ⋃ i, B i := by
    intro x hx
    obtain ⟨i,hl,hr⟩ := mem_iUnion.mp hx
    by_cases hlo : l i ≤ x
    · by_cases hhi : x ≤ r i
      · exact Or.inl (mem_iUnion.mpr ⟨i,hlo,hhi⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨i, Or.inr ⟨le_of_not_ge hhi,hr⟩⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨i, Or.inl ⟨hl,le_of_not_ge hlo⟩⟩)
  have compact : IsCompact (E ∪ ⋃ i, B i) :=
    (isCompact_iUnion (fun _ => isCompact_Icc)).union
      (isCompact_iUnion (fun _ => isCompact_Icc.union isCompact_Icc))
  have each (i : ι) : volume.real (B i) ≤ 2*δ := by
    apply (measureReal_union_le _ _).trans
    rw [Real.volume_real_Icc_of_le (by linarith), Real.volume_real_Icc_of_le (by linarith)]
    linarith
  calc
    _ ≤ volume.real (E ∪ ⋃ i, B i) := measureReal_mono hs compact.measure_lt_top.ne
    _ ≤ volume.real E + volume.real (⋃ i, B i) := measureReal_union_le _ _
    _ ≤ volume.real E + ∑ i, 2*δ := by
      have hsum : volume.real (⋃ i, B i) ≤ ∑ i, 2 * δ :=
        (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun i _ => each i)
      linarith
    _ = _ := by simp; ring

/-- One permutation approximates all projected lengths of the finite pattern
simultaneously, with error `2 N/n` for `N` original components. -/
theorem exists_grid_length_le {ι : Type*} [Fintype ι] (P : Pattern ι) {n : ℕ} (hn : 0 < n) :
    ∃ σ : Equiv.Perm (Fin n), ∀ t ∈ Icc (0 : ℝ) 1,
      volume.real ((equalGrid hn σ).sectionAt t) ≤
        volume.real (P.sectionAt t) + 2 * Fintype.card ι / n := by
  obtain ⟨σ, hσ⟩ := P.exists_grid_meets hn
  let G := equalGrid hn σ
  let δ := 1 / (n : ℝ)
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  refine ⟨σ, fun t ht => ?_⟩
  have hsub : G.sectionAt t ⊆ ⋃ k, Icc (P.start t k - δ) (P.start t k + P.w k + δ) := by
    rw [G.sectionAt_eq ht]
    intro z hz
    obtain ⟨i, hl,hr⟩ := mem_iUnion.mp hz
    obtain ⟨p, hgrid, hp⟩ := hσ i
    have hpP : projection t p ∈ P.sectionAt t := ⟨p, hp, rfl⟩
    rw [P.sectionAt_eq ht] at hpP
    obtain ⟨k,hk,hk'⟩ := mem_iUnion.mp hpP
    have hpLo : G.start t i ≤ projection t p :=
      add_le_add (mul_le_mul_of_nonneg_left hgrid.1.1 (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left hgrid.2.1 ht.1)
    have hpHi : projection t p ≤ G.start t i + δ := by
      have hh := add_le_add (mul_le_mul_of_nonneg_left hgrid.1.2 (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left hgrid.2.2 ht.1)
      change (1-t)*p.1 + t*p.2 ≤ (1-t)*(gridStart i) + t*(gridStart (σ i)) + δ
      change (1-t)*p.1 + t*p.2 ≤ (1-t)*(gridStart i+δ) + t*(gridStart (σ i)+δ) at hh
      linarith
    change z ≤ G.start t i + δ at hr
    exact mem_iUnion.mpr ⟨k,by constructor <;> linarith⟩
  have hc : IsCompact (⋃ k, Icc (P.start t k - δ) (P.start t k + P.w k + δ)) :=
    isCompact_iUnion fun _ => isCompact_Icc
  calc
    _ ≤ _ := measureReal_mono hsub hc.measure_lt_top.ne
    _ ≤ volume.real (⋃ k, Icc (P.start t k) (P.start t k + P.w k)) + 2 * Fintype.card ι * δ :=
      length_inflate_intervals _ _ hδ
    _ = _ := by rw [← P.sectionAt_eq ht]; dsimp [δ]; ring

/-- Transfer of the actual strip union area by Cavalieri's principle. -/
theorem exists_grid_area_le {ι : Type*} [Fintype ι] (P : Pattern ι) {n : ℕ} (hn : 0 < n) :
    ∃ σ : Equiv.Perm (Fin n), (equalGrid hn σ).area ≤ P.area + 2 * Fintype.card ι / n := by
  obtain ⟨σ,hs⟩ := P.exists_grid_length_le hn
  refine ⟨σ, ?_⟩
  have hi := P.intervalIntegrable_length
  have hc : IntervalIntegrable (fun _ : ℝ => 2 * (Fintype.card ι : ℝ) / n) volume 0 1 :=
    intervalIntegrable_const
  calc
    _ ≤ ∫ t in (0:ℝ)..1, (volume.real (P.sectionAt t) + 2 * Fintype.card ι / n) :=
      intervalIntegral.integral_mono_on zero_le_one (equalGrid hn σ).intervalIntegrable_length
        (hi.add hc) hs
    _ = _ := by rw [intervalIntegral.integral_add hi hc, intervalIntegral.integral_const]; simp [area]


/-- Cavalieri's area of the equal-grid endpoint pattern equals the planar
Lebesgue measure of the corresponding union of parallelograms. -/
theorem equalGrid_area {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    (equalGrid hn σ).area = Crossings.permutationArea σ := by
  let G := equalGrid hn σ
  let S := ⋃ i : Fin n, Crossings.strip (n : ℝ)⁻¹ i.val (σ i).val
  have hm : MeasurableSet S := MeasurableSet.iUnion fun i => Crossings.measurable_strip ..
  change G.area = Crossings.squareMeasure.real S
  rw [area, intervalIntegral.integral_of_le zero_le_one, Crossings.area_sections hm]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
  have fiber : (Prod.mk t) ⁻¹' S = G.sectionAt t := by
    rw [G.sectionAt_eq ht']
    ext x
    change ((t,x) ∈ ⋃ i : Fin n, Crossings.strip (n : ℝ)⁻¹ i.val (σ i).val) ↔ _
    simp only [mem_iUnion]
    apply exists_congr; intro i
    have left : (n:ℝ)⁻¹ * Crossings.path i.val (σ i).val t = G.start t i := by
      dsimp [Crossings.path, G, equalGrid, start, projection, gridStart]
      ring
    have right : (n:ℝ)⁻¹ * (Crossings.path i.val (σ i).val t+1) = G.start t i + G.w i := by
      rw [mul_add, left]
      simp [G, equalGrid]
    change (_ ≤ x ∧ x ≤ _) ↔ (_ ≤ x ∧ x ≤ _)
    rw [left,right]
  change volume.real (G.sectionAt t) = Crossings.spaceMeasure.real ((Prod.mk t) ⁻¹' S)
  rw [fiber, Crossings.spaceMeasure, measureReal_restrict_apply (G.measurableSet_sectionAt ht'),
    inter_eq_left.mpr (G.sectionAt_subset_unit ht')]

/-- A finite unequal pattern directly bounds the optimum of the physical
equal-grid strip problem, at every positive grid size. -/
theorem exists_permutationArea_le {ι : Type*} [Fintype ι] (P : Pattern ι) {n : ℕ} (hn : 0 < n) :
    ∃ σ : Equiv.Perm (Fin n), Crossings.permutationArea σ ≤ P.area + 2 * Fintype.card ι / n := by
  simpa only [equalGrid_area] using P.exists_grid_area_le hn

end
end PermutationStrips.Pattern
end Mod_GridTransfer

section Mod_Insertion

/-! Composition and transposition of finite permutation patterns. -/

open Set MeasureTheory

namespace PermutationStrips.Pattern

private theorem affineIoc {w : ℝ} (hw : 0 < w) (a b v : ℝ) :
    Ioc (a+w*b) (a+w*b+w*v) = (fun z => a+w*z) '' Ioc b (b+v) := by
  simp_rw [add_comm a (w*_)]
  rw [image_affine_Ioc hw]
  congr 1
  ring

private theorem fiber_cover {κ : Type*} (b v : κ → ℝ)
    (hc : (⋃ j, Ioc (b j) (b j+v j)) = Ioc 0 1) {w : ℝ} (hw : 0 < w) (a : ℝ) :
    (⋃ j, Ioc (a+w*b j) (a+w*b j+w*v j)) = Ioc a (a+w) := by
  simp_rw [affineIoc hw, ← image_iUnion, hc]
  simpa using (affineIoc hw a 0 1).symm

private theorem cover {ι κ : Type*} (a w : ι → ℝ) (b v : κ → ℝ)
    (hw : ∀ i, 0 < w i) (ha : (⋃ i, Ioc (a i) (a i+w i)) = Ioc 0 1)
    (hb : (⋃ j, Ioc (b j) (b j+v j)) = Ioc 0 1) :
    (⋃ p : ι × κ, Ioc (a p.1+w p.1*b p.2) (a p.1+w p.1*b p.2+w p.1*v p.2)) = Ioc 0 1 := by
  rw [iUnion_prod']
  simpa only [fiber_cover b v hb (hw _) _] using ha

private theorem disjoint {ι κ : Type*} (a w : ι → ℝ) (b v : κ → ℝ)
    (hw : ∀ i, 0 < w i) (hb : (⋃ j, Ioc (b j) (b j+v j)) = Ioc 0 1)
    (hda : Pairwise fun i j => Disjoint (Ioc (a i) (a i+w i)) (Ioc (a j) (a j+w j)))
    (hdb : Pairwise fun i j => Disjoint (Ioc (b i) (b i+v i)) (Ioc (b j) (b j+v j))) :
    Pairwise fun p q : ι × κ => Disjoint
      (Ioc (a p.1+w p.1*b p.2) (a p.1+w p.1*b p.2+w p.1*v p.2))
      (Ioc (a q.1+w q.1*b q.2) (a q.1+w q.1*b q.2+w q.1*v q.2)) := by
  rintro ⟨i,j⟩ ⟨i',j'⟩ hn
  by_cases hi : i = i'
  · subst i'
    have hj : j ≠ j' := fun h => hn (by rw [h])
    simp only [affineIoc (hw i)]
    apply Set.disjoint_left.mpr
    rintro x ⟨z,hz,rfl⟩ ⟨z',hz',he⟩
    have he' : z' = z := mul_left_cancel₀ (hw i).ne' (add_left_cancel he)
    exact (Set.disjoint_left.mp (hdb hj)) hz (he' ▸ hz')
  · have sub (i : ι) (j : κ) : Ioc (a i+w i*b j) (a i+w i*b j+w i*v j) ⊆ Ioc (a i) (a i+w i) := by
      rw [← fiber_cover b v hb (hw i)]
      intro x hx; exact mem_iUnion.mpr ⟨j,hx⟩
    exact (hda hi).mono (sub i j) (sub i' j')

/-- Insert a homothetic copy of Q in each component of P. -/
def insert {ι κ : Type*} (P : Pattern ι) (Q : Pattern κ) : Pattern (ι × κ) where
  x p := P.x p.1 + P.w p.1 * Q.x p.2
  y p := P.y p.1 + P.w p.1 * Q.y p.2
  w p := P.w p.1 * Q.w p.2
  wpos p := mul_pos (P.wpos p.1) (Q.wpos p.2)
  x_cover := cover _ _ _ _ P.wpos P.x_cover Q.x_cover
  y_cover := cover _ _ _ _ P.wpos P.y_cover Q.y_cover
  x_disjoint := disjoint _ _ _ _ P.wpos Q.x_cover P.x_disjoint Q.x_disjoint
  y_disjoint := disjoint _ _ _ _ P.wpos Q.y_cover P.y_disjoint Q.y_disjoint

/-- Exchange the two endpoint axes. -/
def transpose {ι : Type*} (P : Pattern ι) : Pattern ι where
  x := P.y
  y := P.x
  w := P.w
  wpos := P.wpos
  x_cover := P.y_cover
  y_cover := P.x_cover
  x_disjoint := P.y_disjoint
  y_disjoint := P.x_disjoint

theorem start_insert {ι κ : Type*} (P : Pattern ι) (Q : Pattern κ) (t : ℝ) (i : ι) (j : κ) :
    (P.insert Q).start t (i,j) = P.start t i + P.w i * Q.start t j := by
  unfold start projection insert
  dsimp
  ring

theorem start_transpose {ι : Type*} (P : Pattern ι) (t : ℝ) (i : ι) :
    P.transpose.start t i = P.start (1-t) i := by
  unfold start projection transpose
  dsimp
  ring

/-- Projection commutes with the insertion homotheties. The inner section has height t. -/
theorem sectionAt_insert {ι κ : Type*} (P : Pattern ι) (Q : Pattern κ) {t : ℝ}
    (ht : t ∈ Icc 0 1) :
    (P.insert Q).sectionAt t = ⋃ i, (fun z => P.start t i + P.w i*z) '' Q.sectionAt t := by
  simp only [sectionAt_eq _ ht, iUnion_prod', image_iUnion]
  apply iUnion_congr
  intro i
  apply iUnion_congr
  intro j
  rw [start_insert]
  change Icc _ (P.start t i + P.w i*Q.start t j + P.w i*Q.w j) = _
  simp_rw [add_comm (P.start t i) (P.w i * _)]
  rw [image_affine_Icc' (P.wpos i)]
  congr 1
  ring

theorem sectionAt_transpose {ι : Type*} (P : Pattern ι) {t : ℝ} (ht : t ∈ Icc 0 1) :
    P.transpose.sectionAt t = P.sectionAt (1-t) := by
  have h : 1-t ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  simp only [sectionAt_eq _ ht, sectionAt_eq _ h, start_transpose]
  rfl

end PermutationStrips.Pattern
end Mod_Insertion

section Mod_ShufflePattern

/-! The actual outer pattern for the real-parameter shuffle, including its final two cells. -/

open Set MeasureTheory
open scoped Interval BigOperators

namespace PermutationStrips.Shuffle

noncomputable section

private def edge (u : ℝ) (j : ℕ) : ℝ := if j < ⌊u⌋₊ then j else u

private theorem edge_index {u : ℝ} (i : Fin ⌊u⌋₊) : edge u i = i.val := if_pos i.isLt

private theorem edge_step {u : ℝ} (i : Fin ⌊u⌋₊) (hu : 0 ≤ u) : (i.val : ℝ) < edge u (i.val+1) := by
  unfold edge
  split_ifs with h
  · exact_mod_cast Nat.lt_succ_self _
  · have hi : (i.val : ℝ) < ⌊u⌋₊ := by exact_mod_cast i.isLt
    exact hi.trans_le (Nat.floor_le hu)

private theorem edge_le {u : ℝ} (hu : 0 ≤ u) (j : ℕ) : edge u j ≤ u := by
  dsimp [edge]
  split_ifs with h
  · exact (show (j:ℝ) ≤ ⌊u⌋₊ by exact_mod_cast h.le).trans (Nat.floor_le hu)
  · exact le_rfl

private theorem exists_between_edges (g : ℕ → ℝ) (n : ℕ) {x : ℝ} (hx : g 0 < x)
    (hn : x ≤ g n) : ∃ i < n, g i < x ∧ x ≤ g (i+1) := by
  induction n with
  | zero => linarith
  | succ n ih =>
    by_cases h : x ≤ g n
    · obtain ⟨i,hi,hz⟩ := ih h
      exact ⟨i,by omega,hz⟩
    · exact ⟨n,by omega,lt_of_not_ge h,hn⟩

/-- The one-dimensional partition is the unit grid through its penultimate
endpoint; the last interval absorbs the fractional part of `u`. -/
def basePartition (u : ℝ) (hu : 4 ≤ u) : Pattern (Fin ⌊u⌋₊) := by
  let a := fun i : Fin ⌊u⌋₊ => (i.val:ℝ)/u
  let w := fun i : Fin ⌊u⌋₊ => (edge u (i.val+1) - (i.val:ℝ))/u
  have hpos : 0 < u := by linarith
  have hn : 0 < ⌊u⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hright (i : Fin ⌊u⌋₊) : a i+w i = edge u (i.val+1)/u := by dsimp [a,w]; ring
  have hcov : (⋃ i, Ioc (a i) (a i+w i)) = Ioc 0 1 := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hz⟩ := mem_iUnion.mp hz
      rw [hright] at hz
      exact ⟨(div_nonneg (Nat.cast_nonneg _) hpos.le).trans_lt hz.1,
        hz.2.trans ((div_le_one hpos).mpr (edge_le hpos.le _))⟩
    · intro hz
      have he0 : edge u 0 = 0 := by simp [edge,hn]
      have hen : edge u ⌊u⌋₊ = u := by simp [edge]
      obtain ⟨j,hj,h₁,h₂⟩ := exists_between_edges (edge u) ⌊u⌋₊
        (x:=z*u) (by rw [he0]; exact mul_pos hz.1 hpos) (by rw [hen]; nlinarith [hz.2,mul_nonneg (sub_nonneg.mpr hz.2) hpos.le])
      let i : Fin ⌊u⌋₊ := ⟨j,hj⟩
      refine mem_iUnion.mpr ⟨i,?_⟩
      rw [hright]
      exact ⟨(div_lt_iff₀ hpos).mpr (by simpa [edge,hj,i] using h₁),(le_div_iff₀ hpos).mpr h₂⟩
  have hsep (i j : Fin ⌊u⌋₊) (hij : i<j) : Disjoint (Ioc (a i) (a i+w i)) (Ioc (a j) (a j+w j)) := by
    apply Ioc_disjoint_Ioc_of_le
    rw [hright]
    have hs : i.val+1 < ⌊u⌋₊ := lt_of_le_of_lt (Nat.succ_le_of_lt hij) j.isLt
    dsimp [edge,a]
    rw [if_pos hs]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hij) hpos.le
  have hd : Pairwise fun i j => Disjoint (Ioc (a i) (a i+w i)) (Ioc (a j) (a j+w j)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hij|hij
    · exact hsep i j hij
    · exact (hsep j i hij).symm
  exact ⟨a,a,w,fun i => div_pos (sub_pos.mpr (edge_step i hpos.le)) hpos,hcov,hcov,hd,hd⟩

/-- Split each base interval into two on the bottom, and stack the two
copies of the top partition in opposite color blocks. False is red. -/
def twoColors {ι : Type*} (P : Pattern ι) : Pattern (Bool × ι) := by
  let x : Bool × ι → ℝ := fun z => P.x z.2 + if z.1 then P.w z.2/2 else 0
  let y : Bool × ι → ℝ := fun z => (P.y z.2 + if z.1 then 0 else 1)/2
  let w : Bool × ι → ℝ := fun z => P.w z.2/2
  let xb := fun (i : ι) => Ioc (P.x i) (P.x i+P.w i)
  let yb := fun (i : ι) => Ioc (P.y i) (P.y i+P.w i)
  have hx (z : Bool × ι) {a:ℝ} (ha : a ∈ Ioc (x z) (x z+w z)) : a ∈ xb z.2 := by
    rcases z with ⟨b,i⟩
    cases b <;> simp [x,w,xb] at * <;> constructor <;> linarith [P.wpos i]
  have hy (b : Bool) (i : ι) (a : ℝ) : a ∈ Ioc (y (b,i)) (y (b,i)+w (b,i)) ↔
      2*a - (if b then 0 else 1) ∈ yb i := by
    cases b <;> simp [y,w,yb] <;> constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith
  have yunit (i : ι) : yb i ⊆ Ioc 0 1 := by
    rw [← P.y_cover]; exact subset_iUnion _ i
  refine ⟨x,y,w,fun z => half_pos (P.wpos z.2),?_,?_,?_,?_⟩
  · ext a
    constructor
    · intro ha
      obtain ⟨z,hz⟩ := mem_iUnion.mp ha
      rw [← P.x_cover]
      exact mem_iUnion.mpr ⟨z.2,hx z hz⟩
    · intro ha
      rw [← P.x_cover] at ha
      obtain ⟨i,hi⟩ := mem_iUnion.mp ha
      by_cases h : a ≤ P.x i+P.w i/2
      · exact mem_iUnion.mpr ⟨(false,i),by simpa [x,w] using (show P.x i<a ∧ a≤P.x i+P.w i/2 from ⟨hi.1,h⟩)⟩
      · refine mem_iUnion.mpr ⟨(true,i),?_⟩
        simp [x,w]; exact ⟨lt_of_not_ge h,by linarith [hi.2]⟩
  · ext a
    constructor
    · intro ha
      obtain ⟨⟨b,i⟩,hi⟩ := mem_iUnion.mp ha
      have hz := yunit i ((hy b i a).mp hi)
      cases b <;> simp at hz <;> constructor <;> linarith [hz.1,hz.2]
    · intro ha
      by_cases h : 2*a ≤ 1
      · have hz : 2*a ∈ Ioc (0:ℝ) 1 := ⟨by linarith [ha.1], h⟩
        rw [← P.y_cover] at hz
        obtain ⟨i,hi⟩ := mem_iUnion.mp hz
        exact mem_iUnion.mpr ⟨(true,i),(hy true i a).mpr (by simpa only [if_true, sub_zero] using hi)⟩
      · have hz : 2*a-1 ∈ Ioc (0:ℝ) 1 := ⟨by linarith,by linarith [ha.2]⟩
        rw [← P.y_cover] at hz
        obtain ⟨i,hi⟩ := mem_iUnion.mp hz
        exact mem_iUnion.mpr ⟨(false,i),(hy false i a).mpr hi⟩
  · rintro ⟨b,i⟩ ⟨c,j⟩ hne
    apply Set.disjoint_left.mpr
    intro a h1 h2
    by_cases hij : i=j
    · subst j
      cases b <;> cases c <;> first | exact hne rfl |
        (simp only [x,w,Bool.false_eq_true,if_false,if_true,add_zero,mem_Ioc] at h1 h2;
         linarith only [h1.1,h1.2,h2.1,h2.2])
    · exact Set.disjoint_left.mp (P.x_disjoint hij) (hx _ h1) (hx _ h2)
  · rintro ⟨b,i⟩ ⟨c,j⟩ hne
    apply Set.disjoint_left.mpr
    intro a h1 h2
    have h1' := (hy b i a).mp h1
    have h2' := (hy c j a).mp h2
    by_cases he : b=c
    · subst c
      have hij : i≠j := by rintro rfl; exact hne rfl
      exact Set.disjoint_left.mp (P.y_disjoint hij) h1' h2'
    · have h₁ := yunit i h1'
      have h₂ := yunit j h2'
      cases b <;> cases c <;> first | exact he rfl |
        (simp only [Bool.false_eq_true,if_false,if_true,sub_zero,mem_Ioc] at h₁ h₂;
         linarith only [h₁.1,h₁.2,h₂.1,h₂.2])

def shufflePattern (u : ℝ) (hu : 4 ≤ u) : Pattern (Bool × Fin ⌊u⌋₊) :=
  twoColors (basePartition u hu)


/-- A shuffle whose parameter lies in the shell uses at most four times the
lower endpoint of the shell in child squares. -/
theorem card_children_le {u U : ℝ} (hu : 0 ≤ u) (hupper : u ≤ 2*U) :
    (Fintype.card (Bool × Fin ⌊u⌋₊) : ℝ) ≤ 4*U := by
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
  linarith [Nat.floor_le hu]


theorem measure_affine (a w : ℝ) (hw : 0 < w) (F : Set ℝ) :
    volume.real ((fun z => a+w*z) '' F) = w * volume.real F := by
  have he : (fun z => a+w*z) '' F =
      (fun z : ℝ => z+ -a) ⁻¹' ((fun z : ℝ => w⁻¹*z) ⁻¹' F) := by
    ext z
    change (∃ y ∈ F,a+w*y=z) ↔ w⁻¹*(z+-a) ∈ F
    constructor
    · rintro ⟨y,hy,rfl⟩
      convert hy using 1
      field_simp
      ring
    · intro hz
      refine ⟨_,hz,?_⟩
      field_simp
      ring
  rw [measureReal_def,he,measure_preimage_add_right, Real.volume_preimage_mul_left (inv_ne_zero hw.ne'),
    inv_inv, abs_of_pos hw, ENNReal.toReal_mul, ENNReal.toReal_ofReal hw.le]
  rfl

/-- The projected copies of one color, with the longer last child included. -/
def colorSection (u : ℝ) (hu : 4 ≤ u) (t : ℝ) (F : Set ℝ) (b : Bool) : Set ℝ :=
  ⋃ i, (fun z => (shufflePattern u hu).start t (b,i) + (shufflePattern u hu).w (b,i)*z) '' F

theorem color_length_le (u : ℝ) (hu : 4 ≤ u) (t : ℝ) (F : Set ℝ) (b : Bool) :
    volume.real (colorSection u hu t F b) ≤ volume.real F/2 := by
  let P := basePartition u hu
  have hs' := P.sum_width
  calc
    _ ≤ ∑ i : Fin ⌊u⌋₊, volume.real ((fun z => (shufflePattern u hu).start t (b,i) +
        (shufflePattern u hu).w (b,i)*z) '' F) := measureReal_iUnion_fintype_le _
    _ = ∑ i : Fin ⌊u⌋₊, (P.w i/2)*volume.real F := by
      apply Finset.sum_congr rfl
      intro i _
      exact measure_affine _ _ ((shufflePattern u hu).wpos _) _
    _ = _ := by simp_rw [div_mul_eq_mul_div]; rw [← Finset.sum_div,← Finset.sum_mul,hs']; ring

/-- Starts and common width of all children preceding the final pair. -/
theorem regularCoords (u : ℝ) (hu : 4 ≤ u) (t : ℝ)
    (i : Fin ⌊u⌋₊) (hi : i.val+1 < ⌊u⌋₊) (b : Bool) :
    (shufflePattern u hu).start t (b,i) =
      (if b then blueStart t i.val else redStart t u i.val)/(2*u) ∧
    (shufflePattern u hu).w (b,i) = 1/(2*u) := by
  have hne : u ≠ 0 := by linarith
  cases b <;>
    simp [shufflePattern,twoColors,basePartition,Pattern.start,projection,edge,hi,redStart,blueStart]
    <;> constructor <;> (field_simp <;> ring)

private theorem regular_subset_colors {u : ℝ} (hu : 4 ≤ u) (t : ℝ) (F : Set ℝ) :
    ((fun x : ℝ => (2*u)*x) ⁻¹' regularIntersection F t u) ⊆
      colorSection u hu t F false ∩ colorSection u hu t F true := by
  intro x hx
  have hconv := Int.natCast_floor_eq_floor (by linarith : 0 ≤ u)
  have H (b : Bool) (j : ℤ) (hj : j ∈ Finset.Icc (0:ℤ) (⌊u⌋-2))
      (hz : (2*u)*x - (if b then blueStart t j else redStart t u j) ∈ F) :
      x ∈ colorSection u hu t F b := by
    have h := Finset.mem_Icc.mp hj
    have hc : (j.toNat:ℤ) = j := Int.toNat_of_nonneg h.1
    let i : Fin ⌊u⌋₊ := ⟨j.toNat, by omega⟩
    have hir : (i.val:ℝ) = (j:ℝ) := by exact_mod_cast hc
    obtain ⟨hs,hw⟩ := regularCoords u hu t i (by dsimp [i]; omega) b
    refine mem_iUnion.mpr ⟨i, _, hz, ?_⟩
    rw [hs,hw,hir]
    have hne : u ≠ 0 := by linarith
    field_simp
    ring
  obtain ⟨r,hr,hrx⟩ := mem_iUnion₂.mp hx.1
  obtain ⟨b,hb,hbx⟩ := mem_iUnion₂.mp hx.2
  exact ⟨H false r hr hrx,H true b hb hbx⟩

/-- The genuine full-pattern loss dominates the regular-pair saving. -/
theorem length_colors_add_saving {F : Set ℝ} (hF : IsCompact F) {u : ℝ}
    (hu : 4 ≤ u) (t : ℝ) :
    volume.real (colorSection u hu t F false ∪ colorSection u hu t F true) +
      regularSaving F t u ≤ volume.real F := by
  let C := colorSection u hu t F
  have hc (b : Bool) : IsCompact (C b) := isCompact_iUnion fun i =>
    hF.image (show Continuous (fun z : ℝ => (shufflePattern u hu).start t (b,i) +
      (shufflePattern u hu).w (b,i)*z) by fun_prop)
  have hmass := measureReal_union_add_inter (μ:=volume) (hc true).measurableSet
      ((hc false).measure_lt_top.ne) ((hc true).measure_lt_top.ne)
  have hp : 0 < 2*u := by linarith
  have hlow := measureReal_mono (μ:=volume) (regular_subset_colors hu t F)
    ((hc false).inter_right (hc true).isClosed).measure_lt_top.ne
  rw [measureReal_def, Real.volume_preimage_mul_left hp.ne',abs_of_pos (inv_pos.mpr hp),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_nonneg.mpr hp.le)] at hlow
  have hsave : regularSaving F t u ≤ volume.real (C false ∩ C true) := by
    simpa only [regularSaving,div_eq_inv_mul] using hlow
  have hred := color_length_le u hu t F false
  have hblue := color_length_le u hu t F true
  change volume.real (C false ∪ C true) + regularSaving F t u ≤ volume.real F
  change volume.real (C false) ≤ _ at hred
  change volume.real (C true) ≤ _ at hblue
  linarith

end
end PermutationStrips.Shuffle
end Mod_ShufflePattern

section Mod_ShuffleStep

/-! From the shell estimate at one height to a deterministic area-decreasing
insertion of genuine finite patterns. All integrations are Lebesgue integrals. -/

open Set MeasureTheory
open scoped Interval BigOperators

namespace PermutationStrips.Shuffle
noncomputable section

def orientedHeight (rev : Bool) (t : ℝ) := if rev then 1-t else t
def orientedPattern (u : ℝ) (hu : 4 ≤ u) (rev : Bool) : Pattern (Bool × Fin ⌊u⌋₊) :=
  if rev then (shufflePattern u hu).transpose else shufflePattern u hu

theorem oriented_section {ι : Type*} (P : Pattern ι) (u : ℝ) (hu : 4 ≤ u) (rev : Bool)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    ((orientedPattern u hu rev).insert P).sectionAt t =
      colorSection u hu (orientedHeight rev t) (P.sectionAt t) false ∪
      colorSection u hu (orientedHeight rev t) (P.sectionAt t) true := by
  have hs (i) : (orientedPattern u hu rev).start t i = (shufflePattern u hu).start (orientedHeight rev t) i := by
    cases rev <;> simp [orientedPattern,orientedHeight,Pattern.start_transpose]
  have hw (i) : (orientedPattern u hu rev).w i = (shufflePattern u hu).w i := by cases rev <;> rfl
  rw [Pattern.sectionAt_insert _ _ ht]
  simp_rw [hs,hw]
  ext x
  simp only [colorSection,Set.mem_union,Set.mem_iUnion]
  constructor
  · rintro ⟨⟨b,i⟩,hz⟩
    cases b
    · exact Or.inl ⟨i,hz⟩
    · exact Or.inr ⟨i,hz⟩
  · rintro (⟨i,hz⟩|⟨i,hz⟩)
    · exact ⟨(false,i),hz⟩
    · exact ⟨(true,i),hz⟩

theorem insertion_saving {ι : Type*} [Finite ι] (P : Pattern ι) (u : ℝ) (hu : 4 ≤ u)
    (rev : Bool) {t : ℝ} (ht : t ∈ Icc 0 1) :
    regularSaving (P.sectionAt t) (orientedHeight rev t) u ≤
      volume.real (P.sectionAt t) - volume.real (((orientedPattern u hu rev).insert P).sectionAt t) := by
  rw [oriented_section _ _ _ _ ht]
  linarith only [length_colors_add_saving (P.isCompact_sectionAt ht) hu (orientedHeight rev t)]

private def sectionModel {ι : Type*} (P : Pattern ι) (t : ℝ) : Set ℝ :=
  ⋃ i, Icc (P.start t i) (P.start t i + P.w i)

private theorem model_meas {ι : Type*} [Finite ι] (P : Pattern ι) :
    MeasurableSet {z : ℝ×ℝ | z.2 ∈ sectionModel P z.1} := by
  have h : {z : ℝ×ℝ | z.2 ∈ sectionModel P z.1} =
      ⋃ i, {z : ℝ×ℝ | P.start z.1 i ≤ z.2 ∧ z.2 ≤ P.start z.1 i+P.w i} := by
    ext z; simp [sectionModel]
  rw [h]
  apply MeasurableSet.iUnion
  intro i
  exact (measurableSet_le (by unfold Pattern.start projection; fun_prop) measurable_snd).inter
    (measurableSet_le measurable_snd (by unfold Pattern.start projection; fun_prop))

private def gain {ι : Type*} (P : Pattern ι) (rev : Bool) (t u : ℝ) :=
  max 0 (min 1 (regularSaving (sectionModel P t) (orientedHeight rev t) u))

private theorem measurable_gain {ι : Type*} [Finite ι] (P : Pattern ι) (rev : Bool) :
    Measurable (Function.uncurry (gain P rev)) := by
  have hF : MeasurableSet {p : (ℝ×ℝ)×ℝ | p.2 ∈ sectionModel P p.1.1} :=
    (model_meas P).preimage ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hT : Measurable (fun p : ℝ×ℝ => orientedHeight rev p.1) := by
    cases rev <;> unfold orientedHeight <;> simp <;> fun_prop
  exact measurable_const.max (measurable_const.min (measurable_regularSaving_family
    (F:=fun p : ℝ×ℝ => sectionModel P p.1) hF hT measurable_snd))

private theorem gain_eq {ι : Type*} [Finite ι] (P : Pattern ι) (rev : Bool)
    {t u : ℝ} (ht : t ∈ Icc 0 1) (hu : 4 ≤ u) :
    gain P rev t u = regularSaving (P.sectionAt t) (orientedHeight rev t) u := by
  have hsec : sectionModel P t = P.sectionAt t := (P.sectionAt_eq ht).symm
  have hpos : 0 ≤ regularSaving (P.sectionAt t) (orientedHeight rev t) u :=
    div_nonneg ENNReal.toReal_nonneg (by linarith)
  have hle := insertion_saving P u hu rev ht
  have hle₁ := P.section_length_le_one ht
  have hnew : 0 ≤ volume.real (((orientedPattern u hu rev).insert P).sectionAt t) :=
    measureReal_nonneg
  unfold gain
  rw [hsec,min_eq_right (by linarith),max_eq_right hpos]

private theorem gain_norm {ι : Type*} (P : Pattern ι) (rev : Bool) (t u : ℝ) :
    ‖gain P rev t u‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _)]
  exact max_le (by norm_num) (min_le_left _ _)

private theorem length_Icc_integrable {ι : Type*} [Finite ι] (P : Pattern ι) :
    IntegrableOn (fun t => volume.real (P.sectionAt t)) (Icc (0:ℝ) 1) := by
  rw [integrableOn_Icc_iff_integrableOn_Ioc]
  exact P.intervalIntegrable_length.1

private theorem area_loss_bound {ι : Type*} [Finite ι] (P : Pattern ι) (rev : Bool)
    {u a b : ℝ} (hu : 4 ≤ u) (hJ : Icc a b ⊆ Icc 0 1) :
    (∫ t in Icc a b, gain P rev t u) ≤ P.area - ((orientedPattern u hu rev).insert P).area := by
  let Q := (orientedPattern u hu rev).insert P
  let f := fun t => volume.real (P.sectionAt t) - volume.real (Q.sectionAt t)
  have hf : IntegrableOn f (Icc (0:ℝ) 1) := (length_Icc_integrable P).sub (length_Icc_integrable Q)
  have hgn : IntegrableOn (fun t => gain P rev t u) (Icc a b) :=
    IntegrableOn.of_bound measure_Icc_lt_top ((measurable_gain P rev).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun t => gain_norm _ _ _ _)
  have hle (t:ℝ) (ht:t∈Icc 0 1) : gain P rev t u ≤ f t := by
    rw [gain_eq _ _ ht hu]
    exact insertion_saving P u hu rev ht
  calc
    _ ≤ ∫ t in Icc a b, f t := setIntegral_mono_on hgn (hf.mono_set hJ) measurableSet_Icc
      (fun t ht => hle t (hJ ht))
    _ ≤ ∫ t in Icc (0:ℝ) 1, f t := setIntegral_mono_set hf (by
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with t ht
      exact (le_max_left _ _).trans (hle t ht))
      (Filter.Eventually.of_forall hJ)
    _ = _ := by
      change _ = P.area - Q.area
      simp only [Pattern.area,intervalIntegral.integral_of_le zero_le_one,restrict_Ioc_eq_restrict_Icc]
      exact integral_sub (length_Icc_integrable P) (length_Icc_integrable Q)


/-- A single actual insertion captures a fixed fraction of the integrated saving on
any active interval. Transposing only the outer factor reflects the active heights. -/
theorem exists_area_step {ι : Type*} [Finite ι] (P : Pattern ι) (rev : Bool) {U a b : ℝ}
    (hU : 16 ≤ U) (hJ : Icc a b ⊆ Icc 0 1)
    (hactive : ∀ t ∈ Icc a b, 0 < orientedHeight rev t ∧ orientedHeight rev t ≤ 1/2 ∧
      8 ≤ U * orientedHeight rev t) :
    ∃ u, ∃ hu : u ∈ Icc U (2*U), (∫ t in Icc a b, (volume.real (P.sectionAt t))^2) / 128 ≤
      P.area - ((orientedPattern u (by linarith [hu.1]) rev).insert P).area := by
  let J := Icc a b
  let K := Icc U (2*U)
  let G := gain P rev
  let L := fun t => volume.real (P.sectionAt t)
  let E := ∫ t in J, (L t)^2
  have hUp : 0 < U := by linarith
  have hKU : U ∈ K := ⟨le_rfl,by linarith⟩
  have hEn : 0 ≤ E := integral_nonneg (fun t => sq_nonneg _)
  have hL : IntegrableOn L J := (length_Icc_integrable P).mono_set hJ
  have hL₂ : IntegrableOn (fun t => (L t)^2) J := by
    refine hL.mono' (hL.aestronglyMeasurable.pow 2) ?_
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=J) measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have hl : 0 ≤ L t := measureReal_nonneg
    have hr : L t ≤ 1 := P.section_length_le_one (hJ ht)
    nlinarith [mul_nonneg hl (sub_nonneg.mpr hr)]
  letI : IsFiniteMeasure (volume.restrict J) := ⟨by simp [J]⟩
  letI : IsFiniteMeasure (volume.restrict K) := ⟨by simp [K]⟩
  have hG : Integrable (Function.uncurry G) ((volume.restrict J).prod (volume.restrict K)) :=
    Integrable.of_bound (measurable_gain P rev).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z => gain_norm P rev z.1 z.2)
  have hbu (t:ℝ) (ht : t∈J) : (L t)^2 * (U/64) ≤ ∫ u in K, G t u := by
    obtain ⟨h₁,h₂,h₃⟩ := hactive t ht
    have hs := shell_average ((P.isCompact_sectionAt (hJ ht)).measurableSet)
      (P.sectionAt_subset_unit (hJ ht)) h₁ h₂ hU h₃
    have hr := (le_div_iff₀ hUp).mp hs
    rw [show (∫ u in K, G t u) = ∫ u in K, regularSaving (P.sectionAt t) (orientedHeight rev t) u from
      setIntegral_congr_fun measurableSet_Icc fun u hu => gain_eq _ _ (hJ ht) (by linarith [hu.1])]
    change (volume.real (P.sectionAt t))^2 * (U/64) ≤ _
    simpa only [measureReal_def, div_eq_mul_inv, mul_assoc, mul_comm U] using hr
  have hmean : E*(U/64) ≤ ∫ u in K, ∫ t in J, G t u := by
    calc
      _ = ∫ t in J, (L t)^2 * (U/64) := (integral_mul_const _ _).symm
      _ ≤ ∫ t in J, ∫ u in K, G t u := setIntegral_mono_on (hL₂.mul_const _) hG.integral_prod_left
        measurableSet_Icc hbu
      _ = _ := integral_integral_swap hG
  have hwit : ∃ u ∈ K, E/128 ≤ ∫ t in J, G t u := by
    by_cases he : E=0
    · refine ⟨U,hKU,?_⟩
      rw [he,zero_div]
      exact integral_nonneg (fun t => le_max_left _ _)
    by_contra! h
    have hhi : (∫ u in K, ∫ t in J, G t u) ≤ ∫ _u in K, E/128 :=
      setIntegral_mono_on hG.integral_prod_right (integrable_const _) measurableSet_Icc
        (fun u hu => (h u hu).le)
    have hvol : volume.real K = U := by
      rw [Real.volume_real_Icc_of_le (by linarith : U ≤ 2*U)]
      ring
    rw [setIntegral_const,hvol,smul_eq_mul] at hhi
    have := mul_pos (lt_of_le_of_ne hEn (Ne.symm he)) hUp
    nlinarith
  obtain ⟨u,hu,hgain⟩ := hwit
  exact ⟨u,hu,hgain.trans (area_loss_bound P rev (by linarith [hu.1]) hJ)⟩

end
end PermutationStrips.Shuffle
end Mod_ShuffleStep

section Mod_FiniteUpper

/-! The finite upper bound. Search for a height interval on which a shuffle
saves enough area to cover the logarithm of its number of children. -/

open Set MeasureTheory

namespace PermutationStrips.FiniteUpper

open Pattern AreaShell

private noncomputable def len {ι : Type*} (P : Pattern ι) (t : ℝ) : ℝ := volume.real (P.sectionAt t)

private theorem integrable_sub {f : ℝ → ℝ} (hi : IntervalIntegrable f volume 0 1)
    {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) : IntervalIntegrable f volume a b := by
  apply hi.mono_set
  rw [uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)]
  exact uIcc_subset_Icc ha hb

private theorem integrable_sq {ι : Type*} [Finite ι] (P : Pattern ι) :
    IntervalIntegrable (fun t => (len P t)^2) volume 0 1 := by
  let f := (Icc (0:ℝ) 1).indicator (len P)
  have hm : Measurable f := P.measurable_length_Icc_indicator
  have he (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) : f t = len P t :=
    indicator_of_mem (show t ∈ Icc (0:ℝ) 1 from ⟨ht.1.le,ht.2⟩) _
  have hi : IntegrableOn (fun t => (f t)^2) (Ioc (0:ℝ) 1) := by
    apply IntegrableOn.of_bound measure_Ioc_lt_top (hm.pow_const 2).aestronglyMeasurable 1
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    rw [he t ht, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ measureReal_nonneg (P.section_length_le_one ⟨ht.1.le,ht.2⟩)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact hi.congr_fun (fun t ht => by dsimp; rw [he t ht]) measurableSet_Ioc

private theorem transpose_integral {ι : Type*} (P : Pattern ι) {a b : ℝ}
    (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ 1) :
    (∫ t in a..b, len P.transpose t) = ∫ t in (1-b)..(1-a), len P t := by
  rw [← intervalIntegral.integral_comp_sub_left]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hab] at ht
  unfold len
  rw [sectionAt_transpose P ⟨ha.trans ht.1,ht.2.trans hb⟩]

private theorem orient {ι : Type*} [Finite ι] (P : Pattern ι) :
    ∃ Q : Pattern ι, Q.area = P.area ∧ P.area ≤ 2*∫ t in (0:ℝ)..(1/2), len Q t := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  have hh : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  have hi : IntervalIntegrable (len P) volume 0 1 := P.intervalIntegrable_length
  have split := intervalIntegral.integral_add_adjacent_intervals
    (integrable_sub hi h0 hh) (integrable_sub hi hh h1)
  change _ + _ = P.area at split
  by_cases h : P.area ≤ 2*∫ t in (0:ℝ)..(1/2), len P t
  · exact ⟨P,rfl,h⟩
  · refine ⟨P.transpose, ?_, ?_⟩
    · change (∫ t in (0:ℝ)..1, len P.transpose t) = _
      rw [transpose_integral P zero_le_one le_rfl le_rfl]
      norm_num [Pattern.area, len]
    · rw [transpose_integral P (by norm_num) (by norm_num) (by norm_num)]
      norm_num only [sub_zero, show 1-(1/2:ℝ)=1/2 by norm_num]
      linarith

private theorem useful_shell {ι : Type*} [Finite ι] (P : Pattern ι) (hA : 0 < P.area) :
    ∃ (Q : Pattern ι) (j : ℕ), Q.area = P.area ∧
      (P.area/16*((j:ℝ)+1))^2 ≤ ∫ t in radius (j+1)..radius j, (len Q t)^2 := by
  obtain ⟨Q,he,hm⟩ := orient P
  have h := Q.intervalIntegrable_length
  obtain ⟨j,hj⟩ := exists_shell_mass hA (f := len Q)
    (fun _ ha _ hb => integrable_sub h ha hb) (fun _ ht => Q.section_length_le_one ht) hm
  have hr (i : ℕ) : radius i ∈ Icc (0:ℝ) 1 :=
    ⟨(radius_pos i).le, (radius_le_half i).trans (by norm_num)⟩
  exact ⟨Q,j,he,shell_energy hA (integrable_sub h (hr _) (hr _))
    (integrable_sub (integrable_sq _) (hr _) (hr _)) hj⟩

private theorem energy_le_one {ι : Type*} [Finite ι] (P : Pattern ι) (j : ℕ) :
    (∫ t in radius (j+1)..radius j, (len P t)^2) ≤ 1 := by
  have ord : radius (j+1) ≤ radius j := by rw [radius_succ]; linarith [radius_pos j]
  have hr (i : ℕ) : radius i ∈ Icc (0:ℝ) 1 :=
    ⟨(radius_pos i).le, (radius_le_half i).trans (by norm_num)⟩
  calc
    _ ≤ ∫ _ in radius (j+1)..radius j, (1:ℝ) := by
      apply intervalIntegral.integral_mono_on ord (integrable_sub (integrable_sq P) (hr _) (hr _)) intervalIntegrable_const
      intro t ht
      exact pow_le_one₀ measureReal_nonneg (P.section_length_le_one ⟨(hr _).1.trans ht.1,ht.2.trans (hr _).2⟩)
    _ ≤ 1 := by rw [intervalIntegral.integral_const, smul_eq_mul]; nlinarith [(hr (j+1)).1,(hr j).2]

/-- Index and carrier of an arbitrary finite pattern in the deterministic iteration. -/
private structure State where
  index : Type
  enum : Fintype index
  pattern : Pattern index

private noncomputable def State.logSize (s : State) : ℝ := Real.log (@Fintype.card s.index s.enum)

private theorem pattern_nonempty {ι : Type*} (P : Pattern ι) : Nonempty ι := by
  have hx : (1:ℝ) ∈ Ioc (0:ℝ) 1 := by norm_num
  rw [← P.x_cover] at hx
  obtain ⟨i,_⟩ := mem_iUnion.mp hx
  exact ⟨i⟩

private noncomputable def shellScale (j : ℕ) : ℝ := 64*4^j

private theorem shellScale_bounds (j : ℕ) :
    16 ≤ shellScale j ∧ shellScale j * radius (j+1) = 8 ∧
    Real.log (4*shellScale j) ≤ 8*((j:ℝ)+1) := by
  have hp : (1:ℝ) ≤ 4^j := one_le_pow₀ (by norm_num)
  refine ⟨by dsimp [shellScale]; linarith, ?_, ?_⟩
  · dsimp [shellScale, radius]; rw [pow_succ, div_pow, one_pow]
    field_simp
    ring
  · rw [show 4*shellScale j = (2:ℝ)^8 * ((2:ℝ)^2)^j by dsimp [shellScale]; norm_num; ring,
       Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    have hl : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg j)]

private theorem size_on_grid {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m)
    (h : Real.log m ≤ Real.log n / 2) : 2*(m:ℝ)/n ≤ 4/Real.log n := by
  have hnp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hmp : (0:ℝ) < m := by exact_mod_cast hm
  have hl : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast hn)
  let v := Real.exp (Real.log (n:ℝ)/2)
  have hm' : (m:ℝ) ≤ v := by simpa [v,Real.exp_log hmp] using Real.exp_le_exp.mpr h
  have hv : 0 < v := Real.exp_pos _
  have hs : v*v = (n:ℝ) := by
    dsimp [v]; rw [← Real.exp_add, show Real.log (n:ℝ)/2 + Real.log (n:ℝ)/2 = Real.log n by ring, Real.exp_log hnp]
  have ht : Real.log (n:ℝ) ≤ 2*v := by
    dsimp [v]; linarith [Real.add_one_le_exp (Real.log (n:ℝ)/2)]
  rw [div_le_div_iff₀ hnp hl]
  nlinarith [mul_le_mul hm' ht hl.le hv.le]


private theorem decreasing_step (s : State) (hA : 0 < s.pattern.area) :
    ∃ (s' : State) (d : ℝ), 1 ≤ d ∧ d*s.pattern.area ≤ 1048576 ∧
      s'.logSize ≤ s.logSize+d ∧ s.pattern.area^2*d ≤ 1048576*(s.pattern.area-s'.pattern.area) := by
  letI := s.enum
  obtain ⟨Q,j,hQ,hE⟩ := useful_shell s.pattern hA
  obtain ⟨hU,hact,hprice⟩ := shellScale_bounds j
  have H : ∀ t ∈ Icc (radius (j+1)) (radius j), 0 < t ∧ t ≤ 1/2 ∧ 8 ≤ shellScale j*t := by
    intro t ht
    exact ⟨(radius_pos _).trans_le ht.1, ht.2.trans (radius_le_half _),
      hact.symm.le.trans (mul_le_mul_of_nonneg_left ht.1 (by linarith))⟩
  obtain ⟨u,hu,hs⟩ := Shuffle.exists_area_step Q false hU
    (fun t ht => ⟨(H t ht).1.le,(H t ht).2.1.trans (by norm_num)⟩) H
  let Q' := (Shuffle.orientedPattern u (by linarith [hu.1]) false).insert Q
  let s' : State := ⟨_, inferInstance, Q'⟩
  let A := s.pattern.area
  let d := 8*((j:ℝ)+1)
  have hd : 1 ≤ d := by dsimp [d]; linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  have hle : (A/16*((j:ℝ)+1))^2 ≤ 1 := hE.trans (energy_le_one Q j)
  have hdA : d*A ≤ 1048576 := by
    dsimp [d]; nlinarith [sq_nonneg (A/16*((j:ℝ)+1)-1)]
  refine ⟨s',d,hd,hdA,?_,?_⟩
  · let m := @Fintype.card s.index s.enum
    have hmp : (0:ℝ) < m := by exact_mod_cast Fintype.card_pos_iff.mpr (pattern_nonempty s.pattern)
    have hu' : 1 ≤ u := by linarith [hu.1]
    have hfp : (0:ℝ) < ⌊u⌋₊ := by exact_mod_cast (Nat.floor_pos.mpr hu')
    have hF : (⌊u⌋₊ : ℝ) ≤ 2*shellScale j := (Nat.floor_le (by linarith)).trans hu.2
    have hc : (2*(⌊u⌋₊ : ℝ))*(m:ℝ) ≤ (4*shellScale j)*m :=
      mul_le_mul_of_nonneg_right (by linarith) hmp.le
    have he : s'.logSize = Real.log ((2*(⌊u⌋₊ : ℝ))*(m:ℝ)) := by
      simp [s', State.logSize, Q', m, Fintype.card_prod]
    rw [he]
    calc
      _ ≤ Real.log ((4*shellScale j)*(m:ℝ)) := Real.log_le_log (by positivity) hc
      _ = s.logSize + Real.log (4*shellScale j) := by
        rw [Real.log_mul (mul_ne_zero (by norm_num) (by linarith)) hmp.ne', add_comm]; rfl
      _ ≤ _ := by linarith [hprice]
  · have ord : radius (j+1) ≤ radius j := by rw [radius_succ]; linarith [radius_pos j]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ord, hQ] at hs
    change (∫ t in radius (j+1)..radius j, (len Q t)^2)/128 ≤ A-s'.pattern.area at hs
    have hsave : (A*((j:ℝ)+1))^2 ≤ 32768*(A-s'.pattern.area) := by
      change (A/16*((j:ℝ)+1))^2 ≤ _ at hE
      nlinarith
    have hj : (0:ℝ) ≤ (j:ℝ)*((j:ℝ)+1) := by positivity
    have hcost : A^2*d ≤ 8*(A*((j:ℝ)+1))^2 := by
      dsimp [d]; nlinarith [mul_nonneg (sq_nonneg A) hj]
    change A^2*d ≤ _
    nlinarith [sq_nonneg (A*((j:ℝ)+1))]

/-- Every equal grid admits a permutation whose genuine planar covered area is O(1/log n).
The numerical constant is used only for the order estimate. -/
theorem permutation_upper : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    ∃ σ : Equiv.Perm (Fin n), Crossings.permutationArea σ ≤ C / Real.log n := by
  let C : ℝ := 1048576
  have hC : 0 < C := by norm_num [C]
  refine ⟨4*C+4,by positivity,?_⟩
  intro n hn
  have hn0 : 0 < n := by omega
  have hl : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast hn)
  let k := Real.log n/(4*C)
  have hk : 0 < k := by dsimp [k]; positivity
  let base : State := ⟨Fin 1,inferInstance,Pattern.equalGrid (n := 1) (by decide) (Equiv.refl _)⟩
  have init : base.logSize = 0 := by simp [base,State.logSize]
  obtain ⟨s,ha,hN⟩ := Iteration.reach (fun s : State => s.pattern.area) State.logSize base init
    hC decreasing_step hk
  letI := s.enum
  have hcard := Fintype.card_pos_iff.mpr (pattern_nonempty s.pattern)
  obtain ⟨σ,hs⟩ := s.pattern.exists_permutationArea_le hn0
  refine ⟨σ,hs.trans ?_⟩
  have hz : 2*C*k = Real.log n/2 := by dsimp [k]; field_simp; norm_num
  have hgrid := size_on_grid hn hcard (hN.trans_eq hz)
  have harea : s.pattern.area ≤ 4*C/Real.log n := by
    simpa [k, div_div_eq_mul_div] using ha
  linarith [add_div (4*C) 4 (Real.log (n:ℝ))]

end PermutationStrips.FiniteUpper
end Mod_FiniteUpper


section OMAProof

open MeasureTheory Set

private theorem area_le_permutationArea {n : ℕ} (hn : 0 < n) (p : Equiv.Perm (Fin n)) :
    OMA.S_mo_514628.area p ≤ PermutationStrips.Crossings.permutationArea p := by
  let A : Set (ℝ × ℝ) := ⋃ i, OMA.S_mo_514628.parallelogram p i
  let B : Set (ℝ × ℝ) := ⋃ i : Fin n,
    PermutationStrips.Crossings.strip (n : ℝ)⁻¹ (i.val : ℝ) ((p i).val : ℝ)
  let R : Set (ℝ × ℝ) := Ioc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  let Z : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsub : A ⊆ Prod.swap ⁻¹' (R ∩ B) ∪ Z := by
    intro z hz
    rcases mem_iUnion.mp hz with ⟨i, hi⟩
    change 0 ≤ z.2 ∧ z.2 ≤ 1 ∧
      (((1 - z.2) * (i.val : ℝ) + z.2 * ((p i).val : ℝ)) / (n : ℝ) ≤ z.1 ∧
       z.1 ≤ ((1 - z.2) * (i.val : ℝ) + z.2 * ((p i).val : ℝ)) / (n : ℝ) + 1 / (n : ℝ)) at hi
    rcases hi with ⟨hy0, hy1, hx0, hx1⟩
    have hi_le : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    have hpi_le : ((p i).val : ℝ) + 1 ≤ n := by exact_mod_cast (p i).isLt
    have hleft_nonneg : 0 ≤ ((1 - z.2) * (i.val : ℝ) + z.2 * ((p i).val : ℝ)) / (n : ℝ) := by
      positivity
    have hright_le : ((1 - z.2) * (i.val : ℝ) + z.2 * ((p i).val : ℝ)) / (n : ℝ) + 1 / (n : ℝ) ≤ 1 := by
      rw [← add_div, div_le_one hn0]
      nlinarith [mul_nonneg (sub_nonneg.mpr hy1) (sub_nonneg.mpr hi_le),
        mul_nonneg hy0 (sub_nonneg.mpr hpi_le)]
    have hx_mem : z.1 ∈ Icc (0 : ℝ) 1 := ⟨hleft_nonneg.trans hx0, hx1.trans hright_le⟩
    rcases eq_or_lt_of_le hy0 with hy_zero | hy_pos
    · exact Or.inr ⟨hx_mem, hy_zero.symm⟩
    · refine Or.inl ⟨⟨⟨hy_pos, hy1⟩, hx_mem⟩, mem_iUnion.mpr ⟨i, ?_⟩⟩
      change (n : ℝ)⁻¹ * PermutationStrips.Crossings.path (i.val : ℝ) ((p i).val : ℝ) z.2 ≤ z.1 ∧
        z.1 ≤ (n : ℝ)⁻¹ * (PermutationStrips.Crossings.path (i.val : ℝ) ((p i).val : ℝ) z.2 + 1)
      unfold PermutationStrips.Crossings.path
      constructor
      · refine le_trans (le_of_eq ?_) hx0
        ring
      · refine le_trans hx1 (le_of_eq ?_)
        ring
  have hZ : volume Z = 0 := by
    simp [Z, Measure.volume_eq_prod, Measure.prod_prod]
  have hBmeas : MeasurableSet (R ∩ B) :=
    (measurableSet_Ioc.prod measurableSet_Icc).inter
      (MeasurableSet.iUnion fun _ => PermutationStrips.Crossings.measurable_strip ..)
  have hvol_swap : volume (Prod.swap ⁻¹' (R ∩ B)) = volume (R ∩ B) :=
    (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).measure_preimage hBmeas.nullMeasurableSet
  have hsq : volume (R ∩ B) = PermutationStrips.Crossings.squareMeasure B := by
    unfold PermutationStrips.Crossings.squareMeasure
      PermutationStrips.Crossings.timeMeasure PermutationStrips.Crossings.spaceMeasure
    rw [Measure.prod_restrict, Measure.restrict_apply' (measurableSet_Ioc.prod measurableSet_Icc),
      ← Measure.volume_eq_prod]
    congr 1
    ext z
    simp [R, and_comm]
  have hvol : volume A ≤ PermutationStrips.Crossings.squareMeasure B := by
    calc
      volume A ≤ volume (Prod.swap ⁻¹' (R ∩ B) ∪ Z) := measure_mono hsub
      _ ≤ volume (Prod.swap ⁻¹' (R ∩ B)) + volume Z := measure_union_le _ _
      _ = PermutationStrips.Crossings.squareMeasure B := by rw [hZ, add_zero, hvol_swap, hsq]
  exact ENNReal.toReal_mono (measure_ne_top _ _) hvol

end OMAProof

theorem OMA.solution : type_of% @OMA.S_mo_514628.main := by
  obtain ⟨C, hC, h⟩ := PermutationStrips.FiniteUpper.permutation_upper
  refine ⟨C, hC, 2, le_rfl, fun n hn => ?_⟩
  obtain ⟨p, hp⟩ := h n hn
  exact ⟨p, (area_le_permutationArea (by omega) p).trans hp⟩
