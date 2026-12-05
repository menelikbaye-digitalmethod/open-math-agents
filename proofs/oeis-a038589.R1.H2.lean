import OMAReductions.R_oeis_a038589_R1

namespace ChordGeo

/-- The upper semicircle of radius `R`, as a function of its horizontal coordinate. -/
noncomputable def f (R t : ℝ) : ℝ := Real.sqrt (R ^ 2 - t ^ 2)

theorem concaveOn_Icc (R : ℝ) (hR : 0 ≤ R) :
    ConcaveOn ℝ (Set.Icc 0 R) (f R) := by
  refine ⟨convex_Icc 0 R, ?_⟩
  intro x hx y hy a b ha hb hab
  dsimp [f]
  let u := Real.sqrt (R ^ 2 - x ^ 2)
  let v := Real.sqrt (R ^ 2 - y ^ 2)
  have hx0 : 0 ≤ x := hx.1
  have hxR : x ≤ R := hx.2
  have hy0 : 0 ≤ y := hy.1
  have hyR : y ≤ R := hy.2
  have hxrad : 0 ≤ R ^ 2 - x ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hxR) (add_nonneg hx0 hR)]
  have hyrad : 0 ≤ R ^ 2 - y ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hyR) (add_nonneg hy0 hR)]
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hxu : x ^ 2 + u ^ 2 = R ^ 2 := by
    dsimp [u]
    rw [Real.sq_sqrt hxrad]
    ring
  have hyv : y ^ 2 + v ^ 2 = R ^ 2 := by
    dsimp [v]
    rw [Real.sq_sqrt hyrad]
    ring
  have hxsq : (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
  have husq : (a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v))]
  have hdisk : (a * x + b * y) ^ 2 + (a * u + b * v) ^ 2 ≤ R ^ 2 := by
    nlinarith [hxsq, husq, hxu, hyv]
  have hrad : 0 ≤ R ^ 2 - (a * x + b * y) ^ 2 := by nlinarith
  have hsum : 0 ≤ a * u + b * v := by positivity
  exact (Real.le_sqrt hsum hrad).2 (by nlinarith [hdisk])

theorem antitoneOn_Icc (R : ℝ) (_hR : 0 ≤ R) :
    AntitoneOn (f R) (Set.Icc 0 R) := by
  intro x hx y hy hxy
  dsimp [f]
  apply Real.sqrt_le_sqrt
  nlinarith [sq_nonneg (y - x), hx.1]

theorem continuousOn_Icc (R : ℝ) :
    ContinuousOn (f R) (Set.Icc 0 R) := by
  have hc : Continuous (fun t : ℝ => Real.sqrt (R ^ 2 - t ^ 2)) := by fun_prop
  exact hc.continuousOn

end ChordGeo

open MeasureTheory

namespace ChordCells

theorem integral_affine (a c d : ℝ) :
    (∫ t in a..a+1, c + d * (t-a)) = c + d / 2 := by
  rw [intervalIntegral.integral_add ((continuous_const (y := c)).intervalIntegrable _ _)
      ((show Continuous (fun t : ℝ => d*(t-a)) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (f := fun t : ℝ => t) (g := fun _ => a)
      (continuous_id.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul]
  ring

theorem qlower {f : ℝ → ℝ} {R a : ℝ} (h : ConcaveOn ℝ (Set.Icc 0 R) f)
    (hc : Continuous f) (ha : 0 ≤ a) (hb : a+1 ≤ R) :
    (f a + f (a+1)) / 2 ≤ ∫ t in a..a+1, f t := by
  have hi := intervalIntegral.integral_mono_on (μ := volume) (by linarith : a ≤ a+1)
    ((show Continuous (fun t : ℝ => f a + (f (a+1)-f a)*(t-a)) by fun_prop).intervalIntegrable _ _)
    (hc.intervalIntegrable _ _) (by
      intro t ht
      have h₁ : t ≤ a+1 := ht.2
      have h₂ : a ≤ t := ht.1
      have hh := h.2 (show a ∈ Set.Icc 0 R from ⟨ha, by linarith⟩)
        (show a+1 ∈ Set.Icc 0 R from ⟨by linarith, hb⟩)
        (show 0 ≤ a+1-t by linarith) (show 0 ≤ t-a by linarith) (by ring)
      simp only [smul_eq_mul] at hh
      rw [show (a+1-t)*a+(t-a)*(a+1)=t by ring] at hh
      linarith)
  rw [integral_affine] at hi
  linarith

theorem qupper {f : ℝ → ℝ} {R a : ℝ} (h : ConcaveOn ℝ (Set.Icc 0 R) f)
    (hc : Continuous f) (ha : 1 ≤ a) (hb : a+1 ≤ R) :
    (∫ t in a..a+1, f t) ≤ f a + (f a - f (a-1)) / 2 := by
  rw [← integral_affine]
  apply intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable _ _)
    ((show Continuous (fun t : ℝ => f a + (f a-f (a-1))*(t-a)) by fun_prop).intervalIntegrable _ _)
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hlt
  · simp
  have hh := h.slope_anti_adjacent (show a-1 ∈ Set.Icc 0 R from ⟨by linarith, by linarith⟩)
    (show t ∈ Set.Icc 0 R from ⟨by linarith, ht.2.trans hb⟩) (by linarith : a-1 < a) hlt
  rw [show a-(a-1)=1 by ring, div_one, div_le_iff₀ (sub_pos.mpr hlt)] at hh
  linarith

theorem qfirst {f : ℝ → ℝ} {R : ℝ} (h : AntitoneOn f (Set.Icc 0 R))
    (hc : Continuous f) (hR : 1 ≤ R) : (∫ t in (0:ℝ)..1, f t) ≤ f 0 := by
  have hh := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0:ℝ) ≤ 1)
    (hc.intervalIntegrable _ _) ((continuous_const (y := f 0)).intervalIntegrable _ _) (by
      intro t ht
      exact h ⟨le_rfl, by linarith⟩ ⟨ht.1, ht.2.trans hR⟩ ht.1)
  simpa using hh

end ChordCells

/-!
Algebraic assembly for the trapezoid error bounds on unit intervals.
-/

namespace ChordQ

open MeasureTheory intervalIntegral Finset

/-- The trapezoid sum is the sum of the unit trapezoids. -/
theorem sum_unit_trapezoids (m : ℕ) (f : ℝ → ℝ) :
    (∑ k ∈ Finset.range m, (f k + f (k + 1)) / 2) =
      (∑ k ∈ Finset.range m, f k) - f 0 / 2 + f m / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      rw [ih]
      push_cast
      ring

/-- Local lower bounds and a telescoping upper bound for unit interval errors
assemble into a global trapezoid estimate. The first interval has its own
upper bound; subsequent intervals are bounded by successive differences of
vertical drops. -/
theorem trapezoid_telescope {m : ℕ} (hm : 1 ≤ m) (f : ℝ → ℝ)
    (hInt : ∀ k < m, IntervalIntegrable f volume (k : ℝ) (k + 1))
    (hanti : AntitoneOn f (Set.Icc (0 : ℝ) m))
    (hlo : ∀ k < m,
      0 ≤ (∫ x in (k : ℝ)..(k + 1), f x) - (f k + f (k + 1)) / 2)
    (hfirst : (∫ x in (0 : ℝ)..1, f x) - (f 0 + f 1) / 2 ≤ (f 0 - f 1) / 2)
    (hstep : ∀ k, 1 ≤ k → k < m →
      (∫ x in (k : ℝ)..(k + 1), f x) - (f k + f (k + 1)) / 2 ≤
        ((f k - f (k + 1)) - (f (k - 1) - f k)) / 2) :
    0 ≤ (∫ x in (0 : ℝ)..m, f x) -
        ((∑ k ∈ Finset.range m, f k) - f 0 / 2 + f m / 2) ∧
      (∫ x in (0 : ℝ)..m, f x) -
        ((∑ k ∈ Finset.range m, f k) - f 0 / 2 + f m / 2) ≤ f (m - 1) - f m := by
  let E : ℕ → ℝ := fun k =>
    (∫ x in (k : ℝ)..(k + 1), f x) - (f k + f (k + 1)) / 2
  let d : ℕ → ℝ := fun k => f k - f (k + 1)
  have hsumInt :
      (∑ k ∈ Finset.range m, ∫ x in (k : ℝ)..(k + 1), f x) =
        ∫ x in (0 : ℝ)..m, f x := by
    simpa using (intervalIntegral.sum_integral_adjacent_intervals
      (f := f) (μ := volume) (a := fun k : ℕ => (k : ℝ))
      (n := m) (fun k hk => by simpa only [Nat.cast_add, Nat.cast_one] using hInt k hk))
  have hsumE :
      (∫ x in (0 : ℝ)..m, f x) -
        ((∑ k ∈ Finset.range m, f k) - f 0 / 2 + f m / 2) =
      ∑ k ∈ Finset.range m, E k := by
    rw [← hsumInt, ← sum_unit_trapezoids]
    simp only [E]
    rw [Finset.sum_sub_distrib]
  have hlowSum : 0 ≤ ∑ k ∈ Finset.range m, E k := by
    apply Finset.sum_nonneg
    intro k hk
    exact hlo k (Finset.mem_range.mp hk)
  have hupperSum :
      (∑ k ∈ Finset.range m, E k) ≤ d (m - 1) := by
    have aux : ∀ j, j + 1 ≤ m →
        (∑ k ∈ Finset.range (j + 1), E k) ≤ d j / 2 := by
      intro j
      induction j with
      | zero =>
          intro _
          simpa [E, d] using hfirst
      | succ j ih =>
          intro hj
          rw [Finset.sum_range_succ]
          have hprev := ih (by omega)
          have hnext := hstep (j + 1) (by omega) (by omega)
          have hnext' : E (j + 1) ≤ (d (j + 1) - d j) / 2 := by
            simpa [E, d, Nat.cast_add, Nat.cast_one,
              Nat.cast_sub (by omega : 1 ≤ j + 1)] using hnext
          calc
            (∑ k ∈ Finset.range (j + 1), E k) + E (j + 1) ≤
                d j / 2 + (d (j + 1) - d j) / 2 := add_le_add hprev hnext'
            _ = d (j + 1) / 2 := by ring
    have hpartial := aux (m - 1) (by omega)
    have hmle : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast Nat.sub_le m 1
    have hmem : ((m - 1 : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) m :=
      ⟨by positivity, hmle⟩
    have hmem' : (m : ℝ) ∈ Set.Icc (0 : ℝ) m := by simp
    have hdrop : 0 ≤ d (m - 1) := by
      dsimp [d]
      have hmcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hm
      rw [hmcast]
      exact sub_nonneg.mpr (hanti hmem hmem' hmle)
    have hsum : (∑ k ∈ Finset.range m, E k) ≤ d (m - 1) / 2 := by
      simpa only [Nat.sub_add_cancel hm] using hpartial
    linarith
  constructor
  · rw [hsumE]
    exact hlowSum
  · rw [hsumE]
    simpa [d, Nat.cast_sub hm, Nat.cast_add, Nat.cast_one,
      Nat.sub_add_cancel hm] using hupperSum

end ChordQ

namespace ChordArea

theorem quarter_disk (R : ℝ) (hR : 0 ≤ R) :
    (∫ t in (0:ℝ)..R, Real.sqrt (R^2-t^2)) = Real.pi * R^2 / 4 := by
  let g := fun t : ℝ => Real.sqrt (1-t^2)
  have hc : Continuous g := by dsimp [g]; fun_prop
  have symm : (∫ t in (0:ℝ)..1, g t) = ∫ t in (-1:ℝ)..0, g t := by
    simpa [g] using (intervalIntegral.integral_comp_neg (a := 0) (b := 1) g)
  have whole := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-1) 0 (μ := MeasureTheory.volume))
    (hc.intervalIntegrable 0 1)
  have hunit : (∫ t in (0:ℝ)..1, g t) = Real.pi / 4 := by
    rw [← symm] at whole
    have ha : (∫ t in (-1:ℝ)..1, g t) = Real.pi/2 := integral_sqrt_one_sub_sq
    linarith
  have scale (x : ℝ) : Real.sqrt (R^2 - (x*R)^2) = R*g x := by
    rw [show R^2 - (x*R)^2 = R^2*(1-x^2) by ring,
      Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR]
  have h := intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1)
    (fun t : ℝ => Real.sqrt (R^2-t^2)) R
  simp only [zero_mul, one_mul, smul_eq_mul, scale, intervalIntegral.integral_const_mul, hunit] at h
  rw [← h]
  ring

end ChordArea

open Asymptotics Filter MeasureTheory

namespace ChordBound

theorem symmetricSum (f : ℝ → ℝ) (he : ∀ x, f (-x) = f x) (m : ℕ) :
    (∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), f k) =
      2 * (∑ k ∈ Finset.range m, f k) - f 0 + 2 * f m := by
  induction m with
  | zero => simp; ring
  | succ m ih =>
    have hS : Finset.Icc (-((m+1 : ℕ) : ℤ)) ((m+1 : ℕ) : ℤ) =
        insert (-((m+1 : ℕ) : ℤ)) (insert ((m+1 : ℕ) : ℤ) (Finset.Icc (-(m : ℤ)) (m : ℤ))) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hS, Finset.sum_insert, Finset.sum_insert, ih, Finset.sum_range_succ]
    · simp only [Int.cast_neg, Int.cast_natCast, he]
      ring
    · simp
    · simp
      omega

theorem radiusError {R : ℝ} (hR : 1 ≤ R) (m : ℕ) (hm : (m : ℝ) ≤ R)
    (hlt : R < (m : ℝ) + 1) (f : ℝ → ℝ) (hf : f = fun t => Real.sqrt (R^2 - t^2))
    (hq : 0 ≤ (∫ x in (0:ℝ)..m, f x) -
        ((∑ k ∈ Finset.range m, f k) - f 0 / 2 + f m / 2) ∧
      (∫ x in (0:ℝ)..m, f x) - ((∑ k ∈ Finset.range m, f k) - f 0 / 2 + f m / 2)
        ≤ f ((m:ℝ)-1) - f m) :
    |(∑ k ∈ Finset.Icc (-(m:ℤ)) (m:ℤ), f k) - 2 * (∫ x in (0:ℝ)..R, f x)| ≤
      10 * Real.sqrt R := by
  have hRoot := Real.sq_sqrt (show 0 ≤ R by linarith)
  have edge (t : ℝ) (ht : (m:ℝ)-1 ≤ t) (htr : t ≤ R) (ht0 : 0 ≤ t) :
      f t ≤ 2 * Real.sqrt R := by
    rw [hf]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have hprod := mul_le_mul (show R-t ≤ 2 by linarith) (show R+t ≤ 2*R by linarith)
      (show 0 ≤ R+t by linarith) (by norm_num : (0:ℝ) ≤ 2)
    nlinarith
  have hm1 : 1 ≤ (m:ℝ) := by
    have : 1 ≤ m := by
      by_contra! h
      have hz : m = 0 := by omega
      rw [hz] at hlt
      norm_num at hlt
      linarith
    exact_mod_cast this
  have hmnon : 0 ≤ f m := by rw [hf]; positivity
  have he := edge ((m:ℝ)-1) (by rfl) (by linarith) (by linarith)
  have hem := edge m (by linarith) hm (by linarith)
  have ht : |∫ x in (m:ℝ)..R, f x| ≤ 2 * Real.sqrt R := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (m:ℝ)) (b := R)
      (f := f) (C := 2 * Real.sqrt R) (by
        intro t ht
        rw [Set.uIoc_of_le hm] at ht
        rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f t by rw [hf]; positivity)]
        exact edge t (by linarith [ht.1]) ht.2 (by linarith [ht.1]))
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hm)] at hb
    calc
      _ ≤ _ := hb
      _ ≤ _ := by nlinarith [mul_nonneg (Real.sqrt_nonneg R) (show 0 ≤ 1-(R-m) by linarith)]
  have hc : Continuous f := by rw [hf]; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (0:ℝ) m) (hc.intervalIntegrable (m:ℝ) R)]
  rw [symmetricSum f (by intro x; simp [hf]) m, abs_le]
  obtain ⟨ht₁, ht₂⟩ := abs_le.mp ht
  constructor <;> linarith [hq.1, hq.2, Real.sqrt_nonneg R]

theorem h2_of_radius_bound
    (bound : ∀ R : ℝ, 1 ≤ R →
      |(∑ k ∈ Finset.Icc (-(⌊R⌋₊ : ℤ)) (⌊R⌋₊ : ℤ), Real.sqrt (R^2 - (k:ℝ)^2))
        - Real.pi * R^2 / 2| ≤ 10 * Real.sqrt R) : OMA.R_oeis_a038589_R1.H2 := by
  intro ε hε
  apply isBigO_iff.mpr
  refine ⟨40, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hnR : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  let R := Real.sqrt (4 * (n:ℝ) / 3)
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R^2 = 4 * (n:ℝ) / 3 := Real.sq_sqrt (by positivity)
  have hR : 1 ≤ R := by nlinarith
  have hs3 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hspos := Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 3)
  have row (x : ℤ) : Real.sqrt (4 * (n:ℝ) - 3 * (x:ℝ)^2) =
      Real.sqrt 3 * Real.sqrt (R^2 - (x:ℝ)^2) := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3), hR2]
    congr 1
    ring
  have area : 2 * Real.pi / Real.sqrt 3 * n = Real.sqrt 3 * (Real.pi * R^2 / 2) := by
    rw [hR2]
    field_simp
    ring_nf
    rw [hs3]
    ring
  have hn0 : 0 ≤ (n:ℝ) := by positivity
  have hhalf := Real.sq_sqrt hn0
  have hsq : R ≤ 4 * Real.sqrt n := by nlinarith [Real.sqrt_nonneg (n:ℝ)]
  have hroot : Real.sqrt R ≤ 2 * Real.sqrt (Real.sqrt n) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt (Real.sqrt_nonneg (n:ℝ))]
  have hpow : Real.sqrt (Real.sqrt n) = (n:ℝ) ^ ((1:ℝ)/4) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hn0]
    norm_num
  have hexp := Real.rpow_le_rpow_of_exponent_le hnR (show (1:ℝ)/4 ≤ 1/4+ε by linarith)
  have hb := bound R hR
  change ‖(∑ x ∈ Finset.Icc (-(⌊R⌋₊ : ℤ)) (⌊R⌋₊ : ℤ), Real.sqrt (4*(n:ℝ)-3*(x:ℝ)^2)) -
      2 * Real.pi / Real.sqrt 3 * n‖ ≤ 40 * ‖(n:ℝ) ^ ((1:ℝ)/4+ε)‖
  simp only [row, ← Finset.mul_sum, area, ← mul_sub, Real.norm_eq_abs, abs_mul,
    abs_of_pos hspos, abs_of_nonneg (Real.rpow_nonneg hn0 _)]
  calc
    _ ≤ Real.sqrt 3 * (10 * Real.sqrt R) := mul_le_mul_of_nonneg_left hb hspos.le
    _ ≤ 2 * (10 * Real.sqrt R) := by
      gcongr
      nlinarith
    _ ≤ 40 * ((n:ℝ) ^ ((1:ℝ)/4+ε)) := by rw [← hpow] at hexp; linarith

end ChordBound

open MeasureTheory

namespace ChordBound

theorem semicircle_sum_estimate (R : ℝ) (hR : 1 ≤ R) :
    |(∑ k ∈ Finset.Icc (-(⌊R⌋₊ : ℤ)) (⌊R⌋₊ : ℤ), Real.sqrt (R^2-(k:ℝ)^2))
      - Real.pi * R^2 / 2| ≤ 10 * Real.sqrt R := by
  let m := ⌊R⌋₊
  have hR0 : 0 ≤ R := by linarith
  have hm : (m : ℝ) ≤ R := Nat.floor_le hR0
  have hlt : R < (m : ℝ) + 1 := Nat.lt_floor_add_one R
  have hm1 : 1 ≤ m := (Nat.le_floor_iff hR0).mpr (by simpa using hR)
  let f := ChordGeo.f R
  have hc : Continuous f := by
    change Continuous (fun t : ℝ => Real.sqrt (R^2-t^2))
    fun_prop
  have conc := ChordGeo.concaveOn_Icc R hR0
  have anti := ChordGeo.antitoneOn_Icc R hR0
  have last_le {k : ℕ} (hk : k < m) : (k:ℝ)+1 ≤ R := by
    have h : (k:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast hk
    exact h.trans hm
  have trap := ChordQ.trapezoid_telescope hm1 f
    (fun _ _ => hc.intervalIntegrable _ _)
    (anti.mono (Set.Icc_subset_Icc_right hm))
    (by intro k hk; exact sub_nonneg.mpr (ChordCells.qlower conc hc (by positivity) (last_le hk)))
    (by linarith [ChordCells.qfirst anti hc hR])
    (by
      intro k hk hkm
      have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
      have h := ChordCells.qupper conc hc hk' (last_le hkm)
      linarith)
  have h := radiusError hR m hm hlt f rfl trap
  change |(∑ k ∈ Finset.Icc (-(m:ℤ)) (m:ℤ), f k) - Real.pi * R^2 / 2| ≤ _
  have area : (∫ t in (0:ℝ)..R, f t) = Real.pi * R^2 / 4 := ChordArea.quarter_disk R hR0
  rwa [area, show 2 * (Real.pi * R^2 / 4) = Real.pi * R^2 / 2 by ring] at h

end ChordBound

theorem OMA.solution : OMA.R_oeis_a038589_R1.H2 := by
  exact ChordBound.h2_of_radius_bound ChordBound.semicircle_sum_estimate
