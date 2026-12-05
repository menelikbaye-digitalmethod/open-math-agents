import OMAStatements.S_mo_300854
import Mathlib

/-!
# Proof of mo-300854: time averages of the kernel along the line of slope sqrt 2, with a rate

Notation: `sg x = |sin (π (x - 1/4))|`, so the radicand is `Er (x, y) = 2 sg x ^ 2 + 2 sg y ^ 2`,
`El x = Er (x, √2 x)`, and `ph = sg ^ (-3/4)` is a 1-periodic locally integrable function.

Limit (first conjunct, `main_aux` and `conj1`).
1. Number theory: `1 ≤ |√2 q - p| (√2 |q| + |p|)` for integers `q ≠ 0`, `p`. Hence the line stays
   at distance at least `1/(250 N)` from the singular lattice for `|x| ≤ N` (`sep`), and the points
   `√2 k` with `k < N` are `1/(4N)`-separated modulo 1 (`sep2`).
2. Tail (`tail_real`): `∫_0^T El ^ (-3/4) ≤ 750 T (∫_0^1 ph)^2` for `T ≥ 1`. The value of
   `El ^ (-3/4)` at a point of the line is at most `3 ph(x) ph(z)` for all `z` in a vertical window
   of radius `ρ = 1/(250 N)` (`strip_pt`), and the `N` windows over a common `x` modulo 1 are
   disjoint modulo 1 (`unfold_sum`).
3. Equidistribution of the line for trigonometric polynomials (`Trig.good`), then for continuous
   functions of the radicand by the Weierstrass theorem (`equi_cont`).
4. Truncations `tr δ` of `e ↦ 1/√e`: the error along the line is at most `δ El ^ (-3/4)`
   (`tr_diff`), the error on the square tends to zero by dominated convergence (`trunc_sq`), where
   the kernel is at most `ph ⊗ ph` almost everywhere, which gives integrability on the square.
5. Fubini (`iter_eq`) turns the integral over the square into the iterated integral.

Rate (second conjunct, `rate`, with exponent `1/16`), without approximation theory.
6. Pell fractions (`pell_exists`): for `Q ≥ 1` there are coprime `p, q` with `Q ≤ q ≤ 3Q` and
   `|√2 q - p| ≤ 1/q`.
7. For a continuous 1-periodic `L`-Lipschitz `ψ`, `|∑_{j<q} ψ(√2 j + c) - q ∫_0^1 ψ| ≤ 2L`
   (`block_shift`): `√2 j` is within `1/q` of `jp/q`, the map `j ↦ jp mod q` is a permutation, and
   a Riemann sum with `q` equal steps has error at most `L`. Induction over blocks (`blocks`).
8. The truncation `tr (1/u) ∘ Er` is bounded by `u^2` and `4u^6`-Lipschitz in the second variable
   (`tr_lip`), so its time average over `[0,T]` differs from its iterated integral by at most
   `(2 q u^2 + 8 u^6 T/q)/T` (`mid_real`).
9. With `u = T^(1/16)` and `q` between `u^7` and `3u^7`, the three errors (line tail, middle,
   square tail `sq_tail`) add up to at most `(750 I^2 + I^2 + 14)/T^(1/16)`, `I = ∫_0^1 ph`.
-/

namespace Mo300854
open Real MeasureTheory Set Filter Topology

/-- `sg x = |sin (π (x - 1/4))|`, so that `1 - sin (2 π x) = 2 * sg x ^ 2`. -/
noncomputable def sg (x : ℝ) : ℝ := |Real.sin (π * (x - 1/4))|

lemma sg_nonneg (x : ℝ) : 0 ≤ sg x := abs_nonneg _

lemma sg_le_one (x : ℝ) : sg x ≤ 1 := Real.abs_sin_le_one _

lemma sg_periodic : Function.Periodic sg 1 := by
  intro x
  unfold sg
  have : π * (x + 1 - 1/4) = π * (x - 1/4) + π := by ring
  rw [this, Real.sin_add_pi, abs_neg]

lemma sg_continuous : Continuous sg := by unfold sg; fun_prop

lemma one_sub_sin (x : ℝ) : 1 - Real.sin (2 * π * x) = 2 * sg x ^ 2 := by
  unfold sg
  rw [sq_abs]
  have h : 2 * π * x = 2 * (π * (x - 1/4)) + π / 2 := by ring
  rw [h, Real.sin_add_pi_div_two, Real.cos_two_mul]
  have := Real.sin_sq_add_cos_sq (π * (x - 1/4))
  linarith

lemma sg_ge (x : ℝ) (m : ℤ) (h : |x - 1/4 - m| ≤ 1/2) : 2 * |x - 1/4 - m| ≤ sg x := by
  unfold sg
  have e : π * (x - 1/4) = π * (x - 1/4 - m) + m * π := by ring
  rw [e, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  generalize x - 1/4 - (m:ℝ) = a at h ⊢
  have hpi := Real.pi_pos
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha] at h ⊢
    have h1 : 0 ≤ π * a := by positivity
    have h2 : π * a ≤ π / 2 := by nlinarith
    have h4 := Real.mul_le_sin h1 h2
    have h3 : 2 / π * (π * a) = 2 * a := by field_simp
    rw [h3] at h4
    exact h4.trans (le_abs_self _)
  · rw [abs_of_nonpos ha] at h ⊢
    have h1 : 0 ≤ π * (-a) := by nlinarith
    have h2 : π * (-a) ≤ π / 2 := by nlinarith
    have h4 := Real.mul_le_sin h1 h2
    have h3 : 2 / π * (π * (-a)) = 2 * (-a) := by field_simp
    rw [h3] at h4
    have h5 : Real.sin (π * (-a)) = - Real.sin (π * a) := by rw [mul_neg, Real.sin_neg]
    rw [h5] at h4
    exact h4.trans (neg_le_abs _)

lemma sg_lip (y z : ℝ) : sg z ≤ sg y + 4 * |z - y| := by
  unfold sg
  have h1 := abs_abs_sub_abs_le_abs_sub (Real.sin (π * (z - 1/4))) (Real.sin (π * (y - 1/4)))
  have h2 := Real.abs_sin_sub_sin_le (π * (z - 1/4)) (π * (y - 1/4))
  have h3 : π * (z - 1/4) - π * (y - 1/4) = π * (z - y) := by ring
  rw [h3, abs_mul, abs_of_pos Real.pi_pos] at h2
  have h4 := (abs_le.1 h1).2
  have h5 : π * |z - y| ≤ 4 * |z - y| :=
    mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)
  linarith

lemma sqrt2_bounds : (1.41 : ℝ) < √2 ∧ √2 < 1.42 := by
  constructor
  · rw [show (1.41:ℝ) = √(1.41^2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (1.42:ℝ) = √(1.42^2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma dioph (q p : ℤ) (hq : q ≠ 0) :
    1 ≤ |√2 * q - p| * (√2 * |(q:ℝ)| + |(p:ℝ)|) := by
  have h2 : (√2:ℝ)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hirr : Irrational (√2 * q) := irrational_sqrt_two.mul_intCast hq
  have hne1 : √2 * q - p ≠ 0 := sub_ne_zero.2 (hirr.ne_int p)
  have hne2 : √2 * q + p ≠ 0 := by
    have := hirr.ne_int (-p)
    intro h
    apply this
    push_cast
    linarith
  have e : (√2 * q - p) * (√2 * q + p) = ((2 * q^2 - p^2 : ℤ) : ℝ) := by
    push_cast
    linear_combination (q:ℝ)^2 * h2
  have hz : (2 * q^2 - p^2 : ℤ) ≠ 0 := by
    intro hz
    rw [hz] at e
    simp only [Int.cast_zero, mul_eq_zero] at e
    rcases e with e | e
    · exact hne1 e
    · exact hne2 e
  have h1 : (1:ℝ) ≤ |((2 * q^2 - p^2 : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hz
  rw [← e, abs_mul] at h1
  have h3 : |√2 * q + p| ≤ √2 * |(q:ℝ)| + |(p:ℝ)| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < √2)]
  exact h1.trans (mul_le_mul_of_nonneg_left h3 (abs_nonneg _))

lemma sep (N : ℝ) (hN : 1 ≤ N) (x : ℝ) (hx : |x| ≤ N) :
    4 * (1 / (250 * N))^2 ≤ sg x ^ 2 + sg (√2 * x) ^ 2 := by
  obtain ⟨hs1, hs2⟩ := sqrt2_bounds
  have ha : |x - 1/4 - (round (x - 1/4) : ℤ)| ≤ 1/2 := abs_sub_round _
  have hb : |√2 * x - 1/4 - (round (√2 * x - 1/4) : ℤ)| ≤ 1/2 := abs_sub_round _
  have ga := sg_ge x _ ha
  have gb := sg_ge (√2 * x) _ hb
  generalize round (x - 1/4) = m at ha ga
  generalize round (√2 * x - 1/4) = n at hb gb
  have hq : (4 * m + 1 : ℤ) ≠ 0 := by omega
  have hd := dioph (4*m+1) (4*n+1) hq
  have e : √2 * ((4*m+1 : ℤ):ℝ) - ((4*n+1:ℤ):ℝ)
      = 4 * ((√2 * x - 1/4 - n) - √2 * (x - 1/4 - m)) := by push_cast; ring
  rw [e] at hd
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  obtain ⟨ha1, ha2⟩ := abs_le.1 ha
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  have hy : |√2 * x| ≤ 1.42 * N := by
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < √2)]
    nlinarith [abs_nonneg x]
  obtain ⟨hy1, hy2⟩ := abs_le.1 hy
  have hm : |(m:ℝ)| ≤ N + 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have hn : |(n:ℝ)| ≤ 1.42 * N + 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have hqa : |((4*m+1 : ℤ):ℝ)| ≤ 9 * N := by
    push_cast
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    norm_num
    linarith
  have hpa : |((4*n+1 : ℤ):ℝ)| ≤ 10.68 * N := by
    push_cast
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    norm_num
    linarith
  have hS : √2 * |((4*m+1 : ℤ):ℝ)| + |((4*n+1 : ℤ):ℝ)| ≤ 25 * N := by
    nlinarith [abs_nonneg ((4*m+1 : ℤ):ℝ)]
  generalize x - 1/4 - (m:ℝ) = a at *
  generalize √2 * x - 1/4 - (n:ℝ) = b at *
  have hd2 : 1 ≤ |4 * (b - √2 * a)| * (25 * N) :=
    hd.trans (mul_le_mul_of_nonneg_left hS (abs_nonneg _))
  have hd3 : |4 * (b - √2 * a)| ≤ 4 * (|b| + 1.42 * |a|) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
    have := abs_sub (b) (√2 * a)
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < √2)] at this
    nlinarith [abs_nonneg a]
  have hNpos : (0:ℝ) < N := by linarith
  set t : ℝ := 1 / (250 * N) with ht
  have htpos : 0 < t := by positivity
  have htN : t * (250 * N) = 1 := by rw [ht]; field_simp
  have hkey : 2.5 * t ≤ |b| + 1.42 * |a| := by
    by_contra hc
    push_neg at hc
    have h5 : |4 * (b - √2 * a)| < 10 * t := by linarith
    have h6 : |4 * (b - √2 * a)| * (25 * N) < 10 * t * (25 * N) :=
      mul_lt_mul_of_pos_right h5 (by positivity)
    nlinarith
  have hA := abs_nonneg a
  have hB := abs_nonneg b
  have hfin : t^2 ≤ |a|^2 + |b|^2 := by
    nlinarith [sq_nonneg (1.42 * |b| - |a|), mul_self_le_mul_self (by positivity) hkey]
  have h7 : (2 * |a|)^2 ≤ sg x ^ 2 := pow_le_pow_left₀ (by positivity) ga 2
  have h8 : (2 * |b|)^2 ≤ sg (√2 * x) ^ 2 := pow_le_pow_left₀ (by positivity) gb 2
  nlinarith

lemma sep2 (N : ℝ) (hN : 1 ≤ N) (j n : ℤ) (hj : j ≠ 0) (hjN : |(j:ℝ)| ≤ N) :
    1 / (4 * N) ≤ |√2 * j - n| := by
  obtain ⟨hs1, hs2⟩ := sqrt2_bounds
  by_contra hlt
  push_neg at hlt
  have hd := dioph j n hj
  have hNpos : (0:ℝ) < N := by linarith
  have h14 : |√2 * j - n| < 1/4 := by
    refine lt_of_lt_of_le hlt ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hn : |(n:ℝ)| ≤ √2 * |(j:ℝ)| + 1/4 := by
    have := abs_sub_abs_le_abs_sub (n:ℝ) (√2 * j)
    rw [abs_sub_comm, abs_mul, abs_of_pos (by positivity : (0:ℝ) < √2)] at this
    linarith
  have hS : √2 * |(j:ℝ)| + |(n:ℝ)| ≤ 4 * N := by nlinarith [abs_nonneg (j:ℝ)]
  have h1 := mul_le_mul_of_nonneg_left hS (abs_nonneg (√2 * j - n))
  have h2 := mul_lt_mul_of_pos_right hlt (by positivity : 0 < 4 * N)
  have h3 : 1 / (4 * N) * (4 * N) = 1 := by field_simp
  linarith

/-- the one-dimensional comparison function -/
noncomputable def ph (z : ℝ) : ℝ := sg z ^ (-(3/4) : ℝ)

lemma ph_nonneg (z : ℝ) : 0 ≤ ph z := Real.rpow_nonneg (sg_nonneg z) _

lemma ph_periodic : Function.Periodic ph 1 := fun z => by unfold ph; rw [sg_periodic z]

lemma ph_measurable : Measurable ph := by
  unfold ph
  exact (sg_continuous.measurable).pow_const _

lemma sg_quarter : sg (1/4) = 0 := by unfold sg; simp

lemma ph_le_right (z : ℝ) (h1 : 1/4 ≤ z) (h2 : z ≤ 3/4) : ph z ≤ (z - 1/4) ^ (-(3/4) : ℝ) := by
  unfold ph
  rcases eq_or_lt_of_le h1 with h | h
  · rw [← h, sg_quarter]; simp
  · have h3 : |z - 1/4 - ((0:ℤ):ℝ)| ≤ 1/2 := by
      rw [abs_le]; constructor <;> push_cast <;> linarith
    have h4 := sg_ge z 0 h3
    have h5 : |z - 1/4 - ((0:ℤ):ℝ)| = z - 1/4 := by
      push_cast; rw [sub_zero, abs_of_pos (by linarith)]
    rw [h5] at h4
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)

lemma ph_le_left (z : ℝ) (h1 : -(1/4) ≤ z) (h2 : z ≤ 1/4) : ph z ≤ (1/4 - z) ^ (-(3/4) : ℝ) := by
  unfold ph
  rcases eq_or_lt_of_le h2 with h | h
  · rw [h, sg_quarter]; simp
  · have h3 : |z - 1/4 - ((0:ℤ):ℝ)| ≤ 1/2 := by
      rw [abs_le]; constructor <;> push_cast <;> linarith
    have h4 := sg_ge z 0 h3
    have h5 : |z - 1/4 - ((0:ℤ):ℝ)| = 1/4 - z := by
      push_cast; rw [sub_zero, abs_of_neg (by linarith)]; ring
    rw [h5] at h4
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)

lemma ph_int (a b : ℝ) : IntervalIntegrable ph volume a b := by
  have hr : (-1:ℝ) < -(3/4) := by norm_num
  have hR : IntervalIntegrable ph volume (1/4) (3/4) := by
    have h0 := (intervalIntegral.intervalIntegrable_rpow' hr (a := 0) (b := 1/2)).comp_sub_right (1/4)
    norm_num at h0
    refine h0.mono_fun' ph_measurable.aestronglyMeasurable ?_
    rw [uIoc_of_le (by norm_num)]
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun z hz => ?_)
    show ‖ph z‖ ≤ _
    rw [Real.norm_of_nonneg (ph_nonneg z)]
    exact ph_le_right z hz.1.le hz.2
  have hL : IntervalIntegrable ph volume (-(1/4)) (1/4) := by
    have h0 := ((intervalIntegral.intervalIntegrable_rpow' hr (a := 0) (b := 1/2)).comp_sub_left (1/4)).symm
    norm_num at h0
    refine h0.mono_fun' ph_measurable.aestronglyMeasurable ?_
    rw [uIoc_of_le (by norm_num)]
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun z hz => ?_)
    show ‖ph z‖ ≤ _
    rw [Real.norm_of_nonneg (ph_nonneg z)]
    exact ph_le_left z hz.1.le hz.2
  have hP : IntervalIntegrable ph volume (-(1/4)) (-(1/4) + 1) := by
    have := hL.trans hR
    norm_num
    exact this
  exact ph_periodic.intervalIntegrable one_ne_zero hP a b

/-- union of the open windows of radius `ρ` around the points of `c + ℤ` -/
def Bset (c ρ : ℝ) : Set ℝ := ⋃ n : ℤ, Set.Ioo (c + n - ρ) (c + n + ρ)

lemma Bset_meas (c ρ : ℝ) : MeasurableSet (Bset c ρ) :=
  MeasurableSet.iUnion fun _ => measurableSet_Ioo

lemma Bset_periodic (c ρ z : ℝ) : z + 1 ∈ Bset c ρ ↔ z ∈ Bset c ρ := by
  simp only [Bset, Set.mem_iUnion, Set.mem_Ioo]
  constructor
  · rintro ⟨n, h1, h2⟩
    exact ⟨n - 1, by push_cast; linarith, by push_cast; linarith⟩
  · rintro ⟨n, h1, h2⟩
    exact ⟨n + 1, by push_cast; linarith, by push_cast; linarith⟩

lemma window (c ρ : ℝ) (hρ : 0 < ρ) (hρ2 : ρ < 1/2) :
    ∫ z in (c - ρ)..(c + ρ), ph z = ∫ z in (0:ℝ)..1, (Bset c ρ).indicator ph z := by
  have per : Function.Periodic ((Bset c ρ).indicator ph) 1 := by
    intro z
    by_cases h : z ∈ Bset c ρ
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((Bset_periodic c ρ z).2 h), ph_periodic z]
    · rw [Set.indicator_of_notMem h,
        Set.indicator_of_notMem (fun h' => h ((Bset_periodic c ρ z).1 h'))]
  have h1 := per.intervalIntegral_add_eq (c - 1/2) 0
  rw [zero_add] at h1
  rw [← h1, intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_of_le (by linarith)]
  have hpt : ∀ z ∈ Set.Ioc (c - 1/2) (c - 1/2 + 1),
      (Bset c ρ).indicator ph z = (Set.Ioo (c - ρ) (c + ρ)).indicator ph z := by
    intro z hz
    have hiff : z ∈ Bset c ρ ↔ z ∈ Set.Ioo (c - ρ) (c + ρ) := by
      simp only [Bset, Set.mem_iUnion, Set.mem_Ioo]
      constructor
      · rintro ⟨n, h1, h2⟩
        have hz1 := hz.1
        have hz2 := hz.2
        have h3 : (-1:ℝ) < n := by linarith
        have h4 : (n:ℝ) < 1 := by linarith
        have h5 : (-1:ℤ) < n := by exact_mod_cast h3
        have h6 : n < 1 := by exact_mod_cast h4
        have hn : n = 0 := by omega
        subst hn
        simp only [Int.cast_zero, add_zero] at h1 h2
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨0, by simpa using h1, by simpa using h2⟩
    by_cases h : z ∈ Bset c ρ
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.1 h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h (hiff.2 h'))]
  have hsub : Set.Ioo (c - ρ) (c + ρ) ∩ Set.Ioc (c - 1/2) (c - 1/2 + 1)
      = Set.Ioo (c - ρ) (c + ρ) :=
    Set.inter_eq_left.2 (fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩)
  rw [setIntegral_congr_fun measurableSet_Ioc hpt, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, integral_Ioc_eq_integral_Ioo, hsub]

lemma unfold_sum {ι : Type} (s : Finset ι) (c : ι → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (hρ2 : ρ < 1/2)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, ∀ z, z ∈ Bset (c i) ρ → z ∈ Bset (c j) ρ → i = j) :
    ∑ i ∈ s, ∫ z in (c i - ρ)..(c i + ρ), ph z ≤ ∫ z in (0:ℝ)..1, ph z := by
  have e : ∑ i ∈ s, ∫ z in (c i - ρ)..(c i + ρ), ph z
      = ∑ i ∈ s, ∫ z in (0:ℝ)..1, (Bset (c i) ρ).indicator ph z :=
    Finset.sum_congr rfl fun i _ => window (c i) ρ hρ hρ2
  have hint : ∀ i ∈ s, IntervalIntegrable ((Bset (c i) ρ).indicator ph) volume 0 1 := fun i _ =>
    ⟨(ph_int 0 1).1.indicator (Bset_meas _ _), (ph_int 0 1).2.indicator (Bset_meas _ _)⟩
  have hsum : IntervalIntegrable (fun z => ∑ i ∈ s, (Bset (c i) ρ).indicator ph z) volume 0 1 := by
    have h0 : IntervalIntegrable (∑ i ∈ s, (Bset (c i) ρ).indicator ph) volume 0 1 :=
      IntervalIntegrable.sum s hint
    have e3 : (fun z => ∑ i ∈ s, (Bset (c i) ρ).indicator ph z)
        = ∑ i ∈ s, (Bset (c i) ρ).indicator ph := by
      funext z
      simp [Finset.sum_apply]
    rw [e3]
    exact h0
  rw [e, ← intervalIntegral.integral_finsetSum hint]
  refine intervalIntegral.integral_mono_on (by norm_num) hsum (ph_int 0 1) ?_
  intro z _
  by_cases h : ∃ i ∈ s, z ∈ Bset (c i) ρ
  · obtain ⟨i, hi, hzi⟩ := h
    rw [Finset.sum_eq_single_of_mem i hi]
    · rw [Set.indicator_of_mem hzi]
    · intro j hj hji
      exact Set.indicator_of_notMem (fun hzj => hji (hdisj j hj i hi z hzj hzi)) _
  · push_neg at h
    rw [Finset.sum_eq_zero]
    · exact ph_nonneg z
    · intro i hi
      exact Set.indicator_of_notMem (h i hi) _

/-- the radicand along the line of slope `√2` -/
noncomputable def El (w : ℝ) : ℝ := 2 * sg w ^ 2 + 2 * sg (√2 * w) ^ 2

lemma El_pos (w : ℝ) : 0 < El w := by
  have h := sep (max |w| 1) (le_max_right _ _) w (le_max_left _ _)
  have h0 : 0 < max |w| 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have h1 : (0:ℝ) < 4 * (1 / (250 * max |w| 1))^2 := by positivity
  unfold El
  linarith

lemma El_continuous : Continuous El := by
  unfold El
  have := sg_continuous
  fun_prop

lemma Gl_continuous : Continuous fun x => El x ^ (-(3/4) : ℝ) :=
  El_continuous.rpow_const fun x => Or.inl (El_pos x).ne'

lemma sg_ae : ∀ᵐ z : ℝ, sg z ≠ 0 := by
  have hc : {z : ℝ | sg z = 0}.Countable := by
    refine (Set.countable_range (fun n : ℤ => (1/4 : ℝ) + n)).mono ?_
    intro z hz
    simp only [Set.mem_ofPred_eq, sg, abs_eq_zero] at hz
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hz
    refine ⟨n, ?_⟩
    have h1 : (n:ℝ) = z - 1/4 :=
      mul_right_cancel₀ Real.pi_ne_zero (by linarith : (n:ℝ) * π = (z - 1/4) * π)
    show (1/4 : ℝ) + n = z
    linarith
  filter_upwards [hc.ae_notMem volume] with z hz
  exact fun h => hz h

lemma strip_pt (N : ℝ) (hN : 1 ≤ N) (w : ℝ) (hw : |w| ≤ N) (hsw : sg w ≠ 0) :
    2 * (1 / (250 * N)) * El w ^ (-(3/4) : ℝ)
      ≤ 3 * ph w * ∫ z in (√2 * w - 1 / (250 * N))..(√2 * w + 1 / (250 * N)), ph z := by
  have hNpos : (0:ℝ) < N := by linarith
  set ρ : ℝ := 1 / (250 * N) with hρ
  have hρpos : 0 < ρ := by positivity
  have hsep := sep N hN w hw
  have hEl := El_pos w
  have hswpos : 0 < sg w := lt_of_le_of_ne (sg_nonneg w) (Ne.symm hsw)
  have hpt : ∀ z, z ∈ Set.Icc (√2 * w - ρ) (√2 * w + ρ) → sg z ≠ 0 →
      El w ^ (-(3/4) : ℝ) ≤ 3 * ph w * ph z := by
    intro z hz hsz
    have hszpos : 0 < sg z := lt_of_le_of_ne (sg_nonneg z) (Ne.symm hsz)
    have hdist : |z - √2 * w| ≤ ρ := abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hl := sg_lip (√2 * w) z
    have h1 : sg z ≤ sg (√2 * w) + 4 * ρ := by linarith
    have h2 : sg w * sg z ≤ 3 * El w := by
      unfold El
      nlinarith [sq_nonneg (sg w - sg z), sq_nonneg (sg (√2 * w) - 4 * ρ), sg_nonneg w,
        sg_nonneg z, sg_nonneg (√2 * w), mul_self_le_mul_self (sg_nonneg z) h1]
    have h3 : (3 * El w) ^ (-(3/4) : ℝ) ≤ (sg w * sg z) ^ (-(3/4) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos hswpos hszpos) h2 (by norm_num)
    have h4 : (sg w * sg z) ^ (-(3/4) : ℝ) = ph w * ph z := by
      unfold ph
      exact Real.mul_rpow hswpos.le hszpos.le
    have h5 : (3 * El w) ^ (-(3/4) : ℝ) = 3 ^ (-(3/4) : ℝ) * El w ^ (-(3/4) : ℝ) :=
      Real.mul_rpow (by norm_num) hEl.le
    have h6 : (1/3 : ℝ) ≤ 3 ^ (-(3/4) : ℝ) := by
      have : (3:ℝ) ^ (-1 : ℝ) ≤ 3 ^ (-(3/4) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      rw [Real.rpow_neg_one] at this
      linarith
    have h7 : 0 ≤ El w ^ (-(3/4) : ℝ) := Real.rpow_nonneg hEl.le _
    have h8 := mul_le_mul_of_nonneg_right h6 h7
    linarith
  have hconst : ∫ _z in (√2 * w - ρ)..(√2 * w + ρ), El w ^ (-(3/4) : ℝ)
      = 2 * ρ * El w ^ (-(3/4) : ℝ) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hmono : ∫ _z in (√2 * w - ρ)..(√2 * w + ρ), El w ^ (-(3/4) : ℝ)
      ≤ ∫ z in (√2 * w - ρ)..(√2 * w + ρ), 3 * ph w * ph z := by
    refine intervalIntegral.integral_mono_ae_restrict (by linarith) intervalIntegrable_const
      ((ph_int _ _).const_mul _) ?_
    refine (ae_restrict_iff' measurableSet_Icc).2 ?_
    filter_upwards [sg_ae] with z hz hmem
    exact hpt z hmem hz
  rw [intervalIntegral.integral_const_mul, hconst] at hmono
  exact hmono

lemma tail_nat (N : ℕ) (hN : 1 ≤ N) :
    ∫ x in (0:ℝ)..N, El x ^ (-(3/4) : ℝ) ≤ 375 * N * (∫ z in (0:ℝ)..1, ph z) ^ 2 := by
  set I := ∫ z in (0:ℝ)..1, ph z with hI
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0:ℝ) < N := by linarith
  set ρ : ℝ := 1 / (250 * N) with hρ
  have hρpos : 0 < ρ := by positivity
  have hρN : ρ * (250 * N) = 1 := by rw [hρ]; field_simp
  have hρ2 : ρ < 1/2 := by nlinarith
  have hsplit : ∫ x in (0:ℝ)..N, El x ^ (-(3/4) : ℝ)
      = ∑ k ∈ Finset.range N, ∫ x in (0:ℝ)..1, El (x + k) ^ (-(3/4) : ℝ) := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (f := fun x => El x ^ (-(3/4) : ℝ)) (a := fun k : ℕ => (k:ℝ)) (n := N)
      (fun k _ => Gl_continuous.intervalIntegrable _ _)
    simp only [Nat.cast_zero] at h
    rw [← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h2 := intervalIntegral.integral_comp_add_right (a := (0:ℝ)) (b := 1)
      (fun x => El x ^ (-(3/4) : ℝ)) (k:ℝ)
    beta_reduce at h2
    have e1 : ((k + 1 : ℕ) : ℝ) = 1 + (k:ℝ) := by push_cast; ring
    rw [h2, zero_add, e1]
  have hint : ∀ k ∈ Finset.range N,
      IntervalIntegrable (fun x : ℝ => El (x + k) ^ (-(3/4) : ℝ)) volume 0 1 := fun k _ =>
    (Gl_continuous.comp (continuous_id.add continuous_const)).intervalIntegrable 0 1
  have hsum_int : IntervalIntegrable
      (fun x : ℝ => ∑ k ∈ Finset.range N, El (x + k) ^ (-(3/4) : ℝ)) volume 0 1 :=
    (continuous_finsetSum _ fun k _ =>
      (Gl_continuous.comp (continuous_id.add continuous_const))).intervalIntegrable 0 1
  rw [hsplit, ← intervalIntegral.integral_finsetSum hint]
  have hmono : ∫ x in (0:ℝ)..1, ∑ k ∈ Finset.range N, El (x + k) ^ (-(3/4) : ℝ)
      ≤ ∫ x in (0:ℝ)..1, (3 * I / (2 * ρ)) * ph x := by
    refine intervalIntegral.integral_mono_ae_restrict (by norm_num) hsum_int
      ((ph_int 0 1).const_mul _) ?_
    refine (ae_restrict_iff' measurableSet_Icc).2 ?_
    filter_upwards [sg_ae] with x hx hmem
    have hk : ∀ k ∈ Finset.range N, El (x + k) ^ (-(3/4) : ℝ)
        ≤ (3 / (2 * ρ)) * ph x * ∫ z in (√2 * (x + k) - ρ)..(√2 * (x + k) + ρ), ph z := by
      intro k hk
      have hkN : k < N := Finset.mem_range.1 hk
      have hkr : (k:ℝ) + 1 ≤ N := by exact_mod_cast hkN
      have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
      have hxk : |x + k| ≤ N := by
        rw [abs_of_nonneg (by linarith [hmem.1])]
        linarith [hmem.2]
      have hsg : sg (x + k) = sg x := by
        have := sg_periodic.nat_mul k x
        simpa using this
      have hs := strip_pt N hNr (x + k) hxk (by rw [hsg]; exact hx)
      have hph : ph (x + k) = ph x := by unfold ph; rw [hsg]
      rw [hph] at hs
      generalize (∫ z in (√2 * (x + k) - ρ)..(√2 * (x + k) + ρ), ph z) = J at hs ⊢
      have e2 : 3 / (2 * ρ) * ph x * J = (3 * ph x * J) / (2 * ρ) := by ring
      rw [e2, le_div_iff₀ (by positivity)]
      linarith
    have hdisj : ∀ i ∈ Finset.range N, ∀ j ∈ Finset.range N, ∀ z,
        z ∈ Bset (√2 * (x + (i:ℝ))) ρ → z ∈ Bset (√2 * (x + (j:ℝ))) ρ → i = j := by
      intro i hi j hj z hzi hzj
      by_contra hij
      simp only [Bset, Set.mem_iUnion, Set.mem_Ioo] at hzi hzj
      obtain ⟨n, h1, h2⟩ := hzi
      obtain ⟨n', h3, h4⟩ := hzj
      have hiN : (i:ℝ) < N := by exact_mod_cast Finset.mem_range.1 hi
      have hjN : (j:ℝ) < N := by exact_mod_cast Finset.mem_range.1 hj
      have hi0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
      have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
      have hne : ((i:ℤ) - j) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hij)
      have hb : |(((i:ℤ) - j : ℤ):ℝ)| ≤ N := by
        push_cast
        rw [abs_le]
        constructor <;> linarith
      have hs2 := sep2 N hNr ((i:ℤ) - j) (n' - n) hne hb
      have hlt : |√2 * (((i:ℤ) - j : ℤ):ℝ) - ((n' - n : ℤ):ℝ)| < 2 * ρ := by
        push_cast
        rw [abs_lt]
        constructor <;> nlinarith
      have h9 : 2 * ρ * (4 * N) < 1 := by nlinarith
      have h10 : (1:ℝ) / (4 * N) * (4 * N) = 1 := by field_simp
      have h11 : 1 / (4 * N) < 2 * ρ := lt_of_le_of_lt hs2 hlt
      have h12 := mul_lt_mul_of_pos_right h11 (by positivity : (0:ℝ) < 4 * N)
      linarith
    calc ∑ k ∈ Finset.range N, El (x + k) ^ (-(3/4) : ℝ)
        ≤ ∑ k ∈ Finset.range N, (3 / (2 * ρ)) * ph x
            * ∫ z in (√2 * (x + k) - ρ)..(√2 * (x + k) + ρ), ph z := Finset.sum_le_sum hk
      _ = (3 / (2 * ρ)) * ph x * ∑ k ∈ Finset.range N,
            ∫ z in (√2 * (x + k) - ρ)..(√2 * (x + k) + ρ), ph z := by rw [Finset.mul_sum]
      _ ≤ (3 / (2 * ρ)) * ph x * I :=
          mul_le_mul_of_nonneg_left
            (unfold_sum (Finset.range N) (fun k : ℕ => √2 * (x + (k:ℝ))) ρ hρpos hρ2 hdisj)
            (by have := ph_nonneg x; positivity)
      _ = (3 * I / (2 * ρ)) * ph x := by ring
  rw [intervalIntegral.integral_const_mul] at hmono
  refine hmono.trans (le_of_eq ?_)
  have hI' : (∫ x in (0:ℝ)..1, ph x) = I := rfl
  rw [hI']
  field_simp
  nlinarith

lemma tail_real (T : ℝ) (hT : 1 ≤ T) :
    ∫ x in (0:ℝ)..T, El x ^ (-(3/4) : ℝ) ≤ 750 * T * (∫ z in (0:ℝ)..1, ph z) ^ 2 := by
  have h1 : T ≤ (⌈T⌉₊ : ℝ) := Nat.le_ceil T
  have h2 : (⌈T⌉₊ : ℝ) < T + 1 := Nat.ceil_lt_add_one (by linarith)
  have hN1 : 1 ≤ ⌈T⌉₊ := by
    have : (1:ℝ) ≤ (⌈T⌉₊ : ℝ) := hT.trans h1
    exact_mod_cast this
  have h3 := tail_nat ⌈T⌉₊ hN1
  have h4 : ∫ x in (0:ℝ)..T, El x ^ (-(3/4) : ℝ) ≤ ∫ x in (0:ℝ)..(⌈T⌉₊ : ℝ), El x ^ (-(3/4) : ℝ) :=
    intervalIntegral.integral_mono_interval le_rfl (by linarith) h1
      (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (El_pos x).le _)
      (Gl_continuous.intervalIntegrable _ _)
  have hI : 0 ≤ (∫ z in (0:ℝ)..1, ph z) ^ 2 := sq_nonneg _
  have h5 : (⌈T⌉₊ : ℝ) ≤ 2 * T := by linarith
  have h6 := mul_le_mul_of_nonneg_right h5 hI
  linarith

/-- complex exponential character of the torus -/
noncomputable def ee (a b : ℤ) (p : ℝ × ℝ) : ℂ :=
  Complex.exp (2 * π * Complex.I * (a * p.1 + b * p.2))

/-- trigonometric polynomials in two variables -/
inductive Trig : (ℝ × ℝ → ℂ) → Prop
  | exp (a b : ℤ) : Trig (ee a b)
  | add {f g : ℝ × ℝ → ℂ} : Trig f → Trig g → Trig (fun p => f p + g p)
  | smul (c : ℂ) {f : ℝ × ℝ → ℂ} : Trig f → Trig (fun p => c * f p)

lemma ee_zero : ee 0 0 = fun _ => 1 := by
  funext p; unfold ee; simp

lemma Trig.const (c : ℂ) : Trig (fun _ => c) := by
  have h := Trig.smul c (Trig.exp 0 0)
  rw [ee_zero] at h
  simpa using h

lemma Trig.mul {f g : ℝ × ℝ → ℂ} (hf : Trig f) (hg : Trig g) : Trig (fun p => f p * g p) := by
  induction hf with
  | exp a b =>
    induction hg with
    | exp c d =>
      have : (fun p => ee a b p * ee c d p) = ee (a + c) (b + d) := by
        funext p; unfold ee; rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [this]; exact Trig.exp _ _
    | @add f1 g1 _ _ ih1 ih2 =>
      have : (fun p => ee a b p * (f1 p + g1 p)) = fun p => ee a b p * f1 p + ee a b p * g1 p := by
        funext p; ring
      rw [this]; exact Trig.add ih1 ih2
    | @smul c f1 _ ih =>
      have : (fun p => ee a b p * (c * f1 p)) = fun p => c * (ee a b p * f1 p) := by
        funext p; ring
      rw [this]; exact Trig.smul c ih
  | @add f1 g1 _ _ ih1 ih2 =>
    have : (fun p => (f1 p + g1 p) * g p) = fun p => f1 p * g p + g1 p * g p := by
      funext p; ring
    rw [this]; exact Trig.add ih1 ih2
  | @smul c f1 _ ih =>
    have : (fun p => c * f1 p * g p) = fun p => c * (f1 p * g p) := by
      funext p; ring
    rw [this]; exact Trig.smul c ih

lemma Trig.pow {f : ℝ × ℝ → ℂ} (hf : Trig f) (n : ℕ) : Trig (fun p => f p ^ n) := by
  induction n with
  | zero => simpa using Trig.const 1
  | succ n ih =>
    have : (fun p => f p ^ (n + 1)) = fun p => f p ^ n * f p := by funext p; ring
    rw [this]; exact ih.mul hf

lemma Trig.sum {ι : Type} (s : Finset ι) (f : ι → ℝ × ℝ → ℂ) (h : ∀ i ∈ s, Trig (f i)) :
    Trig (fun p => ∑ i ∈ s, f i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Trig.const 0
  | insert a s ha ih =>
    have : (fun p => ∑ i ∈ insert a s, f i p) = fun p => f a p + ∑ i ∈ s, f i p := by
      funext p; rw [Finset.sum_insert ha]
    rw [this]
    exact Trig.add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- the unit square -/
def sq : Set (ℝ × ℝ) := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1

lemma vol_sq : (volume : Measure (ℝ × ℝ)) sq = 1 := by
  unfold sq
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  simp

lemma vol_sq_real : (volume : Measure (ℝ × ℝ)).real sq = 1 := by
  rw [Measure.real, vol_sq]; simp

/-- equidistribution predicate -/
def Good (f : ℝ × ℝ → ℂ) : Prop :=
  Continuous f ∧ Tendsto (fun T : ℝ => (1 / (T:ℂ)) * ∫ x in (0:ℝ)..T, f (x, √2 * x)) atTop
    (𝓝 (∫ p in sq, f p))

lemma int1 (a : ℤ) : ∫ x in Icc (0:ℝ) 1, Complex.exp (2 * π * Complex.I * (a * x))
    = if a = 0 then 1 else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  split_ifs with h
  · subst h; simp
  · have hc : (2 * π * Complex.I * a : ℂ) ≠ 0 := by
      have : (a:ℂ) ≠ 0 := by exact_mod_cast h
      have hpi : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [hpi, this, Complex.I_ne_zero]
    have e : ∀ x : ℝ, Complex.exp (2 * π * Complex.I * (a * x))
        = Complex.exp ((2 * π * Complex.I * a) * x) := by
      intro x; congr 1; ring
    simp_rw [e]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp ((2 * π * Complex.I * a) * ((1:ℝ):ℂ)) = 1 := by
      have := Complex.exp_int_mul_two_pi_mul_I a
      rw [← this]; congr 1; push_cast; ring
    rw [h1]; simp

lemma sq_int_ee (a b : ℤ) : ∫ p in sq, ee a b p = if a = 0 ∧ b = 0 then 1 else 0 := by
  have e : ∀ p : ℝ × ℝ, ee a b p = Complex.exp (2 * π * Complex.I * (a * p.1))
      * Complex.exp (2 * π * Complex.I * (b * p.2)) := by
    intro p; unfold ee; rw [← Complex.exp_add]; congr 1; ring
  simp_rw [e]
  unfold sq
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_prod_mul (μ := volume.restrict (Icc (0:ℝ) 1)) (ν := volume.restrict (Icc (0:ℝ) 1))
      (fun x : ℝ => Complex.exp (2 * π * Complex.I * (a * x)))
      (fun y : ℝ => Complex.exp (2 * π * Complex.I * (b * y))),
    int1, int1]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]

lemma ee_continuous (a b : ℤ) : Continuous (ee a b) := by
  unfold ee; fun_prop

lemma good_ee (a b : ℤ) : Good (ee a b) := by
  refine ⟨ee_continuous a b, ?_⟩
  rw [sq_int_ee]
  by_cases h : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h
    rw [ee_zero]
    simp only [and_self, if_true]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    have hT' : (T:ℂ) ≠ 0 := by exact_mod_cast hT.ne'
    simp [hT']
  · rw [if_neg h]
    set w : ℝ := a + b * √2 with hw
    have hw0 : w ≠ 0 := by
      intro h0
      by_cases hb : b = 0
      · subst hb
        have : (a:ℝ) = 0 := by simpa [hw] using h0
        exact h ⟨by exact_mod_cast this, rfl⟩
      · have hirr : Irrational (√2 * b) := irrational_sqrt_two.mul_intCast hb
        apply hirr.ne_int (-a)
        push_cast
        rw [hw] at h0
        linarith
    set c : ℂ := 2 * π * Complex.I * (w:ℂ) with hc
    have hc0 : c ≠ 0 := by
      have hpi : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have : (w:ℂ) ≠ 0 := by exact_mod_cast hw0
      simp [hc, hpi, this, Complex.I_ne_zero]
    have e : ∀ x : ℝ, ee a b (x, √2 * x) = Complex.exp (c * x) := by
      intro x; unfold ee; congr 1; rw [hc, hw]; push_cast; ring
    simp_rw [e]
    have hnorm : ∀ T : ℝ, ‖Complex.exp (c * T)‖ = 1 := by
      intro T
      have : c * T = ((2 * π * w * T : ℝ) : ℂ) * Complex.I := by rw [hc]; push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    refine squeeze_zero_norm' (a := fun T : ℝ => (2 / ‖c‖) * T⁻¹) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
      rw [integral_exp_mul_complex hc0]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      rw [norm_mul, norm_div, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hT.le]
      have h1 : ‖Complex.exp (c * T) - 1‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [hnorm, norm_one]; norm_num
      have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc0
      rw [one_div, mul_comm]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 hcpos.le) (inv_nonneg.2 hT.le)
    · simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (2 / ‖c‖)

lemma line_cont : Continuous fun x : ℝ => ((x, √2 * x) : ℝ × ℝ) := by fun_prop

lemma sq_compact : IsCompact sq := isCompact_Icc.prod isCompact_Icc

lemma Good.add {f g : ℝ × ℝ → ℂ} (hf : Good f) (hg : Good g) : Good (fun p => f p + g p) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  have h1 : ∫ p in sq, (f p + g p) = (∫ p in sq, f p) + ∫ p in sq, g p :=
    integral_add (hf.1.continuousOn.integrableOn_compact sq_compact)
      (hg.1.continuousOn.integrableOn_compact sq_compact)
  rw [h1]
  refine (hf.2.add hg.2).congr fun T => ?_
  have i1 : IntervalIntegrable (fun x : ℝ => f (x, √2 * x)) volume 0 T :=
    (hf.1.comp line_cont).intervalIntegrable 0 T
  have i2 : IntervalIntegrable (fun x : ℝ => g (x, √2 * x)) volume 0 T :=
    (hg.1.comp line_cont).intervalIntegrable 0 T
  beta_reduce
  rw [intervalIntegral.integral_add i1 i2]
  ring

lemma Good.smul (c : ℂ) {f : ℝ × ℝ → ℂ} (hf : Good f) : Good (fun p => c * f p) := by
  refine ⟨continuous_const.mul hf.1, ?_⟩
  rw [integral_const_mul]
  refine (hf.2.const_mul c).congr fun T => ?_
  rw [intervalIntegral.integral_const_mul]
  ring

lemma Trig.good {f : ℝ × ℝ → ℂ} (hf : Trig f) : Good f := by
  induction hf with
  | exp a b => exact good_ee a b
  | add _ _ ih1 ih2 => exact ih1.add ih2
  | smul c _ ih => exact ih.smul c

/-- the radicand -/
noncomputable def Er (p : ℝ × ℝ) : ℝ := 2 - Real.sin (2 * π * p.1) - Real.sin (2 * π * p.2)

lemma Er_continuous : Continuous Er := by unfold Er; fun_prop

lemma Er_mem (p : ℝ × ℝ) : Er p ∈ Icc (0:ℝ) 4 := by
  unfold Er
  constructor <;>
    linarith [Real.sin_le_one (2 * π * p.1), Real.sin_le_one (2 * π * p.2),
      Real.neg_one_le_sin (2 * π * p.1), Real.neg_one_le_sin (2 * π * p.2)]

lemma sin_eq (θ : ℝ) : ((Real.sin θ : ℝ) : ℂ)
    = (Complex.I / 2) * (Complex.exp (-(θ:ℂ) * Complex.I) + (-1) * Complex.exp ((θ:ℂ) * Complex.I)) := by
  rw [Complex.ofReal_sin, Complex.sin]; ring

lemma Trig_Er : Trig (fun p => ((Er p : ℝ) : ℂ)) := by
  have e : (fun p => ((Er p : ℝ) : ℂ)) = fun p =>
      ((2:ℂ) + (-(Complex.I / 2)) * (ee (-1) 0 p + (-1) * ee 1 0 p))
        + (-(Complex.I / 2)) * (ee 0 (-1) p + (-1) * ee 0 1 p) := by
    funext p
    unfold Er
    push_cast
    have h1 := sin_eq (2 * π * p.1)
    have h2 := sin_eq (2 * π * p.2)
    push_cast at h1 h2
    rw [h1, h2]
    have e1 : ee (-1) 0 p = Complex.exp (-(2 * (π:ℂ) * p.1) * Complex.I) := by
      unfold ee; congr 1; push_cast; ring
    have e2 : ee 1 0 p = Complex.exp ((2 * (π:ℂ) * p.1) * Complex.I) := by
      unfold ee; congr 1; push_cast; ring
    have e3 : ee 0 (-1) p = Complex.exp (-(2 * (π:ℂ) * p.2) * Complex.I) := by
      unfold ee; congr 1; push_cast; ring
    have e4 : ee 0 1 p = Complex.exp ((2 * (π:ℂ) * p.2) * Complex.I) := by
      unfold ee; congr 1; push_cast; ring
    rw [e1, e2, e3, e4]
    ring
  rw [e]
  exact ((Trig.const 2).add (((Trig.exp (-1) 0).add ((Trig.exp 1 0).smul (-1))).smul _)).add
    (((Trig.exp 0 (-1)).add ((Trig.exp 0 1).smul (-1))).smul _)

lemma Trig_poly (q : Polynomial ℝ) : Trig (fun p => ((q.eval (Er p) : ℝ) : ℂ)) := by
  have e : (fun p => ((q.eval (Er p) : ℝ) : ℂ))
      = fun p => ∑ i ∈ Finset.range (q.natDegree + 1), ((q.coeff i : ℝ) : ℂ) * ((Er p : ℝ) : ℂ) ^ i := by
    funext p
    rw [Polynomial.eval_eq_sum_range]
    push_cast
    rfl
  rw [e]
  exact Trig.sum _ _ fun i _ => (Trig_Er.pow i).smul _

lemma good_real (g : ℝ × ℝ → ℝ) (h : Good (fun p => ((g p : ℝ) : ℂ))) :
    Tendsto (fun T : ℝ => (1 / T) * ∫ x in (0:ℝ)..T, g (x, √2 * x)) atTop
      (𝓝 (∫ p in sq, g p)) := by
  have h2 := (Complex.continuous_re.tendsto _).comp h.2
  have e1 : (∫ p in sq, ((g p : ℝ) : ℂ)).re = ∫ p in sq, g p := by
    rw [integral_complex_ofReal, Complex.ofReal_re]
  have e2 : ∀ T : ℝ, (∫ x in (0:ℝ)..T, ((g (x, √2 * x) : ℝ) : ℂ))
      = ((∫ x in (0:ℝ)..T, g (x, √2 * x) : ℝ) : ℂ) := by
    intro T
    simp only [intervalIntegral, integral_complex_ofReal]
    push_cast
    rfl
  rw [e1] at h2
  refine h2.congr fun T => ?_
  simp only [Function.comp]
  rw [e2, ← Complex.ofReal_one, ← Complex.ofReal_div,
    ← Complex.ofReal_mul, Complex.ofReal_re]

lemma equi_poly (q : Polynomial ℝ) :
    Tendsto (fun T : ℝ => (1 / T) * ∫ x in (0:ℝ)..T, q.eval (Er (x, √2 * x))) atTop
      (𝓝 (∫ p in sq, q.eval (Er p))) :=
  good_real (fun p => q.eval (Er p)) (Trig_poly q).good

lemma equi_cont (g : ℝ → ℝ) (hg : Continuous g) :
    Tendsto (fun T : ℝ => (1 / T) * ∫ x in (0:ℝ)..T, g (Er (x, √2 * x))) atTop
      (𝓝 (∫ p in sq, g (Er p))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn 0 4 g hg.continuousOn (ε / 3)
    (by positivity)
  have hq' : ∀ p : ℝ × ℝ, |q.eval (Er p) - g (Er p)| ≤ ε / 3 := fun p => (hq _ (Er_mem p)).le
  obtain ⟨T0, hT0⟩ := (Metric.tendsto_atTop.1 (equi_poly q)) (ε / 3) (by positivity)
  refine ⟨max T0 1, fun T hT => ?_⟩
  have hT1 : 1 ≤ T := (le_max_right _ _).trans hT
  have hTpos : 0 < T := by linarith
  have h1 := hT0 T ((le_max_left _ _).trans hT)
  have hqc : Continuous fun p => q.eval (Er p) := q.continuous.comp Er_continuous
  have hgc : Continuous fun p => g (Er p) := hg.comp Er_continuous
  -- square
  have h2 : |(∫ p in sq, q.eval (Er p)) - ∫ p in sq, g (Er p)| ≤ ε / 3 := by
    rw [← integral_sub (hqc.continuousOn.integrableOn_compact sq_compact)
      (hgc.continuousOn.integrableOn_compact sq_compact)]
    have := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure (ℝ × ℝ))) (s := sq)
      (f := fun p => q.eval (Er p) - g (Er p)) (C := ε / 3) (by rw [vol_sq]; simp)
      (fun p _ => by rw [Real.norm_eq_abs]; exact hq' p)
    rw [vol_sq_real, mul_one, Real.norm_eq_abs] at this
    exact this
  -- line
  have h3 : |(1 / T) * (∫ x in (0:ℝ)..T, q.eval (Er (x, √2 * x)))
      - (1 / T) * ∫ x in (0:ℝ)..T, g (Er (x, √2 * x))| ≤ ε / 3 := by
    have i1 : IntervalIntegrable (fun x : ℝ => q.eval (Er (x, √2 * x))) volume 0 T :=
      (hqc.comp line_cont).intervalIntegrable 0 T
    have i2 : IntervalIntegrable (fun x : ℝ => g (Er (x, √2 * x))) volume 0 T :=
      (hgc.comp line_cont).intervalIntegrable 0 T
    rw [← mul_sub, ← intervalIntegral.integral_sub i1 i2]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := T)
      (f := fun x : ℝ => q.eval (Er (x, √2 * x)) - g (Er (x, √2 * x))) (C := ε / 3)
      (fun x _ => by rw [Real.norm_eq_abs]; exact hq' _)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hTpos] at this
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / T)]
    calc 1 / T * |∫ x in (0:ℝ)..T, (q.eval (Er (x, √2 * x)) - g (Er (x, √2 * x)))|
        ≤ 1 / T * (ε / 3 * T) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = ε / 3 := by field_simp
  rw [Real.dist_eq] at h1 ⊢
  have key : (1 / T * ∫ x in (0:ℝ)..T, g (Er (x, √2 * x))) - ∫ p in sq, g (Er p)
      = -((1 / T) * (∫ x in (0:ℝ)..T, q.eval (Er (x, √2 * x)))
          - (1 / T) * ∫ x in (0:ℝ)..T, g (Er (x, √2 * x)))
        + ((1 / T * ∫ x in (0:ℝ)..T, q.eval (Er (x, √2 * x))) - ∫ p in sq, q.eval (Er p))
        + ((∫ p in sq, q.eval (Er p)) - ∫ p in sq, g (Er p)) := by ring
  rw [key]
  have a1 := abs_add_le (-((1 / T) * (∫ x in (0:ℝ)..T, q.eval (Er (x, √2 * x)))
          - (1 / T) * ∫ x in (0:ℝ)..T, g (Er (x, √2 * x)))
        + ((1 / T * ∫ x in (0:ℝ)..T, q.eval (Er (x, √2 * x))) - ∫ p in sq, q.eval (Er p)))
        ((∫ p in sq, q.eval (Er p)) - ∫ p in sq, g (Er p))
  have a2 := abs_add_le (-((1 / T) * (∫ x in (0:ℝ)..T, q.eval (Er (x, √2 * x)))
          - (1 / T) * ∫ x in (0:ℝ)..T, g (Er (x, √2 * x))))
        ((1 / T * ∫ x in (0:ℝ)..T, q.eval (Er (x, √2 * x))) - ∫ p in sq, q.eval (Er p))
  rw [abs_neg] at a2
  linarith

/-- truncation of `e ↦ 1/√e` at height `1/δ^2` -/
noncomputable def tr (δ e : ℝ) : ℝ := 1 / max (√e) (δ ^ 2)

lemma tr_continuous (δ : ℝ) (hδ : 0 < δ) : Continuous (tr δ) := by
  unfold tr
  refine Continuous.div continuous_const (Real.continuous_sqrt.max continuous_const) fun e => ?_
  have : 0 < max (√e) (δ^2) := lt_max_of_lt_right (by positivity)
  exact this.ne'

lemma tr_nonneg (δ e : ℝ) : 0 ≤ tr δ e := by
  unfold tr
  exact div_nonneg zero_le_one (le_max_of_le_left (Real.sqrt_nonneg e))

lemma tr_le (δ e : ℝ) (he : 0 < e) : tr δ e ≤ 1 / √e := by
  unfold tr
  exact one_div_le_one_div_of_le (Real.sqrt_pos.2 he) (le_max_left _ _)

lemma inv_sqrt_eq (e : ℝ) (he : 0 < e) : 1 / √e = e ^ (-(1/2) : ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_neg he.le, one_div]

lemma tr_diff (δ e : ℝ) (hδ : 0 < δ) (he : 0 < e) :
    1 / √e - tr δ e ≤ δ * e ^ (-(3/4) : ℝ) := by
  have h34 : 0 ≤ e ^ (-(3/4) : ℝ) := Real.rpow_nonneg he.le _
  by_cases h : δ ^ 2 ≤ √e
  · have : tr δ e = 1 / √e := by unfold tr; rw [max_eq_left h]
    rw [this, sub_self]
    positivity
  · push_neg at h
    have h1 : e < δ ^ 4 := by
      have h0 := Real.sq_sqrt he.le
      have h2 : √e ^ 2 < (δ^2)^2 := pow_lt_pow_left₀ h (Real.sqrt_nonneg e) (by norm_num)
      rw [h0] at h2
      calc e < (δ^2)^2 := h2
        _ = δ^4 := by ring
    have h3 : e ^ ((1/4 : ℝ)) ≤ δ := by
      have h4 : e ^ ((1/4 : ℝ)) ≤ (δ ^ 4) ^ ((1/4 : ℝ)) :=
        Real.rpow_le_rpow he.le h1.le (by norm_num)
      have h5 : (δ ^ 4) ^ ((1/4 : ℝ)) = δ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
        norm_num
      rw [h5] at h4
      exact h4
    have h6 : 1 / √e = e ^ ((1/4 : ℝ)) * e ^ (-(3/4) : ℝ) := by
      rw [inv_sqrt_eq e he, ← Real.rpow_add he]
      norm_num
    have h7 : 0 ≤ tr δ e := tr_nonneg δ e
    have h8 := mul_le_mul_of_nonneg_right h3 h34
    linarith

lemma Er_eq (p : ℝ × ℝ) : Er p = 2 * sg p.1 ^ 2 + 2 * sg p.2 ^ 2 := by
  unfold Er
  have h1 := one_sub_sin p.1
  have h2 := one_sub_sin p.2
  linarith

lemma Er_line (x : ℝ) : Er (x, √2 * x) = El x := by
  rw [Er_eq]
  rfl

lemma Er_pos_of (p : ℝ × ℝ) (h : sg p.1 ≠ 0) : 0 < Er p := by
  rw [Er_eq]
  have a1 : 0 < sg p.1 := lt_of_le_of_ne (sg_nonneg _) (Ne.symm h)
  positivity

lemma fl_continuous : Continuous fun x : ℝ => 1 / √(El x) :=
  Continuous.div continuous_const (Real.continuous_sqrt.comp El_continuous)
    fun x => (Real.sqrt_pos.2 (El_pos x)).ne'

lemma trunc_line (δ : ℝ) (hδ : 0 < δ) (T : ℝ) (hT : 1 ≤ T) :
    |(1 / T) * (∫ x in (0:ℝ)..T, 1 / √(El x)) - (1 / T) * ∫ x in (0:ℝ)..T, tr δ (El x)|
      ≤ δ * (750 * (∫ z in (0:ℝ)..1, ph z) ^ 2) := by
  have hTpos : 0 < T := by linarith
  have i1 : IntervalIntegrable (fun x : ℝ => 1 / √(El x)) volume 0 T :=
    fl_continuous.intervalIntegrable 0 T
  have i2 : IntervalIntegrable (fun x : ℝ => tr δ (El x)) volume 0 T :=
    ((tr_continuous δ hδ).comp El_continuous).intervalIntegrable 0 T
  have i3 : IntervalIntegrable (fun x : ℝ => δ * El x ^ (-(3/4) : ℝ)) volume 0 T :=
    (continuous_const.mul Gl_continuous).intervalIntegrable 0 T
  rw [← mul_sub, ← intervalIntegral.integral_sub i1 i2]
  have h0 : 0 ≤ ∫ x in (0:ℝ)..T, (1 / √(El x) - tr δ (El x)) :=
    intervalIntegral.integral_nonneg hTpos.le
      fun x _ => sub_nonneg.2 (tr_le δ (El x) (El_pos x))
  have h1 : ∫ x in (0:ℝ)..T, (1 / √(El x) - tr δ (El x))
      ≤ ∫ x in (0:ℝ)..T, δ * El x ^ (-(3/4) : ℝ) :=
    intervalIntegral.integral_mono_on hTpos.le (i1.sub i2) i3
      fun x _ => tr_diff δ (El x) hδ (El_pos x)
  rw [intervalIntegral.integral_const_mul] at h1
  have h2 := tail_real T hT
  rw [abs_of_nonneg (mul_nonneg (by positivity) h0)]
  have h3 : δ * ∫ x in (0:ℝ)..T, El x ^ (-(3/4) : ℝ)
      ≤ δ * (750 * T * (∫ z in (0:ℝ)..1, ph z) ^ 2) := mul_le_mul_of_nonneg_left h2 hδ.le
  calc 1 / T * ∫ x in (0:ℝ)..T, (1 / √(El x) - tr δ (El x))
      ≤ 1 / T * (δ * (750 * T * (∫ z in (0:ℝ)..1, ph z) ^ 2)) :=
        mul_le_mul_of_nonneg_left (h1.trans h3) (by positivity)
    _ = δ * (750 * (∫ z in (0:ℝ)..1, ph z) ^ 2) := by field_simp

lemma sq_ae : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict sq), sg p.1 ≠ 0 ∧ sg p.2 ≠ 0 := by
  apply ae_restrict_of_ae
  have h1 : ∀ᵐ p : ℝ × ℝ, sg p.1 ≠ 0 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae sg_ae
  have h2 : ∀ᵐ p : ℝ × ℝ, sg p.2 ≠ 0 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.ae sg_ae
  filter_upwards [h1, h2] with p hp1 hp2 using ⟨hp1, hp2⟩

lemma F_le_phph (p : ℝ × ℝ) (h1 : sg p.1 ≠ 0) (h2 : sg p.2 ≠ 0) :
    1 / √(Er p) ≤ ph p.1 * ph p.2 := by
  have a1 : 0 < sg p.1 := lt_of_le_of_ne (sg_nonneg _) (Ne.symm h1)
  have a2 : 0 < sg p.2 := lt_of_le_of_ne (sg_nonneg _) (Ne.symm h2)
  have hprod : 0 < sg p.1 * sg p.2 := mul_pos a1 a2
  have hE : sg p.1 * sg p.2 ≤ Er p := by
    rw [Er_eq]
    nlinarith [sq_nonneg (sg p.1 - sg p.2)]
  have hEpos : 0 < Er p := lt_of_lt_of_le hprod hE
  rw [inv_sqrt_eq _ hEpos]
  calc Er p ^ (-(1/2) : ℝ) ≤ (sg p.1 * sg p.2) ^ (-(1/2) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hprod hE (by norm_num)
    _ = sg p.1 ^ (-(1/2) : ℝ) * sg p.2 ^ (-(1/2) : ℝ) := Real.mul_rpow a1.le a2.le
    _ ≤ ph p.1 * ph p.2 := by
        unfold ph
        exact mul_le_mul
          (Real.rpow_le_rpow_of_exponent_ge a1 (sg_le_one _) (by norm_num))
          (Real.rpow_le_rpow_of_exponent_ge a2 (sg_le_one _) (by norm_num))
          (Real.rpow_nonneg a2.le _) (Real.rpow_nonneg a1.le _)

lemma phph_int : Integrable (fun p : ℝ × ℝ => ph p.1 * ph p.2) (volume.restrict sq) := by
  have h1 : Integrable ph (volume.restrict (Icc (0:ℝ) 1)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).1 (ph_int 0 1)
  have h2 := Integrable.mul_prod h1 h1
  unfold sq
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact h2

lemma Fsq_meas : Measurable fun p : ℝ × ℝ => 1 / √(Er p) :=
  measurable_const.div (Real.continuous_sqrt.measurable.comp Er_continuous.measurable)

lemma Fsq_int : Integrable (fun p : ℝ × ℝ => 1 / √(Er p)) (volume.restrict sq) := by
  refine phph_int.mono' Fsq_meas.aestronglyMeasurable ?_
  filter_upwards [sq_ae] with p hp
  rw [Real.norm_of_nonneg (by positivity)]
  exact F_le_phph p hp.1 hp.2

lemma trunc_sq : Tendsto (fun n : ℕ => ∫ p in sq, tr (1 / ((n:ℝ) + 1)) (Er p)) atTop
    (𝓝 (∫ p in sq, 1 / √(Er p))) := by
  refine tendsto_integral_of_dominated_convergence (fun p => 1 / √(Er p)) ?_ Fsq_int ?_ ?_
  · intro n
    exact ((tr_continuous _ (by positivity)).comp Er_continuous).aestronglyMeasurable
  · intro n
    filter_upwards [sq_ae] with p hp
    rw [Real.norm_of_nonneg (tr_nonneg _ _)]
    exact tr_le _ _ (Er_pos_of p hp.1)
  · filter_upwards [sq_ae] with p hp
    have hs : 0 < √(Er p) := Real.sqrt_pos.2 (Er_pos_of p hp.1)
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨n0, hn0⟩ := exists_nat_gt (1 / √(Er p))
    filter_upwards [eventually_ge_atTop n0] with n hn
    have hn' : (n0:ℝ) ≤ n := by exact_mod_cast hn
    have h2 : 1 / ((n:ℝ) + 1) ≤ √(Er p) := by
      rw [div_le_iff₀ (by positivity)]
      have h5 : 1 / √(Er p) < (n:ℝ) + 1 := by linarith
      rw [div_lt_iff₀ hs] at h5
      linarith
    have h3 : 1 / ((n:ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have h4 : 0 ≤ 1 / ((n:ℝ) + 1) := by positivity
    have h1 : (1 / ((n:ℝ) + 1))^2 ≤ √(Er p) := by nlinarith
    unfold tr
    rw [max_eq_left h1]

theorem main_aux : Tendsto (fun T : ℝ => (1 / T) * ∫ x in (0:ℝ)..T, 1 / √(El x)) atTop
    (𝓝 (∫ p in sq, 1 / √(Er p))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hK : ∀ δ : ℝ, 0 < δ → ∀ T : ℝ, 1 ≤ T →
      |(1 / T) * (∫ x in (0:ℝ)..T, 1 / √(El x)) - (1 / T) * ∫ x in (0:ℝ)..T, tr δ (El x)|
        ≤ δ * (750 * (∫ z in (0:ℝ)..1, ph z) ^ 2) := trunc_line
  have hK0 : 0 ≤ 750 * (∫ z in (0:ℝ)..1, ph z) ^ 2 := by positivity
  generalize 750 * (∫ z in (0:ℝ)..1, ph z) ^ 2 = K at hK hK0
  obtain ⟨n1, hn1⟩ := (Metric.tendsto_atTop.1 trunc_sq) (ε / 3) (by positivity)
  obtain ⟨n2, hn2⟩ := exists_nat_gt (3 * K / ε)
  have hL := hn1 (max n1 n2) (le_max_left _ _)
  have hn2' : (n2:ℝ) ≤ ((max n1 n2 : ℕ) : ℝ) := by exact_mod_cast le_max_right n1 n2
  generalize max n1 n2 = n at hL hn2'
  have hδpos : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
  have hδK : 1 / ((n:ℝ) + 1) * K < ε / 3 := by
    have h2 : 3 * K < ε * ((n:ℝ) + 1) := by
      have h3 := (div_lt_iff₀ hε).1 hn2
      nlinarith
    rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity)]
    linarith
  generalize 1 / ((n:ℝ) + 1) = δ at hL hδpos hδK
  have hE1 := equi_cont (tr δ) (tr_continuous δ hδpos)
  obtain ⟨T0, hT0⟩ := (Metric.tendsto_atTop.1 hE1) (ε / 3) (by positivity)
  refine ⟨max T0 1, fun T hT => ?_⟩
  have hT1 : 1 ≤ T := (le_max_right _ _).trans hT
  have h1 := hT0 T ((le_max_left _ _).trans hT)
  have h2 := hK δ hδpos T hT1
  simp only [Er_line] at h1
  rw [Real.dist_eq] at h1 hL ⊢
  have key : (1 / T * ∫ x in (0:ℝ)..T, 1 / √(El x)) - ∫ p in sq, 1 / √(Er p)
     = ((1 / T) * (∫ x in (0:ℝ)..T, 1 / √(El x)) - (1 / T) * ∫ x in (0:ℝ)..T, tr δ (El x))
       + ((1 / T * ∫ x in (0:ℝ)..T, tr δ (El x)) - ∫ p in sq, tr δ (Er p))
       + ((∫ p in sq, tr δ (Er p)) - ∫ p in sq, 1 / √(Er p)) := by ring
  rw [key]
  refine lt_of_le_of_lt (abs_add_three _ _ _) ?_
  linarith

/-- Pell pairs: numerators and denominators of the fractions 1/1, 3/2, 7/5, 17/12, ... -/
def pell : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | n + 1 => ((pell n).1 + 2 * (pell n).2, (pell n).1 + (pell n).2)

lemma pell_inv (n : ℕ) :
    (((pell n).1 : ℤ) ^ 2 - 2 * ((pell n).2 : ℤ) ^ 2 = 1 ∨
      ((pell n).1 : ℤ) ^ 2 - 2 * ((pell n).2 : ℤ) ^ 2 = -1) ∧
    1 ≤ (pell n).2 ∧ (pell n).2 ≤ (pell n).1 ∧ (pell n).1 ≤ 2 * (pell n).2 := by
  induction n with
  | zero => norm_num [pell]
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    simp only [pell]
    refine ⟨?_, by omega, by omega, by omega⟩
    push_cast
    rcases h1 with h | h
    · right; linear_combination (-1:ℤ) * h
    · left; linear_combination (-1:ℤ) * h

lemma pell_grow (n : ℕ) : n + 1 ≤ (pell n).2 := by
  induction n with
  | zero => simp [pell]
  | succ n ih =>
    have := pell_inv n
    simp only [pell]
    omega

lemma pell_exists (Q : ℝ) (hQ : 1 ≤ Q) :
    ∃ p q : ℕ, 0 < q ∧ Q ≤ q ∧ (q:ℝ) ≤ 3 * Q ∧ Nat.Coprime p q ∧ |√2 * q - p| ≤ 1 / q := by
  have key : ∀ n : ℕ, Q ≤ ((pell n).2 : ℝ) →
      ∃ m : ℕ, Q ≤ ((pell m).2 : ℝ) ∧ ((pell m).2 : ℝ) ≤ 3 * Q := by
    intro n
    induction n with
    | zero =>
      intro h
      refine ⟨0, h, ?_⟩
      simp only [pell, Nat.cast_one]
      linarith
    | succ n ih =>
      intro h
      by_cases h' : Q ≤ ((pell n).2 : ℝ)
      · exact ih h'
      · push_neg at h'
        refine ⟨n + 1, h, ?_⟩
        obtain ⟨_, _, _, h4⟩ := pell_inv n
        have h4' : ((pell n).1 : ℝ) ≤ 2 * ((pell n).2 : ℝ) := by exact_mod_cast h4
        simp only [pell]
        push_cast
        linarith
  obtain ⟨n, hn⟩ := exists_nat_ge Q
  have hg : Q ≤ ((pell n).2 : ℝ) := by
    have h1 : ((n + 1 : ℕ) : ℝ) ≤ ((pell n).2 : ℝ) := by exact_mod_cast pell_grow n
    push_cast at h1
    linarith
  obtain ⟨m, hm1, hm2⟩ := key n hg
  obtain ⟨hinv, hq1, hqp, hp2⟩ := pell_inv m
  generalize (pell m).1 = p at *
  generalize (pell m).2 = q at *
  have hqpos : (0:ℝ) < q := by exact_mod_cast hq1
  refine ⟨p, q, hq1, hm1, hm2, ?_, ?_⟩
  · rw [← Nat.isCoprime_iff_coprime]
    rcases hinv with h | h
    · exact ⟨p, -(2 * q), by linear_combination h⟩
    · exact ⟨-p, 2 * q, by linear_combination (-1:ℤ) * h⟩
  · have h2 : (√2:ℝ)^2 = 2 := Real.sq_sqrt (by norm_num)
    have hs : (1:ℝ) ≤ √2 := by have := sqrt2_bounds.1; linarith
    have hp0 : (0:ℝ) ≤ p := Nat.cast_nonneg p
    have hpos : 0 < √2 * q + p := by positivity
    have hprod : |√2 * q - p| * (√2 * q + p) = 1 := by
      have e : (√2 * q - p) * (√2 * q + p) = 2 * (q:ℝ)^2 - (p:ℝ)^2 := by
        linear_combination (q:ℝ)^2 * h2
      have e3 : |√2 * q - p| * (√2 * q + p) = |(√2 * q - p) * (√2 * q + p)| := by
        rw [abs_mul, abs_of_pos hpos]
      rw [e3, e]
      rcases hinv with h | h
      · have h' : (p:ℝ)^2 - 2 * (q:ℝ)^2 = 1 := by exact_mod_cast h
        rw [show 2 * (q:ℝ)^2 - (p:ℝ)^2 = -1 by linarith]
        simp
      · have h' : (p:ℝ)^2 - 2 * (q:ℝ)^2 = -1 := by exact_mod_cast h
        rw [show 2 * (q:ℝ)^2 - (p:ℝ)^2 = 1 by linarith]
        simp
    rw [le_div_iff₀ hqpos]
    have h3 : (q:ℝ) ≤ √2 * q + p := by nlinarith
    calc |√2 * q - p| * q ≤ |√2 * q - p| * (√2 * q + p) :=
          mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      _ = 1 := hprod

lemma riemann_block (ψ : ℝ → ℝ) (hc : Continuous ψ) (L : ℝ) (hL0 : 0 ≤ L)
    (hL : ∀ a b, |ψ a - ψ b| ≤ L * |a - b|) (q : ℕ) (hq : 0 < q) :
    |∑ i ∈ Finset.range q, ψ ((i:ℝ) / q) - q * ∫ θ in (0:ℝ)..1, ψ θ| ≤ L := by
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := ψ)
      (a := fun i : ℕ => (i:ℝ) / q) (n := q) (fun k _ => hc.intervalIntegrable _ _)
  simp only [Nat.cast_zero, zero_div] at hsplit
  rw [div_self hqr.ne'] at hsplit
  rw [← hsplit, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ i ∈ Finset.range q,
      |ψ ((i:ℝ) / q) - q * ∫ θ in ((i:ℝ) / q)..(((i + 1 : ℕ) : ℝ) / q), ψ θ| ≤ L / q := by
    intro i _
    have hle : (i:ℝ) / q ≤ ((i + 1 : ℕ) : ℝ) / q := by
      push_cast
      exact div_le_div_of_nonneg_right (by linarith) hqr.le
    have e2 : ((i + 1 : ℕ) : ℝ) / q - (i:ℝ) / q = 1 / q := by push_cast; ring
    have e : ψ ((i:ℝ) / q) - q * ∫ θ in ((i:ℝ) / q)..(((i + 1 : ℕ) : ℝ) / q), ψ θ
        = q * ∫ θ in ((i:ℝ) / q)..(((i + 1 : ℕ) : ℝ) / q), (ψ ((i:ℝ) / q) - ψ θ) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
        intervalIntegral.integral_const, smul_eq_mul, e2]
      field_simp
    rw [e, abs_mul, abs_of_pos hqr]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (i:ℝ) / q)
      (b := ((i + 1 : ℕ) : ℝ) / q) (f := fun θ => ψ ((i:ℝ) / q) - ψ θ) (C := L / q) (by
        intro θ hθ
        rw [Set.uIoc_of_le hle] at hθ
        rw [Real.norm_eq_abs]
        refine (hL _ _).trans ?_
        have h1 : |(i:ℝ) / q - θ| ≤ 1 / q := by
          rw [abs_le]
          constructor
          · linarith [hθ.2]
          · have := hθ.1
            have : (0:ℝ) < 1 / q := by positivity
            linarith
        calc L * |(i:ℝ) / q - θ| ≤ L * (1 / q) := mul_le_mul_of_nonneg_left h1 hL0
          _ = L / q := by ring)
    rw [Real.norm_eq_abs, e2, abs_of_pos (by positivity : (0:ℝ) < 1 / q)] at hb
    calc (q:ℝ) * |∫ θ in ((i:ℝ) / q)..(((i + 1 : ℕ) : ℝ) / q), (ψ ((i:ℝ) / q) - ψ θ)|
        ≤ q * (L / q * (1 / q)) := mul_le_mul_of_nonneg_left hb hqr.le
      _ = L / q := by field_simp
  calc |∑ i ∈ Finset.range q,
        (ψ ((i:ℝ) / q) - q * ∫ θ in ((i:ℝ) / q)..(((i + 1 : ℕ) : ℝ) / q), ψ θ)|
      ≤ ∑ i ∈ Finset.range q,
        |ψ ((i:ℝ) / q) - q * ∫ θ in ((i:ℝ) / q)..(((i + 1 : ℕ) : ℝ) / q), ψ θ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range q, L / q := Finset.sum_le_sum hterm
    _ = L := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp

lemma block (ψ : ℝ → ℝ) (hc : Continuous ψ) (hper : Function.Periodic ψ 1) (L : ℝ)
    (hL0 : 0 ≤ L) (hL : ∀ a b, |ψ a - ψ b| ≤ L * |a - b|) (p q : ℕ) (hq : 0 < q)
    (hpq : Nat.Coprime p q) (happ : |√2 * q - p| ≤ 1 / q) :
    |∑ j ∈ Finset.range q, ψ (√2 * j) - q * ∫ θ in (0:ℝ)..1, ψ θ| ≤ 2 * L := by
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have h1 : ∀ j ∈ Finset.range q,
      |ψ (√2 * j) - ψ ((((j * p) % q : ℕ) : ℝ) / q)| ≤ L / q := by
    intro j hj
    have hjq : (j:ℝ) < q := by exact_mod_cast Finset.mem_range.1 hj
    have hper' : ψ ((((j * p) % q : ℕ) : ℝ) / q) = ψ (((j:ℝ) * p) / q) := by
      have hdm := Nat.div_add_mod (j * p) q
      have hr : ((j:ℝ) * p) / q
          = (((j * p) % q : ℕ) : ℝ) / q + ((j * p / q : ℕ) : ℝ) * 1 := by
        have h0 : ((j * p : ℕ) : ℝ)
            = (q:ℝ) * ((j * p / q : ℕ) : ℝ) + (((j * p) % q : ℕ) : ℝ) := by
          exact_mod_cast hdm.symm
        push_cast at h0
        rw [h0]
        field_simp
        ring
      rw [hr]
      exact (hper.nat_mul _ _).symm
    rw [hper']
    refine (hL _ _).trans ?_
    have e : √2 * j - ((j:ℝ) * p) / q = j * (√2 * q - p) / q := by field_simp
    rw [e, abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg j), abs_of_pos hqr]
    have h2 : (j:ℝ) * |√2 * q - p| / q ≤ 1 / q := by
      rw [div_le_div_iff_of_pos_right hqr]
      calc (j:ℝ) * |√2 * q - p| ≤ q * (1 / q) :=
            mul_le_mul hjq.le happ (abs_nonneg _) hqr.le
        _ = 1 := by field_simp
    calc L * ((j:ℝ) * |√2 * q - p| / q) ≤ L * (1 / q) := mul_le_mul_of_nonneg_left h2 hL0
      _ = L / q := by ring
  have hperm : ∑ j ∈ Finset.range q, ψ ((((j * p) % q : ℕ) : ℝ) / q)
      = ∑ i ∈ Finset.range q, ψ ((i:ℝ) / q) := by
    have hinj : ∀ x ∈ Finset.range q, ∀ y ∈ Finset.range q,
        (x * p) % q = (y * p) % q → x = y := by
      intro x hx y hy hxy
      have h3 : x ≡ y [MOD q] := Nat.ModEq.cancel_right_of_coprime hpq.symm hxy
      exact h3.eq_of_lt_of_lt (Finset.mem_range.1 hx) (Finset.mem_range.1 hy)
    have himg : (Finset.range q).image (fun j => (j * p) % q) = Finset.range q := by
      apply Finset.eq_of_subset_of_card_le
      · intro i hi
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hi
        exact Finset.mem_range.2 (Nat.mod_lt _ hq)
      · rw [Finset.card_image_of_injOn
          (fun x hx y hy h => hinj x (Finset.mem_coe.1 hx) y (Finset.mem_coe.1 hy) h)]
    have h5 := Finset.sum_image (s := Finset.range q) (g := fun j => (j * p) % q)
      (f := fun i : ℕ => ψ ((i:ℝ) / q)) hinj
    rw [himg] at h5
    exact h5.symm
  have h3 := riemann_block ψ hc L hL0 hL q hq
  have e : ∑ j ∈ Finset.range q, ψ (√2 * j) - q * ∫ θ in (0:ℝ)..1, ψ θ
      = ∑ j ∈ Finset.range q, (ψ (√2 * j) - ψ ((((j * p) % q : ℕ) : ℝ) / q))
        + (∑ i ∈ Finset.range q, ψ ((i:ℝ) / q) - q * ∫ θ in (0:ℝ)..1, ψ θ) := by
    rw [Finset.sum_sub_distrib, hperm]
    ring
  rw [e]
  have h4 : |∑ j ∈ Finset.range q, (ψ (√2 * j) - ψ ((((j * p) % q : ℕ) : ℝ) / q))| ≤ L := by
    calc |∑ j ∈ Finset.range q, (ψ (√2 * j) - ψ ((((j * p) % q : ℕ) : ℝ) / q))|
        ≤ ∑ j ∈ Finset.range q, |ψ (√2 * j) - ψ ((((j * p) % q : ℕ) : ℝ) / q)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range q, L / q := Finset.sum_le_sum h1
      _ = L := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp
  have h6 := abs_add_le (∑ j ∈ Finset.range q, (ψ (√2 * j) - ψ ((((j * p) % q : ℕ) : ℝ) / q)))
    (∑ i ∈ Finset.range q, ψ ((i:ℝ) / q) - q * ∫ θ in (0:ℝ)..1, ψ θ)
  linarith

lemma block_shift (ψ : ℝ → ℝ) (hc : Continuous ψ) (hper : Function.Periodic ψ 1) (L : ℝ)
    (hL0 : 0 ≤ L) (hL : ∀ a b, |ψ a - ψ b| ≤ L * |a - b|) (p q : ℕ) (hq : 0 < q)
    (hpq : Nat.Coprime p q) (happ : |√2 * q - p| ≤ 1 / q) (c : ℝ) :
    |∑ j ∈ Finset.range q, ψ (√2 * j + c) - q * ∫ θ in (0:ℝ)..1, ψ θ| ≤ 2 * L := by
  have h := block (fun θ => ψ (θ + c)) (hc.comp (continuous_id.add continuous_const))
    (fun θ => by
      show ψ (θ + 1 + c) = ψ (θ + c)
      rw [add_right_comm]
      exact hper _) L hL0
    (fun a b => by
      have h0 := hL (a + c) (b + c)
      rwa [add_sub_add_right_eq_sub] at h0) p q hq hpq happ
  have e : ∫ θ in (0:ℝ)..1, ψ (θ + c) = ∫ θ in (0:ℝ)..1, ψ θ := by
    have h1 := intervalIntegral.integral_comp_add_right (a := (0:ℝ)) (b := 1) ψ c
    have h2 := hper.intervalIntegral_add_eq c 0
    rw [zero_add] at h1 h2
    rw [h1, add_comm 1 c]
    exact h2
  rw [e] at h
  exact h

lemma blocks (ψ : ℝ → ℝ) (hc : Continuous ψ) (hper : Function.Periodic ψ 1) (L : ℝ)
    (hL0 : 0 ≤ L) (hL : ∀ a b, |ψ a - ψ b| ≤ L * |a - b|) (p q : ℕ) (hq : 0 < q)
    (hpq : Nat.Coprime p q) (happ : |√2 * q - p| ≤ 1 / q) (c : ℝ) (m : ℕ) :
    |∑ k ∈ Finset.range (m * q), ψ (√2 * k + c) - ((m:ℝ) * q) * ∫ θ in (0:ℝ)..1, ψ θ|
      ≤ 2 * L * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hs : (m + 1) * q = m * q + q := by ring
    rw [hs, Finset.sum_range_add]
    have hb := block_shift ψ hc hper L hL0 hL p q hq hpq happ (√2 * ((m * q : ℕ) : ℝ) + c)
    have e : ∑ x ∈ Finset.range q, ψ (√2 * ((m * q + x : ℕ) : ℝ) + c)
        = ∑ j ∈ Finset.range q, ψ (√2 * j + (√2 * ((m * q : ℕ) : ℝ) + c)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      push_cast
      ring
    rw [e]
    generalize (∫ θ in (0:ℝ)..1, ψ θ) = I at ih hb ⊢
    generalize (∑ k ∈ Finset.range (m * q), ψ (√2 * k + c)) = A at ih ⊢
    generalize (∑ j ∈ Finset.range q, ψ (√2 * j + (√2 * ((m * q : ℕ) : ℝ) + c))) = B at hb ⊢
    have key : A + B - ((m + 1 : ℕ) : ℝ) * q * I = (A - (m:ℝ) * q * I) + (B - q * I) := by
      push_cast
      ring
    rw [key]
    have h6 := abs_add_le (A - (m:ℝ) * q * I) (B - q * I)
    push_cast
    linarith

lemma max_sqrt (δ : ℝ) (hδ : 0 < δ) (e : ℝ) : max (√e) (δ ^ 2) = √(max e (δ ^ 4)) := by
  have h4 : √(δ ^ 4) = δ ^ 2 := by
    rw [show δ ^ 4 = (δ ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rcases le_total e (δ ^ 4) with h | h
  · rw [max_eq_right h, h4, max_eq_right]
    rw [← h4]
    exact Real.sqrt_le_sqrt h
  · rw [max_eq_left h, max_eq_left]
    rw [← h4]
    exact Real.sqrt_le_sqrt h

lemma tr_lip (δ : ℝ) (hδ : 0 < δ) (e e' : ℝ) :
    |tr δ e - tr δ e'| ≤ |e - e'| / (2 * δ ^ 6) := by
  unfold tr
  rw [max_sqrt δ hδ e, max_sqrt δ hδ e']
  have h4 : √(δ ^ 4) = δ ^ 2 := by
    rw [show δ ^ 4 = (δ ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hδ4 : 0 < δ ^ 4 := by positivity
  have hδ2 : 0 < δ ^ 2 := by positivity
  have ha : δ ^ 4 ≤ max e (δ ^ 4) := le_max_right _ _
  have ha' : δ ^ 4 ≤ max e' (δ ^ 4) := le_max_right _ _
  have hd := abs_max_sub_max_le_abs e e' (δ ^ 4)
  generalize max e (δ ^ 4) = a at ha hd ⊢
  generalize max e' (δ ^ 4) = a' at ha' hd ⊢
  have hm : δ ^ 2 ≤ √a := by rw [← h4]; exact Real.sqrt_le_sqrt ha
  have hm' : δ ^ 2 ≤ √a' := by rw [← h4]; exact Real.sqrt_le_sqrt ha'
  have hsa : √a * √a = a := Real.mul_self_sqrt (by linarith)
  have hsa' : √a' * √a' = a' := Real.mul_self_sqrt (by linarith)
  generalize √a = m at hm hsa ⊢
  generalize √a' = m' at hm' hsa' ⊢
  have hmpos : 0 < m := by linarith
  have hmpos' : 0 < m' := by linarith
  have c1 : |m - m'| * (2 * δ ^ 2) ≤ |a - a'| := by
    have e1 : a - a' = (m - m') * (m + m') := by rw [← hsa, ← hsa']; ring
    rw [e1, abs_mul, abs_of_pos (by linarith : 0 < m + m')]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have e2 : 1 / m - 1 / m' = (m' - m) / (m * m') := by
    field_simp
  rw [e2, abs_div, abs_of_pos (mul_pos hmpos hmpos'), abs_sub_comm,
    div_le_div_iff₀ (mul_pos hmpos hmpos') (by positivity)]
  have c2 : δ ^ 4 ≤ m * m' := by nlinarith
  calc |m - m'| * (2 * δ ^ 6) = (|m - m'| * (2 * δ ^ 2)) * δ ^ 4 := by ring
    _ ≤ |e - e'| * δ ^ 4 := mul_le_mul_of_nonneg_right (c1.trans hd) hδ4.le
    _ ≤ |e - e'| * (m * m') := mul_le_mul_of_nonneg_left c2 (abs_nonneg _)

lemma tr_bd_u (u : ℝ) (hu : 0 < u) (e : ℝ) : tr (1 / u) e ≤ u ^ 2 := by
  have h : tr (1 / u) e ≤ 1 / (1 / u) ^ 2 := by
    unfold tr
    exact one_div_le_one_div_of_le (by positivity) (le_max_right _ _)
  have e1 : 1 / (1 / u) ^ 2 = u ^ 2 := by field_simp
  rwa [e1] at h

lemma tr_abs_le (u : ℝ) (hu : 0 < u) (e : ℝ) : |tr (1 / u) e| ≤ u ^ 2 := by
  rw [abs_of_nonneg (tr_nonneg _ _)]
  exact tr_bd_u u hu e

lemma tr_lip_u (u : ℝ) (hu : 0 < u) (e e' : ℝ) :
    |tr (1 / u) e - tr (1 / u) e'| ≤ u ^ 6 / 2 * |e - e'| := by
  have h := tr_lip (1 / u) (by positivity) e e'
  have e1 : |e - e'| / (2 * (1 / u) ^ 6) = u ^ 6 / 2 * |e - e'| := by field_simp
  rwa [e1] at h

lemma Er_shift (x y : ℝ) (k : ℕ) : Er (x + k, y) = Er (x, y) := by
  show 2 - Real.sin (2 * π * (x + k)) - Real.sin (2 * π * y)
    = 2 - Real.sin (2 * π * x) - Real.sin (2 * π * y)
  have h : 2 * π * (x + k) = 2 * π * x + k * (2 * π) := by ring
  rw [h, Real.sin_add_nat_mul_two_pi]

lemma Er_per (x y : ℝ) : Er (x, y + 1) = Er (x, y) := by
  show 2 - Real.sin (2 * π * x) - Real.sin (2 * π * (y + 1))
    = 2 - Real.sin (2 * π * x) - Real.sin (2 * π * y)
  have h : 2 * π * (y + 1) = 2 * π * y + 2 * π := by ring
  rw [h, Real.sin_add_two_pi]

lemma Er_lip (x y y' : ℝ) : |Er (x, y) - Er (x, y')| ≤ 8 * |y - y'| := by
  show |(2 - Real.sin (2 * π * x) - Real.sin (2 * π * y))
    - (2 - Real.sin (2 * π * x) - Real.sin (2 * π * y'))| ≤ _
  have h := Real.abs_sin_sub_sin_le (2 * π * y') (2 * π * y)
  have e : (2 - Real.sin (2 * π * x) - Real.sin (2 * π * y))
      - (2 - Real.sin (2 * π * x) - Real.sin (2 * π * y'))
      = Real.sin (2 * π * y') - Real.sin (2 * π * y) := by ring
  rw [e]
  refine h.trans ?_
  have e2 : 2 * π * y' - 2 * π * y = (2 * π) * (y' - y) := by ring
  rw [e2, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π), abs_sub_comm y' y]
  have h4 := Real.pi_lt_four
  nlinarith [abs_nonneg (y - y')]

lemma split_nat (f : ℝ → ℝ) (hf : Continuous f) (N : ℕ) :
    ∫ x in (0:ℝ)..N, f x = ∑ k ∈ Finset.range N, ∫ x in (0:ℝ)..1, f (x + k) := by
  have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (f := f) (a := fun k : ℕ => (k:ℝ)) (n := N) (fun k _ => hf.intervalIntegrable _ _)
  simp only [Nat.cast_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h2 := intervalIntegral.integral_comp_add_right (a := (0:ℝ)) (b := 1) f (k:ℝ)
  have e1 : ((k + 1 : ℕ) : ℝ) = 1 + (k:ℝ) := by push_cast; ring
  rw [h2, zero_add, e1]

lemma mid (u : ℝ) (hu : 0 < u) (p q : ℕ) (hq : 0 < q) (hpq : Nat.Coprime p q)
    (happ : |√2 * q - p| ≤ 1 / q) (m : ℕ) :
    |(∫ x in (0:ℝ)..((m * q : ℕ) : ℝ), tr (1 / u) (Er (x, √2 * x)))
      - ((m:ℝ) * q) * ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, tr (1 / u) (Er (x, y))|
      ≤ 2 * (4 * u ^ 6) * m := by
  have hδ : (0:ℝ) < 1 / u := by positivity
  have htc := tr_continuous (1 / u) hδ
  have hcl : Continuous fun x : ℝ => tr (1 / u) (Er (x, √2 * x)) :=
    htc.comp (Er_continuous.comp line_cont)
  rw [split_nat _ hcl]
  have hterm : ∀ (k : ℕ) (x : ℝ),
      tr (1 / u) (Er (x + k, √2 * (x + k))) = tr (1 / u) (Er (x, √2 * k + √2 * x)) := by
    intro k x
    rw [Er_shift, mul_add, add_comm]
  simp only [hterm]
  have hck : ∀ k ∈ Finset.range (m * q),
      IntervalIntegrable (fun x : ℝ => tr (1 / u) (Er (x, √2 * k + √2 * x))) volume 0 1 :=
    fun k _ => (htc.comp (Er_continuous.comp (by fun_prop))).intervalIntegrable 0 1
  have hsumc : Continuous fun x : ℝ =>
      ∑ k ∈ Finset.range (m * q), tr (1 / u) (Er (x, √2 * k + √2 * x)) :=
    continuous_finsetSum _ fun k _ => htc.comp (Er_continuous.comp (by fun_prop))
  have hunc : Continuous (Function.uncurry fun (x : ℝ) (y : ℝ) => tr (1 / u) (Er (x, y))) :=
    htc.comp Er_continuous
  have hG : Continuous fun x : ℝ => ∫ y in (0:ℝ)..1, tr (1 / u) (Er (x, y)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hunc 0 1
  have e : (∑ k ∈ Finset.range (m * q), ∫ x in (0:ℝ)..1, tr (1 / u) (Er (x, √2 * k + √2 * x)))
      - ((m:ℝ) * q) * ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, tr (1 / u) (Er (x, y))
      = ∫ x in (0:ℝ)..1, ((∑ k ∈ Finset.range (m * q), tr (1 / u) (Er (x, √2 * k + √2 * x)))
          - ((m:ℝ) * q) * ∫ y in (0:ℝ)..1, tr (1 / u) (Er (x, y))) := by
    have i1 : IntervalIntegrable (fun x : ℝ =>
        ∑ k ∈ Finset.range (m * q), tr (1 / u) (Er (x, √2 * k + √2 * x))) volume 0 1 :=
      hsumc.intervalIntegrable 0 1
    have i2 : IntervalIntegrable (fun x : ℝ =>
        ((m:ℝ) * q) * ∫ y in (0:ℝ)..1, tr (1 / u) (Er (x, y))) volume 0 1 :=
      (continuous_const.mul hG).intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub i1 i2,
      intervalIntegral.integral_finsetSum hck, intervalIntegral.integral_const_mul]
  rw [e]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
    (f := fun x => (∑ k ∈ Finset.range (m * q), tr (1 / u) (Er (x, √2 * k + √2 * x)))
          - ((m:ℝ) * q) * ∫ y in (0:ℝ)..1, tr (1 / u) (Er (x, y)))
    (C := 2 * (4 * u ^ 6) * m) (fun x _ => by
      rw [Real.norm_eq_abs]
      exact blocks (fun y => tr (1 / u) (Er (x, y)))
        (htc.comp (Er_continuous.comp (by fun_prop)))
        (fun y => by
          show tr (1 / u) (Er (x, y + 1)) = tr (1 / u) (Er (x, y))
          rw [Er_per])
        (4 * u ^ 6) (by positivity)
        (fun a b => by
          have h1 := tr_lip_u u hu (Er (x, a)) (Er (x, b))
          have h2 := Er_lip x a b
          have h3 : u ^ 6 / 2 * |Er (x, a) - Er (x, b)| ≤ u ^ 6 / 2 * (8 * |a - b|) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
          show |tr (1 / u) (Er (x, a)) - tr (1 / u) (Er (x, b))| ≤ 4 * u ^ 6 * |a - b|
          linarith)
        p q hq hpq happ (√2 * x) m)
  rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hb
  exact hb

lemma Sh_abs (u : ℝ) (hu : 0 < u) :
    |∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, tr (1 / u) (Er (x, y))| ≤ u ^ 2 := by
  have h1 : ∀ x : ℝ, ‖∫ y in (0:ℝ)..1, tr (1 / u) (Er (x, y))‖ ≤ u ^ 2 := by
    intro x
    have h0 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
      (f := fun y => tr (1 / u) (Er (x, y))) (C := u ^ 2)
      (fun y _ => by rw [Real.norm_eq_abs]; exact tr_abs_le u hu _)
    rw [sub_zero, abs_one, mul_one] at h0
    exact h0
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
    (f := fun x => ∫ y in (0:ℝ)..1, tr (1 / u) (Er (x, y))) (C := u ^ 2) (fun x _ => h1 x)
  rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at h2
  exact h2

lemma mid_real (u : ℝ) (hu : 0 < u) (p q : ℕ) (hq : 0 < q) (hpq : Nat.Coprime p q)
    (happ : |√2 * q - p| ≤ 1 / q) (T : ℝ) (hT : 0 < T) :
    |(∫ x in (0:ℝ)..T, tr (1 / u) (Er (x, √2 * x))) / T
      - ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, tr (1 / u) (Er (x, y))|
      ≤ (2 * q * u ^ 2 + 8 * u ^ 6 * (T / q)) / T := by
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have hm1 : ((⌊T / q⌋₊ : ℕ) : ℝ) ≤ T / q := Nat.floor_le (by positivity)
  have hm2 : T / q < ((⌊T / q⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  generalize ⌊T / q⌋₊ = m at hm1 hm2
  have hN1 : (m:ℝ) * q ≤ T := by rwa [le_div_iff₀ hqr] at hm1
  have hN2 : T < (m:ℝ) * q + q := by
    rw [div_lt_iff₀ hqr] at hm2
    linarith
  have hcast : ((m * q : ℕ) : ℝ) = (m:ℝ) * q := by push_cast; ring
  have hcl : Continuous fun x : ℝ => tr (1 / u) (Er (x, √2 * x)) :=
    (tr_continuous (1 / u) (by positivity)).comp (Er_continuous.comp line_cont)
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcl.intervalIntegrable 0 ((m * q : ℕ) : ℝ)) (hcl.intervalIntegrable ((m * q : ℕ) : ℝ) T)
  have hrest : |∫ x in ((m * q : ℕ) : ℝ)..T, tr (1 / u) (Er (x, √2 * x))| ≤ u ^ 2 * q := by
    have h0 := intervalIntegral.norm_integral_le_of_norm_le_const (a := ((m * q : ℕ) : ℝ))
      (b := T) (f := fun x => tr (1 / u) (Er (x, √2 * x))) (C := u ^ 2)
      (fun x _ => by rw [Real.norm_eq_abs]; exact tr_abs_le u hu _)
    rw [Real.norm_eq_abs, hcast, abs_of_nonneg (by linarith : 0 ≤ T - (m:ℝ) * q)] at h0
    rw [hcast]
    refine h0.trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hmid := mid u hu p q hq hpq happ m
  have hS := Sh_abs u hu
  generalize (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, tr (1 / u) (Er (x, y))) = S at hmid hS ⊢
  generalize (∫ x in ((m * q : ℕ) : ℝ)..T, tr (1 / u) (Er (x, √2 * x))) = R at hrest hadd
  generalize (∫ x in (0:ℝ)..((m * q : ℕ) : ℝ), tr (1 / u) (Er (x, √2 * x))) = A at hmid hadd
  rw [← hadd]
  have e : (A + R) / T - S = ((A - (m:ℝ) * q * S) + R + ((m:ℝ) * q - T) * S) / T := by
    field_simp
    ring
  rw [e, abs_div, abs_of_pos hT, div_le_div_iff_of_pos_right hT]
  have h3 : |((m:ℝ) * q - T) * S| ≤ q * u ^ 2 := by
    rw [abs_mul]
    have h5 : |(m:ℝ) * q - T| ≤ q := by
      rw [abs_le]
      constructor <;> linarith
    exact mul_le_mul h5 hS (abs_nonneg _) hqr.le
  have h4 : 2 * (4 * u ^ 6) * (m:ℝ) ≤ 8 * u ^ 6 * (T / q) := by
    have h6 := mul_le_mul_of_nonneg_left hm1 (by positivity : (0:ℝ) ≤ 8 * u ^ 6)
    linarith
  have h7 := abs_add_three (A - (m:ℝ) * q * S) R (((m:ℝ) * q - T) * S)
  linarith

lemma ph_sq_int : ∫ p in sq, ph p.1 * ph p.2 = (∫ z in (0:ℝ)..1, ph z) ^ 2 := by
  have e1 : ∫ z in (0:ℝ)..1, ph z = ∫ z in Icc (0:ℝ) 1, ph z := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  unfold sq
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_prod_mul (μ := volume.restrict (Icc (0:ℝ) 1)) (ν := volume.restrict (Icc (0:ℝ) 1))
      ph ph, e1]
  ring

lemma Er34_le (p : ℝ × ℝ) (h1 : sg p.1 ≠ 0) (h2 : sg p.2 ≠ 0) :
    Er p ^ (-(3/4) : ℝ) ≤ ph p.1 * ph p.2 := by
  have a1 : 0 < sg p.1 := lt_of_le_of_ne (sg_nonneg _) (Ne.symm h1)
  have a2 : 0 < sg p.2 := lt_of_le_of_ne (sg_nonneg _) (Ne.symm h2)
  have hprod : 0 < sg p.1 * sg p.2 := mul_pos a1 a2
  have hE : sg p.1 * sg p.2 ≤ Er p := by
    rw [Er_eq]
    nlinarith [sq_nonneg (sg p.1 - sg p.2)]
  calc Er p ^ (-(3/4) : ℝ) ≤ (sg p.1 * sg p.2) ^ (-(3/4) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hprod hE (by norm_num)
    _ = ph p.1 * ph p.2 := by
        unfold ph
        exact Real.mul_rpow a1.le a2.le

lemma sq_tail (δ : ℝ) (hδ : 0 < δ) :
    |(∫ p in sq, 1 / √(Er p)) - ∫ p in sq, tr δ (Er p)|
      ≤ δ * (∫ z in (0:ℝ)..1, ph z) ^ 2 := by
  have hti : Integrable (fun p => tr δ (Er p)) (volume.restrict sq) :=
    ((tr_continuous δ hδ).comp Er_continuous).continuousOn.integrableOn_compact sq_compact
  rw [← integral_sub Fsq_int hti, ← ph_sq_int, ← integral_const_mul]
  have h0 : 0 ≤ ∫ p in sq, (1 / √(Er p) - tr δ (Er p)) := by
    apply integral_nonneg_of_ae
    filter_upwards [sq_ae] with p hp
    show (0:ℝ) ≤ 1 / √(Er p) - tr δ (Er p)
    exact sub_nonneg.2 (tr_le δ _ (Er_pos_of p hp.1))
  rw [abs_of_nonneg h0]
  refine integral_mono_ae (Fsq_int.sub hti) (phph_int.const_mul δ) ?_
  filter_upwards [sq_ae] with p hp
  show 1 / √(Er p) - tr δ (Er p) ≤ δ * (ph p.1 * ph p.2)
  have hE := Er_pos_of p hp.1
  have h1 := tr_diff δ (Er p) hδ hE
  have h2 := Er34_le p hp.1 hp.2
  have h3 := mul_le_mul_of_nonneg_left h2 hδ.le
  linarith

lemma iter_eq (f : ℝ × ℝ → ℝ) (hf : Integrable f (volume.restrict sq)) :
    ∫ p in sq, f p = ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, f (x, y) := by
  have h1 : (volume : Measure (ℝ × ℝ)).restrict sq
      = (volume.restrict (Icc (0:ℝ) 1)).prod (volume.restrict (Icc (0:ℝ) 1)) := by
    unfold sq
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  rw [h1] at hf ⊢
  rw [integral_prod f hf, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc]
  congr 1
  funext x
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]

lemma kernel_eq (x y : ℝ) : OMA.S_mo_300854.kernel x y = 1 / √(Er (x, y)) := by
  rw [one_div]
  rfl

lemma space_eq : OMA.S_mo_300854.spaceAverage = ∫ p in sq, 1 / √(Er p) := by
  rw [iter_eq (fun p => 1 / √(Er p)) Fsq_int]
  unfold OMA.S_mo_300854.spaceAverage
  simp only [kernel_eq]

lemma time_eq (T : ℝ) :
    OMA.S_mo_300854.timeAverage T = (1 / T) * ∫ x in (0:ℝ)..T, 1 / √(El x) := by
  unfold OMA.S_mo_300854.timeAverage
  simp only [kernel_eq, Er_line]
  ring

theorem conj1 : Tendsto OMA.S_mo_300854.timeAverage atTop (𝓝 OMA.S_mo_300854.spaceAverage) := by
  rw [space_eq]
  have e : OMA.S_mo_300854.timeAverage
      = fun T : ℝ => (1 / T) * ∫ x in (0:ℝ)..T, 1 / √(El x) := funext time_eq
  rw [e]
  exact main_aux

theorem rate : ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∃ C > (0 : ℝ), ∀ᶠ T : ℝ in atTop,
    |OMA.S_mo_300854.timeAverage T - OMA.S_mo_300854.spaceAverage| ≤ C / T ^ α := by
  refine ⟨1 / 16, ⟨by norm_num, by norm_num⟩,
    750 * (∫ z in (0:ℝ)..1, ph z) ^ 2 + (∫ z in (0:ℝ)..1, ph z) ^ 2 + 14, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
  have hTpos : 0 < T := by linarith
  have hu1 : 1 ≤ T ^ (1 / 16 : ℝ) := Real.one_le_rpow hT (by norm_num)
  have hu16 : (T ^ (1 / 16 : ℝ)) ^ 16 = T := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hTpos.le]
    norm_num
  generalize T ^ (1 / 16 : ℝ) = u at hu1 hu16 ⊢
  have hu : 0 < u := by linarith
  obtain ⟨p, q, hq, hQq, hq3, hpq, happ⟩ := pell_exists (u ^ 7) (one_le_pow₀ hu1)
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have t1 := trunc_line (1 / u) (by positivity) T hT
  have t2 := mid_real u hu p q hq hpq happ T hTpos
  have t3 := sq_tail (1 / u) (by positivity)
  have hti : Integrable (fun p => tr (1 / u) (Er p)) (volume.restrict sq) :=
    ((tr_continuous (1 / u) (by positivity)).comp
      Er_continuous).continuousOn.integrableOn_compact sq_compact
  rw [iter_eq (fun p => tr (1 / u) (Er p)) hti] at t3
  simp only [Er_line] at t2
  rw [time_eq, space_eq]
  have a1 : (2 * q * u ^ 2 + 8 * u ^ 6 * (T / q)) / T ≤ 14 / u := by
    rw [div_le_div_iff₀ hTpos hu]
    have b1 : 8 * u ^ 6 * (T / q) * u ≤ 8 * T := by
      have h7 : u ^ 7 / q ≤ 1 := (div_le_one hqr).2 hQq
      calc 8 * u ^ 6 * (T / q) * u = 8 * T * (u ^ 7 / q) := by ring
        _ ≤ 8 * T * 1 := mul_le_mul_of_nonneg_left h7 (by positivity)
        _ = 8 * T := by ring
    have b2 : 2 * q * u ^ 2 * u ≤ 6 * T := by
      have h10 : u ^ 10 ≤ u ^ 16 := pow_le_pow_right₀ hu1 (by norm_num)
      have h11 : (q:ℝ) * u ^ 3 ≤ 3 * u ^ 7 * u ^ 3 :=
        mul_le_mul_of_nonneg_right hq3 (by positivity)
      calc 2 * (q:ℝ) * u ^ 2 * u = 2 * ((q:ℝ) * u ^ 3) := by ring
        _ ≤ 2 * (3 * u ^ 7 * u ^ 3) := by linarith
        _ = 6 * u ^ 10 := by ring
        _ ≤ 6 * u ^ 16 := by linarith
        _ = 6 * T := by rw [hu16]
    linarith
  generalize (∫ z in (0:ℝ)..1, ph z) ^ 2 = I2 at t1 t3 ⊢
  have key : (1 / T * ∫ x in (0:ℝ)..T, 1 / √(El x)) - ∫ p in sq, 1 / √(Er p)
      = ((1 / T) * (∫ x in (0:ℝ)..T, 1 / √(El x))
          - (1 / T) * ∫ x in (0:ℝ)..T, tr (1 / u) (El x))
        + ((∫ x in (0:ℝ)..T, tr (1 / u) (El x)) / T
          - ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, tr (1 / u) (Er (x, y)))
        + -((∫ p in sq, 1 / √(Er p))
          - ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, tr (1 / u) (Er (x, y))) := by ring
  rw [key]
  have h3 := abs_add_three ((1 / T) * (∫ x in (0:ℝ)..T, 1 / √(El x))
          - (1 / T) * ∫ x in (0:ℝ)..T, tr (1 / u) (El x))
        ((∫ x in (0:ℝ)..T, tr (1 / u) (El x)) / T
          - ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, tr (1 / u) (Er (x, y)))
        (-((∫ p in sq, 1 / √(Er p))
          - ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, tr (1 / u) (Er (x, y))))
  rw [abs_neg] at h3
  have e : (750 * I2 + I2 + 14) / u = 1 / u * (750 * I2) + 14 / u + 1 / u * I2 := by
    field_simp
    ring
  rw [e]
  linarith

end Mo300854

theorem OMA.solution : type_of% @OMA.S_mo_300854.main :=
  ⟨Mo300854.conj1, Mo300854.rate⟩
