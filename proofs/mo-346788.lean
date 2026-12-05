import OMAStatements.S_mo_346788
import Mathlib

/-
Disproof of `OMA.S_mo_346788.main` (MathOverflow 346788): the finite sums of ridge functions
are not dense in `Lip_0(R^d)` for `d = 2`.

The function. Take `F0 (x, y) = min |x| 1 * min |y| 1`. It vanishes at the origin and is
Lipschitz (`F0_mem`). Its derivative in `x` jumps across the line `x = 0`, and the size of the
jump, `2 * min |y| 1`, varies along the line. A ridge function `f (a x + b y)` cannot produce
such a jump: if `b = 0` its jump across `x = 0` is the same at every height `y`, and if `b ≠ 0`
its kinks meet the line `x = 0` only at isolated points. The proof makes this quantitative with
second differences, so no derivative is needed.

The test functional. For `0 < h ≤ 1` and a function `K` on the plane put
`Δ K (y) = K (h, y) + K (-h, y) - 2 K (0, y)` and
`J K = ∫ y in 1..2, Δ K (y) - ∫ y in 0..1, Δ K (y)`.
1. `Δ F0 (y) = 2 h * min |y| 1`, so `J F0 = 2 h - h = h` (`hI1`, `hI0`).
2. If `F0 - G` is `1/8`-Lipschitz then `|Δ (F0 - G) (y)| ≤ h / 4` for all `y` (`hΔH`), so the
   two integrals of `Δ (F0 - G)` are at most `h / 4` each in absolute value.
3. Let `G (x, y) = ∑ i, f i (a i x + b i y)` with `f i` Lipschitz of constant `K i`. The term
   `i` contributes to `J G` the quantity bounded in `ridge_bound`: it is `0` when `b i = 0`
   (the integrand does not depend on `y`), and when `b i ≠ 0` the substitution `t = b i y`
   expresses each integral through second differences, of step `a i h`, of a primitive `Φ` of
   `f i`, and `|Φ (s + δ) + Φ (s - δ) - 2 Φ (s)| ≤ K i δ ^ 2` (`second_diff_bound`). Hence
   `|J G| ≤ C h ^ 2` with `C = ∑ i, 4 K i (a i) ^ 2 / |b i|` (a term with `b i = 0` is `0`, as
   division by zero is zero in Lean).
4. From `J F0 = J (F0 - G) + J G` we get `h ≤ h / 2 + C h ^ 2`. With `h = 1 / (4 C + 4)` we have
   `C h = 1 / 4 - h`, so `h ≤ h / 2 + (1 / 4 - h) h`, which is false for `h > 0`.
So no `G` in `Λ` is within `1/8` of `F0` in the Lipschitz norm, and `main` fails for `d = 2`
(the same argument works in every dimension `d ≥ 2`).
-/

namespace MO346788

open OMA.S_mo_346788 intervalIntegral

/- Second differences of a primitive of a Lipschitz function. -/

lemma second_diff_bound (f : ℝ → ℝ) (K : NNReal) (hf : LipschitzWith K f) (s δ : ℝ) :
    |(∫ t in (0:ℝ)..(s + δ), f t) + (∫ t in (0:ℝ)..(s - δ), f t) - 2 * ∫ t in (0:ℝ)..s, f t|
      ≤ K * δ ^ 2 := by
  have hc : Continuous f := hf.continuous
  have hi : ∀ u w : ℝ, IntervalIntegrable f MeasureTheory.volume u w :=
    fun u w => hc.intervalIntegrable u w
  have h1 : (∫ t in (0:ℝ)..(s + δ), f t) - ∫ t in (0:ℝ)..s, f t = ∫ t in s..(s + δ), f t :=
    integral_interval_sub_left (hi _ _) (hi _ _)
  have h2 : (∫ t in (0:ℝ)..s, f t) - ∫ t in (0:ℝ)..(s - δ), f t = ∫ t in (s - δ)..s, f t :=
    integral_interval_sub_left (hi _ _) (hi _ _)
  have h3 : ∫ t in s..(s + δ), f (t - δ) = ∫ t in (s - δ)..s, f t := by
    rw [integral_comp_sub_right]
    simp
  have c2 : Continuous fun t : ℝ => f (t - δ) := hc.comp (continuous_id.sub continuous_const)
  have h4' : ∫ t in s..(s + δ), (f t - f (t - δ))
      = (∫ t in s..(s + δ), f t) - ∫ t in s..(s + δ), f (t - δ) :=
    integral_sub (hi _ _) (c2.intervalIntegrable _ _)
  have h4 : (∫ t in (0:ℝ)..(s + δ), f t) + (∫ t in (0:ℝ)..(s - δ), f t)
      - 2 * ∫ t in (0:ℝ)..s, f t = ∫ t in s..(s + δ), (f t - f (t - δ)) := by
    rw [h4', h3, ← h1, ← h2]
    ring
  rw [h4]
  have h5 : ‖∫ t in s..(s + δ), (f t - f (t - δ))‖ ≤ (K * |δ|) * |s + δ - s| := by
    apply norm_integral_le_of_norm_le_const
    intro t _
    rw [Real.norm_eq_abs]
    have h6 := hf.dist_le_mul t (t - δ)
    rw [Real.dist_eq, Real.dist_eq] at h6
    simpa using h6
  rw [Real.norm_eq_abs] at h5
  calc |∫ t in s..(s + δ), (f t - f (t - δ))| ≤ (K * |δ|) * |s + δ - s| := h5
    _ = K * δ ^ 2 := by
      rw [add_sub_cancel_left, mul_assoc, ← abs_mul, ← pow_two, abs_of_nonneg (sq_nonneg δ)]

/- The contribution of one ridge function to the test functional. -/

lemma ridge_bound (f : ℝ → ℝ) (K : NNReal) (hf : LipschitzWith K f) (a b h : ℝ) :
    |(∫ y in (1:ℝ)..2, (f (a * h + b * y) + f (-(a * h) + b * y) - 2 * f (b * y)))
      - ∫ y in (0:ℝ)..1, (f (a * h + b * y) + f (-(a * h) + b * y) - 2 * f (b * y))|
      ≤ 4 * K * a ^ 2 / |b| * h ^ 2 := by
  have hc : Continuous f := hf.continuous
  by_cases hb : b = 0
  · subst hb
    have e : ∀ α β : ℝ,
        ∫ y in α..β, (f (a * h + 0 * y) + f (-(a * h) + 0 * y) - 2 * f (0 * y))
          = (β - α) * (f (a * h) + f (-(a * h)) - 2 * f 0) := by
      intro α β
      simp only [zero_mul, add_zero]
      rw [integral_const, smul_eq_mul]
    rw [e, e]
    have e0 : ((2:ℝ) - 1) * (f (a * h) + f (-(a * h)) - 2 * f 0)
        - ((1:ℝ) - 0) * (f (a * h) + f (-(a * h)) - 2 * f 0) = 0 := by ring
    rw [e0]
    simp
  · have hi : ∀ u w : ℝ, IntervalIntegrable f MeasureTheory.volume u w :=
      fun u w => hc.intervalIntegrable u w
    have hsub : ∀ (α β c : ℝ), ∫ y in α..β, f (b * y + c)
        = b⁻¹ * ((∫ t in (0:ℝ)..(b * β + c), f t) - ∫ t in (0:ℝ)..(b * α + c), f t) := by
      intro α β c
      rw [integral_comp_mul_add (f := f) hb c, smul_eq_mul]
      congr 1
      exact (integral_interval_sub_left (hi _ _) (hi _ _)).symm
    have hint : ∀ (α β : ℝ),
        ∫ y in α..β, (f (a * h + b * y) + f (-(a * h) + b * y) - 2 * f (b * y))
        = b⁻¹ * (((∫ t in (0:ℝ)..(b * β + a * h), f t) + (∫ t in (0:ℝ)..(b * β - a * h), f t)
              - 2 * ∫ t in (0:ℝ)..(b * β), f t)
            - ((∫ t in (0:ℝ)..(b * α + a * h), f t) + (∫ t in (0:ℝ)..(b * α - a * h), f t)
              - 2 * ∫ t in (0:ℝ)..(b * α), f t)) := by
      intro α β
      have e1 : ∀ y : ℝ, f (a * h + b * y) + f (-(a * h) + b * y) - 2 * f (b * y)
          = f (b * y + a * h) + f (b * y + -(a * h)) - 2 * f (b * y + 0) := by
        intro y
        rw [add_comm (a * h), add_comm (-(a * h)), add_zero]
      have c1 : ∀ c : ℝ, Continuous fun y : ℝ => f (b * y + c) :=
        fun c => hc.comp ((continuous_const.mul continuous_id).add continuous_const)
      have s0 : ∫ y in α..β, (f (a * h + b * y) + f (-(a * h) + b * y) - 2 * f (b * y))
          = ∫ y in α..β, (f (b * y + a * h) + f (b * y + -(a * h)) - 2 * f (b * y + 0)) :=
        integral_congr fun y _ => e1 y
      have s1 : ∫ y in α..β, (f (b * y + a * h) + f (b * y + -(a * h)) - 2 * f (b * y + 0))
          = (∫ y in α..β, (f (b * y + a * h) + f (b * y + -(a * h))))
            - ∫ y in α..β, 2 * f (b * y + 0) :=
        integral_sub (((c1 (a * h)).add (c1 (-(a * h)))).intervalIntegrable _ _)
          ((continuous_const.mul (c1 0)).intervalIntegrable _ _)
      have s2 : ∫ y in α..β, (f (b * y + a * h) + f (b * y + -(a * h)))
          = (∫ y in α..β, f (b * y + a * h)) + ∫ y in α..β, f (b * y + -(a * h)) :=
        integral_add ((c1 (a * h)).intervalIntegrable _ _)
          ((c1 (-(a * h))).intervalIntegrable _ _)
      have s3 : ∫ y in α..β, 2 * f (b * y + 0) = 2 * ∫ y in α..β, f (b * y + 0) :=
        integral_const_mul _ _
      rw [s0, s1, s2, s3, hsub, hsub, hsub]
      simp only [add_zero, ← sub_eq_add_neg]
      ring
    rw [hint, hint]
    have B2 := second_diff_bound f K hf (b * 2) (a * h)
    have B1 := second_diff_bound f K hf (b * 1) (a * h)
    have B0 := second_diff_bound f K hf (b * 0) (a * h)
    rw [abs_le] at B2 B1 B0
    rw [← mul_sub, abs_mul, abs_inv]
    have hbpos : 0 < |b| := abs_pos.2 hb
    have hK : (0:ℝ) ≤ K * (a * h) ^ 2 := by positivity
    have hmain : |((∫ t in (0:ℝ)..(b * 2 + a * h), f t) + (∫ t in (0:ℝ)..(b * 2 - a * h), f t)
              - 2 * ∫ t in (0:ℝ)..(b * 2), f t)
            - ((∫ t in (0:ℝ)..(b * 1 + a * h), f t) + (∫ t in (0:ℝ)..(b * 1 - a * h), f t)
              - 2 * ∫ t in (0:ℝ)..(b * 1), f t)
            - (((∫ t in (0:ℝ)..(b * 1 + a * h), f t) + (∫ t in (0:ℝ)..(b * 1 - a * h), f t)
              - 2 * ∫ t in (0:ℝ)..(b * 1), f t)
            - ((∫ t in (0:ℝ)..(b * 0 + a * h), f t) + (∫ t in (0:ℝ)..(b * 0 - a * h), f t)
              - 2 * ∫ t in (0:ℝ)..(b * 0), f t))| ≤ 4 * (K * (a * h) ^ 2) := by
      rw [abs_le]
      constructor <;> linarith [B2.1, B2.2, B1.1, B1.2, B0.1, B0.2]
    calc |b|⁻¹ * _ ≤ |b|⁻¹ * (4 * (K * (a * h) ^ 2)) :=
          mul_le_mul_of_nonneg_left hmain (inv_nonneg.2 hbpos.le)
      _ = 4 * K * a ^ 2 / |b| * h ^ 2 := by
          field_simp

/- Points of the plane. -/

noncomputable def P (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[x, y]

lemma P_zero (x y : ℝ) : P x y 0 = x := by simp [P]

lemma P_one (x y : ℝ) : P x y 1 = y := by simp [P]

lemma inner_P (v : EuclideanSpace ℝ (Fin 2)) (x y : ℝ) :
    inner ℝ v (P x y) = v 0 * x + v 1 * y := by
  simp [P, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

lemma dist_P (x x' y : ℝ) : dist (P x y) (P x' y) = |x - x'| := by
  rw [EuclideanSpace.dist_eq]
  simp [P, Fin.sum_univ_two, Real.dist_eq, Real.sqrt_sq_eq_abs]

lemma coord_le_dist (p q : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : |p i - q i| ≤ dist p q := by
  have h := PiLp.norm_apply_le (p - q) i
  rw [dist_eq_norm]
  simpa using h

/- The function that is not approximable. -/

noncomputable def F0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun p => min |p 0| 1 * min |p 1| 1

lemma min_abs_lip (s t : ℝ) : |min |s| 1 - min |t| 1| ≤ |s - t| := by
  have h1 := abs_min_sub_min_le_max |s| 1 |t| 1
  have h2 := abs_abs_sub_abs_le_abs_sub s t
  have h3 : max |(|s| - |t|)| |(1:ℝ) - 1| ≤ |s - t| := by
    rw [sub_self, abs_zero]
    exact max_le h2 (abs_nonneg _)
  exact le_trans h1 h3

lemma F0_mem : F0 ∈ Lip0 2 := by
  refine ⟨by simp [F0], 2, LipschitzWith.of_dist_le_mul fun p q => ?_⟩
  rw [Real.dist_eq]
  have hA := min_abs_lip (p 0) (q 0)
  have hB := min_abs_lip (p 1) (q 1)
  have h0 := coord_le_dist p q 0
  have h1 := coord_le_dist p q 1
  have b1 : |min |p 1| 1| ≤ 1 := by
    rw [abs_of_nonneg (le_min (abs_nonneg _) zero_le_one)]
    exact min_le_right _ _
  have b2 : |min |q 0| 1| ≤ 1 := by
    rw [abs_of_nonneg (le_min (abs_nonneg _) zero_le_one)]
    exact min_le_right _ _
  have e : F0 p - F0 q = (min |p 0| 1 - min |q 0| 1) * min |p 1| 1
      + min |q 0| 1 * (min |p 1| 1 - min |q 1| 1) := by
    simp only [F0]
    ring
  rw [e]
  calc |(min |p 0| 1 - min |q 0| 1) * min |p 1| 1 + min |q 0| 1 * (min |p 1| 1 - min |q 1| 1)|
      ≤ |(min |p 0| 1 - min |q 0| 1) * min |p 1| 1|
        + |min |q 0| 1 * (min |p 1| 1 - min |q 1| 1)| := abs_add_le _ _
    _ = |min |p 0| 1 - min |q 0| 1| * |min |p 1| 1|
        + |min |q 0| 1| * |min |p 1| 1 - min |q 1| 1| := by rw [abs_mul, abs_mul]
    _ ≤ dist p q * 1 + 1 * dist p q := by
        apply add_le_add
        · exact mul_le_mul (le_trans hA h0) b1 (abs_nonneg _) dist_nonneg
        · exact mul_le_mul b2 (le_trans hB h1) (abs_nonneg _) zero_le_one
    _ = ((2 : NNReal) : ℝ) * dist p q := by
        push_cast
        ring

end MO346788

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346788.main) := by
  intro hmain
  obtain ⟨G, ⟨n, f, v, hfv, hG⟩, hGF⟩ :=
    hmain 2 MO346788.F0 MO346788.F0_mem (1 / 8) (by norm_num)
  choose hf0 K hK using hfv
  -- the constant controlling the ridge part, and the step `h`
  set C : ℝ := ∑ i, 4 * (K i : ℝ) * (v i 0) ^ 2 / |v i 1| with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun i _ => by positivity
  set h : ℝ := 1 / (4 * C + 4) with hh
  have hpos : 0 < h := by positivity
  have hCh : C * h = 1 / 4 - h := by
    rw [hh]
    field_simp
    ring
  have hle1 : h ≤ 1 := by
    rw [hh, div_le_one (by positivity)]
    linarith
  -- second differences in the first variable
  have hGP : ∀ x y : ℝ, G (MO346788.P x y) = ∑ i, f i (v i 0 * x + v i 1 * y) := by
    intro x y
    rw [hG]
    exact Finset.sum_congr rfl fun i _ => by rw [MO346788.inner_P]
  have hFP : ∀ x y : ℝ, MO346788.F0 (MO346788.P x y) = min |x| 1 * min |y| 1 := by
    intro x y
    simp only [MO346788.F0, MO346788.P_zero, MO346788.P_one]
  obtain ⟨g, hg⟩ : ∃ g : Fin n → ℝ → ℝ, g = fun i y =>
      f i (v i 0 * h + v i 1 * y) + f i (-(v i 0 * h) + v i 1 * y) - 2 * f i (v i 1 * y) :=
    ⟨_, rfl⟩
  have hΔG : ∀ y : ℝ, G (MO346788.P h y) + G (MO346788.P (-h) y) - 2 * G (MO346788.P 0 y)
      = ∑ i, g i y := by
    intro y
    rw [hg, hGP, hGP, hGP, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    simp only [mul_neg, mul_zero, zero_add]
  have hΔF : ∀ y : ℝ, MO346788.F0 (MO346788.P h y) + MO346788.F0 (MO346788.P (-h) y)
      - 2 * MO346788.F0 (MO346788.P 0 y) = 2 * h * min |y| 1 := by
    intro y
    rw [hFP, hFP, hFP, abs_neg, abs_of_pos hpos, min_eq_left hle1, abs_zero,
      min_eq_left zero_le_one]
    ring
  -- the Lipschitz bound on the difference
  have hΔH : ∀ y : ℝ, |2 * h * min |y| 1 - ∑ i, g i y| ≤ h / 4 := by
    intro y
    rw [← hΔF, ← hΔG]
    have e1 := hGF (MO346788.P h y) (MO346788.P 0 y)
    have e2 := hGF (MO346788.P (-h) y) (MO346788.P 0 y)
    rw [MO346788.dist_P] at e1 e2
    rw [sub_zero, abs_of_pos hpos] at e1
    rw [sub_zero, abs_neg, abs_of_pos hpos] at e2
    rw [abs_le] at e1 e2 ⊢
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
  -- continuity, for integrability
  have hfc : ∀ i, Continuous (f i) := fun i => (hK i).continuous
  have hgc : ∀ i, Continuous (g i) := by
    intro i
    rw [hg]
    have c1 : ∀ c : ℝ, Continuous fun y : ℝ => f i (c + v i 1 * y) :=
      fun c => (hfc i).comp (continuous_const.add (continuous_const.mul continuous_id))
    have c2 : Continuous fun y : ℝ => f i (v i 1 * y) :=
      (hfc i).comp (continuous_const.mul continuous_id)
    exact ((c1 _).add (c1 _)).sub (continuous_const.mul c2)
  have hFc : Continuous fun y : ℝ => 2 * h * min |y| 1 :=
    continuous_const.mul (continuous_abs.min continuous_const)
  have hSc : Continuous fun y : ℝ => ∑ i, g i y :=
    continuous_finsetSum _ fun i _ => hgc i
  -- splitting the integral of the second difference of `F0`
  have hsplit : ∀ α β : ℝ, ∫ y in α..β, 2 * h * min |y| 1
      = (∫ y in α..β, (2 * h * min |y| 1 - ∑ i, g i y)) + ∑ i, ∫ y in α..β, g i y := by
    intro α β
    have e1 : ∫ y in α..β, 2 * h * min |y| 1
        = ∫ y in α..β, ((2 * h * min |y| 1 - ∑ i, g i y) + ∑ i, g i y) :=
      intervalIntegral.integral_congr fun y _ => by ring
    have e2 : ∫ y in α..β, ((2 * h * min |y| 1 - ∑ i, g i y) + ∑ i, g i y)
        = (∫ y in α..β, (2 * h * min |y| 1 - ∑ i, g i y)) + ∫ y in α..β, ∑ i, g i y :=
      intervalIntegral.integral_add ((hFc.sub hSc).intervalIntegrable _ _)
        (hSc.intervalIntegrable _ _)
    have e3 : ∫ y in α..β, ∑ i, g i y = ∑ i, ∫ y in α..β, g i y :=
      intervalIntegral.integral_finsetSum fun i _ => (hgc i).intervalIntegrable _ _
    rw [e1, e2, e3]
  -- the two integrals of the second difference of `F0`
  have hI1 : ∫ y in (1:ℝ)..2, 2 * h * min |y| 1 = 2 * h := by
    have e1 : ∫ y in (1:ℝ)..2, 2 * h * min |y| 1 = ∫ _y in (1:ℝ)..2, 2 * h := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at hy
      have hy1 : (1:ℝ) ≤ |y| := by
        rw [abs_of_nonneg (by linarith [hy.1])]
        exact hy.1
      simp only [min_eq_right hy1, mul_one]
    rw [e1, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hI0 : ∫ y in (0:ℝ)..1, 2 * h * min |y| 1 = h := by
    have e1 : ∫ y in (0:ℝ)..1, 2 * h * min |y| 1 = ∫ y in (0:ℝ)..1, 2 * h * y := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hy
      show 2 * h * min |y| 1 = 2 * h * y
      rw [abs_of_nonneg hy.1, min_eq_left hy.2]
    rw [e1, intervalIntegral.integral_const_mul, integral_id]
    ring
  -- bounds on the three parts
  have hH1 : |∫ y in (1:ℝ)..2, (2 * h * min |y| 1 - ∑ i, g i y)| ≤ h / 4 := by
    have e1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1:ℝ)) (b := 2)
      (C := h / 4) (f := fun y : ℝ => 2 * h * min |y| 1 - ∑ i, g i y)
      (fun y _ => by rw [Real.norm_eq_abs]; exact hΔH y)
    rw [Real.norm_eq_abs] at e1
    have e2 : |(2:ℝ) - 1| = 1 := by norm_num
    rw [e2, mul_one] at e1
    exact e1
  have hH0 : |∫ y in (0:ℝ)..1, (2 * h * min |y| 1 - ∑ i, g i y)| ≤ h / 4 := by
    have e1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
      (C := h / 4) (f := fun y : ℝ => 2 * h * min |y| 1 - ∑ i, g i y)
      (fun y _ => by rw [Real.norm_eq_abs]; exact hΔH y)
    rw [Real.norm_eq_abs] at e1
    have e2 : |(1:ℝ) - 0| = 1 := by norm_num
    rw [e2, mul_one] at e1
    exact e1
  have hR : |∑ i, ((∫ y in (1:ℝ)..2, g i y) - ∫ y in (0:ℝ)..1, g i y)| ≤ C * h ^ 2 := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    rw [hC, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have e1 := MO346788.ridge_bound (f i) (K i) (hK i) (v i 0) (v i 1) h
    rw [hg]
    exact e1
  -- conclusion
  have h1 := hsplit 1 2
  have h0 := hsplit 0 1
  rw [hI1] at h1
  rw [hI0] at h0
  rw [Finset.sum_sub_distrib] at hR
  rw [abs_le] at hH1 hH0 hR
  have hfin : h ≤ h / 2 + C * h ^ 2 := by linarith [hH1.1, hH1.2, hH0.1, hH0.2, hR.1, hR.2]
  have hCh2 : C * h ^ 2 = (1 / 4 - h) * h := by rw [← hCh]; ring
  rw [hCh2] at hfin
  nlinarith [hfin, hpos, sq_nonneg h]
