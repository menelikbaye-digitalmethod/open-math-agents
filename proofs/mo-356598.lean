import OMAStatements.S_mo_356598
import Mathlib

/-!
# Find distribution that minimises a function of its moments (MathOverflow 356598): proof

Following the MathOverflow answers. With `x_1 = a`, the ratio exceeds `1/a` exactly when
`a x_3 > x_2^2`, and `a x_3 - x_2^2 = a ∫ x (x - x_2/a)^2 f(x) dx > 0` because the integrand is
nonnegative and vanishes only at two points. Densities uniform on `(0,h] ∪ (2a-h, 2a]` have
mean `a`, variance `V = a^2 - a h + h^2/3` and ratio `a / V`, which tends to `1/a` as `h → 0`.
-/

namespace OMA.P_mo_356598

open MeasureTheory OMA.S_mo_356598

theorem pos_int {f g : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hfi : Integrable f) (hf1 : ∫ x, f x = 1)
    (hgf : ∀ x, 0 ≤ g x * f x) (hgi : Integrable fun x => g x * f x) (p q : ℝ)
    (hz : ∀ x, g x = 0 → x = p ∨ x = q) : 0 < ∫ x, g x * f x := by
  rw [integral_pos_iff_support_of_nonneg (fun x => hgf x) hgi]
  have h1 : 0 < volume (Function.support f) := by
    rw [← integral_pos_iff_support_of_nonneg (fun x => hf0 x) hfi, hf1]; exact one_pos
  have hnull : volume ({p, q} : Set ℝ) = 0 := (Set.toFinite _).measure_zero _
  calc 0 < volume (Function.support f) := h1
    _ = volume (Function.support f \ {p, q}) := (measure_sdiff_null hnull).symm
    _ ≤ volume (Function.support fun x => g x * f x) := by
      apply measure_mono
      intro x hx
      simp only [Set.mem_sdiff, Function.mem_support, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx ⊢
      intro h
      rcases mul_eq_zero.mp h with h | h
      · exact hx.2 (hz x h)
      · exact hx.1 h

theorem lower (a : ℝ) (ha : 0 < a) (f : ℝ → ℝ) (hf : IsDensityWithMean a f) :
    1 / a < ratio f := by
  obtain ⟨-, hf0, hfneg, hf1, I, hm1⟩ := hf
  have I0 : Integrable f := by simpa using I 0 (by norm_num)
  have I1 : Integrable fun x => x ^ 1 * f x := I 1 (by norm_num)
  have I2 : Integrable fun x => x ^ 2 * f x := I 2 (by norm_num)
  have I3 : Integrable fun x => x ^ 3 * f x := I 3 (by norm_num)
  have intg : ∀ c0 c1 c2 c3 : ℝ,
      Integrable fun x => (c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3) * f x := by
    intro c0 c1 c2 c3
    have : (fun x => (c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3) * f x) =
        fun x => c0 * f x + c1 * (x ^ 1 * f x) + c2 * (x ^ 2 * f x) + c3 * (x ^ 3 * f x) := by
      funext x; ring
    rw [this]
    exact (((I0.const_mul c0).add (I1.const_mul c1)).add (I2.const_mul c2)).add (I3.const_mul c3)
  have lin : ∀ c0 c1 c2 c3 : ℝ, ∫ x, (c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3) * f x =
      c0 + c1 * a + c2 * moment f 2 + c3 * moment f 3 := by
    intro c0 c1 c2 c3
    have : (fun x => (c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3) * f x) =
        fun x => c0 * f x + c1 * (x ^ 1 * f x) + c2 * (x ^ 2 * f x) + c3 * (x ^ 3 * f x) := by
      funext x; ring
    have A0 : Integrable fun x => c0 * f x := I0.const_mul c0
    have A1 : Integrable fun x => c1 * (x ^ 1 * f x) := I1.const_mul c1
    have A2 : Integrable fun x => c2 * (x ^ 2 * f x) := I2.const_mul c2
    have A3 : Integrable fun x => c3 * (x ^ 3 * f x) := I3.const_mul c3
    have A01 : Integrable fun x => c0 * f x + c1 * (x ^ 1 * f x) := A0.add A1
    have A012 : Integrable fun x => c0 * f x + c1 * (x ^ 1 * f x) + c2 * (x ^ 2 * f x) :=
      A01.add A2
    rw [this, integral_add A012 A3, integral_add A01 A2, integral_add A0 A1,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, hf1]
    rw [← hm1]; simp only [moment]; ring
  set m2 := moment f 2
  set m3 := moment f 3
  set c := m2 / a
  -- ∫ x (x - c)^2 f > 0
  have hA : 0 < ∫ x, (0 + c ^ 2 * x + (-2 * c) * x ^ 2 + 1 * x ^ 3) * f x := by
    apply pos_int hf0 I0 hf1 _ (intg _ _ _ _) 0 c
    · intro x h
      have : (0 + c ^ 2 * x + (-2 * c) * x ^ 2 + 1 * x ^ 3) = x * (x - c) ^ 2 := by ring
      rw [this] at h
      rcases mul_eq_zero.mp h with h | h
      · left; exact h
      · right; have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h; linarith
    · intro x
      have : (0 + c ^ 2 * x + (-2 * c) * x ^ 2 + 1 * x ^ 3) = x * (x - c) ^ 2 := by ring
      rw [this]
      rcases le_or_gt x 0 with hx | hx
      · rw [hfneg x hx]; simp
      · exact mul_nonneg (mul_nonneg hx.le (sq_nonneg _)) (hf0 x)
  have hB : 0 < ∫ x, (a ^ 2 + (-2 * a) * x + 1 * x ^ 2 + 0 * x ^ 3) * f x := by
    apply pos_int hf0 I0 hf1 _ (intg _ _ _ _) a a
    · intro x h
      have : (a ^ 2 + (-2 * a) * x + 1 * x ^ 2 + 0 * x ^ 3) = (x - a) ^ 2 := by ring
      rw [this] at h
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
      left; linarith
    · intro x
      have : (a ^ 2 + (-2 * a) * x + 1 * x ^ 2 + 0 * x ^ 3) = (x - a) ^ 2 := by ring
      rw [this]; exact mul_nonneg (sq_nonneg _) (hf0 x)
  rw [lin] at hA hB
  have hV : 0 < m2 - a ^ 2 := by linarith
  have hkey : m2 ^ 2 < a * m3 := by
    have e : c ^ 2 * a + (-2 * c) * m2 = -(m2 ^ 2 / a) := by
      simp only [c]; field_simp; ring
    have : m2 ^ 2 / a < m3 := by linarith
    rwa [div_lt_iff₀ ha, mul_comm] at this
  unfold ratio
  rw [hm1, div_lt_div_iff₀ ha (by positivity)]
  nlinarith

/-- Uniform mass `1/2` on `(0,h]` and `1/2` on `(2a-h, 2a]`. -/
noncomputable def dens (a h : ℝ) : ℝ → ℝ := fun x =>
  (Set.Ioc 0 h).indicator (fun _ => 1 / (2 * h)) x +
    (Set.Ioc (2 * a - h) (2 * a)).indicator (fun _ => 1 / (2 * h)) x

theorem ind_int (u w : ℝ) (k : ℕ) (C : ℝ) :
    Integrable ((Set.Ioc u w).indicator fun x => C * x ^ k) := by
  rw [integrable_indicator_iff measurableSet_Ioc]
  exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self

theorem ind_integral (u w : ℝ) (huw : u ≤ w) (k : ℕ) (C : ℝ) :
    ∫ x, (Set.Ioc u w).indicator (fun x => C * x ^ k) x =
      C * ((w ^ (k + 1) - u ^ (k + 1)) / (k + 1)) := by
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le huw,
    intervalIntegral.integral_const_mul, integral_pow]

theorem dens_eq (a h : ℝ) (k : ℕ) : (fun x => x ^ k * dens a h x) =
    fun x => (Set.Ioc 0 h).indicator (fun x => 1 / (2 * h) * x ^ k) x +
      (Set.Ioc (2 * a - h) (2 * a)).indicator (fun x => 1 / (2 * h) * x ^ k) x := by
  funext x
  simp only [dens, Set.indicator_apply]
  split_ifs <;> ring

theorem dens_int (a h : ℝ) (k : ℕ) : Integrable fun x => x ^ k * dens a h x := by
  rw [dens_eq]
  exact (ind_int _ _ _ _).add (ind_int _ _ _ _)

theorem dens_moment (a h : ℝ) (hh : 0 < h) (_ha : h ≤ a) (k : ℕ) :
    ∫ x, x ^ k * dens a h x = 1 / (2 * h) * ((h ^ (k + 1) - 0 ^ (k + 1)) / (k + 1)) +
      1 / (2 * h) * (((2 * a) ^ (k + 1) - (2 * a - h) ^ (k + 1)) / (k + 1)) := by
  rw [dens_eq, integral_add (ind_int _ _ _ _) (ind_int _ _ _ _), ind_integral _ _ hh.le,
    ind_integral _ _ (by linarith)]

theorem dens_ok (a h : ℝ) (hh : 0 < h) (ha : h ≤ a) : IsDensityWithMean a (dens a h) := by
  have hm := dens_moment a h hh ha
  refine ⟨?_, ?_, ?_, ?_, fun k _ => dens_int a h k, ?_⟩
  · exact (measurable_const.indicator measurableSet_Ioc).add
      (measurable_const.indicator measurableSet_Ioc)
  · intro x
    have : 0 ≤ 1 / (2 * h) := by positivity
    simp only [dens, Set.indicator_apply]
    split_ifs <;> linarith
  · intro x hx
    simp only [dens]
    rw [Set.indicator_of_notMem, Set.indicator_of_notMem, add_zero]
    · simp only [Set.mem_Ioc, not_and, not_le]; intro h3; linarith
    · simp only [Set.mem_Ioc, not_and, not_le]; intro h3; linarith
  · have := hm 0
    simp only [pow_zero, one_mul] at this
    rw [this]; field_simp; ring
  · unfold moment
    rw [hm 1]; field_simp; ring

theorem upper (a : ℝ) (ha : 0 < a) (ε : ℝ) (hε : 0 < ε) :
    ∃ f : ℝ → ℝ, IsDensityWithMean a f ∧ ratio f < 1 / a + ε := by
  set h := min (a / 2) (ε * a ^ 2 / 6) with hdef
  have hh : 0 < h := lt_min (by linarith) (by positivity)
  have h1 : h ≤ a / 2 := min_le_left _ _
  have h2 : h ≤ ε * a ^ 2 / 6 := min_le_right _ _
  refine ⟨dens a h, dens_ok a h hh (by linarith), ?_⟩
  have hm := dens_moment a h hh (by linarith)
  have e1 : moment (dens a h) 1 = a := by unfold moment; rw [hm 1]; field_simp; ring
  have e2 : moment (dens a h) 2 = 2 * a ^ 2 - a * h + h ^ 2 / 3 := by
    unfold moment; rw [hm 2]; field_simp; ring
  have e3 : moment (dens a h) 3 = 4 * a ^ 3 - 3 * a ^ 2 * h + a * h ^ 2 := by
    unfold moment; rw [hm 3]; field_simp; ring
  unfold ratio
  rw [e1, e2, e3]
  set V := a ^ 2 - a * h + h ^ 2 / 3 with hV
  have hV3 : a ^ 2 / 3 ≤ V := by nlinarith
  have hVpos : 0 < V := by nlinarith
  have hnum : 4 * a ^ 3 - 3 * a ^ 2 * h + a * h ^ 2 + a ^ 3 - 2 * a * (2 * a ^ 2 - a * h + h ^ 2 / 3)
      = a * V := by rw [hV]; ring
  have hden : 2 * a ^ 2 - a * h + h ^ 2 / 3 - a ^ 2 = V := by rw [hV]; ring
  rw [hnum, hden]
  rw [div_lt_iff₀ (by positivity)]
  have hεV : 2 * h ≤ ε * V := by nlinarith
  have hVle : V ≤ a ^ 2 := by nlinarith
  have : a < (1 / a + ε) * V := by
    have : (1 / a + ε) * V = V / a + ε * V := by ring
    rw [this]
    have : a ^ 2 - a * h ≤ V := by nlinarith
    have : a - h ≤ V / a := by rw [le_div_iff₀ ha]; nlinarith
    linarith
  nlinarith

end OMA.P_mo_356598

open OMA.P_mo_356598 in
theorem OMA.solution : type_of% @OMA.S_mo_356598.main := by
  intro a ha
  exact ⟨fun f hf => lower a ha f hf, fun ε hε => upper a ha ε hε⟩
