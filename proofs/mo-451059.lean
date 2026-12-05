import OMAStatements.S_mo_451059
import Mathlib
open Filter MeasureTheory
open scoped Topology

private theorem avgBound {S : Type*} {q g : S → ℝ} {B : ℝ} (hq : ∀ y, 0 ≤ q y) (hs : HasSum q 1) (hg : ∀ y, |g y| ≤ B) : Summable (fun y => q y * g y) ∧ |∑' y, q y*g y| ≤ B := by
  have h := hs.mul_right B
  have hle : ∀ y, ‖q y * g y‖ ≤ q y * B := fun y => by simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq y)] using mul_le_mul_of_nonneg_left (hg y) (hq y)
  have hsm := h.summable.of_norm_bounded hle
  refine ⟨hsm, ?_⟩
  calc |∑' y, q y*g y| ≤ ∑' y, ‖q y*g y‖ := norm_tsum_le_tsum_norm hsm.norm
       _ ≤ ∑' y, q y*B := hsm.norm.tsum_le_tsum hle h.summable
       _ = B := by simp [h.tsum_eq]

private theorem expBounds {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) : |Real.exp (-r*s)| ≤ 1 ∧ |Real.exp (-r*s)-1| ≤ r*s := by
  have h : Real.exp (-r*s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  constructor
  · simpa [abs_of_pos (Real.exp_pos _)] using h
  · rw [abs_of_nonpos (by linarith)]
    linarith [Real.add_one_le_exp (-r*s)]

theorem OMA.solution : type_of% @OMA.S_mo_451059.main := by
  intro S hc hn r M hr q hq hq1 hd f B hf u hu hi hjump
  let a (t : ℝ) (x : S) := ∑' y, q x y*u t y
  let v (x : S) := ∑' y, q x y*f y
  let F (t : ℝ) (x : S) (s : ℝ) := r x * Real.exp (-r x*s) * a (t-s) x
  have hB : 0 ≤ B := (abs_nonneg _).trans (hf (Classical.choice hn))
  have hM : 0 ≤ M := ((hr (Classical.choice hn)).1.le).trans (hr _).2
  have ha t (ht : 0 ≤ t) x := avgBound (hq x) (hq1 x) (hu t ht)
  have hv x := avgBound (hq x) (hq1 x) hf
  have crude t (ht : 0 ≤ t) x : |u t x - f x| ≤ (2*B*M)*t := by
    have ri := (hr x).1.le
    have H := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := t) (f := F t x) (C := r x*B) (by
      intro s hs
      rw [Set.uIoc_of_le ht] at hs
      change |r x * Real.exp (-r x*s) * a (t-s) x| ≤ _
      rw [abs_mul, abs_mul, abs_of_nonneg ri]
      simpa using mul_le_mul (mul_le_mul_of_nonneg_left (expBounds ri hs.1.le).1 ri) (ha (t-s) (by linarith [hs.2]) x).2 (abs_nonneg _) (by positivity))
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht] at H
    rw [hjump t ht x]
    change |Real.exp _ * f x + (∫ s in 0..t, F t x s) - f x| ≤ _
    rw [show Real.exp (-r x*t)*f x + (∫ s in 0..t, F t x s) - f x = (Real.exp (-r x*t)-1)*f x + (∫ s in 0..t, F t x s) by ring]
    calc _ ≤ _ := abs_add_le _ _
         _ ≤ r x*t*B + r x*B*t := add_le_add (by rw [abs_mul]; exact mul_le_mul (expBounds ri ht).2 (hf x) (abs_nonneg _) (by positivity)) H
         _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr (hr x).2) (mul_nonneg ht hB)]
  refine ⟨?_, fun t ht x => by rw [abs_div, abs_of_pos ht]; exact (div_le_iff₀ ht).mpr (crude t ht.le x)⟩
  intro x
  have ad t (ht : 0 ≤ t) : |a t x - v x| ≤ (2*B*M)*t := by
    have h := (avgBound (hq x) (hq1 x) (crude t ht)).2
    simpa [a, v, mul_sub, (ha t ht x).1.tsum_sub (hv x).1] using h
  let C := r x*(2*B*M + r x*B)
  have err t (ht : 0 < t) : |(∫ s in 0..t, F t x s)/t - r x*v x| ≤ C*t := by
    have ri := (hr x).1.le
    have H := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := t) (f := fun s => F t x s - r x*v x) (C := C*t) (by
      intro s hs
      rw [Set.uIoc_of_le ht.le] at hs
      have he := expBounds ri hs.1.le
      change |r x*Real.exp (-r x*s)*a (t-s) x-r x*v x| ≤ _
      rw [show r x*Real.exp (-r x*s)*a (t-s) x-r x*v x = r x*(Real.exp (-r x*s)*(a (t-s) x-v x) + (Real.exp (-r x*s)-1)*v x) by ring, abs_mul, abs_of_nonneg ri]
      calc _ ≤ r x*(|Real.exp (-r x*s)*(a (t-s) x-v x)| + |(Real.exp (-r x*s)-1)*v x|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) ri
           _ ≤ r x*(1*((2*B*M)*(t-s)) + r x*s*B) := by rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul he.1 (ad _ (by linarith [hs.2])) (abs_nonneg _) zero_le_one) (mul_le_mul he.2 (hv x).2 (abs_nonneg _) (mul_nonneg ri hs.1.le))) ri
           _ ≤ _ := by dsimp [C]; nlinarith [mul_nonneg (mul_nonneg ri (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hB) hM)) hs.1.le, mul_nonneg (mul_nonneg (mul_nonneg ri ri) hB) (sub_nonneg.mpr hs.2)])
    rw [Real.norm_eq_abs] at H
    rw [intervalIntegral.integral_sub (hi t ht.le x) intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, abs_of_pos ht, smul_eq_mul] at H
    rw [div_sub' ht.ne', abs_div, abs_of_pos ht]
    exact (div_le_iff₀ ht).mpr H
  have limI : Tendsto (fun t => (∫ s in 0..t, F t x s)/t) (𝓝[>] 0) (𝓝 (r x*v x)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    · filter_upwards [self_mem_nhdsWithin] with t ht using err t ht
    · simpa using (tendsto_const_nhds (x := C)).mul (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0))
  have d := (((hasDerivAt_id (0:ℝ)).const_mul (-r x)).exp).tendsto_slope_zero_right
  have D : Tendsto (fun t : ℝ => (Real.exp (-r x*t)-1)/t) (𝓝[>] 0) (𝓝 (-r x)) := by simpa [smul_eq_mul, div_eq_inv_mul] using d
  have eqv : (∑' y, q x y*(f y-f x)) = v x - f x := by simp [mul_sub, (hv x).1.tsum_sub ((hq1 x).mul_right (f x)).summable, ((hq1 x).mul_right (f x)).tsum_eq, v]
  rw [eqv]
  convert ((D.mul_const (f x)).add limI).congr' ?_ using 1 <;> try ring_nf
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [hjump t (le_of_lt ht) x]
  dsimp [F, a]
  field_simp
  ring
