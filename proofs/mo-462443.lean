import OMAStatements.S_mo_462443
import Mathlib
open OMA.S_mo_462443
private noncomputable def B (a r : ℝ) (n : ℕ) := b a n * r^(2*n)
private noncomputable def C (a r : ℝ) (n : ℕ) := c a n * r^(2*n)
private theorem bs (a r : ℝ) : HasSum (B a r) (J₀ (a*r)) := by
  have he (n : ℕ) : B a r n = b (a*r) n := by unfold B b; rw [pow_mul]; ring
  rw [show B a r = b (a*r) from funext he]
  apply Summable.hasSum
  apply Summable.of_norm_bounded (Real.summable_pow_div_factorial |-(a*r)^2/4|)
  intro n
  simp only [b, Real.norm_eq_abs, abs_div, abs_pow]
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n.factorial : ℝ))]
  have h : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h' : (n.factorial : ℝ) ≤ (n.factorial : ℝ)^2 := by nlinarith
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) h'
private theorem cs (a r : ℝ) : HasSum (C a r) (Real.cos (a*r)) := by
  convert Real.hasSum_cos (a*r) using 1
  funext n; unfold C c; rw [mul_pow]; ring
private theorem factor (a β k r : ℝ) (i : I) : A a β k i * r^(d i) = B a r i.1.1 * B β r i.1.2 * C k r i.2 := by unfold A d B C; simp only [pow_add]; ring
private theorem prodS {ι κ : Type} {f : ι → ℝ} {g : κ → ℝ} (hf : Summable f) (hg : Summable g) : Summable (fun i : ι × κ => f i.1 * g i.2) := by
  apply Summable.of_norm_bounded (hf.norm.mul_of_nonneg hg.norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
  intro i; simp
private theorem series (a β k r : ℝ) : HasSum (fun i : I => A a β k i * r^(d i)) (J₀ (a*r) * J₀ (β*r) * Real.cos (k*r)) := by
  simp_rw [factor]
  have h := (bs a r).mul (bs β r) (prodS (bs a r).summable (bs β r).summable)
  exact h.mul (cs k r) (prodS h.summable (cs k r).summable)
theorem OMA.solution : type_of% @OMA.S_mo_462443.main := by
  intro a β k x
  let R := |x|+1
  have hr : 0 < R := by dsimp [R]; positivity
  rw [← (series a β k x).tsum_eq]
  apply hasDerivAt_tsum_of_isPreconnected (u := fun i => ‖A a β k i * R^(d i)‖) (g' := fun i y => A a β k i * y^(d i)) (t := Set.Ioo (-R) R) (y₀ := 0) (series a β k R).summable.norm isOpen_Ioo isPreconnected_Ioo
  · intro i y _
    have hh := (((hasDerivAt_pow (d i + 1) y).const_mul (A a β k i)).div_const ((d i : ℝ)+1))
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] at hh
    have h : A a β k i * (((d i:ℝ)+1)*y^(d i)) / ((d i:ℝ)+1) = A a β k i * y^(d i) := by field_simp [show (d i:ℝ)+1 ≠ 0 by positivity]
    rw [h] at hh
    exact hh
  · intro i y hy
    simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨hy.1.le,hy.2.le⟩) _) (abs_nonneg _)
  · exact ⟨by linarith,hr⟩
  · simp
  · dsimp [R]; exact ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
