import OMAStatements.S_mo_414813

namespace OMA.X_mo_414813

open MeasureTheory OMA.S_mo_414813
open scoped InnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

lemma polarization (r s : Lp ℝ 2 μ) :
    polarized μ r s = ⟪r - Lp.const 2 μ (1:ℝ),s - Lp.const 2 μ (1:ℝ)⟫_ℝ := by
  let u := Lp.const 2 μ (1:ℝ)
  have h : (1/2:ℝ) • (r+s) - u = (1/2:ℝ) • ((r-u)+(s-u)) := by module
  unfold polarized pearson
  change 2 * ‖(1/2:ℝ) • (r+s) - u‖^2 - (‖r-u‖^2+‖s-u‖^2)/2 = _
  rw [h,norm_smul,mul_pow,norm_add_sq_real] <;> norm_num [Real.norm_eq_abs,mul_pow,norm_add_sq_real,u] <;> ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma linear_deriv (A : E →L[ℝ] ℝ) {f : ℝ → E} {t : ℝ} {k : ℕ}
    (hf : ContDiffAt ℝ k f t) : iteratedDeriv k (fun x => A (f x)) t = A (iteratedDeriv k f t) := by
  change iteratedDeriv k (A ∘ f) t = _
  rw [iteratedDeriv_eq_iteratedFDeriv,A.iteratedFDeriv_comp_left hf le_rfl]
  rfl

lemma centered {f : ℝ → E} {t : ℝ} {k : ℕ} (hk : 0 < k) (v : E) :
    iteratedDeriv k (fun x => f x-v) t = iteratedDeriv k f t := by
  simpa only [sub_eq_add_neg,add_comm] using
    (iteratedDeriv_const_add (f := f) (x := t) hk (-v))

end OMA.X_mo_414813

open MeasureTheory OMA.X_mo_414813
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_414813.main := by
  intro Ω _ μ _ r θ K _ _ hr i j hi hiK hj hjK
  let u := Lp.const 2 μ (1:ℝ)
  let f := fun a => r a - u
  have hf : ContDiffAt ℝ K f θ := hr.sub contDiffAt_const
  have hj' : ∀ a, iteratedDeriv j (fun b => OMA.S_mo_414813.polarized μ (r a) (r b)) θ =
      ⟪f a, iteratedDeriv j r θ⟫_ℝ := by
    intro a
    simp_rw [polarization]
    change iteratedDeriv j (fun b => innerSL ℝ (f a) (f b)) θ = _
    rw [linear_deriv _ (hf.of_le (by exact_mod_cast hjK)),show iteratedDeriv j f θ = _ from centered hj u]
    rfl
  simp_rw [hj']
  have h : ∀ a, ⟪f a,iteratedDeriv j r θ⟫_ℝ = innerSL ℝ (iteratedDeriv j r θ) (f a) :=
    fun _ => real_inner_comm _ _
  simp_rw [h]
  rw [linear_deriv _ (hf.of_le (by exact_mod_cast hiK)),show iteratedDeriv i f θ = _ from centered hi u,
    innerSL_apply_apply,real_inner_comm,L2.inner_def]
  simp [Real.inner_apply,mul_comm]

