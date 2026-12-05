import OMAStatements.S_mo_245134
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.Liouville

/-!
Proof. If `A` is commutative, every element is normal and `r(a) = ‖a‖`, so `C = 1` works.
Conversely, fix `x, y` and let `f(z) = exp(z x) y exp(-z x)`. Conjugation by the unit `exp(z x)`
keeps the spectrum, so `C ‖f z‖ ≤ r(f z) = r(y) ≤ ‖y‖`; `f` is entire and bounded, hence constant
(Liouville), so `exp(z x) y = y exp(z x)` for all `z`. Differentiating `z ↦ exp(z x) y - y exp(z x)`
(identically zero) at `0` gives `x y - y x = 0`.
-/

open NormedSpace

theorem OMA.solution : type_of% @OMA.S_mo_245134.main := by
  intro A _
  constructor
  · rintro ⟨C, hC, hCr⟩ x y
    rcases subsingleton_or_nontrivial A with hA | hA
    · exact Subsingleton.elim _ _
    -- the unit exp (z x)
    have hinv : ∀ z : ℂ, exp (z • x) * exp (-(z • x)) = 1 ∧ exp (-(z • x)) * exp (z • x) = 1 := by
      intro z
      have hr : ∀ w : A, w ∈ Metric.eball (0 : A) (expSeries ℂ A).radius := fun w => by
        rw [expSeries_radius_eq_top]; exact edist_lt_top _ _
      constructor
      · rw [← exp_add_of_commute_of_mem_ball (𝕂 := ℂ) (Commute.neg_right (Commute.refl _))
          (hr _) (hr _), add_neg_cancel, exp_zero]
      · rw [← exp_add_of_commute_of_mem_ball (𝕂 := ℂ) (Commute.neg_left (Commute.refl _))
          (hr _) (hr _), neg_add_cancel, exp_zero]
    let u : ℂ → Aˣ := fun z => ⟨exp (z • x), exp (-(z • x)), (hinv z).1, (hinv z).2⟩
    let f : ℂ → A := fun z => exp (z • x) * y * exp (-(z • x))
    have hfu : ∀ z, f z = (u z : A) * y * ((u z)⁻¹ : Aˣ) := fun z => rfl
    have hdiff : Differentiable ℂ f := by
      intro z
      have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℂ) x z).differentiableAt
      have h2 : DifferentiableAt ℂ (fun w : ℂ => exp (w • (-x))) z :=
        (hasDerivAt_exp_smul_const (𝕂 := ℂ) (-x) z).differentiableAt
      have h3 : (fun w : ℂ => exp (-(w • x))) = fun w : ℂ => exp (w • (-x)) := by
        funext w; rw [smul_neg]
      have hf : f = fun w : ℂ => exp (w • x) * y * exp (w • (-x)) := by
        funext w; simp only [f, smul_neg]
      rw [hf]
      exact (h1.mul_const y).mul h2
    have hbd : Bornology.IsBounded (Set.range f) := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨‖y‖ / C, ?_⟩
      rintro _ ⟨z, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hC, mul_comm]
      have h1 := hCr (f z)
      rw [hfu, spectralRadius, spectrum.units_conjugate, ← spectralRadius] at h1
      have h2 := spectrum.spectralRadius_le_nnnorm (𝕜 := ℂ) y
      have h3 := h1.trans h2
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm] at h3
      rw [← hfu] at h3
      exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).1 h3
    have hconst : ∀ z, f z = y := fun z => by
      rw [hdiff.apply_eq_apply_of_bounded hbd z 0]
      simp [f]
    -- exp (z x) y = y exp (z x)
    have hcomm : ∀ z : ℂ, exp (z • x) * y - y * exp (z • x) = 0 := by
      intro z
      have := hconst z
      have e : exp (z • x) * y = y * exp (z • x) := by
        calc exp (z • x) * y = exp (z • x) * y * (exp (-(z • x)) * exp (z • x)) := by
              rw [(hinv z).2, mul_one]
          _ = f z * exp (z • x) := by simp only [f]; noncomm_ring
          _ = y * exp (z • x) := by rw [this]
      rw [e, sub_self]
    have hd : HasDerivAt (fun z : ℂ => exp (z • x) * y - y * exp (z • x))
        (exp ((0 : ℂ) • x) * x * y - y * (exp ((0 : ℂ) • x) * x)) 0 :=
      ((hasDerivAt_exp_smul_const (𝕂 := ℂ) x 0).mul_const y).sub
        ((hasDerivAt_exp_smul_const (𝕂 := ℂ) x 0).const_mul y)
    have hd0 : HasDerivAt (fun z : ℂ => exp (z • x) * y - y * exp (z • x)) 0 0 := by
      have : (fun z : ℂ => exp (z • x) * y - y * exp (z • x)) = fun _ => 0 := funext hcomm
      rw [this]; exact hasDerivAt_const _ _
    have := hd.unique hd0
    simp only [zero_smul, exp_zero, one_mul] at this
    exact sub_eq_zero.1 this
  · intro hcomm
    refine ⟨1, one_pos, fun a => ?_⟩
    have : IsStarNormal a := ⟨hcomm _ _⟩
    rw [IsStarNormal.spectralRadius_eq_nnnorm, one_mul, ← ENNReal.ofReal_coe_nnreal, coe_nnnorm]
