import OMAStatements.S_mo_253341
import Mathlib

namespace OMA.P_mo_253341

open MeasureTheory OMA.S_mo_253341

noncomputable def one : Lp ℂ ⊤ μ := (memLp_top_const (1 : ℂ)).toLp _

lemma smul_one (a : Lp ℂ ⊤ μ) : (a • one : Lp ℂ ⊤ μ) = a := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := ⊤) a one, MemLp.coeFn_toLp (memLp_top_const (1 : ℂ) (μ := μ))]
    with x h1 h2
  rw [h1, Pi.smul_apply', one, h2]
  simp

lemma one_ne_zero : one ≠ 0 := by
  intro h
  have h1 : ((one : Lp ℂ ⊤ μ) : ℝ → ℂ) =ᵐ[μ] (0 : Lp ℂ ⊤ μ) := by rw [h]
  have h2 := MemLp.coeFn_toLp (memLp_top_const (1 : ℂ) (μ := μ))
  have h3 := Lp.coeFn_zero ℂ ⊤ μ
  have h4 : (fun _ : ℝ => (1 : ℂ)) =ᵐ[μ] (0 : ℝ → ℂ) := h2.symm.trans (h1.trans h3)
  have h5 : μ Set.univ = 0 := by
    rw [Filter.EventuallyEq, ae_iff] at h4
    simp at h4
  simp [μ] at h5

lemma decomp (φ : (Lp ℂ ⊤ μ × Lp ℂ ⊤ μ) →+ Lp ℂ 2 μ)
    (hφ : ∀ (a : Lp ℂ ⊤ μ) (x : Lp ℂ ⊤ μ × Lp ℂ ⊤ μ),
        φ ((a • x.1 : Lp ℂ ⊤ μ), (a • x.2 : Lp ℂ ⊤ μ)) = (a • φ x : Lp ℂ 2 μ))
    (a b : Lp ℂ ⊤ μ) :
    φ (a, b) = (a • φ (one, 0) : Lp ℂ 2 μ) + (b • φ (0, one) : Lp ℂ 2 μ) := by
  have e : (a, b) = (a, 0) + (0, b) := by simp
  rw [e, map_add, ← hφ a (one, 0), ← hφ b (0, one)]
  simp only [smul_one, Lp.smul_zero]

/-- The weight function `g / (|f| + |g|)`. -/
noncomputable def wt (f g : ℝ → ℂ) (x : ℝ) : ℂ := g x * (((‖f x‖ + ‖g x‖)⁻¹ : ℝ) : ℂ)

lemma wt_memLp (f g : Lp ℂ 2 μ) : MemLp (wt f g) ⊤ μ := by
  refine memLp_top_of_bound ?_ 1 ?_
  · unfold wt
    refine (Lp.aestronglyMeasurable g).mul ?_
    refine (Complex.continuous_ofReal.comp_aestronglyMeasurable ?_)
    refine AEMeasurable.aestronglyMeasurable ?_
    refine AEMeasurable.inv ?_
    exact ((Lp.aestronglyMeasurable f).norm.aemeasurable).add
      ((Lp.aestronglyMeasurable g).norm.aemeasurable)
  · refine Filter.Eventually.of_forall (fun x => ?_)
    unfold wt
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (by positivity)]
    rcases eq_or_lt_of_le (by positivity : (0:ℝ) ≤ ‖f x‖ + ‖g x‖) with h | h
    · rw [← h]; simp
    · rw [← div_eq_mul_inv, div_le_one h]
      linarith [norm_nonneg (f x)]

end OMA.P_mo_253341

open MeasureTheory OMA.S_mo_253341 OMA.P_mo_253341 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_253341.main) := by
  rintro ⟨φ, hφ, hinj⟩
  set f := φ (one, 0) with hf
  set g := φ (0, one) with hg
  set A : Lp ℂ ⊤ μ := (wt_memLp f g).toLp _ with hA
  set B : Lp ℂ ⊤ μ := -(wt_memLp g f).toLp _ with hB
  have hAB : φ (A, B) = φ 0 := by
    rw [decomp φ hφ, map_zero]
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (A • f : Lp ℂ 2 μ) (B • g : Lp ℂ 2 μ),
      Lp.coeFn_lpSMul (r := 2) A f, Lp.coeFn_lpSMul (r := 2) B g,
      MemLp.coeFn_toLp (wt_memLp f g), Lp.coeFn_neg ((wt_memLp g f).toLp _),
      MemLp.coeFn_toLp (wt_memLp g f), Lp.coeFn_zero ℂ 2 μ] with x h1 h2 h3 h4 h5 h6 h7
    rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply', Pi.smul_apply', h4, h5, Pi.neg_apply, h6, h7]
    simp only [wt, smul_eq_mul, Pi.zero_apply]
    rw [add_comm ‖g x‖ ‖f x‖]
    ring
  have hA0 : A = 0 := (Prod.ext_iff.mp (hinj hAB)).1
  have hg0 : g = 0 := by
    apply Lp.ext
    have hA' : (A : ℝ → ℂ) =ᵐ[μ] (0 : Lp ℂ ⊤ μ) := by rw [hA0]
    filter_upwards [hA', MemLp.coeFn_toLp (wt_memLp f g), Lp.coeFn_zero ℂ ⊤ μ,
      Lp.coeFn_zero ℂ 2 μ] with x h1 h2 h3 h4
    rw [h4]
    rw [h2, h3] at h1
    simp only [wt, Pi.zero_apply, mul_eq_zero, Complex.ofReal_eq_zero, inv_eq_zero] at h1
    rcases h1 with h1 | h1
    · exact h1
    · have : ‖g x‖ = 0 := by linarith [norm_nonneg (f x), norm_nonneg (g x)]
      simpa using this
  have h01 : φ (0, one) = φ 0 := by rw [← hg, hg0, map_zero]
  have := (Prod.ext_iff.mp (hinj h01)).2
  exact one_ne_zero (by simpa using this)

