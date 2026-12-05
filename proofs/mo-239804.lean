import OMAStatements.S_mo_239804
import Mathlib

/-!
Disproof of the statement for MathOverflow 239804.

Idea. Let mu be a finite Reinhardt measure on the unit sphere of C^m with kernel elements k w.
1. The monomials are orthogonal in L^2(mu) (rotate one coordinate by exp(i pi / n)), and none of
   them is zero in L^2(mu) (reproducing property at a point with nonzero coordinates).
2. Parseval for k w, which lies in the closure of the polynomials: the normalized monomials are
   extended to a Hilbert basis, and the other basis vectors are orthogonal to k w. Hence
   K(w,w) is the sum over alpha of |w^alpha|^2 / ||z^alpha||^2; on the coordinate disc
   w = s e_i this is Phi(|s|^2) with Phi(t) = sum_n c_n t^n, c_n = 1 / ||z_i^n||^2.
3. Phi is analytic at 0 with Phi'(0) = c_1, and for G(s) = Phi(|s|^2) the Wirtinger derivative
   built from line derivatives is d dbar G (0) = Phi'(0) (`wirtinger_radial`); all derivatives
   that occur exist, no junk value of `deriv` is used.
4. So ||z_i||^2 = 1 for every i and ||1||^2 = 1, while the |z_i|^2 add up to 1 on the sphere:
   m = 1, against m >= 2.
-/

namespace Aux239804

open Complex

/-- One-variable computation: if `G s = Φ(|s|^2)` near `0` with `Φ` analytic at `0`, then the
Wirtinger derivative `∂ ∂̄ G (0)` built from line derivatives is `Φ'(0)`. -/
lemma wirtinger_radial (G : ℂ → ℂ) (Φ : ℝ → ℝ) (hΦ : AnalyticAt ℝ Φ 0)
    (hG : ∀ s : ℂ, ‖s‖ < 1 → G s = ((Φ (‖s‖ ^ 2) : ℝ) : ℂ)) (A : ℂ → ℂ)
    (hA : ∀ s : ℂ, A s = (deriv (fun t : ℝ => G (s + t)) 0 +
      I * deriv (fun t : ℝ => G (s + t * I)) 0) / 2) :
    (deriv (fun t : ℝ => A (t : ℂ)) 0 - I * deriv (fun t : ℝ => A (t * I)) 0) / 2
      = ((deriv Φ 0 : ℝ) : ℂ) := by
  -- differentiability of Φ near 0
  obtain ⟨δ, hδ, hdiff⟩ : ∃ δ > 0, ∀ u : ℝ, |u| < δ → DifferentiableAt ℝ Φ u := by
    have h1 := hΦ.eventually_analyticAt
    rw [Metric.eventually_nhds_iff] at h1
    obtain ⟨δ, hδ, h⟩ := h1
    exact ⟨δ, hδ, fun u hu => (h (by simpa [Real.dist_eq] using hu)).differentiableAt⟩
  have hΦ' : DifferentiableAt ℝ (deriv Φ) 0 := hΦ.deriv.differentiableAt
  -- Step 1: formula for A near 0
  have hA1 : ∀ s : ℂ, ‖s‖ < 1 → ‖s‖ ^ 2 < δ → A s = s * ((deriv Φ (‖s‖ ^ 2) : ℝ) : ℂ) := by
    intro s hs1 hs2
    have hd : HasDerivAt Φ (deriv Φ (‖s‖ ^ 2)) (‖s‖ ^ 2) :=
      (hdiff _ (by rw [abs_of_nonneg (by positivity)]; exact hs2)).hasDerivAt
    have hsq : ‖s‖ ^ 2 = s.re ^ 2 + s.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    -- x direction
    have e1 : deriv (fun t : ℝ => G (s + t)) 0 = ((deriv Φ (‖s‖ ^ 2) * (2 * s.re) : ℝ) : ℂ) := by
      have hev : (fun t : ℝ => G (s + t)) =ᶠ[nhds 0]
          fun t : ℝ => ((Φ ((s.re + t) ^ 2 + s.im ^ 2) : ℝ) : ℂ) := by
        have hc : ContinuousAt (fun t : ℝ => ‖s + (t : ℂ)‖) 0 := by fun_prop
        have : ∀ᶠ t : ℝ in nhds 0, ‖s + (t : ℂ)‖ < 1 :=
          hc.eventually_lt continuousAt_const (by simpa using hs1)
        filter_upwards [this] with t ht
        rw [hG _ ht, Complex.sq_norm, Complex.normSq_apply]
        congr 2
        simp; ring
      rw [hev.deriv_eq]
      have h2 : HasDerivAt (fun t : ℝ => (s.re + t) ^ 2 + s.im ^ 2) (2 * s.re) 0 := by
        have := (((hasDerivAt_id (0 : ℝ)).const_add s.re).pow 2).add_const (s.im ^ 2)
        simpa using this
      have h3 : HasDerivAt (fun t : ℝ => Φ ((s.re + t) ^ 2 + s.im ^ 2))
          (deriv Φ (‖s‖ ^ 2) * (2 * s.re)) 0 := by
        have hd' : HasDerivAt Φ (deriv Φ (‖s‖ ^ 2)) ((s.re + 0) ^ 2 + s.im ^ 2) := by
          simpa [hsq] using hd
        exact hd'.comp 0 h2
      exact h3.ofReal_comp.deriv
    -- y direction
    have e2 : deriv (fun t : ℝ => G (s + t * I)) 0
        = ((deriv Φ (‖s‖ ^ 2) * (2 * s.im) : ℝ) : ℂ) := by
      have hev : (fun t : ℝ => G (s + t * I)) =ᶠ[nhds 0]
          fun t : ℝ => ((Φ (s.re ^ 2 + (s.im + t) ^ 2) : ℝ) : ℂ) := by
        have hc : ContinuousAt (fun t : ℝ => ‖s + (t : ℂ) * I‖) 0 := by fun_prop
        have : ∀ᶠ t : ℝ in nhds 0, ‖s + (t : ℂ) * I‖ < 1 :=
          hc.eventually_lt continuousAt_const (by simpa using hs1)
        filter_upwards [this] with t ht
        rw [hG _ ht, Complex.sq_norm, Complex.normSq_apply]
        congr 2
        simp; ring
      rw [hev.deriv_eq]
      have h2 : HasDerivAt (fun t : ℝ => s.re ^ 2 + (s.im + t) ^ 2) (2 * s.im) 0 := by
        have := (((hasDerivAt_id (0 : ℝ)).const_add s.im).pow 2).const_add (s.re ^ 2)
        simpa using this
      have h3 : HasDerivAt (fun t : ℝ => Φ (s.re ^ 2 + (s.im + t) ^ 2))
          (deriv Φ (‖s‖ ^ 2) * (2 * s.im)) 0 := by
        have hd' : HasDerivAt Φ (deriv Φ (‖s‖ ^ 2)) (s.re ^ 2 + (s.im + 0) ^ 2) := by
          simpa [hsq] using hd
        exact hd'.comp 0 h2
      exact h3.ofReal_comp.deriv
    rw [hA, e1, e2]
    calc _ = ((s.re : ℂ) + s.im * I) * ((deriv Φ (‖s‖ ^ 2) : ℝ) : ℂ) := by push_cast; ring
      _ = _ := by rw [Complex.re_add_im]
  -- Step 2: outer derivatives
  have hsmall : ∀ᶠ t : ℝ in nhds 0, |t| < 1 ∧ t ^ 2 < δ := by
    have hc1 : ContinuousAt (fun t : ℝ => |t|) 0 := by fun_prop
    have hc2 : ContinuousAt (fun t : ℝ => t ^ 2) 0 := by fun_prop
    exact (hc1.eventually_lt continuousAt_const (by simp)).and
      (hc2.eventually_lt continuousAt_const (by simpa using hδ))
  have hbase : HasDerivAt (fun t : ℝ => t * deriv Φ (t ^ 2)) (deriv Φ 0) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by
      simpa using hasDerivAt_pow 2 (0 : ℝ)
    have h0 : HasDerivAt (deriv Φ) (deriv (deriv Φ) 0) ((fun t : ℝ => t ^ 2) 0) := by
      simpa using hΦ'.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => deriv Φ (t ^ 2)) (deriv (deriv Φ) 0 * 0) 0 :=
      HasDerivAt.comp (h₂ := deriv Φ) (h := fun t : ℝ => t ^ 2) (0 : ℝ) h0 h1
    have h3 : HasDerivAt (fun t : ℝ => t * deriv Φ (t ^ 2))
        (1 * deriv Φ ((0 : ℝ) ^ 2) + 0 * (deriv (deriv Φ) 0 * 0)) 0 :=
      (hasDerivAt_id' (0 : ℝ)).mul h2
    simpa using h3
  have f1 : deriv (fun t : ℝ => A (t : ℂ)) 0 = ((deriv Φ 0 : ℝ) : ℂ) := by
    have hev : (fun t : ℝ => A (t : ℂ)) =ᶠ[nhds 0]
        fun t : ℝ => ((t * deriv Φ (t ^ 2) : ℝ) : ℂ) := by
      filter_upwards [hsmall] with t ht
      rw [hA1 (t : ℂ) (by simpa using ht.1) (by simpa using ht.2)]
      simp
    rw [hev.deriv_eq]
    exact hbase.ofReal_comp.deriv
  have f2 : deriv (fun t : ℝ => A (t * I)) 0 = I * ((deriv Φ 0 : ℝ) : ℂ) := by
    have hev : (fun t : ℝ => A (t * I)) =ᶠ[nhds 0]
        fun t : ℝ => I * ((t * deriv Φ (t ^ 2) : ℝ) : ℂ) := by
      filter_upwards [hsmall] with t ht
      rw [hA1 ((t : ℂ) * I) (by simpa using ht.1) (by simpa using ht.2)]
      simp; ring
    rw [hev.deriv_eq]
    exact (hbase.ofReal_comp.const_mul I).deriv
  rw [f1, f2]
  have : I * (I * ((deriv Φ 0 : ℝ) : ℂ)) = -((deriv Φ 0 : ℝ) : ℂ) := by
    rw [← mul_assoc, I_mul_I]; ring
  rw [this]; ring

end Aux239804

namespace Aux239804

open MeasureTheory OMA.S_mo_239804 Complex

variable {m : ℕ} {μ : Measure (E m)}

lemma polyFun_continuous (p : MvPolynomial (Fin m) ℂ) : Continuous (polyFun p) := by
  unfold polyFun
  exact (MvPolynomial.continuous_eval p).comp (by fun_prop)

lemma polyFun_monomial (α : Fin m →₀ ℕ) (z : E m) :
    polyFun (MvPolynomial.monomial α 1) z = ∏ i, z i ^ α i := by
  simp [polyFun, MvPolynomial.eval_monomial, Finsupp.prod_fintype]

lemma ae_sphere (hS : μ (Metric.sphere (0 : E m) 1)ᶜ = 0) : ∀ᵐ z ∂μ, ‖z‖ = 1 := by
  rw [ae_iff]
  convert hS using 2
  ext z; simp

lemma memLp_poly [IsFiniteMeasure μ] (hS : ∀ᵐ z ∂μ, ‖z‖ = 1) (p : MvPolynomial (Fin m) ℂ) :
    MemLp (polyFun p) 2 μ := by
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : E m) 1).exists_bound_of_continuousOn
    (polyFun_continuous p).continuousOn
  refine MemLp.of_bound (polyFun_continuous p).aestronglyMeasurable C ?_
  filter_upwards [hS] with z hz
  exact hC z (by simpa using hz)

/-- The class of a polynomial in `L²(μ)`. -/
noncomputable def eP [IsFiniteMeasure μ] (hS : ∀ᵐ z ∂μ, ‖z‖ = 1) (p : MvPolynomial (Fin m) ℂ) :
    Lp ℂ 2 μ :=
  (memLp_poly hS p).toLp (polyFun p)

lemma eP_coe [IsFiniteMeasure μ] (hS : ∀ᵐ z ∂μ, ‖z‖ = 1) (p : MvPolynomial (Fin m) ℂ) :
    ⇑(eP hS p) =ᵐ[μ] polyFun p :=
  MemLp.coeFn_toLp _

lemma eP_add [IsFiniteMeasure μ] (hS : ∀ᵐ z ∂μ, ‖z‖ = 1) (p q : MvPolynomial (Fin m) ℂ) :
    eP hS (p + q) = eP hS p + eP hS q := by
  rw [eP, eP, eP, ← MemLp.toLp_add]
  exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun z => by simp [polyFun])

lemma eP_smul [IsFiniteMeasure μ] (hS : ∀ᵐ z ∂μ, ‖z‖ = 1) (c : ℂ) (p : MvPolynomial (Fin m) ℂ) :
    eP hS (c • p) = c • eP hS p := by
  rw [eP, eP, ← MemLp.toLp_const_smul]
  exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun z => by
    simp [polyFun, MvPolynomial.smul_eval])

lemma eP_eq_of_ae [IsFiniteMeasure μ] (hS : ∀ᵐ z ∂μ, ‖z‖ = 1) (f : Lp ℂ 2 μ)
    {p : MvPolynomial (Fin m) ℂ} (h : ⇑f =ᵐ[μ] polyFun p) : f = eP hS p :=
  Lp.ext (h.trans (eP_coe hS p).symm)

lemma inner_eP_zero [IsFiniteMeasure μ] (hS : ∀ᵐ z ∂μ, ‖z‖ = 1) (u : Lp ℂ 2 μ)
    (h : ∀ α, inner ℂ u (eP hS (MvPolynomial.monomial α 1)) = 0) (p : MvPolynomial (Fin m) ℂ) :
    inner ℂ u (eP hS p) = 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial d a =>
    rw [show MvPolynomial.monomial d a = a • MvPolynomial.monomial d (1 : ℂ) by
      simp [MvPolynomial.smul_monomial], eP_smul, inner_smul_right, h, mul_zero]
  | add p q hp hq => rw [eP_add, inner_add_right, hp, hq, add_zero]

lemma inner_eP [IsFiniteMeasure μ] (hS : ∀ᵐ z ∂μ, ‖z‖ = 1) (p q : MvPolynomial (Fin m) ℂ) :
    inner ℂ (eP hS p) (eP hS q) = ∫ z, (starRingEnd ℂ) (polyFun p z) * polyFun q z ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [eP_coe hS p, eP_coe hS q] with z h1 h2
  rw [h1, h2]
  simp [mul_comm]

lemma norm_sq_eP [IsFiniteMeasure μ] (hS : ∀ᵐ z ∂μ, ‖z‖ = 1) (p : MvPolynomial (Fin m) ℂ) :
    ‖eP hS p‖ ^ 2 = ∫ z, ‖polyFun p z‖ ^ 2 ∂μ := by
  have h1 : ((‖eP hS p‖ ^ 2 : ℝ) : ℂ) = inner ℂ (eP hS p) (eP hS p) := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  rw [inner_eP] at h1
  have h2 : ∫ z, (starRingEnd ℂ) (polyFun p z) * polyFun p z ∂μ
      = ((∫ z, ‖polyFun p z‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [show (((∫ z, ‖polyFun p z‖ ^ 2 ∂μ : ℝ)) : ℂ) = ∫ z, ((‖polyFun p z‖ ^ 2 : ℝ) : ℂ) ∂μ from
      integral_ofReal.symm]
    congr 1
    funext z
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h2] at h1
  exact_mod_cast h1

lemma orth [IsFiniteMeasure μ] (hS : ∀ᵐ z ∂μ, ‖z‖ = 1) (hR : IsReinhardt μ)
    {α β : Fin m →₀ ℕ} (h : α ≠ β) :
    inner ℂ (eP hS (MvPolynomial.monomial α 1)) (eP hS (MvPolynomial.monomial β 1)) = 0 := by
  rw [inner_eP]
  obtain ⟨i, hi⟩ : ∃ i, α i ≠ β i := by
    by_contra hc
    push Not at hc
    exact h (Finsupp.ext hc)
  set t : ℝ := Real.pi / ((β i : ℝ) - α i) with ht_def
  set ω : ℂ := exp (t * I) with hω_def
  set θ : Fin m → ℂ := fun j => if j = i then ω else 1 with hθ_def
  have hθ : ∀ j, ‖θ j‖ = 1 := by
    intro j
    simp only [θ]
    split_ifs
    · exact Complex.norm_exp_ofReal_mul_I t
    · simp
  set rot : E m → E m := fun z => WithLp.toLp 2 (fun j => θ j * z j) with hrot_def
  have hrot : Continuous rot := by fun_prop
  set F : E m → ℂ := fun z => (starRingEnd ℂ) (polyFun (MvPolynomial.monomial α 1) z) *
    polyFun (MvPolynomial.monomial β 1) z with hF_def
  have hF : Continuous F :=
    (Complex.continuous_conj.comp (polyFun_continuous _)).mul (polyFun_continuous _)
  have hω : (starRingEnd ℂ) (ω ^ α i) * ω ^ β i = -1 := by
    simp only [ω]
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_conj, ← Complex.exp_add,
      ← Complex.exp_pi_mul_I]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast]
    have hne : ((β i : ℝ) - α i) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hi.symm)
    have ht : ((β i : ℂ) - α i) * (t : ℂ) = Real.pi := by
      rw [ht_def]; push_cast
      have hne' : ((β i : ℂ) - α i) ≠ 0 := by exact_mod_cast hne
      field_simp
    linear_combination I * ht
  have hprod : ∀ (γ : Fin m →₀ ℕ) (z : E m),
      polyFun (MvPolynomial.monomial γ 1) (rot z)
        = ω ^ γ i * polyFun (MvPolynomial.monomial γ 1) z := by
    intro γ z
    rw [polyFun_monomial, polyFun_monomial]
    simp only [rot, mul_pow, Finset.prod_mul_distrib]
    congr 1
    simp [θ, ite_pow]
  have key : ∀ z, F (rot z) = -F z := by
    intro z
    simp only [F]
    rw [hprod, hprod, map_mul]
    linear_combination ((starRingEnd ℂ) (polyFun (MvPolynomial.monomial α 1) z) *
      polyFun (MvPolynomial.monomial β 1) z) * hω
  have h1 : ∫ z, F z ∂μ = ∫ z, F (rot z) ∂μ := by
    conv_lhs => rw [← hR θ hθ]
    exact integral_map hrot.measurable.aemeasurable hF.aestronglyMeasurable
  have h2 : ∫ z, F z ∂μ = -∫ z, F z ∂μ := by
    conv_lhs => rw [h1]
    simp_rw [key]
    exact integral_neg _
  exact self_eq_neg.mp h2

lemma exists_pt : ∃ w : E m, w ∈ Metric.ball (0 : E m) 1 ∧ ∀ i, w i ≠ 0 := by
  set u : E m := WithLp.toLp 2 (fun _ => (1 : ℂ)) with hu
  have hn := norm_nonneg u
  refine ⟨(((1 / (2 * (‖u‖ + 1)) : ℝ)) : ℂ) • u, ?_, ?_⟩
  · rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    linarith
  · intro i
    simp [hu]
    intro h
    have h2 : ‖u‖ + 1 = 0 := by exact_mod_cast h
    linarith

lemma repro [IsFiniteMeasure μ] (hS : ∀ᵐ z ∂μ, ‖z‖ = 1) {k : E m → Lp ℂ 2 μ}
    (hk : ∀ w ∈ Metric.ball (0 : E m) 1, k w ∈ H2 μ ∧
      ∀ (p : MvPolynomial (Fin m) ℂ) (f : Lp ℂ 2 μ), ⇑f =ᵐ[μ] polyFun p →
        inner ℂ (k w) f = polyFun p w)
    {w : E m} (hw : w ∈ Metric.ball (0 : E m) 1) (p : MvPolynomial (Fin m) ℂ) :
    inner ℂ (k w) (eP hS p) = polyFun p w :=
  (hk w hw).2 p _ (eP_coe hS p)

lemma eP_ne_zero [IsFiniteMeasure μ] (hS : ∀ᵐ z ∂μ, ‖z‖ = 1) {k : E m → Lp ℂ 2 μ}
    (hk : ∀ w ∈ Metric.ball (0 : E m) 1, k w ∈ H2 μ ∧
      ∀ (p : MvPolynomial (Fin m) ℂ) (f : Lp ℂ 2 μ), ⇑f =ᵐ[μ] polyFun p →
        inner ℂ (k w) f = polyFun p w) (α : Fin m →₀ ℕ) :
    eP hS (MvPolynomial.monomial α 1) ≠ 0 := by
  intro h0
  obtain ⟨w, hw, hwi⟩ := exists_pt (m := m)
  have h1 := repro hS hk hw (MvPolynomial.monomial α 1)
  rw [h0, inner_zero_right, polyFun_monomial] at h1
  exact (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hwi i)) h1.symm

/-- Parseval for the element `k w` of the closure of the polynomials. -/
lemma parseval [IsFiniteMeasure μ] (hS : ∀ᵐ z ∂μ, ‖z‖ = 1) (hR : IsReinhardt μ)
    {k : E m → Lp ℂ 2 μ}
    (hk : ∀ w ∈ Metric.ball (0 : E m) 1, k w ∈ H2 μ ∧
      ∀ (p : MvPolynomial (Fin m) ℂ) (f : Lp ℂ 2 μ), ⇑f =ᵐ[μ] polyFun p →
        inner ℂ (k w) f = polyFun p w)
    {w : E m} (hw : w ∈ Metric.ball (0 : E m) 1) :
    HasSum (fun α : Fin m →₀ ℕ =>
      ((‖polyFun (MvPolynomial.monomial α 1) w‖ ^ 2 /
        ‖eP hS (MvPolynomial.monomial α 1)‖ ^ 2 : ℝ) : ℂ)) (inner ℂ (k w) (k w)) := by
  set e : (Fin m →₀ ℕ) → Lp ℂ 2 μ := fun α => eP hS (MvPolynomial.monomial α 1) with he
  have hne : ∀ α, e α ≠ 0 := fun α => eP_ne_zero hS hk α
  have hnn : ∀ α, ‖e α‖ ≠ 0 := fun α => norm_ne_zero_iff.mpr (hne α)
  set v : (Fin m →₀ ℕ) → Lp ℂ 2 μ := fun α => ((‖e α‖⁻¹ : ℝ) : ℂ) • e α with hv_def
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro α β
    simp only [v, inner_smul_left, inner_smul_right]
    split_ifs with h
    · subst h
      rw [inner_self_eq_norm_sq_to_K]
      have := hnn α
      simp only [Complex.conj_ofReal, Complex.coe_algebraMap]
      push_cast
      have h' : (‖e α‖ : ℂ) ≠ 0 := by exact_mod_cast this
      field_simp
    · rw [he]
      simp only
      rw [orth hS hR h]; simp
  obtain ⟨W, b, hsub, hb⟩ := hv.toSubtypeRange.exists_hilbertBasis_extension
  have hbv : ∀ i : W, b i = (i : Lp ℂ 2 μ) := fun i => congrFun hb i
  let g : (Fin m →₀ ℕ) → W := fun α => ⟨v α, hsub (Set.mem_range_self α)⟩
  have hg : Function.Injective g := fun α β h =>
    hv.linearIndependent.injective (congrArg Subtype.val h)
  have hzero : ∀ i ∉ Set.range g, inner ℂ (k w) (b i) * inner ℂ (b i) (k w) = 0 := by
    intro i hi
    have h1 : ∀ α, inner ℂ (b i) (e α) = 0 := by
      intro α
      have hne' : i ≠ g α := fun h => hi ⟨α, h.symm⟩
      have h2 : inner ℂ (b i) (b (g α)) = 0 := b.orthonormal.2 hne'
      rw [hbv (g α)] at h2
      simp only [g, v, inner_smul_right] at h2
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exfalso
        have : (‖e α‖⁻¹ : ℝ) = 0 := by exact_mod_cast h3
        exact hnn α (inv_eq_zero.mp this)
      · exact h3
    have h3 : inner ℂ (b i) (k w) = 0 := by
      have hcl : H2 μ ⊆ {y | inner ℂ (b i) y = 0} := by
        apply closure_minimal
        · rintro f ⟨p, hp⟩
          show inner ℂ (b i) f = 0
          rw [eP_eq_of_ae hS f hp]
          exact inner_eP_zero hS _ h1 p
        · exact isClosed_eq (continuous_const.inner continuous_id) continuous_const
      exact hcl (hk w hw).1
    rw [h3, mul_zero]
  have hP := b.hasSum_inner_mul_inner (k w) (k w)
  have hP2 := (hg.hasSum_iff hzero).2 hP
  convert hP2 using 1
  funext α
  simp only [Function.comp, hbv, g, v]
  rw [inner_smul_right, inner_smul_left, ← inner_conj_symm (e α) (k w), repro hS hk hw]
  simp only [Complex.conj_ofReal]
  set P := polyFun (MvPolynomial.monomial α 1) w
  have hPP : P * (starRingEnd ℂ) P = ((‖P‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h' : (‖e α‖ : ℂ) ≠ 0 := by exact_mod_cast hnn α
  calc ((‖P‖ ^ 2 / ‖e α‖ ^ 2 : ℝ) : ℂ) = (‖e α‖ : ℂ)⁻¹ * (‖e α‖ : ℂ)⁻¹ * (P * (starRingEnd ℂ) P) := by
        rw [hPP]; push_cast; field_simp
    _ = _ := by push_cast; ring

end Aux239804

namespace Aux239804

open MeasureTheory OMA.S_mo_239804 Complex

variable {m : ℕ} {μ : Measure (E m)}

lemma polyFun_single_one (i : Fin m) (z : E m) :
    polyFun (MvPolynomial.monomial (Finsupp.single i 1) 1) z = z i := by
  rw [polyFun_monomial, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

lemma sum_norm [IsFiniteMeasure μ] (hS : ∀ᵐ z ∂μ, ‖z‖ = 1) :
    ∑ i : Fin m, ‖eP hS (MvPolynomial.monomial (Finsupp.single i 1) 1)‖ ^ 2
      = ‖eP hS (MvPolynomial.monomial 0 1)‖ ^ 2 := by
  simp_rw [norm_sq_eP]
  rw [← integral_finsetSum _ (fun i _ => (memLp_poly hS _).norm.integrable_sq)]
  apply integral_congr_ae
  filter_upwards [hS] with z hz
  simp only [polyFun_single_one]
  rw [← EuclideanSpace.norm_sq_eq, hz, polyFun_monomial]
  simp

/-- Parseval on a coordinate disc. -/
lemma line [IsFiniteMeasure μ] (hS : ∀ᵐ z ∂μ, ‖z‖ = 1) (hR : IsReinhardt μ)
    {k : E m → Lp ℂ 2 μ}
    (hk : ∀ w ∈ Metric.ball (0 : E m) 1, k w ∈ H2 μ ∧
      ∀ (p : MvPolynomial (Fin m) ℂ) (f : Lp ℂ 2 μ), ⇑f =ᵐ[μ] polyFun p →
        inner ℂ (k w) f = polyFun p w)
    (i : Fin m) {s : ℂ} (hs : ‖s‖ < 1) :
    HasSum (fun n : ℕ =>
      (‖eP hS (MvPolynomial.monomial (Finsupp.single i n) 1)‖ ^ 2)⁻¹ * (‖s‖ ^ 2) ^ n)
      (‖k (EuclideanSpace.single i s)‖ ^ 2) := by
  have hw : EuclideanSpace.single i s ∈ Metric.ball (0 : E m) 1 := by
    rw [mem_ball_zero_iff, PiLp.norm_single]; exact hs
  have hP := parseval hS hR hk hw
  have hinj : Function.Injective (fun n : ℕ => (Finsupp.single i n : Fin m →₀ ℕ)) :=
    Finsupp.single_injective i
  have hz : ∀ α ∉ Set.range (fun n : ℕ => (Finsupp.single i n : Fin m →₀ ℕ)),
      ((‖polyFun (MvPolynomial.monomial α 1) (EuclideanSpace.single i s)‖ ^ 2 /
        ‖eP hS (MvPolynomial.monomial α 1)‖ ^ 2 : ℝ) : ℂ) = 0 := by
    intro α hα
    obtain ⟨j, hj, hαj⟩ : ∃ j, j ≠ i ∧ α j ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hα
      refine ⟨α i, ?_⟩
      ext j
      by_cases hji : j = i
      · subst hji; simp
      · simp [Ne.symm hji, hc j hji]
    have h0 : polyFun (MvPolynomial.monomial α 1) (EuclideanSpace.single i s) = 0 := by
      rw [polyFun_monomial]
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [hj, hαj]
    rw [h0]; simp
  have h2 := (hinj.hasSum_iff hz).2 hP
  have ha : inner ℂ (k (EuclideanSpace.single i s)) (k (EuclideanSpace.single i s))
      = ((‖k (EuclideanSpace.single i s)‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  rw [ha] at h2
  have h3 := Complex.reCLM.hasSum h2
  simp only [Function.comp, Complex.reCLM_apply, Complex.ofReal_re] at h3
  convert h3 using 1
  funext n
  have h1 : polyFun (MvPolynomial.monomial (Finsupp.single i n) 1) (EuclideanSpace.single i s)
      = s ^ n := by
    rw [polyFun_monomial, Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  rw [h1, norm_pow, div_eq_inv_mul]
  congr 1
  rw [← pow_mul, ← pow_mul, mul_comm]

lemma phi_props (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n) (hs : Summable fun n => c n * (1 / 4 : ℝ) ^ n) :
    AnalyticAt ℝ (fun t : ℝ => ∑' n, c n * t ^ n) 0 ∧
      deriv (fun t : ℝ => ∑' n, c n * t ^ n) 0 = c 1 := by
  set p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ c with hp
  have hrad : ((1 / 4 : NNReal) : ENNReal) ≤ p.radius := by
    apply p.le_radius_of_summable_norm
    convert hs using 2 with n
    rw [hp, FormalMultilinearSeries.ofScalars_norm, Real.norm_of_nonneg (hc n)]
    simp
  have hpos : 0 < p.radius := lt_of_lt_of_le (by simp) hrad
  have hsum : p.sum = fun t : ℝ => ∑' n, c n * t ^ n := by
    funext t
    simp [FormalMultilinearSeries.sum, hp, mul_comm]
  have hfp := p.hasFPowerSeriesOnBall hpos
  rw [hsum] at hfp
  refine ⟨hfp.analyticAt, ?_⟩
  rw [hfp.hasFPowerSeriesAt.deriv, hp, FormalMultilinearSeries.ofScalars_apply_eq]
  simp

lemma single_add_smul (i : Fin m) (s a : ℂ) (t : ℝ) :
    (EuclideanSpace.single i s : E m) + t • (EuclideanSpace.single i a : E m)
      = EuclideanSpace.single i (s + t * a) := by
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

lemma zero_add_smul (i : Fin m) (a : ℂ) (t : ℝ) :
    (0 : E m) + t • (EuclideanSpace.single i a : E m) = EuclideanSpace.single i (t * a) := by
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

end Aux239804

open MeasureTheory OMA.S_mo_239804 Complex Aux239804

/-- Disproof: for no `m ≥ 2` is there such a measure. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_239804.main) := by
  rintro ⟨m, hm, μ, hfin, hS0, hR, K, ⟨k, hk, hK⟩, hK0, hD⟩
  have hS := ae_sphere hS0
  -- for each coordinate: the two norms
  have main_i : ∀ i : Fin m,
      ‖eP hS (MvPolynomial.monomial (Finsupp.single i 1) 1)‖ ^ 2 = 1 ∧
      ‖eP hS (MvPolynomial.monomial (0 : Fin m →₀ ℕ) 1)‖ ^ 2 = 1 := by
    intro i
    set c : ℕ → ℝ := fun n =>
      (‖eP hS (MvPolynomial.monomial (Finsupp.single i n) 1)‖ ^ 2)⁻¹ with hc_def
    have hc : ∀ n, 0 ≤ c n := fun n => by positivity
    have hline : ∀ s : ℂ, ‖s‖ < 1 →
        HasSum (fun n => c n * (‖s‖ ^ 2) ^ n) (‖k (EuclideanSpace.single i s)‖ ^ 2) :=
      fun s hs => line hS hR hk i hs
    have hsumm : Summable fun n => c n * (1 / 4 : ℝ) ^ n := by
      have := (hline (1 / 2) (by norm_num)).summable
      convert this using 3
      norm_num
    obtain ⟨hΦ, hΦ'⟩ := phi_props c hc hsumm
    set Φ : ℝ → ℝ := fun t : ℝ => ∑' n, c n * t ^ n with hΦ_def
    have hball : ∀ s : ℂ, ‖s‖ < 1 → (EuclideanSpace.single i s : E m) ∈ Metric.ball (0 : E m) 1 := by
      intro s hs
      rw [mem_ball_zero_iff, PiLp.norm_single]; exact hs
    have hG : ∀ s : ℂ, ‖s‖ < 1 →
        K (EuclideanSpace.single i s) (EuclideanSpace.single i s) = ((Φ (‖s‖ ^ 2) : ℝ) : ℂ) := by
      intro s hs
      rw [hK _ (hball s hs) _ (hball s hs), inner_self_eq_norm_sq_to_K, hΦ_def]
      simp only
      rw [(hline s hs).tsum_eq]
      simp
    have hW := wirtinger_radial
      (fun s => K (EuclideanSpace.single i s) (EuclideanSpace.single i s)) Φ hΦ hG
      (fun s => dzbar i (fun z => K z z) (EuclideanSpace.single i s)) (by
        intro s
        simp only [dzbar, lineDeriv, single_add_smul, mul_one])
    have hD' := hD i i
    simp only [dz, lineDeriv, zero_add_smul, mul_one, if_true] at hD'
    rw [hW, hΦ'] at hD'
    have hc1 : c 1 = 1 := by exact_mod_cast hD'
    have hc0 : c 0 = 1 := by
      have h0 := hline 0 (by simp)
      have h1 : HasSum (fun n => c n * (‖(0 : ℂ)‖ ^ 2) ^ n) (c 0) := by
        convert hasSum_single (f := fun n => c n * (‖(0 : ℂ)‖ ^ 2) ^ n) 0 ?_ using 1
        · simp
        · intro n hn
          simp [hn]
      have h2 : ‖k (EuclideanSpace.single i (0 : ℂ))‖ ^ 2 = c 0 := h0.unique h1
      have h4 : (EuclideanSpace.single i (0 : ℂ) : E m) = 0 := by simp
      rw [h4] at h2
      have h5 : ((‖k (0 : E m)‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [← hK0, hK _ (by simp) _ (by simp), inner_self_eq_norm_sq_to_K]; simp
      have h6 : ‖k (0 : E m)‖ ^ 2 = 1 := by exact_mod_cast h5
      rw [← h2, h6]
    constructor
    · have := hc1
      simp only [hc_def] at this
      exact inv_eq_one.mp this
    · have := hc0
      simp only [hc_def, Finsupp.single_zero] at this
      exact inv_eq_one.mp this
  have hsum := sum_norm (m := m) hS
  have i0 : Fin m := ⟨0, by omega⟩
  rw [(main_i i0).2, Finset.sum_congr rfl (fun i _ => (main_i i).1)] at hsum
  simp at hsum
  omega
