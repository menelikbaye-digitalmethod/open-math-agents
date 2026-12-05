import OMAReductions.R_mse_3531282_R1

open OMA.S_mse_3531282

private lemma contDiffAt_arctan_div {x : R2} {c : ℝ} (hu : 0 < x 0 + c) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y : R2 => Real.arctan (y 1 / (y 0 + c))) x := by
  have hp0 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : R2 => y 0 + c) x :=
    ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.contDiffAt).add contDiffAt_const
  have hp1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : R2 => y 1) x :=
    (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.contDiffAt
  have hdiv : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : R2 => y 1 / (y 0 + c)) x :=
    hp1.div hp0 hu.ne'
  exact Real.contDiff_arctan.contDiffAt.comp x hdiv

private lemma contDiffAt_sqrt_sq_add_sq {x : R2} {c : ℝ} (hu : 0 < x 0 + c) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y : R2 => Real.sqrt ((y 0 + c) ^ 2 + (y 1) ^ 2)) x := by
  have hp0 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : R2 => y 0 + c) x :=
    ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.contDiffAt).add contDiffAt_const
  have hp1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : R2 => y 1) x :=
    (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.contDiffAt
  have hsum : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : R2 => (y 0 + c) ^ 2 + (y 1) ^ 2) x :=
    (hp0.pow 2).add (hp1.pow 2)
  have hpos : (x 0 + c) ^ 2 + (x 1) ^ 2 ≠ 0 := by positivity
  exact hsum.sqrt hpos

theorem OMA.solution : OMA.R_mse_3531282_R1.H1 := by
  intro σ₁ σ₂ hσ₁ hlt hprod hhalf
  set c : ℝ := 1 / σ₁ - 1
  set α : ℝ := σ₂ / σ₁
  have hc1 : 1 < c := by
    dsimp [c]
    have h2 : 2 < 1 / σ₁ := by
      rw [lt_div_iff₀ hσ₁]
      linarith
    linarith
  have hσα : σ₁ * α = σ₂ := by
    dsimp [α]
    field_simp [hσ₁.ne']
  set e₀ : R2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  set e₁ : R2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  set U : Set R2 := {x : R2 | 0 < x 0 + c}
  set r : R2 → ℝ := fun x => Real.sqrt ((x 0 + c) ^ 2 + (x 1) ^ 2)
  set θ : R2 → ℝ := fun x => Real.arctan (x 1 / (x 0 + c))
  set f₀ : R2 → ℝ := fun x => σ₁ * r x * Real.cos (α * θ x)
  set f₁ : R2 → ℝ := fun x => σ₁ * r x * Real.sin (α * θ x)
  set f : R2 → R2 := fun x => f₀ x • e₀ + f₁ x • e₁
  refine ⟨U, f, ?_, ?_, ?_, ?_, ?_⟩
  · exact isOpen_lt continuous_const
      ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).continuous.add continuous_const)
  · intro x hx
    change 0 < x 0 + c
    have hnorm : ‖x‖ ≤ 1 := by
      simpa [closedDisk, Metric.mem_closedBall, dist_zero_right] using hx
    have hx0 : |x 0| ≤ 1 := (PiLp.norm_apply_le x (0 : Fin 2)).trans hnorm
    linarith [(abs_le.mp hx0).1]
  · intro x hx
    have hu : 0 < x 0 + c := hx
    have hr : ContDiffAt ℝ (⊤ : ℕ∞) r x := contDiffAt_sqrt_sq_add_sq hu
    have hθ : ContDiffAt ℝ (⊤ : ℕ∞) θ x := contDiffAt_arctan_div hu
    have hf₀ : ContDiffAt ℝ (⊤ : ℕ∞) f₀ x :=
      ((contDiffAt_const.mul hr).mul
        (Real.contDiff_cos.contDiffAt.comp x (contDiffAt_const.mul hθ)))
    have hf₁ : ContDiffAt ℝ (⊤ : ℕ∞) f₁ x :=
      ((contDiffAt_const.mul hr).mul
        (Real.contDiff_sin.contDiffAt.comp x (contDiffAt_const.mul hθ)))
    have hf : ContDiffAt ℝ (⊤ : ℕ∞) f x :=
      (hf₀.smul contDiffAt_const).add (hf₁.smul contDiffAt_const)
    exact hf.contDiffWithinAt
  · intro x hx
    have hnorm : ‖x‖ ≤ 1 := by
      simpa [closedDisk, Metric.mem_closedBall, dist_zero_right] using hx
    have hx_sq : (x 0) ^ 2 + (x 1) ^ 2 ≤ 1 := by
      have h1 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1
    have hx0 : x 0 ≤ 1 := (abs_le.mp ((PiLp.norm_apply_le x (0 : Fin 2)).trans hnorm)).2
    have hsc : σ₁ * (1 + c) = 1 := by
      dsimp [c]
      field_simp [hσ₁.ne']
      ring
    have hr_sq : (r x) ^ 2 = (x 0 + c) ^ 2 + (x 1) ^ 2 := by
      dsimp [r]
      exact Real.sq_sqrt (by positivity)
    have hf_apply : f x 0 = f₀ x ∧ f x 1 = f₁ x := by
      constructor <;> simp [f, e₀, e₁]
    have hfnorm_sq : ‖f x‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, hf_apply.1, hf_apply.2]
      have htrig : (f₀ x) ^ 2 + (f₁ x) ^ 2 = σ₁ ^ 2 * (r x) ^ 2 := by
        dsimp [f₀, f₁]
        have hcs := Real.sin_sq_add_cos_sq (α * θ x)
        nlinarith
      rw [htrig, hr_sq]
      have hbound : (x 0 + c) ^ 2 + (x 1) ^ 2 ≤ (1 + c) ^ 2 := by
        nlinarith
      have hmul : σ₁ ^ 2 * ((x 0 + c) ^ 2 + (x 1) ^ 2) ≤ σ₁ ^ 2 * (1 + c) ^ 2 :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
      have hone : σ₁ ^ 2 * (1 + c) ^ 2 = 1 := by
        calc σ₁ ^ 2 * (1 + c) ^ 2 = (σ₁ * (1 + c)) ^ 2 := by ring
          _ = 1 ^ 2 := by rw [hsc]
          _ = 1 := by norm_num
      linarith
    have hfnorm : ‖f x‖ ≤ 1 := by
      nlinarith [norm_nonneg (f x)]
    simpa [closedDisk, Metric.mem_closedBall, dist_zero_right] using hfnorm
  · intro x hx
    have hnorm : ‖x‖ ≤ 1 := by
      simpa [closedDisk, Metric.mem_closedBall, dist_zero_right] using hx
    have hx0_ge : -1 ≤ x 0 := (abs_le.mp ((PiLp.norm_apply_le x (0 : Fin 2)).trans hnorm)).1
    set u : ℝ := x 0 + c
    set v : ℝ := x 1
    have hu : 0 < u := by dsimp [u]; linarith
    set s : ℝ := u ^ 2 + v ^ 2
    have hs : 0 < s := by dsimp [s]; positivity
    set rx : ℝ := Real.sqrt s
    have hrx_pos : 0 < rx := Real.sqrt_pos.mpr hs
    have hrx_sq : rx ^ 2 = s := Real.sq_sqrt hs.le
    set φ : ℝ := α * Real.arctan (v / u)
    set p0 : R2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    set p1 : R2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
    have hdu : HasFDerivAt (fun y : R2 => y 0 + c) p0 x := by
      have h1 : HasFDerivAt (fun y : R2 => y 0 + c) (p0 + 0) x :=
        (p0.hasFDerivAt (x := x)).add (hasFDerivAt_const c x)
      exact (add_zero p0) ▸ h1
    have hdv : HasFDerivAt (fun y : R2 => y 1) p1 x := p1.hasFDerivAt
    have hds : HasFDerivAt (fun y : R2 => (y 0 + c) ^ 2 + (y 1) ^ 2)
        ((2 * u) • p0 + (2 * v) • p1) x := by
      have h1 : HasFDerivAt (fun y : R2 => (y 0 + c) ^ 2) ((2 * u) • p0) x := by
        have hp := hdu.pow 2
        have heq : ((2 : ℕ) • u ^ (2 - 1)) • p0 = (2 * u) • p0 := by
          ext y; simp [u]; left; ring
        exact heq ▸ hp
      have h2 : HasFDerivAt (fun y : R2 => (y 1) ^ 2) ((2 * v) • p1) x := by
        have hp := hdv.pow 2
        have heq : ((2 : ℕ) • v ^ (2 - 1)) • p1 = (2 * v) • p1 := by
          ext y; simp [v]
        exact heq ▸ hp
      exact h1.add h2
    have hdr : HasFDerivAt r ((u / rx) • p0 + (v / rx) • p1) x := by
      have hsq : HasDerivAt Real.sqrt (1 / (2 * rx)) s := by
        simpa [rx] using Real.hasDerivAt_sqrt hs.ne'
      have hcomp := hsq.comp_hasFDerivAt x hds
      have heq : (1 / (2 * rx)) • ((2 * u) • p0 + (2 * v) • p1) =
          (u / rx) • p0 + (v / rx) • p1 := by
        ext y
        simp
        field_simp [hrx_pos.ne']
      exact heq ▸ hcomp
    have hdθ : HasFDerivAt θ ((-v / s) • p0 + (u / s) • p1) x := by
      have hdiv : HasFDerivAt (fun y : R2 => y 1 / (y 0 + c))
          (((-v) / u ^ 2) • p0 + (1 / u) • p1) x := by
        have hinv : HasFDerivAt (fun y : R2 => (y 0 + c)⁻¹) ((-(u ^ 2)⁻¹) • p0) x :=
          (hasDerivAt_inv hu.ne').comp_hasFDerivAt x hdu
        have hq := hdv.mul hinv
        have hfun : ((fun y : R2 => y 1) * fun y : R2 => (y 0 + c)⁻¹) =
            (fun y : R2 => y 1 / (y 0 + c)) := by
          funext y; exact (div_eq_mul_inv (y 1) (y 0 + c)).symm
        rw [hfun] at hq
        have heq : v • ((-(u ^ 2)⁻¹) • p0) + u⁻¹ • p1 = ((-v) / u ^ 2) • p0 + (1 / u) • p1 := by
          ext y
          simp
          field_simp [hu.ne']
        exact heq ▸ hq
      have hat : HasDerivAt Real.arctan (1 / (1 + (v / u) ^ 2)) (v / u) :=
        Real.hasDerivAt_arctan (v / u)
      have hcomp := hat.comp_hasFDerivAt x hdiv
      have heq : (1 / (1 + (v / u) ^ 2)) • (((-v) / u ^ 2) • p0 + (1 / u) • p1) =
          (-v / s) • p0 + (u / s) • p1 := by
        ext y
        simp
        dsimp [s]
        have hden : 1 + (v / u) ^ 2 = (u ^ 2 + v ^ 2) / u ^ 2 := by
          field_simp [hu.ne']
        rw [hden]
        field_simp [hu.ne', hs.ne']
      exact heq ▸ hcomp
    have hdφ : HasFDerivAt (fun y => α * θ y)
        ((-(α * v) / s) • p0 + ((α * u) / s) • p1) x := by
      have hm := hdθ.const_mul α
      have heq : α • ((-v / s) • p0 + (u / s) • p1) =
          (-(α * v) / s) • p0 + ((α * u) / s) • p1 := by
        ext y; simp; ring
      exact heq ▸ hm
    have hdcos : HasFDerivAt (fun y => Real.cos (α * θ y))
        ((Real.sin φ * (α * v) / s) • p0 + (-(Real.sin φ * (α * u) / s)) • p1) x := by
      have hc := (Real.hasDerivAt_cos φ).comp_hasFDerivAt x hdφ
      have heq : (-Real.sin φ) • ((-(α * v) / s) • p0 + ((α * u) / s) • p1) =
          (Real.sin φ * (α * v) / s) • p0 + (-(Real.sin φ * (α * u) / s)) • p1 := by
        ext y; simp; ring
      exact heq ▸ hc
    have hdsin : HasFDerivAt (fun y => Real.sin (α * θ y))
        ((-(Real.cos φ * (α * v) / s)) • p0 + (Real.cos φ * (α * u) / s) • p1) x := by
      have hc := (Real.hasDerivAt_sin φ).comp_hasFDerivAt x hdφ
      have heq : (Real.cos φ) • ((-(α * v) / s) • p0 + ((α * u) / s) • p1) =
          (-(Real.cos φ * (α * v) / s)) • p0 + (Real.cos φ * (α * u) / s) • p1 := by
        ext y; simp; ring
      exact heq ▸ hc
    set a00 : ℝ := (σ₁ * u * Real.cos φ + σ₂ * v * Real.sin φ) / rx
    set a01 : ℝ := (σ₁ * v * Real.cos φ - σ₂ * u * Real.sin φ) / rx
    set a10 : ℝ := (σ₁ * u * Real.sin φ - σ₂ * v * Real.cos φ) / rx
    set a11 : ℝ := (σ₁ * v * Real.sin φ + σ₂ * u * Real.cos φ) / rx
    have hdf₀ : HasFDerivAt f₀ (a00 • p0 + a01 • p1) x := by
      have hmul := (hdr.const_mul σ₁).mul hdcos
      have heq : (σ₁ * rx) • ((Real.sin φ * (α * v) / s) • p0 + (-(Real.sin φ * (α * u) / s)) • p1) +
          Real.cos φ • (σ₁ • ((u / rx) • p0 + (v / rx) • p1)) =
          a00 • p0 + a01 • p1 := by
        ext y
        simp
        dsimp [a00, a01]
        rw [← hrx_sq, ← hσα]
        field_simp [hrx_pos.ne']
        ring
      exact heq ▸ hmul
    have hdf₁ : HasFDerivAt f₁ (a10 • p0 + a11 • p1) x := by
      have hmul := (hdr.const_mul σ₁).mul hdsin
      have heq : (σ₁ * rx) • ((-(Real.cos φ * (α * v) / s)) • p0 + (Real.cos φ * (α * u) / s) • p1) +
          Real.sin φ • (σ₁ • ((u / rx) • p0 + (v / rx) • p1)) =
          a10 • p0 + a11 • p1 := by
        ext y
        simp
        dsimp [a10, a11]
        rw [← hrx_sq, ← hσα]
        field_simp [hrx_pos.ne']
        ring
      exact heq ▸ hmul
    set L : R2 →L[ℝ] R2 :=
      (a00 • p0 + a01 • p1).smulRight e₀ + (a10 • p0 + a11 • p1).smulRight e₁
    have hdf : HasFDerivAt f L x :=
      (hdf₀.smul_const e₀).add (hdf₁.smul_const e₁)
    rw [hdf.fderiv]
    have hM00 : matrixOfCLM L 0 0 = a00 := by
      simp [matrixOfCLM, L, p0, p1, e₀, e₁]
    have hM01 : matrixOfCLM L 0 1 = a01 := by
      simp [matrixOfCLM, L, p0, p1, e₀, e₁]
    have hM10 : matrixOfCLM L 1 0 = a10 := by
      simp [matrixOfCLM, L, p0, p1, e₀, e₁]
    have hM11 : matrixOfCLM L 1 1 = a11 := by
      simp [matrixOfCLM, L, p0, p1, e₀, e₁]
    have hcs : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
    constructor
    · rw [Matrix.det_fin_two, hM00, hM01, hM10, hM11]
      dsimp [a00, a01, a10, a11]
      have hnum :
          (σ₁ * u * Real.cos φ + σ₂ * v * Real.sin φ) *
            (σ₁ * v * Real.sin φ + σ₂ * u * Real.cos φ) -
          (σ₁ * v * Real.cos φ - σ₂ * u * Real.sin φ) *
            (σ₁ * u * Real.sin φ - σ₂ * v * Real.cos φ) =
          (σ₁ * σ₂) * (u ^ 2 + v ^ 2) * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
      calc ((σ₁ * u * Real.cos φ + σ₂ * v * Real.sin φ) / rx) *
              ((σ₁ * v * Real.sin φ + σ₂ * u * Real.cos φ) / rx) -
            ((σ₁ * v * Real.cos φ - σ₂ * u * Real.sin φ) / rx) *
              ((σ₁ * u * Real.sin φ - σ₂ * v * Real.cos φ) / rx)
          = ((σ₁ * u * Real.cos φ + σ₂ * v * Real.sin φ) *
              (σ₁ * v * Real.sin φ + σ₂ * u * Real.cos φ) -
            (σ₁ * v * Real.cos φ - σ₂ * u * Real.sin φ) *
              (σ₁ * u * Real.sin φ - σ₂ * v * Real.cos φ)) / rx ^ 2 := by ring
        _ = (σ₁ * σ₂) * (u ^ 2 + v ^ 2) * (Real.sin φ ^ 2 + Real.cos φ ^ 2) / rx ^ 2 := by
            rw [hnum]
        _ = 1 := by
            rw [hprod, hcs, hrx_sq]
            dsimp [s]
            field_simp [hs.ne']
    · simp only [Fin.sum_univ_two, hM00, hM01, hM10, hM11]
      dsimp [a00, a01, a10, a11]
      have hnum :
          (σ₁ * u * Real.cos φ + σ₂ * v * Real.sin φ) ^ 2 +
          (σ₁ * v * Real.cos φ - σ₂ * u * Real.sin φ) ^ 2 +
          ((σ₁ * u * Real.sin φ - σ₂ * v * Real.cos φ) ^ 2 +
          (σ₁ * v * Real.sin φ + σ₂ * u * Real.cos φ) ^ 2) =
          (σ₁ ^ 2 + σ₂ ^ 2) * (u ^ 2 + v ^ 2) * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
      calc ((σ₁ * u * Real.cos φ + σ₂ * v * Real.sin φ) / rx) ^ 2 +
            ((σ₁ * v * Real.cos φ - σ₂ * u * Real.sin φ) / rx) ^ 2 +
            (((σ₁ * u * Real.sin φ - σ₂ * v * Real.cos φ) / rx) ^ 2 +
            ((σ₁ * v * Real.sin φ + σ₂ * u * Real.cos φ) / rx) ^ 2)
          = ((σ₁ * u * Real.cos φ + σ₂ * v * Real.sin φ) ^ 2 +
            (σ₁ * v * Real.cos φ - σ₂ * u * Real.sin φ) ^ 2 +
            ((σ₁ * u * Real.sin φ - σ₂ * v * Real.cos φ) ^ 2 +
            (σ₁ * v * Real.sin φ + σ₂ * u * Real.cos φ) ^ 2)) / rx ^ 2 := by ring
        _ = (σ₁ ^ 2 + σ₂ ^ 2) * (u ^ 2 + v ^ 2) * (Real.sin φ ^ 2 + Real.cos φ ^ 2) / rx ^ 2 := by
            rw [hnum]
        _ = σ₁ ^ 2 + σ₂ ^ 2 := by
            rw [hcs, hrx_sq]
            dsimp [s]
            field_simp [hs.ne']
