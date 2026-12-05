import OMAStatements.S_mo_295479

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix

namespace OMA_mo_295479

/-! ### Part 0: 1D Standard Gaussian & Matrix Spectral Helpers -/

private noncomputable abbrev stdGauss : Measure ℝ := ProbabilityTheory.gaussianReal 0 1

private lemma two_smul_eq_real_smul {p : ℕ} (X : Matrix (Fin p) (Fin p) ℝ) :
    (2 : ℕ) • X = (2 : ℝ) • X := by
  rw [two_smul, show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]

private lemma one_sub_two_smul_diagonal {p : ℕ} (d : Fin p → ℝ) :
    (1 : Matrix (Fin p) (Fin p) ℝ) - 2 • Matrix.diagonal d =
      Matrix.diagonal (fun k => 1 - 2 * d k) := by
  rw [two_smul_eq_real_smul]
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private lemma conj_one_sub_two_smul {p : ℕ} {P Q X : Matrix (Fin p) (Fin p) ℝ}
    (hPQ : P * Q = 1) :
    (1 : Matrix (Fin p) (Fin p) ℝ) - 2 • (P * X * Q) = P * (1 - 2 • X) * Q := by
  rw [two_smul_eq_real_smul, two_smul_eq_real_smul]
  calc
    (1 : Matrix (Fin p) (Fin p) ℝ) - (2 : ℝ) • (P * X * Q)
        = P * 1 * Q - P * ((2 : ℝ) • X) * Q := by
          rw [Matrix.mul_one, hPQ, Matrix.mul_smul, Matrix.smul_mul]
    _ = P * (1 - (2 : ℝ) • X) * Q := by
          rw [Matrix.mul_sub, Matrix.sub_mul]

private lemma integrable_id_stdGauss : Integrable (fun x : ℝ => x) stdGauss :=
  (ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl

private lemma integrable_sq_stdGauss : Integrable (fun x : ℝ => x ^ 2) stdGauss := by
  have h2 : MemLp (fun x : ℝ => x) 2 stdGauss :=
    ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 2
  exact (h2.integrable_mul h2).congr (Filter.Eventually.of_forall fun x => by simp [pow_two])

private lemma integral_id_stdGauss : ∫ x : ℝ, x ∂stdGauss = 0 :=
  ProbabilityTheory.integral_id_gaussianReal

private lemma integral_sq_stdGauss : ∫ x : ℝ, x ^ 2 ∂stdGauss = 1 := by
  have hvar : Var[id; stdGauss] = (1 : ℝ) := by
    simp [stdGauss]
  have hdef := ProbabilityTheory.variance_eq_integral (μ := stdGauss)
    (X := id) measurable_id.aemeasurable
  rw [hvar] at hdef
  simpa [integral_id_stdGauss] using hdef.symm

private lemma integral_exp_quad_stdGauss {d b : ℝ} (hd : 0 < 1 - 2 * d) :
    ∫ x : ℝ, Real.exp (2 * b * x + d * x ^ 2) ∂stdGauss =
      (1 - 2 * d) ^ (-(1 : ℝ) / 2) * Real.exp (2 * b ^ 2 / (1 - 2 * d)) := by
  unfold stdGauss
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
  set a : ℝ := (1 - 2 * d) / 2
  set c : ℝ := 2 * b / (1 - 2 * d)
  have h1d : 1 - 2 * d ≠ 0 := hd.ne'
  have hfun : (fun x : ℝ => ProbabilityTheory.gaussianPDFReal 0 1 x •
      Real.exp (2 * b * x + d * x ^ 2)) =
      (fun x : ℝ => ((√(2 * Real.pi))⁻¹ * Real.exp (2 * b ^ 2 / (1 - 2 * d))) *
        Real.exp (-a * (x - c) ^ 2)) := by
    ext x
    simp only [smul_eq_mul, ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc (√(2 * Real.pi))⁻¹, mul_assoc (√(2 * Real.pi))⁻¹, ← Real.exp_add, ← Real.exp_add]
    congr 2
    dsimp only [a, c]
    field_simp [h1d]
    ring
  rw [hfun, integral_const_mul]
  have hshift : (∫ x : ℝ, Real.exp (-a * (x - c) ^ 2)) = ∫ x : ℝ, Real.exp (-a * x ^ 2) :=
    integral_sub_right_eq_self (fun y : ℝ => Real.exp (-a * y ^ 2)) c
  rw [hshift, integral_gaussian]
  have hpi : 0 < 2 * Real.pi := by positivity
  have hsqrt : (√(2 * Real.pi))⁻¹ * √(Real.pi / a) = (1 - 2 * d) ^ (-(1 : ℝ) / 2) := by
    have ha_eq : Real.pi / a = (2 * Real.pi) / (1 - 2 * d) := by
      dsimp only [a]; field_simp [h1d]
    rw [ha_eq, Real.sqrt_div hpi.le, ← mul_div_assoc,
      inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hpi), one_div]
    rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hd.le, ← Real.sqrt_eq_rpow]
  calc
    (√(2 * Real.pi))⁻¹ * Real.exp (2 * b ^ 2 / (1 - 2 * d)) * √(Real.pi / a)
        = ((√(2 * Real.pi))⁻¹ * √(Real.pi / a)) * Real.exp (2 * b ^ 2 / (1 - 2 * d)) := by ring
    _ = (1 - 2 * d) ^ (-(1 : ℝ) / 2) * Real.exp (2 * b ^ 2 / (1 - 2 * d)) := by rw [hsqrt]

private lemma real_spectral_decomp {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian) :
    ∃ (Q : Matrix (Fin p) (Fin p) ℝ) (d : Fin p → ℝ),
      Q * Qᵀ = 1 ∧ Qᵀ * Q = 1 ∧ A = Q * Matrix.diagonal d * Qᵀ ∧
      (A.PosDef → ∀ i, 0 < d i) ∧ (A.PosSemidef → ∀ i, 0 ≤ d i) := by
  refine ⟨(hA.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ), hA.eigenvalues, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2)
  · simpa [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2)
  · have hs := hA.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using hs
  · intro hpd i
    exact hpd.eigenvalues_pos i
  · intro hpsd i
    exact hpsd.eigenvalues_nonneg i

private lemma posDef_diagonal_of_pos {p : ℕ} {d : Fin p → ℝ} (hd : ∀ i, 0 < d i) :
    (Matrix.diagonal d).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by simp [Matrix.IsHermitian], fun x hx => ?_⟩
  have hdot : star x ⬝ᵥ (Matrix.diagonal d *ᵥ x) = ∑ i : Fin p, d i * (x i) ^ 2 := by
    simp [dotProduct, Matrix.mulVec_diagonal, pow_two, mul_left_comm]
  rw [hdot]
  have hne : ∃ i : Fin p, x i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx (funext hall)
  obtain ⟨i₀, hi₀⟩ := hne
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hd i).le (sq_nonneg _))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (hd i₀) (sq_pos_of_ne_zero hi₀)⟩

private lemma posDef_conj_of_inv {p : ℕ} {D P Q : Matrix (Fin p) (Fin p) ℝ}
    (hD : D.PosDef) (hPQ : Q * P = 1) : (Pᵀ * D * P).PosDef := by
  have hinj : Function.Injective P.mulVec := by
    intro u v huv
    have h1 := congrArg Q.mulVec huv
    simpa [Matrix.mulVec_mulVec, hPQ] using h1
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hD.conjTranspose_mul_mul_same hinj

/-! ### Part 1: Exact Non-Central Wishart Mean -/

private lemma integrable_coord_stdGaussianPi {n p : ℕ} (a : Fin n × Fin p) :
    Integrable (fun ω : (Fin n × Fin p) → ℝ => ω a) (OMA.S_mo_295479.stdGaussianPi n p) := by
  classical
  have h := MeasureTheory.Integrable.fintype_prod
    (μ := fun _ : Fin n × Fin p => stdGauss)
    (f := fun x (y : ℝ) => if x = a then y else 1) (fun x => by
      by_cases hx : x = a
      · simp [hx, integrable_id_stdGauss]
      · simp [hx])
  refine h.congr (Filter.Eventually.of_forall fun ω => ?_)
  simp [Finset.prod_ite_eq']

private lemma integral_coord_stdGaussianPi {n p : ℕ} (a : Fin n × Fin p) :
    ∫ ω : (Fin n × Fin p) → ℝ, ω a ∂OMA.S_mo_295479.stdGaussianPi n p = 0 := by
  classical
  have hfun : (fun ω : (Fin n × Fin p) → ℝ => ω a) =
      fun ω => ∏ x : Fin n × Fin p, (fun x (y : ℝ) => if x = a then y else 1) x (ω x) := by
    ext ω; simp [Finset.prod_ite_eq']
  rw [hfun]
  unfold OMA.S_mo_295479.stdGaussianPi
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun x (y : ℝ) => if x = a then y else (1 : ℝ))]
  refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
  simp

private lemma integrable_coord_mul_stdGaussianPi {n p : ℕ} (a b : Fin n × Fin p) :
    Integrable (fun ω : (Fin n × Fin p) → ℝ => ω a * ω b)
      (OMA.S_mo_295479.stdGaussianPi n p) := by
  classical
  by_cases hab : a = b
  · subst hab
    have h := MeasureTheory.Integrable.fintype_prod
      (μ := fun _ : Fin n × Fin p => stdGauss)
      (f := fun x (y : ℝ) => if x = a then y ^ 2 else 1) (fun x => by
        by_cases hx : x = a
        · simp [hx, integrable_sq_stdGauss]
        · simp [hx])
    refine h.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp [Finset.prod_ite_eq', pow_two]
  · have h := MeasureTheory.Integrable.fintype_prod
      (μ := fun _ : Fin n × Fin p => stdGauss)
      (f := fun x (y : ℝ) => if x = a then y else if x = b then y else 1) (fun x => by
        by_cases hx : x = a
        · simp [hx, integrable_id_stdGauss]
        · by_cases hxb : x = b
          · simp [hxb, integrable_id_stdGauss]
          · simp [hx, hxb])
    refine h.congr (Filter.Eventually.of_forall fun ω => ?_)
    dsimp only
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
    simp only [if_true]
    have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩
    rw [← Finset.mul_prod_erase _ _ hb_mem]
    have hba : b ≠ a := Ne.symm hab
    simp only [hba, if_false, if_true]
    have hrest : ∏ x ∈ (Finset.univ.erase a).erase b,
        (if x = a then ω x else if x = b then ω x else 1) = 1 := by
      refine Finset.prod_eq_one fun x hx => ?_
      have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
      have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      simp [hxa, hxb]
    rw [hrest, mul_one]

private lemma integral_coord_mul_stdGaussianPi {n p : ℕ} (a b : Fin n × Fin p) :
    ∫ ω : (Fin n × Fin p) → ℝ, ω a * ω b ∂OMA.S_mo_295479.stdGaussianPi n p =
      if a = b then 1 else 0 := by
  classical
  by_cases hab : a = b
  · subst hab
    have hfun : (fun ω : (Fin n × Fin p) → ℝ => ω a * ω a) =
        fun ω => ∏ x : Fin n × Fin p, (fun x (y : ℝ) => if x = a then y ^ 2 else 1) x (ω x) := by
      ext ω; simp [Finset.prod_ite_eq', pow_two]
    rw [hfun]
    unfold OMA.S_mo_295479.stdGaussianPi
    rw [MeasureTheory.integral_fintype_prod_eq_prod
      (f := fun x (y : ℝ) => if x = a then y ^ 2 else (1 : ℝ))]
    simp only [if_true]
    refine Finset.prod_eq_one fun x _ => ?_
    by_cases hx : x = a
    · subst hx; simp [integral_sq_stdGauss]
    · simp [hx]
  · have hfun : (fun ω : (Fin n × Fin p) → ℝ => ω a * ω b) =
        fun ω => ∏ x : Fin n × Fin p,
          (fun x (y : ℝ) => if x = a then y else if x = b then y else 1) x (ω x) := by
      ext ω
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
      simp only [if_true]
      have hb_mem : b ∈ Finset.univ.erase a :=
        Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩
      rw [← Finset.mul_prod_erase _ _ hb_mem]
      have hba : b ≠ a := Ne.symm hab
      simp only [hba, if_false, if_true]
      have hrest : ∏ x ∈ (Finset.univ.erase a).erase b,
          (if x = a then ω x else if x = b then ω x else 1) = 1 := by
        refine Finset.prod_eq_one fun x hx => ?_
        have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
        have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        simp [hxa, hxb]
      rw [hrest, mul_one]
    rw [hfun]
    unfold OMA.S_mo_295479.stdGaussianPi
    rw [MeasureTheory.integral_fintype_prod_eq_prod
      (f := fun x (y : ℝ) => if x = a then y else if x = b then y else (1 : ℝ))]
    simp only [hab, if_false]
    refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
    simp

private lemma part1_mean (n p : ℕ) (M : Matrix (Fin n) (Fin p) ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) (r s : Fin p) :
    ∫ ω, OMA.S_mo_295479.ncWishart n p M A ω r s ∂OMA.S_mo_295479.stdGaussianPi n p =
      (n : ℝ) * (A * Aᵀ) r s + (Mᵀ * M) r s := by
  classical
  let μ := OMA.S_mo_295479.stdGaussianPi n p
  have hprob : IsProbabilityMeasure μ := by
    unfold μ OMA.S_mo_295479.stdGaussianPi
    infer_instance
  have hrow_exp : ∀ (i : Fin n) (ω : (Fin n × Fin p) → ℝ),
      (M i r + (A.mulVec (fun k => ω (i, k))) r) *
      (M i s + (A.mulVec (fun k => ω (i, k))) s) =
      M i r * M i s +
      (∑ k : Fin p, (M i r * A s k) * ω (i, k)) +
      (∑ k : Fin p, (M i s * A r k) * ω (i, k)) +
      (∑ k : Fin p, ∑ l : Fin p, (A r k * A s l) * (ω (i, k) * ω (i, l))) := by
    intro i ω
    simp only [Matrix.mulVec, dotProduct]
    rw [add_mul, mul_add, mul_add, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have h1 : ∑ x : Fin p, M i r * (A s x * ω (i, x)) =
        ∑ x : Fin p, M i r * A s x * ω (i, x) :=
      Finset.sum_congr rfl fun x _ => by ring
    have h2 : ∑ x : Fin p, A r x * ω (i, x) * M i s =
        ∑ x : Fin p, M i s * A r x * ω (i, x) :=
      Finset.sum_congr rfl fun x _ => by ring
    have h3 : ∑ x : Fin p, ∑ y : Fin p, A r x * ω (i, x) * (A s y * ω (i, y)) =
        ∑ x : Fin p, ∑ y : Fin p, A r x * A s y * (ω (i, x) * ω (i, y)) :=
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [h1, h2, h3]
    ring
  have hrow_int : ∀ i : Fin n,
      Integrable (fun ω : (Fin n × Fin p) → ℝ =>
        (M i r + (A.mulVec (fun k => ω (i, k))) r) *
        (M i s + (A.mulVec (fun k => ω (i, k))) s)) μ := by
    intro i
    simp_rw [hrow_exp i]
    refine (((integrable_const _).add
      (integrable_finsetSum _ fun k _ => (integrable_coord_stdGaussianPi (i, k)).const_mul _)).add
      (integrable_finsetSum _ fun k _ => (integrable_coord_stdGaussianPi (i, k)).const_mul _)).add
      (integrable_finsetSum _ fun k _ =>
        integrable_finsetSum _ fun l _ =>
          (integrable_coord_mul_stdGaussianPi (i, k) (i, l)).const_mul _)
  have hrow_val : ∀ i : Fin n,
      ∫ ω, (M i r + (A.mulVec (fun k => ω (i, k))) r) *
        (M i s + (A.mulVec (fun k => ω (i, k))) s) ∂μ =
      (A * Aᵀ) r s + M i r * M i s := by
    intro i
    simp_rw [hrow_exp i]
    let f1 : ((Fin n × Fin p) → ℝ) → ℝ := fun _ => M i r * M i s
    let f2 : ((Fin n × Fin p) → ℝ) → ℝ := fun ω => ∑ k : Fin p, (M i r * A s k) * ω (i, k)
    let f3 : ((Fin n × Fin p) → ℝ) → ℝ := fun ω => ∑ k : Fin p, (M i s * A r k) * ω (i, k)
    let f4 : ((Fin n × Fin p) → ℝ) → ℝ := fun ω =>
      ∑ k : Fin p, ∑ l : Fin p, (A r k * A s l) * (ω (i, k) * ω (i, l))
    have i1 : Integrable f1 μ := integrable_const _
    have i2 : Integrable f2 μ :=
      integrable_finsetSum _ fun k _ => (integrable_coord_stdGaussianPi (i, k)).const_mul _
    have i3 : Integrable f3 μ :=
      integrable_finsetSum _ fun k _ => (integrable_coord_stdGaussianPi (i, k)).const_mul _
    have i4 : Integrable f4 μ :=
      integrable_finsetSum _ fun k _ =>
        integrable_finsetSum _ fun l _ =>
          (integrable_coord_mul_stdGaussianPi (i, k) (i, l)).const_mul _
    have i12 : Integrable (fun ω => f1 ω + f2 ω) μ := i1.add i2
    have i123 : Integrable (fun ω => f1 ω + f2 ω + f3 ω) μ := i12.add i3
    change ∫ ω, (f1 ω + f2 ω + f3 ω) + f4 ω ∂μ = _
    rw [integral_add i123 i4, integral_add i12 i3, integral_add i1 i2]
    have h1 : ∫ ω, f1 ω ∂μ = M i r * M i s := by
      dsimp only [f1]; rw [integral_const]; simp
    have h2 : ∫ ω, f2 ω ∂μ = 0 := by
      dsimp only [f2]
      rw [integral_finsetSum _ fun k _ => (integrable_coord_stdGaussianPi (i, k)).const_mul _]
      simp_rw [integral_const_mul, integral_coord_stdGaussianPi, mul_zero, Finset.sum_const_zero]
    have h3 : ∫ ω, f3 ω ∂μ = 0 := by
      dsimp only [f3]
      rw [integral_finsetSum _ fun k _ => (integrable_coord_stdGaussianPi (i, k)).const_mul _]
      simp_rw [integral_const_mul, integral_coord_stdGaussianPi, mul_zero, Finset.sum_const_zero]
    have h4 : ∫ ω, f4 ω ∂μ = (A * Aᵀ) r s := by
      dsimp only [f4]
      rw [integral_finsetSum _ fun k _ =>
        integrable_finsetSum _ fun l _ =>
          (integrable_coord_mul_stdGaussianPi (i, k) (i, l)).const_mul _]
      have hinner : ∀ k : Fin p,
          ∫ ω, (∑ l : Fin p, (A r k * A s l) * (ω (i, k) * ω (i, l))) ∂μ = A r k * A s k := by
        intro k
        rw [integral_finsetSum _ fun l _ =>
          (integrable_coord_mul_stdGaussianPi (i, k) (i, l)).const_mul _]
        simp_rw [integral_const_mul, integral_coord_mul_stdGaussianPi]
        simp [Prod.mk.injEq]
      rw [Finset.sum_congr rfl fun k _ => hinner k, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => rfl
    rw [h1, h2, h3, h4]
    ring
  have hmat : (fun ω : (Fin n × Fin p) → ℝ => OMA.S_mo_295479.ncWishart n p M A ω r s) =
      fun ω => ∑ i : Fin n,
        (M i r + (A.mulVec (fun k => ω (i, k))) r) *
        (M i s + (A.mulVec (fun k => ω (i, k))) s) := by
    ext ω
    simp [OMA.S_mo_295479.ncWishart, Matrix.sum_apply, Matrix.vecMulVec_apply]
  change ∫ ω, OMA.S_mo_295479.ncWishart n p M A ω r s ∂μ = _
  rw [hmat, integral_finsetSum _ fun i _ => hrow_int i]
  simp_rw [hrow_val]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 1

/-! ### Part 2: Exact Non-Central Wishart MGF -/

private noncomputable abbrev stdGaussVec (p : ℕ) : Measure (Fin p → ℝ) :=
  Measure.pi (fun _ : Fin p => stdGauss)

private lemma stdGaussVec_eq_withDensity (p : ℕ) :
    stdGaussVec p =
      (volume : Measure (Fin p → ℝ)).withDensity
        (fun x => ∏ k : Fin p, ProbabilityTheory.gaussianPDF 0 1 (x k)) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hpdf_int : ∀ k : Fin p,
      Integrable ((s k).indicator (ProbabilityTheory.gaussianPDFReal 0 1))
        (volume : Measure ℝ) := fun k =>
    (ProbabilityTheory.integrable_gaussianPDFReal 0 1).indicator (hs k)
  have hpdf_nonneg : ∀ (k : Fin p) (y : ℝ),
      0 ≤ (s k).indicator (ProbabilityTheory.gaussianPDFReal 0 1) y := fun k y =>
    Set.indicator_nonneg (fun _ _ => ProbabilityTheory.gaussianPDFReal_nonneg 0 1 _) y
  have hprod_int : Integrable
      (fun x : Fin p → ℝ =>
        ∏ k : Fin p, (s k).indicator (ProbabilityTheory.gaussianPDFReal 0 1) (x k))
      (volume : Measure (Fin p → ℝ)) := by
    simpa [MeasureTheory.volume_pi] using
      MeasureTheory.Integrable.fintype_prod (μ := fun _ : Fin p => (volume : Measure ℝ)) hpdf_int
  have hind : ∫⁻ (x : Fin p → ℝ) in Set.univ.pi s,
        (∏ k : Fin p, ProbabilityTheory.gaussianPDF 0 1 (x k)) ∂volume =
      ∫⁻ (x : Fin p → ℝ), ENNReal.ofReal
        (∏ k : Fin p, (s k).indicator (ProbabilityTheory.gaussianPDFReal 0 1) (x k)) ∂volume := by
    rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
    congr 1
    ext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx, ENNReal.ofReal_prod_of_nonneg (fun k _ => hpdf_nonneg k _)]
      refine Finset.prod_congr rfl fun k _ => ?_
      have hxk : x k ∈ s k := hx k (Set.mem_univ k)
      simp [ProbabilityTheory.gaussianPDF, Set.indicator_of_mem hxk]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      obtain ⟨k₀, hk₀⟩ := hx
      have hzero : ∏ k : Fin p, (s k).indicator (ProbabilityTheory.gaussianPDFReal 0 1) (x k) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k₀)
          (Set.indicator_of_notMem hk₀ (ProbabilityTheory.gaussianPDFReal 0 1))
      rw [hzero, ENNReal.ofReal_zero]
  rw [hind, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hprod_int
    (Filter.Eventually.of_forall fun x => Finset.prod_nonneg fun k _ => hpdf_nonneg k _)]
  have hfact : ∫ x : Fin p → ℝ,
      ∏ k : Fin p, (s k).indicator (ProbabilityTheory.gaussianPDFReal 0 1) (x k) ∂volume =
      ∏ k : Fin p, ∫ y : ℝ, (s k).indicator (ProbabilityTheory.gaussianPDFReal 0 1) y ∂volume := by
    simpa [MeasureTheory.volume_pi] using
      MeasureTheory.integral_fintype_prod_eq_prod
        (μ := fun _ : Fin p => (volume : Measure ℝ))
        (fun k y => (s k).indicator (ProbabilityTheory.gaussianPDFReal 0 1) y)
  rw [hfact, ENNReal.ofReal_prod_of_nonneg (fun k _ => integral_nonneg (hpdf_nonneg k))]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hpdf_int k)
    (Filter.Eventually.of_forall (hpdf_nonneg k))]
  rw [show stdGauss (s k) =
      ∫⁻ y in s k, ProbabilityTheory.gaussianPDF 0 1 y ∂volume by
    unfold stdGauss
    rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ (hs k)]]
  rw [← lintegral_indicator (hs k)]
  congr 1
  ext y
  by_cases hy : y ∈ s k
  · simp [ProbabilityTheory.gaussianPDF, Set.indicator_of_mem hy]
  · simp [Set.indicator_of_notMem hy]

private lemma measurePreserving_mulVec_stdGaussVec {p : ℕ}
    {Q : Matrix (Fin p) (Fin p) ℝ} (hQ2 : Qᵀ * Q = 1) :
    MeasurePreserving Q.mulVec (stdGaussVec p) (stdGaussVec p) := by
  have hmeas : Measurable Q.mulVec := (Matrix.toLin' Q).continuous_of_finiteDimensional.measurable
  refine ⟨hmeas, ?_⟩
  have hdet_sq : Q.det ^ 2 = 1 := by
    calc
      Q.det ^ 2 = Qᵀ.det * Q.det := by rw [Matrix.det_transpose, pow_two]
      _ = (Qᵀ * Q).det := (Matrix.det_mul Qᵀ Q).symm
      _ = 1 := by rw [hQ2, Matrix.det_one]
  have habs_det : |Q.det| = 1 := by
    have : |Q.det| ^ 2 = 1 := by simpa [sq_abs] using hdet_sq
    nlinarith [abs_nonneg Q.det]
  have hdet_ne : Q.det ≠ 0 := by
    intro h0; rw [h0, abs_zero] at habs_det; norm_num at habs_det
  have hvol : Measure.map Q.mulVec (volume : Measure (Fin p → ℝ)) = volume := by
    have h := Real.map_matrix_volume_pi_eq_smul_volume_pi hdet_ne
    have hinv : |Q.det⁻¹| = 1 := by rw [abs_inv, habs_det, inv_one]
    have hlin : (⇑(Matrix.toLin' Q)) = Q.mulVec := rfl
    rw [hlin, hinv] at h
    simpa using h
  have hnorm : ∀ x : Fin p → ℝ, ∑ k : Fin p, (Q.mulVec x k) ^ 2 = ∑ k : Fin p, (x k) ^ 2 := by
    intro x
    have h1 : (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ x := by
      calc
        (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) = ((Q *ᵥ x) ᵥ* Q) ⬝ᵥ x := Matrix.dotProduct_mulVec (Q *ᵥ x) Q x
        _ = (Qᵀ *ᵥ (Q *ᵥ x)) ⬝ᵥ x := by rw [Matrix.mulVec_transpose]
        _ = ((Qᵀ * Q) *ᵥ x) ⬝ᵥ x := by rw [Matrix.mulVec_mulVec]
        _ = x ⬝ᵥ x := by rw [hQ2, Matrix.one_mulVec]
    simpa [dotProduct, pow_two] using h1
  have hdens : ∀ x : Fin p → ℝ,
      (∏ k : Fin p, ProbabilityTheory.gaussianPDF 0 1 (Q.mulVec x k)) =
      (∏ k : Fin p, ProbabilityTheory.gaussianPDF 0 1 (x k)) := by
    intro x
    have hrewrite : ∀ v : Fin p → ℝ,
        (∏ k : Fin p, ProbabilityTheory.gaussianPDF 0 1 (v k)) =
        ENNReal.ofReal ((√(2 * Real.pi))⁻¹ ^ p * Real.exp (-(∑ k : Fin p, (v k) ^ 2) / 2)) := by
      intro v
      simp only [ProbabilityTheory.gaussianPDF, ProbabilityTheory.gaussianPDFReal,
        NNReal.coe_one, mul_one, sub_zero]
      rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ => by positivity)]
      congr 1
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_sum]
      congr 2
      rw [← Finset.sum_div, ← Finset.sum_neg_distrib]
    rw [hrewrite (Q.mulVec x), hrewrite x, hnorm x]
  have hdens_meas : Measurable (fun x : Fin p → ℝ =>
      ∏ k : Fin p, ProbabilityTheory.gaussianPDF 0 1 (x k)) :=
    Finset.measurable_prod _ fun k _ =>
      (ProbabilityTheory.measurable_gaussianPDF 0 1).comp (measurable_pi_apply k)
  ext E hE
  rw [Measure.map_apply hmeas hE, stdGaussVec_eq_withDensity,
    withDensity_apply _ (hmeas hE), withDensity_apply _ hE]
  calc
    ∫⁻ x in Q.mulVec ⁻¹' E, (∏ k : Fin p, ProbabilityTheory.gaussianPDF 0 1 (x k)) ∂volume
        = ∫⁻ x in Q.mulVec ⁻¹' E,
            (∏ k : Fin p, ProbabilityTheory.gaussianPDF 0 1 (Q.mulVec x k)) ∂volume := by
          refine setLIntegral_congr_fun (hmeas hE) fun x _ => (hdens x).symm
    _ = ∫⁻ y in E, (∏ k : Fin p, ProbabilityTheory.gaussianPDF 0 1 (y k)) ∂(Measure.map Q.mulVec volume) :=
          (MeasureTheory.setLIntegral_map hE hdens_meas hmeas).symm
    _ = ∫⁻ y in E, (∏ k : Fin p, ProbabilityTheory.gaussianPDF 0 1 (y k)) ∂volume := by rw [hvol]

private lemma integral_comp_mulVec_stdGaussVec {p : ℕ}
    {Q : Matrix (Fin p) (Fin p) ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (f : (Fin p → ℝ) → ℝ) :
    ∫ z : Fin p → ℝ, f (Q.mulVec z) ∂stdGaussVec p =
      ∫ z : Fin p → ℝ, f z ∂stdGaussVec p := by
  let e : (Fin p → ℝ) ≃ᵐ (Fin p → ℝ) :=
    { toFun := Q.mulVec
      invFun := Qᵀ.mulVec
      left_inv := fun x => by simp [Matrix.mulVec_mulVec, hQ2]
      right_inv := fun x => by simp [Matrix.mulVec_mulVec, hQ1]
      measurable_toFun := (Matrix.toLin' Q).continuous_of_finiteDimensional.measurable
      measurable_invFun := (Matrix.toLin' Qᵀ).continuous_of_finiteDimensional.measurable }
  exact (measurePreserving_mulVec_stdGaussVec hQ2).integral_comp' (f := e) f

private lemma integral_prod_rows_stdGaussianPi {n p : ℕ}
    (g : Fin n → (Fin p → ℝ) → ℝ) :
    ∫ ω : (Fin n × Fin p) → ℝ, (∏ i : Fin n, g i (fun k => ω (i, k))) ∂OMA.S_mo_295479.stdGaussianPi n p =
      ∏ i : Fin n, ∫ z : Fin p → ℝ, g i z ∂stdGaussVec p := by
  let e : (Fin n → Fin p → ℝ) ≃ᵐ ((Fin n × Fin p) → ℝ) :=
    { toFun := fun X x => X x.1 x.2
      invFun := fun ω i k => ω (i, k)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      measurable_toFun := measurable_pi_lambda _ fun x =>
        (measurable_pi_apply x.2).comp (measurable_pi_apply x.1)
      measurable_invFun := measurable_pi_lambda _ fun i =>
        measurable_pi_lambda _ fun k => measurable_pi_apply (i, k) }
  have hmp : MeasurePreserving e (Measure.pi (fun _ : Fin n => stdGaussVec p))
      (OMA.S_mo_295479.stdGaussianPi n p) := by
    refine ⟨e.measurable, ?_⟩
    symm
    unfold OMA.S_mo_295479.stdGaussianPi
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hs)]
    have hpre : e ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun i : Fin n => Set.univ.pi (fun k : Fin p => s (i, k))) := by
      ext X
      simp [e, Prod.forall]
    rw [hpre, Measure.pi_pi]
    simp_rw [stdGaussVec, Measure.pi_pi]
    exact (Fintype.prod_prod_type (fun x : Fin n × Fin p => stdGauss (s x))).symm
  have hcomp := hmp.integral_comp' (f := e) (fun ω => ∏ i : Fin n, g i (fun k => ω (i, k)))
  rw [← hcomp]
  exact MeasureTheory.integral_fintype_prod_eq_prod g

private lemma dotProduct_mulVec_transpose {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) (u v : Fin p → ℝ) :
    u ⬝ᵥ (M *ᵥ v) = (Mᵀ *ᵥ u) ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

private lemma single_row_mgf {p : ℕ} (A T : Matrix (Fin p) (Fin p) ℝ)
    (hT : Tᵀ = T) (hpd : (1 - 2 • (Aᵀ * T * A)).PosDef) (μ : Fin p → ℝ) :
    ∫ z : Fin p → ℝ,
        Real.exp ((μ + A.mulVec z) ⬝ᵥ (T.mulVec (μ + A.mulVec z))) ∂stdGaussVec p =
      (Matrix.det (1 - 2 • (A * Aᵀ * T))) ^ (-(1 : ℝ) / 2) *
        Real.exp (μ ⬝ᵥ (((1 - 2 • (T * (A * Aᵀ)))⁻¹ * T).mulVec μ)) := by
  let B : Matrix (Fin p) (Fin p) ℝ := Aᵀ * T * A
  have hB_herm : B.IsHermitian := by
    change Bᵀ = B
    dsimp only [B]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hT, Matrix.mul_assoc]
  obtain ⟨Q, d, hQ1, hQ2, hB_eq, _, _⟩ := real_spectral_decomp hB_herm
  have h12B_eq : 1 - 2 • B = Q * Matrix.diagonal (fun k => 1 - 2 * d k) * Qᵀ := by
    rw [hB_eq, conj_one_sub_two_smul hQ1, one_sub_two_smul_diagonal]
  have hd_pos : ∀ k : Fin p, 0 < 1 - 2 * d k := by
    intro k
    have hdiag_pd : (Matrix.diagonal (fun k => 1 - 2 * d k)).PosDef := by
      have hconj : Qᵀ * (1 - 2 • B) * Q = Matrix.diagonal (fun k => 1 - 2 * d k) := by
        calc
          Qᵀ * (1 - 2 • B) * Q
              = (Qᵀ * Q) * Matrix.diagonal (fun k => 1 - 2 * d k) * (Qᵀ * Q) := by
                rw [h12B_eq]; simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun k => 1 - 2 * d k) := by rw [hQ2, Matrix.one_mul, Matrix.mul_one]
      rw [← hconj]
      exact posDef_conj_of_inv hpd hQ2
    have hne : (Pi.single k (1 : ℝ) : Fin p → ℝ) ≠ 0 := by
      intro h0; have := congrFun h0 k; simp at this
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hdiag_pd).2 hne
    simpa [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply] using hpos
  let b : Fin p → ℝ := Qᵀ.mulVec (Aᵀ.mulVec (T.mulVec μ))
  have hquad_exp : ∀ w : Fin p → ℝ,
      (μ + A.mulVec (Q.mulVec w)) ⬝ᵥ (T.mulVec (μ + A.mulVec (Q.mulVec w))) =
        μ ⬝ᵥ (T.mulVec μ) + ∑ k : Fin p, (2 * b k * w k + d k * (w k) ^ 2) := by
    intro w
    set v := A.mulVec (Q.mulVec w)
    have hcross : v ⬝ᵥ (T.mulVec μ) = μ ⬝ᵥ (T.mulVec v) := by
      rw [dotProduct_mulVec_transpose, hT, dotProduct_comm]
    have hlin : v ⬝ᵥ (T.mulVec μ) = b ⬝ᵥ w := by
      dsimp only [v, b]
      calc
        (A *ᵥ (Q *ᵥ w)) ⬝ᵥ (T *ᵥ μ) = (T *ᵥ μ) ⬝ᵥ (A *ᵥ (Q *ᵥ w)) := dotProduct_comm _ _
        _ = (Aᵀ *ᵥ (T *ᵥ μ)) ⬝ᵥ (Q *ᵥ w) := dotProduct_mulVec_transpose A _ _
        _ = (Qᵀ *ᵥ (Aᵀ *ᵥ (T *ᵥ μ))) ⬝ᵥ w := dotProduct_mulVec_transpose Q _ _
    have hq : v ⬝ᵥ (T.mulVec v) = w ⬝ᵥ (Matrix.diagonal d *ᵥ w) := by
      dsimp only [v]
      calc
        (A *ᵥ (Q *ᵥ w)) ⬝ᵥ (T *ᵥ (A *ᵥ (Q *ᵥ w)))
            = (T *ᵥ (A *ᵥ (Q *ᵥ w))) ⬝ᵥ (A *ᵥ (Q *ᵥ w)) := dotProduct_comm _ _
        _ = (Aᵀ *ᵥ (T *ᵥ (A *ᵥ (Q *ᵥ w)))) ⬝ᵥ (Q *ᵥ w) := dotProduct_mulVec_transpose A _ _
        _ = (Qᵀ *ᵥ (Aᵀ *ᵥ (T *ᵥ (A *ᵥ (Q *ᵥ w))))) ⬝ᵥ w := dotProduct_mulVec_transpose Q _ _
        _ = ((Qᵀ * B * Q) *ᵥ w) ⬝ᵥ w := by
              simp only [B, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (Matrix.diagonal d *ᵥ w) ⬝ᵥ w := by
              have hQBQ : Qᵀ * B * Q = Matrix.diagonal d := by
                calc
                  Qᵀ * B * Q = (Qᵀ * Q) * Matrix.diagonal d * (Qᵀ * Q) := by
                    rw [hB_eq]; simp only [Matrix.mul_assoc]
                  _ = Matrix.diagonal d := by rw [hQ2, Matrix.one_mul, Matrix.mul_one]
              rw [hQBQ]
        _ = w ⬝ᵥ (Matrix.diagonal d *ᵥ w) := dotProduct_comm _ _
    have hsum : 2 * (b ⬝ᵥ w) + w ⬝ᵥ (Matrix.diagonal d *ᵥ w) =
        ∑ k : Fin p, (2 * b k * w k + d k * (w k) ^ 2) := by
      simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    calc
      (μ + v) ⬝ᵥ (T *ᵥ (μ + v))
          = μ ⬝ᵥ (T *ᵥ μ) + μ ⬝ᵥ (T *ᵥ v) + v ⬝ᵥ (T *ᵥ μ) + v ⬝ᵥ (T *ᵥ v) := by
            rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]; ring
      _ = μ ⬝ᵥ (T *ᵥ μ) + (2 * (b ⬝ᵥ w) + w ⬝ᵥ (Matrix.diagonal d *ᵥ w)) := by
            rw [← hcross, hlin, hq]; ring
      _ = μ ⬝ᵥ (T *ᵥ μ) + ∑ k : Fin p, (2 * b k * w k + d k * (w k) ^ 2) := by rw [hsum]
  rw [← integral_comp_mulVec_stdGaussVec hQ1 hQ2]
  have hfun : (fun w : Fin p → ℝ =>
      Real.exp ((μ + A.mulVec (Q.mulVec w)) ⬝ᵥ (T.mulVec (μ + A.mulVec (Q.mulVec w))))) =
      fun w => Real.exp (μ ⬝ᵥ (T.mulVec μ)) *
        ∏ k : Fin p, (fun k (y : ℝ) => Real.exp (2 * b k * y + d k * y ^ 2)) k (w k) := by
    ext w
    rw [hquad_exp w, Real.exp_add, Real.exp_sum]
  rw [hfun, integral_const_mul]
  unfold stdGaussVec
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun k (y : ℝ) => Real.exp (2 * b k * y + d k * y ^ 2))]
  simp_rw [integral_exp_quad_stdGauss (hd_pos _)]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  have hdet_eq : Matrix.det ((1 : Matrix (Fin p) (Fin p) ℝ) - 2 • (A * Aᵀ * T)) =
      ∏ k : Fin p, (1 - 2 * d k) := by
    have hwa : Matrix.det ((1 : Matrix (Fin p) (Fin p) ℝ) - 2 • (A * Aᵀ * T)) =
        Matrix.det ((1 : Matrix (Fin p) (Fin p) ℝ) - 2 • B) := by
      rw [two_smul_eq_real_smul, two_smul_eq_real_smul]
      have h1 : (1 : Matrix (Fin p) (Fin p) ℝ) - (2 : ℝ) • (A * Aᵀ * T) =
          1 + A * ((-2 : ℝ) • (Aᵀ * T)) := by
        simp [Matrix.mul_assoc, sub_eq_add_neg, neg_smul]
      have h2 : (1 : Matrix (Fin p) (Fin p) ℝ) - (2 : ℝ) • B =
          1 + ((-2 : ℝ) • (Aᵀ * T)) * A := by
        simp [B, Matrix.mul_assoc, sub_eq_add_neg, neg_smul]
      rw [h1, h2, Matrix.det_one_add_mul_comm]
    rw [hwa, h12B_eq, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hQ1,
      Matrix.det_one, one_mul, Matrix.det_diagonal]
  have hdet_pow : (∏ k : Fin p, (1 - 2 * d k) ^ (-(1 : ℝ) / 2)) =
      (Matrix.det (1 - 2 • (A * Aᵀ * T))) ^ (-(1 : ℝ) / 2) := by
    rw [hdet_eq, Real.finsetProd_rpow _ _ (fun k _ => (hd_pos k).le)]
  let Dinv : Matrix (Fin p) (Fin p) ℝ := Matrix.diagonal (fun k => (1 - 2 * d k)⁻¹)
  have h12B_inv : (1 - 2 • B)⁻¹ = Q * Dinv * Qᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [h12B_eq]
    have hDD : Matrix.diagonal (fun k => 1 - 2 * d k) * Dinv = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (hd_pos i).ne']
      · simp [hij]
    calc
      (Q * Matrix.diagonal (fun k => 1 - 2 * d k) * Qᵀ) * (Q * Dinv * Qᵀ)
          = Q * (Matrix.diagonal (fun k => 1 - 2 * d k) * (Qᵀ * Q) * Dinv) * Qᵀ := by
            simp only [Matrix.mul_assoc]
      _ = Q * (Matrix.diagonal (fun k => 1 - 2 * d k) * Dinv) * Qᵀ := by rw [hQ2, Matrix.mul_one]
      _ = 1 := by rw [hDD, Matrix.mul_one, hQ1]
  have h12B_mul_inv : (1 - 2 • B) * (1 - 2 • B)⁻¹ = 1 := by
    have hdet_pos : 0 < (1 - 2 • B).det := by
      rw [h12B_eq, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hQ1,
        Matrix.det_one, one_mul, Matrix.det_diagonal]
      exact Finset.prod_pos fun k _ => hd_pos k
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_pos.ne')
  have h12TS_det_pos : 0 < (1 - 2 • (T * (A * Aᵀ))).det := by
    have htr : ((1 : Matrix (Fin p) (Fin p) ℝ) - 2 • (T * (A * Aᵀ)))ᵀ =
        1 - 2 • (A * Aᵀ * T) := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_transpose, hT]
    rw [← Matrix.det_transpose, htr, hdet_eq]
    exact Finset.prod_pos fun k _ => hd_pos k
  have hmat_id : T + (2 : ℝ) • (T * A * (1 - 2 • B)⁻¹ * Aᵀ * T) =
      (1 - 2 • (T * (A * Aᵀ)))⁻¹ * T := by
    have hleft : (1 - 2 • (T * (A * Aᵀ))) * (T + (2 : ℝ) • (T * A * (1 - 2 • B)⁻¹ * Aᵀ * T)) = T := by
      have h12B_real : ((1 : Matrix (Fin p) (Fin p) ℝ) - (2 : ℝ) • B) * (1 - 2 • B)⁻¹ = 1 := by
        rwa [← two_smul_eq_real_smul]
      rw [two_smul_eq_real_smul]
      calc
        ((1 : Matrix (Fin p) (Fin p) ℝ) - (2 : ℝ) • (T * (A * Aᵀ))) *
            (T + (2 : ℝ) • (T * A * (1 - 2 • B)⁻¹ * Aᵀ * T))
            = T - (2 : ℝ) • (T * A * Aᵀ * T) +
              (2 : ℝ) • (T * A * (((1 : Matrix (Fin p) (Fin p) ℝ) - (2 : ℝ) • B) *
                (1 - 2 • B)⁻¹) * Aᵀ * T) := by
              simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_sub,
                Matrix.smul_mul, Matrix.mul_smul, smul_sub, Matrix.mul_assoc, B]
        _ = T - (2 : ℝ) • (T * A * Aᵀ * T) + (2 : ℝ) • (T * A * Aᵀ * T) := by
              rw [h12B_real, Matrix.mul_one]
        _ = T := by abel
    have hinv_left := Matrix.nonsing_inv_mul (1 - 2 • (T * (A * Aᵀ)))
      (isUnit_iff_ne_zero.mpr h12TS_det_pos.ne')
    calc
      T + (2 : ℝ) • (T * A * (1 - 2 • B)⁻¹ * Aᵀ * T)
          = ((1 - 2 • (T * (A * Aᵀ)))⁻¹ * (1 - 2 • (T * (A * Aᵀ)))) *
              (T + (2 : ℝ) • (T * A * (1 - 2 • B)⁻¹ * Aᵀ * T)) := by rw [hinv_left, Matrix.one_mul]
      _ = (1 - 2 • (T * (A * Aᵀ)))⁻¹ * T := by rw [Matrix.mul_assoc, hleft]
  have hexp_eq : μ ⬝ᵥ (T *ᵥ μ) + ∑ k : Fin p, 2 * b k ^ 2 / (1 - 2 * d k) =
      μ ⬝ᵥ (((1 - 2 • (T * (A * Aᵀ)))⁻¹ * T) *ᵥ μ) := by
    have hsum_b : ∑ k : Fin p, 2 * b k ^ 2 / (1 - 2 * d k) =
        2 * (b ⬝ᵥ (Dinv *ᵥ b)) := by
      simp only [Dinv, dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hbDb : b ⬝ᵥ (Dinv *ᵥ b) = μ ⬝ᵥ ((T * A * (1 - 2 • B)⁻¹ * Aᵀ * T) *ᵥ μ) := by
      dsimp only [b]
      calc
        (Qᵀ *ᵥ (Aᵀ *ᵥ (T *ᵥ μ))) ⬝ᵥ (Dinv *ᵥ (Qᵀ *ᵥ (Aᵀ *ᵥ (T *ᵥ μ))))
            = (Dinv *ᵥ (Qᵀ *ᵥ (Aᵀ *ᵥ (T *ᵥ μ)))) ⬝ᵥ (Qᵀ *ᵥ (Aᵀ *ᵥ (T *ᵥ μ))) := dotProduct_comm _ _
        _ = (Q *ᵥ (Dinv *ᵥ (Qᵀ *ᵥ (Aᵀ *ᵥ (T *ᵥ μ))))) ⬝ᵥ (Aᵀ *ᵥ (T *ᵥ μ)) := by
              rw [dotProduct_mulVec_transpose Qᵀ, Matrix.transpose_transpose]
        _ = (A *ᵥ (Q *ᵥ (Dinv *ᵥ (Qᵀ *ᵥ (Aᵀ *ᵥ (T *ᵥ μ)))))) ⬝ᵥ (T *ᵥ μ) := by
              rw [dotProduct_mulVec_transpose Aᵀ, Matrix.transpose_transpose]
        _ = (T *ᵥ (A *ᵥ (Q *ᵥ (Dinv *ᵥ (Qᵀ *ᵥ (Aᵀ *ᵥ (T *ᵥ μ))))))) ⬝ᵥ μ := by
              rw [dotProduct_mulVec_transpose T, hT]
        _ = ((T * A * (1 - 2 • B)⁻¹ * Aᵀ * T) *ᵥ μ) ⬝ᵥ μ := by
              rw [h12B_inv]
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = μ ⬝ᵥ ((T * A * (1 - 2 • B)⁻¹ * Aᵀ * T) *ᵥ μ) := dotProduct_comm _ _
    rw [hsum_b, hbDb, ← hmat_id, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
  calc
    Real.exp (μ ⬝ᵥ (T *ᵥ μ)) *
        ((∏ k : Fin p, (1 - 2 * d k) ^ (-(1 : ℝ) / 2)) *
          Real.exp (∑ k : Fin p, 2 * b k ^ 2 / (1 - 2 * d k)))
        = (∏ k : Fin p, (1 - 2 * d k) ^ (-(1 : ℝ) / 2)) *
            Real.exp (μ ⬝ᵥ (T *ᵥ μ) + ∑ k : Fin p, 2 * b k ^ 2 / (1 - 2 * d k)) := by
          rw [Real.exp_add]; ring
    _ = (Matrix.det (1 - 2 • (A * Aᵀ * T))) ^ (-(1 : ℝ) / 2) *
          Real.exp (μ ⬝ᵥ (((1 - 2 • (T * (A * Aᵀ)))⁻¹ * T) *ᵥ μ)) := by
          rw [hdet_pow, hexp_eq]

private lemma part2_mgf (n p : ℕ) (M : Matrix (Fin n) (Fin p) ℝ)
    (A T : Matrix (Fin p) (Fin p) ℝ) (hT : Tᵀ = T)
    (hpd : (1 - 2 • (Aᵀ * T * A)).PosDef) :
    ∫ ω, Real.exp (Matrix.trace (T * OMA.S_mo_295479.ncWishart n p M A ω))
        ∂OMA.S_mo_295479.stdGaussianPi n p =
      OMA.S_mo_295479.ncWishartMGF (A * Aᵀ) (Mᵀ * M) (n : ℝ) T := by
  let rowM : Fin n → Fin p → ℝ := fun i j => M i j
  have htrace_vecMulVec : ∀ x : Fin p → ℝ,
      Matrix.trace (T * Matrix.vecMulVec x x) = x ⬝ᵥ (T *ᵥ x) := by
    intro x
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  let g : Fin n → (Fin p → ℝ) → ℝ := fun i z =>
    Real.exp ((rowM i + A.mulVec z) ⬝ᵥ (T.mulVec (rowM i + A.mulVec z)))
  have hfun : (fun ω : (Fin n × Fin p) → ℝ =>
      Real.exp (Matrix.trace (T * OMA.S_mo_295479.ncWishart n p M A ω))) =
      fun ω => ∏ i : Fin n, g i (fun k => ω (i, k)) := by
    ext ω
    unfold OMA.S_mo_295479.ncWishart
    rw [Matrix.mul_sum, Matrix.trace_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [htrace_vecMulVec]
    rfl
  rw [hfun, integral_prod_rows_stdGaussianPi g]
  have hsingle : ∀ i : Fin n,
      ∫ z : Fin p → ℝ, g i z ∂stdGaussVec p =
        (Matrix.det (1 - 2 • (A * Aᵀ * T))) ^ (-(1 : ℝ) / 2) *
          Real.exp (rowM i ⬝ᵥ (((1 - 2 • (T * (A * Aᵀ)))⁻¹ * T).mulVec (rowM i))) :=
    fun i => single_row_mgf A T hT hpd (rowM i)
  simp_rw [hsingle]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  have hdet_pos : 0 < Matrix.det ((1 : Matrix (Fin p) (Fin p) ℝ) - 2 • (A * Aᵀ * T)) := by
    have hwa : Matrix.det ((1 : Matrix (Fin p) (Fin p) ℝ) - 2 • (A * Aᵀ * T)) =
        Matrix.det ((1 : Matrix (Fin p) (Fin p) ℝ) - 2 • (Aᵀ * T * A)) := by
      rw [two_smul_eq_real_smul, two_smul_eq_real_smul]
      have h1 : (1 : Matrix (Fin p) (Fin p) ℝ) - (2 : ℝ) • (A * Aᵀ * T) =
          1 + A * ((-2 : ℝ) • (Aᵀ * T)) := by
        simp [Matrix.mul_assoc, sub_eq_add_neg, neg_smul]
      have h2 : (1 : Matrix (Fin p) (Fin p) ℝ) - (2 : ℝ) • (Aᵀ * T * A) =
          1 + ((-2 : ℝ) • (Aᵀ * T)) * A := by
        simp [Matrix.mul_assoc, sub_eq_add_neg, neg_smul]
      rw [h1, h2, Matrix.det_one_add_mul_comm]
    rw [hwa]
    exact hpd.det_pos
  have hpow : ((Matrix.det ((1 : Matrix (Fin p) (Fin p) ℝ) - 2 • (A * Aᵀ * T))) ^ (-(1 : ℝ) / 2)) ^ n =
      (Matrix.det ((1 : Matrix (Fin p) (Fin p) ℝ) - 2 • (A * Aᵀ * T))) ^ (-(n : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hdet_pos.le]
    congr 1
    ring
  have htr_sum : ∑ i : Fin n, rowM i ⬝ᵥ (((1 - 2 • (T * (A * Aᵀ)))⁻¹ * T) *ᵥ rowM i) =
      Matrix.trace ((1 - 2 • (T * (A * Aᵀ)))⁻¹ * T * (Mᵀ * M)) := by
    set C := (1 - 2 • (T * (A * Aᵀ)))⁻¹ * T
    simp only [rowM, dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.transpose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hpow, htr_sum]
  rfl

/-! ### Part 3: Scalar Case (`p = 1`) — Exact Poisson Mixture of Central `χ²` -/

private lemma part3_scalar (n σ lam t : ℝ) (hσ : 0 < σ) (hlam : 0 ≤ lam) (ht : 2 * σ * t < 1) :
    (∀ k : ℕ, 0 ≤ Real.exp (-lam / (2 * σ)) * (lam / (2 * σ)) ^ k / (k.factorial : ℝ)) ∧
    HasSum (fun k : ℕ =>
      Real.exp (-lam / (2 * σ)) * (lam / (2 * σ)) ^ k / (k.factorial : ℝ)) 1 ∧
    HasSum (fun k : ℕ =>
      (Real.exp (-lam / (2 * σ)) * (lam / (2 * σ)) ^ k / (k.factorial : ℝ)) *
        (1 - 2 * σ * t) ^ (-(n + 2 * (k : ℝ)) / 2))
      ((1 - 2 * σ * t) ^ (-n / 2) * Real.exp (lam * t / (1 - 2 * σ * t))) ∧
    HasSum (fun k : ℕ =>
      (Real.exp (-lam / (2 * σ)) * (lam / (2 * σ)) ^ k / (k.factorial : ℝ)) *
        OMA.S_mo_295479.centralWishartMGF (Matrix.of fun (_ _ : Fin 1) => σ) (n + 2 * (k : ℝ))
          (Matrix.of fun (_ _ : Fin 1) => t))
      (OMA.S_mo_295479.ncWishartMGF (Matrix.of fun (_ _ : Fin 1) => σ)
        (Matrix.of fun (_ _ : Fin 1) => lam) n (Matrix.of fun (_ _ : Fin 1) => t)) := by
  have hu : 0 < 1 - 2 * σ * t := by linarith
  have h1 : ∀ k : ℕ, 0 ≤ Real.exp (-lam / (2 * σ)) * (lam / (2 * σ)) ^ k / (k.factorial : ℝ) := by
    intro k
    have hbase : 0 ≤ lam / (2 * σ) := div_nonneg hlam (by positivity)
    positivity
  have h2 : HasSum (fun k : ℕ =>
      Real.exp (-lam / (2 * σ)) * (lam / (2 * σ)) ^ k / (k.factorial : ℝ)) 1 := by
    have hexp : HasSum (fun k : ℕ => (lam / (2 * σ)) ^ k / (k.factorial : ℝ))
        (Real.exp (lam / (2 * σ))) := by
      simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (lam / (2 * σ))
    have hmul := hexp.mul_left (Real.exp (-lam / (2 * σ)))
    have hval : Real.exp (-lam / (2 * σ)) * Real.exp (lam / (2 * σ)) = 1 := by
      rw [← Real.exp_add]
      have : -lam / (2 * σ) + lam / (2 * σ) = 0 := by ring
      rw [this, Real.exp_zero]
    rw [hval] at hmul
    refine hmul.congr_fun fun k => by ring
  have h3 : HasSum (fun k : ℕ =>
      (Real.exp (-lam / (2 * σ)) * (lam / (2 * σ)) ^ k / (k.factorial : ℝ)) *
        (1 - 2 * σ * t) ^ (-(n + 2 * (k : ℝ)) / 2))
      ((1 - 2 * σ * t) ^ (-n / 2) * Real.exp (lam * t / (1 - 2 * σ * t))) := by
    set u : ℝ := 1 - 2 * σ * t
    have hexp : HasSum (fun k : ℕ => (lam / (2 * σ) * u⁻¹) ^ k / (k.factorial : ℝ))
        (Real.exp (lam / (2 * σ) * u⁻¹)) := by
      simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (lam / (2 * σ) * u⁻¹)
    have hmul := hexp.mul_left (u ^ (-n / 2) * Real.exp (-lam / (2 * σ)))
    have hrhs : u ^ (-n / 2) * Real.exp (-lam / (2 * σ)) * Real.exp (lam / (2 * σ) * u⁻¹) =
        u ^ (-n / 2) * Real.exp (lam * t / u) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      have hσ0 : σ ≠ 0 := hσ.ne'
      have hu0 : u ≠ 0 := hu.ne'
      dsimp only [u] at hu0 ⊢
      field_simp [hσ0, hu0]
      ring
    rw [hrhs] at hmul
    refine hmul.congr_fun fun k => ?_
    have hpow : u ^ (-(n + 2 * (k : ℝ)) / 2) = u ^ (-n / 2) * (u⁻¹) ^ k := by
      have hex : -(n + 2 * (k : ℝ)) / 2 = (-n / 2) + -(k : ℝ) := by ring
      rw [hex, Real.rpow_add hu, Real.rpow_neg hu.le, Real.rpow_natCast, inv_pow]
    rw [hpow, mul_pow]
    ring
  have h4 : HasSum (fun k : ℕ =>
      (Real.exp (-lam / (2 * σ)) * (lam / (2 * σ)) ^ k / (k.factorial : ℝ)) *
        OMA.S_mo_295479.centralWishartMGF (Matrix.of fun (_ _ : Fin 1) => σ) (n + 2 * (k : ℝ))
          (Matrix.of fun (_ _ : Fin 1) => t))
      (OMA.S_mo_295479.ncWishartMGF (Matrix.of fun (_ _ : Fin 1) => σ)
        (Matrix.of fun (_ _ : Fin 1) => lam) n (Matrix.of fun (_ _ : Fin 1) => t)) := by
    have hdet1 : Matrix.det (1 - 2 • ((Matrix.of fun (_ _ : Fin 1) => σ) *
        (Matrix.of fun (_ _ : Fin 1) => t))) = 1 - 2 * σ * t := by
      rw [two_smul_eq_real_smul, Matrix.det_fin_one]
      simp [Matrix.mul_apply, mul_assoc]
    have hinv1 : (1 - 2 • ((Matrix.of fun (_ _ : Fin 1) => t) *
        (Matrix.of fun (_ _ : Fin 1) => σ)))⁻¹ =
        Matrix.of fun (_ _ : Fin 1) => (1 - 2 * σ * t)⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [two_smul_eq_real_smul]
      ext i j
      have hi : i = 0 := Subsingleton.elim i 0
      have hj : j = 0 := Subsingleton.elim j 0
      subst hi; subst hj
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply,
        Matrix.of_apply, smul_eq_mul, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton]
      rw [show (1 : ℝ) - 2 * (t * σ) = 1 - 2 * σ * t by ring]
      exact mul_inv_cancel₀ hu.ne'
    have htr1 : Matrix.trace ((1 - 2 • ((Matrix.of fun (_ _ : Fin 1) => t) *
        (Matrix.of fun (_ _ : Fin 1) => σ)))⁻¹ *
        (Matrix.of fun (_ _ : Fin 1) => t) *
        (Matrix.of fun (_ _ : Fin 1) => lam)) = lam * t / (1 - 2 * σ * t) := by
      rw [hinv1]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      ring
    have hnc : OMA.S_mo_295479.ncWishartMGF (Matrix.of fun (_ _ : Fin 1) => σ)
        (Matrix.of fun (_ _ : Fin 1) => lam) n (Matrix.of fun (_ _ : Fin 1) => t) =
        (1 - 2 * σ * t) ^ (-n / 2) * Real.exp (lam * t / (1 - 2 * σ * t)) := by
      unfold OMA.S_mo_295479.ncWishartMGF
      rw [hdet1, htr1]
    rw [hnc]
    refine h3.congr_fun fun k => ?_
    unfold OMA.S_mo_295479.centralWishartMGF
    rw [hdet1]
  exact ⟨h1, h2, h3, h4⟩

/-! ### Part 4: Multivariate Case (`p ≥ 2`) — Universal Impossibility Theorem -/

private lemma part4_impossibility (p : ℕ) (hp : 2 ≤ p) (n : ℝ)
    (S Ω : Matrix (Fin p) (Fin p) ℝ) (hS : S.PosDef) (hΩ : Ω.PosSemidef) (hΩ0 : Ω ≠ 0)
    (δ : ℝ) (hδ : 0 < δ) :
    (¬ ∃ F : ℝ → ℝ, ∀ T : Matrix (Fin p) (Fin p) ℝ,
      Tᵀ = T → (∀ i j, |T i j| < δ) → (S⁻¹ - 2 • T).PosDef →
      OMA.S_mo_295479.ncWishartMGF S Ω n T = F (Matrix.det (1 - 2 • (S * T)))) ∧
    (¬ ∃ (c m : ℕ → ℝ), ∀ T : Matrix (Fin p) (Fin p) ℝ,
      Tᵀ = T → (∀ i j, |T i j| < δ) → (S⁻¹ - 2 • T).PosDef →
      OMA.S_mo_295479.ncWishartMGF S Ω n T = ∑' k, c k * OMA.S_mo_295479.centralWishartMGF S (m k) T) := by
  have hmain : ¬ ∃ F : ℝ → ℝ, ∀ T : Matrix (Fin p) (Fin p) ℝ,
      Tᵀ = T → (∀ i j, |T i j| < δ) → (S⁻¹ - 2 • T).PosDef →
      OMA.S_mo_295479.ncWishartMGF S Ω n T = F (Matrix.det (1 - 2 • (S * T))) := by
    rintro ⟨F, hF⟩
    -- Spectral square root `R` of `S` (`Rᵀ = R`, `R * R = S`, `Rinv * R = 1`)
    obtain ⟨U, dS, hU1, hU2, hS_eq, hdS_pos_imp, _⟩ := real_spectral_decomp hS.isHermitian
    have hdS_pos : ∀ k : Fin p, 0 < dS k := hdS_pos_imp hS
    let R : Matrix (Fin p) (Fin p) ℝ := U * Matrix.diagonal (fun k => √(dS k)) * Uᵀ
    let Rinv : Matrix (Fin p) (Fin p) ℝ := U * Matrix.diagonal (fun k => (√(dS k))⁻¹) * Uᵀ
    have hR_sym : Rᵀ = R := by
      simp [R, Matrix.transpose_mul, Matrix.mul_assoc]
    have hRinv_sym : Rinvᵀ = Rinv := by
      simp [Rinv, Matrix.transpose_mul, Matrix.mul_assoc]
    have hRR : R * R = S := by
      calc
        R * R = U * (Matrix.diagonal (fun k => √(dS k)) * (Uᵀ * U) *
            Matrix.diagonal (fun k => √(dS k))) * Uᵀ := by
          simp only [R, Matrix.mul_assoc]
        _ = U * Matrix.diagonal dS * Uᵀ := by
          rw [hU2, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          congr 2
          congr 1
          ext k
          exact Real.mul_self_sqrt (hdS_pos k).le
        _ = S := hS_eq.symm
    have hRRinv : R * Rinv = 1 := by
      calc
        R * Rinv = U * (Matrix.diagonal (fun k => √(dS k)) * (Uᵀ * U) *
            Matrix.diagonal (fun k => (√(dS k))⁻¹)) * Uᵀ := by
          simp only [R, Rinv, Matrix.mul_assoc]
        _ = U * 1 * Uᵀ := by
          rw [hU2, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          congr 2
          ext i j
          by_cases hij : i = j
          · subst hij
            simp [mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (hdS_pos i))]
          · simp [hij]
        _ = 1 := by rw [Matrix.mul_one, hU1]
    have hRinvR : Rinv * R = 1 := by
      calc
        Rinv * R = (R * Rinv)ᵀ := by rw [Matrix.transpose_mul, hR_sym, hRinv_sym]
        _ = 1 := by rw [hRRinv, Matrix.transpose_one]
    have hSinv : S⁻¹ = Rinv * Rinv := by
      refine Matrix.inv_eq_right_inv ?_
      calc
        S * (Rinv * Rinv) = R * (R * Rinv) * Rinv := by rw [← hRR]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hRRinv, Matrix.mul_one, hRRinv]
    -- Transformed non-centrality matrix `Ω' = Rinv * Ω * Rinv`
    let Ω' : Matrix (Fin p) (Fin p) ℝ := Rinv * Ω * Rinv
    have hΩ'_psd : Ω'.PosSemidef := by
      have h1 : (Rinvᴴ * Ω * Rinv).PosSemidef := hΩ.conjTranspose_mul_mul_same Rinv
      simpa [Ω', Matrix.conjTranspose_eq_transpose_of_trivial, hRinv_sym] using h1
    have hΩ'_ne : Ω' ≠ 0 := by
      intro h0
      apply hΩ0
      calc
        Ω = (R * Rinv) * Ω * (Rinv * R) := by rw [hRRinv, hRinvR, Matrix.one_mul, Matrix.mul_one]
        _ = R * Ω' * R := by simp only [Ω', Matrix.mul_assoc]
        _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
    obtain ⟨Q, lam, hQ1, hQ2, hΩ'_eq, _, hlam_nn_imp⟩ := real_spectral_decomp hΩ'_psd.isHermitian
    have hlam_nn : ∀ k : Fin p, 0 ≤ lam k := hlam_nn_imp hΩ'_psd
    have hlam_pos_ex : ∃ i₀ : Fin p, 0 < lam i₀ := by
      by_contra hall
      push Not at hall
      apply hΩ'_ne
      have hlam0 : lam = fun _ => 0 := funext fun k => le_antisymm (hall k) (hlam_nn k)
      rw [hΩ'_eq, hlam0, Matrix.diagonal_zero, Matrix.mul_zero, Matrix.zero_mul]
    obtain ⟨i₀, hi₀⟩ := hlam_pos_ex
    -- Pick a second index `i₁ ≠ i₀` using `2 ≤ p`
    have hi₁_ex : ∃ i₁ : Fin p, i₁ ≠ i₀ := by
      by_cases h0 : i₀ = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by rw [h0]; simp [Fin.ext_iff]⟩
      · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
    obtain ⟨i₁, hi₁⟩ := hi₁_ex
    -- Construct the 1-parameter determinant-preserving family `T(s)`
    let diagVal (s : ℝ) (k : Fin p) : ℝ :=
      if k = i₀ then s else if k = i₁ then -s / (1 - 2 * s) else 0
    let D (s : ℝ) : Matrix (Fin p) (Fin p) ℝ := Matrix.diagonal (diagVal s)
    let T (s : ℝ) : Matrix (Fin p) (Fin p) ℝ := Rinv * Q * D s * Qᵀ * Rinv
    -- Decompose `T(s) = s • E₀ + (-s / (1 - 2 * s)) • E₁` for an elementary entry bound
    let E₀ : Matrix (Fin p) (Fin p) ℝ :=
      Rinv * Q * Matrix.diagonal (fun k => if k = i₀ then (1 : ℝ) else 0) * Qᵀ * Rinv
    let E₁ : Matrix (Fin p) (Fin p) ℝ :=
      Rinv * Q * Matrix.diagonal (fun k => if k = i₁ then (1 : ℝ) else 0) * Qᵀ * Rinv
    have hT_decomp : ∀ s : ℝ, T s = s • E₀ + (-s / (1 - 2 * s)) • E₁ := by
      intro s
      have hD_decomp : D s =
          s • Matrix.diagonal (fun k => if k = i₀ then (1 : ℝ) else 0) +
          (-s / (1 - 2 * s)) • Matrix.diagonal (fun k => if k = i₁ then (1 : ℝ) else 0) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          by_cases h1 : i = i₀
          · subst h1
            simp [D, diagVal, Ne.symm hi₁]
          · by_cases h2 : i = i₁
            · subst h2
              simp [D, diagVal, hi₁]
            · simp [D, diagVal, h1, h2]
        · simp [D, hij]
      dsimp only [T, E₀, E₁]
      rw [hD_decomp]
      simp [Matrix.mul_add, Matrix.add_mul]
    have hT_sym : ∀ s : ℝ, (T s)ᵀ = T s := by
      intro s
      simp [T, D, Matrix.transpose_mul, hRinv_sym, Matrix.mul_assoc]
    have hT_pd : ∀ s : ℝ, |s| < 1 / 2 → (S⁻¹ - 2 • T s).PosDef := by
      intro s hs
      have h1s : 0 < 1 - 2 * s := by linarith [(abs_lt.mp hs).2]
      have hpos_diag : ∀ k : Fin p, 0 < 1 - 2 * diagVal s k := by
        intro k
        by_cases h1 : k = i₀
        · simp [diagVal, h1, h1s]
        · by_cases h2 : k = i₁
          · subst h2
            simp only [diagVal, hi₁, if_false, if_true]
            have heq : 1 - 2 * (-s / (1 - 2 * s)) = 1 / (1 - 2 * s) := by
              field_simp [h1s.ne']
              ring
            rw [heq]
            positivity
          · simp [diagVal, h1, h2]
      have hmat : S⁻¹ - 2 • T s =
          (Qᵀ * Rinv)ᵀ * Matrix.diagonal (fun k => 1 - 2 * diagVal s k) * (Qᵀ * Rinv) := by
        have htr : (Qᵀ * Rinv)ᵀ = Rinv * Q := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose, hRinv_sym]
        rw [htr, hSinv, two_smul_eq_real_smul]
        have h1_eq : Rinv * Rinv = Rinv * Q * (1 : Matrix (Fin p) (Fin p) ℝ) * Qᵀ * Rinv := by
          calc
            Rinv * Rinv = Rinv * (Q * Qᵀ) * Rinv := by rw [hQ1, Matrix.mul_one]
            _ = Rinv * Q * 1 * Qᵀ * Rinv := by simp only [Matrix.mul_one, Matrix.mul_assoc]
        have hdiag_sub : (1 : Matrix (Fin p) (Fin p) ℝ) - (2 : ℝ) • D s =
            Matrix.diagonal (fun k => 1 - 2 * diagVal s k) := by
          rw [← two_smul_eq_real_smul, one_sub_two_smul_diagonal]
        calc
          Rinv * Rinv - (2 : ℝ) • T s
              = Rinv * Q * 1 * Qᵀ * Rinv - (2 : ℝ) • (Rinv * Q * D s * Qᵀ * Rinv) := by
                rw [← h1_eq]
          _ = Rinv * Q * (1 - (2 : ℝ) • D s) * Qᵀ * Rinv := by
                simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
          _ = Rinv * Q * Matrix.diagonal (fun k => 1 - 2 * diagVal s k) * (Qᵀ * Rinv) := by
                rw [hdiag_sub]; simp only [Matrix.mul_assoc]
      rw [hmat]
      have hinv_prod : (R * Q) * (Qᵀ * Rinv) = 1 := by
        calc
          (R * Q) * (Qᵀ * Rinv) = R * (Q * Qᵀ) * Rinv := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hQ1, Matrix.mul_one, hRRinv]
      exact posDef_conj_of_inv (posDef_diagonal_of_pos hpos_diag) hinv_prod
    have hT_det : ∀ s : ℝ, |s| < 1 / 2 →
        Matrix.det ((1 : Matrix (Fin p) (Fin p) ℝ) - 2 • (S * T s)) = 1 := by
      intro s hs
      have h1s : 1 - 2 * s ≠ 0 := by linarith [(abs_lt.mp hs).2]
      have hST : S * T s = (R * Q) * D s * (Qᵀ * Rinv) := by
        calc
          S * T s = (R * R) * (Rinv * Q * D s * Qᵀ * Rinv) := by rw [← hRR]
          _ = R * (R * Rinv) * Q * D s * Qᵀ * Rinv := by simp only [Matrix.mul_assoc]
          _ = (R * Q) * D s * (Qᵀ * Rinv) := by
                rw [hRRinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      have hinv_prod : (R * Q) * (Qᵀ * Rinv) = 1 := by
        calc
          (R * Q) * (Qᵀ * Rinv) = R * (Q * Qᵀ) * Rinv := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hQ1, Matrix.mul_one, hRRinv]
      rw [hST, conj_one_sub_two_smul hinv_prod, one_sub_two_smul_diagonal]
      rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hinv_prod,
        Matrix.det_one, one_mul, Matrix.det_diagonal]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
      have hi₁_mem : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi₁, Finset.mem_univ i₁⟩
      rw [← Finset.mul_prod_erase _ _ hi₁_mem]
      have hrest : ∏ k ∈ (Finset.univ.erase i₀).erase i₁, (1 - 2 * diagVal s k) = 1 := by
        refine Finset.prod_eq_one fun k hk => ?_
        have hk1 : k ≠ i₁ := (Finset.mem_erase.mp hk).1
        have hk0 : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [diagVal, hk0, hk1]
      rw [hrest, mul_one]
      simp only [diagVal, if_true, hi₁, if_false]
      field_simp [h1s]
      ring
    have hT_trace : ∀ s : ℝ, |s| < 1 / 2 →
        Matrix.trace ((1 - 2 • (T s * S))⁻¹ * T s * Ω) =
          (s / (1 - 2 * s)) * lam i₀ - s * lam i₁ := by
      intro s hs
      have h1s : 1 - 2 * s ≠ 0 := by linarith [(abs_lt.mp hs).2]
      have hTS : T s * S = (Rinv * Q) * D s * (Qᵀ * R) := by
        calc
          T s * S = (Rinv * Q * D s * Qᵀ * Rinv) * (R * R) := by rw [← hRR]
          _ = Rinv * Q * D s * Qᵀ * (Rinv * R) * R := by simp only [Matrix.mul_assoc]
          _ = (Rinv * Q) * D s * (Qᵀ * R) := by
                rw [hRinvR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      have hinv_prod' : (Rinv * Q) * (Qᵀ * R) = 1 := by
        calc
          (Rinv * Q) * (Qᵀ * R) = Rinv * (Q * Qᵀ) * R := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hQ1, Matrix.mul_one, hRinvR]
      have hfact : 1 - 2 • (T s * S) =
          (Rinv * Q) * Matrix.diagonal (fun k => 1 - 2 * diagVal s k) * (Qᵀ * R) := by
        rw [hTS, conj_one_sub_two_smul hinv_prod', one_sub_two_smul_diagonal]
      have hdiag_ne : ∀ k : Fin p, 1 - 2 * diagVal s k ≠ 0 := by
        intro k
        by_cases h1 : k = i₀
        · simp [diagVal, h1, h1s]
        · by_cases h2 : k = i₁
          · subst h2
            simp only [diagVal, hi₁, if_false, if_true]
            have heq : 1 - 2 * (-s / (1 - 2 * s)) = 1 / (1 - 2 * s) := by
              field_simp [h1s]; ring
            rw [heq]
            exact one_div_ne_zero h1s
          · simp [diagVal, h1, h2]
      let Dinv : Matrix (Fin p) (Fin p) ℝ := Matrix.diagonal (fun k => (1 - 2 * diagVal s k)⁻¹)
      have hinv : (1 - 2 • (T s * S))⁻¹ = (Rinv * Q) * Dinv * (Qᵀ * R) := by
        refine Matrix.inv_eq_right_inv ?_
        rw [hfact]
        have hDD : Matrix.diagonal (fun k => 1 - 2 * diagVal s k) * Dinv = 1 := by
          rw [Matrix.diagonal_mul_diagonal]
          ext i j
          by_cases hij : i = j
          · subst hij; simp [mul_inv_cancel₀ (hdiag_ne i)]
          · simp [hij]
        calc
          (Rinv * Q * Matrix.diagonal (fun k => 1 - 2 * diagVal s k) * (Qᵀ * R)) *
              (Rinv * Q * Dinv * (Qᵀ * R))
              = Rinv * Q * (Matrix.diagonal (fun k => 1 - 2 * diagVal s k) *
                  (Qᵀ * (R * Rinv) * Q) * Dinv) * (Qᵀ * R) := by
                simp only [Matrix.mul_assoc]
          _ = Rinv * Q * (Matrix.diagonal (fun k => 1 - 2 * diagVal s k) * Dinv) * (Qᵀ * R) := by
                rw [hRRinv, Matrix.mul_one, hQ2, Matrix.mul_one]
          _ = Rinv * (Q * Qᵀ) * R := by rw [hDD, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hQ1, Matrix.mul_one, hRinvR]
      have hmul : (1 - 2 • (T s * S))⁻¹ * T s * Ω =
          (Rinv * Q) * (Dinv * D s) * (Qᵀ * Rinv * Ω) := by
        rw [hinv]
        calc
          ((Rinv * Q) * Dinv * (Qᵀ * R)) * (Rinv * Q * D s * Qᵀ * Rinv) * Ω
              = (Rinv * Q) * (Dinv * (Qᵀ * (R * Rinv) * Q) * D s) * (Qᵀ * Rinv * Ω) := by
                simp only [Matrix.mul_assoc]
          _ = (Rinv * Q) * (Dinv * D s) * (Qᵀ * Rinv * Ω) := by
                rw [hRRinv, Matrix.mul_one, hQ2, Matrix.mul_one]
      rw [hmul, Matrix.trace_mul_cycle]
      have hconj_Ω : (Qᵀ * Rinv * Ω) * (Rinv * Q) = Matrix.diagonal lam := by
        calc
          (Qᵀ * Rinv * Ω) * (Rinv * Q) = Qᵀ * Ω' * Q := by simp only [Ω', Matrix.mul_assoc]
          _ = (Qᵀ * Q) * Matrix.diagonal lam * (Qᵀ * Q) := by
                rw [hΩ'_eq]; simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal lam := by rw [hQ2, Matrix.one_mul, Matrix.mul_one]
      rw [hconj_Ω, Matrix.trace_mul_comm]
      have hdiag_prod : Dinv * D s * Matrix.diagonal lam =
          Matrix.diagonal (fun k => (1 - 2 * diagVal s k)⁻¹ * diagVal s k * lam k) := by
        simp only [Dinv, D, Matrix.diagonal_mul_diagonal]
      rw [hdiag_prod, Matrix.trace_diagonal]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hi₁_mem : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi₁, Finset.mem_univ i₁⟩
      rw [← Finset.add_sum_erase _ _ hi₁_mem]
      have hrest : ∑ k ∈ (Finset.univ.erase i₀).erase i₁,
          (1 - 2 * diagVal s k)⁻¹ * diagVal s k * lam k = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk1 : k ≠ i₁ := (Finset.mem_erase.mp hk).1
        have hk0 : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [diagVal, hk0, hk1]
      rw [hrest, add_zero]
      simp only [diagVal, if_true, hi₁, if_false]
      field_simp [h1s]
      ring
    -- Choose a sufficiently small `s > 0` so `0`, `+s`, `-s` all lie inside `|T i j| < δ` and `|s| ≤ 1/4`
    let B : ℝ := (∑ i : Fin p, ∑ j : Fin p, (|E₀ i j| + 2 * |E₁ i j|)) + 1
    have hB_pos : 0 < B := by
      have hsum_nn : 0 ≤ ∑ i : Fin p, ∑ j : Fin p, (|E₀ i j| + 2 * |E₁ i j|) :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
      linarith
    have hB_ge : ∀ i j : Fin p, |E₀ i j| + 2 * |E₁ i j| ≤ B := by
      intro i j
      have h1 : |E₀ i j| + 2 * |E₁ i j| ≤ ∑ j' : Fin p, (|E₀ i j'| + 2 * |E₁ i j'|) :=
        Finset.single_le_sum (f := fun j' => |E₀ i j'| + 2 * |E₁ i j'|)
          (fun j' _ => by positivity) (Finset.mem_univ j)
      have h2 : ∑ j' : Fin p, (|E₀ i j'| + 2 * |E₁ i j'|) ≤
          ∑ i' : Fin p, ∑ j' : Fin p, (|E₀ i' j'| + 2 * |E₁ i' j'|) :=
        Finset.single_le_sum (f := fun i' => ∑ j' : Fin p, (|E₀ i' j'| + 2 * |E₁ i' j'|))
          (fun i' _ => Finset.sum_nonneg fun j' _ => by positivity)
          (Finset.mem_univ i)
      dsimp only [B]
      linarith
    have hT_small : ∀ s : ℝ, |s| ≤ 1 / 4 → |s| * B < δ → ∀ i j : Fin p, |T s i j| < δ := by
      intro s hs4 hsB i j
      have h1s_ge : (1 : ℝ) / 2 ≤ 1 - 2 * s := by linarith [(abs_le.mp hs4).2]
      have h1s_pos : 0 < 1 - 2 * s := by linarith
      have hfrac : |-s / (1 - 2 * s)| ≤ 2 * |s| := by
        rw [abs_div, abs_neg, abs_of_pos h1s_pos, div_le_iff₀ h1s_pos]
        nlinarith [abs_nonneg s]
      rw [hT_decomp s]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      calc
        |s * E₀ i j + -s / (1 - 2 * s) * E₁ i j|
            ≤ |s * E₀ i j| + |-s / (1 - 2 * s) * E₁ i j| := abs_add_le _ _
        _ = |s| * |E₀ i j| + |-s / (1 - 2 * s)| * |E₁ i j| := by rw [abs_mul, abs_mul]
        _ ≤ |s| * |E₀ i j| + (2 * |s|) * |E₁ i j| := by gcongr
        _ = |s| * (|E₀ i j| + 2 * |E₁ i j|) := by ring
        _ ≤ |s| * B := mul_le_mul_of_nonneg_left (hB_ge i j) (abs_nonneg s)
        _ < δ := hsB
    let s : ℝ := min (1 / 4) (δ / (2 * B))
    have hs_pos : 0 < s := lt_min (by norm_num) (by positivity)
    have hs4 : |s| ≤ 1 / 4 := by rw [abs_of_pos hs_pos]; exact min_le_left _ _
    have hs2 : |s| < 1 / 2 := by linarith
    have hsB : |s| * B < δ := by
      rw [abs_of_pos hs_pos]
      have hle : s ≤ δ / (2 * B) := min_le_right _ _
      have h1 : s * B ≤ δ / 2 := by
        calc
          s * B ≤ (δ / (2 * B)) * B := mul_le_mul_of_nonneg_right hle hB_pos.le
          _ = δ / 2 := by field_simp [hB_pos.ne']
      linarith
    have hns4 : |-s| ≤ 1 / 4 := by rwa [abs_neg]
    have hns2 : |-s| < 1 / 2 := by rwa [abs_neg]
    have hnsB : |-s| * B < δ := by rwa [abs_neg]
    -- Evaluate at `0`, `+s`, and `-s`
    have hF1 : F 1 = 1 := by
      have h0_eq := hF (T 0) (hT_sym 0) (hT_small 0 (by norm_num) (by simpa using hδ))
        (hT_pd 0 (by norm_num))
      rw [hT_det 0 (by norm_num)] at h0_eq
      unfold OMA.S_mo_295479.ncWishartMGF at h0_eq
      rw [hT_det 0 (by norm_num), hT_trace 0 (by norm_num)] at h0_eq
      simp only [zero_div, zero_mul, sub_zero, Real.one_rpow, Real.exp_zero, mul_one] at h0_eq
      exact h0_eq.symm
    have hE_pos : (s / (1 - 2 * s)) * lam i₀ - s * lam i₁ = 0 := by
      have hp_eq := hF (T s) (hT_sym s) (hT_small s hs4 hsB) (hT_pd s hs2)
      rw [hT_det s hs2, hF1] at hp_eq
      unfold OMA.S_mo_295479.ncWishartMGF at hp_eq
      rw [hT_det s hs2, hT_trace s hs2, Real.one_rpow, one_mul] at hp_eq
      exact Real.exp_injective (by simpa [Real.exp_zero] using hp_eq)
    have hE_neg : (-s / (1 - 2 * (-s))) * lam i₀ - (-s) * lam i₁ = 0 := by
      have hn_eq := hF (T (-s)) (hT_sym (-s)) (hT_small (-s) hns4 hnsB) (hT_pd (-s) hns2)
      rw [hT_det (-s) hns2, hF1] at hn_eq
      unfold OMA.S_mo_295479.ncWishartMGF at hn_eq
      rw [hT_det (-s) hns2, hT_trace (-s) hns2, Real.one_rpow, one_mul] at hn_eq
      exact Real.exp_injective (by simpa [Real.exp_zero] using hn_eq)
    -- Sum of the two exponents is strictly positive: contradiction!
    have hsum_zero : ((s / (1 - 2 * s)) * lam i₀ - s * lam i₁) +
        ((-s / (1 - 2 * (-s))) * lam i₀ - (-s) * lam i₁) = 0 := by
      rw [hE_pos, hE_neg, add_zero]
    have h1ms : 0 < 1 - 2 * s := by linarith [(abs_lt.mp hs2).2]
    have h1ps : 0 < 1 + 2 * s := by linarith
    have hsum_pos : 0 < ((s / (1 - 2 * s)) * lam i₀ - s * lam i₁) +
        ((-s / (1 - 2 * (-s))) * lam i₀ - (-s) * lam i₁) := by
      have hneg : 1 - 2 * (-s) = 1 + 2 * s := by ring
      have hfrac_add : s / (1 - 2 * s) + (-s) / (1 + 2 * s) =
          4 * s ^ 2 / ((1 - 2 * s) * (1 + 2 * s)) := by
        rw [div_add_div _ _ h1ms.ne' h1ps.ne']
        ring
      have hsimp : ((s / (1 - 2 * s)) * lam i₀ - s * lam i₁) +
          ((-s / (1 - 2 * (-s))) * lam i₀ - (-s) * lam i₁) =
          (4 * s ^ 2 / ((1 - 2 * s) * (1 + 2 * s))) * lam i₀ := by
        rw [hneg]
        linear_combination lam i₀ * hfrac_add
      rw [hsimp]
      positivity
    linarith
  refine ⟨hmain, ?_⟩
  rintro ⟨c, m, hcm⟩
  exact hmain ⟨fun d => ∑' k, c k * d ^ (-m k / 2), fun T hT hδT hpdT => by
    simpa [OMA.S_mo_295479.centralWishartMGF] using hcm T hT hδT hpdT⟩

end OMA_mo_295479

theorem OMA.solution : type_of% @OMA.S_mo_295479.main :=
  ⟨OMA_mo_295479.part1_mean,
   OMA_mo_295479.part2_mgf,
   OMA_mo_295479.part3_scalar,
   OMA_mo_295479.part4_impossibility⟩
