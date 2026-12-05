import OMAStatements.S_mo_384149

namespace KahlerUnitaryDisproof

section LieAlgebra
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

/-- The Lie algebra `u(n)` of skew-Hermitian `n × n` complex matrices, as a real submodule of
`Matrix (Fin n) (Fin n) ℂ`. -/
def unLieAlg (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {A | Aᴴ = -A}
  add_mem' := fun {A B} hA hB ↦ by
    change (A + B)ᴴ = -(A + B)
    rw [Matrix.conjTranspose_add, hA, hB, neg_add]
  zero_mem' := by
    change (0 : Matrix (Fin n) (Fin n) ℂ)ᴴ = -0
    simp
  smul_mem' := fun r {A} hA ↦ by
    change (r • A)ᴴ = -(r • A)
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.neg_apply,
      Complex.real_smul, star_mul', Complex.star_def, Complex.conj_ofReal]
    have hAij : star (A j i) = -A i j := by
      have := congr_fun (congr_fun hA i) j
      simpa [Matrix.conjTranspose_apply] using this
    rw [← Complex.star_def, hAij, mul_neg]

/-- The Lie bracket `[X, Y] = X Y - Y X` on `u(n)`. -/
def unBracket {n : ℕ} (X Y : unLieAlg n) : unLieAlg n :=
  ⟨X.1 * Y.1 - Y.1 * X.1, by
    change (X.1 * Y.1 - Y.1 * X.1)ᴴ = -(X.1 * Y.1 - Y.1 * X.1)
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      X.2, Y.2]
    simp [neg_sub]⟩

lemma unBracket_symm {n : ℕ} (X Y : unLieAlg n) : unBracket X Y = -unBracket Y X := by
  ext i j; simp [unBracket]

lemma unBracket_add_left {n : ℕ} (X Y Z : unLieAlg n) :
    unBracket (X + Y) Z = unBracket X Z + unBracket Y Z := by
  ext i j; simp [unBracket, add_mul, mul_add]; ring

lemma unBracket_add_right {n : ℕ} (X Y Z : unLieAlg n) :
    unBracket X (Y + Z) = unBracket X Y + unBracket X Z := by
  ext i j; simp [unBracket, add_mul, mul_add]; ring

lemma unBracket_smul_left {n : ℕ} (r : ℝ) (X Y : unLieAlg n) :
    unBracket (r • X) Y = r • unBracket X Y := by
  ext i j; simp [unBracket, smul_sub, Complex.real_smul]

lemma unBracket_smul_right {n : ℕ} (r : ℝ) (X Y : unLieAlg n) :
    unBracket X (r • Y) = r • unBracket X Y := by
  ext i j; simp [unBracket, smul_sub, Complex.real_smul]

lemma unBracket_jacobi {n : ℕ} (X Y Z : unLieAlg n) :
    unBracket X (unBracket Y Z) = unBracket (unBracket X Y) Z + unBracket Y (unBracket X Z) := by
  apply Subtype.ext
  change X.1 * (Y.1 * Z.1 - Z.1 * Y.1) - (Y.1 * Z.1 - Z.1 * Y.1) * X.1 =
    (X.1 * Y.1 - Y.1 * X.1) * Z.1 - Z.1 * (X.1 * Y.1 - Y.1 * X.1) +
      (Y.1 * (X.1 * Z.1 - Z.1 * X.1) - (X.1 * Z.1 - Z.1 * X.1) * Y.1)
  noncomm_ring

/-- The Ad-invariant Frobenius inner product on `u(n)`: `⟨X, Y⟩ = Re(tr(Xᴴ Y))`. -/
def unInner {n : ℕ} (X Y : unLieAlg n) : ℝ :=
  (Matrix.trace (X.1ᴴ * Y.1)).re

lemma unInner_eq_neg_trace {n : ℕ} (X Y : unLieAlg n) :
    unInner X Y = -(Matrix.trace (X.1 * Y.1)).re := by
  have hX : X.1ᴴ = -X.1 := X.2
  simp [unInner, hX]

lemma unInner_comm {n : ℕ} (X Y : unLieAlg n) : unInner X Y = unInner Y X := by
  rw [unInner_eq_neg_trace, unInner_eq_neg_trace, Matrix.trace_mul_comm]

lemma unInner_add_left {n : ℕ} (X Y Z : unLieAlg n) :
    unInner (X + Y) Z = unInner X Z + unInner Y Z := by
  simp [unInner_eq_neg_trace, add_mul]; ring

lemma unInner_smul_left {n : ℕ} (r : ℝ) (X Y : unLieAlg n) :
    unInner (r • X) Y = r * unInner X Y := by
  simp only [unInner_eq_neg_trace, Submodule.coe_smul_of_tower, Matrix.smul_mul,
    Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
  ring

lemma unInner_bracket_left {n : ℕ} (X Y Z : unLieAlg n) :
    unInner (unBracket X Y) Z = unInner X (unBracket Y Z) := by
  rw [unInner_eq_neg_trace, unInner_eq_neg_trace]
  congr 2
  change Matrix.trace ((X.1 * Y.1 - Y.1 * X.1) * Z.1) = Matrix.trace (X.1 * (Y.1 * Z.1 - Z.1 * Y.1))
  rw [sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub, mul_assoc,
    Matrix.trace_mul_cycle Y.1 X.1 Z.1, Matrix.trace_mul_cycle Z.1 Y.1 X.1, mul_assoc]

lemma unInner_bracket_self_left {n : ℕ} (X Y : unLieAlg n) :
    unInner (unBracket X Y) X = 0 := by
  have h1 : unInner (unBracket X Y) X = unInner X (unBracket Y X) := unInner_bracket_left X Y X
  have h2 : unBracket Y X = -unBracket X Y := unBracket_symm Y X
  rw [h2, unInner_comm X, ← neg_one_smul ℝ (unBracket X Y), unInner_smul_left] at h1
  linarith

lemma unInner_bracket_self_right {n : ℕ} (X Y : unLieAlg n) :
    unInner (unBracket X Y) Y = 0 := by
  rw [unBracket_symm, ← neg_one_smul ℝ (unBracket Y X),
    unInner_smul_left, unInner_bracket_self_left, mul_zero]

/-- Explicit orthonormal basis matrix of `u(n)` indexed by `Fin n × Fin n`:
- `(a, a)` gives `i E_{a,a}`;
- `(a, b)` with `a < b` gives `(1/√2)(E_{a,b} - E_{b,a})`;
- `(a, b)` with `b < a` gives `(i/√2)(E_{b,a} + E_{a,b})`. -/
noncomputable def unBasisMat {n : ℕ} (p : Fin n × Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  if p.1 = p.2 then
    Complex.I • Matrix.single p.1 p.1 1
  else if p.1 < p.2 then
    ((Real.sqrt 2 : ℂ)⁻¹) • (Matrix.single p.1 p.2 1 - Matrix.single p.2 p.1 1)
  else
    ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I) • (Matrix.single p.1 p.2 1 + Matrix.single p.2 p.1 1)

lemma unBasisMat_mem {n : ℕ} (p : Fin n × Fin n) : unBasisMat p ∈ unLieAlg n := by
  change (unBasisMat p)ᴴ = -unBasisMat p
  unfold unBasisMat
  split_ifs with h1 h2
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.neg_apply,
      Matrix.single_apply, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_I]
    by_cases hij : p.1 = i ∧ p.1 = j
    · rcases hij with ⟨rfl, rfl⟩; simp
    · have hji : ¬(p.1 = j ∧ p.1 = i) := fun ⟨a, b⟩ ↦ hij ⟨b, a⟩
      simp [hij, hji]
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.neg_apply, Matrix.single_apply, smul_eq_mul, star_mul', star_sub,
      Complex.star_def, map_inv₀, Complex.conj_ofReal]
    by_cases h11 : p.1 = i ∧ p.2 = j
    · rcases h11 with ⟨rfl, rfl⟩
      have hne : p.1 ≠ p.2 := h1
      simp [hne, hne.symm]
    · by_cases h22 : p.2 = i ∧ p.1 = j
      · rcases h22 with ⟨rfl, rfl⟩
        have hne : p.1 ≠ p.2 := h1
        simp [hne, hne.symm]
      · have h11' : ¬(p.1 = j ∧ p.2 = i) := fun ⟨a, b⟩ ↦ h22 ⟨b, a⟩
        have h22' : ¬(p.2 = j ∧ p.1 = i) := fun ⟨a, b⟩ ↦ h11 ⟨b, a⟩
        simp [h11, h22, h11', h22']
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.neg_apply, Matrix.single_apply, smul_eq_mul, star_mul', star_add,
      Complex.star_def, map_inv₀, Complex.conj_ofReal, Complex.conj_I]
    by_cases h11 : p.1 = i ∧ p.2 = j
    · rcases h11 with ⟨rfl, rfl⟩
      have hne : p.1 ≠ p.2 := h1
      simp [hne, hne.symm, mul_comm]
    · by_cases h22 : p.2 = i ∧ p.1 = j
      · rcases h22 with ⟨rfl, rfl⟩
        have hne : p.1 ≠ p.2 := h1
        simp [hne, hne.symm, mul_comm]
      · have h11' : ¬(p.1 = j ∧ p.2 = i) := fun ⟨a, b⟩ ↦ h22 ⟨b, a⟩
        have h22' : ¬(p.2 = j ∧ p.1 = i) := fun ⟨a, b⟩ ↦ h11 ⟨b, a⟩
        simp [h11, h22, h11', h22']

noncomputable def unBasisVec {n : ℕ} (p : Fin n × Fin n) : unLieAlg n :=
  ⟨unBasisMat p, unBasisMat_mem p⟩

/-- Inner product of `unBasisVec p` with any `X ∈ u(n)` picks out the corresponding real or
imaginary coordinate of `X`. -/
lemma unInner_unBasisVec {n : ℕ} (p : Fin n × Fin n) (X : unLieAlg n) :
    unInner (unBasisVec p) X =
      if p.1 = p.2 then (X.1 p.1 p.1).im
      else if p.1 < p.2 then Real.sqrt 2 * (X.1 p.1 p.2).re
      else Real.sqrt 2 * (X.1 p.1 p.2).im := by
  rw [unInner_eq_neg_trace]
  change -(Matrix.trace (unBasisMat p * X.1)).re = _
  have hXsym : ∀ a b, X.1 b a = -star (X.1 a b) := fun a b ↦ by
    have h := congr_fun (congr_fun X.2 a) b
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply] at h
    have h' := congr_arg star h
    simpa using h'
  have htr_single : ∀ a b : Fin n, Matrix.trace (Matrix.single a b (1 : ℂ) * X.1) = X.1 b a := by
    intro a b
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply,
      ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · simp
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [Ne.symm hi]
    · simp
  unfold unBasisMat
  split_ifs with h1 h2
  · rw [Matrix.smul_mul, Matrix.trace_smul, htr_single, h1]
    simp
  · rw [Matrix.smul_mul, sub_mul, Matrix.trace_smul, Matrix.trace_sub, htr_single, htr_single]
    rw [hXsym p.1 p.2]
    have hinv : (Real.sqrt 2 : ℝ)⁻¹ * 2 = Real.sqrt 2 := by
      have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      field_simp
      rw [Real.sq_sqrt (by norm_num)]
    have hpos : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hdiv : Real.sqrt 2 / (Real.sqrt 2 * Real.sqrt 2) = (Real.sqrt 2)⁻¹ := by
      rw [div_mul_eq_div_div, div_self hpos, one_div]
    simp only [smul_eq_mul, Complex.star_def, Complex.mul_re, Complex.inv_re, Complex.inv_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_ofReal, Complex.sub_re,
      Complex.neg_re, Complex.conj_re, neg_zero, zero_div, zero_mul, sub_zero]
    rw [hdiv]
    calc -((Real.sqrt 2)⁻¹ * (-(X.1 p.1 p.2).re - (X.1 p.1 p.2).re))
        = (Real.sqrt 2)⁻¹ * 2 * (X.1 p.1 p.2).re := by ring
      _ = Real.sqrt 2 * (X.1 p.1 p.2).re := by rw [hinv]
  · rw [Matrix.smul_mul, add_mul, Matrix.trace_smul, Matrix.trace_add, htr_single, htr_single]
    rw [hXsym p.1 p.2]
    have hinv : (Real.sqrt 2 : ℝ)⁻¹ * 2 = Real.sqrt 2 := by
      have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      field_simp
      rw [Real.sq_sqrt (by norm_num)]
    have hpos : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hdiv : Real.sqrt 2 / (Real.sqrt 2 * Real.sqrt 2) = (Real.sqrt 2)⁻¹ := by
      rw [div_mul_eq_div_div, div_self hpos, one_div]
    simp only [smul_eq_mul, Complex.star_def, Complex.mul_re, Complex.mul_im,
      Complex.inv_re, Complex.inv_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.normSq_ofReal, Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im,
      Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im,
      mul_zero, mul_one, zero_mul, zero_div, sub_zero, add_zero, zero_sub, neg_zero]
    rw [hdiv]
    calc -(-((Real.sqrt 2)⁻¹ * (-(-(X.1 p.1 p.2).im) + (X.1 p.1 p.2).im)))
        = (Real.sqrt 2)⁻¹ * 2 * (X.1 p.1 p.2).im := by ring
      _ = Real.sqrt 2 * (X.1 p.1 p.2).im := by rw [hinv]

/-- Basis expansion in `u(n)`: every `X ∈ u(n)` equals `∑ p, ⟨e_p, X⟩ • e_p`. -/
lemma sum_unInner_smul_unBasisVec {n : ℕ} (X : unLieAlg n) :
    ∑ p : Fin n × Fin n, unInner (unBasisVec p) X • unBasisVec p = X := by
  apply Subtype.ext
  ext i j
  have hcoe : (∑ p : Fin n × Fin n, unInner (unBasisVec p) X • unBasisVec p).1 i j =
      ∑ p : Fin n × Fin n, (unInner (unBasisVec p) X : ℂ) * unBasisMat p i j := by
    rw [AddSubmonoidClass.coe_finsetSum]
    simp only [Matrix.sum_apply, Submodule.coe_smul_of_tower, Matrix.smul_apply,
      Complex.real_smul, unBasisVec]
  rw [hcoe]
  have hXsym : ∀ a b, X.1 b a = -star (X.1 a b) := fun a b ↦ by
    have h := congr_fun (congr_fun X.2 a) b
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply] at h
    have h' := congr_arg star h
    simpa using h'
  have hXdiag : ∀ a, (X.1 a a).re = 0 := fun a ↦ by
    have h := congr_fun (congr_fun X.2 a) a
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def] at h
    have hre := congr_arg Complex.re h
    simp at hre
    linarith
  have hsq_half : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
    rw [← mul_div_assoc, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rcases lt_trichotomy i j with hij | rfl | hji
  · -- Case i < j: only p = (i, j) and p = (j, i) contribute
    rw [Finset.sum_eq_add (i, j) (j, i)]
    · have hne : i ≠ j := hij.ne
      have hne' : j ≠ i := hij.ne'
      have hnotlt : ¬ j < i := not_lt.mpr hij.le
      rw [unInner_unBasisVec, unInner_unBasisVec]
      simp only [hne, hne', hij, hnotlt, ↓reduceIte, unBasisMat, Matrix.smul_apply,
        Matrix.sub_apply, Matrix.add_apply, Matrix.single_apply, smul_eq_mul, and_self]
      have hji_eq : (X.1 j i).im = (X.1 i j).im := by
        have := congr_arg Complex.im (hXsym i j)
        simpa [Complex.star_def] using this
      rw [hji_eq]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.sub_re, Complex.one_re, Complex.zero_re, Complex.I_re, Complex.I_im,
          Complex.inv_re, Complex.inv_im, Complex.normSq_ofReal]
        have : Real.sqrt 2 * (X.1 i j).re * (Real.sqrt 2 / 2) = (X.1 i j).re := by
          calc Real.sqrt 2 * (X.1 i j).re * (Real.sqrt 2 / 2)
              = (Real.sqrt 2 * (Real.sqrt 2 / 2)) * (X.1 i j).re := by ring
            _ = (X.1 i j).re := by rw [hsq_half, one_mul]
        simp [this]
      · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.sub_im, Complex.one_im, Complex.zero_im, Complex.I_re, Complex.I_im,
          Complex.inv_re, Complex.inv_im, Complex.normSq_ofReal]
        have : Real.sqrt 2 * (X.1 i j).im * (Real.sqrt 2 / 2) = (X.1 i j).im := by
          calc Real.sqrt 2 * (X.1 i j).im * (Real.sqrt 2 / 2)
              = (Real.sqrt 2 * (Real.sqrt 2 / 2)) * (X.1 i j).im := by ring
            _ = (X.1 i j).im := by rw [hsq_half, one_mul]
        simp [this]
    · intro h; exact hij.ne (congr_arg Prod.fst h)
    · rintro p _ ⟨hp1, hp2⟩
      suffices unBasisMat p i j = 0 by simp [this]
      unfold unBasisMat
      split_ifs with h1 h2
      · simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
        have : ¬(p.1 = i ∧ p.1 = j) := fun ⟨a, b⟩ ↦ hij.ne (a.symm.trans b)
        simp [this]
      · simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply, smul_eq_mul]
        have hA : ¬(p.1 = i ∧ p.2 = j) := fun ⟨a, b⟩ ↦ hp1 (Prod.ext a b)
        have hB : ¬(p.2 = i ∧ p.1 = j) := fun ⟨a, b⟩ ↦ hp2 (Prod.ext b a)
        simp [hA, hB]
      · simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.single_apply, smul_eq_mul]
        have hA : ¬(p.1 = i ∧ p.2 = j) := fun ⟨a, b⟩ ↦ hp1 (Prod.ext a b)
        have hB : ¬(p.2 = i ∧ p.1 = j) := fun ⟨a, b⟩ ↦ hp2 (Prod.ext b a)
        simp [hA, hB]
    · simp
    · simp
  · -- Case i = j: only p = (i, i) contributes
    rw [Finset.sum_eq_single (i, i)]
    · rw [unInner_unBasisVec]
      simp only [↓reduceIte, unBasisMat, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
        and_self]
      apply Complex.ext
      · simp [hXdiag i]
      · simp
    · intro p _ hp
      suffices unBasisMat p i i = 0 by simp [this]
      unfold unBasisMat
      split_ifs with h1 h2
      · simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
        have : p.1 ≠ i := fun a ↦ hp (Prod.ext a (h1.symm.trans a))
        simp [this]
      · simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply, smul_eq_mul]
        have hA : ¬(p.1 = i ∧ p.2 = i) := fun ⟨a, b⟩ ↦ h1 (a.trans b.symm)
        have hB : ¬(p.2 = i ∧ p.1 = i) := fun ⟨a, b⟩ ↦ h1 (b.trans a.symm)
        simp [hA, hB]
      · simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.single_apply, smul_eq_mul]
        have hA : ¬(p.1 = i ∧ p.2 = i) := fun ⟨a, b⟩ ↦ h1 (a.trans b.symm)
        have hB : ¬(p.2 = i ∧ p.1 = i) := fun ⟨a, b⟩ ↦ h1 (b.trans a.symm)
        simp [hA, hB]
    · simp
  · -- Case j < i: only p = (j, i) and p = (i, j) contribute
    rw [Finset.sum_eq_add (j, i) (i, j)]
    · have hne : j ≠ i := hji.ne
      have hne' : i ≠ j := hji.ne'
      have hnotlt : ¬ i < j := not_lt.mpr hji.le
      rw [unInner_unBasisVec, unInner_unBasisVec]
      simp only [hne, hne', hji, hnotlt, ↓reduceIte, unBasisMat, Matrix.smul_apply,
        Matrix.sub_apply, Matrix.add_apply, Matrix.single_apply, smul_eq_mul, and_self]
      have hij_re : (X.1 j i).re = -(X.1 i j).re := by
        have := congr_arg Complex.re (hXsym i j)
        simpa [Complex.star_def] using this
      rw [hij_re]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.sub_re, Complex.one_re, Complex.zero_re, Complex.I_re, Complex.I_im,
          Complex.inv_re, Complex.inv_im, Complex.normSq_ofReal]
        have : Real.sqrt 2 * (X.1 i j).re * (Real.sqrt 2 / 2) = (X.1 i j).re := by
          calc Real.sqrt 2 * (X.1 i j).re * (Real.sqrt 2 / 2)
              = (Real.sqrt 2 * (Real.sqrt 2 / 2)) * (X.1 i j).re := by ring
            _ = (X.1 i j).re := by rw [hsq_half, one_mul]
        simp [this]
      · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.sub_im, Complex.one_im, Complex.zero_im, Complex.I_re, Complex.I_im,
          Complex.inv_re, Complex.inv_im, Complex.normSq_ofReal]
        have : Real.sqrt 2 * (X.1 i j).im * (Real.sqrt 2 / 2) = (X.1 i j).im := by
          calc Real.sqrt 2 * (X.1 i j).im * (Real.sqrt 2 / 2)
              = (Real.sqrt 2 * (Real.sqrt 2 / 2)) * (X.1 i j).im := by ring
            _ = (X.1 i j).im := by rw [hsq_half, one_mul]
        simp [this]
    · intro h; exact hji.ne (congr_arg Prod.fst h)
    · rintro p _ ⟨hp1, hp2⟩
      suffices unBasisMat p i j = 0 by simp [this]
      unfold unBasisMat
      split_ifs with h1 h2
      · simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
        have : ¬(p.1 = i ∧ p.1 = j) := fun ⟨a, b⟩ ↦ hji.ne' (a.symm.trans b)
        simp [this]
      · simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply, smul_eq_mul]
        have hA : ¬(p.1 = i ∧ p.2 = j) := fun ⟨a, b⟩ ↦ hp2 (Prod.ext a b)
        have hB : ¬(p.2 = i ∧ p.1 = j) := fun ⟨a, b⟩ ↦ hp1 (Prod.ext b a)
        simp [hA, hB]
      · simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.single_apply, smul_eq_mul]
        have hA : ¬(p.1 = i ∧ p.2 = j) := fun ⟨a, b⟩ ↦ hp2 (Prod.ext a b)
        have hB : ¬(p.2 = i ∧ p.1 = j) := fun ⟨a, b⟩ ↦ hp1 (Prod.ext b a)
        simp [hA, hB]
    · simp
    · simp

/-- Orthonormality of `unBasisVec`. -/
lemma unInner_unBasisVec_unBasisVec {n : ℕ} (p q : Fin n × Fin n) :
    unInner (unBasisVec p) (unBasisVec q) = if p = q then 1 else 0 := by
  rw [unInner_unBasisVec]
  change (if p.1 = p.2 then (unBasisMat q p.1 p.1).im
    else if p.1 < p.2 then Real.sqrt 2 * (unBasisMat q p.1 p.2).re
    else Real.sqrt 2 * (unBasisMat q p.1 p.2).im) = if p = q then 1 else 0
  have hmul : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
    rw [← mul_div_assoc, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hmul' : Real.sqrt 2 * (Real.sqrt 2 / (Real.sqrt 2 * Real.sqrt 2)) = 1 := by
    rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; exact hmul
  rcases lt_trichotomy p.1 p.2 with hp_lt | hp_eq | hp_gt
  · have hp1 : p.1 ≠ p.2 := hp_lt.ne
    simp only [hp1, hp_lt, ↓reduceIte]
    rcases lt_trichotomy q.1 q.2 with hq_lt | hq_eq | hq_gt
    · have hq1 : q.1 ≠ q.2 := hq_lt.ne
      simp only [unBasisMat, hq1, hq_lt, ↓reduceIte, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.single_apply, smul_eq_mul]
      by_cases hpq : p = q
      · subst hpq; simp [hp1, Complex.inv_re, Complex.normSq_ofReal, hmul]
      · have h1 : ¬(q.1 = p.1 ∧ q.2 = p.2) := fun ⟨a, b⟩ ↦ hpq (Prod.ext a.symm b.symm)
        have h2 : ¬(q.2 = p.1 ∧ q.1 = p.2) := fun ⟨a, b⟩ ↦ lt_asymm hp_lt (b ▸ a ▸ hq_lt)
        simp [hpq, h1, h2]
    · have hpq : p ≠ q := fun h ↦ hp1 (h ▸ hq_eq)
      have h1 : ¬(q.2 = p.1 ∧ q.2 = p.2) := fun ⟨a, b⟩ ↦ hp1 (a.symm.trans b)
      simp [unBasisMat, hq_eq, hpq, h1]
    · have hq1 : q.1 ≠ q.2 := hq_gt.ne'
      have hq2 : ¬ q.1 < q.2 := not_lt.mpr hq_gt.le
      have hpq : p ≠ q := fun h ↦ lt_asymm hp_lt (h ▸ hq_gt)
      simp only [unBasisMat, hq1, hq2, hpq, ↓reduceIte, Matrix.smul_apply, Matrix.add_apply,
        Matrix.single_apply, smul_eq_mul, Complex.mul_re, Complex.inv_re, Complex.inv_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_ofReal, Complex.I_re, Complex.I_im,
        mul_zero, neg_zero, zero_div, zero_mul, sub_zero]
      split_ifs <;> simp
  · simp only [hp_eq, ↓reduceIte]
    rcases lt_trichotomy q.1 q.2 with hq_lt | hq_eq | hq_gt
    · have hq1 : q.1 ≠ q.2 := hq_lt.ne
      have hpq : p ≠ q := fun h ↦ hq1 (h ▸ hp_eq)
      have h1 : ¬(q.1 = p.2 ∧ q.2 = p.2) := fun ⟨a, b⟩ ↦ hq1 (a.trans b.symm)
      have h2 : ¬(q.2 = p.2 ∧ q.1 = p.2) := fun ⟨a, b⟩ ↦ hq1 (b.trans a.symm)
      simp [unBasisMat, hq1, hq_lt, hpq, h1, h2]
    · simp only [unBasisMat, hq_eq, ↓reduceIte, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      by_cases hpq : p = q
      · subst hpq; simp
      · have hne : q.2 ≠ p.2 := fun h ↦ hpq (Prod.ext (hp_eq.trans (h.symm.trans hq_eq.symm)) h.symm)
        simp [hpq, hne]
    · have hq1 : q.1 ≠ q.2 := hq_gt.ne'
      have hq2 : ¬ q.1 < q.2 := not_lt.mpr hq_gt.le
      have hpq : p ≠ q := fun h ↦ hq1 (h ▸ hp_eq)
      have h1 : ¬(q.1 = p.2 ∧ q.2 = p.2) := fun ⟨a, b⟩ ↦ hq1 (a.trans b.symm)
      have h2 : ¬(q.2 = p.2 ∧ q.1 = p.2) := fun ⟨a, b⟩ ↦ hq1 (b.trans a.symm)
      simp [unBasisMat, hq1, hq2, hpq, h1, h2]
  · have hp1 : p.1 ≠ p.2 := hp_gt.ne'
    have hp2 : ¬ p.1 < p.2 := not_lt.mpr hp_gt.le
    simp only [hp1, hp2, ↓reduceIte]
    rcases lt_trichotomy q.1 q.2 with hq_lt | hq_eq | hq_gt
    · have hq1 : q.1 ≠ q.2 := hq_lt.ne
      have hpq : p ≠ q := fun h ↦ lt_asymm hp_gt (h ▸ hq_lt)
      simp only [unBasisMat, hq1, hq_lt, hpq, ↓reduceIte, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.single_apply, smul_eq_mul, Complex.mul_im, Complex.inv_re, Complex.inv_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_ofReal, neg_zero, zero_div, zero_mul]
      split_ifs <;> simp
    · have hpq : p ≠ q := fun h ↦ hp1 (h ▸ hq_eq)
      have h1 : ¬(q.2 = p.1 ∧ q.2 = p.2) := fun ⟨a, b⟩ ↦ hp1 (a.symm.trans b)
      simp [unBasisMat, hq_eq, hpq, h1]
    · have hq1 : q.1 ≠ q.2 := hq_gt.ne'
      have hq2 : ¬ q.1 < q.2 := not_lt.mpr hq_gt.le
      simp only [unBasisMat, hq1, hq2, ↓reduceIte, Matrix.smul_apply, Matrix.add_apply,
        Matrix.single_apply, smul_eq_mul]
      by_cases hpq : p = q
      · subst hpq
        simp [hp1, Complex.mul_im, Complex.inv_re, Complex.inv_im, Complex.normSq_ofReal, hmul]
      · have h1 : ¬(q.1 = p.1 ∧ q.2 = p.2) := fun ⟨a, b⟩ ↦ hpq (Prod.ext a.symm b.symm)
        have h2 : ¬(q.2 = p.1 ∧ q.1 = p.2) := fun ⟨a, b⟩ ↦ lt_asymm hp_gt (b ▸ a ▸ hq_gt)
        simp [hpq, h1, h2]

/-- The explicit real basis of `u(n)` indexed by `Fin n × Fin n`. -/
noncomputable def unBasis (n : ℕ) : Module.Basis (Fin n × Fin n) ℝ (unLieAlg n) :=
  Module.Basis.mk
    (v := unBasisVec)
    (by
      rw [Fintype.linearIndependent_iff]
      intro g hg p
      have h0 : unInner (unBasisVec p) (∑ q : Fin n × Fin n, g q • unBasisVec q) = 0 := by
        rw [hg]; simp [unInner]
      have hsum : unInner (unBasisVec p) (∑ q : Fin n × Fin n, g q • unBasisVec q) =
          ∑ q : Fin n × Fin n, g q * unInner (unBasisVec p) (unBasisVec q) := by
        rw [unInner_comm]
        have hlin : ∀ (s : Finset (Fin n × Fin n)),
            unInner (∑ q ∈ s, g q • unBasisVec q) (unBasisVec p) =
              ∑ q ∈ s, g q * unInner (unBasisVec q) (unBasisVec p) := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simp [unInner]
          | cons a s ha ih =>
            rw [Finset.sum_cons, unInner_add_left, unInner_smul_left, ih, Finset.sum_cons]
        rw [hlin]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [unInner_comm]
      rw [hsum] at h0
      simp only [unInner_unBasisVec_unBasisVec, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h0
      exact h0)
    (by
      intro X _
      rw [← sum_unInner_smul_unBasisVec X]
      exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩))

lemma finrank_unLieAlg (n : ℕ) : Module.finrank ℝ (unLieAlg n) = n * n := by
  rw [Module.finrank_eq_card_basis (unBasis n), Fintype.card_prod, Fintype.card_fin]

/-- Key matrix identity: `∑ p, e_p * M * e_p = -(tr M) • 1` for EVERY complex matrix `M`. -/
lemma sum_unBasisMat_mul_mul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    ∑ p : Fin n × Fin n, unBasisMat p * M * unBasisMat p = -(Matrix.trace M) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  have hsingle : ∀ (a b c d : Fin n),
      Matrix.single a b (1 : ℂ) * M * Matrix.single c d (1 : ℂ) = M b c • Matrix.single a d 1 := by
    intro a b c d
    ext i j
    simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single c]
    · by_cases hdj : d = j
      · subst hdj
        simp only [and_self, ↓reduceIte, mul_one]
        rw [Finset.sum_eq_single b]
        · by_cases hai : a = i
          · subst hai; simp
          · simp [hai]
        · intro k _ hk; simp [Ne.symm hk]
        · simp
      · simp [hdj]
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  have hsq2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [← mul_inv, h2]
  -- Evaluate entrywise
  ext i j
  rw [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  -- Pair off-diagonal terms (a, b) with (b, a) by rewriting the sum over Fin n × Fin n
  have hterm : ∀ p : Fin n × Fin n,
      (unBasisMat p * M * unBasisMat p) i j =
        if p.1 = p.2 then
          if i = p.1 ∧ j = p.1 then -M p.1 p.1 else 0
        else if p.1 < p.2 then
          (2 : ℂ)⁻¹ * ((if i = p.1 ∧ j = p.2 then M p.2 p.1 else 0)
            - (if i = p.1 ∧ j = p.1 then M p.2 p.2 else 0)
            - (if i = p.2 ∧ j = p.2 then M p.1 p.1 else 0)
            + (if i = p.2 ∧ j = p.1 then M p.1 p.2 else 0))
        else
          -(2 : ℂ)⁻¹ * ((if i = p.1 ∧ j = p.2 then M p.2 p.1 else 0)
            + (if i = p.1 ∧ j = p.1 then M p.2 p.2 else 0)
            + (if i = p.2 ∧ j = p.2 then M p.1 p.1 else 0)
            + (if i = p.2 ∧ j = p.1 then M p.1 p.2 else 0)) := by
    intro p
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · have hne : p.1 ≠ p.2 := hlt.ne
      simp only [unBasisMat, hne, hlt, ↓reduceIte]
      have hsm : ((Real.sqrt 2 : ℂ)⁻¹ • (Matrix.single p.1 p.2 1 - Matrix.single p.2 p.1 1)) * M *
          ((Real.sqrt 2 : ℂ)⁻¹ • (Matrix.single p.1 p.2 1 - Matrix.single p.2 p.1 1)) =
          (2 : ℂ)⁻¹ • ((Matrix.single p.1 p.2 1 - Matrix.single p.2 p.1 1) * M *
            (Matrix.single p.1 p.2 1 - Matrix.single p.2 p.1 1)) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hsq2]
      rw [hsm]
      have hexp : (Matrix.single p.1 p.2 (1 : ℂ) - Matrix.single p.2 p.1 1) * M *
          (Matrix.single p.1 p.2 1 - Matrix.single p.2 p.1 1) =
          M p.2 p.1 • Matrix.single p.1 p.2 1 - M p.2 p.2 • Matrix.single p.1 p.1 1 -
          M p.1 p.1 • Matrix.single p.2 p.2 1 + M p.1 p.2 • Matrix.single p.2 p.1 1 := by
        simp only [sub_mul, mul_sub, hsingle]
        abel
      rw [hexp]
      simp [Matrix.single_apply, eq_comm]
    · simp only [unBasisMat, heq, ↓reduceIte]
      have hsm : (Complex.I • Matrix.single p.2 p.2 (1 : ℂ)) * M *
          (Complex.I • Matrix.single p.2 p.2 1) =
          (-1 : ℂ) • (Matrix.single p.2 p.2 1 * M * Matrix.single p.2 p.2 1) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Complex.I_mul_I]
      rw [hsm, hsingle]
      simp [Matrix.single_apply, eq_comm]
    · have hne : p.1 ≠ p.2 := hgt.ne'
      have hnotlt : ¬ p.1 < p.2 := not_lt.mpr hgt.le
      simp only [unBasisMat, hne, hnotlt, ↓reduceIte]
      have hcoeff : ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I) * ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I) =
          -(2 : ℂ)⁻¹ := by
        calc ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I) * ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I)
            = ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) * (Complex.I * Complex.I) := by ring
          _ = (2 : ℂ)⁻¹ * (-1) := by rw [hsq2, Complex.I_mul_I]
          _ = -(2 : ℂ)⁻¹ := by ring
      have hsm : (((Real.sqrt 2 : ℂ)⁻¹ * Complex.I) • (Matrix.single p.1 p.2 1 + Matrix.single p.2 p.1 1)) * M *
          (((Real.sqrt 2 : ℂ)⁻¹ * Complex.I) • (Matrix.single p.1 p.2 1 + Matrix.single p.2 p.1 1)) =
          (-(2 : ℂ)⁻¹) • ((Matrix.single p.1 p.2 1 + Matrix.single p.2 p.1 1) * M *
            (Matrix.single p.1 p.2 1 + Matrix.single p.2 p.1 1)) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hcoeff]
      rw [hsm]
      have hexp : (Matrix.single p.1 p.2 (1 : ℂ) + Matrix.single p.2 p.1 1) * M *
          (Matrix.single p.1 p.2 1 + Matrix.single p.2 p.1 1) =
          M p.2 p.1 • Matrix.single p.1 p.2 1 + M p.2 p.2 • Matrix.single p.1 p.1 1 +
          M p.1 p.1 • Matrix.single p.2 p.2 1 + M p.1 p.2 • Matrix.single p.2 p.1 1 := by
        simp only [add_mul, mul_add, hsingle]
        abel
      rw [hexp]
      simp [Matrix.single_apply, eq_comm]
  simp_rw [hterm]
  -- Average each term with its swap (p.2, p.1)
  have havg : ∑ p : Fin n × Fin n,
      (if p.1 = p.2 then if i = p.1 ∧ j = p.1 then -M p.1 p.1 else 0
       else if p.1 < p.2 then
         (2 : ℂ)⁻¹ * ((if i = p.1 ∧ j = p.2 then M p.2 p.1 else 0)
           - (if i = p.1 ∧ j = p.1 then M p.2 p.2 else 0)
           - (if i = p.2 ∧ j = p.2 then M p.1 p.1 else 0)
           + (if i = p.2 ∧ j = p.1 then M p.1 p.2 else 0))
       else
         -(2 : ℂ)⁻¹ * ((if i = p.1 ∧ j = p.2 then M p.2 p.1 else 0)
           + (if i = p.1 ∧ j = p.1 then M p.2 p.2 else 0)
           + (if i = p.2 ∧ j = p.2 then M p.1 p.1 else 0)
           + (if i = p.2 ∧ j = p.1 then M p.1 p.2 else 0))) =
      ∑ p : Fin n × Fin n, if i = p.1 ∧ j = p.1 then -M p.2 p.2 else 0 := by
    let F : Fin n × Fin n → ℂ := fun p ↦
      if p.1 = p.2 then if i = p.1 ∧ j = p.1 then -M p.1 p.1 else 0
      else if p.1 < p.2 then
        (2 : ℂ)⁻¹ * ((if i = p.1 ∧ j = p.2 then M p.2 p.1 else 0)
          - (if i = p.1 ∧ j = p.1 then M p.2 p.2 else 0)
          - (if i = p.2 ∧ j = p.2 then M p.1 p.1 else 0)
          + (if i = p.2 ∧ j = p.1 then M p.1 p.2 else 0))
      else
        -(2 : ℂ)⁻¹ * ((if i = p.1 ∧ j = p.2 then M p.2 p.1 else 0)
          + (if i = p.1 ∧ j = p.1 then M p.2 p.2 else 0)
          + (if i = p.2 ∧ j = p.2 then M p.1 p.1 else 0)
          + (if i = p.2 ∧ j = p.1 then M p.1 p.2 else 0))
    have hswap : ∑ p : Fin n × Fin n, F p = ∑ p : Fin n × Fin n, F (Prod.swap p) :=
      (Equiv.sum_comp (Equiv.prodComm (Fin n) (Fin n)) F).symm
    have h2F : (2 : ℂ) * ∑ p : Fin n × Fin n, F p =
        ∑ p : Fin n × Fin n, (F p + F (Prod.swap p)) := by
      rw [two_mul, Finset.sum_add_distrib, ← hswap]
    have hpair : ∀ p : Fin n × Fin n, F p + F (Prod.swap p) =
        (if i = p.1 ∧ j = p.1 then -M p.2 p.2 else 0) +
        (if i = p.2 ∧ j = p.2 then -M p.1 p.1 else 0) := by
      rintro ⟨a, b⟩
      dsimp only [F, Prod.swap_prod_mk]
      rcases lt_trichotomy a b with hab | rfl | hba
      · have hne : a ≠ b := hab.ne
        have hne' : b ≠ a := hab.ne'
        have hnotlt : ¬ b < a := not_lt.mpr hab.le
        simp only [hne, hne', hab, hnotlt, ↓reduceIte]
        split_ifs <;> ring
      · simp only [↓reduceIte]
      · have hne : a ≠ b := hba.ne'
        have hne' : b ≠ a := hba.ne
        have hnotlt : ¬ a < b := not_lt.mpr hba.le
        simp only [hne, hne', hba, hnotlt, ↓reduceIte]
        split_ifs <;> ring
    have h2R : (2 : ℂ) * ∑ p : Fin n × Fin n, (if i = p.1 ∧ j = p.1 then -M p.2 p.2 else 0) =
        ∑ p : Fin n × Fin n, ((if i = p.1 ∧ j = p.1 then -M p.2 p.2 else 0) +
          (if i = p.2 ∧ j = p.2 then -M p.1 p.1 else 0)) := by
      rw [two_mul, Finset.sum_add_distrib]
      congr 1
      exact (Equiv.sum_comp (Equiv.prodComm (Fin n) (Fin n))
        (fun p : Fin n × Fin n ↦ if i = p.1 ∧ j = p.1 then -M p.2 p.2 else 0)).symm
    apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
    rw [h2F, h2R]
    exact Finset.sum_congr rfl fun p _ ↦ hpair p
  rw [havg]
  rw [Fintype.sum_prod_type]
  by_cases hij : i = j
  · subst hij
    simp only [and_self, ↓reduceIte, Matrix.trace, Matrix.diag_apply, mul_one]
    rw [Finset.sum_eq_single i]
    · simp [Finset.sum_neg_distrib]
    · intro a _ ha; simp [Ne.symm ha]
    · simp
  · simp only [hij, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    have : ¬(i = a ∧ j = a) := fun ⟨h1, h2⟩ ↦ hij (h1.trans h2.symm)
    simp [this]

lemma sum_unBasisMat_sq {n : ℕ} :
    ∑ p : Fin n × Fin n, unBasisMat p * unBasisMat p = -(n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  have h := sum_unBasisMat_mul_mul (1 : Matrix (Fin n) (Fin n) ℂ)
  simpa [Matrix.trace_one, Fintype.card_fin] using h

/-- The central element `i • 1 ∈ u(n)`. -/
def centralElem (n : ℕ) : unLieAlg n :=
  ⟨Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ), by
    change (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ = -(Complex.I • 1)
    ext i j; simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.neg_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, eq_comm]
    split_ifs <;> simp⟩

lemma unBracket_centralElem {n : ℕ} (X : unLieAlg n) :
    unBracket (centralElem n) X = 0 := by
  apply Subtype.ext
  change (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) * X.1 -
    X.1 * (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) = 0
  simp

/-- The trace of a skew-Hermitian matrix is purely imaginary, so `(tr X).im • (i • 1) = (tr X) • 1`. -/
lemma trace_unLieAlg_re {n : ℕ} (X : unLieAlg n) : (Matrix.trace X.1).re = 0 := by
  have hX : X.1ᴴ = -X.1 := X.2
  have h : Matrix.trace X.1ᴴ = -Matrix.trace X.1 := by rw [hX, Matrix.trace_neg]
  rw [Matrix.trace_conjTranspose] at h
  have hre := congr_arg Complex.re h
  simp at hre
  linarith

/-- Casimir identity on `u(n)`:
`∑ p, [e_p, [e_p, X]] = (-2 * n) • X + (2 * (tr X).im) • (i • 1)`. -/
lemma sum_casimir {n : ℕ} (X : unLieAlg n) :
    ∑ p : Fin n × Fin n, unBracket (unBasisVec p) (unBracket (unBasisVec p) X) =
      ((-2 * (n : ℝ)) • X) + (2 * (Matrix.trace X.1).im) • centralElem n := by
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_finsetSum]
  have hterm : ∀ p : Fin n × Fin n,
      (unBracket (unBasisVec p) (unBracket (unBasisVec p) X)).1 =
        (unBasisMat p * unBasisMat p) * X.1 -
        (2 : ℂ) • (unBasisMat p * X.1 * unBasisMat p) +
        X.1 * (unBasisMat p * unBasisMat p) := fun p ↦ by
    change unBasisMat p * (unBasisMat p * X.1 - X.1 * unBasisMat p) -
      (unBasisMat p * X.1 - X.1 * unBasisMat p) * unBasisMat p = _
    simp only [mul_sub, sub_mul, mul_assoc, two_smul]
    abel
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, ← Finset.smul_sum, sum_unBasisMat_sq, sum_unBasisMat_mul_mul]
  have htr : Matrix.trace X.1 = ((Matrix.trace X.1).im : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [trace_unLieAlg_re X]
    · simp
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  conv_lhs => rw [htr]
  ext i j
  simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, centralElem,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Complex.real_smul]
  split_ifs <;> push_cast <;> ring

/-- Helper: `∑ p, c([e_p, X], [e_p, Y]) = -∑ p, c(e_p, [[e_p, X], Y])` for any bilinear `c`. -/
lemma sum_bilinear_bracket_bracket {n : ℕ}
    (c : unLieAlg n [⋀^Fin 2]→L[ℝ] ℝ) (X Y : unLieAlg n) :
    ∑ p : Fin n × Fin n, c ![unBracket (unBasisVec p) X, unBracket (unBasisVec p) Y] =
      -∑ q : Fin n × Fin n, c ![unBasisVec q, unBracket (unBracket (unBasisVec q) X) Y] := by
  -- Expand `[e_p, X] = ∑ q, ⟨e_q, [e_p, X]⟩ • e_q`
  have hlin1 : ∀ (U : Fin n × Fin n → unLieAlg n) (V : unLieAlg n) (a : Fin n × Fin n → ℝ),
      c ![∑ q : Fin n × Fin n, a q • U q, V] = ∑ q : Fin n × Fin n, a q * c ![U q, V] := by
    intro U V a
    have h : ∀ s : Finset (Fin n × Fin n),
        c ![∑ q ∈ s, a q • U q, V] = ∑ q ∈ s, a q * c ![U q, V] := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
        simpa using c.map_coord_zero (m := ![0, V]) 0 rfl
      | cons q s hq ih =>
        rw [Finset.sum_cons, Finset.sum_cons, ← ih]
        have hupd : (![a q • U q + ∑ x ∈ s, a x • U x, V] : Fin 2 → unLieAlg n) =
            Function.update ![0, V] 0 (a q • U q + ∑ x ∈ s, a x • U x) := by
          ext k; fin_cases k <;> rfl
        rw [hupd, c.map_update_add, c.map_update_smul, smul_eq_mul]
        congr 1
        · congr 2; ext k; fin_cases k <;> rfl
        · congr 1; ext k; fin_cases k <;> rfl
    exact h Finset.univ
  have hlin2 : ∀ (U : unLieAlg n) (V : Fin n × Fin n → unLieAlg n) (a : Fin n × Fin n → ℝ),
      c ![U, ∑ q : Fin n × Fin n, a q • V q] = ∑ q : Fin n × Fin n, a q * c ![U, V q] := by
    intro U V a
    have h : ∀ s : Finset (Fin n × Fin n),
        c ![U, ∑ q ∈ s, a q • V q] = ∑ q ∈ s, a q * c ![U, V q] := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
        simpa using c.map_coord_zero (m := ![U, 0]) 1 rfl
      | cons q s hq ih =>
        rw [Finset.sum_cons, Finset.sum_cons, ← ih]
        have hupd : (![U, a q • V q + ∑ x ∈ s, a x • V x] : Fin 2 → unLieAlg n) =
            Function.update ![U, 0] 1 (a q • V q + ∑ x ∈ s, a x • V x) := by
          ext k; fin_cases k <;> rfl
        rw [hupd, c.map_update_add, c.map_update_smul, smul_eq_mul]
        congr 1
        · congr 2; ext k; fin_cases k <;> rfl
        · congr 1; ext k; fin_cases k <;> rfl
    exact h Finset.univ
  have hbr_sum : ∀ (Z : unLieAlg n) (a : Fin n × Fin n → ℝ),
      unBracket (∑ p : Fin n × Fin n, a p • unBasisVec p) Z =
        ∑ p : Fin n × Fin n, a p • unBracket (unBasisVec p) Z := by
    intro Z a
    have h : ∀ s : Finset (Fin n × Fin n),
        unBracket (∑ p ∈ s, a p • unBasisVec p) Z =
          ∑ p ∈ s, a p • unBracket (unBasisVec p) Z := by
      intro s
      induction s using Finset.cons_induction with
      | empty => apply Subtype.ext; simp [unBracket]
      | cons p s hp ih =>
        rw [Finset.sum_cons, Finset.sum_cons, unBracket_add_left, unBracket_smul_left, ih]
    exact h Finset.univ
  calc
    ∑ p : Fin n × Fin n, c ![unBracket (unBasisVec p) X, unBracket (unBasisVec p) Y]
      = ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
          unInner (unBasisVec q) (unBracket (unBasisVec p) X) *
            c ![unBasisVec q, unBracket (unBasisVec p) Y] := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        conv_lhs => rw [← sum_unInner_smul_unBasisVec (unBracket (unBasisVec p) X)]
        exact hlin1 unBasisVec (unBracket (unBasisVec p) Y) _
    _ = ∑ q : Fin n × Fin n, ∑ p : Fin n × Fin n,
          (-unInner (unBasisVec p) (unBracket (unBasisVec q) X)) *
            c ![unBasisVec q, unBracket (unBasisVec p) Y] := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
        have hskew : unInner (unBasisVec q) (unBracket (unBasisVec p) X) =
            -unInner (unBasisVec p) (unBracket (unBasisVec q) X) := by
          rw [unInner_comm (unBasisVec q), unInner_bracket_left, unInner_comm (unBasisVec p),
            unBracket_symm X (unBasisVec q), ← neg_one_smul ℝ (unBracket (unBasisVec q) X),
            unInner_smul_left, unInner_comm]
          ring
        rw [hskew]
    _ = -∑ q : Fin n × Fin n, ∑ p : Fin n × Fin n,
          unInner (unBasisVec p) (unBracket (unBasisVec q) X) *
            c ![unBasisVec q, unBracket (unBasisVec p) Y] := by
        simp [Finset.sum_neg_distrib]
    _ = -∑ q : Fin n × Fin n, c ![unBasisVec q, unBracket (unBracket (unBasisVec q) X) Y] := by
        congr 1
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [← hlin2 (unBasisVec q) (fun p ↦ unBracket (unBasisVec p) Y) _,
          ← hbr_sum Y _, sum_unInner_smul_unBasisVec]

/-- Algebraic `H²(u(n), ℝ) = 0`: every alternating 2-cocycle on `u(n)` (for `n ≥ 1`) is a
coboundary `c(X, Y) = λ([X, Y])`. -/
theorem exists_coboundary_of_cocycle {n : ℕ} (hn : 1 ≤ n)
    (c : unLieAlg n [⋀^Fin 2]→L[ℝ] ℝ)
    (hc : ∀ X Y Z : unLieAlg n,
      c ![unBracket X Y, Z] + c ![unBracket Y Z, X] + c ![unBracket Z X, Y] = 0) :
    ∃ lam : unLieAlg n →L[ℝ] ℝ, ∀ X Y : unLieAlg n, c ![X, Y] = lam (unBracket X Y) := by
  have h2n : (2 * (n : ℝ)) ≠ 0 := by positivity
  -- Helper: antisymmetry of `c`
  have hswap : ∀ U V : unLieAlg n, c ![U, V] = -c ![V, U] := fun U V ↦ by
    have h := c.map_swap ![U, V] (show (0 : Fin 2) ≠ 1 by decide)
    have heq : (![U, V] ∘ Equiv.swap (0 : Fin 2) 1) = ![V, U] := by
      ext k; fin_cases k <;> rfl
    rw [heq] at h
    change c ![V, U] = -c ![U, V] at h
    linarith
  -- Helper: cocycle rewritten as `c(A, [B, C]) = c([A, B], C) + c(B, [A, C])`
  have hcoc : ∀ A B C : unLieAlg n,
      c ![A, unBracket B C] = c ![unBracket A B, C] + c ![B, unBracket A C] := by
    intro A B C
    have h1 := hc A B C
    have h2 : c ![unBracket B C, A] = -c ![A, unBracket B C] := hswap _ _
    have h3 : c ![unBracket C A, B] = -c ![B, unBracket C A] := hswap _ _
    have h4 : unBracket C A = -unBracket A C := unBracket_symm C A
    have h5 : c ![B, -unBracket A C] = -c ![B, unBracket A C] := by
      have hupd : (![B, -unBracket A C] : Fin 2 → unLieAlg n) =
          Function.update ![B, unBracket A C] 1 (-unBracket A C) := by
        ext k; fin_cases k <;> rfl
      rw [hupd, ← neg_one_smul ℝ (unBracket A C), c.map_update_smul]
      have hupd2 : Function.update (![B, unBracket A C] : Fin 2 → unLieAlg n) 1 (unBracket A C) =
          ![B, unBracket A C] := by ext k; fin_cases k <;> rfl
      rw [hupd2]; simp
    rw [h2, h3, h4, h5] at h1
    linarith
  -- Step 1: `c(centralElem n, Y) = 0` for all `Y`
  have hcent : ∀ Y : unLieAlg n, c ![centralElem n, Y] = 0 := by
    intro Y
    have hbr : ∀ A B : unLieAlg n, c ![centralElem n, unBracket A B] = 0 := fun A B ↦ by
      rw [hcoc, unBracket_centralElem, unBracket_centralElem]
      have h0a : c ![0, B] = 0 := c.map_coord_zero (m := ![0, B]) 0 rfl
      have h0b : c ![A, 0] = 0 := c.map_coord_zero (m := ![A, 0]) 1 rfl
      linarith
    have hcas := sum_casimir Y
    have hsum0 : c ![centralElem n,
        ∑ p : Fin n × Fin n, unBracket (unBasisVec p) (unBracket (unBasisVec p) Y)] = 0 := by
      have hlin : ∀ s : Finset (Fin n × Fin n),
          c ![centralElem n, ∑ p ∈ s, unBracket (unBasisVec p) (unBracket (unBasisVec p) Y)] = 0 := by
        intro s
        induction s using Finset.cons_induction with
        | empty => exact c.map_coord_zero (m := ![centralElem n, 0]) 1 rfl
        | cons p s hp ih =>
          rw [Finset.sum_cons]
          have hupd : (![centralElem n, unBracket (unBasisVec p) (unBracket (unBasisVec p) Y) +
              ∑ q ∈ s, unBracket (unBasisVec q) (unBracket (unBasisVec q) Y)] : Fin 2 → unLieAlg n) =
              Function.update ![centralElem n, 0] 1
                (unBracket (unBasisVec p) (unBracket (unBasisVec p) Y) +
                  ∑ q ∈ s, unBracket (unBasisVec q) (unBracket (unBasisVec q) Y)) := by
            ext k; fin_cases k <;> rfl
          rw [hupd, c.map_update_add]
          have ha : Function.update (![centralElem n, 0] : Fin 2 → unLieAlg n) 1
              (unBracket (unBasisVec p) (unBracket (unBasisVec p) Y)) =
              ![centralElem n, unBracket (unBasisVec p) (unBracket (unBasisVec p) Y)] := by
            ext k; fin_cases k <;> rfl
          have hb : Function.update (![centralElem n, 0] : Fin 2 → unLieAlg n) 1
              (∑ q ∈ s, unBracket (unBasisVec q) (unBracket (unBasisVec q) Y)) =
              ![centralElem n, ∑ q ∈ s, unBracket (unBasisVec q) (unBracket (unBasisVec q) Y)] := by
            ext k; fin_cases k <;> rfl
          rw [ha, hb, hbr, ih, add_zero]
      exact hlin Finset.univ
    rw [hcas] at hsum0
    have hupd : (![centralElem n, (-2 * (n : ℝ)) • Y + (2 * (Matrix.trace Y.1).im) • centralElem n] :
        Fin 2 → unLieAlg n) =
        Function.update ![centralElem n, 0] 1
          ((-2 * (n : ℝ)) • Y + (2 * (Matrix.trace Y.1).im) • centralElem n) := by
      ext k; fin_cases k <;> rfl
    rw [hupd, c.map_update_add, c.map_update_smul, c.map_update_smul] at hsum0
    have hself : c (Function.update ![centralElem n, 0] 1 (centralElem n)) = 0 :=
      c.map_eq_zero_of_eq (Function.update ![centralElem n, 0] 1 (centralElem n))
        (i := 0) (j := 1) (by simp) (by decide)
    have hYeq : Function.update (![centralElem n, 0] : Fin 2 → unLieAlg n) 1 Y =
        ![centralElem n, Y] := by ext k; fin_cases k <;> rfl
    rw [hself, smul_zero, add_zero, hYeq, smul_eq_mul] at hsum0
    have hneg : (-2 * (n : ℝ)) ≠ 0 := by linarith [show (0 : ℝ) < 2 * (n : ℝ) by positivity]
    exact (mul_eq_zero.mp hsum0).resolve_left hneg
  -- Step 2: `∑ p, c([e_p, [e_p, X]], Y) = (-2 * n) * c(X, Y)`
  have hcas_c : ∀ X Y : unLieAlg n,
      ∑ p : Fin n × Fin n, c ![unBracket (unBasisVec p) (unBracket (unBasisVec p) X), Y] =
        (-2 * (n : ℝ)) * c ![X, Y] := by
    intro X Y
    have hsum : ∑ p : Fin n × Fin n, c ![unBracket (unBasisVec p) (unBracket (unBasisVec p) X), Y] =
        c ![∑ p : Fin n × Fin n, unBracket (unBasisVec p) (unBracket (unBasisVec p) X), Y] := by
      have h : ∀ s : Finset (Fin n × Fin n),
          ∑ p ∈ s, c ![unBracket (unBasisVec p) (unBracket (unBasisVec p) X), Y] =
            c ![∑ p ∈ s, unBracket (unBasisVec p) (unBracket (unBasisVec p) X), Y] := by
        intro s
        induction s using Finset.cons_induction with
        | empty => symm; exact c.map_coord_zero (m := ![0, Y]) 0 rfl
        | cons p s hp ih =>
          rw [Finset.sum_cons, Finset.sum_cons, ih]
          have hupd : (![unBracket (unBasisVec p) (unBracket (unBasisVec p) X) +
              ∑ q ∈ s, unBracket (unBasisVec q) (unBracket (unBasisVec q) X), Y] : Fin 2 → unLieAlg n) =
              Function.update ![0, Y] 0
                (unBracket (unBasisVec p) (unBracket (unBasisVec p) X) +
                  ∑ q ∈ s, unBracket (unBasisVec q) (unBracket (unBasisVec q) X)) := by
            ext k; fin_cases k <;> rfl
          rw [hupd, c.map_update_add]
          congr 1
          · congr 1; ext k; fin_cases k <;> rfl
          · congr 1; ext k; fin_cases k <;> rfl
      exact h Finset.univ
    rw [hsum, sum_casimir X]
    have hupd : (![(-2 * (n : ℝ)) • X + (2 * (Matrix.trace X.1).im) • centralElem n, Y] :
        Fin 2 → unLieAlg n) =
        Function.update ![0, Y] 0
          ((-2 * (n : ℝ)) • X + (2 * (Matrix.trace X.1).im) • centralElem n) := by
      ext k; fin_cases k <;> rfl
    rw [hupd, c.map_update_add, c.map_update_smul, c.map_update_smul]
    have h1 : Function.update (![0, Y] : Fin 2 → unLieAlg n) 0 X = ![X, Y] := by
      ext k; fin_cases k <;> rfl
    have h2 : Function.update (![0, Y] : Fin 2 → unLieAlg n) 0 (centralElem n) =
        ![centralElem n, Y] := by ext k; fin_cases k <;> rfl
    rw [h1, h2, hcent Y, smul_zero, add_zero, smul_eq_mul]
  -- Step 3: `∑ p, c(e_p, [[e_p, X], Y]) = -n * c(X, Y)`
  have hhalf : ∀ X Y : unLieAlg n,
      ∑ p : Fin n × Fin n, c ![unBasisVec p, unBracket (unBracket (unBasisVec p) X) Y] =
        -(n : ℝ) * c ![X, Y] := by
    intro X Y
    have h1 : ∑ p : Fin n × Fin n, c ![unBasisVec p, unBracket (unBracket (unBasisVec p) X) Y] =
        (∑ p : Fin n × Fin n, c ![unBracket (unBasisVec p) (unBracket (unBasisVec p) X), Y]) +
        (∑ p : Fin n × Fin n, c ![unBracket (unBasisVec p) X, unBracket (unBasisVec p) Y]) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ hcoc (unBasisVec p) (unBracket (unBasisVec p) X) Y
    rw [hcas_c X Y, sum_bilinear_bracket_bracket c X Y] at h1
    linarith
  -- Step 4: define `lam Z = -(2 * n)⁻¹ * ∑ p, c(e_p, [e_p, Z])`
  let lamLin : unLieAlg n →ₗ[ℝ] ℝ :=
    { toFun := fun Z ↦ -(2 * (n : ℝ))⁻¹ * ∑ p : Fin n × Fin n, c ![unBasisVec p, unBracket (unBasisVec p) Z]
      map_add' := fun Z₁ Z₂ ↦ by
        rw [← mul_add]; congr 1; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [unBracket_add_right]
        have hupd : (![unBasisVec p, unBracket (unBasisVec p) Z₁ + unBracket (unBasisVec p) Z₂] :
            Fin 2 → unLieAlg n) =
            Function.update ![unBasisVec p, 0] 1
              (unBracket (unBasisVec p) Z₁ + unBracket (unBasisVec p) Z₂) := by
          ext k; fin_cases k <;> rfl
        rw [hupd, c.map_update_add]
        congr 1
        · congr 1; ext k; fin_cases k <;> rfl
        · congr 1; ext k; fin_cases k <;> rfl
      map_smul' := fun r Z ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        have hsum : ∑ p : Fin n × Fin n, c ![unBasisVec p, unBracket (unBasisVec p) (r • Z)] =
            r * ∑ p : Fin n × Fin n, c ![unBasisVec p, unBracket (unBasisVec p) Z] := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [unBracket_smul_right]
          have hupd : (![unBasisVec p, r • unBracket (unBasisVec p) Z] : Fin 2 → unLieAlg n) =
              Function.update ![unBasisVec p, 0] 1 (r • unBracket (unBasisVec p) Z) := by
            ext k; fin_cases k <;> rfl
          rw [hupd, c.map_update_smul, smul_eq_mul]
          congr 2; ext k; fin_cases k <;> rfl
        rw [hsum]; ring }
  -- Continuity of `lamLin` since `unLieAlg n` is finite-dimensional
  have : FiniteDimensional ℝ (unLieAlg n) := Module.Finite.of_basis (unBasis n)
  refine ⟨lamLin.toContinuousLinearMap, fun X Y ↦ ?_⟩
  change c ![X, Y] = -(2 * (n : ℝ))⁻¹ *
    ∑ p : Fin n × Fin n, c ![unBasisVec p, unBracket (unBasisVec p) (unBracket X Y)]
  have hjac : ∑ p : Fin n × Fin n, c ![unBasisVec p, unBracket (unBasisVec p) (unBracket X Y)] =
      (∑ p : Fin n × Fin n, c ![unBasisVec p, unBracket (unBracket (unBasisVec p) X) Y]) +
      (∑ p : Fin n × Fin n, c ![unBasisVec p, unBracket X (unBracket (unBasisVec p) Y)]) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [unBracket_jacobi]
    have hupd : (![unBasisVec p, unBracket (unBracket (unBasisVec p) X) Y +
        unBracket X (unBracket (unBasisVec p) Y)] : Fin 2 → unLieAlg n) =
        Function.update ![unBasisVec p, 0] 1
          (unBracket (unBracket (unBasisVec p) X) Y +
            unBracket X (unBracket (unBasisVec p) Y)) := by
      ext k; fin_cases k <;> rfl
    rw [hupd, c.map_update_add]
    congr 1
    · congr 1; ext k; fin_cases k <;> rfl
    · congr 1; ext k; fin_cases k <;> rfl
  have hsecond : ∑ p : Fin n × Fin n, c ![unBasisVec p, unBracket X (unBracket (unBasisVec p) Y)] =
      -(n : ℝ) * c ![X, Y] := by
    have hneg : ∀ p : Fin n × Fin n,
        c ![unBasisVec p, unBracket X (unBracket (unBasisVec p) Y)] =
          -c ![unBasisVec p, unBracket (unBracket (unBasisVec p) Y) X] := fun p ↦ by
      rw [unBracket_symm X (unBracket (unBasisVec p) Y)]
      have hupd : (![unBasisVec p, -unBracket (unBracket (unBasisVec p) Y) X] :
          Fin 2 → unLieAlg n) =
          Function.update ![unBasisVec p, 0] 1
            ((-1 : ℝ) • unBracket (unBracket (unBasisVec p) Y) X) := by
        ext k; fin_cases k <;> simp
      rw [hupd, c.map_update_smul, smul_eq_mul]
      have hupd2 : Function.update (![unBasisVec p, 0] : Fin 2 → unLieAlg n) 1
          (unBracket (unBracket (unBasisVec p) Y) X) =
          ![unBasisVec p, unBracket (unBracket (unBasisVec p) Y) X] := by
        ext k; fin_cases k <;> rfl
      rw [hupd2]; ring
    simp_rw [hneg, Finset.sum_neg_distrib, hhalf Y X, hswap Y X]
    ring
  rw [hjac, hhalf X Y, hsecond]
  field_simp
  ring

end LieAlgebra

section Wedge

open Finset

/-- Normalized exterior (wedge) product of two real-valued continuous alternating maps:
`(α ∧ β)(v) = (p! q!)⁻¹ ∑_{σ ∈ Perm(Fin (p+q))} sign(σ) α(v ∘ σ ∘ castAdd q) β(v ∘ σ ∘ natAdd p)`. -/
noncomputable def wedge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : ℕ}
    (α : E [⋀^Fin p]→L[ℝ] ℝ) (β : E [⋀^Fin q]→L[ℝ] ℝ) : E [⋀^Fin (p + q)]→L[ℝ] ℝ :=
  AlternatingMap.mkContinuous
    { toFun := fun v ↦
        ((p.factorial * q.factorial : ℝ)⁻¹) *
          ∑ σ : Equiv.Perm (Fin (p + q)),
            (Equiv.Perm.sign σ : ℝ) *
              α (fun i : Fin p ↦ v (σ (Fin.castAdd q i))) *
              β (fun j : Fin q ↦ v (σ (Fin.natAdd p j)))
      map_update_add' := fun v k a b ↦ by
        simp only [← mul_add, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        -- `σ⁻¹ k` is either in `castAdd q` or in `natAdd p`
        have hsplit : (σ.symm k : ℕ) < p ∨ p ≤ (σ.symm k : ℕ) := lt_or_ge _ _
        rcases hsplit with hlt | hge
        · let i₀ : Fin p := ⟨σ.symm k, hlt⟩
          have hi₀ : σ (Fin.castAdd q i₀) = k := by
            have : Fin.castAdd q i₀ = σ.symm k := Fin.ext rfl
            rw [this, Equiv.apply_symm_apply]
          have hβ : ∀ x : E, (fun j : Fin q ↦ Function.update v k x (σ (Fin.natAdd p j))) =
              (fun j : Fin q ↦ v (σ (Fin.natAdd p j))) := fun x ↦ by
            ext j
            apply Function.update_of_ne
            intro h
            have h1 := congr_arg (fun z ↦ (σ.symm z : ℕ)) h
            simp only [Equiv.symm_apply_apply, Fin.val_natAdd] at h1
            omega
          have hα : ∀ x : E, (fun i : Fin p ↦ Function.update v k x (σ (Fin.castAdd q i))) =
              Function.update (fun i : Fin p ↦ v (σ (Fin.castAdd q i))) i₀ x := fun x ↦ by
            ext i
            by_cases hi : i = i₀
            · subst hi; simp [hi₀]
            · have hne : σ (Fin.castAdd q i) ≠ k := by
                intro h
                apply hi
                apply Fin.ext
                have h1 := congr_arg (fun z ↦ (σ.symm z : ℕ)) h
                simpa [i₀] using h1
              simp [hi, hne]
          simp only [hβ, hα, α.map_update_add]
          ring
        · let j₀ : Fin q := ⟨(σ.symm k : ℕ) - p, by omega⟩
          have hj₀ : σ (Fin.natAdd p j₀) = k := by
            have : Fin.natAdd p j₀ = σ.symm k := by ext; simp [j₀]; omega
            rw [this, Equiv.apply_symm_apply]
          have hα : ∀ x : E, (fun i : Fin p ↦ Function.update v k x (σ (Fin.castAdd q i))) =
              (fun i : Fin p ↦ v (σ (Fin.castAdd q i))) := fun x ↦ by
            ext i
            apply Function.update_of_ne
            intro h
            have h1 := congr_arg (fun z ↦ (σ.symm z : ℕ)) h
            simp only [Equiv.symm_apply_apply, Fin.val_castAdd] at h1
            omega
          have hβ : ∀ x : E, (fun j : Fin q ↦ Function.update v k x (σ (Fin.natAdd p j))) =
              Function.update (fun j : Fin q ↦ v (σ (Fin.natAdd p j))) j₀ x := fun x ↦ by
            ext j
            by_cases hj : j = j₀
            · subst hj; simp [hj₀]
            · have hne : σ (Fin.natAdd p j) ≠ k := by
                intro h
                apply hj
                apply Fin.ext
                have h1 := congr_arg (fun z ↦ (σ.symm z : ℕ)) h
                simp only [Equiv.symm_apply_apply, Fin.val_natAdd] at h1
                change (j : ℕ) = (σ.symm k : ℕ) - p
                omega
              simp [hj, hne]
          simp only [hα, hβ, β.map_update_add]
          ring
      map_update_smul' := fun v k c a ↦ by
        simp only [smul_eq_mul]
        rw [mul_left_comm]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        have hsplit : (σ.symm k : ℕ) < p ∨ p ≤ (σ.symm k : ℕ) := lt_or_ge _ _
        rcases hsplit with hlt | hge
        · let i₀ : Fin p := ⟨σ.symm k, hlt⟩
          have hi₀ : σ (Fin.castAdd q i₀) = k := by
            have : Fin.castAdd q i₀ = σ.symm k := Fin.ext rfl
            rw [this, Equiv.apply_symm_apply]
          have hβ : ∀ x : E, (fun j : Fin q ↦ Function.update v k x (σ (Fin.natAdd p j))) =
              (fun j : Fin q ↦ v (σ (Fin.natAdd p j))) := fun x ↦ by
            ext j
            apply Function.update_of_ne
            intro h
            have h1 := congr_arg (fun z ↦ (σ.symm z : ℕ)) h
            simp only [Equiv.symm_apply_apply, Fin.val_natAdd] at h1
            omega
          have hα : ∀ x : E, (fun i : Fin p ↦ Function.update v k x (σ (Fin.castAdd q i))) =
              Function.update (fun i : Fin p ↦ v (σ (Fin.castAdd q i))) i₀ x := fun x ↦ by
            ext i
            by_cases hi : i = i₀
            · subst hi; simp [hi₀]
            · have hne : σ (Fin.castAdd q i) ≠ k := by
                intro h
                apply hi
                apply Fin.ext
                have h1 := congr_arg (fun z ↦ (σ.symm z : ℕ)) h
                simpa [i₀] using h1
              simp [hi, hne]
          simp only [hβ, hα, α.map_update_smul, smul_eq_mul]
          ring
        · let j₀ : Fin q := ⟨(σ.symm k : ℕ) - p, by omega⟩
          have hj₀ : σ (Fin.natAdd p j₀) = k := by
            have : Fin.natAdd p j₀ = σ.symm k := by ext; simp [j₀]; omega
            rw [this, Equiv.apply_symm_apply]
          have hα : ∀ x : E, (fun i : Fin p ↦ Function.update v k x (σ (Fin.castAdd q i))) =
              (fun i : Fin p ↦ v (σ (Fin.castAdd q i))) := fun x ↦ by
            ext i
            apply Function.update_of_ne
            intro h
            have h1 := congr_arg (fun z ↦ (σ.symm z : ℕ)) h
            simp only [Equiv.symm_apply_apply, Fin.val_castAdd] at h1
            omega
          have hβ : ∀ x : E, (fun j : Fin q ↦ Function.update v k x (σ (Fin.natAdd p j))) =
              Function.update (fun j : Fin q ↦ v (σ (Fin.natAdd p j))) j₀ x := fun x ↦ by
            ext j
            by_cases hj : j = j₀
            · subst hj; simp [hj₀]
            · have hne : σ (Fin.natAdd p j) ≠ k := by
                intro h
                apply hj
                apply Fin.ext
                have h1 := congr_arg (fun z ↦ (σ.symm z : ℕ)) h
                simp only [Equiv.symm_apply_apply, Fin.val_natAdd] at h1
                change (j : ℕ) = (σ.symm k : ℕ) - p
                omega
              simp [hj, hne]
          simp only [hα, hβ, β.map_update_smul, smul_eq_mul]
          ring
      map_eq_zero_of_eq' := fun v i j hv hij ↦ by
        suffices hsum : ∑ σ : Equiv.Perm (Fin (p + q)),
            (Equiv.Perm.sign σ : ℝ) *
              α (fun a : Fin p ↦ v (σ (Fin.castAdd q a))) *
              β (fun b : Fin q ↦ v (σ (Fin.natAdd p b))) = 0 by
          rw [hsum, mul_zero]
        let s : Equiv.Perm (Fin (p + q)) := Equiv.swap i j
        have hv_s : ∀ k, v (s k) = v k := fun k ↦ by
          by_cases hki : k = i
          · subst hki; simp [s, hv]
          · by_cases hkj : k = j
            · subst hkj; simp [s, hv]
            · simp [s, Equiv.swap_apply_of_ne_of_ne hki hkj]
        have hsign : (Equiv.Perm.sign s : ℝ) = -1 := by
          rw [Equiv.Perm.sign_swap hij]; norm_num
        have hshift : ∀ σ : Equiv.Perm (Fin (p + q)),
            (Equiv.Perm.sign (s * σ) : ℝ) *
              α (fun a : Fin p ↦ v ((s * σ) (Fin.castAdd q a))) *
              β (fun b : Fin q ↦ v ((s * σ) (Fin.natAdd p b))) =
            -((Equiv.Perm.sign σ : ℝ) *
              α (fun a : Fin p ↦ v (σ (Fin.castAdd q a))) *
              β (fun b : Fin q ↦ v (σ (Fin.natAdd p b)))) := fun σ ↦ by
          have h1 : (Equiv.Perm.sign (s * σ) : ℝ) = -(Equiv.Perm.sign σ : ℝ) := by
            rw [map_mul, Units.val_mul, Int.cast_mul, hsign]; ring
          simp only [Equiv.Perm.mul_apply, hv_s, h1]
          ring
        have heq := Equiv.sum_comp (Equiv.mulLeft s)
          (fun σ : Equiv.Perm (Fin (p + q)) ↦
            (Equiv.Perm.sign σ : ℝ) *
              α (fun a : Fin p ↦ v (σ (Fin.castAdd q a))) *
              β (fun b : Fin q ↦ v (σ (Fin.natAdd p b))))
        simp only [Equiv.coe_mulLeft, hshift, Finset.sum_neg_distrib] at heq
        linarith }
    (((p.factorial * q.factorial : ℝ)⁻¹) * ((p + q).factorial : ℝ) * ‖α‖ * ‖β‖)
    (fun v ↦ by
      have hpos : (0 : ℝ) ≤ (p.factorial * q.factorial : ℝ)⁻¹ := by positivity
      calc ‖((p.factorial * q.factorial : ℝ)⁻¹) *
              ∑ σ : Equiv.Perm (Fin (p + q)),
                (Equiv.Perm.sign σ : ℝ) *
                  α (fun i : Fin p ↦ v (σ (Fin.castAdd q i))) *
                  β (fun j : Fin q ↦ v (σ (Fin.natAdd p j)))‖
          = ((p.factorial * q.factorial : ℝ)⁻¹) *
              ‖∑ σ : Equiv.Perm (Fin (p + q)),
                (Equiv.Perm.sign σ : ℝ) *
                  α (fun i : Fin p ↦ v (σ (Fin.castAdd q i))) *
                  β (fun j : Fin q ↦ v (σ (Fin.natAdd p j)))‖ := by
            rw [norm_mul, Real.norm_of_nonneg hpos]
        _ ≤ ((p.factorial * q.factorial : ℝ)⁻¹) *
              ∑ σ : Equiv.Perm (Fin (p + q)),
                ‖(Equiv.Perm.sign σ : ℝ) *
                  α (fun i : Fin p ↦ v (σ (Fin.castAdd q i))) *
                  β (fun j : Fin q ↦ v (σ (Fin.natAdd p j)))‖ := by
            gcongr; exact norm_sum_le _ _
        _ ≤ ((p.factorial * q.factorial : ℝ)⁻¹) *
              ∑ _σ : Equiv.Perm (Fin (p + q)), ‖α‖ * ‖β‖ * ∏ k : Fin (p + q), ‖v k‖ := by
            gcongr with σ
            have hsign : ‖(Equiv.Perm.sign σ : ℝ)‖ = 1 := by
              rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
            have hα := α.le_opNorm (fun i : Fin p ↦ v (σ (Fin.castAdd q i)))
            have hβ := β.le_opNorm (fun j : Fin q ↦ v (σ (Fin.natAdd p j)))
            have hprod : (∏ i : Fin p, ‖v (σ (Fin.castAdd q i))‖) *
                (∏ j : Fin q, ‖v (σ (Fin.natAdd p j))‖) = ∏ k : Fin (p + q), ‖v k‖ := by
              rw [← Fin.prod_univ_add (f := fun k : Fin (p + q) ↦ ‖v (σ k)‖)]
              exact Equiv.prod_comp σ (fun k : Fin (p + q) ↦ ‖v k‖)
            calc ‖(Equiv.Perm.sign σ : ℝ) *
                    α (fun i : Fin p ↦ v (σ (Fin.castAdd q i))) *
                    β (fun j : Fin q ↦ v (σ (Fin.natAdd p j)))‖
                = ‖(Equiv.Perm.sign σ : ℝ)‖ *
                    ‖α (fun i : Fin p ↦ v (σ (Fin.castAdd q i)))‖ *
                    ‖β (fun j : Fin q ↦ v (σ (Fin.natAdd p j)))‖ := by
                  rw [norm_mul, norm_mul]
              _ = ‖α (fun i : Fin p ↦ v (σ (Fin.castAdd q i)))‖ *
                    ‖β (fun j : Fin q ↦ v (σ (Fin.natAdd p j)))‖ := by rw [hsign, one_mul]
              _ ≤ (‖α‖ * ∏ i : Fin p, ‖v (σ (Fin.castAdd q i))‖) *
                    (‖β‖ * ∏ j : Fin q, ‖v (σ (Fin.natAdd p j))‖) := by gcongr
              _ = ‖α‖ * ‖β‖ * ((∏ i : Fin p, ‖v (σ (Fin.castAdd q i))‖) *
                    (∏ j : Fin q, ‖v (σ (Fin.natAdd p j))‖)) := by ring
              _ = ‖α‖ * ‖β‖ * ∏ k : Fin (p + q), ‖v k‖ := by rw [hprod]
        _ = ((p.factorial * q.factorial : ℝ)⁻¹) * ((p + q).factorial : ℝ) * ‖α‖ * ‖β‖ *
              ∏ k : Fin (p + q), ‖v k‖ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              nsmul_eq_mul]
            ring)

lemma wedge_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : ℕ}
    (α : E [⋀^Fin p]→L[ℝ] ℝ) (β : E [⋀^Fin q]→L[ℝ] ℝ) (v : Fin (p + q) → E) :
    wedge α β v = ((p.factorial * q.factorial : ℝ)⁻¹) *
      ∑ σ : Equiv.Perm (Fin (p + q)),
        (Equiv.Perm.sign σ : ℝ) *
          α (fun i : Fin p ↦ v (σ (Fin.castAdd q i))) *
          β (fun j : Fin q ↦ v (σ (Fin.natAdd p j))) := rfl

lemma wedge_compContinuousLinearMap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p q : ℕ}
    (α : F [⋀^Fin p]→L[ℝ] ℝ) (β : F [⋀^Fin q]→L[ℝ] ℝ) (L : E →L[ℝ] F) :
    (wedge α β).compContinuousLinearMap L =
      wedge (α.compContinuousLinearMap L) (β.compContinuousLinearMap L) := by
  ext v; rfl

lemma norm_wedge_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : ℕ}
    (α : E [⋀^Fin p]→L[ℝ] ℝ) (β : E [⋀^Fin q]→L[ℝ] ℝ) :
    ‖wedge α β‖ ≤ ((p.factorial * q.factorial : ℝ)⁻¹) * ((p + q).factorial : ℝ) * ‖α‖ * ‖β‖ := by
  refine (wedge α β).opNorm_le_bound (by positivity) fun v ↦ ?_
  have hpos : (0 : ℝ) ≤ (p.factorial * q.factorial : ℝ)⁻¹ := by positivity
  calc ‖wedge α β v‖
      = ((p.factorial * q.factorial : ℝ)⁻¹) *
          ‖∑ σ : Equiv.Perm (Fin (p + q)),
            (Equiv.Perm.sign σ : ℝ) *
              α (fun i : Fin p ↦ v (σ (Fin.castAdd q i))) *
              β (fun j : Fin q ↦ v (σ (Fin.natAdd p j)))‖ := by
        rw [wedge_apply, norm_mul, Real.norm_of_nonneg hpos]
    _ ≤ ((p.factorial * q.factorial : ℝ)⁻¹) *
          ∑ σ : Equiv.Perm (Fin (p + q)),
            ‖(Equiv.Perm.sign σ : ℝ) *
              α (fun i : Fin p ↦ v (σ (Fin.castAdd q i))) *
              β (fun j : Fin q ↦ v (σ (Fin.natAdd p j)))‖ := by
        gcongr; exact norm_sum_le _ _
    _ ≤ ((p.factorial * q.factorial : ℝ)⁻¹) *
          ∑ _σ : Equiv.Perm (Fin (p + q)), ‖α‖ * ‖β‖ * ∏ k : Fin (p + q), ‖v k‖ := by
        gcongr with σ
        have hsign : ‖(Equiv.Perm.sign σ : ℝ)‖ = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        have hα := α.le_opNorm (fun i : Fin p ↦ v (σ (Fin.castAdd q i)))
        have hβ := β.le_opNorm (fun j : Fin q ↦ v (σ (Fin.natAdd p j)))
        have hprod : (∏ i : Fin p, ‖v (σ (Fin.castAdd q i))‖) *
            (∏ j : Fin q, ‖v (σ (Fin.natAdd p j))‖) = ∏ k : Fin (p + q), ‖v k‖ := by
          rw [← Fin.prod_univ_add (f := fun k : Fin (p + q) ↦ ‖v (σ k)‖)]
          exact Equiv.prod_comp σ (fun k : Fin (p + q) ↦ ‖v k‖)
        calc ‖(Equiv.Perm.sign σ : ℝ) *
                α (fun i : Fin p ↦ v (σ (Fin.castAdd q i))) *
                β (fun j : Fin q ↦ v (σ (Fin.natAdd p j)))‖
            = ‖(Equiv.Perm.sign σ : ℝ)‖ *
                ‖α (fun i : Fin p ↦ v (σ (Fin.castAdd q i)))‖ *
                ‖β (fun j : Fin q ↦ v (σ (Fin.natAdd p j)))‖ := by
              rw [norm_mul, norm_mul]
          _ = ‖α (fun i : Fin p ↦ v (σ (Fin.castAdd q i)))‖ *
                ‖β (fun j : Fin q ↦ v (σ (Fin.natAdd p j)))‖ := by rw [hsign, one_mul]
          _ ≤ (‖α‖ * ∏ i : Fin p, ‖v (σ (Fin.castAdd q i))‖) *
                (‖β‖ * ∏ j : Fin q, ‖v (σ (Fin.natAdd p j))‖) := by gcongr
          _ = ‖α‖ * ‖β‖ * ((∏ i : Fin p, ‖v (σ (Fin.castAdd q i))‖) *
                (∏ j : Fin q, ‖v (σ (Fin.natAdd p j))‖)) := by ring
          _ = ‖α‖ * ‖β‖ * ∏ k : Fin (p + q), ‖v k‖ := by rw [hprod]
    _ = ((p.factorial * q.factorial : ℝ)⁻¹) * ((p + q).factorial : ℝ) * ‖α‖ * ‖β‖ *
          ∏ k : Fin (p + q), ‖v k‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        ring

lemma isBoundedBilinearMap_wedge (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (p q : ℕ) :
    IsBoundedBilinearMap ℝ
      (fun x : (E [⋀^Fin p]→L[ℝ] ℝ) × (E [⋀^Fin q]→L[ℝ] ℝ) ↦ wedge x.1 x.2) where
  add_left α₁ α₂ β := by
    ext v
    simp only [wedge_apply, ContinuousAlternatingMap.add_apply, mul_add, add_mul,
      Finset.sum_add_distrib]
  smul_left c α β := by
    ext v
    simp only [wedge_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    rw [mul_left_comm]; congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ by ring
  add_right α β₁ β₂ := by
    ext v
    simp only [wedge_apply, ContinuousAlternatingMap.add_apply, mul_add, Finset.sum_add_distrib]
  smul_right c α β := by
    ext v
    simp only [wedge_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    rw [mul_left_comm]; congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ by ring
  bound := by
    refine ⟨((p.factorial * q.factorial : ℝ)⁻¹) * ((p + q).factorial : ℝ), by positivity, fun α β ↦ ?_⟩
    simpa [mul_assoc] using norm_wedge_le α β

/-- Bijection between `Fin (n + 1) × Perm (Fin n)` and `Perm (Fin (n + 1))` parameterized by a
fixed column `a : Fin (n + 1)`: sends `(b, σ)` to the permutation mapping `a ↦ b` and
`a.succAbove k ↦ b.succAbove (σ k)`, with sign `(-1)^(a + b) * sign σ`. -/
def permInsertAt {n : ℕ} (a : Fin (n + 1)) :
    Fin (n + 1) × Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin (n + 1)) where
  toFun := fun p ↦ p.1.cycleRange.symm * Equiv.Perm.decomposeFin.symm (0, p.2) * a.cycleRange
  invFun := fun τ ↦
    (τ a, (Equiv.Perm.decomposeFin ((τ a).cycleRange * τ * a.cycleRange.symm)).2)
  left_inv := fun ⟨b, σ⟩ ↦ by
    dsimp only
    have ha : (b.cycleRange.symm * Equiv.Perm.decomposeFin.symm (0, σ) * a.cycleRange) a = b := by
      simp [Equiv.Perm.mul_apply]
    ext
    · exact congr_arg Fin.val ha
    · dsimp only
      rw [ha]
      have hmul : b.cycleRange * (b.cycleRange.symm * Equiv.Perm.decomposeFin.symm (0, σ) *
          a.cycleRange) * a.cycleRange.symm = Equiv.Perm.decomposeFin.symm (0, σ) := by
        ext x; simp [Equiv.Perm.mul_apply]
      rw [hmul, Equiv.apply_symm_apply]
  right_inv := fun τ ↦ by
    dsimp only
    have h0 : (Equiv.Perm.decomposeFin ((τ a).cycleRange * τ * a.cycleRange.symm)).1 = 0 := by
      have h := Equiv.Perm.decomposeFin_symm_apply_zero
        (Equiv.Perm.decomposeFin ((τ a).cycleRange * τ * a.cycleRange.symm)).1
        (Equiv.Perm.decomposeFin ((τ a).cycleRange * τ * a.cycleRange.symm)).2
      rw [Equiv.symm_apply_apply] at h
      simpa [Equiv.Perm.mul_apply] using h.symm
    have hpair : ((0 : Fin (n + 1)),
        (Equiv.Perm.decomposeFin ((τ a).cycleRange * τ * a.cycleRange.symm)).2) =
        Equiv.Perm.decomposeFin ((τ a).cycleRange * τ * a.cycleRange.symm) := by
      ext
      · exact congr_arg Fin.val h0.symm
      · rfl
    rw [hpair, Equiv.symm_apply_apply]
    ext x; simp [Equiv.Perm.mul_apply]

lemma permInsertAt_apply_self {n : ℕ} (a b : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    permInsertAt a (b, σ) a = b := by
  simp [permInsertAt, Equiv.Perm.mul_apply]

lemma permInsertAt_apply_succAbove {n : ℕ} (a b : Fin (n + 1)) (σ : Equiv.Perm (Fin n))
    (k : Fin n) :
    permInsertAt a (b, σ) (a.succAbove k) = b.succAbove (σ k) := by
  simp [permInsertAt, Equiv.Perm.mul_apply, Equiv.Perm.decomposeFin_symm_apply_succ]

lemma sign_permInsertAt {n : ℕ} (a b : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    (Equiv.Perm.sign (permInsertAt a (b, σ)) : ℝ) =
      (-1 : ℝ) ^ (a.val + b.val) * (Equiv.Perm.sign σ : ℝ) := by
  simp only [permInsertAt, Equiv.coe_fn_mk, map_mul, Equiv.Perm.sign_symm,
    Fin.sign_cycleRange, Equiv.Perm.decomposeFin.symm_sign, ↓reduceIte, one_mul]
  push_cast
  rw [pow_add]
  ring

/-- Graded Leibniz rule for `extDeriv` and `wedge`! -/
theorem extDeriv_wedge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : ℕ}
    {α : E → E [⋀^Fin p]→L[ℝ] ℝ} {β : E → E [⋀^Fin q]→L[ℝ] ℝ} {x : E}
    (hα : DifferentiableAt ℝ α x) (hβ : DifferentiableAt ℝ β x)
    (v : Fin (p + q + 1) → E) :
    extDeriv (fun y ↦ wedge (α y) (β y)) x v =
      wedge (extDeriv α x) (β x) (v ∘ Fin.cast (Nat.succ_add p q)) +
      (-1 : ℝ) ^ p * wedge (α x) (extDeriv β x) v := by
  have hclm : HasFDerivAt (fun y ↦ wedge (α y) (β y))
      (((isBoundedBilinearMap_wedge E p q).deriv (α x, β x)).comp
        ((fderiv ℝ α x).prod (fderiv ℝ β x))) x := by
    simpa only [Function.comp_def] using
      ((isBoundedBilinearMap_wedge E p q).hasFDerivAt (α x, β x)).comp x
        (hα.hasFDerivAt.prodMk hβ.hasFDerivAt)
  have hdiff : DifferentiableAt ℝ (fun y ↦ wedge (α y) (β y)) x := hclm.differentiableAt
  have hfderiv : ∀ u : E,
      fderiv ℝ (fun y ↦ wedge (α y) (β y)) x u =
        wedge (fderiv ℝ α x u) (β x) + wedge (α x) (fderiv ℝ β x u) := fun u ↦ by
    rw [hclm.fderiv]
    simp [IsBoundedBilinearMap.deriv_apply, add_comm]
  rw [extDeriv_apply hdiff]
  have hlhs : ∑ i : Fin (p + q + 1), ((-1 : ℤ) ^ i.val) •
      fderiv ℝ (fun y ↦ wedge (α y) (β y) (i.removeNth v)) x (v i) =
      (∑ i : Fin (p + q + 1), (-1 : ℝ) ^ i.val *
        wedge (fderiv ℝ α x (v i)) (β x) (i.removeNth v)) +
      (∑ i : Fin (p + q + 1), (-1 : ℝ) ^ i.val *
        wedge (α x) (fderiv ℝ β x (v i)) (i.removeNth v)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fderiv_continuousAlternatingMap_apply_const_apply hdiff, hfderiv]
    simp [zsmul_eq_mul]
  rw [hlhs]
  congr 1
  · -- First term: `∑ i, (-1)^i * wedge (Dα x (v i)) (β x) (i.removeNth v)`
    -- equals `wedge (extDeriv α x) (β x) (v ∘ cast)`
    rw [wedge_apply]
    -- Re-index `Fin ((p + 1) + q)` via `Fin.cast (Nat.succ_add p q)`
    have hsum1 : ∀ j : Fin (p + 1),
        ∑ τ : Equiv.Perm (Fin ((p + 1) + q)),
          (Equiv.Perm.sign τ : ℝ) *
            ((-1 : ℝ) ^ j.val *
              fderiv ℝ α x (v (Fin.cast (Nat.succ_add p q) (τ (Fin.castAdd q j))))
                (j.removeNth (fun a : Fin (p + 1) ↦
                  v (Fin.cast (Nat.succ_add p q) (τ (Fin.castAdd q a)))))) *
            β x (fun b : Fin q ↦ v (Fin.cast (Nat.succ_add p q) (τ (Fin.natAdd (p + 1) b)))) =
        ∑ i : Fin (p + q + 1), (-1 : ℝ) ^ i.val *
          ∑ σ : Equiv.Perm (Fin (p + q)),
            (Equiv.Perm.sign σ : ℝ) *
              fderiv ℝ α x (v i) (fun a : Fin p ↦ i.removeNth v (σ (Fin.castAdd q a))) *
              β x (fun b : Fin q ↦ i.removeNth v (σ (Fin.natAdd p b))) := by
      intro j
      -- Conjugate `τ : Perm (Fin ((p + 1) + q))` to `Perm (Fin (p + q + 1))` via `finCongr (Nat.succ_add p q)`
      let e := finCongr (Nat.succ_add p q)
      let a₀ : Fin (p + q + 1) := e (Fin.castAdd q j)
      have ha₀_val : a₀.val = j.val := rfl
      -- Equiv `Fin (p + q + 1) × Perm (Fin (p + q)) ≃ Perm (Fin ((p + 1) + q))`
      let Φ : Fin (p + q + 1) × Equiv.Perm (Fin (p + q)) ≃ Equiv.Perm (Fin ((p + 1) + q)) :=
        (permInsertAt a₀).trans (Equiv.permCongr e.symm)
      rw [← Equiv.sum_comp Φ, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have hsignΦ : (Equiv.Perm.sign (Φ (i, σ)) : ℝ) =
          (-1 : ℝ) ^ (j.val + i.val) * (Equiv.Perm.sign σ : ℝ) := by
        simp only [Φ, Equiv.trans_apply, Equiv.Perm.sign_permCongr,
          sign_permInsertAt, ha₀_val]
      have hΦ_apply : ∀ k : Fin ((p + 1) + q),
          Fin.cast (Nat.succ_add p q) (Φ (i, σ) k) = permInsertAt a₀ (i, σ) (e k) := fun k ↦ by
        simp [Φ, e]
      have hΦ_j : Fin.cast (Nat.succ_add p q) (Φ (i, σ) (Fin.castAdd q j)) = i := by
        rw [hΦ_apply, show e (Fin.castAdd q j) = a₀ from rfl, permInsertAt_apply_self]
      have hΦ_a : ∀ a : Fin p,
          Fin.cast (Nat.succ_add p q) (Φ (i, σ) (Fin.castAdd q (j.succAbove a))) =
            i.succAbove (σ (Fin.castAdd q a)) := fun a ↦ by
        rw [hΦ_apply]
        have h1 : e (Fin.castAdd q (j.succAbove a)) = a₀.succAbove (Fin.castAdd q a) := by
          apply Fin.ext
          change (j.succAbove a).val = (a₀.succAbove (Fin.castAdd q a)).val
          simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_castAdd, ha₀_val]
          split_ifs <;> simp
        rw [h1, permInsertAt_apply_succAbove]
      have hΦ_b : ∀ b : Fin q,
          Fin.cast (Nat.succ_add p q) (Φ (i, σ) (Fin.natAdd (p + 1) b)) =
            i.succAbove (σ (Fin.natAdd p b)) := fun b ↦ by
        rw [hΦ_apply]
        have h1 : e (Fin.natAdd (p + 1) b) = a₀.succAbove (Fin.natAdd p b) := by
          apply Fin.ext
          change (p + 1) + b.val = (a₀.succAbove (Fin.natAdd p b)).val
          rw [Fin.succAbove_of_le_castSucc _ _ (by
            rw [Fin.le_def, Fin.val_castSucc, Fin.val_natAdd, ha₀_val]; omega)]
          simp only [Fin.val_succ, Fin.val_natAdd]
          omega
        rw [h1, permInsertAt_apply_succAbove]
      have hrem_α : j.removeNth (fun a : Fin (p + 1) ↦
            v (Fin.cast (Nat.succ_add p q) (Φ (i, σ) (Fin.castAdd q a)))) =
          fun a : Fin p ↦ i.removeNth v (σ (Fin.castAdd q a)) := by
        ext a; simp only [Fin.removeNth_apply, hΦ_a]
      have hrem_β : (fun b : Fin q ↦ v (Fin.cast (Nat.succ_add p q) (Φ (i, σ) (Fin.natAdd (p + 1) b)))) =
          fun b : Fin q ↦ i.removeNth v (σ (Fin.natAdd p b)) := by
        ext b; simp only [Fin.removeNth_apply, hΦ_b]
      rw [hsignΦ, hΦ_j, hrem_α, hrem_β]
      have hpow : (-1 : ℝ) ^ (j.val + i.val) * (-1 : ℝ) ^ j.val = (-1 : ℝ) ^ i.val := by
        rw [pow_add]
        have hsq : (-1 : ℝ) ^ j.val * (-1 : ℝ) ^ j.val = 1 := by
          rw [← mul_pow]; norm_num
        calc (-1 : ℝ) ^ j.val * (-1 : ℝ) ^ i.val * (-1 : ℝ) ^ j.val
            = ((-1 : ℝ) ^ j.val * (-1 : ℝ) ^ j.val) * (-1 : ℝ) ^ i.val := by ring
          _ = (-1 : ℝ) ^ i.val := by rw [hsq, one_mul]
      calc (-1 : ℝ) ^ (j.val + i.val) * (Equiv.Perm.sign σ : ℝ) *
            ((-1 : ℝ) ^ j.val * fderiv ℝ α x (v i) (fun a ↦ i.removeNth v (σ (Fin.castAdd q a)))) *
            β x (fun b ↦ i.removeNth v (σ (Fin.natAdd p b)))
          = ((-1 : ℝ) ^ (j.val + i.val) * (-1 : ℝ) ^ j.val) * (Equiv.Perm.sign σ : ℝ) *
              fderiv ℝ α x (v i) (fun a ↦ i.removeNth v (σ (Fin.castAdd q a))) *
              β x (fun b ↦ i.removeNth v (σ (Fin.natAdd p b))) := by ring
        _ = (-1 : ℝ) ^ i.val * ((Equiv.Perm.sign σ : ℝ) *
              fderiv ℝ α x (v i) (fun a ↦ i.removeNth v (σ (Fin.castAdd q a))) *
              β x (fun b ↦ i.removeNth v (σ (Fin.natAdd p b)))) := by rw [hpow]; ring
    -- Expand `extDeriv α x` inside the RHS sum and swap sums over `τ` and `j`
    have hexpand : ∑ τ : Equiv.Perm (Fin ((p + 1) + q)),
        (Equiv.Perm.sign τ : ℝ) *
          extDeriv α x (fun a : Fin (p + 1) ↦ v (Fin.cast (Nat.succ_add p q) (τ (Fin.castAdd q a)))) *
          β x (fun b : Fin q ↦ v (Fin.cast (Nat.succ_add p q) (τ (Fin.natAdd (p + 1) b)))) =
        ((p + 1 : ℕ) : ℝ) * ∑ i : Fin (p + q + 1), (-1 : ℝ) ^ i.val *
          ∑ σ : Equiv.Perm (Fin (p + q)),
            (Equiv.Perm.sign σ : ℝ) *
              fderiv ℝ α x (v i) (fun a : Fin p ↦ i.removeNth v (σ (Fin.castAdd q a))) *
              β x (fun b : Fin q ↦ i.removeNth v (σ (Fin.natAdd p b))) := by
      have hterm : ∀ τ : Equiv.Perm (Fin ((p + 1) + q)),
          (Equiv.Perm.sign τ : ℝ) *
            extDeriv α x (fun a : Fin (p + 1) ↦ v (Fin.cast (Nat.succ_add p q) (τ (Fin.castAdd q a)))) *
            β x (fun b : Fin q ↦ v (Fin.cast (Nat.succ_add p q) (τ (Fin.natAdd (p + 1) b)))) =
          ∑ j : Fin (p + 1),
            (Equiv.Perm.sign τ : ℝ) *
              ((-1 : ℝ) ^ j.val *
                fderiv ℝ α x (v (Fin.cast (Nat.succ_add p q) (τ (Fin.castAdd q j))))
                  (j.removeNth (fun a : Fin (p + 1) ↦
                    v (Fin.cast (Nat.succ_add p q) (τ (Fin.castAdd q a)))))) *
              β x (fun b : Fin q ↦ v (Fin.cast (Nat.succ_add p q) (τ (Fin.natAdd (p + 1) b)))) := by
        intro τ
        rw [extDeriv_apply hα, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [fderiv_continuousAlternatingMap_apply_const_apply hα]
        simp [zsmul_eq_mul]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      simp_rw [hsum1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [Function.comp_def]
    rw [hexpand]
    simp_rw [wedge_apply, ← mul_assoc]
    have hfac : ((p + 1).factorial * q.factorial : ℝ)⁻¹ * ((p + 1 : ℕ) : ℝ) =
        (p.factorial * q.factorial : ℝ)⁻¹ := by
      rw [Nat.factorial_succ]
      push_cast
      have hp1 : ((p : ℝ) + 1) ≠ 0 := by positivity
      have hpf : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
      have hqf : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
      field_simp
    calc ∑ i : Fin (p + q + 1), (-1 : ℝ) ^ i.val * (p.factorial * q.factorial : ℝ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin (p + q)),
            (Equiv.Perm.sign σ : ℝ) *
              fderiv ℝ α x (v i) (fun a ↦ i.removeNth v (σ (Fin.castAdd q a))) *
              β x (fun b ↦ i.removeNth v (σ (Fin.natAdd p b)))
        = (p.factorial * q.factorial : ℝ)⁻¹ *
            ∑ i : Fin (p + q + 1), (-1 : ℝ) ^ i.val *
              ∑ σ : Equiv.Perm (Fin (p + q)),
                (Equiv.Perm.sign σ : ℝ) *
                  fderiv ℝ α x (v i) (fun a ↦ i.removeNth v (σ (Fin.castAdd q a))) *
                  β x (fun b ↦ i.removeNth v (σ (Fin.natAdd p b))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ((p + 1).factorial * q.factorial : ℝ)⁻¹ * ((p + 1 : ℕ) : ℝ) * _ := by rw [hfac]
  · -- Second term: `∑ i, (-1)^i * wedge (α x) (Dβ x (v i)) (i.removeNth v)`
    -- equals `(-1)^p * wedge (α x) (extDeriv β x) v`
    rw [wedge_apply]
    have hsum2 : ∀ k : Fin (q + 1),
        ∑ τ : Equiv.Perm (Fin (p + (q + 1))),
          (Equiv.Perm.sign τ : ℝ) *
            α x (fun a : Fin p ↦ v (τ (Fin.castAdd (q + 1) a))) *
            ((-1 : ℝ) ^ k.val *
              fderiv ℝ β x (v (τ (Fin.natAdd p k)))
                (k.removeNth (fun b : Fin (q + 1) ↦ v (τ (Fin.natAdd p b))))) =
        (-1 : ℝ) ^ p * ∑ i : Fin (p + q + 1), (-1 : ℝ) ^ i.val *
          ∑ σ : Equiv.Perm (Fin (p + q)),
            (Equiv.Perm.sign σ : ℝ) *
              α x (fun a : Fin p ↦ i.removeNth v (σ (Fin.castAdd q a))) *
              fderiv ℝ β x (v i) (fun b : Fin q ↦ i.removeNth v (σ (Fin.natAdd p b))) := by
      intro k
      let a₀ : Fin (p + q + 1) := Fin.natAdd p k
      have ha₀_val : a₀.val = p + k.val := Fin.val_natAdd p k
      change ∑ τ : Equiv.Perm (Fin (p + q + 1)), _ = _
      rw [← Equiv.sum_comp (permInsertAt a₀), Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have hsignΦ := sign_permInsertAt a₀ i σ
      rw [ha₀_val] at hsignΦ
      have hΦ_k : permInsertAt a₀ (i, σ) (Fin.natAdd p k) = i := permInsertAt_apply_self a₀ i σ
      have hΦ_a : ∀ a : Fin p,
          permInsertAt a₀ (i, σ) (Fin.castAdd (q + 1) a) =
            i.succAbove (σ (Fin.castAdd q a)) := fun a ↦ by
        have h1 : Fin.castAdd (q + 1) a = a₀.succAbove (Fin.castAdd q a) := by
          apply Fin.ext
          rw [Fin.succAbove_of_castSucc_lt _ _ (by
            rw [Fin.lt_def, Fin.val_castSucc, Fin.val_castAdd, ha₀_val]; omega)]
          simp
        rw [h1, permInsertAt_apply_succAbove]
      have hΦ_b : ∀ b : Fin q,
          permInsertAt a₀ (i, σ) (Fin.natAdd p (k.succAbove b)) =
            i.succAbove (σ (Fin.natAdd p b)) := fun b ↦ by
        have h1 : Fin.natAdd p (k.succAbove b) = a₀.succAbove (Fin.natAdd p b) := by
          apply Fin.ext
          simp only [Fin.succAbove, Fin.val_natAdd, Fin.lt_def, Fin.val_castSucc, ha₀_val]
          split_ifs <;> simp <;> omega
        rw [h1, permInsertAt_apply_succAbove]
      have hrem_α : (fun a : Fin p ↦ v (permInsertAt a₀ (i, σ) (Fin.castAdd (q + 1) a))) =
          fun a : Fin p ↦ i.removeNth v (σ (Fin.castAdd q a)) := by
        ext a; simp only [Fin.removeNth_apply, hΦ_a]
      have hrem_β : k.removeNth (fun b : Fin (q + 1) ↦ v (permInsertAt a₀ (i, σ) (Fin.natAdd p b))) =
          fun b : Fin q ↦ i.removeNth v (σ (Fin.natAdd p b)) := by
        ext b; simp only [Fin.removeNth_apply, hΦ_b]
      rw [hsignΦ, hΦ_k, hrem_α, hrem_β]
      have hpow : (-1 : ℝ) ^ (p + k.val + i.val) * (-1 : ℝ) ^ k.val =
          (-1 : ℝ) ^ p * (-1 : ℝ) ^ i.val := by
        rw [pow_add, pow_add]
        have hsq : (-1 : ℝ) ^ k.val * (-1 : ℝ) ^ k.val = 1 := by
          rw [← mul_pow]; norm_num
        calc (-1 : ℝ) ^ p * (-1 : ℝ) ^ k.val * (-1 : ℝ) ^ i.val * (-1 : ℝ) ^ k.val
            = (-1 : ℝ) ^ p * (-1 : ℝ) ^ i.val * ((-1 : ℝ) ^ k.val * (-1 : ℝ) ^ k.val) := by ring
          _ = (-1 : ℝ) ^ p * (-1 : ℝ) ^ i.val := by rw [hsq, mul_one]
      calc (-1 : ℝ) ^ (p + k.val + i.val) * (Equiv.Perm.sign σ : ℝ) *
            α x (fun a ↦ i.removeNth v (σ (Fin.castAdd q a))) *
            ((-1 : ℝ) ^ k.val * fderiv ℝ β x (v i) (fun b ↦ i.removeNth v (σ (Fin.natAdd p b))))
          = ((-1 : ℝ) ^ (p + k.val + i.val) * (-1 : ℝ) ^ k.val) * (Equiv.Perm.sign σ : ℝ) *
              α x (fun a ↦ i.removeNth v (σ (Fin.castAdd q a))) *
              fderiv ℝ β x (v i) (fun b ↦ i.removeNth v (σ (Fin.natAdd p b))) := by ring
        _ = (-1 : ℝ) ^ p * ((-1 : ℝ) ^ i.val * ((Equiv.Perm.sign σ : ℝ) *
              α x (fun a ↦ i.removeNth v (σ (Fin.castAdd q a))) *
              fderiv ℝ β x (v i) (fun b ↦ i.removeNth v (σ (Fin.natAdd p b))))) := by
            rw [hpow]; ring
    have hexpand : ∑ τ : Equiv.Perm (Fin (p + (q + 1))),
        (Equiv.Perm.sign τ : ℝ) *
          α x (fun a : Fin p ↦ v (τ (Fin.castAdd (q + 1) a))) *
          extDeriv β x (fun b : Fin (q + 1) ↦ v (τ (Fin.natAdd p b))) =
        ((q + 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ p * ∑ i : Fin (p + q + 1), (-1 : ℝ) ^ i.val *
          ∑ σ : Equiv.Perm (Fin (p + q)),
            (Equiv.Perm.sign σ : ℝ) *
              α x (fun a : Fin p ↦ i.removeNth v (σ (Fin.castAdd q a))) *
              fderiv ℝ β x (v i) (fun b : Fin q ↦ i.removeNth v (σ (Fin.natAdd p b)))) := by
      have hterm : ∀ τ : Equiv.Perm (Fin (p + (q + 1))),
          (Equiv.Perm.sign τ : ℝ) *
            α x (fun a : Fin p ↦ v (τ (Fin.castAdd (q + 1) a))) *
            extDeriv β x (fun b : Fin (q + 1) ↦ v (τ (Fin.natAdd p b))) =
          ∑ k : Fin (q + 1),
            (Equiv.Perm.sign τ : ℝ) *
              α x (fun a : Fin p ↦ v (τ (Fin.castAdd (q + 1) a))) *
              ((-1 : ℝ) ^ k.val *
                fderiv ℝ β x (v (τ (Fin.natAdd p k)))
                  (k.removeNth (fun b : Fin (q + 1) ↦ v (τ (Fin.natAdd p b))))) := by
        intro τ
        rw [extDeriv_apply hβ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [fderiv_continuousAlternatingMap_apply_const_apply hβ]
        simp [zsmul_eq_mul]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      simp_rw [hsum2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hexpand]
    simp_rw [wedge_apply]
    have hfac : ((p.factorial * (q + 1).factorial : ℝ)⁻¹) * ((q + 1 : ℕ) : ℝ) =
        (p.factorial * q.factorial : ℝ)⁻¹ := by
      rw [Nat.factorial_succ]
      push_cast
      have hq1 : ((q : ℝ) + 1) ≠ 0 := by positivity
      have hpf : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
      have hqf : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
      field_simp
    have hsqp : (-1 : ℝ) ^ p * (-1 : ℝ) ^ p = 1 := by rw [← mul_pow]; norm_num
    calc ∑ i : Fin (p + q + 1), (-1 : ℝ) ^ i.val * ((p.factorial * q.factorial : ℝ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin (p + q)),
            (Equiv.Perm.sign σ : ℝ) *
              α x (fun a ↦ i.removeNth v (σ (Fin.castAdd q a))) *
              fderiv ℝ β x (v i) (fun b ↦ i.removeNth v (σ (Fin.natAdd p b))))
        = (p.factorial * q.factorial : ℝ)⁻¹ *
            ∑ i : Fin (p + q + 1), (-1 : ℝ) ^ i.val *
              ∑ σ : Equiv.Perm (Fin (p + q)),
                (Equiv.Perm.sign σ : ℝ) *
                  α x (fun a ↦ i.removeNth v (σ (Fin.castAdd q a))) *
                  fderiv ℝ β x (v i) (fun b ↦ i.removeNth v (σ (Fin.natAdd p b))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ((-1 : ℝ) ^ p * (-1 : ℝ) ^ p) *
            (((p.factorial * (q + 1).factorial : ℝ)⁻¹) * ((q + 1 : ℕ) : ℝ)) * _ := by
          rw [hsqp, one_mul, hfac]
      _ = (-1 : ℝ) ^ p * ((p.factorial * (q + 1).factorial : ℝ)⁻¹ *
            (((q + 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ p * _))) := by ring

/-- Wedge powers `ω^k : E [⋀^Fin (2 * k)]→L[ℝ] ℝ` of a 2-form `ω`. -/
noncomputable def wedgePow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ω : E [⋀^Fin 2]→L[ℝ] ℝ) : (k : ℕ) → E [⋀^Fin (2 * k)]→L[ℝ] ℝ
  | 0 => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (1 : ℝ)
  | k + 1 => (wedge (wedgePow ω k) ω)

lemma wedgePow_compContinuousLinearMap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ω : F [⋀^Fin 2]→L[ℝ] ℝ) (L : E →L[ℝ] F) :
    ∀ k : ℕ, (wedgePow ω k).compContinuousLinearMap L =
      wedgePow (ω.compContinuousLinearMap L) k
  | 0 => by ext v; rfl
  | k + 1 => by
    change (wedge (wedgePow ω k) ω).compContinuousLinearMap L = _
    rw [wedge_compContinuousLinearMap, wedgePow_compContinuousLinearMap ω L k]
    rfl

lemma differentiableAt_wedgePow {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ω : E → F [⋀^Fin 2]→L[ℝ] ℝ} {x : E}
    (hω : DifferentiableAt ℝ ω x) :
    ∀ k : ℕ, DifferentiableAt ℝ (fun y ↦ wedgePow (ω y) k) x
  | 0 => differentiableAt_const _
  | k + 1 => by
    have hclm := ((isBoundedBilinearMap_wedge F (2 * k) 2).hasFDerivAt (wedgePow (ω x) k, ω x)).comp x
      ((differentiableAt_wedgePow hω k).hasFDerivAt.prodMk hω.hasFDerivAt)
    exact hclm.differentiableAt

lemma extDeriv_wedgePow_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ω : E → E [⋀^Fin 2]→L[ℝ] ℝ} {x : E}
    (hω : DifferentiableAt ℝ ω x) (hclosed : extDeriv ω x = 0) :
    ∀ k : ℕ, extDeriv (fun y ↦ wedgePow (ω y) k) x = 0
  | 0 => by
    ext v
    change extDeriv (fun _ ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (1 : ℝ)) x v = 0
    rw [extDeriv_apply (differentiableAt_const _)]
    simp
  | k + 1 => by
    ext v
    change extDeriv (fun y ↦ wedge (wedgePow (ω y) k) (ω y)) x v = 0
    rw [extDeriv_wedge (differentiableAt_wedgePow hω k) hω,
      extDeriv_wedgePow_eq_zero hω hclosed k, hclosed]
    simp [wedge_apply]

/-- Non-vanishing of `ω^m` for a positive-definite `Complex.I`-invariant real bilinear form `g`
on `Fin m → ℂ` with `ω(u, v) = g (I • u) v`. -/
theorem wedgePow_ne_zero_of_hermitian {m : ℕ}
    (g : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) →L[ℝ] ℝ)
    (hsymm : ∀ u v, g u v = g v u)
    (hpos : ∀ v, v ≠ 0 → 0 < g v v)
    (hherm : ∀ u v, g (Complex.I • u) (Complex.I • v) = g u v)
    (ω : (Fin m → ℂ) [⋀^Fin 2]→L[ℝ] ℝ)
    (hω : ∀ u v, ω ![u, v] = g (Complex.I • u) v) :
    wedgePow ω m ≠ 0 := by
  -- Construct an orthonormal basis over `ℂ` using Gram-Schmidt on the Hermitian inner product
  -- `h(u, v) = g u v - I * g (I • u) v` (conjugate-linear in first arg, linear in second arg)
  let hsesq : (Fin m → ℂ) → (Fin m → ℂ) → ℂ := fun u v ↦
    ⟨g u v, -g (Complex.I • u) v⟩
  have hI2 : ∀ u : Fin m → ℂ, Complex.I • (Complex.I • u) = -u := fun u ↦ by
    ext k; simp [← mul_assoc]
  have hgI : ∀ u v : Fin m → ℂ, g (Complex.I • u) v = -g u (Complex.I • v) := fun u v ↦ by
    have h1 := hherm (Complex.I • u) v
    rw [hI2, map_neg, neg_apply] at h1
    linarith
  -- Construct a `ℂ`-orthonormal family `b : Fin m → (Fin m → ℂ)` by strong induction / Gram-Schmidt
  -- Easier: equip `Fin m → ℂ` with a local `InnerProductSpace ℂ` structure using `hsesq`!
  -- Actually, even simpler: prove directly by induction on `k ≤ m` that there exist `k` vectors
  -- `b : Fin k → (Fin m → ℂ)` with `g (b i) (b j) = δ_{ij}` and `g (I • b i) (b j) = 0`!
  have hexists_orth : ∀ k : ℕ, k ≤ m →
      ∃ b : Fin k → (Fin m → ℂ),
        (∀ i j : Fin k, g (b i) (b j) = if i = j then 1 else 0) ∧
        (∀ i j : Fin k, g (Complex.I • b i) (b j) = 0) := by
    intro k hk
    induction k with
    | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    | succ k ih =>
      obtain ⟨b, hb_g, hb_I⟩ := ih (Nat.le_of_succ_le hk)
      -- Consider the real subspace spanned by `{b i, I • b i | i : Fin k}` (real dim ≤ 2 * k < 2 * m)
      -- Its `g`-orthogonal complement is the kernel of the ℝ-linear map
      -- `v ↦ (fun i ↦ g (b i) v, fun i ↦ g (I • b i) v) : (Fin m → ℂ) →ₗ[ℝ] (Fin k → ℝ) × (Fin k → ℝ)`
      let L : (Fin m → ℂ) →ₗ[ℝ] (Fin k → ℝ) × (Fin k → ℝ) :=
        { toFun := fun v ↦ (fun i ↦ g (b i) v, fun i ↦ g (Complex.I • b i) v)
          map_add' := fun u v ↦ by ext i <;> simp [map_add]
          map_smul' := fun r v ↦ by ext i <;> simp [map_smul] }
      have hdim_dom : Module.finrank ℝ (Fin m → ℂ) = 2 * m := by
        rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          Complex.finrank_real_complex, smul_eq_mul, mul_comm]
      have hdim_cod : Module.finrank ℝ ((Fin k → ℝ) × (Fin k → ℝ)) = 2 * k := by
        rw [Module.finrank_prod, Module.finrank_pi_fintype]
        simp [two_mul]
      have hker_nontriv : ∃ w : Fin m → ℂ, w ≠ 0 ∧ L w = 0 := by
        have hlt : Module.finrank ℝ ((Fin k → ℝ) × (Fin k → ℝ)) <
            Module.finrank ℝ (Fin m → ℂ) := by
          rw [hdim_dom, hdim_cod]; omega
        obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
          (by
            intro hbot
            have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp hbot
            have hle := LinearMap.finrank_le_finrank_of_injective hinj
            omega)
        exact ⟨w, hw_ne, hw_mem⟩
      obtain ⟨w, hw_ne, hw_ker⟩ := hker_nontriv
      have hw_g : ∀ i : Fin k, g (b i) w = 0 := fun i ↦ congr_fun (congr_arg Prod.fst hw_ker) i
      have hw_I : ∀ i : Fin k, g (Complex.I • b i) w = 0 :=
        fun i ↦ congr_fun (congr_arg Prod.snd hw_ker) i
      have hw_pos : 0 < g w w := hpos w hw_ne
      let u : Fin m → ℂ := ((Real.sqrt (g w w))⁻¹) • w
      have hu_norm : g u u = 1 := by
        simp only [u, map_smul, smul_apply, smul_eq_mul]
        have hs : Real.sqrt (g w w) * Real.sqrt (g w w) = g w w :=
          Real.mul_self_sqrt hw_pos.le
        have hne : Real.sqrt (g w w) ≠ 0 := (Real.sqrt_pos.mpr hw_pos).ne'
        field_simp
        linarith
      have hu_I_self : g (Complex.I • u) u = 0 := by
        have h1 := hgI u u
        rw [hsymm u (Complex.I • u)] at h1
        linarith
      refine ⟨Fin.snoc b u, ?_, ?_⟩
      · intro i j
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp [hu_norm]
        · simp only [Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_ne_last j').symm, ↓reduceIte]
          rw [hsymm]
          simp [u, map_smul, hw_g j']
        · simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.castSucc_ne_last, ↓reduceIte]
          simp [u, map_smul, hw_g i']
        · simp only [Fin.snoc_castSucc, Fin.castSucc_inj]
          exact hb_g i' j'
      · intro i j
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp [hu_I_self]
        · simp only [Fin.snoc_last, Fin.snoc_castSucc]
          rw [hgI, hsymm]
          simp [u, map_smul, hw_I j']
        · simp only [Fin.snoc_last, Fin.snoc_castSucc]
          simp [u, map_smul, hw_I i']
        · simp only [Fin.snoc_castSucc]
          exact hb_I i' j'
  obtain ⟨b, hb_g, hb_I⟩ := hexists_orth m le_rfl
  -- General symplectic basis evaluation for ANY `k`-tuple `c : Fin k → (Fin m → ℂ)`
  -- satisfying `g (c i) (c j) = δ_{ij}` and `g (I • c i) (c j) = 0`!
  let sympVec : ∀ {k : ℕ}, (Fin k → (Fin m → ℂ)) → Fin (2 * k) → (Fin m → ℂ) :=
    fun {k} c idx ↦
      if idx.val % 2 = 0 then c ⟨idx.val / 2, by omega⟩
      else Complex.I • c ⟨idx.val / 2, by omega⟩
  have hval : ∀ (k : ℕ) (c : Fin k → (Fin m → ℂ)),
      (∀ i j : Fin k, g (c i) (c j) = if i = j then 1 else 0) →
      (∀ i j : Fin k, g (Complex.I • c i) (c j) = 0) →
      wedgePow ω k (sympVec c) = (k.factorial : ℝ) := by
    intro k
    induction k with
    | zero => intro c _ _; simp [wedgePow]
    | succ k ih =>
      intro c hc_g hc_I
      have hω_v : ∀ (a d : Fin (2 * (k + 1))),
          ω ![sympVec c a, sympVec c d] =
            if a.val / 2 = d.val / 2 then
              if a.val % 2 = 0 ∧ d.val % 2 = 1 then 1
              else if a.val % 2 = 1 ∧ d.val % 2 = 0 then -1
              else 0
            else 0 := by
        intro a d
        rw [hω]
        have ha_mod : a.val % 2 = 0 ∨ a.val % 2 = 1 := Nat.mod_two_eq_zero_or_one a.val
        have hd_mod : d.val % 2 = 0 ∨ d.val % 2 = 1 := Nat.mod_two_eq_zero_or_one d.val
        rcases ha_mod with ha0 | ha1 <;> rcases hd_mod with hd0 | hd1
        · simp only [sympVec, ha0, hd0, ↓reduceIte, zero_ne_one, and_false, false_and]
          split_ifs <;> exact hc_I _ _
        · simp only [sympVec, ha0, hd1, ↓reduceIte, one_ne_zero, and_self, hherm]
          rw [hc_g]
          by_cases heq : a.val / 2 = d.val / 2
          · simp [heq]
          · have hfin : (⟨a.val / 2, by omega⟩ : Fin (k + 1)) ≠ ⟨d.val / 2, by omega⟩ :=
              fun h ↦ heq (congr_arg Fin.val h)
            simp [heq, hfin]
        · simp only [sympVec, ha1, hd0, ↓reduceIte, one_ne_zero, and_self, hI2,
            map_neg, neg_apply]
          rw [hc_g]
          by_cases heq : a.val / 2 = d.val / 2
          · simp [heq]
          · have hfin : (⟨a.val / 2, by omega⟩ : Fin (k + 1)) ≠ ⟨d.val / 2, by omega⟩ :=
              fun h ↦ heq (congr_arg Fin.val h)
            simp [heq, hfin]
        · simp only [sympVec, ha1, hd1, ↓reduceIte, one_ne_zero, and_false, false_and, hI2,
            map_neg, neg_apply]
          have h1 : -g (c ⟨a.val / 2, by omega⟩) (Complex.I • c ⟨d.val / 2, by omega⟩) =
              g (Complex.I • c ⟨a.val / 2, by omega⟩) (c ⟨d.val / 2, by omega⟩) := by
            rw [hgI]
          rw [h1, hc_I]
          simp
      change wedge (wedgePow ω k) ω (sympVec c) = ((k + 1).factorial : ℝ)
      rw [wedge_apply]
      let e0 : Fin (2 * k + 2) := Fin.natAdd (2 * k) 0
      let e1 : Fin (2 * k + 2) := Fin.natAdd (2 * k) 1
      have he0_val : e0.val = 2 * k := by simp [e0]
      have he1_val : e1.val = 2 * k + 1 := by simp [e1]
      have he01 : e0 ≠ e1 := by intro h; have := congr_arg Fin.val h; omega
      have hterm_eq : ∀ σ : Equiv.Perm (Fin (2 * k + 2)),
          ω (fun j : Fin 2 ↦ sympVec c (σ (Fin.natAdd (2 * k) j))) =
            ω ![sympVec c (σ e0), sympVec c (σ e1)] := fun σ ↦ by
        congr 1; ext j; fin_cases j <;> rfl
      simp_rw [hterm_eq]
      -- Define `swapPair r` swapping `(2r, 2r+1)` with `(2k, 2k+1)`
      let swapPair : Fin (k + 1) → Equiv.Perm (Fin (2 * k + 2)) := fun r ↦
        Equiv.swap ⟨2 * r.val, by omega⟩ e0 * Equiv.swap ⟨2 * r.val + 1, by omega⟩ e1
      have hsign_swapPair : ∀ r : Fin (k + 1), (Equiv.Perm.sign (swapPair r) : ℝ) = 1 := fun r ↦ by
        by_cases hr : r.val = k
        · have h0 : (⟨2 * r.val, by omega⟩ : Fin (2 * k + 2)) = e0 :=
            Fin.ext (by simp only [he0_val, hr])
          have h1 : (⟨2 * r.val + 1, by omega⟩ : Fin (2 * k + 2)) = e1 :=
            Fin.ext (by simp only [he1_val, hr])
          simp [swapPair, h0, h1]
        · have h0 : (⟨2 * r.val, by omega⟩ : Fin (2 * k + 2)) ≠ e0 := by
            intro h; apply hr; have := congr_arg Fin.val h
            simp only [he0_val] at this; omega
          have h1 : (⟨2 * r.val + 1, by omega⟩ : Fin (2 * k + 2)) ≠ e1 := by
            intro h; apply hr; have := congr_arg Fin.val h
            simp only [he1_val] at this; omega
          simp [swapPair, Equiv.Perm.sign_swap h0, Equiv.Perm.sign_swap h1]
      have hsp_e0 : ∀ r : Fin (k + 1), swapPair r e0 = ⟨2 * r.val, by omega⟩ := fun r ↦ by
        simp only [swapPair, Equiv.Perm.mul_apply]
        have hne1 : e0 ≠ ⟨2 * r.val + 1, by omega⟩ := by
          intro h; have := congr_arg Fin.val h; simp only [he0_val] at this; omega
        rw [Equiv.swap_apply_of_ne_of_ne hne1 he01, Equiv.swap_apply_right]
      have hsp_e1 : ∀ r : Fin (k + 1), swapPair r e1 = ⟨2 * r.val + 1, by omega⟩ := fun r ↦ by
        simp only [swapPair, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
        have hne1 : (⟨2 * r.val + 1, by omega⟩ : Fin (2 * k + 2)) ≠ ⟨2 * r.val, by omega⟩ := by
          intro h; have := congr_arg Fin.val h; dsimp only at this; omega
        have hne2 : (⟨2 * r.val + 1, by omega⟩ : Fin (2 * k + 2)) ≠ e0 := by
          intro h; have := congr_arg Fin.val h; simp only [he0_val] at this; omega
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      have hsp_castAdd : ∀ (r : Fin (k + 1)) (i : Fin (2 * k)),
          sympVec c (swapPair r (Fin.castAdd 2 i)) =
            sympVec (fun j : Fin k ↦ c (Equiv.swap r (Fin.last k) j.castSucc)) i := by
        intro r i
        have hi_lt : i.val < 2 * k := i.isLt
        have hi_ne0 : Fin.castAdd 2 i ≠ e0 := by
          intro h; have := congr_arg Fin.val h; simp only [Fin.val_castAdd, he0_val] at this; omega
        have hi_ne1 : Fin.castAdd 2 i ≠ e1 := by
          intro h; have := congr_arg Fin.val h; simp only [Fin.val_castAdd, he1_val] at this; omega
        have hval_sp : (swapPair r (Fin.castAdd 2 i)).val % 2 = i.val % 2 ∧
            (swapPair r (Fin.castAdd 2 i)).val / 2 =
              (Equiv.swap r (Fin.last k) (⟨i.val / 2, by omega⟩ : Fin k).castSucc).val := by
          by_cases h1 : Fin.castAdd 2 i = ⟨2 * r.val + 1, by omega⟩
          · have hv : i.val = 2 * r.val + 1 := by simpa using congr_arg Fin.val h1
            have hne0 : e1 ≠ ⟨2 * r.val, by omega⟩ := by
              intro h; have := congr_arg Fin.val h; simp only [he1_val] at this; omega
            have hact : swapPair r (Fin.castAdd 2 i) = e1 := by
              simp only [swapPair, Equiv.Perm.mul_apply, h1, Equiv.swap_apply_left,
                Equiv.swap_apply_of_ne_of_ne hne0 he01.symm]
            rw [hact, he1_val]
            have hr_eq : (⟨i.val / 2, by omega⟩ : Fin k).castSucc = r := by ext; simp; omega
            rw [hr_eq, Equiv.swap_apply_left, Fin.val_last]
            omega
          · by_cases h0 : Fin.castAdd 2 i = ⟨2 * r.val, by omega⟩
            · have hv : i.val = 2 * r.val := by simpa using congr_arg Fin.val h0
              have hact : swapPair r (Fin.castAdd 2 i) = e0 := by
                change (Equiv.swap ⟨2 * r.val, by omega⟩ e0)
                  ((Equiv.swap ⟨2 * r.val + 1, by omega⟩ e1) (Fin.castAdd 2 i)) = e0
                rw [Equiv.swap_apply_of_ne_of_ne h1 hi_ne1, h0, Equiv.swap_apply_left]
              rw [hact, he0_val]
              have hr_eq : (⟨i.val / 2, by omega⟩ : Fin k).castSucc = r := by ext; simp; omega
              rw [hr_eq, Equiv.swap_apply_left, Fin.val_last]
              omega
            · have hact : swapPair r (Fin.castAdd 2 i) = Fin.castAdd 2 i := by
                simp only [swapPair, Equiv.Perm.mul_apply,
                  Equiv.swap_apply_of_ne_of_ne h1 hi_ne1,
                  Equiv.swap_apply_of_ne_of_ne h0 hi_ne0]
              rw [hact, Fin.val_castAdd]
              have hne_r : (⟨i.val / 2, by omega⟩ : Fin k).castSucc ≠ r := by
                intro h
                have hdiv : i.val / 2 = r.val := by simpa using congr_arg Fin.val h
                rcases Nat.mod_two_eq_zero_or_one i.val with hm | hm
                · exact h0 (Fin.ext (by simp; omega))
                · exact h1 (Fin.ext (by simp; omega))
              have hne_last : (⟨i.val / 2, by omega⟩ : Fin k).castSucc ≠ Fin.last k :=
                Fin.castSucc_ne_last _
              rw [Equiv.swap_apply_of_ne_of_ne hne_r hne_last]
              simp
        have hfin_eq : (⟨(swapPair r (Fin.castAdd 2 i)).val / 2, by omega⟩ : Fin (k + 1)) =
            Equiv.swap r (Fin.last k) (⟨i.val / 2, by omega⟩ : Fin k).castSucc :=
          Fin.ext hval_sp.2
        simp only [sympVec, hval_sp.1, hfin_eq]
      -- Embed `Perm (Fin (2 * k))` into `Perm (Fin (2 * k + 2))` fixing `e0, e1`
      let embedPerm : Equiv.Perm (Fin (2 * k)) → Equiv.Perm (Fin (2 * k + 2)) := fun ρ ↦
        Equiv.Perm.extendDomain ρ
          { toFun := fun i ↦ ⟨Fin.castAdd 2 i, Set.mem_range_self i⟩
            invFun := fun y ↦ ⟨y.1.val, by
              rcases y.2 with ⟨i, hi⟩; rw [← hi]; exact i.isLt⟩
            left_inv := fun i ↦ Fin.ext rfl
            right_inv := fun y ↦ Subtype.ext (Fin.ext rfl) }
      have hembed_castAdd : ∀ (ρ : Equiv.Perm (Fin (2 * k))) (i : Fin (2 * k)),
          embedPerm ρ (Fin.castAdd 2 i) = Fin.castAdd 2 (ρ i) := fun ρ i ↦ by
        have h := Equiv.Perm.extendDomain_apply_subtype ρ
          { toFun := fun i ↦ ⟨Fin.castAdd 2 i, Set.mem_range_self i⟩
            invFun := fun y ↦ ⟨y.1.val, by rcases y.2 with ⟨j, hj⟩; rw [← hj]; exact j.isLt⟩
            left_inv := fun j ↦ Fin.ext rfl
            right_inv := fun y ↦ Subtype.ext (Fin.ext rfl) }
          (Set.mem_range_self i)
        simpa [embedPerm] using h
      have hembed_e0 : ∀ ρ : Equiv.Perm (Fin (2 * k)), embedPerm ρ e0 = e0 := fun ρ ↦ by
        apply Equiv.Perm.extendDomain_apply_not_subtype
        rintro ⟨i, hi⟩; have := congr_arg Fin.val hi; simp [e0] at this; omega
      have hembed_e1 : ∀ ρ : Equiv.Perm (Fin (2 * k)), embedPerm ρ e1 = e1 := fun ρ ↦ by
        apply Equiv.Perm.extendDomain_apply_not_subtype
        rintro ⟨i, hi⟩; have := congr_arg Fin.val hi; simp [e1] at this; omega
      have hsign_embed : ∀ ρ : Equiv.Perm (Fin (2 * k)),
          Equiv.Perm.sign (embedPerm ρ) = Equiv.Perm.sign ρ := fun ρ ↦
        Equiv.Perm.sign_extendDomain _ _
      -- Define `Ψ : Fin (k + 1) × Bool × Perm (Fin (2 * k)) → Perm (Fin (2 * k + 2))`
      let Ψ : Fin (k + 1) × Bool × Equiv.Perm (Fin (2 * k)) → Equiv.Perm (Fin (2 * k + 2)) :=
        fun ⟨r, flag, ρ⟩ ↦ swapPair r * (if flag then Equiv.swap e0 e1 else 1) * embedPerm ρ
      have hΨ_e0 : ∀ r flag ρ,
          Ψ (r, flag, ρ) e0 = if flag then ⟨2 * r.val + 1, by omega⟩ else ⟨2 * r.val, by omega⟩ := by
        intro r flag ρ
        cases flag <;> simp [Ψ, Equiv.Perm.mul_apply, hembed_e0, hsp_e0, hsp_e1]
      have hΨ_e1 : ∀ r flag ρ,
          Ψ (r, flag, ρ) e1 = if flag then ⟨2 * r.val, by omega⟩ else ⟨2 * r.val + 1, by omega⟩ := by
        intro r flag ρ
        cases flag <;> simp [Ψ, Equiv.Perm.mul_apply, hembed_e1, hsp_e0, hsp_e1]
      have hΨ_castAdd : ∀ r flag ρ (i : Fin (2 * k)),
          Ψ (r, flag, ρ) (Fin.castAdd 2 i) = swapPair r (Fin.castAdd 2 (ρ i)) := by
        intro r flag ρ i
        have hne0 : Fin.castAdd 2 (ρ i) ≠ e0 := by
          intro h; have := congr_arg Fin.val h; simp [e0] at this; omega
        have hne1 : Fin.castAdd 2 (ρ i) ≠ e1 := by
          intro h; have := congr_arg Fin.val h; simp [e1] at this; omega
        cases flag
        · simp [Ψ, Equiv.Perm.mul_apply, hembed_castAdd]
        · simp [Ψ, Equiv.Perm.mul_apply, hembed_castAdd, Equiv.swap_apply_of_ne_of_ne hne0 hne1]
      have hΨ_inj : Function.Injective Ψ := by
        rintro ⟨r₁, f₁, ρ₁⟩ ⟨r₂, f₂, ρ₂⟩ heq
        have he0 := congr_arg (fun τ : Equiv.Perm (Fin (2 * k + 2)) ↦ (τ e0).val) heq
        simp only [hΨ_e0] at he0
        have hr : r₁ = r₂ := by
          apply Fin.ext
          cases f₁ <;> cases f₂ <;> simp at he0 <;> omega
        subst hr
        have hf : f₁ = f₂ := by
          cases f₁ <;> cases f₂ <;> simp at he0 <;> rfl
        subst hf
        have hρ : ρ₁ = ρ₂ := by
          ext i
          have hi := congr_arg (fun τ : Equiv.Perm (Fin (2 * k + 2)) ↦ τ (Fin.castAdd 2 i)) heq
          simp only [hΨ_castAdd] at hi
          have hi' := (swapPair r₁).injective hi
          simpa using congr_arg Fin.val hi'
        rw [hρ]
      -- Any `σ` with nonzero `ω` factor is in the range of `Ψ`!
      have hterm_zero : ∀ σ : Equiv.Perm (Fin (2 * k + 2)),
          σ ∉ Finset.univ.image Ψ →
          (Equiv.Perm.sign σ : ℝ) *
            wedgePow ω k (fun i : Fin (2 * k) ↦ sympVec c (σ (Fin.castAdd 2 i))) *
            ω ![sympVec c (σ e0), sympVec c (σ e1)] = 0 := by
        intro σ hnot
        suffices hω0 : ω ![sympVec c (σ e0), sympVec c (σ e1)] = 0 by rw [hω0, mul_zero]
        by_contra hne
        rw [hω_v] at hne
        have hdiv : (σ e0).val / 2 = (σ e1).val / 2 := by
          by_contra hd; simp [hd] at hne
        let r : Fin (k + 1) := ⟨(σ e0).val / 2, by omega⟩
        have hmod : ((σ e0).val % 2 = 0 ∧ (σ e1).val % 2 = 1) ∨
            ((σ e0).val % 2 = 1 ∧ (σ e1).val % 2 = 0) := by
          by_contra hboth
          push Not at hboth
          simp only [hdiv, ↓reduceIte] at hne
          split_ifs at hne with h1 h2
          · exact hboth.1 h1.1 h1.2
          · exact hboth.2 h2.1 h2.2
          · exact hne rfl
        let flag : Bool := decide ((σ e0).val % 2 = 1)
        have hσe0 : σ e0 = if flag then ⟨2 * r.val + 1, by omega⟩ else ⟨2 * r.val, by omega⟩ := by
          rcases hmod with ⟨h0, h1⟩ | ⟨h0, h1⟩
          · have hf : flag = false := by simp [flag, h0]
            rw [hf]; apply Fin.ext; simp [r]; omega
          · have hf : flag = true := by simp [flag, h0]
            rw [hf]; apply Fin.ext; simp [r]; omega
        have hσe1 : σ e1 = if flag then ⟨2 * r.val, by omega⟩ else ⟨2 * r.val + 1, by omega⟩ := by
          rcases hmod with ⟨h0, h1⟩ | ⟨h0, h1⟩
          · have hf : flag = false := by simp [flag, h0]
            rw [hf]; apply Fin.ext; simp [r]; omega
          · have hf : flag = true := by simp [flag, h0]
            rw [hf]; apply Fin.ext; simp [r]; omega
        let τ0 : Equiv.Perm (Fin (2 * k + 2)) :=
          (if flag then Equiv.swap e0 e1 else 1)⁻¹ * (swapPair r)⁻¹ * σ
        have hτ0_e0 : τ0 e0 = e0 := by
          rcases hfl : flag with _ | _
          · simp only [τ0, Equiv.Perm.mul_apply, hσe0, hfl, Bool.false_eq_true, ↓reduceIte,
              inv_one, Equiv.Perm.one_apply]
            rw [← hsp_e0 r, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
          · simp only [τ0, Equiv.Perm.mul_apply, hσe0, hfl, ↓reduceIte, Equiv.swap_inv]
            rw [← hsp_e1 r, Equiv.Perm.inv_def, Equiv.symm_apply_apply, Equiv.swap_apply_right]
        have hτ0_e1 : τ0 e1 = e1 := by
          rcases hfl : flag with _ | _
          · simp only [τ0, Equiv.Perm.mul_apply, hσe1, hfl, Bool.false_eq_true, ↓reduceIte,
              inv_one, Equiv.Perm.one_apply]
            rw [← hsp_e1 r, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
          · simp only [τ0, Equiv.Perm.mul_apply, hσe1, hfl, ↓reduceIte, Equiv.swap_inv]
            rw [← hsp_e0 r, Equiv.Perm.inv_def, Equiv.symm_apply_apply, Equiv.swap_apply_left]
        have hτ0_lt : ∀ i : Fin (2 * k), (τ0 (Fin.castAdd 2 i)).val < 2 * k := fun i ↦ by
          have hne0 : τ0 (Fin.castAdd 2 i) ≠ e0 := by
            rw [← hτ0_e0]; exact τ0.injective.ne (by intro h; have := congr_arg Fin.val h; simp [e0] at this; omega)
          have hne1 : τ0 (Fin.castAdd 2 i) ≠ e1 := by
            rw [← hτ0_e1]; exact τ0.injective.ne (by intro h; have := congr_arg Fin.val h; simp [e1] at this; omega)
          have h1 : (τ0 (Fin.castAdd 2 i)).val ≠ 2 * k := fun h ↦ hne0 (Fin.ext (by omega))
          have h2 : (τ0 (Fin.castAdd 2 i)).val ≠ 2 * k + 1 := fun h ↦ hne1 (Fin.ext (by omega))
          omega
        have hτ0_inv_lt : ∀ i : Fin (2 * k), (τ0.symm (Fin.castAdd 2 i)).val < 2 * k := fun i ↦ by
          have hne0 : τ0.symm (Fin.castAdd 2 i) ≠ e0 := by
            intro h; have := congr_arg τ0 h; rw [Equiv.apply_symm_apply, hτ0_e0] at this
            have := congr_arg Fin.val this; simp [e0] at this; omega
          have hne1 : τ0.symm (Fin.castAdd 2 i) ≠ e1 := by
            intro h; have := congr_arg τ0 h; rw [Equiv.apply_symm_apply, hτ0_e1] at this
            have := congr_arg Fin.val this; simp [e1] at this; omega
          have h1 : (τ0.symm (Fin.castAdd 2 i)).val ≠ 2 * k := fun h ↦ hne0 (Fin.ext (by omega))
          have h2 : (τ0.symm (Fin.castAdd 2 i)).val ≠ 2 * k + 1 := fun h ↦ hne1 (Fin.ext (by omega))
          omega
        let ρ : Equiv.Perm (Fin (2 * k)) :=
          { toFun := fun i ↦ ⟨(τ0 (Fin.castAdd 2 i)).val, hτ0_lt i⟩
            invFun := fun i ↦ ⟨(τ0.symm (Fin.castAdd 2 i)).val, hτ0_inv_lt i⟩
            left_inv := fun i ↦ by
              apply Fin.ext
              change (τ0.symm (Fin.castAdd 2 ⟨(τ0 (Fin.castAdd 2 i)).val, hτ0_lt i⟩)).val = i.val
              have hcast : Fin.castAdd 2 ⟨(τ0 (Fin.castAdd 2 i)).val, hτ0_lt i⟩ =
                  τ0 (Fin.castAdd 2 i) := Fin.ext rfl
              rw [hcast, Equiv.symm_apply_apply]; rfl
            right_inv := fun i ↦ by
              apply Fin.ext
              change (τ0 (Fin.castAdd 2 ⟨(τ0.symm (Fin.castAdd 2 i)).val, hτ0_inv_lt i⟩)).val = i.val
              have hcast : Fin.castAdd 2 ⟨(τ0.symm (Fin.castAdd 2 i)).val, hτ0_inv_lt i⟩ =
                  τ0.symm (Fin.castAdd 2 i) := Fin.ext rfl
              rw [hcast, Equiv.apply_symm_apply]; rfl }
        have hembed_eq : embedPerm ρ = τ0 := by
          ext x
          by_cases hx : x.val < 2 * k
          · let i : Fin (2 * k) := ⟨x.val, hx⟩
            have hxi : x = Fin.castAdd 2 i := Fin.ext rfl
            rw [hxi, hembed_castAdd]; rfl
          · have hor : x = e0 ∨ x = e1 := by
              by_cases hx0 : x.val = 2 * k
              · left; exact Fin.ext (by omega)
              · right; exact Fin.ext (by omega)
            rcases hor with rfl | rfl
            · rw [hembed_e0, hτ0_e0]
            · rw [hembed_e1, hτ0_e1]
        have hΨ_eq : Ψ (r, flag, ρ) = σ := by
          simp only [Ψ, hembed_eq, τ0]
          group
        exact hnot (Finset.mem_image.mpr ⟨(r, flag, ρ), Finset.mem_univ _, hΨ_eq⟩)
      -- Restrict the sum to `Finset.univ.image Ψ` and reindex by `Ψ`!
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image Ψ))
        (fun σ _ hnot ↦ hterm_zero σ hnot)]
      rw [Finset.sum_image (fun x _ y _ h ↦ hΨ_inj h)]
      -- Evaluate each term at `Ψ (r, flag, ρ)`: EVERY term equals `(k.factorial : ℝ)`!
      have hterm_val : ∀ x : Fin (k + 1) × Bool × Equiv.Perm (Fin (2 * k)),
          (Equiv.Perm.sign (Ψ x) : ℝ) *
            wedgePow ω k (fun i : Fin (2 * k) ↦ sympVec c (Ψ x (Fin.castAdd 2 i))) *
            ω ![sympVec c (Ψ x e0), sympVec c (Ψ x e1)] = (k.factorial : ℝ) := by
        rintro ⟨r, flag, ρ⟩
        -- 1. Sign of `Ψ (r, flag, ρ)`
        have hsignΨ : (Equiv.Perm.sign (Ψ (r, flag, ρ)) : ℝ) =
            (if flag then -1 else 1) * (Equiv.Perm.sign ρ : ℝ) := by
          simp only [Ψ, map_mul, Units.val_mul, Int.cast_mul, hsign_swapPair, one_mul, hsign_embed]
          cases flag
          · simp
          · simp [Equiv.Perm.sign_swap he01]
        -- 2. Value of `ω ![sympVec c (Ψ (r, flag, ρ) e0), sympVec c (Ψ (r, flag, ρ) e1)]`
        have hω_val : ω ![sympVec c (Ψ (r, flag, ρ) e0), sympVec c (Ψ (r, flag, ρ) e1)] =
            if flag then -1 else 1 := by
          rw [hΨ_e0, hΨ_e1, hω_v]
          cases flag
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have h1 : (2 * r.val) / 2 = (2 * r.val + 1) / 2 := by omega
            have h2 : (2 * r.val) % 2 = 0 := by omega
            have h3 : (2 * r.val + 1) % 2 = 1 := by omega
            simp [h1, h2, h3]
          · simp only [↓reduceIte]
            have h1 : (2 * r.val + 1) / 2 = (2 * r.val) / 2 := by omega
            have h2 : (2 * r.val + 1) % 2 = 1 := by omega
            have h3 : (2 * r.val) % 2 = 0 := by omega
            simp [h1, h2, h3]
        -- 3. Value of `wedgePow ω k` on the first `2k` vectors
        let c' : Fin k → (Fin m → ℂ) := fun j ↦ c (Equiv.swap r (Fin.last k) j.castSucc)
        have hc'_g : ∀ i j : Fin k, g (c' i) (c' j) = if i = j then 1 else 0 := fun i j ↦ by
          dsimp only [c']
          rw [hc_g]
          simp [Equiv.injective _ |>.eq_iff, Fin.castSucc_inj]
        have hc'_I : ∀ i j : Fin k, g (Complex.I • c' i) (c' j) = 0 := fun i j ↦ hc_I _ _
        have hvec_eq : (fun i : Fin (2 * k) ↦ sympVec c (Ψ (r, flag, ρ) (Fin.castAdd 2 i))) =
            sympVec c' ∘ ρ := by
          ext i
          simp only [Function.comp_apply, hΨ_castAdd, hsp_castAdd, c']
        have hwp : wedgePow ω k (fun i : Fin (2 * k) ↦ sympVec c (Ψ (r, flag, ρ) (Fin.castAdd 2 i))) =
            (Equiv.Perm.sign ρ : ℝ) * (k.factorial : ℝ) := by
          rw [hvec_eq]
          have hm := (wedgePow ω k).toAlternatingMap.map_perm (sympVec c') ρ
          change wedgePow ω k (sympVec c' ∘ ρ) = (Equiv.Perm.sign ρ : ℤ) • wedgePow ω k (sympVec c') at hm
          rw [hm, ih c' hc'_g hc'_I, zsmul_eq_mul]
        rw [hsignΨ, hω_val, hwp]
        have hsqρ : (Equiv.Perm.sign ρ : ℝ) * (Equiv.Perm.sign ρ : ℝ) = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign ρ) with h | h <;> simp [h]
        cases flag
        · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, mul_one]
          calc (Equiv.Perm.sign ρ : ℝ) * ((Equiv.Perm.sign ρ : ℝ) * (k.factorial : ℝ))
              = ((Equiv.Perm.sign ρ : ℝ) * (Equiv.Perm.sign ρ : ℝ)) * (k.factorial : ℝ) := by ring
            _ = (k.factorial : ℝ) := by rw [hsqρ, one_mul]
        · simp only [↓reduceIte]
          calc -1 * (Equiv.Perm.sign ρ : ℝ) * ((Equiv.Perm.sign ρ : ℝ) * (k.factorial : ℝ)) * -1
              = ((Equiv.Perm.sign ρ : ℝ) * (Equiv.Perm.sign ρ : ℝ)) * (k.factorial : ℝ) := by ring
            _ = (k.factorial : ℝ) := by rw [hsqρ, one_mul]
      simp_rw [hterm_val, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_bool, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      have h2f : (Nat.factorial 2 : ℝ) = 2 := by norm_num
      have h2kf : ((2 * k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [h2f, Nat.factorial_succ]
      push_cast
      field_simp
  have hne : wedgePow ω m (sympVec b) ≠ 0 := by
    rw [hval m b hb_g hb_I]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  intro h0
  rw [h0] at hne
  exact hne rfl

end Wedge

open scoped Manifold Matrix ContDiff ComplexOrder Topology Matrix.Norms.L2Operator
open OMA.S_mo_384149

abbrev MatPi (n : ℕ) := Fin n → Fin n → ℂ

noncomputable def matToPi (n : ℕ) : Matrix (Fin n) (Fin n) ℂ ≃L[ℂ] MatPi n :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun A i j ↦ A i j
      invFun := fun A ↦ Matrix.of A
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

def unLieAlgPiSub (n : ℕ) : Submodule ℝ (MatPi n) where
  carrier := {A | (Matrix.of A)ᴴ = -(Matrix.of A)}
  add_mem' := fun {A B} hA hB ↦ by
    change (Matrix.of A + Matrix.of B)ᴴ = -(Matrix.of A + Matrix.of B)
    rw [Matrix.conjTranspose_add, hA, hB, neg_add]
  zero_mem' := by change (0 : Matrix (Fin n) (Fin n) ℂ)ᴴ = -0; simp
  smul_mem' := fun r {A} hA ↦ by
    change (r • Matrix.of A)ᴴ = -(r • Matrix.of A)
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.neg_apply,
      Complex.real_smul, star_mul', Complex.star_def, Complex.conj_ofReal]
    have hAij : star (Matrix.of A j i) = -Matrix.of A i j := by
      have := congr_fun (congr_fun hA i) j; simpa [Matrix.conjTranspose_apply] using this
    rw [← Complex.star_def, hAij, mul_neg]

structure unLieAlgPi (n : ℕ) where
  val : MatPi n
  skew : (Matrix.of val)ᴴ = -(Matrix.of val)

lemma unLieAlgPi.ext {n : ℕ} {A B : unLieAlgPi n} (h : A.1 = B.1) : A = B := by
  cases A; cases B; simp_all

noncomputable instance {n : ℕ} : NormedAddCommGroup (unLieAlgPi n) :=
  letI : AddCommGroup (unLieAlgPi n) :=
    { zero := ⟨0, (unLieAlgPiSub n).zero_mem⟩
      add := fun A B ↦ ⟨A.1 + B.1, (unLieAlgPiSub n).add_mem A.2 B.2⟩
      neg := fun A ↦ ⟨-A.1, (unLieAlgPiSub n).neg_mem A.2⟩
      sub := fun A B ↦ ⟨A.1 - B.1, (unLieAlgPiSub n).sub_mem A.2 B.2⟩
      nsmul := fun k A ↦ ⟨k • A.1, (unLieAlgPiSub n).toAddSubmonoid.nsmul_mem A.2 k⟩
      zsmul := fun k A ↦ ⟨k • A.1, (unLieAlgPiSub n).toAddSubgroup.zsmul_mem A.2 k⟩
      add_assoc := fun A B C ↦ unLieAlgPi.ext (add_assoc A.1 B.1 C.1)
      zero_add := fun A ↦ unLieAlgPi.ext (zero_add A.1)
      add_zero := fun A ↦ unLieAlgPi.ext (add_zero A.1)
      add_comm := fun A B ↦ unLieAlgPi.ext (add_comm A.1 B.1)
      neg_add_cancel := fun A ↦ unLieAlgPi.ext (neg_add_cancel A.1)
      sub_eq_add_neg := fun A B ↦ unLieAlgPi.ext (sub_eq_add_neg A.1 B.1)
      nsmul_zero := fun A ↦ unLieAlgPi.ext (zero_smul ℕ A.1)
      nsmul_succ := fun k A ↦ unLieAlgPi.ext (succ_nsmul A.1 k)
      zsmul_zero' := fun A ↦ unLieAlgPi.ext (zero_smul ℤ A.1)
      zsmul_succ' := fun k A ↦ unLieAlgPi.ext (by
        change ((k + 1 : ℕ) : ℤ) • A.1 = (k : ℤ) • A.1 + A.1
        push_cast; rw [add_smul, one_smul])
      zsmul_neg' := fun k A ↦ unLieAlgPi.ext (negSucc_zsmul A.1 k) }
  NormedAddCommGroup.induced (unLieAlgPi n) (MatPi n)
    ({ toFun := unLieAlgPi.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } : unLieAlgPi n →+ MatPi n)
    (fun _ _ h ↦ unLieAlgPi.ext h)

noncomputable instance {n : ℕ} : NormedSpace ℝ (unLieAlgPi n) where
  smul := fun r A ↦ ⟨r • A.1, (unLieAlgPiSub n).smul_mem r A.2⟩
  one_smul := fun A ↦ unLieAlgPi.ext (one_smul ℝ A.1)
  mul_smul := fun r s A ↦ unLieAlgPi.ext (mul_smul r s A.1)
  smul_zero := fun r ↦ unLieAlgPi.ext (smul_zero r)
  smul_add := fun r A B ↦ unLieAlgPi.ext (smul_add r A.1 B.1)
  add_smul := fun r s A ↦ unLieAlgPi.ext (add_smul r s A.1)
  zero_smul := fun A ↦ unLieAlgPi.ext (zero_smul ℝ A.1)
  norm_smul_le := fun r A ↦ norm_smul_le r A.1

noncomputable def unLieAlgPi.valCLM (n : ℕ) : unLieAlgPi n →L[ℝ] MatPi n :=
  LinearMap.mkContinuous
    { toFun := unLieAlgPi.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun A ↦ by change ‖A.1‖ ≤ 1 * ‖A.1‖; rw [one_mul])

noncomputable def unLieAlgPi.equivSub (n : ℕ) : unLieAlgPi n ≃ₗ[ℝ] unLieAlgPiSub n where
  toFun := fun A ↦ ⟨A.1, A.2⟩
  invFun := fun A ↦ ⟨A.1, A.2⟩
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl
  map_add' := fun _ _ ↦ rfl
  map_smul' := fun _ _ ↦ rfl

noncomputable instance {n : ℕ} : FiniteDimensional ℝ (unLieAlgPi n) :=
  LinearEquiv.finiteDimensional (unLieAlgPi.equivSub n).symm

noncomputable instance {n : ℕ} : CompleteSpace (unLieAlgPi n) :=
  FiniteDimensional.complete ℝ (unLieAlgPi n)

noncomputable instance {n : ℕ} : ProperSpace (unLieAlgPi n) :=
  FiniteDimensional.proper ℝ (unLieAlgPi n)

@[simp] lemma unLieAlgPi.val_zero {n : ℕ} : (0 : unLieAlgPi n).1 = 0 := rfl
@[simp] lemma unLieAlgPi.val_add {n : ℕ} (A B : unLieAlgPi n) : (A + B).1 = A.1 + B.1 := rfl
@[simp] lemma unLieAlgPi.val_neg {n : ℕ} (A : unLieAlgPi n) : (-A).1 = -A.1 := rfl
@[simp] lemma unLieAlgPi.val_sub {n : ℕ} (A B : unLieAlgPi n) : (A - B).1 = A.1 - B.1 := rfl
@[simp] lemma unLieAlgPi.val_smul {n : ℕ} (r : ℝ) (A : unLieAlgPi n) : (r • A).1 = r • A.1 := rfl
@[simp] lemma unLieAlgPi.valCLM_apply {n : ℕ} (A : unLieAlgPi n) : unLieAlgPi.valCLM n A = A.1 := rfl

def piMul {n : ℕ} (A B : MatPi n) : MatPi n := fun i j ↦ (Matrix.of A * Matrix.of B) i j
def piConjTranspose {n : ℕ} (A : MatPi n) : MatPi n := fun i j ↦ (Matrix.of A)ᴴ i j
def piOne (n : ℕ) : MatPi n := fun i j ↦ (1 : Matrix (Fin n) (Fin n) ℂ) i j
noncomputable def piExp {n : ℕ} (A : MatPi n) : MatPi n := fun i j ↦ (NormedSpace.exp (Matrix.of A)) i j

noncomputable def piMulCLM (n : ℕ) : MatPi n →L[ℝ] MatPi n →L[ℝ] MatPi n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ LinearMap.toContinuousLinearMap
        { toFun := fun B ↦ piMul A B
          map_add' := fun B₁ B₂ ↦ by
            ext i j; change (Matrix.of A * (Matrix.of B₁ + Matrix.of B₂)) i j = _
            rw [mul_add]; rfl
          map_smul' := fun (r : ℝ) B ↦ by
            ext i j; change (Matrix.of A * (r • Matrix.of B)) i j = _
            rw [Matrix.mul_smul]; rfl }
      map_add' := fun A₁ A₂ ↦ by
        ext B i j; change ((Matrix.of A₁ + Matrix.of A₂) * Matrix.of B) i j = _
        rw [add_mul]; rfl
      map_smul' := fun (r : ℝ) A ↦ by
        ext B i j; change ((r • Matrix.of A) * Matrix.of B) i j = _
        rw [Matrix.smul_mul]; rfl }

noncomputable def piStarCLM (n : ℕ) : MatPi n →L[ℝ] MatPi n :=
  LinearMap.toContinuousLinearMap
    { toFun := piConjTranspose
      map_add' := fun A B ↦ by
        ext i j; change (Matrix.of A + Matrix.of B)ᴴ i j = _
        rw [Matrix.conjTranspose_add]; rfl
      map_smul' := fun (r : ℝ) A ↦ by
        ext i j; simp [piConjTranspose, Matrix.conjTranspose_apply, Complex.real_smul, star_mul'] }

lemma piMul_add_left {n : ℕ} (A₁ A₂ B : MatPi n) :
    piMul (A₁ + A₂) B = piMul A₁ B + piMul A₂ B := by
  ext i j; change ((Matrix.of A₁ + Matrix.of A₂) * Matrix.of B) i j = _
  rw [add_mul]; rfl

lemma piMul_add_right {n : ℕ} (A B₁ B₂ : MatPi n) :
    piMul A (B₁ + B₂) = piMul A B₁ + piMul A B₂ := by
  ext i j; change (Matrix.of A * (Matrix.of B₁ + Matrix.of B₂)) i j = _
  rw [mul_add]; rfl

lemma piMul_smul_left {n : ℕ} (r : ℝ) (A B : MatPi n) :
    piMul (r • A) B = r • piMul A B := by
  ext i j; change ((r • Matrix.of A) * Matrix.of B) i j = _
  rw [Matrix.smul_mul]; rfl

lemma piMul_smul_right {n : ℕ} (r : ℝ) (A B : MatPi n) :
    piMul A (r • B) = r • piMul A B := by
  ext i j; change (Matrix.of A * (r • Matrix.of B)) i j = _
  rw [Matrix.mul_smul]; rfl

/-- Lie bracket `[X, Y] = X Y - Y X` on `unLieAlgPi n`. -/
def unBracketPi {n : ℕ} (X Y : unLieAlgPi n) : unLieAlgPi n :=
  ⟨piMul X.1 Y.1 - piMul Y.1 X.1, by
    change (Matrix.of X.1 * Matrix.of Y.1 - Matrix.of Y.1 * Matrix.of X.1)ᴴ =
      -(Matrix.of X.1 * Matrix.of Y.1 - Matrix.of Y.1 * Matrix.of X.1)
    have hX : (Matrix.of X.1)ᴴ = -(Matrix.of X.1) := X.2
    have hY : (Matrix.of Y.1)ᴴ = -(Matrix.of Y.1) := Y.2
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hX, hY,
      neg_mul_neg, neg_mul_neg, neg_sub]⟩

/-- Explicit continuous linear projection `MatPi n →L[ℝ] unLieAlgPi n`, `A ↦ (1/2)(A - Aᴴ)`. -/
noncomputable def projSkewPi (n : ℕ) : MatPi n →L[ℝ] unLieAlgPi n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦
        ⟨((2 : ℝ)⁻¹) • (A - piConjTranspose A), by
          change (((2 : ℝ)⁻¹) • (Matrix.of A - (Matrix.of A)ᴴ))ᴴ =
            -(((2 : ℝ)⁻¹) • (Matrix.of A - (Matrix.of A)ᴴ))
          ext i j
          simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply,
            Matrix.neg_apply, Complex.real_smul, star_mul', star_sub, Complex.star_def,
            Complex.conj_ofReal, Complex.conj_conj]
          ring⟩
      map_add' := fun A B ↦ by
        apply unLieAlgPi.ext; ext i j
        simp only [unLieAlgPi.val_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
          piConjTranspose, Matrix.conjTranspose_apply, Complex.real_smul, Matrix.of_apply, star_add]
        ring
      map_smul' := fun (r : ℝ) A ↦ by
        apply unLieAlgPi.ext; ext i j
        simp only [unLieAlgPi.val_smul, Pi.smul_apply, Pi.sub_apply, piConjTranspose,
          Matrix.conjTranspose_apply, Complex.real_smul, Matrix.of_apply, star_mul',
          Complex.star_def, Complex.conj_ofReal, RingHom.id_apply]
        ring }

lemma projSkewPi_coe {n : ℕ} (X : unLieAlgPi n) : projSkewPi n X.1 = X := by
  apply unLieAlgPi.ext; ext i j
  have hX : star (X.1 j i) = -X.1 i j := by
    have h := congr_fun (congr_fun X.2 i) j
    simpa [Matrix.conjTranspose_apply] using h
  simp only [projSkewPi, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    Pi.smul_apply, Pi.sub_apply, piConjTranspose, Matrix.conjTranspose_apply, Complex.real_smul,
    Matrix.of_apply]
  rw [hX]
  push_cast
  ring

lemma unBracketPi_symm {n : ℕ} (X Y : unLieAlgPi n) : unBracketPi X Y = -unBracketPi Y X := by
  apply unLieAlgPi.ext; ext i j
  simp [unBracketPi, Pi.sub_apply, Pi.neg_apply]

/-- The L2 operator norm of the identity matrix is at most `1`. -/
lemma norm_one_matrix_le (n : ℕ) : ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ ≤ 1 := by
  by_cases hn : Nonempty (Fin n)
  · rw [Matrix.l2_opNorm_def]
    have : (Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℂ)).toContinuousLinearMap =
        ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) := by
      ext x i; simp [Matrix.toEuclideanLin]
    change ‖(Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℂ)).toContinuousLinearMap‖ ≤ 1
    rw [this]; exact ContinuousLinearMap.norm_id_le
  · rw [not_nonempty_iff] at hn
    have : (1 : Matrix (Fin n) (Fin n) ℂ) = 0 := Subsingleton.elim _ _
    simp [this]

/-- `U(n)` is compact. -/
lemma isCompact_unitaryGroup (n : ℕ) :
    IsCompact (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) := by
  have : ProperSpace (Matrix (Fin n) (Fin n) ℂ) := FiniteDimensional.proper ℂ _
  refine (isCompact_closedBall (0 : Matrix (Fin n) (Fin n) ℂ) 1).of_isClosed_subset isClosed_unitary
    fun U hU ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖U‖ * ‖U‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, ← Matrix.star_eq_conjTranspose,
      (Matrix.mem_unitaryGroup_iff').mp hU]
    exact norm_one_matrix_le n
  nlinarith [norm_nonneg U]

lemma compactSpace_unitaryGroup (n : ℕ) : CompactSpace (Matrix.unitaryGroup (Fin n) ℂ) :=
  isCompact_iff_compactSpace.mp (isCompact_unitaryGroup n)

/-- Matrix exponential on `Matrix` is `C^∞` over `ℂ`. -/
lemma contDiff_ℂ_matExp (n : ℕ) :
    ContDiff ℂ ∞ (NormedSpace.exp (𝔸 := Matrix (Fin n) (Fin n) ℂ)) := by
  have hball : HasFPowerSeriesOnBall (NormedSpace.exp (𝔸 := Matrix (Fin n) (Fin n) ℂ))
      (NormedSpace.expSeries ℂ (Matrix (Fin n) (Fin n) ℂ)) 0 (⊤ : ENNReal) :=
    NormedSpace.exp_hasFPowerSeriesOnBall
  have han : AnalyticOnNhd ℂ (NormedSpace.exp (𝔸 := Matrix (Fin n) (Fin n) ℂ)) Set.univ :=
    fun x _ ↦ hball.analyticAt_of_mem (by simp)
  exact (contDiffOn_univ.mp (han.contDiffOn uniqueDiffOn_univ)).of_le le_top

/-- Matrix exponential on `MatPi n` is `C^∞` over `ℂ`. -/
lemma contDiff_ℂ_piExp (n : ℕ) : ContDiff ℂ ∞ (piExp (n := n)) :=
  (matToPi n).contDiff.comp ((contDiff_ℂ_matExp n).comp (matToPi n).symm.contDiff)

/-- Matrix exponential on `MatPi n` is `C^∞` over `ℝ`. -/
lemma contDiff_piExp (n : ℕ) : ContDiff ℝ ∞ (piExp (n := n)) :=
  (contDiff_ℂ_piExp n).restrict_scalars ℝ

/-- `exp A ∈ U(n)` for `A ∈ unLieAlgPi n`. -/
lemma exp_mem_unitaryGroup_of_mem_unLieAlgPi {n : ℕ} (A : unLieAlgPi n) :
    NormedSpace.exp (Matrix.of A.1) ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  let _ : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hskew : Matrix.of A.1 ∈ skewAdjoint (Matrix (Fin n) (Fin n) ℂ) := A.2
  exact NormedSpace.exp_mem_unitary_of_mem_skewAdjoint hskew

/-- First `ℂ`-derivative of `piExp` at `0` is the identity. -/
lemma hasFDerivAt_ℂ_piExp_zero (n : ℕ) :
    HasFDerivAt (𝕜 := ℂ) (piExp (n := n)) (ContinuousLinearMap.id ℂ (MatPi n)) 0 := by
  have h0 : HasFPowerSeriesAt (NormedSpace.exp (𝔸 := Matrix (Fin n) (Fin n) ℂ))
      (NormedSpace.expSeries ℂ (Matrix (Fin n) (Fin n) ℂ)) 0 :=
    NormedSpace.exp_hasFPowerSeriesAt_zero
  have hM : HasFDerivAt (𝕜 := ℂ) (NormedSpace.exp (𝔸 := Matrix (Fin n) (Fin n) ℂ))
      (ContinuousLinearMap.id ℂ (Matrix (Fin n) (Fin n) ℂ)) 0 := by
    refine h0.hasFDerivAt.congr_fderiv ?_
    ext U i j
    simp [continuousMultilinearCurryFin1_apply, NormedSpace.expSeries,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply]
  have hM0 : HasFDerivAt (𝕜 := ℂ) (NormedSpace.exp (𝔸 := Matrix (Fin n) (Fin n) ℂ))
      (ContinuousLinearMap.id ℂ (Matrix (Fin n) (Fin n) ℂ)) ((matToPi n).symm 0) := by
    simpa using hM
  have hc := (matToPi n).hasFDerivAt.comp (0 : MatPi n) (hM0.comp (0 : MatPi n) (matToPi n).symm.hasFDerivAt)
  refine hc.congr_fderiv ?_
  ext U i j
  simp [matToPi]

/-- First `ℝ`-derivative of `piExp` at `0` is the identity (zero diamonds!). -/
lemma hasFDerivAt_piExp_zero (n : ℕ) :
    HasFDerivAt (piExp (n := n)) (ContinuousLinearMap.id ℝ (MatPi n)) 0 :=
  ((hasFDerivAt_ℂ_piExp_zero n).restrictScalars ℝ).congr_fderiv (by ext U i j; rfl)

lemma fderiv_piExp_zero (n : ℕ) :
    fderiv ℝ (piExp (n := n)) 0 = ContinuousLinearMap.id ℝ (MatPi n) :=
  (hasFDerivAt_piExp_zero n).fderiv

/-- Second `ℝ`-derivative of `piExp` applied to a fixed vector `V` at `0`:
`fderiv ℝ (fun X ↦ fderiv ℝ piExp X V) 0 U = (1/2) • (piMul U V + piMul V U)`. -/
lemma fderiv_fderiv_piExp_apply_zero {n : ℕ} (U V : MatPi n) :
    fderiv ℝ (fun X ↦ fderiv ℝ (piExp (n := n)) X V) 0 U = ((2 : ℝ)⁻¹) • (piMul U V + piMul V U) := by
  let M := Matrix (Fin n) (Fin n) ℂ
  let e := matToPi n
  have hball : HasFPowerSeriesOnBall (NormedSpace.exp (𝔸 := M))
      (NormedSpace.expSeries ℂ M) 0 (⊤ : ENNReal) :=
    NormedSpace.exp_hasFPowerSeriesOnBall
  have hM2 : fderiv ℂ (fderiv ℂ (NormedSpace.exp (𝔸 := M))) 0 (e.symm U) (e.symm V) =
      ((2 : ℂ)⁻¹) • (e.symm U * e.symm V + e.symm V * e.symm U) := by
    have hit := hball.iteratedFDeriv_eq_sum_of_completeSpace (n := 2) ![e.symm U, e.symm V]
    have h1 : iteratedFDeriv ℂ 2 (NormedSpace.exp (𝔸 := M)) 0 ![e.symm U, e.symm V] =
        fderiv ℂ (fderiv ℂ (NormedSpace.exp (𝔸 := M))) 0 (e.symm U) (e.symm V) := by
      rw [iteratedFDeriv_two_apply]; rfl
    rw [← h1, hit]
    have hperm2 : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
    rw [hperm2, Finset.sum_pair (by decide)]
    have ha : (fun i ↦ ![e.symm U, e.symm V] ((1 : Equiv.Perm (Fin 2)) i)) = ![e.symm U, e.symm V] := rfl
    have hb : (fun i ↦ ![e.symm U, e.symm V] (Equiv.swap (0 : Fin 2) 1 i)) = ![e.symm V, e.symm U] := by
      ext k; fin_cases k <;> rfl
    rw [ha, hb]
    simp only [NormedSpace.expSeries, smul_apply, ContinuousMultilinearMap.mkPiAlgebraFin_apply,
      Nat.factorial_two, Nat.cast_ofNat, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
      List.prod_nil, mul_one, Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_add]
  have hcdM : ContDiff ℂ ∞ (NormedSpace.exp (𝔸 := M)) := contDiff_ℂ_matExp n
  have h2le : (1 : ℕ∞ω) + 1 ≤ ∞ := by
    change ((1 + 1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
    exact WithTop.coe_le_coe.mpr le_top
  -- Evaluate `X ↦ fderiv ℂ piExp X V` as a map `MatPi n → MatPi n` (no `→L →L`!)
  have hfd_apply_eq : (fun X : MatPi n ↦ fderiv ℝ (piExp (n := n)) X V) =
      fun X : MatPi n ↦ e (fderiv ℂ (NormedSpace.exp (𝔸 := M)) (e.symm X) (e.symm V)) := by
    ext X i j
    have hdM : DifferentiableAt ℂ (NormedSpace.exp (𝔸 := M)) (e.symm X) :=
      (hcdM.differentiable (by simp)).differentiableAt
    have hcC := e.hasFDerivAt.comp X (hdM.hasFDerivAt.comp X e.symm.hasFDerivAt)
    have hcR := hcC.restrictScalars ℝ
    rw [show piExp (n := n) = e ∘ NormedSpace.exp ∘ e.symm from rfl, hcR.fderiv]
    rfl
  have hd2M : DifferentiableAt ℂ (fderiv ℂ (NormedSpace.exp (𝔸 := M))) (e.symm 0) :=
    ((hcdM.fderiv_right (m := 1) h2le).differentiable one_ne_zero).differentiableAt
  have hd2M_V : HasFDerivAt (𝕜 := ℂ)
      (fun A : M ↦ fderiv ℂ (NormedSpace.exp (𝔸 := M)) A (e.symm V))
      ((ContinuousLinearMap.apply ℂ M (e.symm V)).comp
        (fderiv ℂ (fderiv ℂ (NormedSpace.exp (𝔸 := M))) (e.symm 0))) (e.symm 0) :=
    (ContinuousLinearMap.apply ℂ M (e.symm V)).hasFDerivAt.comp (e.symm 0) hd2M.hasFDerivAt
  have hC_V : HasFDerivAt (𝕜 := ℂ)
      (fun X : MatPi n ↦ e (fderiv ℂ (NormedSpace.exp (𝔸 := M)) (e.symm X) (e.symm V)))
      (e.toContinuousLinearMap.comp
        (((ContinuousLinearMap.apply ℂ M (e.symm V)).comp
          (fderiv ℂ (fderiv ℂ (NormedSpace.exp (𝔸 := M))) (e.symm 0))).comp
          e.symm.toContinuousLinearMap)) 0 :=
    e.hasFDerivAt.comp (0 : MatPi n) (hd2M_V.comp (0 : MatPi n) e.symm.hasFDerivAt)
  rw [hfd_apply_eq, (hC_V.restrictScalars ℝ).fderiv]
  change e (fderiv ℂ (fderiv ℂ (NormedSpace.exp (𝔸 := M))) (e.symm 0) (e.symm U) (e.symm V)) =
    ((2 : ℝ)⁻¹) • (piMul U V + piMul V U)
  rw [map_zero, hM2]
  ext i j
  change (((2 : ℂ)⁻¹) • (Matrix.of U * Matrix.of V + Matrix.of V * Matrix.of U)) i j =
    (((2 : ℝ)⁻¹) • (piMul U V + piMul V U)) i j
  simp [piMul, Complex.real_smul]
  ring

/-- For `X, V ∈ unLieAlgPi n`, `exp(-X) * D_X exp(V) ∈ unLieAlgPi n`. -/
lemma exp_neg_mul_fderiv_piExp_mem_unLieAlgPi {n : ℕ} (X V : unLieAlgPi n) :
    piMul (piExp (-X.1)) (fderiv ℝ (piExp (n := n)) X.1 V.1) ∈ unLieAlgPiSub n := by
  let γ : ℝ → MatPi n := fun t ↦ piExp (X.1 + t • V.1)
  have hγ_unit : ∀ t : ℝ, piMul (piConjTranspose (γ t)) (γ t) = matToPi n 1 := fun t ↦ by
    have hmem : X.1 + t • V.1 ∈ unLieAlgPiSub n := (unLieAlgPiSub n).add_mem X.2 ((unLieAlgPiSub n).smul_mem t V.2)
    have hu := (Matrix.mem_unitaryGroup_iff').mp (exp_mem_unitaryGroup_of_mem_unLieAlgPi ⟨_, hmem⟩)
    change matToPi n ((NormedSpace.exp (Matrix.of (X.1 + t • V.1)))ᴴ *
      NormedSpace.exp (Matrix.of (X.1 + t • V.1))) = matToPi n 1
    rw [← Matrix.star_eq_conjTranspose, hu]
  have hline : HasDerivAt (fun t : ℝ ↦ X.1 + t • V.1) V.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const V.1).const_add X.1
  have hexp_diff : DifferentiableAt ℝ (piExp (n := n)) X.1 :=
    ((contDiff_piExp n).differentiable (by simp)).differentiableAt
  have hγ_deriv : HasDerivAt γ (fderiv ℝ (piExp (n := n)) X.1 V.1) 0 := by
    have hfd : HasFDerivAt (piExp (n := n)) (fderiv ℝ (piExp (n := n)) X.1) (X.1 + (0 : ℝ) • V.1) := by
      simpa using hexp_diff.hasFDerivAt
    simpa only [Function.comp_def] using hfd.comp_hasDerivAt 0 hline
  have hγstar_deriv : HasDerivAt (fun t ↦ piConjTranspose (γ t))
      (piConjTranspose (fderiv ℝ (piExp (n := n)) X.1 V.1)) 0 :=
    (piStarCLM n).hasFDerivAt.comp_hasDerivAt 0 hγ_deriv
  have hprod_deriv : HasDerivAt (fun t ↦ piMul (piConjTranspose (γ t)) (γ t))
      (piMul (piConjTranspose (γ 0)) (fderiv ℝ (piExp (n := n)) X.1 V.1) +
        piMul (piConjTranspose (fderiv ℝ (piExp (n := n)) X.1 V.1)) (γ 0)) 0 := by
    have h := (piMulCLM n).isBoundedBilinearMap.hasFDerivAt (piConjTranspose (γ 0), γ 0)
    have hc := h.comp_hasDerivAt 0 (hγstar_deriv.prodMk hγ_deriv)
    simpa [piMulCLM, Function.comp_def, IsBoundedBilinearMap.deriv_apply] using hc
  have hconst : (fun t ↦ piMul (piConjTranspose (γ t)) (γ t)) = fun _ ↦ matToPi n 1 :=
    funext hγ_unit
  rw [hconst] at hprod_deriv
  have hzero_pi := hprod_deriv.unique (hasDerivAt_const 0 (matToPi n 1))
  have hzero : (Matrix.of (fderiv ℝ (piExp (n := n)) X.1 V.1))ᴴ * Matrix.of (γ 0) +
      (Matrix.of (γ 0))ᴴ * Matrix.of (fderiv ℝ (piExp (n := n)) X.1 V.1) = 0 := by
    rw [add_comm]
    ext i j
    have hij := congr_fun (congr_fun hzero_pi i) j
    exact hij
  have hγ0 : Matrix.of (γ 0) = NormedSpace.exp (Matrix.of X.1) := by
    ext i j; simp [γ, piExp]
  have hγ0star : (NormedSpace.exp (Matrix.of X.1))ᴴ = NormedSpace.exp (-(Matrix.of X.1)) := by
    rw [← Matrix.exp_conjTranspose, show (Matrix.of X.1)ᴴ = -(Matrix.of X.1) from X.2]
  rw [hγ0, hγ0star] at hzero
  change (NormedSpace.exp (Matrix.of (-X.1)) * Matrix.of (fderiv ℝ (piExp (n := n)) X.1 V.1))ᴴ =
    -(NormedSpace.exp (Matrix.of (-X.1)) * Matrix.of (fderiv ℝ (piExp (n := n)) X.1 V.1))
  have hneg_of : Matrix.of (-X.1) = -(Matrix.of X.1) := rfl
  rw [hneg_of, Matrix.conjTranspose_mul, ← Matrix.exp_conjTranspose]
  have hnegX : (-(Matrix.of X.1))ᴴ = Matrix.of X.1 := by
    rw [Matrix.conjTranspose_neg, show (Matrix.of X.1)ᴴ = -(Matrix.of X.1) from X.2, neg_neg]
  rw [hnegX]
  exact eq_neg_of_add_eq_zero_left hzero

/-- The left-trivialized derivative `J(X)(V) = exp(-X) * D_X exp(V)` as a continuous linear map
`unLieAlgPi n →L[ℝ] unLieAlgPi n`. -/
noncomputable def expLeftDeriv {n : ℕ} (X : unLieAlgPi n) : unLieAlgPi n →L[ℝ] unLieAlgPi n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun V ↦
        ⟨piMul (piExp (-X.1)) (fderiv ℝ (piExp (n := n)) X.1 V.1),
          exp_neg_mul_fderiv_piExp_mem_unLieAlgPi X V⟩
      map_add' := fun V W ↦ by apply unLieAlgPi.ext; simp [map_add, piMul_add_right]
      map_smul' := fun r V ↦ by apply unLieAlgPi.ext; simp [map_smul, piMul_smul_right] }

lemma expLeftDeriv_zero (n : ℕ) :
    expLeftDeriv (0 : unLieAlgPi n) = ContinuousLinearMap.id ℝ (unLieAlgPi n) := by
  apply ContinuousLinearMap.ext; intro V; apply unLieAlgPi.ext; ext i j
  simp only [expLeftDeriv, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    unLieAlgPi.val_zero, neg_zero, fderiv_piExp_zero, ContinuousLinearMap.id_apply]
  change (NormedSpace.exp (0 : Matrix (Fin n) (Fin n) ℂ) * Matrix.of V.1) i j = V.1 i j
  simp

/-- Linear map `U ↦ -(1/2) • [U, V]` as a continuous linear map `unLieAlgPi n →L[ℝ] unLieAlgPi n`. -/
noncomputable def negHalfBracketRight {n : ℕ} (V : unLieAlgPi n) :
    unLieAlgPi n →L[ℝ] unLieAlgPi n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun U ↦ (-(2 : ℝ)⁻¹) • unBracketPi U V
      map_add' := fun U₁ U₂ ↦ by
        apply unLieAlgPi.ext; ext i j
        simp only [unLieAlgPi.val_add, unLieAlgPi.val_smul, unBracketPi,
          piMul_add_left, piMul_add_right, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
          Complex.real_smul]
        ring
      map_smul' := fun (r : ℝ) U ↦ by
        apply unLieAlgPi.ext; ext i j
        simp only [unLieAlgPi.val_smul, unBracketPi, piMul_smul_left, piMul_smul_right,
          Pi.sub_apply, Pi.smul_apply, Complex.real_smul, RingHom.id_apply]
        ring }

lemma negHalfBracketRight_apply {n : ℕ} (V U : unLieAlgPi n) :
    negHalfBracketRight V U = (-(2 : ℝ)⁻¹) • unBracketPi U V := rfl

/-- Derivative of `X ↦ expLeftDeriv X V` at `X = 0`: `U ↦ -(1/2) • [U, V]`. -/
lemma hasFDerivAt_expLeftDeriv_apply_zero {n : ℕ} (V : unLieAlgPi n) :
    HasFDerivAt (fun X : unLieAlgPi n ↦ expLeftDeriv X V) (negHalfBracketRight V) 0 := by
  have heq : (fun X : unLieAlgPi n ↦ expLeftDeriv X V) =
      fun X ↦ projSkewPi n (piMulCLM n (piExp (-X.1)) (fderiv ℝ (piExp (n := n)) X.1 V.1)) := by
    funext X; apply unLieAlgPi.ext; ext i j
    have hmem : projSkewPi n (expLeftDeriv X V).1 = expLeftDeriv X V := projSkewPi_coe _
    exact congr_fun (congr_fun (congr_arg unLieAlgPi.val hmem.symm) i) j
  rw [heq]
  have hinc := (unLieAlgPi.valCLM n).hasFDerivAt (x := (0 : unLieAlgPi n))
  have hexp0 : HasFDerivAt (piExp (n := n)) (ContinuousLinearMap.id ℝ (MatPi n)) (-(0 : unLieAlgPi n).1) := by
    simpa using hasFDerivAt_piExp_zero n
  have h1 : HasFDerivAt (fun X : unLieAlgPi n ↦ piExp (-X.1)) (-(unLieAlgPi.valCLM n)) 0 := by
    simpa [Function.comp_def] using hexp0.comp (0 : unLieAlgPi n) hinc.neg
  have hcd : ContDiff ℝ ∞ (piExp (n := n)) := contDiff_piExp n
  have h2le : (1 : ℕ∞ω) + 1 ≤ ∞ := by
    change ((1 + 1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
    exact WithTop.coe_le_coe.mpr le_top
  have hd2V : DifferentiableAt ℝ (fun A : MatPi n ↦ fderiv ℝ (piExp (n := n)) A V.1) (0 : unLieAlgPi n).1 := by
    have hcd2 : ContDiff ℝ 1 (fun A : MatPi n ↦ fderiv ℝ (piExp (n := n)) A V.1) :=
      (hcd.fderiv_right (m := 1) h2le).clm_apply contDiff_const
    exact (hcd2.differentiable one_ne_zero).differentiableAt
  have h2 : HasFDerivAt (fun X : unLieAlgPi n ↦ fderiv ℝ (piExp (n := n)) X.1 V.1)
      ((fderiv ℝ (fun A : MatPi n ↦ fderiv ℝ (piExp (n := n)) A V.1) (0 : unLieAlgPi n).1).comp
        (unLieAlgPi.valCLM n)) 0 := by
    simpa [Function.comp_def] using hd2V.hasFDerivAt.comp (0 : unLieAlgPi n) hinc
  have hbil := (piMulCLM n).isBoundedBilinearMap.hasFDerivAt
    (piExp (-(0 : unLieAlgPi n).1), fderiv ℝ (piExp (n := n)) (0 : unLieAlgPi n).1 V.1)
  let L : unLieAlgPi n →L[ℝ] MatPi n :=
    ((piMulCLM n).isBoundedBilinearMap.deriv
      (piExp (-(0 : unLieAlgPi n).1), fderiv ℝ (piExp (n := n)) (0 : unLieAlgPi n).1 V.1)).comp
      ((-(unLieAlgPi.valCLM n)).prod
        ((fderiv ℝ (fun A : MatPi n ↦ fderiv ℝ (piExp (n := n)) A V.1) (0 : unLieAlgPi n).1).comp
          (unLieAlgPi.valCLM n)))
  have hmid := hbil.comp (0 : unLieAlgPi n) (h1.prodMk h2)
  have hcomp := ((projSkewPi n).hasFDerivAt (x := piMulCLM n (piExp (-(0 : unLieAlgPi n).1))
    (fderiv ℝ (piExp (n := n)) (0 : unLieAlgPi n).1 V.1))).comp (0 : unLieAlgPi n) hmid
  refine (by simpa only [Function.comp_def] using hcomp : HasFDerivAt
      (fun X : unLieAlgPi n ↦ projSkewPi n (piMulCLM n (piExp (-X.1)) (fderiv ℝ (piExp (n := n)) X.1 V.1)))
      ((projSkewPi n).comp L) 0).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro U
  have hinner : L U = (negHalfBracketRight V U).1 := by
    ext a b
    simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      IsBoundedBilinearMap.deriv_apply, piMulCLM, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, neg_apply, unLieAlgPi.valCLM_apply, unLieAlgPi.val_zero, neg_zero, fderiv_piExp_zero,
      ContinuousLinearMap.id_apply, fderiv_fderiv_piExp_apply_zero]
    have hpiExp0 : piExp (0 : MatPi n) = fun p q ↦ (1 : Matrix (Fin n) (Fin n) ℂ) p q := by
      ext p q; simp [piExp]
    rw [hpiExp0]
    simp only [negHalfBracketRight_apply, unLieAlgPi.val_smul, unBracketPi, piMul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Complex.real_smul]
    change (((1 : Matrix (Fin n) (Fin n) ℂ) *
      (((2 : ℝ)⁻¹) • (Matrix.of U.1 * Matrix.of V.1 + Matrix.of V.1 * Matrix.of U.1))) a b) +
      ((-(Matrix.of U.1) * Matrix.of V.1) a b) = _
    rw [one_mul, neg_mul]
    simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply, Complex.real_smul]
    push_cast
    ring
  simp only [ContinuousLinearMap.comp_apply, hinner, projSkewPi_coe]

/-- The spectrum of any complex `n × n` matrix is finite. -/
lemma finite_spectrum_matrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (spectrum ℂ A).Finite := by
  have hsub : spectrum ℂ A ⊆ (A.charpoly.roots.toFinset : Set ℂ) := by
    intro z hz
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly] at hz
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots A.charpoly_monic.ne_zero]
    exact hz
  exact (Finset.finite_toSet _).subset hsub

/-- Every unitary matrix `u` admits an angle `θ ∈ (0, 2π)` such that `‖e^{-iθ} u - 1‖ < 2`
in the L2 operator norm. -/
lemma exists_angle_norm_sub_one_lt_two {n : ℕ} (u : Matrix.unitaryGroup (Fin n) ℂ) :
    ∃ θ : ℝ, ‖Complex.exp (-(θ : ℂ) * Complex.I) • u.1 - 1‖ < 2 := by
  have hfin : (spectrum ℂ u.1).Finite := finite_spectrum_matrix u.1
  have hinf : (Set.Ioo (0 : ℝ) (2 * Real.pi)).Infinite :=
    Set.Ioo_infinite (by positivity)
  have hinj : Set.InjOn (fun θ : ℝ ↦ -Complex.exp ((θ : ℂ) * Complex.I))
      (Set.Ioo 0 (2 * Real.pi)) := by
    intro a ha b hb hab
    have hexp : Complex.exp ((a : ℂ) * Complex.I) = Complex.exp ((b : ℂ) * Complex.I) :=
      neg_inj.mp hab
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    obtain ⟨k, hk⟩ := hexp
    have hk' : (a : ℝ) = b + k * (2 * Real.pi) := by
      have him := congr_arg Complex.im hk
      simp at him
      linarith
    have hlt1 : -2 * Real.pi < (k : ℝ) * (2 * Real.pi) := by linarith [ha.1, hb.2]
    have hlt2 : (k : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith [ha.2, hb.1]
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hk_gt : (-1 : ℝ) < k := by nlinarith
    have hk_lt : (k : ℝ) < 1 := by nlinarith
    have hk0 : k = 0 := by
      have h1 : (-1 : ℤ) < k := by exact_mod_cast hk_gt
      have h2 : k < (1 : ℤ) := by exact_mod_cast hk_lt
      omega
    subst hk0
    simp at hk'
    exact hk'
  have hinf_img : ((fun θ : ℝ ↦ -Complex.exp ((θ : ℂ) * Complex.I)) ''
      Set.Ioo (0 : ℝ) (2 * Real.pi)).Infinite := hinf.image hinj
  obtain ⟨z, ⟨θ, _, rfl⟩, hz_not⟩ := (hinf_img.sdiff hfin).nonempty
  refine ⟨θ, ?_⟩
  let c : ℂ := Complex.exp (-(θ : ℂ) * Complex.I)
  have hc_norm : ‖c‖ = 1 := by
    have : -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [show c = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) from by simp [c, this]]
    exact Complex.norm_exp_ofReal_mul_I (-θ)
  have hc_star : star c * c = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hc_norm]; norm_num
  have hcu_mem : c • u.1 ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_smul, smul_mul_smul_comm, mul_comm c (star c),
      hc_star, one_smul, (Matrix.mem_unitaryGroup_iff).mp u.2]
  rw [Unitary.norm_sub_one_lt_two_iff hcu_mem]
  intro hmem
  apply hz_not
  rw [spectrum.mem_iff] at hmem ⊢
  intro hunit
  apply hmem
  have hmul_eq : (-1 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - c • u.1 =
      (c • (1 : Matrix (Fin n) (Fin n) ℂ)) *
        ((-Complex.exp ((θ : ℂ) * Complex.I)) • (1 : Matrix (Fin n) (Fin n) ℂ) - u.1) := by
    rw [smul_mul_assoc, one_mul, smul_sub, smul_smul]
    have hcexp : c * (-Complex.exp ((θ : ℂ) * Complex.I)) = -1 := by
      simp only [c, mul_neg, ← Complex.exp_add]
      have : -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by ring
      rw [this, Complex.exp_zero]
    rw [hcexp]
  change IsUnit (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) (-Complex.exp ((θ : ℂ) * Complex.I)) - u.1) at hunit
  change IsUnit (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) (-1) - c • u.1)
  simp only [Algebra.algebraMap_eq_smul_one] at hunit ⊢
  rw [hmul_eq]
  have hc_ne : c ≠ 0 := Complex.exp_ne_zero _
  have hc1 : IsUnit (c • (1 : Matrix (Fin n) (Fin n) ℂ)) :=
    ⟨⟨c • 1, c⁻¹ • 1, by rw [smul_mul_smul_comm, mul_inv_cancel₀ hc_ne, one_mul, one_smul],
      by rw [smul_mul_smul_comm, inv_mul_cancel₀ hc_ne, one_mul, one_smul]⟩, rfl⟩
  exact hc1.mul hunit

/-- Continuous log on the open set `V_θ = {u ∈ U(n) | ‖e^{-iθ} u - 1‖ < 2}` into `unLieAlgPi n`. -/
noncomputable def logOnChart {n : ℕ} (θ : ℝ) (u : Matrix.unitaryGroup (Fin n) ℂ) : unLieAlgPi n :=
  let c : ℂ := Complex.exp (-(θ : ℂ) * Complex.I)
  have hc_norm : ‖c‖ = 1 := by
    have : -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [show c = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) from by simp [c, this]]
    exact Complex.norm_exp_ofReal_mul_I (-θ)
  have hc_star : star c * c = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hc_norm]; norm_num
  have hcu_mem : c • u.1 ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_smul, smul_mul_smul_comm, mul_comm c (star c),
      hc_star, one_smul, (Matrix.mem_unitaryGroup_iff).mp u.2]
  let h : selfAdjoint (Matrix (Fin n) (Fin n) ℂ) := Unitary.argSelfAdjoint ⟨c • u.1, hcu_mem⟩
  ⟨matToPi n (((θ : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ) + Complex.I • h.1), by
    change (((θ : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ) + Complex.I • h.1)ᴴ =
      -(((θ : ℂ) * Complex.I) • 1 + Complex.I • h.1)
    rw [Matrix.conjTranspose_add]
    have h1 : (((θ : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ =
        -(((θ : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
      ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.one_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, eq_comm]
      split_ifs <;> simp
    have h2 : (Complex.I • h.1)ᴴ = -(Complex.I • h.1) := by
      have hh : h.1ᴴ = h.1 := h.2
      rw [Matrix.conjTranspose_smul, hh, Complex.star_def, Complex.conj_I, neg_smul]
    rw [h1, h2, neg_add]⟩

lemma exp_logOnChart {n : ℕ} (θ : ℝ) (u : Matrix.unitaryGroup (Fin n) ℂ)
    (hu : ‖Complex.exp (-(θ : ℂ) * Complex.I) • u.1 - 1‖ < 2) :
    NormedSpace.exp (Matrix.of (logOnChart θ u).1) = u.1 := by
  let _ : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  let c : ℂ := Complex.exp (-(θ : ℂ) * Complex.I)
  have hc_norm : ‖c‖ = 1 := by
    have : -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [show c = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) from by simp [c, this]]
    exact Complex.norm_exp_ofReal_mul_I (-θ)
  have hc_star : star c * c = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hc_norm]; norm_num
  have hcu_mem : c • u.1 ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_smul, smul_mul_smul_comm, mul_comm c (star c),
      hc_star, one_smul, (Matrix.mem_unitaryGroup_iff).mp u.2]
  let cu : Matrix.unitaryGroup (Fin n) ℂ := ⟨c • u.1, hcu_mem⟩
  let h : selfAdjoint (Matrix (Fin n) (Fin n) ℂ) := Unitary.argSelfAdjoint cu
  have hcomm : Commute (((θ : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ)) (Complex.I • h.1) := by
    simp [Commute, SemiconjBy, smul_smul, mul_comm]
  change NormedSpace.exp (((θ : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ) + Complex.I • h.1) = u.1
  rw [NormedSpace.exp_add_of_commute hcomm]
  have hexp1 : NormedSpace.exp (((θ : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ)) =
      Complex.exp ((θ : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one, Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.map_exp (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ))
      (continuous_algebraMap _ _) ((θ : ℂ) * Complex.I)).symm
  have hexp2 : NormedSpace.exp (Complex.I • h.1) = c • u.1 := by
    have heq := congr_arg Subtype.val (expUnitary_argSelfAdjoint (u := cu) hu)
    simpa [selfAdjoint.expUnitary, cu, h] using heq
  rw [hexp1, hexp2, smul_mul_smul_comm, one_mul]
  have hprod : Complex.exp ((θ : ℂ) * Complex.I) * c = 1 := by
    simp only [c, ← Complex.exp_add]
    have : (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 := by ring
    rw [this, Complex.exp_zero]
  rw [hprod, one_smul]

lemma norm_logOnChart_le {n : ℕ} (θ : ℝ) (u : Matrix.unitaryGroup (Fin n) ℂ) :
    ‖(logOnChart θ u).1‖ ≤ ‖(matToPi n : Matrix (Fin n) (Fin n) ℂ →L[ℂ] MatPi n)‖ * (|θ| + Real.pi) := by
  let c : ℂ := Complex.exp (-(θ : ℂ) * Complex.I)
  have hc_norm : ‖c‖ = 1 := by
    have : -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [show c = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) from by simp [c, this]]
    exact Complex.norm_exp_ofReal_mul_I (-θ)
  have hc_star : star c * c = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hc_norm]; norm_num
  have hcu_mem : c • u.1 ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_smul, smul_mul_smul_comm, mul_comm c (star c),
      hc_star, one_smul, (Matrix.mem_unitaryGroup_iff).mp u.2]
  let h : selfAdjoint (Matrix (Fin n) (Fin n) ℂ) := Unitary.argSelfAdjoint ⟨c • u.1, hcu_mem⟩
  have hM_le : ‖((θ : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ) + Complex.I • h.1‖ ≤ |θ| + Real.pi := by
    have hnorm1 : ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ ≤ 1 := norm_one_matrix_le n
    have hh_le : ‖h.1‖ ≤ Real.pi := Unitary.norm_argSelfAdjoint_le_pi ⟨c • u.1, hcu_mem⟩
    calc ‖((θ : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ) + Complex.I • h.1‖
        ≤ ‖((θ : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ)‖ + ‖Complex.I • h.1‖ :=
          norm_add_le _ _
      _ = ‖(θ : ℂ) * Complex.I‖ * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ + ‖Complex.I‖ * ‖h.1‖ := by
          rw [norm_smul, norm_smul]
      _ ≤ |θ| * 1 + 1 * Real.pi := by
          rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
          gcongr
      _ = |θ| + Real.pi := by ring
  calc ‖(logOnChart θ u).1‖
      ≤ ‖(matToPi n : Matrix (Fin n) (Fin n) ℂ →L[ℂ] MatPi n)‖ *
          ‖((θ : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ) + Complex.I • h.1‖ :=
        (matToPi n : Matrix (Fin n) (Fin n) ℂ →L[ℂ] MatPi n).le_opNorm _
    _ ≤ ‖(matToPi n : Matrix (Fin n) (Fin n) ℂ →L[ℂ] MatPi n)‖ * (|θ| + Real.pi) :=
        mul_le_mul_of_nonneg_left hM_le (norm_nonneg _)

lemma continuousOn_logOnChart {n : ℕ} (θ : ℝ) :
    ContinuousOn (logOnChart (n := n) θ)
      {u : Matrix.unitaryGroup (Fin n) ℂ | ‖Complex.exp (-(θ : ℂ) * Complex.I) • u.1 - 1‖ < 2} := by
  let c : ℂ := Complex.exp (-(θ : ℂ) * Complex.I)
  have hc_norm : ‖c‖ = 1 := by
    have : -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [show c = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) from by simp [c, this]]
    exact Complex.norm_exp_ofReal_mul_I (-θ)
  have hc_star : star c * c = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hc_norm]; norm_num
  let mulC : Matrix.unitaryGroup (Fin n) ℂ → Matrix.unitaryGroup (Fin n) ℂ := fun u ↦
    ⟨c • u.1, by
      rw [Matrix.mem_unitaryGroup_iff, star_smul, smul_mul_smul_comm, mul_comm c (star c),
        hc_star, one_smul, (Matrix.mem_unitaryGroup_iff).mp u.2]⟩
  have hmulC_cont : Continuous mulC := by
    apply Continuous.subtype_mk
    have hvalU : Continuous (Subtype.val : Matrix.unitaryGroup (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) :=
      continuous_subtype_val
    exact hvalU.const_smul c
  let S : Set (Matrix.unitaryGroup (Fin n) ℂ) := {u | ‖c • u.1 - 1‖ < 2}
  have hmaps : Set.MapsTo mulC S (Metric.ball (1 : Matrix.unitaryGroup (Fin n) ℂ) 2) := by
    intro u hu
    simpa [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, mulC, S] using hu
  have harg : ContinuousOn (fun u ↦ (Unitary.argSelfAdjoint (mulC u)).1) S := by
    have h1 : ContinuousOn (Unitary.argSelfAdjoint (A := Matrix (Fin n) (Fin n) ℂ))
        (Metric.ball 1 2) := Unitary.continuousOn_argSelfAdjoint
    have hval : Continuous (Subtype.val : selfAdjoint (Matrix (Fin n) (Fin n) ℂ) → Matrix (Fin n) (Fin n) ℂ) :=
      continuous_subtype_val
    exact hval.comp_continuousOn (h1.comp hmulC_cont.continuousOn hmaps)
  have hmat : ContinuousOn (fun u ↦ ((θ : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ) +
      Complex.I • (Unitary.argSelfAdjoint (mulC u)).1) S :=
    continuousOn_const.add (harg.const_smul Complex.I)
  have hpi : ContinuousOn (fun u ↦ (logOnChart (n := n) θ u).1) S :=
    (matToPi n).continuous.comp_continuousOn hmat
  have heq : logOnChart (n := n) θ = fun u ↦ projSkewPi n (logOnChart θ u).1 :=
    funext fun u ↦ (projSkewPi_coe _).symm
  rw [heq]
  exact (projSkewPi n).continuous.comp_continuousOn hpi

/-- `U(n)` is path-connected (hence connected). -/
lemma pathConnectedSpace_unitaryGroup (n : ℕ) :
    PathConnectedSpace (Matrix.unitaryGroup (Fin n) ℂ) := by
  refine PathConnectedSpace.mk ⟨1⟩ fun u v ↦ ?_
  suffices h1 : ∀ w : Matrix.unitaryGroup (Fin n) ℂ, Joined (1 : Matrix.unitaryGroup (Fin n) ℂ) w by
    exact (h1 u).symm.trans (h1 v)
  intro w
  obtain ⟨θ, hθ⟩ := exists_angle_norm_sub_one_lt_two w
  let A : unLieAlgPi n := logOnChart θ w
  refine ⟨{
    toFun := fun t ↦ ⟨NormedSpace.exp (Matrix.of (((t : ℝ) • A).1)),
      exp_mem_unitaryGroup_of_mem_unLieAlgPi ((t : ℝ) • A)⟩
    continuous_toFun := by
      apply Continuous.subtype_mk
      have h1 : Continuous (fun t : unitInterval ↦ (matToPi n).symm (piExp ((t : ℝ) • A.1))) :=
        (matToPi n).symm.continuous.comp
          ((contDiff_piExp n).continuous.comp (continuous_subtype_val.smul continuous_const))
      exact h1
    source' := by apply Subtype.ext; simp
    target' := by apply Subtype.ext; simpa [A] using exp_logOnChart θ w hθ }⟩

lemma isCompact_closedBall_unLieAlgPi (n : ℕ) (R : ℝ) :
    IsCompact (Metric.closedBall (0 : unLieAlgPi n) R) := by
  exact isCompact_closedBall (0 : unLieAlgPi n) R

/-- Finite open cover of `U(n)` with continuous, compact-image logarithms in `unLieAlgPi n`. -/
theorem exists_finite_log_cover (n : ℕ) :
    ∃ (N : ℕ) (V : Fin N → Set (Matrix.unitaryGroup (Fin n) ℂ))
      (A : Fin N → Matrix.unitaryGroup (Fin n) ℂ → unLieAlgPi n) (K : Set (unLieAlgPi n)),
      IsCompact K ∧
      (∀ k, IsOpen (V k)) ∧
      (⋃ k, V k) = Set.univ ∧
      (∀ k, ContinuousOn (A k) (V k)) ∧
      (∀ k u, u ∈ V k → A k u ∈ K) ∧
      (∀ k u, u ∈ V k → NormedSpace.exp (Matrix.of (A k u).1) = u.1) := by
  let U : ℝ → Set (Matrix.unitaryGroup (Fin n) ℂ) := fun θ ↦
    {u | ‖Complex.exp (-(θ : ℂ) * Complex.I) • u.1 - 1‖ < 2}
  have hU_open : ∀ θ : ℝ, IsOpen (U θ) := fun θ ↦ by
    have hvalU : Continuous (Subtype.val : Matrix.unitaryGroup (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) :=
      continuous_subtype_val
    have hcont : Continuous (fun u : Matrix.unitaryGroup (Fin n) ℂ ↦
        ‖Complex.exp (-(θ : ℂ) * Complex.I) • u.1 - 1‖) :=
      ((hvalU.const_smul (Complex.exp (-(θ : ℂ) * Complex.I))).sub continuous_const).norm
    exact isOpen_lt hcont continuous_const
  have hcover : (Set.univ : Set (Matrix.unitaryGroup (Fin n) ℂ)) ⊆ ⋃ θ : ℝ, U θ := by
    intro u _
    obtain ⟨θ, hθ⟩ := exists_angle_norm_sub_one_lt_two u
    exact Set.mem_iUnion.mpr ⟨θ, hθ⟩
  have : CompactSpace (Matrix.unitaryGroup (Fin n) ℂ) := compactSpace_unitaryGroup n
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU_open hcover
  obtain ⟨N, θs, hθs_cov⟩ : ∃ (N : ℕ) (θs : Fin N → ℝ),
      ∀ u : Matrix.unitaryGroup (Fin n) ℂ, ∃ k : Fin N, u ∈ U (θs k) := by
    let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
    refine ⟨s.card, fun k ↦ (e k).1, fun u ↦ ?_⟩
    have hmem := hs (Set.mem_univ u)
    simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨θ, hθs, hθu⟩ := hmem
    exact ⟨e.symm ⟨θ, hθs⟩, by simpa using hθu⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ (k : Fin N) (u : Matrix.unitaryGroup (Fin n) ℂ),
      ‖(logOnChart (θs k) u).1‖ ≤ R := by
    let C : ℝ := ‖(matToPi n : Matrix (Fin n) (Fin n) ℂ →L[ℂ] MatPi n)‖
    refine ⟨∑ k : Fin N, C * (|θs k| + Real.pi), fun k u ↦ ?_⟩
    have hle := norm_logOnChart_le (θs k) u
    have hterm : C * (|θs k| + Real.pi) ≤ ∑ j : Fin N, C * (|θs j| + Real.pi) :=
      Finset.single_le_sum
        (fun j _ ↦ mul_nonneg (norm_nonneg _) (add_nonneg (abs_nonneg _) Real.pi_pos.le))
        (Finset.mem_univ k)
    exact hle.trans hterm
  refine ⟨N, fun k ↦ U (θs k), fun k ↦ logOnChart (θs k),
    Metric.closedBall (0 : unLieAlgPi n) R, isCompact_closedBall_unLieAlgPi n R, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; exact hU_open (θs k)
  · ext u
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact hθs_cov u
  · intro k; exact continuousOn_logOnChart (θs k)
  · intro k u _
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hR k u
  · intro k u hu; exact exp_logOnChart (θs k) u hu

/-- Linear equivalence between `unLieAlgPi n` and `unLieAlg n`. -/
noncomputable def unLieAlgPiEquiv (n : ℕ) : unLieAlgPi n ≃ₗ[ℝ] unLieAlg n where
  toFun := fun A ↦ ⟨Matrix.of A.1, A.2⟩
  invFun := fun A ↦ ⟨fun i j ↦ A.1 i j, A.2⟩
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl
  map_add' := fun _ _ ↦ rfl
  map_smul' := fun _ _ ↦ rfl

lemma unLieAlgPiEquiv_bracket {n : ℕ} (X Y : unLieAlgPi n) :
    unLieAlgPiEquiv n (unBracketPi X Y) =
      unBracket (unLieAlgPiEquiv n X) (unLieAlgPiEquiv n Y) := by
  apply Subtype.ext; ext i j; rfl

lemma unLieAlgPiEquiv_symm_bracket {n : ℕ} (A B : unLieAlg n) :
    (unLieAlgPiEquiv n).symm (unBracket A B) =
      unBracketPi ((unLieAlgPiEquiv n).symm A) ((unLieAlgPiEquiv n).symm B) := by
  apply unLieAlgPi.ext; ext i j; rfl

noncomputable def b_pi (n : ℕ) (p : Fin n × Fin n) : unLieAlgPi n :=
  (unLieAlgPiEquiv n).symm (unBasisVec p)

noncomputable def inner_pi {n : ℕ} (X Y : unLieAlgPi n) : ℝ :=
  unInner (unLieAlgPiEquiv n X) (unLieAlgPiEquiv n Y)

lemma hspan_pi {n : ℕ} (X : unLieAlgPi n) :
    X = ∑ p : Fin n × Fin n, inner_pi (b_pi n p) X • b_pi n p := by
  apply (unLieAlgPiEquiv n).injective
  rw [map_sum]
  have hterm : ∀ p : Fin n × Fin n,
      unLieAlgPiEquiv n (inner_pi (b_pi n p) X • b_pi n p) =
        unInner (unBasisVec p) (unLieAlgPiEquiv n X) • unBasisVec p := fun p ↦ by
    rw [map_smul]
    simp only [inner_pi, b_pi, LinearEquiv.apply_symm_apply]
  simp_rw [hterm]
  exact (sum_unInner_smul_unBasisVec (unLieAlgPiEquiv n X)).symm

lemma hbr_left_pi {n : ℕ} (p q : Fin n × Fin n) :
    inner_pi (b_pi n p) (unBracketPi (b_pi n p) (b_pi n q)) = 0 := by
  simp only [inner_pi, unLieAlgPiEquiv_bracket, b_pi, LinearEquiv.apply_symm_apply]
  rw [unInner_comm]
  exact unInner_bracket_self_left (unBasisVec p) (unBasisVec q)

lemma hbr_right_pi {n : ℕ} (p q : Fin n × Fin n) :
    inner_pi (b_pi n q) (unBracketPi (b_pi n p) (b_pi n q)) = 0 := by
  simp only [inner_pi, unLieAlgPiEquiv_bracket, b_pi, LinearEquiv.apply_symm_apply]
  rw [unInner_comm]
  exact unInner_bracket_self_right (unBasisVec p) (unBasisVec q)

lemma finrank_unLieAlgPi (n : ℕ) : Module.finrank ℝ (unLieAlgPi n) = n * n :=
  (unLieAlgPiEquiv n).finrank_eq.trans (finrank_unLieAlg n)

lemma exists_coboundary_of_cocycle_pi {n : ℕ} (hn : 1 ≤ n)
    (c : unLieAlgPi n [⋀^Fin 2]→L[ℝ] ℝ)
    (hc : ∀ X Y Z : unLieAlgPi n,
      c ![unBracketPi X Y, Z] + c ![unBracketPi Y Z, X] + c ![unBracketPi Z X, Y] = 0) :
    ∃ lam : unLieAlgPi n →L[ℝ] ℝ, ∀ X Y : unLieAlgPi n, c ![X, Y] = lam (unBracketPi X Y) := by
  have : FiniteDimensional ℝ (unLieAlg n) := Module.Finite.of_basis (unBasis n)
  let e : unLieAlgPi n ≃L[ℝ] unLieAlg n := (unLieAlgPiEquiv n).toContinuousLinearEquiv
  let c' : unLieAlg n [⋀^Fin 2]→L[ℝ] ℝ := c.compContinuousLinearMap e.symm.toContinuousLinearMap
  have hc' : ∀ A B C : unLieAlg n,
      c' ![unBracket A B, C] + c' ![unBracket B C, A] + c' ![unBracket C A, B] = 0 := by
    intro A B C
    have hev : ∀ U V : unLieAlg n, c' ![U, V] = c ![e.symm U, e.symm V] := fun U V ↦ by
      change c (fun i ↦ e.symm (![U, V] i)) = c ![e.symm U, e.symm V]
      congr 1; ext k; fin_cases k <;> rfl
    rw [hev, hev, hev]
    have hbr : ∀ U V : unLieAlg n, e.symm (unBracket U V) = unBracketPi (e.symm U) (e.symm V) :=
      unLieAlgPiEquiv_symm_bracket
    rw [hbr, hbr, hbr]
    exact hc (e.symm A) (e.symm B) (e.symm C)
  obtain ⟨lam', hlam'⟩ := exists_coboundary_of_cocycle hn c' hc'
  refine ⟨lam'.comp e.toContinuousLinearMap, fun X Y ↦ ?_⟩
  have h1 := hlam' (e X) (e Y)
  have hev : c' ![e X, e Y] = c ![X, Y] := by
    change c (fun i ↦ e.symm (![e X, e Y] i)) = c ![X, Y]
    congr 1; ext k; fin_cases k <;> simp
  rw [hev] at h1
  rw [h1]
  change lam' (unBracket (unLieAlgPiEquiv n X) (unLieAlgPiEquiv n Y)) =
    lam' (unLieAlgPiEquiv n (unBracketPi X Y))
  rw [unLieAlgPiEquiv_bracket]


namespace Transfer

section SmoothHelpers

/-- `matToPi n` is `C^∞` over `ℝ` between manifolds. -/
lemma contMDiff_matToPi (n : ℕ) :
    ContMDiff 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) 𝓘(ℝ, MatPi n) ∞ (matToPi n) := by
  rw [contMDiff_iff_contDiff]
  exact ((matToPi n).contDiff (n := ∞)).restrict_scalars ℝ

/-- `(matToPi n).symm` is `C^∞` over `ℝ` between manifolds. -/
lemma contMDiff_matToPi_symm (n : ℕ) :
    ContMDiff 𝓘(ℝ, MatPi n) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞ (matToPi n).symm := by
  rw [contMDiff_iff_contDiff]
  exact ((matToPi n).symm.contDiff (n := ∞)).restrict_scalars ℝ

/-- Any immersion `f : M → N` has injective differential `mfderiv f x` at every point `x`. -/
lemma injective_mfderiv_of_isImmersion {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    {f : M → N} (hf : Manifold.IsImmersion 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f) (x : M) :
    Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x) := by
  obtain ⟨G, _, _, h0⟩ := hf.isImmersionAt x
  let φ := h0.domChart
  let ψ := h0.codChart
  have hxφ : x ∈ φ.source := h0.mem_domChart_source
  have hfxψ : f x ∈ ψ.source := h0.mem_codChart_source
  have hφ_mem : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp) h0.domChart_mem_maximalAtlas
  have hψ_mem : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, F) 1 N :=
    IsManifold.maximalAtlas_subset_of_le (by simp) h0.codChart_mem_maximalAtlas
  have hφ_symm_mdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (φ x) :=
    mdifferentiableAt_symm_of_mem_maximalAtlas hφ_mem (φ.map_source hxφ)
  have hψ_mdiff : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) ψ (f x) :=
    mdifferentiableAt_of_mem_maximalAtlas hψ_mem hfxψ
  have hf_mdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f x :=
    (hf.contMDiff x).mdifferentiableAt (by simp)
  -- In charts near `x`, `ψ ∘ f` equals `(h0.equiv ∘ (·, 0)) ∘ φ`.
  have hev : (ψ ∘ f) =ᶠ[𝓝 x] (h0.equiv ∘ fun u : E ↦ (u, 0)) ∘ φ := by
    filter_upwards [φ.open_source.mem_nhds hxφ] with z hz
    have h1 := h0.writtenInCharts (by simpa using φ.map_source hz)
    simpa [Function.comp_def, φ, ψ, h0.domChart.left_inv hz] using h1
  have hmf_eq : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (ψ ∘ f) x =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) ((h0.equiv ∘ fun u : E ↦ (u, 0)) ∘ φ) x :=
    hev.mfderiv_eq
  have hcomp_left : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (ψ ∘ f) x =
      (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) ψ (f x)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x) :=
    mfderiv_comp x hψ_mdiff hf_mdiff
  have hφ_mdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ x :=
    mdifferentiableAt_of_mem_maximalAtlas hφ_mem hxφ
  let hlin_clm : E →L[ℝ] F := h0.equiv.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ E G)
  have hcomp_right : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) ((h0.equiv ∘ fun u : E ↦ (u, 0)) ∘ φ) x =
      hlin_clm.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x) := by
    have hlin_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) (h0.equiv ∘ fun u : E ↦ (u, 0)) (φ x) :=
      mdifferentiableAt_iff_differentiableAt.mpr hlin_clm.differentiableAt
    rw [mfderiv_comp x hlin_md hφ_mdiff, mfderiv_eq_fderiv]
    congr 1
    exact hlin_clm.hasFDerivAt.fderiv
  have hφ_inj : Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x) := by
    have hφ_inv : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (φ x)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x) =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x) := by
      rw [← mfderiv_comp x hφ_symm_mdiff hφ_mdiff]
      have hev_id : (φ.symm ∘ φ) =ᶠ[𝓝 x] id := by
        filter_upwards [φ.open_source.mem_nhds hxφ] with y hy
        exact φ.left_inv hy
      rw [hev_id.mfderiv_eq, mfderiv_id]
    intro v w hvw
    have hv : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (φ x)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x v) = v :=
      congr_arg (fun L ↦ L v) hφ_inv
    have hw : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (φ x)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x w) = w :=
      congr_arg (fun L ↦ L w) hφ_inv
    rw [← hv, ← hw, hvw]
  have hinj_lin : Function.Injective hlin_clm :=
    h0.equiv.injective.comp (fun u₁ u₂ h ↦ congr_arg Prod.fst h)
  intro v w hvw
  have h1 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (ψ ∘ f) x v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (ψ ∘ f) x w := by
    rw [hcomp_left]; simp [hvw]
  rw [hmf_eq, hcomp_right] at h1
  exact hφ_inj (hinj_lin h1)

/-- Pointwise version: on a complex manifold `M`, applying multiplication by `Complex.I` in
coordinate tangent spaces preserves `C^∞` smoothness of vector fields at a point `y₀`. -/
lemma contMDiffAt_almostComplex_vf {m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin m → ℂ) M] [IsManifold 𝓘(ℂ, Fin m → ℂ) ∞ M]
    [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ M]
    {N : Type*} [TopologicalSpace N] {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    [ChartedSpace EN N] [IsManifold 𝓘(ℝ, EN) ∞ N]
    {b : N → M} {V : ∀ y : N, TangentSpace 𝓘(ℝ, Fin m → ℂ) (b y)} {y₀ : N}
    (hV₀ : ContMDiffAt 𝓘(ℝ, EN) 𝓘(ℝ, Fin m → ℂ).tangent ∞
      (fun y ↦ Bundle.TotalSpace.mk' (Fin m → ℂ) (b y) (V y)) y₀) :
    ContMDiffAt 𝓘(ℝ, EN) 𝓘(ℝ, Fin m → ℂ).tangent ∞
      (fun y ↦ Bundle.TotalSpace.mk' (Fin m → ℂ) (b y)
        (coordToTangent (b y) (Complex.I • (coordToTangent (b y)).symm (V y)))) y₀ := by
  rw [Bundle.contMDiffAt_totalSpace] at hV₀ ⊢
  refine ⟨hV₀.1, ?_⟩
  let mulICLM : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ Complex.I • v
        map_add' := fun u v ↦ smul_add Complex.I u v
        map_smul' := fun (r : ℝ) v ↦ by
          ext k; simp [Complex.real_smul]; ring }
  have hmulI : ContMDiffAt 𝓘(ℝ, EN) 𝓘(ℝ, Fin m → ℂ) ∞
      (fun y ↦ mulICLM ((trivializationAt (Fin m → ℂ) (TangentSpace 𝓘(ℝ, Fin m → ℂ)) (b y₀)
        (Bundle.TotalSpace.mk' (Fin m → ℂ) (b y) (V y))).2)) y₀ :=
    (contMDiff_iff_contDiff.mpr mulICLM.contDiff).contMDiffAt.comp y₀ hV₀.2
  refine hmulI.congr_of_eventuallyEq ?_
  have hopen : (chartAt (Fin m → ℂ) (b y₀)).source ∈ 𝓝 (b y₀) :=
    (chartAt (Fin m → ℂ) (b y₀)).open_source.mem_nhds (mem_chart_source _ _)
  filter_upwards [hV₀.1.continuousAt hopen] with y hy
  simp only [TangentBundle.trivializationAt_apply, mulICLM, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
  have hmem : chartAt (Fin m → ℂ) (b y) (b y) ∈
      ((chartAt (Fin m → ℂ) (b y)).symm.trans (chartAt (Fin m → ℂ) (b y₀))).source :=
    ⟨(chartAt (Fin m → ℂ) (b y)).map_source (mem_chart_source _ _), by
      simpa [(chartAt (Fin m → ℂ) (b y)).left_inv (mem_chart_source _ _)] using hy⟩
  have hcompat := IsManifold.compatible_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, Fin m → ℂ)) (n := ∞) (b y))
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, Fin m → ℂ)) (n := ∞) (b y₀))
  have hcdC : ContDiffOn ℂ ∞
      (chartAt (Fin m → ℂ) (b y₀) ∘ (chartAt (Fin m → ℂ) (b y)).symm)
      ((chartAt (Fin m → ℂ) (b y)).symm.trans (chartAt (Fin m → ℂ) (b y₀))).source := by
    simpa [contDiffPregroupoid, modelWithCornersSelf_coe, Set.range_id] using hcompat.1
  have hdC : DifferentiableAt ℂ
      (chartAt (Fin m → ℂ) (b y₀) ∘ (chartAt (Fin m → ℂ) (b y)).symm)
      (chartAt (Fin m → ℂ) (b y) (b y)) :=
    ((hcdC _ hmem).contDiffAt
      (((chartAt (Fin m → ℂ) (b y)).symm.trans (chartAt (Fin m → ℂ) (b y₀))).open_source.mem_nhds hmem)).differentiableAt (by simp)
  have hfd_eq : fderiv ℝ ((chartAt (Fin m → ℂ) (b y₀)).extend 𝓘(ℝ, Fin m → ℂ) ∘
      ((chartAt (Fin m → ℂ) (b y)).extend 𝓘(ℝ, Fin m → ℂ)).symm)
      ((chartAt (Fin m → ℂ) (b y)).extend 𝓘(ℝ, Fin m → ℂ) (b y)) =
      (fderiv ℂ (chartAt (Fin m → ℂ) (b y₀) ∘ (chartAt (Fin m → ℂ) (b y)).symm)
        (chartAt (Fin m → ℂ) (b y) (b y))).restrictScalars ℝ :=
    (hdC.hasFDerivAt.restrictScalars ℝ).fderiv
  rw [hfd_eq]
  change (fderiv ℂ (chartAt (Fin m → ℂ) (b y₀) ∘ (chartAt (Fin m → ℂ) (b y)).symm)
      (chartAt (Fin m → ℂ) (b y) (b y))) (Complex.I • (coordToTangent (b y)).symm (V y)) =
    Complex.I • (fderiv ℂ (chartAt (Fin m → ℂ) (b y₀) ∘ (chartAt (Fin m → ℂ) (b y)).symm)
      (chartAt (Fin m → ℂ) (b y) (b y))) ((coordToTangent (b y)).symm (V y))
  exact map_smul _ Complex.I _

/-- Global version of `contMDiffAt_almostComplex_vf`. -/
lemma contMDiff_almostComplex_vf {m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin m → ℂ) M] [IsManifold 𝓘(ℂ, Fin m → ℂ) ∞ M]
    [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ M]
    {N : Type*} [TopologicalSpace N] {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    [ChartedSpace EN N] [IsManifold 𝓘(ℝ, EN) ∞ N]
    {b : N → M} {V : ∀ y : N, TangentSpace 𝓘(ℝ, Fin m → ℂ) (b y)}
    (hV : ContMDiff 𝓘(ℝ, EN) 𝓘(ℝ, Fin m → ℂ).tangent ∞
      (fun y ↦ Bundle.TotalSpace.mk' (Fin m → ℂ) (b y) (V y))) :
    ContMDiff 𝓘(ℝ, EN) 𝓘(ℝ, Fin m → ℂ).tangent ∞
      (fun y ↦ Bundle.TotalSpace.mk' (Fin m → ℂ) (b y)
        (coordToTangent (b y) (Complex.I • (coordToTangent (b y)).symm (V y)))) :=
  fun y₀ ↦ contMDiffAt_almostComplex_vf (hV y₀)

/-- Standard real basis vector of `Fin m → ℂ`. -/
def stdCmplxVec {m : ℕ} (a : Fin m × Bool) : Fin m → ℂ :=
  Pi.single a.1 (if a.2 then Complex.I else 1)

/-- Standard real coordinate functional of `Fin m → ℂ`. -/
noncomputable def stdCmplxCoord {m : ℕ} (a : Fin m × Bool) : (Fin m → ℂ) →L[ℝ] ℝ :=
  (if a.2 then Complex.imCLM else Complex.reCLM).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℂ) a.1)

lemma sum_stdCmplx_eq {m : ℕ} (v : Fin m → ℂ) :
    ∑ a : Fin m × Bool, stdCmplxCoord a v • stdCmplxVec a = v := by
  ext k
  simp only [Finset.sum_apply, Pi.smul_apply, stdCmplxVec, stdCmplxCoord,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true,
    Complex.reCLM_apply, Complex.imCLM_apply, Pi.single_apply, smul_ite, smul_zero,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, Complex.real_smul, mul_one]
  rw [add_comm]
  exact Complex.re_add_im (v k)

/-- Elementary basis 2-form on `Fin m → ℂ`. -/
noncomputable def stdCmplxPairForm {m : ℕ} (a b : Fin m × Bool) : (Fin m → ℂ) [⋀^Fin 2]→L[ℝ] ℝ :=
  AlternatingMap.mkContinuous
    { toFun := fun v ↦ (2 : ℝ)⁻¹ * (stdCmplxCoord a (v 0) * stdCmplxCoord b (v 1) -
        stdCmplxCoord a (v 1) * stdCmplxCoord b (v 0))
      map_update_add' := fun v i x y ↦ by
        fin_cases i <;> simp [map_add] <;> ring
      map_update_smul' := fun v i c x ↦ by
        fin_cases i <;> simp [map_smul] <;> ring
      map_eq_zero_of_eq' := fun v i j hv hij ↦ by
        have h01 : v 0 = v 1 := by fin_cases i <;> fin_cases j <;> simp_all
        rw [h01]; ring }
    (‖stdCmplxCoord a‖ * ‖stdCmplxCoord b‖)
    (fun v ↦ by
      have ha0 := (stdCmplxCoord a).le_opNorm (v 0)
      have hb1 := (stdCmplxCoord b).le_opNorm (v 1)
      have ha1 := (stdCmplxCoord a).le_opNorm (v 1)
      have hb0 := (stdCmplxCoord b).le_opNorm (v 0)
      have h1 : |stdCmplxCoord a (v 0) * stdCmplxCoord b (v 1)| ≤
          ‖stdCmplxCoord a‖ * ‖stdCmplxCoord b‖ * (‖v 0‖ * ‖v 1‖) := by
        rw [abs_mul]
        calc |stdCmplxCoord a (v 0)| * |stdCmplxCoord b (v 1)|
            ≤ (‖stdCmplxCoord a‖ * ‖v 0‖) * (‖stdCmplxCoord b‖ * ‖v 1‖) :=
              mul_le_mul ha0 hb1 (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = ‖stdCmplxCoord a‖ * ‖stdCmplxCoord b‖ * (‖v 0‖ * ‖v 1‖) := by ring
      have h2 : |stdCmplxCoord a (v 1) * stdCmplxCoord b (v 0)| ≤
          ‖stdCmplxCoord a‖ * ‖stdCmplxCoord b‖ * (‖v 0‖ * ‖v 1‖) := by
        rw [abs_mul]
        calc |stdCmplxCoord a (v 1)| * |stdCmplxCoord b (v 0)|
            ≤ (‖stdCmplxCoord a‖ * ‖v 1‖) * (‖stdCmplxCoord b‖ * ‖v 0‖) :=
              mul_le_mul ha1 hb0 (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = ‖stdCmplxCoord a‖ * ‖stdCmplxCoord b‖ * (‖v 0‖ * ‖v 1‖) := by ring
      rw [Real.norm_eq_abs]
      change |(2 : ℝ)⁻¹ * (stdCmplxCoord a (v 0) * stdCmplxCoord b (v 1) -
          stdCmplxCoord a (v 1) * stdCmplxCoord b (v 0))| ≤ _
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹),
        Fin.prod_univ_two]
      have htri := abs_sub (stdCmplxCoord a (v 0) * stdCmplxCoord b (v 1))
        (stdCmplxCoord a (v 1) * stdCmplxCoord b (v 0))
      linarith)

lemma stdCmplxPairForm_apply {m : ℕ} (a b : Fin m × Bool) (v : Fin 2 → Fin m → ℂ) :
    stdCmplxPairForm a b v = (2 : ℝ)⁻¹ * (stdCmplxCoord a (v 0) * stdCmplxCoord b (v 1) -
      stdCmplxCoord a (v 1) * stdCmplxCoord b (v 0)) := rfl

lemma eq_sum_stdCmplxPairForm {m : ℕ} (α : (Fin m → ℂ) [⋀^Fin 2]→L[ℝ] ℝ) :
    α = ∑ a : Fin m × Bool, ∑ b : Fin m × Bool,
      (α ![stdCmplxVec a, stdCmplxVec b]) • stdCmplxPairForm a b := by
  ext v
  have hv0 : v 0 = ∑ a : Fin m × Bool, stdCmplxCoord a (v 0) • stdCmplxVec a :=
    (sum_stdCmplx_eq (v 0)).symm
  have hv1 : v 1 = ∑ b : Fin m × Bool, stdCmplxCoord b (v 1) • stdCmplxVec b :=
    (sum_stdCmplx_eq (v 1)).symm
  have hbil : ∀ u w : Fin m → ℂ,
      α ![u, w] = ∑ a : Fin m × Bool, ∑ b : Fin m × Bool,
        stdCmplxCoord a u * stdCmplxCoord b w * α ![stdCmplxVec a, stdCmplxVec b] := by
    intro u w
    have h1 : α ![u, w] = ∑ a : Fin m × Bool, stdCmplxCoord a u * α ![stdCmplxVec a, w] := by
      conv_lhs => rw [← sum_stdCmplx_eq u]
      have hupd : ![∑ a : Fin m × Bool, stdCmplxCoord a u • stdCmplxVec a, w] =
          Function.update ![0, w] 0 (∑ a : Fin m × Bool, stdCmplxCoord a u • stdCmplxVec a) := by
        ext k; fin_cases k <;> rfl
      rw [hupd]
      change α.toMultilinearMap (Function.update ![0, w] 0
        (∑ a : Fin m × Bool, stdCmplxCoord a u • stdCmplxVec a)) = _
      rw [α.toMultilinearMap.map_update_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      change α (Function.update ![0, w] 0 (stdCmplxCoord a u • stdCmplxVec a)) = _
      rw [α.map_update_smul, smul_eq_mul]
      congr 2; ext k; fin_cases k <;> rfl
    rw [h1]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have h2 : α ![stdCmplxVec a, w] =
        ∑ b : Fin m × Bool, stdCmplxCoord b w * α ![stdCmplxVec a, stdCmplxVec b] := by
      conv_lhs => rw [← sum_stdCmplx_eq w]
      have hupd : ![stdCmplxVec a, ∑ b : Fin m × Bool, stdCmplxCoord b w • stdCmplxVec b] =
          Function.update ![stdCmplxVec a, 0] 1 (∑ b : Fin m × Bool, stdCmplxCoord b w • stdCmplxVec b) := by
        ext k; fin_cases k <;> rfl
      rw [hupd]
      change α.toMultilinearMap (Function.update ![stdCmplxVec a, 0] 1
        (∑ b : Fin m × Bool, stdCmplxCoord b w • stdCmplxVec b)) = _
      rw [α.toMultilinearMap.map_update_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      change α (Function.update ![stdCmplxVec a, 0] 1 (stdCmplxCoord b w • stdCmplxVec b)) = _
      rw [α.map_update_smul, smul_eq_mul]
      congr 2; ext k; fin_cases k <;> rfl
    rw [h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  have hv_eq : v = ![v 0, v 1] := by ext k; fin_cases k <;> rfl
  have hskew : α ![v 1, v 0] = -α ![v 0, v 1] := by
    have := α.map_swap ![v 0, v 1] (show (0 : Fin 2) ≠ 1 by decide)
    have hsw : ![v 0, v 1] ∘ Equiv.swap (0 : Fin 2) 1 = ![v 1, v 0] := by
      ext k; fin_cases k <;> rfl
    simpa [hsw] using this
  simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    stdCmplxPairForm_apply]
  have hsplit : ∑ a : Fin m × Bool, ∑ b : Fin m × Bool,
      α ![stdCmplxVec a, stdCmplxVec b] *
        ((2 : ℝ)⁻¹ * (stdCmplxCoord a (v 0) * stdCmplxCoord b (v 1) -
          stdCmplxCoord a (v 1) * stdCmplxCoord b (v 0))) =
      (2 : ℝ)⁻¹ * (∑ a : Fin m × Bool, ∑ b : Fin m × Bool,
        stdCmplxCoord a (v 0) * stdCmplxCoord b (v 1) * α ![stdCmplxVec a, stdCmplxVec b]) -
      (2 : ℝ)⁻¹ * (∑ a : Fin m × Bool, ∑ b : Fin m × Bool,
        stdCmplxCoord a (v 1) * stdCmplxCoord b (v 0) * α ![stdCmplxVec a, stdCmplxVec b]) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hsplit, ← hbil (v 0) (v 1), ← hbil (v 1) (v 0), hskew]
  conv_lhs => rw [hv_eq]
  ring

end SmoothHelpers

section Transfer

variable {n m : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (Fin m → ℂ) M] [IsManifold 𝓘(ℂ, Fin m → ℂ) ∞ M] [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ M]
  (ks : KahlerStructure m M)
  (f : M → Matrix (Fin n) (Fin n) ℂ)
  (hf : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞ f)
  (hrange : Set.range f = (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)))

/-- Homeomorphism `M ≃ₜ U(n)` induced by the smooth embedding `f`. -/
noncomputable def eHomeo : M ≃ₜ Matrix.unitaryGroup (Fin n) ℂ :=
  let toU : M → Matrix.unitaryGroup (Fin n) ℂ :=
    fun x ↦ ⟨f x, SetLike.mem_coe.mp (hrange ▸ Set.mem_range_self x)⟩
  have hbij : Function.Bijective toU := by
    refine ⟨fun x y hxy ↦ hf.isEmbedding.injective (congr_arg Subtype.val hxy), fun u ↦ ?_⟩
    have hu : u.1 ∈ Set.range f := hrange.symm ▸ SetLike.mem_coe.mpr u.2
    obtain ⟨x, hx⟩ := hu
    exact ⟨x, Subtype.ext hx⟩
  let eqv : M ≃ Matrix.unitaryGroup (Fin n) ℂ := Equiv.ofBijective toU hbij
  have hcont : Continuous toU := hf.isEmbedding.continuous.subtype_mk _
  have hcont_inv : Continuous eqv.symm := by
    rw [hf.isEmbedding.continuous_iff]
    have hcomp : f ∘ eqv.symm = Subtype.val := by
      ext u i j
      have h : toU (eqv.symm u) = u := eqv.apply_symm_apply u
      exact congr_fun (congr_fun (congr_arg Subtype.val h) i) j
    rw [hcomp]
    exact continuous_subtype_val
  { toEquiv := eqv
    continuous_toFun := hcont
    continuous_invFun := hcont_inv }

lemma eHomeo_val (x : M) : (eHomeo f hf hrange x).1 = f x := rfl

lemma f_eHomeo_symm (u : Matrix.unitaryGroup (Fin n) ℂ) :
    f ((eHomeo f hf hrange).symm u) = u.1 := by
  have h := (eHomeo f hf hrange).apply_symm_apply u
  exact congr_arg Subtype.val h

/-- Transported group operations on `M`. -/
noncomputable def mulM (x y : M) : M :=
  (eHomeo f hf hrange).symm (eHomeo f hf hrange x * eHomeo f hf hrange y)

noncomputable def oneM : M :=
  (eHomeo f hf hrange).symm 1

lemma f_mulM (x y : M) : f (mulM f hf hrange x y) = f x * f y := by
  simp [mulM, f_eHomeo_symm, eHomeo_val]

/-- Diamond-free version of `f` landing in `MatPi n`. -/
noncomputable def fPi (x : M) : MatPi n := matToPi n (f x)

include hf in
lemma fPi_contMDiff : ContMDiff 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, MatPi n) ∞ (fPi f) :=
  (contMDiff_matToPi n).comp hf.contMDiff

include hf in
lemma contMDiff_iff_fPi {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
    {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
    {g : N → M} :
    ContMDiff IN 𝓘(ℝ, Fin m → ℂ) ∞ g ↔
      Continuous g ∧ ContMDiff IN 𝓘(ℝ, MatPi n) ∞ (fPi f ∘ g) := by
  rw [ContMDiff.iff_comp_isImmersion hf.isImmersion]
  refine ⟨fun ⟨hc, hfg⟩ ↦ ⟨hc, (contMDiff_matToPi n).comp hfg⟩, fun ⟨hc, hfg⟩ ↦ ⟨hc, ?_⟩⟩
  have heq : f ∘ g = (matToPi n).symm ∘ (fPi f ∘ g) := by
    ext y i j; simp [fPi]
  rw [heq]
  exact (contMDiff_matToPi_symm n).comp hfg

include hf in
lemma injective_mfderiv_fPi (x : M) :
    Function.Injective (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, MatPi n) (fPi f) x) := by
  have hinj_f := injective_mfderiv_of_isImmersion hf.isImmersion x
  have hcomp : mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, MatPi n) (fPi f) x =
      (mfderiv 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) 𝓘(ℝ, MatPi n) (matToPi n) (f x)).comp
        (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) f x) :=
    mfderiv_comp x ((contMDiff_matToPi n).mdifferentiable (by simp) (f x))
      (hf.contMDiff.mdifferentiable (by simp) x)
  have hinj_pi : Function.Injective
      (mfderiv 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) 𝓘(ℝ, MatPi n) (matToPi n) (f x)) := by
    have hinv : (mfderiv 𝓘(ℝ, MatPi n) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (matToPi n).symm (matToPi n (f x))).comp
        (mfderiv 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) 𝓘(ℝ, MatPi n) (matToPi n) (f x)) =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (f x)) := by
      rw [← mfderiv_comp (f x) ((contMDiff_matToPi_symm n).mdifferentiable (by simp) _)
        ((contMDiff_matToPi n).mdifferentiable (by simp) _)]
      have : ((matToPi n).symm ∘ matToPi n) = id := by ext A i j; simp
      rw [this, mfderiv_id]
    intro u v huv
    have hu : (mfderiv 𝓘(ℝ, MatPi n) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (matToPi n).symm (matToPi n (f x)))
        ((mfderiv 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) 𝓘(ℝ, MatPi n) (matToPi n) (f x)) u) = u :=
      congr_arg (fun L ↦ L u) hinv
    have hv : (mfderiv 𝓘(ℝ, MatPi n) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (matToPi n).symm (matToPi n (f x)))
        ((mfderiv 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) 𝓘(ℝ, MatPi n) (matToPi n) (f x)) v) = v :=
      congr_arg (fun L ↦ L v) hinv
    rw [← hu, ← hv, huv]
  rw [hcomp]
  exact hinj_pi.comp hinj_f

lemma fPi_mulM (x y : M) : fPi f (mulM f hf hrange x y) = piMul (fPi f x) (fPi f y) := by
  ext i j
  exact congr_fun (congr_fun (f_mulM f hf hrange x y) i) j

include hrange in
lemma fPi_unitary (x : M) : piMul (piConjTranspose (fPi f x)) (fPi f x) = piOne n := by
  have hu : f x ∈ Matrix.unitaryGroup (Fin n) ℂ :=
    SetLike.mem_coe.mp (hrange ▸ Set.mem_range_self x)
  ext i j
  change ((f x)ᴴ * f x) i j = (1 : Matrix (Fin n) (Fin n) ℂ) i j
  rw [← Matrix.star_eq_conjTranspose, (Matrix.mem_unitaryGroup_iff').mp hu]

include hrange in
lemma fPi_unitary' (x : M) : piMul (fPi f x) (piConjTranspose (fPi f x)) = piOne n := by
  have hu : f x ∈ Matrix.unitaryGroup (Fin n) ℂ :=
    SetLike.mem_coe.mp (hrange ▸ Set.mem_range_self x)
  ext i j
  change (f x * (f x)ᴴ) i j = (1 : Matrix (Fin n) (Fin n) ℂ) i j
  rw [← Matrix.star_eq_conjTranspose, (Matrix.mem_unitaryGroup_iff).mp hu]

/-- Exponential map `expM : unLieAlgPi n → M`. -/
noncomputable def expM (A : unLieAlgPi n) : M :=
  (eHomeo f hf hrange).symm ⟨NormedSpace.exp (Matrix.of A.1), exp_mem_unitaryGroup_of_mem_unLieAlgPi A⟩

lemma fPi_expM (A : unLieAlgPi n) : fPi f (expM f hf hrange A) = piExp A.1 := by
  ext i j
  exact congr_fun (congr_fun (f_eHomeo_symm f hf hrange
    ⟨NormedSpace.exp (Matrix.of A.1), exp_mem_unitaryGroup_of_mem_unLieAlgPi A⟩) i) j

lemma expM_zero : expM f hf hrange 0 = oneM f hf hrange := by
  apply (eHomeo f hf hrange).injective
  apply Subtype.ext
  simp [expM, oneM]

lemma contMDiff_expM : ContMDiff 𝓘(ℝ, unLieAlgPi n) 𝓘(ℝ, Fin m → ℂ) ∞ (expM f hf hrange) := by
  rw [contMDiff_iff_fPi f hf]
  refine ⟨?_, ?_⟩
  · refine (eHomeo f hf hrange).symm.continuous.comp (Continuous.subtype_mk ?_ _)
    have h1 : Continuous (fun A : unLieAlgPi n ↦ (matToPi n).symm (piExp A.1)) :=
      (matToPi n).symm.continuous.comp ((contDiff_piExp n).continuous.comp (unLieAlgPi.valCLM n).continuous)
    exact h1
  · have heq : fPi f ∘ expM f hf hrange = fun A : unLieAlgPi n ↦ piExp A.1 := by
      ext A i j; exact congr_fun (congr_fun (fPi_expM f hf hrange A) i) j
    rw [heq, contMDiff_iff_contDiff]
    exact (contDiff_piExp n).comp (unLieAlgPi.valCLM n).contDiff

/-- Left-translation exponential chart map `Φ x X = x * expM X`. -/
noncomputable def phiMap (x : M) (X : unLieAlgPi n) : M :=
  mulM f hf hrange x (expM f hf hrange X)

lemma phiMap_zero (x : M) : phiMap f hf hrange x 0 = x := by
  simp [phiMap, expM_zero, mulM, oneM]

lemma fPi_phiMap (x : M) (X : unLieAlgPi n) :
    fPi f (phiMap f hf hrange x X) = piMul (fPi f x) (piExp X.1) := by
  rw [phiMap, fPi_mulM, fPi_expM]

lemma contMDiff_phiMap_prod :
    ContMDiff (𝓘(ℝ, Fin m → ℂ).prod 𝓘(ℝ, unLieAlgPi n)) 𝓘(ℝ, Fin m → ℂ) ∞
      (fun p : M × unLieAlgPi n ↦ phiMap f hf hrange p.1 p.2) := by
  rw [contMDiff_iff_fPi f hf]
  refine ⟨?_, ?_⟩
  · exact (eHomeo f hf hrange).symm.continuous.comp
      (((eHomeo f hf hrange).continuous.comp continuous_fst).mul
        ((eHomeo f hf hrange).continuous.comp
          ((contMDiff_expM f hf hrange).continuous.comp continuous_snd)))
  · have heq : (fPi f ∘ fun p : M × unLieAlgPi n ↦ phiMap f hf hrange p.1 p.2) =
        (fun q : MatPi n × MatPi n ↦ piMulCLM n q.1 q.2) ∘
          (fun p : M × unLieAlgPi n ↦ (fPi f p.1, piExp p.2.1)) := by
      ext p i j; simp [fPi_phiMap, piMulCLM]
    rw [heq]
    have hbil : ContMDiff 𝓘(ℝ, MatPi n × MatPi n) 𝓘(ℝ, MatPi n) ∞
        (fun q : MatPi n × MatPi n ↦ piMulCLM n q.1 q.2) :=
      contMDiff_iff_contDiff.mpr (piMulCLM n).isBoundedBilinearMap.contDiff
    have hexp_md : ContMDiff 𝓘(ℝ, unLieAlgPi n) 𝓘(ℝ, MatPi n) ∞ (fun X : unLieAlgPi n ↦ piExp X.1) :=
      contMDiff_iff_contDiff.mpr ((contDiff_piExp n).comp (unLieAlgPi.valCLM n).contDiff)
    have hpair : ContMDiff (𝓘(ℝ, Fin m → ℂ).prod 𝓘(ℝ, unLieAlgPi n)) 𝓘(ℝ, MatPi n × MatPi n) ∞
        (fun p : M × unLieAlgPi n ↦ (fPi f p.1, piExp p.2.1)) :=
      ((fPi_contMDiff f hf).comp contMDiff_fst).prodMk_space (hexp_md.comp contMDiff_snd)
    exact hbil.comp hpair

lemma contMDiff_phiMap (x : M) :
    ContMDiff 𝓘(ℝ, unLieAlgPi n) 𝓘(ℝ, Fin m → ℂ) ∞ (phiMap f hf hrange x) := by
  rw [contMDiff_iff_fPi f hf]
  refine ⟨?_, ?_⟩
  · exact (eHomeo f hf hrange).symm.continuous.comp
      (continuous_const.mul ((eHomeo f hf hrange).continuous.comp (contMDiff_expM f hf hrange).continuous))
  · have heq : fPi f ∘ phiMap f hf hrange x = fun X : unLieAlgPi n ↦ piMulCLM n (fPi f x) (piExp X.1) := by
      ext X i j; simp [fPi_phiMap, piMulCLM]
    rw [heq, contMDiff_iff_contDiff]
    exact (piMulCLM n (fPi f x)).contDiff.comp ((contDiff_piExp n).comp (unLieAlgPi.valCLM n).contDiff)

/-- Derivative of `fPi ∘ phiMap x` at `X` applied to `V` is `fPi x * D_X piExp V`. -/
lemma mfderiv_fPi_comp_phiMap (x : M) (X V : unLieAlgPi n) :
    mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, MatPi n) (fPi f) (phiMap f hf hrange x X)
      (mfderiv 𝓘(ℝ, unLieAlgPi n) 𝓘(ℝ, Fin m → ℂ) (phiMap f hf hrange x) X V) =
    piMul (fPi f x) (fderiv ℝ (piExp (n := n)) X.1 V.1) := by
  change ((mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, MatPi n) (fPi f) (phiMap f hf hrange x X)).comp
    (mfderiv 𝓘(ℝ, unLieAlgPi n) 𝓘(ℝ, Fin m → ℂ) (phiMap f hf hrange x) X)) V = _
  rw [← mfderiv_comp X ((fPi_contMDiff f hf).mdifferentiable (by simp) _)
      ((contMDiff_phiMap f hf hrange x).mdifferentiable (by simp) X)]
  rw [mfderiv_eq_fderiv]
  have heq : fPi f ∘ phiMap f hf hrange x = fun Y : unLieAlgPi n ↦ piMulCLM n (fPi f x) (piExp Y.1) := by
    ext Y i j; simp [fPi_phiMap, piMulCLM]
  rw [heq]
  have hexp_diff : DifferentiableAt ℝ (piExp (n := n)) X.1 :=
    ((contDiff_piExp n).differentiable (by simp)).differentiableAt
  have h1 : HasFDerivAt (fun Y : unLieAlgPi n ↦ piMulCLM n (fPi f x) (piExp Y.1))
      ((piMulCLM n (fPi f x)).comp ((fderiv ℝ (piExp (n := n)) X.1).comp (unLieAlgPi.valCLM n))) X :=
    (piMulCLM n (fPi f x)).hasFDerivAt.comp X
      (hexp_diff.hasFDerivAt.comp X (unLieAlgPi.valCLM n).hasFDerivAt)
  rw [h1.fderiv]
  rfl

/-- Left-trivialization linear map `L_clm x : unLieAlgPi n →L[ℝ] (Fin m → ℂ)`. -/
noncomputable def L_clm (x : M) : unLieAlgPi n →L[ℝ] (Fin m → ℂ) :=
  (coordToTangent x).symm.toContinuousLinearMap.comp
    (mfderiv 𝓘(ℝ, unLieAlgPi n) 𝓘(ℝ, Fin m → ℂ) (phiMap f hf hrange x) 0)

lemma mfderiv_fPi_L_clm (x : M) (X : unLieAlgPi n) :
    mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, MatPi n) (fPi f) x (coordToTangent x (L_clm f hf hrange x X)) =
      piMul (fPi f x) X.1 := by
  let v : Fin m → ℂ := mfderiv 𝓘(ℝ, unLieAlgPi n) 𝓘(ℝ, Fin m → ℂ) (phiMap f hf hrange x) 0 X
  have h1 : mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, MatPi n) (fPi f) (phiMap f hf hrange x 0) v =
      piMul (fPi f x) X.1 := by
    simpa [v, unLieAlgPi.val_zero, fderiv_piExp_zero] using
      mfderiv_fPi_comp_phiMap f hf hrange x 0 X
  rw [phiMap_zero] at h1
  exact h1

include hf hrange in
/-- For any tangent vector `v` at `x`, `(fPi x)ᴴ * mfderiv fPi x v ∈ unLieAlgPiSub n`. -/
lemma star_fPi_mul_mfderiv_mem (x : M) (v : TangentSpace 𝓘(ℝ, Fin m → ℂ) x) :
    piMul (piConjTranspose (fPi f x))
      (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, MatPi n) (fPi f) x v) ∈ unLieAlgPiSub n := by
  let c := chartAt (Fin m → ℂ) x
  let γ : ℝ → M := fun t ↦ c.symm (c x + t • (coordToTangent x).symm v)
  have hγ0 : γ 0 = x := by simp [γ, c, c.left_inv (mem_chart_source _ _)]
  have hf_md : MDifferentiableAt 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, MatPi n) (fPi f) x :=
    (fPi_contMDiff f hf).mdifferentiable (by simp) x
  have hf_chart : HasFDerivAt (fPi f ∘ c.symm)
      (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, MatPi n) (fPi f) x) (c x) := by
    have h1 := hf_md.hasMFDerivAt.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.id_comp, extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.comp_id, Set.range_id] at h1
    exact hasFDerivWithinAt_univ.mp h1
  have hline : HasDerivAt (fun t : ℝ ↦ c x + t • (coordToTangent x).symm v)
      ((coordToTangent x).symm v) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((coordToTangent x).symm v)).const_add (c x)
  have hfγ : HasDerivAt (fPi f ∘ γ) (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, MatPi n) (fPi f) x v) 0 := by
    have hf_chart' : HasFDerivAt (fPi f ∘ c.symm)
        (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, MatPi n) (fPi f) x)
        (c x + (0 : ℝ) • (coordToTangent x).symm v) := by
      simpa using hf_chart
    exact hf_chart'.comp_hasDerivAt 0 hline
  have hfγ_star : HasDerivAt (fun t ↦ piConjTranspose (fPi f (γ t)))
      (piConjTranspose (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, MatPi n) (fPi f) x v)) 0 :=
    (piStarCLM n).hasFDerivAt.comp_hasDerivAt 0 hfγ
  have hprod : HasDerivAt (fun t ↦ piMul (piConjTranspose (fPi f (γ t))) (fPi f (γ t)))
      (piMul (piConjTranspose (fPi f (γ 0))) (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, MatPi n) (fPi f) x v) +
        piMul (piConjTranspose (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, MatPi n) (fPi f) x v)) (fPi f (γ 0))) 0 := by
    have h := (piMulCLM n).isBoundedBilinearMap.hasFDerivAt (piConjTranspose (fPi f (γ 0)), fPi f (γ 0))
    simpa [piMulCLM, Function.comp_def, IsBoundedBilinearMap.deriv_apply] using
      h.comp_hasDerivAt 0 (hfγ_star.prodMk hfγ)
  have hconst : (fun t ↦ piMul (piConjTranspose (fPi f (γ t))) (fPi f (γ t))) = fun _ ↦ piOne n :=
    funext fun t ↦ fPi_unitary f hrange (γ t)
  rw [hconst] at hprod
  have hzero_pi := hprod.unique (hasDerivAt_const 0 (piOne n))
  rw [hγ0] at hzero_pi
  change (Matrix.of (piMul (piConjTranspose (fPi f x))
      (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, MatPi n) (fPi f) x v)))ᴴ =
    -(Matrix.of (piMul (piConjTranspose (fPi f x))
      (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, MatPi n) (fPi f) x v)))
  have hzero : (Matrix.of (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, MatPi n) (fPi f) x v))ᴴ * Matrix.of (fPi f x) +
      (Matrix.of (fPi f x))ᴴ * Matrix.of (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, MatPi n) (fPi f) x v) = 0 := by
    rw [add_comm]
    ext i j
    exact congr_fun (congr_fun hzero_pi i) j
  have heq_of : Matrix.of (piMul (piConjTranspose (fPi f x))
      (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, MatPi n) (fPi f) x v)) =
      (Matrix.of (fPi f x))ᴴ * Matrix.of (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, MatPi n) (fPi f) x v) := rfl
  rw [heq_of, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  exact eq_neg_of_add_eq_zero_left hzero

include hf hrange in
/-- Inverse of `L_clm x`: `v ↦ (fPi x)ᴴ * mfderiv fPi x (coordToTangent x v)`. -/
noncomputable def L_inv (x : M) : (Fin m → ℂ) →L[ℝ] unLieAlgPi n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦
        ⟨piMul (piConjTranspose (fPi f x))
            (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, MatPi n) (fPi f) x (coordToTangent x v)),
          star_fPi_mul_mfderiv_mem f hf hrange x (coordToTangent x v)⟩
      map_add' := fun u v ↦ by
        apply unLieAlgPi.ext; ext i j
        simp only [unLieAlgPi.val_add, Pi.add_apply, map_add]
        change ((Matrix.of (fPi f x))ᴴ *
          (Matrix.of (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, MatPi n) (fPi f) x (coordToTangent x u)) +
           Matrix.of (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, MatPi n) (fPi f) x (coordToTangent x v)))) i j = _
        rw [mul_add]; rfl
      map_smul' := fun r v ↦ by
        apply unLieAlgPi.ext; ext i j
        simp only [unLieAlgPi.val_smul, Pi.smul_apply, map_smul, RingHom.id_apply]
        change ((Matrix.of (fPi f x))ᴴ *
          (r • Matrix.of (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, MatPi n) (fPi f) x (coordToTangent x v)))) i j = _
        rw [Matrix.mul_smul]; rfl }

/-- The left-trivialization continuous linear equivalence `L x : unLieAlgPi n ≃L[ℝ] (Fin m → ℂ)`. -/
noncomputable def L_equiv (x : M) : unLieAlgPi n ≃L[ℝ] (Fin m → ℂ) :=
  ContinuousLinearEquiv.equivOfInverse (L_clm f hf hrange x) (L_inv f hf hrange x)
    (fun X ↦ by
      apply unLieAlgPi.ext; ext i j
      change ((Matrix.of (fPi f x))ᴴ *
        Matrix.of (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, MatPi n) (fPi f) x
          (coordToTangent x (L_clm f hf hrange x X)))) i j = X.1 i j
      rw [mfderiv_fPi_L_clm]
      have hmul : (Matrix.of (fPi f x))ᴴ * (Matrix.of (fPi f x) * Matrix.of X.1) = Matrix.of X.1 := by
        rw [← Matrix.mul_assoc]
        have hu : (Matrix.of (fPi f x))ᴴ * Matrix.of (fPi f x) = 1 := by
          ext a b; exact congr_fun (congr_fun (fPi_unitary f hrange x) a) b
        rw [hu, Matrix.one_mul]
      exact congr_fun (congr_fun hmul i) j)
    (fun v ↦ by
      apply (coordToTangent x).injective
      apply injective_mfderiv_fPi f hf x
      rw [mfderiv_fPi_L_clm]
      change piMul (fPi f x) (piMul (piConjTranspose (fPi f x))
          (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, MatPi n) (fPi f) x (coordToTangent x v))) =
        mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, MatPi n) (fPi f) x (coordToTangent x v)
      ext i j
      change (Matrix.of (fPi f x) * ((Matrix.of (fPi f x))ᴴ *
        Matrix.of (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, MatPi n) (fPi f) x (coordToTangent x v)))) i j = _
      rw [← Matrix.mul_assoc]
      have hu : Matrix.of (fPi f x) * (Matrix.of (fPi f x))ᴴ = 1 := by
        ext a b; exact congr_fun (congr_fun (fPi_unitary' f hrange x) a) b
      rw [hu, Matrix.one_mul]; rfl)

/-- Key pullback identity: `(coordToTangent (Φ x X)).symm (mfderiv (Φ x) X V) = L (Φ x X) (expLeftDeriv X V)`. -/
lemma coordToTangent_symm_mfderiv_phiMap (x : M) (X V : unLieAlgPi n) :
    (coordToTangent (phiMap f hf hrange x X)).symm
      (mfderiv 𝓘(ℝ, unLieAlgPi n) 𝓘(ℝ, Fin m → ℂ) (phiMap f hf hrange x) X V) =
    L_equiv f hf hrange (phiMap f hf hrange x X) (expLeftDeriv X V) := by
  apply (coordToTangent (phiMap f hf hrange x X)).injective
  apply injective_mfderiv_fPi f hf (phiMap f hf hrange x X)
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  rw [mfderiv_fPi_comp_phiMap]
  change piMul (fPi f x) (fderiv ℝ (piExp (n := n)) X.1 V.1) =
    mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, MatPi n) (fPi f) (phiMap f hf hrange x X)
      (coordToTangent (phiMap f hf hrange x X)
        (L_clm f hf hrange (phiMap f hf hrange x X) (expLeftDeriv X V)))
  rw [mfderiv_fPi_L_clm, fPi_phiMap]
  ext i j
  change (Matrix.of (fPi f x) * Matrix.of (fderiv ℝ (piExp (n := n)) X.1 V.1)) i j =
    (Matrix.of (fPi f x) * NormedSpace.exp (Matrix.of X.1) *
      (NormedSpace.exp (-(Matrix.of X.1)) * Matrix.of (fderiv ℝ (piExp (n := n)) X.1 V.1))) i j
  let _ : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hcancel : NormedSpace.exp (Matrix.of X.1) * NormedSpace.exp (-(Matrix.of X.1)) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_right rfl), add_neg_cancel, NormedSpace.exp_zero]
  rw [Matrix.mul_assoc (Matrix.of (fPi f x)), ← Matrix.mul_assoc (NormedSpace.exp (Matrix.of X.1)),
    hcancel, Matrix.one_mul]

/-- The left-trivialized Kähler 2-form `ω̃ : M → unLieAlgPi n [⋀^Fin 2]→L[ℝ] ℝ`. -/
noncomputable def omegaTilde (x : M) : unLieAlgPi n [⋀^Fin 2]→L[ℝ] ℝ :=
  (kahlerFormAt ks.metric ks.hermitian x).compContinuousLinearMap
    (L_equiv f hf hrange x).toContinuousLinearMap

/-- Smoothness of the left-invariant vector field `x ↦ coordToTangent x (L_equiv x U)`. -/
lemma contMDiff_leftInvariantVF (U : unLieAlgPi n) :
    ContMDiff 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin m → ℂ).tangent ∞
      (fun x : M ↦ Bundle.TotalSpace.mk' (Fin m → ℂ) x
        (coordToTangent x (L_equiv f hf hrange x U))) := by
  let fg : M → TangentBundle 𝓘(ℝ, Fin m → ℂ) M :=
    fun x ↦ Bundle.TotalSpace.mk' (Fin m → ℂ) x 0
  have sfg : ContMDiff 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin m → ℂ).tangent ∞ fg :=
    Bundle.contMDiff_zeroSection _ _
  let U' : TangentSpace 𝓘(ℝ, unLieAlgPi n) (0 : unLieAlgPi n) := U
  let fv : M → TangentBundle 𝓘(ℝ, unLieAlgPi n) (unLieAlgPi n) :=
    fun _ ↦ Bundle.TotalSpace.mk' (unLieAlgPi n) (0 : unLieAlgPi n) U'
  have sfv : ContMDiff 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, unLieAlgPi n).tangent ∞ fv := contMDiff_const
  let F₁ : M → TangentBundle 𝓘(ℝ, Fin m → ℂ) M × TangentBundle 𝓘(ℝ, unLieAlgPi n) (unLieAlgPi n) :=
    fun x ↦ (fg x, fv x)
  have S₁ : ContMDiff 𝓘(ℝ, Fin m → ℂ)
      (𝓘(ℝ, Fin m → ℂ).tangent.prod 𝓘(ℝ, unLieAlgPi n).tangent) ∞ F₁ :=
    sfg.prodMk sfv
  let F₂ : TangentBundle 𝓘(ℝ, Fin m → ℂ) M × TangentBundle 𝓘(ℝ, unLieAlgPi n) (unLieAlgPi n) →
      TangentBundle (𝓘(ℝ, Fin m → ℂ).prod 𝓘(ℝ, unLieAlgPi n)) (M × unLieAlgPi n) :=
    (equivTangentBundleProd 𝓘(ℝ, Fin m → ℂ) M 𝓘(ℝ, unLieAlgPi n) (unLieAlgPi n)).symm
  have S₂ : ContMDiff (𝓘(ℝ, Fin m → ℂ).tangent.prod 𝓘(ℝ, unLieAlgPi n).tangent)
      (𝓘(ℝ, Fin m → ℂ).prod 𝓘(ℝ, unLieAlgPi n)).tangent ∞ F₂ :=
    contMDiff_equivTangentBundleProd_symm
  let F₃ := tangentMap (𝓘(ℝ, Fin m → ℂ).prod 𝓘(ℝ, unLieAlgPi n)) 𝓘(ℝ, Fin m → ℂ)
    (fun p : M × unLieAlgPi n ↦ phiMap f hf hrange p.1 p.2)
  have S₃ : ContMDiff (𝓘(ℝ, Fin m → ℂ).prod 𝓘(ℝ, unLieAlgPi n)).tangent
      𝓘(ℝ, Fin m → ℂ).tangent ∞ F₃ :=
    (contMDiff_phiMap_prod f hf hrange).contMDiff_tangentMap (m := ∞) (by simp)
  have hS : ContMDiff 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin m → ℂ).tangent ∞ ((F₃ ∘ F₂) ∘ F₁) :=
    (S₃.comp S₂).comp S₁
  have heq : ((F₃ ∘ F₂) ∘ F₁) = fun x : M ↦ Bundle.TotalSpace.mk' (Fin m → ℂ) x
      (coordToTangent x (L_equiv f hf hrange x U)) := by
    funext x
    apply Bundle.TotalSpace.ext
    · change phiMap f hf hrange x 0 = x
      exact phiMap_zero f hf hrange x
    · have hmd := (contMDiff_phiMap_prod f hf hrange).mdifferentiable (by simp) (x, 0)
      let w : TangentSpace (𝓘(ℝ, Fin m → ℂ).prod 𝓘(ℝ, unLieAlgPi n)) (x, (0 : unLieAlgPi n)) :=
        ((0 : Fin m → ℂ), U)
      have hval := mfderiv_prod_eq_add_apply (v := w) hmd
      change HEq (mfderiv (𝓘(ℝ, Fin m → ℂ).prod 𝓘(ℝ, unLieAlgPi n)) 𝓘(ℝ, Fin m → ℂ)
          (fun p : M × unLieAlgPi n ↦ phiMap f hf hrange p.1 p.2) (x, (0 : unLieAlgPi n)) w)
        (coordToTangent x (L_equiv f hf hrange x U))
      rw [hval]
      have hzero : mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin m → ℂ)
          (fun z : M ↦ phiMap f hf hrange z 0) x w.1 = 0 := map_zero _
      rw [hzero, zero_add]
      change HEq (mfderiv 𝓘(ℝ, unLieAlgPi n) 𝓘(ℝ, Fin m → ℂ) (phiMap f hf hrange x) 0 U)
        (coordToTangent x (L_clm f hf hrange x U))
      exact HEq.rfl
  rwa [heq] at hS

/-- Smoothness of `ks.metric.inner` applied to two smooth tangent vector fields. -/
lemma contMDiffOn_metric_inner {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
    {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
    {b : N → M} {v w : ∀ y : N, TangentSpace 𝓘(ℝ, Fin m → ℂ) (b y)} {s : Set N}
    (hv : ContMDiffOn IN 𝓘(ℝ, Fin m → ℂ).tangent ∞
      (fun y ↦ Bundle.TotalSpace.mk' (Fin m → ℂ) (b y) (v y)) s)
    (hw : ContMDiffOn IN 𝓘(ℝ, Fin m → ℂ).tangent ∞
      (fun y ↦ Bundle.TotalSpace.mk' (Fin m → ℂ) (b y) (w y)) s) :
    ContMDiffOn IN 𝓘(ℝ, ℝ) ∞ (fun y ↦ ks.metric.inner (b y) (v y) (w y)) s := by
  intro y hy
  have hb : ContMDiffWithinAt IN 𝓘(ℝ, Fin m → ℂ) ∞ b s y :=
    (Bundle.contMDiffWithinAt_totalSpace.mp (hv y hy)).1
  have htriv : ContMDiffWithinAt IN (𝓘(ℝ, Fin m → ℂ).prod 𝓘(ℝ, ℝ)) ∞
      (fun z ↦ Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (b z)
        (ks.metric.inner (b z) (v z) (w z))) s y := by
    apply ContMDiffWithinAt.clm_bundle_apply₂ (F₁ := Fin m → ℂ) (F₂ := Fin m → ℂ)
    · exact ks.metric.contMDiff.contMDiffAt.comp_contMDiffWithinAt y hb
    · exact hv y hy
    · exact hw y hy
  exact (Bundle.contMDiffWithinAt_totalSpace.mp htriv).2

/-- For any fixed `U, V ∈ unLieAlgPi n`, `x ↦ omegaTilde x ![U, V]` is `C^∞` on `M`. -/
lemma contMDiff_omegaTilde_apply (U V : unLieAlgPi n) :
    ContMDiff 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, ℝ) ∞ (fun x : M ↦ omegaTilde ks f hf hrange x ![U, V]) := by
  have hV_U := contMDiff_leftInvariantVF f hf hrange U
  have hJV_U := contMDiff_almostComplex_vf hV_U
  have hV_V := contMDiff_leftInvariantVF f hf hrange V
  have hinner := contMDiffOn_univ.mp (contMDiffOn_metric_inner ks hJV_U.contMDiffOn hV_V.contMDiffOn)
  have heq : (fun x : M ↦ ks.metric.inner x
      (coordToTangent x (Complex.I • (coordToTangent x).symm (coordToTangent x (L_equiv f hf hrange x U))))
      (coordToTangent x (L_equiv f hf hrange x V))) =
      (fun x : M ↦ omegaTilde ks f hf hrange x ![U, V]) := by
    ext x
    simp [omegaTilde, kahlerFormAt, metricInCoord]
  rwa [heq] at hinner

/-- Smoothness of `kahlerFormInChart` on `c.target` for any chart `c` of `M`. -/
lemma contDiffOn_kahlerFormInChart (p : M) :
    ContDiffOn ℝ ∞ (kahlerFormInChart ks.metric ks.hermitian (chartAt (Fin m → ℂ) p))
      (chartAt (Fin m → ℂ) p).target := by
  let c := chartAt (Fin m → ℂ) p
  -- For any fixed `v, w : Fin m → ℂ`, `z ↦ kahlerFormInChart ... c z ![v, w]` is `C^∞` on `c.target`.
  have hcomp : ∀ v w : Fin m → ℂ,
      ContDiffOn ℝ ∞ (fun z : Fin m → ℂ ↦ kahlerFormInChart ks.metric ks.hermitian c z ![v, w])
        c.target := by
    intro v w
    rw [← contMDiffOn_iff_contDiffOn]
    have hcs : ContMDiffOn 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin m → ℂ) ∞ c.symm c.target :=
      contMDiffOn_chart_symm
    have hvf : ∀ u : Fin m → ℂ,
        ContMDiffOn 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin m → ℂ).tangent ∞
          (fun z : Fin m → ℂ ↦ Bundle.TotalSpace.mk' (Fin m → ℂ) (c.symm z)
            (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin m → ℂ) c.symm z (coordToTangent z u))) c.target := by
      intro u
      have hsec : ContMDiffOn 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin m → ℂ).tangent ∞
          (fun z : Fin m → ℂ ↦ Bundle.TotalSpace.mk' (Fin m → ℂ) z (coordToTangent z u)) c.target := by
        intro z _
        rw [Bundle.contMDiffWithinAt_totalSpace]
        refine ⟨contMDiffWithinAt_id, ?_⟩
        have htriv : (fun x : Fin m → ℂ ↦
            (trivializationAt (Fin m → ℂ) (TangentSpace 𝓘(ℝ, Fin m → ℂ)) z
              (Bundle.TotalSpace.mk' (Fin m → ℂ) x (coordToTangent x u))).2) = fun _ ↦ u := by
          ext x k
          simp [coordToTangent]
          rfl
        rw [htriv]
        exact contMDiffWithinAt_const
      have htm : ContMDiffOn 𝓘(ℝ, Fin m → ℂ).tangent 𝓘(ℝ, Fin m → ℂ).tangent ∞
          (tangentMapWithin 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin m → ℂ) c.symm c.target)
          (Bundle.TotalSpace.proj ⁻¹' c.target) :=
        hcs.contMDiffOn_tangentMapWithin (m := ∞) (by simp) c.open_target.uniqueMDiffOn
      have h1 := htm.comp hsec (fun z hz ↦ hz)
      refine h1.congr fun z hz ↦ ?_
      have hmd := (hcs z hz).mdifferentiableWithinAt (by simp)
      have hmd' : MDifferentiableAt 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin m → ℂ) c.symm z :=
        hmd.mdifferentiableAt (c.open_target.mem_nhds hz)
      simp [tangentMapWithin, mfderivWithin_eq_mfderiv, c.open_target.uniqueMDiffWithinAt hz, hmd']
    have hJv : ContMDiffOn 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin m → ℂ).tangent ∞
        (fun z : Fin m → ℂ ↦ Bundle.TotalSpace.mk' (Fin m → ℂ) (c.symm z)
          (coordToTangent (c.symm z) (Complex.I • (coordToTangent (c.symm z)).symm
            (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin m → ℂ) c.symm z (coordToTangent z v))))) c.target := by
      intro z₀ hz₀
      have hAt : ContMDiffAt 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin m → ℂ).tangent ∞
          (fun z : Fin m → ℂ ↦ Bundle.TotalSpace.mk' (Fin m → ℂ) (c.symm z)
            (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin m → ℂ) c.symm z (coordToTangent z v))) z₀ :=
        (hvf v z₀ hz₀).contMDiffAt (c.open_target.mem_nhds hz₀)
      exact (contMDiffAt_almostComplex_vf hAt).contMDiffWithinAt
    have hin := contMDiffOn_metric_inner ks hJv (hvf w)
    refine hin.congr fun z _ ↦ ?_
    simp [kahlerFormInChart, kahlerFormAt, metricInCoord]
  have hsum : kahlerFormInChart ks.metric ks.hermitian c =
      fun z ↦ ∑ a : Fin m × Bool, ∑ b : Fin m × Bool,
        (kahlerFormInChart ks.metric ks.hermitian c z ![stdCmplxVec a, stdCmplxVec b]) •
          stdCmplxPairForm a b :=
    funext fun z ↦ eq_sum_stdCmplxPairForm (kahlerFormInChart ks.metric ks.hermitian c z)
  rw [hsum]
  exact ContDiffOn.sum fun a _ ↦ ContDiffOn.sum fun b _ ↦
    (hcomp (stdCmplxVec a) (stdCmplxVec b)).smul contDiffOn_const

/-- General pullback-closedness theorem: for any real normed space `E` and any smooth map `g : E → M`,
the pullback of `omegaTilde` along `g` has vanishing exterior derivative everywhere. -/
lemma extDeriv_pullback_kahler_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → M) (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℂ) ∞ g) (y₀ : E) :
    extDeriv (fun y : E ↦
      (omegaTilde ks f hf hrange (g y)).compContinuousLinearMap
        ((L_inv f hf hrange (g y)).comp
          (((coordToTangent (g y)).symm.toContinuousLinearMap).comp
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℂ) g y)))) y₀ = 0 := by
  let p := g y₀
  let c := chartAt (Fin m → ℂ) p
  let ψ : E → (Fin m → ℂ) := c ∘ g
  have hp : p ∈ c.source := mem_chart_source _ _
  have hU_open : IsOpen (g ⁻¹' c.source) := c.open_source.preimage hg.continuous
  have hy₀U : y₀ ∈ g ⁻¹' c.source := hp
  -- On `g ⁻¹' c.source`, the pullback equals `(kahlerFormInChart ... c (ψ y)).comp (fderiv ℝ ψ y)`.
  have hev : (fun y : E ↦
      (omegaTilde ks f hf hrange (g y)).compContinuousLinearMap
        ((L_inv f hf hrange (g y)).comp
          (((coordToTangent (g y)).symm.toContinuousLinearMap).comp
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℂ) g y)))) =ᶠ[𝓝 y₀]
      (fun y : E ↦
        (kahlerFormInChart ks.metric ks.hermitian c (ψ y)).compContinuousLinearMap
          (fderivWithin ℝ ψ (g ⁻¹' c.source) y)) := by
    filter_upwards [hU_open.mem_nhds hy₀U] with y hy
    ext v
    have hgy : c.symm (ψ y) = g y := c.left_inv hy
    have hψ_mdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℂ) ψ y :=
      (mdifferentiableAt_atlas (chart_mem_atlas _ _) hy).comp y (hg.mdifferentiable (by simp) y)
    have hcs_mdiff : MDifferentiableAt 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin m → ℂ) c.symm (ψ y) :=
      mdifferentiableAt_atlas_symm (chart_mem_atlas _ _) (c.map_source hy)
    have hmf_g : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℂ) g y =
        (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin m → ℂ) c.symm (ψ y)).comp
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℂ) ψ y) := by
      have hevg : g =ᶠ[𝓝 y] c.symm ∘ ψ := by
        filter_upwards [hU_open.mem_nhds hy] with z hz
        exact (c.left_inv hz).symm
      rw [hevg.mfderiv_eq, mfderiv_comp y hcs_mdiff hψ_mdiff]
    have hfd_eq : fderivWithin ℝ ψ (g ⁻¹' c.source) y = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℂ) ψ y := by
      rw [fderivWithin_of_isOpen hU_open hy, mfderiv_eq_fderiv]
    rw [hfd_eq]
    have hvec : ∀ i : Fin 2,
        L_equiv f hf hrange (g y) (L_inv f hf hrange (g y)
          ((coordToTangent (g y)).symm (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℂ) g y (v i)))) =
        (coordToTangent (c.symm (ψ y))).symm
          (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin m → ℂ) c.symm (ψ y)
            (coordToTangent (ψ y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℂ) ψ y (v i)))) := by
      intro i
      change L_equiv f hf hrange (g y) ((L_equiv f hf hrange (g y)).symm
          ((coordToTangent (g y)).symm (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℂ) g y (v i)))) = _
      rw [(L_equiv f hf hrange (g y)).apply_symm_apply]
      exact congr_arg (fun L ↦ L (v i)) hmf_g
    change kahlerFormAt ks.metric ks.hermitian (g y)
        (fun i ↦ L_equiv f hf hrange (g y) (L_inv f hf hrange (g y)
          ((coordToTangent (g y)).symm (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℂ) g y (v i))))) =
      kahlerFormAt ks.metric ks.hermitian (c.symm (ψ y))
        (fun i ↦ (coordToTangent (c.symm (ψ y))).symm
          (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin m → ℂ) c.symm (ψ y)
            (coordToTangent (ψ y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℂ) ψ y (v i)))))
    rw [funext hvec, hgy]
  rw [hev.extDeriv_eq]
  rw [← extDerivWithin_univ]
  have hwithin : extDerivWithin (fun y ↦
      (kahlerFormInChart ks.metric ks.hermitian c (ψ y)).compContinuousLinearMap
        (fderivWithin ℝ ψ (g ⁻¹' c.source) y)) Set.univ y₀ =
      extDerivWithin (fun y ↦
      (kahlerFormInChart ks.metric ks.hermitian c (ψ y)).compContinuousLinearMap
        (fderivWithin ℝ ψ (g ⁻¹' c.source) y)) (g ⁻¹' c.source) y₀ := by
    simp only [extDerivWithin, fderivWithin_univ, fderivWithin_of_isOpen hU_open hy₀U]
  rw [hwithin]
  have hψ_cd : ContDiffWithinAt ℝ ∞ ψ (g ⁻¹' c.source) y₀ := by
    have h1 : ContMDiffWithinAt 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℂ) ∞ ψ (g ⁻¹' c.source) y₀ :=
      (contMDiffOn_chart (x := p)).comp hg.contMDiffOn (fun y hy ↦ hy) y₀ hy₀U
    exact contMDiffWithinAt_iff_contDiffWithinAt.mp h1
  have hω_diff : DifferentiableWithinAt ℝ (kahlerFormInChart ks.metric ks.hermitian c)
      c.target (ψ y₀) :=
    ((contDiffOn_kahlerFormInChart ks p) (ψ y₀) (c.map_source hy₀U)).differentiableWithinAt (by simp)
  have h2le : minSmoothness ℝ 2 ≤ ∞ := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top
  rw [extDerivWithin_pullback hω_diff hψ_cd h2le hU_open.uniqueDiffOn
    (by rw [hU_open.interior_eq]; exact subset_closure hy₀U) hy₀U
    (fun y hy ↦ c.map_source hy)]
  have hclosed : extDerivWithin (kahlerFormInChart ks.metric ks.hermitian c) c.target (ψ y₀) = 0 :=
    ks.closed p
  rw [hclosed]
  ext v; rfl

/-- Elementary basis 2-form on any finite-dimensional real normed space `E` with basis `b`. -/
noncomputable def basisPairForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (i j : ι) :
    E [⋀^Fin 2]→L[ℝ] ℝ :=
  let ci : E →L[ℝ] ℝ := (b.coord i).toContinuousLinearMap
  let cj : E →L[ℝ] ℝ := (b.coord j).toContinuousLinearMap
  AlternatingMap.mkContinuous
    { toFun := fun v ↦ (2 : ℝ)⁻¹ * (ci (v 0) * cj (v 1) - ci (v 1) * cj (v 0))
      map_update_add' := fun v k x y ↦ by fin_cases k <;> simp [map_add] <;> ring
      map_update_smul' := fun v k c x ↦ by fin_cases k <;> simp [map_smul] <;> ring
      map_eq_zero_of_eq' := fun v p q hv hpq ↦ by
        have h01 : v 0 = v 1 := by fin_cases p <;> fin_cases q <;> simp_all
        rw [h01]; ring }
    (‖ci‖ * ‖cj‖)
    (fun v ↦ by
      have h1 : |ci (v 0) * cj (v 1)| ≤ ‖ci‖ * ‖cj‖ * (‖v 0‖ * ‖v 1‖) := by
        rw [abs_mul]
        calc |ci (v 0)| * |cj (v 1)|
            ≤ (‖ci‖ * ‖v 0‖) * (‖cj‖ * ‖v 1‖) :=
              mul_le_mul (ci.le_opNorm _) (cj.le_opNorm _) (abs_nonneg _)
                (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = ‖ci‖ * ‖cj‖ * (‖v 0‖ * ‖v 1‖) := by ring
      have h2 : |ci (v 1) * cj (v 0)| ≤ ‖ci‖ * ‖cj‖ * (‖v 0‖ * ‖v 1‖) := by
        rw [abs_mul]
        calc |ci (v 1)| * |cj (v 0)|
            ≤ (‖ci‖ * ‖v 1‖) * (‖cj‖ * ‖v 0‖) :=
              mul_le_mul (ci.le_opNorm _) (cj.le_opNorm _) (abs_nonneg _)
                (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = ‖ci‖ * ‖cj‖ * (‖v 0‖ * ‖v 1‖) := by ring
      rw [Real.norm_eq_abs]
      change |(2 : ℝ)⁻¹ * (ci (v 0) * cj (v 1) - ci (v 1) * cj (v 0))| ≤ _
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹),
        Fin.prod_univ_two]
      have htri := abs_sub (ci (v 0) * cj (v 1)) (ci (v 1) * cj (v 0))
      linarith)

lemma basisPairForm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (i j : ι)
    (v : Fin 2 → E) :
    basisPairForm b i j v = (2 : ℝ)⁻¹ * (b.coord i (v 0) * b.coord j (v 1) -
      b.coord i (v 1) * b.coord j (v 0)) := rfl

lemma eq_sum_basisPairForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
    (α : E [⋀^Fin 2]→L[ℝ] ℝ) :
    α = ∑ i : ι, ∑ j : ι, (α ![b i, b j]) • basisPairForm b i j := by
  ext v
  have hbil : ∀ u w : E,
      α ![u, w] = ∑ i : ι, ∑ j : ι, b.coord i u * b.coord j w * α ![b i, b j] := by
    intro u w
    have h1 : α ![u, w] = ∑ i : ι, b.coord i u * α ![b i, w] := by
      conv_lhs => rw [← b.sum_repr u]
      have hupd : ![∑ i : ι, b.repr u i • b i, w] =
          Function.update ![0, w] 0 (∑ i : ι, b.repr u i • b i) := by
        ext k; fin_cases k <;> rfl
      rw [hupd]
      change α.toMultilinearMap (Function.update ![0, w] 0 (∑ i : ι, b.repr u i • b i)) = _
      rw [α.toMultilinearMap.map_update_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change α (Function.update ![0, w] 0 (b.repr u i • b i)) = _
      rw [α.map_update_smul, smul_eq_mul]
      change b.coord i u * α (Function.update ![0, w] 0 (b i)) = b.coord i u * α ![b i, w]
      congr 2; ext k; fin_cases k <;> rfl
    rw [h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h2 : α ![b i, w] = ∑ j : ι, b.coord j w * α ![b i, b j] := by
      conv_lhs => rw [← b.sum_repr w]
      have hupd : ![b i, ∑ j : ι, b.repr w j • b j] =
          Function.update ![b i, 0] 1 (∑ j : ι, b.repr w j • b j) := by
        ext k; fin_cases k <;> rfl
      rw [hupd]
      change α.toMultilinearMap (Function.update ![b i, 0] 1 (∑ j : ι, b.repr w j • b j)) = _
      rw [α.toMultilinearMap.map_update_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change α (Function.update ![b i, 0] 1 (b.repr w j • b j)) = _
      rw [α.map_update_smul, smul_eq_mul]
      change b.coord j w * α (Function.update ![b i, 0] 1 (b j)) = b.coord j w * α ![b i, b j]
      congr 2; ext k; fin_cases k <;> rfl
    rw [h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hv_eq : v = ![v 0, v 1] := by ext k; fin_cases k <;> rfl
  have hskew : α ![v 1, v 0] = -α ![v 0, v 1] := by
    have := α.map_swap ![v 0, v 1] (show (0 : Fin 2) ≠ 1 by decide)
    have hsw : ![v 0, v 1] ∘ Equiv.swap (0 : Fin 2) 1 = ![v 1, v 0] := by
      ext k; fin_cases k <;> rfl
    simpa [hsw] using this
  simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    basisPairForm_apply]
  have hsplit : ∑ i : ι, ∑ j : ι,
      α ![b i, b j] * ((2 : ℝ)⁻¹ * (b.coord i (v 0) * b.coord j (v 1) -
        b.coord i (v 1) * b.coord j (v 0))) =
      (2 : ℝ)⁻¹ * (∑ i : ι, ∑ j : ι, b.coord i (v 0) * b.coord j (v 1) * α ![b i, b j]) -
      (2 : ℝ)⁻¹ * (∑ i : ι, ∑ j : ι, b.coord i (v 1) * b.coord j (v 0) * α ![b i, b j]) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit, ← hbil (v 0) (v 1), ← hbil (v 1) (v 0), hskew]
  conv_lhs => rw [hv_eq]
  ring

/-- `omegaTilde : M → unLieAlgPi n [⋀^Fin 2]→L[ℝ] ℝ` is `C^∞`. -/
lemma contMDiff_omegaTilde :
    ContMDiff 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, unLieAlgPi n [⋀^Fin 2]→L[ℝ] ℝ) ∞
      (omegaTilde ks f hf hrange) := by
  let b := Module.finBasis ℝ (unLieAlgPi n)
  have heq : omegaTilde ks f hf hrange =
      fun x ↦ ∑ i, ∑ j, (omegaTilde ks f hf hrange x ![b i, b j]) • basisPairForm b i j :=
    funext fun x ↦ eq_sum_basisPairForm b (omegaTilde ks f hf hrange x)
  rw [heq]
  exact ContMDiff.sum fun i _ ↦ ContMDiff.sum fun j _ ↦
    (contMDiff_omegaTilde_apply ks f hf hrange (b i) (b j)).smul contMDiff_const

/-- Continuity of `(x, X) ↦ fderiv ℝ (fun Y ↦ omegaTilde (phiMap x Y)) X` on `M × unLieAlgPi n`. -/
lemma continuous_fderiv_omegaTilde_phiMap :
    Continuous (fun p : M × unLieAlgPi n ↦
      fderiv ℝ (fun Y : unLieAlgPi n ↦ omegaTilde ks f hf hrange (phiMap f hf hrange p.1 Y)) p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, X₀⟩
  let c := chartAt (Fin m → ℂ) x₀
  let g : (Fin m → ℂ) × unLieAlgPi n → unLieAlgPi n [⋀^Fin 2]→L[ℝ] ℝ :=
    fun q ↦ omegaTilde ks f hf hrange (phiMap f hf hrange (c.symm q.1) q.2)
  have hg_cd : ContDiffOn ℝ ∞ g (c.target ×ˢ Set.univ) := by
    rw [← contMDiffOn_iff_contDiffOn]
    have hphi : ContMDiffOn 𝓘(ℝ, (Fin m → ℂ) × unLieAlgPi n) 𝓘(ℝ, Fin m → ℂ) ∞
        (fun q : (Fin m → ℂ) × unLieAlgPi n ↦ phiMap f hf hrange (c.symm q.1) q.2)
        (c.target ×ˢ Set.univ) := by
      intro q hq
      have hnhd_q : c.target ×ˢ (Set.univ : Set (unLieAlgPi n)) ∈ 𝓝 q :=
        (c.open_target.prod isOpen_univ).mem_nhds hq
      refine ContMDiffAt.contMDiffWithinAt ?_
      rw [ContMDiffAt.iff_comp_isImmersionAt (hf.isImmersion.isImmersionAt _)]
      refine ⟨?_, ?_⟩
      · have hc1 : ContinuousOn (fun p : (Fin m → ℂ) × unLieAlgPi n ↦ c.symm p.1) (c.target ×ˢ Set.univ) :=
          c.continuousOn_symm.comp continuousOn_fst (fun p hp ↦ hp.1)
        have hc2 : ContinuousOn (fun p : (Fin m → ℂ) × unLieAlgPi n ↦ expM f hf hrange p.2) (c.target ×ˢ Set.univ) :=
          ((contMDiff_expM f hf hrange).continuous.comp continuous_snd).continuousOn
        have hc_phi : ContinuousOn (fun p : (Fin m → ℂ) × unLieAlgPi n ↦ phiMap f hf hrange (c.symm p.1) p.2)
            (c.target ×ˢ Set.univ) :=
          (eHomeo f hf hrange).symm.continuous.comp_continuousOn
            (((eHomeo f hf hrange).continuous.comp_continuousOn hc1).mul
              ((eHomeo f hf hrange).continuous.comp_continuousOn hc2))
        exact hc_phi.continuousAt hnhd_q
      · have hcomp_pi : ContMDiffOn 𝓘(ℝ, (Fin m → ℂ) × unLieAlgPi n) 𝓘(ℝ, MatPi n) ∞
            (fPi f ∘ fun p : (Fin m → ℂ) × unLieAlgPi n ↦ phiMap f hf hrange (c.symm p.1) p.2)
            (c.target ×ˢ Set.univ) := by
          rw [contMDiffOn_iff_contDiffOn]
          have heq : (fPi f ∘ fun p : (Fin m → ℂ) × unLieAlgPi n ↦ phiMap f hf hrange (c.symm p.1) p.2) =
              fun p : (Fin m → ℂ) × unLieAlgPi n ↦ piMulCLM n (fPi f (c.symm p.1)) (piExp p.2.1) := by
            ext p i j; simp [fPi_phiMap, piMulCLM]
          rw [heq]
          have h1 : ContDiffOn ℝ ∞ (fun p : (Fin m → ℂ) × unLieAlgPi n ↦ fPi f (c.symm p.1))
              (c.target ×ˢ Set.univ) := by
            have hfc : ContDiffOn ℝ ∞ (fPi f ∘ c.symm) c.target :=
              contMDiffOn_iff_contDiffOn.mp ((fPi_contMDiff f hf).comp_contMDiffOn contMDiffOn_chart_symm)
            exact hfc.comp contDiff_fst.contDiffOn (fun p hp ↦ hp.1)
          have h2 : ContDiffOn ℝ ∞ (fun p : (Fin m → ℂ) × unLieAlgPi n ↦ piExp p.2.1)
              (c.target ×ˢ Set.univ) :=
            ((contDiff_piExp n).comp ((unLieAlgPi.valCLM n).contDiff.comp contDiff_snd)).contDiffOn
          exact ((piMulCLM n).contDiff.comp_contDiffOn h1).clm_apply h2
        have heq_f : (f ∘ fun p : (Fin m → ℂ) × unLieAlgPi n ↦ phiMap f hf hrange (c.symm p.1) p.2) =
            (matToPi n).symm ∘ (fPi f ∘ fun p : (Fin m → ℂ) × unLieAlgPi n ↦ phiMap f hf hrange (c.symm p.1) p.2) := by
          ext p i j; simp [fPi]
        rw [heq_f]
        exact (((contMDiff_matToPi_symm n).comp_contMDiffOn hcomp_pi) q hq).contMDiffAt hnhd_q
    exact (contMDiff_omegaTilde ks f hf hrange).comp_contMDiffOn hphi
  have hS_open : IsOpen (c.target ×ˢ (Set.univ : Set (unLieAlgPi n))) :=
    c.open_target.prod isOpen_univ
  have h2le : (1 : ℕ∞ω) ≤ ∞ := by
    change ((1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
    exact WithTop.coe_le_coe.mpr le_top
  have hfd_cont : ContinuousOn (fun q : (Fin m → ℂ) × unLieAlgPi n ↦
      (fderivWithin ℝ g (c.target ×ˢ Set.univ) q).comp
        (ContinuousLinearMap.inr ℝ (Fin m → ℂ) (unLieAlgPi n))) (c.target ×ˢ Set.univ) := by
    have h1 := (ContDiffOn.fderivWithin hg_cd hS_open.uniqueDiffOn (m := 0) (by simp)).continuousOn
    exact h1.clm_comp continuousOn_const
  have hchart_cont : ContinuousAt (fun p : M × unLieAlgPi n ↦ (c p.1, p.2)) (x₀, X₀) :=
    ((c.continuousOn.continuousAt (c.open_source.mem_nhds (mem_chart_source _ _))).comp
      continuous_fst.continuousAt).prodMk continuous_snd.continuousAt
  have hmem : (c x₀, X₀) ∈ c.target ×ˢ (Set.univ : Set (unLieAlgPi n)) :=
    ⟨c.map_source (mem_chart_source _ _), Set.mem_univ _⟩
  have hcomp_cont : ContinuousAt (fun p : M × unLieAlgPi n ↦
      (fderivWithin ℝ g (c.target ×ˢ Set.univ) (c p.1, p.2)).comp
        (ContinuousLinearMap.inr ℝ (Fin m → ℂ) (unLieAlgPi n))) (x₀, X₀) :=
    ContinuousAt.comp (f := fun p : M × unLieAlgPi n ↦ (c p.1, p.2))
      (hfd_cont.continuousAt (hS_open.mem_nhds hmem)) hchart_cont
  refine hcomp_cont.congr ?_
  have hnhd : c.source ×ˢ (Set.univ : Set (unLieAlgPi n)) ∈ 𝓝 (x₀, X₀) :=
    (c.open_source.prod isOpen_univ).mem_nhds ⟨mem_chart_source _ _, Set.mem_univ _⟩
  filter_upwards [hnhd] with ⟨x, X⟩ ⟨hx, _⟩
  have hqx : (c x, X) ∈ c.target ×ˢ (Set.univ : Set (unLieAlgPi n)) := ⟨c.map_source hx, Set.mem_univ _⟩
  have hgd : DifferentiableAt ℝ g (c x, X) :=
    ((hg_cd (c x, X) hqx).differentiableWithinAt (by simp)).differentiableAt (hS_open.mem_nhds hqx)
  have hfd_eq : fderivWithin ℝ g (c.target ×ˢ Set.univ) (c x, X) = fderiv ℝ g (c x, X) :=
    fderivWithin_of_isOpen hS_open hqx
  rw [hfd_eq]
  have hins : HasFDerivAt (fun Y : unLieAlgPi n ↦ (c x, Y))
      (ContinuousLinearMap.inr ℝ (Fin m → ℂ) (unLieAlgPi n)) X :=
    (hasFDerivAt_const (c x) X).prodMk (hasFDerivAt_id X)
  have hcomp_d := hgd.hasFDerivAt.comp X hins
  have hfun_eq : (g ∘ fun Y : unLieAlgPi n ↦ (c x, Y)) =
      fun Y : unLieAlgPi n ↦ omegaTilde ks f hf hrange (phiMap f hf hrange x Y) := by
    ext Y v; simp [g, c.left_inv hx]
  rw [hfun_eq] at hcomp_d
  exact hcomp_d.fderiv.symm

/-- Left-invariant exterior derivative `d_L α x` of a differential `k`-form on `M`. -/
noncomputable def dL {k : ℕ} (α : M → unLieAlgPi n [⋀^Fin k]→L[ℝ] ℝ) (x : M) :
    unLieAlgPi n [⋀^Fin (k + 1)]→L[ℝ] ℝ :=
  extDeriv (fun X : unLieAlgPi n ↦ (α (phiMap f hf hrange x X)).compContinuousLinearMap (expLeftDeriv X)) 0

/-- Closedness of the left-trivialized Kähler 2-form: `d_L ω̃ x = 0` for all `x : M`. -/
lemma dL_omegaTilde_eq_zero (x : M) :
    dL f hf hrange (omegaTilde ks f hf hrange) x = 0 := by
  have h := extDeriv_pullback_kahler_eq_zero ks f hf hrange (phiMap f hf hrange x)
    (contMDiff_phiMap f hf hrange x) 0
  have heq : ∀ X : unLieAlgPi n,
      (omegaTilde ks f hf hrange (phiMap f hf hrange x X)).compContinuousLinearMap
        ((L_inv f hf hrange (phiMap f hf hrange x X)).comp
          (((coordToTangent (phiMap f hf hrange x X)).symm.toContinuousLinearMap).comp
            (mfderiv 𝓘(ℝ, unLieAlgPi n) 𝓘(ℝ, Fin m → ℂ) (phiMap f hf hrange x) X))) =
      (omegaTilde ks f hf hrange (phiMap f hf hrange x X)).compContinuousLinearMap
        (expLeftDeriv X) := by
    intro X
    ext v
    change omegaTilde ks f hf hrange (phiMap f hf hrange x X)
        (fun i ↦ L_inv f hf hrange (phiMap f hf hrange x X)
          ((coordToTangent (phiMap f hf hrange x X)).symm
            (mfderiv 𝓘(ℝ, unLieAlgPi n) 𝓘(ℝ, Fin m → ℂ) (phiMap f hf hrange x) X (v i)))) =
      omegaTilde ks f hf hrange (phiMap f hf hrange x X) (fun i ↦ expLeftDeriv X (v i))
    congr 1; funext i
    let wi : unLieAlgPi n := v i
    change L_inv f hf hrange (phiMap f hf hrange x X)
        ((coordToTangent (phiMap f hf hrange x X)).symm
          (mfderiv 𝓘(ℝ, unLieAlgPi n) 𝓘(ℝ, Fin m → ℂ) (phiMap f hf hrange x) X wi)) =
      expLeftDeriv X wi
    rw [coordToTangent_symm_mfderiv_phiMap]
    change (L_equiv f hf hrange (phiMap f hf hrange x X)).symm
        (L_equiv f hf hrange (phiMap f hf hrange x X) (expLeftDeriv X wi)) = _
    exact (L_equiv f hf hrange (phiMap f hf hrange x X)).symm_apply_apply (expLeftDeriv X wi)
  change extDeriv (fun X ↦ (omegaTilde ks f hf hrange (phiMap f hf hrange x X)).compContinuousLinearMap
      (expLeftDeriv X)) 0 = 0
  rw [show (fun X : unLieAlgPi n ↦ (omegaTilde ks f hf hrange (phiMap f hf hrange x X)).compContinuousLinearMap
      (expLeftDeriv X)) =
      (fun X : unLieAlgPi n ↦ (omegaTilde ks f hf hrange (phiMap f hf hrange x X)).compContinuousLinearMap
        ((L_inv f hf hrange (phiMap f hf hrange x X)).comp
          (((coordToTangent (phiMap f hf hrange x X)).symm.toContinuousLinearMap).comp
            (mfderiv 𝓘(ℝ, unLieAlgPi n) 𝓘(ℝ, Fin m → ℂ) (phiMap f hf hrange x) X))))
    from funext fun X ↦ (heq X).symm]
  exact h

/-- Adjoint action `Ad_{x⁻¹} A = fPi(x)ᴴ * A * fPi(x) ∈ unLieAlgPi n`. -/
noncomputable def adInv (x : M) (A : unLieAlgPi n) : unLieAlgPi n :=
  ⟨piMul (piMul (piConjTranspose (fPi f x)) A.1) (fPi f x), by
    change ((Matrix.of (fPi f x))ᴴ * Matrix.of A.1 * Matrix.of (fPi f x))ᴴ =
      -((Matrix.of (fPi f x))ᴴ * Matrix.of A.1 * Matrix.of (fPi f x))
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hA : (Matrix.of A.1)ᴴ = -(Matrix.of A.1) := A.2
    rw [hA, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]⟩

/-- The homotopy integrand 1-form `k_{A,t}(x)(V) = ω̃(exp(t A) * x)(Ad_{x⁻¹} A, V)`. -/
noncomputable def kForm (A : unLieAlgPi n) (t : ℝ) (x : M) : unLieAlgPi n [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (unLieAlgPi n) ℝ (0 : Fin 1)
    (LinearMap.toContinuousLinearMap
      { toFun := fun V ↦
          omegaTilde ks f hf hrange (mulM f hf hrange (expM f hf hrange (t • A)) x)
            ![adInv f x A, V]
        map_add' := fun V₁ V₂ ↦ by
          have hupd : (![adInv f x A, V₁ + V₂] : Fin 2 → unLieAlgPi n) =
              Function.update ![adInv f x A, 0] 1 (V₁ + V₂) := by
            ext k; fin_cases k <;> rfl
          rw [hupd, ContinuousAlternatingMap.map_update_add]
          have h1 : Function.update ![adInv f x A, 0] 1 V₁ = ![adInv f x A, V₁] := by
            ext k; fin_cases k <;> rfl
          have h2 : Function.update ![adInv f x A, 0] 1 V₂ = ![adInv f x A, V₂] := by
            ext k; fin_cases k <;> rfl
          rw [h1, h2]
        map_smul' := fun r V ↦ by
          have hupd : (![adInv f x A, r • V] : Fin 2 → unLieAlgPi n) =
              Function.update ![adInv f x A, 0] 1 (r • V) := by
            ext k; fin_cases k <;> rfl
          rw [hupd, ContinuousAlternatingMap.map_update_smul, smul_eq_mul, RingHom.id_apply]
          congr 2; ext k; fin_cases k <;> rfl })

lemma kForm_apply (A : unLieAlgPi n) (t : ℝ) (x : M) (v : Fin 1 → unLieAlgPi n) :
    kForm ks f hf hrange A t x v =
      omegaTilde ks f hf hrange (mulM f hf hrange (expM f hf hrange (t • A)) x)
        ![adInv f x A, v 0] := rfl

/-- Infinitesimal homotopy identity:
`d/dt (ω̃(exp(t A) * x)(U, V)) = (d_L k_{A,t})(x)(U, V)`. -/
lemma hasDerivAt_omegaTilde_expM_mul (A : unLieAlgPi n) (x : M) (t₀ : ℝ) (U V : unLieAlgPi n) :
    HasDerivAt (fun t : ℝ ↦ omegaTilde ks f hf hrange
        (mulM f hf hrange (expM f hf hrange (t • A)) x) ![U, V])
      (dL f hf hrange (kForm ks f hf hrange A t₀) x ![U, V]) t₀ := by
  let Ψ : ℝ × unLieAlgPi n → M := fun p ↦
    mulM f hf hrange (expM f hf hrange (p.1 • A)) (phiMap f hf hrange x p.2)
  have hΨ_md : ContMDiff 𝓘(ℝ, ℝ × unLieAlgPi n) 𝓘(ℝ, Fin m → ℂ) ∞ Ψ := by
    rw [contMDiff_iff_fPi f hf]
    refine ⟨?_, ?_⟩
    · have hc1 : Continuous (fun p : ℝ × unLieAlgPi n ↦ expM f hf hrange (p.1 • A)) :=
        (contMDiff_expM f hf hrange).continuous.comp (continuous_fst.smul continuous_const)
      have hc2 : Continuous (fun p : ℝ × unLieAlgPi n ↦ phiMap f hf hrange x p.2) :=
        (contMDiff_phiMap f hf hrange x).continuous.comp continuous_snd
      exact (eHomeo f hf hrange).symm.continuous.comp
        (((eHomeo f hf hrange).continuous.comp hc1).mul ((eHomeo f hf hrange).continuous.comp hc2))
    · have heq : fPi f ∘ Ψ = fun p : ℝ × unLieAlgPi n ↦
          piMulCLM n (piExp (p.1 • A.1)) (piMulCLM n (fPi f x) (piExp p.2.1)) := by
        ext p i j
        simp [Ψ, fPi_mulM, fPi_expM, fPi_phiMap, piMulCLM]
      rw [heq, contMDiff_iff_contDiff]
      have h1 : ContDiff ℝ ∞ (fun p : ℝ × unLieAlgPi n ↦ piExp (p.1 • A.1)) :=
        (contDiff_piExp n).comp (contDiff_fst.smul contDiff_const)
      have h2 : ContDiff ℝ ∞ (fun p : ℝ × unLieAlgPi n ↦ piMulCLM n (fPi f x) (piExp p.2.1)) :=
        (piMulCLM n (fPi f x)).contDiff.comp
          ((contDiff_piExp n).comp ((unLieAlgPi.valCLM n).contDiff.comp contDiff_snd))
      exact ((piMulCLM n).contDiff.comp h1).clm_apply h2
  -- Closedness of `Ψ^* ω̃` at `(t₀, 0)`
  have hclosed := extDeriv_pullback_kahler_eq_zero ks f hf hrange Ψ hΨ_md (t₀, 0)
  let β : ℝ × unLieAlgPi n → (ℝ × unLieAlgPi n) [⋀^Fin 2]→L[ℝ] ℝ := fun p ↦
    (omegaTilde ks f hf hrange (Ψ p)).compContinuousLinearMap
      ((L_inv f hf hrange (Ψ p)).comp
        (((coordToTangent (Ψ p)).symm.toContinuousLinearMap).comp
          (mfderiv 𝓘(ℝ, ℝ × unLieAlgPi n) 𝓘(ℝ, Fin m → ℂ) Ψ p)))
  -- Compute the tangent pullback map `T p (s, W) = s • adInv (phiMap x p.2) A + expLeftDeriv p.2 W`
  have hT : ∀ (p : ℝ × unLieAlgPi n) (q : ℝ × unLieAlgPi n),
      L_inv f hf hrange (Ψ p) ((coordToTangent (Ψ p)).symm
        (mfderiv 𝓘(ℝ, ℝ × unLieAlgPi n) 𝓘(ℝ, Fin m → ℂ) Ψ p q)) =
      q.1 • adInv f (phiMap f hf hrange x p.2) A + expLeftDeriv p.2 q.2 := by
    rintro ⟨t, X⟩ ⟨s, W⟩
    -- Compute `mfderiv (fPi ∘ Ψ) (t, X) (s, W)`
    have hcomp_fPi : mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, MatPi n) (fPi f) (Ψ (t, X))
        (mfderiv 𝓘(ℝ, ℝ × unLieAlgPi n) 𝓘(ℝ, Fin m → ℂ) Ψ (t, X) (s, W)) =
        fderiv ℝ (fPi f ∘ Ψ) (t, X) (s, W) := by
      change ((mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, MatPi n) (fPi f) (Ψ (t, X))).comp
        (mfderiv 𝓘(ℝ, ℝ × unLieAlgPi n) 𝓘(ℝ, Fin m → ℂ) Ψ (t, X))) (s, W) = _
      rw [← mfderiv_comp (t, X) ((fPi_contMDiff f hf).mdifferentiable (by simp) _)
          (hΨ_md.mdifferentiable (by simp) (t, X)),
        mfderiv_eq_fderiv]; rfl
    have hline_exp : HasDerivAt (fun r : ℝ ↦ piExp (r • A.1)) (piMul (piExp (t • A.1)) A.1) t := by
      have hshift : (fun r : ℝ ↦ piExp (r • A.1)) =
          fun r : ℝ ↦ piMulCLM n (piExp (t • A.1)) (piExp ((r - t) • A.1)) := by
        ext r i j
        let _ : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
        have hcomm : Commute (Matrix.of (t • A.1)) (Matrix.of ((r - t) • A.1)) := by
          have hs : ∀ c : ℝ, Matrix.of (c • A.1) = c • Matrix.of A.1 := fun c ↦ by ext p q; rfl
          rw [hs, hs]
          exact ((Commute.refl (Matrix.of A.1)).smul_left t).smul_right (r - t)
        have hadd : Matrix.of (r • A.1) = Matrix.of (t • A.1) + Matrix.of ((r - t) • A.1) := by
          ext a b; simp [Pi.smul_apply, Complex.real_smul]; ring
        change (NormedSpace.exp (Matrix.of (r • A.1))) i j =
          (NormedSpace.exp (Matrix.of (t • A.1)) * NormedSpace.exp (Matrix.of ((r - t) • A.1))) i j
        rw [hadd, NormedSpace.exp_add_of_commute hcomm]
      rw [hshift]
      have h1 : HasDerivAt (fun r : ℝ ↦ (r - t) • A.1) A.1 t := by
        simpa using ((hasDerivAt_id t).sub_const t).smul_const A.1
      have h2 : HasFDerivAt (piExp (n := n)) (ContinuousLinearMap.id ℝ (MatPi n)) ((t - t) • A.1) := by
        rw [sub_self, zero_smul]
        have h0 : DifferentiableAt ℝ (piExp (n := n)) 0 :=
          ((contDiff_piExp n).differentiable (by simp)).differentiableAt
        simpa [fderiv_piExp_zero] using h0.hasFDerivAt
      have h3 := (piMulCLM n (piExp (t • A.1))).hasFDerivAt.comp_hasDerivAt t (h2.comp_hasDerivAt t h1)
      simpa [piMulCLM, Function.comp_def] using h3
    have hfd_Ψ : HasFDerivAt (fPi f ∘ Ψ)
        (((piMulCLM n).isBoundedBilinearMap.deriv
          (piMul (piExp (t • A.1)) (fPi f x), piExp X.1)).comp
          ((((piMulCLM n).flip (fPi f x)).comp
              (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
                (piMul (piExp (t • A.1)) A.1))).prodMap
            ((fderiv ℝ (piExp (n := n)) X.1).comp (unLieAlgPi.valCLM n)))) (t, X) := by
      have heq_fPi : fPi f ∘ Ψ = fun p : ℝ × unLieAlgPi n ↦
          piMulCLM n (piMulCLM n (piExp (p.1 • A.1)) (fPi f x)) (piExp p.2.1) := by
        ext p i j
        simp [Ψ, fPi_mulM, fPi_expM, fPi_phiMap, piMulCLM]
        change (NormedSpace.exp (Matrix.of (p.1 • A.1)) *
            (Matrix.of (fPi f x) * NormedSpace.exp (Matrix.of p.2.1))) i j =
          ((NormedSpace.exp (Matrix.of (p.1 • A.1)) * Matrix.of (fPi f x)) *
            NormedSpace.exp (Matrix.of p.2.1)) i j
        rw [Matrix.mul_assoc]
      rw [heq_fPi]
      have hleft : HasFDerivAt (fun r : ℝ ↦ piMulCLM n (piExp (r • A.1)) (fPi f x))
          (((piMulCLM n).flip (fPi f x)).comp
            (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
              (piMul (piExp (t • A.1)) A.1))) t :=
        ((piMulCLM n).flip (fPi f x)).hasFDerivAt.comp t hline_exp.hasFDerivAt
      have hexpX : DifferentiableAt ℝ (piExp (n := n)) X.1 :=
        ((contDiff_piExp n).differentiable (by simp)).differentiableAt
      have hright : HasFDerivAt (fun Y : unLieAlgPi n ↦ piExp Y.1)
          ((fderiv ℝ (piExp (n := n)) X.1).comp (unLieAlgPi.valCLM n)) X :=
        hexpX.hasFDerivAt.comp X (unLieAlgPi.valCLM n).hasFDerivAt
      have hbil := (piMulCLM n).isBoundedBilinearMap.hasFDerivAt
        (piMul (piExp (t • A.1)) (fPi f x), piExp X.1)
      exact hbil.comp (t, X) (hleft.prodMap (t, X) hright)
    apply unLieAlgPi.ext; ext i j
    change ((Matrix.of (fPi f (Ψ (t, X))))ᴴ *
        Matrix.of (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, MatPi n) (fPi f) (Ψ (t, X))
          (mfderiv 𝓘(ℝ, ℝ × unLieAlgPi n) 𝓘(ℝ, Fin m → ℂ) Ψ (t, X) (s, W)))) i j =
      (s • adInv f (phiMap f hf hrange x X) A + expLeftDeriv X W).1 i j
    rw [hcomp_fPi, hfd_Ψ.fderiv]
    let _ : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
    have hΨstar : (Matrix.of (fPi f (Ψ (t, X))))ᴴ =
        NormedSpace.exp (-(Matrix.of X.1)) * (Matrix.of (fPi f x))ᴴ *
          NormedSpace.exp (-(Matrix.of (t • A.1))) := by
      have hfΨ : Matrix.of (fPi f (Ψ (t, X))) =
          NormedSpace.exp (Matrix.of (t • A.1)) * (Matrix.of (fPi f x) * NormedSpace.exp (Matrix.of X.1)) := by
        ext a b
        change fPi f (mulM f hf hrange (expM f hf hrange (t • A)) (phiMap f hf hrange x X)) a b = _
        rw [fPi_mulM, fPi_expM, fPi_phiMap]
        rfl
      rw [hfΨ, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        ← Matrix.exp_conjTranspose, ← Matrix.exp_conjTranspose,
        show (Matrix.of X.1)ᴴ = -(Matrix.of X.1) from X.2,
        show (Matrix.of (t • A.1))ᴴ = -(Matrix.of (t • A.1)) from (t • A).2, Matrix.mul_assoc]
    have hcancel_t : NormedSpace.exp (-(Matrix.of (t • A.1))) * NormedSpace.exp (Matrix.of (t • A.1)) = 1 := by
      rw [← NormedSpace.exp_add_of_commute (Commute.neg_left rfl), neg_add_cancel, NormedSpace.exp_zero]
    have hcancel_x : (Matrix.of (fPi f x))ᴴ * Matrix.of (fPi f x) = 1 := by
      ext a b; exact congr_fun (congr_fun (fPi_unitary f hrange x) a) b
    have hphi_fPi : Matrix.of (fPi f (phiMap f hf hrange x X)) =
        Matrix.of (fPi f x) * NormedSpace.exp (Matrix.of X.1) := by
      ext a b
      change fPi f (phiMap f hf hrange x X) a b = _
      rw [fPi_phiMap]
      rfl
    have hphi_star : (Matrix.of (fPi f (phiMap f hf hrange x X)))ᴴ =
        NormedSpace.exp (-(Matrix.of X.1)) * (Matrix.of (fPi f x))ᴴ := by
      rw [hphi_fPi, Matrix.conjTranspose_mul, ← Matrix.exp_conjTranspose,
        show (Matrix.of X.1)ᴴ = -(Matrix.of X.1) from X.2]
    have hderiv_val : Matrix.of ((((piMulCLM n).isBoundedBilinearMap.deriv
          (piMul (piExp (t • A.1)) (fPi f x), piExp X.1)).comp
          ((((piMulCLM n).flip (fPi f x)).comp
              (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
                (piMul (piExp (t • A.1)) A.1))).prodMap
            ((fderiv ℝ (piExp (n := n)) X.1).comp (unLieAlgPi.valCLM n)))) (s, W)) =
        (NormedSpace.exp (Matrix.of (t • A.1)) * Matrix.of (fPi f x)) *
          Matrix.of (fderiv ℝ (piExp (n := n)) X.1 W.1) +
        s • ((NormedSpace.exp (Matrix.of (t • A.1)) * Matrix.of A.1 * Matrix.of (fPi f x)) *
          NormedSpace.exp (Matrix.of X.1)) := by
      have h1 : Matrix.of (s • piMul (piExp (t • A.1)) A.1) =
          s • (NormedSpace.exp (Matrix.of (t • A.1)) * Matrix.of A.1) := by
        ext p q; rfl
      have hLHS : Matrix.of ((((piMulCLM n).isBoundedBilinearMap.deriv
          (piMul (piExp (t • A.1)) (fPi f x), piExp X.1)).comp
          ((((piMulCLM n).flip (fPi f x)).comp
              (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
                (piMul (piExp (t • A.1)) A.1))).prodMap
            ((fderiv ℝ (piExp (n := n)) X.1).comp (unLieAlgPi.valCLM n)))) (s, W)) =
          (NormedSpace.exp (Matrix.of (t • A.1)) * Matrix.of (fPi f x)) *
            Matrix.of (fderiv ℝ (piExp (n := n)) X.1 W.1) +
          (Matrix.of (s • piMul (piExp (t • A.1)) A.1) * Matrix.of (fPi f x)) *
            NormedSpace.exp (Matrix.of X.1) := by
        ext a b; rfl
      rw [hLHS, h1, Matrix.smul_mul, Matrix.smul_mul]
    rw [hΨstar, hderiv_val, mul_add, Matrix.mul_smul]
    have hterm1 : (NormedSpace.exp (-(Matrix.of X.1)) * (Matrix.of (fPi f x))ᴴ *
        NormedSpace.exp (-(Matrix.of (t • A.1)))) *
        (NormedSpace.exp (Matrix.of (t • A.1)) * Matrix.of (fPi f x) *
          Matrix.of (fderiv ℝ (piExp (n := n)) X.1 W.1)) =
        NormedSpace.exp (-(Matrix.of X.1)) * Matrix.of (fderiv ℝ (piExp (n := n)) X.1 W.1) := by
      calc _ = NormedSpace.exp (-(Matrix.of X.1)) * (Matrix.of (fPi f x))ᴴ *
            (NormedSpace.exp (-(Matrix.of (t • A.1))) * NormedSpace.exp (Matrix.of (t • A.1))) *
            Matrix.of (fPi f x) * Matrix.of (fderiv ℝ (piExp (n := n)) X.1 W.1) := by
              simp only [Matrix.mul_assoc]
        _ = NormedSpace.exp (-(Matrix.of X.1)) * ((Matrix.of (fPi f x))ᴴ * Matrix.of (fPi f x)) *
            Matrix.of (fderiv ℝ (piExp (n := n)) X.1 W.1) := by
              rw [hcancel_t, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = NormedSpace.exp (-(Matrix.of X.1)) * Matrix.of (fderiv ℝ (piExp (n := n)) X.1 W.1) := by
              rw [hcancel_x, Matrix.mul_one]
    have hterm2 : (NormedSpace.exp (-(Matrix.of X.1)) * (Matrix.of (fPi f x))ᴴ *
        NormedSpace.exp (-(Matrix.of (t • A.1)))) *
        (NormedSpace.exp (Matrix.of (t • A.1)) * Matrix.of A.1 * Matrix.of (fPi f x) *
          NormedSpace.exp (Matrix.of X.1)) =
        (Matrix.of (fPi f (phiMap f hf hrange x X)))ᴴ * Matrix.of A.1 *
          Matrix.of (fPi f (phiMap f hf hrange x X)) := by
      rw [hphi_star, hphi_fPi]
      calc _ = NormedSpace.exp (-(Matrix.of X.1)) * (Matrix.of (fPi f x))ᴴ *
            (NormedSpace.exp (-(Matrix.of (t • A.1))) * NormedSpace.exp (Matrix.of (t • A.1))) *
            Matrix.of A.1 * Matrix.of (fPi f x) * NormedSpace.exp (Matrix.of X.1) := by
              simp only [Matrix.mul_assoc]
        _ = NormedSpace.exp (-(Matrix.of X.1)) * (Matrix.of (fPi f x))ᴴ * Matrix.of A.1 *
            (Matrix.of (fPi f x) * NormedSpace.exp (Matrix.of X.1)) := by
              rw [hcancel_t, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hterm1, hterm2, add_comm]
    rfl
  -- Now evaluate `0 = extDeriv β (t₀, 0) ![(1, 0), (0, U), (0, V)]`!
  have hβ_eval : ∀ (p : ℝ × unLieAlgPi n) (q₁ q₂ : ℝ × unLieAlgPi n),
      β p ![q₁, q₂] = omegaTilde ks f hf hrange (Ψ p)
        ![q₁.1 • adInv f (phiMap f hf hrange x p.2) A + expLeftDeriv p.2 q₁.2,
          q₂.1 • adInv f (phiMap f hf hrange x p.2) A + expLeftDeriv p.2 q₂.2] := by
    intro p q₁ q₂
    simp only [β, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1; ext k; fin_cases k <;> exact hT p _
  -- Check differentiability of `β` at `(t₀, 0)` (in fact smooth in a chart around `Ψ (t₀, 0)`!)
  have hβ_diff : DifferentiableAt ℝ β (t₀, 0) := by
    let p₀ := Ψ (t₀, 0)
    let c := chartAt (Fin m → ℂ) p₀
    let ψ : ℝ × unLieAlgPi n → (Fin m → ℂ) := c ∘ Ψ
    have hU : IsOpen (Ψ ⁻¹' c.source) := c.open_source.preimage hΨ_md.continuous
    have hp₀ : (t₀, 0) ∈ Ψ ⁻¹' c.source := mem_chart_source _ _
    have hev : β =ᶠ[𝓝 (t₀, 0)] fun y ↦
        (kahlerFormInChart ks.metric ks.hermitian c (ψ y)).compContinuousLinearMap
          (fderiv ℝ ψ y) := by
      filter_upwards [hU.mem_nhds hp₀] with y hy
      ext v
      have hψ_md : MDifferentiableAt 𝓘(ℝ, ℝ × unLieAlgPi n) 𝓘(ℝ, Fin m → ℂ) ψ y :=
        (mdifferentiableAt_atlas (chart_mem_atlas _ _) hy).comp y (hΨ_md.mdifferentiable (by simp) y)
      have hcs_md : MDifferentiableAt 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin m → ℂ) c.symm (ψ y) :=
        mdifferentiableAt_atlas_symm (chart_mem_atlas _ _) (c.map_source hy)
      have hmf : mfderiv 𝓘(ℝ, ℝ × unLieAlgPi n) 𝓘(ℝ, Fin m → ℂ) Ψ y =
          (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin m → ℂ) c.symm (ψ y)).comp
            (mfderiv 𝓘(ℝ, ℝ × unLieAlgPi n) 𝓘(ℝ, Fin m → ℂ) ψ y) := by
        have hevg : Ψ =ᶠ[𝓝 y] c.symm ∘ ψ := by
          filter_upwards [hU.mem_nhds hy] with z hz; exact (c.left_inv hz).symm
        rw [hevg.mfderiv_eq, mfderiv_comp y hcs_md hψ_md]
      have hvec : ∀ i : Fin 2,
          L_equiv f hf hrange (Ψ y) (L_inv f hf hrange (Ψ y)
            ((coordToTangent (Ψ y)).symm (mfderiv 𝓘(ℝ, ℝ × unLieAlgPi n) 𝓘(ℝ, Fin m → ℂ) Ψ y (v i)))) =
          (coordToTangent (c.symm (ψ y))).symm
            (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin m → ℂ) c.symm (ψ y)
              (coordToTangent (ψ y) (fderiv ℝ ψ y (v i)))) := by
        intro i
        change L_equiv f hf hrange (Ψ y) ((L_equiv f hf hrange (Ψ y)).symm
            ((coordToTangent (Ψ y)).symm (mfderiv 𝓘(ℝ, ℝ × unLieAlgPi n) 𝓘(ℝ, Fin m → ℂ) Ψ y (v i)))) = _
        rw [(L_equiv f hf hrange (Ψ y)).apply_symm_apply]
        have h1 := congr_arg (fun L ↦ L (v i)) hmf
        rw [mfderiv_eq_fderiv] at h1
        exact h1
      change kahlerFormAt ks.metric ks.hermitian (Ψ y)
          (fun i ↦ L_equiv f hf hrange (Ψ y) (L_inv f hf hrange (Ψ y)
            ((coordToTangent (Ψ y)).symm (mfderiv 𝓘(ℝ, ℝ × unLieAlgPi n) 𝓘(ℝ, Fin m → ℂ) Ψ y (v i))))) =
        kahlerFormAt ks.metric ks.hermitian (c.symm (ψ y))
          (fun i ↦ (coordToTangent (c.symm (ψ y))).symm
            (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin m → ℂ) c.symm (ψ y)
              (coordToTangent (ψ y) (fderiv ℝ ψ y (v i)))))
      have hcy : c.symm (ψ y) = Ψ y := c.left_inv hy
      rw [funext hvec, hcy]
    rw [hev.differentiableAt_iff]
    have hψ_cd : ContDiffAt ℝ ∞ ψ (t₀, 0) :=
      contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Fin m → ℂ)) (n := ∞) _)
          (mem_chart_source _ _)).comp (t₀, 0) (hΨ_md (t₀, 0)))
    have hω_cd : ContDiffAt ℝ ∞ (kahlerFormInChart ks.metric ks.hermitian c) (ψ (t₀, 0)) :=
      ((contDiffOn_kahlerFormInChart ks p₀) (ψ (t₀, 0)) (c.map_source hp₀)).contDiffAt
        (c.open_target.mem_nhds (c.map_source hp₀))
    have h1 : DifferentiableAt ℝ (fun y ↦ kahlerFormInChart ks.metric ks.hermitian c (ψ y)) (t₀, 0) :=
      (hω_cd.comp (t₀, 0) hψ_cd).differentiableAt (by simp)
    have h2le : (1 : ℕ∞ω) + 1 ≤ ∞ := by
      change ((1 + 1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
      exact WithTop.coe_le_coe.mpr le_top
    have h2 : DifferentiableAt ℝ (fderiv ℝ ψ) (t₀, 0) :=
      (hψ_cd.fderiv_right (m := 1) h2le).differentiableAt one_ne_zero
    exact h1.continuousAlternatingMapCompContinuousLinearMap h2
  have hzero : extDeriv β (t₀, 0) ![(1, 0), (0, U), (0, V)] = 0 := by
    rw [hclosed]; rfl
  rw [extDeriv_apply hβ_diff, Fin.sum_univ_three] at hzero
  -- Simplify the 3 terms of `extDeriv β (t₀, 0) ![(1, 0), (0, U), (0, V)]`
  have hdiff_ev : ∀ v : Fin 2 → ℝ × unLieAlgPi n,
      DifferentiableAt ℝ (fun p ↦ β p v) (t₀, 0) := fun v ↦
    (ContinuousAlternatingMap.apply ℝ (ℝ × unLieAlgPi n) ℝ v).differentiableAt.comp (t₀, 0) hβ_diff
  -- Term 0: `fderiv (fun p ↦ β p ![(0, U), (0, V)]) (t₀, 0) (1, 0)` = derivative in `t`!
  have hterm0_eq : (fun t : ℝ ↦ β (t, 0) ![(0, U), (0, V)]) =
      fun t : ℝ ↦ omegaTilde ks f hf hrange (mulM f hf hrange (expM f hf hrange (t • A)) x) ![U, V] := by
    ext t
    rw [hβ_eval]
    simp only [Ψ, phiMap_zero, zero_smul, zero_add]
    congr 1; ext k; fin_cases k
    · apply unLieAlgPi.ext; ext a b
      simp only [expLeftDeriv, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk, unLieAlgPi.val_zero, neg_zero, fderiv_piExp_zero,
        ContinuousLinearMap.id_apply]
      change (NormedSpace.exp (0 : Matrix (Fin n) (Fin n) ℂ) * Matrix.of U.1) a b = U.1 a b
      simp
    · apply unLieAlgPi.ext; ext a b
      simp only [expLeftDeriv, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk, unLieAlgPi.val_zero, neg_zero, fderiv_piExp_zero,
        ContinuousLinearMap.id_apply]
      change (NormedSpace.exp (0 : Matrix (Fin n) (Fin n) ℂ) * Matrix.of V.1) a b = V.1 a b
      simp
  have ht_deriv : HasDerivAt (fun t : ℝ ↦ omegaTilde ks f hf hrange
      (mulM f hf hrange (expM f hf hrange (t • A)) x) ![U, V])
      (fderiv ℝ (fun p ↦ β p ![(0, U), (0, V)]) (t₀, 0) (1, 0)) t₀ := by
    rw [← hterm0_eq]
    have hcomp := (hdiff_ev ![(0, U), (0, V)]).hasFDerivAt.comp_hasDerivAt t₀
      ((hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ (0 : unLieAlgPi n)))
    simpa [Function.comp_def] using hcomp
  -- Terms 1 & 2 relate to `dL (kForm A t₀) x ![U, V]`!
  let γ : unLieAlgPi n → unLieAlgPi n [⋀^Fin 1]→L[ℝ] ℝ := fun X ↦
    (kForm ks f hf hrange A t₀ (phiMap f hf hrange x X)).compContinuousLinearMap (expLeftDeriv X)
  have hγ_eq : ∀ (X W : unLieAlgPi n), β (t₀, X) ![(1, 0), (0, W)] = γ X ![W] := fun X W ↦ by
    rw [hβ_eval]
    simp only [γ, kForm_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      one_smul, zero_smul, zero_add, map_zero, add_zero, Ψ]
    rfl
  have hγ_diff : DifferentiableAt ℝ γ 0 := by
    -- `γ X` is `ContinuousAlternatingMap.ofSubsingleton ... (W ↦ β (t₀, X) ![(1, 0), (0, W)])`
    let sliceCLM : ((ℝ × unLieAlgPi n) [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (unLieAlgPi n [⋀^Fin 1]→L[ℝ] ℝ) :=
      LinearMap.mkContinuous
        { toFun := fun α ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (unLieAlgPi n) ℝ (0 : Fin 1)
            (LinearMap.toContinuousLinearMap
              { toFun := fun W ↦ α ![(1, 0), (0, W)]
                map_add' := fun W₁ W₂ ↦ by
                  have hupd : (![(1, 0), (0, W₁ + W₂)] : Fin 2 → ℝ × unLieAlgPi n) =
                      Function.update ![(1, 0), (0, 0)] 1 ((0, W₁) + (0, W₂)) := by
                    funext k; fin_cases k
                    · rfl
                    · exact Prod.ext (by simp) rfl
                  rw [hupd, α.map_update_add]
                  have h1 : Function.update (![(1, 0), (0, 0)] : Fin 2 → ℝ × unLieAlgPi n) 1 (0, W₁) =
                      ![(1, 0), (0, W₁)] := by
                    funext k; fin_cases k <;> rfl
                  have h2 : Function.update (![(1, 0), (0, 0)] : Fin 2 → ℝ × unLieAlgPi n) 1 (0, W₂) =
                      ![(1, 0), (0, W₂)] := by
                    funext k; fin_cases k <;> rfl
                  rw [h1, h2]
                map_smul' := fun r W ↦ by
                  have hupd : (![(1, 0), (0, r • W)] : Fin 2 → ℝ × unLieAlgPi n) =
                      Function.update ![(1, 0), (0, 0)] 1 (r • (0, W)) := by
                    funext k; fin_cases k
                    · rfl
                    · exact Prod.ext (by simp) rfl
                  rw [hupd, α.map_update_smul, RingHom.id_apply]
                  have h1 : Function.update (![(1, 0), (0, 0)] : Fin 2 → ℝ × unLieAlgPi n) 1 (0, W) =
                      ![(1, 0), (0, W)] := by
                    funext k; fin_cases k <;> rfl
                  rw [h1] })
          map_add' := fun α₁ α₂ ↦ by ext v; rfl
          map_smul' := fun r α ↦ by ext v; rfl }
        1 (fun α ↦ by
          refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
          have h1 := α.le_opNorm ![(1, (0 : unLieAlgPi n)), ((0 : ℝ), v 0)]
          have hn1 : ‖((1 : ℝ), (0 : unLieAlgPi n))‖ = 1 := by simp [Prod.norm_def]
          have hn2 : ‖((0 : ℝ), v 0)‖ = ‖v 0‖ := by simp [Prod.norm_def]
          simpa [Fin.prod_univ_two, Fin.prod_univ_one, hn1, hn2] using h1)
    have hγ_fun : γ = fun X ↦ sliceCLM (β (t₀, X)) := by
      ext X v
      have hv : v = ![v 0] := by ext k; fin_cases k; rfl
      rw [hv, ← hγ_eq]
      rfl
    rw [hγ_fun]
    exact sliceCLM.differentiableAt.comp 0 (hβ_diff.comp 0
      ((differentiableAt_const t₀).prodMk differentiableAt_id))
  have hdL_val : dL f hf hrange (kForm ks f hf hrange A t₀) x ![U, V] =
      fderiv ℝ (fun p ↦ β p ![(1, 0), (0, V)]) (t₀, 0) (0, U) -
      fderiv ℝ (fun p ↦ β p ![(1, 0), (0, U)]) (t₀, 0) (0, V) := by
    change extDeriv γ 0 ![U, V] = _
    rw [extDeriv_apply hγ_diff, Fin.sum_univ_two]
    have hrm0 : (0 : Fin 2).removeNth ![U, V] = ![V] := by ext k; fin_cases k; rfl
    have hrm1 : (1 : Fin 2).removeNth ![U, V] = ![U] := by ext k; fin_cases k; rfl
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
      Matrix.cons_val_zero, Matrix.cons_val_one, hrm0, hrm1]
    have hslice : ∀ W Z : unLieAlgPi n,
        fderiv ℝ (fun X ↦ γ X ![W]) 0 Z = fderiv ℝ (fun p ↦ β p ![(1, 0), (0, W)]) (t₀, 0) (0, Z) := by
      intro W Z
      have heqW : (fun X ↦ γ X ![W]) = (fun p ↦ β p ![(1, 0), (0, W)]) ∘ (fun X ↦ (t₀, X)) :=
        funext fun X ↦ (hγ_eq X W).symm
      rw [heqW]
      have h1 := (hdiff_ev ![(1, 0), (0, W)]).hasFDerivAt.comp (0 : unLieAlgPi n)
        ((hasFDerivAt_const t₀ (0 : unLieAlgPi n)).prodMk (hasFDerivAt_id (0 : unLieAlgPi n)))
      rw [h1.fderiv]
      simp
    rw [hslice V U, hslice U V, sub_eq_add_neg]
  have hzero' : fderiv ℝ (fun p ↦ β p ![(0, U), (0, V)]) (t₀, 0) (1, 0) -
      fderiv ℝ (fun p ↦ β p ![(1, 0), (0, V)]) (t₀, 0) (0, U) +
      fderiv ℝ (fun p ↦ β p ![(1, 0), (0, U)]) (t₀, 0) (0, V) = 0 := by
    have h0 : (fun p ↦ β p ((0 : Fin 3).removeNth ![(1, 0), (0, U), (0, V)])) =
        fun p ↦ β p ![(0, U), (0, V)] :=
      funext fun p ↦ congr_arg (β p) (by funext k; fin_cases k <;> rfl)
    have h1 : (fun p ↦ β p ((1 : Fin 3).removeNth ![(1, 0), (0, U), (0, V)])) =
        fun p ↦ β p ![(1, 0), (0, V)] :=
      funext fun p ↦ congr_arg (β p) (by funext k; fin_cases k <;> rfl)
    have h2 : (fun p ↦ β p ((2 : Fin 3).removeNth ![(1, 0), (0, U), (0, V)])) =
        fun p ↦ β p ![(1, 0), (0, U)] :=
      funext fun p ↦ congr_arg (β p) (by funext k; fin_cases k <;> rfl)
    have heq : ((-1 : ℤ) ^ (0 : Fin 3).val) •
          fderiv ℝ (fun p ↦ β p ((0 : Fin 3).removeNth ![(1, 0), (0, U), (0, V)])) (t₀, 0)
            (![(1, 0), (0, U), (0, V)] 0) +
        ((-1 : ℤ) ^ (1 : Fin 3).val) •
          fderiv ℝ (fun p ↦ β p ((1 : Fin 3).removeNth ![(1, 0), (0, U), (0, V)])) (t₀, 0)
            (![(1, 0), (0, U), (0, V)] 1) +
        ((-1 : ℤ) ^ (2 : Fin 3).val) •
          fderiv ℝ (fun p ↦ β p ((2 : Fin 3).removeNth ![(1, 0), (0, U), (0, V)])) (t₀, 0)
            (![(1, 0), (0, U), (0, V)] 2) = 0 := hzero
    rw [h0, h1, h2] at heq
    simpa [sub_eq_add_neg] using heq
  have heq_deriv : fderiv ℝ (fun p ↦ β p ![(0, U), (0, V)]) (t₀, 0) (1, 0) =
      dL f hf hrange (kForm ks f hf hrange A t₀) x ![U, V] := by
    rw [hdL_val]; linarith
  rwa [heq_deriv] at ht_deriv

include f hf hrange in
/-- Dimension identity `2 * m = n * n` from the left-trivialization equivalence `L_equiv`. -/
lemma two_mul_m_eq_n_sq (hfinrank : Module.finrank ℝ (unLieAlgPi n) = n * n) :
    2 * m = n * n := by
  have hL := (L_equiv f hf hrange (oneM f hf hrange)).toLinearEquiv.finrank_eq
  rw [hfinrank, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Complex.finrank_real_complex, smul_eq_mul] at hL
  linarith


lemma wedgePow_omegaTilde_ne_zero (x : M) :
    wedgePow (omegaTilde ks f hf hrange x) m ≠ 0 := by
  have hkh : wedgePow (kahlerFormAt ks.metric ks.hermitian x) m ≠ 0 :=
    wedgePow_ne_zero_of_hermitian (metricInCoord ks.metric x)
      (fun u v ↦ ks.metric.symm x (coordToTangent x u) (coordToTangent x v))
      (fun v hv ↦ ks.metric.pos x (coordToTangent x v) hv)
      (ks.hermitian x)
      (kahlerFormAt ks.metric ks.hermitian x)
      (fun u v ↦ rfl)
  intro h0
  apply hkh
  have h1 : (wedgePow (omegaTilde ks f hf hrange x) m).compContinuousLinearMap
      (L_equiv f hf hrange x).symm.toContinuousLinearMap = 0 := by
    rw [h0]; ext v; rfl
  rw [wedgePow_compContinuousLinearMap] at h1
  have heq : (omegaTilde ks f hf hrange x).compContinuousLinearMap
      (L_equiv f hf hrange x).symm.toContinuousLinearMap =
      kahlerFormAt ks.metric ks.hermitian x := by
    ext v
    change kahlerFormAt ks.metric ks.hermitian x
        (fun i ↦ L_equiv f hf hrange x ((L_equiv f hf hrange x).symm (v i))) = _
    simp
  rwa [heq] at h1

lemma differentiableAt_omegaTilde_phiMap (x : M) (X : unLieAlgPi n) :
    DifferentiableAt ℝ (fun Y : unLieAlgPi n ↦
      omegaTilde ks f hf hrange (phiMap f hf hrange x Y)) X := by
  have hcd : ContMDiff 𝓘(ℝ, unLieAlgPi n) 𝓘(ℝ, unLieAlgPi n [⋀^Fin 2]→L[ℝ] ℝ) ∞
      (fun Y : unLieAlgPi n ↦ omegaTilde ks f hf hrange (phiMap f hf hrange x Y)) :=
    (contMDiff_omegaTilde ks f hf hrange).comp (contMDiff_phiMap f hf hrange x)
  exact ((contMDiff_iff_contDiff.mp hcd).differentiable (by simp)).differentiableAt

end Transfer

end Transfer

namespace Homotopy

-- Abstract helpers avoiding unfolding `ContinuousLinearMap.toPseudoMetricSpace` on concrete spaces
lemma clm_intervalIntegral_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → (E →L[ℝ] ℝ)} {a b : ℝ}
    (hf : IntervalIntegrable f MeasureTheory.volume a b) (u : E) :
    (∫ t in a..b, f t) u = ∫ t in a..b, f t u :=
  ((ContinuousLinearMap.apply ℝ ℝ u).intervalIntegral_comp_comm hf).symm

lemma clm_integral_apply {X E : Type*} [MeasurableSpace X] {μ : MeasureTheory.Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : X → (E →L[ℝ] ℝ)} (hf : MeasureTheory.Integrable f μ) (u : E) :
    (∫ x, f x ∂μ) u = ∫ x, f x u ∂μ :=
  ((ContinuousLinearMap.apply ℝ ℝ u).integral_comp_comm hf).symm

lemma continuous_finsetSum_clm2 {X E₁ E₂ F ι : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset ι) (f : ι → X → (E₁ →L[ℝ] (E₂ →L[ℝ] F))) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) :=
  continuous_finsetSum s hf

lemma continuous_smul_clm2 {X E₁ E₂ F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X → ℝ} (hf : Continuous f) (L : E₁ →L[ℝ] (E₂ →L[ℝ] F)) :
    Continuous (fun x ↦ f x • L) :=
  hf.smul continuous_const

lemma continuous_neg_clm2 {X E₁ E₂ F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X → (E₁ →L[ℝ] (E₂ →L[ℝ] F))} (hf : Continuous f) :
    Continuous (fun x ↦ -f x) :=
  hf.neg

lemma continuous_isBoundedBilinearMap_deriv_comp {X E F G : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {B : E × F → G} (hB : IsBoundedBilinearMap ℝ B)
    {f : X → E} {g : X → F} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ hB.deriv (f x, g x)) := by
  have heq : (fun p : E × F ↦ hB.deriv p) = fderiv ℝ B :=
    funext fun p ↦ (hB.hasFDerivAt p).fderiv.symm
  have hfd : Continuous (fderiv ℝ B) := (hB.contDiff (n := ∞)).continuous_fderiv (by simp)
  rw [← heq] at hfd
  exact hfd.comp (hf.prodMk hg)

lemma exists_bound_of_continuous_normed {X G : Type*} [TopologicalSpace X] [NormedAddCommGroup G]
    {K : Set X} (hK : IsCompact K) {f : X → G} (hf : Continuous f) :
    ∃ C, ∀ x ∈ K, ‖f x‖ ≤ C :=
  hK.exists_bound_of_continuousOn hf.continuousOn

lemma exists_bound_of_continuous_clm {X E F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set X} (hK : IsCompact K) {f : X → (E →L[ℝ] F)} (hf : Continuous f) :
    ∃ C, ∀ x ∈ K, ‖f x‖ ≤ C :=
  hK.exists_bound_of_continuousOn hf.continuousOn

lemma continuous_intervalIntegrable_clm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → (E →L[ℝ] F)} (hg : Continuous g) (a b : ℝ) :
    IntervalIntegrable g MeasureTheory.volume a b :=
  hg.intervalIntegrable a b

lemma continuous_aestronglyMeasurable_clm {X E F : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [SecondCountableTopologyEither X (E →L[ℝ] F)]
    {μ : MeasureTheory.Measure X} {g : X → (E →L[ℝ] F)} (hg : Continuous g) :
    MeasureTheory.AEStronglyMeasurable g μ :=
  hg.aestronglyMeasurable

lemma continuousOn_aestronglyMeasurable_clm {X E F : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [SecondCountableTopologyEither X (E →L[ℝ] F)]
    {μ : MeasureTheory.Measure X} {s : Set X} (hs : MeasurableSet s)
    {g : X → (E →L[ℝ] F)} (hg : ContinuousOn g s) :
    MeasureTheory.AEStronglyMeasurable g (μ.restrict s) :=
  hg.aestronglyMeasurable hs

/-- Helper: if a top-degree alternating map vanishes on a spanning tuple, it is identically zero. -/
lemma continuousAlternatingMap_eq_zero_of_apply_basis_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    (b : Fin d → E) (c : Fin d → E → ℝ) (hspan : ∀ x : E, x = ∑ j : Fin d, c j x • b j)
    (α : E [⋀^Fin d]→L[ℝ] ℝ) (hα : α b = 0) : α = 0 := by
  ext v
  have hv : v = fun i ↦ ∑ j ∈ (Finset.univ : Finset (Fin d)), c j (v i) • b j :=
    funext fun i ↦ hspan (v i)
  rw [hv]
  change α.toContinuousMultilinearMap.toMultilinearMap
      (fun i ↦ ∑ j ∈ (Finset.univ : Finset (Fin d)), c j (v i) • b j) = 0
  rw [MultilinearMap.map_sum_finset]
  apply Finset.sum_eq_zero
  intro g _
  have hsmul : α.toContinuousMultilinearMap.toMultilinearMap (fun i ↦ c (g i) (v i) • b (g i)) =
      (∏ i : Fin d, c (g i) (v i)) * α (fun i ↦ b (g i)) := by
    rw [MultilinearMap.map_smul_univ, smul_eq_mul]; rfl
  rw [hsmul]
  by_cases hg : Function.Injective g
  · let σ : Equiv.Perm (Fin d) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)
    have hbg : (fun i ↦ b (g i)) = b ∘ σ := rfl
    rw [hbg]
    have hp := α.toAlternatingMap.map_perm b σ
    change α (b ∘ σ) = (Equiv.Perm.sign σ : ℤ) • α b at hp
    rw [hp, hα, smul_zero, mul_zero]
  · simp only [Function.Injective, not_forall] at hg
    obtain ⟨i, j, hij_eq, hij_ne⟩ := hg
    have h0 : α (fun k ↦ b (g k)) = 0 := α.map_eq_zero_of_eq (fun k ↦ b (g k))
      (i := i) (j := j) (congr_arg b hij_eq) hij_ne
    rw [h0, mul_zero]

/-- Helper: right-invariance of normalized Haar probability measure on a compact second-countable group. -/
lemma isMulRightInvariant_haarMeasure_univ
    {G : Type*} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [CompactSpace G]
    [Group G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] :
    let K : TopologicalSpace.PositiveCompacts G := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
    let μ := MeasureTheory.Measure.haarMeasure K
    MeasureTheory.Measure.IsMulRightInvariant μ := by
  intro K μ
  constructor
  intro g
  let ν := μ.map (· * g)
  have hprob_μ : μ Set.univ = 1 := MeasureTheory.Measure.haarMeasure_self
  have hcont_r : Continuous (fun x : G ↦ x * g) := continuous_id.mul continuous_const
  have hprob_ν : ν Set.univ = 1 := by
    rw [MeasureTheory.Measure.map_apply hcont_r.measurable MeasurableSet.univ, Set.preimage_univ,
      hprob_μ]
  have : MeasureTheory.IsFiniteMeasure ν := ⟨by rw [hprob_ν]; exact ENNReal.one_lt_top⟩
  have : MeasureTheory.Measure.IsMulLeftInvariant ν := by
    constructor
    intro h
    have hcont_l : Continuous (fun x : G ↦ h * x) := continuous_const.mul continuous_id
    change (μ.map (· * g)).map (h * ·) = μ.map (· * g)
    rw [MeasureTheory.Measure.map_map hcont_l.measurable hcont_r.measurable]
    have hassoc : ((fun x : G ↦ h * x) ∘ (fun x : G ↦ x * g)) =
        (fun x : G ↦ x * g) ∘ (fun x : G ↦ h * x) := by
      ext x; exact (mul_assoc h x g).symm
    rw [hassoc, ← MeasureTheory.Measure.map_map hcont_r.measurable hcont_l.measurable,
      MeasureTheory.map_mul_left_eq_self μ h]
  have hsmul := MeasureTheory.Measure.isMulLeftInvariant_eq_smul ν μ
  let c := MeasureTheory.Measure.haarScalarFactor ν μ
  have hc1 : (c : ENNReal) = 1 := by
    have hu := congr_arg (fun m : MeasureTheory.Measure G ↦ m Set.univ) hsmul
    change ν Set.univ = (c : ENNReal) * μ Set.univ at hu
    rw [hprob_ν, hprob_μ, mul_one] at hu
    exact hu.symm
  have hce : c = 1 := NNReal.coe_injective (by exact_mod_cast hc1)
  change ν = μ
  rw [hsmul]
  change c • μ = μ
  rw [hce, one_smul]

-- ============================================================================
-- Modular top-level definitions for the homotopy & Haar-averaging argument
-- ============================================================================

lemma differentiableAt_expLeftDeriv_zero (n : ℕ) :
    DifferentiableAt ℝ (expLeftDeriv (n := n)) 0 := by
  let bf := Module.finBasis ℝ (unLieAlgPi n)
  have hJ_eq : (expLeftDeriv (n := n)) = fun X ↦
      ∑ a, ((bf.coord a).toContinuousLinearMap).smulRight (expLeftDeriv X (bf a)) := by
    ext X W
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
      LinearMap.coe_toContinuousLinearMap']
    conv_lhs => rw [← bf.sum_repr W]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_smul]; rfl
  rw [hJ_eq]
  refine DifferentiableAt.fun_sum fun a _ ↦ ?_
  let smulR : unLieAlgPi n →L[ℝ] (unLieAlgPi n →L[ℝ] unLieAlgPi n) :=
    (ContinuousLinearMap.smulRightL ℝ (unLieAlgPi n) (unLieAlgPi n))
      (bf.coord a).toContinuousLinearMap
  exact smulR.differentiableAt.comp 0 (hasFDerivAt_expLeftDeriv_apply_zero (bf a)).differentiableAt

noncomputable def expM {n : ℕ} {M : Type} [TopologicalSpace M]
    (eHomeo : M ≃ₜ Matrix.unitaryGroup (Fin n) ℂ) (A : unLieAlgPi n) : M :=
  eHomeo.symm ⟨NormedSpace.exp (Matrix.of A.1), exp_mem_unitaryGroup_of_mem_unLieAlgPi A⟩

lemma expM_zero {n : ℕ} {M : Type} [TopologicalSpace M] [Group M]
    (eHomeo : M ≃ₜ Matrix.unitaryGroup (Fin n) ℂ) (he_one : eHomeo 1 = 1) :
    expM eHomeo 0 = 1 := by
  apply eHomeo.injective; apply Subtype.ext
  rw [he_one]
  change (eHomeo (eHomeo.symm ⟨NormedSpace.exp (Matrix.of (0 : unLieAlgPi n).1), _⟩)).1 = 1
  rw [Homeomorph.apply_symm_apply]
  change NormedSpace.exp (0 : Matrix (Fin n) (Fin n) ℂ) = 1
  simp

lemma continuous_expM {n : ℕ} {M : Type} [TopologicalSpace M]
    (eHomeo : M ≃ₜ Matrix.unitaryGroup (Fin n) ℂ) :
    Continuous (expM eHomeo) := by
  refine eHomeo.symm.continuous.comp (Continuous.subtype_mk ?_ _)
  let ofCLM : MatPi n →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hof : Continuous (fun A : unLieAlgPi n ↦ Matrix.of A.1) :=
    ofCLM.continuous.comp (unLieAlgPi.valCLM n).continuous
  have hexp : Continuous (NormedSpace.exp (𝔸 := Matrix (Fin n) (Fin n) ℂ)) := by
    have hball : HasFPowerSeriesOnBall (NormedSpace.exp (𝔸 := Matrix (Fin n) (Fin n) ℂ))
        (NormedSpace.expSeries ℂ (Matrix (Fin n) (Fin n) ℂ)) 0 (⊤ : ENNReal) :=
      NormedSpace.exp_hasFPowerSeriesOnBall
    exact continuous_iff_continuousAt.mpr fun A ↦
      (hball.analyticAt_of_mem (by simp)).continuousAt
  exact hexp.comp hof

lemma expM_add_smul {n : ℕ} {M : Type} [TopologicalSpace M] [Group M]
    (eHomeo : M ≃ₜ Matrix.unitaryGroup (Fin n) ℂ)
    (he_mul : ∀ x y : M, eHomeo (x * y) = eHomeo x * eHomeo y)
    (A : unLieAlgPi n) (t s : ℝ) :
    expM eHomeo ((t + s) • A) = expM eHomeo (t • A) * expM eHomeo (s • A) := by
  apply eHomeo.injective; apply Subtype.ext
  simp only [expM, he_mul, Homeomorph.apply_symm_apply]
  change NormedSpace.exp (Matrix.of ((t + s) • A).1) =
    NormedSpace.exp (Matrix.of (t • A).1) * NormedSpace.exp (Matrix.of (s • A).1)
  let _ : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hs : ∀ c : ℝ, Matrix.of (c • A).1 = c • Matrix.of A.1 := fun c ↦ by ext p q; rfl
  have hcomm : Commute (Matrix.of (t • A).1) (Matrix.of (s • A).1) := by
    rw [hs, hs]
    exact ((Commute.refl (Matrix.of A.1)).smul_left t).smul_right s
  rw [← NormedSpace.exp_add_of_commute hcomm, hs, hs, hs, add_smul]

noncomputable def dLM {n : ℕ} {M : Type} [TopologicalSpace M] [Group M]
    (eHomeo : M ≃ₜ Matrix.unitaryGroup (Fin n) ℂ) {k : ℕ}
    (α : M → unLieAlgPi n [⋀^Fin k]→L[ℝ] ℝ) (x : M) :
    unLieAlgPi n [⋀^Fin (k + 1)]→L[ℝ] ℝ :=
  extDeriv (fun X : unLieAlgPi n ↦ (α (x * expM eHomeo X)).compContinuousLinearMap (expLeftDeriv X)) 0

/-- Step 1: Palais formula for `dLM eHomeo α x v`. -/
lemma dLM_apply {n : ℕ} {M : Type} [TopologicalSpace M] [Group M]
    (eHomeo : M ≃ₜ Matrix.unitaryGroup (Fin n) ℂ) (he_one : eHomeo 1 = 1)
    {k : ℕ} (α : M → unLieAlgPi n [⋀^Fin k]→L[ℝ] ℝ) (x : M)
    (hα : DifferentiableAt ℝ (fun X : unLieAlgPi n ↦ α (x * expM eHomeo X)) 0)
    (v : Fin (k + 1) → unLieAlgPi n) :
    dLM eHomeo α x v = ∑ i : Fin (k + 1), (-1 : ℝ) ^ i.val *
      (fderiv ℝ (fun X : unLieAlgPi n ↦ α (x * expM eHomeo X) (i.removeNth v)) 0 (v i) +
       ∑ j : Fin k, α x (Function.update (i.removeNth v) j
         ((-(2 : ℝ)⁻¹) • unBracketPi (v i) (i.removeNth v j)))) := by
  have hF_diff : DifferentiableAt ℝ
      (fun X : unLieAlgPi n ↦ (α (x * expM eHomeo X)).compContinuousLinearMap (expLeftDeriv X)) 0 :=
    hα.continuousAlternatingMapCompContinuousLinearMap (differentiableAt_expLeftDeriv_zero n)
  rw [show dLM eHomeo α x v =
      extDeriv (fun X ↦ (α (x * expM eHomeo X)).compContinuousLinearMap (expLeftDeriv X)) 0 v from rfl,
    extDeriv_apply hF_diff]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [zsmul_eq_mul]
  push_cast
  congr 1
  have hfun : (fun X : unLieAlgPi n ↦
      ((α (x * expM eHomeo X)).compContinuousLinearMap (expLeftDeriv X)) (i.removeNth v)) =
      fun X : unLieAlgPi n ↦ α (x * expM eHomeo X) (fun j ↦ expLeftDeriv X (i.removeNth v j)) := rfl
  rw [hfun]
  have hg : ∀ j : Fin k, DifferentiableAt ℝ (fun X : unLieAlgPi n ↦ expLeftDeriv X (i.removeNth v j)) 0 :=
    fun j ↦ (hasFDerivAt_expLeftDeriv_apply_zero (i.removeNth v j)).differentiableAt
  rw [fderiv_continuousAlternatingMap_apply_apply hα hg (v i)]
  have hzero_x : x * expM eHomeo 0 = x := by rw [expM_zero eHomeo he_one, mul_one]
  have hJ0 : (fun j : Fin k ↦ expLeftDeriv (0 : unLieAlgPi n) (i.removeNth v j)) = i.removeNth v := by
    ext j; simp [expLeftDeriv_zero]
  rw [hzero_x, hJ0, ← fderiv_continuousAlternatingMap_apply_const_apply hα]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(hasFDerivAt_expLeftDeriv_apply_zero (i.removeNth v j)).fderiv]
  rfl

/-- Step 2: Haar integral of a directional derivative is zero. -/
lemma integral_deriv_eq_zero {n : ℕ} {M : Type} [TopologicalSpace M] [CompactSpace M]
    [Group M] [IsTopologicalGroup M] [MeasurableSpace M] [BorelSpace M]
    (μ : MeasureTheory.Measure M) [MeasureTheory.IsProbabilityMeasure μ]
    [MeasureTheory.Measure.IsMulRightInvariant μ]
    (eHomeo : M ≃ₜ Matrix.unitaryGroup (Fin n) ℂ)
    (he_mul : ∀ x y : M, eHomeo (x * y) = eHomeo x * eHomeo y)
    (he_one : eHomeo 1 = 1)
    (h dh : M → ℝ) (X : unLieAlgPi n)
    (hh : Continuous h) (hdh : Continuous dh)
    (hderiv : ∀ y : M, HasDerivAt (fun t : ℝ ↦ h (y * expM eHomeo (t • X))) (dh y) 0) :
    ∫ y : M, dh y ∂μ = 0 := by
  have hderiv_all : ∀ (y : M) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ h (y * expM eHomeo (s • X))) (dh (y * expM eHomeo (t • X))) t := by
    intro y t
    have hshift : (fun s : ℝ ↦ h (y * expM eHomeo (s • X))) =
        (fun r : ℝ ↦ h ((y * expM eHomeo (t • X)) * expM eHomeo (r • X))) ∘ (fun s : ℝ ↦ s - t) := by
      ext s
      simp only [Function.comp_apply, mul_assoc, ← expM_add_smul eHomeo he_mul, add_sub_cancel]
    rw [hshift]
    have h1 : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := (hasDerivAt_id t).sub_const t
    have h2 : HasDerivAt (fun r : ℝ ↦ h ((y * expM eHomeo (t • X)) * expM eHomeo (r • X)))
        (dh (y * expM eHomeo (t • X))) (t - t) := by
      rw [sub_self]; exact hderiv (y * expM eHomeo (t • X))
    simpa using HasDerivAt.comp (h₂ := fun r ↦ h ((y * expM eHomeo (t • X)) * expM eHomeo (r • X)))
      (h := fun s ↦ s - t) t h2 h1
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ y : M, ‖dh y‖ ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hdh.continuousOn
    exact ⟨C, fun y ↦ hC y (Set.mem_univ y)⟩
  have hF_meas : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      MeasureTheory.AEStronglyMeasurable (fun y : M ↦ h (y * expM eHomeo (t • X))) μ :=
    Filter.Eventually.of_forall fun t ↦
      (hh.comp (continuous_id.mul continuous_const)).aestronglyMeasurable
  have hF_int : MeasureTheory.Integrable (fun y : M ↦ h (y * expM eHomeo ((0 : ℝ) • X))) μ :=
    (hh.comp (continuous_id.mul continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hF'_meas : MeasureTheory.AEStronglyMeasurable
      (fun y : M ↦ dh (y * expM eHomeo ((0 : ℝ) • X))) μ :=
    (hdh.comp (continuous_id.mul continuous_const)).aestronglyMeasurable
  have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun t y ↦ h (y * expM eHomeo (t • X))) (F' := fun t y ↦ dh (y * expM eHomeo (t • X)))
    (bound := fun _ ↦ C) (s := Set.univ) (x₀ := (0 : ℝ)) Filter.univ_mem
    hF_meas hF_int hF'_meas
    (Filter.Eventually.of_forall fun y t _ ↦ hC (y * expM eHomeo (t • X)))
    (MeasureTheory.integrable_const C)
    (Filter.Eventually.of_forall fun y t _ ↦ hderiv_all y t)
  have hconst_int : (fun t : ℝ ↦ ∫ y : M, h (y * expM eHomeo (t • X)) ∂μ) =
      fun _ ↦ ∫ y : M, h y ∂μ :=
    funext fun t ↦ MeasureTheory.integral_mul_right_eq_self h (expM eHomeo (t • X))
  have hd_val : HasDerivAt (fun t : ℝ ↦ ∫ y : M, h (y * expM eHomeo (t • X)) ∂μ)
      (∫ y : M, dh y ∂μ) 0 := by
    simpa [zero_smul, expM_zero eHomeo he_one, mul_one] using hdom.2
  rw [hconst_int] at hd_val
  exact hd_val.unique (hasDerivAt_const (0 : ℝ) (∫ y : M, h y ∂μ))

/-- Step 3a: Exterior derivative of a constant 1-form. -/
lemma dLM_const_oneForm {n : ℕ} {M : Type} [TopologicalSpace M] [Group M]
    (eHomeo : M ≃ₜ Matrix.unitaryGroup (Fin n) ℂ) (he_one : eHomeo 1 = 1)
    (lam : unLieAlgPi n →L[ℝ] ℝ) (x : M) (U V : unLieAlgPi n) :
    dLM eHomeo (fun _ : M ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (unLieAlgPi n) ℝ (0 : Fin 1) lam)
      x ![U, V] = -lam (unBracketPi U V) := by
  let lam1 : unLieAlgPi n [⋀^Fin 1]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.ofSubsingleton ℝ (unLieAlgPi n) ℝ (0 : Fin 1) lam
  rw [dLM_apply eHomeo he_one (fun _ ↦ lam1) x (differentiableAt_const _)]
  rw [Fin.sum_univ_two]
  have hrm0 : (0 : Fin 2).removeNth ![U, V] = ![V] := by ext k; fin_cases k; rfl
  have hrm1 : (1 : Fin 2).removeNth ![U, V] = ![U] := by ext k; fin_cases k; rfl
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, fderiv_const_apply,
    zero_apply, zero_add, Matrix.cons_val_zero,
    Matrix.cons_val_one, hrm0, hrm1, Fin.sum_univ_one]
  change lam ((-(2 : ℝ)⁻¹) • unBracketPi U V) + (-1 : ℝ) * lam ((-(2 : ℝ)⁻¹) • unBracketPi V U) =
    -lam (unBracketPi U V)
  rw [unBracketPi_symm V U, smul_neg, map_neg, map_smul, smul_eq_mul]
  ring

/-- Step 3b: The Haar average `c := ∫ g, omegaTilde g ∂μ` is a Lie algebra 2-cocycle, hence exact. -/
lemma exists_exact_average {n : ℕ} {M : Type} [TopologicalSpace M] [CompactSpace M]
    [Group M] [IsTopologicalGroup M] [MeasurableSpace M] [BorelSpace M]
    (μ : MeasureTheory.Measure M) [MeasureTheory.IsProbabilityMeasure μ]
    [MeasureTheory.Measure.IsMulRightInvariant μ]
    (eHomeo : M ≃ₜ Matrix.unitaryGroup (Fin n) ℂ)
    (he_mul : ∀ x y : M, eHomeo (x * y) = eHomeo x * eHomeo y)
    (he_one : eHomeo 1 = 1)
    (hH2_zero : ∀ c : unLieAlgPi n [⋀^Fin 2]→L[ℝ] ℝ,
      (∀ X Y Z : unLieAlgPi n,
        c ![unBracketPi X Y, Z] + c ![unBracketPi Y Z, X] + c ![unBracketPi Z X, Y] = 0) →
      ∃ lam : unLieAlgPi n →L[ℝ] ℝ, ∀ X Y : unLieAlgPi n, c ![X, Y] = lam (unBracketPi X Y))
    (omegaTilde : M → unLieAlgPi n [⋀^Fin 2]→L[ℝ] ℝ)
    (hω_cont : Continuous omegaTilde)
    (hω_diff : ∀ (x : M) (X : unLieAlgPi n),
      DifferentiableAt ℝ (fun Y : unLieAlgPi n ↦ omegaTilde (x * expM eHomeo Y)) X)
    (hω_fderiv_cont : Continuous (fun p : M × unLieAlgPi n ↦
      fderiv ℝ (fun Y : unLieAlgPi n ↦ omegaTilde (p.1 * expM eHomeo Y)) p.2))
    (hω_closed_phi : ∀ x : M, dLM eHomeo omegaTilde x = 0) :
    ∃ lam1 : unLieAlgPi n [⋀^Fin 1]→L[ℝ] ℝ,
      ∀ x : M, dLM eHomeo (fun _ : M ↦ -lam1) x = ∫ g : M, omegaTilde g ∂μ := by
  let c : unLieAlgPi n [⋀^Fin 2]→L[ℝ] ℝ := ∫ g : M, omegaTilde g ∂μ
  have hω_int : MeasureTheory.Integrable omegaTilde μ :=
    hω_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc_eval : ∀ v : Fin 2 → unLieAlgPi n, c v = ∫ g : M, omegaTilde g v ∂μ := fun v ↦
    (ContinuousAlternatingMap.apply ℝ (unLieAlgPi n) ℝ v).integral_comp_comm hω_int |>.symm
  have hc_cocycle : ∀ X Y Z : unLieAlgPi n,
      c ![unBracketPi X Y, Z] + c ![unBracketPi Y Z, X] + c ![unBracketPi Z X, Y] = 0 := by
    intro X Y Z
    have hpt : ∀ g : M,
        fderiv ℝ (fun W ↦ omegaTilde (g * expM eHomeo W) ![Y, Z]) 0 X -
        fderiv ℝ (fun W ↦ omegaTilde (g * expM eHomeo W) ![X, Z]) 0 Y +
        fderiv ℝ (fun W ↦ omegaTilde (g * expM eHomeo W) ![X, Y]) 0 Z -
        (omegaTilde g ![unBracketPi X Y, Z] + omegaTilde g ![unBracketPi Y Z, X] +
         omegaTilde g ![unBracketPi Z X, Y]) = 0 := by
      intro g
      have h0 : dLM eHomeo omegaTilde g ![X, Y, Z] = 0 := by
        rw [hω_closed_phi g]; rfl
      rw [dLM_apply eHomeo he_one omegaTilde g (hω_diff g 0)] at h0
      rw [Fin.sum_univ_three] at h0
      have hr0 : (0 : Fin 3).removeNth ![X, Y, Z] = ![Y, Z] := by ext k; fin_cases k <;> rfl
      have hr1 : (1 : Fin 3).removeNth ![X, Y, Z] = ![X, Z] := by ext k; fin_cases k <;> rfl
      have hr2 : (2 : Fin 3).removeNth ![X, Y, Z] = ![X, Y] := by ext k; fin_cases k <;> rfl
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, Fin.val_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, hr0, hr1, hr2, Fin.sum_univ_two] at h0
      have hupd0 : ∀ (A B C : unLieAlgPi n),
          Function.update (![A, B] : Fin 2 → unLieAlgPi n) 0 C = ![C, B] := fun A B C ↦ by
        ext k; fin_cases k <;> rfl
      have hupd1 : ∀ (A B C : unLieAlgPi n),
          Function.update (![A, B] : Fin 2 → unLieAlgPi n) 1 C = ![A, C] := fun A B C ↦ by
        ext k; fin_cases k <;> rfl
      have hsm0 : ∀ (r : ℝ) (A B : unLieAlgPi n),
          omegaTilde g ![r • A, B] = r * omegaTilde g ![A, B] := fun r A B ↦ by
        rw [← hupd0 0 B (r • A), ContinuousAlternatingMap.map_update_smul, hupd0, smul_eq_mul]
      have hsm1 : ∀ (r : ℝ) (A B : unLieAlgPi n),
          omegaTilde g ![A, r • B] = r * omegaTilde g ![A, B] := fun r A B ↦ by
        rw [← hupd1 A 0 (r • B), ContinuousAlternatingMap.map_update_smul, hupd1, smul_eq_mul]
      have hsw : ∀ (A B : unLieAlgPi n), omegaTilde g ![A, B] = -omegaTilde g ![B, A] := fun A B ↦ by
        have h := (omegaTilde g).map_swap ![B, A] (show (0 : Fin 2) ≠ 1 by decide)
        have hs : (![B, A] ∘ Equiv.swap (0 : Fin 2) 1) = ![A, B] := by ext k; fin_cases k <;> rfl
        simpa [hs] using h
      simp only [hupd0, hupd1, hsm0, hsm1] at h0
      rw [unBracketPi_symm Y X, unBracketPi_symm Z Y, unBracketPi_symm X Z] at h0
      have hneg0 : ∀ (A B : unLieAlgPi n), omegaTilde g ![-A, B] = -omegaTilde g ![A, B] := fun A B ↦ by
        rw [← neg_one_smul ℝ A, hsm0]; ring
      have hneg1 : ∀ (A B : unLieAlgPi n), omegaTilde g ![A, -B] = -omegaTilde g ![A, B] := fun A B ↦ by
        rw [← neg_one_smul ℝ B, hsm1]; ring
      simp only [hneg0, hneg1] at h0
      rw [hsw Y (unBracketPi Z X), hsw X (unBracketPi Y Z)] at h0
      norm_num at h0
      linarith
    have hdir0 : ∀ (U V W : unLieAlgPi n),
        ∫ g : M, fderiv ℝ (fun T ↦ omegaTilde (g * expM eHomeo T) ![V, W]) 0 U ∂μ = 0 := by
      intro U V W
      refine integral_deriv_eq_zero μ eHomeo he_mul he_one (fun g ↦ omegaTilde g ![V, W])
        (fun g ↦ fderiv ℝ (fun T ↦ omegaTilde (g * expM eHomeo T) ![V, W]) 0 U) U ?_ ?_ ?_
      · exact (ContinuousAlternatingMap.apply ℝ (unLieAlgPi n) ℝ ![V, W]).continuous.comp hω_cont
      · have heq : (fun g : M ↦ fderiv ℝ (fun T ↦ omegaTilde (g * expM eHomeo T) ![V, W]) 0 U) =
            fun g : M ↦ fderiv ℝ (fun T ↦ omegaTilde (g * expM eHomeo T)) 0 U ![V, W] := by
          ext g; exact fderiv_continuousAlternatingMap_apply_const_apply (hω_diff g 0) ![V, W] U
        rw [heq]
        have hmap : Continuous (fun g : M ↦ (g, (0 : unLieAlgPi n))) :=
          continuous_id.prodMk continuous_const
        have h1 : Continuous (fun g : M ↦ fderiv ℝ (fun T ↦ omegaTilde (g * expM eHomeo T)) 0) :=
          hω_fderiv_cont.comp hmap
        have h2 := (ContinuousLinearMap.apply ℝ (unLieAlgPi n [⋀^Fin 2]→L[ℝ] ℝ) U).continuous.comp h1
        exact (ContinuousAlternatingMap.apply ℝ (unLieAlgPi n) ℝ ![V, W]).continuous.comp h2
      · intro g
        have hd : DifferentiableAt ℝ (fun T : unLieAlgPi n ↦ omegaTilde (g * expM eHomeo T) ![V, W]) 0 :=
          (ContinuousAlternatingMap.apply ℝ (unLieAlgPi n) ℝ ![V, W]).differentiableAt.comp 0 (hω_diff g 0)
        have hline : HasDerivAt (fun t : ℝ ↦ t • U) U 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).smul_const U
        have hcomp := (by simpa using hd.hasFDerivAt : HasFDerivAt _ _ ((0 : ℝ) • U)).comp_hasDerivAt 0 hline
        simpa [Function.comp_def] using hcomp
    have hint_c : ∀ (U V : unLieAlgPi n), MeasureTheory.Integrable (fun g : M ↦ omegaTilde g ![U, V]) μ :=
      fun U V ↦ ((ContinuousAlternatingMap.apply ℝ (unLieAlgPi n) ℝ ![U, V]).continuous.comp
        hω_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_d : ∀ (U V W : unLieAlgPi n),
        MeasureTheory.Integrable (fun g : M ↦ fderiv ℝ (fun T ↦ omegaTilde (g * expM eHomeo T) ![V, W]) 0 U) μ := by
      intro U V W
      have heq : (fun g : M ↦ fderiv ℝ (fun T ↦ omegaTilde (g * expM eHomeo T) ![V, W]) 0 U) =
          fun g : M ↦ fderiv ℝ (fun T ↦ omegaTilde (g * expM eHomeo T)) 0 U ![V, W] := by
        ext g; exact fderiv_continuousAlternatingMap_apply_const_apply (hω_diff g 0) ![V, W] U
      rw [heq]
      have hmap : Continuous (fun g : M ↦ (g, (0 : unLieAlgPi n))) :=
        continuous_id.prodMk continuous_const
      have h1 : Continuous (fun g : M ↦ fderiv ℝ (fun T ↦ omegaTilde (g * expM eHomeo T)) 0) :=
        hω_fderiv_cont.comp hmap
      have h2 := (ContinuousLinearMap.apply ℝ (unLieAlgPi n [⋀^Fin 2]→L[ℝ] ℝ) U).continuous.comp h1
      exact ((ContinuousAlternatingMap.apply ℝ (unLieAlgPi n) ℝ ![V, W]).continuous.comp
        h2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hsum0 : ∫ g : M,
        (fderiv ℝ (fun W ↦ omegaTilde (g * expM eHomeo W) ![Y, Z]) 0 X -
         fderiv ℝ (fun W ↦ omegaTilde (g * expM eHomeo W) ![X, Z]) 0 Y +
         fderiv ℝ (fun W ↦ omegaTilde (g * expM eHomeo W) ![X, Y]) 0 Z -
         (omegaTilde g ![unBracketPi X Y, Z] + omegaTilde g ![unBracketPi Y Z, X] +
          omegaTilde g ![unBracketPi Z X, Y])) ∂μ = 0 := by
      simp_rw [hpt]; simp
    have h12 : MeasureTheory.Integrable (fun g : M ↦
        fderiv ℝ (fun W ↦ omegaTilde (g * expM eHomeo W) ![Y, Z]) 0 X -
        fderiv ℝ (fun W ↦ omegaTilde (g * expM eHomeo W) ![X, Z]) 0 Y) μ :=
      (hint_d X Y Z).sub (hint_d Y X Z)
    have h123 : MeasureTheory.Integrable (fun g : M ↦
        fderiv ℝ (fun W ↦ omegaTilde (g * expM eHomeo W) ![Y, Z]) 0 X -
        fderiv ℝ (fun W ↦ omegaTilde (g * expM eHomeo W) ![X, Z]) 0 Y +
        fderiv ℝ (fun W ↦ omegaTilde (g * expM eHomeo W) ![X, Y]) 0 Z) μ :=
      h12.add (hint_d Z X Y)
    have hc12 : MeasureTheory.Integrable (fun g : M ↦
        omegaTilde g ![unBracketPi X Y, Z] + omegaTilde g ![unBracketPi Y Z, X]) μ :=
      (hint_c _ _).add (hint_c _ _)
    have hc123 : MeasureTheory.Integrable (fun g : M ↦
        omegaTilde g ![unBracketPi X Y, Z] + omegaTilde g ![unBracketPi Y Z, X] +
        omegaTilde g ![unBracketPi Z X, Y]) μ :=
      hc12.add (hint_c _ _)
    rw [MeasureTheory.integral_sub h123 hc123,
        MeasureTheory.integral_add h12 (hint_d Z X Y),
        MeasureTheory.integral_sub (hint_d X Y Z) (hint_d Y X Z),
        MeasureTheory.integral_add hc12 (hint_c _ _),
        MeasureTheory.integral_add (hint_c _ _) (hint_c _ _),
        hdir0 X Y Z, hdir0 Y X Z, hdir0 Z X Y] at hsum0
    rw [hc_eval, hc_eval, hc_eval]
    linarith
  obtain ⟨lam, hlam⟩ := hH2_zero c hc_cocycle
  let lam1 : unLieAlgPi n [⋀^Fin 1]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.ofSubsingleton ℝ (unLieAlgPi n) ℝ (0 : Fin 1) lam
  refine ⟨lam1, fun x ↦ ?_⟩
  ext v
  have hv : v = ![v 0, v 1] := by ext k; fin_cases k <;> rfl
  rw [hv]
  have hneg : (fun _ : M ↦ -lam1) =
      fun _ : M ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (unLieAlgPi n) ℝ (0 : Fin 1) (-lam) := by
    ext _ w; rfl
  rw [hneg, dLM_const_oneForm eHomeo he_one (-lam) x (v 0) (v 1)]
  rw [neg_apply, neg_neg]
  exact (hlam (v 0) (v 1)).symm

-- ============================================================================
-- Step 4: Top-level (semireducible) homotopy operator definitions & lemmas
-- ============================================================================

noncomputable def adInvM {n : ℕ} {M : Type} [TopologicalSpace M]
    (eHomeo : M ≃ₜ Matrix.unitaryGroup (Fin n) ℂ) (y : M) (B : unLieAlgPi n) : unLieAlgPi n :=
  ⟨piMul (piMul (piConjTranspose (fun i j ↦ (eHomeo y).1 i j)) B.1)
    (fun i j ↦ (eHomeo y).1 i j), by
    change (((eHomeo y).1)ᴴ * Matrix.of B.1 * (eHomeo y).1)ᴴ =
      -(((eHomeo y).1)ᴴ * Matrix.of B.1 * (eHomeo y).1)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hB : (Matrix.of B.1)ᴴ = -(Matrix.of B.1) := B.2
    rw [hB, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]⟩

noncomputable def kFormM {n : ℕ} {M : Type} [TopologicalSpace M] [Group M]
    (eHomeo : M ≃ₜ Matrix.unitaryGroup (Fin n) ℂ)
    (omegaTilde : M → unLieAlgPi n [⋀^Fin 2]→L[ℝ] ℝ)
    (A : unLieAlgPi n) (t : ℝ) (y : M) : unLieAlgPi n [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (unLieAlgPi n) ℝ (0 : Fin 1)
    (LinearMap.toContinuousLinearMap
      { toFun := fun W ↦ omegaTilde (expM eHomeo (t • A) * y) ![adInvM eHomeo y A, W]
        map_add' := fun W₁ W₂ ↦ by
          have hupd : (![adInvM eHomeo y A, W₁ + W₂] : Fin 2 → unLieAlgPi n) =
              Function.update ![adInvM eHomeo y A, 0] 1 (W₁ + W₂) := by ext k; fin_cases k <;> rfl
          rw [hupd, ContinuousAlternatingMap.map_update_add]
          have h1 : Function.update ![adInvM eHomeo y A, 0] 1 W₁ = ![adInvM eHomeo y A, W₁] := by
            ext k; fin_cases k <;> rfl
          have h2 : Function.update ![adInvM eHomeo y A, 0] 1 W₂ = ![adInvM eHomeo y A, W₂] := by
            ext k; fin_cases k <;> rfl
          rw [h1, h2]
        map_smul' := fun r W ↦ by
          have hupd : (![adInvM eHomeo y A, r • W] : Fin 2 → unLieAlgPi n) =
              Function.update ![adInvM eHomeo y A, 0] 1 (r • W) := by ext k; fin_cases k <;> rfl
          rw [hupd, ContinuousAlternatingMap.map_update_smul, smul_eq_mul, RingHom.id_apply]
          congr 2; ext k; fin_cases k <;> rfl })

noncomputable def kBilinM (n : ℕ) (α : unLieAlgPi n [⋀^Fin 2]→L[ℝ] ℝ) (U : unLieAlgPi n) :
    unLieAlgPi n [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (unLieAlgPi n) ℝ (0 : Fin 1)
    (LinearMap.toContinuousLinearMap
      { toFun := fun W ↦ α ![U, W]
        map_add' := fun W₁ W₂ ↦ by
          have hupd : (![U, W₁ + W₂] : Fin 2 → unLieAlgPi n) =
              Function.update ![U, 0] 1 (W₁ + W₂) := by ext k; fin_cases k <;> rfl
          rw [hupd, α.map_update_add]
          have h1 : Function.update ![U, 0] 1 W₁ = ![U, W₁] := by ext k; fin_cases k <;> rfl
          have h2 : Function.update ![U, 0] 1 W₂ = ![U, W₂] := by ext k; fin_cases k <;> rfl
          rw [h1, h2]
        map_smul' := fun r W ↦ by
          have hupd : (![U, r • W] : Fin 2 → unLieAlgPi n) =
              Function.update ![U, 0] 1 (r • W) := by ext k; fin_cases k <;> rfl
          rw [hupd, α.map_update_smul, smul_eq_mul, RingHom.id_apply]
          congr 2; ext k; fin_cases k <;> rfl })

lemma isBoundedBilinearMap_kBilinM (n : ℕ) :
    IsBoundedBilinearMap ℝ (fun p : (unLieAlgPi n [⋀^Fin 2]→L[ℝ] ℝ) × unLieAlgPi n ↦
      kBilinM n p.1 p.2) where
  add_left := fun α₁ α₂ U ↦ by ext v; rfl
  smul_left := fun r α U ↦ by ext v; rfl
  add_right := fun α U₁ U₂ ↦ by
    ext v
    have hupd : (![U₁ + U₂, v 0] : Fin 2 → unLieAlgPi n) =
        Function.update ![0, v 0] 0 (U₁ + U₂) := by ext k; fin_cases k <;> rfl
    change α ![U₁ + U₂, v 0] = α ![U₁, v 0] + α ![U₂, v 0]
    rw [hupd, α.map_update_add]
    have h1 : Function.update ![0, v 0] 0 U₁ = ![U₁, v 0] := by ext k; fin_cases k <;> rfl
    have h2 : Function.update ![0, v 0] 0 U₂ = ![U₂, v 0] := by ext k; fin_cases k <;> rfl
    rw [h1, h2]
  smul_right := fun r α U ↦ by
    ext v
    have hupd : (![r • U, v 0] : Fin 2 → unLieAlgPi n) =
        Function.update ![0, v 0] 0 (r • U) := by ext k; fin_cases k <;> rfl
    change α ![r • U, v 0] = r * α ![U, v 0]
    rw [hupd, α.map_update_smul, smul_eq_mul]; congr 2; ext k; fin_cases k <;> rfl
  bound := ⟨1, zero_lt_one, fun α U ↦ by
    refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have h1 := α.le_opNorm ![U, v 0]
    simpa [kBilinM, Fin.prod_univ_two, Fin.prod_univ_one, mul_assoc] using h1⟩

noncomputable def projSkewM (n : ℕ) : MatPi n →L[ℝ] unLieAlgPi n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ ⟨((2 : ℝ)⁻¹) • (A - piConjTranspose A), by
        change (((2 : ℝ)⁻¹) • (Matrix.of A - (Matrix.of A)ᴴ))ᴴ =
          -(((2 : ℝ)⁻¹) • (Matrix.of A - (Matrix.of A)ᴴ))
        ext i j
        simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply,
          Matrix.neg_apply, Complex.real_smul, star_mul', star_sub, Complex.star_def,
          Complex.conj_ofReal, Complex.conj_conj]
        ring⟩
      map_add' := fun A B ↦ by
        apply unLieAlgPi.ext; ext i j
        simp only [unLieAlgPi.val_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
          piConjTranspose, Matrix.conjTranspose_apply, Complex.real_smul, Matrix.of_apply, star_add]
        ring
      map_smul' := fun (r : ℝ) A ↦ by
        apply unLieAlgPi.ext; ext i j
        simp only [unLieAlgPi.val_smul, Pi.smul_apply, Pi.sub_apply, piConjTranspose,
          Matrix.conjTranspose_apply, Complex.real_smul, Matrix.of_apply, star_mul',
          Complex.star_def, Complex.conj_ofReal, RingHom.id_apply]
        ring }

lemma projSkewM_coe {n : ℕ} (X : unLieAlgPi n) : projSkewM n X.1 = X := by
  apply unLieAlgPi.ext; ext i j
  have hX : star (X.1 j i) = -X.1 i j := by
    have h := congr_fun (congr_fun X.2 i) j; simpa [Matrix.conjTranspose_apply] using h
  simp only [projSkewM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    Pi.smul_apply, Pi.sub_apply, piConjTranspose, Matrix.conjTranspose_apply, Complex.real_smul,
    Matrix.of_apply]
  rw [hX]; push_cast; ring

noncomputable def piMulCLM_m5 (n : ℕ) : MatPi n →L[ℝ] MatPi n →L[ℝ] MatPi n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ LinearMap.toContinuousLinearMap
        { toFun := fun B ↦ piMul A B
          map_add' := fun B₁ B₂ ↦ by
            ext i j; change (Matrix.of A * (Matrix.of B₁ + Matrix.of B₂)) i j = _
            rw [mul_add]; rfl
          map_smul' := fun (r : ℝ) B ↦ by
            ext i j; change (Matrix.of A * (r • Matrix.of B)) i j = _
            rw [Matrix.mul_smul]; rfl }
      map_add' := fun A₁ A₂ ↦ by
        ext B i j; change ((Matrix.of A₁ + Matrix.of A₂) * Matrix.of B) i j = _
        rw [add_mul]; rfl
      map_smul' := fun (r : ℝ) A ↦ by
        ext B i j; change ((r • Matrix.of A) * Matrix.of B) i j = _
        rw [Matrix.smul_mul]; rfl }

noncomputable def adConjM (n : ℕ) (p : unLieAlgPi n × unLieAlgPi n) : unLieAlgPi n :=
  projSkewM n (piMulCLM_m5 n (piMulCLM_m5 n (piExp (-p.1.1)) p.2.1) (piExp p.1.1))

lemma adInvM_mul_expM {n : ℕ} {M : Type} [TopologicalSpace M] [Group M]
    (eHomeo : M ≃ₜ Matrix.unitaryGroup (Fin n) ℂ)
    (he_mul : ∀ x y : M, eHomeo (x * y) = eHomeo x * eHomeo y)
    (y : M) (X A : unLieAlgPi n) :
    adInvM eHomeo (y * expM eHomeo X) A = adConjM n (X, adInvM eHomeo y A) := by
  rw [← projSkewM_coe (adInvM eHomeo (y * expM eHomeo X) A)]
  congr 1; ext i j
  have heq_yX : (eHomeo (y * expM eHomeo X)).1 = (eHomeo y).1 * NormedSpace.exp (Matrix.of X.1) := by
    simp [he_mul, expM]
  change (((eHomeo (y * expM eHomeo X)).1)ᴴ * Matrix.of A.1 * (eHomeo (y * expM eHomeo X)).1) i j =
    (NormedSpace.exp (Matrix.of (-X.1)) *
      (((eHomeo y).1)ᴴ * Matrix.of A.1 * (eHomeo y).1) *
      NormedSpace.exp (Matrix.of X.1)) i j
  rw [heq_yX, Matrix.conjTranspose_mul, ← Matrix.exp_conjTranspose,
    show (Matrix.of X.1)ᴴ = -(Matrix.of X.1) from X.2]
  have hneg : Matrix.of (-X.1) = -(Matrix.of X.1) := rfl
  rw [hneg]
  simp only [Matrix.mul_assoc]

lemma continuous_adInvM {n : ℕ} {M : Type} [TopologicalSpace M]
    (eHomeo : M ≃ₜ Matrix.unitaryGroup (Fin n) ℂ) :
    Continuous (fun p : M × unLieAlgPi n ↦ adInvM eHomeo p.1 p.2) := by
  have heq : (fun p : M × unLieAlgPi n ↦ adInvM eHomeo p.1 p.2) =
      fun p ↦ projSkewM n (adInvM eHomeo p.1 p.2).1 :=
    funext fun p ↦ (projSkewM_coe _).symm
  rw [heq]
  apply (projSkewM n).continuous.comp
  let toPiCLM : Matrix (Fin n) (Fin n) ℂ →L[ℝ] MatPi n :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A i j ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hU : Continuous (fun y : M ↦ (fun i j ↦ (eHomeo y).1 i j : MatPi n)) :=
    (toPiCLM.continuous.comp continuous_subtype_val).comp eHomeo.continuous
  let starCLM : MatPi n →L[ℝ] MatPi n :=
    LinearMap.toContinuousLinearMap
      { toFun := piConjTranspose
        map_add' := fun A B ↦ by
          ext i j; change (Matrix.of A + Matrix.of B)ᴴ i j = _
          rw [Matrix.conjTranspose_add]; rfl
        map_smul' := fun (r : ℝ) A ↦ by
          ext i j; simp [piConjTranspose, Matrix.conjTranspose_apply, Complex.real_smul, star_mul'] }
  have hUstar : Continuous (fun y : M ↦ piConjTranspose (fun i j ↦ (eHomeo y).1 i j)) :=
    starCLM.continuous.comp hU
  have h1 := (piMulCLM_m5 n).isBoundedBilinearMap.continuous.comp
    ((hUstar.comp continuous_fst).prodMk ((unLieAlgPi.valCLM n).continuous.comp continuous_snd))
  exact (piMulCLM_m5 n).isBoundedBilinearMap.continuous.comp (h1.prodMk (hU.comp continuous_fst))

lemma contDiff_adConjM (n : ℕ) : ContDiff ℝ ∞ (adConjM n) := by
  have hpiExp_cd : ContDiff ℝ ∞ (piExp (n := n)) := by
    let e : Matrix (Fin n) (Fin n) ℂ ≃L[ℂ] MatPi n :=
      LinearEquiv.toContinuousLinearEquiv
        { toFun := fun A i j ↦ A i j
          invFun := fun A ↦ Matrix.of A
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
    have hball : HasFPowerSeriesOnBall (NormedSpace.exp (𝔸 := Matrix (Fin n) (Fin n) ℂ))
        (NormedSpace.expSeries ℂ (Matrix (Fin n) (Fin n) ℂ)) 0 (⊤ : ENNReal) :=
      NormedSpace.exp_hasFPowerSeriesOnBall
    have han : AnalyticOnNhd ℂ (NormedSpace.exp (𝔸 := Matrix (Fin n) (Fin n) ℂ)) Set.univ :=
      fun x _ ↦ hball.analyticAt_of_mem (by simp)
    have hM : ContDiff ℂ ∞ (NormedSpace.exp (𝔸 := Matrix (Fin n) (Fin n) ℂ)) :=
      (contDiffOn_univ.mp (han.contDiffOn uniqueDiffOn_univ)).of_le le_top
    exact (e.contDiff.comp (hM.comp e.symm.contDiff)).restrict_scalars ℝ
  have h1 : ContDiff ℝ ∞ (fun p : unLieAlgPi n × unLieAlgPi n ↦ piExp (-p.1.1)) :=
    hpiExp_cd.comp ((unLieAlgPi.valCLM n).contDiff.comp contDiff_fst).neg
  have h2 : ContDiff ℝ ∞ (fun p : unLieAlgPi n × unLieAlgPi n ↦ p.2.1) :=
    (unLieAlgPi.valCLM n).contDiff.comp contDiff_snd
  have h3 : ContDiff ℝ ∞ (fun p : unLieAlgPi n × unLieAlgPi n ↦ piExp p.1.1) :=
    hpiExp_cd.comp ((unLieAlgPi.valCLM n).contDiff.comp contDiff_fst)
  have h12 : ContDiff ℝ ∞ (fun p : unLieAlgPi n × unLieAlgPi n ↦ piMulCLM_m5 n (piExp (-p.1.1)) p.2.1) :=
    ((piMulCLM_m5 n).contDiff.comp h1).clm_apply h2
  have h123 := ((piMulCLM_m5 n).contDiff.comp h12).clm_apply h3
  exact (projSkewM n).contDiff.comp h123

lemma hasFDerivAt_adConjM_left {n : ℕ} (B X : unLieAlgPi n) :
    HasFDerivAt (fun Y : unLieAlgPi n ↦ adConjM n (Y, B))
      ((fderiv ℝ (adConjM n) (X, B)).comp (ContinuousLinearMap.inl ℝ (unLieAlgPi n) (unLieAlgPi n))) X := by
  have hd : DifferentiableAt ℝ (adConjM n) (X, B) :=
    ((contDiff_adConjM n).differentiable (by simp)).differentiableAt
  have hins : HasFDerivAt (fun Y : unLieAlgPi n ↦ (Y, B))
      (ContinuousLinearMap.inl ℝ (unLieAlgPi n) (unLieAlgPi n)) X :=
    (hasFDerivAt_id X).prodMk (hasFDerivAt_const B X)
  exact hd.hasFDerivAt.comp X hins

noncomputable def kFormDerivM {n : ℕ} {M : Type} [TopologicalSpace M] [Group M]
    (eHomeo : M ≃ₜ Matrix.unitaryGroup (Fin n) ℂ)
    (omegaTilde : M → unLieAlgPi n [⋀^Fin 2]→L[ℝ] ℝ)
    (A : unLieAlgPi n) (t : ℝ) (x : M) (X : unLieAlgPi n) :
    unLieAlgPi n →L[ℝ] (unLieAlgPi n [⋀^Fin 1]→L[ℝ] ℝ) :=
  ((isBoundedBilinearMap_kBilinM n).deriv
    (omegaTilde ((expM eHomeo (t • A) * x) * expM eHomeo X), adConjM n (X, adInvM eHomeo x A))).comp
    ((fderiv ℝ (fun Y : unLieAlgPi n ↦ omegaTilde ((expM eHomeo (t • A) * x) * expM eHomeo Y)) X).prod
      ((fderiv ℝ (adConjM n) (X, adInvM eHomeo x A)).comp
        (ContinuousLinearMap.inl ℝ (unLieAlgPi n) (unLieAlgPi n))))

lemma hasFDerivAt_kFormM {n : ℕ} {M : Type} [TopologicalSpace M] [Group M]
    (eHomeo : M ≃ₜ Matrix.unitaryGroup (Fin n) ℂ)
    (he_mul : ∀ x y : M, eHomeo (x * y) = eHomeo x * eHomeo y)
    (omegaTilde : M → unLieAlgPi n [⋀^Fin 2]→L[ℝ] ℝ)
    (hω_diff : ∀ (x : M) (X : unLieAlgPi n),
      DifferentiableAt ℝ (fun Y : unLieAlgPi n ↦ omegaTilde (x * expM eHomeo Y)) X)
    (A : unLieAlgPi n) (t : ℝ) (x : M) (X : unLieAlgPi n) :
    HasFDerivAt (fun Y : unLieAlgPi n ↦ kFormM eHomeo omegaTilde A t (x * expM eHomeo Y))
      (kFormDerivM eHomeo omegaTilde A t x X) X := by
  have heq : (fun Y : unLieAlgPi n ↦ kFormM eHomeo omegaTilde A t (x * expM eHomeo Y)) =
      (fun p : (unLieAlgPi n [⋀^Fin 2]→L[ℝ] ℝ) × unLieAlgPi n ↦ kBilinM n p.1 p.2) ∘
        (fun Y : unLieAlgPi n ↦
          (omegaTilde ((expM eHomeo (t • A) * x) * expM eHomeo Y), adConjM n (Y, adInvM eHomeo x A))) := by
    ext Y v
    change omegaTilde (expM eHomeo (t • A) * (x * expM eHomeo Y)) ![adInvM eHomeo (x * expM eHomeo Y) A, v 0] =
      omegaTilde ((expM eHomeo (t • A) * x) * expM eHomeo Y) ![adConjM n (Y, adInvM eHomeo x A), v 0]
    rw [mul_assoc, adInvM_mul_expM eHomeo he_mul]
  rw [heq]
  have h1 : HasFDerivAt (fun Y : unLieAlgPi n ↦ omegaTilde ((expM eHomeo (t • A) * x) * expM eHomeo Y))
      (fderiv ℝ (fun Y : unLieAlgPi n ↦ omegaTilde ((expM eHomeo (t • A) * x) * expM eHomeo Y)) X) X :=
    (hω_diff (expM eHomeo (t • A) * x) X).hasFDerivAt
  have h2 := hasFDerivAt_adConjM_left (adInvM eHomeo x A) X
  exact ((isBoundedBilinearMap_kBilinM n).hasFDerivAt _).comp X (h1.prodMk h2)

noncomputable def kValM {n : ℕ} {M : Type} [TopologicalSpace M] [Group M]
    (eHomeo : M ≃ₜ Matrix.unitaryGroup (Fin n) ℂ)
    (omegaTilde : M → unLieAlgPi n [⋀^Fin 2]→L[ℝ] ℝ)
    (A : unLieAlgPi n) (t : ℝ) (y : M) (W : unLieAlgPi n) : ℝ :=
  omegaTilde (expM eHomeo (t • A) * y) ![adInvM eHomeo y A, W]

lemma kValM_add {n : ℕ} {M : Type} [TopologicalSpace M] [Group M]
    (eHomeo : M ≃ₜ Matrix.unitaryGroup (Fin n) ℂ)
    (omegaTilde : M → unLieAlgPi n [⋀^Fin 2]→L[ℝ] ℝ)
    (A : unLieAlgPi n) (t : ℝ) (y : M) (W₁ W₂ : unLieAlgPi n) :
    kValM eHomeo omegaTilde A t y (W₁ + W₂) =
      kValM eHomeo omegaTilde A t y W₁ + kValM eHomeo omegaTilde A t y W₂ := by
  have hupd : (![adInvM eHomeo y A, W₁ + W₂] : Fin 2 → unLieAlgPi n) =
      Function.update ![adInvM eHomeo y A, 0] 1 (W₁ + W₂) := by ext k; fin_cases k <;> rfl
  change omegaTilde (expM eHomeo (t • A) * y) ![adInvM eHomeo y A, W₁ + W₂] = _
  rw [hupd, ContinuousAlternatingMap.map_update_add]
  have h1 : Function.update ![adInvM eHomeo y A, 0] 1 W₁ = ![adInvM eHomeo y A, W₁] := by
    ext k; fin_cases k <;> rfl
  have h2 : Function.update ![adInvM eHomeo y A, 0] 1 W₂ = ![adInvM eHomeo y A, W₂] := by
    ext k; fin_cases k <;> rfl
  rw [h1, h2]; rfl

lemma kValM_smul {n : ℕ} {M : Type} [TopologicalSpace M] [Group M]
    (eHomeo : M ≃ₜ Matrix.unitaryGroup (Fin n) ℂ)
    (omegaTilde : M → unLieAlgPi n [⋀^Fin 2]→L[ℝ] ℝ)
    (A : unLieAlgPi n) (t : ℝ) (y : M) (r : ℝ) (W : unLieAlgPi n) :
    kValM eHomeo omegaTilde A t y (r • W) = r * kValM eHomeo omegaTilde A t y W := by
  have hupd : (![adInvM eHomeo y A, r • W] : Fin 2 → unLieAlgPi n) =
      Function.update ![adInvM eHomeo y A, 0] 1 (r • W) := by ext k; fin_cases k <;> rfl
  change omegaTilde (expM eHomeo (t • A) * y) ![adInvM eHomeo y A, r • W] = _
  rw [hupd, ContinuousAlternatingMap.map_update_smul, smul_eq_mul]
  congr 2; ext k; fin_cases k <;> rfl

noncomputable def kValBilinM {n : ℕ} (W : unLieAlgPi n)
    (α : unLieAlgPi n [⋀^Fin 2]→L[ℝ] ℝ) (B : unLieAlgPi n) : ℝ :=
  α ![B, W]

lemma isBoundedBilinearMap_kValBilinM {n : ℕ} (W : unLieAlgPi n) :
    IsBoundedBilinearMap ℝ (fun p : (unLieAlgPi n [⋀^Fin 2]→L[ℝ] ℝ) × unLieAlgPi n ↦
      kValBilinM W p.1 p.2) where
  add_left := fun _ _ _ ↦ rfl
  smul_left := fun _ _ _ ↦ rfl
  add_right := fun α U₁ U₂ ↦ by
    have hupd : (![U₁ + U₂, W] : Fin 2 → unLieAlgPi n) =
        Function.update ![0, W] 0 (U₁ + U₂) := by ext k; fin_cases k <;> rfl
    change α ![U₁ + U₂, W] = α ![U₁, W] + α ![U₂, W]
    rw [hupd, α.map_update_add]
    have h1 : Function.update ![0, W] 0 U₁ = ![U₁, W] := by ext k; fin_cases k <;> rfl
    have h2 : Function.update ![0, W] 0 U₂ = ![U₂, W] := by ext k; fin_cases k <;> rfl
    rw [h1, h2]
  smul_right := fun r α U ↦ by
    have hupd : (![r • U, W] : Fin 2 → unLieAlgPi n) =
        Function.update ![0, W] 0 (r • U) := by ext k; fin_cases k <;> rfl
    change α ![r • U, W] = r * α ![U, W]
    rw [hupd, α.map_update_smul, smul_eq_mul]; congr 2; ext k; fin_cases k <;> rfl
  bound := ⟨‖W‖ + 1, by positivity, fun α B ↦ by
    have h1 : ‖α ![B, W]‖ ≤ ‖α‖ * (‖B‖ * ‖W‖) := by
      simpa [Fin.prod_univ_two] using α.le_opNorm ![B, W]
    have h2 : ‖α‖ * (‖B‖ * ‖W‖) ≤ (‖W‖ + 1) * ‖α‖ * ‖B‖ := by
      nlinarith [norm_nonneg α, norm_nonneg B]
    exact h1.trans h2⟩

noncomputable def kValDerivM {n : ℕ} {M : Type} [TopologicalSpace M] [Group M]
    (eHomeo : M ≃ₜ Matrix.unitaryGroup (Fin n) ℂ)
    (omegaTilde : M → unLieAlgPi n [⋀^Fin 2]→L[ℝ] ℝ)
    (A : unLieAlgPi n) (t : ℝ) (x : M) (X W : unLieAlgPi n) : unLieAlgPi n →L[ℝ] ℝ :=
  ((isBoundedBilinearMap_kValBilinM W).deriv
    (omegaTilde ((expM eHomeo (t • A) * x) * expM eHomeo X), adConjM n (X, adInvM eHomeo x A))).comp
    ((fderiv ℝ (fun Y : unLieAlgPi n ↦ omegaTilde ((expM eHomeo (t • A) * x) * expM eHomeo Y)) X).prod
      ((fderiv ℝ (adConjM n) (X, adInvM eHomeo x A)).comp
        (ContinuousLinearMap.inl ℝ (unLieAlgPi n) (unLieAlgPi n))))

lemma hasFDerivAt_kValM {n : ℕ} {M : Type} [TopologicalSpace M] [Group M]
    (eHomeo : M ≃ₜ Matrix.unitaryGroup (Fin n) ℂ)
    (he_mul : ∀ x y : M, eHomeo (x * y) = eHomeo x * eHomeo y)
    (omegaTilde : M → unLieAlgPi n [⋀^Fin 2]→L[ℝ] ℝ)
    (hω_diff : ∀ (x : M) (X : unLieAlgPi n),
      DifferentiableAt ℝ (fun Y : unLieAlgPi n ↦ omegaTilde (x * expM eHomeo Y)) X)
    (A : unLieAlgPi n) (t : ℝ) (x : M) (X W : unLieAlgPi n) :
    HasFDerivAt (fun Y : unLieAlgPi n ↦ kValM eHomeo omegaTilde A t (x * expM eHomeo Y) W)
      (kValDerivM eHomeo omegaTilde A t x X W) X := by
  have heq : (fun Y : unLieAlgPi n ↦ kValM eHomeo omegaTilde A t (x * expM eHomeo Y) W) =
      (fun p : (unLieAlgPi n [⋀^Fin 2]→L[ℝ] ℝ) × unLieAlgPi n ↦ kValBilinM W p.1 p.2) ∘
        (fun Y : unLieAlgPi n ↦
          (omegaTilde ((expM eHomeo (t • A) * x) * expM eHomeo Y), adConjM n (Y, adInvM eHomeo x A))) := by
    ext Y
    change omegaTilde (expM eHomeo (t • A) * (x * expM eHomeo Y)) ![adInvM eHomeo (x * expM eHomeo Y) A, W] =
      omegaTilde ((expM eHomeo (t • A) * x) * expM eHomeo Y) ![adConjM n (Y, adInvM eHomeo x A), W]
    rw [mul_assoc, adInvM_mul_expM eHomeo he_mul]
  rw [heq]
  have h1 : HasFDerivAt (fun Y : unLieAlgPi n ↦ omegaTilde ((expM eHomeo (t • A) * x) * expM eHomeo Y))
      (fderiv ℝ (fun Y : unLieAlgPi n ↦ omegaTilde ((expM eHomeo (t • A) * x) * expM eHomeo Y)) X) X :=
    (hω_diff (expM eHomeo (t • A) * x) X).hasFDerivAt
  have h2 := hasFDerivAt_adConjM_left (adInvM eHomeo x A) X
  exact ((isBoundedBilinearMap_kValBilinM W).hasFDerivAt _).comp X (h1.prodMk h2)

lemma continuous_kValM {n : ℕ} {M : Type} [TopologicalSpace M] [Group M] [IsTopologicalGroup M]
    (eHomeo : M ≃ₜ Matrix.unitaryGroup (Fin n) ℂ)
    (omegaTilde : M → unLieAlgPi n [⋀^Fin 2]→L[ℝ] ℝ) (hω_cont : Continuous omegaTilde)
    (W : unLieAlgPi n) :
    Continuous (fun q : (M × unLieAlgPi n) × ℝ ↦ kValM eHomeo omegaTilde q.1.2 q.2 q.1.1 W) := by
  have heq : (fun q : (M × unLieAlgPi n) × ℝ ↦ kValM eHomeo omegaTilde q.1.2 q.2 q.1.1 W) =
      (fun p : (unLieAlgPi n [⋀^Fin 2]→L[ℝ] ℝ) × unLieAlgPi n ↦ kValBilinM W p.1 p.2) ∘
        (fun q : (M × unLieAlgPi n) × ℝ ↦
          (omegaTilde (expM eHomeo (q.2 • q.1.2) * q.1.1), adInvM eHomeo q.1.1 q.1.2)) := by
    ext q; rfl
  rw [heq]
  have h1 : Continuous (fun q : (M × unLieAlgPi n) × ℝ ↦
      omegaTilde (expM eHomeo (q.2 • q.1.2) * q.1.1)) :=
    hω_cont.comp (((continuous_expM eHomeo).comp (continuous_snd.smul
      (continuous_snd.comp continuous_fst))).mul (continuous_fst.comp continuous_fst))
  have h2 : Continuous (fun q : (M × unLieAlgPi n) × ℝ ↦ adInvM eHomeo q.1.1 q.1.2) :=
    (continuous_adInvM eHomeo).comp continuous_fst
  exact (isBoundedBilinearMap_kValBilinM W).continuous.comp (h1.prodMk h2)

lemma continuous_kValDerivM {n : ℕ} {M : Type} [TopologicalSpace M] [Group M] [IsTopologicalGroup M]
    (eHomeo : M ≃ₜ Matrix.unitaryGroup (Fin n) ℂ)
    (omegaTilde : M → unLieAlgPi n [⋀^Fin 2]→L[ℝ] ℝ)
    (hω_cont : Continuous omegaTilde)
    (hω_fderiv_cont : Continuous (fun p : M × unLieAlgPi n ↦
      fderiv ℝ (fun Y : unLieAlgPi n ↦ omegaTilde (p.1 * expM eHomeo Y)) p.2))
    (W : unLieAlgPi n) :
    Continuous (fun q : ((M × unLieAlgPi n) × ℝ) × unLieAlgPi n ↦
      kValDerivM eHomeo omegaTilde q.1.1.2 q.1.2 q.1.1.1 q.2 W) := by
  let base : ((M × unLieAlgPi n) × ℝ) × unLieAlgPi n →
      (unLieAlgPi n [⋀^Fin 2]→L[ℝ] ℝ) × unLieAlgPi n := fun q ↦
    (omegaTilde ((expM eHomeo (q.1.2 • q.1.1.2) * q.1.1.1) * expM eHomeo q.2),
      adConjM n (q.2, adInvM eHomeo q.1.1.1 q.1.1.2))
  have hadInv_q : Continuous (fun q : ((M × unLieAlgPi n) × ℝ) × unLieAlgPi n ↦
      adInvM eHomeo q.1.1.1 q.1.1.2) :=
    (continuous_adInvM eHomeo).comp (continuous_fst.comp continuous_fst)
  have hbase_cont : Continuous base := by
    have h1 : Continuous (fun q : ((M × unLieAlgPi n) × ℝ) × unLieAlgPi n ↦
        omegaTilde ((expM eHomeo (q.1.2 • q.1.1.2) * q.1.1.1) * expM eHomeo q.2)) :=
      hω_cont.comp ((((continuous_expM eHomeo).comp ((continuous_snd.comp continuous_fst).smul
        (continuous_snd.comp (continuous_fst.comp continuous_fst)))).mul
        (continuous_fst.comp (continuous_fst.comp continuous_fst))).mul
        ((continuous_expM eHomeo).comp continuous_snd))
    have h2 : Continuous (fun q : ((M × unLieAlgPi n) × ℝ) × unLieAlgPi n ↦
        adConjM n (q.2, adInvM eHomeo q.1.1.1 q.1.1.2)) :=
      (contDiff_adConjM n).continuous.comp (continuous_snd.prodMk hadInv_q)
    exact h1.prodMk h2
  have hbil_deriv_eq : (fun p : (unLieAlgPi n [⋀^Fin 2]→L[ℝ] ℝ) × unLieAlgPi n ↦
      (isBoundedBilinearMap_kValBilinM W).deriv p) =
      fderiv ℝ (fun p : (unLieAlgPi n [⋀^Fin 2]→L[ℝ] ℝ) × unLieAlgPi n ↦ kValBilinM W p.1 p.2) :=
    funext fun p ↦ ((isBoundedBilinearMap_kValBilinM W).hasFDerivAt p).fderiv.symm
  have hbil_deriv_cont : Continuous (fun q : ((M × unLieAlgPi n) × ℝ) × unLieAlgPi n ↦
      (isBoundedBilinearMap_kValBilinM W).deriv (base q)) := by
    rw [show (fun q ↦ (isBoundedBilinearMap_kValBilinM W).deriv (base q)) =
        (fderiv ℝ (fun p : (unLieAlgPi n [⋀^Fin 2]→L[ℝ] ℝ) × unLieAlgPi n ↦ kValBilinM W p.1 p.2)) ∘ base
      from congr_arg (· ∘ base) hbil_deriv_eq]
    exact (((isBoundedBilinearMap_kValBilinM W).contDiff (n := ∞)).continuous_fderiv (by simp)).comp hbase_cont
  have hf1_cont : Continuous (fun q : ((M × unLieAlgPi n) × ℝ) × unLieAlgPi n ↦
      fderiv ℝ (fun Y : unLieAlgPi n ↦
        omegaTilde ((expM eHomeo (q.1.2 • q.1.1.2) * q.1.1.1) * expM eHomeo Y)) q.2) :=
    hω_fderiv_cont.comp ((((continuous_expM eHomeo).comp ((continuous_snd.comp continuous_fst).smul
      (continuous_snd.comp (continuous_fst.comp continuous_fst)))).mul
      (continuous_fst.comp (continuous_fst.comp continuous_fst))).prodMk continuous_snd)
  have hf2_cont : Continuous (fun q : ((M × unLieAlgPi n) × ℝ) × unLieAlgPi n ↦
      (fderiv ℝ (adConjM n) (q.2, adInvM eHomeo q.1.1.1 q.1.1.2)).comp
        (ContinuousLinearMap.inl ℝ (unLieAlgPi n) (unLieAlgPi n))) := by
    have had_fd : Continuous (fderiv ℝ (adConjM n)) :=
      (contDiff_adConjM n).continuous_fderiv (by simp)
    have harg : Continuous (fun q : ((M × unLieAlgPi n) × ℝ) × unLieAlgPi n ↦
        (q.2, adInvM eHomeo q.1.1.1 q.1.1.2)) :=
      continuous_snd.prodMk hadInv_q
    exact (had_fd.comp harg).clm_comp continuous_const
  have hprod_cont : Continuous (fun q : ((M × unLieAlgPi n) × ℝ) × unLieAlgPi n ↦
      (fderiv ℝ (fun Y : unLieAlgPi n ↦
        omegaTilde ((expM eHomeo (q.1.2 • q.1.1.2) * q.1.1.1) * expM eHomeo Y)) q.2).prod
        ((fderiv ℝ (adConjM n) (q.2, adInvM eHomeo q.1.1.1 q.1.1.2)).comp
          (ContinuousLinearMap.inl ℝ (unLieAlgPi n) (unLieAlgPi n)))) := by
    have heq : (fun q : ((M × unLieAlgPi n) × ℝ) × unLieAlgPi n ↦
        (fderiv ℝ (fun Y : unLieAlgPi n ↦
          omegaTilde ((expM eHomeo (q.1.2 • q.1.1.2) * q.1.1.1) * expM eHomeo Y)) q.2).prod
          ((fderiv ℝ (adConjM n) (q.2, adInvM eHomeo q.1.1.1 q.1.1.2)).comp
            (ContinuousLinearMap.inl ℝ (unLieAlgPi n) (unLieAlgPi n)))) =
        fun q ↦
          (ContinuousLinearMap.inl ℝ (unLieAlgPi n [⋀^Fin 2]→L[ℝ] ℝ) (unLieAlgPi n)).comp
            (fderiv ℝ (fun Y : unLieAlgPi n ↦
              omegaTilde ((expM eHomeo (q.1.2 • q.1.1.2) * q.1.1.1) * expM eHomeo Y)) q.2) +
          (ContinuousLinearMap.inr ℝ (unLieAlgPi n [⋀^Fin 2]→L[ℝ] ℝ) (unLieAlgPi n)).comp
            ((fderiv ℝ (adConjM n) (q.2, adInvM eHomeo q.1.1.1 q.1.1.2)).comp
              (ContinuousLinearMap.inl ℝ (unLieAlgPi n) (unLieAlgPi n))) := by
      funext q; apply ContinuousLinearMap.ext; intro U; simp
    rw [heq]
    exact (continuous_const.clm_comp hf1_cont).add (continuous_const.clm_comp hf2_cont)
  exact hbil_deriv_cont.clm_comp hprod_cont

noncomputable def K_valM {n : ℕ} {M : Type} [TopologicalSpace M] [Group M]
    (eHomeo : M ≃ₜ Matrix.unitaryGroup (Fin n) ℂ)
    (omegaTilde : M → unLieAlgPi n [⋀^Fin 2]→L[ℝ] ℝ)
    (A : unLieAlgPi n) (x : M) (W : unLieAlgPi n) : ℝ :=
  ∫ t in (0 : ℝ)..1, kValM eHomeo omegaTilde A t x W

noncomputable def K_valDerivM {n : ℕ} {M : Type} [TopologicalSpace M] [Group M]
    (eHomeo : M ≃ₜ Matrix.unitaryGroup (Fin n) ℂ)
    (omegaTilde : M → unLieAlgPi n [⋀^Fin 2]→L[ℝ] ℝ)
    (A : unLieAlgPi n) (x : M) (X W : unLieAlgPi n) : unLieAlgPi n →L[ℝ] ℝ :=
  ∫ t in (0 : ℝ)..1, kValDerivM eHomeo omegaTilde A t x X W

lemma K_valM_add {n : ℕ} {M : Type} [TopologicalSpace M] [Group M] [IsTopologicalGroup M]
    (eHomeo : M ≃ₜ Matrix.unitaryGroup (Fin n) ℂ)
    (omegaTilde : M → unLieAlgPi n [⋀^Fin 2]→L[ℝ] ℝ) (hω_cont : Continuous omegaTilde)
    (A : unLieAlgPi n) (x : M) (W₁ W₂ : unLieAlgPi n) :
    K_valM eHomeo omegaTilde A x (W₁ + W₂) =
      K_valM eHomeo omegaTilde A x W₁ + K_valM eHomeo omegaTilde A x W₂ := by
  have hmap : Continuous (fun t : ℝ ↦ ((x, A), t)) := continuous_const.prodMk continuous_id
  have h1 : IntervalIntegrable (fun t : ℝ ↦ kValM eHomeo omegaTilde A t x W₁) MeasureTheory.volume 0 1 :=
    ((continuous_kValM eHomeo omegaTilde hω_cont W₁).comp hmap).intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun t : ℝ ↦ kValM eHomeo omegaTilde A t x W₂) MeasureTheory.volume 0 1 :=
    ((continuous_kValM eHomeo omegaTilde hω_cont W₂).comp hmap).intervalIntegrable 0 1
  simp only [K_valM, kValM_add]
  exact intervalIntegral.integral_add h1 h2

lemma K_valM_smul {n : ℕ} {M : Type} [TopologicalSpace M] [Group M]
    (eHomeo : M ≃ₜ Matrix.unitaryGroup (Fin n) ℂ)
    (omegaTilde : M → unLieAlgPi n [⋀^Fin 2]→L[ℝ] ℝ)
    (A : unLieAlgPi n) (x : M) (r : ℝ) (W : unLieAlgPi n) :
    K_valM eHomeo omegaTilde A x (r • W) = r * K_valM eHomeo omegaTilde A x W := by
  simp only [K_valM, kValM_smul]
  exact intervalIntegral.integral_const_mul r _

lemma hasFDerivAt_K_valM {n : ℕ} {M : Type} [TopologicalSpace M] [Group M] [IsTopologicalGroup M]
    (eHomeo : M ≃ₜ Matrix.unitaryGroup (Fin n) ℂ)
    (he_mul : ∀ x y : M, eHomeo (x * y) = eHomeo x * eHomeo y)
    (omegaTilde : M → unLieAlgPi n [⋀^Fin 2]→L[ℝ] ℝ)
    (hω_cont : Continuous omegaTilde)
    (hω_diff : ∀ (x : M) (X : unLieAlgPi n),
      DifferentiableAt ℝ (fun Y : unLieAlgPi n ↦ omegaTilde (x * expM eHomeo Y)) X)
    (hω_fderiv_cont : Continuous (fun p : M × unLieAlgPi n ↦
      fderiv ℝ (fun Y : unLieAlgPi n ↦ omegaTilde (p.1 * expM eHomeo Y)) p.2))
    (A : unLieAlgPi n) (x : M) (X₀ W : unLieAlgPi n) :
    HasFDerivAt (fun X : unLieAlgPi n ↦ K_valM eHomeo omegaTilde A (x * expM eHomeo X) W)
      (K_valDerivM eHomeo omegaTilde A x X₀ W) X₀ := by
  have hkVal_cont := continuous_kValM eHomeo omegaTilde hω_cont W
  have hkValDeriv_cont := continuous_kValDerivM eHomeo omegaTilde hω_cont hω_fderiv_cont W
  have hcomp_set : IsCompact ((Set.Icc (0 : ℝ) 1) ×ˢ Metric.closedBall X₀ 1) :=
    isCompact_Icc.prod (isCompact_closedBall X₀ 1)
  have hcont_tX : Continuous (fun p : ℝ × unLieAlgPi n ↦
      kValDerivM eHomeo omegaTilde A p.1 x p.2 W) := by
    have hmap : Continuous (fun p : ℝ × unLieAlgPi n ↦ (((x, A), p.1), p.2)) :=
      (continuous_const.prodMk continuous_fst).prodMk continuous_snd
    have h := hkValDeriv_cont.comp hmap
    exact h
  obtain ⟨C, hC⟩ := exists_bound_of_continuous_clm hcomp_set hcont_tX
  have hball : Metric.closedBall X₀ 1 ∈ 𝓝 X₀ := Metric.closedBall_mem_nhds X₀ zero_lt_one
  have hF_meas : ∀ᶠ X in 𝓝 X₀,
      MeasureTheory.AEStronglyMeasurable (fun t : ℝ ↦ kValM eHomeo omegaTilde A t (x * expM eHomeo X) W)
        (MeasureTheory.volume.restrict (Set.uIoc (0 : ℝ) 1)) :=
    Filter.Eventually.of_forall fun X ↦ by
      have hmap : Continuous (fun t : ℝ ↦ ((x * expM eHomeo X, A), t)) :=
        continuous_const.prodMk continuous_id
      have h := hkVal_cont.comp hmap
      exact h.aestronglyMeasurable
  have hF_int : IntervalIntegrable (fun t : ℝ ↦ kValM eHomeo omegaTilde A t (x * expM eHomeo X₀) W)
      MeasureTheory.volume 0 1 := by
    have hmap : Continuous (fun t : ℝ ↦ ((x * expM eHomeo X₀, A), t)) :=
      continuous_const.prodMk continuous_id
    have h := hkVal_cont.comp hmap
    exact h.intervalIntegrable 0 1
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (fun t : ℝ ↦ kValDerivM eHomeo omegaTilde A t x X₀ W)
      (MeasureTheory.volume.restrict (Set.uIoc (0 : ℝ) 1)) := by
    have hmap : Continuous (fun t : ℝ ↦ (t, X₀)) := continuous_id.prodMk continuous_const
    have h := hcont_tX.comp hmap
    exact continuous_aestronglyMeasurable_clm h
  have hbound : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.uIoc (0 : ℝ) 1),
      ∀ X ∈ Metric.closedBall X₀ 1, ‖kValDerivM eHomeo omegaTilde A t x X W‖ ≤ C := by
    refine (MeasureTheory.ae_restrict_mem measurableSet_uIoc).mono fun t ht X hX ↦ ?_
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      exact ⟨ht.1.le, ht.2⟩
    exact hC (t, X) ⟨ht', hX⟩
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le'' hball hF_meas hF_int hF'_meas hbound
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t X _ ↦ hasFDerivAt_kValM eHomeo he_mul omegaTilde hω_diff A t x X W)

lemma integral_dLM_kValM {n : ℕ} {M : Type} [TopologicalSpace M] [Group M] [IsTopologicalGroup M]
    (eHomeo : M ≃ₜ Matrix.unitaryGroup (Fin n) ℂ)
    (he_mul : ∀ x y : M, eHomeo (x * y) = eHomeo x * eHomeo y)
    (he_one : eHomeo 1 = 1)
    (omegaTilde : M → unLieAlgPi n [⋀^Fin 2]→L[ℝ] ℝ)
    (hω_cont : Continuous omegaTilde)
    (hω_diff : ∀ (x : M) (X : unLieAlgPi n),
      DifferentiableAt ℝ (fun Y : unLieAlgPi n ↦ omegaTilde (x * expM eHomeo Y)) X)
    (hω_fderiv_cont : Continuous (fun p : M × unLieAlgPi n ↦
      fderiv ℝ (fun Y : unLieAlgPi n ↦ omegaTilde (p.1 * expM eHomeo Y)) p.2))
    (hω_closed_psi : ∀ (A : unLieAlgPi n) (x : M) (t₀ : ℝ) (U V : unLieAlgPi n),
      HasDerivAt (fun t : ℝ ↦ omegaTilde (expM eHomeo (t • A) * x) ![U, V])
        (dLM eHomeo (kFormM eHomeo omegaTilde A t₀) x ![U, V]) t₀)
    (A : unLieAlgPi n) (x : M) (U V : unLieAlgPi n) :
    (K_valDerivM eHomeo omegaTilde A x 0 V U - K_valDerivM eHomeo omegaTilde A x 0 U V) -
      K_valM eHomeo omegaTilde A x (unBracketPi U V) =
      omegaTilde (expM eHomeo A * x) ![U, V] - omegaTilde x ![U, V] := by
  have hdLM_eq : ∀ t : ℝ, dLM eHomeo (kFormM eHomeo omegaTilde A t) x ![U, V] =
      (kValDerivM eHomeo omegaTilde A t x 0 V U - kValDerivM eHomeo omegaTilde A t x 0 U V) -
        kValM eHomeo omegaTilde A t x (unBracketPi U V) := by
    intro t
    have hkf_diff := (hasFDerivAt_kFormM eHomeo he_mul omegaTilde hω_diff A t x 0).differentiableAt
    rw [dLM_apply eHomeo he_one (kFormM eHomeo omegaTilde A t) x hkf_diff ![U, V]]
    rw [Fin.sum_univ_two]
    have hr0 : (0 : Fin 2).removeNth ![U, V] = ![V] := by ext k; fin_cases k; rfl
    have hr1 : (1 : Fin 2).removeNth ![U, V] = ![U] := by ext k; fin_cases k; rfl
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, hr0, hr1, Fin.sum_univ_one]
    have hu0 : Function.update (![V] : Fin 1 → unLieAlgPi n) 0 ((-(2 : ℝ)⁻¹) • unBracketPi U V) =
        ![(-(2 : ℝ)⁻¹) • unBracketPi U V] := by ext k; fin_cases k; rfl
    have hu1 : Function.update (![U] : Fin 1 → unLieAlgPi n) 0 ((-(2 : ℝ)⁻¹) • unBracketPi V U) =
        ![(-(2 : ℝ)⁻¹) • unBracketPi V U] := by ext k; fin_cases k; rfl
    rw [hu0, hu1]
    have hfdV : fderiv ℝ (fun X ↦ kFormM eHomeo omegaTilde A t (x * expM eHomeo X) ![V]) 0 U =
        kValDerivM eHomeo omegaTilde A t x 0 V U := by
      have h := (hasFDerivAt_kValM eHomeo he_mul omegaTilde hω_diff A t x 0 V).fderiv
      exact congr_arg (fun L : unLieAlgPi n →L[ℝ] ℝ ↦ L U) h
    have hfdU : fderiv ℝ (fun X ↦ kFormM eHomeo omegaTilde A t (x * expM eHomeo X) ![U]) 0 V =
        kValDerivM eHomeo omegaTilde A t x 0 U V := by
      have h := (hasFDerivAt_kValM eHomeo he_mul omegaTilde hω_diff A t x 0 U).fderiv
      exact congr_arg (fun L : unLieAlgPi n →L[ℝ] ℝ ↦ L V) h
    rw [hfdV, hfdU]
    change (kValDerivM eHomeo omegaTilde A t x 0 V U +
        kValM eHomeo omegaTilde A t x ((-(2 : ℝ)⁻¹) • unBracketPi U V)) +
      -(kValDerivM eHomeo omegaTilde A t x 0 U V +
        kValM eHomeo omegaTilde A t x ((-(2 : ℝ)⁻¹) • unBracketPi V U)) = _
    rw [unBracketPi_symm V U, smul_neg, ← neg_smul, kValM_smul, kValM_smul]
    ring
  have hmap4 : Continuous (fun t : ℝ ↦ (((x, A), t), (0 : unLieAlgPi n))) :=
    (continuous_const.prodMk continuous_id).prodMk continuous_const
  have hmap3 : Continuous (fun t : ℝ ↦ ((x, A), t)) := continuous_const.prodMk continuous_id
  have hcont_dV_raw := (continuous_kValDerivM eHomeo omegaTilde hω_cont hω_fderiv_cont V).comp hmap4
  have hcont_dV : Continuous (fun t : ℝ ↦ kValDerivM eHomeo omegaTilde A t x 0 V) := hcont_dV_raw
  have hcont_dU_raw := (continuous_kValDerivM eHomeo omegaTilde hω_cont hω_fderiv_cont U).comp hmap4
  have hcont_dU : Continuous (fun t : ℝ ↦ kValDerivM eHomeo omegaTilde A t x 0 U) := hcont_dU_raw
  have hint_dV : IntervalIntegrable (fun t : ℝ ↦ kValDerivM eHomeo omegaTilde A t x 0 V)
      MeasureTheory.volume 0 1 := continuous_intervalIntegrable_clm hcont_dV 0 1
  have hint_dU : IntervalIntegrable (fun t : ℝ ↦ kValDerivM eHomeo omegaTilde A t x 0 U)
      MeasureTheory.volume 0 1 := continuous_intervalIntegrable_clm hcont_dU 0 1
  have hcont_VU_raw := (ContinuousLinearMap.apply ℝ ℝ U).continuous.comp hcont_dV
  have hcont_VU : Continuous (fun t : ℝ ↦ kValDerivM eHomeo omegaTilde A t x 0 V U) := hcont_VU_raw
  have hcont_UV_raw := (ContinuousLinearMap.apply ℝ ℝ V).continuous.comp hcont_dU
  have hcont_UV : Continuous (fun t : ℝ ↦ kValDerivM eHomeo omegaTilde A t x 0 U V) := hcont_UV_raw
  have hcont_br_raw := (continuous_kValM eHomeo omegaTilde hω_cont (unBracketPi U V)).comp hmap3
  have hcont_br : Continuous (fun t : ℝ ↦ kValM eHomeo omegaTilde A t x (unBracketPi U V)) := hcont_br_raw
  have hint_VU : IntervalIntegrable (fun t : ℝ ↦ kValDerivM eHomeo omegaTilde A t x 0 V U)
      MeasureTheory.volume 0 1 := hcont_VU.intervalIntegrable 0 1
  have hint_UV : IntervalIntegrable (fun t : ℝ ↦ kValDerivM eHomeo omegaTilde A t x 0 U V)
      MeasureTheory.volume 0 1 := hcont_UV.intervalIntegrable 0 1
  have hint_br : IntervalIntegrable (fun t : ℝ ↦ kValM eHomeo omegaTilde A t x (unBracketPi U V))
      MeasureTheory.volume 0 1 := hcont_br.intervalIntegrable 0 1
  have hint_dL : IntervalIntegrable (fun t : ℝ ↦ dLM eHomeo (kFormM eHomeo omegaTilde A t) x ![U, V])
      MeasureTheory.volume 0 1 := by
    simp_rw [hdLM_eq]
    exact (hint_VU.sub hint_UV).sub hint_br
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hω_closed_psi A x t U V) hint_dL
  rw [show K_valDerivM eHomeo omegaTilde A x 0 V U =
      ∫ t in (0 : ℝ)..1, kValDerivM eHomeo omegaTilde A t x 0 V U from clm_intervalIntegral_apply hint_dV U,
    show K_valDerivM eHomeo omegaTilde A x 0 U V =
      ∫ t in (0 : ℝ)..1, kValDerivM eHomeo omegaTilde A t x 0 U V from clm_intervalIntegral_apply hint_dU V,
    K_valM, ← intervalIntegral.integral_sub hint_VU hint_UV,
    ← intervalIntegral.integral_sub (hint_VU.sub hint_UV) hint_br]
  have heq_int : (∫ t in (0 : ℝ)..1,
      (kValDerivM eHomeo omegaTilde A t x 0 V U - kValDerivM eHomeo omegaTilde A t x 0 U V) -
        kValM eHomeo omegaTilde A t x (unBracketPi U V)) =
      ∫ t in (0 : ℝ)..1, dLM eHomeo (kFormM eHomeo omegaTilde A t) x ![U, V] :=
    intervalIntegral.integral_congr fun t _ ↦ (hdLM_eq t).symm
  rw [heq_int]
  simpa [one_smul, zero_smul, expM_zero eHomeo he_one, one_mul] using hftc

lemma continuous_K_valM {n : ℕ} {M : Type} [TopologicalSpace M] [CompactSpace M]
    [SecondCountableTopology M] [Group M] [IsTopologicalGroup M]
    (eHomeo : M ≃ₜ Matrix.unitaryGroup (Fin n) ℂ)
    (omegaTilde : M → unLieAlgPi n [⋀^Fin 2]→L[ℝ] ℝ) (hω_cont : Continuous omegaTilde)
    (W : unLieAlgPi n) :
    Continuous (fun p : unLieAlgPi n × M ↦ K_valM eHomeo omegaTilde p.1 p.2 W) := by
  have hkVal_cont := continuous_kValM eHomeo omegaTilde hω_cont W
  rw [continuous_iff_continuousAt]
  rintro ⟨A₀, x₀⟩
  have hcomp_loc : IsCompact (((Set.univ : Set M) ×ˢ Metric.closedBall A₀ 1) ×ˢ Set.Icc (0 : ℝ) 1) :=
    (isCompact_univ.prod (isCompact_closedBall A₀ 1)).prod isCompact_Icc
  obtain ⟨C, hC⟩ := exists_bound_of_continuous_normed hcomp_loc hkVal_cont
  have hcont_at : ContinuousAt (fun p : unLieAlgPi n × M ↦
      ∫ t in Set.Ioc (0 : ℝ) 1, kValM eHomeo omegaTilde p.1 t p.2 W) (A₀, x₀) := by
    refine MeasureTheory.continuousAt_of_dominated
      (F := fun (p : unLieAlgPi n × M) (t : ℝ) ↦ kValM eHomeo omegaTilde p.1 t p.2 W) (bound := fun _ ↦ C)
      (μ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) ?_ ?_ ?_ ?_
    · exact Filter.Eventually.of_forall fun p ↦ by
        have hmap : Continuous (fun t : ℝ ↦ ((p.2, p.1), t)) := continuous_const.prodMk continuous_id
        have h := hkVal_cont.comp hmap
        exact h.aestronglyMeasurable
    · have hmem : Metric.closedBall A₀ 1 ×ˢ (Set.univ : Set M) ∈ 𝓝 (A₀, x₀) := by
        rw [nhds_prod_eq]
        exact Filter.prod_mem_prod (Metric.closedBall_mem_nhds A₀ zero_lt_one) Filter.univ_mem
      filter_upwards [hmem] with p hp
      refine (MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_
      exact hC ((p.2, p.1), t) ⟨⟨Set.mem_univ _, hp.1⟩, ht.1.le, ht.2⟩
    · exact MeasureTheory.integrable_const C
    · exact Filter.Eventually.of_forall fun t ↦ by
        have hmap : Continuous (fun p : unLieAlgPi n × M ↦ ((p.2, p.1), t)) :=
          (continuous_snd.prodMk continuous_fst).prodMk continuous_const
        have h := hkVal_cont.comp hmap
        exact h.continuousAt
  have heq_int : (fun p : unLieAlgPi n × M ↦ K_valM eHomeo omegaTilde p.1 p.2 W) =
      fun p : unLieAlgPi n × M ↦ ∫ t in Set.Ioc (0 : ℝ) 1, kValM eHomeo omegaTilde p.1 t p.2 W :=
    funext fun p ↦ intervalIntegral.integral_of_le (by norm_num)
  rw [heq_int]; exact hcont_at

lemma continuous_K_valDerivM_zero_apply {n : ℕ} {M : Type} [TopologicalSpace M] [CompactSpace M]
    [SecondCountableTopology M] [Group M] [IsTopologicalGroup M]
    (eHomeo : M ≃ₜ Matrix.unitaryGroup (Fin n) ℂ)
    (omegaTilde : M → unLieAlgPi n [⋀^Fin 2]→L[ℝ] ℝ)
    (hω_cont : Continuous omegaTilde)
    (hω_fderiv_cont : Continuous (fun p : M × unLieAlgPi n ↦
      fderiv ℝ (fun Y : unLieAlgPi n ↦ omegaTilde (p.1 * expM eHomeo Y)) p.2))
    (W U : unLieAlgPi n) :
    Continuous (fun p : unLieAlgPi n × M ↦ K_valDerivM eHomeo omegaTilde p.1 p.2 0 W U) := by
  have hkValDeriv_cont := continuous_kValDerivM eHomeo omegaTilde hω_cont hω_fderiv_cont W
  have hkValDeriv_eval_raw := (ContinuousLinearMap.apply ℝ ℝ U).continuous.comp hkValDeriv_cont
  have hkValDeriv_eval : Continuous (fun q : ((M × unLieAlgPi n) × ℝ) × unLieAlgPi n ↦
      kValDerivM eHomeo omegaTilde q.1.1.2 q.1.2 q.1.1.1 q.2 W U) := hkValDeriv_eval_raw
  have heq_apply : (fun p : unLieAlgPi n × M ↦ K_valDerivM eHomeo omegaTilde p.1 p.2 0 W U) =
      fun p : unLieAlgPi n × M ↦ ∫ t in Set.Ioc (0 : ℝ) 1, kValDerivM eHomeo omegaTilde p.1 t p.2 0 W U := by
    funext p
    have hmap : Continuous (fun t : ℝ ↦ (((p.2, p.1), t), (0 : unLieAlgPi n))) :=
      (continuous_const.prodMk continuous_id).prodMk continuous_const
    have hcont_t_raw := hkValDeriv_cont.comp hmap
    have hcont_t : Continuous (fun t : ℝ ↦ kValDerivM eHomeo omegaTilde p.1 t p.2 0 W) := hcont_t_raw
    have hint : IntervalIntegrable (fun t : ℝ ↦ kValDerivM eHomeo omegaTilde p.1 t p.2 0 W)
        MeasureTheory.volume 0 1 := continuous_intervalIntegrable_clm hcont_t 0 1
    rw [K_valDerivM, clm_intervalIntegral_apply hint U, intervalIntegral.integral_of_le (by norm_num)]
  rw [heq_apply, continuous_iff_continuousAt]
  rintro ⟨A₀, x₀⟩
  have hcomp_loc : IsCompact ((((Set.univ : Set M) ×ˢ Metric.closedBall A₀ 1) ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ
      {(0 : unLieAlgPi n)}) :=
    ((isCompact_univ.prod (isCompact_closedBall A₀ 1)).prod isCompact_Icc).prod isCompact_singleton
  obtain ⟨C, hC⟩ := exists_bound_of_continuous_normed hcomp_loc hkValDeriv_eval
  refine MeasureTheory.continuousAt_of_dominated
    (F := fun (p : unLieAlgPi n × M) (t : ℝ) ↦ kValDerivM eHomeo omegaTilde p.1 t p.2 0 W U) (bound := fun _ ↦ C)
    (μ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun p ↦ by
      have hmap : Continuous (fun t : ℝ ↦ (((p.2, p.1), t), (0 : unLieAlgPi n))) :=
        (continuous_const.prodMk continuous_id).prodMk continuous_const
      have h := hkValDeriv_eval.comp hmap
      exact h.aestronglyMeasurable
  · have hmem : Metric.closedBall A₀ 1 ×ˢ (Set.univ : Set M) ∈ 𝓝 (A₀, x₀) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod (Metric.closedBall_mem_nhds A₀ zero_lt_one) Filter.univ_mem
    filter_upwards [hmem] with p hp
    refine (MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_
    exact hC (((p.2, p.1), t), 0) ⟨⟨⟨Set.mem_univ _, hp.1⟩, ht.1.le, ht.2⟩, rfl⟩
  · exact MeasureTheory.integrable_const C
  · exact Filter.Eventually.of_forall fun t ↦ by
      have hmap : Continuous (fun p : unLieAlgPi n × M ↦ (((p.2, p.1), t), (0 : unLieAlgPi n))) :=
        ((continuous_snd.prodMk continuous_fst).prodMk continuous_const).prodMk continuous_const
      have h := hkValDeriv_eval.comp hmap
      exact h.continuousAt

lemma continuous_K_valDerivM_zero {n : ℕ} {M : Type} [TopologicalSpace M] [CompactSpace M]
    [SecondCountableTopology M] [Group M] [IsTopologicalGroup M]
    (eHomeo : M ≃ₜ Matrix.unitaryGroup (Fin n) ℂ)
    (omegaTilde : M → unLieAlgPi n [⋀^Fin 2]→L[ℝ] ℝ)
    (hω_cont : Continuous omegaTilde)
    (hω_fderiv_cont : Continuous (fun p : M × unLieAlgPi n ↦
      fderiv ℝ (fun Y : unLieAlgPi n ↦ omegaTilde (p.1 * expM eHomeo Y)) p.2))
    (W : unLieAlgPi n) :
    Continuous (fun p : unLieAlgPi n × M ↦ K_valDerivM eHomeo omegaTilde p.1 p.2 0 W) := by
  let b := Module.finBasis ℝ (unLieAlgPi n)
  have heq : (fun p : unLieAlgPi n × M ↦ K_valDerivM eHomeo omegaTilde p.1 p.2 0 W) =
      fun p : unLieAlgPi n × M ↦
        ∑ i, (K_valDerivM eHomeo omegaTilde p.1 p.2 0 W (b i)) • (b.coord i).toContinuousLinearMap := by
    funext p; apply ContinuousLinearMap.ext; intro U
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      LinearMap.coe_toContinuousLinearMap']
    conv_lhs => rw [← b.sum_repr U]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]; rfl
  rw [heq]
  exact continuous_finsetSum _ fun i _ ↦
    (continuous_K_valDerivM_zero_apply eHomeo omegaTilde hω_cont hω_fderiv_cont W (b i)).smul
      continuous_const

-- ============================================================================
-- Step 5: Haar averaging over the finite log cover → global primitive `eta`
-- ============================================================================

lemma exists_primitive_eta {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M]
    [Group M] [IsTopologicalGroup M] [MeasurableSpace M] [BorelSpace M]
    (μ : MeasureTheory.Measure M) [MeasureTheory.IsProbabilityMeasure μ]
    [MeasureTheory.Measure.IsMulRightInvariant μ]
    (eHomeo : M ≃ₜ Matrix.unitaryGroup (Fin n) ℂ)
    (he_mul : ∀ x y : M, eHomeo (x * y) = eHomeo x * eHomeo y)
    (he_one : eHomeo 1 = 1)
    (hH2_zero : ∀ c : unLieAlgPi n [⋀^Fin 2]→L[ℝ] ℝ,
      (∀ X Y Z : unLieAlgPi n,
        c ![unBracketPi X Y, Z] + c ![unBracketPi Y Z, X] + c ![unBracketPi Z X, Y] = 0) →
      ∃ lam : unLieAlgPi n →L[ℝ] ℝ, ∀ X Y : unLieAlgPi n, c ![X, Y] = lam (unBracketPi X Y))
    (omegaTilde : M → unLieAlgPi n [⋀^Fin 2]→L[ℝ] ℝ)
    (hω_cont : Continuous omegaTilde)
    (hω_diff : ∀ (x : M) (X : unLieAlgPi n),
      DifferentiableAt ℝ (fun Y : unLieAlgPi n ↦ omegaTilde (x * expM eHomeo Y)) X)
    (hω_fderiv_cont : Continuous (fun p : M × unLieAlgPi n ↦
      fderiv ℝ (fun Y : unLieAlgPi n ↦ omegaTilde (p.1 * expM eHomeo Y)) p.2))
    (hω_closed_phi : ∀ x : M, dLM eHomeo omegaTilde x = 0)
    (hω_closed_psi : ∀ (A : unLieAlgPi n) (x : M) (t₀ : ℝ) (U V : unLieAlgPi n),
      HasDerivAt (fun t : ℝ ↦ omegaTilde (expM eHomeo (t • A) * x) ![U, V])
        (dLM eHomeo (kFormM eHomeo omegaTilde A t₀) x ![U, V]) t₀) :
    ∃ (eta : M → unLieAlgPi n [⋀^Fin 1]→L[ℝ] ℝ)
      (etaDeriv : M → unLieAlgPi n →L[ℝ] (unLieAlgPi n [⋀^Fin 1]→L[ℝ] ℝ)),
      Continuous eta ∧ Continuous etaDeriv ∧
      (∀ x : M, HasFDerivAt (fun X : unLieAlgPi n ↦ eta (x * expM eHomeo X)) (etaDeriv x) 0) ∧
      (∀ x : M, dLM eHomeo eta x = omegaTilde x) := by
  have hμ_univ : μ Set.univ = 1 := MeasureTheory.measure_univ
  let c : unLieAlgPi n [⋀^Fin 2]→L[ℝ] ℝ := ∫ g : M, omegaTilde g ∂μ
  have hω_int : MeasureTheory.Integrable omegaTilde μ :=
    hω_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc_eval : ∀ v : Fin 2 → unLieAlgPi n, c v = ∫ g : M, omegaTilde g v ∂μ := fun v ↦
    (ContinuousAlternatingMap.apply ℝ (unLieAlgPi n) ℝ v).integral_comp_comm hω_int |>.symm
  obtain ⟨lam1, hdL_neg_lam1⟩ := exists_exact_average μ eHomeo he_mul he_one hH2_zero
    omegaTilde hω_cont hω_diff hω_fderiv_cont hω_closed_phi
  obtain ⟨N, VU, AU, K, hK_comp, hVU_open, hVU_univ, hAU_cont, hAU_K, hAU_exp⟩ :=
    exists_finite_log_cover n
  let VM : Fin N → Set M := fun k ↦ eHomeo ⁻¹' VU k
  let AM : Fin N → M → unLieAlgPi n := fun k g ↦ AU k (eHomeo g)
  let EM : Fin N → Set M := fun k ↦ VM k \ ⋃ j : Fin N, ⋃ (_ : j < k), VM j
  have hVM_open : ∀ k, IsOpen (VM k) := fun k ↦ (hVU_open k).preimage eHomeo.continuous
  have hEM_meas : ∀ k, MeasurableSet (EM k) := fun k ↦
    (hVM_open k).measurableSet.diff
      (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ (hVM_open j).measurableSet)
  have hEM_disj : Pairwise (fun j k ↦ Disjoint (EM j) (EM k)) := by
    intro j k hjk
    rw [Set.disjoint_left]
    intro g hgj hgk
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · exact hgk.2 (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hlt, hgj.1⟩⟩)
    · exact hgj.2 (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hgt, hgk.1⟩⟩)
  have hEM_univ : (⋃ k : Fin N, EM k) = Set.univ := by
    ext g
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hg : ∃ k : Fin N, g ∈ VM k := by
      have : eHomeo g ∈ ⋃ k, VU k := hVU_univ ▸ Set.mem_univ _
      simpa [VM] using this
    classical
    let S : Finset (Fin N) := Finset.univ.filter (fun k ↦ g ∈ VM k)
    have hSne : S.Nonempty := by obtain ⟨k, hk⟩ := hg; exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
    let k₀ : Fin N := S.min' hSne
    refine ⟨k₀, (Finset.mem_filter.mp (S.min'_mem hSne)).2, ?_⟩
    simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
    intro j hjk hjV
    exact (not_le_of_gt hjk) (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjV⟩))
  have hAM_cont : ∀ k, ContinuousOn (AM k) (EM k) := fun k ↦
    ((hAU_cont k).comp eHomeo.continuous.continuousOn (fun _ hg ↦ hg)).mono Set.sdiff_subset
  have hAM_K : ∀ k g, g ∈ EM k → AM k g ∈ K := fun k g hg ↦ hAU_K k (eHomeo g) hg.1
  have hAM_exp : ∀ k g, g ∈ EM k → expM eHomeo (AM k g) = g := fun k g hg ↦ by
    apply eHomeo.injective; apply Subtype.ext
    simpa [expM, AM] using hAU_exp k (eHomeo g) hg.1
  have hcomp_K0 : IsCompact (((Set.univ : Set M) ×ˢ K) ×ˢ Set.Icc (0 : ℝ) 1) :=
    (isCompact_univ.prod hK_comp).prod isCompact_Icc
  have hcomp_K1 : IsCompact ((((Set.univ : Set M) ×ˢ K) ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ
      Metric.closedBall (0 : unLieAlgPi n) 1) :=
    hcomp_K0.prod (isCompact_closedBall 0 1)
  have hK_val_exists_bound : ∀ W : unLieAlgPi n, ∃ C : ℝ, ∀ A ∈ K, ∀ x : M,
      ‖K_valM eHomeo omegaTilde A x W‖ ≤ C := by
    intro W
    obtain ⟨C, hC⟩ := exists_bound_of_continuous_normed hcomp_K0
      (continuous_kValM eHomeo omegaTilde hω_cont W)
    refine ⟨C, fun A hA x ↦ ?_⟩
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := C) (f := fun t ↦ kValM eHomeo omegaTilde A t x W) fun t ht ↦ by
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        exact hC ((x, A), t) ⟨⟨Set.mem_univ x, hA⟩, ht.1.le, ht.2⟩
    change ‖∫ t in (0 : ℝ)..1, kValM eHomeo omegaTilde A t x W‖ ≤ C
    simpa using hle
  have hK_valDeriv_exists_bound : ∀ W : unLieAlgPi n, ∃ C : ℝ, ∀ A ∈ K, ∀ x : M,
      ∀ X ∈ Metric.closedBall (0 : unLieAlgPi n) 1,
      ‖K_valDerivM eHomeo omegaTilde A x X W‖ ≤ C := by
    intro W
    obtain ⟨C, hC⟩ := exists_bound_of_continuous_clm hcomp_K1
      (continuous_kValDerivM eHomeo omegaTilde hω_cont hω_fderiv_cont W)
    refine ⟨C, fun A hA x X hX ↦ ?_⟩
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := C) (f := fun t ↦ kValDerivM eHomeo omegaTilde A t x X W) fun t ht ↦ by
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        exact hC (((x, A), t), X) ⟨⟨⟨Set.mem_univ x, hA⟩, ht.1.le, ht.2⟩, hX⟩
    change ‖∫ t in (0 : ℝ)..1, kValDerivM eHomeo omegaTilde A t x X W‖ ≤ C
    simpa using hle
  let eta1Val : M → unLieAlgPi n → ℝ := fun x W ↦
    ∑ k : Fin N, ∫ g in EM k, K_valM eHomeo omegaTilde (AM k g) x W ∂μ
  let eta1ValDeriv : M → unLieAlgPi n → (unLieAlgPi n →L[ℝ] ℝ) := fun x W ↦
    ∑ k : Fin N, ∫ g in EM k, K_valDerivM eHomeo omegaTilde (AM k g) x 0 W ∂μ
  have hint_Kval : ∀ (k : Fin N) (x : M) (W : unLieAlgPi n),
      MeasureTheory.Integrable (fun g : M ↦ K_valM eHomeo omegaTilde (AM k g) x W)
        (μ.restrict (EM k)) := by
    intro k x W
    obtain ⟨C, hC⟩ := hK_val_exists_bound W
    have hK_cont := continuous_K_valM eHomeo omegaTilde hω_cont W
    have hmap : ContinuousOn (fun g : M ↦ (AM k g, x)) (EM k) :=
      (hAM_cont k).prodMk continuousOn_const
    have hc := hK_cont.comp_continuousOn hmap
    exact (MeasureTheory.integrable_const C).mono'
      (hc.aestronglyMeasurable (hEM_meas k))
      ((MeasureTheory.ae_restrict_mem (hEM_meas k)).mono fun g hg ↦ hC (AM k g) (hAM_K k g hg) x)
  have hint_KvalDeriv : ∀ (k : Fin N) (x : M) (W : unLieAlgPi n),
      MeasureTheory.Integrable (fun g : M ↦ K_valDerivM eHomeo omegaTilde (AM k g) x 0 W)
        (μ.restrict (EM k)) := by
    intro k x W
    obtain ⟨C, hC⟩ := hK_valDeriv_exists_bound W
    have hKd_cont := continuous_K_valDerivM_zero eHomeo omegaTilde hω_cont hω_fderiv_cont W
    have hmap : ContinuousOn (fun g : M ↦ (AM k g, x)) (EM k) :=
      (hAM_cont k).prodMk continuousOn_const
    have hc := hKd_cont.comp_continuousOn hmap
    exact (MeasureTheory.integrable_const C).mono'
      (continuousOn_aestronglyMeasurable_clm (hEM_meas k) hc)
      ((MeasureTheory.ae_restrict_mem (hEM_meas k)).mono fun g hg ↦
        hC (AM k g) (hAM_K k g hg) x 0 (Metric.mem_closedBall_self zero_le_one))
  have heta1Val_add : ∀ (x : M) (W₁ W₂ : unLieAlgPi n),
      eta1Val x (W₁ + W₂) = eta1Val x W₁ + eta1Val x W₂ := by
    intro x W₁ W₂
    simp only [eta1Val, K_valM_add eHomeo omegaTilde hω_cont]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦
      MeasureTheory.integral_add (hint_Kval k x W₁) (hint_Kval k x W₂)
  have heta1Val_smul : ∀ (x : M) (r : ℝ) (W : unLieAlgPi n),
      eta1Val x (r • W) = r * eta1Val x W := by
    intro x r W
    simp only [eta1Val, K_valM_smul, MeasureTheory.integral_const_mul, Finset.mul_sum]
  have heta1Val_cont : ∀ W : unLieAlgPi n, Continuous (fun x : M ↦ eta1Val x W) := by
    intro W
    obtain ⟨C, hC⟩ := hK_val_exists_bound W
    have hK_cont := continuous_K_valM eHomeo omegaTilde hω_cont W
    refine continuous_finsetSum _ fun k _ ↦ ?_
    refine MeasureTheory.continuous_of_dominated
      (F := fun (x g : M) ↦ K_valM eHomeo omegaTilde (AM k g) x W) (bound := fun _ ↦ C)
      (μ := μ.restrict (EM k)) ?_ ?_ ?_ ?_
    · intro x
      have hmap : ContinuousOn (fun g : M ↦ (AM k g, x)) (EM k) :=
        (hAM_cont k).prodMk continuousOn_const
      have hc := hK_cont.comp_continuousOn hmap
      exact hc.aestronglyMeasurable (hEM_meas k)
    · intro x
      exact (MeasureTheory.ae_restrict_mem (hEM_meas k)).mono fun g hg ↦ hC (AM k g) (hAM_K k g hg) x
    · exact MeasureTheory.integrable_const C
    · exact Filter.Eventually.of_forall fun g ↦ by
        have hmap : Continuous (fun x : M ↦ (AM k g, x)) := continuous_const.prodMk continuous_id
        have hc := hK_cont.comp hmap
        exact hc
  have heta1ValDeriv_apply : ∀ (x : M) (W U : unLieAlgPi n),
      eta1ValDeriv x W U =
        ∑ k : Fin N, ∫ g in EM k, K_valDerivM eHomeo omegaTilde (AM k g) x 0 W U ∂μ := by
    intro x W U
    simp only [eta1ValDeriv, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ clm_integral_apply (hint_KvalDeriv k x W) U
  have heta1ValDeriv_cont_apply : ∀ (W U : unLieAlgPi n),
      Continuous (fun x : M ↦ eta1ValDeriv x W U) := by
    intro W U
    simp_rw [heta1ValDeriv_apply]
    obtain ⟨C, hC⟩ := hK_valDeriv_exists_bound W
    have hKd_eval := continuous_K_valDerivM_zero_apply eHomeo omegaTilde hω_cont hω_fderiv_cont W U
    refine continuous_finsetSum _ fun k _ ↦ ?_
    refine MeasureTheory.continuous_of_dominated
      (F := fun (x g : M) ↦ K_valDerivM eHomeo omegaTilde (AM k g) x 0 W U) (bound := fun _ ↦ C * ‖U‖)
      (μ := μ.restrict (EM k)) ?_ ?_ ?_ ?_
    · intro x
      have hmap : ContinuousOn (fun g : M ↦ (AM k g, x)) (EM k) :=
        (hAM_cont k).prodMk continuousOn_const
      have hc := hKd_eval.comp_continuousOn hmap
      exact hc.aestronglyMeasurable (hEM_meas k)
    · intro x
      exact (MeasureTheory.ae_restrict_mem (hEM_meas k)).mono fun g hg ↦ by
        have h1 := (K_valDerivM eHomeo omegaTilde (AM k g) x 0 W).le_opNorm U
        have h2 := hC (AM k g) (hAM_K k g hg) x 0 (Metric.mem_closedBall_self zero_le_one)
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg U))
    · exact MeasureTheory.integrable_const (C * ‖U‖)
    · exact Filter.Eventually.of_forall fun g ↦ by
        have hmap : Continuous (fun x : M ↦ (AM k g, x)) := continuous_const.prodMk continuous_id
        have hc := hKd_eval.comp hmap
        exact hc
  have heta1Val_hasFDerivAt : ∀ (x : M) (W : unLieAlgPi n),
      HasFDerivAt (fun X : unLieAlgPi n ↦ eta1Val (x * expM eHomeo X) W) (eta1ValDeriv x W) 0 := by
    intro x W
    obtain ⟨C, hC⟩ := hK_valDeriv_exists_bound W
    have hK_cont := continuous_K_valM eHomeo omegaTilde hω_cont W
    have hKd_cont := continuous_K_valDerivM_zero eHomeo omegaTilde hω_cont hω_fderiv_cont W
    refine HasFDerivAt.fun_sum fun k _ ↦ ?_
    have hball : Metric.closedBall (0 : unLieAlgPi n) 1 ∈ 𝓝 (0 : unLieAlgPi n) :=
      Metric.closedBall_mem_nhds 0 zero_lt_one
    have hF_meas : ∀ᶠ X in 𝓝 (0 : unLieAlgPi n),
        MeasureTheory.AEStronglyMeasurable (fun g : M ↦ K_valM eHomeo omegaTilde (AM k g) (x * expM eHomeo X) W)
          (μ.restrict (EM k)) :=
      Filter.Eventually.of_forall fun X ↦ by
        have hmap : ContinuousOn (fun g : M ↦ (AM k g, x * expM eHomeo X)) (EM k) :=
          (hAM_cont k).prodMk continuousOn_const
        have hc := hK_cont.comp_continuousOn hmap
        exact hc.aestronglyMeasurable (hEM_meas k)
    have hF_int : MeasureTheory.Integrable (fun g : M ↦ K_valM eHomeo omegaTilde (AM k g) (x * expM eHomeo 0) W)
        (μ.restrict (EM k)) := hint_Kval k (x * expM eHomeo 0) W
    have hF'_meas : MeasureTheory.AEStronglyMeasurable
        (fun g : M ↦ K_valDerivM eHomeo omegaTilde (AM k g) x 0 W) (μ.restrict (EM k)) := by
      have hmap : ContinuousOn (fun g : M ↦ (AM k g, x)) (EM k) :=
        (hAM_cont k).prodMk continuousOn_const
      have hc := hKd_cont.comp_continuousOn hmap
      exact continuousOn_aestronglyMeasurable_clm (hEM_meas k) hc
    have hbound : ∀ᵐ g ∂μ.restrict (EM k), ∀ X ∈ Metric.closedBall (0 : unLieAlgPi n) 1,
        ‖K_valDerivM eHomeo omegaTilde (AM k g) x X W‖ ≤ C :=
      (MeasureTheory.ae_restrict_mem (hEM_meas k)).mono fun g hg X hX ↦
        hC (AM k g) (hAM_K k g hg) x X hX
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le hball hF_meas hF_int hF'_meas hbound
      (MeasureTheory.integrable_const C)
      (Filter.Eventually.of_forall fun g X _ ↦
        hasFDerivAt_K_valM eHomeo he_mul omegaTilde hω_cont hω_diff hω_fderiv_cont (AM k g) x X W)
  let b := Module.finBasis ℝ (unLieAlgPi n)
  let post : (unLieAlgPi n →L[ℝ] ℝ) →L[ℝ] (unLieAlgPi n [⋀^Fin 1]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := unLieAlgPi n) (F := ℝ)
      (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  let eForm : Fin (Module.finrank ℝ (unLieAlgPi n)) → unLieAlgPi n [⋀^Fin 1]→L[ℝ] ℝ := fun j ↦
    post (b.coord j).toContinuousLinearMap
  let eta1 : M → unLieAlgPi n [⋀^Fin 1]→L[ℝ] ℝ := fun x ↦
    ∑ j, (eta1Val x (b j)) • eForm j
  let eta1LinDeriv : M → unLieAlgPi n →L[ℝ] (unLieAlgPi n →L[ℝ] ℝ) := fun x ↦
    ∑ j, (eta1ValDeriv x (b j)).smulRight (b.coord j).toContinuousLinearMap
  let eta1Deriv : M → unLieAlgPi n →L[ℝ] (unLieAlgPi n [⋀^Fin 1]→L[ℝ] ℝ) := fun x ↦
    post.comp (eta1LinDeriv x)
  have heta1Deriv_eq : ∀ x : M, eta1Deriv x = ∑ j, (eta1ValDeriv x (b j)).smulRight (eForm j) := by
    intro x; apply ContinuousLinearMap.ext; intro U
    change post ((∑ j, (eta1ValDeriv x (b j)).smulRight (b.coord j).toContinuousLinearMap) U) = _
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply, map_sum,
      map_smul, eForm]
  have heta1_apply : ∀ (x : M) (W : unLieAlgPi n), eta1 x ![W] = eta1Val x W := by
    intro x W
    have hsum_val : eta1 x ![W] = ∑ j, eta1Val x (b j) * b.coord j W := by
      simp only [eta1, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
        smul_eq_mul, eForm, post]
      rfl
    rw [hsum_val]
    have hlin : ∀ s : Finset (Fin (Module.finrank ℝ (unLieAlgPi n))),
        eta1Val x (∑ j ∈ s, b.repr W j • b j) = ∑ j ∈ s, b.repr W j * eta1Val x (b j) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have h0 : eta1Val x 0 = 0 := by
          have := heta1Val_smul x 0 0; simpa using this
        simp [h0]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, heta1Val_add, heta1Val_smul, ih, Finset.sum_insert ha]
    have hsum := hlin Finset.univ
    rw [b.sum_repr W] at hsum
    rw [hsum]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]; rfl
  have heta1_cont : Continuous eta1 :=
    continuous_finsetSum _ fun j _ ↦ (heta1Val_cont (b j)).smul continuous_const
  have heta1LinDeriv_cont : Continuous eta1LinDeriv := by
    have heq : eta1LinDeriv = fun x : M ↦
        ∑ j, ∑ i, (eta1ValDeriv x (b j) (b i)) •
          ((b.coord i).toContinuousLinearMap.smulRight (b.coord j).toContinuousLinearMap) := by
      funext x; apply ContinuousLinearMap.ext; intro U
      simp only [eta1LinDeriv, FunLike.coe_sum, Finset.sum_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, LinearMap.coe_toContinuousLinearMap']
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      conv_lhs => rw [← b.sum_repr U]
      rw [map_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, smul_smul, mul_comm]; rfl
    rw [heq]
    exact continuous_finsetSum_clm2 _ _ fun j _ ↦ continuous_finsetSum_clm2 _ _ fun i _ ↦
      continuous_smul_clm2 (heta1ValDeriv_cont_apply (b j) (b i))
        ((b.coord i).toContinuousLinearMap.smulRight (b.coord j).toContinuousLinearMap)
  have heta1_hasFDerivAt : ∀ x : M,
      HasFDerivAt (fun X : unLieAlgPi n ↦ eta1 (x * expM eHomeo X)) (eta1Deriv x) 0 := by
    intro x
    rw [heta1Deriv_eq x]
    refine HasFDerivAt.fun_sum fun j _ ↦ (heta1Val_hasFDerivAt x (b j)).smul_const (eForm j)
  have hdL_eta1 : ∀ x : M, dLM eHomeo eta1 x = c - omegaTilde x := by
    intro x; ext v
    have hv : v = ![v 0, v 1] := by ext k; fin_cases k <;> rfl
    rw [hv]
    rw [dLM_apply eHomeo he_one eta1 x (heta1_hasFDerivAt x).differentiableAt ![v 0, v 1]]
    rw [Fin.sum_univ_two]
    have hr0 : (0 : Fin 2).removeNth ![v 0, v 1] = ![v 1] := by ext k; fin_cases k; rfl
    have hr1 : (1 : Fin 2).removeNth ![v 0, v 1] = ![v 0] := by ext k; fin_cases k; rfl
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, hr0, hr1, Fin.sum_univ_one]
    have hu0 : Function.update (![v 1] : Fin 1 → unLieAlgPi n) 0 ((-(2 : ℝ)⁻¹) • unBracketPi (v 0) (v 1)) =
        ![(-(2 : ℝ)⁻¹) • unBracketPi (v 0) (v 1)] := by ext k; fin_cases k; rfl
    have hu1 : Function.update (![v 0] : Fin 1 → unLieAlgPi n) 0 ((-(2 : ℝ)⁻¹) • unBracketPi (v 1) (v 0)) =
        ![(-(2 : ℝ)⁻¹) • unBracketPi (v 1) (v 0)] := by ext k; fin_cases k; rfl
    rw [hu0, hu1]
    have hfun_v1 : (fun X : unLieAlgPi n ↦ eta1 (x * expM eHomeo X) ![v 1]) =
        fun X : unLieAlgPi n ↦ eta1Val (x * expM eHomeo X) (v 1) :=
      funext fun X ↦ heta1_apply (x * expM eHomeo X) (v 1)
    have hfun_v0 : (fun X : unLieAlgPi n ↦ eta1 (x * expM eHomeo X) ![v 0]) =
        fun X : unLieAlgPi n ↦ eta1Val (x * expM eHomeo X) (v 0) :=
      funext fun X ↦ heta1_apply (x * expM eHomeo X) (v 0)
    rw [hfun_v1, hfun_v0, (heta1Val_hasFDerivAt x (v 1)).fderiv, (heta1Val_hasFDerivAt x (v 0)).fderiv,
      heta1_apply, heta1_apply, unBracketPi_symm (v 1) (v 0), smul_neg, ← neg_smul,
      heta1Val_smul, heta1Val_smul]
    have hsimp : (eta1ValDeriv x (v 1) (v 0) + -(2 : ℝ)⁻¹ * eta1Val x (unBracketPi (v 0) (v 1))) +
        -(eta1ValDeriv x (v 0) (v 1) + -(-(2 : ℝ)⁻¹) * eta1Val x (unBracketPi (v 0) (v 1))) =
        (eta1ValDeriv x (v 1) (v 0) - eta1ValDeriv x (v 0) (v 1)) - eta1Val x (unBracketPi (v 0) (v 1)) := by
      ring
    rw [hsimp, heta1ValDeriv_apply, heta1ValDeriv_apply]
    change (∑ k : Fin N, ∫ g in EM k, K_valDerivM eHomeo omegaTilde (AM k g) x 0 (v 1) (v 0) ∂μ -
        ∑ k : Fin N, ∫ g in EM k, K_valDerivM eHomeo omegaTilde (AM k g) x 0 (v 0) (v 1) ∂μ) -
      ∑ k : Fin N, ∫ g in EM k, K_valM eHomeo omegaTilde (AM k g) x (unBracketPi (v 0) (v 1)) ∂μ = _
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    have hcongr_k : ∀ k : Fin N,
        ((∫ g in EM k, K_valDerivM eHomeo omegaTilde (AM k g) x 0 (v 1) (v 0) ∂μ -
          ∫ g in EM k, K_valDerivM eHomeo omegaTilde (AM k g) x 0 (v 0) (v 1) ∂μ) -
         ∫ g in EM k, K_valM eHomeo omegaTilde (AM k g) x (unBracketPi (v 0) (v 1)) ∂μ) =
        ∫ g in EM k, (omegaTilde (g * x) ![v 0, v 1] - omegaTilde x ![v 0, v 1]) ∂μ := by
      intro k
      have hi1 : MeasureTheory.Integrable (fun g ↦ K_valDerivM eHomeo omegaTilde (AM k g) x 0 (v 1) (v 0))
          (μ.restrict (EM k)) :=
        (ContinuousLinearMap.apply ℝ ℝ (v 0)).integrable_comp (hint_KvalDeriv k x (v 1))
      have hi2 : MeasureTheory.Integrable (fun g ↦ K_valDerivM eHomeo omegaTilde (AM k g) x 0 (v 0) (v 1))
          (μ.restrict (EM k)) :=
        (ContinuousLinearMap.apply ℝ ℝ (v 1)).integrable_comp (hint_KvalDeriv k x (v 0))
      have hi3 : MeasureTheory.Integrable (fun g ↦ K_valM eHomeo omegaTilde (AM k g) x (unBracketPi (v 0) (v 1)))
          (μ.restrict (EM k)) := hint_Kval k x (unBracketPi (v 0) (v 1))
      have hi12 : MeasureTheory.Integrable
          (fun g ↦ K_valDerivM eHomeo omegaTilde (AM k g) x 0 (v 1) (v 0) -
            K_valDerivM eHomeo omegaTilde (AM k g) x 0 (v 0) (v 1))
          (μ.restrict (EM k)) := hi1.sub hi2
      rw [← MeasureTheory.integral_sub hi1 hi2, ← MeasureTheory.integral_sub hi12 hi3]
      refine MeasureTheory.setIntegral_congr_fun (hEM_meas k) fun g hg ↦ ?_
      rw [integral_dLM_kValM eHomeo he_mul he_one omegaTilde hω_cont hω_diff hω_fderiv_cont hω_closed_psi
        (AM k g) x (v 0) (v 1), hAM_exp k g hg]
    simp_rw [hcongr_k]
    have hint_diff : MeasureTheory.Integrable
        (fun g : M ↦ omegaTilde (g * x) ![v 0, v 1] - omegaTilde x ![v 0, v 1]) μ := by
      have h1 : Continuous (fun g : M ↦ omegaTilde (g * x) ![v 0, v 1]) :=
        (ContinuousAlternatingMap.apply ℝ (unLieAlgPi n) ℝ ![v 0, v 1]).continuous.comp
          (hω_cont.comp (continuous_id.mul continuous_const))
      exact (h1.sub continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← MeasureTheory.integral_iUnion_fintype hEM_meas hEM_disj (fun k ↦ hint_diff.integrableOn),
      hEM_univ, MeasureTheory.setIntegral_univ]
    have h1_int : MeasureTheory.Integrable (fun g : M ↦ omegaTilde (g * x) ![v 0, v 1]) μ :=
      ((ContinuousAlternatingMap.apply ℝ (unLieAlgPi n) ℝ ![v 0, v 1]).continuous.comp
        (hω_cont.comp (continuous_id.mul continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [MeasureTheory.integral_sub h1_int (MeasureTheory.integrable_const _),
      MeasureTheory.integral_mul_right_eq_self (fun g : M ↦ omegaTilde g ![v 0, v 1]) x,
      MeasureTheory.integral_const, MeasureTheory.measureReal_def, hμ_univ, ENNReal.toReal_one, one_smul, ← hc_eval]
    rfl
  let eta : M → unLieAlgPi n [⋀^Fin 1]→L[ℝ] ℝ := fun x ↦ -eta1 x - lam1
  have hneg_eta1Deriv_cont : Continuous (fun x : M ↦ -eta1Deriv x) := by
    have heq : (fun x : M ↦ -eta1Deriv x) = fun x : M ↦ post.comp (-eta1LinDeriv x) := by
      funext x; apply ContinuousLinearMap.ext; intro U; simp [eta1Deriv]
    rw [heq]
    exact continuous_const.clm_comp (continuous_neg_clm2 heta1LinDeriv_cont)
  refine ⟨eta, fun x ↦ -eta1Deriv x, heta1_cont.neg.sub continuous_const, hneg_eta1Deriv_cont,
    fun x ↦ ?_, fun x ↦ ?_⟩
  · exact (heta1_hasFDerivAt x).neg.sub_const lam1
  · have hJ_diff := differentiableAt_expLeftDeriv_zero n
    have hdiff_eta1 : DifferentiableAt ℝ
        (fun X : unLieAlgPi n ↦ (eta1 (x * expM eHomeo X)).compContinuousLinearMap (expLeftDeriv X)) 0 :=
      (heta1_hasFDerivAt x).differentiableAt.continuousAlternatingMapCompContinuousLinearMap hJ_diff
    have hdiff_s : DifferentiableAt ℝ
        (fun X : unLieAlgPi n ↦ (-1 : ℝ) • ((eta1 (x * expM eHomeo X)).compContinuousLinearMap (expLeftDeriv X))) 0 :=
      hdiff_eta1.const_smul (-1 : ℝ)
    have hdiff_lam1 : DifferentiableAt ℝ
        (fun X : unLieAlgPi n ↦ (-lam1).compContinuousLinearMap (expLeftDeriv X)) 0 :=
      (differentiableAt_const (-lam1)).continuousAlternatingMapCompContinuousLinearMap hJ_diff
    have hsplit : (fun X : unLieAlgPi n ↦ (eta (x * expM eHomeo X)).compContinuousLinearMap (expLeftDeriv X)) =
        (fun X : unLieAlgPi n ↦ (-1 : ℝ) • ((eta1 (x * expM eHomeo X)).compContinuousLinearMap (expLeftDeriv X)) +
          ((-lam1).compContinuousLinearMap (expLeftDeriv X))) := by
      ext X w; simp [eta, sub_eq_add_neg]
    change extDeriv (fun X ↦ (eta (x * expM eHomeo X)).compContinuousLinearMap (expLeftDeriv X)) 0 = omegaTilde x
    rw [hsplit, extDeriv_fun_add hdiff_s hdiff_lam1]
    change extDeriv ((-1 : ℝ) • fun X ↦ (eta1 (x * expM eHomeo X)).compContinuousLinearMap (expLeftDeriv X)) 0 +
      extDeriv (fun X ↦ (-lam1).compContinuousLinearMap (expLeftDeriv X)) 0 = omegaTilde x
    rw [extDeriv_fun_smul]
    change (-1 : ℝ) • dLM eHomeo eta1 x + dLM eHomeo (fun _ ↦ -lam1) x = omegaTilde x
    rw [hdL_eta1 x, hdL_neg_lam1 x]
    ext v; simp; ring

-- ============================================================================
-- Step 6: Top form `theta = ω^(m-1) ∧ η` → contradiction with non-degeneracy!
-- ============================================================================

lemma contradiction_of_exact_kahler
    {n m : ℕ} (hm : 1 ≤ m) (hdim : 2 * m = n * n)
    {M : Type} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M]
    [Group M] [IsTopologicalGroup M] [MeasurableSpace M] [BorelSpace M]
    (μ : MeasureTheory.Measure M) [MeasureTheory.IsProbabilityMeasure μ]
    [MeasureTheory.Measure.IsMulRightInvariant μ]
    (eHomeo : M ≃ₜ Matrix.unitaryGroup (Fin n) ℂ)
    (he_mul : ∀ x y : M, eHomeo (x * y) = eHomeo x * eHomeo y)
    (he_one : eHomeo 1 = 1)
    (b_pi : Fin n × Fin n → unLieAlgPi n)
    (inner_pi : unLieAlgPi n → unLieAlgPi n → ℝ)
    (hspan_pi : ∀ X : unLieAlgPi n, X = ∑ p : Fin n × Fin n, inner_pi (b_pi p) X • b_pi p)
    (hbr_left : ∀ p q : Fin n × Fin n, inner_pi (b_pi p) (unBracketPi (b_pi p) (b_pi q)) = 0)
    (hbr_right : ∀ p q : Fin n × Fin n, inner_pi (b_pi q) (unBracketPi (b_pi p) (b_pi q)) = 0)
    (omegaTilde : M → unLieAlgPi n [⋀^Fin 2]→L[ℝ] ℝ)
    (hω_cont : Continuous omegaTilde)
    (hω_diff : ∀ (x : M) (X : unLieAlgPi n),
      DifferentiableAt ℝ (fun Y : unLieAlgPi n ↦ omegaTilde (x * expM eHomeo Y)) X)
    (hω_fderiv_cont : Continuous (fun p : M × unLieAlgPi n ↦
      fderiv ℝ (fun Y : unLieAlgPi n ↦ omegaTilde (p.1 * expM eHomeo Y)) p.2))
    (hω_closed_phi : ∀ x : M, dLM eHomeo omegaTilde x = 0)
    (hω_top_ne_zero : ∀ x : M, wedgePow (omegaTilde x) m ≠ 0)
    (eta : M → unLieAlgPi n [⋀^Fin 1]→L[ℝ] ℝ)
    (etaDeriv : M → unLieAlgPi n →L[ℝ] (unLieAlgPi n [⋀^Fin 1]→L[ℝ] ℝ))
    (heta_cont : Continuous eta) (hetaDeriv_cont : Continuous etaDeriv)
    (heta_hasFDerivAt : ∀ x : M, HasFDerivAt (fun X : unLieAlgPi n ↦ eta (x * expM eHomeo X)) (etaDeriv x) 0)
    (hdL_eta : ∀ x : M, dLM eHomeo eta x = omegaTilde x) :
    False := by
  have hμ_univ : μ Set.univ = 1 := MeasureTheory.measure_univ
  have hexpM_zero : expM eHomeo 0 = 1 := expM_zero eHomeo he_one
  let q : ℕ := m - 1
  have hqm : q + 1 = m := Nat.sub_add_cancel hm
  have h2q2 : 2 * q + 1 + 1 = 2 * m := by omega
  have h2q2' : 2 * q + 2 = 2 * m := by omega
  let theta : M → unLieAlgPi n [⋀^Fin (2 * q + 1)]→L[ℝ] ℝ := fun x ↦
    wedge (wedgePow (omegaTilde x) q) (eta x)
  have hwp_cont : ∀ k : ℕ, Continuous (fun x : M ↦ wedgePow (omegaTilde x) k) := by
    intro k
    induction k with
    | zero => exact continuous_const
    | succ k ih =>
      have hc := (isBoundedBilinearMap_wedge (unLieAlgPi n) (2 * k) 2).continuous.comp (ih.prodMk hω_cont)
      exact hc
  have htheta_cont : Continuous theta := by
    have hc := (isBoundedBilinearMap_wedge (unLieAlgPi n) (2 * q) 1).continuous.comp ((hwp_cont q).prodMk heta_cont)
    exact hc
  have hwp_hasFDerivAt : ∀ (k : ℕ), ∃ D : M → unLieAlgPi n →L[ℝ] (unLieAlgPi n [⋀^Fin (2 * k)]→L[ℝ] ℝ),
      Continuous D ∧ ∀ x : M, HasFDerivAt (fun X : unLieAlgPi n ↦ wedgePow (omegaTilde (x * expM eHomeo X)) k) (D x) 0 := by
    intro k
    induction k with
    | zero => exact ⟨fun _ ↦ 0, continuous_const, fun _ ↦ hasFDerivAt_const _ _⟩
    | succ k ih =>
      obtain ⟨Dk, hDk_cont, hDk_fd⟩ := ih
      let bil := isBoundedBilinearMap_wedge (unLieAlgPi n) (2 * k) 2
      let Dsucc : M → unLieAlgPi n →L[ℝ] (unLieAlgPi n [⋀^Fin (2 * (k + 1))]→L[ℝ] ℝ) := fun x ↦
        (bil.deriv (wedgePow (omegaTilde x) k, omegaTilde x)).comp
          ((Dk x).prod (fderiv ℝ (fun X : unLieAlgPi n ↦ omegaTilde (x * expM eHomeo X)) 0))
      refine ⟨Dsucc, ?_, fun x ↦ ?_⟩
      · have hbil_cont := continuous_isBoundedBilinearMap_deriv_comp bil (hwp_cont k) hω_cont
        have hmap0 : Continuous (fun x : M ↦ (x, (0 : unLieAlgPi n))) :=
          continuous_id.prodMk continuous_const
        have hfd_cont_raw := hω_fderiv_cont.comp hmap0
        have hfd_cont : Continuous (fun x : M ↦ fderiv ℝ (fun X : unLieAlgPi n ↦ omegaTilde (x * expM eHomeo X)) 0) :=
          hfd_cont_raw
        have hprod_cont : Continuous (fun x : M ↦
            (Dk x).prod (fderiv ℝ (fun X : unLieAlgPi n ↦ omegaTilde (x * expM eHomeo X)) 0)) := by
          have heq : (fun x : M ↦ (Dk x).prod (fderiv ℝ (fun X ↦ omegaTilde (x * expM eHomeo X)) 0)) =
              fun x ↦ (ContinuousLinearMap.inl ℝ _ _).comp (Dk x) +
                (ContinuousLinearMap.inr ℝ _ _).comp (fderiv ℝ (fun X ↦ omegaTilde (x * expM eHomeo X)) 0) := by
            funext x; apply ContinuousLinearMap.ext; intro U; simp
          rw [heq]
          exact (continuous_const.clm_comp hDk_cont).add (continuous_const.clm_comp hfd_cont)
        exact hbil_cont.clm_comp hprod_cont
      · have h1 := bil.hasFDerivAt (wedgePow (omegaTilde (x * expM eHomeo 0)) k, omegaTilde (x * expM eHomeo 0))
        have h2 := h1.comp (0 : unLieAlgPi n) ((hDk_fd x).prodMk (hω_diff x 0).hasFDerivAt)
        exact h2.congr_fderiv (by rw [hexpM_zero, mul_one])
  obtain ⟨Dq, hDq_cont, hDq_fd⟩ := hwp_hasFDerivAt q
  let bilT := isBoundedBilinearMap_wedge (unLieAlgPi n) (2 * q) 1
  let thetaDeriv : M → unLieAlgPi n →L[ℝ] (unLieAlgPi n [⋀^Fin (2 * q + 1)]→L[ℝ] ℝ) := fun x ↦
    (bilT.deriv (wedgePow (omegaTilde x) q, eta x)).comp ((Dq x).prod (etaDeriv x))
  have hthetaDeriv_cont : Continuous thetaDeriv := by
    have hbil_cont := continuous_isBoundedBilinearMap_deriv_comp bilT (hwp_cont q) heta_cont
    have hprod_cont : Continuous (fun x : M ↦ (Dq x).prod (etaDeriv x)) := by
      have heq : (fun x : M ↦ (Dq x).prod (etaDeriv x)) =
          fun x ↦ (ContinuousLinearMap.inl ℝ _ _).comp (Dq x) +
            (ContinuousLinearMap.inr ℝ _ _).comp (etaDeriv x) := by
        funext x; apply ContinuousLinearMap.ext; intro U; simp
      rw [heq]
      exact (continuous_const.clm_comp hDq_cont).add (continuous_const.clm_comp hetaDeriv_cont)
    exact hbil_cont.clm_comp hprod_cont
  have htheta_hasFDerivAt : ∀ x : M,
      HasFDerivAt (fun X : unLieAlgPi n ↦ theta (x * expM eHomeo X)) (thetaDeriv x) 0 := fun x ↦ by
    have h1 := bilT.hasFDerivAt (wedgePow (omegaTilde (x * expM eHomeo 0)) q, eta (x * expM eHomeo 0))
    have h2 := h1.comp (0 : unLieAlgPi n) ((hDq_fd x).prodMk (heta_hasFDerivAt x))
    exact h2.congr_fderiv (by rw [hexpM_zero, mul_one])
  have hdL_theta : ∀ (x : M) (v : Fin (2 * q + 1 + 1) → unLieAlgPi n),
      dLM eHomeo theta x v = wedgePow (omegaTilde x) m (v ∘ finCongr h2q2.symm) := by
    intro x v
    let ω_pb : unLieAlgPi n → unLieAlgPi n [⋀^Fin 2]→L[ℝ] ℝ :=
      fun X ↦ (omegaTilde (x * expM eHomeo X)).compContinuousLinearMap (expLeftDeriv X)
    let η_pb : unLieAlgPi n → unLieAlgPi n [⋀^Fin 1]→L[ℝ] ℝ :=
      fun X ↦ (eta (x * expM eHomeo X)).compContinuousLinearMap (expLeftDeriv X)
    have hJ_diff := differentiableAt_expLeftDeriv_zero n
    have hω_pb_diff : DifferentiableAt ℝ ω_pb 0 :=
      (hω_diff x 0).continuousAlternatingMapCompContinuousLinearMap hJ_diff
    have hη_pb_diff : DifferentiableAt ℝ η_pb 0 :=
      (heta_hasFDerivAt x).differentiableAt.continuousAlternatingMapCompContinuousLinearMap hJ_diff
    have hθ_pb : (fun X : unLieAlgPi n ↦ (theta (x * expM eHomeo X)).compContinuousLinearMap (expLeftDeriv X)) =
        fun X ↦ wedge (wedgePow (ω_pb X) q) (η_pb X) := by
      ext X w
      simp only [theta, wedge_compContinuousLinearMap, wedgePow_compContinuousLinearMap, ω_pb, η_pb]
    change extDeriv (fun X ↦ (theta (x * expM eHomeo X)).compContinuousLinearMap (expLeftDeriv X)) 0 v = _
    rw [hθ_pb, extDeriv_wedge (differentiableAt_wedgePow hω_pb_diff q) hη_pb_diff]
    have hcl_q : extDeriv (fun X ↦ wedgePow (ω_pb X) q) 0 = 0 :=
      extDeriv_wedgePow_eq_zero hω_pb_diff (hω_closed_phi x) q
    have hη_d : extDeriv η_pb 0 = omegaTilde x := hdL_eta x
    have hω0 : ω_pb 0 = omegaTilde x := by
      simp only [ω_pb, hexpM_zero, mul_one, expLeftDeriv_zero]
      ext w; rfl
    have hpow : (-1 : ℝ) ^ (2 * q) = 1 := by rw [pow_mul]; norm_num
    rw [hcl_q, hη_d, hω0, hpow, one_mul]
    have hzero_w : wedge (0 : unLieAlgPi n [⋀^Fin (2 * q + 1)]→L[ℝ] ℝ) (η_pb 0) = 0 := by
      have h := (isBoundedBilinearMap_wedge (unLieAlgPi n) (2 * q + 1) 1).smul_left (0 : ℝ) 0 (η_pb 0)
      simpa using h
    rw [hzero_w]
    change (0 : ℝ) + wedge (wedgePow (omegaTilde x) q) (omegaTilde x) v = _
    rw [zero_add]
    have hm_eq : ∀ (m' : ℕ) (h : 2 * q + 2 = 2 * m') (_ : q + 1 = m')
        (w : Fin (2 * m') → unLieAlgPi n),
        wedgePow (omegaTilde x) m' w =
          wedge (wedgePow (omegaTilde x) q) (omegaTilde x) (w ∘ finCongr h) := by
      rintro _ h rfl w; rfl
    rw [hm_eq m h2q2' hqm]
    congr 1
  let idxEq : Fin (2 * q + 1 + 1) ≃ Fin n × Fin n :=
    (finCongr (by omega : 2 * q + 1 + 1 = n * n)).trans finProdFinEquiv.symm
  let b : Fin (2 * q + 1 + 1) → unLieAlgPi n := fun i ↦ b_pi (idxEq i)
  have hint_zero : ∫ x : M, dLM eHomeo theta x b ∂μ = 0 := by
    have hpal : ∀ x : M, dLM eHomeo theta x b =
        ∑ i : Fin (2 * q + 1 + 1), (-1 : ℝ) ^ i.val *
          fderiv ℝ (fun X : unLieAlgPi n ↦ theta (x * expM eHomeo X) (i.removeNth b)) 0 (b i) := by
      intro x
      rw [dLM_apply eHomeo he_one theta x (htheta_hasFDerivAt x).differentiableAt b]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      have hbr_zero : ∀ j : Fin (2 * q + 1),
          theta x (Function.update (i.removeNth b) j
            ((-(2 : ℝ)⁻¹) • unBracketPi (b i) (i.removeNth b j))) = 0 := by
        intro j
        let j' : Fin (2 * q + 1 + 1) := i.succAbove j
        have hrm_j : i.removeNth b j = b j' := rfl
        have hne_ij' : j' ≠ i := Fin.succAbove_ne i j
        rw [hrm_j, (theta x).map_update_smul, smul_eq_mul]
        suffices h0 : theta x (Function.update (i.removeNth b) j (unBracketPi (b i) (b j'))) = 0 by
          rw [h0, mul_zero]
        have hexp_br : unBracketPi (b i) (b j') =
            ∑ l : Fin (2 * q + 1 + 1), inner_pi (b l) (unBracketPi (b i) (b j')) • b l := by
          conv_lhs => rw [hspan_pi (unBracketPi (b i) (b j'))]
          exact (Equiv.sum_comp idxEq (fun p ↦ inner_pi (b_pi p) (unBracketPi (b i) (b j')) • b_pi p)).symm
        rw [hexp_br]
        change (theta x).toMultilinearMap (Function.update (i.removeNth b) j
          (∑ l : Fin (2 * q + 1 + 1), inner_pi (b l) (unBracketPi (b i) (b j')) • b l)) = 0
        rw [(theta x).toMultilinearMap.map_update_sum]
        apply Finset.sum_eq_zero
        intro l _
        change theta x (Function.update (i.removeNth b) j
          (inner_pi (b l) (unBracketPi (b i) (b j')) • b l)) = 0
        rw [(theta x).map_update_smul, smul_eq_mul]
        by_cases hli : l = i
        · rw [hli, hbr_left (idxEq i) (idxEq j'), zero_mul]
        · by_cases hlj' : l = j'
          · rw [hlj', hbr_right (idxEq i) (idxEq j'), zero_mul]
          · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hli
            have hr_ne_j : r ≠ j := fun h ↦ hlj' (by rw [← hr, h])
            have hdup : Function.update (i.removeNth b) j (b l) r =
                Function.update (i.removeNth b) j (b l) j := by
              rw [Function.update_of_ne hr_ne_j, Function.update_self]
              change b (i.succAbove r) = b l
              rw [hr]
            rw [(theta x).map_eq_zero_of_eq _ hdup hr_ne_j, mul_zero]
      simp_rw [hbr_zero, Finset.sum_const_zero, add_zero]
    simp_rw [hpal]
    have hdir_cont : ∀ i : Fin (2 * q + 1 + 1),
        Continuous (fun x : M ↦ fderiv ℝ (fun X : unLieAlgPi n ↦ theta (x * expM eHomeo X) (i.removeNth b)) 0 (b i)) := by
      intro i
      have heq : (fun x : M ↦ fderiv ℝ (fun X : unLieAlgPi n ↦ theta (x * expM eHomeo X) (i.removeNth b)) 0 (b i)) =
          fun x : M ↦ thetaDeriv x (b i) (i.removeNth b) := by
        ext x
        rw [fderiv_continuousAlternatingMap_apply_const_apply (htheta_hasFDerivAt x).differentiableAt,
          (htheta_hasFDerivAt x).fderiv]
      rw [heq]
      have h1 := (ContinuousLinearMap.apply ℝ (unLieAlgPi n [⋀^Fin (2 * q + 1)]→L[ℝ] ℝ) (b i)).continuous.comp
        hthetaDeriv_cont
      exact (ContinuousAlternatingMap.apply ℝ (unLieAlgPi n) ℝ (i.removeNth b)).continuous.comp h1
    have hint_i : ∀ i : Fin (2 * q + 1 + 1),
        MeasureTheory.Integrable (fun x : M ↦ (-1 : ℝ) ^ i.val *
          fderiv ℝ (fun X : unLieAlgPi n ↦ theta (x * expM eHomeo X) (i.removeNth b)) 0 (b i)) μ := fun i ↦
      (continuous_const.mul (hdir_cont i)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [MeasureTheory.integral_finsetSum _ fun i _ ↦ hint_i i]
    apply Finset.sum_eq_zero
    intro i _
    rw [MeasureTheory.integral_const_mul]
    have hzero_i : ∫ x : M, fderiv ℝ (fun X : unLieAlgPi n ↦ theta (x * expM eHomeo X) (i.removeNth b)) 0 (b i) ∂μ = 0 := by
      refine integral_deriv_eq_zero μ eHomeo he_mul he_one (fun x ↦ theta x (i.removeNth b))
        (fun x ↦ fderiv ℝ (fun X ↦ theta (x * expM eHomeo X) (i.removeNth b)) 0 (b i)) (b i)
        ((ContinuousAlternatingMap.apply ℝ (unLieAlgPi n) ℝ (i.removeNth b)).continuous.comp htheta_cont)
        (hdir_cont i) (fun x ↦ ?_)
      have hd : DifferentiableAt ℝ (fun X : unLieAlgPi n ↦ theta (x * expM eHomeo X) (i.removeNth b)) 0 :=
        (ContinuousAlternatingMap.apply ℝ (unLieAlgPi n) ℝ (i.removeNth b)).differentiableAt.comp 0
          (htheta_hasFDerivAt x).differentiableAt
      have hline : HasDerivAt (fun t : ℝ ↦ t • b i) (b i) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (b i)
      simpa [Function.comp_def] using
        (by simpa using hd.hasFDerivAt : HasFDerivAt _ _ ((0 : ℝ) • b i)).comp_hasDerivAt 0 hline
    rw [hzero_i, mul_zero]
  let vol : M → ℝ := fun x ↦ dLM eHomeo theta x b
  have hvol_cont : Continuous vol := by
    have heq : vol = fun x ↦ wedgePow (omegaTilde x) m (b ∘ finCongr h2q2.symm) := by
      ext x; exact hdL_theta x b
    rw [heq]
    exact (ContinuousAlternatingMap.apply ℝ (unLieAlgPi n) ℝ _).continuous.comp (hwp_cont m)
  have hvol_ne_zero : ∀ x : M, vol x ≠ 0 := by
    intro x h0
    apply hω_top_ne_zero x
    have h0' : wedgePow (omegaTilde x) m (b ∘ finCongr h2q2.symm) = 0 := by
      rw [← hdL_theta x b]; exact h0
    let b' : Fin (2 * m) → unLieAlgPi n := b ∘ finCongr h2q2.symm
    let c' : Fin (2 * m) → unLieAlgPi n → ℝ := fun i X ↦ inner_pi (b' i) X
    have hspan' : ∀ X : unLieAlgPi n, X = ∑ i : Fin (2 * m), c' i X • b' i := fun X ↦ by
      conv_lhs => rw [hspan_pi X]
      let e' : Fin (2 * m) ≃ Fin n × Fin n := (finCongr h2q2.symm).trans idxEq
      exact (Equiv.sum_comp e' (fun p ↦ inner_pi (b_pi p) X • b_pi p)).symm
    exact continuousAlternatingMap_eq_zero_of_apply_basis_eq_zero b' c' hspan'
      (wedgePow (omegaTilde x) m) h0'
  have hconn : IsPreconnected (Set.range vol) := by
    simpa [Set.image_univ] using isPreconnected_univ.image vol hvol_cont.continuousOn
  have hconst_sign : (∀ x : M, 0 < vol x) ∨ (∀ x : M, vol x < 0) := by
    rcases lt_or_gt_of_ne (hvol_ne_zero (1 : M)) with hneg | hpos
    · right
      intro x
      rcases lt_or_gt_of_ne (hvol_ne_zero x) with hx_neg | hx_pos
      · exact hx_neg
      · exfalso
        have hmem0 : (0 : ℝ) ∈ Set.range vol :=
          hconn.Icc_subset ⟨1, rfl⟩ ⟨x, rfl⟩ ⟨hneg.le, hx_pos.le⟩
        obtain ⟨y, hy⟩ := hmem0
        exact hvol_ne_zero y hy
    · left
      intro x
      rcases lt_or_gt_of_ne (hvol_ne_zero x) with hx_neg | hx_pos
      · exfalso
        have hmem0 : (0 : ℝ) ∈ Set.range vol :=
          hconn.Icc_subset ⟨x, rfl⟩ ⟨1, rfl⟩ ⟨hx_neg.le, hpos.le⟩
        obtain ⟨y, hy⟩ := hmem0
        exact hvol_ne_zero y hy
      · exact hx_pos
  have hvol_int : MeasureTheory.Integrable vol μ :=
    hvol_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rcases hconst_sign with hpos | hneg
  · obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn ⟨(1 : M), Set.mem_univ _⟩ hvol_cont.continuousOn
    have hle : ∫ _ : M, vol x₀ ∂μ ≤ ∫ x : M, vol x ∂μ :=
      MeasureTheory.integral_mono (MeasureTheory.integrable_const _) hvol_int (fun x ↦ hx₀ (Set.mem_univ x))
    rw [MeasureTheory.integral_const, MeasureTheory.measureReal_def, hμ_univ, ENNReal.toReal_one, one_smul] at hle
    have h0 : ∫ x : M, vol x ∂μ = 0 := hint_zero
    linarith [hpos x₀]
  · obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMaxOn ⟨(1 : M), Set.mem_univ _⟩ hvol_cont.continuousOn
    have hle : ∫ x : M, vol x ∂μ ≤ ∫ _ : M, vol x₀ ∂μ :=
      MeasureTheory.integral_mono hvol_int (MeasureTheory.integrable_const _) (fun x ↦ hx₀ (Set.mem_univ x))
    rw [MeasureTheory.integral_const, MeasureTheory.measureReal_def, hμ_univ, ENNReal.toReal_one, one_smul] at hle
    have h0 : ∫ x : M, vol x ∂μ = 0 := hint_zero
    linarith [hneg x₀]

/-- Main homotopy + Haar-averaging contradiction theorem, parameterized by the clean outputs
of Modules 1–4. -/
theorem contradiction_of_kahler_unitary_data
    {n m : ℕ} (hm : 1 ≤ m) (hdim : 2 * m = n * n)
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M]
    (eHomeo : M ≃ₜ Matrix.unitaryGroup (Fin n) ℂ)
    (b_pi : Fin n × Fin n → unLieAlgPi n)
    (inner_pi : unLieAlgPi n → unLieAlgPi n → ℝ)
    (hspan_pi : ∀ X : unLieAlgPi n, X = ∑ p : Fin n × Fin n, inner_pi (b_pi p) X • b_pi p)
    (hbr_left : ∀ p q : Fin n × Fin n, inner_pi (b_pi p) (unBracketPi (b_pi p) (b_pi q)) = 0)
    (hbr_right : ∀ p q : Fin n × Fin n, inner_pi (b_pi q) (unBracketPi (b_pi p) (b_pi q)) = 0)
    (hH2_zero : ∀ c : unLieAlgPi n [⋀^Fin 2]→L[ℝ] ℝ,
      (∀ X Y Z : unLieAlgPi n,
        c ![unBracketPi X Y, Z] + c ![unBracketPi Y Z, X] + c ![unBracketPi Z X, Y] = 0) →
      ∃ lam : unLieAlgPi n →L[ℝ] ℝ, ∀ X Y : unLieAlgPi n, c ![X, Y] = lam (unBracketPi X Y))
    (omegaTilde : M → unLieAlgPi n [⋀^Fin 2]→L[ℝ] ℝ)
    (hω_cont : Continuous omegaTilde)
    (hω_diff : ∀ (x : M) (X : unLieAlgPi n),
      DifferentiableAt ℝ (fun Y : unLieAlgPi n ↦
        omegaTilde (eHomeo.symm (eHomeo x *
          ⟨NormedSpace.exp (Matrix.of Y.1), exp_mem_unitaryGroup_of_mem_unLieAlgPi Y⟩))) X)
    (hω_fderiv_cont : Continuous (fun p : M × unLieAlgPi n ↦
      fderiv ℝ (fun Y : unLieAlgPi n ↦
        omegaTilde (eHomeo.symm (eHomeo p.1 *
          ⟨NormedSpace.exp (Matrix.of Y.1), exp_mem_unitaryGroup_of_mem_unLieAlgPi Y⟩))) p.2))
    (hω_closed_phi : ∀ x : M,
      extDeriv (fun X : unLieAlgPi n ↦
        (omegaTilde (eHomeo.symm (eHomeo x *
          ⟨NormedSpace.exp (Matrix.of X.1), exp_mem_unitaryGroup_of_mem_unLieAlgPi X⟩))).compContinuousLinearMap
          (expLeftDeriv X)) 0 = 0)
    (hω_closed_psi : ∀ (A : unLieAlgPi n) (x : M) (t₀ : ℝ) (U V : unLieAlgPi n),
      let kForm : M → unLieAlgPi n [⋀^Fin 1]→L[ℝ] ℝ := fun y ↦
        ContinuousAlternatingMap.ofSubsingleton ℝ (unLieAlgPi n) ℝ (0 : Fin 1)
          (LinearMap.toContinuousLinearMap
            { toFun := fun W ↦
                omegaTilde (eHomeo.symm (⟨NormedSpace.exp (Matrix.of (t₀ • A).1),
                  exp_mem_unitaryGroup_of_mem_unLieAlgPi (t₀ • A)⟩ * eHomeo y)) ![adInvM eHomeo y A, W]
              map_add' := fun W₁ W₂ ↦ by
                have hupd : (![adInvM eHomeo y A, W₁ + W₂] : Fin 2 → unLieAlgPi n) =
                    Function.update ![adInvM eHomeo y A, 0] 1 (W₁ + W₂) := by ext k; fin_cases k <;> rfl
                rw [hupd, ContinuousAlternatingMap.map_update_add]
                have h1 : Function.update ![adInvM eHomeo y A, 0] 1 W₁ = ![adInvM eHomeo y A, W₁] := by
                  ext k; fin_cases k <;> rfl
                have h2 : Function.update ![adInvM eHomeo y A, 0] 1 W₂ = ![adInvM eHomeo y A, W₂] := by
                  ext k; fin_cases k <;> rfl
                rw [h1, h2]
              map_smul' := fun r W ↦ by
                have hupd : (![adInvM eHomeo y A, r • W] : Fin 2 → unLieAlgPi n) =
                    Function.update ![adInvM eHomeo y A, 0] 1 (r • W) := by ext k; fin_cases k <;> rfl
                rw [hupd, ContinuousAlternatingMap.map_update_smul, smul_eq_mul, RingHom.id_apply]
                congr 2; ext k; fin_cases k <;> rfl })
      HasDerivAt (fun t : ℝ ↦ omegaTilde (eHomeo.symm (⟨NormedSpace.exp (Matrix.of (t • A).1),
          exp_mem_unitaryGroup_of_mem_unLieAlgPi (t • A)⟩ * eHomeo x)) ![U, V])
        (extDeriv (fun X : unLieAlgPi n ↦
          (kForm (eHomeo.symm (eHomeo x *
            ⟨NormedSpace.exp (Matrix.of X.1), exp_mem_unitaryGroup_of_mem_unLieAlgPi X⟩))).compContinuousLinearMap
            (expLeftDeriv X)) 0 ![U, V]) t₀)
    (hω_top_ne_zero : ∀ x : M, wedgePow (omegaTilde x) m ≠ 0) :
    False := by
  let : Group M :=
    { mul := fun x y ↦ eHomeo.symm (eHomeo x * eHomeo y)
      one := eHomeo.symm 1
      inv := fun x ↦ eHomeo.symm (eHomeo x)⁻¹
      mul_assoc := fun x y z ↦ by
        change eHomeo.symm (eHomeo (eHomeo.symm (eHomeo x * eHomeo y)) * eHomeo z) =
          eHomeo.symm (eHomeo x * eHomeo (eHomeo.symm (eHomeo y * eHomeo z)))
        simp [mul_assoc]
      one_mul := fun x ↦ by
        change eHomeo.symm (eHomeo (eHomeo.symm 1) * eHomeo x) = x; simp
      mul_one := fun x ↦ by
        change eHomeo.symm (eHomeo x * eHomeo (eHomeo.symm 1)) = x; simp
      inv_mul_cancel := fun x ↦ by
        change eHomeo.symm (eHomeo (eHomeo.symm (eHomeo x)⁻¹) * eHomeo x) = eHomeo.symm 1; simp }
  have he_mul : ∀ x y : M, eHomeo (x * y) = eHomeo x * eHomeo y := fun x y ↦
    eHomeo.apply_symm_apply _
  have he_one : eHomeo (1 : M) = 1 := eHomeo.apply_symm_apply _
  have : IsTopologicalGroup M :=
    { continuous_mul := eHomeo.symm.continuous.comp
        ((eHomeo.continuous.comp continuous_fst).mul (eHomeo.continuous.comp continuous_snd))
      continuous_inv := eHomeo.symm.continuous.comp (eHomeo.continuous.inv) }
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  let K_univ : TopologicalSpace.PositiveCompacts M := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let μ : MeasureTheory.Measure M := MeasureTheory.Measure.haarMeasure K_univ
  have hμ_univ : μ Set.univ = 1 := MeasureTheory.Measure.haarMeasure_self
  have : MeasureTheory.IsProbabilityMeasure μ := ⟨hμ_univ⟩
  have : MeasureTheory.Measure.IsMulRightInvariant μ := isMulRightInvariant_haarMeasure_univ
  have hmul_expM : ∀ (x : M) (X : unLieAlgPi n),
      x * expM eHomeo X = eHomeo.symm (eHomeo x * ⟨NormedSpace.exp (Matrix.of X.1), exp_mem_unitaryGroup_of_mem_unLieAlgPi X⟩) :=
    fun x X ↦ by change eHomeo.symm (eHomeo x * eHomeo (eHomeo.symm _)) = _; simp
  have hexpM_mul : ∀ (A : unLieAlgPi n) (x : M),
      expM eHomeo A * x = eHomeo.symm (⟨NormedSpace.exp (Matrix.of A.1), exp_mem_unitaryGroup_of_mem_unLieAlgPi A⟩ * eHomeo x) :=
    fun A x ↦ by change eHomeo.symm (eHomeo (eHomeo.symm _) * eHomeo x) = _; simp
  have hω_diff' : ∀ (x : M) (X : unLieAlgPi n),
      DifferentiableAt ℝ (fun Y : unLieAlgPi n ↦ omegaTilde (x * expM eHomeo Y)) X := fun x X ↦ by
    simpa only [hmul_expM] using hω_diff x X
  have hω_fderiv_cont' : Continuous (fun p : M × unLieAlgPi n ↦
      fderiv ℝ (fun Y : unLieAlgPi n ↦ omegaTilde (p.1 * expM eHomeo Y)) p.2) := by
    simpa only [hmul_expM] using hω_fderiv_cont
  have hω_closed_phi' : ∀ x : M, dLM eHomeo omegaTilde x = 0 := fun x ↦ by
    simpa only [dLM, hmul_expM] using hω_closed_phi x
  have hω_closed_psi' : ∀ (A : unLieAlgPi n) (x : M) (t₀ : ℝ) (U V : unLieAlgPi n),
      HasDerivAt (fun t : ℝ ↦ omegaTilde (expM eHomeo (t • A) * x) ![U, V])
        (dLM eHomeo (kFormM eHomeo omegaTilde A t₀) x ![U, V]) t₀ := by
    intro A x t₀ U V
    have h0 := hω_closed_psi A x t₀ U V
    have hfun1 : (fun t : ℝ ↦ omegaTilde (eHomeo.symm (⟨NormedSpace.exp (Matrix.of (t • A).1),
          exp_mem_unitaryGroup_of_mem_unLieAlgPi (t • A)⟩ * eHomeo x)) ![U, V]) =
        fun t : ℝ ↦ omegaTilde (expM eHomeo (t • A) * x) ![U, V] :=
      funext fun t ↦ by rw [hexpM_mul]
    rw [hfun1] at h0
    refine h0.congr_deriv ?_
    change (extDeriv _ 0) ![U, V] = (extDeriv _ 0) ![U, V]
    congr 2; ext X w
    simp [kFormM, hexpM_mul, hmul_expM]
  obtain ⟨eta, etaDeriv, heta_cont, hetaDeriv_cont, heta_fd, hdL_eta⟩ :=
    exists_primitive_eta μ eHomeo he_mul he_one hH2_zero omegaTilde hω_cont hω_diff'
      hω_fderiv_cont' hω_closed_phi' hω_closed_psi'
  exact contradiction_of_exact_kahler hm hdim μ eHomeo he_mul he_one b_pi inner_pi
    hspan_pi hbr_left hbr_right omegaTilde hω_cont hω_diff' hω_fderiv_cont'
    hω_closed_phi' hω_top_ne_zero eta etaDeriv heta_cont hetaDeriv_cont heta_fd hdL_eta

end Homotopy

end KahlerUnitaryDisproof

open scoped Matrix.Norms.L2Operator in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_384149.main) := by
  rintro ⟨n, hn, m, M, _, _, _, _, _, _, ⟨ks⟩, f, hf, hrange⟩
  have hdim : 2 * m = n * n :=
    KahlerUnitaryDisproof.Transfer.two_mul_m_eq_n_sq f hf hrange
      (KahlerUnitaryDisproof.finrank_unLieAlgPi n)
  have hm : 1 ≤ m := by nlinarith
  let e : M ≃ₜ Matrix.unitaryGroup (Fin n) ℂ :=
    KahlerUnitaryDisproof.Transfer.eHomeo f hf hrange
  have : CompactSpace (Matrix.unitaryGroup (Fin n) ℂ) :=
    KahlerUnitaryDisproof.compactSpace_unitaryGroup n
  have : CompactSpace M := e.symm.compactSpace
  have : PathConnectedSpace (Matrix.unitaryGroup (Fin n) ℂ) :=
    KahlerUnitaryDisproof.pathConnectedSpace_unitaryGroup n
  have : ConnectedSpace M := by
    rw [connectedSpace_iff_univ]
    have h1 : IsConnected (e.symm '' (Set.univ : Set (Matrix.unitaryGroup (Fin n) ℂ))) :=
      isConnected_univ.image e.symm e.symm.continuous.continuousOn
    simpa [Set.image_univ, e.symm.surjective.range_eq] using h1
  have hphi_eq : ∀ (x : M) (Y : KahlerUnitaryDisproof.unLieAlgPi n),
      KahlerUnitaryDisproof.Transfer.phiMap f hf hrange x Y =
        e.symm (e x * ⟨NormedSpace.exp (Matrix.of Y.1),
          KahlerUnitaryDisproof.exp_mem_unitaryGroup_of_mem_unLieAlgPi Y⟩) := fun x Y ↦ by
    change e.symm (e x * e (e.symm _)) = _
    simp
  have hexp_mul_eq : ∀ (A : KahlerUnitaryDisproof.unLieAlgPi n) (x : M),
      KahlerUnitaryDisproof.Transfer.mulM f hf hrange
        (KahlerUnitaryDisproof.Transfer.expM f hf hrange A) x =
        e.symm (⟨NormedSpace.exp (Matrix.of A.1),
          KahlerUnitaryDisproof.exp_mem_unitaryGroup_of_mem_unLieAlgPi A⟩ * e x) := fun A x ↦ by
    change e.symm (e (e.symm _) * e x) = _
    simp
  have hadInv_eq : ∀ (y : M) (A : KahlerUnitaryDisproof.unLieAlgPi n),
      KahlerUnitaryDisproof.Transfer.adInv f y A =
        KahlerUnitaryDisproof.Homotopy.adInvM e y A := fun y A ↦ by
    apply KahlerUnitaryDisproof.unLieAlgPi.ext; ext i j; rfl
  refine KahlerUnitaryDisproof.Homotopy.contradiction_of_kahler_unitary_data
    hm hdim e (KahlerUnitaryDisproof.b_pi n) KahlerUnitaryDisproof.inner_pi
    KahlerUnitaryDisproof.hspan_pi KahlerUnitaryDisproof.hbr_left_pi KahlerUnitaryDisproof.hbr_right_pi
    (KahlerUnitaryDisproof.exists_coboundary_of_cocycle_pi hn)
    (KahlerUnitaryDisproof.Transfer.omegaTilde ks f hf hrange)
    (KahlerUnitaryDisproof.Transfer.contMDiff_omegaTilde ks f hf hrange).continuous
    (fun x X ↦ by
      simpa only [hphi_eq] using
        KahlerUnitaryDisproof.Transfer.differentiableAt_omegaTilde_phiMap ks f hf hrange x X)
    (by
      simpa only [hphi_eq] using
        KahlerUnitaryDisproof.Transfer.continuous_fderiv_omegaTilde_phiMap ks f hf hrange)
    (fun x ↦ by
      simpa only [KahlerUnitaryDisproof.Transfer.dL, hphi_eq] using
        KahlerUnitaryDisproof.Transfer.dL_omegaTilde_eq_zero ks f hf hrange x)
    (fun A x t₀ U V ↦ by
      have h0 := KahlerUnitaryDisproof.Transfer.hasDerivAt_omegaTilde_expM_mul ks f hf hrange A x t₀ U V
      have hfun : (fun t : ℝ ↦ KahlerUnitaryDisproof.Transfer.omegaTilde ks f hf hrange
            (KahlerUnitaryDisproof.Transfer.mulM f hf hrange
              (KahlerUnitaryDisproof.Transfer.expM f hf hrange (t • A)) x) ![U, V]) =
          fun t : ℝ ↦ KahlerUnitaryDisproof.Transfer.omegaTilde ks f hf hrange
            (e.symm (⟨NormedSpace.exp (Matrix.of (t • A).1),
              KahlerUnitaryDisproof.exp_mem_unitaryGroup_of_mem_unLieAlgPi (t • A)⟩ * e x)) ![U, V] :=
        funext fun t ↦ by rw [hexp_mul_eq]
      rw [hfun] at h0
      refine h0.congr_deriv ?_
      change (extDeriv _ 0) ![U, V] = (extDeriv _ 0) ![U, V]
      congr 2; ext X w
      simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
        KahlerUnitaryDisproof.Transfer.kForm_apply, hphi_eq, hexp_mul_eq, hadInv_eq]
      rfl)
    (KahlerUnitaryDisproof.Transfer.wedgePow_omegaTilde_ne_zero ks f hf hrange)

