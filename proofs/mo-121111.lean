import OMAStatements.S_mo_121111
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.MetricSpace.Contracting

open Matrix OMA.S_mo_121111
open scoped Matrix.Norms.Elementwise NNReal

/-! ### Section 1: Exact Schur-complement secular equation -/

private lemma fromBlocks_sub {k m : ℕ}
    (A₁ A₂ : Matrix (Fin k) (Fin k) ℂ) (B₁ B₂ : Matrix (Fin k) (Fin m) ℂ)
    (C₁ C₂ : Matrix (Fin m) (Fin k) ℂ) (D₁ D₂ : Matrix (Fin m) (Fin m) ℂ) :
    Matrix.fromBlocks A₁ B₁ C₁ D₁ - Matrix.fromBlocks A₂ B₂ C₂ D₂ =
      Matrix.fromBlocks (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) := by
  ext (i | i) (j | j) <;> simp

private lemma perturbed_eq_fromBlocks {k m : ℕ} (B : Matrix (Fin m) (Fin m) ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) (U : Matrix (Fin k) (Fin m) ℂ)
    (V : Matrix (Fin m) (Fin k) ℂ) (D : Matrix (Fin m) (Fin m) ℂ) (ε : ℂ) :
    perturbed B A U V D ε = Matrix.fromBlocks (ε • A) (ε • U) (ε • V) (B + ε • D) := by
  simp [perturbed, unperturbed, Matrix.fromBlocks_smul, Matrix.fromBlocks_add]

private lemma perturbed_sub_smul_one {k m : ℕ} (B : Matrix (Fin m) (Fin m) ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) (U : Matrix (Fin k) (Fin m) ℂ)
    (V : Matrix (Fin m) (Fin k) ℂ) (D : Matrix (Fin m) (Fin m) ℂ) (ε lam : ℂ) :
    perturbed B A U V D ε - lam • 1 =
      Matrix.fromBlocks (ε • A - lam • 1) (ε • U) (ε • V) (B + ε • D - lam • 1) := by
  rw [perturbed_eq_fromBlocks, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, fromBlocks_sub]
  simp

private lemma schur_secular {k m : ℕ} (B : Matrix (Fin m) (Fin m) ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) (U : Matrix (Fin k) (Fin m) ℂ)
    (V : Matrix (Fin m) (Fin k) ℂ) (D : Matrix (Fin m) (Fin m) ℂ) (ε lam : ℂ)
    (hD : IsUnit (B + ε • D - lam • 1).det) :
    (perturbed B A U V D ε - lam • 1).det =
      (B + ε • D - lam • 1).det *
        (ε • A - lam • 1 - (ε ^ 2) • (U * (B + ε • D - lam • 1)⁻¹ * V)).det := by
  rw [perturbed_sub_smul_one]
  have : Invertible (B + ε • D - lam • 1) := Matrix.invertibleOfIsUnitDet _ hD
  rw [Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv]
  congr 2
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]

private lemma schur_secular_scaled {k m : ℕ} (B : Matrix (Fin m) (Fin m) ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) (U : Matrix (Fin k) (Fin m) ℂ)
    (V : Matrix (Fin m) (Fin k) ℂ) (D : Matrix (Fin m) (Fin m) ℂ) (ε μ : ℂ)
    (hε : ε ≠ 0) (hD : IsUnit (B + ε • (D - μ • 1)).det) :
    (perturbed B A U V D ε - (ε * μ) • 1).det = 0 ↔
      (A - μ • 1 - ε • (U * (B + ε • (D - μ • 1))⁻¹ * V)).det = 0 := by
  have hB : B + ε • D - (ε * μ) • 1 = B + ε • (D - μ • 1) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hD' : IsUnit (B + ε • D - (ε * μ) • 1).det := hB ▸ hD
  rw [schur_secular B A U V D ε (ε * μ) hD', hB]
  have hfactor : ε • A - (ε * μ) • 1 - (ε ^ 2) • (U * (B + ε • (D - μ • 1))⁻¹ * V) =
      ε • (A - μ • 1 - ε • (U * (B + ε • (D - μ • 1))⁻¹ * V)) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hfactor, Matrix.det_smul, Fintype.card_fin]
  simp [hD.ne_zero, pow_ne_zero k hε]

/-! ### Section 2: Elementwise matrix norm inequalities and Banach fixed-point helper -/

private lemma entry_norm_le {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℂ) (i : Fin p) (j : Fin q) :
    ‖M i j‖ ≤ ‖M‖ :=
  (norm_le_pi_norm (M i) j).trans (norm_le_pi_norm M i)

private lemma norm_le_of_entry_le {p q : ℕ} {M : Matrix (Fin p) (Fin q) ℂ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i j, ‖M i j‖ ≤ c) : ‖M‖ ≤ c :=
  (pi_norm_le_iff_of_nonneg hc).mpr fun i => (pi_norm_le_iff_of_nonneg hc).mpr fun j => h i j

private lemma norm_mul_le_card {p q r : ℕ} (M : Matrix (Fin p) (Fin q) ℂ)
    (N : Matrix (Fin q) (Fin r) ℂ) :
    ‖M * N‖ ≤ (q : ℝ) * ‖M‖ * ‖N‖ := by
  refine norm_le_of_entry_le (by positivity) fun i j => ?_
  rw [Matrix.mul_apply]
  calc ‖∑ t : Fin q, M i t * N t j‖
      ≤ ∑ t : Fin q, ‖M i t * N t j‖ := norm_sum_le _ _
    _ = ∑ t : Fin q, ‖M i t‖ * ‖N t j‖ := by simp_rw [norm_mul]
    _ ≤ ∑ _t : Fin q, ‖M‖ * ‖N‖ :=
        Finset.sum_le_sum fun t _ =>
          mul_le_mul (entry_norm_le M i t) (entry_norm_le N t j) (norm_nonneg _) (norm_nonneg _)
    _ = (q : ℝ) * ‖M‖ * ‖N‖ := by simp [mul_assoc]

private lemma norm_one_le {p : ℕ} : ‖(1 : Matrix (Fin p) (Fin p) ℂ)‖ ≤ 1 := by
  refine norm_le_of_entry_le zero_le_one fun i j => ?_
  simp only [Matrix.one_apply]
  split_ifs <;> norm_num

private lemma exists_fixedPoint_closedBall {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : E → E} {R : ℝ} (hR : 0 ≤ R)
    (hmaps : ∀ x : E, ‖x‖ ≤ R → ‖f x‖ ≤ R)
    (hlip : ∀ x y : E, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖f x - f y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖) :
    ∃ x : E, ‖x‖ ≤ R ∧ f x = x := by
  let s : Set E := Metric.closedBall (0 : E) R
  have hsc : IsComplete s := Metric.isClosed_closedBall.isComplete
  have hsf : Set.MapsTo f s s := fun x hx => by
    simp only [s, Metric.mem_closedBall, dist_zero_right] at hx ⊢
    exact hmaps x hx
  let K : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hK : K < 1 := by
    change (1 / 2 : ℝ) < 1
    norm_num
  have hcw : ContractingWith K (hsf.restrict f s s) := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    have hx : ‖x.1‖ ≤ R := by have h := x.2; rwa [Metric.mem_closedBall, dist_zero_right] at h
    have hy : ‖y.1‖ ≤ R := by have h := y.2; rwa [Metric.mem_closedBall, dist_zero_right] at h
    change dist (f x.1) (f y.1) ≤ (1 / 2 : ℝ) * dist x.1 y.1
    rw [dist_eq_norm, dist_eq_norm]
    exact hlip x.1 y.1 hx hy
  have h0 : (0 : E) ∈ s := Metric.mem_closedBall_self hR
  obtain ⟨y, hy, hfix, _, _⟩ := hcw.exists_fixedPoint' hsc hsf h0 (edist_ne_top _ _)
  exact ⟨y, by simpa [s, Metric.mem_closedBall, dist_zero_right] using hy, hfix⟩

/-! ### Section 3: Riccati contractions, block algebra, and Kato perturbation package -/

private lemma exists_riccati_X {k m : ℕ} (B : Matrix (Fin m) (Fin m) ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) (U : Matrix (Fin k) (Fin m) ℂ)
    (V : Matrix (Fin m) (Fin k) ℂ) (D : Matrix (Fin m) (Fin m) ℂ)
    (hB : IsUnit B.det) (L : ℝ) (hL1 : 1 ≤ L)
    (hBinv : ‖B⁻¹‖ ≤ L) (hA : ‖A‖ ≤ L) (hU : ‖U‖ ≤ L) (hV : ‖V‖ ≤ L) (hD : ‖D‖ ≤ L)
    (hk : (k : ℝ) ≤ L) (hm : (m : ℝ) ≤ L)
    (ε : ℂ) (hε : ‖ε‖ < 1 / (16 * L ^ 6)) :
    ∃ X : Matrix (Fin m) (Fin k) ℂ,
      ‖X‖ ≤ 1 ∧
      B * X = ε • (-V + X * A - D * X + X * U * X) ∧
      ‖X‖ ≤ 4 * L ^ 5 * ‖ε‖ ∧
      ‖X - (-ε • (B⁻¹ * V))‖ ≤ 12 * L ^ 10 * ‖ε‖ ^ 2 := by
  have hL0 : 0 ≤ L := by linarith
  have hL_le_L3 : L ≤ L ^ 3 := by simpa using pow_le_pow_right₀ hL1 (by norm_num : 1 ≤ 3)
  have hL2_le_L3 : L ^ 2 ≤ L ^ 3 := pow_le_pow_right₀ hL1 (by norm_num : 2 ≤ 3)
  let Φ : Matrix (Fin m) (Fin k) ℂ → Matrix (Fin m) (Fin k) ℂ :=
    fun X => ε • (B⁻¹ * (-V + X * A - D * X + X * U * X))
  have hΦ_bound : ∀ X : Matrix (Fin m) (Fin k) ℂ, ‖X‖ ≤ 1 → ‖Φ X‖ ≤ 4 * L ^ 5 * ‖ε‖ := by
    intro X hX
    have h1 : ‖-V‖ ≤ L ^ 3 := by rw [norm_neg]; exact hV.trans hL_le_L3
    have h2 : ‖X * A‖ ≤ L ^ 3 :=
      (norm_mul_le_card X A).trans (by
        calc (k : ℝ) * ‖X‖ * ‖A‖ ≤ L * 1 * L := by gcongr
          _ = L ^ 2 := by ring
          _ ≤ L ^ 3 := hL2_le_L3)
    have h3 : ‖D * X‖ ≤ L ^ 3 :=
      (norm_mul_le_card D X).trans (by
        calc (m : ℝ) * ‖D‖ * ‖X‖ ≤ L * L * 1 := by gcongr
          _ = L ^ 2 := by ring
          _ ≤ L ^ 3 := hL2_le_L3)
    have h4 : ‖X * U * X‖ ≤ L ^ 3 := by
      have hXU : ‖X * U‖ ≤ L ^ 2 :=
        (norm_mul_le_card X U).trans (by
          calc (k : ℝ) * ‖X‖ * ‖U‖ ≤ L * 1 * L := by gcongr
            _ = L ^ 2 := by ring)
      exact (norm_mul_le_card (X * U) X).trans (by
        calc (m : ℝ) * ‖X * U‖ * ‖X‖ ≤ L * L ^ 2 * 1 := by gcongr
          _ = L ^ 3 := by ring)
    have hsum : ‖-V + X * A - D * X + X * U * X‖ ≤ 4 * L ^ 3 := by
      have s1 := norm_add_le (-V + X * A - D * X) (X * U * X)
      have s2 := norm_sub_le (-V + X * A) (D * X)
      have s3 := norm_add_le (-V) (X * A)
      linarith
    calc ‖Φ X‖ = ‖ε‖ * ‖B⁻¹ * (-V + X * A - D * X + X * U * X)‖ := norm_smul _ _
      _ ≤ ‖ε‖ * ((m : ℝ) * ‖B⁻¹‖ * ‖-V + X * A - D * X + X * U * X‖) :=
          mul_le_mul_of_nonneg_left (norm_mul_le_card B⁻¹ _) (norm_nonneg _)
      _ ≤ ‖ε‖ * (L * L * (4 * L ^ 3)) := by gcongr
      _ = 4 * L ^ 5 * ‖ε‖ := by ring
  have h4L : 4 * L ^ 5 * ‖ε‖ ≤ 1 / 2 := by
    have hpos : 0 < 16 * L ^ 6 := by positivity
    have hmul : ‖ε‖ * (16 * L ^ 6) < 1 := (lt_div_iff₀ hpos).mp hε
    have hL5 : 0 < L ^ 5 := pow_pos (by linarith) 5
    have hL56 : 4 * L ^ 5 * ‖ε‖ ≤ 4 * L ^ 6 * ‖ε‖ := by
      have : L ^ 5 ≤ L ^ 6 := pow_le_pow_right₀ hL1 (by norm_num)
      nlinarith [norm_nonneg ε]
    linarith
  have hmaps : ∀ X : Matrix (Fin m) (Fin k) ℂ, ‖X‖ ≤ 1 → ‖Φ X‖ ≤ 1 := fun X hX =>
    (hΦ_bound X hX).trans (by linarith)
  have hlip : ∀ X Y : Matrix (Fin m) (Fin k) ℂ, ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 →
      ‖Φ X - Φ Y‖ ≤ (1 / 2 : ℝ) * ‖X - Y‖ := by
    intro X Y hX hY
    have hdiff : Φ X - Φ Y =
        ε • (B⁻¹ * ((X - Y) * A - D * (X - Y) + (X - Y) * U * X + Y * U * (X - Y))) := by
      simp only [Φ, ← smul_sub, ← Matrix.mul_sub]
      congr 2
      simp only [Matrix.sub_mul, Matrix.mul_sub]
      abel
    rw [hdiff, norm_smul]
    have h1 : ‖(X - Y) * A‖ ≤ L ^ 3 * ‖X - Y‖ :=
      (norm_mul_le_card _ _).trans (by
        calc (k : ℝ) * ‖X - Y‖ * ‖A‖ ≤ L * ‖X - Y‖ * L := by gcongr
          _ = L ^ 2 * ‖X - Y‖ := by ring
          _ ≤ L ^ 3 * ‖X - Y‖ := mul_le_mul_of_nonneg_right hL2_le_L3 (norm_nonneg _))
    have h2 : ‖D * (X - Y)‖ ≤ L ^ 3 * ‖X - Y‖ :=
      (norm_mul_le_card _ _).trans (by
        calc (m : ℝ) * ‖D‖ * ‖X - Y‖ ≤ L * L * ‖X - Y‖ := by gcongr
          _ = L ^ 2 * ‖X - Y‖ := by ring
          _ ≤ L ^ 3 * ‖X - Y‖ := mul_le_mul_of_nonneg_right hL2_le_L3 (norm_nonneg _))
    have h3 : ‖(X - Y) * U * X‖ ≤ L ^ 3 * ‖X - Y‖ := by
      have hXU : ‖(X - Y) * U‖ ≤ L ^ 2 * ‖X - Y‖ :=
        (norm_mul_le_card _ _).trans (by
          calc (k : ℝ) * ‖X - Y‖ * ‖U‖ ≤ L * ‖X - Y‖ * L := by gcongr
            _ = L ^ 2 * ‖X - Y‖ := by ring)
      exact (norm_mul_le_card _ _).trans (by
        calc (m : ℝ) * ‖(X - Y) * U‖ * ‖X‖ ≤ L * (L ^ 2 * ‖X - Y‖) * 1 := by gcongr
          _ = L ^ 3 * ‖X - Y‖ := by ring)
    have h4 : ‖Y * U * (X - Y)‖ ≤ L ^ 3 * ‖X - Y‖ := by
      have hYU : ‖Y * U‖ ≤ L ^ 2 :=
        (norm_mul_le_card _ _).trans (by
          calc (k : ℝ) * ‖Y‖ * ‖U‖ ≤ L * 1 * L := by gcongr
            _ = L ^ 2 := by ring)
      exact (norm_mul_le_card _ _).trans (by
        calc (m : ℝ) * ‖Y * U‖ * ‖X - Y‖ ≤ L * L ^ 2 * ‖X - Y‖ := by gcongr
          _ = L ^ 3 * ‖X - Y‖ := by ring)
    have hsum : ‖(X - Y) * A - D * (X - Y) + (X - Y) * U * X + Y * U * (X - Y)‖ ≤
        4 * L ^ 3 * ‖X - Y‖ := by
      have s1 := norm_add_le ((X - Y) * A - D * (X - Y) + (X - Y) * U * X) (Y * U * (X - Y))
      have s2 := norm_add_le ((X - Y) * A - D * (X - Y)) ((X - Y) * U * X)
      have s3 := norm_sub_le ((X - Y) * A) (D * (X - Y))
      linarith
    calc ‖ε‖ * ‖B⁻¹ * ((X - Y) * A - D * (X - Y) + (X - Y) * U * X + Y * U * (X - Y))‖
        ≤ ‖ε‖ * ((m : ℝ) * ‖B⁻¹‖ * ‖(X - Y) * A - D * (X - Y) + (X - Y) * U * X + Y * U * (X - Y)‖) :=
          mul_le_mul_of_nonneg_left (norm_mul_le_card B⁻¹ _) (norm_nonneg _)
      _ ≤ ‖ε‖ * (L * L * (4 * L ^ 3 * ‖X - Y‖)) := by gcongr
      _ = (4 * L ^ 5 * ‖ε‖) * ‖X - Y‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖X - Y‖ := mul_le_mul_of_nonneg_right h4L (norm_nonneg _)
  obtain ⟨X, hX1, hfix⟩ := exists_fixedPoint_closedBall zero_le_one hmaps hlip
  have hX_norm : ‖X‖ ≤ 4 * L ^ 5 * ‖ε‖ := hfix ▸ hΦ_bound X hX1
  have hBX : B * X = ε • (-V + X * A - D * X + X * U * X) := by
    calc B * X = B * (ε • (B⁻¹ * (-V + X * A - D * X + X * U * X))) := congrArg (B * ·) hfix.symm
      _ = ε • ((B * B⁻¹) * (-V + X * A - D * X + X * U * X)) := by
          rw [Matrix.mul_smul, ← Matrix.mul_assoc]
      _ = ε • (-V + X * A - D * X + X * U * X) := by
          rw [Matrix.mul_nonsing_inv B hB, Matrix.one_mul]
  have hX_err : ‖X - (-ε • (B⁻¹ * V))‖ ≤ 12 * L ^ 10 * ‖ε‖ ^ 2 := by
    have hrew : X - (-ε • (B⁻¹ * V)) = ε • (B⁻¹ * (X * A - D * X + X * U * X)) := by
      calc X - (-ε • (B⁻¹ * V))
          = ε • (B⁻¹ * (-V + X * A - D * X + X * U * X)) + ε • (B⁻¹ * V) := by
            rw [neg_smul, sub_neg_eq_add]
            exact congrArg (· + ε • (B⁻¹ * V)) hfix.symm
        _ = ε • (B⁻¹ * (-V + X * A - D * X + X * U * X) + B⁻¹ * V) := (smul_add _ _ _).symm
        _ = ε • (B⁻¹ * (X * A - D * X + X * U * X)) := by
            rw [← Matrix.mul_add]
            congr 2
            abel
    rw [hrew, norm_smul]
    have h1 : ‖X * A‖ ≤ L ^ 3 * ‖X‖ :=
      (norm_mul_le_card _ _).trans (by
        calc (k : ℝ) * ‖X‖ * ‖A‖ ≤ L * ‖X‖ * L := by gcongr
          _ = L ^ 2 * ‖X‖ := by ring
          _ ≤ L ^ 3 * ‖X‖ := mul_le_mul_of_nonneg_right hL2_le_L3 (norm_nonneg _))
    have h2 : ‖D * X‖ ≤ L ^ 3 * ‖X‖ :=
      (norm_mul_le_card _ _).trans (by
        calc (m : ℝ) * ‖D‖ * ‖X‖ ≤ L * L * ‖X‖ := by gcongr
          _ = L ^ 2 * ‖X‖ := by ring
          _ ≤ L ^ 3 * ‖X‖ := mul_le_mul_of_nonneg_right hL2_le_L3 (norm_nonneg _))
    have h3 : ‖X * U * X‖ ≤ L ^ 3 * ‖X‖ := by
      have hXU : ‖X * U‖ ≤ L ^ 2 * ‖X‖ :=
        (norm_mul_le_card _ _).trans (by
          calc (k : ℝ) * ‖X‖ * ‖U‖ ≤ L * ‖X‖ * L := by gcongr
            _ = L ^ 2 * ‖X‖ := by ring)
      exact (norm_mul_le_card _ _).trans (by
        calc (m : ℝ) * ‖X * U‖ * ‖X‖ ≤ L * (L ^ 2 * ‖X‖) * 1 := by gcongr
          _ = L ^ 3 * ‖X‖ := by ring)
    have hsum : ‖X * A - D * X + X * U * X‖ ≤ 3 * L ^ 3 * ‖X‖ := by
      have s1 := norm_add_le (X * A - D * X) (X * U * X)
      have s2 := norm_sub_le (X * A) (D * X)
      linarith
    calc ‖ε‖ * ‖B⁻¹ * (X * A - D * X + X * U * X)‖
        ≤ ‖ε‖ * ((m : ℝ) * ‖B⁻¹‖ * ‖X * A - D * X + X * U * X‖) :=
          mul_le_mul_of_nonneg_left (norm_mul_le_card B⁻¹ _) (norm_nonneg _)
      _ ≤ ‖ε‖ * (L * L * (3 * L ^ 3 * ‖X‖)) := by gcongr
      _ ≤ ‖ε‖ * (L * L * (3 * L ^ 3 * (4 * L ^ 5 * ‖ε‖))) := by gcongr
      _ = 12 * L ^ 10 * ‖ε‖ ^ 2 := by ring
  exact ⟨X, hX1, hBX, hX_norm, hX_err⟩

private lemma exists_riccati_Y {k m : ℕ} (B : Matrix (Fin m) (Fin m) ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) (U : Matrix (Fin k) (Fin m) ℂ)
    (V : Matrix (Fin m) (Fin k) ℂ) (D : Matrix (Fin m) (Fin m) ℂ)
    (hB : IsUnit B.det) (L : ℝ) (hL1 : 1 ≤ L)
    (hBinv : ‖B⁻¹‖ ≤ L) (hA : ‖A‖ ≤ L) (hU : ‖U‖ ≤ L) (hV : ‖V‖ ≤ L) (hD : ‖D‖ ≤ L)
    (hk : (k : ℝ) ≤ L) (hm : (m : ℝ) ≤ L)
    (ε : ℂ) (hε : ‖ε‖ < 1 / (16 * L ^ 6)) :
    ∃ Y : Matrix (Fin k) (Fin m) ℂ,
      ‖Y‖ ≤ 1 ∧
      Y * B = ε • (-U + A * Y - Y * D + Y * V * Y) ∧
      ‖Y‖ ≤ 4 * L ^ 5 * ‖ε‖ ∧
      ‖Y - (-ε • (U * B⁻¹))‖ ≤ 12 * L ^ 10 * ‖ε‖ ^ 2 := by
  have hL0 : 0 ≤ L := by linarith
  have hL_le_L3 : L ≤ L ^ 3 := by simpa using pow_le_pow_right₀ hL1 (by norm_num : 1 ≤ 3)
  have hL2_le_L3 : L ^ 2 ≤ L ^ 3 := pow_le_pow_right₀ hL1 (by norm_num : 2 ≤ 3)
  let Ψ : Matrix (Fin k) (Fin m) ℂ → Matrix (Fin k) (Fin m) ℂ :=
    fun Y => ε • ((-U + A * Y - Y * D + Y * V * Y) * B⁻¹)
  have hΨ_bound : ∀ Y : Matrix (Fin k) (Fin m) ℂ, ‖Y‖ ≤ 1 → ‖Ψ Y‖ ≤ 4 * L ^ 5 * ‖ε‖ := by
    intro Y hY
    have h1 : ‖-U‖ ≤ L ^ 3 := by rw [norm_neg]; exact hU.trans hL_le_L3
    have h2 : ‖A * Y‖ ≤ L ^ 3 :=
      (norm_mul_le_card A Y).trans (by
        calc (k : ℝ) * ‖A‖ * ‖Y‖ ≤ L * L * 1 := by gcongr
          _ = L ^ 2 := by ring
          _ ≤ L ^ 3 := hL2_le_L3)
    have h3 : ‖Y * D‖ ≤ L ^ 3 :=
      (norm_mul_le_card Y D).trans (by
        calc (m : ℝ) * ‖Y‖ * ‖D‖ ≤ L * 1 * L := by gcongr
          _ = L ^ 2 := by ring
          _ ≤ L ^ 3 := hL2_le_L3)
    have h4 : ‖Y * V * Y‖ ≤ L ^ 3 := by
      have hYV : ‖Y * V‖ ≤ L ^ 2 :=
        (norm_mul_le_card Y V).trans (by
          calc (m : ℝ) * ‖Y‖ * ‖V‖ ≤ L * 1 * L := by gcongr
            _ = L ^ 2 := by ring)
      exact (norm_mul_le_card (Y * V) Y).trans (by
        calc (k : ℝ) * ‖Y * V‖ * ‖Y‖ ≤ L * L ^ 2 * 1 := by gcongr
          _ = L ^ 3 := by ring)
    have hsum : ‖-U + A * Y - Y * D + Y * V * Y‖ ≤ 4 * L ^ 3 := by
      have s1 := norm_add_le (-U + A * Y - Y * D) (Y * V * Y)
      have s2 := norm_sub_le (-U + A * Y) (Y * D)
      have s3 := norm_add_le (-U) (A * Y)
      linarith
    calc ‖Ψ Y‖ = ‖ε‖ * ‖(-U + A * Y - Y * D + Y * V * Y) * B⁻¹‖ := norm_smul _ _
      _ ≤ ‖ε‖ * ((m : ℝ) * ‖-U + A * Y - Y * D + Y * V * Y‖ * ‖B⁻¹‖) :=
          mul_le_mul_of_nonneg_left (norm_mul_le_card _ B⁻¹) (norm_nonneg _)
      _ ≤ ‖ε‖ * (L * (4 * L ^ 3) * L) := by gcongr
      _ = 4 * L ^ 5 * ‖ε‖ := by ring
  have h4L : 4 * L ^ 5 * ‖ε‖ ≤ 1 / 2 := by
    have hpos : 0 < 16 * L ^ 6 := by positivity
    have hmul : ‖ε‖ * (16 * L ^ 6) < 1 := (lt_div_iff₀ hpos).mp hε
    have hL56 : 4 * L ^ 5 * ‖ε‖ ≤ 4 * L ^ 6 * ‖ε‖ := by
      have : L ^ 5 ≤ L ^ 6 := pow_le_pow_right₀ hL1 (by norm_num)
      nlinarith [norm_nonneg ε]
    linarith
  have hmaps : ∀ Y : Matrix (Fin k) (Fin m) ℂ, ‖Y‖ ≤ 1 → ‖Ψ Y‖ ≤ 1 := fun Y hY =>
    (hΨ_bound Y hY).trans (by linarith)
  have hlip : ∀ X Y : Matrix (Fin k) (Fin m) ℂ, ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 →
      ‖Ψ X - Ψ Y‖ ≤ (1 / 2 : ℝ) * ‖X - Y‖ := by
    intro X Y hX hY
    have hdiff : Ψ X - Ψ Y =
        ε • ((A * (X - Y) - (X - Y) * D + (X - Y) * V * X + Y * V * (X - Y)) * B⁻¹) := by
      simp only [Ψ, ← smul_sub, ← Matrix.sub_mul]
      congr 2
      simp only [Matrix.sub_mul, Matrix.mul_sub]
      abel
    rw [hdiff, norm_smul]
    have h1 : ‖A * (X - Y)‖ ≤ L ^ 3 * ‖X - Y‖ :=
      (norm_mul_le_card _ _).trans (by
        calc (k : ℝ) * ‖A‖ * ‖X - Y‖ ≤ L * L * ‖X - Y‖ := by gcongr
          _ = L ^ 2 * ‖X - Y‖ := by ring
          _ ≤ L ^ 3 * ‖X - Y‖ := mul_le_mul_of_nonneg_right hL2_le_L3 (norm_nonneg _))
    have h2 : ‖(X - Y) * D‖ ≤ L ^ 3 * ‖X - Y‖ :=
      (norm_mul_le_card _ _).trans (by
        calc (m : ℝ) * ‖X - Y‖ * ‖D‖ ≤ L * ‖X - Y‖ * L := by gcongr
          _ = L ^ 2 * ‖X - Y‖ := by ring
          _ ≤ L ^ 3 * ‖X - Y‖ := mul_le_mul_of_nonneg_right hL2_le_L3 (norm_nonneg _))
    have h3 : ‖(X - Y) * V * X‖ ≤ L ^ 3 * ‖X - Y‖ := by
      have hXV : ‖(X - Y) * V‖ ≤ L ^ 2 * ‖X - Y‖ :=
        (norm_mul_le_card _ _).trans (by
          calc (m : ℝ) * ‖X - Y‖ * ‖V‖ ≤ L * ‖X - Y‖ * L := by gcongr
            _ = L ^ 2 * ‖X - Y‖ := by ring)
      exact (norm_mul_le_card _ _).trans (by
        calc (k : ℝ) * ‖(X - Y) * V‖ * ‖X‖ ≤ L * (L ^ 2 * ‖X - Y‖) * 1 := by gcongr
          _ = L ^ 3 * ‖X - Y‖ := by ring)
    have h4 : ‖Y * V * (X - Y)‖ ≤ L ^ 3 * ‖X - Y‖ := by
      have hYV : ‖Y * V‖ ≤ L ^ 2 :=
        (norm_mul_le_card _ _).trans (by
          calc (m : ℝ) * ‖Y‖ * ‖V‖ ≤ L * 1 * L := by gcongr
            _ = L ^ 2 := by ring)
      exact (norm_mul_le_card _ _).trans (by
        calc (k : ℝ) * ‖Y * V‖ * ‖X - Y‖ ≤ L * L ^ 2 * ‖X - Y‖ := by gcongr
          _ = L ^ 3 * ‖X - Y‖ := by ring)
    have hsum : ‖A * (X - Y) - (X - Y) * D + (X - Y) * V * X + Y * V * (X - Y)‖ ≤
        4 * L ^ 3 * ‖X - Y‖ := by
      have s1 := norm_add_le (A * (X - Y) - (X - Y) * D + (X - Y) * V * X) (Y * V * (X - Y))
      have s2 := norm_add_le (A * (X - Y) - (X - Y) * D) ((X - Y) * V * X)
      have s3 := norm_sub_le (A * (X - Y)) ((X - Y) * D)
      linarith
    calc ‖ε‖ * ‖(A * (X - Y) - (X - Y) * D + (X - Y) * V * X + Y * V * (X - Y)) * B⁻¹‖
        ≤ ‖ε‖ * ((m : ℝ) * ‖A * (X - Y) - (X - Y) * D + (X - Y) * V * X + Y * V * (X - Y)‖ * ‖B⁻¹‖) :=
          mul_le_mul_of_nonneg_left (norm_mul_le_card _ B⁻¹) (norm_nonneg _)
      _ ≤ ‖ε‖ * (L * (4 * L ^ 3 * ‖X - Y‖) * L) := by gcongr
      _ = (4 * L ^ 5 * ‖ε‖) * ‖X - Y‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖X - Y‖ := mul_le_mul_of_nonneg_right h4L (norm_nonneg _)
  obtain ⟨Y, hY1, hfix⟩ := exists_fixedPoint_closedBall zero_le_one hmaps hlip
  have hY_norm : ‖Y‖ ≤ 4 * L ^ 5 * ‖ε‖ := hfix ▸ hΨ_bound Y hY1
  have hYB : Y * B = ε • (-U + A * Y - Y * D + Y * V * Y) := by
    calc Y * B = (ε • ((-U + A * Y - Y * D + Y * V * Y) * B⁻¹)) * B := congrArg (· * B) hfix.symm
      _ = ε • ((-U + A * Y - Y * D + Y * V * Y) * (B⁻¹ * B)) := by
          rw [Matrix.smul_mul, Matrix.mul_assoc]
      _ = ε • (-U + A * Y - Y * D + Y * V * Y) := by
          rw [Matrix.nonsing_inv_mul B hB, Matrix.mul_one]
  have hY_err : ‖Y - (-ε • (U * B⁻¹))‖ ≤ 12 * L ^ 10 * ‖ε‖ ^ 2 := by
    have hrew : Y - (-ε • (U * B⁻¹)) = ε • ((A * Y - Y * D + Y * V * Y) * B⁻¹) := by
      calc Y - (-ε • (U * B⁻¹))
          = ε • ((-U + A * Y - Y * D + Y * V * Y) * B⁻¹) + ε • (U * B⁻¹) := by
            rw [neg_smul, sub_neg_eq_add]
            exact congrArg (· + ε • (U * B⁻¹)) hfix.symm
        _ = ε • ((-U + A * Y - Y * D + Y * V * Y) * B⁻¹ + U * B⁻¹) := (smul_add _ _ _).symm
        _ = ε • ((A * Y - Y * D + Y * V * Y) * B⁻¹) := by
            rw [← Matrix.add_mul]
            congr 2
            abel
    rw [hrew, norm_smul]
    have h1 : ‖A * Y‖ ≤ L ^ 3 * ‖Y‖ :=
      (norm_mul_le_card _ _).trans (by
        calc (k : ℝ) * ‖A‖ * ‖Y‖ ≤ L * L * ‖Y‖ := by gcongr
          _ = L ^ 2 * ‖Y‖ := by ring
          _ ≤ L ^ 3 * ‖Y‖ := mul_le_mul_of_nonneg_right hL2_le_L3 (norm_nonneg _))
    have h2 : ‖Y * D‖ ≤ L ^ 3 * ‖Y‖ :=
      (norm_mul_le_card _ _).trans (by
        calc (m : ℝ) * ‖Y‖ * ‖D‖ ≤ L * ‖Y‖ * L := by gcongr
          _ = L ^ 2 * ‖Y‖ := by ring
          _ ≤ L ^ 3 * ‖Y‖ := mul_le_mul_of_nonneg_right hL2_le_L3 (norm_nonneg _))
    have h3 : ‖Y * V * Y‖ ≤ L ^ 3 * ‖Y‖ := by
      have hYV : ‖Y * V‖ ≤ L ^ 2 * ‖Y‖ :=
        (norm_mul_le_card _ _).trans (by
          calc (m : ℝ) * ‖Y‖ * ‖V‖ ≤ L * ‖Y‖ * L := by gcongr
            _ = L ^ 2 * ‖Y‖ := by ring)
      exact (norm_mul_le_card _ _).trans (by
        calc (k : ℝ) * ‖Y * V‖ * ‖Y‖ ≤ L * (L ^ 2 * ‖Y‖) * 1 := by gcongr
          _ = L ^ 3 * ‖Y‖ := by ring)
    have hsum : ‖A * Y - Y * D + Y * V * Y‖ ≤ 3 * L ^ 3 * ‖Y‖ := by
      have s1 := norm_add_le (A * Y - Y * D) (Y * V * Y)
      have s2 := norm_sub_le (A * Y) (Y * D)
      linarith
    calc ‖ε‖ * ‖(A * Y - Y * D + Y * V * Y) * B⁻¹‖
        ≤ ‖ε‖ * ((m : ℝ) * ‖A * Y - Y * D + Y * V * Y‖ * ‖B⁻¹‖) :=
          mul_le_mul_of_nonneg_left (norm_mul_le_card _ B⁻¹) (norm_nonneg _)
      _ ≤ ‖ε‖ * (L * (3 * L ^ 3 * ‖Y‖) * L) := by gcongr
      _ ≤ ‖ε‖ * (L * (3 * L ^ 3 * (4 * L ^ 5 * ‖ε‖)) * L) := by gcongr
      _ = 12 * L ^ 10 * ‖ε‖ ^ 2 := by ring
  exact ⟨Y, hY1, hYB, hY_norm, hY_err⟩

private lemma exists_inv_one_add {k : ℕ} (W : Matrix (Fin k) (Fin k) ℂ)
    (hW : (k : ℝ) * ‖W‖ ≤ 1 / 2) :
    ∃ Z : Matrix (Fin k) (Fin k) ℂ,
      (1 + W) * Z = 1 ∧ Z * (1 + W) = 1 ∧ ‖Z‖ ≤ 2 ∧ ‖Z - 1‖ ≤ 2 * (k : ℝ) * ‖W‖ := by
  let Θ : Matrix (Fin k) (Fin k) ℂ → Matrix (Fin k) (Fin k) ℂ := fun Z => 1 - W * Z
  have hmaps : ∀ Z : Matrix (Fin k) (Fin k) ℂ, ‖Z‖ ≤ 2 → ‖Θ Z‖ ≤ 2 := by
    intro Z hZ
    have h1 : ‖W * Z‖ ≤ 1 := by
      calc ‖W * Z‖ ≤ (k : ℝ) * ‖W‖ * ‖Z‖ := norm_mul_le_card W Z
        _ ≤ (1 / 2) * 2 := by gcongr
        _ = 1 := by norm_num
    calc ‖1 - W * Z‖ ≤ ‖(1 : Matrix (Fin k) (Fin k) ℂ)‖ + ‖W * Z‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add norm_one_le h1
      _ = 2 := by norm_num
  have hlip : ∀ Z₁ Z₂ : Matrix (Fin k) (Fin k) ℂ, ‖Z₁‖ ≤ 2 → ‖Z₂‖ ≤ 2 →
      ‖Θ Z₁ - Θ Z₂‖ ≤ (1 / 2 : ℝ) * ‖Z₁ - Z₂‖ := by
    intro Z₁ Z₂ _ _
    have hdiff : Θ Z₁ - Θ Z₂ = -(W * (Z₁ - Z₂)) := by
      simp only [Θ, Matrix.mul_sub]
      abel
    rw [hdiff, norm_neg]
    calc ‖W * (Z₁ - Z₂)‖ ≤ (k : ℝ) * ‖W‖ * ‖Z₁ - Z₂‖ := norm_mul_le_card _ _
      _ ≤ (1 / 2 : ℝ) * ‖Z₁ - Z₂‖ := mul_le_mul_of_nonneg_right hW (norm_nonneg _)
  obtain ⟨Z, hZ2, hfix⟩ := exists_fixedPoint_closedBall (by norm_num : (0 : ℝ) ≤ 2) hmaps hlip
  have hleft : (1 + W) * Z = 1 := by
    have h1 : Z + W * Z = 1 := by
      calc Z + W * Z = (1 - W * Z) + W * Z := congrArg (· + W * Z) hfix.symm
        _ = 1 := sub_add_cancel _ _
    rw [Matrix.add_mul, Matrix.one_mul, h1]
  have hright : Z * (1 + W) = 1 := mul_eq_one_comm.mp hleft
  have herr : ‖Z - 1‖ ≤ 2 * (k : ℝ) * ‖W‖ := by
    have h1 : Z - 1 = -(W * Z) := by
      conv_lhs => rw [← hfix]
      simp [Θ]
    rw [h1, norm_neg]
    calc ‖W * Z‖ ≤ (k : ℝ) * ‖W‖ * ‖Z‖ := norm_mul_le_card W Z
      _ ≤ (k : ℝ) * ‖W‖ * 2 := by gcongr
      _ = 2 * (k : ℝ) * ‖W‖ := by ring
  exact ⟨Z, hleft, hright, hZ2, herr⟩

private lemma kato_block_algebra {k m : ℕ} (B : Matrix (Fin m) (Fin m) ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) (U : Matrix (Fin k) (Fin m) ℂ)
    (V : Matrix (Fin m) (Fin k) ℂ) (D : Matrix (Fin m) (Fin m) ℂ) (ε : ℂ)
    (X : Matrix (Fin m) (Fin k) ℂ) (Y : Matrix (Fin k) (Fin m) ℂ) (Z : Matrix (Fin k) (Fin k) ℂ)
    (hBX : B * X = ε • (-V + X * A - D * X + X * U * X))
    (hYB : Y * B = ε • (-U + A * Y - Y * D + Y * V * Y))
    (hZ_left : (1 + Y * X) * Z = 1) (hZ_right : Z * (1 + Y * X) = 1) :
    let Pε : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℂ :=
      Matrix.fromBlocks Z (Z * Y) (X * Z) (X * Z * Y)
    let Hε : Matrix (Fin k) (Fin k) ℂ := ε • A + ε • (U * X)
    Pε * Pε = Pε ∧
    Pε * perturbed B A U V D ε = perturbed B A U V D ε * Pε ∧
    Pε.trace = (k : ℂ) ∧
    (∀ lam : ℂ, (Hε - lam • 1).det = 0 → (perturbed B A U V D ε - lam • 1).det = 0) := by
  intro Pε Hε
  let Hε' : Matrix (Fin k) (Fin k) ℂ := ε • A + ε • (Y * V)
  let Mε := perturbed B A U V D ε
  have hMε : Mε = Matrix.fromBlocks (ε • A) (ε • U) (ε • V) (B + ε • D) :=
    perturbed_eq_fromBlocks B A U V D ε
  have hP_idem : Pε * Pε = Pε := by
    simp only [Pε, Matrix.fromBlocks_multiply]
    have hmid : Z * Z + Z * Y * (X * Z) = Z := by
      calc Z * Z + Z * Y * (X * Z) = Z * ((1 + Y * X) * Z) := by
            simp only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_assoc]
        _ = Z := by rw [hZ_left, Matrix.mul_one]
    have h12 : Z * (Z * Y) + Z * Y * (X * Z * Y) = Z * Y := by
      calc Z * (Z * Y) + Z * Y * (X * Z * Y) = (Z * Z + Z * Y * (X * Z)) * Y := by
            simp only [Matrix.add_mul, Matrix.mul_assoc]
        _ = Z * Y := by rw [hmid]
    have h21 : X * Z * Z + X * Z * Y * (X * Z) = X * Z := by
      calc X * Z * Z + X * Z * Y * (X * Z) = X * (Z * Z + Z * Y * (X * Z)) := by
            simp only [Matrix.mul_add, Matrix.mul_assoc]
        _ = X * Z := by rw [hmid]
    have h22 : X * Z * (Z * Y) + X * Z * Y * (X * Z * Y) = X * Z * Y := by
      calc X * Z * (Z * Y) + X * Z * Y * (X * Z * Y) =
            X * (Z * Z + Z * Y * (X * Z)) * Y := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = X * Z * Y := by rw [hmid]
    rw [hmid, h12, h21, h22]
  have hP_trace : Pε.trace = (k : ℂ) := by
    have htr_fb : Pε.trace = Z.trace + (X * Z * Y).trace := by
      simp [Pε, Matrix.trace, Matrix.diag]
    rw [htr_fb]
    have hcyc : (X * Z * Y).trace = (Y * X * Z).trace := by
      rw [Matrix.trace_mul_comm (X * Z) Y, Matrix.mul_assoc]
    rw [hcyc, ← Matrix.trace_add]
    calc (Z + Y * X * Z).trace = ((1 + Y * X) * Z).trace := by
          rw [Matrix.add_mul, Matrix.one_mul]
      _ = (1 : Matrix (Fin k) (Fin k) ℂ).trace := by rw [hZ_left]
      _ = (k : ℂ) := by simp
  let CX : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℂ := Matrix.fromBlocks 1 0 X 0
  let RY : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℂ := Matrix.fromBlocks 1 Y 0 0
  let DH : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℂ := Matrix.fromBlocks Hε 0 0 0
  let DH' : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℂ := Matrix.fromBlocks Hε' 0 0 0
  let DZ : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℂ := Matrix.fromBlocks Z 0 0 0
  have hMC : Mε * CX = CX * DH := by
    simp only [CX, DH, hMε, Matrix.fromBlocks_multiply]
    congr 1
    · simp [Hε, Matrix.smul_mul]
    · simp
    · simp only [Matrix.mul_one, Matrix.mul_zero, add_zero]
      simp only [Hε, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        hBX, smul_add, smul_sub, smul_neg, Matrix.mul_assoc]
      abel
    · simp
  have hRM : RY * Mε = DH' * RY := by
    simp only [RY, DH', hMε, Matrix.fromBlocks_multiply]
    congr 1
    · simp [Hε', Matrix.mul_smul]
    · simp only [Matrix.one_mul, Matrix.mul_zero, add_zero]
      simp only [Hε', Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        hYB, smul_add, smul_sub, smul_neg, Matrix.mul_assoc]
      abel
    · simp
    · simp
  have hcomm_H : (1 + Y * X) * Hε = Hε' * (1 + Y * X) := by
    have hassoc : (RY * Mε) * CX = RY * (Mε * CX) := Matrix.mul_assoc RY Mε CX
    rw [hRM, hMC] at hassoc
    simp only [RY, CX, DH, DH', Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_zero, Matrix.zero_mul, add_zero] at hassoc
    have h11 := congrArg (fun M => M.toBlocks₁₁) hassoc
    simpa [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc] using
      h11.symm
  have hHZ : Hε * Z = Z * Hε' := by
    calc Hε * Z = Z * ((1 + Y * X) * Hε) * Z := by
          rw [← Matrix.mul_assoc Z, hZ_right, Matrix.one_mul]
      _ = Z * (Hε' * (1 + Y * X)) * Z := by rw [hcomm_H]
      _ = Z * Hε' * ((1 + Y * X) * Z) := by simp only [Matrix.mul_assoc]
      _ = Z * Hε' := by rw [hZ_left, Matrix.mul_one]
  have hP_fac : Pε = CX * DZ * RY := by
    simp [Pε, CX, DZ, RY, Matrix.fromBlocks_multiply, Matrix.mul_assoc]
  have hP_comm : Pε * Mε = Mε * Pε := by
    have hDZ_DH' : DZ * DH' = Matrix.fromBlocks (Z * Hε') 0 0 0 := by
      simp [DZ, DH', Matrix.fromBlocks_multiply]
    have hDH_DZ : DH * DZ = Matrix.fromBlocks (Hε * Z) 0 0 0 := by
      simp [DH, DZ, Matrix.fromBlocks_multiply]
    calc Pε * Mε = CX * DZ * (RY * Mε) := by rw [hP_fac]; simp only [Matrix.mul_assoc]
      _ = CX * (DZ * DH') * RY := by rw [hRM]; simp only [Matrix.mul_assoc]
      _ = CX * (DH * DZ) * RY := by rw [hDZ_DH', hDH_DZ, hHZ]
      _ = (CX * DH) * DZ * RY := by simp only [Matrix.mul_assoc]
      _ = Mε * Pε := by rw [← hMC, hP_fac]; simp only [Matrix.mul_assoc]
  have heig_H : ∀ lam : ℂ, (Hε - lam • 1).det = 0 → (Mε - lam • 1).det = 0 := by
    intro lam hlam
    let S : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℂ := Matrix.fromBlocks 1 0 X 1
    let Sinv : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℂ := Matrix.fromBlocks 1 0 (-X) 1
    have hSS : Sinv * S = 1 := by
      simp [S, Sinv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
    have hconj : Sinv * (Mε - lam • 1) * S =
        Matrix.fromBlocks (Hε - lam • 1) (ε • U) 0 (B + ε • D - ε • (X * U) - lam • 1) := by
      rw [hMε, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, fromBlocks_sub]
      simp only [S, Sinv, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, sub_zero, smul_zero]
      congr 1
      · simp only [Hε, Matrix.smul_mul]
        abel
      · simp only [Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, hBX, smul_add,
          smul_sub, smul_neg, Matrix.mul_assoc]
        abel
      · simp only [Matrix.neg_mul, Matrix.mul_smul, smul_neg]
        abel
    have hdet_S : Sinv.det * S.det = 1 := by
      rw [← Matrix.det_mul, hSS, Matrix.det_one]
    have hdet_eq : (Mε - lam • 1).det = (Sinv * (Mε - lam • 1) * S).det := by
      rw [Matrix.det_mul, Matrix.det_mul]
      calc (Mε - lam • 1).det = (Sinv.det * S.det) * (Mε - lam • 1).det := by rw [hdet_S, one_mul]
        _ = Sinv.det * (Mε - lam • 1).det * S.det := by ring
    rw [hdet_eq, hconj, Matrix.det_fromBlocks_zero₂₁, hlam, zero_mul]
  exact ⟨hP_idem, hP_comm, hP_trace, heig_H⟩

private lemma kato_norm_bounds {k m : ℕ} (B : Matrix (Fin m) (Fin m) ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) (U : Matrix (Fin k) (Fin m) ℂ)
    (V : Matrix (Fin m) (Fin k) ℂ) (L : ℝ) (hL1 : 1 ≤ L)
    (hU : ‖U‖ ≤ L) (hk : (k : ℝ) ≤ L) (hm : (m : ℝ) ≤ L) (ε : ℂ)
    (X : Matrix (Fin m) (Fin k) ℂ) (Y : Matrix (Fin k) (Fin m) ℂ) (Z : Matrix (Fin k) (Fin k) ℂ)
    (hX1 : ‖X‖ ≤ 1) (hY1 : ‖Y‖ ≤ 1)
    (hX_norm : ‖X‖ ≤ 4 * L ^ 5 * ‖ε‖) (hY_norm : ‖Y‖ ≤ 4 * L ^ 5 * ‖ε‖)
    (hX_err : ‖X - (-ε • (B⁻¹ * V))‖ ≤ 12 * L ^ 10 * ‖ε‖ ^ 2)
    (hY_err : ‖Y - (-ε • (U * B⁻¹))‖ ≤ 12 * L ^ 10 * ‖ε‖ ^ 2)
    (hZ2 : ‖Z‖ ≤ 2) (hZ_err : ‖Z - 1‖ ≤ 2 * (k : ℝ) * ‖Y * X‖) :
    let Pε : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℂ :=
      Matrix.fromBlocks Z (Z * Y) (X * Z) (X * Z * Y)
    let Hε : Matrix (Fin k) (Fin k) ℂ := ε • A + ε • (U * X)
    (∀ i j, ‖(Pε - (katoP0 k m + ε • katoP1 B U V)) i j‖ ≤ 200 * L ^ 18 * ‖ε‖ ^ 2) ∧
    (∀ i j, ‖(Hε - (ε • A - (ε ^ 2) • (U * B⁻¹ * V))) i j‖ ≤ 200 * L ^ 18 * ‖ε‖ ^ 3) := by
  intro Pε Hε
  have hL0 : 0 ≤ L := by linarith
  have hL10 : L ^ 10 ≤ L ^ 13 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL12 : L ^ 12 ≤ L ^ 18 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL13 : L ^ 13 ≤ L ^ 18 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL12_nn : 0 ≤ L ^ 12 := by positivity
  have hL13_nn : 0 ≤ L ^ 13 := by positivity
  have hYX_norm : ‖Y * X‖ ≤ 16 * L ^ 11 * ‖ε‖ ^ 2 := by
    calc ‖Y * X‖ ≤ (m : ℝ) * ‖Y‖ * ‖X‖ := norm_mul_le_card Y X
      _ ≤ L * (4 * L ^ 5 * ‖ε‖) * (4 * L ^ 5 * ‖ε‖) := by gcongr
      _ = 16 * L ^ 11 * ‖ε‖ ^ 2 := by ring
  have hZ_bound : ‖Z - 1‖ ≤ 32 * L ^ 12 * ‖ε‖ ^ 2 := by
    calc ‖Z - 1‖ ≤ 2 * (k : ℝ) * ‖Y * X‖ := hZ_err
      _ ≤ 2 * L * (16 * L ^ 11 * ‖ε‖ ^ 2) := by gcongr
      _ = 32 * L ^ 12 * ‖ε‖ ^ 2 := by ring
  have h12_bound : ‖Z * Y - ε • (-U * B⁻¹)‖ ≤ 44 * L ^ 13 * ‖ε‖ ^ 2 := by
    have hrew : Z * Y - ε • (-U * B⁻¹) = (Z - 1) * Y + (Y - (-ε • (U * B⁻¹))) := by
      simp only [Matrix.sub_mul, Matrix.one_mul, neg_smul, Matrix.neg_mul, smul_neg]
      abel
    rw [hrew]
    have h1 : ‖(Z - 1) * Y‖ ≤ 32 * L ^ 13 * ‖ε‖ ^ 2 := by
      calc ‖(Z - 1) * Y‖ ≤ (k : ℝ) * ‖Z - 1‖ * ‖Y‖ := norm_mul_le_card _ _
        _ ≤ L * (32 * L ^ 12 * ‖ε‖ ^ 2) * 1 := by gcongr
        _ = 32 * L ^ 13 * ‖ε‖ ^ 2 := by ring
    have h2 : ‖Y - (-ε • (U * B⁻¹))‖ ≤ 12 * L ^ 13 * ‖ε‖ ^ 2 :=
      hY_err.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
    exact (norm_add_le _ _).trans (by linarith)
  have h21_bound : ‖X * Z - ε • (-B⁻¹ * V)‖ ≤ 44 * L ^ 13 * ‖ε‖ ^ 2 := by
    have hrew : X * Z - ε • (-B⁻¹ * V) = X * (Z - 1) + (X - (-ε • (B⁻¹ * V))) := by
      simp only [Matrix.mul_sub, Matrix.mul_one, neg_smul, Matrix.neg_mul, smul_neg]
      abel
    rw [hrew]
    have h1 : ‖X * (Z - 1)‖ ≤ 32 * L ^ 13 * ‖ε‖ ^ 2 := by
      calc ‖X * (Z - 1)‖ ≤ (k : ℝ) * ‖X‖ * ‖Z - 1‖ := norm_mul_le_card _ _
        _ ≤ L * 1 * (32 * L ^ 12 * ‖ε‖ ^ 2) := by gcongr
        _ = 32 * L ^ 13 * ‖ε‖ ^ 2 := by ring
    have h2 : ‖X - (-ε • (B⁻¹ * V))‖ ≤ 12 * L ^ 13 * ‖ε‖ ^ 2 :=
      hX_err.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
    exact (norm_add_le _ _).trans (by linarith)
  have h22_bound : ‖X * Z * Y‖ ≤ 32 * L ^ 12 * ‖ε‖ ^ 2 := by
    have hXZ : ‖X * Z‖ ≤ 8 * L ^ 6 * ‖ε‖ := by
      calc ‖X * Z‖ ≤ (k : ℝ) * ‖X‖ * ‖Z‖ := norm_mul_le_card X Z
        _ ≤ L * (4 * L ^ 5 * ‖ε‖) * 2 := by gcongr
        _ = 8 * L ^ 6 * ‖ε‖ := by ring
    calc ‖X * Z * Y‖ ≤ (k : ℝ) * ‖X * Z‖ * ‖Y‖ := norm_mul_le_card (X * Z) Y
      _ ≤ L * (8 * L ^ 6 * ‖ε‖) * (4 * L ^ 5 * ‖ε‖) := by gcongr
      _ = 32 * L ^ 12 * ‖ε‖ ^ 2 := by ring
  constructor
  · have hdiff_blocks : Pε - (katoP0 k m + ε • katoP1 B U V) =
        Matrix.fromBlocks (Z - 1) (Z * Y - ε • (-U * B⁻¹)) (X * Z - ε • (-B⁻¹ * V)) (X * Z * Y) := by
      simp [Pε, katoP0, katoP1, Matrix.fromBlocks_smul, Matrix.fromBlocks_add, fromBlocks_sub]
    rw [hdiff_blocks]
    intro i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        exact (entry_norm_le (Z - 1) i j).trans
          (hZ_bound.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)))
      | inr j =>
        exact (entry_norm_le _ i j).trans
          (h12_bound.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)))
    | inr i =>
      cases j with
      | inl j =>
        exact (entry_norm_le _ i j).trans
          (h21_bound.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)))
      | inr j =>
        exact (entry_norm_le _ i j).trans
          (h22_bound.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)))
  · have hnorm : ‖Hε - (ε • A - (ε ^ 2) • (U * B⁻¹ * V))‖ ≤ 200 * L ^ 18 * ‖ε‖ ^ 3 := by
      have hrew : Hε - (ε • A - (ε ^ 2) • (U * B⁻¹ * V)) =
          ε • (U * (X - (-ε • (B⁻¹ * V)))) := by
        rw [neg_smul, sub_neg_eq_add, Matrix.mul_add, Matrix.mul_smul, smul_add, smul_smul, ← sq,
          ← Matrix.mul_assoc]
        dsimp only [Hε]
        abel
      rw [hrew, norm_smul]
      calc ‖ε‖ * ‖U * (X - (-ε • (B⁻¹ * V)))‖
          ≤ ‖ε‖ * ((m : ℝ) * ‖U‖ * ‖X - (-ε • (B⁻¹ * V))‖) :=
            mul_le_mul_of_nonneg_left (norm_mul_le_card U _) (norm_nonneg _)
        _ ≤ ‖ε‖ * (L * L * (12 * L ^ 10 * ‖ε‖ ^ 2)) := by gcongr
        _ = 12 * L ^ 12 * ‖ε‖ ^ 3 := by ring
        _ ≤ 200 * L ^ 18 * ‖ε‖ ^ 3 :=
            mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (norm_nonneg _) 3)
    intro i j
    exact (entry_norm_le _ i j).trans hnorm

private lemma hkYX_le_half {k m : ℕ} (X : Matrix (Fin m) (Fin k) ℂ) (Y : Matrix (Fin k) (Fin m) ℂ)
    (L : ℝ) (hL1 : 1 ≤ L) (hk : (k : ℝ) ≤ L) (hm : (m : ℝ) ≤ L) (ε : ℂ)
    (hε : ‖ε‖ < 1 / (16 * L ^ 6))
    (hX_norm : ‖X‖ ≤ 4 * L ^ 5 * ‖ε‖) (hY_norm : ‖Y‖ ≤ 4 * L ^ 5 * ‖ε‖) :
    (k : ℝ) * ‖Y * X‖ ≤ 1 / 2 := by
  have hL0 : 0 ≤ L := by linarith
  have hYX : ‖Y * X‖ ≤ 16 * L ^ 11 * ‖ε‖ ^ 2 := by
    calc ‖Y * X‖ ≤ (m : ℝ) * ‖Y‖ * ‖X‖ := norm_mul_le_card Y X
      _ ≤ L * (4 * L ^ 5 * ‖ε‖) * (4 * L ^ 5 * ‖ε‖) := by gcongr
      _ = 16 * L ^ 11 * ‖ε‖ ^ 2 := by ring
  have hε_lt : ‖ε‖ * (16 * L ^ 6) < 1 := (lt_div_iff₀ (by positivity)).mp hε
  have hsq : ‖ε‖ ^ 2 * (256 * L ^ 12) ≤ 1 := by
    have hnn : 0 ≤ ‖ε‖ * (16 * L ^ 6) := by positivity
    have h1 : (‖ε‖ * (16 * L ^ 6)) ^ 2 ≤ 1 ^ 2 := by nlinarith
    linarith
  calc (k : ℝ) * ‖Y * X‖ ≤ L * (16 * L ^ 11 * ‖ε‖ ^ 2) := by gcongr
    _ = (16 * L ^ 12) * ‖ε‖ ^ 2 := by ring
    _ ≤ 1 / 2 := by linarith

private lemma kato_perturbation_package {k m : ℕ} (B : Matrix (Fin m) (Fin m) ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) (U : Matrix (Fin k) (Fin m) ℂ)
    (V : Matrix (Fin m) (Fin k) ℂ) (D : Matrix (Fin m) (Fin m) ℂ)
    (hB : IsUnit B.det) :
    ∃ (δ C : ℝ), 0 < δ ∧ 0 < C ∧
      ∃ (P : ℂ → Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℂ)
        (H_eff : ℂ → Matrix (Fin k) (Fin k) ℂ),
        ∀ ε : ℂ, ‖ε‖ < δ →
          P ε * P ε = P ε ∧
          P ε * perturbed B A U V D ε = perturbed B A U V D ε * P ε ∧
          (P ε).trace = (k : ℂ) ∧
          (∀ i j, ‖(P ε - (katoP0 k m + ε • katoP1 B U V)) i j‖ ≤ C * ‖ε‖ ^ 2) ∧
          (∀ lam : ℂ, (H_eff ε - lam • 1).det = 0 →
            (perturbed B A U V D ε - lam • 1).det = 0) ∧
          (∀ i j, ‖(H_eff ε - (ε • A - (ε ^ 2) • (U * B⁻¹ * V))) i j‖ ≤ C * ‖ε‖ ^ 3) := by
  classical
  set L : ℝ := 1 + ‖B⁻¹‖ + ‖A‖ + ‖U‖ + ‖V‖ + ‖D‖ + (k : ℝ) + (m : ℝ)
  have hL1 : 1 ≤ L := by
    have : 0 ≤ ‖B⁻¹‖ + ‖A‖ + ‖U‖ + ‖V‖ + ‖D‖ + (k : ℝ) + (m : ℝ) := by positivity
    linarith
  have hBinv : ‖B⁻¹‖ ≤ L := by
    have : 0 ≤ 1 + ‖A‖ + ‖U‖ + ‖V‖ + ‖D‖ + (k : ℝ) + (m : ℝ) := by positivity
    linarith
  have hA : ‖A‖ ≤ L := by
    have : 0 ≤ 1 + ‖B⁻¹‖ + ‖U‖ + ‖V‖ + ‖D‖ + (k : ℝ) + (m : ℝ) := by positivity
    linarith
  have hU : ‖U‖ ≤ L := by
    have : 0 ≤ 1 + ‖B⁻¹‖ + ‖A‖ + ‖V‖ + ‖D‖ + (k : ℝ) + (m : ℝ) := by positivity
    linarith
  have hV : ‖V‖ ≤ L := by
    have : 0 ≤ 1 + ‖B⁻¹‖ + ‖A‖ + ‖U‖ + ‖D‖ + (k : ℝ) + (m : ℝ) := by positivity
    linarith
  have hD : ‖D‖ ≤ L := by
    have : 0 ≤ 1 + ‖B⁻¹‖ + ‖A‖ + ‖U‖ + ‖V‖ + (k : ℝ) + (m : ℝ) := by positivity
    linarith
  have hk : (k : ℝ) ≤ L := by
    have : 0 ≤ 1 + ‖B⁻¹‖ + ‖A‖ + ‖U‖ + ‖V‖ + ‖D‖ + (m : ℝ) := by positivity
    linarith
  have hm : (m : ℝ) ≤ L := by
    have : 0 ≤ 1 + ‖B⁻¹‖ + ‖A‖ + ‖U‖ + ‖V‖ + ‖D‖ + (k : ℝ) := by positivity
    linarith
  set δ : ℝ := 1 / (16 * L ^ 6)
  have hδ_pos : 0 < δ := by positivity
  set C : ℝ := 200 * L ^ 18
  have hC_pos : 0 < C := by positivity
  have hdata : ∀ ε : ℂ, ‖ε‖ < δ →
      ∃ (Pε : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℂ) (Hε : Matrix (Fin k) (Fin k) ℂ),
        Pε * Pε = Pε ∧
        Pε * perturbed B A U V D ε = perturbed B A U V D ε * Pε ∧
        Pε.trace = (k : ℂ) ∧
        (∀ i j, ‖(Pε - (katoP0 k m + ε • katoP1 B U V)) i j‖ ≤ C * ‖ε‖ ^ 2) ∧
        (∀ lam : ℂ, (Hε - lam • 1).det = 0 →
          (perturbed B A U V D ε - lam • 1).det = 0) ∧
        (∀ i j, ‖(Hε - (ε • A - (ε ^ 2) • (U * B⁻¹ * V))) i j‖ ≤ C * ‖ε‖ ^ 3) := by
    intro ε hε
    obtain ⟨X, hX1, hBX, hX_norm, hX_err⟩ :=
      exists_riccati_X B A U V D hB L hL1 hBinv hA hU hV hD hk hm ε hε
    obtain ⟨Y, hY1, hYB, hY_norm, hY_err⟩ :=
      exists_riccati_Y B A U V D hB L hL1 hBinv hA hU hV hD hk hm ε hε
    have hkYX : (k : ℝ) * ‖Y * X‖ ≤ 1 / 2 :=
      hkYX_le_half X Y L hL1 hk hm ε hε hX_norm hY_norm
    obtain ⟨Z, hZ_left, hZ_right, hZ2, hZ_err⟩ := exists_inv_one_add (Y * X) hkYX
    obtain ⟨h1, h2, h3, h4⟩ := kato_block_algebra B A U V D ε X Y Z hBX hYB hZ_left hZ_right
    obtain ⟨h5, h6⟩ :=
      kato_norm_bounds B A U V L hL1 hU hk hm ε X Y Z hX1 hY1 hX_norm hY_norm hX_err hY_err hZ2 hZ_err
    exact ⟨_, _, h1, h2, h3, h5, h4, h6⟩
  let P : ℂ → Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℂ :=
    fun ε => if h : ‖ε‖ < δ then (hdata ε h).choose else 0
  let H_eff : ℂ → Matrix (Fin k) (Fin k) ℂ :=
    fun ε => if h : ‖ε‖ < δ then (hdata ε h).choose_spec.choose else 0
  refine ⟨δ, C, hδ_pos, hC_pos, P, H_eff, fun ε hε => ?_⟩
  simp only [P, H_eff, dif_pos hε]
  exact (hdata ε hε).choose_spec.choose_spec

/-! ### Section 4: Complex square root near `1` and `k = 2, B = diag(a, -a)` eigenvalue series -/

private lemma exists_complex_sqrt_one_add {w : ℂ} (hw : ‖w‖ ≤ 1 / 4) :
    ∃ s : ℂ, s ^ 2 = 1 + w ∧ ‖s - 1‖ ≤ ‖w‖ := by
  let f : ℂ → ℂ := fun y => (w - y ^ 2) / 2
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hmaps : ∀ y : ℂ, ‖y‖ ≤ 1 / 2 → ‖f y‖ ≤ 1 / 2 := by
    intro y hy
    have h1 : ‖w - y ^ 2‖ ≤ 1 / 2 := by
      calc ‖w - y ^ 2‖ ≤ ‖w‖ + ‖y ^ 2‖ := norm_sub_le _ _
        _ = ‖w‖ + ‖y‖ ^ 2 := by rw [norm_pow]
        _ ≤ 1 / 4 + (1 / 2) ^ 2 := by nlinarith [norm_nonneg y]
        _ = 1 / 2 := by norm_num
    rw [show f y = (w - y ^ 2) / 2 from rfl, norm_div, h2]
    linarith
  have hlip : ∀ y₁ y₂ : ℂ, ‖y₁‖ ≤ 1 / 2 → ‖y₂‖ ≤ 1 / 2 →
      ‖f y₁ - f y₂‖ ≤ (1 / 2 : ℝ) * ‖y₁ - y₂‖ := by
    intro y₁ y₂ h1 h2y
    have hdiff : f y₁ - f y₂ = -((y₁ - y₂) * (y₁ + y₂)) / 2 := by
      simp only [f]
      ring
    rw [hdiff, norm_div, norm_neg, norm_mul, h2]
    have hsum : ‖y₁ + y₂‖ ≤ 1 := by
      calc ‖y₁ + y₂‖ ≤ ‖y₁‖ + ‖y₂‖ := norm_add_le _ _
        _ ≤ 1 / 2 + 1 / 2 := add_le_add h1 h2y
        _ = 1 := by norm_num
    nlinarith [norm_nonneg (y₁ - y₂)]
  obtain ⟨y, hy, hfix⟩ := exists_fixedPoint_closedBall (by norm_num : (0 : ℝ) ≤ 1 / 2) hmaps hlip
  refine ⟨1 + y, ?_, ?_⟩
  · have h2y : 2 * y = w - y ^ 2 := by
      have : (w - y ^ 2) / 2 = y := hfix
      linear_combination -2 * this
    linear_combination h2y
  · rw [add_sub_cancel_left]
    have hnorm_y : ‖y‖ ≤ (‖w‖ + ‖y‖ ^ 2) / 2 := by
      conv_lhs => rw [← hfix]
      rw [show f y = (w - y ^ 2) / 2 from rfl, norm_div, h2]
      have hsub := norm_sub_le w (y ^ 2)
      rw [norm_pow] at hsub
      linarith
    have hysq : ‖y‖ ^ 2 ≤ (1 / 2) * ‖y‖ := by nlinarith [norm_nonneg y]
    linarith [norm_nonneg w]

private lemma det_fin_two_sub_smul_one (G : Matrix (Fin 2) (Fin 2) ℂ) (γ : ℂ) :
    (G - γ • 1).det = γ ^ 2 - G.trace * γ + G.det := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two]
  ring

private lemma diag_a_neg_a_isUnit_det {a : ℂ} (ha : a ≠ 0) :
    IsUnit (Matrix.diagonal ![a, -a]).det := by
  rw [Matrix.det_diagonal]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact isUnit_iff_ne_zero.mpr (by simp [ha])

private lemma biorthogonal_basis_2x2 (A K : Matrix (Fin 2) (Fin 2) ℂ) (μ₁ μ₂ : ℂ)
    (u₁ u₂ w₁ w₂ : Fin 2 → ℂ) (hμ : μ₁ ≠ μ₂)
    (hu₁ : A *ᵥ u₁ = μ₁ • u₁) (hu₂ : A *ᵥ u₂ = μ₂ • u₂)
    (hw₁ : w₁ ᵥ* A = μ₁ • w₁) (hw₂ : w₂ ᵥ* A = μ₂ • w₂)
    (hwu₁ : w₁ ⬝ᵥ u₁ = 1) (hwu₂ : w₂ ⬝ᵥ u₂ = 1) :
    let E : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => if j = 0 then u₁ i else u₂ i
    let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => if i = 0 then w₁ j else w₂ j
    W * E = 1 ∧ E * W = 1 ∧ W * A * E = Matrix.diagonal ![μ₁, μ₂] ∧
      (W * K * E) 0 0 = w₁ ⬝ᵥ (K *ᵥ u₁) ∧ (W * K * E) 1 1 = w₂ ⬝ᵥ (K *ᵥ u₂) := by
  intro E W
  have hwu12 : w₁ ⬝ᵥ u₂ = 0 := by
    have h1 : μ₁ * (w₁ ⬝ᵥ u₂) = μ₂ * (w₁ ⬝ᵥ u₂) := by
      calc μ₁ * (w₁ ⬝ᵥ u₂) = (μ₁ • w₁) ⬝ᵥ u₂ := by rw [smul_dotProduct, smul_eq_mul]
        _ = (w₁ ᵥ* A) ⬝ᵥ u₂ := by rw [hw₁]
        _ = w₁ ⬝ᵥ (A *ᵥ u₂) := (dotProduct_mulVec w₁ A u₂).symm
        _ = w₁ ⬝ᵥ (μ₂ • u₂) := by rw [hu₂]
        _ = μ₂ * (w₁ ⬝ᵥ u₂) := by rw [dotProduct_smul, smul_eq_mul]
    have h2 : (μ₁ - μ₂) * (w₁ ⬝ᵥ u₂) = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hμ)
  have hwu21 : w₂ ⬝ᵥ u₁ = 0 := by
    have h1 : μ₂ * (w₂ ⬝ᵥ u₁) = μ₁ * (w₂ ⬝ᵥ u₁) := by
      calc μ₂ * (w₂ ⬝ᵥ u₁) = (μ₂ • w₂) ⬝ᵥ u₁ := by rw [smul_dotProduct, smul_eq_mul]
        _ = (w₂ ᵥ* A) ⬝ᵥ u₁ := by rw [hw₂]
        _ = w₂ ⬝ᵥ (A *ᵥ u₁) := (dotProduct_mulVec w₂ A u₁).symm
        _ = w₂ ⬝ᵥ (μ₁ • u₁) := by rw [hu₁]
        _ = μ₁ * (w₂ ⬝ᵥ u₁) := by rw [dotProduct_smul, smul_eq_mul]
    have h2 : (μ₂ - μ₁) * (w₂ ⬝ᵥ u₁) = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hμ.symm)
  have hWE : W * E = 1 := by
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [W, E, Matrix.mul_apply, dotProduct, Fin.sum_univ_two] using hwu₁
    · simpa [W, E, Matrix.mul_apply, dotProduct, Fin.sum_univ_two] using hwu12
    · simpa [W, E, Matrix.mul_apply, dotProduct, Fin.sum_univ_two] using hwu21
    · simpa [W, E, Matrix.mul_apply, dotProduct, Fin.sum_univ_two] using hwu₂
  have hEW : E * W = 1 := mul_eq_one_comm.mp hWE
  have hWME : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      (W * M * E) 0 0 = w₁ ⬝ᵥ (M *ᵥ u₁) ∧ (W * M * E) 0 1 = w₁ ⬝ᵥ (M *ᵥ u₂) ∧
      (W * M * E) 1 0 = w₂ ⬝ᵥ (M *ᵥ u₁) ∧ (W * M * E) 1 1 = w₂ ⬝ᵥ (M *ᵥ u₂) := by
    intro M
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · simp only [W, E, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.of_apply, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
          Fin.isValue]
        ring
  have hWAE : W * A * E = Matrix.diagonal ![μ₁, μ₂] := by
    obtain ⟨h00, h01, h10, h11⟩ := hWME A
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
      rw [h00, hu₁, dotProduct_smul, smul_eq_mul, hwu₁, mul_one]
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.diagonal_apply_ne, ne_eq,
        zero_ne_one, not_false_eq_true]
      rw [h01, hu₂, dotProduct_smul, smul_eq_mul, hwu12, mul_zero]
    · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, Matrix.diagonal_apply_ne, ne_eq,
        one_ne_zero, not_false_eq_true]
      rw [h10, hu₁, dotProduct_smul, smul_eq_mul, hwu21, mul_zero]
    · simp [Matrix.diagonal_apply_eq]
      rw [h11, hu₂, dotProduct_smul, smul_eq_mul, hwu₂, mul_one]
  exact ⟨hWE, hEW, hWAE, (hWME K).1, (hWME K).2.2.2⟩

private lemma quad_roots_2x2_first_order (μ₁ μ₂ : ℂ) (Q R : Matrix (Fin 2) (Fin 2) ℂ) (ε : ℂ)
    (α C1 C2 : ℝ) (hα : α = ‖μ₁ - μ₂‖) (hα_pos : 0 < α) (hC1_pos : 0 < C1) (hC2_pos : 0 < C2)
    (hQC2 : ‖Q‖ + C1 ≤ C2) (hR : ‖R‖ ≤ C1 * ‖ε‖ ^ 2) (hε1 : ‖ε‖ < 1) (hε2 : ‖ε‖ < α / (8 * C2)) :
    let G : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![μ₁, μ₂] - ε • Q + R
    ∃ γ₁ γ₂ : ℂ,
      (G - γ₁ • 1).det = 0 ∧
      (G - γ₂ • 1).det = 0 ∧
      ‖γ₁ - (μ₁ - ε * Q 0 0)‖ ≤ (C1 + 16 * C2 ^ 2 / α + 1) * ‖ε‖ ^ 2 ∧
      ‖γ₂ - (μ₂ - ε * Q 1 1)‖ ≤ (C1 + 16 * C2 ^ 2 / α + 1) * ‖ε‖ ^ 2 := by
  intro G
  have hε_sq_le : ‖ε‖ ^ 2 ≤ ‖ε‖ := by nlinarith [norm_nonneg ε]
  have hG_entry_err : ∀ i j : Fin 2, ‖-ε * Q i j + R i j‖ ≤ C2 * ‖ε‖ := by
    intro i j
    have h1 : ‖-ε * Q i j‖ ≤ ‖Q‖ * ‖ε‖ := by
      rw [norm_mul, norm_neg, mul_comm]
      exact mul_le_mul_of_nonneg_right (entry_norm_le Q i j) (norm_nonneg _)
    have h2 : ‖R i j‖ ≤ C1 * ‖ε‖ :=
      ((entry_norm_le R i j).trans hR).trans (mul_le_mul_of_nonneg_left hε_sq_le (le_of_lt hC1_pos))
    calc ‖-ε * Q i j + R i j‖ ≤ ‖-ε * Q i j‖ + ‖R i j‖ := norm_add_le _ _
      _ ≤ ‖Q‖ * ‖ε‖ + C1 * ‖ε‖ := add_le_add h1 h2
      _ = (‖Q‖ + C1) * ‖ε‖ := by ring
      _ ≤ C2 * ‖ε‖ := mul_le_mul_of_nonneg_right hQC2 (norm_nonneg _)
  have hg00 : G 0 0 = μ₁ - ε * Q 0 0 + R 0 0 := by simp [G]
  have hg11 : G 1 1 = μ₂ - ε * Q 1 1 + R 1 1 := by simp [G]
  have hg01 : G 0 1 = -ε * Q 0 1 + R 0 1 := by simp [G]
  have hg10 : G 1 0 = -ε * Q 1 0 + R 1 0 := by simp [G]
  have hG01_bound : ‖G 0 1‖ ≤ C2 * ‖ε‖ := hg01 ▸ hG_entry_err 0 1
  have hG10_bound : ‖G 1 0‖ ≤ C2 * ‖ε‖ := hg10 ▸ hG_entry_err 1 0
  let d : ℂ := G 0 0 - G 1 1
  have hd_diff : ‖d - (μ₁ - μ₂)‖ ≤ 2 * C2 * ‖ε‖ := by
    have hrew : d - (μ₁ - μ₂) = (-ε * Q 0 0 + R 0 0) - (-ε * Q 1 1 + R 1 1) := by
      simp only [d, hg00, hg11]; ring
    rw [hrew]
    calc ‖(-ε * Q 0 0 + R 0 0) - (-ε * Q 1 1 + R 1 1)‖
        ≤ ‖-ε * Q 0 0 + R 0 0‖ + ‖-ε * Q 1 1 + R 1 1‖ := norm_sub_le _ _
      _ ≤ C2 * ‖ε‖ + C2 * ‖ε‖ := add_le_add (hG_entry_err 0 0) (hG_entry_err 1 1)
      _ = 2 * C2 * ‖ε‖ := by ring
  have h2C2 : 2 * C2 * ‖ε‖ < α / 4 := by
    have : ‖ε‖ * (8 * C2) < α := (lt_div_iff₀ (by positivity)).mp hε2
    linarith
  have hd_lower : α / 2 ≤ ‖d‖ := by
    have htri : α ≤ ‖d‖ + ‖d - (μ₁ - μ₂)‖ := by
      have := norm_sub_le d (d - (μ₁ - μ₂))
      simpa [hα] using this
    linarith
  have hd_upper : ‖d‖ ≤ 2 * α := by
    have htri : ‖d‖ ≤ α + ‖d - (μ₁ - μ₂)‖ := by
      have := norm_add_le (μ₁ - μ₂) (d - (μ₁ - μ₂))
      simpa [hα] using this
    linarith
  have hd_ne : d ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hd_lower
    linarith
  let w : ℂ := 4 * G 0 1 * G 1 0 / d ^ 2
  have hw_bound : ‖w‖ ≤ (16 * C2 ^ 2 / α ^ 2) * ‖ε‖ ^ 2 := by
    rw [show w = 4 * G 0 1 * G 1 0 / d ^ 2 from rfl, norm_div, norm_mul, norm_mul, norm_pow]
    have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [h4]
    have hnum : 4 * ‖G 0 1‖ * ‖G 1 0‖ ≤ 4 * C2 ^ 2 * ‖ε‖ ^ 2 := by
      calc 4 * ‖G 0 1‖ * ‖G 1 0‖ ≤ 4 * (C2 * ‖ε‖) * (C2 * ‖ε‖) := by gcongr
        _ = 4 * C2 ^ 2 * ‖ε‖ ^ 2 := by ring
    have hden : (α / 2) ^ 2 ≤ ‖d‖ ^ 2 := by nlinarith
    calc 4 * ‖G 0 1‖ * ‖G 1 0‖ / ‖d‖ ^ 2
        ≤ (4 * C2 ^ 2 * ‖ε‖ ^ 2) / (α / 2) ^ 2 :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = (16 * C2 ^ 2 / α ^ 2) * ‖ε‖ ^ 2 := by field_simp [ne_of_gt hα_pos]; ring
  have hw_small : ‖w‖ ≤ 1 / 4 := by
    have hsq : 16 * C2 ^ 2 * ‖ε‖ ^ 2 ≤ (1 / 4) * α ^ 2 := by
      have hpos1 : 0 ≤ 2 * C2 * ‖ε‖ := by positivity
      have h1 : (2 * C2 * ‖ε‖) ^ 2 ≤ (α / 4) ^ 2 := by nlinarith
      linarith
    calc ‖w‖ ≤ (16 * C2 ^ 2 / α ^ 2) * ‖ε‖ ^ 2 := hw_bound
      _ = (16 * C2 ^ 2 * ‖ε‖ ^ 2) / α ^ 2 := by ring
      _ ≤ (1 / 4) * α ^ 2 / α ^ 2 := div_le_div_of_nonneg_right hsq (sq_nonneg α)
      _ = 1 / 4 := by field_simp [ne_of_gt hα_pos]
  obtain ⟨s, hs_sq, hs_err⟩ := exists_complex_sqrt_one_add hw_small
  let γ₁ : ℂ := ((G 0 0 + G 1 1) + d * s) / 2
  let γ₂ : ℂ := ((G 0 0 + G 1 1) - d * s) / 2
  have hds : (d * s) ^ 2 = d ^ 2 + 4 * G 0 1 * G 1 0 := by
    rw [mul_pow, hs_sq]
    dsimp only [w]
    field_simp [hd_ne]
  have hγ1_det : (G - γ₁ • 1).det = 0 := by
    rw [det_fin_two_sub_smul_one, Matrix.trace_fin_two, Matrix.det_fin_two]
    have hquad : 4 * (γ₁ ^ 2 - (G 0 0 + G 1 1) * γ₁ + (G 0 0 * G 1 1 - G 0 1 * G 1 0)) = 0 := by
      dsimp only [γ₁, d] at *
      linear_combination hds
    exact (mul_eq_zero.mp hquad).resolve_left (by norm_num)
  have hγ2_det : (G - γ₂ • 1).det = 0 := by
    rw [det_fin_two_sub_smul_one, Matrix.trace_fin_two, Matrix.det_fin_two]
    have hquad : 4 * (γ₂ ^ 2 - (G 0 0 + G 1 1) * γ₂ + (G 0 0 * G 1 1 - G 0 1 * G 1 0)) = 0 := by
      dsimp only [γ₂, d] at *
      linear_combination hds
    exact (mul_eq_zero.mp hquad).resolve_left (by norm_num)
  have hds_err : ‖d * (s - 1) / 2‖ ≤ (16 * C2 ^ 2 / α) * ‖ε‖ ^ 2 := by
    rw [norm_div, norm_mul]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]
    calc ‖d‖ * ‖s - 1‖ / 2
        ≤ (2 * α) * ((16 * C2 ^ 2 / α ^ 2) * ‖ε‖ ^ 2) / 2 := by
          gcongr
          exact hs_err.trans hw_bound
      _ = (16 * C2 ^ 2 / α) * ‖ε‖ ^ 2 := by field_simp [ne_of_gt hα_pos]
  refine ⟨γ₁, γ₂, hγ1_det, hγ2_det, ?_, ?_⟩
  · have hrew : γ₁ - (μ₁ - ε * Q 0 0) = R 0 0 + d * (s - 1) / 2 := by
      simp only [γ₁, d, hg00]; ring
    rw [hrew]
    calc ‖R 0 0 + d * (s - 1) / 2‖
        ≤ ‖R 0 0‖ + ‖d * (s - 1) / 2‖ := norm_add_le _ _
      _ ≤ C1 * ‖ε‖ ^ 2 + (16 * C2 ^ 2 / α) * ‖ε‖ ^ 2 :=
          add_le_add ((entry_norm_le R 0 0).trans hR) hds_err
      _ = (C1 + 16 * C2 ^ 2 / α) * ‖ε‖ ^ 2 := by ring
      _ ≤ (C1 + 16 * C2 ^ 2 / α + 1) * ‖ε‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · have hrew : γ₂ - (μ₂ - ε * Q 1 1) = R 1 1 - d * (s - 1) / 2 := by
      simp only [γ₂, d, hg11]; ring
    rw [hrew]
    calc ‖R 1 1 - d * (s - 1) / 2‖
        ≤ ‖R 1 1‖ + ‖d * (s - 1) / 2‖ := norm_sub_le _ _
      _ ≤ C1 * ‖ε‖ ^ 2 + (16 * C2 ^ 2 / α) * ‖ε‖ ^ 2 :=
          add_le_add ((entry_norm_le R 1 1).trans hR) hds_err
      _ = (C1 + 16 * C2 ^ 2 / α) * ‖ε‖ ^ 2 := by ring
      _ ≤ (C1 + 16 * C2 ^ 2 / α + 1) * ‖ε‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

private lemma first_order_splitting (a : ℂ) (ha : a ≠ 0) :
    let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![a, -a]
    ∀ (A U V D : Matrix (Fin 2) (Fin 2) ℂ) (μ₁ μ₂ : ℂ) (u₁ u₂ w₁ w₂ : Fin 2 → ℂ),
      μ₁ ≠ μ₂ →
      A *ᵥ u₁ = μ₁ • u₁ → A *ᵥ u₂ = μ₂ • u₂ →
      w₁ ᵥ* A = μ₁ • w₁ → w₂ ᵥ* A = μ₂ • w₂ →
      w₁ ⬝ᵥ u₁ = 1 → w₂ ⬝ᵥ u₂ = 1 →
      ∃ (δ C : ℝ), 0 < δ ∧ 0 < C ∧ ∃ (lam₁ lam₂ : ℂ → ℂ),
        ∀ ε : ℂ, ‖ε‖ < δ →
          (perturbed B A U V D ε - lam₁ ε • 1).det = 0 ∧
          (perturbed B A U V D ε - lam₂ ε • 1).det = 0 ∧
          ‖lam₁ ε - (ε * μ₁ - ε ^ 2 * (w₁ ⬝ᵥ ((U * B⁻¹ * V) *ᵥ u₁)))‖ ≤ C * ‖ε‖ ^ 3 ∧
          ‖lam₂ ε - (ε * μ₂ - ε ^ 2 * (w₂ ⬝ᵥ ((U * B⁻¹ * V) *ᵥ u₂)))‖ ≤ C * ‖ε‖ ^ 3 := by
  classical
  intro B A U V D μ₁ μ₂ u₁ u₂ w₁ w₂ hμ hu₁ hu₂ hw₁ hw₂ hwu₁ hwu₂
  have hB : IsUnit B.det := diag_a_neg_a_isUnit_det ha
  obtain ⟨δ₀, C₀, hδ₀, hC₀, _, H_eff, hH_spec⟩ := kato_perturbation_package B A U V D hB
  let E : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => if j = 0 then u₁ i else u₂ i
  let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => if i = 0 then w₁ j else w₂ j
  obtain ⟨hWE, hEW, hWAE, hQ00, hQ11⟩ :=
    biorthogonal_basis_2x2 A (U * B⁻¹ * V) μ₁ μ₂ u₁ u₂ w₁ w₂ hμ hu₁ hu₂ hw₁ hw₂ hwu₁ hwu₂
  set Q : Matrix (Fin 2) (Fin 2) ℂ := W * (U * B⁻¹ * V) * E
  set α : ℝ := ‖μ₁ - μ₂‖
  have hα_pos : 0 < α := norm_pos_iff.mpr (sub_ne_zero.mpr hμ)
  set C1 : ℝ := 4 * ‖W‖ * ‖E‖ * C₀ + 1
  have hC1_pos : 0 < C1 := by positivity
  set C2 : ℝ := ‖Q‖ + C1 + 1
  have hC2_pos : 0 < C2 := by positivity
  have hQC2 : ‖Q‖ + C1 ≤ C2 := by linarith
  set δ : ℝ := min δ₀ (min 1 (α / (8 * C2)))
  have hδ_pos : 0 < δ := by positivity
  set C : ℝ := C1 + 16 * C2 ^ 2 / α + 1
  have hC_pos : 0 < C := by positivity
  have hroot : ∀ ε : ℂ, ‖ε‖ < δ →
      ∃ l₁ l₂ : ℂ,
        (perturbed B A U V D ε - l₁ • 1).det = 0 ∧
        (perturbed B A U V D ε - l₂ • 1).det = 0 ∧
        ‖l₁ - (ε * μ₁ - ε ^ 2 * Q 0 0)‖ ≤ C * ‖ε‖ ^ 3 ∧
        ‖l₂ - (ε * μ₂ - ε ^ 2 * Q 1 1)‖ ≤ C * ‖ε‖ ^ 3 := by
    intro ε hε
    have hε0 : ‖ε‖ < δ₀ := lt_of_lt_of_le hε (min_le_left _ _)
    have hε1 : ‖ε‖ < 1 := lt_of_lt_of_le hε ((min_le_right _ _).trans (min_le_left _ _))
    have hε2 : ‖ε‖ < α / (8 * C2) :=
      lt_of_lt_of_le hε ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨_, _, _, _, heig, hH_err⟩ := hH_spec ε hε0
    by_cases hεz : ε = 0
    · subst hεz
      have hM0 : (perturbed B A U V D 0 - (0 : ℂ) • 1).det = 0 := by
        have : perturbed B A U V D 0 - (0 : ℂ) • 1 = Matrix.fromBlocks 0 0 0 B := by
          simp [perturbed, unperturbed]
        rw [this, Matrix.det_fromBlocks_zero₂₁]; simp
      exact ⟨0, 0, hM0, hM0, by simp, by simp⟩
    · let R0 : Matrix (Fin 2) (Fin 2) ℂ := H_eff ε - (ε • A - (ε ^ 2) • (U * B⁻¹ * V))
      have hR0 : ‖R0‖ ≤ C₀ * ‖ε‖ ^ 3 := norm_le_of_entry_le (by positivity) hH_err
      let R : Matrix (Fin 2) (Fin 2) ℂ := ε⁻¹ • (W * R0 * E)
      have hR : ‖R‖ ≤ C1 * ‖ε‖ ^ 2 := by
        have hWRE : ‖W * R0 * E‖ ≤ 4 * ‖W‖ * ‖E‖ * ‖R0‖ := by
          have h1 : ‖W * R0‖ ≤ 2 * ‖W‖ * ‖R0‖ := by simpa using norm_mul_le_card W R0
          calc ‖W * R0 * E‖ ≤ 2 * ‖W * R0‖ * ‖E‖ := by simpa using norm_mul_le_card (W * R0) E
            _ ≤ 2 * (2 * ‖W‖ * ‖R0‖) * ‖E‖ := by gcongr
            _ = 4 * ‖W‖ * ‖E‖ * ‖R0‖ := by ring
        have hε_pos : 0 < ‖ε‖ := norm_pos_iff.mpr hεz
        calc ‖R‖ = ‖ε‖⁻¹ * ‖W * R0 * E‖ := by rw [norm_smul, norm_inv]
          _ ≤ ‖ε‖⁻¹ * (4 * ‖W‖ * ‖E‖ * (C₀ * ‖ε‖ ^ 3)) := by
              gcongr
              exact hWRE.trans (by gcongr)
          _ = (4 * ‖W‖ * ‖E‖ * C₀) * ‖ε‖ ^ 2 := by field_simp
          _ ≤ C1 * ‖ε‖ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      obtain ⟨γ₁, γ₂, hγ1_det, hγ2_det, hγ1_err, hγ2_err⟩ :=
        quad_roots_2x2_first_order μ₁ μ₂ Q R ε α C1 C2 rfl hα_pos hC1_pos hC2_pos hQC2 hR hε1 hε2
      have hG_eq : ε⁻¹ • (W * H_eff ε * E) = Matrix.diagonal ![μ₁, μ₂] - ε • Q + R := by
        have hH_decomp : H_eff ε = ε • A - (ε ^ 2) • (U * B⁻¹ * V) + R0 := by simp [R0]
        simp only [Q, R, hH_decomp, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
          Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub, smul_smul,
          inv_mul_cancel₀ hεz, one_smul]
        rw [hWAE]
        congr 2
        have : ε⁻¹ * ε ^ 2 = ε := by field_simp
        rw [this]
      have hG_det : ∀ γ : ℂ, (Matrix.diagonal ![μ₁, μ₂] - ε • Q + R - γ • 1).det = 0 →
          (H_eff ε - (ε * γ) • 1).det = 0 := by
        intro γ hγ
        rw [← hG_eq] at hγ
        have hH_eq : H_eff ε - (ε * γ) • 1 = ε • (E * (ε⁻¹ • (W * H_eff ε * E) - γ • 1) * W) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one, Matrix.mul_assoc, smul_sub, smul_smul,
            mul_inv_cancel₀ hεz, one_smul]
          rw [← Matrix.mul_assoc E W, hEW, Matrix.one_mul, Matrix.mul_one]
        rw [hH_eq, Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, hγ]
        simp
      refine ⟨ε * γ₁, ε * γ₂, heig _ (hG_det γ₁ hγ1_det), heig _ (hG_det γ₂ hγ2_det), ?_, ?_⟩
      · have hrew : ε * γ₁ - (ε * μ₁ - ε ^ 2 * Q 0 0) = ε * (γ₁ - (μ₁ - ε * Q 0 0)) := by ring
        rw [hrew, norm_mul]
        calc ‖ε‖ * ‖γ₁ - (μ₁ - ε * Q 0 0)‖ ≤ ‖ε‖ * (C * ‖ε‖ ^ 2) := by gcongr
          _ = C * ‖ε‖ ^ 3 := by ring
      · have hrew : ε * γ₂ - (ε * μ₂ - ε ^ 2 * Q 1 1) = ε * (γ₂ - (μ₂ - ε * Q 1 1)) := by ring
        rw [hrew, norm_mul]
        calc ‖ε‖ * ‖γ₂ - (μ₂ - ε * Q 1 1)‖ ≤ ‖ε‖ * (C * ‖ε‖ ^ 2) := by gcongr
          _ = C * ‖ε‖ ^ 3 := by ring
  let lam₁ : ℂ → ℂ := fun ε => if h : ‖ε‖ < δ then (hroot ε h).choose else 0
  let lam₂ : ℂ → ℂ := fun ε => if h : ‖ε‖ < δ then (hroot ε h).choose_spec.choose else 0
  refine ⟨δ, C, hδ_pos, hC_pos, lam₁, lam₂, fun ε hε => ?_⟩
  simp only [lam₁, lam₂, dif_pos hε, ← hQ00, ← hQ11]
  exact (hroot ε hε).choose_spec.choose_spec

private lemma second_order_splitting (a : ℂ) (ha : a ≠ 0) :
    let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![a, -a]
    ∀ (U V D : Matrix (Fin 2) (Fin 2) ℂ) (ν₁ ν₂ : ℂ),
      ν₁ ≠ ν₂ →
      (-(U * B⁻¹ * V)).trace = ν₁ + ν₂ →
      (-(U * B⁻¹ * V)).det = ν₁ * ν₂ →
      ∃ (δ C : ℝ), 0 < δ ∧ 0 < C ∧ ∃ (lam₁ lam₂ : ℂ → ℂ),
        ∀ ε : ℂ, ‖ε‖ < δ →
          (perturbed B 0 U V D ε - lam₁ ε • 1).det = 0 ∧
          (perturbed B 0 U V D ε - lam₂ ε • 1).det = 0 ∧
          ‖lam₁ ε - ε ^ 2 * ν₁‖ ≤ C * ‖ε‖ ^ 3 ∧
          ‖lam₂ ε - ε ^ 2 * ν₂‖ ≤ C * ‖ε‖ ^ 3 := by
  classical
  intro B U V D ν₁ ν₂ hν htr hdet
  have hB : IsUnit B.det := diag_a_neg_a_isUnit_det ha
  obtain ⟨δ₀, C₀, hδ₀, hC₀, _, H_eff, hH_spec⟩ := kato_perturbation_package B 0 U V D hB
  set K : Matrix (Fin 2) (Fin 2) ℂ := -(U * B⁻¹ * V)
  have hKtr : K.trace = ν₁ + ν₂ := htr
  have hKdet : K.det = ν₁ * ν₂ := hdet
  set α : ℝ := ‖ν₁ - ν₂‖
  have hα_pos : 0 < α := norm_pos_iff.mpr (sub_ne_zero.mpr hν)
  set C1 : ℝ := 4 * C₀ * (‖K‖ + C₀ + 1) + 1
  have hC1_pos : 0 < C1 := by positivity
  set C2 : ℝ := 4 * (‖K.trace‖ + 2 * C₀ + 1) * C₀ + 4 * C1 + 1
  have hC2_pos : 0 < C2 := by positivity
  set δ : ℝ := min δ₀ (min 1 (α ^ 2 / (4 * C2)))
  have hδ_pos : 0 < δ := by positivity
  set C : ℝ := C₀ + C2 / (2 * α) + 1
  have hC_pos : 0 < C := by positivity
  have hroot : ∀ ε : ℂ, ‖ε‖ < δ →
      ∃ l₁ l₂ : ℂ,
        (perturbed B 0 U V D ε - l₁ • 1).det = 0 ∧
        (perturbed B 0 U V D ε - l₂ • 1).det = 0 ∧
        ‖l₁ - ε ^ 2 * ν₁‖ ≤ C * ‖ε‖ ^ 3 ∧
        ‖l₂ - ε ^ 2 * ν₂‖ ≤ C * ‖ε‖ ^ 3 := by
    intro ε hε
    have hε0 : ‖ε‖ < δ₀ := lt_of_lt_of_le hε (min_le_left _ _)
    have hε1 : ‖ε‖ < 1 := lt_of_lt_of_le hε ((min_le_right _ _).trans (min_le_left _ _))
    have hε2 : ‖ε‖ < α ^ 2 / (4 * C2) :=
      lt_of_lt_of_le hε ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨_, _, _, _, heig, hH_err⟩ := hH_spec ε hε0
    by_cases hεz : ε = 0
    · subst hεz
      have hM0 : (perturbed B 0 U V D 0 - (0 : ℂ) • 1).det = 0 := by
        have : perturbed B 0 U V D 0 - (0 : ℂ) • 1 = Matrix.fromBlocks 0 0 0 B := by
          simp [perturbed, unperturbed]
        rw [this, Matrix.det_fromBlocks_zero₂₁]; simp
      exact ⟨0, 0, hM0, hM0, by simp, by simp⟩
    · let R0 : Matrix (Fin 2) (Fin 2) ℂ := H_eff ε - (ε ^ 2) • K
      have hR0 : ‖R0‖ ≤ C₀ * ‖ε‖ ^ 3 := by
        refine norm_le_of_entry_le (by positivity) fun i j => ?_
        have h := hH_err i j
        simpa [R0, K, smul_zero, zero_sub, smul_neg] using h
      let R : Matrix (Fin 2) (Fin 2) ℂ := (ε ^ 2)⁻¹ • R0
      have hR : ‖R‖ ≤ C₀ * ‖ε‖ := by
        have hε_pos : 0 < ‖ε‖ := norm_pos_iff.mpr hεz
        calc ‖R‖ = (‖ε‖ ^ 2)⁻¹ * ‖R0‖ := by rw [norm_smul, norm_inv, norm_pow]
          _ ≤ (‖ε‖ ^ 2)⁻¹ * (C₀ * ‖ε‖ ^ 3) := by gcongr
          _ = C₀ * ‖ε‖ := by field_simp
      let G : Matrix (Fin 2) (Fin 2) ℂ := (ε ^ 2)⁻¹ • H_eff ε
      have hG_eq : G = K + R := by
        have hH_decomp : H_eff ε = (ε ^ 2) • K + R0 := by simp [R0]
        simp only [G, R, hH_decomp, smul_add, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hεz),
          one_smul]
      have htr_err : ‖G.trace - (ν₁ + ν₂)‖ ≤ 2 * C₀ * ‖ε‖ := by
        have h1 : G.trace - (ν₁ + ν₂) = R 0 0 + R 1 1 := by
          rw [hG_eq, Matrix.trace_add, hKtr, add_sub_cancel_left, Matrix.trace_fin_two]
        rw [h1]
        calc ‖R 0 0 + R 1 1‖ ≤ ‖R 0 0‖ + ‖R 1 1‖ := norm_add_le _ _
          _ ≤ ‖R‖ + ‖R‖ := add_le_add (entry_norm_le R 0 0) (entry_norm_le R 1 1)
          _ ≤ C₀ * ‖ε‖ + C₀ * ‖ε‖ := add_le_add hR hR
          _ = 2 * C₀ * ‖ε‖ := by ring
      have hdet_err : ‖G.det - ν₁ * ν₂‖ ≤ C1 * ‖ε‖ := by
        have h1 : G.det - ν₁ * ν₂ =
            K 0 0 * R 1 1 + R 0 0 * (K 1 1 + R 1 1) - (K 0 1 * R 1 0 + R 0 1 * (K 1 0 + R 1 0)) := by
          rw [← hKdet, hG_eq]
          simp only [Matrix.det_fin_two, Matrix.add_apply]
          ring
        rw [h1]
        have hb : ∀ i j : Fin 2, ‖K i j‖ ≤ ‖K‖ := entry_norm_le K
        have hr : ∀ i j : Fin 2, ‖R i j‖ ≤ C₀ * ‖ε‖ := fun i j => (entry_norm_le R i j).trans hR
        have hKR : ∀ i j : Fin 2, ‖K i j + R i j‖ ≤ ‖K‖ + C₀ + 1 := fun i j => by
          calc ‖K i j + R i j‖ ≤ ‖K i j‖ + ‖R i j‖ := norm_add_le _ _
            _ ≤ ‖K‖ + C₀ * ‖ε‖ := add_le_add (hb i j) (hr i j)
            _ ≤ ‖K‖ + C₀ + 1 := by nlinarith [norm_nonneg ε]
        have ht1 : ‖K 0 0 * R 1 1‖ ≤ ‖K‖ * (C₀ * ‖ε‖) := by
          rw [norm_mul]; exact mul_le_mul (hb 0 0) (hr 1 1) (norm_nonneg _) (norm_nonneg _)
        have ht2 : ‖R 0 0 * (K 1 1 + R 1 1)‖ ≤ (C₀ * ‖ε‖) * (‖K‖ + C₀ + 1) := by
          rw [norm_mul]; exact mul_le_mul (hr 0 0) (hKR 1 1) (norm_nonneg _) (by positivity)
        have ht3 : ‖K 0 1 * R 1 0‖ ≤ ‖K‖ * (C₀ * ‖ε‖) := by
          rw [norm_mul]; exact mul_le_mul (hb 0 1) (hr 1 0) (norm_nonneg _) (norm_nonneg _)
        have ht4 : ‖R 0 1 * (K 1 0 + R 1 0)‖ ≤ (C₀ * ‖ε‖) * (‖K‖ + C₀ + 1) := by
          rw [norm_mul]; exact mul_le_mul (hr 0 1) (hKR 1 0) (norm_nonneg _) (by positivity)
        have s1 := norm_sub_le (K 0 0 * R 1 1 + R 0 0 * (K 1 1 + R 1 1))
          (K 0 1 * R 1 0 + R 0 1 * (K 1 0 + R 1 0))
        have s2 := norm_add_le (K 0 0 * R 1 1) (R 0 0 * (K 1 1 + R 1 1))
        have s3 := norm_add_le (K 0 1 * R 1 0) (R 0 1 * (K 1 0 + R 1 0))
        have hcoeff : 2 * ‖K‖ * C₀ + 2 * C₀ * (‖K‖ + C₀ + 1) ≤ C1 := by
          have : 0 ≤ 2 * C₀ * (C₀ + 1) + 1 := by positivity
          have : C1 = 4 * C₀ * (‖K‖ + C₀ + 1) + 1 := rfl
          nlinarith
        have hsum : 2 * ‖K‖ * (C₀ * ‖ε‖) + 2 * (C₀ * ‖ε‖) * (‖K‖ + C₀ + 1) ≤ C1 * ‖ε‖ := by
          calc 2 * ‖K‖ * (C₀ * ‖ε‖) + 2 * (C₀ * ‖ε‖) * (‖K‖ + C₀ + 1)
              = (2 * ‖K‖ * C₀ + 2 * C₀ * (‖K‖ + C₀ + 1)) * ‖ε‖ := by ring
            _ ≤ C1 * ‖ε‖ := mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
        linarith
      let Δ : ℂ := G.trace ^ 2 - 4 * G.det
      have hΔ_err : ‖Δ - (ν₁ - ν₂) ^ 2‖ ≤ C2 * ‖ε‖ := by
        have hrew : Δ - (ν₁ - ν₂) ^ 2 =
            (G.trace + (ν₁ + ν₂)) * (G.trace - (ν₁ + ν₂)) - 4 * (G.det - ν₁ * ν₂) := by
          dsimp only [Δ]; ring
        rw [hrew]
        have htr_sum : ‖G.trace + (ν₁ + ν₂)‖ ≤ 2 * (‖K.trace‖ + 2 * C₀ + 1) := by
          have hGtr : ‖G.trace‖ ≤ ‖K.trace‖ + 2 * C₀ * ‖ε‖ := by
            have h1 : ‖G.trace‖ ≤ ‖K.trace‖ + ‖G.trace - (ν₁ + ν₂)‖ := by
              rw [hKtr]
              simpa using norm_add_le (ν₁ + ν₂) (G.trace - (ν₁ + ν₂))
            linarith
          calc ‖G.trace + (ν₁ + ν₂)‖ ≤ ‖G.trace‖ + ‖ν₁ + ν₂‖ := norm_add_le _ _
            _ = ‖G.trace‖ + ‖K.trace‖ := by rw [hKtr]
            _ ≤ 2 * ‖K.trace‖ + 2 * C₀ * ‖ε‖ := by linarith
            _ ≤ 2 * (‖K.trace‖ + 2 * C₀ + 1) := by nlinarith [norm_nonneg ε]
        calc ‖(G.trace + (ν₁ + ν₂)) * (G.trace - (ν₁ + ν₂)) - 4 * (G.det - ν₁ * ν₂)‖
            ≤ ‖(G.trace + (ν₁ + ν₂)) * (G.trace - (ν₁ + ν₂))‖ + ‖4 * (G.det - ν₁ * ν₂)‖ :=
              norm_sub_le _ _
          _ = ‖G.trace + (ν₁ + ν₂)‖ * ‖G.trace - (ν₁ + ν₂)‖ + 4 * ‖G.det - ν₁ * ν₂‖ := by
              rw [norm_mul, norm_mul]; norm_num
          _ ≤ 2 * (‖K.trace‖ + 2 * C₀ + 1) * (2 * C₀ * ‖ε‖) + 4 * (C1 * ‖ε‖) :=
              add_le_add (mul_le_mul htr_sum htr_err (norm_nonneg _) (by positivity)) (by linarith)
          _ ≤ C2 * ‖ε‖ := by
              have : 2 * (‖K.trace‖ + 2 * C₀ + 1) * (2 * C₀) + 4 * C1 ≤ C2 := by linarith
              calc 2 * (‖K.trace‖ + 2 * C₀ + 1) * (2 * C₀ * ‖ε‖) + 4 * (C1 * ‖ε‖)
                  = (2 * (‖K.trace‖ + 2 * C₀ + 1) * (2 * C₀) + 4 * C1) * ‖ε‖ := by ring
                _ ≤ C2 * ‖ε‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
      let w : ℂ := (Δ - (ν₁ - ν₂) ^ 2) / (ν₁ - ν₂) ^ 2
      have hw_bound : ‖w‖ ≤ (C2 / α ^ 2) * ‖ε‖ := by
        rw [show w = (Δ - (ν₁ - ν₂) ^ 2) / (ν₁ - ν₂) ^ 2 from rfl, norm_div, norm_pow]
        calc ‖Δ - (ν₁ - ν₂) ^ 2‖ / α ^ 2 ≤ (C2 * ‖ε‖) / α ^ 2 :=
              div_le_div_of_nonneg_right hΔ_err (sq_nonneg α)
          _ = (C2 / α ^ 2) * ‖ε‖ := by ring
      have hw_small : ‖w‖ ≤ 1 / 4 := by
        have hmul : ‖ε‖ * (4 * C2) < α ^ 2 := (lt_div_iff₀ (by positivity)).mp hε2
        calc ‖w‖ ≤ (C2 / α ^ 2) * ‖ε‖ := hw_bound
          _ = (C2 * ‖ε‖) / α ^ 2 := by ring
          _ ≤ (1 / 4) * α ^ 2 / α ^ 2 := div_le_div_of_nonneg_right (by linarith) (sq_nonneg α)
          _ = 1 / 4 := by field_simp [ne_of_gt hα_pos]
      obtain ⟨s, hs_sq, hs_err⟩ := exists_complex_sqrt_one_add hw_small
      let γ₁ : ℂ := (G.trace + (ν₁ - ν₂) * s) / 2
      let γ₂ : ℂ := (G.trace - (ν₁ - ν₂) * s) / 2
      have hG_det : ∀ γ : ℂ, (G - γ • 1).det = 0 → (H_eff ε - (ε ^ 2 * γ) • 1).det = 0 := by
        intro γ hγ
        have hH_eq : H_eff ε - (ε ^ 2 * γ) • 1 = (ε ^ 2) • (G - γ • 1) := by
          simp only [G, smul_sub, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hεz), one_smul]
        rw [hH_eq, Matrix.det_smul, hγ, mul_zero]
      have hds : ((ν₁ - ν₂) * s) ^ 2 = Δ := by
        rw [mul_pow, hs_sq]
        have hν_ne : ν₁ - ν₂ ≠ 0 := sub_ne_zero.mpr hν
        dsimp only [w]
        field_simp [hν_ne]
        ring
      have hγ1_det : (G - γ₁ • 1).det = 0 := by
        rw [det_fin_two_sub_smul_one]
        have hquad : 4 * (γ₁ ^ 2 - G.trace * γ₁ + G.det) = 0 := by
          dsimp only [γ₁]
          linear_combination hds
        exact (mul_eq_zero.mp hquad).resolve_left (by norm_num)
      have hγ2_det : (G - γ₂ • 1).det = 0 := by
        rw [det_fin_two_sub_smul_one]
        have hquad : 4 * (γ₂ ^ 2 - G.trace * γ₂ + G.det) = 0 := by
          dsimp only [γ₂]
          linear_combination hds
        exact (mul_eq_zero.mp hquad).resolve_left (by norm_num)
      have hs_term : ‖(ν₁ - ν₂) * (s - 1) / 2‖ ≤ (C2 / (2 * α)) * ‖ε‖ := by
        rw [norm_div, norm_mul]
        have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
        rw [h2]
        calc α * ‖s - 1‖ / 2 ≤ α * ((C2 / α ^ 2) * ‖ε‖) / 2 := by
              gcongr
              exact hs_err.trans hw_bound
          _ = (C2 / (2 * α)) * ‖ε‖ := by field_simp [ne_of_gt hα_pos]
      have hγ1_err : ‖γ₁ - ν₁‖ ≤ C * ‖ε‖ := by
        have hrew : γ₁ - ν₁ = (G.trace - (ν₁ + ν₂)) / 2 + (ν₁ - ν₂) * (s - 1) / 2 := by
          dsimp only [γ₁]; ring
        rw [hrew]
        have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
        have htr2 : ‖(G.trace - (ν₁ + ν₂)) / 2‖ ≤ C₀ * ‖ε‖ := by
          rw [norm_div, h2]; linarith
        calc ‖(G.trace - (ν₁ + ν₂)) / 2 + (ν₁ - ν₂) * (s - 1) / 2‖
            ≤ ‖(G.trace - (ν₁ + ν₂)) / 2‖ + ‖(ν₁ - ν₂) * (s - 1) / 2‖ := norm_add_le _ _
          _ ≤ C₀ * ‖ε‖ + (C2 / (2 * α)) * ‖ε‖ := add_le_add htr2 hs_term
          _ = (C₀ + C2 / (2 * α)) * ‖ε‖ := by ring
          _ ≤ C * ‖ε‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      have hγ2_err : ‖γ₂ - ν₂‖ ≤ C * ‖ε‖ := by
        have hrew : γ₂ - ν₂ = (G.trace - (ν₁ + ν₂)) / 2 - (ν₁ - ν₂) * (s - 1) / 2 := by
          dsimp only [γ₂]; ring
        rw [hrew]
        have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
        have htr2 : ‖(G.trace - (ν₁ + ν₂)) / 2‖ ≤ C₀ * ‖ε‖ := by
          rw [norm_div, h2]; linarith
        calc ‖(G.trace - (ν₁ + ν₂)) / 2 - (ν₁ - ν₂) * (s - 1) / 2‖
            ≤ ‖(G.trace - (ν₁ + ν₂)) / 2‖ + ‖(ν₁ - ν₂) * (s - 1) / 2‖ := norm_sub_le _ _
          _ ≤ C₀ * ‖ε‖ + (C2 / (2 * α)) * ‖ε‖ := add_le_add htr2 hs_term
          _ = (C₀ + C2 / (2 * α)) * ‖ε‖ := by ring
          _ ≤ C * ‖ε‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      refine ⟨ε ^ 2 * γ₁, ε ^ 2 * γ₂, heig _ (hG_det γ₁ hγ1_det), heig _ (hG_det γ₂ hγ2_det), ?_, ?_⟩
      · have hrew : ε ^ 2 * γ₁ - ε ^ 2 * ν₁ = ε ^ 2 * (γ₁ - ν₁) := by ring
        rw [hrew, norm_mul, norm_pow]
        calc ‖ε‖ ^ 2 * ‖γ₁ - ν₁‖ ≤ ‖ε‖ ^ 2 * (C * ‖ε‖) := by gcongr
          _ = C * ‖ε‖ ^ 3 := by ring
      · have hrew : ε ^ 2 * γ₂ - ε ^ 2 * ν₂ = ε ^ 2 * (γ₂ - ν₂) := by ring
        rw [hrew, norm_mul, norm_pow]
        calc ‖ε‖ ^ 2 * ‖γ₂ - ν₂‖ ≤ ‖ε‖ ^ 2 * (C * ‖ε‖) := by gcongr
          _ = C * ‖ε‖ ^ 3 := by ring
  let lam₁ : ℂ → ℂ := fun ε => if h : ‖ε‖ < δ then (hroot ε h).choose else 0
  let lam₂ : ℂ → ℂ := fun ε => if h : ‖ε‖ < δ then (hroot ε h).choose_spec.choose else 0
  refine ⟨δ, C, hδ_pos, hC_pos, lam₁, lam₂, fun ε hε => ?_⟩
  simp only [lam₁, lam₂, dif_pos hε]
  exact (hroot ε hε).choose_spec.choose_spec

theorem OMA.solution : type_of% @OMA.S_mo_121111.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k m B A U V D ε lam hD
    exact schur_secular B A U V D ε lam hD
  · intro k m B A U V D ε μ hε hD
    exact schur_secular_scaled B A U V D ε μ hε hD
  · intro k m B A U V D hB
    exact kato_perturbation_package B A U V D hB
  · intro a ha
    exact first_order_splitting a ha
  · intro a ha
    exact second_order_splitting a ha
