import OMAStatements.S_arxiv_2509_25782
import Mathlib

-- Problem: transformation invariance of the stepsized Newton method under L = ϕ ∘ f
-- (arXiv 2509.25782, Theorem 1, with the nondegeneracy hypotheses it needs).
-- Upstream: statements/arxiv-2509.25782.lean (declaration OMA.S_arxiv_2509_25782.main)
-- Credit: @marcusbuffett
-- Proof: chain rule gives ∇L = ϕ' g and ∇²L = ϕ'' g gᵀ + ϕ' H, with H symmetric by Schwarz.
-- With X = H† and Y = (∇²L)†, g = H y gives H X g = g, so (∇²L) (X g) = c g with
-- c = ϕ' + ϕ'' ⟪g, X g⟫ ≠ 0. X g = H (Xᵀ y) lies in the range of H, which lies in the range of
-- ∇²L, and Y ∇²L fixes that range by the Penrose conditions. Hence Y g = X g / c.

namespace OMA.P_arxiv_2509_25782

open Matrix OMA.S_arxiv_2509_25782

lemma core {d : ℕ} (H M X Y : Matrix (Fin d) (Fin d) ℝ) (g : Fin d → ℝ) (a b : ℝ)
    (ha : a ≠ 0) (hHs : Hᵀ = H) (hM : M = b • vecMulVec g g + a • H)
    (hg : ∃ y, H *ᵥ y = g) (hX : IsPseudoInverse H X) (hY : IsPseudoInverse M Y)
    (hc : 1 + b / a * (g ⬝ᵥ (X *ᵥ g)) ≠ 0) :
    (1 + b / a * (g ⬝ᵥ (X *ᵥ g))) • (Y *ᵥ (a • g)) = X *ᵥ g := by
  obtain ⟨y, rfl⟩ := hg
  obtain ⟨hX1, hX2, hX3, hX4⟩ := hX
  obtain ⟨hY1, hY2, hY3, hY4⟩ := hY
  set g := H *ᵥ y with hgdef
  set s := g ⬝ᵥ (X *ᵥ g)
  set c := a + b * s with hcdef
  have hc' : c ≠ 0 := by
    have : c = a * (1 + b / a * s) := by rw [hcdef]; field_simp
    rw [this]; exact mul_ne_zero ha hc
  have hMs : Mᵀ = M := by
    rw [hM, transpose_add, transpose_smul, transpose_smul, hHs]
    congr 2
    ext i j; simp [vecMulVec, mul_comm]
  -- H X g = g
  have hHXg : H *ᵥ (X *ᵥ g) = g := by
    rw [hgdef, mulVec_mulVec, mulVec_mulVec, hX1]
  -- M (X g) = c g
  have hMXg : M *ᵥ (X *ᵥ g) = c • g := by
    rw [hM, add_mulVec, smul_mulVec, smul_mulVec, hHXg, vecMulVec_mulVec, op_smul_eq_smul,
      hcdef, smul_smul, add_smul, add_comm]
  have hYMM : Y * M * M = M := by
    have h1 : (M * Y * M)ᵀ = M := by rw [hY1, hMs]
    rw [transpose_mul, transpose_mul, hMs] at h1
    have h2 : M * Yᵀ = Y * M := by rw [← hY4, transpose_mul, hMs]
    rw [← h2]; simpa [Matrix.mul_assoc] using h1
  -- X g lies in the range of H
  have hXg : X *ᵥ g = H *ᵥ (Xᵀ *ᵥ y) := by
    have : X * H = H * Xᵀ := by rw [← hX4, transpose_mul, hHs]
    rw [hgdef, mulVec_mulVec, this, ← mulVec_mulVec]
  -- the range of H lies in the range of M
  set u := c⁻¹ • (X *ᵥ g) with hu
  have hMu : M *ᵥ u = g := by
    rw [hu, mulVec_smul, hMXg, smul_smul, inv_mul_cancel₀ hc', one_smul]
  have hHM : ∀ w, H *ᵥ w = M *ᵥ (a⁻¹ • (w - (b * (g ⬝ᵥ w)) • u)) := by
    intro w
    rw [mulVec_smul, mulVec_sub, mulVec_smul, hMu]
    have : M *ᵥ w = b • ((g ⬝ᵥ w) • g) + a • (H *ᵥ w) := by
      rw [hM, add_mulVec, smul_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul]
    rw [this]
    simp only [smul_sub, smul_add, smul_smul, inv_mul_cancel₀ ha, one_smul]
    abel
  obtain ⟨z, hz⟩ : ∃ z, X *ᵥ g = M *ᵥ z := ⟨_, hXg.trans (hHM _)⟩
  have hYg : Y *ᵥ g = c⁻¹ • (X *ᵥ g) := by
    have e : Y *ᵥ g = Y *ᵥ (M *ᵥ u) := by rw [hMu]
    rw [e, hu, mulVec_smul, mulVec_smul, hz, mulVec_mulVec, mulVec_mulVec, hYMM]
  have hca : (1 + b / a * s) * a = c := by rw [hcdef]; field_simp
  rw [mulVec_smul, hYg, smul_smul, smul_smul, hca, mul_inv_cancel₀ hc', one_smul]


lemma fderiv_comp_apply' {d : ℕ} {f : (Fin d → ℝ) → ℝ} {ϕ : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hϕ : Differentiable ℝ ϕ) (y v : Fin d → ℝ) :
    fderiv ℝ (ϕ ∘ f) y v = deriv ϕ (f y) * fderiv ℝ f y v := by
  have h := ((hϕ (f y)).hasDerivAt).comp_hasFDerivAt y (hf y).hasFDerivAt
  rw [h.fderiv]
  simp [smul_eq_mul]

lemma grad_comp {d : ℕ} {f : (Fin d → ℝ) → ℝ} {ϕ : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hϕ : Differentiable ℝ ϕ) (x : Fin d → ℝ) :
    grad (ϕ ∘ f) x = deriv ϕ (f x) • grad f x := by
  ext i
  simp [grad, fderiv_comp_apply' hf hϕ]

lemma hess_comp {d : ℕ} {f : (Fin d → ℝ) → ℝ} {ϕ : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hϕ : ContDiff ℝ 2 ϕ) (x : Fin d → ℝ) :
    hess (ϕ ∘ f) x = deriv (deriv ϕ) (f x) • vecMulVec (grad f x) (grad f x)
      + deriv ϕ (f x) • hess f x := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hϕ1 : Differentiable ℝ ϕ := hϕ.differentiable (by norm_num)
  have hϕ2 : Differentiable ℝ (deriv ϕ) := by
    have h2 : ContDiff ℝ (1 + 1) ϕ := by
      rw [show ((1 : WithTop ℕ∞) + 1) = 2 by norm_num]; exact hϕ
    have h := (contDiff_succ_iff_deriv (n := 1)).mp h2
    exact h.2.2.differentiable one_ne_zero
  have hdf : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  ext i j
  simp only [hess, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, grad]
  have e : (fun y => fderiv ℝ (ϕ ∘ f) y (Pi.single j 1))
      = fun y => deriv ϕ (f y) * fderiv ℝ f y (Pi.single j 1) := by
    funext y; exact fderiv_comp_apply' hf1 hϕ1 y _
  rw [e]
  have h1 : DifferentiableAt ℝ (fun y => deriv ϕ (f y)) x := (hϕ2 (f x)).comp x (hf1 x)
  have h2 : DifferentiableAt ℝ (fun y => fderiv ℝ f y (Pi.single j 1)) x :=
    (hdf x).clm_apply (differentiableAt_const _)
  rw [fderiv_fun_mul h1 h2]
  have h3 : fderiv ℝ (fun y => deriv ϕ (f y)) x (Pi.single i 1)
      = deriv (deriv ϕ) (f x) * fderiv ℝ f x (Pi.single i 1) :=
    fderiv_comp_apply' (ϕ := deriv ϕ) hf1 hϕ2 x _
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, h3]
  ring

lemma hess_symm {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (x : Fin d → ℝ) :
    (hess f x)ᵀ = hess f x := by
  have hdf : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hs := (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  ext i j
  simp only [transpose_apply, hess]
  rw [fderiv_clm_apply (hdf x) (differentiableAt_const _),
    fderiv_clm_apply (hdf x) (differentiableAt_const _)]
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply, _root_.add_apply, _root_.zero_apply]
  exact hs _ _

end OMA.P_arxiv_2509_25782

open Matrix OMA.S_arxiv_2509_25782 OMA.P_arxiv_2509_25782 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2509_25782.main := by
  intro d f ϕ x α P Q hf hϕ hg hP hQ ha hc
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hϕ1 : Differentiable ℝ ϕ := hϕ.differentiable (by norm_num)
  have key := core (hess f x) (hess (ϕ ∘ f) x) P Q (grad f x) (deriv ϕ (f x))
    (deriv (deriv ϕ) (f x)) ha (hess_symm hf x) (hess_comp hf hϕ x) hg hP hQ hc
  unfold newtonStep
  rw [grad_comp hf1 hϕ1, mul_smul, key]
