import OMAStatements.S_arxiv_2002_05309
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_05309.main := by
  intro E F _ _ _ _ X Y f μ lam hμ hlam hconv hconc xs x₀ x₁ u₀ u₁ ys y₀ y₁ v₀ v₁
    hxs hys hx₀ hx₁ hy₀ hy₁ hu₀ hu₁ hv₀ hv₁ hsx hsy hmin₀ hmin₁ hmax₀ hmax₁
  have hA := (hconv y₁ hy₁).2 hx₀ hu₁ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hAm := (hconv y₁ hy₁).1 hx₀ hu₁ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hB := (hconc x₁ hx₁).2 hv₁ hy₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hBm := (hconc x₁ hx₁).1 hv₁ hy₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have h1 := hmin₁ _ hAm
  have h2 := hmax₁ _ hBm
  have h3 := hmax₀ y₁ hy₁
  have h4 := hmin₀ x₁ hx₁
  simp only [smul_eq_mul] at hA hB
  rw [norm_sub_rev x₀ u₁] at hA
  nlinarith
