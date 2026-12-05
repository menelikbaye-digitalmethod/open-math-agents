import OMAReductions.R_Erdos101_erdos_101_R44
import Mathlib

/-!
# Erdos101.erdos_101.R44.H1: Ceva concurrency and the fourth harmonic point

Write `P - A = β (B - A) + γ (C - A)` (Cramer, the triangle is nondegenerate). Each line of `B`
through two of the named points is the line through them, so every third point on it is a
`lineMap` of the two. Comparing coefficients in the independent pair `(B - A, C - A)` gives
`r₁ = s₁ γ`, `1 - r₁ = s₁ β`, `r₂ = s₂ α`, `1 - r₂ = s₂ γ`, `r₃ = s₃ β`, `1 - r₃ = s₃ α`, which
yields Ceva, and a similar comparison for the fourth line gives the harmonic relation.
-/

namespace OMA.R44H1Proof

open EuclideanGeometry

lemma lm (P Q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap P Q t) i = P i + t * (Q i - P i) := by
  rw [AffineMap.lineMap_apply_module]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma coef (x0 x1 y0 y1 a b c d : ℝ) (hdet : x0 * y1 - x1 * y0 ≠ 0)
    (h0 : a * x0 + b * y0 = c * x0 + d * y0) (h1 : a * x1 + b * y1 = c * x1 + d * y1) :
    a = c ∧ b = d := by
  have e1 : (a - c) * (x0 * y1 - x1 * y0) = 0 := by linear_combination y1 * h0 - y0 * h1
  have e2 : (b - d) * (x0 * y1 - x1 * y0) = 0 := by linear_combination x0 * h1 - x1 * h0
  constructor
  · have := (mul_eq_zero.mp e1).resolve_right hdet; linarith
  · have := (mul_eq_zero.mp e2).resolve_right hdet; linarith

lemma pt_eq {X Y : EuclideanSpace ℝ (Fin 2)} (h0 : X 0 = Y 0) (h1 : X 1 = Y 1) : X = Y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma col {S : Finset (EuclideanSpace ℝ (Fin 2))} {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2))))
    {X Y Z : EuclideanSpace ℝ (Fin 2)} (hX : X ∈ L) (hY : Y ∈ L) (hZ : Z ∈ L) (hXY : X ≠ Y) :
    ∃ s : ℝ, AffineMap.lineMap X Y s = Z := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  have e := affineSpan_pair_eq_of_mem_of_mem_of_ne hX hY hXY
  rw [← e] at hZ
  exact mem_affineSpan_pair_iff_exists_lineMap_eq.mp hZ

end OMA.R44H1Proof

open OMA.R44H1Proof in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R44.H1 := by
  intro S B hB A B₀ C P hdet hPAB hPBC hPCA L₁ hL₁ L₂ hL₂ L₃ hL₃ r₁ r₂ r₃
    hA1 hP1 hD1 hB2 hP2 hD2 hC3 hP3 hD3
  have hAP : A ≠ P := fun h => hPAB (by rw [← h]; exact left_mem_affineSpan_pair ℝ A B₀)
  have hBP : B₀ ≠ P := fun h => hPBC (by rw [← h]; exact left_mem_affineSpan_pair ℝ B₀ C)
  have hCP : C ≠ P := fun h => hPCA (by rw [← h]; exact left_mem_affineSpan_pair ℝ C A)
  -- barycentric-type coordinates of `P`
  obtain ⟨β, γ, hp0, hp1⟩ : ∃ β γ : ℝ,
      P 0 = A 0 + β * (B₀ 0 - A 0) + γ * (C 0 - A 0) ∧
      P 1 = A 1 + β * (B₀ 1 - A 1) + γ * (C 1 - A 1) := by
    refine ⟨((P 0 - A 0) * (C 1 - A 1) - (P 1 - A 1) * (C 0 - A 0)) /
        ((B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0)),
      ((B₀ 0 - A 0) * (P 1 - A 1) - (B₀ 1 - A 1) * (P 0 - A 0)) /
        ((B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0)), ?_, ?_⟩
    · have hinv := mul_inv_cancel₀ hdet
      simp only [div_eq_mul_inv]
      linear_combination -(P 0 - A 0) * hinv
    · have hinv := mul_inv_cancel₀ hdet
      simp only [div_eq_mul_inv]
      linear_combination -(P 1 - A 1) * hinv
  have hγ : γ ≠ 0 := by
    rintro rfl
    apply hPAB
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨β, pt_eq ?_ ?_⟩
    · rw [lm, hp0]; ring
    · rw [lm, hp1]; ring
  have hα : 1 - β - γ ≠ 0 := by
    intro h
    apply hPBC
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨γ, pt_eq ?_ ?_⟩
    · rw [lm, hp0]; linear_combination (B₀ 0 - A 0) * h
    · rw [lm, hp1]; linear_combination (B₀ 1 - A 1) * h
  obtain ⟨s₁, e1⟩ := col (hB L₁ hL₁) hA1 hP1 hD1 hAP
  obtain ⟨s₂, e2⟩ := col (hB L₂ hL₂) hB2 hP2 hD2 hBP
  obtain ⟨s₃, e3⟩ := col (hB L₃ hL₃) hC3 hP3 hD3 hCP
  have e10 := congrArg (· 0) e1
  have e11 := congrArg (· 1) e1
  have e20 := congrArg (· 0) e2
  have e21 := congrArg (· 1) e2
  have e30 := congrArg (· 0) e3
  have e31 := congrArg (· 1) e3
  simp only [lm] at e10 e11 e20 e21 e30 e31
  obtain ⟨hr1', hr1⟩ := coef (B₀ 0 - A 0) (B₀ 1 - A 1) (C 0 - A 0) (C 1 - A 1)
    (s₁ * β) (s₁ * γ) (1 - r₁) r₁ hdet
    (by linear_combination e10 - s₁ * hp0) (by linear_combination e11 - s₁ * hp1)
  obtain ⟨hs2, hr2'⟩ := coef (B₀ 0 - A 0) (B₀ 1 - A 1) (C 0 - A 0) (C 1 - A 1)
    (1 + s₂ * (β - 1)) (s₂ * γ) 0 (1 - r₂) hdet
    (by linear_combination e20 - s₂ * hp0) (by linear_combination e21 - s₂ * hp1)
  obtain ⟨hr3, hs3⟩ := coef (B₀ 0 - A 0) (B₀ 1 - A 1) (C 0 - A 0) (C 1 - A 1)
    (s₃ * β) (1 + s₃ * (γ - 1)) r₃ 0 hdet
    (by linear_combination e30 - s₃ * hp0) (by linear_combination e31 - s₃ * hp1)
  have hr2 : r₂ = s₂ * (1 - β - γ) := by linear_combination hr2' + hs2
  have hr3' : 1 - r₃ = s₃ * (1 - β - γ) := by linear_combination hr3 + hs3
  refine ⟨?_, ?_⟩
  · linear_combination -r₂ * r₃ * hr1 + s₁ * γ * r₃ * hr2 - s₁ * γ * s₂ * (1 - β - γ) * hr3
      + (1 - r₂) * (1 - r₃) * hr1' + s₁ * β * (1 - r₃) * hr2' - s₁ * β * s₂ * γ * hr3'
  · intro L₄ hL₄ r₄ hD2' hD3' hD4'
    have hs2ne : s₂ ≠ 0 := by
      rintro rfl
      norm_num at hs2
    have hD23 : AffineMap.lineMap C A r₂ ≠ AffineMap.lineMap A B₀ r₃ := by
      intro h
      have h0 := congrArg (· 0) h
      have h1 := congrArg (· 1) h
      simp only [lm] at h0 h1
      obtain ⟨_, hz⟩ := coef (B₀ 0 - A 0) (B₀ 1 - A 1) (C 0 - A 0) (C 1 - A 1)
        0 (1 - r₂) r₃ 0 hdet (by linear_combination h0) (by linear_combination h1)
      have : s₂ * γ = 0 := by rw [hr2', hz]
      exact (mul_ne_zero hs2ne hγ) this
    obtain ⟨s₄, e4⟩ := col (hB L₄ hL₄) hD2' hD3' hD4' hD23
    have e40 := congrArg (· 0) e4
    have e41 := congrArg (· 1) e4
    simp only [lm] at e40 e41
    obtain ⟨h4', h4⟩ := coef (B₀ 0 - A 0) (B₀ 1 - A 1) (C 0 - A 0) (C 1 - A 1)
      (s₄ * r₃) ((1 - s₄) * (1 - r₂)) (1 - r₄) r₄ hdet
      (by linear_combination e40) (by linear_combination e41)
    have hS2 : s₂ * ((1 - β - γ) + γ) = 1 := by linear_combination -hs2
    have hS3 : s₃ * ((1 - β - γ) + β) = 1 := by linear_combination -hs3
    have E : s₄ * (s₃ * β) + (1 - s₄) * (s₂ * γ) = 1 := by
      linear_combination h4' + h4 + s₄ * hr3 + (1 - s₄) * hr2'
    have key : (1 - β - γ) * (s₄ * s₃ + (1 - s₄) * s₂) = 0 := by
      linear_combination s₄ * hS3 + (1 - s₄) * hS2 - E
    have hz := (mul_eq_zero.mp key).resolve_left hα
    have g4' : 1 - r₄ = s₄ * (s₃ * β) := by rw [← h4', hr3]
    have g4 : r₄ = (1 - s₄) * (s₂ * γ) := by rw [← h4, hr2']
    linear_combination r₁ * g4' - s₄ * s₃ * β * hr1 + (1 - r₁) * g4 - (1 - s₄) * s₂ * γ * hr1'
      + s₁ * β * γ * hz
