import OMAStatements.S_arxiv_2604_04026
import Mathlib

namespace OMA.S_arxiv_2604_04026

open Real

private lemma quad_le_of_endpoints {B C x l u M : ℝ}
    (hl : l ≤ x) (hu : x ≤ u)
    (h1 : l ^ 2 + B * l + C ≤ M) (h2 : u ^ 2 + B * u + C ≤ M) :
    x ^ 2 + B * x + C ≤ M := by
  rcases eq_or_lt_of_le (le_trans hl hu) with heq | hlt
  · have hxl : x = l := by linarith
    rw [hxl]; exact h1
  · have hpos : 0 < u - l := by linarith
    have hid : (u - l) * (x ^ 2 + B * x + C) =
        (u - x) * (l ^ 2 + B * l + C) + (x - l) * (u ^ 2 + B * u + C) -
          (u - l) * (x - l) * (u - x) := by ring
    have hnonneg : 0 ≤ (u - l) * (x - l) * (u - x) :=
      mul_nonneg (mul_nonneg hpos.le (by linarith)) (by linarith)
    nlinarith

private lemma normalized_case (a₁ a₂ a₃ k₁ k₂ k₃ : ℝ)
    (ha₁ : a₁ ∈ Set.Icc (0 : ℝ) 1) (ha₂ : a₂ ∈ Set.Icc (0 : ℝ) 1) (ha₃ : a₃ ∈ Set.Icc (0 : ℝ) 1)
    (hk₁ : k₁ ∈ Set.Icc 0 ((a₁ + a₂) ^ 2))
    (hk₂ : k₂ ∈ Set.Icc 0 ((a₁ + a₃) ^ 2))
    (hk₃ : k₃ ∈ Set.Icc (-((√(1 - a₂ ^ 2) + √(1 - a₃ ^ 2)) ^ 2)) ((a₂ + a₃) ^ 2)) :
    (k₁ + k₂ - k₃) ^ 2 - 4 * k₁ * k₂ ≤ 1024 / 27 := by
  set P₁₂ := (a₁ + a₂) ^ 2
  set P₁₃ := (a₁ + a₃) ^ 2
  set P₂₃ := (a₂ + a₃) ^ 2
  set Q := (√(1 - a₂ ^ 2) + √(1 - a₃ ^ 2)) ^ 2
  have hQ_nn : 0 ≤ Q := sq_nonneg _
  have hQ_le : Q ≤ 4 - 2 * (a₂ ^ 2 + a₃ ^ 2) := by
    have hb₂ : √(1 - a₂ ^ 2) ^ 2 = 1 - a₂ ^ 2 := Real.sq_sqrt (by nlinarith [ha₂.1, ha₂.2])
    have hb₃ : √(1 - a₃ ^ 2) ^ 2 = 1 - a₃ ^ 2 := Real.sq_sqrt (by nlinarith [ha₃.1, ha₃.2])
    have hcs : (√(1 - a₂ ^ 2) + √(1 - a₃ ^ 2)) ^ 2 ≤ 2 * (√(1 - a₂ ^ 2) ^ 2 + √(1 - a₃ ^ 2) ^ 2) := by
      nlinarith [sq_nonneg (√(1 - a₂ ^ 2) - √(1 - a₃ ^ 2))]
    linarith
  have hP₁₂_le : P₁₂ ≤ 4 := by nlinarith [ha₁.1, ha₁.2, ha₂.1, ha₂.2]
  have hP₁₃_le : P₁₃ ≤ 4 := by nlinarith [ha₁.1, ha₁.2, ha₃.1, ha₃.2]
  have hP₂₃_le : P₂₃ ≤ 4 := by nlinarith [ha₂.1, ha₂.2, ha₃.1, ha₃.2]
  have hP₂₃_nn : 0 ≤ P₂₃ := sq_nonneg _
  have hbound_k3 : ∀ x y : ℝ, x ∈ Set.Icc 0 P₁₂ → y ∈ Set.Icc 0 P₁₃ →
      (x + y - (-Q)) ^ 2 - 4 * x * y ≤ 1024 / 27 →
      (x + y - k₃) ^ 2 - 4 * x * y ≤ 1024 / 27 := by
    intro x y hx hy hnegQ
    have hrew : ∀ z : ℝ, (x + y - z) ^ 2 - 4 * x * y =
        z ^ 2 + (-2 * (x + y)) * z + (x - y) ^ 2 := fun z => by ring
    rw [hrew k₃]
    refine quad_le_of_endpoints hk₃.1 hk₃.2 ?_ ?_
    · rw [← hrew (-Q)]; exact hnegQ
    · rw [← hrew P₂₃]
      have hxy : (x - y) ^ 2 ≤ 16 := by nlinarith [hx.1, hx.2, hy.1, hy.2, hP₁₂_le, hP₁₃_le]
      have hp23 : P₂₃ ^ 2 ≤ 16 := by nlinarith [hP₂₃_nn, hP₂₃_le]
      have hprod : 0 ≤ P₂₃ * (x + y) := mul_nonneg hP₂₃_nn (by linarith [hx.1, hy.1])
      nlinarith
  apply hbound_k3 k₁ k₂ hk₁ hk₂
  have hrew_k1 : ∀ x y : ℝ, (x + y - (-Q)) ^ 2 - 4 * x * y =
      x ^ 2 + (2 * (Q - y)) * x + (y + Q) ^ 2 := fun x y => by ring
  have hrew_k2 : ∀ x y : ℝ, (x + y - (-Q)) ^ 2 - 4 * x * y =
      y ^ 2 + (2 * (Q - x)) * y + (x + Q) ^ 2 := fun x y => by ring
  rw [hrew_k1 k₁ k₂]
  refine quad_le_of_endpoints hk₁.1 hk₁.2 ?_ ?_
  · rw [← hrew_k1 0 k₂, hrew_k2 0 k₂]
    refine quad_le_of_endpoints hk₂.1 hk₂.2 ?_ ?_
    · rw [← hrew_k2 0 0]
      have hQ4 : Q ≤ 4 := by nlinarith [hQ_le, sq_nonneg a₂, sq_nonneg a₃]
      nlinarith [hQ_nn, hQ4]
    · rw [← hrew_k2 0 P₁₃]
      have hsum : P₁₃ + Q ≤ 6 := by
        have h1 : P₁₃ ≤ (1 + a₃) ^ 2 := by nlinarith [ha₁.1, ha₁.2, ha₃.1, ha₃.2]
        nlinarith [h1, hQ_le, sq_nonneg a₂, sq_nonneg (a₃ - 1)]
      have hsum_nn : 0 ≤ P₁₃ + Q := by nlinarith [sq_nonneg (a₁ + a₃), hQ_nn]
      nlinarith
  · rw [← hrew_k1 P₁₂ k₂, hrew_k2 P₁₂ k₂]
    refine quad_le_of_endpoints hk₂.1 hk₂.2 ?_ ?_
    · rw [← hrew_k2 P₁₂ 0]
      have hsum : P₁₂ + Q ≤ 6 := by
        have h1 : P₁₂ ≤ (1 + a₂) ^ 2 := by nlinarith [ha₁.1, ha₁.2, ha₂.1, ha₂.2]
        nlinarith [h1, hQ_le, sq_nonneg a₃, sq_nonneg (a₂ - 1)]
      have hsum_nn : 0 ≤ P₁₂ + Q := by nlinarith [sq_nonneg (a₁ + a₂), hQ_nn]
      nlinarith
    · rw [← hrew_k2 P₁₂ P₁₃]
      set Q' := 4 - 2 * (a₂ ^ 2 + a₃ ^ 2)
      set R₁₂ := (1 + a₂) ^ 2
      set R₁₃ := (1 + a₃) ^ 2
      have hP12_le_R : P₁₂ ≤ R₁₂ := by nlinarith [ha₁.1, ha₁.2, ha₂.1, ha₂.2]
      have hP13_le_R : P₁₃ ≤ R₁₃ := by nlinarith [ha₁.1, ha₁.2, ha₃.1, ha₃.2]
      have hdiff_sq : (P₁₂ - P₁₃) ^ 2 ≤ (R₁₂ - R₁₃) ^ 2 := by
        have hfac1 : P₁₂ - P₁₃ = (a₂ - a₃) * (2 * a₁ + a₂ + a₃) := by simp only [P₁₂, P₁₃]; ring
        have hfac2 : R₁₂ - R₁₃ = (a₂ - a₃) * (2 + a₂ + a₃) := by simp only [R₁₂, R₁₃]; ring
        rw [hfac1, hfac2, mul_pow, mul_pow]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        nlinarith [ha₁.1, ha₁.2, ha₂.1, ha₃.1]
      have hstep1 : (P₁₂ + P₁₃ - (-Q)) ^ 2 - 4 * P₁₂ * P₁₃ ≤
          (R₁₂ - R₁₃) ^ 2 + 2 * Q' * (R₁₂ + R₁₃) + Q' ^ 2 := by
        have hexp : (P₁₂ + P₁₃ - (-Q)) ^ 2 - 4 * P₁₂ * P₁₃ =
            (P₁₂ - P₁₃) ^ 2 + 2 * Q * (P₁₂ + P₁₃) + Q ^ 2 := by ring
        rw [hexp]
        have hP_nn : 0 ≤ P₁₂ + P₁₃ := add_nonneg (sq_nonneg _) (sq_nonneg _)
        have hQ'_nn : 0 ≤ Q' := le_trans hQ_nn hQ_le
        have h1 : 2 * Q * (P₁₂ + P₁₃) ≤ 2 * Q' * (R₁₂ + R₁₃) := by
          have hsum : P₁₂ + P₁₃ ≤ R₁₂ + R₁₃ := add_le_add hP12_le_R hP13_le_R
          gcongr
        have h2 : Q ^ 2 ≤ Q' ^ 2 := by gcongr
        linarith
      refine le_trans hstep1 ?_
      set u := (a₂ + a₃) / 2
      set v := (a₂ - a₃) / 2
      have ha2_eq : a₂ = u + v := by simp only [u, v]; ring
      have ha3_eq : a₃ = u - v := by simp only [u, v]; ring
      have hu0 : 0 ≤ u := by simp only [u]; linarith [ha₂.1, ha₃.1]
      have hu1 : u ≤ 1 := by simp only [u]; linarith [ha₂.2, ha₃.2]
      have hgap : 1024 / 27 - ((R₁₂ - R₁₃) ^ 2 + 2 * Q' * (R₁₂ + R₁₃) + Q' ^ 2) =
          32 * (3 * u - 1) ^ 2 * (3 * u + 5) / 27 + 16 * v ^ 2 * (1 - u ^ 2) := by
        simp only [R₁₂, R₁₃, Q']
        rw [ha2_eq, ha3_eq]
        ring
      have hterm1 : 0 ≤ 32 * (3 * u - 1) ^ 2 * (3 * u + 5) / 27 := by positivity
      have h1u : 0 ≤ 1 - u ^ 2 := by
        rw [show 1 - u ^ 2 = (1 - u) * (1 + u) by ring]
        exact mul_nonneg (by linarith) (by linarith)
      have hterm2 : 0 ≤ 16 * v ^ 2 * (1 - u ^ 2) :=
        mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg v)) h1u
      linarith

private theorem w_main : ∀ σ : ℝ, 0 < σ → ∀ a₁ a₂ a₃ k₁ k₂ k₃ : ℝ,
    a₁ ∈ Set.Icc 0 √σ → a₂ ∈ Set.Icc 0 √σ → a₃ ∈ Set.Icc 0 √σ →
    k₁ ∈ Set.Icc 0 ((a₁ + a₂) ^ 2) →
    k₂ ∈ Set.Icc 0 ((a₁ + a₃) ^ 2) →
    k₃ ∈ Set.Icc (-((√(σ - a₂ ^ 2) + √(σ - a₃ ^ 2)) ^ 2)) ((a₂ + a₃) ^ 2) →
    0 ≤ 1024 * σ ^ 2 / 27 - ((k₁ + k₂ - k₃) ^ 2 - 4 * k₁ * k₂) := by
  intro σ hσ a₁ a₂ a₃ k₁ k₂ k₃ ha₁ ha₂ ha₃ hk₁ hk₂ hk₃
  set s := √σ
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hσ
  have hs_sq : s ^ 2 = σ := Real.sq_sqrt hσ.le
  let b₁ := a₁ / s
  let b₂ := a₂ / s
  let b₃ := a₃ / s
  let m₁ := k₁ / σ
  let m₂ := k₂ / σ
  let m₃ := k₃ / σ
  have hb₁ : b₁ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ha₁.1 hs_pos.le, (div_le_one hs_pos).mpr ha₁.2⟩
  have hb₂ : b₂ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ha₂.1 hs_pos.le, (div_le_one hs_pos).mpr ha₂.2⟩
  have hb₃ : b₃ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ha₃.1 hs_pos.le, (div_le_one hs_pos).mpr ha₃.2⟩
  have hm₁ : m₁ ∈ Set.Icc 0 ((b₁ + b₂) ^ 2) := by
    refine ⟨div_nonneg hk₁.1 hσ.le, ?_⟩
    have heq : (b₁ + b₂) ^ 2 = (a₁ + a₂) ^ 2 / σ := by
      simp only [b₁, b₂]; rw [← add_div, div_pow, hs_sq]
    rw [heq]
    exact div_le_div_of_nonneg_right hk₁.2 hσ.le
  have hm₂ : m₂ ∈ Set.Icc 0 ((b₁ + b₃) ^ 2) := by
    refine ⟨div_nonneg hk₂.1 hσ.le, ?_⟩
    have heq : (b₁ + b₃) ^ 2 = (a₁ + a₃) ^ 2 / σ := by
      simp only [b₁, b₃]; rw [← add_div, div_pow, hs_sq]
    rw [heq]
    exact div_le_div_of_nonneg_right hk₂.2 hσ.le
  have hm₃ : m₃ ∈ Set.Icc (-((√(1 - b₂ ^ 2) + √(1 - b₃ ^ 2)) ^ 2)) ((b₂ + b₃) ^ 2) := by
    constructor
    · have hsq2 : √(1 - b₂ ^ 2) = √(σ - a₂ ^ 2) / s := by
        have h1 : 1 - b₂ ^ 2 = (σ - a₂ ^ 2) / σ := by
          simp only [b₂]; rw [div_pow, hs_sq]; field_simp [hσ.ne']
        rw [h1, Real.sqrt_div (by nlinarith [ha₂.1, ha₂.2, hs_sq])]
      have hsq3 : √(1 - b₃ ^ 2) = √(σ - a₃ ^ 2) / s := by
        have h1 : 1 - b₃ ^ 2 = (σ - a₃ ^ 2) / σ := by
          simp only [b₃]; rw [div_pow, hs_sq]; field_simp [hσ.ne']
        rw [h1, Real.sqrt_div (by nlinarith [ha₃.1, ha₃.2, hs_sq])]
      have heq : -((√(1 - b₂ ^ 2) + √(1 - b₃ ^ 2)) ^ 2) =
          -((√(σ - a₂ ^ 2) + √(σ - a₃ ^ 2)) ^ 2) / σ := by
        rw [hsq2, hsq3, ← add_div, div_pow, hs_sq, neg_div]
      rw [heq]
      exact div_le_div_of_nonneg_right hk₃.1 hσ.le
    · have heq : (b₂ + b₃) ^ 2 = (a₂ + a₃) ^ 2 / σ := by
        simp only [b₂, b₃]; rw [← add_div, div_pow, hs_sq]
      rw [heq]
      exact div_le_div_of_nonneg_right hk₃.2 hσ.le
  have hnorm := normalized_case b₁ b₂ b₃ m₁ m₂ m₃ hb₁ hb₂ hb₃ hm₁ hm₂ hm₃
  have hscale : ((k₁ + k₂ - k₃) ^ 2 - 4 * k₁ * k₂) =
      σ ^ 2 * ((m₁ + m₂ - m₃) ^ 2 - 4 * m₁ * m₂) := by
    simp only [m₁, m₂, m₃]
    field_simp [hσ.ne']
  rw [hscale]
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  nlinarith

end OMA.S_arxiv_2604_04026

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_04026.main := OMA.S_arxiv_2604_04026.w_main
