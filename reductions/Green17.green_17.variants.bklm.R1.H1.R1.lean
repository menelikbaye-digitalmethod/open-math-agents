import OMAReductions.R_Green17_green_17_variants_bklm_R1
import Mathlib

-- Reduction Green17.green_17.variants.bklm.R1.H1.R1 of step Green17.green_17.variants.bklm.R1.H1
-- Credit: @theopavlove
--
-- Splits the BKLM24 local inverse theorem (arXiv:2411.15133, Theorems 2, 5 and 7)
-- into the swap-norm inequality (Theorem 7) and the swap-norm inverse theorem
-- (Theorem 5). The composition of the two quantitative bounds is proved below.

namespace OMA.R_Green17_green_17_variants_bklm_R1_H1_R1

/- BKLM24 Theorem 7: a 3-wise correlation forces a positive power of that
correlation to lower-bound the expected swap norm of random restrictions. -/
def H1 : Prop :=
  ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∃ c : ℝ, 0 < c ∧ ∃ D : ℕ, 0 < D ∧
    ∀ (n : ℕ) (f g h : 𝔽₃ n → ℝ),
      (∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
      c * |((∑ x : 𝔽₃ n, ∑ b : Fin n → Bool,
          f x * g (x + fun i => if b i then 1 else 0) *
            h (x + 2 • fun i => if b i then 1 else 0)) / (6 : ℝ) ^ n)| ^ D ≤
        ∑ J : Finset (Fin n), α ^ J.card * (1 - α) ^ (n - J.card) *
          ((∑ z : 𝔽₃ n, ∑ x : 𝔽₃ n, ∑ y : 𝔽₃ n, ∑ s : Fin n → Bool,
            f (fun i => if i ∈ J then x i else z i) *
            f (fun i => if i ∈ J then y i else z i) *
            f (fun i => if i ∈ J then (if s i then y i else x i) else z i) *
            f (fun i => if i ∈ J then (if s i then x i else y i) else z i)) / (54 : ℝ) ^ n)

/- BKLM24 Theorem 5: a large expected swap norm of alpha-random restrictions
yields L2-bounded product correlation after a further random restriction. -/
def H2 : Prop :=
  ∀ α : ℝ, 0 < α → α ≤ 1 →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ δ : ℝ, Real.exp (-(C * η ^ (-C))) ≤ δ ∧ δ ≤ 1 / 2 ∧
        ∀ (n : ℕ) (f : 𝔽₃ n → ℝ), (∀ x, |f x| ≤ 1) →
          η ≤ ∑ J : Finset (Fin n), α ^ J.card * (1 - α) ^ (n - J.card) *
            ((∑ z : 𝔽₃ n, ∑ x : 𝔽₃ n, ∑ y : 𝔽₃ n, ∑ s : Fin n → Bool,
              f (fun i => if i ∈ J then x i else z i) *
              f (fun i => if i ∈ J then y i else z i) *
              f (fun i => if i ∈ J then (if s i then y i else x i) else z i) *
              f (fun i => if i ∈ J then (if s i then x i else y i) else z i)) / (54 : ℝ) ^ n) →
          δ ≤ ∑ J : Finset (Fin n),
            δ ^ J.card * (1 - δ) ^ (n - J.card) *
              (({z : 𝔽₃ n | ∃ P : Fin n → ZMod 3 → ℂ,
                  (∀ i, ∑ a : ZMod 3, ‖P i a‖ ^ 2 ≤ 3) ∧
                  δ ≤ ‖(∑ w : 𝔽₃ n,
                    ((f (fun i => if i ∈ J then w i else z i) : ℂ) *
                      ∏ i ∈ J, P i (w i))) / (3 : ℂ) ^ n‖}.ncard : ℝ) / (3 : ℝ) ^ n)

theorem main : H1 → H2 → OMA.R_Green17_green_17_variants_bklm_R1.H1 := by
  intro h1 h2
  obtain ⟨α, hα0, hα1, c, hc, D, hD, h7⟩ := h1
  obtain ⟨C, hC, h5⟩ := h2 α hα0 hα1
  have hC0 : 0 < C := by linarith
  have hm0 : 0 < min c 1 := lt_min hc one_pos
  have hm1 : min c 1 ≤ 1 := min_le_right _ _
  have hK1 : 1 ≤ (min c 1) ^ (-C) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hm0 hm1 (by linarith)
  have hDC : 0 ≤ (D : ℝ) * C := by positivity
  refine ⟨C * (min c 1) ^ (-C) + D * C, ?_, ?_⟩
  · nlinarith
  intro ε hε0 hε1
  have hεD0 : 0 < ε ^ D := pow_pos hε0 D
  have hεD1 : ε ^ D ≤ 1 := pow_le_one₀ hε0.le hε1
  have hη0 : 0 < min c 1 * ε ^ D := mul_pos hm0 hεD0
  have hη1 : min c 1 * ε ^ D ≤ 1 := by nlinarith
  obtain ⟨δ, hδ, hδ2, h⟩ := h5 (min c 1 * ε ^ D) hη0 hη1
  refine ⟨δ, le_trans ?_ hδ, hδ2, ?_⟩
  · apply Real.exp_le_exp.mpr
    apply neg_le_neg
    have e1 : (min c 1 * ε ^ D) ^ (-C) = (min c 1) ^ (-C) * ε ^ (-((D : ℝ) * C)) := by
      rw [Real.mul_rpow hm0.le hεD0.le, ← Real.rpow_natCast ε D, ← Real.rpow_mul hε0.le]
      congr 2
      ring
    have e2 : ε ^ (-((D : ℝ) * C)) ≤ ε ^ (-(C * (min c 1) ^ (-C) + D * C)) :=
      Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (by nlinarith)
    have e3 : 0 < ε ^ (-((D : ℝ) * C)) := Real.rpow_pos_of_pos hε0 _
    rw [e1]
    calc C * ((min c 1) ^ (-C) * ε ^ (-((D : ℝ) * C)))
        = (C * (min c 1) ^ (-C)) * ε ^ (-((D : ℝ) * C)) := by ring
      _ ≤ (C * (min c 1) ^ (-C) + D * C) * ε ^ (-((D : ℝ) * C)) :=
          mul_le_mul_of_nonneg_right (by linarith) e3.le
      _ ≤ (C * (min c 1) ^ (-C) + D * C) * ε ^ (-(C * (min c 1) ^ (-C) + D * C)) :=
          mul_le_mul_of_nonneg_left e2 (by nlinarith)
  · intro n f g hh hf hg hhb hcorr
    apply h n f hf
    refine le_trans ?_ (h7 n f g hh hf hg hhb)
    have hp : ε ^ D ≤ |((∑ x : 𝔽₃ n, ∑ b : Fin n → Bool,
          f x * g (x + fun i => if b i then 1 else 0) *
            hh (x + 2 • fun i => if b i then 1 else 0)) / (6 : ℝ) ^ n)| ^ D :=
      pow_le_pow_left₀ hε0.le hcorr D
    calc min c 1 * ε ^ D ≤ c * ε ^ D :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hεD0.le
      _ ≤ _ := mul_le_mul_of_nonneg_left hp hc.le

end OMA.R_Green17_green_17_variants_bklm_R1_H1_R1
