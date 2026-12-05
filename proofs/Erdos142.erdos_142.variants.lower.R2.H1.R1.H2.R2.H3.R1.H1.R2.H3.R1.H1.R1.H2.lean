import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R1_H1_R2_H3_R1_H1_R1
import Mathlib

/-!
# Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H3.R1.H1.R2.H3.R1.H1.R1.H2

Shortened from the previously accepted proof by removing declarations it does not use.
-/
-- This file is this fleet's own proof of step Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2, with the import and the name of
-- the hypothesis changed: step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H3.R1.H1.R2.H3.R1.H1.R1.H2 has the same statement.
-- This file is this fleet's own proof of step Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R3.H2.R2.H2, with the import and the name of
-- the hypothesis changed: step Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2 has the same statement.
-- This file is this fleet's own proof of step Erdos142.erdos_142.variants.lower.R2.H1.R3.H2.R3.H2.R3.H2, with the import and the name of
-- the hypothesis changed: step Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R3.H2.R2.H2 has the same statement.

namespace E142GowersSV

open Finset

section General

lemma abs_mul_le_one' {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 1 := by
  rw [abs_mul]
  exact mul_le_one₀ hx (abs_nonneg _) hy

end General

section Char

variable {p : ℕ} [Fact p.Prime]

lemma exp_eq_stdAddChar (t : ZMod p) :
    Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (p : ℂ)) = ZMod.stdAddChar t := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]

lemma norm_char (t : ZMod p) : ‖(ZMod.stdAddChar t : ℂ)‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

lemma conj_char (t : ZMod p) :
    (starRingEnd ℂ) (ZMod.stdAddChar t : ℂ) = ZMod.stdAddChar (-t) := by
  rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj (norm_char t)]

lemma sum_char (t : ZMod p) :
    ∑ ξ : ZMod p, (ZMod.stdAddChar (t * ξ) : ℂ) = if t = 0 then (p : ℂ) else 0 := by
  have h := AddChar.sum_mulShift (R := ZMod p) (R' := ℂ) t (ZMod.isPrimitive_stdAddChar p)
  rw [ZMod.card] at h
  have h' : ∑ ξ : ZMod p, (ZMod.stdAddChar (t * ξ) : ℂ)
      = ∑ x : ZMod p, (ZMod.stdAddChar (x * t) : ℂ) :=
    Finset.sum_congr rfl (fun ξ _ => by rw [mul_comm])
  rw [h', h]
  split_ifs
  · rfl
  · exact Nat.cast_zero

lemma card_zmod_real : ((Finset.univ : Finset (ZMod p)).card : ℝ) = (p : ℝ) := by
  rw [Finset.card_univ, ZMod.card]

lemma plancherel (c d : ZMod p → ℝ) :
    ∑ ξ : ZMod p, (∑ u : ZMod p, (c u : ℂ) * ZMod.stdAddChar (u * ξ)) *
        (∑ v : ZMod p, (d v : ℂ) * ZMod.stdAddChar (-(v * ξ)))
      = (p : ℂ) * ∑ u : ZMod p, ((c u * d u : ℝ) : ℂ) := by
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Finset.sum_comm]
  have h : ∀ v : ZMod p, ∑ ξ : ZMod p, (c u : ℂ) * ZMod.stdAddChar (u * ξ) *
        ((d v : ℂ) * ZMod.stdAddChar (-(v * ξ)))
      = (c u : ℂ) * (d v : ℂ) * (if u - v = 0 then (p : ℂ) else 0) := by
    intro v
    rw [← sum_char (u - v), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun ξ _ => ?_)
    have h3 : (ZMod.stdAddChar (u * ξ) : ℂ) * ZMod.stdAddChar (-(v * ξ))
        = ZMod.stdAddChar ((u - v) * ξ) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    linear_combination (c u : ℂ) * (d v : ℂ) * h3
  simp_rw [h]
  rw [Finset.sum_eq_single u]
  · rw [sub_self, if_pos rfl]
    push_cast
    ring
  · intro v _ hv
    rw [if_neg (sub_ne_zero.mpr (Ne.symm hv)), mul_zero]
  · intro h'
    exact absurd (Finset.mem_univ u) h'

lemma normSq_expand (a : ZMod p → ℝ) (ξ : ZMod p) :
    ((‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2 : ℝ) : ℂ)
      = (∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)) *
        (∑ y : ZMod p, (a y : ℂ) * ZMod.stdAddChar (-(y * ξ))) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum]
  congr 1
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [map_mul (starRingEnd ℂ), Complex.conj_ofReal, conj_char]

lemma normSq_fourier (a : ZMod p → ℝ) (ξ : ZMod p) :
    ((‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2 : ℝ) : ℂ)
      = ∑ u : ZMod p, ((∑ y : ZMod p, a y * a (y + u) : ℝ) : ℂ) * ZMod.stdAddChar (u * ξ) := by
  rw [normSq_expand, Finset.mul_sum]
  have h2 : ∀ y : ZMod p, (∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)) *
        ((a y : ℂ) * ZMod.stdAddChar (-(y * ξ)))
      = ∑ u : ZMod p, ((a y * a (y + u) : ℝ) : ℂ) * ZMod.stdAddChar (u * ξ) := by
    intro y
    rw [Finset.sum_mul]
    refine (Fintype.sum_equiv (Equiv.addLeft y) _ _ (fun u => ?_)).symm
    have h3 : (ZMod.stdAddChar ((y + u) * ξ) : ℂ) * ZMod.stdAddChar (-(y * ξ))
        = ZMod.stdAddChar (u * ξ) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp only [Equiv.coe_addLeft, Complex.ofReal_mul]
    linear_combination (-(a y : ℂ) * (a (y + u) : ℂ)) * h3
  simp_rw [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Complex.ofReal_sum, Finset.sum_mul]

lemma parseval (a : ZMod p → ℝ) :
    ∑ ξ : ZMod p, ‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2
      = (p : ℝ) * ∑ y : ZMod p, a y ^ 2 := by
  have h : ((∑ ξ : ZMod p, ‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2 : ℝ) : ℂ)
      = (((p : ℝ) * ∑ y : ZMod p, a y ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [normSq_expand]
    rw [plancherel]
    push_cast
    congr 1
    refine Finset.sum_congr rfl (fun u _ => ?_)
    ring
  exact_mod_cast h

lemma fourth_moment (a : ZMod p → ℝ) :
    ∑ ξ : ZMod p, (‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2) ^ 2
      = (p : ℝ) * ∑ u : ZMod p, (∑ y : ZMod p, a y * a (y + u)) ^ 2 := by
  have key : ∀ ξ : ZMod p,
      (((‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2) ^ 2 : ℝ) : ℂ)
      = (∑ u : ZMod p, ((∑ y : ZMod p, a y * a (y + u) : ℝ) : ℂ) * ZMod.stdAddChar (u * ξ)) *
        (∑ v : ZMod p, ((∑ y : ZMod p, a y * a (y + v) : ℝ) : ℂ)
          * ZMod.stdAddChar (-(v * ξ))) := by
    intro ξ
    have h1 := normSq_fourier a ξ
    have h2 : (starRingEnd ℂ)
          ((‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2 : ℝ) : ℂ)
        = ∑ v : ZMod p, ((∑ y : ZMod p, a y * a (y + v) : ℝ) : ℂ)
          * ZMod.stdAddChar (-(v * ξ)) := by
      rw [h1, map_sum]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [map_mul (starRingEnd ℂ), Complex.conj_ofReal, conj_char]
    rw [Complex.conj_ofReal] at h2
    rw [← h1, ← h2]
    push_cast
    ring
  have h : ((∑ ξ : ZMod p,
        (‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2) ^ 2 : ℝ) : ℂ)
      = (((p : ℝ) * ∑ u : ZMod p, (∑ y : ZMod p, a y * a (y + u)) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [key]
    rw [plancherel]
    push_cast
    congr 1
    refine Finset.sum_congr rfl (fun u _ => ?_)
    ring
  exact_mod_cast h

/-- The `U^2` sum of a function bounded by one is at most `p` times its largest squared Fourier coefficient.
New in this file. -/
lemma u2_le (G : ZMod p → ℝ) (hG : ∀ x, |G x| ≤ 1) :
    ∃ ξ : ZMod p, ∑ u : ZMod p, ∑ v : ZMod p, ∑ x : ZMod p,
        (G x * G (x + u)) * (G (x + v) * G (x + v + u)) ≤
      (p : ℝ) * ‖∑ x : ZMod p, (G x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨ξ, -, hξ⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod p))
    (fun ξ => ‖∑ x : ZMod p, (G x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2) ⟨0, Finset.mem_univ _⟩
  refine ⟨ξ, ?_⟩
  have h1 : ∀ u : ZMod p, ∑ v : ZMod p, ∑ x : ZMod p,
      (G x * G (x + u)) * (G (x + v) * G (x + v + u)) = (∑ y : ZMod p, G y * G (y + u)) ^ 2 := by
    intro u
    rw [sq, Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    exact Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun v => rfl)
  have h2 := fourth_moment G
  have h3 : ∑ ζ : ZMod p, (‖∑ x : ZMod p, (G x : ℂ) * ZMod.stdAddChar (x * ζ)‖ ^ 2) ^ 2 ≤
      ‖∑ x : ZMod p, (G x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2 *
        ∑ ζ : ZMod p, ‖∑ x : ZMod p, (G x : ℂ) * ZMod.stdAddChar (x * ζ)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun ζ _ => ?_)
    rw [sq (‖∑ x : ZMod p, (G x : ℂ) * ZMod.stdAddChar (x * ζ)‖ ^ 2)]
    exact mul_le_mul_of_nonneg_right (hξ ζ (Finset.mem_univ _)) (sq_nonneg _)
  rw [parseval G] at h3
  have h5 : ∑ y : ZMod p, G y ^ 2 ≤ (p : ℝ) := by
    calc ∑ y : ZMod p, G y ^ 2 ≤ ∑ _y : ZMod p, (1 : ℝ) := by
          refine Finset.sum_le_sum (fun y _ => ?_)
          rw [← sq_abs]
          exact pow_le_one₀ (abs_nonneg _) (hG y)
      _ = (p : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_zmod_real]
  have h6 : (p : ℝ) * ∑ u : ZMod p, ∑ v : ZMod p, ∑ x : ZMod p,
      (G x * G (x + u)) * (G (x + v) * G (x + v + u)) ≤
      (p : ℝ) * ((p : ℝ) * ‖∑ x : ZMod p, (G x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2) := by
    calc (p : ℝ) * ∑ u : ZMod p, ∑ v : ZMod p, ∑ x : ZMod p,
          (G x * G (x + u)) * (G (x + v) * G (x + v + u))
        = (p : ℝ) * ∑ u : ZMod p, (∑ y : ZMod p, G y * G (y + u)) ^ 2 := by
          rw [Finset.sum_congr rfl (fun u _ => h1 u)]
      _ = ∑ ζ : ZMod p, (‖∑ x : ZMod p, (G x : ℂ) * ZMod.stdAddChar (x * ζ)‖ ^ 2) ^ 2 := h2.symm
      _ ≤ ‖∑ x : ZMod p, (G x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2 *
            ((p : ℝ) * ∑ y : ZMod p, G y ^ 2) := h3
      _ ≤ ‖∑ x : ZMod p, (G x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2 * ((p : ℝ) * (p : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 hp0.le) (sq_nonneg _)
      _ = _ := by ring
  exact le_of_mul_le_mul_left h6 hp0

/-- The `U^5` cube sum, written with iterated multiplicative derivatives, is at most `p` times the sum over three
shifts of one squared Fourier coefficient of the third derivative. New in this file. -/
theorem u5_parseval : ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ), (∀ x, |f x| ≤ 1) →
    let g1 : ZMod p → ZMod p → ℝ := fun h₁ x => f x * f (x + h₁)
    let g2 : ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
    let g3 : ZMod p → ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
    let g4 : ZMod p → ZMod p → ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ h₃ h₄ x => g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄)
    ∃ ξ : ZMod p → ZMod p → ZMod p → ZMod p,
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ h₅ : ZMod p, ∑ x : ZMod p,
        g4 h₁ h₂ h₃ h₄ x * g4 h₁ h₂ h₃ h₄ (x + h₅) ≤
      (p : ℝ) * ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        ‖∑ x : ZMod p, ((g3 h₁ h₂ h₃ x : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂ h₃).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
  intro p _ f hf g1 g2 g3 g4
  have hg1 : ∀ h₁ x, |g1 h₁ x| ≤ 1 := fun h₁ x => abs_mul_le_one' (hf x) (hf (x + h₁))
  have hg2 : ∀ h₁ h₂ x, |g2 h₁ h₂ x| ≤ 1 :=
    fun h₁ h₂ x => abs_mul_le_one' (hg1 h₁ x) (hg1 h₁ (x + h₂))
  have hg3 : ∀ h₁ h₂ h₃ x, |g3 h₁ h₂ h₃ x| ≤ 1 :=
    fun h₁ h₂ h₃ x => abs_mul_le_one' (hg2 h₁ h₂ x) (hg2 h₁ h₂ (x + h₃))
  choose ξ hξ using fun h₁ h₂ h₃ => u2_le (g3 h₁ h₂ h₃) (hg3 h₁ h₂ h₃)
  refine ⟨ξ, ?_⟩
  simp only [exp_eq_stdAddChar]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun h₁ _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun h₂ _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun h₃ _ => ?_)
  exact hξ h₁ h₂ h₃

end Char

end E142GowersSV

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R1_H1_R2_H3_R1_H1_R1.H2 :=
  E142GowersSV.u5_parseval
