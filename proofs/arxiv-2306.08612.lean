import OMAStatements.S_arxiv_2306_08612
import Mathlib

namespace OMA.S_arxiv_2306_08612

open Polynomial

private lemma coeff_shapeAt {K : Type} [Field K] (μ a b c d : K) :
    (shapeAt μ (C a * X + C b) (C c * X + C d)).coeff 2 = a ^ 2 - μ * c ^ 2 ∧
    (shapeAt μ (C a * X + C b) (C c * X + C d)).coeff 1 = 2 * (a * b - μ * c * d) ∧
    (shapeAt μ (C a * X + C b) (C c * X + C d)).coeff 0 = b ^ 2 - μ * d ^ 2 := by
  have hexp : shapeAt μ (C a * X + C b) (C c * X + C d) =
      C (a ^ 2 - μ * c ^ 2) * X ^ 2 + C (2 * (a * b - μ * c * d)) * X + C (b ^ 2 - μ * d ^ 2) := by
    unfold shapeAt
    simp only [map_sub, map_mul, map_pow, map_ofNat]
    ring
  rw [hexp]
  refine ⟨?_, ?_, ?_⟩
  · simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  · simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  · simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num

private lemma coeff_shape {K : Type} [Field K] (μ l : K) :
    (C l * shape μ).coeff 2 = l ∧
    (C l * shape μ).coeff 1 = 0 ∧
    (C l * shape μ).coeff 0 = -(l * μ) := by
  have hexp : C l * shape μ = C l * X ^ 2 + C (-(l * μ)) := by
    unfold shape
    simp only [map_neg, map_mul]
    ring
  rw [hexp]
  refine ⟨?_, ?_, ?_⟩
  · simp [coeff_X_pow]
  · simp [coeff_X_pow]
  · simp [coeff_X_pow]

private lemma positionAt_expand {K : Type} [Field K] (q : Standard K) (a c s : K) :
    positionAt q (C a * X + C (q.μ * c * s)) (C c * X + C (a * s)) =
      C (q.h * cubeFirst q.μ a c + q.k * cubeSecond q.μ a c) * X ^ 3 +
      C (3 * (s * (q.μ * q.h * cubeSecond q.μ a c + q.k * cubeFirst q.μ a c))) * X ^ 2 +
      C (3 * (q.μ * s ^ 2) * (q.h * cubeFirst q.μ a c + q.k * cubeSecond q.μ a c)) * X +
      C ((q.μ * s ^ 2) * (s * (q.μ * q.h * cubeSecond q.μ a c + q.k * cubeFirst q.μ a c))) := by
  unfold positionAt cubeFirst cubeSecond
  simp only [map_add, map_mul, map_pow, map_ofNat]
  ring

private lemma coeff_position_eq {K : Type} [Field K] (p : Standard K) (l : K) :
    (C l * position p).coeff 3 = l * p.h ∧
    (C l * position p).coeff 0 = l * (p.μ * p.k) := by
  have hexp : C l * position p =
      C (l * p.h) * X ^ 3 + C (l * (3 * p.k)) * X ^ 2 +
      C (l * (3 * p.μ * p.h)) * X + C (l * (p.μ * p.k)) := by
    unfold position
    simp only [map_mul]
    ring
  rw [hexp]
  constructor
  · simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  · simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num

private lemma solution_aux : type_of% @OMA.S_arxiv_2306_08612.main := by
  intro K _ h2 p q hp hq
  constructor
  · rintro ⟨a, b, c, d, l, hdet, hl, hshape, hpos⟩
    obtain ⟨hs2, hs1, hs0⟩ := coeff_shapeAt q.μ a b c d
    obtain ⟨ht2, ht1, ht0⟩ := coeff_shape p.μ l
    have h2eq : a ^ 2 - q.μ * c ^ 2 = l := by
      have := congrArg (fun f : K[X] => f.coeff 2) hshape
      rw [hs2, ht2] at this
      exact this
    have h1eq : a * b - q.μ * c * d = 0 := by
      have := congrArg (fun f : K[X] => f.coeff 1) hshape
      rw [hs1, ht1] at this
      exact (mul_eq_zero.mp this).resolve_left h2
    have h0eq : b ^ 2 - q.μ * d ^ 2 = -(l * p.μ) := by
      have := congrArg (fun f : K[X] => f.coeff 0) hshape
      rw [hs0, ht0] at this
      exact this
    obtain ⟨s, hΔ⟩ : ∃ s : K, a * d - b * c = l * s := ⟨(a * d - b * c) / l, by field_simp [hl]⟩
    have hμ : p.μ = q.μ * s ^ 2 := by
      have hbrah : (a ^ 2 - q.μ * c ^ 2) * (b ^ 2 - q.μ * d ^ 2) =
          (a * b - q.μ * c * d) ^ 2 - q.μ * (a * d - b * c) ^ 2 := by ring
      rw [h2eq, h0eq, h1eq, hΔ] at hbrah
      have hl2 : l ^ 2 ≠ 0 := pow_ne_zero 2 hl
      apply mul_left_cancel₀ hl2
      linear_combination -hbrah
    have hb : b = q.μ * c * s := by
      apply mul_left_cancel₀ hl
      linear_combination -b * h2eq + a * h1eq + q.μ * c * hΔ
    have hd : d = a * s := by
      apply mul_left_cancel₀ hl
      linear_combination -d * h2eq + c * h1eq + a * hΔ
    have hnorm : norm q.μ a c = l := h2eq
    rw [hb, hd, positionAt_expand q a c s] at hpos
    have hc3 := congrArg (fun f : K[X] => f.coeff 3) hpos
    have hc0 := congrArg (fun f : K[X] => f.coeff 0) hpos
    obtain ⟨hp3, hp0⟩ := coeff_position_eq p l
    rw [hp3] at hc3
    rw [hp0] at hc0
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc3 hc0
    norm_num at hc3 hc0
    refine ⟨s, a, c, hμ, by rw [hnorm]; exact hl, ?_, ?_⟩
    · rw [hnorm]
      exact hc3.symm
    · rw [hnorm]
      rw [← hμ] at hc0
      apply mul_left_cancel₀ hp.1
      linear_combination -hc0
  · rintro ⟨s, a, c, hμ, hnorm, hh, hk⟩
    set l : K := norm q.μ a c
    have hs : s ≠ 0 := by
      intro hs0
      rw [hs0] at hμ
      simp at hμ
      exact hp.1 hμ
    refine ⟨a, q.μ * c * s, c, a * s, l, ?_, hnorm, ?_, ?_⟩
    · have hdet : a * (a * s) - q.μ * c * s * c = l * s := by
        dsimp only [l, norm]
        ring
      rw [hdet]
      exact mul_ne_zero hnorm hs
    · unfold shapeAt shape
      rw [hμ]
      dsimp only [l, norm]
      simp only [map_sub, map_mul, map_pow]
      ring
    · rw [positionAt_expand q a c s]
      unfold position
      rw [← hμ, ← hh, ← hk]
      dsimp only [l]
      simp only [map_mul, map_ofNat]
      ring

end OMA.S_arxiv_2306_08612

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_08612.main :=
  OMA.S_arxiv_2306_08612.solution_aux
