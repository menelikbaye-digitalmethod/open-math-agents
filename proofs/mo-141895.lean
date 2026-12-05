import OMAStatements.S_mo_141895
import Mathlib

namespace OMA.P_mo_141895

open Polynomial OMA.S_mo_141895

private noncomputable def fiveTerm (d₀ d₃ d₆ d₉ d₁₂ : ℚ) : ℚ[X] :=
  C (1 / 4) * (C d₁₂ * X ^ 12 + C d₉ * X ^ 9 + C d₆ * X ^ 6 + C d₃ * X ^ 3 + C d₀)

private theorem leading (d₀ d₃ d₆ d₉ d₁₂ : ℚ) :
    (fiveTerm d₀ d₃ d₆ d₉ d₁₂).coeff 12 = (1 / 4) * d₁₂ := by
  norm_num [fiveTerm, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]

private theorem constant (d₀ d₃ d₆ d₉ d₁₂ : ℚ) :
    (fiveTerm d₀ d₃ d₆ d₉ d₁₂).coeff 0 = (1 / 4) * d₀ := by
  norm_num [fiveTerm, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]

private theorem degree (d₀ d₃ d₆ d₉ d₁₂ : ℚ) (h : d₁₂ ≠ 0) :
    (fiveTerm d₀ d₃ d₆ d₉ d₁₂).natDegree = 12 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    have h₀ : n ≠ 0 := by omega
    have h₃ : n ≠ 3 := by omega
    have h₆ : n ≠ 6 := by omega
    have h₉ : n ≠ 9 := by omega
    have h₁₂ : n ≠ 12 := by omega
    simp [fiveTerm, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, h₀, h₃, h₆, h₉, h₁₂]
  · rw [leading]
    exact mul_ne_zero (by norm_num) h

/-- Reciprocal coefficients come in two pairs, with the middle coefficient free. -/
private theorem reciprocal (m d₀ d₃ d₆ d₉ d₁₂ : ℚ) (hm : m ≠ 0)
    (h₀ : d₀ = d₁₂ * m ^ 6) (h₃ : d₃ = d₉ * m ^ 3)
    (t : ℚ) (ht : t ≠ 0) :
    (fiveTerm d₀ d₃ d₆ d₉ d₁₂).eval t =
      (fiveTerm d₀ d₃ d₆ d₉ d₁₂).eval (m / t) * t ^ 12 / m ^ 6 := by
  subst d₀
  subst d₃
  simp only [fiveTerm, eval_mul, eval_add, eval_pow, eval_C, eval_X]
  field_simp [hm, ht]
  ring

private theorem kihara_expansion :
    kihara = fiveTerm 31812289600 (-7537564944) 905714433 (-74167002) 3080025 := by
  simp [kihara, curveCoefficient, coefficient, fiveTerm, map_neg, C_ofNat]
  ring

private theorem newExample_of_expansion (m : ℚ) (hm : m ≠ 0) (a b c : ℚ[X])
    (d₀ d₃ d₆ d₉ d₁₂ : ℚ) (he : curveCoefficient a b c = fiveTerm d₀ d₃ d₆ d₉ d₁₂)
    (h₁₂ : d₁₂ ≠ 0) (hNew : d₁₂ ≠ 3080025)
    (h₀ : d₀ = d₁₂ * m ^ 6) (h₃ : d₃ = d₉ * m ^ 3) :
    IsNewExample m a b c := by
  unfold IsNewExample
  dsimp only
  rw [he]
  refine ⟨degree _ _ _ _ _ h₁₂, ?_, ?_, reciprocal _ _ _ _ _ _ hm h₀ h₃⟩
  · rw [constant, h₀]
    exact mul_ne_zero (by norm_num) (mul_ne_zero h₁₂ (pow_ne_zero _ hm))
  · intro eq
    rw [kihara_expansion] at eq
    have hc := congrArg (fun p : ℚ[X] => p.coeff 12) eq
    change (fiveTerm d₀ d₃ d₆ d₉ d₁₂).coeff 12 =
      (fiveTerm 31812289600 (-7537564944) 905714433 (-74167002) 3080025).coeff 12 at hc
    rw [leading, leading] at hc
    exact hNew (mul_left_cancel₀ (by norm_num) hc)

private theorem quadratic_example (m : ℚ) (hm : m ≠ 0) :
    IsNewExample m (X ^ 2) (C m) X := by
  refine newExample_of_expansion m hm _ _ _ (m ^ 6) (-2 * m ^ 3)
    (1 - 2 * m ^ 3) (-2) 1 ?_ (by norm_num) (by norm_num)
    (by simp) rfl
  simp [curveCoefficient, coefficient, fiveTerm, map_pow, map_mul, map_sub, map_neg, C_ofNat]
  ring

private theorem second_example :
    IsNewExample 1 (9 * X ^ 3 - 9) (9 * X ^ 3 + 5) 14 := by
  refine newExample_of_expansion 1 (by norm_num) _ _ _
    11573604 (-18289152) 13431096 (-18289152) 11573604 ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp [curveCoefficient, coefficient, fiveTerm, map_neg, C_ofNat]
  ring

private theorem eval_curveCoefficient (a b c : ℚ[X]) (t : ℚ) :
    (curveCoefficient a b c).eval t =
      coefficient (1 / 4 : ℚ) (a.eval t) (b.eval t) (c.eval t) := by
  simp [curveCoefficient, coefficient]

private theorem transformed_coefficient (m : ℚ) (hm : m ≠ 0) (a b c : ℚ[X])
    (h : IsNewExample m a b c) (t : ℚ) (ht : t ≠ 0) :
    (curveCoefficient a b c).eval t =
      coefficient (1 / 4 : ℚ)
        (a.eval (m / t) * (t ^ 2 / m))
        (b.eval (m / t) * (t ^ 2 / m))
        (c.eval (m / t) * (t ^ 2 / m)) := by
  rw [h.2.2.2 t ht, eval_curveCoefficient]
  unfold coefficient
  field_simp [hm]

private theorem point_ab (a b c : ℚ) :
    ((a ^ 3 + b ^ 3 - c ^ 3) / 2) ^ 2 =
      (a * b) ^ 3 + coefficient (1 / 4 : ℚ) a b c := by
  unfold coefficient
  ring

private theorem point_bc (a b c : ℚ) :
    ((b ^ 3 + c ^ 3 - a ^ 3) / 2) ^ 2 =
      (b * c) ^ 3 + coefficient (1 / 4 : ℚ) a b c := by
  unfold coefficient
  ring

private theorem point_ca (a b c : ℚ) :
    ((c ^ 3 + a ^ 3 - b ^ 3) / 2) ^ 2 =
      (c * a) ^ 3 + coefficient (1 / 4 : ℚ) a b c := by
  unfold coefficient
  ring

private theorem all_points (m : ℚ) (hm : m ≠ 0) (a b c : ℚ[X])
    (h : IsNewExample m a b c) (t : ℚ) (ht : t ≠ 0) (i : Fin 6) :
    ∃ y : ℚ, y ^ 2 = xCoordinates m a b c t i ^ 3 + (curveCoefficient a b c).eval t := by
  fin_cases i
  · rw [eval_curveCoefficient]
    exact ⟨_, point_ab _ _ _⟩
  · rw [eval_curveCoefficient]
    exact ⟨_, point_bc _ _ _⟩
  · rw [eval_curveCoefficient]
    exact ⟨_, point_ca _ _ _⟩
  · rw [transformed_coefficient m hm a b c h t ht]
    exact ⟨_, point_ab _ _ _⟩
  · rw [transformed_coefficient m hm a b c h t ht]
    exact ⟨_, point_bc _ _ _⟩
  · rw [transformed_coefficient m hm a b c h t ht]
    exact ⟨_, point_ca _ _ _⟩

end OMA.P_mo_141895

open Polynomial OMA.S_mo_141895 OMA.P_mo_141895 in
theorem OMA.solution : type_of% @OMA.S_mo_141895.main := by
  constructor
  · intro m hm
    exact ⟨X ^ 2, C m, X, quadratic_example m hm⟩
  · refine ⟨1, by norm_num, by norm_num, 9 * X ^ 3 - 9, 9 * X ^ 3 + 5, 14,
      second_example, all_points 1 (by norm_num) _ _ _ second_example, 2,
      by norm_num, ?_, ?_⟩
    · norm_num [eval_curveCoefficient, coefficient]
    · have coordinates :
          xCoordinates 1 (9 * X ^ 3 - 9) (9 * X ^ 3 + 5) 14 2 =
            ![4851, 1078, 882, -3087 / 4, 1372, -1764] := by
        funext i
        fin_cases i <;> norm_num [xCoordinates]
      rw [coordinates]
      intro i j hij
      fin_cases i <;> fin_cases j <;> (norm_num at hij <;> rfl)
