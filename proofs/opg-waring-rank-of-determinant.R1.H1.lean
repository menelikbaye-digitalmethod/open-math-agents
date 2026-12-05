import OMAReductions.R_opg_waring_rank_of_determinant_R1
import Mathlib

/-! Proof of opg-waring-rank-of-determinant.R1.H1.
Constructs an explicit 18-cube Waring decomposition of the generic 3×3 determinant over `ℂ`
using a primitive cube root of unity `ω = (-1 + √3 i) / 2` (`ω^2 + ω + 1 = 0`): for each of the
6 permutations `σ ∈ S₃`, the three cubes `(a + ω^k b + ω^(2k) c)^3` sum to
`3(a^3 + b^3 + c^3) + 18 abc`; summing with signs `±1` for even/odd permutations cancels all
nine `x_{ij}^3` terms and leaves `18 · det₃`. Scaling by `18^(-1/3)` yields `HasPowerSum 18`. -/

open OMA.S_opg_waring_rank_of_determinant MvPolynomial

private noncomputable def ω : ℂ := (-1 + Complex.I * Real.sqrt 3) / 2

private lemma hω : ω ^ 2 + ω + 1 = 0 := by
  unfold ω
  have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have h : ((-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2) ^ 2 +
      (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2 + 1 =
      (1 / 4 : ℂ) * ((Complex.I ^ 2) * ((Real.sqrt 3 : ℂ) ^ 2) + 3) := by ring
  rw [h, hI, h3]
  norm_num

private lemma cube_triple (a b c : MvPolynomial Entry ℂ) :
    (a + b + c) ^ 3 + (a + C ω * b + C (ω ^ 2) * c) ^ 3 + (a + C (ω ^ 2) * b + C ω * c) ^ 3 =
      3 * (a ^ 3 + b ^ 3 + c ^ 3) + 18 * (a * b * c) := by
  have hw : (C ω : MvPolynomial Entry ℂ) ^ 2 + C ω + 1 = 0 := by
    rw [← map_one C, ← map_pow, ← map_add, ← map_add, hω, map_zero]
  have hw2 : (C ω : MvPolynomial Entry ℂ) ^ 2 = -C ω - 1 := by linear_combination hw
  rw [map_pow, hw2]
  have hlhs :
      (a + b + c) ^ 3 + (a + C ω * b + (-C ω - 1) * c) ^ 3 + (a + (-C ω - 1) * b + C ω * c) ^ 3 =
      3 * a ^ 3 + 3 * a ^ 2 * b * (1 + C ω + (-C ω - 1)) + 3 * a ^ 2 * c * (1 + (-C ω - 1) + C ω)
      + 3 * a * b ^ 2 * (1 + C ω ^ 2 + (-C ω - 1) ^ 2) + 3 * a * c ^ 2 * (1 + (-C ω - 1) ^ 2 + C ω ^ 2)
      + 6 * a * b * c * (1 + 2 * C ω * (-C ω - 1))
      + b ^ 3 * (1 + C ω ^ 3 + (-C ω - 1) ^ 3) + c ^ 3 * (1 + (-C ω - 1) ^ 3 + C ω ^ 3)
      + 3 * b ^ 2 * c * (1 + C ω ^ 2 * (-C ω - 1) + (-C ω - 1) ^ 2 * C ω)
      + 3 * b * c ^ 2 * (1 + C ω * (-C ω - 1) ^ 2 + (-C ω - 1) * C ω ^ 2) := by ring
  rw [hlhs]
  have h_s2 : 1 + C ω ^ 2 + (-C ω - 1) ^ 2 = (0 : MvPolynomial Entry ℂ) := by
    linear_combination 2 * hw
  have h_s2' : 1 + (-C ω - 1) ^ 2 + C ω ^ 2 = (0 : MvPolynomial Entry ℂ) := by
    linear_combination 2 * hw
  have h_prod : 1 + 2 * C ω * (-C ω - 1) = (3 : MvPolynomial Entry ℂ) := by
    linear_combination (-2) * hw
  have h_cube : 1 + C ω ^ 3 + (-C ω - 1) ^ 3 = (3 : MvPolynomial Entry ℂ) := by
    linear_combination (-3) * hw
  have h_cube' : 1 + (-C ω - 1) ^ 3 + C ω ^ 3 = (3 : MvPolynomial Entry ℂ) := by
    linear_combination (-3) * hw
  have h_mix : 1 + C ω ^ 2 * (-C ω - 1) + (-C ω - 1) ^ 2 * C ω = (0 : MvPolynomial Entry ℂ) := by
    linear_combination hw
  have h_mix' : 1 + C ω * (-C ω - 1) ^ 2 + (-C ω - 1) * C ω ^ 2 = (0 : MvPolynomial Entry ℂ) := by
    linear_combination hw
  rw [h_s2, h_s2', h_prod, h_cube, h_cube', h_mix, h_mix']
  ring

private noncomputable def scale : ℂ := ((18 : ℝ) ^ (-(1 / 3 : ℝ)) : ℝ)

private lemma scale_cube : scale ^ 3 = (18 : ℂ)⁻¹ := by
  unfold scale
  have hreal : ((18 : ℝ) ^ (-(1 / 3 : ℝ))) ^ (3 : ℕ) = (18 : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 18)]
    norm_num
  rw [← Complex.ofReal_pow, hreal]
  push_cast
  rfl

private noncomputable def tripleCoeff (i0 i1 i2 : Fin 3) (s c0 c1 c2 : ℂ) : Entry → ℂ :=
  fun e =>
    (if e = (0, i0) then scale * s * c0 else 0) +
    (if e = (1, i1) then scale * s * c1 else 0) +
    (if e = (2, i2) then scale * s * c2 else 0)

private lemma linearForm_tripleCoeff (i0 i1 i2 : Fin 3) (s c0 c1 c2 : ℂ) :
    linearForm (tripleCoeff i0 i1 i2 s c0 c1 c2) =
      C (scale * s) * (C c0 * X (0, i0) + C c1 * X (1, i1) + C c2 * X (2, i2)) := by
  unfold linearForm tripleCoeff
  simp only [map_add, add_mul, Finset.sum_add_distrib, apply_ite C, map_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, map_mul]
  ring

private noncomputable def waringCoeffs (k : Fin 18) : Entry → ℂ := match k.val with
  | 0  => tripleCoeff 0 1 2 1 1 1 1
  | 1  => tripleCoeff 0 1 2 1 1 ω (ω ^ 2)
  | 2  => tripleCoeff 0 1 2 1 1 (ω ^ 2) ω
  | 3  => tripleCoeff 1 2 0 1 1 1 1
  | 4  => tripleCoeff 1 2 0 1 1 ω (ω ^ 2)
  | 5  => tripleCoeff 1 2 0 1 1 (ω ^ 2) ω
  | 6  => tripleCoeff 2 0 1 1 1 1 1
  | 7  => tripleCoeff 2 0 1 1 1 ω (ω ^ 2)
  | 8  => tripleCoeff 2 0 1 1 1 (ω ^ 2) ω
  | 9  => tripleCoeff 0 2 1 (-1) 1 1 1
  | 10 => tripleCoeff 0 2 1 (-1) 1 ω (ω ^ 2)
  | 11 => tripleCoeff 0 2 1 (-1) 1 (ω ^ 2) ω
  | 12 => tripleCoeff 1 0 2 (-1) 1 1 1
  | 13 => tripleCoeff 1 0 2 (-1) 1 ω (ω ^ 2)
  | 14 => tripleCoeff 1 0 2 (-1) 1 (ω ^ 2) ω
  | 15 => tripleCoeff 2 1 0 (-1) 1 1 1
  | 16 => tripleCoeff 2 1 0 (-1) 1 ω (ω ^ 2)
  | _  => tripleCoeff 2 1 0 (-1) 1 (ω ^ 2) ω

private lemma group_sum (i0 i1 i2 : Fin 3) (s : ℂ) :
    linearForm (tripleCoeff i0 i1 i2 s 1 1 1) ^ 3 +
    linearForm (tripleCoeff i0 i1 i2 s 1 ω (ω ^ 2)) ^ 3 +
    linearForm (tripleCoeff i0 i1 i2 s 1 (ω ^ 2) ω) ^ 3 =
      C ((scale * s) ^ 3) * (3 * (X (0, i0) ^ 3 + X (1, i1) ^ 3 + X (2, i2) ^ 3) +
        18 * (X (0, i0) * X (1, i1) * X (2, i2))) := by
  rw [linearForm_tripleCoeff, linearForm_tripleCoeff, linearForm_tripleCoeff]
  simp only [map_one, one_mul, mul_pow, ← map_pow]
  rw [← mul_add, ← mul_add, cube_triple]

theorem OMA.solution : OMA.R_opg_waring_rank_of_determinant_R1.H1 := by
  refine ⟨waringCoeffs, ?_⟩
  have hsum : (∑ k : Fin 18, linearForm (waringCoeffs k) ^ 3) =
      (linearForm (tripleCoeff 0 1 2 1 1 1 1) ^ 3 +
       linearForm (tripleCoeff 0 1 2 1 1 ω (ω ^ 2)) ^ 3 +
       linearForm (tripleCoeff 0 1 2 1 1 (ω ^ 2) ω) ^ 3) +
      (linearForm (tripleCoeff 1 2 0 1 1 1 1) ^ 3 +
       linearForm (tripleCoeff 1 2 0 1 1 ω (ω ^ 2)) ^ 3 +
       linearForm (tripleCoeff 1 2 0 1 1 (ω ^ 2) ω) ^ 3) +
      (linearForm (tripleCoeff 2 0 1 1 1 1 1) ^ 3 +
       linearForm (tripleCoeff 2 0 1 1 1 ω (ω ^ 2)) ^ 3 +
       linearForm (tripleCoeff 2 0 1 1 1 (ω ^ 2) ω) ^ 3) +
      (linearForm (tripleCoeff 0 2 1 (-1) 1 1 1) ^ 3 +
       linearForm (tripleCoeff 0 2 1 (-1) 1 ω (ω ^ 2)) ^ 3 +
       linearForm (tripleCoeff 0 2 1 (-1) 1 (ω ^ 2) ω) ^ 3) +
      (linearForm (tripleCoeff 1 0 2 (-1) 1 1 1) ^ 3 +
       linearForm (tripleCoeff 1 0 2 (-1) 1 ω (ω ^ 2)) ^ 3 +
       linearForm (tripleCoeff 1 0 2 (-1) 1 (ω ^ 2) ω) ^ 3) +
      (linearForm (tripleCoeff 2 1 0 (-1) 1 1 1) ^ 3 +
       linearForm (tripleCoeff 2 1 0 (-1) 1 ω (ω ^ 2)) ^ 3 +
       linearForm (tripleCoeff 2 1 0 (-1) 1 (ω ^ 2) ω) ^ 3) := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
        Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
        Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
        Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
        Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
        Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_one]
    simp only [waringCoeffs, Fin.val_castSucc, Fin.val_last, Fin.val_zero]
    ring
  rw [hsum, group_sum, group_sum, group_sum, group_sum, group_sum, group_sum]
  have hs1 : (scale * 1) ^ 3 = (18 : ℂ)⁻¹ := by rw [mul_one, scale_cube]
  have hsm1 : (scale * (-1)) ^ 3 = -((18 : ℂ)⁻¹) := by
    rw [mul_neg_one, neg_pow, show (-1 : ℂ) ^ 3 = -1 by norm_num, scale_cube]
    ring
  rw [hs1, hsm1]
  have hdet : genericDeterminant =
      X ((0 : Fin 3), 0) * X (1, 1) * X (2, 2) + X (0, 1) * X (1, 2) * X (2, 0) +
      X (0, 2) * X (1, 0) * X (2, 1) - X (0, 0) * X (1, 2) * X (2, 1) -
      X (0, 1) * X (1, 0) * X (2, 2) - X (0, 2) * X (1, 1) * X (2, 0) := by
    change Matrix.det (Matrix.of fun i j : Fin 3 => (X (i, j) : MvPolynomial Entry ℂ)) = _
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply]
    ring
  rw [hdet]
  have h18 : C ((18 : ℂ)⁻¹) * (18 : MvPolynomial Entry ℂ) = 1 := by
    rw [show (18 : MvPolynomial Entry ℂ) = C (18 : ℂ) by rw [map_ofNat], ← map_mul,
        inv_mul_cancel₀ (by norm_num : (18 : ℂ) ≠ 0), map_one]
  rw [map_neg]
  linear_combination
    -(X ((0 : Fin 3), 0) * X (1, 1) * X (2, 2) + X (0, 1) * X (1, 2) * X (2, 0) +
      X (0, 2) * X (1, 0) * X (2, 1) - X (0, 0) * X (1, 2) * X (2, 1) -
      X (0, 1) * X (1, 0) * X (2, 2) - X (0, 2) * X (1, 1) * X (2, 0)) * h18
