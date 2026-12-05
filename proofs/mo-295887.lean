import OMAStatements.S_mo_295887
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open scoped Matrix NNReal
open Matrix Polynomial
open OMA.S_mo_295887

namespace OMA.S_mo_295887

private instance primeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

private abbrev K := ℚ_[3]

private lemma small_root : ∃ z : K, ‖z‖ < 1 ∧ 3 * z ^ 2 - z + 3 = 0 := by
  let F : Polynomial ℤ_[3] := C 3 * X ^ 2 - X + C 3
  have he : F.aeval (0 : ℤ_[3]) = 3 := by simp [F]
  have hd : F.derivative.aeval (0 : ℤ_[3]) = -1 := by
    simp [F, derivative_sub, derivative_add, derivative_mul]
  have hn : ‖(3 : ℤ_[3])‖ = (3 : ℝ)⁻¹ := PadicInt.norm_p (p := 3)
  have hh : ‖F.aeval (0 : ℤ_[3])‖ < ‖F.derivative.aeval (0 : ℤ_[3])‖ ^ 2 := by
    rw [he, hd, hn]
    norm_num
  obtain ⟨z, hz, hnz, _, _⟩ := hensels_lemma hh
  refine ⟨(z : K), ?_, ?_⟩
  · rw [hd, norm_neg, norm_one, sub_zero] at hnz
    exact hnz
  · have h : 3 * z ^ 2 - z + 3 = 0 := by simpa [F] using hz
    have hc := congrArg (PadicInt.Coe.ringHom (p := 3)) h
    have hcast : PadicInt.Coe.ringHom (p := 3) z = (z : K) := rfl
    simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, hcast] using hc

private lemma root_not_rational {z : K} (hz : 3 * z ^ 2 - z + 3 = 0) (q : ℚ) :
    (q : K) ≠ z := by
  intro h
  rw [← h] at hz
  have hq : 3 * q ^ 2 - q + 3 = 0 := by exact_mod_cast hz
  nlinarith [sq_nonneg (6 * q - 1)]

private lemma norm_component {n p : ℕ} [Fact p.Prime]
    (C : Matrix (Fin n) (Fin n) ℚ_[p]) (w : Fin n → ℝ) (v : Fin n → ℚ_[p]) (i : Fin n) :
    (Real.exp (w i)).toNNReal * ‖(C *ᵥ v) i‖₊ ≤ apartmentNorm C w v := by
  unfold apartmentNorm
  exact Finset.le_sup (f := fun j => (Real.exp (w j)).toNNReal * ‖(C *ᵥ v) j‖₊)
    (Finset.mem_univ i)

private lemma norm_single {n p : ℕ} [Fact p.Prime]
    (C : Matrix (Fin n) (Fin n) ℚ_[p]) (w : Fin n → ℝ) (v : Fin n → ℚ_[p]) (i : Fin n)
    (hv : C *ᵥ v = Pi.single i 1) :
    apartmentNorm C w v = (Real.exp (w i)).toNNReal := by
  apply le_antisymm
  · unfold apartmentNorm
    apply Finset.sup_le
    intro j _
    by_cases h : j = i
    · subst j
      simp [hv]
    · simp [hv, Pi.single_eq_of_ne h]
  · simpa [hv] using norm_component C w v i

private lemma two_weights (C : Matrix (Fin 2) (Fin 2) K) (v : Fin 2 → K) (t : ℝ) :
    apartmentNorm C (0 + t • (![1, 0] : Fin 2 → ℝ)) v =
      max ((Real.exp t).toNNReal * ‖(C *ᵥ v) 0‖₊) ‖(C *ᵥ v) 1‖₊ := by
  classical
  have h : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  simp only [apartmentNorm, h, Finset.sup_insert, Finset.sup_singleton]
  change max ((Real.exp ((0 + t • (![1, 0] : Fin 2 → ℝ)) 0)).toNNReal * ‖(C *ᵥ v) 0‖₊)
    ((Real.exp ((0 + t • (![1, 0] : Fin 2 → ℝ)) 1)).toNNReal * ‖(C *ᵥ v) 1‖₊) = _
  simp [smul_eq_mul]

private def rationalMatrix : Matrix.SpecialLinearGroup (Fin 2) ℚ :=
  ⟨!![1 / 3, -1; 1, 0], by norm_num [Matrix.det_fin_two]⟩

private lemma companion_coordinates {z r : K} (hs : r + z = 1 / 3) (hp : r * z = 1)
    (v : Fin 2 → K) :
    (!![1, -z; 1, -r] : Matrix (Fin 2) (Fin 2) K) *ᵥ
        (padicMatrix rationalMatrix *ᵥ v) =
      ![r * ((!![1, -z; 1, -r] : Matrix (Fin 2) (Fin 2) K) *ᵥ v) 0,
        z * ((!![1, -z; 1, -r] : Matrix (Fin 2) (Fin 2) K) *ᵥ v) 1] := by
  have hm : padicMatrix (p := 3) rationalMatrix = !![1 / 3, -1; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [padicMatrix, rationalMatrix]
  funext i
  fin_cases i <;>
    simp [hm, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    linear_combination -(v 0) * hs + (v 1) * hp

private lemma rational_inverse (g : Matrix.SpecialLinearGroup (Fin 2) ℚ) :
    padicMatrix (p := 3) g * padicMatrix g⁻¹ = 1 := by
  let f := Matrix.SpecialLinearGroup.map (n := Fin 2) (Rat.castHom K)
  change (↑(f g) : Matrix (Fin 2) (Fin 2) K) * (↑(f g⁻¹) : Matrix (Fin 2) (Fin 2) K) = 1
  rw [← Matrix.SpecialLinearGroup.coe_mul, ← map_mul, mul_inv_cancel, map_one,
    Matrix.SpecialLinearGroup.coe_one]

private lemma rational_inverse_left (g : Matrix.SpecialLinearGroup (Fin 2) ℚ) :
    padicMatrix (p := 3) g⁻¹ * padicMatrix g = 1 := by
  simpa only [inv_inv] using rational_inverse g⁻¹

private lemma scale_realizable (a : ℝ≥0) (ha : 0 < a) :
    (Real.exp (Real.log (a : ℝ))).toNNReal = a := by
  rw [Real.exp_log (by exact_mod_cast ha), Real.toNNReal_coe]

end OMA.S_mo_295887

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_295887.main) := by
  intro h
  obtain ⟨z, hz_small, hz_eq⟩ := small_root
  let r : K := 1 / 3 - z
  have hs : r + z = 1 / 3 := sub_add_cancel _ _
  have hp : r * z = 1 := by
    dsimp [r]
    linear_combination - (1 / 3 : K) * hz_eq
  have hz : z ≠ 0 := by
    intro hz
    simp [hz] at hp
  have hr : r ≠ 0 := by
    intro hr
    simp [hr] at hp
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr
  have hr_large : 1 < ‖r‖ := by
    have hn : ‖r‖ * ‖z‖ = 1 := by simpa [norm_mul] using congrArg norm hp
    nlinarith
  have hzr : z ≠ r := by
    intro he
    rw [he] at hz_small
    exact (not_lt_of_ge hr_large.le) hz_small
  let C : Matrix (Fin 2) (Fin 2) K := !![1, -z; 1, -r]
  have hC : C.det ≠ 0 := by
    simpa [C, Matrix.det_fin_two, sub_neg_eq_add, neg_add_eq_sub] using sub_ne_zero.mpr hzr
  let G := Matrix.GeneralLinearGroup.mkOfDetNeZero C hC
  let s := Real.log ‖z‖ - Real.log ‖r‖
  have hs_ne : s ≠ 0 := sub_ne_zero.mpr (ne_of_lt (Real.log_lt_log hz_pos (hz_small.trans hr_large)))
  have hshift (t : ℝ) :
      (Real.exp (t + s)).toNNReal * ‖r‖₊ = ‖z‖₊ * (Real.exp t).toNNReal := by
    apply NNReal.eq
    push_cast
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le, Real.coe_toNNReal _ (Real.exp_pos _).le]
    rw [Real.exp_add, Real.exp_sub, Real.exp_log hz_pos, Real.exp_log hr_pos]
    field_simp
  obtain ⟨g, hg⟩ := h 2 3 (by decide) rationalMatrix G 0 ![1, 0] s
    ⟨0, 1, by norm_num⟩ hs_ne (by
      intro t
      refine ⟨‖z‖₊, nnnorm_pos.mpr hz, fun v => ?_⟩
      change apartmentNorm C (0 + (t + s) • (![1, 0] : Fin 2 → ℝ))
          (padicMatrix rationalMatrix *ᵥ v) =
        ‖z‖₊ * apartmentNorm C (0 + t • (![1, 0] : Fin 2 → ℝ)) v
      rw [two_weights, two_weights, show C *ᵥ (padicMatrix rationalMatrix *ᵥ v) = _ from
        companion_coordinates hs hp v]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, nnnorm_mul, ← mul_assoc, hshift, mul_max, C])
  let v : Fin 2 → K := ![z, 1]
  have hv_ne : v ≠ 0 := by
    intro he
    have he1 := congrFun he 1
    norm_num [v] at he1
  have hv0 : (C *ᵥ v) 0 = 0 := by
    simp [C, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hv_img : padicMatrix g *ᵥ v ≠ 0 := by
    intro he
    apply hv_ne
    have hpull := congrArg (fun w => padicMatrix g⁻¹ *ᵥ w) he
    simpa [Matrix.mulVec_mulVec, rational_inverse_left] using hpull
  obtain ⟨i, hi⟩ : ∃ i, (padicMatrix g *ᵥ v) i ≠ 0 := by
    by_contra! hc
    exact hv_img (funext hc)
  let u : Fin 2 → ℚ := (↑(g⁻¹) : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ Pi.single i 1
  let w : Fin 2 → K := fun j => (u j : K)
  have hw : w = padicMatrix g⁻¹ *ᵥ Pi.single i 1 := by
    funext j
    have hs : (Rat.castHom K) ∘ (Pi.single i 1 : Fin 2 → ℚ) = Pi.single i 1 := by
      funext k
      by_cases hk : k = i
      · subst k
        simp
      · simp [hk, Pi.single_eq_of_ne]
    have hcast := RingHom.map_mulVec (Rat.castHom K)
      (↑(g⁻¹) : Matrix (Fin 2) (Fin 2) ℚ) (Pi.single i 1) j
    rw [hs] at hcast
    exact hcast
  have hw_img : padicMatrix g *ᵥ w = Pi.single i 1 := by
    rw [hw, Matrix.mulVec_mulVec, rational_inverse, Matrix.one_mulVec]
  have hw_ne : w ≠ 0 := by
    intro he
    rw [he, Matrix.mulVec_zero] at hw_img
    have hi' := congrFun hw_img i
    simp at hi'
  have hw0 : (C *ᵥ w) 0 ≠ 0 := by
    intro he
    have hcoord : w 0 - z * w 1 = 0 := by
      simpa [C, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg] using he
    by_cases hw1 : w 1 = 0
    · apply hw_ne
      have hw00 : w 0 = 0 := by simpa [hw1] using hcoord
      funext j
      fin_cases j <;> assumption
    · apply root_not_rational hz_eq (u 0 / u 1)
      push_cast
      change w 0 / w 1 = z
      exact (div_eq_iff hw1).mpr (sub_eq_zero.mp hcoord)
  let B : ℝ≥0 := ‖(C *ᵥ v) 1‖₊
  let γ : ℝ≥0 := ‖(padicMatrix g *ᵥ v) i‖₊
  let δ : ℝ≥0 := ‖(C *ᵥ w) 0‖₊
  have hγ : 0 < γ := nnnorm_pos.mpr hi
  have hδ : 0 < δ := nnnorm_pos.mpr hw0
  let a := (B + 1) / (γ * δ)
  have ha : 0 < a := div_pos (by positivity) (mul_pos hγ hδ)
  let t := Real.log (a : ℝ)
  obtain ⟨weights, k, _, hk⟩ := hg t
  change ∀ x, apartmentNorm C (0 + t • (![1, 0] : Fin 2 → ℝ)) x =
    k * apartmentNorm (padicMatrix g) weights x at hk
  have hB : apartmentNorm C (0 + t • (![1, 0] : Fin 2 → ℝ)) v = B := by
    rw [two_weights, hv0]
    simp [B]
  -- Every split norm bounds this coordinate contribution.
  have htest : γ * apartmentNorm C (0 + t • (![1, 0] : Fin 2 → ℝ)) w ≤ B := by
    rw [← hB, hk w, hk v, norm_single _ _ _ _ hw_img]
    calc
      γ * (k * (Real.exp (weights i)).toNNReal) =
          k * ((Real.exp (weights i)).toNNReal * γ) := by ac_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left (norm_component (padicMatrix g) weights v i) zero_le
  -- The first weight on the axis violates the bound at the chosen parameter.
  have hgrow : a * δ ≤ apartmentNorm C (0 + t • (![1, 0] : Fin 2 → ℝ)) w := by
    rw [two_weights, scale_realizable a ha]
    exact le_max_left _ _
  have hbig : γ * (a * δ) = B + 1 := by
    calc
      γ * (a * δ) = a * (γ * δ) := by ac_rfl
      _ = B + 1 := div_mul_cancel₀ _ (ne_of_gt (mul_pos hγ hδ))
  have hbad : B + 1 ≤ B := hbig ▸ (mul_le_mul_of_nonneg_left hgrow zero_le).trans htest
  exact (not_le_of_gt (lt_add_of_pos_right B zero_lt_one)) hbad
