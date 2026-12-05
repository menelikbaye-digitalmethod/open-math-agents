import OMAStatements.S_mo_440182
import Mathlib

namespace MO440182

open OMA.S_mo_440182
open scoped BigOperators Matrix
open Complex.HadamardThreeLines

private def realPair {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * A i j * y j

private def energy {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i, (x i)^2

private noncomputable def scaled {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u : (Fin n ⊕ Fin n) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => A i j * Real.exp (-(u (.inl i) + u (.inr j))/2)

private theorem quad {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (d : (Fin n ⊕ Fin n) → ℝ) (v : (Fin n ⊕ Fin n) → ℝ) :
    star v ⬝ᵥ ((block A + Matrix.diagonal d) *ᵥ v) =
      (∑ i, d (.inl i) * (v (.inl i))^2) +
      (∑ j, d (.inr j) * (v (.inr j))^2) +
      2 * realPair A (v ∘ Sum.inl) (v ∘ Sum.inr) := by
  rw [Matrix.add_mulVec, dotProduct_add]
  have hvec : Matrix.diagonal d *ᵥ v = d * v := by
    ext i
    exact Matrix.mulVec_diagonal d v i
  rw [hvec]
  have hdiag : star v ⬝ᵥ (d * v) =
      (∑ i, d (.inl i) * (v (.inl i))^2) + (∑ j, d (.inr j) * (v (.inr j))^2) := by
    simp only [dotProduct, Pi.star_apply, star_trivial, Pi.mul_apply, Fintype.sum_sum_type]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
  rw [hdiag, add_comm (star v ⬝ᵥ (block A *ᵥ v))]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Fintype.sum_sum_type,
    block, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
    add_zero, Matrix.transpose_apply, realPair, Function.comp_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j i => v (.inr j) * (A i j * v (.inl i)))]
  simp_rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem hermitian {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (d : (Fin n ⊕ Fin n) → ℝ) :
    (block A + Matrix.diagonal d).IsHermitian := by
  ext i j
  cases i <;> cases j <;> simp [Matrix.conjTranspose_apply, block, Matrix.diagonal_apply, eq_comm] <;>
    split <;> simp_all

private theorem exp_scale_energy (c x : ℝ) :
    Real.exp c * (Real.exp (-c/2) * x)^2 = x^2 := by
  rw [mul_pow, ← mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
  norm_num only [Nat.cast_ofNat]
  have : c + (2 : ℝ) * (-c/2) = 0 := by ring
  rw [this, Real.exp_zero, one_mul]

private theorem realPair_scaled {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u : (Fin n ⊕ Fin n) → ℝ) (x y : Fin n → ℝ) :
    realPair (scaled A u) x y =
      realPair A (fun i => Real.exp (-u (.inl i)/2) * x i)
        (fun j => Real.exp (-u (.inr j)/2) * y j) := by
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [scaled]
  rw [show -(u (.inl i) + u (.inr j))/2 = -u (.inl i)/2 + -u (.inr j)/2 by ring,
    Real.exp_add]
  ring

private theorem feasible_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u : (Fin n ⊕ Fin n) → ℝ) :
    u ∈ logFeasible A ↔
      ∀ x y : Fin n → ℝ, 2 * |realPair (scaled A u) x y| ≤ energy x + energy y := by
  change (block A + Matrix.diagonal (fun i => Real.exp (u i))).PosSemidef ↔ _
  have hx (x y : Fin n → ℝ) :
      0 ≤ energy x + energy y + 2 * realPair (scaled A u) x y ↔
      0 ≤ star (fun i => Real.exp (-u i/2) * Sum.elim x y i) ⬝ᵥ
        ((block A + Matrix.diagonal (fun i => Real.exp (u i))) *ᵥ
          (fun i => Real.exp (-u i/2) * Sum.elim x y i)) := by
    rw [quad, realPair_scaled]
    simp only [Sum.elim_inl, Sum.elim_inr, exp_scale_energy, energy]
    rfl
  constructor
  · intro h x y
    have hp := (hx x y).2 (h.dotProduct_mulVec_nonneg _)
    have hm := (hx x (-y)).2 (h.dotProduct_mulVec_nonneg _)
    have hey : energy (-y) = energy y := by
      simp [energy]
    have hneg : realPair (scaled A u) x (-y) = -realPair (scaled A u) x y := by
      simp [realPair, mul_neg, Finset.sum_neg_distrib]
    rw [hey, hneg] at hm
    rcases le_total 0 (realPair (scaled A u) x y) with hp' | hm'
    · rw [abs_of_nonneg hp']; linarith
    · rw [abs_of_nonpos hm']; linarith
  · intro h
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hermitian A _) fun v => ?_
    let x : Fin n → ℝ := fun i => Real.exp (u (.inl i)/2) * v (.inl i)
    let y : Fin n → ℝ := fun j => Real.exp (u (.inr j)/2) * v (.inr j)
    have hv : (fun i => Real.exp (-u i/2) * Sum.elim x y i) = v := by
      funext i
      cases i <;> simp only [x, y, Sum.elim_inl, Sum.elim_inr] <;>
        rw [← mul_assoc, ← Real.exp_add] <;>
        rw [show -(_ : ℝ)/2 + _/2 = 0 by ring, Real.exp_zero, one_mul]
    rw [← hv]
    apply (hx x y).1
    have hb := h x y
    linarith [neg_abs_le (realPair (scaled A u) x y)]

private def complexPair {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x y : Fin n → ℂ) : ℂ := ∑ i, ∑ j, x i * (A i j : ℂ) * y j

private noncomputable def complexEnergy {n : ℕ} (x : Fin n → ℂ) : ℝ := ∑ i, ‖x i‖^2

private theorem energy_re_im {n : ℕ} (x : Fin n → ℂ) :
    complexEnergy x = energy (fun i => (x i).re) + energy (fun i => (x i).im) := by
  unfold complexEnergy energy
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private theorem complexPair_re {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x y : Fin n → ℂ) :
    (complexPair A x y).re =
      realPair A (fun i => (x i).re) (fun j => (y j).re) -
      realPair A (fun i => (x i).im) (fun j => (y j).im) := by
  unfold complexPair realPair
  simp_rw [Complex.re_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp [Complex.mul_re, Complex.mul_im]

private theorem complex_bound {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ x y : Fin n → ℝ, 2 * |realPair B x y| ≤ energy x + energy y)
    (x y : Fin n → ℂ) :
    ‖complexPair B x y‖ ≤ (complexEnergy x + complexEnergy y)/2 := by
  obtain ⟨c, hc, hphase⟩ := Complex.exists_norm_mul_eq_self (complexPair B x y)
  let x' : Fin n → ℂ := fun i => star c * x i
  have he : complexPair B x' y = (‖complexPair B x y‖ : ℂ) := by
    calc
      _ = star c * complexPair B x y := by
        unfold complexPair
        simp only [x', mul_assoc, Finset.mul_sum]
      _ = _ := by
        rw [← hphase, ← mul_assoc]
        rw [Complex.star_def, Complex.conj_mul', hc]
        norm_num <;> simp [hc]
  have hx : complexEnergy x' = complexEnergy x := by
    unfold complexEnergy
    simp [x', hc]
  have hr := congrArg Complex.re he
  rw [complexPair_re, Complex.ofReal_re] at hr
  rw [← hx, energy_re_im, energy_re_im]
  have hR := h (fun i => (x' i).re) (fun j => (y j).re)
  have hI := h (fun i => (x' i).im) (fun j => (y j).im)
  linarith [le_abs_self (realPair B (fun i => (x' i).re) (fun j => (y j).re)),
    neg_abs_le (realPair B (fun i => (x' i).im) (fun j => (y j).im))]

private theorem complex_of_real {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (x y : Fin n → ℝ) :
    complexPair B (fun i => x i) (fun j => y j) = (realPair B x y : ℂ) := by
  simp [complexPair, realPair, Complex.ofReal_sum]

private theorem complexEnergy_of_real {n : ℕ} (x : Fin n → ℝ) :
    complexEnergy (fun i => x i) = energy x := by
  simp [complexEnergy, energy, sq_abs]

private theorem log_convex {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Convex ℝ (logFeasible A) := by
  intro u hu v hv a b ha hb hab
  rw [feasible_iff] at hu hv ⊢
  intro x y
  let X : Fin n → ℂ := fun i => x i
  let Y : Fin n → ℂ := fun j => y j
  let cost (w : (Fin n ⊕ Fin n) → ℝ) (i j : Fin n) : ℝ := -(w (.inl i) + w (.inr j))/2
  let F (z : ℂ) : ℂ := ∑ i, ∑ j, X i * (A i j : ℂ) *
    Complex.exp ((cost u i j : ℂ) + z * ((cost v i j - cost u i j : ℝ) : ℂ)) * Y j
  let bound : ℝ := (complexEnergy X + complexEnergy Y)/2
  have hbound : 0 ≤ bound := by
    unfold bound complexEnergy
    positivity
  have hdiff : Differentiable ℂ F := by
    unfold F
    fun_prop
  have hstrip : BddAbove ((norm ∘ F) '' verticalClosedStrip 0 1) := by
    refine ⟨∑ i, ∑ j, ‖X i * (A i j : ℂ)‖ *
      Real.exp (|cost u i j| + |cost v i j - cost u i j|) * ‖Y j‖, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hzr : z.re ∈ Set.Icc (0 : ℝ) 1 := hz
    simp only [Function.comp_apply, F]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j _
    simp only [norm_mul, Complex.norm_exp, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hreal : z.re * (cost v i j - cost u i j) ≤ |cost v i j - cost u i j| := calc
      _ ≤ z.re * |cost v i j - cost u i j| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hzr.1
      _ ≤ _ := mul_le_of_le_one_left (abs_nonneg _) hzr.2
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (add_le_add (le_abs_self _) hreal))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))) (norm_nonneg _)
  -- On either boundary the complex perturbation contributes only unit phases.
  have edge (k : ℝ) (hk : k = 0 ∨ k = 1) (z : ℂ) (hz : z.re = k) :
      ‖F z‖ ≤ bound := by
    let phase (i : Fin n ⊕ Fin n) : ℂ :=
      Complex.exp ((z.im : ℂ) * Complex.I * ((-(v i - u i)/2 : ℝ) : ℂ))
    have hphase (i) : ‖phase i‖ = 1 := by
      simp [phase, Complex.norm_exp, Complex.mul_re]
    let X' : Fin n → ℂ := fun i => X i * phase (.inl i)
    let Y' : Fin n → ℂ := fun j => Y j * phase (.inr j)
    have hX : complexEnergy X' = complexEnergy X := by
      simp [complexEnergy, X', hphase]
    have hY : complexEnergy Y' = complexEnergy Y := by
      simp [complexEnergy, Y', hphase]
    have hz' : z = (k : ℂ) + (z.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hz, Complex.mul_re, Complex.mul_im]
    have hF : F z = complexPair (scaled A (if k = 0 then u else v)) X' Y' := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      have harg : (cost u i j : ℂ) + z * ((cost v i j - cost u i j : ℝ) : ℂ) =
          (cost (if k = 0 then u else v) i j : ℂ) +
            ((z.im : ℂ) * Complex.I * ((-(v (.inl i) - u (.inl i))/2 : ℝ) : ℂ)) +
            ((z.im : ℂ) * Complex.I * ((-(v (.inr j) - u (.inr j))/2 : ℝ) : ℂ)) := by
        conv_lhs => rw [hz']
        rcases hk with rfl | rfl <;> simp [cost, Complex.ofReal_div] <;> ring
      simp only [X', Y', phase, scaled, Complex.ofReal_exp, Complex.ofReal_mul,
        harg, Complex.exp_add]
      change X i * _ * (Complex.exp (cost (if k = 0 then u else v) i j : ℂ) * _ * _) * Y j =
        X i * _ * (_ * Complex.exp (cost (if k = 0 then u else v) i j : ℂ)) * (Y j * _)
      ring
    rw [hF]
    rcases hk with rfl | rfl
    · simpa [hX, hY, bound] using complex_bound (scaled A u) hu X' Y'
    · simp only [one_ne_zero, if_false]
      simpa [hX, hY, bound] using complex_bound (scaled A v) hv X' Y'
  have hb1 : b ≤ 1 := by linarith
  have hbstrip : (b : ℂ) ∈ verticalClosedStrip 0 1 := by
    change (b : ℂ).re ∈ Set.Icc _ _
    simpa using (show b ∈ Set.Icc (0 : ℝ) 1 from ⟨hb, hb1⟩)
  have hthree := norm_le_interp_of_mem_verticalClosedStrip₀₁' F hbstrip hdiff.diffContOnCl
    hstrip (fun z hz => edge 0 (Or.inl rfl) z hz)
    (fun z hz => edge 1 (Or.inr rfl) z hz)
  rw [Complex.ofReal_re, ← Real.rpow_add' hbound (by linarith : 1 - b + b ≠ 0),
    show 1 - b + b = 1 by ring, Real.rpow_one] at hthree
  have hF : F (b : ℂ) = complexPair (scaled A (a • u + b • v)) X Y := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have harg : cost u i j + b * (cost v i j - cost u i j) =
        cost (a • u + b • v) i j := by
      rw [show a = 1 - b by linarith]
      simp [cost, Pi.smul_apply]
      ring
    change X i * (A i j : ℂ) *
      Complex.exp ((cost u i j : ℂ) + (b : ℂ) * ((cost v i j - cost u i j : ℝ) : ℂ)) * Y j =
        X i * ((A i j * Real.exp (cost (a • u + b • v) i j) : ℝ) : ℂ) * Y j
    rw [Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc (X i), ← harg]
    push_cast
    ring
  rw [hF, complex_of_real, Complex.norm_real] at hthree
  dsimp [bound, X, Y] at hthree
  rw [complexEnergy_of_real, complexEnergy_of_real] at hthree
  linarith

private theorem pair_quad {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (d : (Fin n ⊕ Fin n) → ℝ) (i j : Fin n) (r s : ℝ)
    (h : (block A + Matrix.diagonal d).PosSemidef) :
    0 ≤ d (.inl i) * r^2 + d (.inr j) * s^2 + 2 * (r * A i j * s) := by
  classical
  let v : Fin n ⊕ Fin n → ℝ :=
    Sum.elim (fun k => if k = i then r else 0) (fun k => if k = j then s else 0)
  have hq := h.dotProduct_mulVec_nonneg v
  rw [quad] at hq
  simpa [v, realPair, ite_mul, mul_ite, apply_ite, Finset.sum_ite_eq', Function.comp_apply] using hq

private theorem exp_param {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (d : (Fin n ⊕ Fin n) → ℝ)
    (hr : ∀ i : Fin n, ∃ j, A i j ≠ 0) (hc : ∀ j : Fin n, ∃ i, A i j ≠ 0)
    (h : (block A + Matrix.diagonal d).PosSemidef) :
    ∃ u ∈ logFeasible A, ∀ i, Real.exp (u i) = d i := by
  have hn (k : Fin n ⊕ Fin n) : 0 ≤ d k := by
    have hq := h.diag_nonneg (i := k)
    cases k <;> simpa [block] using hq
  have hp (k : Fin n ⊕ Fin n) : 0 < d k := by
    by_contra! hk
    have hz : d k = 0 := le_antisymm hk (hn k)
    cases k with
    | inl i =>
      obtain ⟨j, hj⟩ := hr i
      have hq := pair_quad A d i j (-(d (.inr j) + 1) / A i j) 1 h
      rw [hz, zero_mul, zero_add, one_pow, mul_one, div_mul_cancel₀ _ hj, mul_one] at hq
      linarith [hn (.inr j)]
    | inr j =>
      obtain ⟨i, hi⟩ := hc j
      have hq := pair_quad A d i j 1 (-(d (.inl i) + 1) / A i j) h
      rw [hz, zero_mul, add_zero, one_pow, mul_one, one_mul, mul_div_cancel₀ _ hi] at hq
      linarith [hn (.inl i)]
  refine ⟨fun i => Real.log (d i), ?_, fun i => Real.exp_log (hp i)⟩
  exact (by simpa [logFeasible, Real.exp_log (hp _)] using h :
    (fun i => Real.log (d i)) ∈ logFeasible A)

private theorem degenerate {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h : (∃ i : Fin n, ∀ j, A i j = 0) ∨ (∃ j : Fin n, ∀ i, A i j = 0)) :
    ∃ d : (Fin n ⊕ Fin n) → ℝ, (block A + Matrix.diagonal d).PosSemidef ∧
      (∏ i, d i) = 0 := by
  -- Weighted degrees make the quadratic form a sum of nonnegative squares.
  let d : Fin n ⊕ Fin n → ℝ := Sum.elim (fun i => ∑ j, |A i j|) (fun j => ∑ i, |A i j|)
  refine ⟨d, Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hermitian A d) ?_, ?_⟩
  · intro v
    rw [quad]
    change 0 ≤ (∑ i, (∑ j, |A i j|) * (v (.inl i))^2) +
      (∑ j, (∑ i, |A i j|) * (v (.inr j))^2) + 2 * realPair A (v ∘ Sum.inl) (v ∘ Sum.inr)
    simp_rw [Finset.sum_mul, realPair, Function.comp_apply, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun j i => |A i j| * (v (.inr j))^2)]
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    rcases le_total 0 (A i j) with ha | ha
    · rw [abs_of_nonneg ha]
      nlinarith [mul_nonneg ha (sq_nonneg (v (.inl i) + v (.inr j)))]
    · rw [abs_of_nonpos ha]
      nlinarith [mul_nonneg (neg_nonneg.mpr ha) (sq_nonneg (v (.inl i) - v (.inr j)))]
  · rcases h with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact Finset.prod_eq_zero (Finset.mem_univ (.inl i)) (by simp [d, hi])
    · exact Finset.prod_eq_zero (Finset.mem_univ (.inr j)) (by simp [d, hj])

end MO440182

theorem OMA.solution : type_of% @OMA.S_mo_440182.main := by
  intro n A
  exact ⟨MO440182.log_convex A, fun u => (Real.exp_sum _ _).symm,
    MO440182.exp_param A, MO440182.degenerate A⟩
