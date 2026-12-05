import OMAStatements.S_mo_299100
import Mathlib

namespace OMA.P_mo_299100

open scoped BigOperators ComplexOrder InnerProductSpace
open Matrix WithLp

private abbrev Vec (n : ℕ) := EuclideanSpace ℂ (Fin n)

private noncomputable def weightedForm {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ (Vec n))
    (f : Fin n → ℝ) (x : Vec n) : ℝ :=
  ∑ j, f j * ‖b.repr x j‖ ^ 2

private lemma sum_weights {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ (Vec n)) (x : Vec n) :
    ∑ j, ‖b.repr x j‖ ^ 2 = ‖x‖ ^ 2 := by
  simpa only [OrthonormalBasis.repr_apply_apply] using b.sum_sq_norm_inner_right x

private lemma common_vector {n : ℕ} (p q : OrthonormalBasis (Fin n) ℂ (Vec n)) (i : Fin n) :
    ∃ x : Vec n, x ≠ 0 ∧ (∀ j, i < j → p.repr x j = 0) ∧
      (∀ j, j < i → q.repr x j = 0) := by
  let before (j : Fin i.val) : Fin n := ⟨j.val, by omega⟩
  let after (j : Fin (n - (i.val + 1))) : Fin n := ⟨i.val + 1 + j.val, by omega⟩
  let constraints : Vec n →ₗ[ℂ] ((Fin i.val → ℂ) × (Fin (n - (i.val + 1)) → ℂ)) :=
    (LinearMap.pi fun j => (PiLp.projₗ 2 (𝕜 := ℂ) (β := fun _ : Fin n => ℂ) (before j)).comp
      q.repr.toLinearEquiv.toLinearMap).prod
    (LinearMap.pi fun j => (PiLp.projₗ 2 (𝕜 := ℂ) (β := fun _ : Fin n => ℂ) (after j)).comp
      p.repr.toLinearEquiv.toLinearMap)
  -- The two coordinate restrictions impose a total of n - 1 linear conditions.
  have not_inj : ¬ Function.Injective constraints := by
    intro h
    have hdim := LinearMap.finrank_le_finrank_of_injective h
    simp [Module.finrank_prod] at hdim
    omega
  obtain ⟨x, y, hxy, hne⟩ := Function.not_injective_iff.mp not_inj
  have hzero : constraints (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  refine ⟨x - y, sub_ne_zero.mpr hne, ?_, ?_⟩
  · intro j hj
    let k : Fin (n - (i.val + 1)) := ⟨j.val - (i.val + 1), by omega⟩
    have hk : after k = j := Fin.ext (by dsimp [after, k]; omega)
    have h := congrArg (fun z => z.2 k) hzero
    change p.repr (x - y) (after k) = 0 at h
    exact hk ▸ h
  · intro j hj
    let k : Fin i.val := ⟨j.val, hj⟩
    have hk : before k = j := Fin.ext rfl
    have h := congrArg (fun z => z.1 k) hzero
    change q.repr (x - y) (before k) = 0 at h
    exact hk ▸ h

private lemma ordered_le_of_form_le {n : ℕ} (p q : OrthonormalBasis (Fin n) ℂ (Vec n))
    {f g : Fin n → ℝ} (hf : Antitone f) (hg : Antitone g)
    (h : ∀ x, weightedForm p f x ≤ weightedForm q g x) (i : Fin n) : f i ≤ g i := by
  obtain ⟨x, hx, hp, hq⟩ := common_vector p q i
  have hl : f i * ‖x‖ ^ 2 ≤ weightedForm p f x := by
    rw [← sum_weights p x, Finset.mul_sum, weightedForm]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j ≤ i
    · exact mul_le_mul_of_nonneg_right (hf hj) (sq_nonneg _)
    · simp [hp j (lt_of_not_ge hj)]
  have hu : weightedForm q g x ≤ g i * ‖x‖ ^ 2 := by
    rw [← sum_weights q x, Finset.mul_sum, weightedForm]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : i ≤ j
    · exact mul_le_mul_of_nonneg_right (hg hj) (sq_nonneg _)
    · simp [hq j (lt_of_not_ge hj)]
  exact le_of_mul_le_mul_right (hl.trans ((h x).trans hu)) (sq_pos_of_pos (norm_pos_iff.mpr hx))

private lemma form_of_diagonal {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ (Vec n))
    (T : Vec n →ₗ[ℂ] Vec n) (f : Fin n → ℝ)
    (h : ∀ x j, b.repr (T x) j = (f j : ℂ) * b.repr x j) (x : Vec n) :
    (⟪x, T x⟫_ℂ).re = weightedForm b f x := by
  rw [← b.repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [weightedForm, dotProduct, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (b.repr (T x) j * star (b.repr x j)).re = _
  rw [h, mul_assoc, mul_comm (b.repr x j)]
  have hc : star (b.repr x j) * b.repr x j = ((‖b.repr x j‖ ^ 2 : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_pow, starRingEnd_apply] using Complex.conj_mul' (b.repr x j)
  rw [hc, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma polynomial_form {n : ℕ} {T : Vec n →ₗ[ℂ] Vec n} (hT : T.IsSymmetric)
    (hn : Module.finrank ℂ (Vec n) = n) (c : ℝ) (x : Vec n) :
    (⟪x, T x⟫_ℂ).re + c * ‖T x‖ ^ 2 =
      weightedForm (hT.eigenvectorBasis hn) (fun i => hT.eigenvalues hn i +
        c * (hT.eigenvalues hn i) ^ 2) x := by
  have hsym : ⟪T x, T x⟫_ℂ = ⟪x, T (T x)⟫_ℂ := hT x (T x)
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hsym]
  calc
    _ = (⟪x, (T + (c : ℂ) • (T.comp T)) x⟫_ℂ).re := by
      simp [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        Complex.add_re, Complex.mul_re]
    _ = _ := by
      apply form_of_diagonal
      intro y i
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_add,
        map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hT.eigenvectorBasis_apply_self_apply]
      rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, add_mul, pow_two]
      ac_rfl

private lemma sandwich_form {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℝ)
    (hA : A.IsHermitian) (x : Vec n) :
    (⟪x, toEuclideanLin (OMA.S_mo_299100.augmented A d) x⟫_ℂ).re =
      (⟪x, toEuclideanLin A x⟫_ℂ).re +
        weightedForm (EuclideanSpace.basisFun (Fin n) ℂ) d (toEuclideanLin A x) := by
  let D : Matrix (Fin n) (Fin n) ℂ := diagonal (fun i => (d i : ℂ))
  have hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hD (y : Vec n) :
      (⟪y, toEuclideanLin D y⟫_ℂ).re = weightedForm (EuclideanSpace.basisFun (Fin n) ℂ) d y := by
    apply form_of_diagonal
    intro z j
    simp [D, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  change (⟪x, toEuclideanLin (A + A * D * A) x⟫_ℂ).re = _
  rw [map_add, LinearMap.add_apply, inner_add_right, Complex.add_re]
  congr 1
  rw [← hD]
  rw [show toEuclideanLin (A * D * A) x = toEuclideanLin A (toEuclideanLin D (toEuclideanLin A x)) by
    simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]]
  rw [hS x (toEuclideanLin D (toEuclideanLin A x))]

end OMA.P_mo_299100

open scoped ComplexOrder InnerProductSpace
open Matrix OMA.S_mo_299100 OMA.P_mo_299100

theorem OMA.solution : type_of% @OMA.S_mo_299100.main := by
  classical
  intro n hn A hA d hd
  let D := Matrix.diagonal (fun i => (d i : ℂ))
  have hD : D.IsHermitian := by
    apply Matrix.isHermitian_diagonal_of_self_adjoint
    change star (fun i : Fin n => (d i : ℂ)) = _
    funext i
    simp
  have hB : (augmented A d).IsHermitian := hA.isHermitian.add (by
    simpa only [hA.isHermitian.eq] using Matrix.isHermitian_conjTranspose_mul_mul A hD)
  refine ⟨hB, ?_⟩
  let lo := Finset.univ.inf' Finset.univ_nonempty d
  let hi := Finset.univ.sup' Finset.univ_nonempty d
  have hlo (i : Fin n) : lo ≤ d i := Finset.inf'_le d (Finset.mem_univ i)
  have hhi (i : Fin n) : d i ≤ hi := Finset.le_sup' d (Finset.mem_univ i)
  have hlo0 : 0 ≤ lo := Finset.le_inf' _ _ fun i _ => (hd i).le
  have hhi0 : 0 ≤ hi := hlo0.trans ((hlo (Fin.ofNat n 0)).trans (hhi (Fin.ofNat n 0)))
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
  let hU := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  have hdim : Module.finrank ℂ (Vec n) = n := by simp
  let a := hT.eigenvalues hdim
  let b := hU.eigenvalues hdim
  let p := hT.eigenvectorBasis hdim
  let q := hU.eigenvectorBasis hdim
  have ha0 (i : Fin n) : 0 ≤ a i := by
    have h : 0 ≤ (⟪p i, toEuclideanLin A (p i)⟫_ℂ).re := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      change 0 ≤ ((A *ᵥ (p i).ofLp) ⬝ᵥ star (p i).ofLp).re
      rw [dotProduct_comm]
      exact hA.posSemidef.re_dotProduct_nonneg (WithLp.ofLp (p i))
    have he : toEuclideanLin A (p i) = (a i : ℂ) • p i := hT.apply_eigenvectorBasis hdim i
    have hinner : ⟪p i, p i⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, p.orthonormal.1 i]
      simp
    rw [he, inner_smul_right, hinner, mul_one, Complex.ofReal_re] at h
    exact h
  have antitone_poly (c : ℝ) (hc : 0 ≤ c) : Antitone (fun i => a i + c * (a i) ^ 2) := by
    intro i j hij
    have h := hT.eigenvalues_antitone hdim hij
    have hs : (a j) ^ 2 ≤ (a i) ^ 2 := pow_le_pow_left₀ (ha0 j) h 2
    exact add_le_add h (mul_le_mul_of_nonneg_left hs hc)
  have qform (x : Vec n) : weightedForm q b x =
      (⟪x, toEuclideanLin (augmented A d) x⟫_ℂ).re := by
    symm
    exact form_of_diagonal q _ b (hU.eigenvectorBasis_apply_self_apply hdim) x
  have pointwise (x : Vec n) :
      lo * ‖x‖ ^ 2 ≤ weightedForm (EuclideanSpace.basisFun (Fin n) ℂ) d x ∧
        weightedForm (EuclideanSpace.basisFun (Fin n) ℂ) d x ≤ hi * ‖x‖ ^ 2 := by
    rw [← sum_weights (EuclideanSpace.basisFun (Fin n) ℂ) x, Finset.mul_sum, Finset.mul_sum]
    constructor
    · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hlo i) (sq_nonneg _)
    · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hhi i) (sq_nonneg _)
  intro i
  change a i + lo * (a i) ^ 2 ≤ b i ∧ b i ≤ a i + hi * (a i) ^ 2
  constructor
  · apply ordered_le_of_form_le p q (antitone_poly lo hlo0) (hU.eigenvalues_antitone hdim) _ i
    intro x
    rw [← polynomial_form hT hdim lo x, qform, sandwich_form A d hA.isHermitian]
    exact add_le_add_right (pointwise (toEuclideanLin A x)).1 _
  · apply ordered_le_of_form_le q p (hU.eigenvalues_antitone hdim) (antitone_poly hi hhi0) _ i
    intro x
    rw [← polynomial_form hT hdim hi x, qform, sandwich_form A d hA.isHermitian]
    exact add_le_add_right (pointwise (toEuclideanLin A x)).2 _
