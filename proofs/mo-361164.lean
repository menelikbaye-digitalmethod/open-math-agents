import OMAStatements.S_mo_361164
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Sum.Order
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The proof first establishes finite-dimensional Schatten duality and Hölder's
inequality. The Cotlar identity gives a doubling estimate for triangular
sign multipliers. Scalar interpolation supplies the initial interval of
exponents, and a finite convex average gives the stated multiplier.
-/

open Matrix Complex Finset
open scoped BigOperators ComplexConjugate InnerProductSpace Topology
open Filter Set
noncomputable section

namespace OMA.S_mo_361164

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private abbrev CMatrix (ι : Type*) := Matrix ι ι ℂ
private abbrev UnitMatrix (ι : Type*) [Fintype ι] [DecidableEq ι] := Matrix.unitaryGroup ι ℂ

private theorem ut (V : UnitMatrix ι) : (V : CMatrix ι)ᴴ * (V : CMatrix ι) = 1 :=
  Unitary.coe_star_mul_self V

private theorem tu (V : UnitMatrix ι) : (V : CMatrix ι) * (V : CMatrix ι)ᴴ = 1 :=
  Unitary.coe_mul_star_self V

private theorem adj_euclidean (A : CMatrix ι) (x y : EuclideanSpace ℂ ι) :
    ⟪A.toEuclideanLin x, A.toEuclideanLin y⟫_ℂ =
      ⟪x, (Aᴴ * A).toEuclideanLin y⟫_ℂ := by
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  congr 1
  apply PiLp.ext
  intro i
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private theorem gram_eigen_nonneg (A : CMatrix ι) (i : ι) :
    0 ≤ (isHermitian_conjTranspose_mul_self A).eigenvalues i := by
  let h := isHermitian_conjTranspose_mul_self A
  let x := h.eigenvectorBasis i
  rw [h.eigenvalues_eq]
  have he : (star (⇑x) ⬝ᵥ ((Aᴴ * A) *ᵥ ⇑x)) =
      ⟪x, (Aᴴ * A).toEuclideanLin x⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, dotProduct_comm]
    rfl
  change 0 ≤ (star (⇑x) ⬝ᵥ ((Aᴴ * A) *ᵥ ⇑x)).re
  rw [he, ← adj_euclidean]
  exact @inner_self_nonneg ℂ _ _ _ _ (A.toEuclideanLin x)

private theorem svd (A : CMatrix ι) :
    ∃ (P Q : UnitMatrix ι) (s : ι → ℝ), (∀ i, 0 ≤ s i) ∧
      A = (P : CMatrix ι) * Matrix.diagonal (fun i => (s i : ℂ)) * (Q : CMatrix ι)ᴴ := by
  let h := Matrix.isHermitian_conjTranspose_mul_self A
  let e := h.eigenvectorBasis
  let s : ι → ℝ := fun i => Real.sqrt (h.eigenvalues i)
  have hs (i : ι) : s i ^ 2 = h.eigenvalues i :=
    Real.sq_sqrt (gram_eigen_nonneg A i)
  have hvec (i : ι) : (Aᴴ * A).toEuclideanLin (e i) = (h.eigenvalues i : ℂ) • e i := by
    apply PiLp.ext
    intro j
    simpa [e, h, Matrix.ofLp_toLpLin, PiLp.smul_apply, smul_eq_mul] using
      congrFun (h.mulVec_eigenvectorBasis i) j
  let w : ι → EuclideanSpace ℂ ι := fun i => ((s i : ℂ)⁻¹) • A.toEuclideanLin (e i)
  let supp : Set ι := {i | s i ≠ 0}
  have horth : Orthonormal ℂ (supp.domRestrict w) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : (s i : ℂ) ≠ 0 := ofReal_ne_zero.mpr i.property
    have hj : (s j : ℂ) ≠ 0 := ofReal_ne_zero.mpr j.property
    change ⟪w i, w j⟫_ℂ = _
    simp only [w, inner_smul_left, inner_smul_right, map_inv₀, conj_ofReal, adj_euclidean, hvec,
      orthonormal_iff_ite.mp e.orthonormal]
    by_cases hij : i = j
    · subst j
      simp only [ite_true]
      rw [← hs i, ofReal_pow]
      field_simp
    · have hne : (i : ι) ≠ (j : ι) := fun h => hij (Subtype.ext h)
      simp [hij, hne]
  obtain ⟨u, hu⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℂ) (ι := ι))
  have himage (j : ι) : A.toEuclideanLin (e j) = (s j : ℂ) • u j := by
    by_cases hj : s j = 0
    · have hz : A.toEuclideanLin (e j) = 0 := by
        apply (inner_self_eq_zero (𝕜 := ℂ)).mp
        rw [adj_euclidean, hvec, ← hs j, hj]
        simp
      simpa [hj] using hz
    · rw [hu j hj]
      simp [w, smul_smul, ofReal_ne_zero.mpr hj]
  let e₀ := EuclideanSpace.basisFun ι ℂ
  let P : UnitMatrix ι := ⟨e₀.toBasis.toMatrix u.toBasis, e₀.toMatrix_orthonormalBasis_mem_unitary u⟩
  let Q : UnitMatrix ι := h.eigenvectorUnitary
  refine ⟨P, Q, s, fun i => Real.sqrt_nonneg _, ?_⟩
  have hmul : A * (Q : CMatrix ι) = (P : CMatrix ι) * Matrix.diagonal (fun i => (s i : ℂ)) := by
    ext i j
    have hQ (k : ι) : (Q : CMatrix ι) k j = e j k := h.eigenvectorUnitary_apply k j
    have hP : (P : CMatrix ι) i j = u j i := by
      simp [P, e₀, Module.Basis.toMatrix_apply, EuclideanSpace.basisFun_repr]
    have hij := congrArg (fun x : EuclideanSpace ℂ ι => x i) (himage j)
    rw [Matrix.mul_diagonal, Matrix.mul_apply, hP]
    simpa [hQ, Matrix.ofLp_toLpLin,
      Matrix.mulVec, dotProduct, PiLp.smul_apply, smul_eq_mul, mul_comm] using hij
  calc
    A = (A * (Q : CMatrix ι)) * (Q : CMatrix ι)ᴴ := by rw [Matrix.mul_assoc, tu, mul_one]
    _ = _ := by rw [hmul]

private theorem schatten_roots (p : ℝ) (A : CMatrix ι) :
    schatten p A = (((Aᴴ * A).charpoly.roots.map (fun z : ℂ => (Real.sqrt z.re) ^ p)).sum) ^ (1 / p) := by
  rw [(isHermitian_conjTranspose_mul_self A).roots_charpoly_eq_eigenvalues]
  simp [schatten]

private theorem schatten_diag (p : ℝ) (P Q : UnitMatrix ι) (s : ι → ℂ) :
    schatten p ((P : CMatrix ι) * Matrix.diagonal s * (Q : CMatrix ι)ᴴ) = (∑ i, ‖s i‖ ^ p) ^ (1 / p) := by
  rw [schatten_roots, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  have hmul : ((Q : CMatrix ι) * ((Matrix.diagonal s)ᴴ * (P : CMatrix ι)ᴴ)) * ((P : CMatrix ι) * Matrix.diagonal s * (Q : CMatrix ι)ᴴ) =
      (Q : CMatrix ι) * (Matrix.diagonal (fun i => ((‖s i‖ ^ 2 : ℝ) : ℂ)) * (Q : CMatrix ι)ᴴ) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (P : CMatrix ι)ᴴ, ut, one_mul, ← Matrix.mul_assoc ((Matrix.diagonal s)ᴴ),
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 3
    ext i
    simp [Complex.sq_norm, Complex.mul_conj, mul_comm]
  rw [hmul, Matrix.charpoly_mul_comm, Matrix.mul_assoc, ut, mul_one]
  have h' : (diagonal (fun i => ((‖s i‖ ^ 2 : ℝ) : ℂ))).charpoly.roots =
      (univ : Finset ι).val.map (fun i => ((‖s i‖ ^ 2 : ℝ) : ℂ)) := by
    rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp_rw [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    · exact Finset.prod_ne_zero_iff.mpr (fun _ _ => Polynomial.X_sub_C_ne_zero _)
  rw [h']
  simp [-Complex.ofReal_pow, Real.sqrt_sq (norm_nonneg _)]

private theorem schatten_nonneg (p : ℝ) (A : CMatrix ι) : 0 ≤ schatten p A :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _) _

private theorem schatten_adjoint (p : ℝ) (A : CMatrix ι) : schatten p Aᴴ = schatten p A := by
  simp only [schatten_roots, Matrix.conjTranspose_conjTranspose, Matrix.charpoly_mul_comm A Aᴴ]

private theorem schatten_cast_diag (p : ℝ) (P Q : UnitMatrix ι) (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i) :
    schatten p ((P : CMatrix ι) * Matrix.diagonal (fun i => (s i : ℂ)) * (Q : CMatrix ι)ᴴ) = (∑ i, s i ^ p) ^ (1 / p) := by
  simp [schatten_diag, abs_of_nonneg, hs]

private theorem schatten_zero (p : ℝ) (hp : 0 < p) :
    schatten p (0 : CMatrix ι) = 0 := by
  simpa [Real.zero_rpow (ne_of_gt hp), Real.zero_rpow (by positivity : p⁻¹ ≠ 0)] using
    schatten_diag p (1 : UnitMatrix ι) (1 : UnitMatrix ι) (fun _ => 0)

private theorem schatten_smul (p : ℝ) (hp : 0 < p) (c : ℂ) (A : CMatrix ι) :
    schatten p (c • A) = ‖c‖ * schatten p A := by
  obtain ⟨P, Q, s, _, rfl⟩ := svd A
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul, schatten_diag, schatten_diag]
  simp_rw [Pi.smul_apply, smul_eq_mul, norm_mul, Real.mul_rpow (norm_nonneg c) (norm_nonneg _),
    ← Finset.mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _) (by positivity),
    one_div, Real.rpow_rpow_inv (norm_nonneg _) (ne_of_gt hp)]

private theorem schatten_unit_mul (p : ℝ) (P Q : UnitMatrix ι) (A : CMatrix ι) :
    schatten p ((P : CMatrix ι) * A * (Q : CMatrix ι)) = schatten p A := by
  obtain ⟨X, Y, s, _, rfl⟩ := svd A
  rw [schatten_diag]
  have h :
      (P : CMatrix ι) * ((X : CMatrix ι) * diagonal (fun i => (s i : ℂ)) * (Y : CMatrix ι)ᴴ) *
        (Q : CMatrix ι) = ((P * X : UnitMatrix ι) : CMatrix ι) * diagonal (fun i => (s i : ℂ)) *
          (((star Q * Y : UnitMatrix ι) : CMatrix ι)ᴴ) := by
    simp [Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose]
  rw [h, schatten_diag]

private theorem unit_rows (P : UnitMatrix ι) (i : ι) : ∑ j, ‖(P : CMatrix ι) i j‖ ^ 2 = 1 := by
  have h := congrArg (fun A : CMatrix ι => (A i i).re) (tu P)
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    using h

private theorem unit_cols (P : UnitMatrix ι) (j : ι) : ∑ i, ‖(P : CMatrix ι) i j‖ ^ 2 = 1 := by
  have h := congrArg (fun A : CMatrix ι => (A j j).re) (ut P)
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Complex.re_sum, conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    using h

omit [DecidableEq ι] in
private theorem sum_jensen (p : ℝ) (hp : 1 ≤ p) (w : ι → ι → ℝ) (x : ι → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hr : ∀ i, ∑ j, w i j = 1)
    (hc : ∀ j, ∑ i, w i j = 1) (hx : ∀ j, 0 ≤ x j) :
    ∑ i, (∑ j, w i j * x j) ^ p ≤ ∑ j, x j ^ p := by
  calc
    _ ≤ ∑ i, ∑ j, w i j * x j ^ p := by
      apply Finset.sum_le_sum
      intro i _
      simpa [smul_eq_mul] using (convexOn_rpow hp).map_sum_le
        (fun j _ => hw i j) (hr i) (fun j _ => hx j)
    _ = _ := by rw [Finset.sum_comm]; simp [← Finset.sum_mul, hc]

private theorem sum_diag_le (p : ℝ) (hp : 1 ≤ p) (A : CMatrix ι) :
    ∑ i, ‖A i i‖ ^ p ≤ schatten p A ^ p := by
  obtain ⟨P, Q, s, hs, rfl⟩ := svd A
  let w (i j : ι) := (‖(P : CMatrix ι) i j‖ ^ 2 + ‖(Q : CMatrix ι) i j‖ ^ 2) / 2
  have hw (i j : ι) : 0 ≤ w i j := by dsimp [w]; positivity
  have hr (i : ι) : ∑ j, w i j = 1 := by
    simp [w, ← Finset.sum_div, Finset.sum_add_distrib, unit_rows]
  have hc (j : ι) : ∑ i, w i j = 1 := by
    simp [w, ← Finset.sum_div, Finset.sum_add_distrib, unit_cols]
  have hentry (i : ι) :
      ‖(((P : CMatrix ι) * diagonal (fun j => (s j : ℂ))) * (Q : CMatrix ι)ᴴ) i i‖ ≤
        ∑ j, w i j * s j := by
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hs j), Complex.star_def, Complex.norm_conj]
    have h : ‖(P : CMatrix ι) i j‖ * ‖(Q : CMatrix ι) i j‖ ≤ w i j := by
      dsimp [w]
      nlinarith [sq_nonneg (‖(P : CMatrix ι) i j‖ - ‖(Q : CMatrix ι) i j‖)]
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right h (hs j)
  rw [schatten_cast_diag p P Q s hs, one_div,
    Real.rpow_inv_rpow (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hs j) _) (by linarith)]
  exact (Finset.sum_le_sum fun i _ =>
    Real.rpow_le_rpow (norm_nonneg _) (hentry i) (by linarith)).trans
      (sum_jensen p hp w s hw hr hc hs)

private theorem trace_holder {p q : ℝ} (hpq : p.HolderConjugate q) (A B : CMatrix ι) :
    ‖Matrix.trace (A * B)‖ ≤ schatten p A * schatten q B := by
  obtain ⟨P, Q, s, hs, rfl⟩ := svd B
  let Z : CMatrix ι := (Q : CMatrix ι)ᴴ * A * (P : CMatrix ι)
  have hZ : schatten p Z = schatten p A := by
    simpa [Z, ← Matrix.star_eq_conjTranspose] using schatten_unit_mul p (star Q) P A
  rw [← hZ, schatten_cast_diag q P Q s hs]
  have htrace :
      Matrix.trace (A * ((P : CMatrix ι) * diagonal (fun i => (s i : ℂ)) * (Q : CMatrix ι)ᴴ)) =
        ∑ i, Z i i * (s i : ℂ) := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    simp [Z, Matrix.trace, Matrix.mul_diagonal]
  rw [htrace]
  calc
    _ ≤ ∑ i, ‖Z i i * (s i : ℂ)‖ := norm_sum_le _ _
    _ = ∑ i, ‖Z i i‖ * s i := by simp [abs_of_nonneg, hs]
    _ ≤ _ := by
      refine (Real.inner_le_Lp_mul_Lq_of_nonneg univ hpq (fun i _ => norm_nonneg (Z i i))
        (fun i _ => hs i)).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg
        (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hs i) _) _)
      have hp : 0 < p := hpq.pos
      have hh := Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) p)
        (sum_diag_le p hpq.lt.le Z) (show 0 ≤ 1 / p by positivity)
      simpa [one_div, Real.rpow_rpow_inv (schatten_nonneg p Z) hp.ne'] using hh

private theorem trace_norming {p q : ℝ} (hpq : p.HolderConjugate q) (A : CMatrix ι) :
    ∃ B : CMatrix ι, schatten q B ≤ 1 ∧ schatten p A = ‖Matrix.trace (A * B)‖ := by
  obtain ⟨P, Q, s, hs, rfl⟩ := svd A
  let v : ℝ := (∑ i, s i ^ p) ^ (1 / p)
  have hnonneg : 0 ≤ ∑ i, s i ^ p := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hs i) p
  have hv : 0 ≤ v := Real.rpow_nonneg hnonneg _
  have hsum : v ^ p = ∑ i, s i ^ p := by
    unfold v
    rw [one_div, Real.rpow_inv_rpow hnonneg hpq.ne_zero]
  rw [schatten_cast_diag p P Q s hs]
  change ∃ B : CMatrix ι, schatten q B ≤ 1 ∧ v = _
  by_cases hv0 : v = 0
  · exact ⟨0, by simp [schatten_zero _ hpq.symm.pos], by simp [hv0]⟩
  let b (i : ι) : ℝ := (s i / v) ^ (p - 1)
  have hb (i : ι) : 0 ≤ b i := Real.rpow_nonneg (div_nonneg (hs i) hv) _
  refine ⟨(Q : CMatrix ι) * diagonal (fun i => (b i : ℂ)) * (P : CMatrix ι)ᴴ, ?_, ?_⟩
  · rw [schatten_cast_diag q Q P b hb]
    have hpq' : (p - 1) * q = p := by
      have := hpq.inv_add_inv_eq_one
      field_simp [hpq.ne_zero, hpq.symm.ne_zero] at this
      nlinarith
    have hh (i : ι) : b i ^ q = s i ^ p / v ^ p := by
      change ((s i / v) ^ (p - 1)) ^ q = _
      rw [← Real.rpow_mul (div_nonneg (hs i) hv), hpq',
        Real.div_rpow (hs i) hv]
    simp_rw [hh, ← Finset.sum_div, ← hsum, div_self (Real.rpow_pos_of_pos
      (lt_of_le_of_ne hv (Ne.symm hv0)) _).ne', Real.one_rpow, le_rfl]
  · have htrace :
        ((P : CMatrix ι) * diagonal (fun i => (s i : ℂ)) * (Q : CMatrix ι)ᴴ *
          ((Q : CMatrix ι) * diagonal (fun i => (b i : ℂ)) * (P : CMatrix ι)ᴴ)).trace =
            ∑ i, (s i : ℂ) * (b i : ℂ) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Q : CMatrix ι)ᴴ, ut, one_mul, Matrix.trace_mul_comm,
        Matrix.mul_assoc _ _ (P : CMatrix ι), Matrix.mul_assoc (diagonal _), ut, mul_one,
        Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    rw [htrace]
    have hs' : ∑ i, s i * b i = v := by
      have hstep (i : ι) : s i * b i = s i ^ p / v ^ (p - 1) := by
        change s i * (s i / v) ^ (p - 1) = _
        rw [Real.div_rpow (hs i) hv, ← mul_div_assoc]
        congr 1
        calc
          s i * s i ^ (p - 1) = s i ^ (1 : ℝ) * s i ^ (p - 1) := by rw [Real.rpow_one]
          _ = s i ^ (1 + (p - 1)) := (Real.rpow_add' (hs i) (by linarith [hpq.pos])).symm
          _ = s i ^ p := by ring_nf
      simp_rw [hstep, ← Finset.sum_div, ← hsum]
      rw [← Real.rpow_sub (lt_of_le_of_ne hv (Ne.symm hv0))]
      norm_num
    exact (calc
      ‖∑ i, (s i : ℂ) * (b i : ℂ)‖ = ‖((∑ i, s i * b i : ℝ) : ℂ)‖ := by push_cast; rfl
      _ = v := by rw [hs', Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv]).symm

private theorem schatten_add {p q : ℝ} (hpq : p.HolderConjugate q) (A B : CMatrix ι) :
    schatten p (A + B) ≤ schatten p A + schatten p B := by
  obtain ⟨C, hC, hnorm⟩ := trace_norming hpq (A + B)
  rw [hnorm, Matrix.add_mul, Matrix.trace_add]
  calc
    _ ≤ ‖(A * C).trace‖ + ‖(B * C).trace‖ := norm_add_le _ _
    _ ≤ _ := add_le_add ((trace_holder hpq A C).trans (by
      simpa using mul_le_mul_of_nonneg_left hC (schatten_nonneg p A)))
      ((trace_holder hpq B C).trans (by
        simpa using mul_le_mul_of_nonneg_left hC (schatten_nonneg p B)))


omit [DecidableEq ι] in
private theorem row_norm_sq (A : CMatrix ι) (i : ι) :
    ∑ j, ‖A i j‖ ^ 2 = ((A * Aᴴ) i i).re := by
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem sum_row_norm_pow (p : ℝ) (hp : 1 ≤ p) (A : CMatrix ι) :
    ∑ i, (∑ j, ‖A i j‖ ^ 2) ^ p ≤ schatten (2 * p) A ^ (2 * p) := by
  obtain ⟨P, Q, s, hs, rfl⟩ := svd A
  have hh : (P : CMatrix ι) * diagonal (fun j => (s j : ℂ)) * (Q : CMatrix ι)ᴴ *
        ((P : CMatrix ι) * diagonal (fun j => (s j : ℂ)) * (Q : CMatrix ι)ᴴ)ᴴ =
      (P : CMatrix ι) * diagonal (fun j => ((s j ^ 2 : ℝ) : ℂ)) * (P : CMatrix ι)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Q : CMatrix ι)ᴴ, ut, one_mul, ← Matrix.mul_assoc (diagonal _),
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 3
    ext i
    simp [pow_two]
  have hrow (i : ι) : ∑ j, ‖((P : CMatrix ι) * diagonal (fun j => (s j : ℂ)) * (Q : CMatrix ι)ᴴ) i j‖ ^ 2 =
      ∑ j, ‖(P : CMatrix ι) i j‖ ^ 2 * s j ^ 2 := by
    rw [row_norm_sq, hh, Matrix.mul_apply, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.star_def, mul_right_comm, mul_conj', ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  simp_rw [hrow]
  rw [schatten_cast_diag (2 * p) P Q s hs, one_div, Real.rpow_inv_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hs i) _) (by linarith)]
  have he (i : ι) : (s i ^ 2) ^ p = s i ^ (2 * p) := by
    rw [Real.rpow_mul (hs i), Real.rpow_two]
  simpa only [he] using sum_jensen p hp (fun i j => ‖(P : CMatrix ι) i j‖ ^ 2) (fun j => s j ^ 2)
    (fun _ _ => sq_nonneg _) (unit_rows P) (unit_cols P) (fun _ => sq_nonneg _)

private theorem sum_col_norm_pow (p : ℝ) (hp : 1 ≤ p) (A : CMatrix ι) :
    ∑ i, (∑ j, ‖A j i‖ ^ 2) ^ p ≤ schatten (2 * p) A ^ (2 * p) := by
  simpa [Matrix.conjTranspose_apply, Complex.star_def, schatten_adjoint] using
    sum_row_norm_pow p hp Aᴴ

private theorem schatten_mul {p : ℝ} (hp : 1 ≤ p) (A B : CMatrix ι) :
    schatten p (A * B) ≤ schatten (2 * p) A * schatten (2 * p) B := by
  obtain ⟨P, Q, s, hs, h⟩ := svd (A * B)
  let X : CMatrix ι := (P : CMatrix ι)ᴴ * A
  let Y : CMatrix ι := B * (Q : CMatrix ι)
  have hx : schatten (2 * p) X = schatten (2 * p) A := by
    simpa [X, ← Matrix.star_eq_conjTranspose] using
      schatten_unit_mul (2 * p) (star P) 1 A
  have hy : schatten (2 * p) Y = schatten (2 * p) B := by
    simpa [Y] using schatten_unit_mul (2 * p) 1 Q B
  have hXY : X * Y = diagonal (fun i => (s i : ℂ)) := by
    dsimp [X, Y]
    rw [← Matrix.mul_assoc _ B, Matrix.mul_assoc _ A B, h]
    simp only [Matrix.mul_assoc]
    rw [ut, mul_one, ← Matrix.mul_assoc (P : CMatrix ι)ᴴ, ut, one_mul]
  let u (i : ι) := Real.sqrt (∑ j, ‖X i j‖ ^ 2)
  let v (i : ι) := Real.sqrt (∑ j, ‖Y j i‖ ^ 2)
  have hu (i : ι) : 0 ≤ u i := Real.sqrt_nonneg _
  have hv (i : ι) : 0 ≤ v i := Real.sqrt_nonneg _
  have hr (i : ι) : s i ≤ u i * v i := by
    have hd := congrArg (fun M : CMatrix ι => M i i) hXY
    simp only [diagonal_apply_eq, Matrix.mul_apply] at hd
    have hcs := Real.inner_le_Lp_mul_Lq_of_nonneg (s := (univ : Finset ι))
      (f := fun j => ‖X i j‖) (g := fun j => ‖Y j i‖)
      (by constructor <;> norm_num : Real.HolderConjugate 2 2)
      (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
    have hn := norm_sum_le (univ : Finset ι) (fun j => X i j * Y j i)
    simp only [hd, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hs i), norm_mul] at hn
    refine hn.trans (hcs.trans_eq ?_)
    simp [u, v, Real.sqrt_eq_rpow]
  have hu' : (∑ i, (u i ^ p) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ schatten (2 * p) A ^ p := by
    have hun (i : ι) : (u i ^ p) ^ (2 : ℝ) = (∑ j, ‖X i j‖ ^ 2) ^ p := by
      dsimp [u]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
      congr 1
      ring
    have hh := Real.rpow_le_rpow (by positivity : 0 ≤ ∑ i, (u i ^ p) ^ (2 : ℝ))
      (by simpa [hun, hx] using sum_row_norm_pow p hp X) (by norm_num : 0 ≤ (1 / 2 : ℝ))
    refine hh.trans_eq ?_
    rw [← Real.rpow_mul (schatten_nonneg _ _)]
    congr 1
    ring
  have hv' : (∑ i, (v i ^ p) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ schatten (2 * p) B ^ p := by
    have hvn (i : ι) : (v i ^ p) ^ (2 : ℝ) = (∑ j, ‖Y j i‖ ^ 2) ^ p := by
      dsimp [v]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
      congr 1
      ring
    have hh := Real.rpow_le_rpow (by positivity : 0 ≤ ∑ i, (v i ^ p) ^ (2 : ℝ))
      (by simpa [hvn, hy] using sum_col_norm_pow p hp Y) (by norm_num : 0 ≤ (1 / 2 : ℝ))
    refine hh.trans_eq ?_
    rw [← Real.rpow_mul (schatten_nonneg _ _)]
    congr 1
    ring
  rw [h, schatten_cast_diag p P Q s hs]
  have hsum : ∑ i, s i ^ p ≤ (schatten (2 * p) A * schatten (2 * p) B) ^ p := by
    rw [Real.mul_rpow (schatten_nonneg _ _) (schatten_nonneg _ _)]
    calc
      _ ≤ ∑ i, (u i * v i) ^ p :=
        Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (hs i) (hr i) (by linarith)
      _ = ∑ i, u i ^ p * v i ^ p := by simp_rw [Real.mul_rpow (hu _) (hv _)]
      _ ≤ _ := (Real.inner_le_Lp_mul_Lq_of_nonneg univ
        (by constructor <;> norm_num : Real.HolderConjugate 2 2)
        (fun i _ => Real.rpow_nonneg (hu i) p) (fun i _ => Real.rpow_nonneg (hv i) p)).trans
          (mul_le_mul hu' hv' (by positivity) (Real.rpow_nonneg (schatten_nonneg _ _) _))
  refine (Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hs i) _) hsum
    (by positivity : 0 ≤ 1 / p)).trans_eq ?_
  rw [one_div, Real.rpow_rpow_inv (mul_nonneg (schatten_nonneg _ _) (schatten_nonneg _ _)) (by linarith)]

private theorem schatten_sq {p : ℝ} (hp : 0 < p) (A : CMatrix ι) :
    schatten p (Aᴴ * A) = schatten (2 * p) A ^ 2 := by
  obtain ⟨P, Q, s, hs, rfl⟩ := svd A
  have hh : ((P : CMatrix ι) * diagonal (fun j => (s j : ℂ)) * (Q : CMatrix ι)ᴴ)ᴴ *
        ((P : CMatrix ι) * diagonal (fun j => (s j : ℂ)) * (Q : CMatrix ι)ᴴ) =
      (Q : CMatrix ι) * diagonal (fun j => ((s j ^ 2 : ℝ) : ℂ)) * (Q : CMatrix ι)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (P : CMatrix ι)ᴴ, ut, one_mul, ← Matrix.mul_assoc ((diagonal _)ᴴ),
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 3
    ext i
    simp [pow_two]
  rw [hh, schatten_cast_diag p Q Q _ (fun _ => sq_nonneg _), schatten_cast_diag (2 * p) P Q s hs]
  simp_rw [← Real.rpow_natCast_mul (hs _), Nat.cast_ofNat, ← Real.rpow_two]
  rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hs i) _)]
  congr 1
  field_simp

private theorem schatten_two_sq (A : CMatrix ι) :
    schatten 2 A ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  unfold schatten
  have he (i : ι) : (Real.sqrt ((isHermitian_conjTranspose_mul_self A).eigenvalues i)) ^ (2 : ℝ) =
      (isHermitian_conjTranspose_mul_self A).eigenvalues i := by
    rw [Real.rpow_two, Real.sq_sqrt (gram_eigen_nonneg A i)]
  simp_rw [he, ← Real.rpow_two]
  rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ => gram_eigen_nonneg A i)]
  norm_num
  have h := congrArg Complex.re (isHermitian_conjTranspose_mul_self A).trace_eq_sum_eigenvalues
  simp only [Complex.re_sum] at h
  change _ = ∑ i, (((isHermitian_conjTranspose_mul_self A).eigenvalues i : ℝ) : ℂ).re at h
  simp only [Complex.ofReal_re] at h
  rw [← h, Matrix.trace, Complex.re_sum]
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Complex.re_sum,
    conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [Finset.sum_comm]


private def diagPart (A : CMatrix ι) : CMatrix ι := diagonal (fun i => A i i)

private theorem schatten_diagPart {p : ℝ} (hp : 1 ≤ p) (A : CMatrix ι) :
    schatten p (diagPart A) ≤ schatten p A := by
  have h := sum_diag_le p hp A
  have h' := Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg (A i i)) p) h
    (by positivity : 0 ≤ 1 / p)
  rw [one_div, Real.rpow_rpow_inv (schatten_nonneg p A) (by linarith)] at h'
  simpa [diagPart] using (schatten_diag p (1 : UnitMatrix ι) (1 : UnitMatrix ι)
    (fun i => A i i)).trans_le (by simpa [one_div] using h')

private theorem schatten_neg {p : ℝ} (hp : 0 < p) (A : CMatrix ι) :
    schatten p (-A) = schatten p A := by
  simpa using schatten_smul p hp (-1 : ℂ) A

/-! ## Triangular sign multipliers -/

section Triangular

variable {α : Type*} [LinearOrder α]

private def orderSign (a b : α) : ℂ :=
  if a < b then -1 else if b < a then 1 else 0

private def signSchur (f : ι → α) (A : CMatrix ι) : CMatrix ι :=
  Matrix.of fun i j => orderSign (f i) (f j) * A i j

private theorem orderSign_flip (a b : α) : orderSign b a = -orderSign a b := by
  rcases lt_trichotomy a b with h | rfl | h
  · simp [orderSign, h, not_lt_of_gt h]
  · simp [orderSign]
  · simp [orderSign, h, not_lt_of_gt h]

private theorem orderSign_conj (a b : α) : conj (orderSign a b) = orderSign a b := by
  unfold orderSign
  split_ifs <;> simp

private theorem orderSign_norm (a b : α) : ‖orderSign a b‖ ≤ 1 := by
  unfold orderSign
  split_ifs <;> norm_num

private theorem orderSign_cotlar (a b c : α) :
    orderSign a b * orderSign b c + 1 =
      orderSign a c * (orderSign a b + orderSign b c) + if a = b ∧ b = c then 1 else 0 := by
  unfold orderSign
  split_ifs <;> first
    | solve | norm_num
    | exfalso; order
    | exfalso; grind

omit [Fintype ι] [DecidableEq ι] in
private theorem signSchur_adj (f : ι → α) (A : CMatrix ι) :
    (signSchur f A)ᴴ = - signSchur f Aᴴ := by
  ext i j
  simp [signSchur, Matrix.conjTranspose_apply, orderSign_conj,
    orderSign_flip (f i) (f j)]

private theorem signSchur_cotlar (f : ι → α) (hf : Function.Injective f)
    (A B : CMatrix ι) :
    signSchur f A * signSchur f B + A * B =
      signSchur f (signSchur f A * B + A * signSchur f B) + diagPart A * diagPart B := by
  ext i j
  simp only [signSchur, Matrix.add_apply, Matrix.of_apply, Matrix.mul_apply, mul_add,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  let a := orderSign (f i) (f k)
  let b := orderSign (f k) (f j)
  let c := orderSign (f i) (f j)
  let x := A i k
  let y := B k j
  let d : ℂ := if i = k ∧ k = j then 1 else 0
  have hi : a * b + 1 = c * (a + b) + d := by
    simpa [a, b, c, d, hf.eq_iff] using orderSign_cotlar (f i) (f k) (f j)
  have hd : diagPart A i k * diagPart B k j = d * (x * y) := by
    by_cases hik : i = k <;> by_cases hkj : k = j
    · subst k
      subst j
      simp [diagPart, x, y, d]
    · simp [diagPart, d, hkj]
    · simp [diagPart, d, hik]
    · simp [diagPart, d, hik]
  change (a * x) * (b * y) + x * y =
    (c * ((a * x) * y) + c * (x * (b * y))) + diagPart A i k * diagPart B k j
  rw [hd]
  calc
    _ = (a * b + 1) * (x * y) := by ring
    _ = _ := by rw [hi]; ring

private theorem signSchur_two (f : ι → α) (A : CMatrix ι) :
    schatten 2 (signSchur f A) ≤ schatten 2 A := by
  refine le_of_sq_le_sq ?_ (schatten_nonneg 2 A)
  rw [schatten_two_sq, schatten_two_sq]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  simp only [signSchur, Matrix.of_apply, norm_mul]
  have h : ‖orderSign (f i) (f j)‖ * ‖A i j‖ ≤ ‖A i j‖ := by
    simpa using mul_le_mul_of_nonneg_right (orderSign_norm (f i) (f j)) (norm_nonneg (A i j))
  exact pow_le_pow_left₀ (by positivity) h 2

omit [DecidableEq ι] in
private theorem signSchur_trace (f : ι → α) (A B : CMatrix ι) :
    (signSchur f A * B).trace = - (A * signSchur f B).trace := by
  simp only [signSchur, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply,
    ← Finset.sum_neg_distrib, ← mul_neg, ← neg_mul _ (B _ _)]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [orderSign_flip (f i) (f j)]
  ring

private theorem conjExponent (p : ℝ) (hp : 1 < p) : p.HolderConjugate (p / (p - 1)) := by
  exact (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl

private theorem signSchur_double (f : ι → α) (hf : Function.Injective f)
    {p K : ℝ} (hp : 1 < p) (hK : 0 ≤ K)
    (hbound : ∀ A, schatten p (signSchur f A) ≤ K * schatten p A) (A : CMatrix ι) :
    schatten (2 * p) (signSchur f A) ≤ (2 * K + 2) * schatten (2 * p) A := by
  let q := p / (p - 1)
  have hpq : p.HolderConjugate q := conjExponent p hp
  let B := signSchur f A
  let Z := signSchur f (Bᴴ * A + -(Aᴴ * B))
  have hidentity : Bᴴ * B = (Z + Aᴴ * A) + -(diagPart Aᴴ * diagPart A) := by
    have h := signSchur_cotlar f hf Aᴴ A
    have hlin : signSchur f (signSchur f Aᴴ * A + Aᴴ * B) = - Z := by
      have he : (signSchur f Aᴴ) = - Bᴴ := by rw [signSchur_adj, neg_neg]
      rw [he, Matrix.neg_mul]
      ext i j
      simp [Z, signSchur, mul_add, add_comm]
    rw [← show B = signSchur f A from rfl, hlin] at h
    rw [show (signSchur f Aᴴ) = - Bᴴ by rw [signSchur_adj, neg_neg], Matrix.neg_mul] at h
    calc
      Bᴴ * B = Aᴴ * A - (-(Bᴴ * B) + Aᴴ * A) := by abel
      _ = _ := by rw [h]; abel
  let x := schatten (2 * p) B
  let y := schatten (2 * p) A
  have hx : 0 ≤ x := schatten_nonneg _ _
  have hy : 0 ≤ y := schatten_nonneg _ _
  have hz : schatten p Z ≤ K * (2 * x * y) := by
    apply (hbound _).trans
    apply mul_le_mul_of_nonneg_left _ hK
    calc
      _ ≤ schatten p (Bᴴ * A) + schatten p (-(Aᴴ * B)) := schatten_add hpq _ _
      _ ≤ _ := by
        rw [schatten_neg hpq.pos]
        have h₁ := schatten_mul hp.le Bᴴ A
        have h₂ := schatten_mul hp.le Aᴴ B
        rw [schatten_adjoint] at h₁ h₂
        change _ ≤ 2 * x * y
        linarith
  have hd : schatten p (diagPart Aᴴ * diagPart A) ≤ y ^ 2 := by
    apply (schatten_mul hp.le _ _).trans
    have hd₁ := schatten_diagPart (p := 2 * p) (by linarith) Aᴴ
    have hd₂ := schatten_diagPart (p := 2 * p) (by linarith) A
    rw [schatten_adjoint] at hd₁
    simpa [y, pow_two] using mul_le_mul hd₁ hd₂ (schatten_nonneg _ _) (schatten_nonneg _ _)
  have hsq : x ^ 2 ≤ K * (2 * x * y) + 2 * y ^ 2 := by
    calc
      _ = schatten p (Bᴴ * B) := (schatten_sq hpq.pos B).symm
      _ = _ := congrArg (schatten p) hidentity
      _ ≤ schatten p (Z + Aᴴ * A) + schatten p (-(diagPart Aᴴ * diagPart A)) :=
        schatten_add hpq _ _
      _ ≤ _ := by
        rw [schatten_neg hpq.pos]
        have h := schatten_add hpq Z (Aᴴ * A)
        rw [schatten_sq hpq.pos] at h
        change schatten p (Z + Aᴴ * A) + _ ≤ _
        linarith
  change x ≤ (2 * K + 2) * y
  by_contra! h
  have hxy : 0 < x := lt_of_le_of_lt (by positivity) h
  have hpos := mul_pos hxy (sub_pos.mpr h)
  have hyy : 0 ≤ y * (x - y) := mul_nonneg hy (by nlinarith [mul_nonneg hK hy])
  nlinarith

end Triangular


private theorem schatten_eq_zero {p : ℝ} (_hp : 0 < p) (A : CMatrix ι) :
    schatten p A = 0 → A = 0 := by
  obtain ⟨P, Q, s, hs, rfl⟩ := svd A
  rw [schatten_cast_diag p P Q s hs, Real.rpow_eq_zero_iff_of_nonneg
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hs i) _)]
  rintro ⟨h, _⟩
  have hz (i : ι) : s i = 0 := by
    have he := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Real.rpow_nonneg (hs i) p)).mp h i (mem_univ i)
    exact ((Real.rpow_eq_zero_iff_of_nonneg (hs i)).mp he).1
  simp [hz]

/-! ## Scalar interpolation -/

private def scalarCurve (s a b : ℝ) (z : ℂ) : ℂ :=
  if s = 0 then 0 else Complex.exp ((Real.log s : ℂ) * ((1 - z) * (a : ℂ) + z * (b : ℂ)))

private theorem analytic_scalarCurve (s a b : ℝ) (z : ℂ) : AnalyticAt ℂ (scalarCurve s a b) z := by
  unfold scalarCurve
  split_ifs <;> fun_prop

private theorem norm_scalarCurve {s a b : ℝ} (hs : 0 ≤ s) (z : ℂ)
    (he : 0 < (1 - z.re) * a + z.re * b) :
    ‖scalarCurve s a b z‖ = s ^ ((1 - z.re) * a + z.re * b) := by
  by_cases h : s = 0
  · simp [h, scalarCurve, Real.zero_rpow he.ne']
  · rw [scalarCurve, if_neg h, Complex.norm_exp, Real.rpow_def_of_pos (lt_of_le_of_ne hs (Ne.symm h))]
    congr 1
    simp [Complex.mul_re, Complex.add_re, Complex.sub_re]

private theorem curve_center {s a b θ : ℝ} (hs : 0 ≤ s)
    (h : (1 - θ) * a + θ * b = 1) : scalarCurve s a b (θ : ℂ) = (s : ℂ) := by
  by_cases h₀ : s = 0
  · simp [h₀, scalarCurve]
  · have h' : (1 - (θ : ℂ)) * (a : ℂ) + (θ : ℂ) * (b : ℂ) = 1 := by exact_mod_cast h
    rw [scalarCurve, if_neg h₀, h', mul_one, ← Complex.ofReal_exp, Real.exp_log (lt_of_le_of_ne hs (Ne.symm h₀))]

private theorem norm_curve_matrix {p p₀ p₁ θ : ℝ}
    (hp : 0 < p) (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (hθ : (1 - θ) * (p / p₀) + θ * (p / p₁) = 1)
    (A : CMatrix ι) (hA : schatten p A ≤ 1) :
    ∃ F : ℂ → CMatrix ι,
      F (θ : ℂ) = A ∧
      (∀ i j z, AnalyticAt ℂ (fun z => F z i j) z) ∧
      (∀ z, 0 ≤ z.re → z.re ≤ 1 → ∀ i j, ‖F z i j‖ ≤ Fintype.card ι) ∧
      (∀ z, z.re = 0 → schatten p₀ (F z) ≤ 1) ∧
      (∀ z, z.re = 1 → schatten p₁ (F z) ≤ 1) := by
  obtain ⟨P, Q, s, hs, rfl⟩ := svd A
  rw [schatten_cast_diag p P Q s hs] at hA
  have hsum : ∑ i, s i ^ p ≤ 1 := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg
      (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hs i) _) _) hA hp.le
    simpa [one_div, Real.rpow_inv_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hs i) p) hp.ne'] using h
  have hs₁ (i : ι) : s i ≤ 1 := by
    have h := (Finset.single_le_sum (f := fun j => s j ^ p)
      (fun j _ => Real.rpow_nonneg (hs j) _) (mem_univ i)).trans hsum
    exact (Real.rpow_le_rpow_iff (hs i) zero_le_one hp).mp (by simpa using h)
  let F (z : ℂ) := (P : CMatrix ι) * diagonal (fun i => scalarCurve (s i) (p / p₀) (p / p₁) z) *
      (Q : CMatrix ι)ᴴ
  have hform (z : ℂ) (i j : ι) :
      F z i j = ∑ k, ((P : CMatrix ι) i k * scalarCurve (s k) (p / p₀) (p / p₁) z) *
        (Q : CMatrix ι)ᴴ k j := by
    dsimp [F]
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.star_def]
  have ha : 0 < p / p₀ := div_pos hp hp₀
  have hb : 0 < p / p₁ := div_pos hp hp₁
  refine ⟨F, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [F]
    simp_rw [curve_center (hs _) hθ]
  · intro i j z
    simp only [hform]
    have hd (k : ι) := analytic_scalarCurve (s k) (p / p₀) (p / p₁) z
    fun_prop
  · intro z hz₀ hz₁ i j
    have he : 0 < (1 - z.re) * (p / p₀) + z.re * (p / p₁) := by
      have he₀ := mul_nonneg (sub_nonneg.mpr hz₁) ha.le
      by_cases hz : z.re = 0
      · simpa [hz] using ha
      · exact add_pos_of_nonneg_of_pos he₀ (mul_pos (lt_of_le_of_ne hz₀ (Ne.symm hz)) hb)
    simp only [hform]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _k : ι, (1 : ℝ) := Finset.sum_le_sum fun k _ => by
        simp only [norm_mul, norm_scalarCurve (hs k) z he, Matrix.conjTranspose_apply,
          Complex.star_def, Complex.norm_conj]
        have hP : ‖(P : CMatrix ι) i k‖ ≤ 1 := by
          apply le_of_sq_le_sq _ zero_le_one
          simpa [unit_rows P i] using Finset.single_le_sum (f := fun l => ‖(P : CMatrix ι) i l‖ ^ 2)
            (fun _ _ => sq_nonneg _) (mem_univ k)
        have hQ : ‖(Q : CMatrix ι) j k‖ ≤ 1 := by
          apply le_of_sq_le_sq _ zero_le_one
          simpa [unit_rows Q j] using Finset.single_le_sum (f := fun l => ‖(Q : CMatrix ι) j l‖ ^ 2)
            (fun _ _ => sq_nonneg _) (mem_univ k)
        have hs' := Real.rpow_le_one (hs k) (hs₁ k) he.le
        exact mul_le_one₀ (mul_le_one₀ hP (Real.rpow_nonneg (hs k) _) hs') (norm_nonneg _) hQ
      _ = _ := by simp
  · intro z hz
    simp only [F, schatten_diag]
    have he : (1 - z.re) * (p / p₀) + z.re * (p / p₁) = p / p₀ := by simp [hz]
    simp_rw [norm_scalarCurve (hs _) z (he.symm ▸ ha), he, ← Real.rpow_mul (hs _),
      div_mul_cancel₀ p hp₀.ne']
    simpa using Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hs i) p) hsum
      (by positivity : 0 ≤ 1 / p₀)
  · intro z hz
    simp only [F, schatten_diag]
    have he : (1 - z.re) * (p / p₀) + z.re * (p / p₁) = p / p₁ := by simp [hz]
    simp_rw [norm_scalarCurve (hs _) z (he.symm ▸ hb), he, ← Real.rpow_mul (hs _),
      div_mul_cancel₀ p hp₁.ne']
    simpa using Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hs i) p) hsum
      (by positivity : 0 ≤ 1 / p₁)

/-- The scalar maximum modulus argument for analytic functions uses isolated zeros. -/
private theorem analytic_const_of_norm_local_max (g : ℂ → ℂ)
    (hg : ∀ z, AnalyticAt ℂ g z) (z₀ : ℂ) (hmax : ∀ᶠ z in 𝓝 z₀, ‖g z‖ ≤ ‖g z₀‖) :
    ∀ z, g z = g z₀ := by
  suffices he : ∀ᶠ z in 𝓝 z₀, g z = g z₀ by
    have heq : g = fun _ => g z₀ :=
      AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hg z) analyticOnNhd_const he
    exact congrFun heq
  by_cases h₀ : g z₀ = 0
  · filter_upwards [hmax] with z hz
    simpa [h₀] using hz
  by_contra h
  have hsub : AnalyticAt ℂ (fun z => g z - g z₀) z₀ := (hg z₀).sub analyticAt_const
  obtain ⟨n, u, hua, hu₀, hfac⟩ := hsub.exists_eventuallyEq_pow_smul_nonzero_iff.mpr
    (fun he => h (he.mono fun _ hz => sub_eq_zero.mp hz))
  have hn : n ≠ 0 := by
    intro hn
    have he := hfac.self_of_nhds
    simp [hn, smul_eq_mul] at he
    exact hu₀ he.symm
  let d : ℂ := (g z₀ / u z₀) ^ ((n : ℂ)⁻¹)
  have hd : d ^ n = g z₀ / u z₀ := Complex.cpow_nat_inv_pow _ hn
  let v (z : ℂ) := d ^ n * u z / g z₀
  have hv : v z₀ = 1 := by
    dsimp [v]
    rw [hd, div_mul_cancel₀ _ hu₀, div_self h₀]
  let path (t : ℝ) := z₀ + (t : ℂ) * d
  have hp : Tendsto path (𝓝[>] (0 : ℝ)) (𝓝 z₀) := by
    have hc : Continuous path := by unfold path; fun_prop
    simpa [path] using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hvpos : ∀ᶠ z in 𝓝 z₀, 0 < (v z).re := by
    have hcont : ContinuousAt (fun z => (v z).re) z₀ := by
      have hu := hua.continuousAt
      unfold v
      fun_prop
    exact hcont.eventually (lt_mem_nhds (by simp [hv] : 0 < (v z₀).re))
  have hbad : ∀ᶠ t in 𝓝[>] (0 : ℝ), False := by
    filter_upwards [hp.eventually hmax, hp.eventually hfac, hp.eventually hvpos,
      self_mem_nhdsWithin] with t ht₁ ht₂ ht₃ ht₄
    have ht : 0 < t := ht₄
    have hquot : ‖g (path t) / g z₀‖ ≤ 1 := by
      rw [norm_div, div_le_one (norm_pos_iff.mpr h₀)]
      exact ht₁
    have he : g (path t) / g z₀ = 1 + (t : ℂ) ^ n * v (path t) := by
      have he' : g (path t) = g z₀ + (path t - z₀) ^ n * u (path t) :=
        (sub_eq_iff_eq_add.mp ht₂).trans (add_comm _ _)
      rw [he', add_div, div_self h₀]
      simp [path, v, mul_pow, mul_assoc, mul_div_assoc]
    have hRe := (Complex.re_le_norm (g (path t) / g z₀)).trans hquot
    rw [he, Complex.add_re, Complex.one_re, ← Complex.ofReal_pow, Complex.re_ofReal_mul] at hRe
    linarith [mul_pos (pow_pos ht n) ht₃]
  exact hbad.exists.elim fun _ h => h

/-- A bounded scalar analytic function on a strip is bounded by its vertical boundary values. -/
private theorem analytic_strip_bound (g : ℂ → ℂ) (hg : ∀ z, AnalyticAt ℂ g z)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ z, 0 ≤ z.re → z.re ≤ 1 → ‖g z‖ ≤ M)
    (hleft : ∀ z, z.re = 0 → ‖g z‖ ≤ 4) (hright : ∀ z, z.re = 1 → ‖g z‖ ≤ 4)
    {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) : ‖g (θ : ℂ)‖ ≤ 4 := by
  by_contra! hgt
  have hrat : 1 < ‖g (θ : ℂ)‖ / 4 := (lt_div_iff₀ (by norm_num)).2 (by simpa using hgt)
  let ε := Real.log (‖g (θ : ℂ)‖ / 4) / 2
  have hlog := Real.log_pos hrat
  have hε : 0 < ε := half_pos hlog
  have hexp : 4 * Real.exp ε < ‖g (θ : ℂ)‖ := by
    have hh := Real.exp_lt_exp.mpr (show ε < Real.log (‖g (θ : ℂ)‖ / 4) by dsimp [ε]; linarith)
    rw [Real.exp_log (by linarith : 0 < ‖g (θ : ℂ)‖ / 4)] at hh
    linarith
  let R := M / ε + 1
  have hR : 1 ≤ R := by dsimp [R]; linarith [div_nonneg hM hε.le]
  have heR : M ≤ ε * R ^ 2 := by
    have h₁ : ε * R = M + ε := by dsimp [R]; field_simp
    have h₂ : ε * R ≤ ε * R ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hε.le
    linarith
  let F (z : ℂ) := Complex.exp ((ε : ℂ) * z ^ 2) * g z
  have ha (z : ℂ) : AnalyticAt ℂ F z := by
    have hh := hg z
    unfold F
    fun_prop
  have hnorm (z : ℂ) :
      ‖F z‖ = Real.exp (ε * (z.re ^ 2 - z.im ^ 2)) * ‖g z‖ := by
    simp only [F, norm_mul, Complex.norm_exp, pow_two, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  let Q : Set ℂ := {z | 0 ≤ z.re ∧ z.re ≤ 1 ∧ -R ≤ z.im ∧ z.im ≤ R}
  have hθ : (θ : ℂ) ∈ Q := by simp [Q, hθ₀, hθ₁, show 0 ≤ R by linarith]
  have hcompact : IsCompact Q := by
    have hclosed : IsClosed Q :=
      (isClosed_le continuous_const Complex.continuous_re).inter
        ((isClosed_le Complex.continuous_re continuous_const).inter
          ((isClosed_le continuous_const Complex.continuous_im).inter
            (isClosed_le Complex.continuous_im continuous_const)))
    refine (isCompact_closedBall (0 : ℂ) (1 + R)).of_isClosed_subset hclosed ?_
    intro z hz
    have hza : |z.re| ≤ 1 := by rw [abs_of_nonneg hz.1]; exact hz.2.1
    have hzb : |z.im| ≤ R := abs_le.mpr hz.2.2
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add hza hzb)
  have hcont : Continuous (fun z => ‖F z‖) := continuous_norm.comp (continuous_iff_continuousAt.mpr
    fun z => (ha z).continuousAt)
  obtain ⟨z, hz, hmax⟩ := hcompact.exists_isMaxOn ⟨(θ : ℂ), hθ⟩ hcont.continuousOn
  have hl : 4 * Real.exp ε < ‖F z‖ := by
    apply hexp.trans_le
    apply le_trans _ (hmax (show (θ : ℂ) ∈ Q from hθ))
    change ‖g (θ : ℂ)‖ ≤ ‖F (θ : ℂ)‖
    rw [hnorm]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_pow (by decide : 2 ≠ 0), sub_zero]
    have hh := Real.one_le_exp (mul_nonneg hε.le (sq_nonneg θ))
    simpa using mul_le_mul_of_nonneg_right hh (norm_nonneg (g (θ : ℂ)))
  have hrpow : z.re ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2.1, mul_nonneg hz.1 (sub_nonneg.mpr hz.2.1)]
  have hsv : ‖F z‖ ≤ Real.exp ε * ‖g z‖ := by
    rw [hnorm]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    calc
      ε * (z.re ^ 2 - z.im ^ 2) ≤ ε * 1 :=
        mul_le_mul_of_nonneg_left (by linarith [sq_nonneg z.im]) hε.le
      _ = ε := mul_one _
  have hz₀ : 0 < z.re := by
    by_contra! hh
    have hle := mul_le_mul_of_nonneg_left (hleft z (le_antisymm hh hz.1)) (Real.exp_pos ε).le
    exact hl.not_ge (hsv.trans (by simpa [mul_comm] using hle))
  have hz₁ : z.re < 1 := by
    by_contra! hh
    have hle := mul_le_mul_of_nonneg_left (hright z (le_antisymm hz.2.1 hh)) (Real.exp_pos ε).le
    exact hl.not_ge (hsv.trans (by simpa [mul_comm] using hle))
  have hhor : z.im ^ 2 = R ^ 2 → ‖F z‖ ≤ 4 * Real.exp ε := by
    intro him
    rw [hnorm, him]
    have he : Real.exp (ε * (z.re ^ 2 - R^2)) ≤ Real.exp ε / Real.exp (ε * R ^ 2) := by
      rw [← Real.exp_sub]
      exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hrpow)])
    have he' : M ≤ Real.exp (ε * R ^ 2) := by linarith [Real.add_one_le_exp (ε * R ^ 2)]
    calc
      _ ≤ Real.exp ε / Real.exp (ε * R ^ 2) * M :=
        mul_le_mul he (hbound z hz.1 hz.2.1) (norm_nonneg _) (by positivity)
      _ = Real.exp ε * (M / Real.exp (ε * R ^ 2)) := by ring
      _ ≤ _ := by
        have hle := mul_le_mul_of_nonneg_left ((div_le_one (Real.exp_pos _)).2 he') (Real.exp_pos ε).le
        linarith [Real.exp_pos ε]
  have hzlo : -R < z.im := by
    by_contra! hh
    exact hl.not_ge (hhor (by rw [le_antisymm hh hz.2.2.1]; ring))
  have hzhi : z.im < R := by
    by_contra! hh
    exact hl.not_ge (hhor (by rw [le_antisymm hz.2.2.2 hh]))
  have hn : ∀ᶠ w in 𝓝 z, ‖F w‖ ≤ ‖F z‖ := by
    have hre : ContinuousAt Complex.re z := Complex.continuous_re.continuousAt
    have him : ContinuousAt Complex.im z := Complex.continuous_im.continuousAt
    filter_upwards [hre.eventually (lt_mem_nhds hz₀), hre.eventually (gt_mem_nhds hz₁),
      him.eventually (lt_mem_nhds hzlo), him.eventually (gt_mem_nhds hzhi)] with w hw₀ hw₁ hwlo hwhi
    exact hmax (show w ∈ Q from ⟨hw₀.le, hw₁.le, hwlo.le, hwhi.le⟩)
  have heq := analytic_const_of_norm_local_max F ha z hn (0 : ℂ)
  have hzero : ‖F 0‖ ≤ 4 := by simpa [F] using hleft 0 (by simp)
  rw [heq] at hzero
  linarith [Real.one_le_exp hε.le]

section Interpolation

variable {α : Type*} [LinearOrder α]

private theorem signSchur_normalized (f : ι → α) (hf : Function.Injective f)
    {p : ℝ} (hp₂ : 2 ≤ p) (hp₄ : p ≤ 4) (A : CMatrix ι) (hA : schatten p A ≤ 1) :
    schatten p (signSchur f A) ≤ 4 := by
  let q := p / (p - 1)
  have hp : 1 < p := by linarith
  have hpq : p.HolderConjugate q := conjExponent p hp
  have h₂ : Real.HolderConjugate 2 2 := by constructor <;> norm_num
  have h₄ : Real.HolderConjugate 4 (4 / 3) := by constructor <;> norm_num
  have hfour (X : CMatrix ι) : schatten 4 (signSchur f X) ≤ 4 * schatten 4 X := by
    have h := signSchur_double f hf (p := 2) (K := 1) (by norm_num) zero_le_one
      (fun X => by simpa using signSchur_two f X) X
    norm_num at h
    exact h
  let θ := 2 - 4 / p
  have hθ₀ : 0 ≤ θ := by dsimp [θ]; rw [sub_nonneg, div_le_iff₀ hpq.pos]; linarith
  have hθ₁ : θ ≤ 1 := by
    dsimp [θ]
    have h : 1 ≤ 4 / p := (le_div_iff₀ hpq.pos).mpr (by simpa using hp₄)
    linarith
  have hθp : (1 - θ) * (p / 2) + θ * (p / 4) = 1 := by
    dsimp [θ]
    field_simp [hpq.ne_zero]
    ring
  have hθq : (1 - θ) * (q / 2) + θ * (q / (4 / 3)) = 1 := by
    dsimp [θ, q]
    field_simp [hpq.ne_zero, (show p - 1 ≠ 0 by linarith)]
    ring
  obtain ⟨B, hB, hnorm⟩ := trace_norming hpq (signSchur f A)
  obtain ⟨F, hF, hFd, hFb, hF₀, hF₁⟩ := norm_curve_matrix hpq.pos (by norm_num)
    (by norm_num) hθp A hA
  obtain ⟨G, hG, hGd, hGb, hG₀, hG₁⟩ := norm_curve_matrix hpq.symm.pos (by norm_num)
    (by norm_num) hθq B hB
  let g (z : ℂ) := (signSchur f (F z) * G z).trace
  have hd (z : ℂ) : AnalyticAt ℂ g z := by
    have hF' (i j : ι) := hFd i j z
    have hG' (i j : ι) := hGd i j z
    simp only [g, Matrix.trace, Matrix.diag, Matrix.mul_apply, signSchur, Matrix.of_apply]
    fun_prop
  have hb (z : ℂ) (hz₀ : 0 ≤ z.re) (hz₁ : z.re ≤ 1) : ‖g z‖ ≤ (Fintype.card ι : ℝ) ^ 4 := by
    let C : ℝ := Fintype.card ι
    have hterm (i j : ι) : ‖(orderSign (f i) (f j) * F z i j) * G z j i‖ ≤ C ^ 2 := by
      simp only [norm_mul, pow_two]
      have hi : ‖F z i j‖ ≤ C := hFb z hz₀ hz₁ i j
      have hj : ‖G z j i‖ ≤ C := hGb z hz₀ hz₁ j i
      have hs := orderSign_norm (f i) (f j)
      exact mul_le_mul (by simpa using mul_le_mul hs hi (norm_nonneg _) zero_le_one) hj
        (norm_nonneg _) (Nat.cast_nonneg _)
    simp only [g, Matrix.trace, Matrix.diag, Matrix.mul_apply, signSchur, Matrix.of_apply]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : ι, ∑ _j : ι, C ^ 2 :=
        Finset.sum_le_sum fun i _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hterm i j)
      _ = _ := by simp [C, pow_succ]; ring
  have hzero (z : ℂ) (hz : z.re = 0) : ‖g z‖ ≤ 1 := by
    exact (trace_holder h₂ _ _).trans (mul_le_one₀ ((signSchur_two f _).trans (hF₀ z hz))
      (schatten_nonneg _ _) (hG₀ z hz))
  have hone (z : ℂ) (hz : z.re = 1) : ‖g z‖ ≤ 4 := by
    apply (trace_holder h₄ _ _).trans
    have hh : schatten 4 (signSchur f (F z)) ≤ 4 := (hfour (F z)).trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hF₁ z hz) (by norm_num : (0 : ℝ) ≤ 4))
    calc
      _ ≤ 4 * 1 := mul_le_mul hh (hG₁ z hz) (schatten_nonneg _ _) (by norm_num)
      _ = _ := mul_one _
  have h := analytic_strip_bound g hd (show 0 ≤ (Fintype.card ι : ℝ) ^ 4 by positivity) hb
    (fun z hz => (hzero z hz).trans (by norm_num)) hone hθ₀ hθ₁
  simpa [hnorm, g, hF, hG] using h

private theorem signSchur_base (f : ι → α) (hf : Function.Injective f)
    {p : ℝ} (hp₂ : 2 ≤ p) (hp₄ : p ≤ 4) (A : CMatrix ι) :
    schatten p (signSchur f A) ≤ 4 * schatten p A := by
  have hp : 0 < p := by linarith
  let c := schatten p A
  have hc : 0 ≤ c := schatten_nonneg _ _
  by_cases hzero : c = 0
  · have h := schatten_eq_zero hp A hzero
    subst A
    have ht : signSchur f (0 : CMatrix ι) = 0 := by
      ext i j
      simp [signSchur]
    simp [ht, schatten_zero p hp]
  let X : CMatrix ι := ((c : ℂ)⁻¹) • A
  have hX : schatten p X = 1 := by
    change schatten p (((c : ℂ)⁻¹) • A) = 1
    rw [schatten_smul _ hp, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
    exact inv_mul_cancel₀ hzero
  have hscale : A = (c : ℂ) • X := by
    change A = (c : ℂ) • ((c : ℂ)⁻¹ • A)
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hzero), one_smul]
  have hT : signSchur f A = (c : ℂ) • signSchur f X := by
    conv_lhs => rw [hscale]
    ext i j
    simp [signSchur, mul_left_comm]
  rw [hT, schatten_smul _ hp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc, mul_comm 4]
  exact mul_le_mul_of_nonneg_left (signSchur_normalized f hf hp₂ hp₄ X hX.le) hc

private theorem signSchur_large (f : ι → α) (hf : Function.Injective f)
    {p : ℝ} (hp : 2 ≤ p) (A : CMatrix ι) :
    schatten p (signSchur f A) ≤ (3 * p - 2) * schatten p A := by
  have h (m : ℕ) : ∀ r : ℝ, 2 ≤ r → r ≤ (2 : ℝ) ^ m → ∀ X : CMatrix ι,
      schatten r (signSchur f X) ≤ (3 * r - 2) * schatten r X := by
    induction m with
    | zero =>
      intro r hr hr' X
      simp at hr'
      linarith
    | succ m ih =>
      intro r hr hr' X
      by_cases hr₄ : r ≤ 4
      · exact (signSchur_base f hf hr hr₄ X).trans
          (mul_le_mul_of_nonneg_right (by linarith) (schatten_nonneg _ _))
      · have h₂ : 2 ≤ r / 2 := by linarith
        have hupper : r / 2 ≤ (2 : ℝ) ^ m := by
          rw [pow_succ] at hr'
          linarith
        have hrec := signSchur_double f hf (p := r / 2) (K := 3 * (r / 2) - 2)
          (by linarith) (by linarith) (ih _ h₂ hupper) X
        have he : 2 * (r / 2) = r := by ring
        have he' : 2 * (3 * (r / 2) - 2) + 2 = 3 * r - 2 := by ring
        rwa [he, he'] at hrec
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt p (by norm_num : (1 : ℝ) < 2)
  exact h m p hp hm.le A

private theorem signSchur_bound (f : ι → α) (hf : Function.Injective f)
    {p : ℝ} (hp : 1 < p) (A : CMatrix ι) :
    schatten p (signSchur f A) ≤ (if 2 ≤ p then 3 * p else 3 * p / (p - 1)) * schatten p A := by
  split_ifs with h
  · exact (signSchur_large f hf h A).trans (mul_le_mul_of_nonneg_right (by linarith) (schatten_nonneg _ _))
  · let q := p / (p - 1)
    have hpq : p.HolderConjugate q := conjExponent p hp
    have hq : 2 ≤ q := (le_div_iff₀ (by linarith : 0 < p - 1)).mpr (by linarith)
    obtain ⟨B, hB, hnorm⟩ := trace_norming hpq (signSchur f A)
    rw [hnorm, signSchur_trace, norm_neg]
    have hb := (signSchur_large f hf hq B).trans
      (mul_le_mul_of_nonneg_right (by linarith : 3 * q - 2 ≤ 3 * q) (schatten_nonneg _ _))
    calc
      _ ≤ schatten p A * schatten q (signSchur f B) := trace_holder hpq _ _
      _ ≤ schatten p A * (3 * q * 1) :=
        mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hB (by linarith))) (schatten_nonneg _ _)
      _ = _ := by dsimp [q]; ring

end Interpolation


/-! ## Finite averaging -/

private def upperCorner (A : CMatrix ι) : CMatrix (ι ⊕ ι) := fromBlocks 0 A 0 0

private theorem schatten_upperCorner {p : ℝ} (hp : 0 < p) (A : CMatrix ι) :
    schatten p (upperCorner A) = schatten p A := by
  rw [schatten_roots, schatten_roots]
  have h : (upperCorner A)ᴴ * upperCorner A = fromBlocks (0 : CMatrix ι) 0 0 (Aᴴ * A) := by
    simp [upperCorner, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
  rw [h, Matrix.charpoly_fromBlocks_zero₂₁, Polynomial.roots_mul
    (mul_ne_zero (Matrix.charpoly_monic _).ne_zero (Matrix.charpoly_monic _).ne_zero)]
  rw [Matrix.charpoly_zero, Polynomial.roots_X_pow, Multiset.map_add, Multiset.sum_add]
  have hz (k : ℕ) :
      (Multiset.map (fun z : ℂ => (Real.sqrt z.re) ^ p) (k • ({0} : Multiset ℂ))).sum = 0 := by
    induction k with
    | zero => simp
    | succ k ih => simp [succ_nsmul, ih, Real.zero_rpow hp.ne']
  rw [hz, zero_add]

private def stepSign (r t : ℝ) : ℂ := if t ≤ r then 1 else -1

private def thresholdSchur (a b : ι → ℝ) (t : ℝ) (A : CMatrix ι) : CMatrix ι :=
  Matrix.of fun i j => stepSign (a i / (a i + b j)) t * A i j

private def scoreWithTieBreak (a b : ι → ℝ) (t : ℝ) (x : ι ⊕ ι) :
    Lex (ℝ × Lex (ι ⊕ ι)) :=
  toLex (x.elim (fun i => (1 - t) * a i) (fun j => t * b j), toLex x.swap)

omit [Fintype ι] [DecidableEq ι] in
private theorem scoreWithTieBreak_injective (a b : ι → ℝ) (t : ℝ) :
    Function.Injective (scoreWithTieBreak a b t) := by
  intro i j h
  have ht := congrArg (fun z : Lex (ℝ × Lex (ι ⊕ ι)) => (ofLex (ofLex z).2).swap) h
  simpa [scoreWithTieBreak] using ht

omit [Fintype ι] [DecidableEq ι] in
private theorem score_sign [LinearOrder ι] (a b : ι → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (t : ℝ) (i j : ι) :
    orderSign (scoreWithTieBreak a b t (.inl i)) (scoreWithTieBreak a b t (.inr j)) =
      stepSign (a i / (a i + b j)) t := by
  have hden : 0 < a i + b j := add_pos (ha i) (hb j)
  have hcompare :
      scoreWithTieBreak a b t (.inl i) < scoreWithTieBreak a b t (.inr j) ↔
        a i / (a i + b j) < t := by
    rw [div_lt_iff₀ hden]
    simp only [scoreWithTieBreak, Prod.Lex.toLex_lt_toLex, Sum.elim_inl, Sum.elim_inr, Sum.swap_inl,
      Sum.swap_inr, Sum.Lex.not_inr_lt_inl, and_false, or_false]
    constructor <;> intro h <;> linarith
  have hcompare' :
      scoreWithTieBreak a b t (.inr j) < scoreWithTieBreak a b t (.inl i) ↔
        t ≤ a i / (a i + b j) := by
    rw [le_div_iff₀ hden]
    simp only [scoreWithTieBreak, Prod.Lex.toLex_lt_toLex, Sum.elim_inl, Sum.elim_inr, Sum.swap_inl,
      Sum.swap_inr, Sum.Lex.inl_lt_inr, and_true, ← le_iff_lt_or_eq]
    constructor <;> intro h <;> linarith
  by_cases h : t ≤ a i / (a i + b j)
  · simp [orderSign, stepSign, hcompare, hcompare', h, not_lt_of_ge h]
  · simp [orderSign, stepSign, hcompare, h, lt_of_not_ge h]

private theorem threshold_bound [LinearOrder ι] (a b : ι → ℝ) (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) (t : ℝ) {p : ℝ} (hp : 1 < p) (A : CMatrix ι) :
    schatten p (thresholdSchur a b t A) ≤
      (if 2 ≤ p then 3 * p else 3 * p / (p - 1)) * schatten p A := by
  have hcorner : upperCorner (thresholdSchur a b t A) =
      signSchur (scoreWithTieBreak a b t) (upperCorner A) := by
    ext i j
    cases i <;> cases j <;> simp [upperCorner, thresholdSchur, signSchur, score_sign a b ha hb]
  have h := signSchur_bound (scoreWithTieBreak a b t) (scoreWithTieBreak_injective a b t) hp
    (upperCorner A)
  rwa [← hcorner, schatten_upperCorner (by linarith), schatten_upperCorner (by linarith)] at h

/-- A finite average of the sign steps with breakpoints (r_i). -/
private theorem norm_step_average {κ : Type*} [Fintype κ] [DecidableEq κ]
    (w : κ → ℂ) (C : ℝ) (L : ℝ) (r : κ → ℝ)
    (hL : 0 ≤ L) (hr₀ : ∀ i, 0 ≤ r i) (hrL : ∀ i, r i ≤ L)
    (hbound : ∀ t, 0 < t → ‖∑ i, stepSign (r i) t * w i‖ ≤ C) :
    ‖∑ i, ((2 * r i - L : ℝ) : ℂ) * w i‖ ≤ L * C := by
  suffices h : ∀ s : Finset κ, ∀ L : ℝ, ∀ r : κ → ℝ, 0 ≤ L → (∀ i, 0 ≤ r i) →
      (∀ i, r i ≤ L) → (∀ i, 0 < r i → i ∈ s) →
      (∀ t, 0 < t → ‖∑ i, stepSign (r i) t * w i‖ ≤ C) →
      ‖∑ i, ((2 * r i - L : ℝ) : ℂ) * w i‖ ≤ L * C from
    h univ L r hL hr₀ hrL (fun _ _ => mem_univ _) hbound
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro L r hL hr₀ hrL hs hbound
    by_cases hex : ∃ i, 0 < r i
    · let tset : Finset κ := univ.filter (fun i => 0 < r i)
      have htset : tset.Nonempty := by obtain ⟨i, hi⟩ := hex; exact ⟨i, by simp [tset, hi]⟩
      obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image tset r htset
      let m := r i₀
      have hm : 0 < m := (mem_filter.mp hi₀).2
      have hmL : m ≤ L := hrL _
      have hmin' (i : κ) (hi : 0 < r i) : m ≤ r i := hmin i (by simp [tset, hi])
      let r' (i : κ) := max (r i - m) 0
      have hr' (i : κ) : 0 ≤ r' i := le_max_right _ _
      have hr'L (i : κ) : r' i ≤ L - m := max_le (sub_le_sub_right (hrL i) m) (by linarith)
      have hs' (i : κ) (hi : 0 < r' i) : i ∈ s.erase i₀ := by
        have hlt : m < r i := by simpa [r', lt_max_iff, sub_pos] using hi
        refine mem_erase.mpr ⟨?_, hs i (hm.trans hlt)⟩
        intro he
        subst i
        exact lt_irrefl _ hlt
      have hbound' (t : ℝ) (ht : 0 < t) : ‖∑ i, stepSign (r' i) t * w i‖ ≤ C := by
        have hstep (i : κ) : t ≤ r' i ↔ t + m ≤ r i := by
          change t ≤ max (r i - m) 0 ↔ t + m ≤ r i
          rw [le_max_iff, or_iff_left ht.not_ge, le_sub_iff_add_le]
        simpa only [stepSign, hstep] using hbound (t + m) (add_pos ht hm)
      have hrec := ih (s.erase i₀) (Finset.erase_ssubset (hs i₀ hm))
        (L - m) r' (sub_nonneg.mpr hmL) hr' hr'L hs' hbound'
      have he :
          (∑ i, ((2 * r i - L : ℝ) : ℂ) * w i) =
            (m : ℂ) * (∑ i, stepSign (r i) m * w i) +
              ∑ i, ((2 * r' i - (L - m) : ℝ) : ℂ) * w i := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : 0 < r i
        · have hh := hmin' i hi
          simp [stepSign, hh, r']
          ring
        · have hz : r i = 0 := le_antisymm (le_of_not_gt hi) (hr₀ i)
          simp [stepSign, hz, hm.not_ge, r', max_eq_right (by linarith : -m ≤ 0)]
          ring
      rw [he]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm.le]
      calc
        _ ≤ m * C + (L - m) * C := add_le_add (mul_le_mul_of_nonneg_left (hbound m hm) hm.le) hrec
        _ = _ := by ring
    · have hz (i : κ) : r i = 0 := le_antisymm (le_of_not_gt (fun h => hex ⟨i, h⟩)) (hr₀ i)
      have hb := hbound 1 (by norm_num)
      simp_rw [hz, stepSign, if_neg (by norm_num : ¬ (1 : ℝ) ≤ 0)] at hb
      simp_rw [hz, mul_zero, zero_sub, ofReal_neg]
      rw [← Finset.mul_sum, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL]
      simpa using mul_le_mul_of_nonneg_left hb hL

private theorem davies_bound {n : ℕ} (a b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (A : CMatrix (Fin n)) {p : ℝ} (hp : 1 < p) :
    schatten p (davies a b A) ≤ (if 2 ≤ p then 3 * p else 3 * p / (p - 1)) * schatten p A := by
  let q := p / (p - 1)
  let K := if 2 ≤ p then 3 * p else 3 * p / (p - 1)
  have hpq : p.HolderConjugate q := conjExponent p hp
  obtain ⟨B, hB, hnorm⟩ := trace_norming hpq (davies a b A)
  let g (t : ℝ) := (thresholdSchur a b t A * B).trace
  have hnorm' (t : ℝ) : ‖g t‖ ≤ K * schatten p A := by
    have ht := threshold_bound a b ha hb t hp A
    refine (trace_holder hpq _ _).trans ?_
    calc
      _ ≤ schatten p (thresholdSchur a b t A) * 1 :=
        mul_le_mul_of_nonneg_left hB (schatten_nonneg _ _)
      _ ≤ _ := by simpa [K] using ht
  let r (ij : Fin n × Fin n) := a ij.1 / (a ij.1 + b ij.2)
  let w (ij : Fin n × Fin n) := A ij.1 ij.2 * B ij.2 ij.1
  have hr₀ (ij : Fin n × Fin n) : 0 ≤ r ij :=
    div_nonneg (ha _).le (add_pos (ha _) (hb _)).le
  have hr₁ (ij : Fin n × Fin n) : r ij ≤ 1 :=
    (div_le_one (add_pos (ha _) (hb _))).mpr (by linarith [hb ij.2])
  have hstep (t : ℝ) (_ : 0 < t) : ‖∑ ij, stepSign (r ij) t * w ij‖ ≤ K * schatten p A := by
    simpa [g, r, w, Fintype.sum_prod_type, thresholdSchur, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, mul_assoc] using hnorm' t
  have hh := norm_step_average w (K * schatten p A) 1 r zero_le_one hr₀ hr₁ hstep
  have he :
      (∑ ij, ((2 * r ij - 1 : ℝ) : ℂ) * w ij) = (davies a b A * B).trace := by
    simp only [Fintype.sum_prod_type, davies, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.of_apply, r, w]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_assoc]
    congr 2
    have hr : 2 * (a i / (a i + b j)) - 1 = (a i - b j) / (a i + b j) := by
      field_simp [(add_pos (ha i) (hb j)).ne']
      ring
    rw [hr]
  rw [hnorm, ← he]
  simpa [K] using hh

end OMA.S_mo_361164

theorem OMA.solution : type_of% @OMA.S_mo_361164.main := by
  refine ⟨3, by norm_num, ?_⟩
  intro n _ a b ha hb A p hp
  exact OMA.S_mo_361164.davies_bound a b ha hb A hp
