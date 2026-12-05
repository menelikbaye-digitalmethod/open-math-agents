import OMAReductions.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_isLeast_R1_H1_R1_H2_R1
import Mathlib

/-!
Degree-three cyclicity in the Kummer presentation.

The exact leaf is H3 of the merged Left to Solve reduction #19578 by @Alewawa.
The division-algebra argument uses the trace pairing in Haile and Knus,
On Division Algebras of Degree 3 with Involution, Proposition 1 and the remark
after Theorem 3.
-/

namespace CubicSplit

open scoped BigOperators

theorem span_of_qcomm {F A : Type*} [Field F] [Ring A] [Nontrivial A] [Algebra F A]
    [FiniteDimensional F A] {ζ : F} (hζ : IsPrimitiveRoot ζ 3)
    (hdim : Module.finrank F A = 9) {u v : Aˣ}
    (hq : (v : A) * (u : A) = algebraMap F A ζ * ((u : A) * (v : A))) :
    Submodule.span F (Set.range (fun ij : Fin 3 × Fin 3 =>
      (u : A) ^ (ij.1 : ℕ) * (v : A) ^ (ij.2 : ℕ))) = ⊤ := by
  let conj (a : Aˣ) : A ≃ₐ[F] A := MulSemiringAction.toAlgEquiv F A (ConjAct.toConjAct a)
  have conj_apply (a : Aˣ) (x : A) : conj a x = (a : A) * x * (↑a⁻¹ : A) := rfl
  have hvu : conj v (u : A) = ζ • (u : A) := by
    rw [conj_apply, hq, mul_assoc, Units.mul_inv_cancel_right, Algebra.smul_def]
  have huv : conj u⁻¹ (v : A) = ζ • (v : A) := by
    rw [conj_apply, inv_inv, mul_assoc, hq, ← Algebra.smul_def, mul_smul_comm,
      ← mul_assoc, Units.inv_mul, one_mul]
  have huu : conj u⁻¹ (u : A) = (u : A) := by
    simp [conj_apply]
  have hpow : Function.Injective (fun i : Fin 3 => ζ ^ (i : ℕ)) :=
    fun i j hij => Fin.ext (hζ.pow_inj i.isLt j.isLt hij)
  have hu_indep : LinearIndependent F (fun i : Fin 3 => (u : A) ^ (i : ℕ)) := by
    apply Module.End.eigenvectors_linearIndependent' (conj v).toLinearEquiv.toLinearMap _ hpow
    intro i
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, (u.isUnit.pow _).ne_zero⟩
    change conj v ((u : A) ^ (i : ℕ)) = _
    rw [map_pow, hvu, smul_pow]
  let monomial (ij : Fin 3 × Fin 3) : A := (u : A) ^ (ij.1 : ℕ) * (v : A) ^ (ij.2 : ℕ)
  have hlin : LinearIndependent F monomial := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let component (j : Fin 3) : A := ∑ i : Fin 3, c (i, j) • monomial (i, j)
    let f : Module.End F A := (conj u⁻¹).toLinearEquiv.toLinearMap
    have hcomponent (j : Fin 3) : component j ∈ f.eigenspace (ζ ^ (j : ℕ)) := by
      apply Submodule.sum_mem
      intro i _
      apply Submodule.smul_mem _ _
      apply Module.End.mem_eigenspace_iff.mpr
      change conj u⁻¹ ((u : A) ^ (i : ℕ) * (v : A) ^ (j : ℕ)) = _
      rw [map_mul, map_pow, map_pow, huu, huv, smul_pow, mul_smul_comm]
    have hzero (j : Fin 3) : component j = 0 := by
      refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
        (f.eigenspaces_iSupIndep.comp hpow) Finset.univ component
        (fun j _ => hcomponent j) ?_ j (Finset.mem_univ _)
      rw [Fintype.sum_prod_type_right] at hc
      exact hc
    rintro ⟨i, j⟩
    apply (Fintype.linearIndependent_iff.mp hu_indep) (fun i => c (i, j)) ?_ i
    apply (v.isUnit.pow (j : ℕ)).mul_left_inj.mp
    rw [zero_mul, Finset.sum_mul]
    simpa only [component, monomial, smul_mul_assoc] using hzero j
  exact hlin.span_eq_top_of_card_eq_finrank' (by simp [hdim])

theorem matrix_generators {F : Type*} [Field F] {ζ : F} (hζ : IsPrimitiveRoot ζ 3) :
    ∃ (u v : (Matrix (Fin 3) (Fin 3) F)ˣ),
      (u : Matrix (Fin 3) (Fin 3) F) ^ 3 = 1 ∧
      (v : Matrix (Fin 3) (Fin 3) F) ^ 3 = 1 ∧
      (v : Matrix (Fin 3) (Fin 3) F) * (u : Matrix (Fin 3) (Fin 3) F) =
        algebraMap F (Matrix (Fin 3) (Fin 3) F) ζ *
          ((u : Matrix (Fin 3) (Fin 3) F) * (v : Matrix (Fin 3) (Fin 3) F)) := by
  let diag (i : Fin 3) : F := ζ ^ (i : ℕ)
  let shift := finRotate 3
  let U : Matrix (Fin 3) (Fin 3) F := Matrix.diagonal diag
  let V : Matrix (Fin 3) (Fin 3) F := shift.permMatrix F
  have hU : U ^ 3 = 1 := by
    change Matrix.diagonal diag ^ 3 = 1
    rw [Matrix.diagonal_pow, ← Matrix.diagonal_one]
    apply congrArg Matrix.diagonal
    funext i
    change (ζ ^ (i : ℕ)) ^ 3 = 1
    rw [← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hV : V ^ 3 = 1 := by
    have hshift : shift ^ 3 = 1 := by
      ext i
      fin_cases i <;> decide
    change shift.permMatrix F ^ 3 = 1
    rw [pow_succ', pow_two, ← Matrix.permMatrix_mul, ← Matrix.permMatrix_mul,
      ← pow_two, ← pow_succ, hshift, Matrix.permMatrix_one]
  refine ⟨Units.ofPowEqOne U 3 hU (by decide), Units.ofPowEqOne V 3 hV (by decide), hU, hV, ?_⟩
  have hdiag (i : Fin 3) : diag (shift i) = ζ * diag i := by
    fin_cases i
    · change ζ ^ 1 = ζ * ζ ^ 0
      simp
    · change ζ ^ 2 = ζ * ζ ^ 1
      rw [pow_succ']
    · change ζ ^ 0 = ζ * ζ ^ 2
      rw [← pow_succ', pow_zero, hζ.pow_eq_one]
  change V * U = algebraMap F (Matrix (Fin 3) (Fin 3) F) ζ * (U * V)
  rw [← Algebra.smul_def]
  ext i j
  simp only [U, V, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_some_iff]
  by_cases h : j = shift i
  · subst j
    simp [hdiag i, smul_eq_mul]
  · simp [Ne.symm h]

end CubicSplit

/-
The two kernel choices follow D. E. Haile and M.-A. Knus, *On division algebras
of degree 3 with involution*, Proposition 1 and Remark (2) after Theorem 3.
Their reference [H2] gives the original argument without involution. Here the
trace is computed in the left regular representation and in a cubic subfield.
-/

namespace CubicTrace

open Module Polynomial

variable {F D : Type*} [Field F] [DivisionRing D] [Algebra F D]

/-- Trace of the left regular representation of an algebra over a field. -/
noncomputable def regularTrace (F D : Type*) [Field F] [DivisionRing D] [Algebra F D] :
    D →ₗ[F] F :=
  (LinearMap.trace F D).comp (Algebra.lmul F D).toLinearMap

private theorem regularTrace_scalar [FiniteDimensional F D] (a : F) :
    regularTrace F D (algebraMap F D a) = (finrank F D : F) * a := by
  have h : regularTrace F D 1 = (finrank F D : F) := by
    change (LinearMap.trace F D) (Algebra.lmul F D 1) = _
    rw [map_one, LinearMap.trace_one]
  rw [Algebra.algebraMap_eq_smul_one, map_smul, h, smul_eq_mul, mul_comm]

theorem adjoin_finrank_three [Algebra.IsCentral F D] [FiniteDimensional F D]
    (hD : finrank F D = 9) {x : D} (hx : x ∉ Set.range (algebraMap F D)) :
    finrank F (Algebra.adjoin F {x}) = 3 := by
  let K := Algebra.adjoin F {x}
  let : Field K := fieldOfFiniteDimensional F K
  have hdiv : finrank F K ∣ 9 := hD ▸ Module.finrank_dvd_finrank_right F K D
  have h₁ : finrank F K ≠ 1 := by
    intro h
    have hb : (⊥ : Subalgebra F D) = K :=
      Subalgebra.eq_of_le_of_finrank_eq bot_le (Subalgebra.finrank_bot.trans h.symm)
    apply hx
    change x ∈ (⊥ : Subalgebra F D)
    rw [hb]
    exact Algebra.self_mem_adjoin_singleton F x
  have h₉ : finrank F K ≠ 9 := by
    intro h
    have htop : K.toSubmodule = ⊤ := Submodule.eq_top_of_finrank_eq (h.trans hD.symm)
    apply hx
    apply Algebra.IsCentral.out (K := F)
    apply Subalgebra.mem_center_iff.mpr
    intro z
    have hz : z ∈ K.toSubmodule := htop ▸ Submodule.mem_top
    exact (Algebra.commute_of_mem_adjoin_self hz).eq.symm
  change finrank F K = 3
  have hcases : ∀ k : Fin 10, (k : ℕ) ∣ 9 → (k : ℕ) = 1 ∨ (k : ℕ) = 3 ∨ (k : ℕ) = 9 := by decide
  have hbound := Nat.le_of_dvd (by decide : 0 < 9) hdiv
  exact ((hcases ⟨finrank F K, Nat.lt_succ_of_le hbound⟩ hdiv).resolve_left h₁).resolve_right h₉

private theorem nonzero_kernel_of_finrank_lt {V W : Type*} [AddCommGroup V]
    [AddCommGroup W] [Module F V] [Module F W] [FiniteDimensional F W]
    (f : V →ₗ[F] W) (h : finrank F W < finrank F V) : ∃ v, f v = 0 ∧ v ≠ 0 := by
  apply Submodule.exists_mem_ne_zero_of_ne_bot (p := LinearMap.ker f)
  intro hk
  exact (not_le_of_gt h) (LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hk))

private theorem trace_pair_zero [Algebra.IsCentral F D] [FiniteDimensional F D]
    (hD : finrank F D = 9) : ∃ y : D, y ≠ 0 ∧ regularTrace F D y = 0 ∧
      regularTrace F D y⁻¹ = 0 := by
  classical
  have hex : ∃ t : D, t ∉ Set.range (algebraMap F D) := by
    by_contra! h
    have hbij : Function.Bijective (algebraMap F D) := ⟨(algebraMap F D).injective, h⟩
    have hone := (Algebra.finrank_eq_one_iff_bijective_algebraMap (F := F) (E := D)).2 hbij
    omega
  obtain ⟨t, ht⟩ := hex
  let K := Algebra.adjoin F {t}
  let : Field K := fieldOfFiniteDimensional F K
  have hK : finrank F K = 3 := adjoin_finrank_three hD ht
  let pairing : D →ₗ[F] (K →ₗ[F] F) :=
    { toFun := fun d ↦ (regularTrace F D).comp ((LinearMap.mulRight F d).comp K.val.toLinearMap)
      map_add' := by intro a b; ext l; simp [mul_add]
      map_smul' := by intro a b; ext l; simp }
  obtain ⟨d, hd, hd₀⟩ := nonzero_kernel_of_finrank_lt pairing (by
    rw [show finrank F (K →ₗ[F] F) = finrank F K from Subspace.dual_finrank_eq, hK, hD]
    decide)
  let q : K →ₗ[F] F := (regularTrace F D).comp ((LinearMap.mulLeft F d⁻¹).comp K.val.toLinearMap)
  obtain ⟨l, hl, hl₀⟩ := nonzero_kernel_of_finrank_lt q (by simp [hK])
  have hlD : (l : D) ≠ 0 := fun h ↦ hl₀ (Subtype.ext h)
  refine ⟨d⁻¹ * l, mul_ne_zero (inv_ne_zero hd₀) hlD, hl, ?_⟩
  have hh := LinearMap.congr_fun hd l⁻¹
  change regularTrace F D (↑(l⁻¹ : K) * d) = 0 at hh
  have hmap : ↑(l⁻¹ : K) = (l : D)⁻¹ := map_inv₀ K.val.toRingHom l
  rw [mul_inv_rev, inv_inv, ← hmap]
  exact hh

/-- On a commutative subfield, each diagonal coefficient of left multiplication
occurs once for every basis vector of the division algebra over the subfield. -/
private theorem regularTrace_adjoin [FiniteDimensional F D] (hD : finrank F D = 9)
    {x : D} (hK : finrank F (Algebra.adjoin F {x}) = 3) (a : Algebra.adjoin F {x}) :
    regularTrace F D (a : D) = 3 * Algebra.trace F (Algebra.adjoin F {x}) a := by
  classical
  let K := Algebra.adjoin F {x}
  let : Field K := fieldOfFiniteDimensional F K
  let : FiniteDimensional K D := Module.Finite.of_restrictScalars_finite F K D
  have hmul := Module.finrank_mul_finrank F K D
  change finrank F K = 3 at hK
  rw [hK, hD] at hmul
  have hc : finrank K D = 3 := by omega
  let b := Module.finBasis F K
  let c := Module.finBasis K D
  have diag (i : Fin (finrank F K)) (j : Fin (finrank K D)) :
      Algebra.leftMulMatrix (b.smulTower c) (a : D) (i, j) (i, j) =
        Algebra.leftMulMatrix b a i i := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul,
      Basis.smulTower_repr, Basis.smulTower_apply]
    change b.repr (c.repr (a • (b i • c j)) j) i = b.repr (a * b i) i
    simp [smul_smul]
  change LinearMap.trace F D (Algebra.lmul F D (a : D)) = _
  rw [LinearMap.trace_eq_matrix_trace F (b.smulTower c), ← Algebra.leftMulMatrix_apply,
    Algebra.trace_eq_matrix_trace b, Matrix.trace, Matrix.trace, Fintype.sum_prod_type]
  simp only [Matrix.diag_apply, diag, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    hc, nsmul_eq_mul, Nat.cast_ofNat, Finset.mul_sum]

private theorem cube_scalar_of_trace_pair {K : Type*} [Field K] [Algebra F K]
    [FiniteDimensional F K] (hK : finrank F K = 3) {x : K} (hx : x ≠ 0)
    (ht : Algebra.trace F K x = 0) (hi : Algebra.trace F K x⁻¹ = 0) :
    ∃ a : F, x ^ 3 = algebraMap F K a := by
  classical
  let b := Module.finBasisOfFinrankEq F K hK
  let m := Algebra.leftMulMatrix b
  have ht' : (m x).trace = 0 := (Algebra.trace_eq_matrix_trace b x).symm.trans ht
  have hi' : (m x⁻¹).trace = 0 := (Algebra.trace_eq_matrix_trace b x⁻¹).symm.trans hi
  have hmi : (m x⁻¹)⁻¹ = m x := Matrix.inv_eq_left_inv (by rw [← map_mul, mul_inv_cancel₀ hx, map_one])
  have hmUnit : IsUnit (m x⁻¹) := (isUnit_iff_ne_zero.mpr (inv_ne_zero hx)).map m
  have hc₂ : (m x).charpoly.coeff 2 = 0 := by
    simpa [Matrix.trace_eq_neg_charpoly_coeff] using ht'
  have hc₁ : (m x).charpoly.coeff 1 = 0 := by
    have hur := Matrix.charpoly_inv (m x⁻¹) hmUnit
    rw [hmi] at hur
    rw [hur, Fintype.card_fin, show (-1 : F[X]) ^ 3 = -1 by ring,
      neg_one_mul, neg_mul, Polynomial.coeff_neg, Polynomial.coeff_C_mul,
      Matrix.coeff_charpolyRev_eq_neg_trace, hi']
    simp
  have hpol : (m x).charpoly = X ^ 3 + C ((m x).charpoly.coeff 0) := by
    calc
      _ = _ := (m x).charpoly_monic.as_sum
      _ = _ := by simp [Matrix.charpoly_natDegree_eq_dim, Finset.sum_range_succ, hc₂, hc₁]
  have hz : aeval x (m x).charpoly = 0 := by
    change aeval x (LinearMap.toMatrix b b (Algebra.lmul F K x)).charpoly = 0
    rw [LinearMap.charpoly_toMatrix, Algebra.aeval_self_charpoly_lmul]
  rw [hpol] at hz
  refine ⟨-((m x).charpoly.coeff 0), ?_⟩
  simpa using (eq_neg_of_add_eq_zero_left (by simpa using hz) :
    x ^ 3 = -(algebraMap F K ((m x).charpoly.coeff 0)))

/-- A central division algebra of dimension nine in characteristic zero has a
non-scalar element with nonzero scalar cube. -/
theorem exists_cube_scalar_nonscalar [CharZero F] [Algebra.IsCentral F D] [FiniteDimensional F D]
    (hD : Module.finrank F D = 9) :
    ∃ (u : D) (a : Fˣ), u ∉ Set.range (algebraMap F D) ∧ u ^ 3 = algebraMap F D (a : F) := by
  obtain ⟨y, hy, ht, hi⟩ := trace_pair_zero (F := F) hD
  have hns : y ∉ Set.range (algebraMap F D) := by
    rintro ⟨a, rfl⟩
    have ha : (9 : F) * a = 0 := by simpa only [regularTrace_scalar, hD, Nat.cast_ofNat] using ht
    have ha₀ := (mul_eq_zero.mp ha).resolve_left (by norm_num)
    exact hy (ha₀ ▸ map_zero _)
  let K := Algebra.adjoin F {y}
  let : Field K := fieldOfFiniteDimensional F K
  have hK : finrank F K = 3 := adjoin_finrank_three hD hns
  let z : K := ⟨y, Algebra.self_mem_adjoin_singleton F y⟩
  have htr (a : K) (ha : regularTrace F D (a : D) = 0) : Algebra.trace F K a = 0 := by
    have h := (regularTrace_adjoin hD hK a).symm.trans ha
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have hzi : (↑(z⁻¹ : K) : D) = y⁻¹ := map_inv₀ K.val.toRingHom z
  obtain ⟨a, ha⟩ := cube_scalar_of_trace_pair hK
    (show z ≠ 0 from fun h ↦ hy (congrArg Subtype.val h)) (htr z ht)
    (htr z⁻¹ (hzi.symm ▸ hi))
  have hpow : y ^ 3 = algebraMap F D a := by
    simpa [z] using congrArg K.val ha
  have ha₀ : a ≠ 0 := by
    rintro rfl
    exact pow_ne_zero 3 hy (hpow.trans (map_zero _))
  exact ⟨y, Units.mk0 a ha₀, hns, hpow⟩


end CubicTrace

namespace DegreeThreeCyclicity

private theorem eigenvectorOfCube {F D : Type*} [Field F] [DivisionRing D] [Algebra F D]
    {ζ : F} (hζ : IsPrimitiveRoot ζ 3) (f : D ≃ₐ[F] D)
    (hcube : ∀ x, f (f (f x)) = x) (hnontrivial : ∃ x, f x ≠ x) :
    ∃ v : D, v ≠ 0 ∧ f v = ζ • v := by
  obtain ⟨x, hx⟩ := hnontrivial
  let w := f x - x
  have hw : w ≠ 0 := sub_ne_zero.mpr hx
  have hwSum : f (f w) + f w + w = 0 := by
    simp only [w, map_sub, hcube]
    abel
  have hwSecond : f (f w) = -f w - w := by
    calc
      f (f w) = (f (f w) + f w + w) - f w - w := by abel
      _ = -f w - w := by simp [hwSum]
  have hzSum : -(1 : F) - ζ ^ 2 = ζ := by
    have hs := hζ.geom_sum_eq_zero (by decide)
    norm_num [Finset.sum_range_succ] at hs
    linear_combination -hs
  have hzMul : ζ * ζ ^ 2 = 1 := by rw [← pow_succ', hζ.pow_eq_one]
  let y := f w - (ζ ^ 2) • w
  by_cases hy : y = 0
  · have hwEig : f w = (ζ ^ 2) • w := sub_eq_zero.mp hy
    have hzInv : (ζ ^ 2)⁻¹ = ζ := inv_eq_of_mul_eq_one_left hzMul
    refine ⟨w⁻¹, inv_ne_zero hw, ?_⟩
    rw [map_inv₀, hwEig, Algebra.smul_def, mul_inv_rev, ← map_inv₀, hzInv, Algebra.smul_def]
    exact (Algebra.commutes ζ w⁻¹).symm
  · refine ⟨y, hy, ?_⟩
    change f (f w - (ζ ^ 2) • w) = ζ • (f w - (ζ ^ 2) • w)
    rw [map_sub, map_smul, hwSecond, smul_sub, smul_smul, hzMul, one_smul]
    calc
      -f w - w - ζ ^ 2 • f w = (-(1 : F) - ζ ^ 2) • f w - w := by module
      _ = ζ • f w - w := by rw [hzSum]

private theorem fromScalarCube {F D : Type*} [Field F] [DivisionRing D] [Algebra F D]
    [Algebra.IsCentral F D] {ζ : F} (hζ : IsPrimitiveRoot ζ 3)
    (span_of_qcomm : ∀ {u v : Dˣ},
      (v : D) * (u : D) = algebraMap F D ζ * ((u : D) * (v : D)) →
      Submodule.span F (Set.range (fun ij : Fin 3 × Fin 3 =>
        (u : D) ^ (ij.1 : ℕ) * (v : D) ^ (ij.2 : ℕ))) = ⊤)
    {u : D} {a : Fˣ} (hu : u ^ 3 = algebraMap F D (a : F))
    (huc : u ∉ Set.range (algebraMap F D)) :
    ∃ (b : Fˣ) (v : D),
      v ^ 3 = algebraMap F D (b : F) ∧
      v * u = algebraMap F D ζ * (u * v) ∧
      Submodule.span F (Set.range (fun ij : Fin 3 × Fin 3 =>
        u ^ (ij.1 : ℕ) * v ^ (ij.2 : ℕ))) = ⊤ := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact huc ⟨0, map_zero _⟩
  let f := MulSemiringAction.toAlgEquiv F D (ConjAct.toConjAct (Units.mk0 u hu0)⁻¹)
  have hf (z : D) : f z = u⁻¹ * z * u := rfl
  have htriple (z : D) : f (f (f z)) = z := by
    calc
      f (f (f z)) = (u⁻¹)^3 * z * u^3 := by
        simp only [hf, pow_succ, pow_zero, one_mul]
        noncomm_ring
      _ = algebraMap F D (a : F)⁻¹ * z * algebraMap F D (a : F) := by
        rw [inv_pow, hu, ← map_inv₀]
      _ = z := by
        rw [Algebra.commutes (a : F)⁻¹ z, mul_assoc, ← map_mul,
          inv_mul_cancel₀ a.ne_zero, map_one, mul_one]
  have hmove : ∃ z : D, f z ≠ z := by
    by_contra! hfixed
    apply huc
    have hc : u ∈ Subalgebra.center F D := by
      apply Subalgebra.mem_center_iff.mpr
      intro z
      have hz := congrArg (u * ·) (hfixed z)
      simpa [hf, ← mul_assoc, hu0] using hz
    obtain ⟨c, hc'⟩ := (Algebra.IsCentral.mem_center_iff (K := F)).mp hc
    exact ⟨c, hc'.symm⟩
  obtain ⟨v, hv0, hEig⟩ := eigenvectorOfCube hζ f htriple hmove
  have hq : v * u = algebraMap F D ζ * (u * v) := by
    calc
      v * u = u * f v := by simp [hf, ← mul_assoc, hu0]
      _ = ζ • (u * v) := by rw [hEig, mul_smul_comm]
      _ = algebraMap F D ζ * (u * v) := Algebra.smul_def _ _
  have hspan : Submodule.span F (Set.range (fun ij : Fin 3 × Fin 3 =>
        u ^ (ij.1 : ℕ) * v ^ (ij.2 : ℕ))) = ⊤ :=
    span_of_qcomm (u := Units.mk0 u hu0) (v := Units.mk0 v hv0) hq
  have hvCubeFixed : f (v ^ 3) = v ^ 3 := by
    rw [map_pow, hEig, smul_pow, hζ.pow_eq_one, one_smul]
  have hvu : Commute (v ^ 3) u := by
    have h := congrArg (u * ·) hvCubeFixed
    change v ^ 3 * u = u * v ^ 3
    simpa [hf, ← mul_assoc, hu0] using h
  have hvv : Commute (v ^ 3) v := (Commute.refl v).pow_left 3
  have hle : Submodule.span F (Set.range (fun ij : Fin 3 × Fin 3 =>
        u ^ (ij.1 : ℕ) * v ^ (ij.2 : ℕ))) ≤
      (Subalgebra.centralizer F ({v ^ 3} : Set D)).toSubmodule := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨ij, rfl⟩
    apply (Subalgebra.mem_centralizer_iff F).mpr
    rintro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact ((hvu.pow_right _).mul_right (hvv.pow_right _)).eq
  have hcentral : v ^ 3 ∈ Subalgebra.center F D := by
    apply Subalgebra.mem_center_iff.mpr
    intro x
    have hx : x ∈ Subalgebra.centralizer F ({v ^ 3} : Set D) :=
      hle (hspan ▸ Submodule.mem_top)
    exact ((Subalgebra.mem_centralizer_iff F).mp hx _ (Set.mem_singleton _)).symm
  obtain ⟨b, hb⟩ := (Algebra.IsCentral.mem_center_iff (K := F)).mp hcentral
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact pow_ne_zero 3 hv0 (by simpa using hb)
  exact ⟨Units.mk0 b hb0, v, hb, hq, hspan⟩

end DegreeThreeCyclicity

/-
The statement H3 is copied from reduction #19578 by @Alewawa.
This file checks the Wedderburn–Artin cases against that exact statement.
-/

namespace DegreeThreeCyclicity

-- From FormalConjecturesForMathlib/FieldTheory/MvRatFunc/Defs.lean (Apache-2.0).
abbrev MvRatFunc (σ K : Type*) [CommRing K] := FractionRing (MvPolynomial σ K)

def H3 : Prop :=
  let F := MvRatFunc (Fin 2) ℂ
  ∀ (ζ : F), IsPrimitiveRoot ζ 3 →
    ∀ B : CSA.{0, 0} F, Module.finrank F B = 9 →
      ∃ (a b : Fˣ) (u v : B),
        u ^ 3 = algebraMap F B (a : F) ∧
        v ^ 3 = algebraMap F B (b : F) ∧
        v * u = algebraMap F B ζ * (u * v) ∧
        Submodule.span F (Set.range (fun ij : Fin 3 × Fin 3 =>
          u ^ (ij.1 : ℕ) * v ^ (ij.2 : ℕ))) = ⊤

def HasGenerators {F A : Type*} [Field F] [Ring A] [Algebra F A] (ζ : F) : Prop :=
  ∃ (a b : Fˣ) (u v : A),
    u ^ 3 = algebraMap F A (a : F) ∧
    v ^ 3 = algebraMap F A (b : F) ∧
    v * u = algebraMap F A ζ * (u * v) ∧
    Submodule.span F (Set.range (fun ij : Fin 3 × Fin 3 =>
      u ^ (ij.1 : ℕ) * v ^ (ij.2 : ℕ))) = ⊤

private theorem transport {F A B : Type*} [Field F] [Ring A] [Ring B] [Algebra F A]
    [Algebra F B] (e : A ≃ₐ[F] B) {ζ : F} (h : HasGenerators (A := A) ζ) :
    HasGenerators (A := B) ζ := by
  obtain ⟨a, b, u, v, hu, hv, hcomm, hspan⟩ := h
  refine ⟨a, b, e u, e v, ?_, ?_, ?_, ?_⟩
  · simpa only [map_pow, e.commutes] using congrArg e hu
  · simpa only [map_pow, e.commutes] using congrArg e hv
  · simpa only [map_mul, e.commutes] using congrArg e hcomm
  · have hrange : (Set.range fun ij : Fin 3 × Fin 3 =>
        e u ^ (ij.1 : ℕ) * e v ^ (ij.2 : ℕ)) =
        e.toLinearEquiv.toLinearMap '' (Set.range fun ij : Fin 3 × Fin 3 =>
          u ^ (ij.1 : ℕ) * v ^ (ij.2 : ℕ)) := by
      rw [← Set.range_comp]
      congr 1
      funext ij
      simp
    rw [hrange, ← Submodule.map_span, hspan, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr e.surjective

private theorem matrixSize {n d : ℕ} (hn : n ≠ 0) (hdim : 9 = n * n * d) :
    n = 1 ∨ n = 3 := by
  have hsq : n * n ≤ 9 := Nat.le_of_dvd (by decide) ⟨d, hdim⟩
  have hnle : n ≤ 3 := by nlinarith
  interval_cases n <;> simp_all
  omega

private def oneMatrixEquiv (F D : Type*) [Field F] [Ring D] [Algebra F D] :
    Matrix (Fin 1) (Fin 1) D ≃ₐ[F] D where
  toFun M := M 0 0
  invFun x := Matrix.of fun _ _ => x
  left_inv M := by
    ext i j
    fin_cases i
    fin_cases j
    rfl
  right_inv _ := rfl
  map_mul' M N := by simp [Matrix.mul_apply]
  map_add' _ _ := rfl
  commutes' a := by simp [Matrix.algebraMap_eq_diagonal]

private theorem exactConsumer
    (hdivision : ∀ {F D : Type} [Field F] [CharZero F] [DivisionRing D] [Algebra F D]
      [Algebra.IsCentral F D] [FiniteDimensional F D] {ζ : F},
      IsPrimitiveRoot ζ 3 → Module.finrank F D = 9 → HasGenerators (A := D) ζ)
    (hsplit : ∀ {F : Type} [Field F] {ζ : F},
      IsPrimitiveRoot ζ 3 → HasGenerators (A := Matrix (Fin 3) (Fin 3) F) ζ) : H3 := by
  classical
  let F := MvRatFunc (Fin 2) ℂ
  change ∀ (ζ : F), IsPrimitiveRoot ζ 3 → ∀ B : CSA.{0, 0} F,
    Module.finrank F B = 9 → HasGenerators (A := B) ζ
  intro ζ hζ B hB
  have : IsArtinianRing B := IsArtinianRing.of_finite F B
  obtain ⟨n, hn, D, _, _, _, ⟨e⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite F B
  have hd := e.toLinearEquiv.finrank_eq
  simp only [hB, Module.finrank_matrix, Fintype.card_fin] at hd
  rcases matrixSize hn.out hd with rfl | rfl
  · let e' := e.trans (oneMatrixEquiv F D)
    have : Algebra.IsCentral F D := Algebra.IsCentral.of_algEquiv F B D e'
    have hD : Module.finrank F D = 9 := by simpa using hd.symm
    exact transport e'.symm (hdivision hζ hD)
  · have hD : Module.finrank F D = 1 := by omega
    let dIso : F ≃ₐ[F] D := AlgEquiv.ofBijective (Algebra.ofId F D)
      (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hD)
    exact transport (e.trans dIso.symm.mapMatrix).symm (hsplit hζ)

theorem solution : H3 := by
  refine exactConsumer ?_ ?_
  · intro F D _ _ _ _ _ _ ζ hζ hD
    obtain ⟨u, a, huc, hu⟩ := CubicTrace.exists_cube_scalar_nonscalar hD
    obtain ⟨b, v, hv, hq, hspan⟩ :=
      fromScalarCube hζ (CubicSplit.span_of_qcomm hζ hD) hu huc
    exact ⟨a, b, u, v, hu, hv, hq, hspan⟩
  · intro F _ ζ hζ
    obtain ⟨u, v, hu, hv, hq⟩ := CubicSplit.matrix_generators hζ
    have hd : Module.finrank F (Matrix (Fin 3) (Fin 3) F) = 9 := by
      simp [Module.finrank_matrix]
    exact ⟨1, 1, u, v, by simpa using hu, by simpa using hv, hq,
      CubicSplit.span_of_qcomm hζ hd hq⟩

end DegreeThreeCyclicity


theorem OMA.solution : OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_isLeast_R1_H1_R1_H2_R1.H3 := by
  exact DegreeThreeCyclicity.solution
