import OMAStatements.S_mo_360995
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra

namespace OMA.S_mo_360995

open Algebra LaurentPolynomial
open scoped TensorProduct
open Matrix.GeneralLinearGroup (scalar map_scalar center_eq_range_scalar)

private theorem scalar_injective (n : ℕ) [NeZero n] (R : Type) [CommRing R] :
    Function.Injective (scalar (R := R) (Fin n)) := by
  intro u v huv
  let i : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  apply Units.ext
  simpa [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply] using
    congrArg (fun g : Matrix.GeneralLinearGroup (Fin n) R ↦ g i i) huv

private theorem diagonal_natural {K : Type} [Field K] [Algebra ℚ K] {n : ℕ}
    {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    (f : R →ₐ[ℚ] S) (x : Rˣ) :
    Matrix.GeneralLinearGroup.map (Algebra.TensorProduct.map (AlgHom.id ℚ K) f).toRingHom
      (diagonal K n R x) = diagonal K n S (Units.map f.toRingHom x) := by
  simp only [diagonal, MonoidHom.comp_apply, map_scalar]
  congr 1

private theorem diagonal_isSplit (K : Type) [Field K] [Algebra ℚ K] (n : ℕ) [NeZero n] :
    IsSplitSubtorus (diagonalSubgroups K n) := by
  let e : SplitTorusEmbedding K n 1 :=
    { app := fun R _ _ ↦ (diagonal K n R).comp (Pi.evalMonoidHom (fun _ : Fin 1 ↦ Rˣ) 0)
      naturality := fun f x ↦ diagonal_natural f (x 0)
      injective := by
        intro R _ _ x y h
        have hinj : Function.Injective (diagonal K n R) :=
          (scalar_injective n _).comp (Units.map_injective
            (Algebra.TensorProduct.includeRight_injective (B := R) (algebraMap ℚ K).injective))
        have hxy : x 0 = y 0 := hinj h
        funext i
        simpa [Subsingleton.elim i (0 : Fin 1)] using hxy
      central := by
        intro R _ _ x
        rw [center_eq_range_scalar]
        exact ⟨_, rfl⟩ }
  refine ⟨1, e, fun R _ _ ↦ ?_⟩
  ext g
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x 0, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨fun _ ↦ x, rfl⟩

/-- Clearing the negative powers of a Laurent unit and its inverse gives
two polynomials whose product is a power of the prime polynomial X. -/
private theorem laurent_unit_monomial {K : Type} [Field K] (u : (LaurentPolynomial K)ˣ) :
    ∃ (c : K) (m : ℤ), (↑u : LaurentPolynomial K) = C c * T m := by
  obtain ⟨a, p, hp⟩ := exists_T_pow (↑u : LaurentPolynomial K)
  obtain ⟨b, q, hq⟩ := exists_T_pow (↑u⁻¹ : LaurentPolynomial K)
  have hpq : p * q = Polynomial.X ^ (a + b) := by
    apply Polynomial.toLaurent_injective
    rw [map_mul, hp, hq, Polynomial.toLaurent_X_pow, Nat.cast_add, T_add]
    calc
      _ = ((u : LaurentPolynomial K) * ↑u⁻¹) * (T a * T b) := by ac_rfl
      _ = _ := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  obtain ⟨d, _, hd⟩ := (dvd_prime_pow Polynomial.prime_X (a + b)).mp ⟨q, hpq.symm⟩
  obtain ⟨v, hv⟩ := hd.symm
  obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp v.isUnit
  refine ⟨c, (d : ℤ) - a, ?_⟩
  have heq := congrArg (fun z : LaurentPolynomial K ↦ z * T (-(a : ℤ))) hp
  rw [mul_T_assoc, add_neg_cancel, T_zero, mul_one] at heq
  rw [← heq, ← hv, ← hc, mul_comm (Polynomial.X ^ d) (Polynomial.C c), map_mul,
    Polynomial.toLaurent_C, Polynomial.toLaurent_X_pow, mul_T_assoc, sub_eq_add_neg]

private theorem tensor_unit_monomial (K : Type) [Field K] [Algebra ℚ K]
    (u : (K ⊗[ℚ] LaurentPolynomial ℚ)ˣ) :
    ∃ (c : K) (m : ℤ), (↑u : K ⊗[ℚ] LaurentPolynomial ℚ) = c ⊗ₜ[ℚ] T m := by
  let e : (K ⊗[ℚ] LaurentPolynomial ℚ) ≃ₐ[K] LaurentPolynomial K :=
    AddMonoidAlgebra.scalarTensorEquiv ℚ K
  obtain ⟨c, m, hm⟩ := laurent_unit_monomial (Units.map e.toRingEquiv.toMonoidHom u)
  refine ⟨c, m, ?_⟩
  change e (u : K ⊗[ℚ] LaurentPolynomial ℚ) = C c * T m at hm
  rw [← single_eq_C_mul_T] at hm
  calc
    _ = e.symm (e (u : K ⊗[ℚ] LaurentPolynomial ℚ)) := (e.symm_apply_apply _).symm
    _ = e.symm (AddMonoidAlgebra.single m c) := congrArg e.symm hm
    _ = _ := AddMonoidAlgebra.scalarTensorEquiv_symm_single (R := ℚ) (A := K) m c

private noncomputable def evalAt {R : Type} [CommRing R] [Algebra ℚ R]
    (x : Rˣ) : LaurentPolynomial ℚ →ₐ[ℚ] R where
  toRingHom := eval₂ (algebraMap ℚ R) x
  commutes' q := eval₂_C _ _ q

private noncomputable def universalUnit : (LaurentPolynomial ℚ)ˣ :=
  (isUnit_T 1).unit

private theorem evalAt_universalUnit {R : Type} [CommRing R] [Algebra ℚ R] (x : Rˣ) :
    Units.map (evalAt x).toRingHom.toMonoidHom universalUnit = x := by
  apply Units.ext
  change evalAt x (universalUnit : LaurentPolynomial ℚ) = (x : R)
  unfold universalUnit
  rw [IsUnit.unit_spec]
  change eval₂ (algebraMap ℚ R) x (T 1) = (x : R)
  rw [eval₂_T, zpow_one]

/-- A coordinate of a split torus is determined by the image of the universal
Laurent unit. Its Laurent monomial has coefficient one by evaluation at one. -/
private theorem coordinate_image {K : Type} [Field K] [Algebra ℚ K] {n r : ℕ} [NeZero n]
    (e : SplitTorusEmbedding K n r) (i : Fin r) :
    ∃ m : ℤ, ∀ (R : Type) [CommRing R] [Algebra ℚ R] (x : Rˣ),
      e.app R (Pi.mulSingle i x) = diagonal K n R (x ^ m) := by
  have hcenter := e.central (LaurentPolynomial ℚ) (Pi.mulSingle i universalUnit)
  rw [center_eq_range_scalar] at hcenter
  obtain ⟨u, hu⟩ := hcenter
  obtain ⟨c, m, hm⟩ := tensor_unit_monomial K u
  let liftEval {R : Type} [CommRing R] [Algebra ℚ R] (x : Rˣ) :
      K ⊗[ℚ] LaurentPolynomial ℚ →ₐ[ℚ] K ⊗[ℚ] R :=
    Algebra.TensorProduct.map (AlgHom.id ℚ K) (evalAt x)
  have hvalue (R : Type) [CommRing R] [Algebra ℚ R] (x : Rˣ) :
      liftEval x u.val = c ⊗ₜ[ℚ] (x ^ m).val := by
    rw [hm]
    change Algebra.TensorProduct.map (AlgHom.id ℚ K) (evalAt x) (c ⊗ₜ[ℚ] T m) = _
    rw [Algebra.TensorProduct.map_tmul]
    change c ⊗ₜ[ℚ] eval₂ (algebraMap ℚ R) x (T m) = _
    rw [eval₂_T]
  have hspec (R : Type) [CommRing R] [Algebra ℚ R] (x : Rˣ) :
      e.app R (Pi.mulSingle i x) = scalar (Fin n) (Units.map (liftEval x).toRingHom.toMonoidHom u) := by
    have hcoord :
        (fun j : Fin r ↦ Units.map (evalAt x).toRingHom.toMonoidHom
          (Pi.mulSingle (M := fun _ : Fin r ↦ (LaurentPolynomial ℚ)ˣ) i universalUnit j)) =
          Pi.mulSingle i x := by
      funext j
      by_cases h : j = i
      · subst j
        simpa only [Pi.mulSingle_eq_same] using evalAt_universalUnit x
      · simp [Pi.mulSingle_eq_of_ne h]
    have h := e.naturality (evalAt x) (Pi.mulSingle i universalUnit)
    rw [← hu, map_scalar] at h
    exact (congrArg (e.app R) hcoord).symm.trans h.symm
  have hc : c = 1 := by
    have hone : Units.map (liftEval (1 : ℚˣ)).toRingHom.toMonoidHom u = 1 := by
      apply scalar_injective n (K ⊗[ℚ] ℚ)
      simpa only [Pi.mulSingle_one, map_one] using (hspec ℚ 1).symm
    have hval : liftEval (1 : ℚˣ) u.val = 1 := congrArg Units.val hone
    have h := hvalue ℚ 1
    rw [hval, one_zpow, Units.val_one, Algebra.TensorProduct.one_def] at h
    simpa only [Algebra.TensorProduct.rid_tmul, Units.val_one, one_smul] using
      (congrArg (Algebra.TensorProduct.rid ℚ K K) h).symm
  refine ⟨m, fun R _ _ x ↦ ?_⟩
  rw [hspec]
  apply congrArg (scalar (Fin n))
  apply Units.ext
  change liftEval x (u : K ⊗[ℚ] LaurentPolynomial ℚ) = 1 ⊗ₜ[ℚ] ↑(x ^ m)
  exact (hvalue R x).trans (by rw [hc])

private theorem split_le_diagonal {K : Type} [Field K] [Algebra ℚ K] {n : ℕ} [NeZero n]
    {A : PointSubgroups K n} (hA : IsSplitSubtorus A) :
    ∀ (R : Type) [CommRing R] [Algebra ℚ R], A R ≤ diagonalSubgroups K n R := by
  obtain ⟨r, e, he⟩ := hA
  intro R _ _
  rw [← he R]
  rintro _ ⟨x, rfl⟩
  change x ∈ (diagonal K n R).range.comap (e.app R)
  rw [← Finset.univ_prod_mulSingle x]
  apply Subgroup.prod_mem
  intro i _
  obtain ⟨m, hm⟩ := coordinate_image e i
  exact ⟨x i ^ m, (hm R (x i)).symm⟩

end OMA.S_mo_360995

open OMA.S_mo_360995 in
theorem OMA.solution : type_of% @OMA.S_mo_360995.main := by
  intro K _ _ n _
  have hd := diagonal_isSplit K n
  refine ⟨⟨hd, fun _ hB _ ↦ split_le_diagonal hB⟩, fun A hA ↦ ?_⟩
  have hle := split_le_diagonal hA.1
  have hge := hA.2 (diagonalSubgroups K n) hd hle
  exact ⟨le_antisymm (hle ℝ) (hge ℝ), le_antisymm (hle ℚ) (hge ℚ)⟩
