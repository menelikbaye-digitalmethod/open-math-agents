import OMAStatements.S_mo_362363
import Mathlib

namespace OMA.P_mo_362363

open OMA.S_mo_362363
open scoped BigOperators

private def fixedCount {m : ℕ} (p : Equiv.Perm (Fin m)) : ℕ :=
  Fintype.card {i : Fin m // p i = i}

private theorem fixedCount_mul_comm {m : ℕ} (p q : Equiv.Perm (Fin m)) :
    fixedCount (p * q) = fixedCount (q * p) := by
  apply Fintype.card_congr
  refine q.subtypeEquiv fun i => ?_
  change p (q i) = i ↔ q (p (q i)) = q i
  exact q.injective.eq_iff.symm

private theorem agreements_eq_fixedCount {G : Type*} [Group G] {m : ℕ}
    (ρ : G →* Equiv.Perm (Fin m)) (g h : G) :
    agreements (ρ g) (ρ h) = fixedCount (ρ (h⁻¹ * g)) := by
  apply Fintype.card_congr
  refine Equiv.subtypeEquivRight fun i => ?_
  rw [map_mul, map_inv]
  change ρ g i = ρ h i ↔ (ρ h).symm (ρ g i) = i
  constructor
  · intro hi
    rw [hi, Equiv.symm_apply_apply]
  · intro hi
    exact (ρ h).symm.injective (hi.trans ((ρ h).symm_apply_apply i).symm)

private def classValue {G : Type*} [Group G] {m : ℕ}
    (ρ : G →* Equiv.Perm (Fin m)) (g : G) : ℚ :=
  let a : ℚ := fixedCount (ρ g)
  a / (2 * (m : ℚ) - a)

private theorem classValue_mul_comm {G : Type*} [Group G] {m : ℕ}
    (ρ : G →* Equiv.Perm (Fin m)) (g h : G) :
    classValue ρ (g * h) = classValue ρ (h * g) := by
  simp only [classValue, map_mul, fixedCount_mul_comm (ρ g) (ρ h)]

private noncomputable def classElement {G : Type*} [Group G] [Fintype G] {m : ℕ}
    (ρ : G →* Equiv.Perm (Fin m)) : MonoidAlgebra ℂ G :=
  MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun g => algebraMap ℚ ℂ (classValue ρ g))

private theorem classElement_coeff {G : Type*} [Group G] [Fintype G] {m : ℕ}
    (ρ : G →* Equiv.Perm (Fin m)) (g : G) :
    (classElement ρ).coeff g = algebraMap ℚ ℂ (classValue ρ g) := by
  simp [classElement]

private theorem classElement_central {G : Type*} [Group G] [Fintype G] {m : ℕ}
    (ρ : G →* Equiv.Perm (Fin m)) (u : MonoidAlgebra ℂ G) :
    classElement ρ * u = u * classElement ρ := by
  refine MonoidAlgebra.induction_on (motive := fun v => classElement ρ * v = v * classElement ρ)
    u (fun g => ?_) (fun x y hx hy => ?_)
    (fun c x hx => ?_)
  · change classElement ρ * MonoidAlgebra.single g 1 =
      MonoidAlgebra.single g 1 * classElement ρ
    apply MonoidAlgebra.coeff_injective
    apply Finsupp.ext
    intro h
    simp [MonoidAlgebra.coeff_mul_single_apply, MonoidAlgebra.coeff_single_mul_apply,
      classElement_coeff, classValue_mul_comm ρ h g⁻¹]
  · rw [mul_add, add_mul, hx, hy]
  · rw [mul_smul_comm, smul_mul_assoc, hx]

private theorem jaccard_is_left_mul {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {m : ℕ} (ρ : G →* Equiv.Perm (Fin m)) :
    LinearMap.toMatrix (MonoidAlgebra.basis G ℂ) (MonoidAlgebra.basis G ℂ)
        (LinearMap.mulLeft ℂ (classElement ρ)) =
      (jaccardMatrix ρ).map (algebraMap ℚ ℂ) := by
  ext g h
  rw [LinearMap.toMatrix_apply, MonoidAlgebra.basis_apply, LinearMap.mulLeft_apply]
  change (classElement ρ * MonoidAlgebra.single h 1).coeff g =
    algebraMap ℚ ℂ (jaccardMatrix ρ g h)
  rw [MonoidAlgebra.coeff_mul_single_apply, mul_one, classElement_coeff,
    classValue_mul_comm ρ g h⁻¹]
  simp only [jaccardMatrix, agreements_eq_fixedCount, classValue]

private theorem scalar_blocks {G : Type*} [Group G] [Fintype G] {m r : ℕ}
    (ρ : G →* Equiv.Perm (Fin m)) (d : Fin r → ℕ)
    (e : MonoidAlgebra ℂ G ≃ₐ[ℂ] Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    ∃ a : Fin r → ℂ, ∀ i, e (classElement ρ) i = Matrix.scalar (Fin (d i)) (a i) := by
  classical
  have hs (i : Fin r) : e (classElement ρ) i ∈ Set.center (Matrix (Fin (d i)) (Fin (d i)) ℂ) := by
    refine Semigroup.mem_center_iff.mpr fun y => ?_
    have h := congrArg (fun v : MonoidAlgebra ℂ G => e v i)
      (classElement_central ρ (e.symm (Pi.single i y)))
    simpa only [map_mul, Pi.mul_apply, AlgEquiv.apply_symm_apply, Pi.single_eq_same] using h.symm
  have hx (i : Fin r) : ∃ a : ℂ, e (classElement ρ) i = Matrix.scalar (Fin (d i)) a := by
    have hi := hs i
    rw [Matrix.center_eq_scalar_image] at hi
    obtain ⟨a, -, ha⟩ := hi
    exact ⟨a, ha.symm⟩
  exact ⟨fun i => Classical.choose (hx i), fun i => Classical.choose_spec (hx i)⟩

private theorem diagonal_charpoly {G : Type*} [Group G] [Fintype G] {m r : ℕ}
    (ρ : G →* Equiv.Perm (Fin m)) (d : Fin r → ℕ)
    (e : MonoidAlgebra ℂ G ≃ₐ[ℂ] Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (a : Fin r → ℂ) (ha : ∀ i, e (classElement ρ) i = Matrix.scalar (Fin (d i)) (a i)) :
    (LinearMap.mulLeft ℂ (classElement ρ)).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C (a i)) ^ (d i ^ 2) := by
  classical
  let b := (Pi.basis fun i : Fin r => Matrix.stdBasis ℂ (Fin (d i)) (Fin (d i))).map
    e.symm.toLinearEquiv
  have hEigen (i : Σ i : Fin r, Fin (d i) × Fin (d i)) :
      LinearMap.mulLeft ℂ (classElement ρ) (b i) = a i.1 • b i := by
    apply e.injective
    rw [LinearMap.mulLeft_apply, map_mul, map_smul]
    have hb : e (b i) = Pi.single i.1 (Matrix.stdBasis ℂ _ _ i.2) := by
      simp [b, Pi.basis_apply]
    rw [hb]
    funext j
    simp only [Pi.mul_apply, Pi.smul_apply]
    by_cases hj : j = i.1
    · subst j
      rw [ha, Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul]
    · simp [Pi.single_eq_of_ne hj]
  have hm : LinearMap.toMatrix b b (LinearMap.mulLeft ℂ (classElement ρ)) =
      Matrix.diagonal (fun i => a i.1) := by
    ext i j
    rw [LinearMap.toMatrix_apply, hEigen]
    by_cases hij : i = j <;> simp [Matrix.diagonal_apply, Finsupp.single_apply, hij, eq_comm]
  rw [← LinearMap.charpoly_toMatrix _ b, hm, Matrix.charpoly_diagonal, Fintype.prod_sigma]
  simp [Fintype.card_prod, pow_two]

end OMA.P_mo_362363

open OMA.S_mo_362363 OMA.P_mo_362363

theorem OMA.solution : type_of% @OMA.S_mo_362363.main := by
  intro G _ _ _ m ρ _ _
  classical
  letI : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  obtain ⟨r, d, hd, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ (MonoidAlgebra ℂ G)
  obtain ⟨a, ha⟩ := scalar_blocks ρ d e
  refine ⟨r, d, fun i => Nat.pos_of_ne_zero (hd i).out, ⟨e⟩, a, ?_⟩
  rw [← Matrix.charpoly_map, ← jaccard_is_left_mul, LinearMap.charpoly_toMatrix]
  exact diagonal_charpoly ρ d e a ha
