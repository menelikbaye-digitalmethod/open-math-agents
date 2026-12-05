import OMAStatements.S_mo_62762
import Mathlib

open OMA.S_mo_62762

private abbrev D := PowerSeries ℚ

noncomputable section

private def constantPart : D →+* D :=
  (PowerSeries.C : ℚ →+* D).comp PowerSeries.constantCoeff

/-- Upper triangular matrices with the bottom diagonal entry determined by the top one. -/
private def asymmetricRing : Subring (Matrix (Fin 2) (Fin 2) D) where
  carrier := {A | A 1 0 = 0 ∧ A 1 1 = constantPart (A 0 0)}
  zero_mem' := by
    change (0 : Matrix (Fin 2) (Fin 2) D) 1 0 = 0 ∧
      (0 : Matrix (Fin 2) (Fin 2) D) 1 1 = constantPart 0
    simp
  one_mem' := by
    change (1 : Matrix (Fin 2) (Fin 2) D) 1 0 = 0 ∧
      (1 : Matrix (Fin 2) (Fin 2) D) 1 1 = constantPart 1
    simp
  add_mem' := by
    intro A B hA hB
    rcases hA with ⟨hA₀, hA₁⟩
    rcases hB with ⟨hB₀, hB₁⟩
    change A 1 0 + B 1 0 = 0 ∧
      A 1 1 + B 1 1 = constantPart (A 0 0 + B 0 0)
    simp [hA₀, hA₁, hB₀, hB₁]
  neg_mem' := by
    intro A hA
    rcases hA with ⟨hA₀, hA₁⟩
    change -A 1 0 = 0 ∧ -A 1 1 = constantPart (-A 0 0)
    simp [hA₀, hA₁]
  mul_mem' := by
    intro A B hA hB
    rcases hA with ⟨hA₀, hA₁⟩
    rcases hB with ⟨hB₀, hB₁⟩
    change (A * B) 1 0 = 0 ∧ (A * B) 1 1 = constantPart ((A * B) 0 0)
    simp [Matrix.mul_apply, Fin.sum_univ_two, hA₀, hA₁, hB₀, hB₁]

private abbrev R := ↥asymmetricRing

private def entry (a b : D) : R :=
  ⟨!![a, b; 0, constantPart a], by
    change (!![a, b; 0, constantPart a] : Matrix (Fin 2) (Fin 2) D) 1 0 = 0 ∧
      (!![a, b; 0, constantPart a] : Matrix (Fin 2) (Fin 2) D) 1 1 =
        constantPart ((!![a, b; 0, constantPart a] : Matrix (Fin 2) (Fin 2) D) 0 0)
    simp⟩

private def diagonal : R →+* D where
  toFun A := A.val 0 0
  map_zero' := rfl
  map_one' := by
    change (1 : Matrix (Fin 2) (Fin 2) D) 0 0 = 1
    simp
  map_add' _ _ := rfl
  map_mul' A B := by
    change (A.val * B.val) 0 0 = A.val 0 0 * B.val 0 0
    have hB : B.val 1 0 = 0 := B.prop.1
    simp [Matrix.mul_apply, Fin.sum_univ_two, hB]

private def upper : R →+ D where
  toFun A := A.val 0 1
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] private theorem diagonal_entry (a b : D) : diagonal (entry a b) = a := rfl
@[simp] private theorem upper_entry (a b : D) : upper (entry a b) = b := rfl

private theorem entry_ext {A B : R} (hd : diagonal A = diagonal B)
    (hu : upper A = upper B) : A = B := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact hd
  · exact hu
  · exact A.prop.1.trans B.prop.1.symm
  · exact A.prop.2.trans ((congrArg constantPart hd).trans B.prop.2.symm)

private theorem upper_mul (A B : R) :
    upper (A * B) = diagonal A * upper B + upper A * constantPart (diagonal B) := by
  change (A.val * B.val) 0 1 =
    A.val 0 0 * B.val 0 1 + A.val 0 1 * constantPart (B.val 0 0)
  have hB : B.val 1 1 = constantPart (B.val 0 0) := B.prop.2
  simp [Matrix.mul_apply, Fin.sum_univ_two, hB]

private theorem upper_vecMul {n : ℕ} (v : Fin n → R) (A : Matrix (Fin n) (Fin n) R) (j : Fin n) :
    upper (Matrix.vecMul v A j) =
      Matrix.vecMul (fun i => diagonal (v i)) (fun i k => upper (A i k)) j +
      Matrix.vecMul (fun i => upper (v i)) (fun i k => constantPart (diagonal (A i k))) j := by
  simp only [Matrix.vecMul, dotProduct, map_sum, upper_mul, Finset.sum_add_distrib]

private theorem rightOfUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) D} (h : IsUnit A) :
    Function.Surjective (fun v => Matrix.vecMul v A) := by
  obtain ⟨U, rfl⟩ := h
  intro v
  refine ⟨Matrix.vecMul v (↑U⁻¹ : Matrix (Fin n) (Fin n) D), ?_⟩
  change Matrix.vecMul (Matrix.vecMul v (↑U⁻¹ : Matrix (Fin n) (Fin n) D))
    (↑U : Matrix (Fin n) (Fin n) D) = v
  rw [Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one]

private theorem leftCoHopfian : LeftCoHopfianForFree R := by
  classical
  intro n A hinj
  let T := diagonal.mapMatrix A
  let Q := PowerSeries.constantCoeff.mapMatrix T
  let B : Matrix (Fin n) (Fin n) D := fun i j => upper (A i j)
  let U : Matrix (Fin n) (Fin n) D := (PowerSeries.C : ℚ →+* D).mapMatrix Q
  have hQ : Function.Injective (fun v : Fin n → ℚ => Matrix.vecMul v Q) := by
    intro v w hvw
    let lift : (Fin n → ℚ) → (Fin n → R) := fun x i => entry 0 (PowerSeries.C (x i))
    have lift_mul (x : Fin n → ℚ) (j : Fin n) :
        Matrix.vecMul (lift x) A j = lift (Matrix.vecMul x Q) j := by
      apply entry_ext
      · simp [lift, Matrix.vecMul, dotProduct, map_sum, map_mul]
      · rw [upper_vecMul]
        simp [lift, Q, T, constantPart, Matrix.vecMul, dotProduct, map_sum, map_mul,
          RingHom.mapMatrix_apply, Matrix.map_apply]
    have hLift : lift v = lift w := hinj (funext fun j => by
      change Matrix.vecMul (lift v) A j = Matrix.vecMul (lift w) A j
      rw [lift_mul, lift_mul]
      exact congrArg (fun z => lift z j) hvw)
    funext j
    have h := congrArg (fun x : Fin n → R => PowerSeries.constantCoeff (upper (x j))) hLift
    simpa [lift, PowerSeries.constantCoeff_C] using h
  have unitQ : IsUnit Q := Matrix.vecMul_injective_iff_isUnit.mp hQ
  have unitU : IsUnit U := unitQ.map ((PowerSeries.C : ℚ →+* D).mapMatrix)
  have unitT : IsUnit T := (Matrix.isUnit_iff_isUnit_det T).mpr (by
    rw [PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det]
    exact (Matrix.isUnit_iff_isUnit_det Q).mp unitQ)
  intro v
  obtain ⟨x, hx⟩ := (rightOfUnit unitT) (fun j => diagonal (v j))
  obtain ⟨y, hy⟩ := (rightOfUnit unitU) (fun j => upper (v j) - Matrix.vecMul x B j)
  refine ⟨fun i => entry (x i) (y i), funext fun j => ?_⟩
  apply entry_ext
  · simpa [T, Matrix.vecMul, dotProduct, map_sum, map_mul, RingHom.mapMatrix_apply,
      Matrix.map_apply] using congrFun hx j
  · rw [upper_vecMul]
    simp only [diagonal_entry, upper_entry]
    change Matrix.vecMul x B j + Matrix.vecMul y U j = upper (v j)
    have hyj := congrFun hy j
    change Matrix.vecMul y U j = upper (v j) - Matrix.vecMul x B j at hyj
    rw [hyj]
    abel

private theorem notRightCoHopfian : ¬ RightCoHopfianForFree R := by
  intro h
  let A : Matrix (Fin 1) (Fin 1) R := fun _ _ => entry PowerSeries.X 0
  have components (v : Fin 1 → R) (j : Fin 1) :
      Matrix.mulVec A v j = entry PowerSeries.X 0 * v 0 := by
    simp [A, Matrix.mulVec, dotProduct]
  have inj : Function.Injective (Matrix.mulVec A) := by
    intro v w hvw
    have eq : entry PowerSeries.X 0 * v 0 = entry PowerSeries.X 0 * w 0 := by
      simpa only [components] using congrFun hvw 0
    have eq₀ : v 0 = w 0 := by
      apply entry_ext
      · apply mul_left_cancel₀ (show (PowerSeries.X : D) ≠ 0 from PowerSeries.X_ne_zero)
        simpa using congrArg diagonal eq
      · apply mul_left_cancel₀ (show (PowerSeries.X : D) ≠ 0 from PowerSeries.X_ne_zero)
        simpa [upper_mul] using congrArg upper eq
    exact funext fun j => (Fin.eq_zero j).symm ▸ eq₀
  obtain ⟨v, hv⟩ := h 1 A inj (fun _ => entry 1 0)
  have eq := congrArg (fun w : Fin 1 → R => PowerSeries.constantCoeff (diagonal (w 0))) hv
  simp [components, PowerSeries.constantCoeff_X] at eq

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_62762.main) := by
  intro h
  exact notRightCoHopfian ((h R).mp leftCoHopfian)
