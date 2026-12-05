import OMAStatements.S_mo_308881

open MonoidAlgebra OMA.S_mo_308881

namespace OMA.P_mo_308881

/-- Left multiplication by group elements on the additive group of `ℚ[G]`. -/
noncomputable def act (n : ℕ) : FreeGroup (Fin n) →* MulAut (Multiplicative (QG n)) where
  toFun g :=
    { toFun := fun m => Multiplicative.ofAdd (of ℚ _ g * m.toAdd)
      invFun := fun m => Multiplicative.ofAdd (of ℚ _ g⁻¹ * m.toAdd)
      left_inv := fun m => by
        simp only [toAdd_ofAdd]
        rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
        rfl
      right_inv := fun m => by
        simp only [toAdd_ofAdd]
        rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
        rfl
      map_mul' := fun a b => by
        simp [mul_add] }
  map_one' := by
    ext m
    simp
  map_mul' := fun g h => by
    ext m
    simp [mul_assoc]

/-- Generators sent to the semidirect product, for the Fox derivative in direction `j`. -/
noncomputable def L (n : ℕ) (j : Fin n) :
    FreeGroup (Fin n) →* Multiplicative (QG n) ⋊[act n] FreeGroup (Fin n) :=
  FreeGroup.lift fun i =>
    ⟨Multiplicative.ofAdd (if i = j then (1 : QG n) else 0), FreeGroup.of i⟩

lemma L_right (n : ℕ) (j : Fin n) (g : FreeGroup (Fin n)) : (L n j g).right = g := by
  have : (SemidirectProduct.rightHom).comp (L n j) = MonoidHom.id _ := by
    ext i
    simp [L]
  exact DFunLike.congr_fun this g

/-- Fox derivative on group elements. -/
noncomputable def D (n : ℕ) (j : Fin n) (g : FreeGroup (Fin n)) : QG n :=
  (L n j g).left.toAdd

lemma D_mul (n : ℕ) (j : Fin n) (g h : FreeGroup (Fin n)) :
    D n j (g * h) = D n j g + of ℚ _ g * D n j h := by
  simp only [D, map_mul, SemidirectProduct.mul_left, toAdd_mul, L_right]
  rfl

lemma D_of (n : ℕ) (j i : Fin n) :
    D n j (FreeGroup.of i) = if i = j then 1 else 0 := by
  simp [D, L]

/-- Fox derivative, extended linearly. -/
noncomputable def Dl (n : ℕ) (j : Fin n) : QG n →ₗ[ℚ] QG n :=
  (MonoidAlgebra.basis (FreeGroup (Fin n)) ℚ).constr ℚ (D n j)

lemma Dl_single (n : ℕ) (j : Fin n) (g : FreeGroup (Fin n)) (r : ℚ) :
    Dl n j (single g r) = r • D n j g := by
  have h : single g r = r • (MonoidAlgebra.basis (FreeGroup (Fin n)) ℚ g) := by
    simp [MonoidAlgebra.basis_apply]
  rw [h, map_smul, Dl, Module.Basis.constr_basis]

lemma Dl_mul_of (n : ℕ) (j : Fin n) (a : QG n) (g : FreeGroup (Fin n)) :
    Dl n j (a * of ℚ _ g) = Dl n j a + a * D n j g := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, add_mul]; abel
  | single m r =>
    rw [of_apply, single_mul_single, mul_one, Dl_single, Dl_single, D_mul, smul_add]
    congr 1
    rw [← smul_mul_assoc]
    congr 1
    simp [MonoidAlgebra.smul_single]

lemma Dl_dMap (n : ℕ) (j : Fin n) (a : Fin n → QG n) : Dl n j (dMap n a) = a j := by
  simp only [dMap, Fintype.linearCombination_apply, smul_eq_mul, map_sum, mul_sub, mul_one,
    map_sub, Dl_mul_of, add_sub_cancel_left, D_of]
  simp

lemma aug_single (n : ℕ) (g : FreeGroup (Fin n)) (r : ℚ) : aug n (single g r) = r := by
  simp [aug, MonoidAlgebra.lift_def]

lemma aug_of (n : ℕ) (g : FreeGroup (Fin n)) : aug n (of ℚ _ g) = 1 := by
  rw [of_apply, aug_single]

lemma of_sub_one_mem (n : ℕ) (g : FreeGroup (Fin n)) :
    of ℚ _ g - 1 ∈ LinearMap.range (dMap n) := by
  induction g using FreeGroup.induction_on with
  | C1 => rw [map_one, sub_self]; exact Submodule.zero_mem _
  | of i =>
    refine ⟨Pi.single i 1, ?_⟩
    simp [dMap, Fintype.linearCombination_apply, Pi.single_apply]
  | inv_of i h =>
    have : of ℚ _ (FreeGroup.of i)⁻¹ - 1 =
        (-(of ℚ _ (FreeGroup.of i)⁻¹)) • (of ℚ _ (FreeGroup.of i) - 1) := by
      rw [smul_eq_mul, neg_mul, mul_sub, ← map_mul, inv_mul_cancel, map_one, mul_one]
      abel
    rw [this]
    exact Submodule.smul_mem _ _ h
  | mul x y hx hy =>
    have : of ℚ _ (x * y) - 1 = (of ℚ _ x) • (of ℚ _ y - 1) + (of ℚ _ x - 1) := by
      rw [smul_eq_mul, mul_sub, ← map_mul, mul_one]
      abel
    rw [this]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hy) hx

lemma sub_aug_mem (n : ℕ) (α : QG n) :
    α - algebraMap ℚ (QG n) (aug n α) ∈ LinearMap.range (dMap n) := by
  induction α using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    have : x + y - algebraMap ℚ (QG n) (aug n (x + y)) =
        (x - algebraMap ℚ (QG n) (aug n x)) + (y - algebraMap ℚ (QG n) (aug n y)) := by
      rw [map_add, map_add]
      abel
    rw [this]
    exact Submodule.add_mem _ hx hy
  | single m r =>
    have : single m r - algebraMap ℚ (QG n) (aug n (single m r)) =
        (algebraMap ℚ (QG n) r) • (of ℚ _ m - 1) := by
      rw [aug_single, smul_eq_mul, mul_sub, mul_one, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (of_sub_one_mem n m)

end OMA.P_mo_308881

open OMA.P_mo_308881 in
theorem OMA.solution : type_of% @OMA.S_mo_308881.main := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · intro a b h
    funext j
    rw [← Dl_dMap n j a, ← Dl_dMap n j b, h]
  · intro α
    constructor
    · intro hα
      have := sub_aug_mem n α
      rwa [hα, map_zero, sub_zero] at this
    · rintro ⟨a, rfl⟩
      simp [dMap, Fintype.linearCombination_apply, aug_single]
  · intro q
    exact ⟨single 1 q, aug_single n 1 q⟩
