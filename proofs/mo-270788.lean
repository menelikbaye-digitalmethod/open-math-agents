import OMAStatements.S_mo_270788
import Mathlib

open scoped TensorProduct
open OMA.S_mo_270788

namespace OMA.P_mo_270788

/-- The ring of upper triangular two by two integer matrices. -/
def T : Subring (Matrix (Fin 2) (Fin 2) ℤ) where
  carrier := {m | m 1 0 = 0}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    simp [ha, hb]
  zero_mem' := by simp
  neg_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at ha ⊢
    simp [ha]

/-- Membership in `T` unfolded. -/
lemma mem_T (m : Matrix (Fin 2) (Fin 2) ℤ) : m ∈ T ↔ m 1 0 = 0 := Iff.rfl

/-- Matrix unit. -/
def E11 : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0
/-- Matrix unit. -/
def E12 : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
/-- Matrix unit. -/
def E21 : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0
/-- Matrix unit. -/
def E22 : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j => if i = 1 ∧ j = 1 then 1 else 0

/-- Two by two matrix extensionality in entries. -/
lemma mext {a b : Matrix (Fin 2) (Fin 2) ℤ} (h00 : a 0 0 = b 0 0) (h01 : a 0 1 = b 0 1)
    (h10 : a 1 0 = b 1 0) (h11 : a 1 1 = b 1 1) : a = b := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

/-- Separability of the extension. -/
lemma sep : IsSeparableExt T.subtype := by
  refine ⟨E11 ⊗ₜ[ℤ] E11 + E21 ⊗ₜ[ℤ] E12, ?_, ?_⟩
  · simp only [map_add, LinearMap.mul'_apply]
    apply mext <;> simp [E11, E12, E21, Matrix.mul_apply, Fin.sum_univ_two]
  · intro s
    have h1 : s * E11 = s 0 0 • E11 + s 1 0 • E21 := by
      apply mext <;> simp [E11, E21, Matrix.mul_apply, Fin.sum_univ_two]
    have h2 : s * E21 = s 0 1 • E11 + s 1 1 • E21 := by
      apply mext <;> simp [E11, E21, Matrix.mul_apply, Fin.sum_univ_two]
    have h3 : E11 * s = s 0 0 • E11 + s 0 1 • E12 := by
      apply mext <;> simp [E11, E12, Matrix.mul_apply, Fin.sum_univ_two]
    have h4 : E12 * s = s 1 0 • E11 + s 1 1 • E12 := by
      apply mext <;> simp [E11, E12, Matrix.mul_apply, Fin.sum_univ_two]
    have : TensorProduct.map (LinearMap.mulLeft ℤ s) LinearMap.id (E11 ⊗ₜ[ℤ] E11 + E21 ⊗ₜ[ℤ] E12)
        - TensorProduct.map LinearMap.id (LinearMap.mulRight ℤ s) (E11 ⊗ₜ[ℤ] E11 + E21 ⊗ₜ[ℤ] E12) = 0 := by
      simp only [map_add, TensorProduct.map_tmul, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
        LinearMap.id_coe, id_eq, h1, h2, h3, h4, TensorProduct.add_tmul, TensorProduct.tmul_add,
        TensorProduct.smul_tmul', TensorProduct.tmul_smul]
      abel
    rw [this]
    exact zero_mem _

/-- Left finitely generated projective. -/
lemma leftP : LeftFGProjective T.subtype := by
  unfold LeftFGProjective
  letI : Module T (Matrix (Fin 2) (Fin 2) ℤ) := Module.compHom _ T.subtype
  have hsm : ∀ (r : T) (s : Matrix (Fin 2) (Fin 2) ℤ), r • s = r.1 * s := fun _ _ => rfl
  let i : Matrix (Fin 2) (Fin 2) ℤ →ₗ[T] (T × T) :=
    { toFun := fun s => (⟨s * E12, by rw [mem_T]; simp [E12, Matrix.mul_apply, Fin.sum_univ_two]⟩,
        ⟨s * E22, by rw [mem_T]; simp [E22, Matrix.mul_apply, Fin.sum_univ_two]⟩)
      map_add' := by
        intro a b
        ext1 <;> apply Subtype.ext <;> simp [add_mul]
      map_smul' := by
        intro r a
        ext1 <;> apply Subtype.ext <;> simp [hsm, mul_assoc] }
  let p : (T × T) →ₗ[T] Matrix (Fin 2) (Fin 2) ℤ :=
    { toFun := fun q => q.1.1 * E21 + q.2.1 * E22
      map_add' := by
        intro a b
        simp [add_mul]; abel
      map_smul' := by
        intro r a
        simp [hsm, mul_add, mul_assoc] }
  have hpi : ∀ s, p (i s) = s := by
    intro s
    show s * E12 * E21 + s * E22 * E22 = s
    apply mext <;> simp [E12, E21, E22, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨Module.Finite.of_surjective p (fun s => ⟨i s, hpi s⟩), ?_⟩
  exact Module.Projective.of_split i p (LinearMap.ext hpi)

/-- Right finitely generated projective. -/
lemma rightP : RightFGProjective T.subtype := by
  unfold RightFGProjective
  letI : Module Tᵐᵒᵖ (Matrix (Fin 2) (Fin 2) ℤ) := Module.compHom _ T.subtype.op
  have hsm : ∀ (r : Tᵐᵒᵖ) (s : Matrix (Fin 2) (Fin 2) ℤ), r • s = s * r.unop.1 := fun _ _ => rfl
  let i : Matrix (Fin 2) (Fin 2) ℤ →ₗ[Tᵐᵒᵖ] (Tᵐᵒᵖ × Tᵐᵒᵖ) :=
    { toFun := fun s =>
        (MulOpposite.op ⟨E11 * s, by rw [mem_T]; simp [E11, Matrix.mul_apply, Fin.sum_univ_two]⟩,
         MulOpposite.op ⟨E12 * s, by rw [mem_T]; simp [E12, Matrix.mul_apply, Fin.sum_univ_two]⟩)
      map_add' := by
        intro a b
        ext1 <;> apply MulOpposite.unop_injective <;> apply Subtype.ext <;> simp [mul_add]
      map_smul' := by
        intro r a
        ext1 <;> apply MulOpposite.unop_injective <;> apply Subtype.ext <;> simp [hsm, mul_assoc] }
  let p : (Tᵐᵒᵖ × Tᵐᵒᵖ) →ₗ[Tᵐᵒᵖ] Matrix (Fin 2) (Fin 2) ℤ :=
    { toFun := fun q => E11 * q.1.unop.1 + E21 * q.2.unop.1
      map_add' := by
        intro a b
        simp [mul_add]; abel
      map_smul' := by
        intro r a
        simp [hsm, add_mul, mul_assoc] }
  have hpi : ∀ s, p (i s) = s := by
    intro s
    show E11 * (E11 * s) + E21 * (E12 * s) = s
    apply mext <;> simp [E11, E12, E21, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨Module.Finite.of_surjective p (fun s => ⟨i s, hpi s⟩), ?_⟩
  exact Module.Projective.of_split i p (LinearMap.ext hpi)

/-- Every bimodule form vanishes, so the extension is not Frobenius. -/
lemma notFrob : ¬ IsFrobeniusExt T.subtype := by
  rintro ⟨τ, hl, hr, n, x, y, h⟩
  have m11 : E11 ∈ T := by rw [mem_T]; simp [E11]
  have m12 : E12 ∈ T := by rw [mem_T]; simp [E12]
  have m22 : E22 ∈ T := by rw [mem_T]; simp [E22]
  have key : ∀ m : T, (⟨E22, m22⟩ : T) * m * ⟨E11, m11⟩ = 0 := by
    intro m
    apply Subtype.ext
    have hm : m.1 1 0 = 0 := m.2
    show E22 * m.1 * E11 = 0
    apply mext <;> simp [E11, E22, Matrix.mul_apply, Fin.sum_univ_two, hm]
  have e21 : τ E21 = 0 := by
    have h0 : E21 = T.subtype ⟨E22, m22⟩ * (E21 * T.subtype ⟨E11, m11⟩) := by
      show E21 = E22 * (E21 * E11)
      apply mext <;> simp [E11, E21, E22, Matrix.mul_apply, Fin.sum_univ_two]
    have h1 : τ E21 = (⟨E22, m22⟩ : T) * τ E21 * ⟨E11, m11⟩ := by
      conv_lhs => rw [h0]
      rw [hl, hr, mul_assoc]
    rw [h1]; exact key _
  have e22 : τ E22 = 0 := by
    have h0 : E22 = E21 * T.subtype ⟨E12, m12⟩ := by
      show E22 = E21 * E12
      apply mext <;> simp [E12, E21, E22, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h0, hr, e21, zero_mul]
  have z : ∀ s, τ s = 0 := by
    intro s
    have ma : s * E12 ∈ T := by rw [mem_T]; simp [E12, Matrix.mul_apply, Fin.sum_univ_two]
    have mb : s * E22 ∈ T := by rw [mem_T]; simp [E22, Matrix.mul_apply, Fin.sum_univ_two]
    have h0 : s = T.subtype ⟨s * E12, ma⟩ * E21 + T.subtype ⟨s * E22, mb⟩ * E22 := by
      show s = s * E12 * E21 + s * E22 * E22
      apply mext <;> simp [E12, E21, E22, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h0, map_add, hl, hl, e21, e22, mul_zero, mul_zero, add_zero]
  have h1 := h 1
  simp only [z, map_zero, zero_mul, Finset.sum_const_zero] at h1
  have := congrFun (congrFun h1 0) 0
  simp at this

end OMA.P_mo_270788

theorem OMA.disproof_aux : ¬ ∀ (R S : Type) [Ring R] [Ring S] (f : R →+* S), Function.Injective f →
    IsSeparableExt f → LeftFGProjective f → RightFGProjective f → IsFrobeniusExt f := by
  intro H
  exact OMA.P_mo_270788.notFrob
    (H _ _ _ Subtype.val_injective OMA.P_mo_270788.sep OMA.P_mo_270788.leftP OMA.P_mo_270788.rightP)

theorem OMA.solution : type_of% @OMA.S_mo_270788.main := OMA.disproof_aux
