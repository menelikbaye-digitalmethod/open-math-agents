import OMAStatements.S_mo_255902
import Mathlib
namespace W261

def Q (M : Matrix (Fin 2) (Fin 2) (ZMod 3)) : Prop :=
  M 0 0 + M 1 1 = 0 ∨ (M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 = M 1 1)

lemma mulQ : ∀ a b c d e f g h : ZMod 3, a * d - b * c = 1 → e * h - f * g = 1 →
    (a + d = 0 ∨ (b = 0 ∧ c = 0 ∧ a = d)) → (e + h = 0 ∨ (f = 0 ∧ g = 0 ∧ e = h)) →
    ((a * e + b * g) + (c * f + d * h) = 0 ∨
      (a * f + b * h = 0 ∧ c * e + d * g = 0 ∧ a * e + b * g = c * f + d * h)) := by
  decide

lemma commQ : ∀ a b c d e f g h : ZMod 3, a * d - b * c = 1 → e * h - f * g = 1 →
    Q (!![a, b; c, d] * !![e, f; g, h] * !![d, -b; -c, a] * !![h, -f; -g, e]) := by
  intro a b c d e f g h
  simp only [Matrix.mul_fin_two, Q, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  revert a b c d e f g h
  decide

noncomputable def S : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) where
  carrier := {M | Q (M : Matrix (Fin 2) (Fin 2) (ZMod 3))}
  one_mem' := by
    simp only [Set.mem_ofPred_eq, Q, Matrix.SpecialLinearGroup.coe_one]
    right; simp
  mul_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq, Matrix.SpecialLinearGroup.coe_mul] at *
    have dx := x.2
    have dy := y.2
    rw [Matrix.det_fin_two] at dx dy
    rw [Matrix.eta_fin_two (x : Matrix (Fin 2) (Fin 2) (ZMod 3)),
      Matrix.eta_fin_two (y : Matrix (Fin 2) (Fin 2) (ZMod 3)), Matrix.mul_fin_two]
    simp only [Q, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at hx hy ⊢
    exact mulQ _ _ _ _ _ _ _ _ dx dy hx hy
  inv_mem' := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
      Q, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at *
    rcases hx with hx | ⟨h1, h2, h3⟩
    · left; rw [add_comm]; exact hx
    · right; refine ⟨by simp [h1], by simp [h2], h3.symm⟩

end W261

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_255902.main) := by
  intro hmain
  have H := hmain 3 1 Nat.prime_three (by decide) le_rfl
  change commutator (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) = ⊤ at H
  have hle : commutator (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) ≤ W261.S := by
    rw [commutator_def, Subgroup.commutator_le]
    intro x _ y _
    show W261.Q _
    have dx := x.2
    have dy := y.2
    rw [Matrix.det_fin_two] at dx dy
    rw [commutatorElement_def]
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two]
    rw [Matrix.eta_fin_two (x : Matrix (Fin 2) (Fin 2) (ZMod 3)),
      Matrix.eta_fin_two (y : Matrix (Fin 2) (Fin 2) (ZMod 3))]
    exact W261.commQ _ _ _ _ _ _ _ _ dx dy
  rw [H] at hle
  let T : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
  have hT : T ∈ W261.S := hle (Subgroup.mem_top T)
  change W261.Q !![1, 1; 0, 1] at hT
  revert hT
  simp only [W261.Q, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  decide

