/-
The three-dimensional map `G3` below and the computation of its Jacobian determinant are adapted
from google-deepmind/formal-conjectures at commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53,
file FormalConjectures/Wikipedia/JacobianConjecture.lean (the Alpoge counterexample).
Copyright 2025 The Formal Conjectures Authors. Used under the Apache License, Version 2.0.
The stabilization to all dimensions n >= 3 is new here.
-/
import OMAStatements.S_arxiv_2608_00222
namespace OMA.P_arxiv_2608_00222

open MvPolynomial OMA.S_arxiv_2608_00222

/-- A polynomial self-map of `ℂ³` with Jacobian determinant `1` that is not injective. -/
noncomputable def G3 : Fin 3 → MvPolynomial (Fin 3) ℂ :=
  ![(1 + 2 * X 0 * X 1) ^ 3 * X 2 + 4 * X 1 ^ 2 * (1 + 2 * X 0 * X 1) * (2 + 3 * (X 0 * X 1)),
    X 1 + 3 * X 0 * (1 + 2 * X 0 * X 1) ^ 2 * X 2 + 12 * X 0 * X 1 ^ 2 * (2 + 3 * (X 0 * X 1)),
    -X 0 + 3 * X 0 ^ 2 * X 1 + X 0 ^ 3 * X 2]

lemma det_G3 : (jacobian G3).det = 1 := by
  simp only [G3, jacobian, ← map_ofNat (C : ℂ →+* MvPolynomial (Fin 3) ℂ), Matrix.det_fin_three,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, map_add, map_neg, Derivation.map_one_eq_zero, pderiv_mul,
    pderiv_pow, pderiv_C, pderiv_X_self, pderiv_X_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true]
  simp only [map_ofNat]
  ring

lemma G3_pts : toFun G3 ![1, 0, 1] = toFun G3 ![0, 3, -71] := by
  funext i
  fin_cases i <;> simp [toFun, G3] <;> norm_num

/-- Stabilization: `F (m+1) = (F m, x_last)`. -/
noncomputable def F : (m : ℕ) → Fin (m + 3) → MvPolynomial (Fin (m + 3)) ℂ
  | 0 => G3
  | m + 1 => Fin.snoc (α := fun _ => MvPolynomial (Fin (m + 1 + 3)) ℂ)
      (fun i => rename Fin.castSucc (F m i)) (X (Fin.last _))

noncomputable def P : (m : ℕ) → Fin (m + 3) → ℂ
  | 0 => ![1, 0, 1]
  | m + 1 => Fin.snoc (α := fun _ => ℂ) (P m) 0

noncomputable def Q : (m : ℕ) → Fin (m + 3) → ℂ
  | 0 => ![0, 3, -71]
  | m + 1 => Fin.snoc (α := fun _ => ℂ) (Q m) 0

lemma toFun_snoc (m : ℕ) (x : Fin (m + 3) → ℂ) :
    toFun (F (m + 1)) (Fin.snoc (α := fun _ => ℂ) x 0)
      = Fin.snoc (α := fun _ => ℂ) (toFun (F m) x) 0 := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [toFun, F]
  · simp only [toFun, F, Fin.snoc_castSucc, eval_rename]
    have hc : (Fin.snoc (α := fun _ => ℂ) x 0 ∘ Fin.castSucc) = x := funext fun k => by simp
    rw [hc]

lemma PQ (m : ℕ) : toFun (F m) (P m) = toFun (F m) (Q m) ∧ P m ≠ Q m := by
  induction m with
  | zero =>
    refine ⟨G3_pts, ?_⟩
    intro h
    have := congrFun h 0
    simp [P, Q] at this
  | succ m ih =>
    refine ⟨?_, ?_⟩
    · simp only [P, Q, toFun_snoc, ih.1]
    · intro h
      apply ih.2
      funext i
      have := congrFun h (Fin.castSucc i)
      simpa [P, Q] using this

lemma det_F (m : ℕ) : (jacobian (F m)).det = 1 := by
  induction m with
  | zero => exact det_G3
  | succ m ih =>
    rw [Matrix.det_succ_row _ (Fin.last _), Fin.sum_univ_castSucc]
    have hlast : ∀ j : Fin (m + 3), jacobian (F (m + 1)) (Fin.last _) (Fin.castSucc j) = 0 := by
      intro j
      simp [jacobian, F, pderiv_X, Fin.castSucc_ne_last]
    have hsub : (jacobian (F (m + 1))).submatrix (Fin.last (m + 3)).succAbove
        (Fin.last (m + 3)).succAbove = (rename (R := ℂ) (Fin.castSucc : Fin (m + 3) → Fin (m + 3 + 1))).toRingHom.mapMatrix
          (jacobian (F m)) := by
      ext i j : 2
      simp only [Matrix.submatrix_apply, Fin.succAbove_last, jacobian, F, Matrix.of_apply,
        Fin.snoc_castSucc, RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom]
      rw [pderiv_rename (R := ℂ) (Fin.castSucc_injective _) j (F m i)]
    simp only [hlast, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, hsub,
      ← RingHom.map_det, ih, map_one]
    simp [jacobian, F, pderiv_X]

theorem main_proof :
    ∀ n : ℕ, 3 ≤ n → ∃ F : Fin n → MvPolynomial (Fin n) ℂ,
      (∃ c : ℂ, c ≠ 0 ∧ (jacobian F).det = C c) ∧
      ¬ Function.Injective (toFun F) ∧
      ¬ ∃ G : Fin n → MvPolynomial (Fin n) ℂ,
          ∀ x : Fin n → ℂ, toFun G (toFun F x) = x ∧ toFun F (toFun G x) = x := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hni : ¬ Function.Injective (toFun (F m)) := fun hinj => (PQ m).2 (hinj (PQ m).1)
  refine ⟨F m, ⟨1, one_ne_zero, by rw [det_F, map_one]⟩, hni, ?_⟩
  rintro ⟨G, hG⟩
  apply hni
  intro x y hxy
  rw [← (hG x).1, ← (hG y).1, hxy]

end OMA.P_arxiv_2608_00222

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_00222.main :=
  OMA.P_arxiv_2608_00222.main_proof
