import OMAStatements.S_mo_339499

/-!
Proof. Take K = ℚ, B the 2 × 2 rational matrices, A the upper triangular ones and f the inclusion.
Both algebras are finite-dimensional and f is not surjective. This is a standard example of a ring
epimorphism that is not surjective.

f is a ring epimorphism: let g, h : B → C agree on A, and write E_ij for the matrix units. Then
  g(E21) = g(E21) g(E11) = g(E21) h(E12) h(E21) = g(E21 E12) h(E21) = h(E22) h(E21) = h(E21),
using E21 = E21 E11, E11 = E12 E21, E21 E12 = E22, E22 E21 = E21 and that E11, E12, E22 are upper
triangular. Every matrix M is U + c E21 with U upper triangular and c the scalar matrix of the
entry M_21, so g(M) = h(M).
-/

/-- The upper triangular `2 × 2` rational matrices. -/
def upper : Subalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) where
  carrier := {M | M 1 0 = 0}
  mul_mem' := by
    intro a b ha hb
    have ha' : a 1 0 = 0 := ha
    have hb' : b 1 0 = 0 := hb
    show (a * b) 1 0 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, ha', hb']
    simp
  add_mem' := by
    intro a b ha hb
    have ha' : a 1 0 = 0 := ha
    have hb' : b 1 0 = 0 := hb
    show (a + b) 1 0 = 0
    rw [Matrix.add_apply, ha', hb', add_zero]
  algebraMap_mem' := by
    intro r
    show (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) r) 1 0 = 0
    simp [Matrix.algebraMap_matrix_apply]

theorem upper_epi (C : Type) [Ring C] (g h : Matrix (Fin 2) (Fin 2) ℚ →+* C)
    (hgh : g.comp (upper.val : upper →+* Matrix (Fin 2) (Fin 2) ℚ) =
      h.comp (upper.val : upper →+* Matrix (Fin 2) (Fin 2) ℚ)) : g = h := by
  have key : ∀ U : Matrix (Fin 2) (Fin 2) ℚ, U 1 0 = 0 → g U = h U := fun U hU => by
    have := congrArg (fun φ : upper →+* C => φ ⟨U, hU⟩) hgh
    simpa using this
  have a1 : (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ) = !![0, 0; 1, 0] * !![1, 0; 0, 0] := by
    simp
  have a2 : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) = !![0, 1; 0, 0] * !![0, 0; 1, 0] := by
    simp
  have a3 : (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) = !![0, 0; 1, 0] * !![0, 1; 0, 0] := by
    simp
  have a4 : (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ) = !![0, 0; 0, 1] * !![0, 0; 1, 0] := by
    simp
  have k11 := key !![1, 0; 0, 0] (by simp)
  have k12 := key !![0, 1; 0, 0] (by simp)
  have k22 := key !![0, 0; 0, 1] (by simp)
  have e21 : g !![0, 0; 1, 0] = h !![0, 0; 1, 0] := by
    calc g !![0, 0; 1, 0] = g !![0, 0; 1, 0] * g !![1, 0; 0, 0] := by rw [← map_mul, ← a1]
      _ = g !![0, 0; 1, 0] * (h !![0, 1; 0, 0] * h !![0, 0; 1, 0]) := by
          rw [k11, ← map_mul, ← a2]
      _ = g !![0, 0; 1, 0] * g !![0, 1; 0, 0] * h !![0, 0; 1, 0] := by rw [← k12, mul_assoc]
      _ = h !![0, 0; 0, 1] * h !![0, 0; 1, 0] := by rw [← map_mul, ← a3, k22]
      _ = h !![0, 0; 1, 0] := by rw [← map_mul, ← a4]
  refine RingHom.ext fun M => ?_
  have hM : M = (M - algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) (M 1 0) * !![0, 0; 1, 0]) +
      algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) (M 1 0) * !![0, 0; 1, 0] := by
    rw [sub_add_cancel]
  have hU : (M - algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) (M 1 0) * !![0, 0; 1, 0] :
      Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 := by
    simp [Matrix.algebraMap_matrix_apply, Matrix.mul_apply]
  have hD : (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) (M 1 0)) 1 0 = 0 := by
    simp [Matrix.algebraMap_matrix_apply]
  rw [hM, map_add, map_add, map_mul, map_mul, e21, key _ hU, key _ hD]

theorem OMA.solution : type_of% @OMA.S_mo_339499.main := by
  intro H
  have hs := H ℚ upper (Matrix (Fin 2) (Fin 2) ℚ) upper.val (fun C _ g h hgh => upper_epi C g h hgh)
  obtain ⟨⟨U, hU⟩, hUe⟩ := hs !![0, 0; 1, 0]
  have h0 : U 1 0 = 0 := hU
  have h1 : U 1 0 = 1 := by
    have : U = !![0, 0; 1, 0] := hUe
    rw [this]
    simp
  rw [h0] at h1
  exact zero_ne_one h1
