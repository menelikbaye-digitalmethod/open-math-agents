import OMAStatements.S_mo_377955

namespace OMA.S_mo_377955

open Finset Matrix

/-- Two disjoint triangles, on `{0, 1, 2}` and on `{3, 4, 5}`. -/
def T : Digraph (Fin 6) where
  Adj i j := i ≠ j ∧ (i.val < 3 ↔ j.val < 3)

instance : DecidableRel T.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ (i.val < 3 ↔ j.val < 3)))

/-- The 6-cycle `0 - 3 - 1 - 4 - 2 - 5 - 0`. -/
def C : Digraph (Fin 6) where
  Adj i j := (i, j) ∈ ([(0, 3), (3, 0), (0, 5), (5, 0), (1, 3), (3, 1), (1, 4), (4, 1), (2, 4),
    (4, 2), (2, 5), (5, 2)] : List (Fin 6 × Fin 6))

instance : DecidableRel C.Adj := fun i j =>
  inferInstanceAs (Decidable ((i, j) ∈ ([(0, 3), (3, 0), (0, 5), (5, 0), (1, 3), (3, 1), (1, 4),
    (4, 1), (2, 4), (4, 2), (2, 5), (5, 2)] : List (Fin 6 × Fin 6))))

/-- Row `i` of `A_C` is row `τ i` of `A_T`. -/
def τ : Equiv.Perm (Fin 6) where
  toFun := ![4, 5, 3, 2, 0, 1]
  invFun := ![4, 5, 3, 2, 0, 1]
  left_inv := by decide
  right_inv := by decide

lemma feasible_one (n : ℕ) : Feasible (1 : Matrix (Fin n) (Fin n) ℕ) := by
  constructor <;> intro i <;> simp [one_apply]

/-- If the rows of `B` are those of `A`, permuted by `τ`, then every objective value for `B` is an
objective value for `A`, so the optimum for `A` is at most the optimum for `B`. -/
lemma sInf_le_of_rows {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℕ) (τ : Equiv.Perm (Fin n))
    (h : ∀ i j, B i j = A (τ i) j) :
    sInf {v | ∃ P : Matrix (Fin n) (Fin n) ℕ, Feasible P ∧ objective A P = v} ≤
      sInf {v | ∃ P : Matrix (Fin n) (Fin n) ℕ, Feasible P ∧ objective B P = v} := by
  refine le_csInf ⟨objective B 1, 1, feasible_one n, rfl⟩ ?_
  rintro _ ⟨P, hP, rfl⟩
  apply Nat.sInf_le
  refine ⟨P.submatrix id τ.symm, ⟨fun i => ?_, fun j => hP.2 _⟩, ?_⟩
  · simp only [submatrix_apply, id]
    rw [Equiv.sum_comp τ.symm (fun j => P i j)]
    exact hP.1 i
  · unfold objective
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    simp only [mul_apply, submatrix_apply, id, h]
    rw [← Equiv.sum_comp τ]
    simp

lemma rows_CT : ∀ i j, C.Adj i j ↔ T.Adj (τ i) j := by decide

lemma no_triangle : ∀ a b c : Fin 6, C.Adj a b → C.Adj b c → C.Adj a c → False := by decide

lemma F_eq : F T = F C := by
  have h1 : ∀ i j, adjMat C i j = adjMat T (τ i) j := by
    intro i j
    by_cases h : T.Adj (τ i) j <;> simp [adjMat, rows_CT, h]
  have h2 : ∀ i j, adjMat T i j = adjMat C (τ.symm i) j := by
    intro i j
    rw [h1, Equiv.apply_symm_apply]
  exact le_antisymm (sInf_le_of_rows _ _ τ h1) (sInf_le_of_rows _ _ τ.symm h2)

end OMA.S_mo_377955

open OMA.S_mo_377955 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_377955.main) := by
  intro hmain
  obtain ⟨σ, hσ⟩ := (hmain 6 T C (by decide) (by decide)).1 F_eq
  exact no_triangle (σ 0) (σ 1) (σ 2) ((hσ 0 1).1 (by decide)) ((hσ 1 2).1 (by decide))
    ((hσ 0 2).1 (by decide))
