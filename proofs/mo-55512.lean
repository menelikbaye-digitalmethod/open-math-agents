import OMAStatements.S_mo_55512
import Mathlib

/-!
The answer is no, as a comment on the question notes. For every `a ≥ 3` the symmetric matrix
`M_a = [[2, -a], [-a, 2]]` is an indecomposable, symmetrizable GCM. If `u > 0` then
`(M_a u)_0 + (M_a u)_1 = (2 - a) (u_0 + u_1) < 0`, so `M_a u` is neither positive nor zero:
`M_a` is of neither finite nor affine type. Distinct `a` give distinct matrices.
-/

namespace OMA.P55512

open OMA.S_mo_55512

/-- `[[2, -a], [-a, 2]]`. -/
def M (a : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := !![2, -(a : ℤ); -(a : ℤ), 2]

lemma mem (a : ℕ) (ha : 3 ≤ a) :
    (⟨2, M a⟩ : Σ n : ℕ, Matrix (Fin n) (Fin n) ℤ) ∈
      {A : Σ n : ℕ, Matrix (Fin n) (Fin n) ℤ |
        IsGCM A.2 ∧ Indecomposable A.2 ∧ Symmetrizable A.2 ∧
          ¬ FiniteType A.2 ∧ ¬ AffineType A.2} := by
  have ha' : (3 : ℚ) ≤ a := by exact_mod_cast ha
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [M]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp [M] at hij ⊢
  · intro i j; fin_cases i <;> fin_cases j <;> simp [M]
  · rintro ⟨S, ⟨i, hi⟩, ⟨j, hj⟩, h⟩
    have hj' : j ∉ S := Finset.mem_compl.mp hj
    have hij : i ≠ j := fun e => hj' (e ▸ hi)
    have := h i hi j hj'
    fin_cases i <;> fin_cases j <;> simp [M] at this hij <;> omega
  · refine ⟨fun _ => 1, fun _ => one_pos, ?_⟩
    intro i j; fin_cases i <;> fin_cases j <;> simp [M]
  · rintro ⟨u, hu, h⟩
    have h0 := h 0
    have h1 := h 1
    simp [M, Fin.sum_univ_two] at h0 h1
    nlinarith [hu 0, hu 1]
  · rintro ⟨u, hu, h⟩
    have h0 := h 0
    have h1 := h 1
    simp [M, Fin.sum_univ_two] at h0 h1
    nlinarith [hu 0, hu 1]

end OMA.P55512

open OMA.P55512 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_55512.main) := by
  intro hfin
  refine Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ => (⟨2, M (k + 3)⟩ : Σ n : ℕ, Matrix (Fin n) (Fin n) ℤ)) ?_
    (fun k => mem (k + 3) (by omega)) hfin
  intro k l hkl
  have h2 := eq_of_heq (Sigma.mk.inj_iff.mp hkl).2
  have := congrFun (congrFun h2 0) 1
  simp [M] at this
  omega
