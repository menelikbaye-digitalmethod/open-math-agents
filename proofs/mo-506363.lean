import OMAStatements.S_mo_506363

open OMA.S_mo_506363

namespace MO506363

abbrev Mat := Matrix (Fin 3) (Fin 3) ℚ

def M : Mat := !![1, 0, 0; 1, 1, 0; 0, 0, 1]
def N : Mat := !![1, 0, 0; 0, 1, 0; 0, 1, 1]

def s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
def t : Equiv.Perm (Fin 3) := Equiv.swap 1 2
-- Its permutation matrix sends the basis vectors in the order 0 → 1 → 2 → 0.
def cyclePerm : Equiv.Perm (Fin 3) := s.trans t

lemma cycle_inverse : (cyclePerm.permMatrix ℚ)⁻¹ = (cyclePerm⁻¹).permMatrix ℚ := by
  apply Matrix.inv_eq_right_inv
  decide +kernel

lemma conjugate_M : conj cyclePerm M = N := by
  rw [conj, cycle_inverse]
  decide +kernel

lemma regular_M : AuslanderRegular M := by
  let B : Mat := !![1, 0, 0; -1, 1, 0; 0, 0, 1]
  have hinv : M⁻¹ = B := Matrix.inv_eq_right_inv (by dsimp only [B]; decide +kernel)
  refine ⟨s, !![1, -1, 0; 0, -1, 0; 0, 0, -1], ?_, ?_⟩
  · simp [IsUpper, Fin.forall_fin_succ]
  · rw [hinv]
    dsimp only [B]
    decide +kernel

lemma bruhat : IsBruhat M (s.permMatrix ℚ) ∧ IsBruhat N (t.permMatrix ℚ) := by
  refine ⟨⟨!![1, 1, 0; 0, 1, 0; 0, 0, 1], !![1, 1, 0; 0, -1, 0; 0, 0, 1], ?_, ?_, ?_, ?_, ?_⟩,
   ⟨!![1, 0, 0; 0, 1, 1; 0, 0, 1], !![1, 0, 0; 0, 1, 1; 0, 0, -1], ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals first
    | (rw [isUnit_iff_ne_zero, Matrix.det_fin_three]; decide +kernel)
    | decide +kernel
    | simp [IsUpper, Fin.forall_fin_succ]

end MO506363

open MO506363

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506363.main) := by
  intro h
  have independent : Independent M := h 3 M
    (by simp [Fin.forall_fin_succ, M]) (by simp [IsLowerUni, Fin.forall_fin_succ, M]) regular_M
  have lower : IsLowerUni (conj cyclePerm M) := by
    rw [conjugate_M]
    simp [IsLowerUni, Fin.forall_fin_succ, N]
  obtain ⟨bruhat_M, bruhat_N⟩ := bruhat
  have he := independent cyclePerm lower s t bruhat_M (conjugate_M ▸ bruhat_N)
  rw [conj, cycle_inverse] at he
  -- The two permutations send the first basis vector to different rows.
  have entry := congrArg (fun A : Mat => A 1 0) he
  exact (by decide +kernel :
    s.permMatrix ℚ 1 0 ≠
      (cyclePerm.permMatrix ℚ * t.permMatrix ℚ * (cyclePerm⁻¹).permMatrix ℚ) 1 0) entry
