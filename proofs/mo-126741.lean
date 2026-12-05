import OMAStatements.S_mo_126741
import Mathlib
open OMA.S_mo_126741
theorem OMA.solution : type_of% @OMA.S_mo_126741.main := by
  intro K A _ _ _ _ _
  refine ⟨?_, ?_, ?_⟩
  · constructor <;> exact Function.bijective_id
  · intro f
    constructor
    · rintro ⟨⟨h, hl, hh⟩⟩
      have hl' : f.lo = (identity (0 : Op K A)).lo := sub_eq_zero.mp (by simpa using hl)
      have hh' : f.hi = (identity (0 : Op K A)).hi := sub_eq_zero.mp (by simpa using hh)
      cases f
      simp_all [identity]
    · rintro rfl
      exact ⟨⟨0, by simp⟩⟩
  · intro hc
    obtain ⟨_, hs⟩ := hc
    let a : Paths (identity (0 : Op K A)) (identity 0) := ⟨0, by simp⟩
    let b : Paths (identity (0 : Op K A)) (identity 0) := ⟨LinearMap.id, by simp⟩
    have hab : a ≠ b := by
      intro he
      obtain ⟨x, hx⟩ := exists_ne (0 : A)
      have eq := congrArg (fun t : Paths (identity (0 : Op K A)) (identity 0) => t.val x) he
      exact hx (by simpa [a,b] using eq.symm)
    exact hab (hs.elim a b)
