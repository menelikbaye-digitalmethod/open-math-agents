import OMAStatements.S_mo_326200
import Mathlib

open OMA.S_mo_326200

theorem OMA.solution : type_of% @OMA.S_mo_326200.main := by
  intro ah
  obtain ⟨q, hq, hr⟩ := ah 3 5 15 (by decide) (by decide) (by simp)
  refine ⟨q, hq, ?_⟩
  intro p hp f hv hg
  obtain ⟨b⟩ := hr p hp
  have hm : f ∈ LinearMap.ker (jet (d := 5) p) := by
    rw [LinearMap.mem_ker]
    ext ⟨i,j⟩
    cases j with
    | none => exact hv i
    | some j => exact hg i j
  have he : (⟨f, hm⟩ : LinearMap.ker (jet (d := 5) p)) = 0 := by
    apply b.repr.injective
    ext i
    exact Fin.elim0 i
  exact congrArg Subtype.val he
