import OMAStatements.S_mo_161157
import Mathlib
open OMA.S_mo_161157

theorem OMA.solution : type_of% @OMA.S_mo_161157.main := by
  classical
  have forward {P : Type} {L : Set (Set P)} {S : Set P}
      (hit : ∀ B ∈ L, (B ∩ S).Nonempty)
      (tan : ∀ x ∈ S, ∃ B ∈ L, B ∩ S = {x}) : MinimalBlocking L S := by
    refine ⟨hit, ?_⟩
    intro T hTS hT
    apply Set.Subset.antisymm hTS
    intro x hx
    obtain ⟨B, hB, heq⟩ := tan x hx
    obtain ⟨y, hyB, hyT⟩ := hT B hB
    have hy : y ∈ B ∩ S := ⟨hyB, hTS hyT⟩
    rw [heq, Set.mem_singleton_iff] at hy
    exact hy ▸ hyT
  have backward {P : Type} {L : Set (Set P)} {S : Set P}
      (minimal : MinimalBlocking L S) : ∀ x ∈ S, ∃ B ∈ L, B ∩ S = {x} := by
    intro x hx
    by_contra! h
    have heq : S \ {x} = S := minimal.2 _ Set.sdiff_subset (by
      intro B hB
      by_contra hempty
      apply h B hB
      apply Set.Subset.antisymm
      · intro y hy
        by_contra hyn
        exact hempty ⟨y, hy.1, hy.2, hyn⟩
      · obtain ⟨y, hyB, hyS⟩ := minimal.1 B hB
        have hyx : y = x := by
          by_contra hne
          exact hempty ⟨y, hyB, hyS, by simpa using hne⟩
        subst y
        intro z hz
        rw [Set.mem_singleton_iff] at hz
        exact hz ▸ ⟨hyB, hyS⟩)
    have hmem : x ∈ S \ {x} := heq.symm ▸ hx
    exact hmem.2 (Set.mem_singleton x)
  refine ⟨?_, ?_, ?_⟩
  · intro P L S
    constructor
    · intro ht
      let M : Set (Set P) := {B | B ∈ L ∧ (B ∩ S).Nonempty}
      have hit : ∀ B ∈ M, (B ∩ S).Nonempty := fun B hB => hB.2
      refine ⟨M, fun B hB => hB.1, forward hit ?_⟩
      intro x hx
      obtain ⟨B, hB, heq⟩ := ht x hx
      exact ⟨B, ⟨hB, by rw [heq]; exact ⟨x, Set.mem_singleton x⟩⟩, heq⟩
    · rintro ⟨M, hML, hmin⟩ x hx
      obtain ⟨B, hB, heq⟩ := backward hmin x hx
      exact ⟨B, hML hB, heq⟩
  · intro P L S hit
    exact ⟨forward hit, backward⟩
  · intro P L A _ hsub hother x hx
    obtain ⟨B, hB, hne, hxB⟩ := hother x hx
    refine ⟨B, hB, Set.Subset.antisymm ?_ ?_⟩
    · intro y hy
      exact Set.mem_singleton_iff.mpr (hsub B hB hne hy ⟨hxB, hx⟩)
    · intro y hy
      rw [Set.mem_singleton_iff] at hy
      exact hy ▸ ⟨hxB, hx⟩
