import OMAStatements.S_mo_479068
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_479068.main := by
  intro K A M _ _ _ _ _ _ _ _ h
  classical
  let f (m : M) : A →ₗ[K] M := (LinearMap.toSpanSingleton A M m).restrictScalars K
  let d (m : M) := Module.finrank K (LinearMap.range (f m))
  have bd (m : M) : d m ≤ Module.finrank K A := LinearMap.finrank_range_le _
  let S := (Finset.range (Module.finrank K A + 1)).filter (fun i => ∃ m, d m = i)
  have mem (m : M) : d m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (bd m)), m, rfl⟩
  obtain ⟨n, hn⟩ : S.Nonempty := ⟨_, mem 0⟩
  let t := S.max' ⟨n, hn⟩
  obtain ⟨m, hm⟩ : ∃ m, d m = t := (Finset.mem_filter.mp (S.max'_mem _)).2
  have inc (x : M) : LinearMap.range (f x) ≤ LinearMap.range (f m) := by
    rcases h (LinearMap.range (LinearMap.toSpanSingleton A M x)) (LinearMap.range (LinearMap.toSpanSingleton A M m)) with hl | hr
    · exact hl
    · have hr' : LinearMap.range (f m) ≤ LinearMap.range (f x) := hr
      by_contra hn'
      have hh := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge hr' hn')
      have hb := Finset.le_max' S (d x) (mem x)
      change d m < d x at hh
      omega
  have sur : Function.Surjective (f m) := fun x => inc x (show x ∈ LinearMap.range (f x) from ⟨1, one_smul A x⟩)
  exact ⟨Module.Finite.of_surjective (f m) sur, LinearMap.finrank_le_finrank_of_surjective sur⟩
