import OMAStatements.S_mo_459641
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_459641.main := by
  intro H _ _ k hk
  have eqClass (u v : H) : k.range.mkQ u = k.range.mkQ v ↔ ∃ c : ℝ, v = u + k c := by
    rw [eq_comm]
    change Submodule.Quotient.mk v = Submodule.Quotient.mk u ↔ _
    rw [Submodule.Quotient.eq]
    constructor
    · rintro ⟨c,hc⟩
      exact ⟨c, by rw [hc]; abel⟩
    · rintro ⟨c,rfl⟩
      exact ⟨c, by abel⟩
  refine ⟨?_, eqClass, ?_⟩
  · intro q
    obtain ⟨u,rfl⟩ := k.range.mkQ_surjective q
    refine ⟨u, ?_⟩
    ext v
    change k.range.mkQ v = k.range.mkQ u ↔ ∃ c : ℝ, u + k c = v
    rw [eq_comm, eqClass]
    simp only [eq_comm]
  · ext x
    constructor
    · intro _
      exact Set.mem_univ x
    · intro _
      exact ⟨(x,0), by simp⟩
