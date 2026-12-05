import OMAStatements.S_arxiv_2512_23478
import Mathlib

open OMA.S_arxiv_2512_23478

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_23478.main := by
  intro V _ _ _ roots S hN α _ hα0 hex
  classical
  have key : ∀ P ∈ S, ∀ Q ∈ S, α ∈ P → α ∈ Q → P ≤ Q ∨ Q ≤ P := by
    intro P hP Q hQ haP haQ
    by_contra hc
    push_neg at hc
    have hPQ : P ≠ Q := fun h => hc.1 (h ▸ le_rfl)
    obtain ⟨hind, _⟩ := hN {P, Q}
      (by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption)
      (by
        intro A hA B hB hAB
        simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
        rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
        · exact absurd rfl hAB
        · exact ⟨hc.1, hc.2⟩
        · exact ⟨hc.2, hc.1⟩
        · exact absurd rfl hAB)
    have hd : Disjoint P Q :=
      hind.pairwiseDisjoint (by simp) (by simp) hPQ
    have hm : α ∈ P ⊓ Q := ⟨haP, haQ⟩
    rw [disjoint_iff.1 hd] at hm
    exact hα0 ((Submodule.mem_bot ℂ).1 hm)
  refine ⟨fun P hP Q hQ _ => key P hP.1 Q hQ.1 hP.2 hQ.2, ?_⟩
  have hne : (S.filter (fun P => α ∈ P)).Nonempty := by
    obtain ⟨P, hP, haP⟩ := hex
    exact ⟨P, Finset.mem_filter.2 ⟨hP, haP⟩⟩
  obtain ⟨P, hPm, hmin⟩ := (S.filter (fun P => α ∈ P)).exists_min_image
    (fun P => Module.finrank ℂ P) hne
  rw [Finset.mem_filter] at hPm
  have hleast : IsLeast {Q : Submodule ℂ V | Q ∈ S ∧ α ∈ Q} P := by
    refine ⟨hPm, fun Q hQ => ?_⟩
    rcases key P hPm.1 Q hQ.1 hPm.2 hQ.2 with h | h
    · exact h
    · have hr := hmin Q (Finset.mem_filter.2 hQ)
      have := Submodule.eq_of_le_of_finrank_le h hr
      rw [this]
  exact ⟨P, hleast, fun Q hQ => hQ.unique hleast⟩
