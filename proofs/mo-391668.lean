import OMAStatements.S_mo_391668
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_391668.main) := by
  intro h
  have h1 : ∀ s : Finset (Fin 2), s ≠ ∅ → s ≠ {0} → ∀ i : Fin 2,
      (Equiv.swap (0 : Fin 2) 1 i ∈ s ↔ i.val < s.card) := by decide
  have h2 : ∀ s : Finset (Fin 2), (0 : Fin 2) ∈ s → ∀ i : Fin 2,
      ((1 : Equiv.Perm (Fin 2)) i ∈ s ↔ i.val < s.card) := by decide
  obtain ⟨σ, x, hx⟩ := h 1 (fun σ => {x | (if x.val 0 = 0 then Equiv.swap (0 : Fin 2) 1 else 1) = σ}) (by
    intro s hs x hsupp
    refine ⟨if x.val 0 = 0 then Equiv.swap (0 : Fin 2) 1 else 1, ?_, ?_⟩
    swap
    · exact Set.mem_setOf_eq ▸ rfl
    by_cases h0 : x.val 0 = 0
    · rw [if_pos h0]
      refine h1 s hs.ne_empty ?_
      rintro rfl
      have h3 : x.val 1 = 0 := hsupp 1 (by decide)
      have h4 : ∑ i : Fin 2, x.val i = 1 := x.2.2
      rw [Fin.sum_univ_two] at h4
      linarith
    · rw [if_neg h0]
      refine h2 s ?_
      by_contra hc
      exact h0 (hsupp 0 hc))
  have e0 := hx σ ⟨0, fun i => by rw [add_zero]⟩
  have e1 := hx ((Equiv.addRight (1 : Fin 2)).trans σ) ⟨1, fun i => rfl⟩
  simp only [Set.mem_setOf_eq] at e0 e1
  have e : σ = (Equiv.addRight (1 : Fin 2)).trans σ := e0.symm.trans e1
  have e2 : (0 : Fin 2) = 0 + 1 := σ.injective (Equiv.congr_fun e 0)
  exact absurd e2 (by decide)
