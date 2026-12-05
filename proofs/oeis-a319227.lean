import OMAStatements.S_oeis_a319227

-- Counterexample n = 257, q = 3 (the same trajectory tail as the first proof, which used n = 171):
-- the pairs (41, 47), (47, 53) and (251, 257) are adjacent in the sorted odd trajectory.
open OMA.S_oeis_a319227

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a319227.main) := by
  intro h
  have all : ∀ x ∈ trajectory 257, ∃ k : Fin 123, collatzStep^[k.val] 257 = x := by
    rintro x ⟨k, rfl⟩
    by_cases hk : k < 123
    · exact ⟨⟨k, hk⟩, rfl⟩
    · refine ⟨⟨122, by decide⟩, ?_⟩
      have e : k = k - 122 + 122 := by omega
      rw [e, Function.iterate_add_apply, (by decide +kernel : collatzStep^[122] 257 = 1),
        Function.iterate_fixed (by decide : collatzStep 1 = 1)]
  have D : ∀ p ∈ ({41, 47, 251} : Finset ℕ), p.Prime ∧ (p + 6).Prime ∧
      (∃ k : Fin 123, collatzStep^[k.val] 257 = p) ∧ p % 2 = 1 ∧
      (∃ k : Fin 123, collatzStep^[k.val] 257 = p + 6) ∧ (p + 6) % 2 = 1 ∧
      ∀ k : Fin 123, collatzStep^[k.val] 257 % 2 = 1 →
        ¬ (p < collatzStep^[k.val] 257 ∧ collatzStep^[k.val] 257 < p + 6) := by decide +kernel
  have m : (({41, 47, 251} : Finset ℕ) : Set ℕ) ⊆ pairStarts 257 3 := by
    intro p hp
    obtain ⟨h1, h2, ⟨i, hi⟩, h3, ⟨j, hj⟩, h4, h5⟩ := D p hp
    exact ⟨h1, h2, ⟨⟨i, hi⟩, h3⟩, ⟨⟨j, hj⟩, h4⟩, fun r hr => by
      obtain ⟨k, rfl⟩ := all r hr.1
      exact h5 k hr.2⟩
  have c := (Set.encard_mono m).trans (h 257 (by decide) 3 (by decide))
  rw [Set.encard_coe_eq_coe_finsetCard] at c
  exact absurd c (by decide)
