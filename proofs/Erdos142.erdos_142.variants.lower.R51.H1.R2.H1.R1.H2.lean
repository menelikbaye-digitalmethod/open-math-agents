import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H1_R2_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R51.H1.R2.H1.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R51.H1.R2.H1.R1
-- Credit: @so-dev000
-- H2 := ∀ (S : Finset ℕ) (q : ℕ), 0 < q → ∀ c : ℕ → Fin q,     ∃ j : Fin q, S.card ≤ q * (S.filter (fun x => c x = j)).card

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R2_H1_R1.H2 := by
  intro S q hq c
  classical
  have hsum : S.card = ∑ j : Fin q, (S.filter (fun x => c x = j)).card :=
    Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (c x))
  by_contra h
  push_neg at h
  have hne : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, hq⟩, Finset.mem_univ _⟩
  have hlt : ∑ j : Fin q, q * (S.filter (fun x => c x = j)).card < ∑ _j : Fin q, S.card :=
    Finset.sum_lt_sum_of_nonempty hne (fun j _ => h j)
  rw [← Finset.mul_sum, ← hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hlt
  exact lt_irrefl _ hlt
