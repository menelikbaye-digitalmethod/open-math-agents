import OMAReductions.R_Erdos932_erdos_932_R1

theorem OMA.solution : OMA.R_Erdos932_erdos_932_R1.H1 := by
  intro h
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨r, hr, m1, m2, h1, h12, h2, hq1, hq2⟩ := h (a + 1)
  refine ⟨r, ?_, by omega⟩
  have hp : 2 ≤ r.nth Nat.Prime := (Nat.prime_nth_prime r).two_le
  have key : ∀ m : ℕ, r.nth Nat.Prime < m →
      (∀ q : ℕ, q.Prime → q ∣ m → q < r.succ.nth Nat.Prime - r.nth Nat.Prime) →
      m.maxPrimeFac < r.succ.nth Nat.Prime - r.nth Nat.Prime := by
    intro m hm hq
    exact hq _ (Nat.prime_maxPrimeFac_of_one_lt m (by omega)) Nat.maxPrimeFac_dvd
  have hsub : ({m1, m2} : Finset ℕ) ⊆ (Finset.Ioo (r.nth Nat.Prime) (r.succ.nth Nat.Prime)).filter
      (fun m => m.maxPrimeFac < r.succ.nth Nat.Prime - r.nth Nat.Prime) := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · grind
    · grind
  have hcard : ({m1, m2} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
  show 2 ≤ _
  rw [← hcard]
  exact Finset.card_le_card hsub
