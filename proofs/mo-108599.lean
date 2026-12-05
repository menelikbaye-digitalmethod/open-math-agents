import OMAStatements.S_mo_108599

open OMA.S_mo_108599

theorem filter108599 {N : ℕ} (S : Finset (Fin N → Bool)) (i : Fin N) :
    (S.powersetCard 2).filter (fun P => ∀ s ∈ P, s i = true) =
      (S.filter fun s => s i = true).powersetCard 2 := by
  ext P
  simp only [Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨hPS, hc⟩, hP⟩
    exact ⟨fun s hs => Finset.mem_filter.2 ⟨hPS hs, hP s hs⟩, hc⟩
  · rintro ⟨hPS, hc⟩
    exact ⟨⟨fun s hs => (Finset.mem_filter.1 (hPS hs)).1, hc⟩,
      fun s hs => (Finset.mem_filter.1 (hPS hs)).2⟩

theorem OMA.solution : type_of% @OMA.S_mo_108599.main := by
  intro N K S _ _
  unfold expectedShared shared
  rw [← Finset.sum_div]
  congr 1
  have h : ∀ P ∈ S.powersetCard 2,
      (((Finset.univ.filter fun i : Fin N => ∀ s ∈ P, s i = true).card : ℕ) : ℚ) =
        ∑ i : Fin N, if (∀ s ∈ P, s i = true) then (1 : ℚ) else 0 := by
    intro P _
    rw [Finset.card_filter]
    push_cast
    rfl
  rw [Finset.sum_congr rfl h, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, filter108599,
    Finset.card_powersetCard]
