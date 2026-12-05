import OMAStatements.S_oeis_a349536

open OMA.S_oeis_a349536

private noncomputable instance : DecidablePred IsHyp :=
  fun z => Classical.propDecidable (IsHyp z)

private theorem bounded_iff (z : ℕ) :
    (∃ x ∈ Finset.range z, ∃ y ∈ Finset.range z, 0 < x ∧ 0 < y ∧ x^2+y^2=z^2) ↔ IsHyp z := by
  simp only [Finset.mem_range, IsHyp]

private theorem hyp_infinite : (Set.ofPred IsHyp).Infinite := by
  apply Set.infinite_of_injective_forall_mem (f := fun j : ℕ => 5*(j+1)) (by
    intro i j h
    change 5*(i+1) = 5*(j+1) at h
    omega)
  intro j
  exact ⟨3*(j+1), by omega, 4*(j+1), by omega, by omega, by omega, by ring⟩

private theorem count_of_valid {z : ℕ} (s : Finset (ℕ × ℕ))
    (hs : ∀ p ∈ s, p.1 < z ∧ p.2 < z ∧ 0 < p.1 ∧ p.1 < p.2 ∧ p.1^2+p.2^2=z^2) :
    s.card ≤ T z := by
  unfold T
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  obtain ⟨h1,h2,h3,h4,h5⟩ := hs p hp
  exact ⟨⟨h1,h2⟩,h3,h4,h5⟩

private theorem three_triples : 3 ≤ T 65 := by
  let s : Finset (ℕ × ℕ) := {(16,63),(25,60),(33,56)}
  have hcard : s.card = 3 := by decide
  rw [← hcard]
  apply count_of_valid
  intro p hp
  simp only [s, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> decide +kernel

private theorem impossible (j : ℕ) (hjlo : 1 ≤ j) (hh : h (j+1) = 65) :
    ¬ ((a (j + 1) : ℤ) - a j = 2 ^ (m (h (j + 1)) - 1)) := by
  intro he
  have hsmall : h j < h (j+1) := by
    unfold h
    exact (Nat.nth_lt_nth hyp_infinite).2 (by omega)
  rw [hh] at hsmall he
  have hm : m 65 = 2 := by decide +kernel
  norm_num [hm] at he
  have hsubset : insert 65 (Finset.Icc 1 (h j)) ⊆ Finset.Icc 1 65 := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_Icc] at hi ⊢
    rcases hi with rfl | hi <;> omega
  have hadd := Finset.sum_le_sum_of_subset (f := T) hsubset
  rw [Finset.sum_insert (by simp; omega)] at hadd
  have hdiff : T 65 + a j ≤ a (j+1) := by
    unfold a
    rw [hh]
    exact hadd
  have := three_triples
  omega

private theorem count_bound (z : ℕ) (s : Finset ℕ)
    (hrange : s ⊆ Finset.range z) (hskip : ∀ t ∈ s, ¬ IsHyp t) :
    Nat.count IsHyp z ≤ z - s.card := by
  rw [Nat.count_eq_card_filter_range]
  calc
    _ ≤ (Finset.range z \ s).card := by
      apply Finset.card_le_card
      intro t ht
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_sdiff.mpr ⟨h1, fun h3 => hskip t h3 h2⟩
    _ = z - s.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hrange, Finset.card_range]

private theorem five_is_hyp : IsHyp 5 :=
  ⟨3, by decide, 4, by decide, by decide, by decide, by decide⟩

private theorem sixty_five_is_hyp : IsHyp 65 :=
  ⟨16, by decide, 63, by decide, by decide, by decide, by decide⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a349536.main) := by
  intro H
  generalize hj : Nat.count IsHyp 65 = j
  have hjlo : 1 ≤ j := by
    rw [← hj, Nat.count_eq_card_filter_range]
    apply Finset.card_pos.mpr
    exact ⟨5, Finset.mem_filter.mpr ⟨by decide, five_is_hyp⟩⟩
  have hjhi : j < 58 := by
    let s : Finset ℕ := {0,1,2,3,4,6,7,8}
    have hcard : s.card = 8 := by decide
    have hrange : s ⊆ Finset.range 65 := by
      intro z hz
      simp [s] at hz
      exact Finset.mem_range.mpr (by omega)
    have hskip : ∀ z ∈ s, ¬ IsHyp z := by
      intro z hz
      have hn : z ≤ 8 := by simp [s] at hz; omega
      have h5 : z ≠ 5 := by
        intro he
        subst z
        exact (by decide : 5 ∉ s) hz
      rw [← bounded_iff]
      interval_cases z <;> first | contradiction | decide +kernel
    have hle := count_bound 65 s hrange hskip
    rw [hcard, hj] at hle
    exact Nat.lt_succ_of_le hle
  have hh : h (j+1) = 65 := by
    simp only [h, Nat.add_sub_cancel, ← hj]
    exact Nat.nth_count sixty_five_is_hyp
  exact impossible j hjlo hh (H j hjlo hjhi)