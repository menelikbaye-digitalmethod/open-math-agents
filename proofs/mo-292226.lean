import OMAStatements.S_mo_292226

namespace OMA.X_mo_292226

open OMA.S_mo_292226

variable {m : ℕ}

private abbrev east : Site 2 m := Pi.single 0 1
private abbrev north : Site 2 m := Pi.single 1 1

private lemma cannot_activate (A : Finset (Site 2 m)) (z : Site 2 m)
    (he : z + east ∉ A ∨ z - east ∉ A)
    (hn : z + north ∉ A ∨ z - north ∉ A) : z ∉ step 3 A := by
  classical
  simp only [step, Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_two]
  change ¬ 3 ≤ ((if z + east ∈ A then 1 else 0) + (if z - east ∈ A then 1 else 0)) +
    ((if z + north ∈ A then 1 else 0) + (if z - north ∈ A then 1 else 0))
  split_ifs <;> simp_all

private def blocked (A : Finset (Site 2 m)) : Prop :=
  ∃ x : Site 2 m, (x ∉ A ∧ x + east + north ∉ A) ∨
    (x + east ∉ A ∧ x + north ∉ A)

private lemma blocked_step {A : Finset (Site 2 m)} (h : blocked A) : blocked (step 3 A) := by
  obtain ⟨x, h | h⟩ := h
  · refine ⟨x, Or.inr ⟨cannot_activate A _ (.inr ?_) (.inl h.2),
      cannot_activate A _ (.inl ?_) (.inr ?_)⟩⟩
    · simpa using h.1
    · simpa only [add_right_comm] using h.2
    · simpa using h.1
  · refine ⟨x, Or.inl ⟨cannot_activate A _ (.inl h.1) (.inl h.2),
      cannot_activate A _ (.inr ?_) (.inr ?_)⟩⟩
    · simpa only [add_right_comm x east north, add_sub_cancel_right] using h.2
    · simpa using h.1

private lemma lower_bound (A : Finset (Site 2 m))
    (h : ∃ t : ℕ, (step 3)^[t] A = Finset.univ) :
    (m + 3)^2 ≤ 2 * A.card := by
  classical
  obtain ⟨t, ht⟩ := h
  have no_block : ¬ blocked A := by
    intro ha
    have hb (k : ℕ) : blocked ((step 3)^[k] A) := by
      induction k with
      | zero => exact ha
      | succ k ih => simpa only [Function.iterate_succ_apply'] using blocked_step ih
    obtain ⟨x, hx⟩ := ht ▸ hb t
    simp at hx
  let shift : Site 2 m → Site 2 m := fun x => x - north - east
  have cover : Finset.univ ⊆ A ∪ A.image shift := by
    intro x _
    by_cases hx : x ∈ A
    · exact Finset.mem_union_left _ hx
    · have hop : x + east + north ∈ A := by
        by_contra hn
        exact no_block ⟨x, Or.inl ⟨hx, hn⟩⟩
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hop, by simp [shift]⟩)
  have hc := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have hi := Finset.card_image_le (f := shift) (s := A)
  have hu : (Finset.univ : Finset (Site 2 m)).card = (m + 3)^2 := by
    simp [Site, Fintype.card_pi]
  omega

end OMA.X_mo_292226

open OMA.S_mo_292226 OMA.X_mo_292226 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_292226.main) := by
  intro h
  obtain ⟨C, hC, M, hM⟩ := h 2 (by decide) 3 (Or.inr rfl)
  obtain ⟨k : ℕ, hk⟩ := exists_nat_gt (6 * C)
  let m := max M k
  obtain ⟨A, ht, herr⟩ := hM m (le_max_left ..)
  have hsize : (m + 3 : ℝ)^2 ≤ 2 * (A.card : ℝ) := by exact_mod_cast lower_bound A ht
  have hm : (k : ℝ) ≤ m := by exact_mod_cast (le_max_right M k)
  norm_num at herr
  have hub := (abs_le.mp herr).2
  have hpos : 0 < (m + 3 : ℝ) := by positivity
  nlinarith [mul_pos (show 0 < (m + 3 : ℝ) - 6 * C by linarith) hpos]
