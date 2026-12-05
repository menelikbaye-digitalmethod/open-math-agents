import OMAStatements.S_mo_22081

open OMA.S_mo_22081

theorem OMA.solution : type_of% @OMA.S_mo_22081.main := by
  classical
  intro α _
  let score (P Q : Setoid α) : ℚ := if Fintype.card α = 0 then 1 else
    (∑ x, overlap P Q x) / (Fintype.card α : ℚ)
  refine ⟨score, fun P Q => ⟨rfl, ?_⟩⟩
  have mem (S : Setoid α) (x y : α) : y ∈ cluster S x ↔ S.r x y := by simp [cluster]
  have pos (S : Setoid α) (x : α) : 0 < ((cluster S x).card : ℚ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨x, (mem S x x).2 (S.refl x)⟩
  have bounds (A B : Setoid α) (x : α) : 0 ≤ overlap A B x ∧ overlap A B x ≤ 1 := by
    unfold overlap
    constructor
    · positivity
    · rw [div_le_one (pos A x)]
      exact_mod_cast Finset.card_le_card (Finset.inter_subset_left)
  by_cases h : Fintype.card α = 0
  · haveI : IsEmpty α := Fintype.card_eq_zero_iff.mp h
    have heq : P = Q := by ext x; exact isEmptyElim x
    simp [score, h, heq]
  have hn : 0 < (Fintype.card α : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have sum_one : (∑ _ : α, (1 : ℚ)) = Fintype.card α := by simp
  have perf (A B : Setoid α) : score A B = 1 ↔ A ≤ B := by
    simp only [score, if_neg h, div_eq_one_iff_eq hn.ne']
    constructor
    · intro hass x y hxy
      have hz : ∑ v : α, (1 - overlap A B v) = 0 := by rw [Finset.sum_sub_distrib, sum_one, hass, sub_self]
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => sub_nonneg.mpr (bounds A B v).2)).mp hz x (Finset.mem_univ _)
      have hf : overlap A B x = 1 := by linarith
      have hc := (div_eq_one_iff_eq (pos A x).ne').mp hf
      have hcard : (cluster A x ∩ cluster B x).card = (cluster A x).card := by exact_mod_cast hc
      have he := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hcard.ge
      have hx : y ∈ cluster A x ∩ cluster B x := he.symm ▸ (mem A x y).2 hxy
      exact (mem B x y).1 (Finset.mem_inter.mp hx).2
    · intro hab
      rw [← sum_one]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hs : cluster A x ⊆ cluster B x := fun y hy => (mem B x y).2 (hab ((mem A x y).1 hy))
      simp [overlap, Finset.inter_eq_left.mpr hs, (pos A x).ne']
  refine ⟨?_, ?_, ?_⟩
  · exact (show 0 ≤ (∑ x, overlap P Q x) / (Fintype.card α : ℚ) from
      div_nonneg (Finset.sum_nonneg fun x _ => (bounds P Q x).1) hn.le) |> (by simpa [score, h] using ·)
  · simp only [score, if_neg h, div_le_one hn]
    rw [← sum_one]
    exact Finset.sum_le_sum fun x _ => (bounds P Q x).2
  · rw [perf, perf, le_antisymm_iff]
