import OMAStatements.S_mo_258376
import Mathlib

-- Problem: sampling columns to recover targets (mo-258376)
-- A, B invertible so success iff a = b and supp a within s; counting gives the probability bound k/N.

open OMA.S_mo_258376 Filter Finset
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_258376.main := by
  classical
  have cr {K : Type} [Field K] {N : ℕ} (A B : Matrix.GeneralLinearGroup (Fin N) K)
      (a b : Fin N → K) (s : Finset (Fin N)) :
      success A B a b s ↔ a = b ∧ ∀ i, i ∉ s → a i = 0 := by
    have inj (M : Matrix.GeneralLinearGroup (Fin N) K) := Matrix.mulVec_injective_iff_isUnit.2 M.isUnit
    exact ⟨fun ⟨r, hr, hA, hB⟩ => by obtain rfl := inj A hA; exact ⟨inj B hB, hr⟩,
      fun ⟨e, hr⟩ => ⟨a, hr, rfl, e ▸ rfl⟩⟩
  have fo {N : ℕ} (k : ℕ) (a b : Fin N → ℚ) : prob k a b = (if a = b ∧ (supp a).card ≤ k then
      (((N - (supp a).card).choose (k - (supp a).card) : ℕ) : ℝ) / N.choose k else 0) := by
    by_cases e : a = b
    · subst b
      by_cases h : (supp a).card ≤ k
      · simp [prob, h, card_filter_powersetCard_subset _ _ _ (subset_univ _) h]
      · have : (univ.powersetCard k).filter (supp a ⊆ ·) = ∅ := eq_empty_iff_forall_notMem.2 fun s hs =>
          h ((card_le_card (mem_filter.1 hs).2).trans_eq (mem_powersetCard.1 (mem_filter.1 hs).1).2)
        simp [prob, h, this]
    · simp [prob, e]
  have sm {N k : ℕ} (hn : 0 < N) (hk : k ≤ N) (a b : Fin N → ℚ) (hnz : ¬(a = 0 ∧ b = 0)) :
      prob k a b ≤ (k : ℝ) / N := by
    by_cases same : a = b
    · subst b
      obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
        by_contra! h; exact hnz ⟨funext h, funext h⟩
      cases k with
      | zero =>
        have hp : 0 < (supp a).card := card_pos.2 ⟨i, by simp [supp, hi]⟩
        simp [fo, hp.ne']
      | succ j =>
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
        have hc := card_le_card (s := (univ.powersetCard (j+1)).filter (fun s => a = a ∧ supp a ⊆ s))
          (t := (univ.powersetCard (j+1)).filter (({i} : Finset (Fin (m+1))) ⊆ ·)) fun s hs =>
          let ⟨hs, _, hsu⟩ := mem_filter.1 hs
          mem_filter.2 ⟨hs, singleton_subset_iff.2 (hsu (by simp [supp, hi]))⟩
        rw [card_filter_powersetCard_subset _ _ _ (subset_univ _) (by simp)] at hc
        simp only [card_univ, Fintype.card_fin, card_singleton, Nat.add_one_sub_one] at hc
        unfold prob
        apply (div_le_div_iff₀ (by exact_mod_cast Nat.choose_pos hk) (by positivity)).2
        have := (Nat.mul_le_mul_right (m+1) hc).trans_eq (by simpa only [mul_comm] using Nat.add_one_mul_choose_eq m j)
        norm_cast
        simpa using this
    · simp [fo, same]; positivity
  refine ⟨fun N k A B a b => ⟨fun s => ?_, fo k a b⟩, fun N k a b dom rate => ⟨?_, fun hz => ⟨1, one_pos, ?_⟩⟩⟩
  · have eqr : (fun i => (a i : ℝ)) = (fun i => (b i : ℝ)) ↔ a = b :=
      ⟨fun e => funext fun i => by exact_mod_cast congrFun e i, by rintro rfl; rfl⟩
    rw [cr, cr, eqr]
    have : (∀ i, i ∉ s → a i = 0) ↔ supp a ⊆ s := by
      simp only [supp, subset_iff, mem_filter, mem_univ, true_and]
      exact forall_congr' fun i => not_imp_comm
    simp [this]
  · rintro ⟨ε, hε, hp⟩
    filter_upwards [dom, hp, rate.eventually_lt_const hε] with n hn hlo hhi
    by_contra h
    linarith [sm hn.1 hn.2 (a n) (b n) h]
  · filter_upwards [dom, hz] with n hn h
    rw [h.1, h.2, fo]
    simp [supp, (Nat.choose_pos hn.2).ne']
