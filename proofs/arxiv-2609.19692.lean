import OMAStatements.S_arxiv_2609_19692
import Mathlib

open OMA.S_arxiv_2609_19692 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_19692.main := by
  intro m n hm hmn
  have hnm : n - m + m = n := Nat.sub_add_cancel hmn.le
  have hn0 : n ≠ 0 := by omega
  have hnm0 : n - m ≠ 0 := by omega
  apply le_antisymm
  · refine closure_minimal ?_ (isClosed_eq (by fun_prop) (by fun_prop))
    rintro _ ⟨⟨x, y⟩, ⟨hx, hxy⟩, rfl⟩
    simp only [Set.mem_setOf_eq] at hxy ⊢
    rw [div_pow, ← hxy, eq_div_iff (pow_ne_zero _ (by
      intro hy0
      apply hx
      have : x ^ n = 0 := by rw [← hxy, hy0, zero_pow hm.ne']
      exact pow_eq_zero_iff hn0 |>.mp this)), ← pow_add, hnm]
  · rintro ⟨a, b⟩ h
    simp only [Set.mem_setOf_eq] at h
    by_cases hb : b = 0
    · have ha : a = 0 := by
        rw [hb, zero_pow hnm0] at h
        exact pow_eq_zero_iff hn0 |>.mp h.symm
      subst ha hb
      let g : ℂ → ℂ × ℂ := fun t => (t ^ (n - m), t ^ n)
      have hg : Continuous g := by fun_prop
      have hmaps : Set.MapsTo g ({0}ᶜ : Set ℂ) (normalizedTangents m n) := by
        intro t ht
        have ht0 : t ≠ 0 := ht
        refine ⟨(t ^ m, t ^ n), ⟨pow_ne_zero _ ht0, by ring⟩, ?_⟩
        simp only [g, Prod.mk.injEq, and_true]
        rw [div_eq_iff (pow_ne_zero _ ht0), ← pow_add, hnm]
      have h0 : (0 : ℂ) ∈ closure ({0}ᶜ : Set ℂ) := by
        rw [closure_compl_singleton]; trivial
      have := map_mem_closure hg h0 hmaps
      simpa [g, zero_pow hnm0, zero_pow hn0] using this
    · have ha : a ≠ 0 := by
        intro ha0
        rw [ha0, zero_pow hn0] at h
        exact hb (pow_eq_zero_iff hnm0 |>.mp h)
      apply subset_closure
      refine ⟨(b / a, b), ⟨div_ne_zero hb ha, ?_⟩, ?_⟩
      · simp only
        rw [div_pow, ← h, eq_div_iff (pow_ne_zero _ hb), ← pow_add,
          Nat.add_sub_cancel' hmn.le]
      · simp only [Prod.mk.injEq, and_true]
        field_simp
