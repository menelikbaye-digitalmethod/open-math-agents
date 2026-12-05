import OMAStatements.S_mo_265118

open Finset

namespace OMA.X_mo_265118

theorem eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by decide +revert

end OMA.X_mo_265118

open OMA.X_mo_265118

theorem OMA.solution : type_of% @OMA.S_mo_265118.main := by
  intro n C i
  classical
  let _ : Fintype C := Fintype.ofFinite C
  constructor
  · rintro ⟨T, hT, he⟩
    have hi : (∏ c ∈ T, c.val i) = 1 := by
      simpa using congrFun he i
    have hones (c : C) (hc : c ∈ T) : c.val i = 1 := by
      rcases eq_zero_or_one (c.val i) with h0 | h1
      · have hz := prod_eq_zero (f := fun a : C => a.val i) hc h0
        rw [hi] at hz
        exact (one_ne_zero hz).elim
      · exact h1
    obtain ⟨c, hc⟩ := hT
    refine ⟨⟨c, hones c hc⟩, fun j hj => ?_⟩
    by_contra! h
    have hz : (∏ c ∈ T, c.val j) = 0 := by
      simpa [Pi.single_apply, Ne.symm hj] using congrFun he j
    have hs : (∏ c ∈ T, c.val j) = ∏ c ∈ T, c.val i :=
      prod_congr rfl fun c _ => (h c).symm
    rw [hs, hi] at hz
    exact one_ne_zero hz
  · rintro ⟨⟨w, hw⟩, h⟩
    let T : Finset C := univ.filter fun c => c.val i = 1
    have hT : T.Nonempty := ⟨w, mem_filter.mpr ⟨mem_univ w, hw⟩⟩
    refine ⟨T, hT, ?_⟩
    funext j
    by_cases hj : j = i
    · subst j
      rw [Pi.single_eq_same]
      exact prod_eq_one fun c hc => (mem_filter.mp hc).2
    · rw [Pi.single_eq_of_ne hj]
      have hc : ∃ c : C, c.val i = 1 ∧ c.val j = 0 := by
        obtain ⟨c, hc⟩ := h j hj
        rcases eq_zero_or_one (c.val i) with hci | hci
        · have hcj : c.val j = 1 := (eq_zero_or_one _).resolve_left (by simpa [hci] using hc.symm)
          rcases eq_zero_or_one (w.val j) with hwj | hwj
          · exact ⟨w, hw, hwj⟩
          · refine ⟨w + c, ?_, ?_⟩
            · change w.val i + c.val i = 1
              simp [hw, hci]
            · change w.val j + c.val j = 0
              rw [hwj, hcj]
              decide
        · have hcj : c.val j = 0 := (eq_zero_or_one _).resolve_right (by simpa [hci] using hc.symm)
          exact ⟨c, hci, hcj⟩
      obtain ⟨c, hci, hcj⟩ := hc
      exact prod_eq_zero (mem_filter.mpr ⟨mem_univ c, hci⟩ : c ∈ T) hcj
