import OMAStatements.S_oeis_a257706

namespace OMA.S_oeis_a257706

private theorem positive_available (l : List (ℤ × ℤ)) (x : ℤ) :
    ∃ h : ℤ, 0 < h ∧ h ∉ l.map Prod.snd ∧ x + h ∉ l.map Prod.fst := by
  have bounds : ∃ h : ℤ, 0 < h ∧ ∀ p ∈ l, p.2 < h ∧ p.1 < x + h := by
    induction l with
    | nil => exact ⟨1, by simp⟩
    | cons p l ih =>
      obtain ⟨h, hp, hb⟩ := ih
      refine ⟨max h (max p.2 (p.1 - x)) + 1, by omega, ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · omega
      · have := hb q hq
        omega
  obtain ⟨h, hp, hb⟩ := bounds
  refine ⟨h, hp, ?_, ?_⟩
  · intro hm
    obtain ⟨p, hp, he⟩ := List.mem_map.mp hm
    have := (hb p hp).1
    omega
  · intro hm
    obtain ⟨p, hp, he⟩ := List.mem_map.mp hm
    have := (hb p hp).2
    omega

private theorem step_above_one (l : List (ℤ × ℤ)) (x : ℤ)
    (hx : x = 0 ∨ 1 < x) (hone : 1 ∈ l.map Prod.snd) :
    1 < x + step l x := by
  unfold step
  split
  · rename_i hex
    have hm : sSup {h : ℤ | 1 - x < h ∧ h < 0 ∧ h ∉ l.map Prod.snd ∧
        x + h ∉ l.map Prod.fst} ∈
        {h : ℤ | 1 - x < h ∧ h < 0 ∧ h ∉ l.map Prod.snd ∧
          x + h ∉ l.map Prod.fst} :=
      Int.csSup_mem hex ⟨0, fun _ hh => le_of_lt hh.2.1⟩
    have := hm.1
    omega
  · have hm : sInf {h : ℤ | 0 < h ∧ h ∉ l.map Prod.snd ∧
        x + h ∉ l.map Prod.fst} ∈
        {h : ℤ | 0 < h ∧ h ∉ l.map Prod.snd ∧ x + h ∉ l.map Prod.fst} :=
      Int.csInf_mem (positive_available l x) ⟨0, fun _ hh => le_of_lt hh.1⟩
    have hp := hm.1
    have hne : sInf {h : ℤ | 0 < h ∧ h ∉ l.map Prod.snd ∧
        x + h ∉ l.map Prod.fst} ≠ 1 := by
      intro he
      exact hm.2.1 (he.symm ▸ hone)
    omega

/-- The initial difference remains in the history, and every move lands above 1. -/
private theorem hist_invariant (k : ℕ) :
    1 ∈ (hist k).map Prod.snd ∧
    (((hist k).headD (0, 0)).1 = 0 ∨ 1 < ((hist k).headD (0, 0)).1) := by
  induction k with
  | zero => simp [hist]
  | succ k ih =>
    rw [hist]
    exact ⟨List.mem_cons_of_mem _ ih.1, Or.inr (step_above_one _ _ ih.2 ih.1)⟩

end OMA.S_oeis_a257706

open OMA.S_oeis_a257706

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a257706.main) := by
  intro h
  obtain ⟨n, hn, he⟩ := h.1.surjOn (show (0 : ℤ) ≤ 1 by decide)
  have hn' : n ≠ 0 := by
    change 1 ≤ n at hn
    omega
  have hx := (hist_invariant (n - 1)).2
  rw [a, if_neg hn'] at he
  omega
