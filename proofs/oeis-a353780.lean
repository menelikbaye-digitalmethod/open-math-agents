import OMAStatements.S_oeis_a353780

open OMA.S_oeis_a353780

lemma b (d : ℕ) (hd : d < 10) : d ∈ Nat.digits 10 1023456789 := by
  interval_cases d <;> decide
lemma c (l : List ℕ) (e : l.getLastD 0 = 1023456789) : next l = 0 := by
  classical
  have i : l ≠ [] := by intro h; simp [h] at e
  unfold next
  rw [if_neg i]
  apply Nat.sInf_eq_zero.mpr
  right
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro m hm
  obtain ⟨hmpos, _, _, _, hd⟩ := hm
  obtain ⟨d, hdm⟩ := List.exists_mem_of_ne_nil (Nat.digits 10 m) (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega))
  have g : d < 10 := Nat.digits_lt_base (by decide) hdm
  have f := hd d hdm
  rw [e] at f
  exact f (b d g)
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a353780.main) := by
  rintro ⟨hpos, _, hsur⟩
  obtain ⟨n, hn⟩ := hsur 1023456789 (by decide)
  have e : (pre (n+1)).getLastD 0 = 1023456789 := by
    simpa [pre, a] using hn
  have j : a (n+1) = 0 := c _ e
  have := hpos (n+1)
  omega