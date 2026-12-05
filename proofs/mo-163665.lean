import OMAStatements.S_mo_163665

open OMA.S_mo_163665

private def Last (A : Finset ℕ) (n p : ℕ) : Prop :=
  p ≤ n ∧ (∀ u ≤ n, height A p ≤ height A u) ∧
    ∀ u, p < u → u ≤ n → height A p < height A u

private theorem last_spec (A : Finset ℕ) (n : ℕ) : Last A n (lastMinimum A n) := by
  induction n with
  | zero => simp [lastMinimum, Last] <;> omega
  | succ n ih =>
    obtain ⟨hb, hm, hs⟩ := ih
    rw [lastMinimum]
    split_ifs with h
    · refine ⟨le_rfl, ?_, by omega⟩
      intro u hu
      rcases Nat.lt_or_eq_of_le hu with hu|rfl
      · exact h.trans (hm u (by omega))
      · exact le_rfl
    · refine ⟨by omega, ?_, ?_⟩
      · intro u hu
        rcases Nat.lt_or_eq_of_le hu with hu|rfl
        · exact hm u (by omega)
        · omega
      · intro u hp hu
        rcases Nat.lt_or_eq_of_le hu with hu|rfl
        · exact hs u hp (by omega)
        · omega

private theorem last_unique {A : Finset ℕ} {n p q : ℕ}
    (hp : Last A n p) (hq : Last A n q) : p = q := by
  obtain ⟨hp, mp, sp⟩ := hp
  obtain ⟨hq, mq, sq⟩ := hq
  rcases lt_trichotomy p q with h|h|h
  · exact False.elim ((sp q h hq).not_ge (mq p hp))
  · exact h
  · exact False.elim ((sq p h hp).not_ge (mp q hq))

private theorem shift (A : Finset ℕ) (p u : ℕ) (ha : p+1 ∉ A) :
    height (insert (p+1) A) u = height A u - (if p < u then 2 else 0) := by
  induction u with
  | zero => simp [height]
  | succ u ih =>
    simp only [height, ih, Finset.mem_insert, Nat.add_right_cancel_iff]
    by_cases he : u = p
    · subst u
      simp [ha]
      omega
    · by_cases h : u+1 ∈ A <;> by_cases h' : p < u <;>
        simp [he, h, h', show (p < u+1) ↔ p < u by omega] <;> omega

private theorem insertion_first_iff_last {A : Finset ℕ} {p n : ℕ} (ha : p+1 ∉ A) (hb : p+1 ≤ n) :
    firstMinimum (insert (p+1) A) n (p+1) ↔ Last A n p := by
  have step : height A (p+1) = height A p + 1 := by simp [height, ha]
  have ht := shift A p (p+1) ha
  simp only [Nat.lt_succ_self, if_true] at ht
  constructor
  · rintro ⟨_, hlt, hle⟩
    refine ⟨by omega, ?_, ?_⟩
    · intro u hu
      have hx := shift A p u ha
      by_cases h : p < u
      · have hg := hle u hu
        simp [h] at hx
        omega
      · have hg := hlt u (by omega)
        simp [h] at hx
        omega
    · intro u hp hu
      have hx := shift A p u ha
      have hg := hle u hu
      simp [hp] at hx
      omega
  · rintro ⟨_, hm, hs⟩
    refine ⟨hb, ?_, ?_⟩
    · intro u hu
      have hx := shift A p u ha
      have hg := hm u (by omega)
      simp [show ¬p<u by omega] at hx
      omega
    · intro u hu
      have hx := shift A p u ha
      by_cases h : p < u
      · have hg := hs u h hu
        simp [h] at hx
        omega
      · have hg := hm u hu
        simp [h] at hx
        omega

theorem OMA.solution : type_of% @OMA.S_mo_163665.main := by
  intro k i M hM _ j A _ _
  let n := 2*k+1
  have hL := last_spec A n
  change ¬ inRestrictedImage n M A ↔ lastMinimum A n + 1 ∉ M
  apply not_congr
  constructor
  · rintro ⟨p, hmem, ha, hf⟩
    have he := last_unique ((insertion_first_iff_last ha hf.1).mp hf) hL
    simpa [← he] using hmem
  · intro hmem
    obtain ⟨_, hn⟩ := Finset.mem_Icc.mp (hM hmem)
    have ha : lastMinimum A n + 1 ∉ A := by
      intro hin
      have hles := hL.2.1 _ hn
      simp [height, hin] at hles
    exact ⟨_, hmem, ha, (insertion_first_iff_last ha hn).mpr hL⟩
