import OMAStatements.S_oeis_a338799

open OMA.S_oeis_a338799

/-- A shared base cancels, and injectivity of the power map identifies the other base.
The nondecreasing order then identifies the two pairs. -/
private theorem disjoint_of_distinct_pairs {n a b c d : ℕ} (hn : n ≠ 0)
    (hab : a ≤ b) (hcd : c ≤ d) (hsum : a ^ n + b ^ n = c ^ n + d ^ n)
    (hdistinct : (a, b) ≠ (c, d)) :
    ∀ i j : Fin 2, (![a, b] : Fin 2 → ℕ) i ≠ (![c, d] : Fin 2 → ℕ) j := by
  have powerInjective := Nat.pow_left_injective (n := n) hn
  intro i j
  fin_cases i <;> fin_cases j
  · intro hac
    change a = c at hac
    subst c
    have hbd : b = d := powerInjective (Nat.add_left_cancel hsum)
    exact hdistinct (by rw [hbd])
  · intro had
    change a = d at had
    subst d
    have hbc : b = c := powerInjective (Nat.add_left_cancel (hsum.trans (Nat.add_comm _ _)))
    have hac : a = c := by omega
    exact hdistinct (Prod.ext hac (hbc.trans hac.symm))
  · intro hbc
    change b = c at hbc
    subst c
    have had : a = d := powerInjective (Nat.add_right_cancel (hsum.trans (Nat.add_comm _ _)))
    have hab' : a = b := by omega
    exact hdistinct (Prod.ext hab' (hab'.symm.trans had))
  · intro hbd
    change b = d at hbd
    subst d
    have hac : a = c := powerInjective (Nat.add_right_cancel hsum)
    exact hdistinct (by rw [hac])

theorem OMA.solution : type_of% @OMA.S_oeis_a338799.main := by
  intro lps n hn
  have unique (value : ℕ) : {p | Represents n value p}.Subsingleton := by
    rintro ⟨a, b⟩ ⟨ha, hab, hleft⟩ ⟨c, d⟩ ⟨hc, hcd, hright⟩
    by_contra hdistinct
    have hsum := hleft.trans hright.symm
    have hdisjoint := disjoint_of_distinct_pairs (by omega) hab hcd hsum hdistinct
    have hpositiveLeft : ∀ i : Fin 2, 0 < (![a, b] : Fin 2 → ℕ) i := by
      intro i
      fin_cases i
      · exact ha
      · exact lt_of_lt_of_le ha hab
    have hpositiveRight : ∀ j : Fin 2, 0 < (![c, d] : Fin 2 → ℕ) j := by
      intro j
      fin_cases j
      · exact hc
      · exact lt_of_lt_of_le hc hcd
    have hbound := lps n 2 2 ![a, b] ![c, d] (by omega) (by decide) (by decide)
      hpositiveLeft hpositiveRight hdisjoint (by simpa [Fin.sum_univ_two] using hsum)
    omega
  refine ⟨unique, ?_⟩
  unfold a
  split
  · rename_i hExists
    obtain ⟨value, p, q, hp, hq, _, _, _, _, hne⟩ := hExists.2
    exact (hne (unique value hp hq)).elim
  · rfl
