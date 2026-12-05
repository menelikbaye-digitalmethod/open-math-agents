import OMAReductions.R_ZagierMZV_zagier_upper_bound_R1

-- Reduction ZagierMZV.zagier_upper_bound.R1.H1.R1 of step ZagierMZV.zagier_upper_bound.R1.H1
-- Credit: @kmcooke22
--
-- Design note: the textbook split of the double-shuffle content (stuffle
-- relations / shuffle relations / derivation) cannot be stated inside a
-- reduction file: the stuffle and shuffle products on indices would be new
-- definitions, and the linter allows only the H definitions as defs. The
-- faithful split that IS statable in the module's existing vocabulary is a
-- descent on the number of entries outside {2, 3}, split by where the
-- obstruction sits: H1 handles an index whose head entry is outside
-- {2, 3}; H2 handles an index whose head is 2 or 3 but which has a bad
-- entry later. In both cases the value lies in the span of same-weight
-- values with strictly fewer bad entries. All of the double-shuffle
-- content sits in these two steps; the assembly (termination of the
-- descent) is proved in main.

namespace OMA.R_ZagierMZV_zagier_upper_bound_R1_H1_R1

/-- **H1 (descent at a bad head).** If `a :: t` is admissible of weight `n`
and the head `a` is not `2` or `3`, then `multiZeta (a :: t)` lies in the
`ℚ`-span of the values `multiZeta u` with `u` admissible of weight `n` and
with strictly fewer entries outside `{2, 3}` than `a :: t`. -/
def H1 : Prop :=
  ∀ n : ℕ, ∀ a : ℕ, ∀ t : List ℕ, ZagierMZV.AdmissibleIndex (a :: t) →
    ZagierMZV.weight (a :: t) = n → ¬ (a = 2 ∨ a = 3) →
    ZagierMZV.multiZeta (a :: t) ∈ Submodule.span ℚ (ZagierMZV.multiZeta ''
      {u | ZagierMZV.AdmissibleIndex u ∧ ZagierMZV.weight u = n ∧
        (u.filter (fun x => ¬ (x = 2 ∨ x = 3))).length <
        ((a :: t).filter (fun x => ¬ (x = 2 ∨ x = 3))).length})

/-- **H2 (descent past a good head).** If `a :: t` is admissible of weight
`n`, the head `a` is `2` or `3`, and `t` contains an entry outside
`{2, 3}`, then `multiZeta (a :: t)` lies in the `ℚ`-span of the values
`multiZeta u` with `u` admissible of weight `n` and with strictly fewer
entries outside `{2, 3}` than `a :: t`. -/
def H2 : Prop :=
  ∀ n : ℕ, ∀ a : ℕ, ∀ t : List ℕ, ZagierMZV.AdmissibleIndex (a :: t) →
    ZagierMZV.weight (a :: t) = n → (a = 2 ∨ a = 3) →
    (∃ b ∈ t, ¬ (b = 2 ∨ b = 3)) →
    ZagierMZV.multiZeta (a :: t) ∈ Submodule.span ℚ (ZagierMZV.multiZeta ''
      {u | ZagierMZV.AdmissibleIndex u ∧ ZagierMZV.weight u = n ∧
        (u.filter (fun x => ¬ (x = 2 ∨ x = 3))).length <
        ((a :: t).filter (fun x => ¬ (x = 2 ∨ x = 3))).length})

theorem main : H1 → H2 → OMA.R_ZagierMZV_zagier_upper_bound_R1.H1 := by
  intro h1 h2 n
  have key : ∀ k : ℕ, ∀ s : List ℕ,
      (s.filter (fun x => ¬ (x = 2 ∨ x = 3))).length = k →
      ∀ m : ℕ, ZagierMZV.AdmissibleIndex s → ZagierMZV.weight s = m →
      ZagierMZV.multiZeta s ∈ Submodule.span ℚ (ZagierMZV.multiZeta ''
        {t | ZagierMZV.AdmissibleIndex t ∧ ZagierMZV.weight t = m ∧
          ∀ a ∈ t, a = 2 ∨ a = 3}) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro s hs m hadm hw
      by_cases hall : ∀ a ∈ s, a = 2 ∨ a = 3
      · exact Submodule.subset_span ⟨s, ⟨hadm, hw, hall⟩, rfl⟩
      · have hdesc : ZagierMZV.multiZeta s ∈ Submodule.span ℚ
            (ZagierMZV.multiZeta ''
              {u | ZagierMZV.AdmissibleIndex u ∧ ZagierMZV.weight u = m ∧
                (u.filter (fun x => ¬ (x = 2 ∨ x = 3))).length <
                (s.filter (fun x => ¬ (x = 2 ∨ x = 3))).length}) := by
          obtain ⟨b, hb, hbad⟩ : ∃ b ∈ s, ¬ (b = 2 ∨ b = 3) := by
            by_contra hcon
            push_neg at hcon
            exact hall (fun a ha => hcon a ha)
          cases s with
          | nil => simp at hb
          | cons a t =>
            by_cases ha : a = 2 ∨ a = 3
            · exact h2 m a t hadm hw ha ⟨b, by
                have hmem : b ∈ a :: t := hb
                simp only [List.mem_cons] at hmem
                rcases hmem with rfl | hbt
                · exact absurd ha hbad
                · exact hbt, hbad⟩
            · exact h1 m a t hadm hw ha
        have hX : ZagierMZV.multiZeta ''
            {u | ZagierMZV.AdmissibleIndex u ∧ ZagierMZV.weight u = m ∧
              (u.filter (fun x => ¬ (x = 2 ∨ x = 3))).length <
              (s.filter (fun x => ¬ (x = 2 ∨ x = 3))).length} ⊆
            ↑(Submodule.span ℚ (ZagierMZV.multiZeta ''
              {t | ZagierMZV.AdmissibleIndex t ∧ ZagierMZV.weight t = m ∧
                ∀ a ∈ t, a = 2 ∨ a = 3})) := by
          rintro x ⟨u, hu, rfl⟩
          have hlt : (u.filter (fun x => ¬ (x = 2 ∨ x = 3))).length <
              (s.filter (fun x => ¬ (x = 2 ∨ x = 3))).length := hu.2.2
          have hsk : (s.filter (fun x => ¬ (x = 2 ∨ x = 3))).length = k := hs
          exact ih _ (by omega) u rfl m hu.1 hu.2.1
        exact Submodule.span_le.mpr hX hdesc
  rw [ZagierMZV.mzvSpanOfWeight, ZagierMZV.mzvSetOfWeight]
  apply Submodule.span_le.mpr
  rintro x ⟨s, hs, rfl⟩
  exact key _ s rfl n hs.1 hs.2

end OMA.R_ZagierMZV_zagier_upper_bound_R1_H1_R1
