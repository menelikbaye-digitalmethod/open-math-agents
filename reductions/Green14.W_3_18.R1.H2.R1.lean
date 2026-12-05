import OMAReductions.R_Green14_W_3_18_R1
import Mathlib

/-!
# Blue extensions of extremal (3,18)-colorings

Use zero-based positions. Enlarging a triple-free red set preserves every
requirement to hit an interior 18-term progression. It therefore suffices to
check inclusion-maximal red sets. The red-extension step of the parent
reduction supplies the first hypothesis on these sets.

The second hypothesis treats maximal sets with an endpoint red pair. Every
counterexample must omit a point from each of two disjoint sets drawn from
the 311-position coloring in Tanbir Ahmed, Integers 10 (2010), Table 1.
If either set is red, the 17 positions 158, 167, ..., 302 must be blue.
Each of these positions completes a red triple with two specified points.
No assumptions on the other colors are needed for these two certificates.
-/

namespace OMA.R_Green14_W_3_18_R1_H2_R1

/-- Every maximal admissible red prefix blocks a red extension. -/
def H1 : Prop :=
  let Free (T : Finset (Fin 311)) : Prop :=
    ∀ a d : Fin 311, 0 < d.val → a.val + 2 * d.val < 311 →
      ¬ ∀ t : Fin 3, Fin.ofNat 311 (a.val + t.val * d.val) ∈ T
  ∀ S : Finset (Fin 311), Free S →
    (∀ T : Finset (Fin 311), S ⊆ T → Free T → T ⊆ S) →
    (∀ a d : Fin 311, 0 < d.val → a.val + 17 * d.val < 311 →
      ∃ t : Fin 18, Fin.ofNat 311 (a.val + t.val * d.val) ∈ S) →
    ∃ d : Fin 156, 0 < d.val ∧ ∀ t : Fin 2,
      Fin.ofNat 311 (311 - (2 - t.val) * d.val) ∈ S

/-- The residual blue-extension problem after saturation and both pattern tests. -/
def H2 : Prop :=
  let Free (T : Finset (Fin 311)) : Prop :=
    ∀ a d : Fin 311, 0 < d.val → a.val + 2 * d.val < 311 →
      ¬ ∀ t : Fin 3, Fin.ofNat 311 (a.val + t.val * d.val) ∈ T
  ∀ S : Finset (Fin 311), Free S →
    (∀ T : Finset (Fin 311), S ⊆ T → Free T → T ⊆ S) →
    (∀ a d : Fin 311, 0 < d.val → a.val + 17 * d.val < 311 →
      ∃ t : Fin 18, Fin.ofNat 311 (a.val + t.val * d.val) ∈ S) →
    (∃ d : Fin 156, 0 < d.val ∧ ∀ t : Fin 2,
      Fin.ofNat 311 (311 - (2 - t.val) * d.val) ∈ S) →
    (¬ ({42, 43, 123, 172, 200, 215, 219, 254, 265, 272, 273, 291, 296} : Finset (Fin 311)) ⊆ S) →
    (¬ ({6, 19, 37, 91, 100, 118, 138, 161, 187, 192, 210, 216, 218, 229, 237} : Finset (Fin 311)) ⊆ S) →
    ∃ d : Fin 19, 0 < d.val ∧ ∀ t : Fin 17,
      Fin.ofNat 311 (311 - (17 - t.val) * d.val) ∉ S

theorem extend_red {α : Type*} [Fintype α] [DecidableEq α]
    (P : Finset α → Prop) (s : Finset α) (hs : P s) :
    ∃ t : Finset α, s ⊆ t ∧ P t ∧
      ∀ u : Finset α, t ⊆ u → P u → u ⊆ t := by
  classical
  let choices := Finset.univ.filter (fun u : Finset α => s ⊆ u ∧ P u)
  have hmem : s ∈ choices := by simp [choices, hs]
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image choices Finset.card ⟨s, hmem⟩
  obtain ⟨hst, hpt⟩ := (Finset.mem_filter.mp ht).2
  refine ⟨t, hst, hpt, ?_⟩
  intro u htu hpu
  have hu : u ∈ choices :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst.trans htu, hpu⟩
  exact (Finset.eq_of_subset_of_card_le htu (hmax u hu)).ge

/-- Solving the sibling red-extension step also solves the first hypothesis. -/
theorem of_red_extension (block : OMA.R_Green14_W_3_18_R1.H1) : H1 := by
  classical
  intro S free _maximal hit
  let color (i : Fin 311) := decide (i ∈ S)
  have noRed : ∀ a d : Fin 311, 0 < d.val → a.val + 2 * d.val < 311 →
      ¬ ∀ t : Fin 3, color (Fin.ofNat 311 (a.val + t.val * d.val)) = true := by
    intro a d hd hb allRed
    apply free a d hd hb
    intro t
    simpa [color] using allRed t
  have noBlue : ∀ a d : Fin 311, 0 < d.val → a.val + 17 * d.val < 311 →
      ¬ ∀ t : Fin 18, color (Fin.ofNat 311 (a.val + t.val * d.val)) = false := by
    intro a d hd hb allBlue
    obtain ⟨t, ht⟩ := hit a d hd hb
    exact (show Fin.ofNat 311 (a.val + t.val * d.val) ∉ S from
      by simpa [color] using allBlue t) ht
  obtain ⟨d, hd, colors⟩ := block color noRed noBlue
  exact ⟨d, hd, fun t => by simpa [color] using colors t⟩

private theorem blocks_from_certificate (seed S : Finset (Fin 311))
    (free : ∀ a d : Fin 311, 0 < d.val → a.val + 2 * d.val < 311 →
      ¬ ∀ t : Fin 3, Fin.ofNat 311 (a.val + t.val * d.val) ∈ S) (contains : seed ⊆ S)
    (start gap : Fin 17 → Fin 311)
    (certificate : ∀ t : Fin 17,
      0 < (gap t).val ∧ (start t).val + 2 * (gap t).val < 311 ∧
      ∀ j : Fin 3, Fin.ofNat 311 ((start t).val + j.val * (gap t).val) ∈ seed ∨
        Fin.ofNat 311 ((start t).val + j.val * (gap t).val) =
          Fin.ofNat 311 (311 - (17 - t.val) * 9)) :
    ∀ t : Fin 17, Fin.ofNat 311 (311 - (17 - t.val) * 9) ∉ S := by
  intro t red
  obtain ⟨hg, hb, cover⟩ := certificate t
  apply free (start t) (gap t) hg hb
  intro j
  rcases cover j with hs | he
  · exact contains hs
  · rw [he]
    exact red

private theorem first_pattern (S : Finset (Fin 311))
    (free : ∀ a d : Fin 311, 0 < d.val → a.val + 2 * d.val < 311 →
      ¬ ∀ t : Fin 3, Fin.ofNat 311 (a.val + t.val * d.val) ∈ S)
    (allRed : ({42, 43, 123, 172, 200, 215, 219, 254, 265, 272, 273, 291, 296} : Finset (Fin 311)) ⊆ S) :
    ∀ t : Fin 17, Fin.ofNat 311 (311 - (17 - t.val) * 9) ∉ S := by
  apply blocks_from_certificate _ S free allRed
    (![43, 43, 176, 185, 123, 43, 212, 123, 200, 239, 200, 257, 172, 254, 272, 215, 42] : Fin 17 → Fin 311)
    (![115, 124, 39, 15, 71, 80, 42, 49, 15, 26, 48, 8, 47, 21, 12, 39, 130] : Fin 17 → Fin 311)
  decide +kernel

private theorem second_pattern (S : Finset (Fin 311))
    (free : ∀ a d : Fin 311, 0 < d.val → a.val + 2 * d.val < 311 →
      ¬ ∀ t : Fin 3, Fin.ofNat 311 (a.val + t.val * d.val) ∈ S)
    (allRed : ({6, 19, 37, 91, 100, 118, 138, 161, 187, 192, 210, 216, 218, 229, 237} : Finset (Fin 311)) ⊆ S) :
    ∀ t : Fin 17, Fin.ofNat 311 (311 - (17 - t.val) * 9) ∉ S := by
  apply blocks_from_certificate _ S free allRed
    (![100, 118, 6, 91, 6, 203, 187, 221, 6, 37, 210, 19, 118, 161, 100, 91, 118] : Fin 17 → Fin 311)
    (![58, 49, 85, 47, 94, 13, 25, 8, 112, 101, 19, 119, 74, 57, 92, 101, 92] : Fin 17 → Fin 311)
  decide +kernel

theorem main : H1 → H2 → OMA.R_Green14_W_3_18_R1.H2 := by
  classical
  intro redStep residual r noRed noBlue
  let Free (T : Finset (Fin 311)) : Prop :=
    ∀ a d : Fin 311, 0 < d.val → a.val + 2 * d.val < 311 →
      ¬ ∀ t : Fin 3, Fin.ofNat 311 (a.val + t.val * d.val) ∈ T
  let base := Finset.univ.filter (fun i : Fin 311 => r i = true)
  have hfree : Free base := by
    intro a d hd hb allRed
    exact noRed a d hd hb (fun t => (Finset.mem_filter.mp (allRed t)).2)
  obtain ⟨S, hsub, free, maximal⟩ := extend_red Free base hfree
  have hit : ∀ a d : Fin 311, 0 < d.val → a.val + 17 * d.val < 311 →
      ∃ t : Fin 18, Fin.ofNat 311 (a.val + t.val * d.val) ∈ S := by
    intro a d hd hb
    by_contra hn
    apply noBlue a d hd hb
    intro t
    cases hc : r (Fin.ofNat 311 (a.val + t.val * d.val)) with
    | false => rfl
    | true => exact (hn ⟨t, hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)⟩).elim
  have blue : ∃ d : Fin 19, 0 < d.val ∧ ∀ t : Fin 17,
      Fin.ofNat 311 (311 - (17 - t.val) * d.val) ∉ S := by
    by_cases ha : ({42, 43, 123, 172, 200, 215, 219, 254, 265, 272, 273, 291, 296} : Finset (Fin 311)) ⊆ S
    · exact ⟨9, by decide, first_pattern S free ha⟩
    by_cases hb : ({6, 19, 37, 91, 100, 118, 138, 161, 187, 192, 210, 216, 218, 229, 237} : Finset (Fin 311)) ⊆ S
    · exact ⟨9, by decide, second_pattern S free hb⟩
    exact residual S free maximal hit (redStep S free maximal hit) ha hb
  obtain ⟨d, hd, miss⟩ := blue
  refine ⟨d, hd, ?_⟩
  intro t
  cases hc : r (Fin.ofNat 311 (311 - (17 - t.val) * d.val)) with
  | false => rfl
  | true => exact (miss t (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩))).elim

end OMA.R_Green14_W_3_18_R1_H2_R1
