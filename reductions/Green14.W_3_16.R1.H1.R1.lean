import OMAReductions.R_Green14_W_3_16_R1
import Mathlib.Tactic

/-!
Reduction R1 of Green14.W_3_16.R1.H1 (red-extension blocking progression for W(3, 16) = 238):
1. Proves the exact 8-cell 3-AP-free cap a_3(8) ≤ 4 and lifts it across 29 disjoint 8-blocks plus
   the 5-cell tail [232, 236] (≤ 4) to bound total red count on Fin 237 by ≤ 120.
2. Lifts 16-AP blue-freeness across 14 disjoint 16-blocks [16b, 16b + 15] to prove total red
   count is ≥ 14, and proves that when r 235 = false ∧ r 236 = false, [221, 234] contains a red.
3. Directly resolves all suffix configurations solved by steps d = 1, d = 2, and d = 3, and
   partitions the remaining admissible prefixes into four disjoint suffix regimes H1..H4.
-/

namespace OMA.R_Green14_W_3_16_R1_H1_R1

/-- Suffix regime `(r 234, r 235, r 236) = (true, false, true)` with `r 231 = false` and global
red-count bounds `14 ≤ #red ≤ 120`. -/
def H1 : Prop :=
  ∀ r : Fin 237 → Bool,
    (∀ a d : Fin 237, 0 < d.val → a.val + 2 * d.val < 237 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 237 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 237, 0 < d.val → a.val + 15 * d.val < 237 →
      ¬ ∀ t : Fin 16, r (Fin.ofNat 237 (a.val + t.val * d.val)) = false) →
    14 ≤ ((Finset.univ : Finset (Fin 237)).filter (fun i => r i = true)).card →
    ((Finset.univ : Finset (Fin 237)).filter (fun i => r i = true)).card ≤ 120 →
    r (Fin.ofNat 237 236) = true →
    r (Fin.ofNat 237 235) = false →
    r (Fin.ofNat 237 234) = true →
    r (Fin.ofNat 237 231) = false →
    ∃ d : Fin 119, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 237 (237 - (2 - t.val) * d.val)) = true

/-- Suffix regime `(r 234, r 235, r 236) = (false, false, true)` with global red-count bounds
`14 ≤ #red ≤ 120`. -/
def H2 : Prop :=
  ∀ r : Fin 237 → Bool,
    (∀ a d : Fin 237, 0 < d.val → a.val + 2 * d.val < 237 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 237 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 237, 0 < d.val → a.val + 15 * d.val < 237 →
      ¬ ∀ t : Fin 16, r (Fin.ofNat 237 (a.val + t.val * d.val)) = false) →
    14 ≤ ((Finset.univ : Finset (Fin 237)).filter (fun i => r i = true)).card →
    ((Finset.univ : Finset (Fin 237)).filter (fun i => r i = true)).card ≤ 120 →
    r (Fin.ofNat 237 236) = true →
    r (Fin.ofNat 237 235) = false →
    r (Fin.ofNat 237 234) = false →
    ∃ d : Fin 119, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 237 (237 - (2 - t.val) * d.val)) = true

/-- Suffix regime `r 236 = false ∧ r 235 = true` with `r 233 = false` and global red-count bounds
`14 ≤ #red ≤ 120`. -/
def H3 : Prop :=
  ∀ r : Fin 237 → Bool,
    (∀ a d : Fin 237, 0 < d.val → a.val + 2 * d.val < 237 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 237 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 237, 0 < d.val → a.val + 15 * d.val < 237 →
      ¬ ∀ t : Fin 16, r (Fin.ofNat 237 (a.val + t.val * d.val)) = false) →
    14 ≤ ((Finset.univ : Finset (Fin 237)).filter (fun i => r i = true)).card →
    ((Finset.univ : Finset (Fin 237)).filter (fun i => r i = true)).card ≤ 120 →
    r (Fin.ofNat 237 236) = false →
    r (Fin.ofNat 237 235) = true →
    r (Fin.ofNat 237 233) = false →
    ∃ d : Fin 119, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 237 (237 - (2 - t.val) * d.val)) = true

/-- Suffix regime `r 236 = false ∧ r 235 = false` with a guaranteed red witness in `[221, 234]` and
global red-count bounds `14 ≤ #red ≤ 120`. -/
def H4 : Prop :=
  ∀ r : Fin 237 → Bool,
    (∀ a d : Fin 237, 0 < d.val → a.val + 2 * d.val < 237 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 237 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 237, 0 < d.val → a.val + 15 * d.val < 237 →
      ¬ ∀ t : Fin 16, r (Fin.ofNat 237 (a.val + t.val * d.val)) = false) →
    14 ≤ ((Finset.univ : Finset (Fin 237)).filter (fun i => r i = true)).card →
    ((Finset.univ : Finset (Fin 237)).filter (fun i => r i = true)).card ≤ 120 →
    r (Fin.ofNat 237 236) = false →
    r (Fin.ofNat 237 235) = false →
    (∃ k : ℕ, 221 ≤ k ∧ k ≤ 234 ∧ r (Fin.ofNat 237 k) = true) →
    ∃ d : Fin 119, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 237 (237 - (2 - t.val) * d.val)) = true

section Helpers

private lemma not_three_red (r : Fin 237 → Bool)
    (hred : ∀ a d : Fin 237, 0 < d.val → a.val + 2 * d.val < 237 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 237 (a.val + t.val * d.val)) = true)
    (a d : ℕ) (hd : 0 < d) (hhi : a + 2 * d < 237) :
    (if r (Fin.ofNat 237 a) = true then 1 else 0) +
    (if r (Fin.ofNat 237 (a + d)) = true then 1 else 0) +
    (if r (Fin.ofNat 237 (a + 2 * d)) = true then 1 else 0) ≤ 2 := by
  have ha_lt : a < 237 := by omega
  have hd_lt : d < 237 := by omega
  cases h1 : r (Fin.ofNat 237 a) <;>
    cases h2 : r (Fin.ofNat 237 (a + d)) <;>
    cases h3 : r (Fin.ofNat 237 (a + 2 * d)) <;> simp
  have hno := hred ⟨a, ha_lt⟩ ⟨d, hd_lt⟩ hd hhi
  apply hno
  intro t
  fin_cases t
  · simpa using h1
  · simpa using h2
  · simpa using h3

private lemma block8_sum_le_four (r : Fin 237 → Bool)
    (hred : ∀ a d : Fin 237, 0 < d.val → a.val + 2 * d.val < 237 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 237 (a.val + t.val * d.val)) = true)
    (s : ℕ) (hs : s + 7 < 237) :
    ∑ j ∈ Finset.range 8, (if r (Fin.ofNat 237 (s + j)) = true then 1 else 0) ≤ 4 := by
  let g (k : ℕ) : ℕ := if r (Fin.ofNat 237 k) = true then 1 else 0
  have hb (k : ℕ) : g k ≤ 1 := by unfold g; split_ifs <;> omega
  have c012 : g s + g (s + 1) + g (s + 2) ≤ 2 := by
    simpa [g] using not_three_red r hred s 1 (by omega) (by omega)
  have c123 : g (s + 1) + g (s + 2) + g (s + 3) ≤ 2 := by
    simpa [g, show s + 1 + 1 = s + 2 by omega, show s + 1 + 2 * 1 = s + 3 by omega]
      using not_three_red r hred (s + 1) 1 (by omega) (by omega)
  have c234 : g (s + 2) + g (s + 3) + g (s + 4) ≤ 2 := by
    simpa [g, show s + 2 + 1 = s + 3 by omega, show s + 2 + 2 * 1 = s + 4 by omega]
      using not_three_red r hred (s + 2) 1 (by omega) (by omega)
  have c345 : g (s + 3) + g (s + 4) + g (s + 5) ≤ 2 := by
    simpa [g, show s + 3 + 1 = s + 4 by omega, show s + 3 + 2 * 1 = s + 5 by omega]
      using not_three_red r hred (s + 3) 1 (by omega) (by omega)
  have c456 : g (s + 4) + g (s + 5) + g (s + 6) ≤ 2 := by
    simpa [g, show s + 4 + 1 = s + 5 by omega, show s + 4 + 2 * 1 = s + 6 by omega]
      using not_three_red r hred (s + 4) 1 (by omega) (by omega)
  have c567 : g (s + 5) + g (s + 6) + g (s + 7) ≤ 2 := by
    simpa [g, show s + 5 + 1 = s + 6 by omega, show s + 5 + 2 * 1 = s + 7 by omega]
      using not_three_red r hred (s + 5) 1 (by omega) (by omega)
  have d024 : g s + g (s + 2) + g (s + 4) ≤ 2 := by
    simpa [g, show s + 2 * 2 = s + 4 by omega] using not_three_red r hred s 2 (by omega) (by omega)
  have d135 : g (s + 1) + g (s + 3) + g (s + 5) ≤ 2 := by
    simpa [g, show s + 1 + 2 = s + 3 by omega, show s + 1 + 2 * 2 = s + 5 by omega]
      using not_three_red r hred (s + 1) 2 (by omega) (by omega)
  have d246 : g (s + 2) + g (s + 4) + g (s + 6) ≤ 2 := by
    simpa [g, show s + 2 + 2 = s + 4 by omega, show s + 2 + 2 * 2 = s + 6 by omega]
      using not_three_red r hred (s + 2) 2 (by omega) (by omega)
  have d357 : g (s + 3) + g (s + 5) + g (s + 7) ≤ 2 := by
    simpa [g, show s + 3 + 2 = s + 5 by omega, show s + 3 + 2 * 2 = s + 7 by omega]
      using not_three_red r hred (s + 3) 2 (by omega) (by omega)
  have e036 : g s + g (s + 3) + g (s + 6) ≤ 2 := by
    simpa [g, show s + 2 * 3 = s + 6 by omega] using not_three_red r hred s 3 (by omega) (by omega)
  have e147 : g (s + 1) + g (s + 4) + g (s + 7) ≤ 2 := by
    simpa [g, show s + 1 + 3 = s + 4 by omega, show s + 1 + 2 * 3 = s + 7 by omega]
      using not_three_red r hred (s + 1) 3 (by omega) (by omega)
  have b0 := hb s; have b1 := hb (s + 1); have b2 := hb (s + 2); have b3 := hb (s + 3)
  have b4 := hb (s + 4); have b5 := hb (s + 5); have b6 := hb (s + 6); have b7 := hb (s + 7)
  have hexp : ∑ j ∈ Finset.range 8, g (s + j) =
      g s + g (s + 1) + g (s + 2) + g (s + 3) + g (s + 4) + g (s + 5) + g (s + 6) + g (s + 7) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
  change ∑ j ∈ Finset.range 8, g (s + j) ≤ 4
  rw [hexp]
  omega

private lemma redCount_le_120 (r : Fin 237 → Bool)
    (hred : ∀ a d : Fin 237, 0 < d.val → a.val + 2 * d.val < 237 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 237 (a.val + t.val * d.val)) = true) :
    ((Finset.univ : Finset (Fin 237)).filter (fun i => r i = true)).card ≤ 120 := by
  rw [Finset.card_filter]
  let g (k : ℕ) : ℕ := if r (Fin.ofNat 237 k) = true then 1 else 0
  have huniv : (∑ i : Fin 237, if r i = true then 1 else 0) = ∑ k ∈ Finset.range 237, g k := by
    rw [← Fin.sum_univ_eq_sum_range g]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : Fin.ofNat 237 i.val = i := by ext; simp [Fin.ofNat, Nat.mod_eq_of_lt i.isLt]
    have hri : r (Fin.ofNat 237 i.val) = r i := congrArg r hi
    dsimp only [g]
    rw [hri]
  rw [huniv]
  have hblocks : ∀ B : ℕ, B ≤ 29 → ∑ k ∈ Finset.range (8 * B), g k ≤ 4 * B := by
    intro B
    induction B with
    | zero => intro _; simp
    | succ B ih =>
      intro hB
      rw [show 8 * (B + 1) = 8 * B + 8 by ring, Finset.sum_range_add]
      have h1 := ih (by omega)
      have h2 : ∑ j ∈ Finset.range 8, g (8 * B + j) ≤ 4 :=
        block8_sum_le_four r hred (8 * B) (by omega)
      omega
  have h232 : ∑ k ∈ Finset.range 232, g k ≤ 116 := hblocks 29 le_rfl
  have ht1 : g 232 + g 233 + g 234 ≤ 2 := by
    simpa [g] using not_three_red r hred 232 1 (by omega) (by omega)
  have ht2 : g 235 ≤ 1 := by unfold g; split_ifs <;> omega
  have ht3 : g 236 ≤ 1 := by unfold g; split_ifs <;> omega
  have htail : ∑ j ∈ Finset.range 5, g (232 + j) = g 232 + g 233 + g 234 + g 235 + g 236 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [show (237 : ℕ) = 232 + 5 by rfl, Finset.sum_range_add, htail]
  omega

private lemma block16_has_red (r : Fin 237 → Bool)
    (hblue : ∀ a d : Fin 237, 0 < d.val → a.val + 15 * d.val < 237 →
      ¬ ∀ t : Fin 16, r (Fin.ofNat 237 (a.val + t.val * d.val)) = false)
    (s : ℕ) (hs : s + 15 < 237) :
    1 ≤ ∑ j ∈ Finset.range 16, (if r (Fin.ofNat 237 (s + j)) = true then 1 else 0) := by
  refine Nat.pos_iff_ne_zero.mpr fun h0 => ?_
  have hall0 := Finset.sum_eq_zero_iff.mp h0
  have hno := hblue ⟨s, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  apply hno
  intro t
  have ht := hall0 t.val (Finset.mem_range.mpr t.isLt)
  dsimp only
  rw [Nat.mul_one]
  cases h : r (Fin.ofNat 237 (s + t.val))
  · rfl
  · rw [h] at ht; simp at ht

private lemma redCount_ge_14 (r : Fin 237 → Bool)
    (hblue : ∀ a d : Fin 237, 0 < d.val → a.val + 15 * d.val < 237 →
      ¬ ∀ t : Fin 16, r (Fin.ofNat 237 (a.val + t.val * d.val)) = false) :
    14 ≤ ((Finset.univ : Finset (Fin 237)).filter (fun i => r i = true)).card := by
  rw [Finset.card_filter]
  let g (k : ℕ) : ℕ := if r (Fin.ofNat 237 k) = true then 1 else 0
  have huniv : (∑ i : Fin 237, if r i = true then 1 else 0) = ∑ k ∈ Finset.range 237, g k := by
    rw [← Fin.sum_univ_eq_sum_range g]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : Fin.ofNat 237 i.val = i := by ext; simp [Fin.ofNat, Nat.mod_eq_of_lt i.isLt]
    have hri : r (Fin.ofNat 237 i.val) = r i := congrArg r hi
    dsimp only [g]
    rw [hri]
  rw [huniv]
  have hblocks : ∀ B : ℕ, B ≤ 14 → B ≤ ∑ k ∈ Finset.range (16 * B), g k := by
    intro B
    induction B with
    | zero => intro _; simp
    | succ B ih =>
      intro hB
      rw [show 16 * (B + 1) = 16 * B + 16 by ring, Finset.sum_range_add]
      have h1 := ih (by omega)
      have h2 : 1 ≤ ∑ j ∈ Finset.range 16, g (16 * B + j) :=
        block16_has_red r hblue (16 * B) (by omega)
      omega
  have h224 : 14 ≤ ∑ k ∈ Finset.range 224, g k := hblocks 14 le_rfl
  exact le_trans h224 (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega)))

private lemma witness_step (r : Fin 237 → Bool) (d : ℕ) (hd0 : 0 < d) (hd : d < 119)
    (ha : r (Fin.ofNat 237 (237 - 2 * d)) = true)
    (hb : r (Fin.ofNat 237 (237 - d)) = true) :
    ∃ d' : Fin 119, 0 < d'.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 237 (237 - (2 - t.val) * d'.val)) = true := by
  refine ⟨⟨d, hd⟩, hd0, fun t => ?_⟩
  fin_cases t
  · simpa using ha
  · simpa using hb

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R1.H1 := by
  intro h1 h2 h3 h4 r hred hblue
  have hlo := redCount_ge_14 r hblue
  have hhi := redCount_le_120 r hred
  cases b236 : r (Fin.ofNat 237 236)
  · cases b235 : r (Fin.ofNat 237 235)
    · have hex : ∃ k : ℕ, 221 ≤ k ∧ k ≤ 234 ∧ r (Fin.ofNat 237 k) = true := by
        by_contra hnone
        push Not at hnone
        have hno := hblue ⟨221, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        apply hno
        intro t
        have ht : t.val < 16 := t.isLt
        dsimp only
        rw [Nat.mul_one]
        by_cases h14 : 221 + t.val ≤ 234
        · cases hk : r (Fin.ofNat 237 (221 + t.val))
          · rfl
          · exfalso; exact hnone (221 + t.val) (by omega) h14 hk
        · have hcases : 221 + t.val = 235 ∨ 221 + t.val = 236 := by omega
          rcases hcases with heq | heq <;> rw [heq]
          · exact b235
          · exact b236
      exact h4 r hred hblue hlo hhi b236 b235 hex
    · cases b233 : r (Fin.ofNat 237 233)
      · exact h3 r hred hblue hlo hhi b236 b235 b233
      · exact witness_step r 2 (by omega) (by omega) b233 b235
  · cases b235 : r (Fin.ofNat 237 235)
    · cases b234 : r (Fin.ofNat 237 234)
      · exact h2 r hred hblue hlo hhi b236 b235 b234
      · cases b231 : r (Fin.ofNat 237 231)
        · exact h1 r hred hblue hlo hhi b236 b235 b234 b231
        · exact witness_step r 3 (by omega) (by omega) b231 b234
    · exact witness_step r 1 (by omega) (by omega) b235 b236

end OMA.R_Green14_W_3_16_R1_H1_R1
