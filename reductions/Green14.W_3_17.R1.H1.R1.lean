import OMAReductions.R_Green14_W_3_17_R1
import Mathlib.Tactic

/-!
Reduction R1 of Green14.W_3_17.R1.H1 (red-extension blocking progression for W(3, 17) = 279):
1. Proves the exact 8-cell 3-AP-free cap a_3(8) ≤ 4 and lifts it across 34 disjoint 8-blocks plus
   the 6-cell tail [272, 277] (≤ 4) to bound total red count on Fin 278 by ≤ 140.
2. Lifts 17-AP blue-freeness across 16 disjoint 17-blocks [17b, 17b + 16] to prove total red
   count is ≥ 16, and proves that when r 276 = false ∧ r 277 = false, [261, 275] contains a red.
3. Directly resolves all suffix configurations solved by steps d = 1, d = 2, and d = 3, and
   partitions the remaining admissible prefixes into four disjoint suffix regimes H1..H4.
-/

namespace OMA.R_Green14_W_3_17_R1_H1_R1

/-- Suffix regime `(r 275, r 276, r 277) = (true, false, true)` with `r 272 = false` and global
red-count bounds `16 ≤ #red ≤ 140`. -/
def H1 : Prop :=
  ∀ r : Fin 278 → Bool,
    (∀ a d : Fin 278, 0 < d.val → a.val + 2 * d.val < 278 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 278 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 278, 0 < d.val → a.val + 16 * d.val < 278 →
      ¬ ∀ t : Fin 17, r (Fin.ofNat 278 (a.val + t.val * d.val)) = false) →
    16 ≤ ((Finset.univ : Finset (Fin 278)).filter (fun i => r i = true)).card →
    ((Finset.univ : Finset (Fin 278)).filter (fun i => r i = true)).card ≤ 140 →
    r (Fin.ofNat 278 277) = true →
    r (Fin.ofNat 278 276) = false →
    r (Fin.ofNat 278 275) = true →
    r (Fin.ofNat 278 272) = false →
    ∃ d : Fin 140, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 278 (278 - (2 - t.val) * d.val)) = true

/-- Suffix regime `(r 275, r 276, r 277) = (false, false, true)` with global red-count bounds
`16 ≤ #red ≤ 140`. -/
def H2 : Prop :=
  ∀ r : Fin 278 → Bool,
    (∀ a d : Fin 278, 0 < d.val → a.val + 2 * d.val < 278 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 278 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 278, 0 < d.val → a.val + 16 * d.val < 278 →
      ¬ ∀ t : Fin 17, r (Fin.ofNat 278 (a.val + t.val * d.val)) = false) →
    16 ≤ ((Finset.univ : Finset (Fin 278)).filter (fun i => r i = true)).card →
    ((Finset.univ : Finset (Fin 278)).filter (fun i => r i = true)).card ≤ 140 →
    r (Fin.ofNat 278 277) = true →
    r (Fin.ofNat 278 276) = false →
    r (Fin.ofNat 278 275) = false →
    ∃ d : Fin 140, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 278 (278 - (2 - t.val) * d.val)) = true

/-- Suffix regime `r 277 = false ∧ r 276 = true` with `r 274 = false` and global red-count bounds
`16 ≤ #red ≤ 140`. -/
def H3 : Prop :=
  ∀ r : Fin 278 → Bool,
    (∀ a d : Fin 278, 0 < d.val → a.val + 2 * d.val < 278 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 278 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 278, 0 < d.val → a.val + 16 * d.val < 278 →
      ¬ ∀ t : Fin 17, r (Fin.ofNat 278 (a.val + t.val * d.val)) = false) →
    16 ≤ ((Finset.univ : Finset (Fin 278)).filter (fun i => r i = true)).card →
    ((Finset.univ : Finset (Fin 278)).filter (fun i => r i = true)).card ≤ 140 →
    r (Fin.ofNat 278 277) = false →
    r (Fin.ofNat 278 276) = true →
    r (Fin.ofNat 278 274) = false →
    ∃ d : Fin 140, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 278 (278 - (2 - t.val) * d.val)) = true

/-- Suffix regime `r 277 = false ∧ r 276 = false` with a guaranteed red witness in `[261, 275]` and
global red-count bounds `16 ≤ #red ≤ 140`. -/
def H4 : Prop :=
  ∀ r : Fin 278 → Bool,
    (∀ a d : Fin 278, 0 < d.val → a.val + 2 * d.val < 278 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 278 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 278, 0 < d.val → a.val + 16 * d.val < 278 →
      ¬ ∀ t : Fin 17, r (Fin.ofNat 278 (a.val + t.val * d.val)) = false) →
    16 ≤ ((Finset.univ : Finset (Fin 278)).filter (fun i => r i = true)).card →
    ((Finset.univ : Finset (Fin 278)).filter (fun i => r i = true)).card ≤ 140 →
    r (Fin.ofNat 278 277) = false →
    r (Fin.ofNat 278 276) = false →
    (∃ k : ℕ, 261 ≤ k ∧ k ≤ 275 ∧ r (Fin.ofNat 278 k) = true) →
    ∃ d : Fin 140, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 278 (278 - (2 - t.val) * d.val)) = true

section Helpers

private lemma not_three_red (r : Fin 278 → Bool)
    (hred : ∀ a d : Fin 278, 0 < d.val → a.val + 2 * d.val < 278 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 278 (a.val + t.val * d.val)) = true)
    (a d : ℕ) (hd : 0 < d) (hhi : a + 2 * d < 278) :
    (if r (Fin.ofNat 278 a) = true then 1 else 0) +
    (if r (Fin.ofNat 278 (a + d)) = true then 1 else 0) +
    (if r (Fin.ofNat 278 (a + 2 * d)) = true then 1 else 0) ≤ 2 := by
  have ha_lt : a < 278 := by omega
  have hd_lt : d < 278 := by omega
  cases h1 : r (Fin.ofNat 278 a) <;>
    cases h2 : r (Fin.ofNat 278 (a + d)) <;>
    cases h3 : r (Fin.ofNat 278 (a + 2 * d)) <;> simp
  have hno := hred ⟨a, ha_lt⟩ ⟨d, hd_lt⟩ hd hhi
  apply hno
  intro t
  fin_cases t
  · simpa using h1
  · simpa using h2
  · simpa using h3

private lemma block8_sum_le_four (r : Fin 278 → Bool)
    (hred : ∀ a d : Fin 278, 0 < d.val → a.val + 2 * d.val < 278 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 278 (a.val + t.val * d.val)) = true)
    (s : ℕ) (hs : s + 7 < 278) :
    ∑ j ∈ Finset.range 8, (if r (Fin.ofNat 278 (s + j)) = true then 1 else 0) ≤ 4 := by
  let g (k : ℕ) : ℕ := if r (Fin.ofNat 278 k) = true then 1 else 0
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

private lemma redCount_le_140 (r : Fin 278 → Bool)
    (hred : ∀ a d : Fin 278, 0 < d.val → a.val + 2 * d.val < 278 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 278 (a.val + t.val * d.val)) = true) :
    ((Finset.univ : Finset (Fin 278)).filter (fun i => r i = true)).card ≤ 140 := by
  rw [Finset.card_filter]
  let g (k : ℕ) : ℕ := if r (Fin.ofNat 278 k) = true then 1 else 0
  have huniv : (∑ i : Fin 278, if r i = true then 1 else 0) = ∑ k ∈ Finset.range 278, g k := by
    rw [← Fin.sum_univ_eq_sum_range g]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : Fin.ofNat 278 i.val = i := by ext; simp [Fin.ofNat, Nat.mod_eq_of_lt i.isLt]
    have hri : r (Fin.ofNat 278 i.val) = r i := congrArg r hi
    dsimp only [g]
    rw [hri]
  rw [huniv]
  have hblocks : ∀ B : ℕ, B ≤ 34 → ∑ k ∈ Finset.range (8 * B), g k ≤ 4 * B := by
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
  have h272 : ∑ k ∈ Finset.range 272, g k ≤ 136 := hblocks 34 le_rfl
  have ht1 : g 272 + g 273 + g 274 ≤ 2 := by
    simpa [g] using not_three_red r hred 272 1 (by omega) (by omega)
  have ht2 : g 275 + g 276 + g 277 ≤ 2 := by
    simpa [g] using not_three_red r hred 275 1 (by omega) (by omega)
  have htail : ∑ j ∈ Finset.range 6, g (272 + j) = g 272 + g 273 + g 274 + g 275 + g 276 + g 277 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [show (278 : ℕ) = 272 + 6 by rfl, Finset.sum_range_add, htail]
  omega

private lemma block17_has_red (r : Fin 278 → Bool)
    (hblue : ∀ a d : Fin 278, 0 < d.val → a.val + 16 * d.val < 278 →
      ¬ ∀ t : Fin 17, r (Fin.ofNat 278 (a.val + t.val * d.val)) = false)
    (s : ℕ) (hs : s + 16 < 278) :
    1 ≤ ∑ j ∈ Finset.range 17, (if r (Fin.ofNat 278 (s + j)) = true then 1 else 0) := by
  refine Nat.pos_iff_ne_zero.mpr fun h0 => ?_
  have hall0 := Finset.sum_eq_zero_iff.mp h0
  have hno := hblue ⟨s, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  apply hno
  intro t
  have ht := hall0 t.val (Finset.mem_range.mpr t.isLt)
  dsimp only
  rw [Nat.mul_one]
  cases h : r (Fin.ofNat 278 (s + t.val))
  · rfl
  · rw [h] at ht; simp at ht

private lemma redCount_ge_16 (r : Fin 278 → Bool)
    (hblue : ∀ a d : Fin 278, 0 < d.val → a.val + 16 * d.val < 278 →
      ¬ ∀ t : Fin 17, r (Fin.ofNat 278 (a.val + t.val * d.val)) = false) :
    16 ≤ ((Finset.univ : Finset (Fin 278)).filter (fun i => r i = true)).card := by
  rw [Finset.card_filter]
  let g (k : ℕ) : ℕ := if r (Fin.ofNat 278 k) = true then 1 else 0
  have huniv : (∑ i : Fin 278, if r i = true then 1 else 0) = ∑ k ∈ Finset.range 278, g k := by
    rw [← Fin.sum_univ_eq_sum_range g]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : Fin.ofNat 278 i.val = i := by ext; simp [Fin.ofNat, Nat.mod_eq_of_lt i.isLt]
    have hri : r (Fin.ofNat 278 i.val) = r i := congrArg r hi
    dsimp only [g]
    rw [hri]
  rw [huniv]
  have hblocks : ∀ B : ℕ, B ≤ 16 → B ≤ ∑ k ∈ Finset.range (17 * B), g k := by
    intro B
    induction B with
    | zero => intro _; simp
    | succ B ih =>
      intro hB
      rw [show 17 * (B + 1) = 17 * B + 17 by ring, Finset.sum_range_add]
      have h1 := ih (by omega)
      have h2 : 1 ≤ ∑ j ∈ Finset.range 17, g (17 * B + j) :=
        block17_has_red r hblue (17 * B) (by omega)
      omega
  have h272 : 16 ≤ ∑ k ∈ Finset.range 272, g k := hblocks 16 le_rfl
  exact le_trans h272 (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega)))

private lemma witness_step (r : Fin 278 → Bool) (d : ℕ) (hd0 : 0 < d) (hd : d < 140)
    (ha : r (Fin.ofNat 278 (278 - 2 * d)) = true)
    (hb : r (Fin.ofNat 278 (278 - d)) = true) :
    ∃ d' : Fin 140, 0 < d'.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 278 (278 - (2 - t.val) * d'.val)) = true := by
  refine ⟨⟨d, hd⟩, hd0, fun t => ?_⟩
  fin_cases t
  · simpa using ha
  · simpa using hb

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1.H1 := by
  intro h1 h2 h3 h4 r hred hblue
  have hlo := redCount_ge_16 r hblue
  have hhi := redCount_le_140 r hred
  cases b277 : r (Fin.ofNat 278 277)
  · cases b276 : r (Fin.ofNat 278 276)
    · have hex : ∃ k : ℕ, 261 ≤ k ∧ k ≤ 275 ∧ r (Fin.ofNat 278 k) = true := by
        by_contra hnone
        push Not at hnone
        have hno := hblue ⟨261, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        apply hno
        intro t
        have ht : t.val < 17 := t.isLt
        dsimp only
        rw [Nat.mul_one]
        by_cases h15 : 261 + t.val ≤ 275
        · cases hk : r (Fin.ofNat 278 (261 + t.val))
          · rfl
          · exfalso; exact hnone (261 + t.val) (by omega) h15 hk
        · have hcases : 261 + t.val = 276 ∨ 261 + t.val = 277 := by omega
          rcases hcases with heq | heq <;> rw [heq]
          · exact b276
          · exact b277
      exact h4 r hred hblue hlo hhi b277 b276 hex
    · cases b274 : r (Fin.ofNat 278 274)
      · exact h3 r hred hblue hlo hhi b277 b276 b274
      · exact witness_step r 2 (by omega) (by omega) b274 b276
  · cases b276 : r (Fin.ofNat 278 276)
    · cases b275 : r (Fin.ofNat 278 275)
      · exact h2 r hred hblue hlo hhi b277 b276 b275
      · cases b272 : r (Fin.ofNat 278 272)
        · exact h1 r hred hblue hlo hhi b277 b276 b275 b272
        · exact witness_step r 3 (by omega) (by omega) b272 b275
    · exact witness_step r 1 (by omega) (by omega) b276 b277

end OMA.R_Green14_W_3_17_R1_H1_R1
