import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-! In both three-triple layouts the line through points 1 and 6 has third
point 10 or 11. Swapping these twins fixes the heavy supports and allows the
same canonical three-secant to be used for both exclusion problems. -/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1

open Finset

def H1 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 92
  let S (M : R → P → Bool) (p : P) := univ.filter fun a : Fin 6 => M (.inl a) p = true
  let B (M : R → P → Bool) (p : P) := (univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card
  ¬ ∃ M : R → P → Bool,
    let D (p : Fin 19) := univ.filter fun a : Fin 6 =>
      ((([[7,25,42,33,18,20,36,48,1,1,2,2,4,4,8,8,8,16,32],[7,25,42,33,18,12,36,48,1,1,2,2,4,4,8,8,16,16,32]] : List (List Nat))[0]!)[p.val]!).testBit a.val
    let d : List (Fin 6) := [2,3]
    let E (q : Fin 92) := (([d] ++ (List.finRange 6).flatMap fun a => List.replicate (if d.contains a then 5 else 6) [a])[q.val]!).toFinset
    let g (c : Fin 68) := ((List.finRange 19).flatMap fun p => List.replicate ((D p).card + 2) p)[c.val]!
    (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
    (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, B M (.inl p) + 2*(S M (.inl p)).card = 9) ∧
    (∀ q : Fin 92, B M (.inr q) + 2*(S M (.inr q)).card = 4) ∧
    (∀ p, S M (.inl p) = D p) ∧ (∀ q, S M (.inr q) = E q) ∧
    (∀ c p, M (.inr (.inr c)) (.inl p) = decide (g c = p)) ∧
    (∀ p : Fin 19, M (.inr (.inl 0)) (.inl p) = decide (p = 1 ∨ p = 6 ∨ p = 10))

def H2 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 92
  let S (M : R → P → Bool) (p : P) := univ.filter fun a : Fin 6 => M (.inl a) p = true
  let B (M : R → P → Bool) (p : P) := (univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card
  ¬ ∃ M : R → P → Bool,
    let D (p : Fin 19) := univ.filter fun a : Fin 6 =>
      ((([[7,25,42,33,18,20,36,48,1,1,2,2,4,4,8,8,8,16,32],[7,25,42,33,18,12,36,48,1,1,2,2,4,4,8,8,16,16,32]] : List (List Nat))[1]!)[p.val]!).testBit a.val
    let d : List (Fin 6) := [2,4]
    let E (q : Fin 92) := (([d] ++ (List.finRange 6).flatMap fun a => List.replicate (if d.contains a then 5 else 6) [a])[q.val]!).toFinset
    let g (c : Fin 68) := ((List.finRange 19).flatMap fun p => List.replicate ((D p).card + 2) p)[c.val]!
    (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
    (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, B M (.inl p) + 2*(S M (.inl p)).card = 9) ∧
    (∀ q : Fin 92, B M (.inr q) + 2*(S M (.inr q)).card = 4) ∧
    (∀ p, S M (.inl p) = D p) ∧ (∀ q, S M (.inr q) = E q) ∧
    (∀ c p, M (.inr (.inr c)) (.inl p) = decide (g c = p)) ∧
    (∀ p : Fin 19, M (.inr (.inl 0)) (.inl p) = decide (p = 1 ∨ p = 6 ∨ p = 10))

open OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1 (card_filter_relabel unique_relabel)

set_option maxHeartbeats 2500000 in
theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H4 := by
  intro zero oneLayout
  unfold OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H4
  dsimp only
  rintro ⟨i, M, rows, cols, rowPairs, colPairs, five, three, one, inside, outside, supD, supE, shortG⟩
  let D (i : Fin 2) (p : Fin 19) := univ.filter fun a : Fin 6 => ((([ [7,25,42,33,18,20,36,48,1,1,2,2,4,4,8,8,8,16,32],
      [7,25,42,33,18,12,36,48,1,1,2,2,4,4,8,8,16,16,32]] : List (List Nat))[i.val]!)[p.val]!).testBit a.val
  let g (i : Fin 2) (c : Fin 68) :=
    ((List.finRange 19).flatMap fun p => List.replicate ((D i p).card + 2) p)[c.val]!
  have incident (a : Fin 6) (p : Fin 19) : M (.inl a) (.inl p) = true ↔ a ∈ D i p := by
    have h : (univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true) = D i p := supD p
    rw [← h, mem_filter_univ]
  obtain ⟨line, ⟨atOne, atSix⟩, _⟩ := colPairs (.inl (1 : Fin 19)) (.inl (6 : Fin 19)) (by decide)
  obtain ⟨b, hbOne, hbSix⟩ :
      ∃ b : Fin 37, M (.inr (.inl b)) (.inl 1) = true ∧ M (.inr (.inl b)) (.inl 6) = true := by
    rcases line with a | b | c
    · have hd : ∀ j : Fin 2, ¬ ∃ a : Fin 6, a ∈ D j 1 ∧ a ∈ D j 6 := by decide +kernel
      exact False.elim (hd i ⟨a, (incident a 1).mp atOne, (incident a 6).mp atSix⟩)
    · exact ⟨b, atOne, atSix⟩
    · have hsub : ({1, 6} : Finset (Fin 19)) ⊆
          univ.filter (fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true) := by
        intro p hp
        simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact mem_filter.mpr ⟨mem_univ _, atOne⟩
        · exact mem_filter.mpr ⟨mem_univ _, atSix⟩
      have hc := card_le_card hsub
      rw [one c] at hc
      exact False.elim ((by decide : ¬ ({1, 6} : Finset (Fin 19)).card ≤ 1) hc)
  let hits := univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true
  have hCount : ({1, 6} : Finset (Fin 19)).card < hits.card := by
    change _ < (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card
    rw [three b]
    decide
  obtain ⟨w, hw, hwNot⟩ := exists_mem_notMem_of_card_lt_card hCount
  have hwHit : M (.inr (.inl b)) (.inl w) = true := (mem_filter.mp hw).2
  have hwOne : w ≠ 1 := fun h => hwNot (by simp [h])
  have hwSix : w ≠ 6 := fun h => hwNot (by simp [h])
  have separate (p : Fin 19) (hp : M (.inr (.inl b)) (.inl p) = true) (hne : w ≠ p) :
      ∀ a : Fin 6, a ∈ D i p → a ∉ D i w := by
    intro a ha hwA
    obtain ⟨x, _, uniq⟩ := rowPairs (.inr (.inl b)) (.inl a) (by simp)
    have ep := uniq (.inl p) ⟨hp, (incident a p).mpr ha⟩
    have ew := uniq (.inl w) ⟨hwHit, (incident a w).mpr hwA⟩
    exact hne (Sum.inl.inj (ew.trans ep.symm))
  have candidates : ∀ j : Fin 2, ∀ p : Fin 19, p ≠ 1 → p ≠ 6 →
      (∀ a : Fin 6, a ∈ D j 1 → a ∉ D j p) →
      (∀ a : Fin 6, a ∈ D j 6 → a ∉ D j p) →
      p = 10 ∨ p = 11 := by decide +kernel
  have hwCases := candidates i w hwOne hwSix (separate 1 hbOne hwOne) (separate 6 hbSix hwSix)
  have trip : hits = {1, 6, w} := by
    symm
    apply eq_of_subset_of_card_le
    · intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _, hbOne⟩
      · exact mem_filter.mpr ⟨mem_univ _, hbSix⟩
      · exact hw
    · change (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card ≤ _
      rw [three b]
      rcases hwCases with rfl | rfl <;> decide
  let swapPoints := Equiv.swap (10 : Fin 19) 11
  let swapLabels := (Equiv.swap (41 : Fin 68) 44).trans
    ((Equiv.swap 42 45).trans (Equiv.swap 43 46))
  let π := if w = 10 then Equiv.refl (Fin 19) else swapPoints
  let ρ := if w = 10 then Equiv.refl (Fin 68) else swapLabels
  have hD : ∀ p, D i (π p) = D i p := by
    by_cases h : w = 10
    · intro p
      simp [π, h]
    · have checked : ∀ j : Fin 2, ∀ p, D j (swapPoints p) = D j p := by decide +kernel
      simpa [π, h] using checked i
  have hG : ∀ c, g i (ρ c) = π (g i c) := by
    by_cases h : w = 10
    · intro c
      simp [π, ρ, h]
    · have checked : ∀ j : Fin 2, ∀ c, g j (swapLabels c) = swapPoints (g j c) := by decide +kernel
      simpa [π, ρ, h] using checked i
  have canonical : ∀ p, π p ∈ ({1, 6, w} : Finset (Fin 19)) ↔
      p = 1 ∨ p = 6 ∨ p = 10 := by
    rcases hwCases with rfl | rfl <;> decide +kernel
  let σ := Equiv.swap (0 : Fin 37) b
  let r := Equiv.sumCongr (Equiv.refl (Fin 6)) (Equiv.sumCongr σ ρ)
  let c := Equiv.sumCongr π (Equiv.refl (Fin 92))
  let N (x : Fin 6 ⊕ (Fin 37 ⊕ Fin 68)) (y : Fin 19 ⊕ Fin 92) := M (r x) (c y)
  have rows' l := (card_filter_relabel c (fun p => M (r l) p = true)).trans (rows (r l))
  have cols' p := (card_filter_relabel r (fun l => M l (c p) = true)).trans (cols (c p))
  have rowPairs' l m (h : l ≠ m) :=
    unique_relabel c _ (rowPairs (r l) (r m) (fun e => h (r.injective e)))
  have colPairs' p q (h : p ≠ q) :=
    unique_relabel r _ (colPairs (c p) (c q) (fun e => h (c.injective e)))
  have five' a := (card_filter_relabel π
    (fun p : Fin 19 => M (.inl a) (.inl p) = true)).trans (five a)
  have three' b := (card_filter_relabel π
    (fun p : Fin 19 => M (.inr (.inl (σ b))) (.inl p) = true)).trans (three (σ b))
  have one' b := (card_filter_relabel π
    (fun p : Fin 19 => M (.inr (.inr (ρ b))) (.inl p) = true)).trans (one (ρ b))
  have supD' (p : Fin 19) : (univ.filter fun a : Fin 6 => N (.inl a) (.inl p) = true) = D i p :=
    (show (univ.filter fun a : Fin 6 => M (.inl a) (.inl (π p)) = true) = D i (π p)
      from supD (π p)).trans (hD p)
  have inside' (p : Fin 19) :
      (univ.filter fun b : Fin 37 => N (.inr (.inl b)) (.inl p) = true).card +
        2 * (univ.filter fun a : Fin 6 => N (.inl a) (.inl p) = true).card = 9 := by
    rw [supD' p, ← hD p]
    have hB := card_filter_relabel σ (fun b : Fin 37 => M (.inr (.inl b)) (.inl (π p)) = true)
    rw [show (univ.filter fun b : Fin 37 => N (.inr (.inl b)) (.inl p) = true).card = _ from hB]
    have hi := inside (π p)
    have hd : (univ.filter fun a : Fin 6 => M (.inl a) (.inl (π p)) = true) = D i (π p) :=
      supD (π p)
    rwa [hd] at hi
  have outside' (q : Fin 92) :
      (univ.filter fun b : Fin 37 => N (.inr (.inl b)) (.inr q) = true).card +
        2 * (univ.filter fun a : Fin 6 => N (.inl a) (.inr q) = true).card = 4 := by
    have hB := card_filter_relabel σ (fun b : Fin 37 => M (.inr (.inl b)) (.inr q) = true)
    rw [show (univ.filter fun b : Fin 37 => N (.inr (.inl b)) (.inr q) = true).card = _ from hB]
    exact outside q
  have short' (d : Fin 68) (p : Fin 19) :
      N (.inr (.inr d)) (.inl p) = decide (g i d = p) := by
    change M (.inr (.inr (ρ d))) (.inl (π p)) = _
    have h : M (.inr (.inr (ρ d))) (.inl (π p)) = decide (g i (ρ d) = π p) := shortG (ρ d) (π p)
    rw [h]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, hG, Equiv.apply_eq_iff_eq]
  have fixed (p : Fin 19) :
      N (.inr (.inl 0)) (.inl p) = decide (p = 1 ∨ p = 6 ∨ p = 10) := by
    change M (.inr (.inl (Equiv.swap 0 b 0))) (.inl (π p)) = _
    rw [Equiv.swap_apply_left]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    have hmem : π p ∈ hits ↔ p = 1 ∨ p = 6 ∨ p = 10 := by
      rw [trip]
      exact canonical p
    simpa only [hits, mem_filter, mem_univ, true_and] using hmem
  fin_cases i
  · exact zero ⟨N, rows', cols', rowPairs', colPairs', five', three', one', inside', outside',
      supD', supE, short', fixed⟩
  · exact oneLayout ⟨N, rows', cols', rowPairs', colPairs', five', three', one', inside', outside',
      supD', supE, short', fixed⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1
