import OMAStatements.S_oeis_a263511
import Mathlib

namespace OMA.P_oeis_a263511

open OMA.S_oeis_a263511 Polynomial

/-!
## Part 1: Fast evaluation of `onCount 9 = 87`
-/

private def cellFast : ℕ → ℤ → Bool
  | 0, x => if -9 ≤ x ∧ x ≤ 9 then x ∈ ([(0 : ℤ)] : List ℤ) else false
  | 1, x => if -9 ≤ x ∧ x ≤ 9 then x ∈ ([(-9 : ℤ), (-8 : ℤ), (-7 : ℤ), (-6 : ℤ), (-5 : ℤ), (-4 : ℤ), (-3 : ℤ), (-2 : ℤ), (-1 : ℤ), (1 : ℤ), (2 : ℤ), (3 : ℤ), (4 : ℤ), (5 : ℤ), (6 : ℤ), (7 : ℤ), (8 : ℤ), (9 : ℤ)] : List ℤ) else true
  | 2, x => if -9 ≤ x ∧ x ≤ 9 then x ∈ ([(-9 : ℤ), (-8 : ℤ), (-7 : ℤ), (-6 : ℤ), (-5 : ℤ), (-4 : ℤ), (-3 : ℤ), (-2 : ℤ), (1 : ℤ), (2 : ℤ), (3 : ℤ), (4 : ℤ), (5 : ℤ), (6 : ℤ), (7 : ℤ), (8 : ℤ), (9 : ℤ)] : List ℤ) else true
  | 3, x => if -9 ≤ x ∧ x ≤ 9 then x ∈ ([(-9 : ℤ), (-8 : ℤ), (-7 : ℤ), (-6 : ℤ), (-5 : ℤ), (-4 : ℤ), (-3 : ℤ), (-1 : ℤ), (0 : ℤ), (1 : ℤ), (2 : ℤ), (3 : ℤ), (4 : ℤ), (5 : ℤ), (6 : ℤ), (7 : ℤ), (8 : ℤ), (9 : ℤ)] : List ℤ) else true
  | 4, x => if -9 ≤ x ∧ x ≤ 9 then x ∈ ([(-9 : ℤ), (-8 : ℤ), (-7 : ℤ), (-6 : ℤ), (-5 : ℤ), (-4 : ℤ), (-1 : ℤ), (0 : ℤ), (1 : ℤ), (2 : ℤ), (3 : ℤ), (4 : ℤ), (5 : ℤ), (6 : ℤ), (7 : ℤ), (8 : ℤ), (9 : ℤ)] : List ℤ) else true
  | 5, x => if -9 ≤ x ∧ x ≤ 9 then x ∈ ([(-9 : ℤ), (-8 : ℤ), (-7 : ℤ), (-6 : ℤ), (-5 : ℤ), (-3 : ℤ), (-2 : ℤ), (-1 : ℤ), (0 : ℤ), (1 : ℤ), (2 : ℤ), (3 : ℤ), (4 : ℤ), (5 : ℤ), (6 : ℤ), (7 : ℤ), (8 : ℤ), (9 : ℤ)] : List ℤ) else true
  | 6, x => if -9 ≤ x ∧ x ≤ 9 then x ∈ ([(-9 : ℤ), (-8 : ℤ), (-7 : ℤ), (-6 : ℤ), (-3 : ℤ), (-2 : ℤ), (-1 : ℤ), (0 : ℤ), (1 : ℤ), (2 : ℤ), (3 : ℤ), (4 : ℤ), (5 : ℤ), (6 : ℤ), (7 : ℤ), (8 : ℤ), (9 : ℤ)] : List ℤ) else true
  | 7, x => if -9 ≤ x ∧ x ≤ 9 then x ∈ ([(-9 : ℤ), (-8 : ℤ), (-7 : ℤ), (-5 : ℤ), (-4 : ℤ), (-3 : ℤ), (-2 : ℤ), (-1 : ℤ), (0 : ℤ), (1 : ℤ), (2 : ℤ), (3 : ℤ), (4 : ℤ), (5 : ℤ), (6 : ℤ), (7 : ℤ), (8 : ℤ), (9 : ℤ)] : List ℤ) else true
  | 8, x => if -9 ≤ x ∧ x ≤ 9 then x ∈ ([(-9 : ℤ), (-8 : ℤ), (-5 : ℤ), (-4 : ℤ), (-3 : ℤ), (-2 : ℤ), (-1 : ℤ), (0 : ℤ), (1 : ℤ), (2 : ℤ), (3 : ℤ), (4 : ℤ), (5 : ℤ), (6 : ℤ), (7 : ℤ), (8 : ℤ), (9 : ℤ)] : List ℤ) else true
  | 9, x => if -9 ≤ x ∧ x ≤ 9 then x ∈ ([(-9 : ℤ), (-7 : ℤ), (-6 : ℤ), (-5 : ℤ), (-4 : ℤ), (-3 : ℤ), (-2 : ℤ), (-1 : ℤ), (0 : ℤ), (1 : ℤ), (2 : ℤ), (3 : ℤ), (4 : ℤ), (5 : ℤ), (6 : ℤ), (7 : ℤ), (8 : ℤ), (9 : ℤ)] : List ℤ) else true
  | _, _ => false

private lemma cellFast_step : ∀ t : Fin 9,
    ∀ k : Fin 21,
      cellFast (t.1 + 1) ((k.1 : ℤ) - 10) =
        rule155 (cellFast t.1 ((k.1 : ℤ) - 11))
                (cellFast t.1 ((k.1 : ℤ) - 10))
                (cellFast t.1 ((k.1 : ℤ) - 9)) := by
  decide

private lemma cell_eq_cellFast : ∀ t : ℕ, t ≤ 9 → ∀ x : ℤ, cell t x = cellFast t x := by
  intro t ht
  induction t with
  | zero =>
    intro x
    simp only [cell, cellFast]
    by_cases h0 : x = 0
    · subst h0; decide
    · by_cases hb : -9 ≤ x ∧ x ≤ 9
      · simp [hb, h0]
      · simp [hb, h0]
  | succ t ih =>
    intro x
    have ht9 : t < 9 := by omega
    rw [cell, ih (by omega), ih (by omega), ih (by omega)]
    by_cases hbx : -10 ≤ x ∧ x ≤ 10
    · have hk : (x + 10).toNat < 21 := by omega
      have hstep := cellFast_step ⟨t, ht9⟩ ⟨(x + 10).toNat, hk⟩
      have hx1 : (((x + 10).toNat : ℤ) - 10) = x := by omega
      have hx0 : (((x + 10).toNat : ℤ) - 11) = x - 1 := by omega
      have hx2 : (((x + 10).toNat : ℤ) - 9) = x + 1 := by omega
      rw [hx1, hx0, hx2] at hstep
      exact hstep.symm
    · have hout : ∀ y : ℤ, ¬ (-9 ≤ y ∧ y ≤ 9) → cellFast t y = decide (1 ≤ t) := by
        intro y hy
        interval_cases t <;> simp [cellFast, hy]
      have hout' : cellFast (t + 1) x = true := by
        have hx9 : ¬ (-9 ≤ x ∧ x ≤ 9) := by omega
        interval_cases t <;> simp [cellFast, hx9]
      rw [hout', hout (x - 1) (by omega), hout x (by omega), hout (x + 1) (by omega)]
      by_cases ht0 : t = 0
      · subst ht0; decide
      · have h1 : 1 ≤ t := by omega
        simp [h1, rule155]

private lemma onCount_nine : onCount 9 = 87 := by
  unfold onCount
  have hcongr :
      ∑ t ∈ Finset.range 10,
          ((Finset.range (2 * t + 1)).filter fun (j : ℕ) => cell t ((j : ℤ) - (t : ℤ))).card =
      ∑ t ∈ Finset.range 10,
          ((Finset.range (2 * t + 1)).filter fun (j : ℕ) => cellFast t ((j : ℤ) - (t : ℤ))).card := by
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht9 : t ≤ 9 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    congr 1
    ext j
    simp [cell_eq_cellFast t ht9]
  rw [hcongr]
  decide

/-!
## Part 2: Sparse adjacency, `S_3` symmetry (`ρ, τ`), and curl operator `D` on `T_17` (`171` vertices)
-/

private lemma vertexCount_17 : vertexCount 17 = 171 := by decide

private lemma forall_fin171 (P : Fin 171 → Prop)
    (h : ∀ a : Fin 9, ∀ b : Fin 19, P ⟨19 * a.val + b.val, by omega⟩) :
    ∀ i : Fin 171, P i := by
  intro i
  have := h ⟨i.val / 19, by omega⟩ ⟨i.val % 19, by omega⟩
  convert this using 1
  ext
  dsimp only
  omega

private def nbs (i : Fin 171) : List (Fin 171) :=
  (if i.val < 85 then (if i.val < 42 then (if i.val < 21 then (if i.val < 10 then (if i.val < 5 then (if i.val < 2 then (if i.val < 1 then [⟨1, by decide⟩, ⟨2, by decide⟩] else [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩]) else (if i.val < 3 then [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩] else (if i.val < 4 then [⟨1, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩] else [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩]))) else (if i.val < 7 then (if i.val < 6 then [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩] else [⟨3, by decide⟩, ⟨7, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩]) else (if i.val < 8 then [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩] else (if i.val < 9 then [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩] else [⟨5, by decide⟩, ⟨8, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩])))) else (if i.val < 15 then (if i.val < 12 then (if i.val < 11 then [⟨6, by decide⟩, ⟨11, by decide⟩, ⟨15, by decide⟩, ⟨16, by decide⟩] else [⟨6, by decide⟩, ⟨7, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨16, by decide⟩, ⟨17, by decide⟩]) else (if i.val < 13 then [⟨7, by decide⟩, ⟨8, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨17, by decide⟩, ⟨18, by decide⟩] else (if i.val < 14 then [⟨8, by decide⟩, ⟨9, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨18, by decide⟩, ⟨19, by decide⟩] else [⟨9, by decide⟩, ⟨13, by decide⟩, ⟨19, by decide⟩, ⟨20, by decide⟩]))) else (if i.val < 18 then (if i.val < 16 then [⟨10, by decide⟩, ⟨16, by decide⟩, ⟨21, by decide⟩, ⟨22, by decide⟩] else (if i.val < 17 then [⟨10, by decide⟩, ⟨11, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨22, by decide⟩, ⟨23, by decide⟩] else [⟨11, by decide⟩, ⟨12, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨23, by decide⟩, ⟨24, by decide⟩])) else (if i.val < 19 then [⟨12, by decide⟩, ⟨13, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨24, by decide⟩, ⟨25, by decide⟩] else (if i.val < 20 then [⟨13, by decide⟩, ⟨14, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨25, by decide⟩, ⟨26, by decide⟩] else [⟨14, by decide⟩, ⟨19, by decide⟩, ⟨26, by decide⟩, ⟨27, by decide⟩]))))) else (if i.val < 31 then (if i.val < 26 then (if i.val < 23 then (if i.val < 22 then [⟨15, by decide⟩, ⟨22, by decide⟩, ⟨28, by decide⟩, ⟨29, by decide⟩] else [⟨15, by decide⟩, ⟨16, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨29, by decide⟩, ⟨30, by decide⟩]) else (if i.val < 24 then [⟨16, by decide⟩, ⟨17, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨30, by decide⟩, ⟨31, by decide⟩] else (if i.val < 25 then [⟨17, by decide⟩, ⟨18, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨31, by decide⟩, ⟨32, by decide⟩] else [⟨18, by decide⟩, ⟨19, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨32, by decide⟩, ⟨33, by decide⟩]))) else (if i.val < 28 then (if i.val < 27 then [⟨19, by decide⟩, ⟨20, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨33, by decide⟩, ⟨34, by decide⟩] else [⟨20, by decide⟩, ⟨26, by decide⟩, ⟨34, by decide⟩, ⟨35, by decide⟩]) else (if i.val < 29 then [⟨21, by decide⟩, ⟨29, by decide⟩, ⟨36, by decide⟩, ⟨37, by decide⟩] else (if i.val < 30 then [⟨21, by decide⟩, ⟨22, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨37, by decide⟩, ⟨38, by decide⟩] else [⟨22, by decide⟩, ⟨23, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨38, by decide⟩, ⟨39, by decide⟩])))) else (if i.val < 36 then (if i.val < 33 then (if i.val < 32 then [⟨23, by decide⟩, ⟨24, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨39, by decide⟩, ⟨40, by decide⟩] else [⟨24, by decide⟩, ⟨25, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩, ⟨40, by decide⟩, ⟨41, by decide⟩]) else (if i.val < 34 then [⟨25, by decide⟩, ⟨26, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩, ⟨41, by decide⟩, ⟨42, by decide⟩] else (if i.val < 35 then [⟨26, by decide⟩, ⟨27, by decide⟩, ⟨33, by decide⟩, ⟨35, by decide⟩, ⟨42, by decide⟩, ⟨43, by decide⟩] else [⟨27, by decide⟩, ⟨34, by decide⟩, ⟨43, by decide⟩, ⟨44, by decide⟩]))) else (if i.val < 39 then (if i.val < 37 then [⟨28, by decide⟩, ⟨37, by decide⟩, ⟨45, by decide⟩, ⟨46, by decide⟩] else (if i.val < 38 then [⟨28, by decide⟩, ⟨29, by decide⟩, ⟨36, by decide⟩, ⟨38, by decide⟩, ⟨46, by decide⟩, ⟨47, by decide⟩] else [⟨29, by decide⟩, ⟨30, by decide⟩, ⟨37, by decide⟩, ⟨39, by decide⟩, ⟨47, by decide⟩, ⟨48, by decide⟩])) else (if i.val < 40 then [⟨30, by decide⟩, ⟨31, by decide⟩, ⟨38, by decide⟩, ⟨40, by decide⟩, ⟨48, by decide⟩, ⟨49, by decide⟩] else (if i.val < 41 then [⟨31, by decide⟩, ⟨32, by decide⟩, ⟨39, by decide⟩, ⟨41, by decide⟩, ⟨49, by decide⟩, ⟨50, by decide⟩] else [⟨32, by decide⟩, ⟨33, by decide⟩, ⟨40, by decide⟩, ⟨42, by decide⟩, ⟨50, by decide⟩, ⟨51, by decide⟩])))))) else (if i.val < 63 then (if i.val < 52 then (if i.val < 47 then (if i.val < 44 then (if i.val < 43 then [⟨33, by decide⟩, ⟨34, by decide⟩, ⟨41, by decide⟩, ⟨43, by decide⟩, ⟨51, by decide⟩, ⟨52, by decide⟩] else [⟨34, by decide⟩, ⟨35, by decide⟩, ⟨42, by decide⟩, ⟨44, by decide⟩, ⟨52, by decide⟩, ⟨53, by decide⟩]) else (if i.val < 45 then [⟨35, by decide⟩, ⟨43, by decide⟩, ⟨53, by decide⟩, ⟨54, by decide⟩] else (if i.val < 46 then [⟨36, by decide⟩, ⟨46, by decide⟩, ⟨55, by decide⟩, ⟨56, by decide⟩] else [⟨36, by decide⟩, ⟨37, by decide⟩, ⟨45, by decide⟩, ⟨47, by decide⟩, ⟨56, by decide⟩, ⟨57, by decide⟩]))) else (if i.val < 49 then (if i.val < 48 then [⟨37, by decide⟩, ⟨38, by decide⟩, ⟨46, by decide⟩, ⟨48, by decide⟩, ⟨57, by decide⟩, ⟨58, by decide⟩] else [⟨38, by decide⟩, ⟨39, by decide⟩, ⟨47, by decide⟩, ⟨49, by decide⟩, ⟨58, by decide⟩, ⟨59, by decide⟩]) else (if i.val < 50 then [⟨39, by decide⟩, ⟨40, by decide⟩, ⟨48, by decide⟩, ⟨50, by decide⟩, ⟨59, by decide⟩, ⟨60, by decide⟩] else (if i.val < 51 then [⟨40, by decide⟩, ⟨41, by decide⟩, ⟨49, by decide⟩, ⟨51, by decide⟩, ⟨60, by decide⟩, ⟨61, by decide⟩] else [⟨41, by decide⟩, ⟨42, by decide⟩, ⟨50, by decide⟩, ⟨52, by decide⟩, ⟨61, by decide⟩, ⟨62, by decide⟩])))) else (if i.val < 57 then (if i.val < 54 then (if i.val < 53 then [⟨42, by decide⟩, ⟨43, by decide⟩, ⟨51, by decide⟩, ⟨53, by decide⟩, ⟨62, by decide⟩, ⟨63, by decide⟩] else [⟨43, by decide⟩, ⟨44, by decide⟩, ⟨52, by decide⟩, ⟨54, by decide⟩, ⟨63, by decide⟩, ⟨64, by decide⟩]) else (if i.val < 55 then [⟨44, by decide⟩, ⟨53, by decide⟩, ⟨64, by decide⟩, ⟨65, by decide⟩] else (if i.val < 56 then [⟨45, by decide⟩, ⟨56, by decide⟩, ⟨66, by decide⟩, ⟨67, by decide⟩] else [⟨45, by decide⟩, ⟨46, by decide⟩, ⟨55, by decide⟩, ⟨57, by decide⟩, ⟨67, by decide⟩, ⟨68, by decide⟩]))) else (if i.val < 60 then (if i.val < 58 then [⟨46, by decide⟩, ⟨47, by decide⟩, ⟨56, by decide⟩, ⟨58, by decide⟩, ⟨68, by decide⟩, ⟨69, by decide⟩] else (if i.val < 59 then [⟨47, by decide⟩, ⟨48, by decide⟩, ⟨57, by decide⟩, ⟨59, by decide⟩, ⟨69, by decide⟩, ⟨70, by decide⟩] else [⟨48, by decide⟩, ⟨49, by decide⟩, ⟨58, by decide⟩, ⟨60, by decide⟩, ⟨70, by decide⟩, ⟨71, by decide⟩])) else (if i.val < 61 then [⟨49, by decide⟩, ⟨50, by decide⟩, ⟨59, by decide⟩, ⟨61, by decide⟩, ⟨71, by decide⟩, ⟨72, by decide⟩] else (if i.val < 62 then [⟨50, by decide⟩, ⟨51, by decide⟩, ⟨60, by decide⟩, ⟨62, by decide⟩, ⟨72, by decide⟩, ⟨73, by decide⟩] else [⟨51, by decide⟩, ⟨52, by decide⟩, ⟨61, by decide⟩, ⟨63, by decide⟩, ⟨73, by decide⟩, ⟨74, by decide⟩]))))) else (if i.val < 74 then (if i.val < 68 then (if i.val < 65 then (if i.val < 64 then [⟨52, by decide⟩, ⟨53, by decide⟩, ⟨62, by decide⟩, ⟨64, by decide⟩, ⟨74, by decide⟩, ⟨75, by decide⟩] else [⟨53, by decide⟩, ⟨54, by decide⟩, ⟨63, by decide⟩, ⟨65, by decide⟩, ⟨75, by decide⟩, ⟨76, by decide⟩]) else (if i.val < 66 then [⟨54, by decide⟩, ⟨64, by decide⟩, ⟨76, by decide⟩, ⟨77, by decide⟩] else (if i.val < 67 then [⟨55, by decide⟩, ⟨67, by decide⟩, ⟨78, by decide⟩, ⟨79, by decide⟩] else [⟨55, by decide⟩, ⟨56, by decide⟩, ⟨66, by decide⟩, ⟨68, by decide⟩, ⟨79, by decide⟩, ⟨80, by decide⟩]))) else (if i.val < 71 then (if i.val < 69 then [⟨56, by decide⟩, ⟨57, by decide⟩, ⟨67, by decide⟩, ⟨69, by decide⟩, ⟨80, by decide⟩, ⟨81, by decide⟩] else (if i.val < 70 then [⟨57, by decide⟩, ⟨58, by decide⟩, ⟨68, by decide⟩, ⟨70, by decide⟩, ⟨81, by decide⟩, ⟨82, by decide⟩] else [⟨58, by decide⟩, ⟨59, by decide⟩, ⟨69, by decide⟩, ⟨71, by decide⟩, ⟨82, by decide⟩, ⟨83, by decide⟩])) else (if i.val < 72 then [⟨59, by decide⟩, ⟨60, by decide⟩, ⟨70, by decide⟩, ⟨72, by decide⟩, ⟨83, by decide⟩, ⟨84, by decide⟩] else (if i.val < 73 then [⟨60, by decide⟩, ⟨61, by decide⟩, ⟨71, by decide⟩, ⟨73, by decide⟩, ⟨84, by decide⟩, ⟨85, by decide⟩] else [⟨61, by decide⟩, ⟨62, by decide⟩, ⟨72, by decide⟩, ⟨74, by decide⟩, ⟨85, by decide⟩, ⟨86, by decide⟩])))) else (if i.val < 79 then (if i.val < 76 then (if i.val < 75 then [⟨62, by decide⟩, ⟨63, by decide⟩, ⟨73, by decide⟩, ⟨75, by decide⟩, ⟨86, by decide⟩, ⟨87, by decide⟩] else [⟨63, by decide⟩, ⟨64, by decide⟩, ⟨74, by decide⟩, ⟨76, by decide⟩, ⟨87, by decide⟩, ⟨88, by decide⟩]) else (if i.val < 77 then [⟨64, by decide⟩, ⟨65, by decide⟩, ⟨75, by decide⟩, ⟨77, by decide⟩, ⟨88, by decide⟩, ⟨89, by decide⟩] else (if i.val < 78 then [⟨65, by decide⟩, ⟨76, by decide⟩, ⟨89, by decide⟩, ⟨90, by decide⟩] else [⟨66, by decide⟩, ⟨79, by decide⟩, ⟨91, by decide⟩, ⟨92, by decide⟩]))) else (if i.val < 82 then (if i.val < 80 then [⟨66, by decide⟩, ⟨67, by decide⟩, ⟨78, by decide⟩, ⟨80, by decide⟩, ⟨92, by decide⟩, ⟨93, by decide⟩] else (if i.val < 81 then [⟨67, by decide⟩, ⟨68, by decide⟩, ⟨79, by decide⟩, ⟨81, by decide⟩, ⟨93, by decide⟩, ⟨94, by decide⟩] else [⟨68, by decide⟩, ⟨69, by decide⟩, ⟨80, by decide⟩, ⟨82, by decide⟩, ⟨94, by decide⟩, ⟨95, by decide⟩])) else (if i.val < 83 then [⟨69, by decide⟩, ⟨70, by decide⟩, ⟨81, by decide⟩, ⟨83, by decide⟩, ⟨95, by decide⟩, ⟨96, by decide⟩] else (if i.val < 84 then [⟨70, by decide⟩, ⟨71, by decide⟩, ⟨82, by decide⟩, ⟨84, by decide⟩, ⟨96, by decide⟩, ⟨97, by decide⟩] else [⟨71, by decide⟩, ⟨72, by decide⟩, ⟨83, by decide⟩, ⟨85, by decide⟩, ⟨97, by decide⟩, ⟨98, by decide⟩]))))))) else (if i.val < 128 then (if i.val < 106 then (if i.val < 95 then (if i.val < 90 then (if i.val < 87 then (if i.val < 86 then [⟨72, by decide⟩, ⟨73, by decide⟩, ⟨84, by decide⟩, ⟨86, by decide⟩, ⟨98, by decide⟩, ⟨99, by decide⟩] else [⟨73, by decide⟩, ⟨74, by decide⟩, ⟨85, by decide⟩, ⟨87, by decide⟩, ⟨99, by decide⟩, ⟨100, by decide⟩]) else (if i.val < 88 then [⟨74, by decide⟩, ⟨75, by decide⟩, ⟨86, by decide⟩, ⟨88, by decide⟩, ⟨100, by decide⟩, ⟨101, by decide⟩] else (if i.val < 89 then [⟨75, by decide⟩, ⟨76, by decide⟩, ⟨87, by decide⟩, ⟨89, by decide⟩, ⟨101, by decide⟩, ⟨102, by decide⟩] else [⟨76, by decide⟩, ⟨77, by decide⟩, ⟨88, by decide⟩, ⟨90, by decide⟩, ⟨102, by decide⟩, ⟨103, by decide⟩]))) else (if i.val < 92 then (if i.val < 91 then [⟨77, by decide⟩, ⟨89, by decide⟩, ⟨103, by decide⟩, ⟨104, by decide⟩] else [⟨78, by decide⟩, ⟨92, by decide⟩, ⟨105, by decide⟩, ⟨106, by decide⟩]) else (if i.val < 93 then [⟨78, by decide⟩, ⟨79, by decide⟩, ⟨91, by decide⟩, ⟨93, by decide⟩, ⟨106, by decide⟩, ⟨107, by decide⟩] else (if i.val < 94 then [⟨79, by decide⟩, ⟨80, by decide⟩, ⟨92, by decide⟩, ⟨94, by decide⟩, ⟨107, by decide⟩, ⟨108, by decide⟩] else [⟨80, by decide⟩, ⟨81, by decide⟩, ⟨93, by decide⟩, ⟨95, by decide⟩, ⟨108, by decide⟩, ⟨109, by decide⟩])))) else (if i.val < 100 then (if i.val < 97 then (if i.val < 96 then [⟨81, by decide⟩, ⟨82, by decide⟩, ⟨94, by decide⟩, ⟨96, by decide⟩, ⟨109, by decide⟩, ⟨110, by decide⟩] else [⟨82, by decide⟩, ⟨83, by decide⟩, ⟨95, by decide⟩, ⟨97, by decide⟩, ⟨110, by decide⟩, ⟨111, by decide⟩]) else (if i.val < 98 then [⟨83, by decide⟩, ⟨84, by decide⟩, ⟨96, by decide⟩, ⟨98, by decide⟩, ⟨111, by decide⟩, ⟨112, by decide⟩] else (if i.val < 99 then [⟨84, by decide⟩, ⟨85, by decide⟩, ⟨97, by decide⟩, ⟨99, by decide⟩, ⟨112, by decide⟩, ⟨113, by decide⟩] else [⟨85, by decide⟩, ⟨86, by decide⟩, ⟨98, by decide⟩, ⟨100, by decide⟩, ⟨113, by decide⟩, ⟨114, by decide⟩]))) else (if i.val < 103 then (if i.val < 101 then [⟨86, by decide⟩, ⟨87, by decide⟩, ⟨99, by decide⟩, ⟨101, by decide⟩, ⟨114, by decide⟩, ⟨115, by decide⟩] else (if i.val < 102 then [⟨87, by decide⟩, ⟨88, by decide⟩, ⟨100, by decide⟩, ⟨102, by decide⟩, ⟨115, by decide⟩, ⟨116, by decide⟩] else [⟨88, by decide⟩, ⟨89, by decide⟩, ⟨101, by decide⟩, ⟨103, by decide⟩, ⟨116, by decide⟩, ⟨117, by decide⟩])) else (if i.val < 104 then [⟨89, by decide⟩, ⟨90, by decide⟩, ⟨102, by decide⟩, ⟨104, by decide⟩, ⟨117, by decide⟩, ⟨118, by decide⟩] else (if i.val < 105 then [⟨90, by decide⟩, ⟨103, by decide⟩, ⟨118, by decide⟩, ⟨119, by decide⟩] else [⟨91, by decide⟩, ⟨106, by decide⟩, ⟨120, by decide⟩, ⟨121, by decide⟩]))))) else (if i.val < 117 then (if i.val < 111 then (if i.val < 108 then (if i.val < 107 then [⟨91, by decide⟩, ⟨92, by decide⟩, ⟨105, by decide⟩, ⟨107, by decide⟩, ⟨121, by decide⟩, ⟨122, by decide⟩] else [⟨92, by decide⟩, ⟨93, by decide⟩, ⟨106, by decide⟩, ⟨108, by decide⟩, ⟨122, by decide⟩, ⟨123, by decide⟩]) else (if i.val < 109 then [⟨93, by decide⟩, ⟨94, by decide⟩, ⟨107, by decide⟩, ⟨109, by decide⟩, ⟨123, by decide⟩, ⟨124, by decide⟩] else (if i.val < 110 then [⟨94, by decide⟩, ⟨95, by decide⟩, ⟨108, by decide⟩, ⟨110, by decide⟩, ⟨124, by decide⟩, ⟨125, by decide⟩] else [⟨95, by decide⟩, ⟨96, by decide⟩, ⟨109, by decide⟩, ⟨111, by decide⟩, ⟨125, by decide⟩, ⟨126, by decide⟩]))) else (if i.val < 114 then (if i.val < 112 then [⟨96, by decide⟩, ⟨97, by decide⟩, ⟨110, by decide⟩, ⟨112, by decide⟩, ⟨126, by decide⟩, ⟨127, by decide⟩] else (if i.val < 113 then [⟨97, by decide⟩, ⟨98, by decide⟩, ⟨111, by decide⟩, ⟨113, by decide⟩, ⟨127, by decide⟩, ⟨128, by decide⟩] else [⟨98, by decide⟩, ⟨99, by decide⟩, ⟨112, by decide⟩, ⟨114, by decide⟩, ⟨128, by decide⟩, ⟨129, by decide⟩])) else (if i.val < 115 then [⟨99, by decide⟩, ⟨100, by decide⟩, ⟨113, by decide⟩, ⟨115, by decide⟩, ⟨129, by decide⟩, ⟨130, by decide⟩] else (if i.val < 116 then [⟨100, by decide⟩, ⟨101, by decide⟩, ⟨114, by decide⟩, ⟨116, by decide⟩, ⟨130, by decide⟩, ⟨131, by decide⟩] else [⟨101, by decide⟩, ⟨102, by decide⟩, ⟨115, by decide⟩, ⟨117, by decide⟩, ⟨131, by decide⟩, ⟨132, by decide⟩])))) else (if i.val < 122 then (if i.val < 119 then (if i.val < 118 then [⟨102, by decide⟩, ⟨103, by decide⟩, ⟨116, by decide⟩, ⟨118, by decide⟩, ⟨132, by decide⟩, ⟨133, by decide⟩] else [⟨103, by decide⟩, ⟨104, by decide⟩, ⟨117, by decide⟩, ⟨119, by decide⟩, ⟨133, by decide⟩, ⟨134, by decide⟩]) else (if i.val < 120 then [⟨104, by decide⟩, ⟨118, by decide⟩, ⟨134, by decide⟩, ⟨135, by decide⟩] else (if i.val < 121 then [⟨105, by decide⟩, ⟨121, by decide⟩, ⟨136, by decide⟩, ⟨137, by decide⟩] else [⟨105, by decide⟩, ⟨106, by decide⟩, ⟨120, by decide⟩, ⟨122, by decide⟩, ⟨137, by decide⟩, ⟨138, by decide⟩]))) else (if i.val < 125 then (if i.val < 123 then [⟨106, by decide⟩, ⟨107, by decide⟩, ⟨121, by decide⟩, ⟨123, by decide⟩, ⟨138, by decide⟩, ⟨139, by decide⟩] else (if i.val < 124 then [⟨107, by decide⟩, ⟨108, by decide⟩, ⟨122, by decide⟩, ⟨124, by decide⟩, ⟨139, by decide⟩, ⟨140, by decide⟩] else [⟨108, by decide⟩, ⟨109, by decide⟩, ⟨123, by decide⟩, ⟨125, by decide⟩, ⟨140, by decide⟩, ⟨141, by decide⟩])) else (if i.val < 126 then [⟨109, by decide⟩, ⟨110, by decide⟩, ⟨124, by decide⟩, ⟨126, by decide⟩, ⟨141, by decide⟩, ⟨142, by decide⟩] else (if i.val < 127 then [⟨110, by decide⟩, ⟨111, by decide⟩, ⟨125, by decide⟩, ⟨127, by decide⟩, ⟨142, by decide⟩, ⟨143, by decide⟩] else [⟨111, by decide⟩, ⟨112, by decide⟩, ⟨126, by decide⟩, ⟨128, by decide⟩, ⟨143, by decide⟩, ⟨144, by decide⟩])))))) else (if i.val < 149 then (if i.val < 138 then (if i.val < 133 then (if i.val < 130 then (if i.val < 129 then [⟨112, by decide⟩, ⟨113, by decide⟩, ⟨127, by decide⟩, ⟨129, by decide⟩, ⟨144, by decide⟩, ⟨145, by decide⟩] else [⟨113, by decide⟩, ⟨114, by decide⟩, ⟨128, by decide⟩, ⟨130, by decide⟩, ⟨145, by decide⟩, ⟨146, by decide⟩]) else (if i.val < 131 then [⟨114, by decide⟩, ⟨115, by decide⟩, ⟨129, by decide⟩, ⟨131, by decide⟩, ⟨146, by decide⟩, ⟨147, by decide⟩] else (if i.val < 132 then [⟨115, by decide⟩, ⟨116, by decide⟩, ⟨130, by decide⟩, ⟨132, by decide⟩, ⟨147, by decide⟩, ⟨148, by decide⟩] else [⟨116, by decide⟩, ⟨117, by decide⟩, ⟨131, by decide⟩, ⟨133, by decide⟩, ⟨148, by decide⟩, ⟨149, by decide⟩]))) else (if i.val < 135 then (if i.val < 134 then [⟨117, by decide⟩, ⟨118, by decide⟩, ⟨132, by decide⟩, ⟨134, by decide⟩, ⟨149, by decide⟩, ⟨150, by decide⟩] else [⟨118, by decide⟩, ⟨119, by decide⟩, ⟨133, by decide⟩, ⟨135, by decide⟩, ⟨150, by decide⟩, ⟨151, by decide⟩]) else (if i.val < 136 then [⟨119, by decide⟩, ⟨134, by decide⟩, ⟨151, by decide⟩, ⟨152, by decide⟩] else (if i.val < 137 then [⟨120, by decide⟩, ⟨137, by decide⟩, ⟨153, by decide⟩, ⟨154, by decide⟩] else [⟨120, by decide⟩, ⟨121, by decide⟩, ⟨136, by decide⟩, ⟨138, by decide⟩, ⟨154, by decide⟩, ⟨155, by decide⟩])))) else (if i.val < 143 then (if i.val < 140 then (if i.val < 139 then [⟨121, by decide⟩, ⟨122, by decide⟩, ⟨137, by decide⟩, ⟨139, by decide⟩, ⟨155, by decide⟩, ⟨156, by decide⟩] else [⟨122, by decide⟩, ⟨123, by decide⟩, ⟨138, by decide⟩, ⟨140, by decide⟩, ⟨156, by decide⟩, ⟨157, by decide⟩]) else (if i.val < 141 then [⟨123, by decide⟩, ⟨124, by decide⟩, ⟨139, by decide⟩, ⟨141, by decide⟩, ⟨157, by decide⟩, ⟨158, by decide⟩] else (if i.val < 142 then [⟨124, by decide⟩, ⟨125, by decide⟩, ⟨140, by decide⟩, ⟨142, by decide⟩, ⟨158, by decide⟩, ⟨159, by decide⟩] else [⟨125, by decide⟩, ⟨126, by decide⟩, ⟨141, by decide⟩, ⟨143, by decide⟩, ⟨159, by decide⟩, ⟨160, by decide⟩]))) else (if i.val < 146 then (if i.val < 144 then [⟨126, by decide⟩, ⟨127, by decide⟩, ⟨142, by decide⟩, ⟨144, by decide⟩, ⟨160, by decide⟩, ⟨161, by decide⟩] else (if i.val < 145 then [⟨127, by decide⟩, ⟨128, by decide⟩, ⟨143, by decide⟩, ⟨145, by decide⟩, ⟨161, by decide⟩, ⟨162, by decide⟩] else [⟨128, by decide⟩, ⟨129, by decide⟩, ⟨144, by decide⟩, ⟨146, by decide⟩, ⟨162, by decide⟩, ⟨163, by decide⟩])) else (if i.val < 147 then [⟨129, by decide⟩, ⟨130, by decide⟩, ⟨145, by decide⟩, ⟨147, by decide⟩, ⟨163, by decide⟩, ⟨164, by decide⟩] else (if i.val < 148 then [⟨130, by decide⟩, ⟨131, by decide⟩, ⟨146, by decide⟩, ⟨148, by decide⟩, ⟨164, by decide⟩, ⟨165, by decide⟩] else [⟨131, by decide⟩, ⟨132, by decide⟩, ⟨147, by decide⟩, ⟨149, by decide⟩, ⟨165, by decide⟩, ⟨166, by decide⟩]))))) else (if i.val < 160 then (if i.val < 154 then (if i.val < 151 then (if i.val < 150 then [⟨132, by decide⟩, ⟨133, by decide⟩, ⟨148, by decide⟩, ⟨150, by decide⟩, ⟨166, by decide⟩, ⟨167, by decide⟩] else [⟨133, by decide⟩, ⟨134, by decide⟩, ⟨149, by decide⟩, ⟨151, by decide⟩, ⟨167, by decide⟩, ⟨168, by decide⟩]) else (if i.val < 152 then [⟨134, by decide⟩, ⟨135, by decide⟩, ⟨150, by decide⟩, ⟨152, by decide⟩, ⟨168, by decide⟩, ⟨169, by decide⟩] else (if i.val < 153 then [⟨135, by decide⟩, ⟨151, by decide⟩, ⟨169, by decide⟩, ⟨170, by decide⟩] else [⟨136, by decide⟩, ⟨154, by decide⟩]))) else (if i.val < 157 then (if i.val < 155 then [⟨136, by decide⟩, ⟨137, by decide⟩, ⟨153, by decide⟩, ⟨155, by decide⟩] else (if i.val < 156 then [⟨137, by decide⟩, ⟨138, by decide⟩, ⟨154, by decide⟩, ⟨156, by decide⟩] else [⟨138, by decide⟩, ⟨139, by decide⟩, ⟨155, by decide⟩, ⟨157, by decide⟩])) else (if i.val < 158 then [⟨139, by decide⟩, ⟨140, by decide⟩, ⟨156, by decide⟩, ⟨158, by decide⟩] else (if i.val < 159 then [⟨140, by decide⟩, ⟨141, by decide⟩, ⟨157, by decide⟩, ⟨159, by decide⟩] else [⟨141, by decide⟩, ⟨142, by decide⟩, ⟨158, by decide⟩, ⟨160, by decide⟩])))) else (if i.val < 165 then (if i.val < 162 then (if i.val < 161 then [⟨142, by decide⟩, ⟨143, by decide⟩, ⟨159, by decide⟩, ⟨161, by decide⟩] else [⟨143, by decide⟩, ⟨144, by decide⟩, ⟨160, by decide⟩, ⟨162, by decide⟩]) else (if i.val < 163 then [⟨144, by decide⟩, ⟨145, by decide⟩, ⟨161, by decide⟩, ⟨163, by decide⟩] else (if i.val < 164 then [⟨145, by decide⟩, ⟨146, by decide⟩, ⟨162, by decide⟩, ⟨164, by decide⟩] else [⟨146, by decide⟩, ⟨147, by decide⟩, ⟨163, by decide⟩, ⟨165, by decide⟩]))) else (if i.val < 168 then (if i.val < 166 then [⟨147, by decide⟩, ⟨148, by decide⟩, ⟨164, by decide⟩, ⟨166, by decide⟩] else (if i.val < 167 then [⟨148, by decide⟩, ⟨149, by decide⟩, ⟨165, by decide⟩, ⟨167, by decide⟩] else [⟨149, by decide⟩, ⟨150, by decide⟩, ⟨166, by decide⟩, ⟨168, by decide⟩])) else (if i.val < 169 then [⟨150, by decide⟩, ⟨151, by decide⟩, ⟨167, by decide⟩, ⟨169, by decide⟩] else (if i.val < 170 then [⟨151, by decide⟩, ⟨152, by decide⟩, ⟨168, by decide⟩, ⟨170, by decide⟩] else [⟨152, by decide⟩, ⟨169, by decide⟩]))))))))
private def dPos (i : Fin 171) : List (Fin 171) :=
  (if i.val < 85 then (if i.val < 42 then (if i.val < 21 then (if i.val < 10 then (if i.val < 5 then (if i.val < 2 then (if i.val < 1 then [⟨1, by decide⟩] else [⟨2, by decide⟩, ⟨3, by decide⟩]) else (if i.val < 3 then [⟨4, by decide⟩, ⟨0, by decide⟩] else (if i.val < 4 then [⟨4, by decide⟩, ⟨6, by decide⟩] else [⟨5, by decide⟩, ⟨7, by decide⟩, ⟨1, by decide⟩]))) else (if i.val < 7 then (if i.val < 6 then [⟨8, by decide⟩, ⟨2, by decide⟩] else [⟨7, by decide⟩, ⟨10, by decide⟩]) else (if i.val < 8 then [⟨8, by decide⟩, ⟨11, by decide⟩, ⟨3, by decide⟩] else (if i.val < 9 then [⟨9, by decide⟩, ⟨12, by decide⟩, ⟨4, by decide⟩] else [⟨13, by decide⟩, ⟨5, by decide⟩])))) else (if i.val < 15 then (if i.val < 12 then (if i.val < 11 then [⟨11, by decide⟩, ⟨15, by decide⟩] else [⟨12, by decide⟩, ⟨16, by decide⟩, ⟨6, by decide⟩]) else (if i.val < 13 then [⟨13, by decide⟩, ⟨17, by decide⟩, ⟨7, by decide⟩] else (if i.val < 14 then [⟨14, by decide⟩, ⟨18, by decide⟩, ⟨8, by decide⟩] else [⟨19, by decide⟩, ⟨9, by decide⟩]))) else (if i.val < 18 then (if i.val < 16 then [⟨16, by decide⟩, ⟨21, by decide⟩] else (if i.val < 17 then [⟨17, by decide⟩, ⟨22, by decide⟩, ⟨10, by decide⟩] else [⟨18, by decide⟩, ⟨23, by decide⟩, ⟨11, by decide⟩])) else (if i.val < 19 then [⟨19, by decide⟩, ⟨24, by decide⟩, ⟨12, by decide⟩] else (if i.val < 20 then [⟨20, by decide⟩, ⟨25, by decide⟩, ⟨13, by decide⟩] else [⟨26, by decide⟩, ⟨14, by decide⟩]))))) else (if i.val < 31 then (if i.val < 26 then (if i.val < 23 then (if i.val < 22 then [⟨22, by decide⟩, ⟨28, by decide⟩] else [⟨23, by decide⟩, ⟨29, by decide⟩, ⟨15, by decide⟩]) else (if i.val < 24 then [⟨24, by decide⟩, ⟨30, by decide⟩, ⟨16, by decide⟩] else (if i.val < 25 then [⟨25, by decide⟩, ⟨31, by decide⟩, ⟨17, by decide⟩] else [⟨26, by decide⟩, ⟨32, by decide⟩, ⟨18, by decide⟩]))) else (if i.val < 28 then (if i.val < 27 then [⟨27, by decide⟩, ⟨33, by decide⟩, ⟨19, by decide⟩] else [⟨34, by decide⟩, ⟨20, by decide⟩]) else (if i.val < 29 then [⟨29, by decide⟩, ⟨36, by decide⟩] else (if i.val < 30 then [⟨30, by decide⟩, ⟨37, by decide⟩, ⟨21, by decide⟩] else [⟨31, by decide⟩, ⟨38, by decide⟩, ⟨22, by decide⟩])))) else (if i.val < 36 then (if i.val < 33 then (if i.val < 32 then [⟨32, by decide⟩, ⟨39, by decide⟩, ⟨23, by decide⟩] else [⟨33, by decide⟩, ⟨40, by decide⟩, ⟨24, by decide⟩]) else (if i.val < 34 then [⟨34, by decide⟩, ⟨41, by decide⟩, ⟨25, by decide⟩] else (if i.val < 35 then [⟨35, by decide⟩, ⟨42, by decide⟩, ⟨26, by decide⟩] else [⟨43, by decide⟩, ⟨27, by decide⟩]))) else (if i.val < 39 then (if i.val < 37 then [⟨37, by decide⟩, ⟨45, by decide⟩] else (if i.val < 38 then [⟨38, by decide⟩, ⟨46, by decide⟩, ⟨28, by decide⟩] else [⟨39, by decide⟩, ⟨47, by decide⟩, ⟨29, by decide⟩])) else (if i.val < 40 then [⟨40, by decide⟩, ⟨48, by decide⟩, ⟨30, by decide⟩] else (if i.val < 41 then [⟨41, by decide⟩, ⟨49, by decide⟩, ⟨31, by decide⟩] else [⟨42, by decide⟩, ⟨50, by decide⟩, ⟨32, by decide⟩])))))) else (if i.val < 63 then (if i.val < 52 then (if i.val < 47 then (if i.val < 44 then (if i.val < 43 then [⟨43, by decide⟩, ⟨51, by decide⟩, ⟨33, by decide⟩] else [⟨44, by decide⟩, ⟨52, by decide⟩, ⟨34, by decide⟩]) else (if i.val < 45 then [⟨53, by decide⟩, ⟨35, by decide⟩] else (if i.val < 46 then [⟨46, by decide⟩, ⟨55, by decide⟩] else [⟨47, by decide⟩, ⟨56, by decide⟩, ⟨36, by decide⟩]))) else (if i.val < 49 then (if i.val < 48 then [⟨48, by decide⟩, ⟨57, by decide⟩, ⟨37, by decide⟩] else [⟨49, by decide⟩, ⟨58, by decide⟩, ⟨38, by decide⟩]) else (if i.val < 50 then [⟨50, by decide⟩, ⟨59, by decide⟩, ⟨39, by decide⟩] else (if i.val < 51 then [⟨51, by decide⟩, ⟨60, by decide⟩, ⟨40, by decide⟩] else [⟨52, by decide⟩, ⟨61, by decide⟩, ⟨41, by decide⟩])))) else (if i.val < 57 then (if i.val < 54 then (if i.val < 53 then [⟨53, by decide⟩, ⟨62, by decide⟩, ⟨42, by decide⟩] else [⟨54, by decide⟩, ⟨63, by decide⟩, ⟨43, by decide⟩]) else (if i.val < 55 then [⟨64, by decide⟩, ⟨44, by decide⟩] else (if i.val < 56 then [⟨56, by decide⟩, ⟨66, by decide⟩] else [⟨57, by decide⟩, ⟨67, by decide⟩, ⟨45, by decide⟩]))) else (if i.val < 60 then (if i.val < 58 then [⟨58, by decide⟩, ⟨68, by decide⟩, ⟨46, by decide⟩] else (if i.val < 59 then [⟨59, by decide⟩, ⟨69, by decide⟩, ⟨47, by decide⟩] else [⟨60, by decide⟩, ⟨70, by decide⟩, ⟨48, by decide⟩])) else (if i.val < 61 then [⟨61, by decide⟩, ⟨71, by decide⟩, ⟨49, by decide⟩] else (if i.val < 62 then [⟨62, by decide⟩, ⟨72, by decide⟩, ⟨50, by decide⟩] else [⟨63, by decide⟩, ⟨73, by decide⟩, ⟨51, by decide⟩]))))) else (if i.val < 74 then (if i.val < 68 then (if i.val < 65 then (if i.val < 64 then [⟨64, by decide⟩, ⟨74, by decide⟩, ⟨52, by decide⟩] else [⟨65, by decide⟩, ⟨75, by decide⟩, ⟨53, by decide⟩]) else (if i.val < 66 then [⟨76, by decide⟩, ⟨54, by decide⟩] else (if i.val < 67 then [⟨67, by decide⟩, ⟨78, by decide⟩] else [⟨68, by decide⟩, ⟨79, by decide⟩, ⟨55, by decide⟩]))) else (if i.val < 71 then (if i.val < 69 then [⟨69, by decide⟩, ⟨80, by decide⟩, ⟨56, by decide⟩] else (if i.val < 70 then [⟨70, by decide⟩, ⟨81, by decide⟩, ⟨57, by decide⟩] else [⟨71, by decide⟩, ⟨82, by decide⟩, ⟨58, by decide⟩])) else (if i.val < 72 then [⟨72, by decide⟩, ⟨83, by decide⟩, ⟨59, by decide⟩] else (if i.val < 73 then [⟨73, by decide⟩, ⟨84, by decide⟩, ⟨60, by decide⟩] else [⟨74, by decide⟩, ⟨85, by decide⟩, ⟨61, by decide⟩])))) else (if i.val < 79 then (if i.val < 76 then (if i.val < 75 then [⟨75, by decide⟩, ⟨86, by decide⟩, ⟨62, by decide⟩] else [⟨76, by decide⟩, ⟨87, by decide⟩, ⟨63, by decide⟩]) else (if i.val < 77 then [⟨77, by decide⟩, ⟨88, by decide⟩, ⟨64, by decide⟩] else (if i.val < 78 then [⟨89, by decide⟩, ⟨65, by decide⟩] else [⟨79, by decide⟩, ⟨91, by decide⟩]))) else (if i.val < 82 then (if i.val < 80 then [⟨80, by decide⟩, ⟨92, by decide⟩, ⟨66, by decide⟩] else (if i.val < 81 then [⟨81, by decide⟩, ⟨93, by decide⟩, ⟨67, by decide⟩] else [⟨82, by decide⟩, ⟨94, by decide⟩, ⟨68, by decide⟩])) else (if i.val < 83 then [⟨83, by decide⟩, ⟨95, by decide⟩, ⟨69, by decide⟩] else (if i.val < 84 then [⟨84, by decide⟩, ⟨96, by decide⟩, ⟨70, by decide⟩] else [⟨85, by decide⟩, ⟨97, by decide⟩, ⟨71, by decide⟩]))))))) else (if i.val < 128 then (if i.val < 106 then (if i.val < 95 then (if i.val < 90 then (if i.val < 87 then (if i.val < 86 then [⟨86, by decide⟩, ⟨98, by decide⟩, ⟨72, by decide⟩] else [⟨87, by decide⟩, ⟨99, by decide⟩, ⟨73, by decide⟩]) else (if i.val < 88 then [⟨88, by decide⟩, ⟨100, by decide⟩, ⟨74, by decide⟩] else (if i.val < 89 then [⟨89, by decide⟩, ⟨101, by decide⟩, ⟨75, by decide⟩] else [⟨90, by decide⟩, ⟨102, by decide⟩, ⟨76, by decide⟩]))) else (if i.val < 92 then (if i.val < 91 then [⟨103, by decide⟩, ⟨77, by decide⟩] else [⟨92, by decide⟩, ⟨105, by decide⟩]) else (if i.val < 93 then [⟨93, by decide⟩, ⟨106, by decide⟩, ⟨78, by decide⟩] else (if i.val < 94 then [⟨94, by decide⟩, ⟨107, by decide⟩, ⟨79, by decide⟩] else [⟨95, by decide⟩, ⟨108, by decide⟩, ⟨80, by decide⟩])))) else (if i.val < 100 then (if i.val < 97 then (if i.val < 96 then [⟨96, by decide⟩, ⟨109, by decide⟩, ⟨81, by decide⟩] else [⟨97, by decide⟩, ⟨110, by decide⟩, ⟨82, by decide⟩]) else (if i.val < 98 then [⟨98, by decide⟩, ⟨111, by decide⟩, ⟨83, by decide⟩] else (if i.val < 99 then [⟨99, by decide⟩, ⟨112, by decide⟩, ⟨84, by decide⟩] else [⟨100, by decide⟩, ⟨113, by decide⟩, ⟨85, by decide⟩]))) else (if i.val < 103 then (if i.val < 101 then [⟨101, by decide⟩, ⟨114, by decide⟩, ⟨86, by decide⟩] else (if i.val < 102 then [⟨102, by decide⟩, ⟨115, by decide⟩, ⟨87, by decide⟩] else [⟨103, by decide⟩, ⟨116, by decide⟩, ⟨88, by decide⟩])) else (if i.val < 104 then [⟨104, by decide⟩, ⟨117, by decide⟩, ⟨89, by decide⟩] else (if i.val < 105 then [⟨118, by decide⟩, ⟨90, by decide⟩] else [⟨106, by decide⟩, ⟨120, by decide⟩]))))) else (if i.val < 117 then (if i.val < 111 then (if i.val < 108 then (if i.val < 107 then [⟨107, by decide⟩, ⟨121, by decide⟩, ⟨91, by decide⟩] else [⟨108, by decide⟩, ⟨122, by decide⟩, ⟨92, by decide⟩]) else (if i.val < 109 then [⟨109, by decide⟩, ⟨123, by decide⟩, ⟨93, by decide⟩] else (if i.val < 110 then [⟨110, by decide⟩, ⟨124, by decide⟩, ⟨94, by decide⟩] else [⟨111, by decide⟩, ⟨125, by decide⟩, ⟨95, by decide⟩]))) else (if i.val < 114 then (if i.val < 112 then [⟨112, by decide⟩, ⟨126, by decide⟩, ⟨96, by decide⟩] else (if i.val < 113 then [⟨113, by decide⟩, ⟨127, by decide⟩, ⟨97, by decide⟩] else [⟨114, by decide⟩, ⟨128, by decide⟩, ⟨98, by decide⟩])) else (if i.val < 115 then [⟨115, by decide⟩, ⟨129, by decide⟩, ⟨99, by decide⟩] else (if i.val < 116 then [⟨116, by decide⟩, ⟨130, by decide⟩, ⟨100, by decide⟩] else [⟨117, by decide⟩, ⟨131, by decide⟩, ⟨101, by decide⟩])))) else (if i.val < 122 then (if i.val < 119 then (if i.val < 118 then [⟨118, by decide⟩, ⟨132, by decide⟩, ⟨102, by decide⟩] else [⟨119, by decide⟩, ⟨133, by decide⟩, ⟨103, by decide⟩]) else (if i.val < 120 then [⟨134, by decide⟩, ⟨104, by decide⟩] else (if i.val < 121 then [⟨121, by decide⟩, ⟨136, by decide⟩] else [⟨122, by decide⟩, ⟨137, by decide⟩, ⟨105, by decide⟩]))) else (if i.val < 125 then (if i.val < 123 then [⟨123, by decide⟩, ⟨138, by decide⟩, ⟨106, by decide⟩] else (if i.val < 124 then [⟨124, by decide⟩, ⟨139, by decide⟩, ⟨107, by decide⟩] else [⟨125, by decide⟩, ⟨140, by decide⟩, ⟨108, by decide⟩])) else (if i.val < 126 then [⟨126, by decide⟩, ⟨141, by decide⟩, ⟨109, by decide⟩] else (if i.val < 127 then [⟨127, by decide⟩, ⟨142, by decide⟩, ⟨110, by decide⟩] else [⟨128, by decide⟩, ⟨143, by decide⟩, ⟨111, by decide⟩])))))) else (if i.val < 149 then (if i.val < 138 then (if i.val < 133 then (if i.val < 130 then (if i.val < 129 then [⟨129, by decide⟩, ⟨144, by decide⟩, ⟨112, by decide⟩] else [⟨130, by decide⟩, ⟨145, by decide⟩, ⟨113, by decide⟩]) else (if i.val < 131 then [⟨131, by decide⟩, ⟨146, by decide⟩, ⟨114, by decide⟩] else (if i.val < 132 then [⟨132, by decide⟩, ⟨147, by decide⟩, ⟨115, by decide⟩] else [⟨133, by decide⟩, ⟨148, by decide⟩, ⟨116, by decide⟩]))) else (if i.val < 135 then (if i.val < 134 then [⟨134, by decide⟩, ⟨149, by decide⟩, ⟨117, by decide⟩] else [⟨135, by decide⟩, ⟨150, by decide⟩, ⟨118, by decide⟩]) else (if i.val < 136 then [⟨151, by decide⟩, ⟨119, by decide⟩] else (if i.val < 137 then [⟨137, by decide⟩, ⟨153, by decide⟩] else [⟨138, by decide⟩, ⟨154, by decide⟩, ⟨120, by decide⟩])))) else (if i.val < 143 then (if i.val < 140 then (if i.val < 139 then [⟨139, by decide⟩, ⟨155, by decide⟩, ⟨121, by decide⟩] else [⟨140, by decide⟩, ⟨156, by decide⟩, ⟨122, by decide⟩]) else (if i.val < 141 then [⟨141, by decide⟩, ⟨157, by decide⟩, ⟨123, by decide⟩] else (if i.val < 142 then [⟨142, by decide⟩, ⟨158, by decide⟩, ⟨124, by decide⟩] else [⟨143, by decide⟩, ⟨159, by decide⟩, ⟨125, by decide⟩]))) else (if i.val < 146 then (if i.val < 144 then [⟨144, by decide⟩, ⟨160, by decide⟩, ⟨126, by decide⟩] else (if i.val < 145 then [⟨145, by decide⟩, ⟨161, by decide⟩, ⟨127, by decide⟩] else [⟨146, by decide⟩, ⟨162, by decide⟩, ⟨128, by decide⟩])) else (if i.val < 147 then [⟨147, by decide⟩, ⟨163, by decide⟩, ⟨129, by decide⟩] else (if i.val < 148 then [⟨148, by decide⟩, ⟨164, by decide⟩, ⟨130, by decide⟩] else [⟨149, by decide⟩, ⟨165, by decide⟩, ⟨131, by decide⟩]))))) else (if i.val < 160 then (if i.val < 154 then (if i.val < 151 then (if i.val < 150 then [⟨150, by decide⟩, ⟨166, by decide⟩, ⟨132, by decide⟩] else [⟨151, by decide⟩, ⟨167, by decide⟩, ⟨133, by decide⟩]) else (if i.val < 152 then [⟨152, by decide⟩, ⟨168, by decide⟩, ⟨134, by decide⟩] else (if i.val < 153 then [⟨169, by decide⟩, ⟨135, by decide⟩] else [⟨154, by decide⟩]))) else (if i.val < 157 then (if i.val < 155 then [⟨155, by decide⟩, ⟨136, by decide⟩] else (if i.val < 156 then [⟨156, by decide⟩, ⟨137, by decide⟩] else [⟨157, by decide⟩, ⟨138, by decide⟩])) else (if i.val < 158 then [⟨158, by decide⟩, ⟨139, by decide⟩] else (if i.val < 159 then [⟨159, by decide⟩, ⟨140, by decide⟩] else [⟨160, by decide⟩, ⟨141, by decide⟩])))) else (if i.val < 165 then (if i.val < 162 then (if i.val < 161 then [⟨161, by decide⟩, ⟨142, by decide⟩] else [⟨162, by decide⟩, ⟨143, by decide⟩]) else (if i.val < 163 then [⟨163, by decide⟩, ⟨144, by decide⟩] else (if i.val < 164 then [⟨164, by decide⟩, ⟨145, by decide⟩] else [⟨165, by decide⟩, ⟨146, by decide⟩]))) else (if i.val < 168 then (if i.val < 166 then [⟨166, by decide⟩, ⟨147, by decide⟩] else (if i.val < 167 then [⟨167, by decide⟩, ⟨148, by decide⟩] else [⟨168, by decide⟩, ⟨149, by decide⟩])) else (if i.val < 169 then [⟨169, by decide⟩, ⟨150, by decide⟩] else (if i.val < 170 then [⟨170, by decide⟩, ⟨151, by decide⟩] else [⟨152, by decide⟩]))))))))
private def dNeg (i : Fin 171) : List (Fin 171) :=
  (if i.val < 85 then (if i.val < 42 then (if i.val < 21 then (if i.val < 10 then (if i.val < 5 then (if i.val < 2 then (if i.val < 1 then [⟨2, by decide⟩] else [⟨0, by decide⟩, ⟨4, by decide⟩]) else (if i.val < 3 then [⟨1, by decide⟩, ⟨5, by decide⟩] else (if i.val < 4 then [⟨1, by decide⟩, ⟨7, by decide⟩] else [⟨3, by decide⟩, ⟨2, by decide⟩, ⟨8, by decide⟩]))) else (if i.val < 7 then (if i.val < 6 then [⟨4, by decide⟩, ⟨9, by decide⟩] else [⟨3, by decide⟩, ⟨11, by decide⟩]) else (if i.val < 8 then [⟨6, by decide⟩, ⟨4, by decide⟩, ⟨12, by decide⟩] else (if i.val < 9 then [⟨7, by decide⟩, ⟨5, by decide⟩, ⟨13, by decide⟩] else [⟨8, by decide⟩, ⟨14, by decide⟩])))) else (if i.val < 15 then (if i.val < 12 then (if i.val < 11 then [⟨6, by decide⟩, ⟨16, by decide⟩] else [⟨10, by decide⟩, ⟨7, by decide⟩, ⟨17, by decide⟩]) else (if i.val < 13 then [⟨11, by decide⟩, ⟨8, by decide⟩, ⟨18, by decide⟩] else (if i.val < 14 then [⟨12, by decide⟩, ⟨9, by decide⟩, ⟨19, by decide⟩] else [⟨13, by decide⟩, ⟨20, by decide⟩]))) else (if i.val < 18 then (if i.val < 16 then [⟨10, by decide⟩, ⟨22, by decide⟩] else (if i.val < 17 then [⟨15, by decide⟩, ⟨11, by decide⟩, ⟨23, by decide⟩] else [⟨16, by decide⟩, ⟨12, by decide⟩, ⟨24, by decide⟩])) else (if i.val < 19 then [⟨17, by decide⟩, ⟨13, by decide⟩, ⟨25, by decide⟩] else (if i.val < 20 then [⟨18, by decide⟩, ⟨14, by decide⟩, ⟨26, by decide⟩] else [⟨19, by decide⟩, ⟨27, by decide⟩]))))) else (if i.val < 31 then (if i.val < 26 then (if i.val < 23 then (if i.val < 22 then [⟨15, by decide⟩, ⟨29, by decide⟩] else [⟨21, by decide⟩, ⟨16, by decide⟩, ⟨30, by decide⟩]) else (if i.val < 24 then [⟨22, by decide⟩, ⟨17, by decide⟩, ⟨31, by decide⟩] else (if i.val < 25 then [⟨23, by decide⟩, ⟨18, by decide⟩, ⟨32, by decide⟩] else [⟨24, by decide⟩, ⟨19, by decide⟩, ⟨33, by decide⟩]))) else (if i.val < 28 then (if i.val < 27 then [⟨25, by decide⟩, ⟨20, by decide⟩, ⟨34, by decide⟩] else [⟨26, by decide⟩, ⟨35, by decide⟩]) else (if i.val < 29 then [⟨21, by decide⟩, ⟨37, by decide⟩] else (if i.val < 30 then [⟨28, by decide⟩, ⟨22, by decide⟩, ⟨38, by decide⟩] else [⟨29, by decide⟩, ⟨23, by decide⟩, ⟨39, by decide⟩])))) else (if i.val < 36 then (if i.val < 33 then (if i.val < 32 then [⟨30, by decide⟩, ⟨24, by decide⟩, ⟨40, by decide⟩] else [⟨31, by decide⟩, ⟨25, by decide⟩, ⟨41, by decide⟩]) else (if i.val < 34 then [⟨32, by decide⟩, ⟨26, by decide⟩, ⟨42, by decide⟩] else (if i.val < 35 then [⟨33, by decide⟩, ⟨27, by decide⟩, ⟨43, by decide⟩] else [⟨34, by decide⟩, ⟨44, by decide⟩]))) else (if i.val < 39 then (if i.val < 37 then [⟨28, by decide⟩, ⟨46, by decide⟩] else (if i.val < 38 then [⟨36, by decide⟩, ⟨29, by decide⟩, ⟨47, by decide⟩] else [⟨37, by decide⟩, ⟨30, by decide⟩, ⟨48, by decide⟩])) else (if i.val < 40 then [⟨38, by decide⟩, ⟨31, by decide⟩, ⟨49, by decide⟩] else (if i.val < 41 then [⟨39, by decide⟩, ⟨32, by decide⟩, ⟨50, by decide⟩] else [⟨40, by decide⟩, ⟨33, by decide⟩, ⟨51, by decide⟩])))))) else (if i.val < 63 then (if i.val < 52 then (if i.val < 47 then (if i.val < 44 then (if i.val < 43 then [⟨41, by decide⟩, ⟨34, by decide⟩, ⟨52, by decide⟩] else [⟨42, by decide⟩, ⟨35, by decide⟩, ⟨53, by decide⟩]) else (if i.val < 45 then [⟨43, by decide⟩, ⟨54, by decide⟩] else (if i.val < 46 then [⟨36, by decide⟩, ⟨56, by decide⟩] else [⟨45, by decide⟩, ⟨37, by decide⟩, ⟨57, by decide⟩]))) else (if i.val < 49 then (if i.val < 48 then [⟨46, by decide⟩, ⟨38, by decide⟩, ⟨58, by decide⟩] else [⟨47, by decide⟩, ⟨39, by decide⟩, ⟨59, by decide⟩]) else (if i.val < 50 then [⟨48, by decide⟩, ⟨40, by decide⟩, ⟨60, by decide⟩] else (if i.val < 51 then [⟨49, by decide⟩, ⟨41, by decide⟩, ⟨61, by decide⟩] else [⟨50, by decide⟩, ⟨42, by decide⟩, ⟨62, by decide⟩])))) else (if i.val < 57 then (if i.val < 54 then (if i.val < 53 then [⟨51, by decide⟩, ⟨43, by decide⟩, ⟨63, by decide⟩] else [⟨52, by decide⟩, ⟨44, by decide⟩, ⟨64, by decide⟩]) else (if i.val < 55 then [⟨53, by decide⟩, ⟨65, by decide⟩] else (if i.val < 56 then [⟨45, by decide⟩, ⟨67, by decide⟩] else [⟨55, by decide⟩, ⟨46, by decide⟩, ⟨68, by decide⟩]))) else (if i.val < 60 then (if i.val < 58 then [⟨56, by decide⟩, ⟨47, by decide⟩, ⟨69, by decide⟩] else (if i.val < 59 then [⟨57, by decide⟩, ⟨48, by decide⟩, ⟨70, by decide⟩] else [⟨58, by decide⟩, ⟨49, by decide⟩, ⟨71, by decide⟩])) else (if i.val < 61 then [⟨59, by decide⟩, ⟨50, by decide⟩, ⟨72, by decide⟩] else (if i.val < 62 then [⟨60, by decide⟩, ⟨51, by decide⟩, ⟨73, by decide⟩] else [⟨61, by decide⟩, ⟨52, by decide⟩, ⟨74, by decide⟩]))))) else (if i.val < 74 then (if i.val < 68 then (if i.val < 65 then (if i.val < 64 then [⟨62, by decide⟩, ⟨53, by decide⟩, ⟨75, by decide⟩] else [⟨63, by decide⟩, ⟨54, by decide⟩, ⟨76, by decide⟩]) else (if i.val < 66 then [⟨64, by decide⟩, ⟨77, by decide⟩] else (if i.val < 67 then [⟨55, by decide⟩, ⟨79, by decide⟩] else [⟨66, by decide⟩, ⟨56, by decide⟩, ⟨80, by decide⟩]))) else (if i.val < 71 then (if i.val < 69 then [⟨67, by decide⟩, ⟨57, by decide⟩, ⟨81, by decide⟩] else (if i.val < 70 then [⟨68, by decide⟩, ⟨58, by decide⟩, ⟨82, by decide⟩] else [⟨69, by decide⟩, ⟨59, by decide⟩, ⟨83, by decide⟩])) else (if i.val < 72 then [⟨70, by decide⟩, ⟨60, by decide⟩, ⟨84, by decide⟩] else (if i.val < 73 then [⟨71, by decide⟩, ⟨61, by decide⟩, ⟨85, by decide⟩] else [⟨72, by decide⟩, ⟨62, by decide⟩, ⟨86, by decide⟩])))) else (if i.val < 79 then (if i.val < 76 then (if i.val < 75 then [⟨73, by decide⟩, ⟨63, by decide⟩, ⟨87, by decide⟩] else [⟨74, by decide⟩, ⟨64, by decide⟩, ⟨88, by decide⟩]) else (if i.val < 77 then [⟨75, by decide⟩, ⟨65, by decide⟩, ⟨89, by decide⟩] else (if i.val < 78 then [⟨76, by decide⟩, ⟨90, by decide⟩] else [⟨66, by decide⟩, ⟨92, by decide⟩]))) else (if i.val < 82 then (if i.val < 80 then [⟨78, by decide⟩, ⟨67, by decide⟩, ⟨93, by decide⟩] else (if i.val < 81 then [⟨79, by decide⟩, ⟨68, by decide⟩, ⟨94, by decide⟩] else [⟨80, by decide⟩, ⟨69, by decide⟩, ⟨95, by decide⟩])) else (if i.val < 83 then [⟨81, by decide⟩, ⟨70, by decide⟩, ⟨96, by decide⟩] else (if i.val < 84 then [⟨82, by decide⟩, ⟨71, by decide⟩, ⟨97, by decide⟩] else [⟨83, by decide⟩, ⟨72, by decide⟩, ⟨98, by decide⟩]))))))) else (if i.val < 128 then (if i.val < 106 then (if i.val < 95 then (if i.val < 90 then (if i.val < 87 then (if i.val < 86 then [⟨84, by decide⟩, ⟨73, by decide⟩, ⟨99, by decide⟩] else [⟨85, by decide⟩, ⟨74, by decide⟩, ⟨100, by decide⟩]) else (if i.val < 88 then [⟨86, by decide⟩, ⟨75, by decide⟩, ⟨101, by decide⟩] else (if i.val < 89 then [⟨87, by decide⟩, ⟨76, by decide⟩, ⟨102, by decide⟩] else [⟨88, by decide⟩, ⟨77, by decide⟩, ⟨103, by decide⟩]))) else (if i.val < 92 then (if i.val < 91 then [⟨89, by decide⟩, ⟨104, by decide⟩] else [⟨78, by decide⟩, ⟨106, by decide⟩]) else (if i.val < 93 then [⟨91, by decide⟩, ⟨79, by decide⟩, ⟨107, by decide⟩] else (if i.val < 94 then [⟨92, by decide⟩, ⟨80, by decide⟩, ⟨108, by decide⟩] else [⟨93, by decide⟩, ⟨81, by decide⟩, ⟨109, by decide⟩])))) else (if i.val < 100 then (if i.val < 97 then (if i.val < 96 then [⟨94, by decide⟩, ⟨82, by decide⟩, ⟨110, by decide⟩] else [⟨95, by decide⟩, ⟨83, by decide⟩, ⟨111, by decide⟩]) else (if i.val < 98 then [⟨96, by decide⟩, ⟨84, by decide⟩, ⟨112, by decide⟩] else (if i.val < 99 then [⟨97, by decide⟩, ⟨85, by decide⟩, ⟨113, by decide⟩] else [⟨98, by decide⟩, ⟨86, by decide⟩, ⟨114, by decide⟩]))) else (if i.val < 103 then (if i.val < 101 then [⟨99, by decide⟩, ⟨87, by decide⟩, ⟨115, by decide⟩] else (if i.val < 102 then [⟨100, by decide⟩, ⟨88, by decide⟩, ⟨116, by decide⟩] else [⟨101, by decide⟩, ⟨89, by decide⟩, ⟨117, by decide⟩])) else (if i.val < 104 then [⟨102, by decide⟩, ⟨90, by decide⟩, ⟨118, by decide⟩] else (if i.val < 105 then [⟨103, by decide⟩, ⟨119, by decide⟩] else [⟨91, by decide⟩, ⟨121, by decide⟩]))))) else (if i.val < 117 then (if i.val < 111 then (if i.val < 108 then (if i.val < 107 then [⟨105, by decide⟩, ⟨92, by decide⟩, ⟨122, by decide⟩] else [⟨106, by decide⟩, ⟨93, by decide⟩, ⟨123, by decide⟩]) else (if i.val < 109 then [⟨107, by decide⟩, ⟨94, by decide⟩, ⟨124, by decide⟩] else (if i.val < 110 then [⟨108, by decide⟩, ⟨95, by decide⟩, ⟨125, by decide⟩] else [⟨109, by decide⟩, ⟨96, by decide⟩, ⟨126, by decide⟩]))) else (if i.val < 114 then (if i.val < 112 then [⟨110, by decide⟩, ⟨97, by decide⟩, ⟨127, by decide⟩] else (if i.val < 113 then [⟨111, by decide⟩, ⟨98, by decide⟩, ⟨128, by decide⟩] else [⟨112, by decide⟩, ⟨99, by decide⟩, ⟨129, by decide⟩])) else (if i.val < 115 then [⟨113, by decide⟩, ⟨100, by decide⟩, ⟨130, by decide⟩] else (if i.val < 116 then [⟨114, by decide⟩, ⟨101, by decide⟩, ⟨131, by decide⟩] else [⟨115, by decide⟩, ⟨102, by decide⟩, ⟨132, by decide⟩])))) else (if i.val < 122 then (if i.val < 119 then (if i.val < 118 then [⟨116, by decide⟩, ⟨103, by decide⟩, ⟨133, by decide⟩] else [⟨117, by decide⟩, ⟨104, by decide⟩, ⟨134, by decide⟩]) else (if i.val < 120 then [⟨118, by decide⟩, ⟨135, by decide⟩] else (if i.val < 121 then [⟨105, by decide⟩, ⟨137, by decide⟩] else [⟨120, by decide⟩, ⟨106, by decide⟩, ⟨138, by decide⟩]))) else (if i.val < 125 then (if i.val < 123 then [⟨121, by decide⟩, ⟨107, by decide⟩, ⟨139, by decide⟩] else (if i.val < 124 then [⟨122, by decide⟩, ⟨108, by decide⟩, ⟨140, by decide⟩] else [⟨123, by decide⟩, ⟨109, by decide⟩, ⟨141, by decide⟩])) else (if i.val < 126 then [⟨124, by decide⟩, ⟨110, by decide⟩, ⟨142, by decide⟩] else (if i.val < 127 then [⟨125, by decide⟩, ⟨111, by decide⟩, ⟨143, by decide⟩] else [⟨126, by decide⟩, ⟨112, by decide⟩, ⟨144, by decide⟩])))))) else (if i.val < 149 then (if i.val < 138 then (if i.val < 133 then (if i.val < 130 then (if i.val < 129 then [⟨127, by decide⟩, ⟨113, by decide⟩, ⟨145, by decide⟩] else [⟨128, by decide⟩, ⟨114, by decide⟩, ⟨146, by decide⟩]) else (if i.val < 131 then [⟨129, by decide⟩, ⟨115, by decide⟩, ⟨147, by decide⟩] else (if i.val < 132 then [⟨130, by decide⟩, ⟨116, by decide⟩, ⟨148, by decide⟩] else [⟨131, by decide⟩, ⟨117, by decide⟩, ⟨149, by decide⟩]))) else (if i.val < 135 then (if i.val < 134 then [⟨132, by decide⟩, ⟨118, by decide⟩, ⟨150, by decide⟩] else [⟨133, by decide⟩, ⟨119, by decide⟩, ⟨151, by decide⟩]) else (if i.val < 136 then [⟨134, by decide⟩, ⟨152, by decide⟩] else (if i.val < 137 then [⟨120, by decide⟩, ⟨154, by decide⟩] else [⟨136, by decide⟩, ⟨121, by decide⟩, ⟨155, by decide⟩])))) else (if i.val < 143 then (if i.val < 140 then (if i.val < 139 then [⟨137, by decide⟩, ⟨122, by decide⟩, ⟨156, by decide⟩] else [⟨138, by decide⟩, ⟨123, by decide⟩, ⟨157, by decide⟩]) else (if i.val < 141 then [⟨139, by decide⟩, ⟨124, by decide⟩, ⟨158, by decide⟩] else (if i.val < 142 then [⟨140, by decide⟩, ⟨125, by decide⟩, ⟨159, by decide⟩] else [⟨141, by decide⟩, ⟨126, by decide⟩, ⟨160, by decide⟩]))) else (if i.val < 146 then (if i.val < 144 then [⟨142, by decide⟩, ⟨127, by decide⟩, ⟨161, by decide⟩] else (if i.val < 145 then [⟨143, by decide⟩, ⟨128, by decide⟩, ⟨162, by decide⟩] else [⟨144, by decide⟩, ⟨129, by decide⟩, ⟨163, by decide⟩])) else (if i.val < 147 then [⟨145, by decide⟩, ⟨130, by decide⟩, ⟨164, by decide⟩] else (if i.val < 148 then [⟨146, by decide⟩, ⟨131, by decide⟩, ⟨165, by decide⟩] else [⟨147, by decide⟩, ⟨132, by decide⟩, ⟨166, by decide⟩]))))) else (if i.val < 160 then (if i.val < 154 then (if i.val < 151 then (if i.val < 150 then [⟨148, by decide⟩, ⟨133, by decide⟩, ⟨167, by decide⟩] else [⟨149, by decide⟩, ⟨134, by decide⟩, ⟨168, by decide⟩]) else (if i.val < 152 then [⟨150, by decide⟩, ⟨135, by decide⟩, ⟨169, by decide⟩] else (if i.val < 153 then [⟨151, by decide⟩, ⟨170, by decide⟩] else [⟨136, by decide⟩]))) else (if i.val < 157 then (if i.val < 155 then [⟨153, by decide⟩, ⟨137, by decide⟩] else (if i.val < 156 then [⟨154, by decide⟩, ⟨138, by decide⟩] else [⟨155, by decide⟩, ⟨139, by decide⟩])) else (if i.val < 158 then [⟨156, by decide⟩, ⟨140, by decide⟩] else (if i.val < 159 then [⟨157, by decide⟩, ⟨141, by decide⟩] else [⟨158, by decide⟩, ⟨142, by decide⟩])))) else (if i.val < 165 then (if i.val < 162 then (if i.val < 161 then [⟨159, by decide⟩, ⟨143, by decide⟩] else [⟨160, by decide⟩, ⟨144, by decide⟩]) else (if i.val < 163 then [⟨161, by decide⟩, ⟨145, by decide⟩] else (if i.val < 164 then [⟨162, by decide⟩, ⟨146, by decide⟩] else [⟨163, by decide⟩, ⟨147, by decide⟩]))) else (if i.val < 168 then (if i.val < 166 then [⟨164, by decide⟩, ⟨148, by decide⟩] else (if i.val < 167 then [⟨165, by decide⟩, ⟨149, by decide⟩] else [⟨166, by decide⟩, ⟨150, by decide⟩])) else (if i.val < 169 then [⟨167, by decide⟩, ⟨151, by decide⟩] else (if i.val < 170 then [⟨168, by decide⟩, ⟨152, by decide⟩] else [⟨169, by decide⟩]))))))))
private def rho (i : Fin 171) : Fin 171 :=
  (if i.val < 85 then (if i.val < 42 then (if i.val < 21 then (if i.val < 10 then (if i.val < 5 then (if i.val < 2 then (if i.val < 1 then ⟨153, by decide⟩ else ⟨154, by decide⟩) else (if i.val < 3 then ⟨136, by decide⟩ else (if i.val < 4 then ⟨155, by decide⟩ else ⟨137, by decide⟩))) else (if i.val < 7 then (if i.val < 6 then ⟨120, by decide⟩ else ⟨156, by decide⟩) else (if i.val < 8 then ⟨138, by decide⟩ else (if i.val < 9 then ⟨121, by decide⟩ else ⟨105, by decide⟩)))) else (if i.val < 15 then (if i.val < 12 then (if i.val < 11 then ⟨157, by decide⟩ else ⟨139, by decide⟩) else (if i.val < 13 then ⟨122, by decide⟩ else (if i.val < 14 then ⟨106, by decide⟩ else ⟨91, by decide⟩))) else (if i.val < 18 then (if i.val < 16 then ⟨158, by decide⟩ else (if i.val < 17 then ⟨140, by decide⟩ else ⟨123, by decide⟩)) else (if i.val < 19 then ⟨107, by decide⟩ else (if i.val < 20 then ⟨92, by decide⟩ else ⟨78, by decide⟩))))) else (if i.val < 31 then (if i.val < 26 then (if i.val < 23 then (if i.val < 22 then ⟨159, by decide⟩ else ⟨141, by decide⟩) else (if i.val < 24 then ⟨124, by decide⟩ else (if i.val < 25 then ⟨108, by decide⟩ else ⟨93, by decide⟩))) else (if i.val < 28 then (if i.val < 27 then ⟨79, by decide⟩ else ⟨66, by decide⟩) else (if i.val < 29 then ⟨160, by decide⟩ else (if i.val < 30 then ⟨142, by decide⟩ else ⟨125, by decide⟩)))) else (if i.val < 36 then (if i.val < 33 then (if i.val < 32 then ⟨109, by decide⟩ else ⟨94, by decide⟩) else (if i.val < 34 then ⟨80, by decide⟩ else (if i.val < 35 then ⟨67, by decide⟩ else ⟨55, by decide⟩))) else (if i.val < 39 then (if i.val < 37 then ⟨161, by decide⟩ else (if i.val < 38 then ⟨143, by decide⟩ else ⟨126, by decide⟩)) else (if i.val < 40 then ⟨110, by decide⟩ else (if i.val < 41 then ⟨95, by decide⟩ else ⟨81, by decide⟩)))))) else (if i.val < 63 then (if i.val < 52 then (if i.val < 47 then (if i.val < 44 then (if i.val < 43 then ⟨68, by decide⟩ else ⟨56, by decide⟩) else (if i.val < 45 then ⟨45, by decide⟩ else (if i.val < 46 then ⟨162, by decide⟩ else ⟨144, by decide⟩))) else (if i.val < 49 then (if i.val < 48 then ⟨127, by decide⟩ else ⟨111, by decide⟩) else (if i.val < 50 then ⟨96, by decide⟩ else (if i.val < 51 then ⟨82, by decide⟩ else ⟨69, by decide⟩)))) else (if i.val < 57 then (if i.val < 54 then (if i.val < 53 then ⟨57, by decide⟩ else ⟨46, by decide⟩) else (if i.val < 55 then ⟨36, by decide⟩ else (if i.val < 56 then ⟨163, by decide⟩ else ⟨145, by decide⟩))) else (if i.val < 60 then (if i.val < 58 then ⟨128, by decide⟩ else (if i.val < 59 then ⟨112, by decide⟩ else ⟨97, by decide⟩)) else (if i.val < 61 then ⟨83, by decide⟩ else (if i.val < 62 then ⟨70, by decide⟩ else ⟨58, by decide⟩))))) else (if i.val < 74 then (if i.val < 68 then (if i.val < 65 then (if i.val < 64 then ⟨47, by decide⟩ else ⟨37, by decide⟩) else (if i.val < 66 then ⟨28, by decide⟩ else (if i.val < 67 then ⟨164, by decide⟩ else ⟨146, by decide⟩))) else (if i.val < 71 then (if i.val < 69 then ⟨129, by decide⟩ else (if i.val < 70 then ⟨113, by decide⟩ else ⟨98, by decide⟩)) else (if i.val < 72 then ⟨84, by decide⟩ else (if i.val < 73 then ⟨71, by decide⟩ else ⟨59, by decide⟩)))) else (if i.val < 79 then (if i.val < 76 then (if i.val < 75 then ⟨48, by decide⟩ else ⟨38, by decide⟩) else (if i.val < 77 then ⟨29, by decide⟩ else (if i.val < 78 then ⟨21, by decide⟩ else ⟨165, by decide⟩))) else (if i.val < 82 then (if i.val < 80 then ⟨147, by decide⟩ else (if i.val < 81 then ⟨130, by decide⟩ else ⟨114, by decide⟩)) else (if i.val < 83 then ⟨99, by decide⟩ else (if i.val < 84 then ⟨85, by decide⟩ else ⟨72, by decide⟩))))))) else (if i.val < 128 then (if i.val < 106 then (if i.val < 95 then (if i.val < 90 then (if i.val < 87 then (if i.val < 86 then ⟨60, by decide⟩ else ⟨49, by decide⟩) else (if i.val < 88 then ⟨39, by decide⟩ else (if i.val < 89 then ⟨30, by decide⟩ else ⟨22, by decide⟩))) else (if i.val < 92 then (if i.val < 91 then ⟨15, by decide⟩ else ⟨166, by decide⟩) else (if i.val < 93 then ⟨148, by decide⟩ else (if i.val < 94 then ⟨131, by decide⟩ else ⟨115, by decide⟩)))) else (if i.val < 100 then (if i.val < 97 then (if i.val < 96 then ⟨100, by decide⟩ else ⟨86, by decide⟩) else (if i.val < 98 then ⟨73, by decide⟩ else (if i.val < 99 then ⟨61, by decide⟩ else ⟨50, by decide⟩))) else (if i.val < 103 then (if i.val < 101 then ⟨40, by decide⟩ else (if i.val < 102 then ⟨31, by decide⟩ else ⟨23, by decide⟩)) else (if i.val < 104 then ⟨16, by decide⟩ else (if i.val < 105 then ⟨10, by decide⟩ else ⟨167, by decide⟩))))) else (if i.val < 117 then (if i.val < 111 then (if i.val < 108 then (if i.val < 107 then ⟨149, by decide⟩ else ⟨132, by decide⟩) else (if i.val < 109 then ⟨116, by decide⟩ else (if i.val < 110 then ⟨101, by decide⟩ else ⟨87, by decide⟩))) else (if i.val < 114 then (if i.val < 112 then ⟨74, by decide⟩ else (if i.val < 113 then ⟨62, by decide⟩ else ⟨51, by decide⟩)) else (if i.val < 115 then ⟨41, by decide⟩ else (if i.val < 116 then ⟨32, by decide⟩ else ⟨24, by decide⟩)))) else (if i.val < 122 then (if i.val < 119 then (if i.val < 118 then ⟨17, by decide⟩ else ⟨11, by decide⟩) else (if i.val < 120 then ⟨6, by decide⟩ else (if i.val < 121 then ⟨168, by decide⟩ else ⟨150, by decide⟩))) else (if i.val < 125 then (if i.val < 123 then ⟨133, by decide⟩ else (if i.val < 124 then ⟨117, by decide⟩ else ⟨102, by decide⟩)) else (if i.val < 126 then ⟨88, by decide⟩ else (if i.val < 127 then ⟨75, by decide⟩ else ⟨63, by decide⟩)))))) else (if i.val < 149 then (if i.val < 138 then (if i.val < 133 then (if i.val < 130 then (if i.val < 129 then ⟨52, by decide⟩ else ⟨42, by decide⟩) else (if i.val < 131 then ⟨33, by decide⟩ else (if i.val < 132 then ⟨25, by decide⟩ else ⟨18, by decide⟩))) else (if i.val < 135 then (if i.val < 134 then ⟨12, by decide⟩ else ⟨7, by decide⟩) else (if i.val < 136 then ⟨3, by decide⟩ else (if i.val < 137 then ⟨169, by decide⟩ else ⟨151, by decide⟩)))) else (if i.val < 143 then (if i.val < 140 then (if i.val < 139 then ⟨134, by decide⟩ else ⟨118, by decide⟩) else (if i.val < 141 then ⟨103, by decide⟩ else (if i.val < 142 then ⟨89, by decide⟩ else ⟨76, by decide⟩))) else (if i.val < 146 then (if i.val < 144 then ⟨64, by decide⟩ else (if i.val < 145 then ⟨53, by decide⟩ else ⟨43, by decide⟩)) else (if i.val < 147 then ⟨34, by decide⟩ else (if i.val < 148 then ⟨26, by decide⟩ else ⟨19, by decide⟩))))) else (if i.val < 160 then (if i.val < 154 then (if i.val < 151 then (if i.val < 150 then ⟨13, by decide⟩ else ⟨8, by decide⟩) else (if i.val < 152 then ⟨4, by decide⟩ else (if i.val < 153 then ⟨1, by decide⟩ else ⟨170, by decide⟩))) else (if i.val < 157 then (if i.val < 155 then ⟨152, by decide⟩ else (if i.val < 156 then ⟨135, by decide⟩ else ⟨119, by decide⟩)) else (if i.val < 158 then ⟨104, by decide⟩ else (if i.val < 159 then ⟨90, by decide⟩ else ⟨77, by decide⟩)))) else (if i.val < 165 then (if i.val < 162 then (if i.val < 161 then ⟨65, by decide⟩ else ⟨54, by decide⟩) else (if i.val < 163 then ⟨44, by decide⟩ else (if i.val < 164 then ⟨35, by decide⟩ else ⟨27, by decide⟩))) else (if i.val < 168 then (if i.val < 166 then ⟨20, by decide⟩ else (if i.val < 167 then ⟨14, by decide⟩ else ⟨9, by decide⟩)) else (if i.val < 169 then ⟨5, by decide⟩ else (if i.val < 170 then ⟨2, by decide⟩ else ⟨0, by decide⟩))))))))
private def tau (i : Fin 171) : Fin 171 :=
  (if i.val < 85 then (if i.val < 42 then (if i.val < 21 then (if i.val < 10 then (if i.val < 5 then (if i.val < 2 then (if i.val < 1 then ⟨0, by decide⟩ else ⟨2, by decide⟩) else (if i.val < 3 then ⟨1, by decide⟩ else (if i.val < 4 then ⟨5, by decide⟩ else ⟨4, by decide⟩))) else (if i.val < 7 then (if i.val < 6 then ⟨3, by decide⟩ else ⟨9, by decide⟩) else (if i.val < 8 then ⟨8, by decide⟩ else (if i.val < 9 then ⟨7, by decide⟩ else ⟨6, by decide⟩)))) else (if i.val < 15 then (if i.val < 12 then (if i.val < 11 then ⟨14, by decide⟩ else ⟨13, by decide⟩) else (if i.val < 13 then ⟨12, by decide⟩ else (if i.val < 14 then ⟨11, by decide⟩ else ⟨10, by decide⟩))) else (if i.val < 18 then (if i.val < 16 then ⟨20, by decide⟩ else (if i.val < 17 then ⟨19, by decide⟩ else ⟨18, by decide⟩)) else (if i.val < 19 then ⟨17, by decide⟩ else (if i.val < 20 then ⟨16, by decide⟩ else ⟨15, by decide⟩))))) else (if i.val < 31 then (if i.val < 26 then (if i.val < 23 then (if i.val < 22 then ⟨27, by decide⟩ else ⟨26, by decide⟩) else (if i.val < 24 then ⟨25, by decide⟩ else (if i.val < 25 then ⟨24, by decide⟩ else ⟨23, by decide⟩))) else (if i.val < 28 then (if i.val < 27 then ⟨22, by decide⟩ else ⟨21, by decide⟩) else (if i.val < 29 then ⟨35, by decide⟩ else (if i.val < 30 then ⟨34, by decide⟩ else ⟨33, by decide⟩)))) else (if i.val < 36 then (if i.val < 33 then (if i.val < 32 then ⟨32, by decide⟩ else ⟨31, by decide⟩) else (if i.val < 34 then ⟨30, by decide⟩ else (if i.val < 35 then ⟨29, by decide⟩ else ⟨28, by decide⟩))) else (if i.val < 39 then (if i.val < 37 then ⟨44, by decide⟩ else (if i.val < 38 then ⟨43, by decide⟩ else ⟨42, by decide⟩)) else (if i.val < 40 then ⟨41, by decide⟩ else (if i.val < 41 then ⟨40, by decide⟩ else ⟨39, by decide⟩)))))) else (if i.val < 63 then (if i.val < 52 then (if i.val < 47 then (if i.val < 44 then (if i.val < 43 then ⟨38, by decide⟩ else ⟨37, by decide⟩) else (if i.val < 45 then ⟨36, by decide⟩ else (if i.val < 46 then ⟨54, by decide⟩ else ⟨53, by decide⟩))) else (if i.val < 49 then (if i.val < 48 then ⟨52, by decide⟩ else ⟨51, by decide⟩) else (if i.val < 50 then ⟨50, by decide⟩ else (if i.val < 51 then ⟨49, by decide⟩ else ⟨48, by decide⟩)))) else (if i.val < 57 then (if i.val < 54 then (if i.val < 53 then ⟨47, by decide⟩ else ⟨46, by decide⟩) else (if i.val < 55 then ⟨45, by decide⟩ else (if i.val < 56 then ⟨65, by decide⟩ else ⟨64, by decide⟩))) else (if i.val < 60 then (if i.val < 58 then ⟨63, by decide⟩ else (if i.val < 59 then ⟨62, by decide⟩ else ⟨61, by decide⟩)) else (if i.val < 61 then ⟨60, by decide⟩ else (if i.val < 62 then ⟨59, by decide⟩ else ⟨58, by decide⟩))))) else (if i.val < 74 then (if i.val < 68 then (if i.val < 65 then (if i.val < 64 then ⟨57, by decide⟩ else ⟨56, by decide⟩) else (if i.val < 66 then ⟨55, by decide⟩ else (if i.val < 67 then ⟨77, by decide⟩ else ⟨76, by decide⟩))) else (if i.val < 71 then (if i.val < 69 then ⟨75, by decide⟩ else (if i.val < 70 then ⟨74, by decide⟩ else ⟨73, by decide⟩)) else (if i.val < 72 then ⟨72, by decide⟩ else (if i.val < 73 then ⟨71, by decide⟩ else ⟨70, by decide⟩)))) else (if i.val < 79 then (if i.val < 76 then (if i.val < 75 then ⟨69, by decide⟩ else ⟨68, by decide⟩) else (if i.val < 77 then ⟨67, by decide⟩ else (if i.val < 78 then ⟨66, by decide⟩ else ⟨90, by decide⟩))) else (if i.val < 82 then (if i.val < 80 then ⟨89, by decide⟩ else (if i.val < 81 then ⟨88, by decide⟩ else ⟨87, by decide⟩)) else (if i.val < 83 then ⟨86, by decide⟩ else (if i.val < 84 then ⟨85, by decide⟩ else ⟨84, by decide⟩))))))) else (if i.val < 128 then (if i.val < 106 then (if i.val < 95 then (if i.val < 90 then (if i.val < 87 then (if i.val < 86 then ⟨83, by decide⟩ else ⟨82, by decide⟩) else (if i.val < 88 then ⟨81, by decide⟩ else (if i.val < 89 then ⟨80, by decide⟩ else ⟨79, by decide⟩))) else (if i.val < 92 then (if i.val < 91 then ⟨78, by decide⟩ else ⟨104, by decide⟩) else (if i.val < 93 then ⟨103, by decide⟩ else (if i.val < 94 then ⟨102, by decide⟩ else ⟨101, by decide⟩)))) else (if i.val < 100 then (if i.val < 97 then (if i.val < 96 then ⟨100, by decide⟩ else ⟨99, by decide⟩) else (if i.val < 98 then ⟨98, by decide⟩ else (if i.val < 99 then ⟨97, by decide⟩ else ⟨96, by decide⟩))) else (if i.val < 103 then (if i.val < 101 then ⟨95, by decide⟩ else (if i.val < 102 then ⟨94, by decide⟩ else ⟨93, by decide⟩)) else (if i.val < 104 then ⟨92, by decide⟩ else (if i.val < 105 then ⟨91, by decide⟩ else ⟨119, by decide⟩))))) else (if i.val < 117 then (if i.val < 111 then (if i.val < 108 then (if i.val < 107 then ⟨118, by decide⟩ else ⟨117, by decide⟩) else (if i.val < 109 then ⟨116, by decide⟩ else (if i.val < 110 then ⟨115, by decide⟩ else ⟨114, by decide⟩))) else (if i.val < 114 then (if i.val < 112 then ⟨113, by decide⟩ else (if i.val < 113 then ⟨112, by decide⟩ else ⟨111, by decide⟩)) else (if i.val < 115 then ⟨110, by decide⟩ else (if i.val < 116 then ⟨109, by decide⟩ else ⟨108, by decide⟩)))) else (if i.val < 122 then (if i.val < 119 then (if i.val < 118 then ⟨107, by decide⟩ else ⟨106, by decide⟩) else (if i.val < 120 then ⟨105, by decide⟩ else (if i.val < 121 then ⟨135, by decide⟩ else ⟨134, by decide⟩))) else (if i.val < 125 then (if i.val < 123 then ⟨133, by decide⟩ else (if i.val < 124 then ⟨132, by decide⟩ else ⟨131, by decide⟩)) else (if i.val < 126 then ⟨130, by decide⟩ else (if i.val < 127 then ⟨129, by decide⟩ else ⟨128, by decide⟩)))))) else (if i.val < 149 then (if i.val < 138 then (if i.val < 133 then (if i.val < 130 then (if i.val < 129 then ⟨127, by decide⟩ else ⟨126, by decide⟩) else (if i.val < 131 then ⟨125, by decide⟩ else (if i.val < 132 then ⟨124, by decide⟩ else ⟨123, by decide⟩))) else (if i.val < 135 then (if i.val < 134 then ⟨122, by decide⟩ else ⟨121, by decide⟩) else (if i.val < 136 then ⟨120, by decide⟩ else (if i.val < 137 then ⟨152, by decide⟩ else ⟨151, by decide⟩)))) else (if i.val < 143 then (if i.val < 140 then (if i.val < 139 then ⟨150, by decide⟩ else ⟨149, by decide⟩) else (if i.val < 141 then ⟨148, by decide⟩ else (if i.val < 142 then ⟨147, by decide⟩ else ⟨146, by decide⟩))) else (if i.val < 146 then (if i.val < 144 then ⟨145, by decide⟩ else (if i.val < 145 then ⟨144, by decide⟩ else ⟨143, by decide⟩)) else (if i.val < 147 then ⟨142, by decide⟩ else (if i.val < 148 then ⟨141, by decide⟩ else ⟨140, by decide⟩))))) else (if i.val < 160 then (if i.val < 154 then (if i.val < 151 then (if i.val < 150 then ⟨139, by decide⟩ else ⟨138, by decide⟩) else (if i.val < 152 then ⟨137, by decide⟩ else (if i.val < 153 then ⟨136, by decide⟩ else ⟨170, by decide⟩))) else (if i.val < 157 then (if i.val < 155 then ⟨169, by decide⟩ else (if i.val < 156 then ⟨168, by decide⟩ else ⟨167, by decide⟩)) else (if i.val < 158 then ⟨166, by decide⟩ else (if i.val < 159 then ⟨165, by decide⟩ else ⟨164, by decide⟩)))) else (if i.val < 165 then (if i.val < 162 then (if i.val < 161 then ⟨163, by decide⟩ else ⟨162, by decide⟩) else (if i.val < 163 then ⟨161, by decide⟩ else (if i.val < 164 then ⟨160, by decide⟩ else ⟨159, by decide⟩))) else (if i.val < 168 then (if i.val < 166 then ⟨158, by decide⟩ else (if i.val < 167 then ⟨157, by decide⟩ else ⟨156, by decide⟩)) else (if i.val < 169 then ⟨155, by decide⟩ else (if i.val < 170 then ⟨154, by decide⟩ else ⟨153, by decide⟩))))))))

private def rowFast (i : Fin 171) : ℕ :=
  (if i.val < 85 then (if i.val < 42 then (if i.val < 21 then (if i.val < 10 then (if i.val < 5 then (if i.val < 2 then (if i.val < 1 then 0 else 1) else (if i.val < 3 then 1 else (if i.val < 4 then 2 else 2))) else (if i.val < 7 then (if i.val < 6 then 2 else 3) else (if i.val < 8 then 3 else (if i.val < 9 then 3 else 3)))) else (if i.val < 15 then (if i.val < 12 then (if i.val < 11 then 4 else 4) else (if i.val < 13 then 4 else (if i.val < 14 then 4 else 4))) else (if i.val < 18 then (if i.val < 16 then 5 else (if i.val < 17 then 5 else 5)) else (if i.val < 19 then 5 else (if i.val < 20 then 5 else 5))))) else (if i.val < 31 then (if i.val < 26 then (if i.val < 23 then (if i.val < 22 then 6 else 6) else (if i.val < 24 then 6 else (if i.val < 25 then 6 else 6))) else (if i.val < 28 then (if i.val < 27 then 6 else 6) else (if i.val < 29 then 7 else (if i.val < 30 then 7 else 7)))) else (if i.val < 36 then (if i.val < 33 then (if i.val < 32 then 7 else 7) else (if i.val < 34 then 7 else (if i.val < 35 then 7 else 7))) else (if i.val < 39 then (if i.val < 37 then 8 else (if i.val < 38 then 8 else 8)) else (if i.val < 40 then 8 else (if i.val < 41 then 8 else 8)))))) else (if i.val < 63 then (if i.val < 52 then (if i.val < 47 then (if i.val < 44 then (if i.val < 43 then 8 else 8) else (if i.val < 45 then 8 else (if i.val < 46 then 9 else 9))) else (if i.val < 49 then (if i.val < 48 then 9 else 9) else (if i.val < 50 then 9 else (if i.val < 51 then 9 else 9)))) else (if i.val < 57 then (if i.val < 54 then (if i.val < 53 then 9 else 9) else (if i.val < 55 then 9 else (if i.val < 56 then 10 else 10))) else (if i.val < 60 then (if i.val < 58 then 10 else (if i.val < 59 then 10 else 10)) else (if i.val < 61 then 10 else (if i.val < 62 then 10 else 10))))) else (if i.val < 74 then (if i.val < 68 then (if i.val < 65 then (if i.val < 64 then 10 else 10) else (if i.val < 66 then 10 else (if i.val < 67 then 11 else 11))) else (if i.val < 71 then (if i.val < 69 then 11 else (if i.val < 70 then 11 else 11)) else (if i.val < 72 then 11 else (if i.val < 73 then 11 else 11)))) else (if i.val < 79 then (if i.val < 76 then (if i.val < 75 then 11 else 11) else (if i.val < 77 then 11 else (if i.val < 78 then 11 else 12))) else (if i.val < 82 then (if i.val < 80 then 12 else (if i.val < 81 then 12 else 12)) else (if i.val < 83 then 12 else (if i.val < 84 then 12 else 12))))))) else (if i.val < 128 then (if i.val < 106 then (if i.val < 95 then (if i.val < 90 then (if i.val < 87 then (if i.val < 86 then 12 else 12) else (if i.val < 88 then 12 else (if i.val < 89 then 12 else 12))) else (if i.val < 92 then (if i.val < 91 then 12 else 13) else (if i.val < 93 then 13 else (if i.val < 94 then 13 else 13)))) else (if i.val < 100 then (if i.val < 97 then (if i.val < 96 then 13 else 13) else (if i.val < 98 then 13 else (if i.val < 99 then 13 else 13))) else (if i.val < 103 then (if i.val < 101 then 13 else (if i.val < 102 then 13 else 13)) else (if i.val < 104 then 13 else (if i.val < 105 then 13 else 14))))) else (if i.val < 117 then (if i.val < 111 then (if i.val < 108 then (if i.val < 107 then 14 else 14) else (if i.val < 109 then 14 else (if i.val < 110 then 14 else 14))) else (if i.val < 114 then (if i.val < 112 then 14 else (if i.val < 113 then 14 else 14)) else (if i.val < 115 then 14 else (if i.val < 116 then 14 else 14)))) else (if i.val < 122 then (if i.val < 119 then (if i.val < 118 then 14 else 14) else (if i.val < 120 then 14 else (if i.val < 121 then 15 else 15))) else (if i.val < 125 then (if i.val < 123 then 15 else (if i.val < 124 then 15 else 15)) else (if i.val < 126 then 15 else (if i.val < 127 then 15 else 15)))))) else (if i.val < 149 then (if i.val < 138 then (if i.val < 133 then (if i.val < 130 then (if i.val < 129 then 15 else 15) else (if i.val < 131 then 15 else (if i.val < 132 then 15 else 15))) else (if i.val < 135 then (if i.val < 134 then 15 else 15) else (if i.val < 136 then 15 else (if i.val < 137 then 16 else 16)))) else (if i.val < 143 then (if i.val < 140 then (if i.val < 139 then 16 else 16) else (if i.val < 141 then 16 else (if i.val < 142 then 16 else 16))) else (if i.val < 146 then (if i.val < 144 then 16 else (if i.val < 145 then 16 else 16)) else (if i.val < 147 then 16 else (if i.val < 148 then 16 else 16))))) else (if i.val < 160 then (if i.val < 154 then (if i.val < 151 then (if i.val < 150 then 16 else 16) else (if i.val < 152 then 16 else (if i.val < 153 then 16 else 17))) else (if i.val < 157 then (if i.val < 155 then 17 else (if i.val < 156 then 17 else 17)) else (if i.val < 158 then 17 else (if i.val < 159 then 17 else 17)))) else (if i.val < 165 then (if i.val < 162 then (if i.val < 161 then 17 else 17) else (if i.val < 163 then 17 else (if i.val < 164 then 17 else 17))) else (if i.val < 168 then (if i.val < 166 then 17 else (if i.val < 167 then 17 else 17)) else (if i.val < 169 then 17 else (if i.val < 170 then 17 else 17))))))))

private lemma rowFast_bounds : ∀ k : Fin 171,
    (2 * rowFast k + 1) ^ 2 ≤ 8 * k.val + 1 ∧ 8 * k.val + 1 < (2 * rowFast k + 3) ^ 2 ∧
    rowFast k * (rowFast k + 1) / 2 ≤ k.val ∧ k.val < (rowFast k + 1) * (rowFast k + 2) / 2 :=
  forall_fin171 _ (by decide)

private lemma row_eq_rowFast (i : Fin 171) : row i.val = rowFast i := by
  have ⟨h1, h2, _, _⟩ := rowFast_bounds i
  have hs1 : 2 * rowFast i + 1 ≤ Nat.sqrt (8 * i.val + 1) := Nat.le_sqrt.mpr (by nlinarith)
  have hs2 : Nat.sqrt (8 * i.val + 1) < 2 * rowFast i + 3 := Nat.sqrt_lt.mpr (by nlinarith)
  unfold row
  omega

private def adjFast (a b : Fin 171) : Bool :=
  let r := rowFast a
  let s := rowFast b
  let i := a.val - r * (r + 1) / 2
  let j := b.val - s * (s + 1) / 2
  ((r == s) && ((i + 1 == j) || (j + 1 == i))) ||
    ((r + 1 == s) && ((i == j) || (i + 1 == j))) ||
    ((s + 1 == r) && ((i == j) || (j + 1 == i)))

private lemma adjacent_eq_adjFast (a b : Fin 171) : adjacent a.val b.val = adjFast a b := by
  unfold adjacent col adjFast
  rw [row_eq_rowFast a, row_eq_rowFast b]

private lemma nbs_nodup : ∀ i : Fin 171, (nbs i).Nodup := forall_fin171 _ (by decide)

private lemma nbs_subset_adj_b : ∀ i : Fin 171, (nbs i).all (fun j => adjFast i j) = true :=
  forall_fin171 _ (by decide)

private lemma nbs_subset_adj (i : Fin 171) (j : Fin 171) (hj : j ∈ nbs i) : adjFast i j = true :=
  List.all_eq_true.mp (nbs_subset_adj_b i) j hj

private def checkCand (i : Fin 171) (v : ℕ) : Bool :=
  if h : v < 171 then !adjFast i ⟨v, h⟩ || decide (⟨v, h⟩ ∈ nbs i) else true

private lemma mem_nbs_of_checkCand (a b : Fin 171) (hchk : checkCand a b.val = true)
    (hadj : adjFast a b = true) : b ∈ nbs a := by
  unfold checkCand at hchk
  rw [dif_pos b.isLt] at hchk
  have h1 : (⟨b.val, b.isLt⟩ : Fin 171) = b := Fin.eta b _
  rw [h1, hadj] at hchk
  simpa using hchk

private lemma nbs_cand_cover : ∀ i : Fin 171,
    let r := rowFast i
    (checkCand i (i.val + 1) &&
     (decide (i.val = 0) || checkCand i (i.val - 1)) &&
     checkCand i (i.val + r + 1) &&
     checkCand i (i.val + r + 2) &&
     (decide (i.val < r) || checkCand i (i.val - r)) &&
     (decide (i.val < r + 1) || checkCand i (i.val - r - 1))) = true :=
  forall_fin171 _ (by decide)

private lemma adjFast_iff_mem_nbs (a b : Fin 171) : adjFast a b = decide (b ∈ nbs a) := by
  by_cases hm : b ∈ nbs a
  · rw [decide_eq_true hm, nbs_subset_adj a b hm]
  · rw [decide_eq_false hm]
    by_contra htrue
    have hadj : adjFast a b = true := by cases h : adjFast a b <;> simp_all
    have ha_bd := (rowFast_bounds a).2.2
    have hb_bd := (rowFast_bounds b).2.2
    set r := rowFast a
    set s := rowFast b
    set c := a.val - r * (r + 1) / 2
    set d := b.val - s * (s + 1) / 2
    have ha_eq : a.val = r * (r + 1) / 2 + c := by omega
    have hb_eq : b.val = s * (s + 1) / 2 + d := by omega
    have htri_succ : ∀ t : ℕ, (t + 1) * (t + 2) / 2 = t * (t + 1) / 2 + (t + 1) := by
      intro t
      have h1 : (t + 1) * (t + 2) = t * (t + 1) + 2 * (t + 1) := by ring
      have hev : 2 ∣ t * (t + 1) := (Nat.even_mul_succ_self t).two_dvd
      omega
    have hcases : (r = s ∧ (c + 1 = d ∨ d + 1 = c)) ∨
        (r + 1 = s ∧ (c = d ∨ c + 1 = d)) ∨
        (s + 1 = r ∧ (c = d ∨ d + 1 = c)) := by
      simpa [adjFast, r, s, c, d, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc] using hadj
    have hcov := nbs_cand_cover a
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcov
    apply hm
    rcases hcases with ⟨hrs, h1 | h2⟩ | ⟨hrs, h1 | h2⟩ | ⟨hrs, h1 | h2⟩
    · have hval : b.val = a.val + 1 := by rw [hb_eq, ha_eq, ← hrs]; omega
      exact mem_nbs_of_checkCand a b (hval ▸ hcov.1.1.1.1.1) hadj
    · have ha1 : a.val ≠ 0 := by omega
      have hval : b.val = a.val - 1 := by rw [hb_eq, ha_eq, ← hrs]; omega
      exact mem_nbs_of_checkCand a b (hval ▸ hcov.1.1.1.1.2.resolve_left ha1) hadj
    · have hs_tri := htri_succ r
      have hval : b.val = a.val + r + 1 := by rw [hb_eq, ha_eq, ← hrs, hs_tri]; omega
      exact mem_nbs_of_checkCand a b (hval ▸ hcov.1.1.1.2) hadj
    · have hs_tri := htri_succ r
      have hval : b.val = a.val + r + 2 := by rw [hb_eq, ha_eq, ← hrs, hs_tri]; omega
      exact mem_nbs_of_checkCand a b (hval ▸ hcov.1.1.2) hadj
    · have hr_tri := htri_succ s
      have ha_ge : ¬ a.val < r := by rw [ha_eq, ← hrs, hr_tri]; omega
      have hval : b.val = a.val - r := by rw [hb_eq, ha_eq, ← hrs, hr_tri]; omega
      exact mem_nbs_of_checkCand a b (hval ▸ hcov.1.2.resolve_left ha_ge) hadj
    · have hr_tri := htri_succ s
      have ha_ge : ¬ a.val < r + 1 := by rw [ha_eq, ← hrs, hr_tri]; omega
      have hval : b.val = a.val - r - 1 := by rw [hb_eq, ha_eq, ← hrs, hr_tri]; omega
      exact mem_nbs_of_checkCand a b (hval ▸ hcov.2.resolve_left ha_ge) hadj

private lemma adj_iff_mem_nbs (i j : Fin 171) : adjacent i.val j.val = decide (j ∈ nbs i) := by
  rw [adjacent_eq_adjFast, adjFast_iff_mem_nbs]

private lemma mem_nbs_symm_b : ∀ i : Fin 171, (nbs i).all (fun j => decide (i ∈ nbs j)) = true :=
  forall_fin171 _ (by decide)

private lemma mem_nbs_symm_fwd (i j : Fin 171) (hj : j ∈ nbs i) : i ∈ nbs j :=
  of_decide_eq_true (List.all_eq_true.mp (mem_nbs_symm_b i) j hj)

private lemma adj_symm (i j : Fin 171) : adjacent i.val j.val = adjacent j.val i.val := by
  rw [adj_iff_mem_nbs, adj_iff_mem_nbs]
  by_cases h : j ∈ nbs i
  · rw [decide_eq_true h, decide_eq_true (mem_nbs_symm_fwd i j h)]
  · rw [decide_eq_false h, decide_eq_false (fun h2 => h (mem_nbs_symm_fwd j i h2))]

private lemma rho_cube : ∀ i : Fin 171, rho (rho (rho i)) = i := forall_fin171 _ (by decide)
private lemma tau_sq : ∀ i : Fin 171, tau (tau i) = i := forall_fin171 _ (by decide)
private lemma tau_rho : ∀ i : Fin 171, tau (rho i) = rho (rho (tau i)) := forall_fin171 _ (by decide)
private lemma rho_tau : ∀ i : Fin 171, rho (tau i) = tau (rho (rho i)) := forall_fin171 _ (by decide)

private lemma mem_nbs_rho_b : ∀ i : Fin 171, (nbs i).all (fun j => decide (rho j ∈ nbs (rho i))) = true :=
  forall_fin171 _ (by decide)

private lemma mem_nbs_tau_b : ∀ i : Fin 171, (nbs i).all (fun j => decide (tau j ∈ nbs (tau i))) = true :=
  forall_fin171 _ (by decide)

private lemma mem_nbs_rho_fwd (i j : Fin 171) (hj : j ∈ nbs i) : rho j ∈ nbs (rho i) :=
  of_decide_eq_true (List.all_eq_true.mp (mem_nbs_rho_b i) j hj)

private lemma mem_nbs_tau_fwd (i j : Fin 171) (hj : j ∈ nbs i) : tau j ∈ nbs (tau i) :=
  of_decide_eq_true (List.all_eq_true.mp (mem_nbs_tau_b i) j hj)

private lemma adj_rho (i j : Fin 171) : adjacent (rho i).val (rho j).val = adjacent i.val j.val := by
  rw [adj_iff_mem_nbs, adj_iff_mem_nbs]
  by_cases h : j ∈ nbs i
  · rw [decide_eq_true h, decide_eq_true (mem_nbs_rho_fwd i j h)]
  · rw [decide_eq_false h, decide_eq_false]
    intro h1
    have h2 := mem_nbs_rho_fwd _ _ (mem_nbs_rho_fwd _ _ h1)
    rw [rho_cube, rho_cube] at h2
    exact h h2

private lemma adj_tau (i j : Fin 171) : adjacent (tau i).val (tau j).val = adjacent i.val j.val := by
  rw [adj_iff_mem_nbs, adj_iff_mem_nbs]
  by_cases h : j ∈ nbs i
  · rw [decide_eq_true h, decide_eq_true (mem_nbs_tau_fwd i j h)]
  · rw [decide_eq_false h, decide_eq_false]
    intro h1
    have h2 := mem_nbs_tau_fwd _ _ h1
    rw [tau_sq, tau_sq] at h2
    exact h h2

private def A : Matrix (Fin 171) (Fin 171) ℚ :=
  fun a b => if adjacent a.val b.val then 1 else 0

private lemma A_eq_adj17 : A = adj 17 := rfl

private lemma A_symm : A.transpose = A := by
  ext i j
  simp [A, adj_symm i j]

private def T : Module.End ℚ (Fin 171 → ℚ) := Matrix.toLin' A

private lemma T_apply_eq_sum (v : Fin 171 → ℚ) (i : Fin 171) :
    T v i = ((nbs i).map v).sum := by
  change ∑ j : Fin 171, (if adjacent i.val j.val then (1 : ℚ) else 0) * v j = ((nbs i).map v).sum
  have h1 : (∑ j : Fin 171, (if adjacent i.val j.val then (1 : ℚ) else 0) * v j) =
      ∑ j ∈ (nbs i).toFinset, v j := by
    rw [← Finset.sum_subset (Finset.subset_univ (nbs i).toFinset)]
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [List.mem_toFinset] at hj
      rw [adj_iff_mem_nbs i j, decide_eq_true hj, if_pos rfl, one_mul]
    · intro j _ hj
      rw [List.mem_toFinset] at hj
      rw [adj_iff_mem_nbs i j, decide_eq_false hj, if_neg (by decide), zero_mul]
  rw [h1, List.sum_toFinset v (nbs_nodup i)]

private lemma dot_T_symm (u v : Fin 171 → ℚ) :
    dotProduct (T u) v = dotProduct u (T v) := by
  change dotProduct (A.mulVec u) v = dotProduct u (A.mulVec v)
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, A_symm]

private def R_op : Module.End ℚ (Fin 171 → ℚ) where
  toFun v i := v (rho i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def S_op : Module.End ℚ (Fin 171 → ℚ) where
  toFun v i := v (tau i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma R_cube (v : Fin 171 → ℚ) : R_op (R_op (R_op v)) = v := by
  ext i; exact congrArg v (rho_cube i)

private lemma S_sq (v : Fin 171 → ℚ) : S_op (S_op v) = v := by
  ext i; exact congrArg v (tau_sq i)

private lemma R_S_comm (v : Fin 171 → ℚ) : R_op (S_op v) = S_op (R_op (R_op v)) := by
  ext i
  change v (tau (rho i)) = v (rho (rho (tau i)))
  exact congrArg v (tau_rho i)

private lemma S_R_comm (v : Fin 171 → ℚ) : S_op (R_op v) = R_op (R_op (S_op v)) := by
  ext i
  exact congrArg v (rho_tau i)

private def rhoEquiv : Equiv.Perm (Fin 171) where
  toFun := rho
  invFun i := rho (rho i)
  left_inv := rho_cube
  right_inv := rho_cube

private def tauEquiv : Equiv.Perm (Fin 171) where
  toFun := tau
  invFun := tau
  left_inv := tau_sq
  right_inv := tau_sq

private lemma T_R_comm : T * R_op = R_op * T := by
  refine LinearMap.ext fun v => funext fun i => ?_
  change ∑ j : Fin 171, A i j * v (rho j) = ∑ j : Fin 171, A (rho i) j * v j
  rw [← Equiv.sum_comp rhoEquiv (fun j => A (rho i) j * v j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [rhoEquiv, Equiv.coe_fn_mk, A, adj_rho]

private lemma T_S_comm : T * S_op = S_op * T := by
  refine LinearMap.ext fun v => funext fun i => ?_
  change ∑ j : Fin 171, A i j * v (tau j) = ∑ j : Fin 171, A (tau i) j * v j
  rw [← Equiv.sum_comp tauEquiv (fun j => A (tau i) j * v j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [tauEquiv, Equiv.coe_fn_mk, A, adj_tau]

private lemma aeval_T_comm_op (U : Module.End ℚ (Fin 171 → ℚ)) (hcomm : T * U = U * T)
    (p : Polynomial ℚ) (v : Fin 171 → ℚ) :
    aeval T p (U v) = U (aeval T p v) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, Module.End.mul_apply,
      LinearMap.smul_apply, Module.End.one_apply, map_smul]
    congr 1
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [pow_succ', Module.End.mul_apply]
      rw [ih]
      exact LinearMap.congr_fun hcomm ((T ^ n) v)

private lemma aeval_T_R_comm (p : Polynomial ℚ) (v : Fin 171 → ℚ) :
    aeval T p (R_op v) = R_op (aeval T p v) :=
  aeval_T_comm_op R_op T_R_comm p v

-- Curl operator D
private def D_apply (v : Fin 171 → ℚ) (i : Fin 171) : ℚ :=
  ((dPos i).map v).sum - ((dNeg i).map v).sum

private def D_op : Module.End ℚ (Fin 171 → ℚ) where
  toFun := D_apply
  map_add' u v := by
    ext i; simp only [Pi.add_apply, D_apply]
    have hsum : ∀ L : List (Fin 171), (L.map (u + v)).sum = (L.map u).sum + (L.map v).sum := by
      intro L; induction L with
      | nil => simp
      | cons a t ih => simp [ih]; ring
    rw [hsum, hsum]; ring
  map_smul' c v := by
    ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, D_apply]
    have hsum : ∀ L : List (Fin 171), (L.map (c • v)).sum = c * (L.map v).sum := by
      intro L; induction L with
      | nil => simp
      | cons a t ih => simp [ih]; ring
    rw [hsum, hsum]; ring

private def dMatInt (i j : Fin 171) : ℤ :=
  (if j ∈ dPos i then 1 else 0) - (if j ∈ dNeg i then 1 else 0)

private def aMatInt (i j : Fin 171) : ℤ :=
  if j ∈ nbs i then 1 else 0

private lemma dPos_nodup : ∀ i : Fin 171, (dPos i).Nodup := forall_fin171 _ (by decide)
private lemma dNeg_nodup : ∀ i : Fin 171, (dNeg i).Nodup := forall_fin171 _ (by decide)

private lemma D_apply_eq_matrix (v : Fin 171 → ℚ) (i : Fin 171) :
    D_op v i = ∑ j : Fin 171, (dMatInt i j : ℚ) * v j := by
  change ((dPos i).map v).sum - ((dNeg i).map v).sum = _
  have hsub : ∀ (L : List (Fin 171)), L.Nodup →
      (L.map v).sum = ∑ j : Fin 171, (if j ∈ L then (1 : ℚ) else 0) * v j := by
    intro L hnd
    rw [← List.sum_toFinset v hnd]
    symm
    rw [← Finset.sum_subset (Finset.subset_univ L.toFinset)]
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [List.mem_toFinset] at hj; simp [hj]
    · intro j _ hj
      rw [List.mem_toFinset] at hj; simp [hj]
  rw [hsub (dPos i) (dPos_nodup i), hsub (dNeg i) (dNeg_nodup i), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold dMatInt
  split_ifs <;> ring

private lemma dMat_comm_aMat_sparse_b : ∀ i : Fin 171,
    (((dPos i).flatMap nbs) ++ ((dNeg i).flatMap nbs) ++ ((nbs i).flatMap (fun j => dPos j ++ dNeg j))).all
      (fun k => decide (((dPos i).map (fun j => aMatInt j k)).sum - ((dNeg i).map (fun j => aMatInt j k)).sum =
        ((nbs i).map (fun j => dMatInt j k)).sum)) = true :=
  forall_fin171 _ (by decide)

private lemma dMat_comm_aMat_sparse (i k : Fin 171)
    (hk : k ∈ ((dPos i).flatMap nbs) ++ ((dNeg i).flatMap nbs) ++ ((nbs i).flatMap (fun j => dPos j ++ dNeg j))) :
    ((dPos i).map (fun j => aMatInt j k)).sum - ((dNeg i).map (fun j => aMatInt j k)).sum =
    ((nbs i).map (fun j => dMatInt j k)).sum :=
  of_decide_eq_true (List.all_eq_true.mp (dMat_comm_aMat_sparse_b i) k hk)

private lemma list_sum_zero {α : Type*} (L : List α) (f : α → ℤ) (h : ∀ x ∈ L, f x = 0) :
    (L.map f).sum = 0 := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, h a (by simp), zero_add]
    exact ih (fun x hx => h x (by simp [hx]))

private lemma dMat_comm_aMat (i k : Fin 171) :
    ((dPos i).map (fun j => aMatInt j k)).sum - ((dNeg i).map (fun j => aMatInt j k)).sum =
    ((nbs i).map (fun j => dMatInt j k)).sum := by
  by_cases hk : k ∈ ((dPos i).flatMap nbs) ++ ((dNeg i).flatMap nbs) ++ ((nbs i).flatMap (fun j => dPos j ++ dNeg j))
  · exact dMat_comm_aMat_sparse i k hk
  · simp only [List.mem_append, List.mem_flatMap, not_or, not_exists, not_and] at hk
    have h1 : ((dPos i).map (fun j => aMatInt j k)).sum = 0 :=
      list_sum_zero _ _ fun j hj => by simp [aMatInt, hk.1.1 j hj]
    have h2 : ((dNeg i).map (fun j => aMatInt j k)).sum = 0 :=
      list_sum_zero _ _ fun j hj => by simp [aMatInt, hk.1.2 j hj]
    have h3 : ((nbs i).map (fun j => dMatInt j k)).sum = 0 :=
      list_sum_zero _ _ fun j hj => by
        simp [dMatInt, (hk.2 j hj).1, (hk.2 j hj).2]
    rw [h1, h2, h3, sub_zero]

private lemma dPos_rho_b : ∀ i : Fin 171, (dPos i).all (fun j => decide (rho j ∈ dPos (rho i))) = true := forall_fin171 _ (by decide)
private lemma dNeg_rho_b : ∀ i : Fin 171, (dNeg i).all (fun j => decide (rho j ∈ dNeg (rho i))) = true := forall_fin171 _ (by decide)
private lemma dPos_tau_b : ∀ i : Fin 171, (dPos i).all (fun j => decide (tau j ∈ dNeg (tau i))) = true := forall_fin171 _ (by decide)
private lemma dNeg_tau_b : ∀ i : Fin 171, (dNeg i).all (fun j => decide (tau j ∈ dPos (tau i))) = true := forall_fin171 _ (by decide)

private lemma dPos_rho_fwd (i j : Fin 171) (hj : j ∈ dPos i) : rho j ∈ dPos (rho i) :=
  of_decide_eq_true (List.all_eq_true.mp (dPos_rho_b i) j hj)
private lemma dNeg_rho_fwd (i j : Fin 171) (hj : j ∈ dNeg i) : rho j ∈ dNeg (rho i) :=
  of_decide_eq_true (List.all_eq_true.mp (dNeg_rho_b i) j hj)
private lemma dPos_tau_fwd (i j : Fin 171) (hj : j ∈ dPos i) : tau j ∈ dNeg (tau i) :=
  of_decide_eq_true (List.all_eq_true.mp (dPos_tau_b i) j hj)
private lemma dNeg_tau_fwd (i j : Fin 171) (hj : j ∈ dNeg i) : tau j ∈ dPos (tau i) :=
  of_decide_eq_true (List.all_eq_true.mp (dNeg_tau_b i) j hj)

private lemma dMat_rho (i j : Fin 171) : dMatInt (rho i) (rho j) = dMatInt i j := by
  have hp : rho j ∈ dPos (rho i) ↔ j ∈ dPos i := ⟨fun h => by have := dPos_rho_fwd _ _ (dPos_rho_fwd _ _ h); rwa [rho_cube, rho_cube] at this, dPos_rho_fwd i j⟩
  have hn : rho j ∈ dNeg (rho i) ↔ j ∈ dNeg i := ⟨fun h => by have := dNeg_rho_fwd _ _ (dNeg_rho_fwd _ _ h); rwa [rho_cube, rho_cube] at this, dNeg_rho_fwd i j⟩
  simp [dMatInt, hp, hn]

private lemma dMat_tau (i j : Fin 171) : dMatInt (tau i) (tau j) = -dMatInt i j := by
  have hp : tau j ∈ dPos (tau i) ↔ j ∈ dNeg i := ⟨fun h => by have := dPos_tau_fwd _ _ h; rwa [tau_sq, tau_sq] at this, dNeg_tau_fwd i j⟩
  have hn : tau j ∈ dNeg (tau i) ↔ j ∈ dPos i := ⟨fun h => by have := dNeg_tau_fwd _ _ h; rwa [tau_sq, tau_sq] at this, dPos_tau_fwd i j⟩
  simp [dMatInt, hp, hn]

private lemma D_T_comm : D_op * T = T * D_op := by
  refine LinearMap.ext fun v => funext fun i => ?_
  change D_op (T v) i = T (D_op v) i
  have h1 : D_op (T v) i = ∑ k : Fin 171,
      ((((dPos i).map (fun j => aMatInt j k)).sum - ((dNeg i).map (fun j => aMatInt j k)).sum : ℤ) : ℚ) * v k := by
    have hL : ∀ L : List (Fin 171), (L.map (T v)).sum =
        ∑ k : Fin 171, (((L.map (fun j => aMatInt j k)).sum : ℤ) : ℚ) * v k := by
      intro L
      induction L with
      | nil => simp
      | cons j t ih =>
        simp only [List.map_cons, List.sum_cons, ih, Int.cast_add, add_mul, Finset.sum_add_distrib]
        congr 1
        change ∑ k : Fin 171, A j k * v k = _
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k ∈ nbs j <;> simp [A, aMatInt, adj_iff_mem_nbs, hk]
    change ((dPos i).map (T v)).sum - ((dNeg i).map (T v)).sum = _
    rw [hL (dPos i), hL (dNeg i), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast; ring
  have h2 : T (D_op v) i = ∑ k : Fin 171,
      ((((nbs i).map (fun j => dMatInt j k)).sum : ℤ) : ℚ) * v k := by
    rw [T_apply_eq_sum]
    have hL : ∀ L : List (Fin 171), (L.map (D_op v)).sum =
        ∑ k : Fin 171, (((L.map (fun j => dMatInt j k)).sum : ℤ) : ℚ) * v k := by
      intro L
      induction L with
      | nil => simp
      | cons j t ih =>
        simp only [List.map_cons, List.sum_cons, ih, Int.cast_add, add_mul, Finset.sum_add_distrib]
        congr 1
        exact D_apply_eq_matrix v j
    exact hL (nbs i)
  rw [h1, h2]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dMat_comm_aMat i k]

private lemma aeval_T_D_comm (p : Polynomial ℚ) (v : Fin 171 → ℚ) :
    D_op (aeval T p v) = aeval T p (D_op v) :=
  (aeval_T_comm_op D_op D_T_comm.symm p v).symm

private lemma D_R_comm (v : Fin 171 → ℚ) : R_op (D_op v) = D_op (R_op v) := by
  ext i
  change D_op v (rho i) = D_op (R_op v) i
  rw [D_apply_eq_matrix, D_apply_eq_matrix]
  rw [← Equiv.sum_comp rhoEquiv (fun j => (dMatInt (rho i) j : ℚ) * v j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [rhoEquiv, Equiv.coe_fn_mk, R_op, LinearMap.coe_mk, AddHom.coe_mk, dMat_rho]

private lemma D_S_anticomm (v : Fin 171 → ℚ) : S_op (D_op v) = -D_op (S_op v) := by
  ext i
  change D_op v (tau i) = -D_op (S_op v) i
  rw [D_apply_eq_matrix, D_apply_eq_matrix, ← Finset.sum_neg_distrib]
  rw [← Equiv.sum_comp tauEquiv (fun j => (dMatInt (tau i) j : ℚ) * v j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [tauEquiv, Equiv.coe_fn_mk, S_op, LinearMap.coe_mk, AddHom.coe_mk, dMat_tau, Int.cast_neg]
  ring

/-!
## Part 3: `S_3`-isotypic subspaces, dimension bounds, and injectivity of `D` on `V_sign`
-/

private def V_triv : Submodule ℚ (Fin 171 → ℚ) where
  carrier := {v | R_op v = v ∧ S_op v = v}
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' c _ ha := ⟨by simp [ha.1], by simp [ha.2]⟩

private def V_sign : Submodule ℚ (Fin 171 → ℚ) where
  carrier := {v | R_op v = v ∧ S_op v = -v}
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]; abel⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' c _ ha := ⟨by simp [ha.1], by simp [ha.2]⟩

private def V_stdP : Submodule ℚ (Fin 171 → ℚ) where
  carrier := {v | v + R_op v + R_op (R_op v) = 0 ∧ S_op v = v}
  add_mem' ha hb := ⟨by
    ext i
    have h1 := congrFun ha.1 i
    have h2 := congrFun hb.1 i
    simp only [map_add, Pi.add_apply, Pi.zero_apply] at h1 h2 ⊢
    linarith, by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' c _ ha := ⟨by simp only [map_smul, ← smul_add, ha.1, smul_zero], by simp [ha.2]⟩

private def V_stdM : Submodule ℚ (Fin 171 → ℚ) where
  carrier := {v | v + R_op v + R_op (R_op v) = 0 ∧ S_op v = -v}
  add_mem' ha hb := ⟨by
    ext i
    have h1 := congrFun ha.1 i
    have h2 := congrFun hb.1 i
    simp only [map_add, Pi.add_apply, Pi.zero_apply] at h1 h2 ⊢
    linarith, by simp [ha.2, hb.2]; abel⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' c _ ha := ⟨by simp only [map_smul, ← smul_add, ha.1, smul_zero], by simp [ha.2]⟩

private lemma T_maps_triv : ∀ v ∈ V_triv, T v ∈ V_triv := by
  intro v ⟨hR, hS⟩
  constructor
  · have := LinearMap.congr_fun T_R_comm v; simp only [Module.End.mul_apply] at this; rw [← this, hR]
  · have := LinearMap.congr_fun T_S_comm v; simp only [Module.End.mul_apply] at this; rw [← this, hS]

private lemma T_maps_stdP : ∀ v ∈ V_stdP, T v ∈ V_stdP := by
  intro v ⟨hR, hS⟩
  have cR : ∀ w, R_op (T w) = T (R_op w) := fun w => by
    simpa [Module.End.mul_apply] using (LinearMap.congr_fun T_R_comm w).symm
  constructor
  · simp only [cR, ← map_add, hR, map_zero]
  · have := LinearMap.congr_fun T_S_comm v; simp only [Module.End.mul_apply] at this; rw [← this, hS]

private lemma D_maps_sign_to_triv : ∀ v ∈ V_sign, D_op v ∈ V_triv := by
  intro v ⟨hR, hS⟩
  exact ⟨by rw [D_R_comm, hR], by rw [D_S_anticomm, hS, map_neg, neg_neg]⟩

private lemma decomp_six (v : Fin 171 → ℚ) :
    ∃ v1 ∈ V_triv, ∃ v2 ∈ V_sign, ∃ v3 ∈ V_stdP, ∃ v4 ∈ V_stdM,
      (6 : ℚ) • v = v1 + v2 + v3 + v4 := by
  let a := v + R_op v + R_op (R_op v)
  let b := (2 : ℚ) • v - R_op v - R_op (R_op v)
  have haR : R_op a = a := by simp only [a, map_add, R_cube]; abel
  have hbR : b + R_op b + R_op (R_op b) = 0 := by
    simp only [b, map_sub, map_smul, R_cube]; ext i; simp; ring
  have hSaR : R_op (S_op a) = S_op a := by rw [R_S_comm, haR, haR]
  have hSbR : S_op b + R_op (S_op b) + R_op (R_op (S_op b)) = 0 := by
    have h1 : R_op (S_op b) = S_op (R_op (R_op b)) := R_S_comm b
    have h2 : R_op (R_op (S_op b)) = S_op (R_op b) := by rw [R_S_comm, R_S_comm, R_cube]
    rw [h2, h1]
    have hsum : b + R_op (R_op b) + R_op b = 0 := by rw [← hbR]; abel
    rw [← map_add S_op, ← map_add S_op, hsum, map_zero]
  refine ⟨a + S_op a, ⟨by simp [haR, hSaR], by simp [S_sq, add_comm]⟩,
          a - S_op a, ⟨by simp [haR, hSaR], by simp [S_sq]⟩,
          b + S_op b, ⟨by
            ext i
            have h1 := congrFun hbR i
            have h2 := congrFun hSbR i
            simp only [map_add, Pi.add_apply, Pi.zero_apply] at h1 h2 ⊢
            linarith, by simp [S_sq, add_comm]⟩,
          b - S_op b, ⟨by
            ext i
            have h1 := congrFun hbR i
            have h2 := congrFun hSbR i
            simp only [map_sub, Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at h1 h2 ⊢
            linarith, by simp [S_sq]⟩,
          ?_⟩
  ext i; simp only [a, b, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

-- Dimension upper bound: finrank V_triv <= 33
private def trivRep (i : Fin 33) : Fin 171 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then ⟨84, by decide⟩ else ⟨85, by decide⟩) else (if i.val < 3 then ⟨98, by decide⟩ else ⟨99, by decide⟩)) else (if i.val < 6 then (if i.val < 5 then ⟨100, by decide⟩ else ⟨112, by decide⟩) else (if i.val < 7 then ⟨113, by decide⟩ else ⟨114, by decide⟩))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then ⟨115, by decide⟩ else ⟨116, by decide⟩) else (if i.val < 11 then ⟨128, by decide⟩ else ⟨129, by decide⟩)) else (if i.val < 14 then (if i.val < 13 then ⟨130, by decide⟩ else ⟨131, by decide⟩) else (if i.val < 15 then ⟨132, by decide⟩ else ⟨133, by decide⟩)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then ⟨144, by decide⟩ else ⟨145, by decide⟩) else (if i.val < 19 then ⟨146, by decide⟩ else ⟨147, by decide⟩)) else (if i.val < 22 then (if i.val < 21 then ⟨148, by decide⟩ else ⟨149, by decide⟩) else (if i.val < 23 then ⟨150, by decide⟩ else ⟨151, by decide⟩))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then ⟨162, by decide⟩ else ⟨163, by decide⟩) else (if i.val < 27 then ⟨164, by decide⟩ else ⟨165, by decide⟩)) else (if i.val < 30 then (if i.val < 29 then ⟨166, by decide⟩ else ⟨167, by decide⟩) else (if i.val < 31 then ⟨168, by decide⟩ else (if i.val < 32 then ⟨169, by decide⟩ else ⟨170, by decide⟩))))))
private def orbK (i : Fin 171) : Fin 33 :=
  (if i.val < 85 then (if i.val < 42 then (if i.val < 21 then (if i.val < 10 then (if i.val < 5 then (if i.val < 2 then (if i.val < 1 then ⟨32, by decide⟩ else ⟨31, by decide⟩) else (if i.val < 3 then ⟨31, by decide⟩ else (if i.val < 4 then ⟨30, by decide⟩ else ⟨23, by decide⟩))) else (if i.val < 7 then (if i.val < 6 then ⟨30, by decide⟩ else ⟨29, by decide⟩) else (if i.val < 8 then ⟨22, by decide⟩ else (if i.val < 9 then ⟨22, by decide⟩ else ⟨29, by decide⟩)))) else (if i.val < 15 then (if i.val < 12 then (if i.val < 11 then ⟨28, by decide⟩ else ⟨21, by decide⟩) else (if i.val < 13 then ⟨15, by decide⟩ else (if i.val < 14 then ⟨21, by decide⟩ else ⟨28, by decide⟩))) else (if i.val < 18 then (if i.val < 16 then ⟨27, by decide⟩ else (if i.val < 17 then ⟨20, by decide⟩ else ⟨14, by decide⟩)) else (if i.val < 19 then ⟨14, by decide⟩ else (if i.val < 20 then ⟨20, by decide⟩ else ⟨27, by decide⟩))))) else (if i.val < 31 then (if i.val < 26 then (if i.val < 23 then (if i.val < 22 then ⟨26, by decide⟩ else ⟨19, by decide⟩) else (if i.val < 24 then ⟨13, by decide⟩ else (if i.val < 25 then ⟨9, by decide⟩ else ⟨13, by decide⟩))) else (if i.val < 28 then (if i.val < 27 then ⟨19, by decide⟩ else ⟨26, by decide⟩) else (if i.val < 29 then ⟨25, by decide⟩ else (if i.val < 30 then ⟨18, by decide⟩ else ⟨12, by decide⟩)))) else (if i.val < 36 then (if i.val < 33 then (if i.val < 32 then ⟨8, by decide⟩ else ⟨8, by decide⟩) else (if i.val < 34 then ⟨12, by decide⟩ else (if i.val < 35 then ⟨18, by decide⟩ else ⟨25, by decide⟩))) else (if i.val < 39 then (if i.val < 37 then ⟨24, by decide⟩ else (if i.val < 38 then ⟨17, by decide⟩ else ⟨11, by decide⟩)) else (if i.val < 40 then ⟨7, by decide⟩ else (if i.val < 41 then ⟨4, by decide⟩ else ⟨7, by decide⟩)))))) else (if i.val < 63 then (if i.val < 52 then (if i.val < 47 then (if i.val < 44 then (if i.val < 43 then ⟨11, by decide⟩ else ⟨17, by decide⟩) else (if i.val < 45 then ⟨24, by decide⟩ else (if i.val < 46 then ⟨24, by decide⟩ else ⟨16, by decide⟩))) else (if i.val < 49 then (if i.val < 48 then ⟨10, by decide⟩ else ⟨6, by decide⟩) else (if i.val < 50 then ⟨3, by decide⟩ else (if i.val < 51 then ⟨3, by decide⟩ else ⟨6, by decide⟩)))) else (if i.val < 57 then (if i.val < 54 then (if i.val < 53 then ⟨10, by decide⟩ else ⟨16, by decide⟩) else (if i.val < 55 then ⟨24, by decide⟩ else (if i.val < 56 then ⟨25, by decide⟩ else ⟨17, by decide⟩))) else (if i.val < 60 then (if i.val < 58 then ⟨10, by decide⟩ else (if i.val < 59 then ⟨5, by decide⟩ else ⟨2, by decide⟩)) else (if i.val < 61 then ⟨1, by decide⟩ else (if i.val < 62 then ⟨2, by decide⟩ else ⟨5, by decide⟩))))) else (if i.val < 74 then (if i.val < 68 then (if i.val < 65 then (if i.val < 64 then ⟨10, by decide⟩ else ⟨17, by decide⟩) else (if i.val < 66 then ⟨25, by decide⟩ else (if i.val < 67 then ⟨26, by decide⟩ else ⟨18, by decide⟩))) else (if i.val < 71 then (if i.val < 69 then ⟨11, by decide⟩ else (if i.val < 70 then ⟨6, by decide⟩ else ⟨2, by decide⟩)) else (if i.val < 72 then ⟨0, by decide⟩ else (if i.val < 73 then ⟨0, by decide⟩ else ⟨2, by decide⟩)))) else (if i.val < 79 then (if i.val < 76 then (if i.val < 75 then ⟨6, by decide⟩ else ⟨11, by decide⟩) else (if i.val < 77 then ⟨18, by decide⟩ else (if i.val < 78 then ⟨26, by decide⟩ else ⟨27, by decide⟩))) else (if i.val < 82 then (if i.val < 80 then ⟨19, by decide⟩ else (if i.val < 81 then ⟨12, by decide⟩ else ⟨7, by decide⟩)) else (if i.val < 83 then ⟨3, by decide⟩ else (if i.val < 84 then ⟨1, by decide⟩ else ⟨0, by decide⟩))))))) else (if i.val < 128 then (if i.val < 106 then (if i.val < 95 then (if i.val < 90 then (if i.val < 87 then (if i.val < 86 then ⟨1, by decide⟩ else ⟨3, by decide⟩) else (if i.val < 88 then ⟨7, by decide⟩ else (if i.val < 89 then ⟨12, by decide⟩ else ⟨19, by decide⟩))) else (if i.val < 92 then (if i.val < 91 then ⟨27, by decide⟩ else ⟨28, by decide⟩) else (if i.val < 93 then ⟨20, by decide⟩ else (if i.val < 94 then ⟨13, by decide⟩ else ⟨8, by decide⟩)))) else (if i.val < 100 then (if i.val < 97 then (if i.val < 96 then ⟨4, by decide⟩ else ⟨3, by decide⟩) else (if i.val < 98 then ⟨2, by decide⟩ else (if i.val < 99 then ⟨2, by decide⟩ else ⟨3, by decide⟩))) else (if i.val < 103 then (if i.val < 101 then ⟨4, by decide⟩ else (if i.val < 102 then ⟨8, by decide⟩ else ⟨13, by decide⟩)) else (if i.val < 104 then ⟨20, by decide⟩ else (if i.val < 105 then ⟨28, by decide⟩ else ⟨29, by decide⟩))))) else (if i.val < 117 then (if i.val < 111 then (if i.val < 108 then (if i.val < 107 then ⟨21, by decide⟩ else ⟨14, by decide⟩) else (if i.val < 109 then ⟨9, by decide⟩ else (if i.val < 110 then ⟨8, by decide⟩ else ⟨7, by decide⟩))) else (if i.val < 114 then (if i.val < 112 then ⟨6, by decide⟩ else (if i.val < 113 then ⟨5, by decide⟩ else ⟨6, by decide⟩)) else (if i.val < 115 then ⟨7, by decide⟩ else (if i.val < 116 then ⟨8, by decide⟩ else ⟨9, by decide⟩)))) else (if i.val < 122 then (if i.val < 119 then (if i.val < 118 then ⟨14, by decide⟩ else ⟨21, by decide⟩) else (if i.val < 120 then ⟨29, by decide⟩ else (if i.val < 121 then ⟨30, by decide⟩ else ⟨22, by decide⟩))) else (if i.val < 125 then (if i.val < 123 then ⟨15, by decide⟩ else (if i.val < 124 then ⟨14, by decide⟩ else ⟨13, by decide⟩)) else (if i.val < 126 then ⟨12, by decide⟩ else (if i.val < 127 then ⟨11, by decide⟩ else ⟨10, by decide⟩)))))) else (if i.val < 149 then (if i.val < 138 then (if i.val < 133 then (if i.val < 130 then (if i.val < 129 then ⟨10, by decide⟩ else ⟨11, by decide⟩) else (if i.val < 131 then ⟨12, by decide⟩ else (if i.val < 132 then ⟨13, by decide⟩ else ⟨14, by decide⟩))) else (if i.val < 135 then (if i.val < 134 then ⟨15, by decide⟩ else ⟨22, by decide⟩) else (if i.val < 136 then ⟨30, by decide⟩ else (if i.val < 137 then ⟨31, by decide⟩ else ⟨23, by decide⟩)))) else (if i.val < 143 then (if i.val < 140 then (if i.val < 139 then ⟨22, by decide⟩ else ⟨21, by decide⟩) else (if i.val < 141 then ⟨20, by decide⟩ else (if i.val < 142 then ⟨19, by decide⟩ else ⟨18, by decide⟩))) else (if i.val < 146 then (if i.val < 144 then ⟨17, by decide⟩ else (if i.val < 145 then ⟨16, by decide⟩ else ⟨17, by decide⟩)) else (if i.val < 147 then ⟨18, by decide⟩ else (if i.val < 148 then ⟨19, by decide⟩ else ⟨20, by decide⟩))))) else (if i.val < 160 then (if i.val < 154 then (if i.val < 151 then (if i.val < 150 then ⟨21, by decide⟩ else ⟨22, by decide⟩) else (if i.val < 152 then ⟨23, by decide⟩ else (if i.val < 153 then ⟨31, by decide⟩ else ⟨32, by decide⟩))) else (if i.val < 157 then (if i.val < 155 then ⟨31, by decide⟩ else (if i.val < 156 then ⟨30, by decide⟩ else ⟨29, by decide⟩)) else (if i.val < 158 then ⟨28, by decide⟩ else (if i.val < 159 then ⟨27, by decide⟩ else ⟨26, by decide⟩)))) else (if i.val < 165 then (if i.val < 162 then (if i.val < 161 then ⟨25, by decide⟩ else ⟨24, by decide⟩) else (if i.val < 163 then ⟨24, by decide⟩ else (if i.val < 164 then ⟨25, by decide⟩ else ⟨26, by decide⟩))) else (if i.val < 168 then (if i.val < 166 then ⟨27, by decide⟩ else (if i.val < 167 then ⟨28, by decide⟩ else ⟨29, by decide⟩)) else (if i.val < 169 then ⟨30, by decide⟩ else (if i.val < 170 then ⟨31, by decide⟩ else ⟨32, by decide⟩))))))))
private def orbG (i : Fin 171) : ℕ :=
  (if i.val < 85 then (if i.val < 42 then (if i.val < 21 then (if i.val < 10 then (if i.val < 5 then (if i.val < 2 then (if i.val < 1 then 1 else 4) else (if i.val < 3 then 1 else (if i.val < 4 then 4 else 1))) else (if i.val < 7 then (if i.val < 6 then 1 else 4) else (if i.val < 8 then 4 else (if i.val < 9 then 1 else 1)))) else (if i.val < 15 then (if i.val < 12 then (if i.val < 11 then 4 else 4) else (if i.val < 13 then 1 else (if i.val < 14 then 1 else 1))) else (if i.val < 18 then (if i.val < 16 then 4 else (if i.val < 17 then 4 else 4)) else (if i.val < 19 then 1 else (if i.val < 20 then 1 else 1))))) else (if i.val < 31 then (if i.val < 26 then (if i.val < 23 then (if i.val < 22 then 4 else 4) else (if i.val < 24 then 4 else (if i.val < 25 then 1 else 1))) else (if i.val < 28 then (if i.val < 27 then 1 else 1) else (if i.val < 29 then 4 else (if i.val < 30 then 4 else 4)))) else (if i.val < 36 then (if i.val < 33 then (if i.val < 32 then 4 else 1) else (if i.val < 34 then 1 else (if i.val < 35 then 1 else 1))) else (if i.val < 39 then (if i.val < 37 then 4 else (if i.val < 38 then 4 else 4)) else (if i.val < 40 then 4 else (if i.val < 41 then 1 else 1)))))) else (if i.val < 63 then (if i.val < 52 then (if i.val < 47 then (if i.val < 44 then (if i.val < 43 then 1 else 1) else (if i.val < 45 then 1 else (if i.val < 46 then 2 else 2))) else (if i.val < 49 then (if i.val < 48 then 4 else 4) else (if i.val < 50 then 4 else (if i.val < 51 then 1 else 1)))) else (if i.val < 57 then (if i.val < 54 then (if i.val < 53 then 1 else 1) else (if i.val < 55 then 5 else (if i.val < 56 then 2 else 2))) else (if i.val < 60 then (if i.val < 58 then 2 else (if i.val < 59 then 2 else 4)) else (if i.val < 61 then 1 else (if i.val < 62 then 1 else 1))))) else (if i.val < 74 then (if i.val < 68 then (if i.val < 65 then (if i.val < 64 then 5 else 5) else (if i.val < 66 then 5 else (if i.val < 67 then 2 else 2))) else (if i.val < 71 then (if i.val < 69 then 2 else (if i.val < 70 then 2 else 2)) else (if i.val < 72 then 2 else (if i.val < 73 then 1 else 5)))) else (if i.val < 79 then (if i.val < 76 then (if i.val < 75 then 5 else 5) else (if i.val < 77 then 5 else (if i.val < 78 then 5 else 2))) else (if i.val < 82 then (if i.val < 80 then 2 else (if i.val < 81 then 2 else 2)) else (if i.val < 83 then 2 else (if i.val < 84 then 2 else 0))))))) else (if i.val < 128 then (if i.val < 106 then (if i.val < 95 then (if i.val < 90 then (if i.val < 87 then (if i.val < 86 then 0 else 5) else (if i.val < 88 then 5 else (if i.val < 89 then 5 else 5))) else (if i.val < 92 then (if i.val < 91 then 5 else 2) else (if i.val < 93 then 2 else (if i.val < 94 then 2 else 2)))) else (if i.val < 100 then (if i.val < 97 then (if i.val < 96 then 2 else 3) else (if i.val < 98 then 3 else (if i.val < 99 then 0 else 0))) else (if i.val < 103 then (if i.val < 101 then 0 else (if i.val < 102 then 5 else 5)) else (if i.val < 104 then 5 else (if i.val < 105 then 5 else 2))))) else (if i.val < 117 then (if i.val < 111 then (if i.val < 108 then (if i.val < 107 then 2 else 2) else (if i.val < 109 then 2 else (if i.val < 110 then 3 else 3))) else (if i.val < 114 then (if i.val < 112 then 3 else (if i.val < 113 then 0 else 0)) else (if i.val < 115 then 0 else (if i.val < 116 then 0 else 0)))) else (if i.val < 122 then (if i.val < 119 then (if i.val < 118 then 5 else 5) else (if i.val < 120 then 5 else (if i.val < 121 then 2 else 2))) else (if i.val < 125 then (if i.val < 123 then 2 else (if i.val < 124 then 3 else 3)) else (if i.val < 126 then 3 else (if i.val < 127 then 3 else 3)))))) else (if i.val < 149 then (if i.val < 138 then (if i.val < 133 then (if i.val < 130 then (if i.val < 129 then 0 else 0) else (if i.val < 131 then 0 else (if i.val < 132 then 0 else 0))) else (if i.val < 135 then (if i.val < 134 then 0 else 5) else (if i.val < 136 then 5 else (if i.val < 137 then 2 else 2)))) else (if i.val < 143 then (if i.val < 140 then (if i.val < 139 then 3 else 3) else (if i.val < 141 then 3 else (if i.val < 142 then 3 else 3))) else (if i.val < 146 then (if i.val < 144 then 3 else (if i.val < 145 then 0 else 0)) else (if i.val < 147 then 0 else (if i.val < 148 then 0 else 0))))) else (if i.val < 160 then (if i.val < 154 then (if i.val < 151 then (if i.val < 150 then 0 else 0) else (if i.val < 152 then 0 else (if i.val < 153 then 5 else 2))) else (if i.val < 157 then (if i.val < 155 then 3 else (if i.val < 156 then 3 else 3)) else (if i.val < 158 then 3 else (if i.val < 159 then 3 else 3)))) else (if i.val < 165 then (if i.val < 162 then (if i.val < 161 then 3 else 3) else (if i.val < 163 then 0 else (if i.val < 164 then 0 else 0))) else (if i.val < 168 then (if i.val < 166 then 0 else (if i.val < 167 then 0 else 0)) else (if i.val < 169 then 0 else (if i.val < 170 then 0 else 0))))))))
private lemma orb_cover : ∀ i : Fin 171,
    let a := trivRep (orbK i)
    (orbG i = 0 ∧ i = a) ∨
    (orbG i = 1 ∧ i = rho a) ∨
    (orbG i = 2 ∧ i = rho (rho a)) ∨
    (orbG i = 3 ∧ i = tau a) ∨
    (orbG i = 4 ∧ i = tau (rho a)) ∨
    (orbG i = 5 ∧ i = tau (rho (rho a))) :=
  forall_fin171 _ (by decide)

private lemma finrank_V_triv_le : Module.finrank ℚ V_triv ≤ 33 := by
  let proj : V_triv →ₗ[ℚ] (Fin 33 → ℚ) :=
    { toFun := fun v k => v.1 (trivRep k), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective proj := by
    intro ⟨u, hu⟩ ⟨v, hv⟩ huv
    apply Subtype.ext
    ext i
    change u i = v i
    have hk : u (trivRep (orbK i)) = v (trivRep (orbK i)) :=
      congrFun huv (orbK i)
    have hRu : ∀ x, u (rho x) = u x := fun x => congrFun hu.1 x
    have hSu : ∀ x, u (tau x) = u x := fun x => congrFun hu.2 x
    have hRv : ∀ x, v (rho x) = v x := fun x => congrFun hv.1 x
    have hSv : ∀ x, v (tau x) = v x := fun x => congrFun hv.2 x
    rcases orb_cover i with ⟨_, hi⟩ | ⟨_, hi⟩ | ⟨_, hi⟩ | ⟨_, hi⟩ | ⟨_, hi⟩ | ⟨_, hi⟩
    · rw [hi]; exact hk
    · rw [hi, hRu, hRv]; exact hk
    · rw [hi, hRu, hRu, hRv, hRv]; exact hk
    · rw [hi, hSu, hSv]; exact hk
    · rw [hi, hSu, hRu, hSv, hRv]; exact hk
    · rw [hi, hSu, hRu, hRu, hSv, hRv, hRv]; exact hk
  calc Module.finrank ℚ V_triv ≤ Module.finrank ℚ (Fin 33 → ℚ) := LinearMap.finrank_le_finrank_of_injective hinj
    _ = 33 := by simp

-- Dimension upper bound: finrank V_stdP <= 57
private def stdRep (i : Fin 57) : Fin 171 :=
  (if i.val < 28 then (if i.val < 14 then (if i.val < 7 then (if i.val < 3 then (if i.val < 1 then ⟨84, by decide⟩ else (if i.val < 2 then ⟨60, by decide⟩ else ⟨98, by decide⟩)) else (if i.val < 5 then (if i.val < 4 then ⟨61, by decide⟩ else ⟨99, by decide⟩) else (if i.val < 6 then ⟨50, by decide⟩ else ⟨40, by decide⟩))) else (if i.val < 10 then (if i.val < 8 then ⟨112, by decide⟩ else (if i.val < 9 then ⟨113, by decide⟩ else ⟨51, by decide⟩)) else (if i.val < 12 then (if i.val < 11 then ⟨114, by decide⟩ else ⟨41, by decide⟩) else (if i.val < 13 then ⟨115, by decide⟩ else ⟨32, by decide⟩)))) else (if i.val < 21 then (if i.val < 17 then (if i.val < 15 then ⟨24, by decide⟩ else (if i.val < 16 then ⟨128, by decide⟩ else ⟨52, by decide⟩)) else (if i.val < 19 then (if i.val < 18 then ⟨129, by decide⟩ else ⟨42, by decide⟩) else (if i.val < 20 then ⟨130, by decide⟩ else ⟨33, by decide⟩))) else (if i.val < 24 then (if i.val < 22 then ⟨131, by decide⟩ else (if i.val < 23 then ⟨25, by decide⟩ else ⟨132, by decide⟩)) else (if i.val < 26 then (if i.val < 25 then ⟨18, by decide⟩ else ⟨12, by decide⟩) else (if i.val < 27 then ⟨144, by decide⟩ else ⟨145, by decide⟩))))) else (if i.val < 42 then (if i.val < 35 then (if i.val < 31 then (if i.val < 29 then ⟨43, by decide⟩ else (if i.val < 30 then ⟨146, by decide⟩ else ⟨34, by decide⟩)) else (if i.val < 33 then (if i.val < 32 then ⟨147, by decide⟩ else ⟨26, by decide⟩) else (if i.val < 34 then ⟨148, by decide⟩ else ⟨19, by decide⟩))) else (if i.val < 38 then (if i.val < 36 then ⟨149, by decide⟩ else (if i.val < 37 then ⟨13, by decide⟩ else ⟨150, by decide⟩)) else (if i.val < 40 then (if i.val < 39 then ⟨8, by decide⟩ else ⟨4, by decide⟩) else (if i.val < 41 then ⟨162, by decide⟩ else ⟨44, by decide⟩)))) else (if i.val < 49 then (if i.val < 45 then (if i.val < 43 then ⟨163, by decide⟩ else (if i.val < 44 then ⟨35, by decide⟩ else ⟨164, by decide⟩)) else (if i.val < 47 then (if i.val < 46 then ⟨27, by decide⟩ else ⟨165, by decide⟩) else (if i.val < 48 then ⟨20, by decide⟩ else ⟨166, by decide⟩))) else (if i.val < 53 then (if i.val < 51 then (if i.val < 50 then ⟨14, by decide⟩ else ⟨167, by decide⟩) else (if i.val < 52 then ⟨9, by decide⟩ else ⟨168, by decide⟩)) else (if i.val < 55 then (if i.val < 54 then ⟨5, by decide⟩ else ⟨169, by decide⟩) else (if i.val < 56 then ⟨2, by decide⟩ else ⟨0, by decide⟩))))))
private def stdK1 (i : Fin 33) : Fin 57 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then ⟨0, by decide⟩ else ⟨1, by decide⟩) else (if i.val < 3 then ⟨2, by decide⟩ else ⟨4, by decide⟩)) else (if i.val < 6 then (if i.val < 5 then ⟨6, by decide⟩ else ⟨7, by decide⟩) else (if i.val < 7 then ⟨8, by decide⟩ else ⟨10, by decide⟩))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then ⟨12, by decide⟩ else ⟨14, by decide⟩) else (if i.val < 11 then ⟨15, by decide⟩ else ⟨17, by decide⟩)) else (if i.val < 14 then (if i.val < 13 then ⟨19, by decide⟩ else ⟨21, by decide⟩) else (if i.val < 15 then ⟨23, by decide⟩ else ⟨25, by decide⟩)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then ⟨26, by decide⟩ else ⟨27, by decide⟩) else (if i.val < 19 then ⟨29, by decide⟩ else ⟨31, by decide⟩)) else (if i.val < 22 then (if i.val < 21 then ⟨33, by decide⟩ else ⟨35, by decide⟩) else (if i.val < 23 then ⟨37, by decide⟩ else ⟨39, by decide⟩))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then ⟨40, by decide⟩ else ⟨42, by decide⟩) else (if i.val < 27 then ⟨44, by decide⟩ else ⟨46, by decide⟩)) else (if i.val < 30 then (if i.val < 29 then ⟨48, by decide⟩ else ⟨50, by decide⟩) else (if i.val < 31 then ⟨52, by decide⟩ else (if i.val < 32 then ⟨54, by decide⟩ else ⟨56, by decide⟩))))))
private def stdK2 (i : Fin 33) : Fin 57 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then ⟨0, by decide⟩ else ⟨1, by decide⟩) else (if i.val < 3 then ⟨3, by decide⟩ else ⟨5, by decide⟩)) else (if i.val < 6 then (if i.val < 5 then ⟨6, by decide⟩ else ⟨7, by decide⟩) else (if i.val < 7 then ⟨9, by decide⟩ else ⟨11, by decide⟩))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then ⟨13, by decide⟩ else ⟨14, by decide⟩) else (if i.val < 11 then ⟨16, by decide⟩ else ⟨18, by decide⟩)) else (if i.val < 14 then (if i.val < 13 then ⟨20, by decide⟩ else ⟨22, by decide⟩) else (if i.val < 15 then ⟨24, by decide⟩ else ⟨25, by decide⟩)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then ⟨26, by decide⟩ else ⟨28, by decide⟩) else (if i.val < 19 then ⟨30, by decide⟩ else ⟨32, by decide⟩)) else (if i.val < 22 then (if i.val < 21 then ⟨34, by decide⟩ else ⟨36, by decide⟩) else (if i.val < 23 then ⟨38, by decide⟩ else ⟨39, by decide⟩))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then ⟨41, by decide⟩ else ⟨43, by decide⟩) else (if i.val < 27 then ⟨45, by decide⟩ else ⟨47, by decide⟩)) else (if i.val < 30 then (if i.val < 29 then ⟨49, by decide⟩ else ⟨51, by decide⟩) else (if i.val < 31 then ⟨53, by decide⟩ else (if i.val < 32 then ⟨55, by decide⟩ else ⟨56, by decide⟩))))))
private def stdIs3 (i : Fin 33) : ℕ :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 1 else 1) else (if i.val < 3 then 0 else 0)) else (if i.val < 6 then (if i.val < 5 then 1 else 1) else (if i.val < 7 then 0 else 0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 0 else 1) else (if i.val < 11 then 0 else 0)) else (if i.val < 14 then (if i.val < 13 then 0 else 0) else (if i.val < 15 then 0 else 1)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 1 else 0) else (if i.val < 19 then 0 else 0)) else (if i.val < 22 then (if i.val < 21 then 0 else 0) else (if i.val < 23 then 0 else 1))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 0 else 0) else (if i.val < 27 then 0 else 0)) else (if i.val < 30 then (if i.val < 29 then 0 else 0) else (if i.val < 31 then 0 else (if i.val < 32 then 0 else 1))))))
private lemma std_orbit_rel : ∀ k : Fin 33,
    let a := trivRep k
    let b1 := stdRep (stdK1 k)
    let b2 := stdRep (stdK2 k)
    if stdIs3 k = 1 then
      tau b1 = b1 ∧ (a = b1 ∨ a = rho b1 ∨ a = rho (rho b1))
    else
      b1 = a ∧ b2 = rho a := by
  decide

private lemma finrank_V_stdP_le : Module.finrank ℚ V_stdP ≤ 57 := by
  let proj : V_stdP →ₗ[ℚ] (Fin 57 → ℚ) :=
    { toFun := fun v k => v.1 (stdRep k), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective proj := by
    rw [injective_iff_map_eq_zero]
    intro ⟨v, hv⟩ hv0
    apply Subtype.ext
    have hR : ∀ x, v x + v (rho x) + v (rho (rho x)) = 0 := fun x => congrFun hv.1 x
    have hS : ∀ x, v (tau x) = v x := fun x => congrFun hv.2 x
    have hzero_on_triv_orb : ∀ k : Fin 33,
        let a := trivRep k
        v a = 0 ∧ v (rho a) = 0 ∧ v (rho (rho a)) = 0 := by
      intro k
      have hrel := std_orbit_rel k
      dsimp only at hrel
      split_ifs at hrel with his3
      · rcases hrel with ⟨htau_b, ha_mem⟩
        have hb0 : v (stdRep (stdK1 k)) = 0 := congrFun hv0 (stdK1 k)
        set b := stdRep (stdK1 k)
        have hrb : v (rho b) = v (rho (rho b)) := by
          have h1 := hS (rho b)
          rw [tau_rho, htau_b] at h1
          exact h1.symm
        have hsum := hR b
        have h1 : v (rho b) = 0 := by linarith
        have h2 : v (rho (rho b)) = 0 := by linarith
        dsimp only
        rcases ha_mem with ha | ha | ha
        · rw [ha]; exact ⟨hb0, h1, h2⟩
        · rw [ha]; simp only [rho_cube]; exact ⟨h1, h2, hb0⟩
        · rw [ha]; simp only [rho_cube]; exact ⟨h2, hb0, h1⟩
      · rcases hrel with ⟨h1, h2⟩
        have ha0 : v (trivRep k) = 0 := by rw [← h1]; exact congrFun hv0 (stdK1 k)
        have hra0 : v (rho (trivRep k)) = 0 := by rw [← h2]; exact congrFun hv0 (stdK2 k)
        have hsum := hR (trivRep k)
        exact ⟨ha0, hra0, by linarith⟩
    ext i
    change v i = 0
    have h3 := hzero_on_triv_orb (orbK i)
    dsimp only at h3
    rcases orb_cover i with ⟨_, hi⟩ | ⟨_, hi⟩ | ⟨_, hi⟩ | ⟨_, hi⟩ | ⟨_, hi⟩ | ⟨_, hi⟩
    · rw [hi]; exact h3.1
    · rw [hi]; exact h3.2.1
    · rw [hi]; exact h3.2.2
    · rw [hi, hS]; exact h3.1
    · rw [hi, hS]; exact h3.2.1
    · rw [hi, hS]; exact h3.2.2
  calc Module.finrank ℚ V_stdP ≤ Module.finrank ℚ (Fin 57 → ℚ) := LinearMap.finrank_le_finrank_of_injective hinj
    _ = 57 := by simp

-- Injectivity of D on V_sign via 24-step triangular elimination
private lemma v_zero_tau (v : Fin 171 → ℚ) (hS : ∀ x, v (tau x) = -v x) (b : Fin 171) (hf : tau b = b) :
    v b = 0 := by
  have h := hS b; rw [hf] at h; linarith

private lemma v_zero_tau_rho (v : Fin 171 → ℚ) (hR : ∀ x, v (rho x) = v x)
    (hS : ∀ x, v (tau x) = -v x) (b : Fin 171) (hf : tau (rho b) = rho b) :
    v b = 0 := by
  have h := v_zero_tau v hS (rho b) hf
  rw [hR] at h; exact h

private lemma v_zero_tau_rho2 (v : Fin 171 → ℚ) (hR : ∀ x, v (rho x) = v x)
    (hS : ∀ x, v (tau x) = -v x) (b : Fin 171) (hf : tau (rho (rho b)) = rho (rho b)) :
    v b = 0 := by
  have h := v_zero_tau v hS (rho (rho b)) hf
  rw [hR, hR] at h; exact h

private def signRep (i : Fin 24) : Fin 171 :=
  (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ⟨98, by decide⟩ else (if i.val < 2 then ⟨99, by decide⟩ else ⟨113, by decide⟩)) else (if i.val < 4 then ⟨114, by decide⟩ else (if i.val < 5 then ⟨115, by decide⟩ else ⟨128, by decide⟩))) else (if i.val < 9 then (if i.val < 7 then ⟨129, by decide⟩ else (if i.val < 8 then ⟨130, by decide⟩ else ⟨131, by decide⟩)) else (if i.val < 10 then ⟨132, by decide⟩ else (if i.val < 11 then ⟨145, by decide⟩ else ⟨146, by decide⟩)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then ⟨147, by decide⟩ else (if i.val < 14 then ⟨148, by decide⟩ else ⟨149, by decide⟩)) else (if i.val < 16 then ⟨150, by decide⟩ else (if i.val < 17 then ⟨162, by decide⟩ else ⟨163, by decide⟩))) else (if i.val < 21 then (if i.val < 19 then ⟨164, by decide⟩ else (if i.val < 20 then ⟨165, by decide⟩ else ⟨166, by decide⟩)) else (if i.val < 22 then ⟨167, by decide⟩ else (if i.val < 23 then ⟨168, by decide⟩ else ⟨169, by decide⟩)))))
private def signK (i : Fin 171) : Fin 24 :=
  (if i.val < 85 then (if i.val < 42 then (if i.val < 21 then (if i.val < 10 then (if i.val < 5 then (if i.val < 2 then (if i.val < 1 then ⟨0, by decide⟩ else ⟨23, by decide⟩) else (if i.val < 3 then ⟨23, by decide⟩ else (if i.val < 4 then ⟨22, by decide⟩ else ⟨0, by decide⟩))) else (if i.val < 7 then (if i.val < 6 then ⟨22, by decide⟩ else ⟨21, by decide⟩) else (if i.val < 8 then ⟨15, by decide⟩ else (if i.val < 9 then ⟨15, by decide⟩ else ⟨21, by decide⟩)))) else (if i.val < 15 then (if i.val < 12 then (if i.val < 11 then ⟨20, by decide⟩ else ⟨14, by decide⟩) else (if i.val < 13 then ⟨0, by decide⟩ else (if i.val < 14 then ⟨14, by decide⟩ else ⟨20, by decide⟩))) else (if i.val < 18 then (if i.val < 16 then ⟨19, by decide⟩ else (if i.val < 17 then ⟨13, by decide⟩ else ⟨9, by decide⟩)) else (if i.val < 19 then ⟨9, by decide⟩ else (if i.val < 20 then ⟨13, by decide⟩ else ⟨19, by decide⟩))))) else (if i.val < 31 then (if i.val < 26 then (if i.val < 23 then (if i.val < 22 then ⟨18, by decide⟩ else ⟨12, by decide⟩) else (if i.val < 24 then ⟨8, by decide⟩ else (if i.val < 25 then ⟨0, by decide⟩ else ⟨8, by decide⟩))) else (if i.val < 28 then (if i.val < 27 then ⟨12, by decide⟩ else ⟨18, by decide⟩) else (if i.val < 29 then ⟨17, by decide⟩ else (if i.val < 30 then ⟨11, by decide⟩ else ⟨7, by decide⟩)))) else (if i.val < 36 then (if i.val < 33 then (if i.val < 32 then ⟨4, by decide⟩ else ⟨4, by decide⟩) else (if i.val < 34 then ⟨7, by decide⟩ else (if i.val < 35 then ⟨11, by decide⟩ else ⟨17, by decide⟩))) else (if i.val < 39 then (if i.val < 37 then ⟨16, by decide⟩ else (if i.val < 38 then ⟨10, by decide⟩ else ⟨6, by decide⟩)) else (if i.val < 40 then ⟨3, by decide⟩ else (if i.val < 41 then ⟨0, by decide⟩ else ⟨3, by decide⟩)))))) else (if i.val < 63 then (if i.val < 52 then (if i.val < 47 then (if i.val < 44 then (if i.val < 43 then ⟨6, by decide⟩ else ⟨10, by decide⟩) else (if i.val < 45 then ⟨16, by decide⟩ else (if i.val < 46 then ⟨16, by decide⟩ else ⟨0, by decide⟩))) else (if i.val < 49 then (if i.val < 48 then ⟨5, by decide⟩ else ⟨2, by decide⟩) else (if i.val < 50 then ⟨1, by decide⟩ else (if i.val < 51 then ⟨1, by decide⟩ else ⟨2, by decide⟩)))) else (if i.val < 57 then (if i.val < 54 then (if i.val < 53 then ⟨5, by decide⟩ else ⟨0, by decide⟩) else (if i.val < 55 then ⟨16, by decide⟩ else (if i.val < 56 then ⟨17, by decide⟩ else ⟨10, by decide⟩))) else (if i.val < 60 then (if i.val < 58 then ⟨5, by decide⟩ else (if i.val < 59 then ⟨0, by decide⟩ else ⟨0, by decide⟩)) else (if i.val < 61 then ⟨0, by decide⟩ else (if i.val < 62 then ⟨0, by decide⟩ else ⟨0, by decide⟩))))) else (if i.val < 74 then (if i.val < 68 then (if i.val < 65 then (if i.val < 64 then ⟨5, by decide⟩ else ⟨10, by decide⟩) else (if i.val < 66 then ⟨17, by decide⟩ else (if i.val < 67 then ⟨18, by decide⟩ else ⟨11, by decide⟩))) else (if i.val < 71 then (if i.val < 69 then ⟨6, by decide⟩ else (if i.val < 70 then ⟨2, by decide⟩ else ⟨0, by decide⟩)) else (if i.val < 72 then ⟨0, by decide⟩ else (if i.val < 73 then ⟨0, by decide⟩ else ⟨0, by decide⟩)))) else (if i.val < 79 then (if i.val < 76 then (if i.val < 75 then ⟨2, by decide⟩ else ⟨6, by decide⟩) else (if i.val < 77 then ⟨11, by decide⟩ else (if i.val < 78 then ⟨18, by decide⟩ else ⟨19, by decide⟩))) else (if i.val < 82 then (if i.val < 80 then ⟨12, by decide⟩ else (if i.val < 81 then ⟨7, by decide⟩ else ⟨3, by decide⟩)) else (if i.val < 83 then ⟨1, by decide⟩ else (if i.val < 84 then ⟨0, by decide⟩ else ⟨0, by decide⟩))))))) else (if i.val < 128 then (if i.val < 106 then (if i.val < 95 then (if i.val < 90 then (if i.val < 87 then (if i.val < 86 then ⟨0, by decide⟩ else ⟨1, by decide⟩) else (if i.val < 88 then ⟨3, by decide⟩ else (if i.val < 89 then ⟨7, by decide⟩ else ⟨12, by decide⟩))) else (if i.val < 92 then (if i.val < 91 then ⟨19, by decide⟩ else ⟨20, by decide⟩) else (if i.val < 93 then ⟨13, by decide⟩ else (if i.val < 94 then ⟨8, by decide⟩ else ⟨4, by decide⟩)))) else (if i.val < 100 then (if i.val < 97 then (if i.val < 96 then ⟨0, by decide⟩ else ⟨1, by decide⟩) else (if i.val < 98 then ⟨0, by decide⟩ else (if i.val < 99 then ⟨0, by decide⟩ else ⟨1, by decide⟩))) else (if i.val < 103 then (if i.val < 101 then ⟨0, by decide⟩ else (if i.val < 102 then ⟨4, by decide⟩ else ⟨8, by decide⟩)) else (if i.val < 104 then ⟨13, by decide⟩ else (if i.val < 105 then ⟨20, by decide⟩ else ⟨21, by decide⟩))))) else (if i.val < 117 then (if i.val < 111 then (if i.val < 108 then (if i.val < 107 then ⟨14, by decide⟩ else ⟨9, by decide⟩) else (if i.val < 109 then ⟨0, by decide⟩ else (if i.val < 110 then ⟨4, by decide⟩ else ⟨3, by decide⟩))) else (if i.val < 114 then (if i.val < 112 then ⟨2, by decide⟩ else (if i.val < 113 then ⟨0, by decide⟩ else ⟨2, by decide⟩)) else (if i.val < 115 then ⟨3, by decide⟩ else (if i.val < 116 then ⟨4, by decide⟩ else ⟨0, by decide⟩)))) else (if i.val < 122 then (if i.val < 119 then (if i.val < 118 then ⟨9, by decide⟩ else ⟨14, by decide⟩) else (if i.val < 120 then ⟨21, by decide⟩ else (if i.val < 121 then ⟨22, by decide⟩ else ⟨15, by decide⟩))) else (if i.val < 125 then (if i.val < 123 then ⟨0, by decide⟩ else (if i.val < 124 then ⟨9, by decide⟩ else ⟨8, by decide⟩)) else (if i.val < 126 then ⟨7, by decide⟩ else (if i.val < 127 then ⟨6, by decide⟩ else ⟨5, by decide⟩)))))) else (if i.val < 149 then (if i.val < 138 then (if i.val < 133 then (if i.val < 130 then (if i.val < 129 then ⟨5, by decide⟩ else ⟨6, by decide⟩) else (if i.val < 131 then ⟨7, by decide⟩ else (if i.val < 132 then ⟨8, by decide⟩ else ⟨9, by decide⟩))) else (if i.val < 135 then (if i.val < 134 then ⟨0, by decide⟩ else ⟨15, by decide⟩) else (if i.val < 136 then ⟨22, by decide⟩ else (if i.val < 137 then ⟨23, by decide⟩ else ⟨0, by decide⟩)))) else (if i.val < 143 then (if i.val < 140 then (if i.val < 139 then ⟨15, by decide⟩ else ⟨14, by decide⟩) else (if i.val < 141 then ⟨13, by decide⟩ else (if i.val < 142 then ⟨12, by decide⟩ else ⟨11, by decide⟩))) else (if i.val < 146 then (if i.val < 144 then ⟨10, by decide⟩ else (if i.val < 145 then ⟨0, by decide⟩ else ⟨10, by decide⟩)) else (if i.val < 147 then ⟨11, by decide⟩ else (if i.val < 148 then ⟨12, by decide⟩ else ⟨13, by decide⟩))))) else (if i.val < 160 then (if i.val < 154 then (if i.val < 151 then (if i.val < 150 then ⟨14, by decide⟩ else ⟨15, by decide⟩) else (if i.val < 152 then ⟨0, by decide⟩ else (if i.val < 153 then ⟨23, by decide⟩ else ⟨0, by decide⟩))) else (if i.val < 157 then (if i.val < 155 then ⟨23, by decide⟩ else (if i.val < 156 then ⟨22, by decide⟩ else ⟨21, by decide⟩)) else (if i.val < 158 then ⟨20, by decide⟩ else (if i.val < 159 then ⟨19, by decide⟩ else ⟨18, by decide⟩)))) else (if i.val < 165 then (if i.val < 162 then (if i.val < 161 then ⟨17, by decide⟩ else ⟨16, by decide⟩) else (if i.val < 163 then ⟨16, by decide⟩ else (if i.val < 164 then ⟨17, by decide⟩ else ⟨18, by decide⟩))) else (if i.val < 168 then (if i.val < 166 then ⟨19, by decide⟩ else (if i.val < 167 then ⟨20, by decide⟩ else ⟨21, by decide⟩)) else (if i.val < 169 then ⟨22, by decide⟩ else (if i.val < 170 then ⟨23, by decide⟩ else ⟨0, by decide⟩))))))))
private def signMode (i : Fin 171) : ℕ :=
  (if i.val < 85 then (if i.val < 42 then (if i.val < 21 then (if i.val < 10 then (if i.val < 5 then (if i.val < 2 then (if i.val < 1 then 0 else 7) else (if i.val < 3 then 4 else (if i.val < 4 then 7 else 0))) else (if i.val < 7 then (if i.val < 6 then 4 else 7) else (if i.val < 8 then 7 else (if i.val < 9 then 4 else 4)))) else (if i.val < 15 then (if i.val < 12 then (if i.val < 11 then 7 else 7) else (if i.val < 13 then 0 else (if i.val < 14 then 4 else 4))) else (if i.val < 18 then (if i.val < 16 then 7 else (if i.val < 17 then 7 else 7)) else (if i.val < 19 then 4 else (if i.val < 20 then 4 else 4))))) else (if i.val < 31 then (if i.val < 26 then (if i.val < 23 then (if i.val < 22 then 7 else 7) else (if i.val < 24 then 7 else (if i.val < 25 then 0 else 4))) else (if i.val < 28 then (if i.val < 27 then 4 else 4) else (if i.val < 29 then 7 else (if i.val < 30 then 7 else 7)))) else (if i.val < 36 then (if i.val < 33 then (if i.val < 32 then 7 else 4) else (if i.val < 34 then 4 else (if i.val < 35 then 4 else 4))) else (if i.val < 39 then (if i.val < 37 then 7 else (if i.val < 38 then 7 else 7)) else (if i.val < 40 then 7 else (if i.val < 41 then 0 else 4)))))) else (if i.val < 63 then (if i.val < 52 then (if i.val < 47 then (if i.val < 44 then (if i.val < 43 then 4 else 4) else (if i.val < 45 then 4 else (if i.val < 46 then 5 else 1))) else (if i.val < 49 then (if i.val < 48 then 7 else 7) else (if i.val < 50 then 7 else (if i.val < 51 then 4 else 4)))) else (if i.val < 57 then (if i.val < 54 then (if i.val < 53 then 4 else 2) else (if i.val < 55 then 8 else (if i.val < 56 then 5 else 5))) else (if i.val < 60 then (if i.val < 58 then 5 else (if i.val < 59 then 1 else 7)) else (if i.val < 61 then 0 else (if i.val < 62 then 4 else 2))))) else (if i.val < 74 then (if i.val < 68 then (if i.val < 65 then (if i.val < 64 then 8 else 8) else (if i.val < 66 then 8 else (if i.val < 67 then 5 else 5))) else (if i.val < 71 then (if i.val < 69 then 5 else (if i.val < 70 then 5 else 5)) else (if i.val < 72 then 1 else (if i.val < 73 then 2 else 8)))) else (if i.val < 79 then (if i.val < 76 then (if i.val < 75 then 8 else 8) else (if i.val < 77 then 8 else (if i.val < 78 then 8 else 5))) else (if i.val < 82 then (if i.val < 80 then 5 else (if i.val < 81 then 5 else 5)) else (if i.val < 83 then 5 else (if i.val < 84 then 2 else 0))))))) else (if i.val < 128 then (if i.val < 106 then (if i.val < 95 then (if i.val < 90 then (if i.val < 87 then (if i.val < 86 then 1 else 8) else (if i.val < 88 then 8 else (if i.val < 89 then 8 else 8))) else (if i.val < 92 then (if i.val < 91 then 8 else 5) else (if i.val < 93 then 5 else (if i.val < 94 then 5 else 5)))) else (if i.val < 100 then (if i.val < 97 then (if i.val < 96 then 2 else 6) else (if i.val < 98 then 6 else (if i.val < 99 then 3 else 3))) else (if i.val < 103 then (if i.val < 101 then 1 else (if i.val < 102 then 8 else 8)) else (if i.val < 104 then 8 else (if i.val < 105 then 8 else 5))))) else (if i.val < 117 then (if i.val < 111 then (if i.val < 108 then (if i.val < 107 then 5 else 5) else (if i.val < 109 then 2 else (if i.val < 110 then 6 else 6))) else (if i.val < 114 then (if i.val < 112 then 6 else (if i.val < 113 then 0 else 3)) else (if i.val < 115 then 3 else (if i.val < 116 then 3 else 1)))) else (if i.val < 122 then (if i.val < 119 then (if i.val < 118 then 8 else 8) else (if i.val < 120 then 8 else (if i.val < 121 then 5 else 5))) else (if i.val < 125 then (if i.val < 123 then 2 else (if i.val < 124 then 6 else 6)) else (if i.val < 126 then 6 else (if i.val < 127 then 6 else 6)))))) else (if i.val < 149 then (if i.val < 138 then (if i.val < 133 then (if i.val < 130 then (if i.val < 129 then 3 else 3) else (if i.val < 131 then 3 else (if i.val < 132 then 3 else 3))) else (if i.val < 135 then (if i.val < 134 then 1 else 8) else (if i.val < 136 then 8 else (if i.val < 137 then 5 else 2)))) else (if i.val < 143 then (if i.val < 140 then (if i.val < 139 then 6 else 6) else (if i.val < 141 then 6 else (if i.val < 142 then 6 else 6))) else (if i.val < 146 then (if i.val < 144 then 6 else (if i.val < 145 then 0 else 3)) else (if i.val < 147 then 3 else (if i.val < 148 then 3 else 3))))) else (if i.val < 160 then (if i.val < 154 then (if i.val < 151 then (if i.val < 150 then 3 else 3) else (if i.val < 152 then 1 else (if i.val < 153 then 8 else 2))) else (if i.val < 157 then (if i.val < 155 then 6 else (if i.val < 156 then 6 else 6)) else (if i.val < 158 then 6 else (if i.val < 159 then 6 else 6)))) else (if i.val < 165 then (if i.val < 162 then (if i.val < 161 then 6 else 6) else (if i.val < 163 then 3 else (if i.val < 164 then 3 else 3))) else (if i.val < 168 then (if i.val < 166 then 3 else (if i.val < 167 then 3 else 3)) else (if i.val < 169 then 3 else (if i.val < 170 then 3 else 1))))))))
private lemma sign_cover : ∀ i : Fin 171,
    let a := signRep (signK i)
    (signMode i = 0 ∧ tau i = i) ∨
    (signMode i = 1 ∧ tau (rho i) = rho i) ∨
    (signMode i = 2 ∧ tau (rho (rho i)) = rho (rho i)) ∨
    (signMode i = 3 ∧ i = a) ∨
    (signMode i = 4 ∧ i = rho a) ∨
    (signMode i = 5 ∧ i = rho (rho a)) ∨
    (signMode i = 6 ∧ i = tau a) ∨
    (signMode i = 7 ∧ i = tau (rho a)) ∨
    (signMode i = 8 ∧ i = tau (rho (rho a))) :=
  forall_fin171 _ (by decide)

private lemma D_inj_on_V_sign (v : Fin 171 → ℚ) (hv : v ∈ V_sign) (hD : D_op v = 0) : v = 0 := by
  have hR : ∀ x, v (rho x) = v x := fun x => congrFun hv.1 x
  have hS : ∀ x, v (tau x) = -v x := fun x => congrFun hv.2 x
  have hDv : ∀ x, D_apply v x = 0 := fun x => congrFun hD x
  have hz0 : v ⟨169, by decide⟩ = 0 := by
    have heq := hDv ⟨0, by decide⟩
    have hdpos : dPos ⟨0, by decide⟩ = [⟨1, by decide⟩] := by decide
    have hdneg : dNeg ⟨0, by decide⟩ = [⟨2, by decide⟩] := by decide
    rw [D_apply, hdpos, hdneg] at heq
    simp only [List.map, List.sum_cons, List.sum_nil] at heq
    have hn0 : v ⟨1, by decide⟩ = -v ⟨169, by decide⟩ := (hS ⟨2, by decide⟩).trans (congrArg Neg.neg (hR ⟨169, by decide⟩))
    have hn1 : v ⟨2, by decide⟩ = v ⟨169, by decide⟩ := hR ⟨169, by decide⟩
    linarith
  have hz1 : v ⟨168, by decide⟩ = 0 := by
    have heq := hDv ⟨1, by decide⟩
    have hdpos : dPos ⟨1, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩] := by decide
    have hdneg : dNeg ⟨1, by decide⟩ = [⟨0, by decide⟩, ⟨4, by decide⟩] := by decide
    rw [D_apply, hdpos, hdneg] at heq
    simp only [List.map, List.sum_cons, List.sum_nil] at heq
    have hn0 : v ⟨2, by decide⟩ = 0 := (hR ⟨169, by decide⟩).trans hz0
    have hn1 : v ⟨3, by decide⟩ = -v ⟨168, by decide⟩ := (hS ⟨5, by decide⟩).trans (congrArg Neg.neg (hR ⟨168, by decide⟩))
    have hn2 : v ⟨0, by decide⟩ = 0 := v_zero_tau v hS ⟨0, by decide⟩ (by decide)
    have hn3 : v ⟨4, by decide⟩ = 0 := v_zero_tau v hS ⟨4, by decide⟩ (by decide)
    linarith
  have hz2 : v ⟨150, by decide⟩ = 0 := by
    have heq := hDv ⟨4, by decide⟩
    have hdpos : dPos ⟨4, by decide⟩ = [⟨5, by decide⟩, ⟨7, by decide⟩, ⟨1, by decide⟩] := by decide
    have hdneg : dNeg ⟨4, by decide⟩ = [⟨3, by decide⟩, ⟨2, by decide⟩, ⟨8, by decide⟩] := by decide
    rw [D_apply, hdpos, hdneg] at heq
    simp only [List.map, List.sum_cons, List.sum_nil] at heq
    have hn0 : v ⟨5, by decide⟩ = 0 := (hR ⟨168, by decide⟩).trans hz1
    have hn1 : v ⟨7, by decide⟩ = -v ⟨150, by decide⟩ := (hS ⟨8, by decide⟩).trans (congrArg Neg.neg (hR ⟨150, by decide⟩))
    have hn2 : v ⟨1, by decide⟩ = 0 := ((hS ⟨2, by decide⟩).trans (congrArg Neg.neg (hR ⟨169, by decide⟩))).trans (by rw [hz0, neg_zero])
    have hn3 : v ⟨3, by decide⟩ = 0 := ((hS ⟨5, by decide⟩).trans (congrArg Neg.neg (hR ⟨168, by decide⟩))).trans (by rw [hz1, neg_zero])
    have hn4 : v ⟨2, by decide⟩ = 0 := (hR ⟨169, by decide⟩).trans hz0
    have hn5 : v ⟨8, by decide⟩ = v ⟨150, by decide⟩ := hR ⟨150, by decide⟩
    linarith
  have hz3 : v ⟨167, by decide⟩ = 0 := by
    have heq := hDv ⟨3, by decide⟩
    have hdpos : dPos ⟨3, by decide⟩ = [⟨4, by decide⟩, ⟨6, by decide⟩] := by decide
    have hdneg : dNeg ⟨3, by decide⟩ = [⟨1, by decide⟩, ⟨7, by decide⟩] := by decide
    rw [D_apply, hdpos, hdneg] at heq
    simp only [List.map, List.sum_cons, List.sum_nil] at heq
    have hn0 : v ⟨4, by decide⟩ = 0 := v_zero_tau v hS ⟨4, by decide⟩ (by decide)
    have hn1 : v ⟨6, by decide⟩ = -v ⟨167, by decide⟩ := (hS ⟨9, by decide⟩).trans (congrArg Neg.neg (hR ⟨167, by decide⟩))
    have hn2 : v ⟨1, by decide⟩ = 0 := ((hS ⟨2, by decide⟩).trans (congrArg Neg.neg (hR ⟨169, by decide⟩))).trans (by rw [hz0, neg_zero])
    have hn3 : v ⟨7, by decide⟩ = 0 := ((hS ⟨8, by decide⟩).trans (congrArg Neg.neg (hR ⟨150, by decide⟩))).trans (by rw [hz2, neg_zero])
    linarith
  have hz4 : v ⟨149, by decide⟩ = 0 := by
    have heq := hDv ⟨7, by decide⟩
    have hdpos : dPos ⟨7, by decide⟩ = [⟨8, by decide⟩, ⟨11, by decide⟩, ⟨3, by decide⟩] := by decide
    have hdneg : dNeg ⟨7, by decide⟩ = [⟨6, by decide⟩, ⟨4, by decide⟩, ⟨12, by decide⟩] := by decide
    rw [D_apply, hdpos, hdneg] at heq
    simp only [List.map, List.sum_cons, List.sum_nil] at heq
    have hn0 : v ⟨8, by decide⟩ = 0 := (hR ⟨150, by decide⟩).trans hz2
    have hn1 : v ⟨11, by decide⟩ = -v ⟨149, by decide⟩ := (hS ⟨13, by decide⟩).trans (congrArg Neg.neg (hR ⟨149, by decide⟩))
    have hn2 : v ⟨3, by decide⟩ = 0 := ((hS ⟨5, by decide⟩).trans (congrArg Neg.neg (hR ⟨168, by decide⟩))).trans (by rw [hz1, neg_zero])
    have hn3 : v ⟨6, by decide⟩ = 0 := ((hS ⟨9, by decide⟩).trans (congrArg Neg.neg (hR ⟨167, by decide⟩))).trans (by rw [hz3, neg_zero])
    have hn4 : v ⟨4, by decide⟩ = 0 := v_zero_tau v hS ⟨4, by decide⟩ (by decide)
    have hn5 : v ⟨12, by decide⟩ = 0 := v_zero_tau v hS ⟨12, by decide⟩ (by decide)
    linarith
  have hz5 : v ⟨166, by decide⟩ = 0 := by
    have heq := hDv ⟨6, by decide⟩
    have hdpos : dPos ⟨6, by decide⟩ = [⟨7, by decide⟩, ⟨10, by decide⟩] := by decide
    have hdneg : dNeg ⟨6, by decide⟩ = [⟨3, by decide⟩, ⟨11, by decide⟩] := by decide
    rw [D_apply, hdpos, hdneg] at heq
    simp only [List.map, List.sum_cons, List.sum_nil] at heq
    have hn0 : v ⟨7, by decide⟩ = 0 := ((hS ⟨8, by decide⟩).trans (congrArg Neg.neg (hR ⟨150, by decide⟩))).trans (by rw [hz2, neg_zero])
    have hn1 : v ⟨10, by decide⟩ = -v ⟨166, by decide⟩ := (hS ⟨14, by decide⟩).trans (congrArg Neg.neg (hR ⟨166, by decide⟩))
    have hn2 : v ⟨3, by decide⟩ = 0 := ((hS ⟨5, by decide⟩).trans (congrArg Neg.neg (hR ⟨168, by decide⟩))).trans (by rw [hz1, neg_zero])
    have hn3 : v ⟨11, by decide⟩ = 0 := ((hS ⟨13, by decide⟩).trans (congrArg Neg.neg (hR ⟨149, by decide⟩))).trans (by rw [hz4, neg_zero])
    linarith
  have hz6 : v ⟨132, by decide⟩ = 0 := by
    have heq := hDv ⟨12, by decide⟩
    have hdpos : dPos ⟨12, by decide⟩ = [⟨13, by decide⟩, ⟨17, by decide⟩, ⟨7, by decide⟩] := by decide
    have hdneg : dNeg ⟨12, by decide⟩ = [⟨11, by decide⟩, ⟨8, by decide⟩, ⟨18, by decide⟩] := by decide
    rw [D_apply, hdpos, hdneg] at heq
    simp only [List.map, List.sum_cons, List.sum_nil] at heq
    have hn0 : v ⟨13, by decide⟩ = 0 := (hR ⟨149, by decide⟩).trans hz4
    have hn1 : v ⟨17, by decide⟩ = -v ⟨132, by decide⟩ := (hS ⟨18, by decide⟩).trans (congrArg Neg.neg (hR ⟨132, by decide⟩))
    have hn2 : v ⟨7, by decide⟩ = 0 := ((hS ⟨8, by decide⟩).trans (congrArg Neg.neg (hR ⟨150, by decide⟩))).trans (by rw [hz2, neg_zero])
    have hn3 : v ⟨11, by decide⟩ = 0 := ((hS ⟨13, by decide⟩).trans (congrArg Neg.neg (hR ⟨149, by decide⟩))).trans (by rw [hz4, neg_zero])
    have hn4 : v ⟨8, by decide⟩ = 0 := (hR ⟨150, by decide⟩).trans hz2
    have hn5 : v ⟨18, by decide⟩ = v ⟨132, by decide⟩ := hR ⟨132, by decide⟩
    linarith
  have hz7 : v ⟨148, by decide⟩ = 0 := by
    have heq := hDv ⟨11, by decide⟩
    have hdpos : dPos ⟨11, by decide⟩ = [⟨12, by decide⟩, ⟨16, by decide⟩, ⟨6, by decide⟩] := by decide
    have hdneg : dNeg ⟨11, by decide⟩ = [⟨10, by decide⟩, ⟨7, by decide⟩, ⟨17, by decide⟩] := by decide
    rw [D_apply, hdpos, hdneg] at heq
    simp only [List.map, List.sum_cons, List.sum_nil] at heq
    have hn0 : v ⟨12, by decide⟩ = 0 := v_zero_tau v hS ⟨12, by decide⟩ (by decide)
    have hn1 : v ⟨16, by decide⟩ = -v ⟨148, by decide⟩ := (hS ⟨19, by decide⟩).trans (congrArg Neg.neg (hR ⟨148, by decide⟩))
    have hn2 : v ⟨6, by decide⟩ = 0 := ((hS ⟨9, by decide⟩).trans (congrArg Neg.neg (hR ⟨167, by decide⟩))).trans (by rw [hz3, neg_zero])
    have hn3 : v ⟨10, by decide⟩ = 0 := ((hS ⟨14, by decide⟩).trans (congrArg Neg.neg (hR ⟨166, by decide⟩))).trans (by rw [hz5, neg_zero])
    have hn4 : v ⟨7, by decide⟩ = 0 := ((hS ⟨8, by decide⟩).trans (congrArg Neg.neg (hR ⟨150, by decide⟩))).trans (by rw [hz2, neg_zero])
    have hn5 : v ⟨17, by decide⟩ = 0 := ((hS ⟨18, by decide⟩).trans (congrArg Neg.neg (hR ⟨132, by decide⟩))).trans (by rw [hz6, neg_zero])
    linarith
  have hz8 : v ⟨165, by decide⟩ = 0 := by
    have heq := hDv ⟨10, by decide⟩
    have hdpos : dPos ⟨10, by decide⟩ = [⟨11, by decide⟩, ⟨15, by decide⟩] := by decide
    have hdneg : dNeg ⟨10, by decide⟩ = [⟨6, by decide⟩, ⟨16, by decide⟩] := by decide
    rw [D_apply, hdpos, hdneg] at heq
    simp only [List.map, List.sum_cons, List.sum_nil] at heq
    have hn0 : v ⟨11, by decide⟩ = 0 := ((hS ⟨13, by decide⟩).trans (congrArg Neg.neg (hR ⟨149, by decide⟩))).trans (by rw [hz4, neg_zero])
    have hn1 : v ⟨15, by decide⟩ = -v ⟨165, by decide⟩ := (hS ⟨20, by decide⟩).trans (congrArg Neg.neg (hR ⟨165, by decide⟩))
    have hn2 : v ⟨6, by decide⟩ = 0 := ((hS ⟨9, by decide⟩).trans (congrArg Neg.neg (hR ⟨167, by decide⟩))).trans (by rw [hz3, neg_zero])
    have hn3 : v ⟨16, by decide⟩ = 0 := ((hS ⟨19, by decide⟩).trans (congrArg Neg.neg (hR ⟨148, by decide⟩))).trans (by rw [hz7, neg_zero])
    linarith
  have hz9 : v ⟨131, by decide⟩ = 0 := by
    have heq := hDv ⟨17, by decide⟩
    have hdpos : dPos ⟨17, by decide⟩ = [⟨18, by decide⟩, ⟨23, by decide⟩, ⟨11, by decide⟩] := by decide
    have hdneg : dNeg ⟨17, by decide⟩ = [⟨16, by decide⟩, ⟨12, by decide⟩, ⟨24, by decide⟩] := by decide
    rw [D_apply, hdpos, hdneg] at heq
    simp only [List.map, List.sum_cons, List.sum_nil] at heq
    have hn0 : v ⟨18, by decide⟩ = 0 := (hR ⟨132, by decide⟩).trans hz6
    have hn1 : v ⟨23, by decide⟩ = -v ⟨131, by decide⟩ := (hS ⟨25, by decide⟩).trans (congrArg Neg.neg (hR ⟨131, by decide⟩))
    have hn2 : v ⟨11, by decide⟩ = 0 := ((hS ⟨13, by decide⟩).trans (congrArg Neg.neg (hR ⟨149, by decide⟩))).trans (by rw [hz4, neg_zero])
    have hn3 : v ⟨16, by decide⟩ = 0 := ((hS ⟨19, by decide⟩).trans (congrArg Neg.neg (hR ⟨148, by decide⟩))).trans (by rw [hz7, neg_zero])
    have hn4 : v ⟨12, by decide⟩ = 0 := v_zero_tau v hS ⟨12, by decide⟩ (by decide)
    have hn5 : v ⟨24, by decide⟩ = 0 := v_zero_tau v hS ⟨24, by decide⟩ (by decide)
    linarith
  have hz10 : v ⟨147, by decide⟩ = 0 := by
    have heq := hDv ⟨16, by decide⟩
    have hdpos : dPos ⟨16, by decide⟩ = [⟨17, by decide⟩, ⟨22, by decide⟩, ⟨10, by decide⟩] := by decide
    have hdneg : dNeg ⟨16, by decide⟩ = [⟨15, by decide⟩, ⟨11, by decide⟩, ⟨23, by decide⟩] := by decide
    rw [D_apply, hdpos, hdneg] at heq
    simp only [List.map, List.sum_cons, List.sum_nil] at heq
    have hn0 : v ⟨17, by decide⟩ = 0 := ((hS ⟨18, by decide⟩).trans (congrArg Neg.neg (hR ⟨132, by decide⟩))).trans (by rw [hz6, neg_zero])
    have hn1 : v ⟨22, by decide⟩ = -v ⟨147, by decide⟩ := (hS ⟨26, by decide⟩).trans (congrArg Neg.neg (hR ⟨147, by decide⟩))
    have hn2 : v ⟨10, by decide⟩ = 0 := ((hS ⟨14, by decide⟩).trans (congrArg Neg.neg (hR ⟨166, by decide⟩))).trans (by rw [hz5, neg_zero])
    have hn3 : v ⟨15, by decide⟩ = 0 := ((hS ⟨20, by decide⟩).trans (congrArg Neg.neg (hR ⟨165, by decide⟩))).trans (by rw [hz8, neg_zero])
    have hn4 : v ⟨11, by decide⟩ = 0 := ((hS ⟨13, by decide⟩).trans (congrArg Neg.neg (hR ⟨149, by decide⟩))).trans (by rw [hz4, neg_zero])
    have hn5 : v ⟨23, by decide⟩ = 0 := ((hS ⟨25, by decide⟩).trans (congrArg Neg.neg (hR ⟨131, by decide⟩))).trans (by rw [hz9, neg_zero])
    linarith
  have hz11 : v ⟨164, by decide⟩ = 0 := by
    have heq := hDv ⟨15, by decide⟩
    have hdpos : dPos ⟨15, by decide⟩ = [⟨16, by decide⟩, ⟨21, by decide⟩] := by decide
    have hdneg : dNeg ⟨15, by decide⟩ = [⟨10, by decide⟩, ⟨22, by decide⟩] := by decide
    rw [D_apply, hdpos, hdneg] at heq
    simp only [List.map, List.sum_cons, List.sum_nil] at heq
    have hn0 : v ⟨16, by decide⟩ = 0 := ((hS ⟨19, by decide⟩).trans (congrArg Neg.neg (hR ⟨148, by decide⟩))).trans (by rw [hz7, neg_zero])
    have hn1 : v ⟨21, by decide⟩ = -v ⟨164, by decide⟩ := (hS ⟨27, by decide⟩).trans (congrArg Neg.neg (hR ⟨164, by decide⟩))
    have hn2 : v ⟨10, by decide⟩ = 0 := ((hS ⟨14, by decide⟩).trans (congrArg Neg.neg (hR ⟨166, by decide⟩))).trans (by rw [hz5, neg_zero])
    have hn3 : v ⟨22, by decide⟩ = 0 := ((hS ⟨26, by decide⟩).trans (congrArg Neg.neg (hR ⟨147, by decide⟩))).trans (by rw [hz10, neg_zero])
    linarith
  have hz12 : v ⟨115, by decide⟩ = 0 := by
    have heq := hDv ⟨24, by decide⟩
    have hdpos : dPos ⟨24, by decide⟩ = [⟨25, by decide⟩, ⟨31, by decide⟩, ⟨17, by decide⟩] := by decide
    have hdneg : dNeg ⟨24, by decide⟩ = [⟨23, by decide⟩, ⟨18, by decide⟩, ⟨32, by decide⟩] := by decide
    rw [D_apply, hdpos, hdneg] at heq
    simp only [List.map, List.sum_cons, List.sum_nil] at heq
    have hn0 : v ⟨25, by decide⟩ = 0 := (hR ⟨131, by decide⟩).trans hz9
    have hn1 : v ⟨31, by decide⟩ = -v ⟨115, by decide⟩ := (hS ⟨32, by decide⟩).trans (congrArg Neg.neg (hR ⟨115, by decide⟩))
    have hn2 : v ⟨17, by decide⟩ = 0 := ((hS ⟨18, by decide⟩).trans (congrArg Neg.neg (hR ⟨132, by decide⟩))).trans (by rw [hz6, neg_zero])
    have hn3 : v ⟨23, by decide⟩ = 0 := ((hS ⟨25, by decide⟩).trans (congrArg Neg.neg (hR ⟨131, by decide⟩))).trans (by rw [hz9, neg_zero])
    have hn4 : v ⟨18, by decide⟩ = 0 := (hR ⟨132, by decide⟩).trans hz6
    have hn5 : v ⟨32, by decide⟩ = v ⟨115, by decide⟩ := hR ⟨115, by decide⟩
    linarith
  have hz13 : v ⟨130, by decide⟩ = 0 := by
    have heq := hDv ⟨23, by decide⟩
    have hdpos : dPos ⟨23, by decide⟩ = [⟨24, by decide⟩, ⟨30, by decide⟩, ⟨16, by decide⟩] := by decide
    have hdneg : dNeg ⟨23, by decide⟩ = [⟨22, by decide⟩, ⟨17, by decide⟩, ⟨31, by decide⟩] := by decide
    rw [D_apply, hdpos, hdneg] at heq
    simp only [List.map, List.sum_cons, List.sum_nil] at heq
    have hn0 : v ⟨24, by decide⟩ = 0 := v_zero_tau v hS ⟨24, by decide⟩ (by decide)
    have hn1 : v ⟨30, by decide⟩ = -v ⟨130, by decide⟩ := (hS ⟨33, by decide⟩).trans (congrArg Neg.neg (hR ⟨130, by decide⟩))
    have hn2 : v ⟨16, by decide⟩ = 0 := ((hS ⟨19, by decide⟩).trans (congrArg Neg.neg (hR ⟨148, by decide⟩))).trans (by rw [hz7, neg_zero])
    have hn3 : v ⟨22, by decide⟩ = 0 := ((hS ⟨26, by decide⟩).trans (congrArg Neg.neg (hR ⟨147, by decide⟩))).trans (by rw [hz10, neg_zero])
    have hn4 : v ⟨17, by decide⟩ = 0 := ((hS ⟨18, by decide⟩).trans (congrArg Neg.neg (hR ⟨132, by decide⟩))).trans (by rw [hz6, neg_zero])
    have hn5 : v ⟨31, by decide⟩ = 0 := ((hS ⟨32, by decide⟩).trans (congrArg Neg.neg (hR ⟨115, by decide⟩))).trans (by rw [hz12, neg_zero])
    linarith
  have hz14 : v ⟨146, by decide⟩ = 0 := by
    have heq := hDv ⟨22, by decide⟩
    have hdpos : dPos ⟨22, by decide⟩ = [⟨23, by decide⟩, ⟨29, by decide⟩, ⟨15, by decide⟩] := by decide
    have hdneg : dNeg ⟨22, by decide⟩ = [⟨21, by decide⟩, ⟨16, by decide⟩, ⟨30, by decide⟩] := by decide
    rw [D_apply, hdpos, hdneg] at heq
    simp only [List.map, List.sum_cons, List.sum_nil] at heq
    have hn0 : v ⟨23, by decide⟩ = 0 := ((hS ⟨25, by decide⟩).trans (congrArg Neg.neg (hR ⟨131, by decide⟩))).trans (by rw [hz9, neg_zero])
    have hn1 : v ⟨29, by decide⟩ = -v ⟨146, by decide⟩ := (hS ⟨34, by decide⟩).trans (congrArg Neg.neg (hR ⟨146, by decide⟩))
    have hn2 : v ⟨15, by decide⟩ = 0 := ((hS ⟨20, by decide⟩).trans (congrArg Neg.neg (hR ⟨165, by decide⟩))).trans (by rw [hz8, neg_zero])
    have hn3 : v ⟨21, by decide⟩ = 0 := ((hS ⟨27, by decide⟩).trans (congrArg Neg.neg (hR ⟨164, by decide⟩))).trans (by rw [hz11, neg_zero])
    have hn4 : v ⟨16, by decide⟩ = 0 := ((hS ⟨19, by decide⟩).trans (congrArg Neg.neg (hR ⟨148, by decide⟩))).trans (by rw [hz7, neg_zero])
    have hn5 : v ⟨30, by decide⟩ = 0 := ((hS ⟨33, by decide⟩).trans (congrArg Neg.neg (hR ⟨130, by decide⟩))).trans (by rw [hz13, neg_zero])
    linarith
  have hz15 : v ⟨163, by decide⟩ = 0 := by
    have heq := hDv ⟨21, by decide⟩
    have hdpos : dPos ⟨21, by decide⟩ = [⟨22, by decide⟩, ⟨28, by decide⟩] := by decide
    have hdneg : dNeg ⟨21, by decide⟩ = [⟨15, by decide⟩, ⟨29, by decide⟩] := by decide
    rw [D_apply, hdpos, hdneg] at heq
    simp only [List.map, List.sum_cons, List.sum_nil] at heq
    have hn0 : v ⟨22, by decide⟩ = 0 := ((hS ⟨26, by decide⟩).trans (congrArg Neg.neg (hR ⟨147, by decide⟩))).trans (by rw [hz10, neg_zero])
    have hn1 : v ⟨28, by decide⟩ = -v ⟨163, by decide⟩ := (hS ⟨35, by decide⟩).trans (congrArg Neg.neg (hR ⟨163, by decide⟩))
    have hn2 : v ⟨15, by decide⟩ = 0 := ((hS ⟨20, by decide⟩).trans (congrArg Neg.neg (hR ⟨165, by decide⟩))).trans (by rw [hz8, neg_zero])
    have hn3 : v ⟨29, by decide⟩ = 0 := ((hS ⟨34, by decide⟩).trans (congrArg Neg.neg (hR ⟨146, by decide⟩))).trans (by rw [hz14, neg_zero])
    linarith
  have hz16 : v ⟨114, by decide⟩ = 0 := by
    have heq := hDv ⟨31, by decide⟩
    have hdpos : dPos ⟨31, by decide⟩ = [⟨32, by decide⟩, ⟨39, by decide⟩, ⟨23, by decide⟩] := by decide
    have hdneg : dNeg ⟨31, by decide⟩ = [⟨30, by decide⟩, ⟨24, by decide⟩, ⟨40, by decide⟩] := by decide
    rw [D_apply, hdpos, hdneg] at heq
    simp only [List.map, List.sum_cons, List.sum_nil] at heq
    have hn0 : v ⟨32, by decide⟩ = 0 := (hR ⟨115, by decide⟩).trans hz12
    have hn1 : v ⟨39, by decide⟩ = -v ⟨114, by decide⟩ := (hS ⟨41, by decide⟩).trans (congrArg Neg.neg (hR ⟨114, by decide⟩))
    have hn2 : v ⟨23, by decide⟩ = 0 := ((hS ⟨25, by decide⟩).trans (congrArg Neg.neg (hR ⟨131, by decide⟩))).trans (by rw [hz9, neg_zero])
    have hn3 : v ⟨30, by decide⟩ = 0 := ((hS ⟨33, by decide⟩).trans (congrArg Neg.neg (hR ⟨130, by decide⟩))).trans (by rw [hz13, neg_zero])
    have hn4 : v ⟨24, by decide⟩ = 0 := v_zero_tau v hS ⟨24, by decide⟩ (by decide)
    have hn5 : v ⟨40, by decide⟩ = 0 := v_zero_tau v hS ⟨40, by decide⟩ (by decide)
    linarith
  have hz17 : v ⟨129, by decide⟩ = 0 := by
    have heq := hDv ⟨30, by decide⟩
    have hdpos : dPos ⟨30, by decide⟩ = [⟨31, by decide⟩, ⟨38, by decide⟩, ⟨22, by decide⟩] := by decide
    have hdneg : dNeg ⟨30, by decide⟩ = [⟨29, by decide⟩, ⟨23, by decide⟩, ⟨39, by decide⟩] := by decide
    rw [D_apply, hdpos, hdneg] at heq
    simp only [List.map, List.sum_cons, List.sum_nil] at heq
    have hn0 : v ⟨31, by decide⟩ = 0 := ((hS ⟨32, by decide⟩).trans (congrArg Neg.neg (hR ⟨115, by decide⟩))).trans (by rw [hz12, neg_zero])
    have hn1 : v ⟨38, by decide⟩ = -v ⟨129, by decide⟩ := (hS ⟨42, by decide⟩).trans (congrArg Neg.neg (hR ⟨129, by decide⟩))
    have hn2 : v ⟨22, by decide⟩ = 0 := ((hS ⟨26, by decide⟩).trans (congrArg Neg.neg (hR ⟨147, by decide⟩))).trans (by rw [hz10, neg_zero])
    have hn3 : v ⟨29, by decide⟩ = 0 := ((hS ⟨34, by decide⟩).trans (congrArg Neg.neg (hR ⟨146, by decide⟩))).trans (by rw [hz14, neg_zero])
    have hn4 : v ⟨23, by decide⟩ = 0 := ((hS ⟨25, by decide⟩).trans (congrArg Neg.neg (hR ⟨131, by decide⟩))).trans (by rw [hz9, neg_zero])
    have hn5 : v ⟨39, by decide⟩ = 0 := ((hS ⟨41, by decide⟩).trans (congrArg Neg.neg (hR ⟨114, by decide⟩))).trans (by rw [hz16, neg_zero])
    linarith
  have hz18 : v ⟨145, by decide⟩ = 0 := by
    have heq := hDv ⟨29, by decide⟩
    have hdpos : dPos ⟨29, by decide⟩ = [⟨30, by decide⟩, ⟨37, by decide⟩, ⟨21, by decide⟩] := by decide
    have hdneg : dNeg ⟨29, by decide⟩ = [⟨28, by decide⟩, ⟨22, by decide⟩, ⟨38, by decide⟩] := by decide
    rw [D_apply, hdpos, hdneg] at heq
    simp only [List.map, List.sum_cons, List.sum_nil] at heq
    have hn0 : v ⟨30, by decide⟩ = 0 := ((hS ⟨33, by decide⟩).trans (congrArg Neg.neg (hR ⟨130, by decide⟩))).trans (by rw [hz13, neg_zero])
    have hn1 : v ⟨37, by decide⟩ = -v ⟨145, by decide⟩ := (hS ⟨43, by decide⟩).trans (congrArg Neg.neg (hR ⟨145, by decide⟩))
    have hn2 : v ⟨21, by decide⟩ = 0 := ((hS ⟨27, by decide⟩).trans (congrArg Neg.neg (hR ⟨164, by decide⟩))).trans (by rw [hz11, neg_zero])
    have hn3 : v ⟨28, by decide⟩ = 0 := ((hS ⟨35, by decide⟩).trans (congrArg Neg.neg (hR ⟨163, by decide⟩))).trans (by rw [hz15, neg_zero])
    have hn4 : v ⟨22, by decide⟩ = 0 := ((hS ⟨26, by decide⟩).trans (congrArg Neg.neg (hR ⟨147, by decide⟩))).trans (by rw [hz10, neg_zero])
    have hn5 : v ⟨38, by decide⟩ = 0 := ((hS ⟨42, by decide⟩).trans (congrArg Neg.neg (hR ⟨129, by decide⟩))).trans (by rw [hz17, neg_zero])
    linarith
  have hz19 : v ⟨162, by decide⟩ = 0 := by
    have heq := hDv ⟨28, by decide⟩
    have hdpos : dPos ⟨28, by decide⟩ = [⟨29, by decide⟩, ⟨36, by decide⟩] := by decide
    have hdneg : dNeg ⟨28, by decide⟩ = [⟨21, by decide⟩, ⟨37, by decide⟩] := by decide
    rw [D_apply, hdpos, hdneg] at heq
    simp only [List.map, List.sum_cons, List.sum_nil] at heq
    have hn0 : v ⟨29, by decide⟩ = 0 := ((hS ⟨34, by decide⟩).trans (congrArg Neg.neg (hR ⟨146, by decide⟩))).trans (by rw [hz14, neg_zero])
    have hn1 : v ⟨36, by decide⟩ = -v ⟨162, by decide⟩ := (hS ⟨44, by decide⟩).trans (congrArg Neg.neg (hR ⟨162, by decide⟩))
    have hn2 : v ⟨21, by decide⟩ = 0 := ((hS ⟨27, by decide⟩).trans (congrArg Neg.neg (hR ⟨164, by decide⟩))).trans (by rw [hz11, neg_zero])
    have hn3 : v ⟨37, by decide⟩ = 0 := ((hS ⟨43, by decide⟩).trans (congrArg Neg.neg (hR ⟨145, by decide⟩))).trans (by rw [hz18, neg_zero])
    linarith
  have hz20 : v ⟨128, by decide⟩ = 0 := by
    have heq := hDv ⟨37, by decide⟩
    have hdpos : dPos ⟨37, by decide⟩ = [⟨38, by decide⟩, ⟨46, by decide⟩, ⟨28, by decide⟩] := by decide
    have hdneg : dNeg ⟨37, by decide⟩ = [⟨36, by decide⟩, ⟨29, by decide⟩, ⟨47, by decide⟩] := by decide
    rw [D_apply, hdpos, hdneg] at heq
    simp only [List.map, List.sum_cons, List.sum_nil] at heq
    have hn0 : v ⟨38, by decide⟩ = 0 := ((hS ⟨42, by decide⟩).trans (congrArg Neg.neg (hR ⟨129, by decide⟩))).trans (by rw [hz17, neg_zero])
    have hn1 : v ⟨46, by decide⟩ = 0 := v_zero_tau_rho v hR hS ⟨46, by decide⟩ (by decide)
    have hn2 : v ⟨28, by decide⟩ = 0 := ((hS ⟨35, by decide⟩).trans (congrArg Neg.neg (hR ⟨163, by decide⟩))).trans (by rw [hz15, neg_zero])
    have hn3 : v ⟨36, by decide⟩ = 0 := ((hS ⟨44, by decide⟩).trans (congrArg Neg.neg (hR ⟨162, by decide⟩))).trans (by rw [hz19, neg_zero])
    have hn4 : v ⟨29, by decide⟩ = 0 := ((hS ⟨34, by decide⟩).trans (congrArg Neg.neg (hR ⟨146, by decide⟩))).trans (by rw [hz14, neg_zero])
    have hn5 : v ⟨47, by decide⟩ = -v ⟨128, by decide⟩ := (hS ⟨52, by decide⟩).trans (congrArg Neg.neg (hR ⟨128, by decide⟩))
    linarith
  have hz21 : v ⟨113, by decide⟩ = 0 := by
    have heq := hDv ⟨38, by decide⟩
    have hdpos : dPos ⟨38, by decide⟩ = [⟨39, by decide⟩, ⟨47, by decide⟩, ⟨29, by decide⟩] := by decide
    have hdneg : dNeg ⟨38, by decide⟩ = [⟨37, by decide⟩, ⟨30, by decide⟩, ⟨48, by decide⟩] := by decide
    rw [D_apply, hdpos, hdneg] at heq
    simp only [List.map, List.sum_cons, List.sum_nil] at heq
    have hn0 : v ⟨39, by decide⟩ = 0 := ((hS ⟨41, by decide⟩).trans (congrArg Neg.neg (hR ⟨114, by decide⟩))).trans (by rw [hz16, neg_zero])
    have hn1 : v ⟨47, by decide⟩ = 0 := ((hS ⟨52, by decide⟩).trans (congrArg Neg.neg (hR ⟨128, by decide⟩))).trans (by rw [hz20, neg_zero])
    have hn2 : v ⟨29, by decide⟩ = 0 := ((hS ⟨34, by decide⟩).trans (congrArg Neg.neg (hR ⟨146, by decide⟩))).trans (by rw [hz14, neg_zero])
    have hn3 : v ⟨37, by decide⟩ = 0 := ((hS ⟨43, by decide⟩).trans (congrArg Neg.neg (hR ⟨145, by decide⟩))).trans (by rw [hz18, neg_zero])
    have hn4 : v ⟨30, by decide⟩ = 0 := ((hS ⟨33, by decide⟩).trans (congrArg Neg.neg (hR ⟨130, by decide⟩))).trans (by rw [hz13, neg_zero])
    have hn5 : v ⟨48, by decide⟩ = -v ⟨113, by decide⟩ := (hS ⟨51, by decide⟩).trans (congrArg Neg.neg (hR ⟨113, by decide⟩))
    linarith
  have hz22 : v ⟨99, by decide⟩ = 0 := by
    have heq := hDv ⟨39, by decide⟩
    have hdpos : dPos ⟨39, by decide⟩ = [⟨40, by decide⟩, ⟨48, by decide⟩, ⟨30, by decide⟩] := by decide
    have hdneg : dNeg ⟨39, by decide⟩ = [⟨38, by decide⟩, ⟨31, by decide⟩, ⟨49, by decide⟩] := by decide
    rw [D_apply, hdpos, hdneg] at heq
    simp only [List.map, List.sum_cons, List.sum_nil] at heq
    have hn0 : v ⟨40, by decide⟩ = 0 := v_zero_tau v hS ⟨40, by decide⟩ (by decide)
    have hn1 : v ⟨48, by decide⟩ = 0 := ((hS ⟨51, by decide⟩).trans (congrArg Neg.neg (hR ⟨113, by decide⟩))).trans (by rw [hz21, neg_zero])
    have hn2 : v ⟨30, by decide⟩ = 0 := ((hS ⟨33, by decide⟩).trans (congrArg Neg.neg (hR ⟨130, by decide⟩))).trans (by rw [hz13, neg_zero])
    have hn3 : v ⟨38, by decide⟩ = 0 := ((hS ⟨42, by decide⟩).trans (congrArg Neg.neg (hR ⟨129, by decide⟩))).trans (by rw [hz17, neg_zero])
    have hn4 : v ⟨31, by decide⟩ = 0 := ((hS ⟨32, by decide⟩).trans (congrArg Neg.neg (hR ⟨115, by decide⟩))).trans (by rw [hz12, neg_zero])
    have hn5 : v ⟨49, by decide⟩ = -v ⟨99, by decide⟩ := (hS ⟨50, by decide⟩).trans (congrArg Neg.neg (hR ⟨99, by decide⟩))
    linarith
  have hz23 : v ⟨98, by decide⟩ = 0 := by
    have heq := hDv ⟨48, by decide⟩
    have hdpos : dPos ⟨48, by decide⟩ = [⟨49, by decide⟩, ⟨58, by decide⟩, ⟨38, by decide⟩] := by decide
    have hdneg : dNeg ⟨48, by decide⟩ = [⟨47, by decide⟩, ⟨39, by decide⟩, ⟨59, by decide⟩] := by decide
    rw [D_apply, hdpos, hdneg] at heq
    simp only [List.map, List.sum_cons, List.sum_nil] at heq
    have hn0 : v ⟨49, by decide⟩ = 0 := ((hS ⟨50, by decide⟩).trans (congrArg Neg.neg (hR ⟨99, by decide⟩))).trans (by rw [hz22, neg_zero])
    have hn1 : v ⟨58, by decide⟩ = 0 := v_zero_tau_rho v hR hS ⟨58, by decide⟩ (by decide)
    have hn2 : v ⟨38, by decide⟩ = 0 := ((hS ⟨42, by decide⟩).trans (congrArg Neg.neg (hR ⟨129, by decide⟩))).trans (by rw [hz17, neg_zero])
    have hn3 : v ⟨47, by decide⟩ = 0 := ((hS ⟨52, by decide⟩).trans (congrArg Neg.neg (hR ⟨128, by decide⟩))).trans (by rw [hz20, neg_zero])
    have hn4 : v ⟨39, by decide⟩ = 0 := ((hS ⟨41, by decide⟩).trans (congrArg Neg.neg (hR ⟨114, by decide⟩))).trans (by rw [hz16, neg_zero])
    have hn5 : v ⟨59, by decide⟩ = -v ⟨98, by decide⟩ := (hS ⟨61, by decide⟩).trans (congrArg Neg.neg (hR ⟨98, by decide⟩))
    linarith
  have hall_reps : ∀ k : Fin 24, v (signRep k) = 0 := by
    intro k
    fin_cases k
    · exact hz23
    · exact hz22
    · exact hz21
    · exact hz16
    · exact hz12
    · exact hz20
    · exact hz17
    · exact hz13
    · exact hz9
    · exact hz6
    · exact hz18
    · exact hz14
    · exact hz10
    · exact hz7
    · exact hz4
    · exact hz2
    · exact hz19
    · exact hz15
    · exact hz11
    · exact hz8
    · exact hz5
    · exact hz3
    · exact hz1
    · exact hz0
  ext i
  change v i = 0
  have ha := hall_reps (signK i)
  rcases sign_cover i with ⟨_, hf⟩ | ⟨_, hf⟩ | ⟨_, hf⟩ | ⟨_, hi⟩ | ⟨_, hi⟩ | ⟨_, hi⟩ | ⟨_, hi⟩ | ⟨_, hi⟩ | ⟨_, hi⟩
  · exact v_zero_tau v hS i hf
  · exact v_zero_tau_rho v hR hS i hf
  · exact v_zero_tau_rho2 v hR hS i hf
  · rw [hi]; exact ha
  · rw [hi, hR]; exact ha
  · rw [hi, hR, hR]; exact ha
  · rw [hi, hS, ha, neg_zero]
  · rw [hi, hS, hR, ha, neg_zero]
  · rw [hi, hS, hR, hR, ha, neg_zero]

/-!
## Part 4: The 4 eigenvectors for `-2` in `V_triv` and the shared `X^2 + X - 1` vectors
-/

private def u0Int (i : Fin 171) : ℤ :=
  (if i.val < 85 then (if i.val < 42 then (if i.val < 21 then (if i.val < 10 then (if i.val < 5 then (if i.val < 2 then (if i.val < 1 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 3 then (0 : ℤ) else (if i.val < 4 then (0 : ℤ) else (0 : ℤ)))) else (if i.val < 7 then (if i.val < 6 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 8 then (0 : ℤ) else (if i.val < 9 then (0 : ℤ) else (0 : ℤ))))) else (if i.val < 15 then (if i.val < 12 then (if i.val < 11 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 13 then (0 : ℤ) else (if i.val < 14 then (0 : ℤ) else (0 : ℤ)))) else (if i.val < 18 then (if i.val < 16 then (0 : ℤ) else (if i.val < 17 then (0 : ℤ) else (0 : ℤ))) else (if i.val < 19 then (0 : ℤ) else (if i.val < 20 then (0 : ℤ) else (0 : ℤ)))))) else (if i.val < 31 then (if i.val < 26 then (if i.val < 23 then (if i.val < 22 then (1 : ℤ) else (-1 : ℤ)) else (if i.val < 24 then (1 : ℤ) else (if i.val < 25 then (-1 : ℤ) else (1 : ℤ)))) else (if i.val < 28 then (if i.val < 27 then (-1 : ℤ) else (1 : ℤ)) else (if i.val < 29 then (-1 : ℤ) else (if i.val < 30 then (0 : ℤ) else (0 : ℤ))))) else (if i.val < 36 then (if i.val < 33 then (if i.val < 32 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 34 then (0 : ℤ) else (if i.val < 35 then (0 : ℤ) else (-1 : ℤ)))) else (if i.val < 39 then (if i.val < 37 then (0 : ℤ) else (if i.val < 38 then (1 : ℤ) else (0 : ℤ))) else (if i.val < 40 then (0 : ℤ) else (if i.val < 41 then (0 : ℤ) else (0 : ℤ))))))) else (if i.val < 63 then (if i.val < 52 then (if i.val < 47 then (if i.val < 44 then (if i.val < 43 then (0 : ℤ) else (1 : ℤ)) else (if i.val < 45 then (0 : ℤ) else (if i.val < 46 then (0 : ℤ) else (0 : ℤ)))) else (if i.val < 49 then (if i.val < 48 then (-1 : ℤ) else (0 : ℤ)) else (if i.val < 50 then (0 : ℤ) else (if i.val < 51 then (0 : ℤ) else (0 : ℤ))))) else (if i.val < 57 then (if i.val < 54 then (if i.val < 53 then (-1 : ℤ) else (0 : ℤ)) else (if i.val < 55 then (0 : ℤ) else (if i.val < 56 then (-1 : ℤ) else (1 : ℤ)))) else (if i.val < 60 then (if i.val < 58 then (-1 : ℤ) else (if i.val < 59 then (2 : ℤ) else (-1 : ℤ))) else (if i.val < 61 then (1 : ℤ) else (if i.val < 62 then (-1 : ℤ) else (2 : ℤ)))))) else (if i.val < 74 then (if i.val < 68 then (if i.val < 65 then (if i.val < 64 then (-1 : ℤ) else (1 : ℤ)) else (if i.val < 66 then (-1 : ℤ) else (if i.val < 67 then (1 : ℤ) else (0 : ℤ)))) else (if i.val < 71 then (if i.val < 69 then (0 : ℤ) else (if i.val < 70 then (0 : ℤ) else (-1 : ℤ))) else (if i.val < 72 then (0 : ℤ) else (if i.val < 73 then (0 : ℤ) else (-1 : ℤ))))) else (if i.val < 79 then (if i.val < 76 then (if i.val < 75 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 77 then (0 : ℤ) else (if i.val < 78 then (1 : ℤ) else (0 : ℤ)))) else (if i.val < 82 then (if i.val < 80 then (-1 : ℤ) else (if i.val < 81 then (0 : ℤ) else (0 : ℤ))) else (if i.val < 83 then (0 : ℤ) else (if i.val < 84 then (1 : ℤ) else (0 : ℤ)))))))) else (if i.val < 128 then (if i.val < 106 then (if i.val < 95 then (if i.val < 90 then (if i.val < 87 then (if i.val < 86 then (1 : ℤ) else (0 : ℤ)) else (if i.val < 88 then (0 : ℤ) else (if i.val < 89 then (0 : ℤ) else (-1 : ℤ)))) else (if i.val < 92 then (if i.val < 91 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 93 then (0 : ℤ) else (if i.val < 94 then (1 : ℤ) else (0 : ℤ))))) else (if i.val < 100 then (if i.val < 97 then (if i.val < 96 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 98 then (-1 : ℤ) else (if i.val < 99 then (-1 : ℤ) else (0 : ℤ)))) else (if i.val < 103 then (if i.val < 101 then (0 : ℤ) else (if i.val < 102 then (0 : ℤ) else (1 : ℤ))) else (if i.val < 104 then (0 : ℤ) else (if i.val < 105 then (0 : ℤ) else (0 : ℤ)))))) else (if i.val < 117 then (if i.val < 111 then (if i.val < 108 then (if i.val < 107 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 109 then (-1 : ℤ) else (if i.val < 110 then (0 : ℤ) else (0 : ℤ)))) else (if i.val < 114 then (if i.val < 112 then (0 : ℤ) else (if i.val < 113 then (2 : ℤ) else (0 : ℤ))) else (if i.val < 115 then (0 : ℤ) else (if i.val < 116 then (0 : ℤ) else (-1 : ℤ))))) else (if i.val < 122 then (if i.val < 119 then (if i.val < 118 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 120 then (0 : ℤ) else (if i.val < 121 then (0 : ℤ) else (0 : ℤ)))) else (if i.val < 125 then (if i.val < 123 then (0 : ℤ) else (if i.val < 124 then (0 : ℤ) else (1 : ℤ))) else (if i.val < 126 then (0 : ℤ) else (if i.val < 127 then (0 : ℤ) else (-1 : ℤ))))))) else (if i.val < 149 then (if i.val < 138 then (if i.val < 133 then (if i.val < 130 then (if i.val < 129 then (-1 : ℤ) else (0 : ℤ)) else (if i.val < 131 then (0 : ℤ) else (if i.val < 132 then (1 : ℤ) else (0 : ℤ)))) else (if i.val < 135 then (if i.val < 134 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 136 then (0 : ℤ) else (if i.val < 137 then (0 : ℤ) else (0 : ℤ))))) else (if i.val < 143 then (if i.val < 140 then (if i.val < 139 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 141 then (0 : ℤ) else (if i.val < 142 then (-1 : ℤ) else (0 : ℤ)))) else (if i.val < 146 then (if i.val < 144 then (1 : ℤ) else (if i.val < 145 then (0 : ℤ) else (1 : ℤ))) else (if i.val < 147 then (0 : ℤ) else (if i.val < 148 then (-1 : ℤ) else (0 : ℤ)))))) else (if i.val < 160 then (if i.val < 154 then (if i.val < 151 then (if i.val < 150 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 152 then (0 : ℤ) else (if i.val < 153 then (0 : ℤ) else (0 : ℤ)))) else (if i.val < 157 then (if i.val < 155 then (0 : ℤ) else (if i.val < 156 then (0 : ℤ) else (0 : ℤ))) else (if i.val < 158 then (0 : ℤ) else (if i.val < 159 then (0 : ℤ) else (1 : ℤ))))) else (if i.val < 165 then (if i.val < 162 then (if i.val < 161 then (-1 : ℤ) else (0 : ℤ)) else (if i.val < 163 then (0 : ℤ) else (if i.val < 164 then (-1 : ℤ) else (1 : ℤ)))) else (if i.val < 168 then (if i.val < 166 then (0 : ℤ) else (if i.val < 167 then (0 : ℤ) else (0 : ℤ))) else (if i.val < 169 then (0 : ℤ) else (if i.val < 170 then (0 : ℤ) else (0 : ℤ)))))))))
private def u0 (i : Fin 171) : ℚ := (u0Int i : ℚ)
private def u1Int (i : Fin 171) : ℤ :=
  (if i.val < 85 then (if i.val < 42 then (if i.val < 21 then (if i.val < 10 then (if i.val < 5 then (if i.val < 2 then (if i.val < 1 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 3 then (0 : ℤ) else (if i.val < 4 then (0 : ℤ) else (0 : ℤ)))) else (if i.val < 7 then (if i.val < 6 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 8 then (0 : ℤ) else (if i.val < 9 then (0 : ℤ) else (0 : ℤ))))) else (if i.val < 15 then (if i.val < 12 then (if i.val < 11 then (1 : ℤ) else (-1 : ℤ)) else (if i.val < 13 then (1 : ℤ) else (if i.val < 14 then (-1 : ℤ) else (1 : ℤ)))) else (if i.val < 18 then (if i.val < 16 then (-1 : ℤ) else (if i.val < 17 then (0 : ℤ) else (0 : ℤ))) else (if i.val < 19 then (0 : ℤ) else (if i.val < 20 then (0 : ℤ) else (-1 : ℤ)))))) else (if i.val < 31 then (if i.val < 26 then (if i.val < 23 then (if i.val < 22 then (0 : ℤ) else (1 : ℤ)) else (if i.val < 24 then (0 : ℤ) else (if i.val < 25 then (0 : ℤ) else (0 : ℤ)))) else (if i.val < 28 then (if i.val < 27 then (1 : ℤ) else (0 : ℤ)) else (if i.val < 29 then (0 : ℤ) else (if i.val < 30 then (0 : ℤ) else (-1 : ℤ))))) else (if i.val < 36 then (if i.val < 33 then (if i.val < 32 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 34 then (-1 : ℤ) else (if i.val < 35 then (0 : ℤ) else (0 : ℤ)))) else (if i.val < 39 then (if i.val < 37 then (0 : ℤ) else (if i.val < 38 then (0 : ℤ) else (0 : ℤ))) else (if i.val < 40 then (1 : ℤ) else (if i.val < 41 then (0 : ℤ) else (1 : ℤ))))))) else (if i.val < 63 then (if i.val < 52 then (if i.val < 47 then (if i.val < 44 then (if i.val < 43 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 45 then (0 : ℤ) else (if i.val < 46 then (0 : ℤ) else (0 : ℤ)))) else (if i.val < 49 then (if i.val < 48 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 50 then (-1 : ℤ) else (if i.val < 51 then (-1 : ℤ) else (0 : ℤ))))) else (if i.val < 57 then (if i.val < 54 then (if i.val < 53 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 55 then (0 : ℤ) else (if i.val < 56 then (0 : ℤ) else (0 : ℤ)))) else (if i.val < 60 then (if i.val < 58 then (0 : ℤ) else (if i.val < 59 then (0 : ℤ) else (0 : ℤ))) else (if i.val < 61 then (2 : ℤ) else (if i.val < 62 then (0 : ℤ) else (0 : ℤ)))))) else (if i.val < 74 then (if i.val < 68 then (if i.val < 65 then (if i.val < 64 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 66 then (0 : ℤ) else (if i.val < 67 then (0 : ℤ) else (0 : ℤ)))) else (if i.val < 71 then (if i.val < 69 then (0 : ℤ) else (if i.val < 70 then (0 : ℤ) else (0 : ℤ))) else (if i.val < 72 then (-1 : ℤ) else (if i.val < 73 then (-1 : ℤ) else (0 : ℤ))))) else (if i.val < 79 then (if i.val < 76 then (if i.val < 75 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 77 then (0 : ℤ) else (if i.val < 78 then (0 : ℤ) else (-1 : ℤ)))) else (if i.val < 82 then (if i.val < 80 then (1 : ℤ) else (if i.val < 81 then (-1 : ℤ) else (1 : ℤ))) else (if i.val < 83 then (-1 : ℤ) else (if i.val < 84 then (2 : ℤ) else (-1 : ℤ)))))))) else (if i.val < 128 then (if i.val < 106 then (if i.val < 95 then (if i.val < 90 then (if i.val < 87 then (if i.val < 86 then (2 : ℤ) else (-1 : ℤ)) else (if i.val < 88 then (1 : ℤ) else (if i.val < 89 then (-1 : ℤ) else (1 : ℤ)))) else (if i.val < 92 then (if i.val < 91 then (-1 : ℤ) else (1 : ℤ)) else (if i.val < 93 then (0 : ℤ) else (if i.val < 94 then (0 : ℤ) else (0 : ℤ))))) else (if i.val < 100 then (if i.val < 97 then (if i.val < 96 then (0 : ℤ) else (-1 : ℤ)) else (if i.val < 98 then (0 : ℤ) else (if i.val < 99 then (0 : ℤ) else (-1 : ℤ)))) else (if i.val < 103 then (if i.val < 101 then (0 : ℤ) else (if i.val < 102 then (0 : ℤ) else (0 : ℤ))) else (if i.val < 104 then (0 : ℤ) else (if i.val < 105 then (1 : ℤ) else (0 : ℤ)))))) else (if i.val < 117 then (if i.val < 111 then (if i.val < 108 then (if i.val < 107 then (-1 : ℤ) else (0 : ℤ)) else (if i.val < 109 then (0 : ℤ) else (if i.val < 110 then (0 : ℤ) else (1 : ℤ)))) else (if i.val < 114 then (if i.val < 112 then (0 : ℤ) else (if i.val < 113 then (0 : ℤ) else (0 : ℤ))) else (if i.val < 115 then (1 : ℤ) else (if i.val < 116 then (0 : ℤ) else (0 : ℤ))))) else (if i.val < 122 then (if i.val < 119 then (if i.val < 118 then (0 : ℤ) else (-1 : ℤ)) else (if i.val < 120 then (0 : ℤ) else (if i.val < 121 then (0 : ℤ) else (0 : ℤ)))) else (if i.val < 125 then (if i.val < 123 then (1 : ℤ) else (if i.val < 124 then (0 : ℤ) else (0 : ℤ))) else (if i.val < 126 then (-1 : ℤ) else (if i.val < 127 then (0 : ℤ) else (0 : ℤ))))))) else (if i.val < 149 then (if i.val < 138 then (if i.val < 133 then (if i.val < 130 then (if i.val < 129 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 131 then (-1 : ℤ) else (if i.val < 132 then (0 : ℤ) else (0 : ℤ)))) else (if i.val < 135 then (if i.val < 134 then (1 : ℤ) else (0 : ℤ)) else (if i.val < 136 then (0 : ℤ) else (if i.val < 137 then (0 : ℤ) else (0 : ℤ))))) else (if i.val < 143 then (if i.val < 140 then (if i.val < 139 then (0 : ℤ) else (-1 : ℤ)) else (if i.val < 141 then (0 : ℤ) else (if i.val < 142 then (1 : ℤ) else (0 : ℤ)))) else (if i.val < 146 then (if i.val < 144 then (0 : ℤ) else (if i.val < 145 then (0 : ℤ) else (0 : ℤ))) else (if i.val < 147 then (0 : ℤ) else (if i.val < 148 then (1 : ℤ) else (0 : ℤ)))))) else (if i.val < 160 then (if i.val < 154 then (if i.val < 151 then (if i.val < 150 then (-1 : ℤ) else (0 : ℤ)) else (if i.val < 152 then (0 : ℤ) else (if i.val < 153 then (0 : ℤ) else (0 : ℤ)))) else (if i.val < 157 then (if i.val < 155 then (0 : ℤ) else (if i.val < 156 then (0 : ℤ) else (0 : ℤ))) else (if i.val < 158 then (1 : ℤ) else (if i.val < 159 then (-1 : ℤ) else (0 : ℤ))))) else (if i.val < 165 then (if i.val < 162 then (if i.val < 161 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 163 then (0 : ℤ) else (if i.val < 164 then (0 : ℤ) else (0 : ℤ)))) else (if i.val < 168 then (if i.val < 166 then (-1 : ℤ) else (if i.val < 167 then (1 : ℤ) else (0 : ℤ))) else (if i.val < 169 then (0 : ℤ) else (if i.val < 170 then (0 : ℤ) else (0 : ℤ)))))))))
private def u1 (i : Fin 171) : ℚ := (u1Int i : ℚ)
private def u2Int (i : Fin 171) : ℤ :=
  (if i.val < 85 then (if i.val < 42 then (if i.val < 21 then (if i.val < 10 then (if i.val < 5 then (if i.val < 2 then (if i.val < 1 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 3 then (0 : ℤ) else (if i.val < 4 then (1 : ℤ) else (-1 : ℤ)))) else (if i.val < 7 then (if i.val < 6 then (1 : ℤ) else (-1 : ℤ)) else (if i.val < 8 then (0 : ℤ) else (if i.val < 9 then (0 : ℤ) else (-1 : ℤ))))) else (if i.val < 15 then (if i.val < 12 then (if i.val < 11 then (0 : ℤ) else (1 : ℤ)) else (if i.val < 13 then (0 : ℤ) else (if i.val < 14 then (1 : ℤ) else (0 : ℤ)))) else (if i.val < 18 then (if i.val < 16 then (0 : ℤ) else (if i.val < 17 then (0 : ℤ) else (-1 : ℤ))) else (if i.val < 19 then (-1 : ℤ) else (if i.val < 20 then (0 : ℤ) else (0 : ℤ)))))) else (if i.val < 31 then (if i.val < 26 then (if i.val < 23 then (if i.val < 22 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 24 then (0 : ℤ) else (if i.val < 25 then (2 : ℤ) else (0 : ℤ)))) else (if i.val < 28 then (if i.val < 27 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 29 then (0 : ℤ) else (if i.val < 30 then (0 : ℤ) else (0 : ℤ))))) else (if i.val < 36 then (if i.val < 33 then (if i.val < 32 then (-1 : ℤ) else (-1 : ℤ)) else (if i.val < 34 then (0 : ℤ) else (if i.val < 35 then (0 : ℤ) else (0 : ℤ)))) else (if i.val < 39 then (if i.val < 37 then (0 : ℤ) else (if i.val < 38 then (0 : ℤ) else (0 : ℤ))) else (if i.val < 40 then (1 : ℤ) else (if i.val < 41 then (0 : ℤ) else (1 : ℤ))))))) else (if i.val < 63 then (if i.val < 52 then (if i.val < 47 then (if i.val < 44 then (if i.val < 43 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 45 then (0 : ℤ) else (if i.val < 46 then (0 : ℤ) else (0 : ℤ)))) else (if i.val < 49 then (if i.val < 48 then (0 : ℤ) else (-1 : ℤ)) else (if i.val < 50 then (0 : ℤ) else (if i.val < 51 then (0 : ℤ) else (-1 : ℤ))))) else (if i.val < 57 then (if i.val < 54 then (if i.val < 53 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 55 then (0 : ℤ) else (if i.val < 56 then (0 : ℤ) else (0 : ℤ)))) else (if i.val < 60 then (if i.val < 58 then (0 : ℤ) else (if i.val < 59 then (1 : ℤ) else (0 : ℤ))) else (if i.val < 61 then (0 : ℤ) else (if i.val < 62 then (0 : ℤ) else (1 : ℤ)))))) else (if i.val < 74 then (if i.val < 68 then (if i.val < 65 then (if i.val < 64 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 66 then (0 : ℤ) else (if i.val < 67 then (0 : ℤ) else (0 : ℤ)))) else (if i.val < 71 then (if i.val < 69 then (0 : ℤ) else (if i.val < 70 then (-1 : ℤ) else (0 : ℤ))) else (if i.val < 72 then (0 : ℤ) else (if i.val < 73 then (0 : ℤ) else (0 : ℤ))))) else (if i.val < 79 then (if i.val < 76 then (if i.val < 75 then (-1 : ℤ) else (0 : ℤ)) else (if i.val < 77 then (0 : ℤ) else (if i.val < 78 then (0 : ℤ) else (0 : ℤ)))) else (if i.val < 82 then (if i.val < 80 then (0 : ℤ) else (if i.val < 81 then (0 : ℤ) else (1 : ℤ))) else (if i.val < 83 then (0 : ℤ) else (if i.val < 84 then (0 : ℤ) else (0 : ℤ)))))))) else (if i.val < 128 then (if i.val < 106 then (if i.val < 95 then (if i.val < 90 then (if i.val < 87 then (if i.val < 86 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 88 then (1 : ℤ) else (if i.val < 89 then (0 : ℤ) else (0 : ℤ)))) else (if i.val < 92 then (if i.val < 91 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 93 then (0 : ℤ) else (if i.val < 94 then (0 : ℤ) else (-1 : ℤ))))) else (if i.val < 100 then (if i.val < 97 then (if i.val < 96 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 98 then (0 : ℤ) else (if i.val < 99 then (0 : ℤ) else (0 : ℤ)))) else (if i.val < 103 then (if i.val < 101 then (0 : ℤ) else (if i.val < 102 then (-1 : ℤ) else (0 : ℤ))) else (if i.val < 104 then (0 : ℤ) else (if i.val < 105 then (0 : ℤ) else (-1 : ℤ)))))) else (if i.val < 117 then (if i.val < 111 then (if i.val < 108 then (if i.val < 107 then (1 : ℤ) else (-1 : ℤ)) else (if i.val < 109 then (2 : ℤ) else (if i.val < 110 then (-1 : ℤ) else (1 : ℤ)))) else (if i.val < 114 then (if i.val < 112 then (-1 : ℤ) else (if i.val < 113 then (1 : ℤ) else (-1 : ℤ))) else (if i.val < 115 then (1 : ℤ) else (if i.val < 116 then (-1 : ℤ) else (2 : ℤ))))) else (if i.val < 122 then (if i.val < 119 then (if i.val < 118 then (-1 : ℤ) else (1 : ℤ)) else (if i.val < 120 then (-1 : ℤ) else (if i.val < 121 then (1 : ℤ) else (0 : ℤ)))) else (if i.val < 125 then (if i.val < 123 then (0 : ℤ) else (if i.val < 124 then (-1 : ℤ) else (0 : ℤ))) else (if i.val < 126 then (0 : ℤ) else (if i.val < 127 then (0 : ℤ) else (0 : ℤ))))))) else (if i.val < 149 then (if i.val < 138 then (if i.val < 133 then (if i.val < 130 then (if i.val < 129 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 131 then (0 : ℤ) else (if i.val < 132 then (0 : ℤ) else (-1 : ℤ)))) else (if i.val < 135 then (if i.val < 134 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 136 then (1 : ℤ) else (if i.val < 137 then (0 : ℤ) else (-1 : ℤ))))) else (if i.val < 143 then (if i.val < 140 then (if i.val < 139 then (0 : ℤ) else (1 : ℤ)) else (if i.val < 141 then (0 : ℤ) else (if i.val < 142 then (0 : ℤ) else (0 : ℤ)))) else (if i.val < 146 then (if i.val < 144 then (0 : ℤ) else (if i.val < 145 then (0 : ℤ) else (0 : ℤ))) else (if i.val < 147 then (0 : ℤ) else (if i.val < 148 then (0 : ℤ) else (0 : ℤ)))))) else (if i.val < 160 then (if i.val < 154 then (if i.val < 151 then (if i.val < 150 then (1 : ℤ) else (0 : ℤ)) else (if i.val < 152 then (-1 : ℤ) else (if i.val < 153 then (0 : ℤ) else (0 : ℤ)))) else (if i.val < 157 then (if i.val < 155 then (0 : ℤ) else (if i.val < 156 then (1 : ℤ) else (-1 : ℤ))) else (if i.val < 158 then (0 : ℤ) else (if i.val < 159 then (0 : ℤ) else (0 : ℤ))))) else (if i.val < 165 then (if i.val < 162 then (if i.val < 161 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 163 then (0 : ℤ) else (if i.val < 164 then (0 : ℤ) else (0 : ℤ)))) else (if i.val < 168 then (if i.val < 166 then (0 : ℤ) else (if i.val < 167 then (0 : ℤ) else (-1 : ℤ))) else (if i.val < 169 then (1 : ℤ) else (if i.val < 170 then (0 : ℤ) else (0 : ℤ)))))))))
private def u2 (i : Fin 171) : ℚ := (u2Int i : ℚ)
private def u3Int (i : Fin 171) : ℤ :=
  (if i.val < 85 then (if i.val < 42 then (if i.val < 21 then (if i.val < 10 then (if i.val < 5 then (if i.val < 2 then (if i.val < 1 then (1 : ℤ) else (-1 : ℤ)) else (if i.val < 3 then (-1 : ℤ) else (if i.val < 4 then (0 : ℤ) else (2 : ℤ)))) else (if i.val < 7 then (if i.val < 6 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 8 then (-1 : ℤ) else (if i.val < 9 then (-1 : ℤ) else (0 : ℤ))))) else (if i.val < 15 then (if i.val < 12 then (if i.val < 11 then (0 : ℤ) else (1 : ℤ)) else (if i.val < 13 then (0 : ℤ) else (if i.val < 14 then (1 : ℤ) else (0 : ℤ)))) else (if i.val < 18 then (if i.val < 16 then (0 : ℤ) else (if i.val < 17 then (-1 : ℤ) else (0 : ℤ))) else (if i.val < 19 then (0 : ℤ) else (if i.val < 20 then (-1 : ℤ) else (0 : ℤ)))))) else (if i.val < 31 then (if i.val < 26 then (if i.val < 23 then (if i.val < 22 then (0 : ℤ) else (1 : ℤ)) else (if i.val < 24 then (0 : ℤ) else (if i.val < 25 then (0 : ℤ) else (0 : ℤ)))) else (if i.val < 28 then (if i.val < 27 then (1 : ℤ) else (0 : ℤ)) else (if i.val < 29 then (0 : ℤ) else (if i.val < 30 then (-1 : ℤ) else (0 : ℤ))))) else (if i.val < 36 then (if i.val < 33 then (if i.val < 32 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 34 then (0 : ℤ) else (if i.val < 35 then (-1 : ℤ) else (0 : ℤ)))) else (if i.val < 39 then (if i.val < 37 then (0 : ℤ) else (if i.val < 38 then (1 : ℤ) else (0 : ℤ))) else (if i.val < 40 then (0 : ℤ) else (if i.val < 41 then (0 : ℤ) else (0 : ℤ))))))) else (if i.val < 63 then (if i.val < 52 then (if i.val < 47 then (if i.val < 44 then (if i.val < 43 then (0 : ℤ) else (1 : ℤ)) else (if i.val < 45 then (0 : ℤ) else (if i.val < 46 then (0 : ℤ) else (-1 : ℤ)))) else (if i.val < 49 then (if i.val < 48 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 50 then (0 : ℤ) else (if i.val < 51 then (0 : ℤ) else (0 : ℤ))))) else (if i.val < 57 then (if i.val < 54 then (if i.val < 53 then (0 : ℤ) else (-1 : ℤ)) else (if i.val < 55 then (0 : ℤ) else (if i.val < 56 then (0 : ℤ) else (1 : ℤ)))) else (if i.val < 60 then (if i.val < 58 then (0 : ℤ) else (if i.val < 59 then (0 : ℤ) else (0 : ℤ))) else (if i.val < 61 then (0 : ℤ) else (if i.val < 62 then (0 : ℤ) else (0 : ℤ)))))) else (if i.val < 74 then (if i.val < 68 then (if i.val < 65 then (if i.val < 64 then (0 : ℤ) else (1 : ℤ)) else (if i.val < 66 then (0 : ℤ) else (if i.val < 67 then (0 : ℤ) else (-1 : ℤ)))) else (if i.val < 71 then (if i.val < 69 then (0 : ℤ) else (if i.val < 70 then (0 : ℤ) else (0 : ℤ))) else (if i.val < 72 then (0 : ℤ) else (if i.val < 73 then (0 : ℤ) else (0 : ℤ))))) else (if i.val < 79 then (if i.val < 76 then (if i.val < 75 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 77 then (-1 : ℤ) else (if i.val < 78 then (0 : ℤ) else (0 : ℤ)))) else (if i.val < 82 then (if i.val < 80 then (1 : ℤ) else (if i.val < 81 then (0 : ℤ) else (0 : ℤ))) else (if i.val < 83 then (0 : ℤ) else (if i.val < 84 then (0 : ℤ) else (0 : ℤ)))))))) else (if i.val < 128 then (if i.val < 106 then (if i.val < 95 then (if i.val < 90 then (if i.val < 87 then (if i.val < 86 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 88 then (0 : ℤ) else (if i.val < 89 then (0 : ℤ) else (1 : ℤ)))) else (if i.val < 92 then (if i.val < 91 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 93 then (-1 : ℤ) else (if i.val < 94 then (0 : ℤ) else (0 : ℤ))))) else (if i.val < 100 then (if i.val < 97 then (if i.val < 96 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 98 then (0 : ℤ) else (if i.val < 99 then (0 : ℤ) else (0 : ℤ)))) else (if i.val < 103 then (if i.val < 101 then (0 : ℤ) else (if i.val < 102 then (0 : ℤ) else (0 : ℤ))) else (if i.val < 104 then (-1 : ℤ) else (if i.val < 105 then (0 : ℤ) else (0 : ℤ)))))) else (if i.val < 117 then (if i.val < 111 then (if i.val < 108 then (if i.val < 107 then (1 : ℤ) else (0 : ℤ)) else (if i.val < 109 then (0 : ℤ) else (if i.val < 110 then (0 : ℤ) else (0 : ℤ)))) else (if i.val < 114 then (if i.val < 112 then (0 : ℤ) else (if i.val < 113 then (0 : ℤ) else (0 : ℤ))) else (if i.val < 115 then (0 : ℤ) else (if i.val < 116 then (0 : ℤ) else (0 : ℤ))))) else (if i.val < 122 then (if i.val < 119 then (if i.val < 118 then (0 : ℤ) else (1 : ℤ)) else (if i.val < 120 then (0 : ℤ) else (if i.val < 121 then (0 : ℤ) else (-1 : ℤ)))) else (if i.val < 125 then (if i.val < 123 then (0 : ℤ) else (if i.val < 124 then (0 : ℤ) else (0 : ℤ))) else (if i.val < 126 then (0 : ℤ) else (if i.val < 127 then (0 : ℤ) else (0 : ℤ))))))) else (if i.val < 149 then (if i.val < 138 then (if i.val < 133 then (if i.val < 130 then (if i.val < 129 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 131 then (0 : ℤ) else (if i.val < 132 then (0 : ℤ) else (0 : ℤ)))) else (if i.val < 135 then (if i.val < 134 then (0 : ℤ) else (-1 : ℤ)) else (if i.val < 136 then (0 : ℤ) else (if i.val < 137 then (-1 : ℤ) else (2 : ℤ))))) else (if i.val < 143 then (if i.val < 140 then (if i.val < 139 then (-1 : ℤ) else (1 : ℤ)) else (if i.val < 141 then (-1 : ℤ) else (if i.val < 142 then (1 : ℤ) else (-1 : ℤ)))) else (if i.val < 146 then (if i.val < 144 then (1 : ℤ) else (if i.val < 145 then (-1 : ℤ) else (1 : ℤ))) else (if i.val < 147 then (-1 : ℤ) else (if i.val < 148 then (1 : ℤ) else (-1 : ℤ)))))) else (if i.val < 160 then (if i.val < 154 then (if i.val < 151 then (if i.val < 150 then (1 : ℤ) else (-1 : ℤ)) else (if i.val < 152 then (2 : ℤ) else (if i.val < 153 then (-1 : ℤ) else (1 : ℤ)))) else (if i.val < 157 then (if i.val < 155 then (-1 : ℤ) else (if i.val < 156 then (0 : ℤ) else (0 : ℤ))) else (if i.val < 158 then (0 : ℤ) else (if i.val < 159 then (0 : ℤ) else (0 : ℤ))))) else (if i.val < 165 then (if i.val < 162 then (if i.val < 161 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 163 then (0 : ℤ) else (if i.val < 164 then (0 : ℤ) else (0 : ℤ)))) else (if i.val < 168 then (if i.val < 166 then (0 : ℤ) else (if i.val < 167 then (0 : ℤ) else (0 : ℤ))) else (if i.val < 169 then (0 : ℤ) else (if i.val < 170 then (-1 : ℤ) else (1 : ℤ)))))))))
private def u3 (i : Fin 171) : ℚ := (u3Int i : ℚ)
private def wTrivInt (i : Fin 171) : ℤ :=
  (if i.val < 85 then (if i.val < 42 then (if i.val < 21 then (if i.val < 10 then (if i.val < 5 then (if i.val < 2 then (if i.val < 1 then (0 : ℤ) else (1 : ℤ)) else (if i.val < 3 then (1 : ℤ) else (if i.val < 4 then (-2 : ℤ) else (0 : ℤ)))) else (if i.val < 7 then (if i.val < 6 then (-2 : ℤ) else (-1 : ℤ)) else (if i.val < 8 then (1 : ℤ) else (if i.val < 9 then (1 : ℤ) else (-1 : ℤ))))) else (if i.val < 15 then (if i.val < 12 then (if i.val < 11 then (-1 : ℤ) else (0 : ℤ)) else (if i.val < 13 then (2 : ℤ) else (if i.val < 14 then (0 : ℤ) else (-1 : ℤ)))) else (if i.val < 18 then (if i.val < 16 then (2 : ℤ) else (if i.val < 17 then (-1 : ℤ) else (0 : ℤ))) else (if i.val < 19 then (0 : ℤ) else (if i.val < 20 then (-1 : ℤ) else (2 : ℤ)))))) else (if i.val < 31 then (if i.val < 26 then (if i.val < 23 then (if i.val < 22 then (3 : ℤ) else (0 : ℤ)) else (if i.val < 24 then (-1 : ℤ) else (if i.val < 25 then (0 : ℤ) else (-1 : ℤ)))) else (if i.val < 28 then (if i.val < 27 then (0 : ℤ) else (3 : ℤ)) else (if i.val < 29 then (0 : ℤ) else (if i.val < 30 then (-1 : ℤ) else (-2 : ℤ))))) else (if i.val < 36 then (if i.val < 33 then (if i.val < 32 then (1 : ℤ) else (1 : ℤ)) else (if i.val < 34 then (-2 : ℤ) else (if i.val < 35 then (-1 : ℤ) else (0 : ℤ)))) else (if i.val < 39 then (if i.val < 37 then (-2 : ℤ) else (if i.val < 38 then (0 : ℤ) else (0 : ℤ))) else (if i.val < 40 then (0 : ℤ) else (if i.val < 41 then (4 : ℤ) else (0 : ℤ))))))) else (if i.val < 63 then (if i.val < 52 then (if i.val < 47 then (if i.val < 44 then (if i.val < 43 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 45 then (-2 : ℤ) else (if i.val < 46 then (-2 : ℤ) else (0 : ℤ)))) else (if i.val < 49 then (if i.val < 48 then (3 : ℤ) else (-2 : ℤ)) else (if i.val < 50 then (-1 : ℤ) else (if i.val < 51 then (-1 : ℤ) else (-2 : ℤ))))) else (if i.val < 57 then (if i.val < 54 then (if i.val < 53 then (3 : ℤ) else (0 : ℤ)) else (if i.val < 55 then (-2 : ℤ) else (if i.val < 56 then (0 : ℤ) else (0 : ℤ)))) else (if i.val < 60 then (if i.val < 58 then (3 : ℤ) else (if i.val < 59 then (0 : ℤ) else (-1 : ℤ))) else (if i.val < 61 then (0 : ℤ) else (if i.val < 62 then (-1 : ℤ) else (0 : ℤ)))))) else (if i.val < 74 then (if i.val < 68 then (if i.val < 65 then (if i.val < 64 then (3 : ℤ) else (0 : ℤ)) else (if i.val < 66 then (0 : ℤ) else (if i.val < 67 then (3 : ℤ) else (-1 : ℤ)))) else (if i.val < 71 then (if i.val < 69 then (0 : ℤ) else (if i.val < 70 then (-2 : ℤ) else (-1 : ℤ))) else (if i.val < 72 then (2 : ℤ) else (if i.val < 73 then (2 : ℤ) else (-1 : ℤ))))) else (if i.val < 79 then (if i.val < 76 then (if i.val < 75 then (-2 : ℤ) else (0 : ℤ)) else (if i.val < 77 then (-1 : ℤ) else (if i.val < 78 then (3 : ℤ) else (2 : ℤ)))) else (if i.val < 82 then (if i.val < 80 then (0 : ℤ) else (if i.val < 81 then (-2 : ℤ) else (0 : ℤ))) else (if i.val < 83 then (-1 : ℤ) else (if i.val < 84 then (0 : ℤ) else (2 : ℤ)))))))) else (if i.val < 128 then (if i.val < 106 then (if i.val < 95 then (if i.val < 90 then (if i.val < 87 then (if i.val < 86 then (0 : ℤ) else (-1 : ℤ)) else (if i.val < 88 then (0 : ℤ) else (if i.val < 89 then (-2 : ℤ) else (0 : ℤ)))) else (if i.val < 92 then (if i.val < 91 then (2 : ℤ) else (-1 : ℤ)) else (if i.val < 93 then (-1 : ℤ) else (if i.val < 94 then (-1 : ℤ) else (1 : ℤ))))) else (if i.val < 100 then (if i.val < 97 then (if i.val < 96 then (4 : ℤ) else (-1 : ℤ)) else (if i.val < 98 then (-1 : ℤ) else (if i.val < 99 then (-1 : ℤ) else (-1 : ℤ)))) else (if i.val < 103 then (if i.val < 101 then (4 : ℤ) else (if i.val < 102 then (1 : ℤ) else (-1 : ℤ))) else (if i.val < 104 then (-1 : ℤ) else (if i.val < 105 then (-1 : ℤ) else (-1 : ℤ)))))) else (if i.val < 117 then (if i.val < 111 then (if i.val < 108 then (if i.val < 107 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 109 then (0 : ℤ) else (if i.val < 110 then (1 : ℤ) else (0 : ℤ)))) else (if i.val < 114 then (if i.val < 112 then (-2 : ℤ) else (if i.val < 113 then (0 : ℤ) else (-2 : ℤ))) else (if i.val < 115 then (0 : ℤ) else (if i.val < 116 then (1 : ℤ) else (0 : ℤ))))) else (if i.val < 122 then (if i.val < 119 then (if i.val < 118 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 120 then (-1 : ℤ) else (if i.val < 121 then (-2 : ℤ) else (1 : ℤ)))) else (if i.val < 125 then (if i.val < 123 then (2 : ℤ) else (if i.val < 124 then (0 : ℤ) else (-1 : ℤ))) else (if i.val < 126 then (-2 : ℤ) else (if i.val < 127 then (0 : ℤ) else (3 : ℤ))))))) else (if i.val < 149 then (if i.val < 138 then (if i.val < 133 then (if i.val < 130 then (if i.val < 129 then (3 : ℤ) else (0 : ℤ)) else (if i.val < 131 then (-2 : ℤ) else (if i.val < 132 then (-1 : ℤ) else (0 : ℤ)))) else (if i.val < 135 then (if i.val < 134 then (2 : ℤ) else (1 : ℤ)) else (if i.val < 136 then (-2 : ℤ) else (if i.val < 137 then (1 : ℤ) else (0 : ℤ))))) else (if i.val < 143 then (if i.val < 140 then (if i.val < 139 then (1 : ℤ) else (0 : ℤ)) else (if i.val < 141 then (-1 : ℤ) else (if i.val < 142 then (0 : ℤ) else (-1 : ℤ)))) else (if i.val < 146 then (if i.val < 144 then (0 : ℤ) else (if i.val < 145 then (0 : ℤ) else (0 : ℤ))) else (if i.val < 147 then (-1 : ℤ) else (if i.val < 148 then (0 : ℤ) else (-1 : ℤ)))))) else (if i.val < 160 then (if i.val < 154 then (if i.val < 151 then (if i.val < 150 then (0 : ℤ) else (1 : ℤ)) else (if i.val < 152 then (0 : ℤ) else (if i.val < 153 then (1 : ℤ) else (0 : ℤ)))) else (if i.val < 157 then (if i.val < 155 then (1 : ℤ) else (if i.val < 156 then (-2 : ℤ) else (-1 : ℤ))) else (if i.val < 158 then (-1 : ℤ) else (if i.val < 159 then (2 : ℤ) else (3 : ℤ))))) else (if i.val < 165 then (if i.val < 162 then (if i.val < 161 then (0 : ℤ) else (-2 : ℤ)) else (if i.val < 163 then (-2 : ℤ) else (if i.val < 164 then (0 : ℤ) else (3 : ℤ)))) else (if i.val < 168 then (if i.val < 166 then (2 : ℤ) else (if i.val < 167 then (-1 : ℤ) else (-1 : ℤ))) else (if i.val < 169 then (-2 : ℤ) else (if i.val < 170 then (1 : ℤ) else (0 : ℤ)))))))))
private def wTriv (i : Fin 171) : ℚ := (wTrivInt i : ℚ)
private def wStdInt (i : Fin 171) : ℤ :=
  (if i.val < 85 then (if i.val < 42 then (if i.val < 21 then (if i.val < 10 then (if i.val < 5 then (if i.val < 2 then (if i.val < 1 then (0 : ℤ) else (-1 : ℤ)) else (if i.val < 3 then (-1 : ℤ) else (if i.val < 4 then (0 : ℤ) else (2 : ℤ)))) else (if i.val < 7 then (if i.val < 6 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 8 then (0 : ℤ) else (if i.val < 9 then (0 : ℤ) else (0 : ℤ))))) else (if i.val < 15 then (if i.val < 12 then (if i.val < 11 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 13 then (-2 : ℤ) else (if i.val < 14 then (0 : ℤ) else (0 : ℤ)))) else (if i.val < 18 then (if i.val < 16 then (0 : ℤ) else (if i.val < 17 then (0 : ℤ) else (1 : ℤ))) else (if i.val < 19 then (1 : ℤ) else (if i.val < 20 then (0 : ℤ) else (0 : ℤ)))))) else (if i.val < 31 then (if i.val < 26 then (if i.val < 23 then (if i.val < 22 then (2 : ℤ) else (-1 : ℤ)) else (if i.val < 24 then (0 : ℤ) else (if i.val < 25 then (0 : ℤ) else (0 : ℤ)))) else (if i.val < 28 then (if i.val < 27 then (-1 : ℤ) else (2 : ℤ)) else (if i.val < 29 then (0 : ℤ) else (if i.val < 30 then (-1 : ℤ) else (0 : ℤ))))) else (if i.val < 36 then (if i.val < 33 then (if i.val < 32 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 34 then (0 : ℤ) else (if i.val < 35 then (-1 : ℤ) else (0 : ℤ)))) else (if i.val < 39 then (if i.val < 37 then (0 : ℤ) else (if i.val < 38 then (0 : ℤ) else (0 : ℤ))) else (if i.val < 40 then (0 : ℤ) else (if i.val < 41 then (0 : ℤ) else (0 : ℤ))))))) else (if i.val < 63 then (if i.val < 52 then (if i.val < 47 then (if i.val < 44 then (if i.val < 43 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 45 then (0 : ℤ) else (if i.val < 46 then (0 : ℤ) else (0 : ℤ)))) else (if i.val < 49 then (if i.val < 48 then (1 : ℤ) else (0 : ℤ)) else (if i.val < 50 then (0 : ℤ) else (if i.val < 51 then (0 : ℤ) else (0 : ℤ))))) else (if i.val < 57 then (if i.val < 54 then (if i.val < 53 then (1 : ℤ) else (0 : ℤ)) else (if i.val < 55 then (0 : ℤ) else (if i.val < 56 then (0 : ℤ) else (0 : ℤ)))) else (if i.val < 60 then (if i.val < 58 then (-2 : ℤ) else (if i.val < 59 then (1 : ℤ) else (0 : ℤ))) else (if i.val < 61 then (0 : ℤ) else (if i.val < 62 then (0 : ℤ) else (1 : ℤ)))))) else (if i.val < 74 then (if i.val < 68 then (if i.val < 65 then (if i.val < 64 then (-2 : ℤ) else (0 : ℤ)) else (if i.val < 66 then (0 : ℤ) else (if i.val < 67 then (-1 : ℤ) else (2 : ℤ)))) else (if i.val < 71 then (if i.val < 69 then (0 : ℤ) else (if i.val < 70 then (0 : ℤ) else (0 : ℤ))) else (if i.val < 72 then (-1 : ℤ) else (if i.val < 73 then (-1 : ℤ) else (0 : ℤ))))) else (if i.val < 79 then (if i.val < 76 then (if i.val < 75 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 77 then (2 : ℤ) else (if i.val < 78 then (-1 : ℤ) else (0 : ℤ)))) else (if i.val < 82 then (if i.val < 80 then (-1 : ℤ) else (if i.val < 81 then (0 : ℤ) else (0 : ℤ))) else (if i.val < 83 then (0 : ℤ) else (if i.val < 84 then (0 : ℤ) else (2 : ℤ)))))))) else (if i.val < 128 then (if i.val < 106 then (if i.val < 95 then (if i.val < 90 then (if i.val < 87 then (if i.val < 86 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 88 then (0 : ℤ) else (if i.val < 89 then (0 : ℤ) else (-1 : ℤ)))) else (if i.val < 92 then (if i.val < 91 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 93 then (0 : ℤ) else (if i.val < 94 then (0 : ℤ) else (0 : ℤ))))) else (if i.val < 100 then (if i.val < 97 then (if i.val < 96 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 98 then (0 : ℤ) else (if i.val < 99 then (0 : ℤ) else (0 : ℤ)))) else (if i.val < 103 then (if i.val < 101 then (0 : ℤ) else (if i.val < 102 then (0 : ℤ) else (0 : ℤ))) else (if i.val < 104 then (0 : ℤ) else (if i.val < 105 then (0 : ℤ) else (0 : ℤ)))))) else (if i.val < 117 then (if i.val < 111 then (if i.val < 108 then (if i.val < 107 then (0 : ℤ) else (1 : ℤ)) else (if i.val < 109 then (0 : ℤ) else (if i.val < 110 then (0 : ℤ) else (0 : ℤ)))) else (if i.val < 114 then (if i.val < 112 then (0 : ℤ) else (if i.val < 113 then (-2 : ℤ) else (0 : ℤ))) else (if i.val < 115 then (0 : ℤ) else (if i.val < 116 then (0 : ℤ) else (0 : ℤ))))) else (if i.val < 122 then (if i.val < 119 then (if i.val < 118 then (1 : ℤ) else (0 : ℤ)) else (if i.val < 120 then (0 : ℤ) else (if i.val < 121 then (0 : ℤ) else (0 : ℤ)))) else (if i.val < 125 then (if i.val < 123 then (1 : ℤ) else (if i.val < 124 then (-2 : ℤ) else (0 : ℤ))) else (if i.val < 126 then (0 : ℤ) else (if i.val < 127 then (0 : ℤ) else (1 : ℤ))))))) else (if i.val < 149 then (if i.val < 138 then (if i.val < 133 then (if i.val < 130 then (if i.val < 129 then (1 : ℤ) else (0 : ℤ)) else (if i.val < 131 then (0 : ℤ) else (if i.val < 132 then (0 : ℤ) else (-2 : ℤ)))) else (if i.val < 135 then (if i.val < 134 then (1 : ℤ) else (0 : ℤ)) else (if i.val < 136 then (0 : ℤ) else (if i.val < 137 then (-1 : ℤ) else (-1 : ℤ))))) else (if i.val < 143 then (if i.val < 140 then (if i.val < 139 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 141 then (0 : ℤ) else (if i.val < 142 then (2 : ℤ) else (-1 : ℤ)))) else (if i.val < 146 then (if i.val < 144 then (0 : ℤ) else (if i.val < 145 then (0 : ℤ) else (0 : ℤ))) else (if i.val < 147 then (-1 : ℤ) else (if i.val < 148 then (2 : ℤ) else (0 : ℤ)))))) else (if i.val < 160 then (if i.val < 154 then (if i.val < 151 then (if i.val < 150 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 152 then (-1 : ℤ) else (if i.val < 153 then (-1 : ℤ) else (0 : ℤ)))) else (if i.val < 157 then (if i.val < 155 then (2 : ℤ) else (if i.val < 156 then (0 : ℤ) else (0 : ℤ))) else (if i.val < 158 then (0 : ℤ) else (if i.val < 159 then (0 : ℤ) else (-1 : ℤ))))) else (if i.val < 165 then (if i.val < 162 then (if i.val < 161 then (0 : ℤ) else (0 : ℤ)) else (if i.val < 163 then (0 : ℤ) else (if i.val < 164 then (0 : ℤ) else (-1 : ℤ)))) else (if i.val < 168 then (if i.val < 166 then (0 : ℤ) else (if i.val < 167 then (0 : ℤ) else (0 : ℤ))) else (if i.val < 169 then (0 : ℤ) else (if i.val < 170 then (2 : ℤ) else (0 : ℤ)))))))))
private def wStd (i : Fin 171) : ℚ := (wStdInt i : ℚ)

private lemma u_props_int :
    (∀ i : Fin 171,
      ((nbs i).map u0Int).sum = -2 * u0Int i ∧ u0Int (rho i) = u0Int i ∧ u0Int (tau i) = u0Int i) ∧
    (∀ i : Fin 171,
      ((nbs i).map u1Int).sum = -2 * u1Int i ∧ u1Int (rho i) = u1Int i ∧ u1Int (tau i) = u1Int i) ∧
    (∀ i : Fin 171,
      ((nbs i).map u2Int).sum = -2 * u2Int i ∧ u2Int (rho i) = u2Int i ∧ u2Int (tau i) = u2Int i) ∧
    (∀ i : Fin 171,
      ((nbs i).map u3Int).sum = -2 * u3Int i ∧ u3Int (rho i) = u3Int i ∧ u3Int (tau i) = u3Int i) :=
  ⟨forall_fin171 _ (by decide), forall_fin171 _ (by decide), forall_fin171 _ (by decide), forall_fin171 _ (by decide)⟩

private lemma cast_list_sum (L : List (Fin 171)) (f : Fin 171 → ℤ) :
    (L.map (fun j => (f j : ℚ))).sum = ((L.map f).sum : ℚ) := by
  induction L with
  | nil => simp
  | cons a t ih => simp [ih]

private lemma u_in_triv_and_eig :
    (u0 ∈ V_triv ∧ T u0 = (-2 : ℚ) • u0) ∧
    (u1 ∈ V_triv ∧ T u1 = (-2 : ℚ) • u1) ∧
    (u2 ∈ V_triv ∧ T u2 = (-2 : ℚ) • u2) ∧
    (u3 ∈ V_triv ∧ T u3 = (-2 : ℚ) • u3) := by
  have hp := u_props_int
  refine ⟨⟨⟨by ext i; change (u0Int (rho i) : ℚ) = (u0Int i : ℚ); exact_mod_cast (hp.1 i).2.1,
            by ext i; change (u0Int (tau i) : ℚ) = (u0Int i : ℚ); exact_mod_cast (hp.1 i).2.2⟩,
           by ext i; rw [T_apply_eq_sum]; change ((nbs i).map (fun j => (u0Int j : ℚ))).sum = -2 * (u0Int i : ℚ); rw [cast_list_sum, (hp.1 i).1]; push_cast; rfl⟩,
          ⟨⟨by ext i; change (u1Int (rho i) : ℚ) = (u1Int i : ℚ); exact_mod_cast (hp.2.1 i).2.1,
            by ext i; change (u1Int (tau i) : ℚ) = (u1Int i : ℚ); exact_mod_cast (hp.2.1 i).2.2⟩,
           by ext i; rw [T_apply_eq_sum]; change ((nbs i).map (fun j => (u1Int j : ℚ))).sum = -2 * (u1Int i : ℚ); rw [cast_list_sum, (hp.2.1 i).1]; push_cast; rfl⟩,
          ⟨⟨by ext i; change (u2Int (rho i) : ℚ) = (u2Int i : ℚ); exact_mod_cast (hp.2.2.1 i).2.1,
            by ext i; change (u2Int (tau i) : ℚ) = (u2Int i : ℚ); exact_mod_cast (hp.2.2.1 i).2.2⟩,
           by ext i; rw [T_apply_eq_sum]; change ((nbs i).map (fun j => (u2Int j : ℚ))).sum = -2 * (u2Int i : ℚ); rw [cast_list_sum, (hp.2.2.1 i).1]; push_cast; rfl⟩,
          ⟨⟨by ext i; change (u3Int (rho i) : ℚ) = (u3Int i : ℚ); exact_mod_cast (hp.2.2.2 i).2.1,
            by ext i; change (u3Int (tau i) : ℚ) = (u3Int i : ℚ); exact_mod_cast (hp.2.2.2 i).2.2⟩,
           by ext i; rw [T_apply_eq_sum]; change ((nbs i).map (fun j => (u3Int j : ℚ))).sum = -2 * (u3Int i : ℚ); rw [cast_list_sum, (hp.2.2.2 i).1]; push_cast; rfl⟩⟩

private def uVec : Fin 4 → V_triv
  | 0 => ⟨u0, u_in_triv_and_eig.1.1⟩
  | 1 => ⟨u1, u_in_triv_and_eig.2.1.1⟩
  | 2 => ⟨u2, u_in_triv_and_eig.2.2.1.1⟩
  | 3 => ⟨u3, u_in_triv_and_eig.2.2.2.1⟩

private lemma uVec_linIndep : LinearIndependent ℚ uVec := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 : (∑ k : Fin 4, c k • (uVec k).1) ⟨98, by decide⟩ = 0 := congrFun (congrArg Subtype.val hc) ⟨98, by decide⟩
  have h1 : (∑ k : Fin 4, c k • (uVec k).1) ⟨84, by decide⟩ = 0 := congrFun (congrArg Subtype.val hc) ⟨84, by decide⟩
  have h2 : (∑ k : Fin 4, c k • (uVec k).1) ⟨113, by decide⟩ = 0 := congrFun (congrArg Subtype.val hc) ⟨113, by decide⟩
  have h3 : (∑ k : Fin 4, c k • (uVec k).1) ⟨144, by decide⟩ = 0 := congrFun (congrArg Subtype.val hc) ⟨144, by decide⟩
  simp only [Fin.sum_univ_four, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul, uVec, u0, u1, u2, u3] at h0 h1 h2 h3
  have hv0 : u0Int ⟨98, by decide⟩ = (-1 : ℤ) ∧ u1Int ⟨98, by decide⟩ = 0 ∧ u2Int ⟨98, by decide⟩ = 0 ∧ u3Int ⟨98, by decide⟩ = 0 := by decide
  have hv1 : u0Int ⟨84, by decide⟩ = 0 ∧ u1Int ⟨84, by decide⟩ = (-1 : ℤ) ∧ u2Int ⟨84, by decide⟩ = 0 ∧ u3Int ⟨84, by decide⟩ = 0 := by decide
  have hv2 : u0Int ⟨113, by decide⟩ = 0 ∧ u1Int ⟨113, by decide⟩ = 0 ∧ u2Int ⟨113, by decide⟩ = (-1 : ℤ) ∧ u3Int ⟨113, by decide⟩ = 0 := by decide
  have hv3 : u0Int ⟨144, by decide⟩ = 0 ∧ u1Int ⟨144, by decide⟩ = 0 ∧ u2Int ⟨144, by decide⟩ = 0 ∧ u3Int ⟨144, by decide⟩ = (-1 : ℤ) := by decide
  rw [hv0.1, hv0.2.1, hv0.2.2.1, hv0.2.2.2] at h0
  rw [hv1.1, hv1.2.1, hv1.2.2.1, hv1.2.2.2] at h1
  rw [hv2.1, hv2.2.1, hv2.2.2.1, hv2.2.2.2] at h2
  rw [hv3.1, hv3.2.1, hv3.2.2.1, hv3.2.2.2] at h3
  push_cast at h0 h1 h2 h3
  intro k
  fin_cases k
  · change c 0 = 0; linarith
  · change c 1 = 0; linarith
  · change c 2 = 0; linarith
  · change c 3 = 0; linarith

private def W_triv : Submodule ℚ (Fin 171 → ℚ) where
  carrier := {v | v ∈ V_triv ∧ ∀ k : Fin 4, dotProduct v (uVec k).1 = 0}
  add_mem' ha hb := ⟨V_triv.add_mem ha.1 hb.1, fun k => by rw [add_dotProduct, ha.2 k, hb.2 k, add_zero]⟩
  zero_mem' := ⟨V_triv.zero_mem, fun _ => zero_dotProduct _⟩
  smul_mem' c _ ha := ⟨V_triv.smul_mem c ha.1, fun k => by rw [smul_dotProduct, ha.2 k, smul_zero]⟩

private lemma uVec_eig (k : Fin 4) : T (uVec k).1 = (-2 : ℚ) • (uVec k).1 := by
  fin_cases k
  · exact u_in_triv_and_eig.1.2
  · exact u_in_triv_and_eig.2.1.2
  · exact u_in_triv_and_eig.2.2.1.2
  · exact u_in_triv_and_eig.2.2.2.2

private lemma T_maps_W_triv : ∀ v ∈ W_triv, T v ∈ W_triv := by
  intro v ⟨hv, horth⟩
  refine ⟨T_maps_triv v hv, fun k => ?_⟩
  rw [dot_T_symm, uVec_eig k, dotProduct_smul, horth k, smul_zero]

private lemma T_add_two_maps_triv_to_W (v : Fin 171 → ℚ) (hv : v ∈ V_triv) :
    T v + (2 : ℚ) • v ∈ W_triv := by
  refine ⟨V_triv.add_mem (T_maps_triv v hv) (V_triv.smul_mem 2 hv), fun k => ?_⟩
  rw [add_dotProduct, smul_dotProduct, dot_T_symm, uVec_eig k, dotProduct_smul]
  simp only [smul_eq_mul]; ring

private lemma finrank_W_triv_le : Module.finrank ℚ W_triv ≤ 29 := by
  let W_sub : Submodule ℚ V_triv := W_triv.comap V_triv.subtype
  let E_sub : Submodule ℚ V_triv := Submodule.span ℚ (Set.range uVec)
  have hdisj : Disjoint W_sub E_sub := by
    rw [Submodule.disjoint_def]
    intro x hxW hxE
    have horth : ∀ k : Fin 4, dotProduct x.1 (uVec k).1 = 0 := hxW.2
    have horth_span : ∀ y ∈ E_sub, dotProduct x.1 y.1 = 0 := by
      intro y hy
      refine Submodule.span_induction (p := fun y _ => dotProduct x.1 y.1 = 0) ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨k, rfl⟩; exact horth k
      · exact dotProduct_zero _
      · intro a b _ _ ha hb; simp only [Submodule.coe_add, dotProduct_add, ha, hb, add_zero]
      · intro c a _ ha; simp only [SetLike.val_smul, dotProduct_smul, ha, smul_zero]
    have hdot_zero : dotProduct x.1 x.1 = 0 := horth_span x hxE
    apply Subtype.ext
    ext i
    have hsum_zero : ∑ j : Fin 171, (x.1 j) ^ 2 = 0 := by
      simpa [dotProduct, sq] using hdot_zero
    have hsq : (x.1 i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x.1 j))).mp hsum_zero i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hsq
  have hfinE : Module.finrank ℚ E_sub = 4 := by
    rw [finrank_span_eq_card uVec_linIndep, Fintype.card_fin]
  have hfinW : Module.finrank ℚ W_sub = Module.finrank ℚ W_triv := by
    refine LinearEquiv.finrank_eq
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hsum : Module.finrank ℚ W_sub + Module.finrank ℚ E_sub ≤ Module.finrank ℚ V_triv := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq W_sub E_sub
    rw [hdisj.eq_bot, finrank_bot, add_zero] at h
    have hle := Submodule.finrank_le (W_sub ⊔ E_sub)
    omega
  have htriv := finrank_V_triv_le
  omega

-- Quadratic factor g = X^2 + X - 1
private noncomputable def gPoly : Polynomial ℚ := X ^ 2 + X - 1

private lemma gPoly_irred : Irreducible gPoly := by
  have hdeg : gPoly.natDegree = 2 := by
    unfold gPoly
    compute_degree!
  have hmon : gPoly.Monic := by
    unfold gPoly
    rw [show X ^ 2 + X - (1 : Polynomial ℚ) = X ^ 2 + (X - 1) by ring]
    exact (monic_X_pow 2).add_of_left (by compute_degree!)
  have hno_root : ∀ r : ℚ, Polynomial.eval r gPoly ≠ 0 := by
    intro r hr
    simp only [gPoly, eval_sub, eval_add, eval_pow, eval_X, eval_one] at hr
    have hden_pos : (0 : ℚ) < r.den := Nat.cast_pos.mpr r.pos
    have hrat : (r.num : ℚ) / (r.den : ℚ) = r := Rat.num_div_den r
    rw [← hrat] at hr
    have hmul : (r.num : ℚ) ^ 2 + (r.num : ℚ) * (r.den : ℚ) - (r.den : ℚ) ^ 2 = 0 := by
      field_simp at hr
      linarith
    have hint : r.num ^ 2 + r.num * (r.den : ℤ) - (r.den : ℤ) ^ 2 = 0 := by exact_mod_cast hmul
    have hcop : Nat.Coprime r.num.natAbs r.den := r.reduced
    have hnot_both_even : ¬ (2 ∣ r.num.natAbs ∧ 2 ∣ r.den) := by
      rintro ⟨h1, h2⟩
      have hdvd : 2 ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd h1 h2
      rw [hcop] at hdvd
      omega
    have hmod2 : (r.num ^ 2 + r.num * (r.den : ℤ) - (r.den : ℤ) ^ 2) % 2 = 0 := by rw [hint]; rfl
    have hna : (r.num.natAbs : ℤ) % 2 = r.num % 2 := by
      rcases Int.natAbs_eq r.num with h | h <;> omega
    rcases Int.emod_two_eq_zero_or_one r.num with hn | hn <;>
      rcases Int.emod_two_eq_zero_or_one (r.den : ℤ) with hd | hd
    · exact hnot_both_even ⟨by omega, by omega⟩
    · have : (r.num ^ 2 + r.num * (r.den : ℤ) - (r.den : ℤ) ^ 2) % 2 = 1 := by
        simp [sq, Int.sub_emod, Int.add_emod, Int.mul_emod, hn, hd]
      omega
    · have : (r.num ^ 2 + r.num * (r.den : ℤ) - (r.den : ℤ) ^ 2) % 2 = 1 := by
        simp [sq, Int.sub_emod, Int.add_emod, Int.mul_emod, hn, hd]
      omega
    · have : (r.num ^ 2 + r.num * (r.den : ℤ) - (r.den : ℤ) ^ 2) % 2 = 1 := by
        simp [sq, Int.sub_emod, Int.add_emod, Int.mul_emod, hn, hd]
      omega
  rw [irreducible_iff]
  refine ⟨fun hu => by have := natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
  intro p q hpq
  have hp0 : p ≠ 0 := by rintro rfl; simp at hpq; exact hmon.ne_zero hpq
  have hq0 : q ≠ 0 := by rintro rfl; simp at hpq; exact hmon.ne_zero hpq
  have hdsum : p.natDegree + q.natDegree = 2 := by rw [← natDegree_mul hp0 hq0, ← hpq, hdeg]
  by_cases hp : p.natDegree = 0
  · left; exact isUnit_iff_degree_eq_zero.mpr (natDegree_eq_zero_iff_degree_le_zero.mp hp |>.antisymm (zero_le_degree_iff.mpr hp0))
  · by_cases hq : q.natDegree = 0
    · right; exact isUnit_iff_degree_eq_zero.mpr (natDegree_eq_zero_iff_degree_le_zero.mp hq |>.antisymm (zero_le_degree_iff.mpr hq0))
    · exfalso
      have hp1 : p.natDegree = 1 := by omega
      have hroot : Polynomial.eval (-p.coeff 0 / p.coeff 1) p = 0 := by
        set r0 : ℚ := -p.coeff 0 / p.coeff 1
        have hp_eq : p = C (p.coeff 1) * X + C (p.coeff 0) :=
          eq_X_add_C_of_natDegree_le_one (by omega : p.natDegree ≤ 1)
        have hc1 : p.coeff 1 ≠ 0 := by
          rw [← hp1]; exact leadingCoeff_ne_zero.mpr hp0
        rw [hp_eq]
        simp only [eval_add, eval_mul, eval_C, eval_X, r0]
        rw [mul_comm, div_mul_cancel₀ _ hc1]
        ring
      have hrg : Polynomial.eval (-p.coeff 0 / p.coeff 1) gPoly = 0 := by
        rw [hpq, eval_mul, hroot, zero_mul]
      exact hno_root _ hrg

-- Verify wTriv and wStd satisfy (A^2 + A - I) w = 0
private lemma w_props_int :
    (∀ i : Fin 171,
      ((nbs i).map (fun j => ((nbs j).map wTrivInt).sum)).sum +
      ((nbs i).map wTrivInt).sum - wTrivInt i = 0 ∧
      wTrivInt (rho i) = wTrivInt i ∧ wTrivInt (tau i) = wTrivInt i) ∧
    wTrivInt ⟨1, by decide⟩ ≠ 0 ∧
    (∀ i : Fin 171,
      ((nbs i).map (fun j => ((nbs j).map wStdInt).sum)).sum +
      ((nbs i).map wStdInt).sum - wStdInt i = 0 ∧
      wStdInt i + wStdInt (rho i) + wStdInt (rho (rho i)) = 0 ∧
      wStdInt (tau i) = wStdInt i) ∧
    wStdInt ⟨1, by decide⟩ ≠ 0 :=
  ⟨forall_fin171 _ (by decide), by decide, forall_fin171 _ (by decide), by decide⟩

private lemma wTriv_spec : wTriv ∈ W_triv ∧ wTriv ≠ 0 ∧ aeval T gPoly wTriv = 0 := by
  have hp := w_props_int
  have htriv : wTriv ∈ V_triv :=
    ⟨by ext i; change (wTrivInt (rho i) : ℚ) = (wTrivInt i : ℚ); exact_mod_cast (hp.1 i).2.1,
     by ext i; change (wTrivInt (tau i) : ℚ) = (wTrivInt i : ℚ); exact_mod_cast (hp.1 i).2.2⟩
  have hann : aeval T gPoly wTriv = 0 := by
    ext i
    simp only [gPoly, map_sub, map_add, map_one, aeval_X, LinearMap.sub_apply,
      LinearMap.add_apply, Module.End.one_apply, sq, map_mul, Module.End.mul_apply,
      Pi.sub_apply, Pi.add_apply, Pi.zero_apply]
    rw [T_apply_eq_sum, T_apply_eq_sum]
    have h1 : ∀ j : Fin 171, T wTriv j = (((nbs j).map wTrivInt).sum : ℚ) := by
      intro j; rw [T_apply_eq_sum]; exact cast_list_sum (nbs j) wTrivInt
    rw [show (nbs i).map (T wTriv) = (nbs i).map (fun j => (((nbs j).map wTrivInt).sum : ℚ)) from
      List.map_congr_left (fun j _ => h1 j)]
    change (((nbs i).map (fun j => (((nbs j).map wTrivInt).sum : ℚ))).sum) +
      (((nbs i).map (fun j => (wTrivInt j : ℚ))).sum) - (wTrivInt i : ℚ) = 0
    rw [cast_list_sum (nbs i), cast_list_sum (nbs i)]
    exact_mod_cast (hp.1 i).1
  have hW : wTriv ∈ W_triv := by
    refine ⟨htriv, fun k => ?_⟩
    have h0 : dotProduct (aeval T gPoly wTriv) (uVec k).1 = 0 := by rw [hann, zero_dotProduct]
    simp only [gPoly, map_sub, map_add, map_one, aeval_X, LinearMap.sub_apply,
      LinearMap.add_apply, Module.End.one_apply, sq, map_mul, Module.End.mul_apply,
      sub_dotProduct, add_dotProduct, dot_T_symm, uVec_eig k, dotProduct_smul,
      smul_eq_mul] at h0
    linarith
  have hne : wTriv ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨1, by decide⟩
    simp only [wTriv, Pi.zero_apply, Int.cast_eq_zero] at this
    exact hp.2.1 this
  exact ⟨hW, hne, hann⟩

private lemma wStd_spec : wStd ∈ V_stdP ∧ wStd ≠ 0 ∧ aeval T gPoly wStd = 0 := by
  have hp := w_props_int
  have hstd : wStd ∈ V_stdP :=
    ⟨by ext i; change (wStdInt i : ℚ) + (wStdInt (rho i) : ℚ) + (wStdInt (rho (rho i)) : ℚ) = 0; exact_mod_cast (hp.2.2.1 i).2.1,
     by ext i; change (wStdInt (tau i) : ℚ) = (wStdInt i : ℚ); exact_mod_cast (hp.2.2.1 i).2.2⟩
  have hann : aeval T gPoly wStd = 0 := by
    ext i
    simp only [gPoly, map_sub, map_add, map_one, aeval_X, LinearMap.sub_apply,
      LinearMap.add_apply, Module.End.one_apply, sq, map_mul, Module.End.mul_apply,
      Pi.sub_apply, Pi.add_apply, Pi.zero_apply]
    rw [T_apply_eq_sum, T_apply_eq_sum]
    have h1 : ∀ j : Fin 171, T wStd j = (((nbs j).map wStdInt).sum : ℚ) := by
      intro j; rw [T_apply_eq_sum]; exact cast_list_sum (nbs j) wStdInt
    rw [show (nbs i).map (T wStd) = (nbs i).map (fun j => (((nbs j).map wStdInt).sum : ℚ)) from
      List.map_congr_left (fun j _ => h1 j)]
    change (((nbs i).map (fun j => (((nbs j).map wStdInt).sum : ℚ))).sum) +
      (((nbs i).map (fun j => (wStdInt j : ℚ))).sum) - (wStdInt i : ℚ) = 0
    rw [cast_list_sum (nbs i), cast_list_sum (nbs i)]
    exact_mod_cast (hp.2.2.1 i).1
  have hne : wStd ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨1, by decide⟩
    simp only [wStd, Pi.zero_apply, Int.cast_eq_zero] at this
    exact hp.2.2.2 this
  exact ⟨hstd, hne, hann⟩

/-!
## Part 5: Assemble annihilating polynomial of degree `≤ 85` and conclude `OMA.disproof`
-/

private lemma aeval_restrict_val {U : Submodule ℚ (Fin 171 → ℚ)} (hU : ∀ v ∈ U, T v ∈ U)
    (p : Polynomial ℚ) (u : U) :
    ((aeval (T.restrict hU) p u : U) : Fin 171 → ℚ) = aeval T p u.1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, Module.End.mul_apply,
      LinearMap.smul_apply, Module.End.one_apply, SetLike.val_smul]
    congr 1
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [pow_succ', Module.End.mul_apply]
      change T ((T.restrict hU ^ n) u).1 = T ((T ^ n) u.1)
      rw [ih]

private lemma irred_dvd_of_ann {U : Submodule ℚ (Fin 171 → ℚ)} (hU : ∀ v ∈ U, T v ∈ U)
    (P : Polynomial ℚ) (hP : aeval (T.restrict hU) P = 0)
    (w : U) (hw_ne : w ≠ 0) (hw_g : aeval T gPoly w.1 = 0) :
    gPoly ∣ P := by
  by_contra hndvd
  have hcop : IsCoprime gPoly P := gPoly_irred.coprime_iff_not_dvd.mpr hndvd
  rcases hcop with ⟨a, b, hab⟩
  have hwg : aeval (T.restrict hU) gPoly w = 0 := by
    apply Subtype.ext
    rw [aeval_restrict_val, hw_g]
    rfl
  have h1 : aeval (T.restrict hU) (1 : Polynomial ℚ) w = 0 := by
    rw [← hab, map_add, map_mul, map_mul, LinearMap.add_apply, Module.End.mul_apply,
      Module.End.mul_apply, hwg, map_zero, hP, LinearMap.zero_apply, map_zero, add_zero]
  simp only [map_one, Module.End.one_apply] at h1
  exact hw_ne h1

private lemma aeval_A_eq_zero_of_aeval_T (Q : Polynomial ℚ) (hQ : aeval T Q = 0) :
    aeval A Q = 0 := by
  have hpow : ∀ n : ℕ, Matrix.toLin' (A ^ n) = T ^ n := by
    intro n
    induction n with
    | zero => simp [Matrix.toLin'_one]; rfl
    | succ n ih => rw [pow_succ', pow_succ', Matrix.toLin'_mul, ih]; rfl
  have hhom : ∀ p : Polynomial ℚ, Matrix.toLin' (aeval A p) = aeval T p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial n a =>
      simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul, hpow]
  have h0 : Matrix.toLin' (aeval A Q) = 0 := by rw [hhom, hQ]
  exact Matrix.toLin'.injective (by simpa using h0)

private lemma spectralCount_17_le_85 : spectralCount 17 ≤ 85 := by
  let fW : Module.End ℚ W_triv := T.restrict T_maps_W_triv
  let fS : Module.End ℚ V_stdP := T.restrict T_maps_stdP
  let PW : Polynomial ℚ := fW.charpoly
  let PS : Polynomial ℚ := fS.charpoly
  have hPW_ann : aeval fW PW = 0 := LinearMap.aeval_self_charpoly fW
  have hPS_ann : aeval fS PS = 0 := LinearMap.aeval_self_charpoly fS
  have hPW_mon : PW.Monic := LinearMap.charpoly_monic fW
  have hPS_mon : PS.Monic := LinearMap.charpoly_monic fS
  have hPW_deg : PW.natDegree ≤ 29 := by
    rw [LinearMap.charpoly_natDegree]
    exact finrank_W_triv_le
  have hPS_deg : PS.natDegree ≤ 57 := by
    rw [LinearMap.charpoly_natDegree]
    exact finrank_V_stdP_le
  have hg_dvd_PW : gPoly ∣ PW :=
    irred_dvd_of_ann T_maps_W_triv PW hPW_ann ⟨wTriv, wTriv_spec.1⟩
      (fun h => wTriv_spec.2.1 (congrArg Subtype.val h)) wTriv_spec.2.2
  have hg_dvd_PS : gPoly ∣ PS :=
    irred_dvd_of_ann T_maps_stdP PS hPS_ann ⟨wStd, wStd_spec.1⟩
      (fun h => wStd_spec.2.1 (congrArg Subtype.val h)) wStd_spec.2.2
  rcases hg_dvd_PW with ⟨RW, hPW_eq⟩
  rcases hg_dvd_PS with ⟨RS, hPS_eq⟩
  have hg_deg : gPoly.natDegree = 2 := by unfold gPoly; compute_degree!
  have hg_ne : gPoly ≠ 0 := gPoly_irred.ne_zero
  have hRW_ne : RW ≠ 0 := by rintro rfl; simp at hPW_eq; exact hPW_mon.ne_zero hPW_eq
  have hRW_deg : RW.natDegree ≤ 27 := by
    have := natDegree_mul hg_ne hRW_ne
    rw [← hPW_eq, hg_deg] at this
    omega
  let Q : Polynomial ℚ := (X + C 2) * RW * PS
  have hQ_ne : Q ≠ 0 := by
    have hX2 : (X + C (2 : ℚ)) ≠ 0 := (monic_X_add_C 2).ne_zero
    exact mul_ne_zero (mul_ne_zero hX2 hRW_ne) hPS_mon.ne_zero
  have hQ_deg : Q.natDegree ≤ 85 := by
    have hX2_deg : (X + C (2 : ℚ)).natDegree = 1 := natDegree_X_add_C 2
    calc Q.natDegree ≤ ((X + C 2) * RW).natDegree + PS.natDegree := natDegree_mul_le
      _ ≤ (X + C (2 : ℚ)).natDegree + RW.natDegree + PS.natDegree := by linarith [natDegree_mul_le (p := X + C (2 : ℚ)) (q := RW)]
      _ ≤ 1 + 27 + 57 := by omega
      _ = 85 := by norm_num
  have hQ_ann_triv : ∀ v ∈ V_triv, aeval T Q v = 0 := by
    intro v hv
    have hQ_fac : Q = RS * PW * (X + C 2) := by
      simp only [Q, hPW_eq, hPS_eq]; ring
    rw [hQ_fac, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
    simp only [map_add, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
      LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply]
    have hw : T v + (2 : ℚ) • v ∈ W_triv := T_add_two_maps_triv_to_W v hv
    have hPW_v : aeval T PW (T v + (2 : ℚ) • v) = 0 := by
      have h := aeval_restrict_val T_maps_W_triv PW ⟨T v + (2 : ℚ) • v, hw⟩
      rw [hPW_ann] at h
      simpa using h.symm
    rw [← map_add, ← map_add, hPW_v, map_zero]
  have hQ_ann_sign : ∀ v ∈ V_sign, aeval T Q v = 0 := by
    intro v hv
    apply D_inj_on_V_sign (aeval T Q v)
    · have hvR : R_op (aeval T Q v) = aeval T Q v := by
        rw [← aeval_T_R_comm, hv.1]
      have hvS : S_op (aeval T Q v) = -aeval T Q v := by
        rw [← aeval_T_comm_op S_op T_S_comm Q v, hv.2, map_neg]
      exact ⟨hvR, hvS⟩
    · rw [aeval_T_D_comm]
      exact hQ_ann_triv (D_op v) (D_maps_sign_to_triv v hv)
  have hQ_ann_stdP : ∀ v ∈ V_stdP, aeval T Q v = 0 := by
    intro v hv
    simp only [Q, map_mul, Module.End.mul_apply]
    have hPS_v : aeval T PS v = 0 := by
      have h := aeval_restrict_val T_maps_stdP PS ⟨v, hv⟩
      rw [hPS_ann] at h
      simpa using h.symm
    rw [hPS_v, map_zero, map_zero]
  have hQ_ann_stdM : ∀ v ∈ V_stdM, aeval T Q v = 0 := by
    intro v hv
    let w := R_op v - R_op (R_op v)
    have hw : w ∈ V_stdP := by
      constructor
      · simp only [w, map_sub, R_cube]; abel
      · simp only [w, map_sub, S_R_comm, R_cube, hv.2, map_neg]; abel
    have hqw : aeval T Q w = 0 := hQ_ann_stdP w hw
    have h3 : (-3 : ℚ) • aeval T Q v = 0 := by
      have hrel : R_op w - R_op (R_op w) = (-3 : ℚ) • v := by
        have hsum := hv.1
        ext i
        have hi := congrFun hsum i
        simp only [w, map_sub, R_cube, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
        linarith
      rw [← map_smul, ← hrel, map_sub, aeval_T_R_comm, aeval_T_R_comm, aeval_T_R_comm, hqw, map_zero, map_zero, sub_self]
    exact (smul_eq_zero.mp h3).resolve_left (by norm_num)
  have hQ_ann_T : aeval T Q = 0 := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨v1, h1, v2, h2, v3, h3, v4, h4, h6⟩ := decomp_six v
    have h6q : (6 : ℚ) • aeval T Q v = 0 := by
      rw [← map_smul, h6, map_add, map_add, map_add,
        hQ_ann_triv v1 h1, hQ_ann_sign v2 h2, hQ_ann_stdP v3 h3, hQ_ann_stdM v4 h4]
      simp
    exact (smul_eq_zero.mp h6q).resolve_left (by norm_num)
  have hQ_ann_A : aeval (adj 17) Q = 0 := by
    rw [← A_eq_adj17]
    exact aeval_A_eq_zero_of_aeval_T Q hQ_ann_T
  have hdvd : minpoly ℚ (adj 17) ∣ Q := minpoly.dvd ℚ (adj 17) hQ_ann_A
  unfold spectralCount
  exact le_trans (Polynomial.natDegree_le_of_dvd hdvd hQ_ne) hQ_deg

private lemma disproof_main : ¬ (type_of% @OMA.S_oeis_a263511.main) := by
  intro h
  have h9 := h 9 (by omega)
  have h17 : 2 * 9 - 1 = 17 := by omega
  rw [h17, onCount_nine] at h9
  have hle := spectralCount_17_le_85
  omega

end OMA.P_oeis_a263511

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a263511.main) :=
  OMA.P_oeis_a263511.disproof_main
