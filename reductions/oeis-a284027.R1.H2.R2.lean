import OMAReductions.R_oeis_a284027_R1

/-!
Rule 782's near-axis oscillator follows from an invariant supported by two
even-time cells. The published moving axis band is by @qu1r0ra.
The checkerboard freezing argument is adapted from @thehalvo, PR #136697.
The axis-to-diagonal recurrence uses the observation of @steven-khimba.
-/

namespace OMA.R_oeis_a284027_R1_H2_R2

open OMA.S_oeis_a284027 OMA.R_oeis_a284027_R1

/-- The east anchor of the first exterior shell. -/
def H1 : Prop := ∀ t : ℕ, 28 ≤ t → t % 2 = 0 → cell 782 t 7 3 = true

/-- The north anchor of the first exterior shell. -/
def H2 : Prop := ∀ t : ℕ, 28 ≤ t → t % 2 = 0 → cell 782 t 6 4 = true

section

private lemma evolve (t : ℕ) (i j : ℤ) :
    cell 782 (t + 1) i j =
      (782 : ℕ).testBit ((cell 782 t i j).toNat +
        2 * ((cell 782 t (i+1) j).toNat + (cell 782 t (i-1) j).toNat +
          (cell 782 t i (j+1)).toNat + (cell 782 t i (j-1)).toNat)) := rfl

private lemma twice (c e w n s : Bool) :
    let U (x : Bool) := (782 : ℕ).testBit (x.toNat + 2 * (e.toNat+w.toNat+n.toNat+s.toNat))
    U (U c) = U c := by
  cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> rfl

private lemma paired (t : ℕ) (i j : ℤ) (h : ((t : ℤ) - i - j) % 2 = 0) :
    cell 782 (t+1) i j = cell 782 t i j := by
  induction t generalizing i j with
  | zero =>
    have dead (x y : ℤ) (hp : (x+y)%2=1) : cell 782 0 x y = false := by
      have hn : ¬ (x=0 ∧ y=0) := by omega
      simp [cell, hn]
    rw [evolve, dead (i+1) j (by omega), dead (i-1) j (by omega),
      dead i (j+1) (by omega), dead i (j-1) (by omega)]
    cases cell 782 0 i j <;> rfl
  | succ t ih =>
    rw [evolve (t+1), ih (i+1) j (by omega), ih (i-1) j (by omega),
      ih i (j+1) (by omega), ih i (j-1) (by omega), evolve t i j]
    exact twice _ _ _ _ _

private lemma origin (t : ℕ) : cell 782 t 0 0 = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ns := cell_swap t 1 0
    have ew := cell_neg_i t 1 0
    have ny := cell_neg_j t 0 1
    rw [evolve]
    norm_num only
    rw [ih, ew, ny, ns]
    cases cell 782 t 1 0 <;> rfl

private lemma evolve_at (t u : ℕ) (hu : u = t + 1) (i j : ℤ) :
    cell 782 u i j =
      (782 : ℕ).testBit ((cell 782 t i j).toNat +
        2 * ((cell 782 t (i+1) j).toNat + (cell 782 t (i-1) j).toNat +
          (cell 782 t i (j+1)).toNat + (cell 782 t i (j-1)).toNat)) := by
  subst u
  exact evolve t i j

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private lemma early (t : ℕ) (ht : 22 ≤ t) (hu : t < 28) :
    cell 782 t 2 0 = false ∧
      cell 782 t 1 0 = decide (t % 4 = 1 ∨ t % 4 = 2) := by
  interval_cases t <;>
    simp only [evolve_at 26 27 rfl, evolve_at 25 26 rfl, evolve_at 24 25 rfl,
      evolve_at 23 24 rfl, evolve_at 22 23 rfl, cell_eq_gridVal 22 le_rfl] <;> decide

private lemma middle_next (t : ℕ) (ht : 22 ≤ t) (small : cell 782 t 2 0 = false)
    (middle : ∀ x : ℕ, 3 ≤ x → x + 17 ≤ t + 1 → cell 782 t x 0 = false) :
    ∀ x : ℕ, 3 ≤ x → x + 17 ≤ (t+1) + 1 → cell 782 (t+1) x 0 = false := by
  apply mid_step t _ middle small
  clear middle small
  induction t, ht using Nat.le_induction with
  | base => exact inv_base
  | succ t ht ih => exact inv_step t ht ih

private lemma middle_at_base (t : ℕ) (hl : 22 ≤ t) :
    t ≤ 28 → ∀ x : ℕ, 3 ≤ x → x + 17 ≤ t+1 → cell 782 t x 0 = false := by
  induction t, hl using Nat.le_induction with
  | base => intro _; exact mid_base
  | succ t hl ih =>
    intro hu
    exact middle_next t hl (early t hl (by omega)).1 (ih (by omega))

private lemma phases (t : ℕ) :
    (if t % 2 = 1 then decide (t % 4 = 1 ∨ t % 4 = 2)
      else !decide (t % 4 = 2 ∨ t % 4 = 3)) =
        decide ((t+1) % 4 = 1 ∨ (t+1) % 4 = 2) ∧
    (if t % 2 = 1 then decide (t % 4 = 1 ∨ t % 4 = 2)
      else decide (t % 4 = 2 ∨ t % 4 = 3)) =
        decide ((t+1) % 4 = 2 ∨ (t+1) % 4 = 3) := by
  have hm : t % 4 < 4 := Nat.mod_lt _ (by decide)
  have h : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases h with h | h | h | h
  · have parity : t % 2 = 0 := by omega
    have next : (t+1) % 4 = 1 := by omega
    simp [h, parity, next]
  · have parity : t % 2 = 1 := by omega
    have next : (t+1) % 4 = 2 := by omega
    simp [h, parity, next]
  · have parity : t % 2 = 0 := by omega
    have next : (t+1) % 4 = 3 := by omega
    simp [h, parity, next]
  · have parity : t % 2 = 1 := by omega
    have next : (t+1) % 4 = 0 := by omega
    simp [h, parity, next]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private lemma baseAxis :
    cell 782 28 1 0 = false ∧
    cell 782 28 1 1 = false ∧
    cell 782 28 2 0 = false ∧
    cell 782 28 2 1 = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [evolve_at 27 28 rfl, evolve_at 26 27 rfl, evolve_at 25 26 rfl,
      evolve_at 24 25 rfl, evolve_at 23 24 rfl, evolve_at 22 23 rfl,
      cell_eq_gridVal 22 le_rfl] <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private lemma baseInner :
    cell 782 28 2 2 = false ∧
    cell 782 28 3 1 = false ∧
    cell 782 28 3 2 = false ∧
    cell 782 28 3 3 = false := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [evolve_at 27 28 rfl, evolve_at 26 27 rfl, evolve_at 25 26 rfl,
      evolve_at 24 25 rfl, evolve_at 23 24 rfl, evolve_at 22 23 rfl,
      cell_eq_gridVal 22 le_rfl] <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private lemma baseBridge :
    cell 782 28 4 1 = true ∧
    cell 782 28 4 2 = false ∧
    cell 782 28 4 3 = true ∧
    cell 782 28 5 2 = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [evolve_at 27 28 rfl, evolve_at 26 27 rfl, evolve_at 25 26 rfl,
      evolve_at 24 25 rfl, evolve_at 23 24 rfl, evolve_at 22 23 rfl,
      cell_eq_gridVal 22 le_rfl] <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private lemma baseShell :
    cell 782 28 5 1 = false ∧
    cell 782 28 5 3 = false := by
  refine ⟨?_, ?_⟩ <;>
    simp only [evolve_at 27 28 rfl, evolve_at 26 27 rfl, evolve_at 25 26 rfl,
      evolve_at 24 25 rfl, evolve_at 23 24 rfl, evolve_at 22 23 rfl,
      cell_eq_gridVal 22 le_rfl] <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem main : H1 → H2 → OMA.R_oeis_a284027_R1.H2 := by
  intro east north
  let stable (u : ℕ) :=
    cell 782 u 1 0 = decide (u % 4 = 1 ∨ u % 4 = 2) ∧
    cell 782 u 1 1 = decide (u % 4 = 2 ∨ u % 4 = 3) ∧
    cell 782 u 2 0 = false ∧ cell 782 u 2 1 = true ∧
    cell 782 u 2 2 = false ∧ cell 782 u 3 1 = false ∧ cell 782 u 3 2 = false ∧
    cell 782 u 3 3 = false ∧ cell 782 u 4 1 = true ∧ cell 782 u 4 2 = false ∧
    (∀ x : ℕ, 3 ≤ x → x + 17 ≤ u+1 → cell 782 u x 0 = false) ∧
    cell 782 u 4 3 = true ∧ cell 782 u 5 2 = true ∧
    cell 782 u 5 1 = false ∧ cell 782 u 5 3 = false ∧
    (u % 2 = 1 → cell 782 u 6 3 = false)
  have run (t : ℕ) (ht : 28 ≤ t) : stable t := by
    induction t, ht using Nat.le_induction with
    | base =>
      obtain ⟨ax, dg, c20, c21⟩ := baseAxis
      obtain ⟨c22, c31, c32, c33⟩ := baseInner
      obtain ⟨c41, c42, c43, c52⟩ := baseBridge
      obtain ⟨c51, c53⟩ := baseShell
      exact ⟨ax, dg, c20, c21, c22, c31, c32, c33, c41, c42,
        middle_at_base 28 (by decide) le_rfl, c43, c52, c51, c53, by decide⟩
    | succ t ht ih =>
      obtain ⟨axis, diag, c20, c21, c22, c31, c32, c33, c41, c42, middle,
        c43, c52, c51, c53, c63⟩ := ih
      have a3 : cell 782 t 3 0 = false := middle 3 (by decide) (by omega)
      have a4 : cell 782 t 4 0 = false := middle 4 (by decide) (by omega)
      have a5 : cell 782 t 5 0 = false := middle 5 (by decide) (by omega)
      have middle' := middle_next t (by omega) c20 middle
      have h12 := cell_swap t 2 1
      have h23 := cell_swap t 3 2
      have h34 := cell_swap t 4 3
      have h01 := cell_swap t 1 0
      have neg := cell_neg_j t 1 1
      have ph := phases t
      by_cases odd : t % 2 = 1
      · have axis' := (if_pos odd).symm.trans ph.1
        have diag' := (if_pos odd).symm.trans ph.2
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, middle', ?_, ?_, ?_, ?_, ?_⟩
        · rw [paired t 1 0 (by omega), axis, axis']
        · rw [evolve]
          norm_num only
          rw [h12, h01, c21, axis, diag, ← diag']
          cases decide (t % 4 = 2 ∨ t % 4 = 3) <;>
            cases decide (t % 4 = 1 ∨ t % 4 = 2) <;> rfl
        · rw [evolve]
          norm_num only
          rw [cell_neg_j t 2 1, a3, c20, axis, c21]
          cases decide (t % 4 = 1 ∨ t % 4 = 2) <;> rfl
        · rw [paired t 2 1 (by omega), c21]
        · rw [evolve]
          norm_num only
          rw [h23, h12, c22, c32, c21]; rfl
        · rw [evolve]
          norm_num only
          rw [c31, c41, c21, c32, a3]; rfl
        · rw [paired t 3 2 (by omega), c32]
        · rw [evolve]
          norm_num only
          rw [h23, h34, c33, c32, c43]; rfl
        · rw [paired t 4 1 (by omega), c41]
        · rw [evolve]
          norm_num only
          rw [c42, c32, c43, c41, c52]; rfl
        · rw [paired t 4 3 (by omega), c43]
        · rw [paired t 5 2 (by omega), c52]
        · rw [evolve]
          norm_num only
          rw [c51, c41, c52, a5]
          cases cell 782 t 6 1 <;> rfl
        · rw [evolve]
          norm_num only
          rw [c53, c63 odd, c43, c52]
          cases cell 782 t 5 4 <;> rfl
        · intro nextOdd
          omega
      · have even : t % 2 = 0 := by omega
        have axis' := (if_neg odd).symm.trans ph.1
        have diag' := (if_neg odd).symm.trans ph.2
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, middle', ?_, ?_, ?_, ?_, ?_⟩
        · rw [evolve]
          norm_num only
          rw [neg, axis, c20, origin, diag, ← axis']
          cases decide (t % 4 = 1 ∨ t % 4 = 2) <;>
            cases decide (t % 4 = 2 ∨ t % 4 = 3) <;> rfl
        · rw [paired t 1 1 (by omega), diag, diag']
        · rw [paired t 2 0 (by omega), c20]
        · rw [evolve]
          norm_num only
          rw [c21, c31, diag, c22, c20]
          cases decide (t % 4 = 2 ∨ t % 4 = 3) <;> rfl
        · rw [paired t 2 2 (by omega), c22]
        · rw [paired t 3 1 (by omega), c31]
        · rw [evolve]
          norm_num only
          rw [c32, c42, c22, c33, c31]; rfl
        · rw [paired t 3 3 (by omega), c33]
        · rw [evolve]
          norm_num only
          rw [c41, c31, c42, a4]
          cases cell 782 t 5 1 <;> rfl
        · rw [paired t 4 2 (by omega), c42]
        · rw [evolve]
          norm_num only
          rw [c43, c53, c33, c42]
          cases cell 782 t 4 4 <;> rfl
        · rw [evolve]
          norm_num only
          rw [c52, c42, c53, c51]
          cases cell 782 t 6 2 <;> rfl
        · rw [paired t 5 1 (by omega), c51]
        · rw [paired t 5 3 (by omega), c53]
        · intro _
          rw [evolve]
          norm_num only
          rw [east t ht even, c53, north t ht even]
          cases cell 782 t 6 3 <;> cases cell 782 t 6 2 <;> rfl
  intro t ht
  by_cases long : 28 ≤ t
  · exact (run t long).1
  · exact (early t ht (by omega)).2

end

end OMA.R_oeis_a284027_R1_H2_R2
