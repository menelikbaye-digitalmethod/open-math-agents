import OMAReductions.R_oeis_a284027_R1

/-! Two phase-independent spatial implications force the central period-four orbit.
The moving boundary and the finite state at time 22 are those of the parent reduction. -/

namespace OMA.R_oeis_a284027_R1_H2_R1
open OMA.S_oeis_a284027

/-- An active axial neighbor forces its off-axis neighbor to be active. -/
def H1 : Prop := ∀ t : ℕ, 22 ≤ t →
    cell 782 t 1 0 = true → cell 782 t 2 1 = true

/-- An active diagonal neighbor forces the same off-axis cell to be active. -/
def H2 : Prop := ∀ t : ℕ, 22 ≤ t →
    cell 782 t 1 1 = true → cell 782 t 2 1 = true

section
open OMA.R_oeis_a284027_R1 (cell_succ cell_swap cell_neg_i cell_neg_j cell_eq_gridVal
  inv_base inv_step mid_base mid_step)

private def gate (c e w n s : Bool) : Bool :=
  match e.toNat + w.toNat + n.toNat + s.toNat with
  | 0 => c
  | 1 | 4 => true
  | _ => false

private lemma step (t : ℕ) (i j : ℤ) : cell 782 (t+1) i j =
    gate (cell 782 t i j) (cell 782 t (i+1) j) (cell 782 t (i-1) j)
      (cell 782 t i (j+1)) (cell 782 t i (j-1)) := cell_succ t i j

private lemma gates (a b f : Bool) (ha : a = true → f = true)
    (hb : b = true → f = true) :
    gate true a a a a = true ∧ gate false false a f f = false ∧
    gate a false true b b = !b ∧ gate b f a f a = a := by
  cases a <;> cases b <;> cases f <;> simp_all [gate]

private def middle (t : ℕ) : Prop := ∀ x : ℕ, 3 ≤ x → x+17 ≤ t+1 → cell 782 t x 0 = false

private def axial (t : ℕ) := decide (t%4=1 ∨ t%4=2)
private def diagonal (t : ℕ) := decide (t%4=2 ∨ t%4=3)

private lemma phases (t : ℕ) :
    axial (t+1) = !diagonal t ∧ diagonal (t+1) = axial t := by
  have h := Nat.mod_lt t (by decide : 0 < 4)
  have hr : (t+1)%4 = (t%4+1)%4 := by omega
  unfold axial diagonal
  rw [hr]
  interval_cases t%4 <;> decide

private def core (t : ℕ) : Prop :=
  cell 782 t 0 0 = true ∧ cell 782 t 2 0 = false ∧
  cell 782 t 1 0 = axial t ∧ cell 782 t 1 1 = diagonal t

private lemma base : core 22 := by
  unfold core
  repeat' rw [cell_eq_gridVal 22 le_rfl]
  decide

private lemma advance (t : ℕ) (ht : 22 ≤ t) (h : core t) (hm : middle t)
    (ha : H1) (hb : H2) : core (t+1) := by
  obtain ⟨ho,hd,hx,hy⟩ := h
  have h3 : cell 782 t 3 0 = false := hm 3 (by decide) (by omega)
  have u := gates _ _ _ (ha t ht) (hb t ht)
  obtain ⟨u0,u2,u1,u11⟩ := u
  have s01 : cell 782 t 0 1 = cell 782 t 1 0 := cell_swap t 1 0
  have s12 : cell 782 t 1 2 = cell 782 t 2 1 := cell_swap t 2 1
  have si : cell 782 t (-1) 0 = cell 782 t 1 0 := cell_neg_i t 1 0
  have sj (x : ℤ) : cell 782 t x (-1) = cell 782 t x 1 := cell_neg_j t x 1
  obtain ⟨p1,p2⟩ := phases t
  unfold core
  simp only [step, Int.reduceAdd, Int.reduceSub, si, sj, s01, s12, ho, hd, h3]
  exact ⟨u0,u2,u1.trans (by rw [hy,p1]),u11.trans (by rw [hx,p2])⟩

/-- Keep the moving band from the parent reduction together with the central state,
so the darkness of (2,0) propagates the intervening dark axis at the same time. -/
private lemma orbit {E : ℕ → Prop}
    (edgeStep : ∀ t, 22 ≤ t → E t → E (t+1)) (edgeBase : E 22)
    (midStep : ∀ t, E t → middle t → cell 782 t 2 0 = false → middle (t+1))
    (ha : H1) (hb : H2) (t : ℕ) (ht : 22 ≤ t) : core t := by
  suffices E t ∧ middle t ∧ core t from this.2.2
  induction t, ht using Nat.le_induction with
  | base => exact ⟨edgeBase, mid_base, base⟩
  | succ t ht ih =>
    exact ⟨edgeStep t ht ih.1, midStep t ih.1 ih.2.1 ih.2.2.2.1,
      advance t ht ih.2.2 ih.2.1 ha hb⟩

/-- The same two local implications also settle the other registered core condition. -/
lemma other_step (ha : H1) (hb : H2) : OMA.R_oeis_a284027_R1.H1 := by
  intro t ht
  have h := orbit inv_step inv_base mid_step ha hb t ht
  exact ⟨h.1,h.2.1⟩

/-- The dark second axial cell in the parent forces the first spatial implication. -/
lemma axial_exclusion (barrier : OMA.R_oeis_a284027_R1.H1) : H1 := by
  intro t ht ha
  have next := (barrier (t+1) (by omega)).2
  have dark := (barrier t ht).2
  have mid := (OMA.R_oeis_a284027_R1.good barrier t ht).2
  have h3 : cell 782 t 3 0 = false := mid 3 (by decide) (by omega)
  rw [step] at next
  simp only [Int.reduceAdd, Int.reduceSub, dark, h3, ha,
    show cell 782 t 2 (-1) = cell 782 t 2 1 from cell_neg_j t 2 1] at next
  cases hf : cell 782 t 2 1
  · rw [hf] at next
    contradiction
  · rfl

private lemma read_diagonal (t : ℕ) (ho : cell 782 t 0 0 = true)
    (hd : cell 782 t 2 0 = false) : cell 782 (t+1) 1 0 = !cell 782 t 1 1 := by
  rw [step]
  simp only [Int.reduceAdd, Int.reduceSub, ho, hd,
    show cell 782 t 1 (-1) = cell 782 t 1 1 from cell_neg_j t 1 1]
  cases cell 782 t 1 1 <;> rfl

/-- Conversely, both registered core conditions rule out the second forbidden pattern. -/
lemma diagonal_exclusion (barrier : OMA.R_oeis_a284027_R1.H1)
    (clock : OMA.R_oeis_a284027_R1.H2) : H2 := by
  have read (t : ℕ) (ht : 22 ≤ t) : cell 782 t 1 1 = diagonal t := by
    have hx : cell 782 (t+1) 1 0 = axial (t+1) := clock _ (by omega)
    rw [read_diagonal t (barrier t ht).1 (barrier t ht).2, (phases t).1] at hx
    simpa using congrArg Bool.not hx
  intro t ht hb
  cases hf : cell 782 t 2 1 with
  | true => rfl
  | false =>
    exfalso
    have ha : cell 782 t 1 0 = false := by
      cases hh : cell 782 t 1 0 with
      | false => rfl
      | true => exact Bool.noConfusion (hf.symm.trans (axial_exclusion barrier t ht hh))
    have hn := read (t+1) (by omega)
    rw [(phases t).2, ← (show cell 782 t 1 0 = axial t from clock t ht), ha, step] at hn
    simp only [Int.reduceAdd, Int.reduceSub,
      show cell 782 t 1 2 = cell 782 t 2 1 from cell_swap t 2 1,
      show cell 782 t 0 1 = cell 782 t 1 0 from cell_swap t 1 0, hf, ha, hb] at hn
    contradiction

theorem main : H1 → H2 → OMA.R_oeis_a284027_R1.H2 := by
  intro ha hb t ht
  exact (orbit inv_step inv_base mid_step ha hb t ht).2.2.1

end
end OMA.R_oeis_a284027_R1_H2_R1
