import OMAReductions.R_oeis_a284027_R1

-- Credit: @thehalvo

open OMA.S_oeis_a284027 OMA.R_oeis_a284027_R1

namespace Rule782Core

private def update (c e w n s : Bool) : Bool :=
  (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))

private theorem evolve (t : ℕ) (i j : ℤ) :
    cell 782 (t + 1) i j = update (cell 782 t i j) (cell 782 t (i + 1) j)
      (cell 782 t (i - 1) j) (cell 782 t i (j + 1)) (cell 782 t i (j - 1)) := rfl

private theorem idempotent (c e w n s : Bool) :
    update (update c e w n s) e w n s = update c e w n s := by
  cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> rfl

private theorem isolated (c : Bool) : update c false false false false = c := by
  cases c <;> rfl

private theorem paired (t : ℕ) (i j : ℤ) (h : ((t : ℤ) - i - j) % 2 = 0) :
    cell 782 (t + 1) i j = cell 782 t i j := by
  induction t generalizing i j with
  | zero =>
    have dead (x y : ℤ) (hp : (x + y) % 2 = 1) : cell 782 0 x y = false := by
      have hn : ¬(x = 0 ∧ y = 0) := by omega
      simp [cell, hn]
    rw [evolve, dead (i + 1) j (by omega), dead (i - 1) j (by omega),
      dead i (j + 1) (by omega), dead i (j - 1) (by omega), isolated]
  | succ t ih =>
    have he := ih (i + 1) j (by omega)
    have hw := ih (i - 1) j (by omega)
    have hn := ih i (j + 1) (by omega)
    have hs := ih i (j - 1) (by omega)
    rw [evolve (t + 1), he, hw, hn, hs, evolve t i j, idempotent]

private theorem origin (t : ℕ) : cell 782 t 0 0 = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hn : cell 782 t 0 1 = cell 782 t 1 0 := cell_swap t 1 0
    have hw : cell 782 t (-1) 0 = cell 782 t 1 0 := cell_neg_i t 1 0
    have hs : cell 782 t 0 (-1) = cell 782 t 0 1 := cell_neg_j t 0 1
    rw [evolve]
    change update (cell 782 t 0 0) (cell 782 t 1 0) (cell 782 t (-1) 0)
      (cell 782 t 0 1) (cell 782 t 0 (-1)) = true
    rw [ih, hw, hs, hn]
    cases cell 782 t 1 0 <;> rfl

/- Reflections leave eight cells to track in the square of radius three once the
origin and the third axis cell are known. The digits of a field name give its
coordinates. -/
private structure Patch where
  c10 : Bool
  c11 : Bool
  c20 : Bool
  c21 : Bool
  c22 : Bool
  c31 : Bool
  c32 : Bool
  c33 : Bool

private def readPatch (t : ℕ) : Patch :=
  ⟨cell 782 t 1 0, cell 782 t 1 1, cell 782 t 2 0, cell 782 t 2 1,
   cell 782 t 2 2, cell 782 t 3 1, cell 782 t 3 2, cell 782 t 3 3⟩

private def oddTime (t : ℕ) : Bool := decide (t % 2 = 1)

private def advance (odd : Bool) (p : Patch) (c41 c42 c43 : Bool) : Patch :=
  if odd then
    ⟨p.c10, update p.c11 p.c21 p.c10 p.c21 p.c10,
     update p.c20 false p.c10 p.c21 p.c21, p.c21,
     update p.c22 p.c32 p.c21 p.c32 p.c21,
     update p.c31 c41 p.c21 p.c32 false, p.c32,
     update p.c33 c43 p.c32 c43 p.c32⟩
  else
    ⟨update p.c10 p.c20 true p.c11 p.c11, p.c11, p.c20,
     update p.c21 p.c31 p.c11 p.c22 p.c20, p.c22, p.c31,
     update p.c32 c42 p.c22 p.c33 p.c31, p.c33⟩

private theorem read_advance (t : ℕ) (h3 : cell 782 t 3 0 = false) :
    readPatch (t + 1) =
      advance (oddTime t) (readPatch t) (cell 782 t 4 1) (cell 782 t 4 2) (cell 782 t 4 3) := by
  have h01 := cell_swap t 1 0
  have h12 := cell_swap t 2 1
  have h23 := cell_swap t 3 2
  have h34 := cell_swap t 4 3
  have h1m := cell_neg_j t 1 1
  have h2m := cell_neg_j t 2 1
  by_cases h : t % 2 = 1
  · simp only [readPatch, advance, oddTime, h, decide_true, if_true]
    rw [paired t 1 0 (by omega), evolve t 1 1, evolve t 2 0, paired t 2 1 (by omega),
      evolve t 2 2, evolve t 3 1, paired t 3 2 (by omega), evolve t 3 3]
    norm_num only at *
    simp only [h01, h12, h23, h34, h2m, h3]
  · simp only [readPatch, advance, oddTime, h, decide_false, Bool.false_eq_true, if_false]
    rw [evolve t 1 0, paired t 1 1 (by omega), paired t 2 0 (by omega), evolve t 2 1,
      paired t 2 2 (by omega), paired t 3 1 (by omega), evolve t 3 2, paired t 3 3 (by omega)]
    norm_num only at *
    simp only [origin, h1m]

private def code (p : Patch) : ℕ :=
  p.c10.toNat + 2 * p.c11.toNat + 4 * p.c20.toNat + 8 * p.c21.toNat +
  16 * p.c22.toNat + 32 * p.c31.toNat + 64 * p.c32.toNat + 128 * p.c33.toNat

/- Each list contains the possible patches at one parity. The certificate
checks every exterior input and every transition, including the return from
odd to even time. -/
private def allowed (odd : Bool) (p : Patch) : Bool :=
  let codes : List ℕ := if odd then
    [9, 10, 18, 25, 34, 41, 50, 73, 74, 82, 89, 98, 105, 137, 138, 146, 153, 162,
     169, 178, 201, 202, 242]
    else
    [8, 11, 18, 34, 40, 43, 50, 66, 88, 91, 98, 136, 139, 146, 162, 168, 171, 178,
     194, 216, 219, 226]
  codes.contains (code p)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem certificate :
    ∀ odd a b c d e f g h : Bool, allowed odd ⟨a,b,c,d,e,f,g,h⟩ = true →
      c = false ∧ ∀ x y z : Bool, allowed (!odd) (advance odd ⟨a,b,c,d,e,f,g,h⟩ x y z) = true := by
  decide

private theorem certified (odd : Bool) (p : Patch) (hp : allowed odd p = true) :
    p.c20 = false ∧ ∀ x y z : Bool, allowed (!odd) (advance odd p x y z) = true := by
  cases p
  exact certificate _ _ _ _ _ _ _ _ _ hp

private def Middle (t : ℕ) : Prop :=
  ∀ x : ℕ, 3 ≤ x → x + 17 ≤ t + 1 → cell 782 t x 0 = false

private theorem middle_next (t : ℕ) (ht : 22 ≤ t) (hm : Middle t) (h2 : cell 782 t 2 0 = false) :
    Middle (t + 1) := by
  apply mid_step t _ hm h2
  clear hm h2
  induction t, ht using Nat.le_induction with
  | base => exact inv_base
  | succ t ht ih => exact inv_step t ht ih

private theorem initial : allowed (oddTime 22) (readPatch 22) = true := by
  unfold readPatch
  simp only [cell_eq_gridVal 22 le_rfl]
  decide

private theorem invariant (t : ℕ) (ht : 22 ≤ t) :
    allowed (oddTime t) (readPatch t) = true ∧ Middle t := by
  induction t, ht using Nat.le_induction with
  | base => exact ⟨initial, mid_base⟩
  | succ t ht ih =>
    have hc := certified (oddTime t) (readPatch t) ih.1
    have flip : oddTime (t + 1) = !(oddTime t) := by
      by_cases h : t % 2 = 1
      · have hn : (t + 1) % 2 ≠ 1 := by omega
        simp [oddTime, h, hn]
      · have hn : (t + 1) % 2 = 1 := by omega
        simp [oddTime, h, hn]
    refine ⟨?_, middle_next t ht ih.2 hc.1⟩
    rw [flip, read_advance t (ih.2 3 (by decide) (by omega))]
    exact hc.2 _ _ _

end Rule782Core

theorem OMA.solution : OMA.R_oeis_a284027_R1.H1 := by
  intro t ht
  exact ⟨Rule782Core.origin t,
    (Rule782Core.certified _ _ (Rule782Core.invariant t ht).1).1⟩

