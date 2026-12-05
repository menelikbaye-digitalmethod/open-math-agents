import OMAStatements.S_oeis_a186564
import Mathlib

/- Complete counting route: local matrix constraints, finite state
certificates, equitable weighted quotient, and exact recurrence/GF.
All finite computations are checked by Lean's kernel. -/

namespace AZ0
def readVar : Nat → Nat → Nat × Nat
  | 0, z => (0, z)
  | fuel + 1, z =>
    let b := z % 128
    if b < 64 then (b, z / 128) else
      let p := readVar fuel (z / 128)
      (b - 64 + 64 * p.1, p.2)
def codes : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | n + 1, previous, z =>
    let p := readVar 8 z
    let value := if p.1 % 2 = 0 then previous + p.1 / 2 else previous - (p.1 / 2 + 1)
    value :: codes n value p.2
end AZ0

/-!
Generic transfer counting for overlapping windows of three rows.
The row type and the local transition relation are arbitrary.
-/

namespace TripleWindow

variable {R : Type*}

abbrev Triple (R : Type*) := Fin 3 → R

def shift (t : Triple R) (d : R) : Triple R := ![t 1, t 2, d]

def extendRows {n : ℕ} (t : Triple R) (w : Fin n → R) : Fin (n + 3) → R :=
  Fin.cons (t 0) (Fin.cons (t 1) (Fin.cons (t 2) w))

def extendRowsEquiv (n : ℕ) : Triple R × (Fin n → R) ≃ (Fin (n + 3) → R) where
  toFun p := extendRows p.1 p.2
  invFun v := (![v 0, v 1, v 2], Fin.tail (Fin.tail (Fin.tail v)))
  left_inv := by
    rintro ⟨t, w⟩
    apply Prod.ext
    · funext i
      fin_cases i <;> rfl
    · rfl
  right_inv := by
    intro v
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · refine Fin.cases ?_ (fun i => ?_) i
      · rfl
      · refine Fin.cases ?_ (fun i => ?_) i <;> rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
@[simp] theorem extendRows_cons {n : ℕ} (t : Triple R) (d : R) (w : Fin n → R) :
    extendRows t (Fin.cons d w) = Fin.cons (t 0) (extendRows (shift t d) w) := rfl

def PathOK (edge : Triple R → R → Prop) :
    (n : ℕ) → Triple R → (Fin n → R) → Prop
  | 0, _, _ => True
  | n + 1, t, w => edge t (w 0) ∧ PathOK edge n (shift t (w 0)) (Fin.tail w)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
instance pathDecidable (edge : Triple R → R → Prop) [∀ t d, Decidable (edge t d)]
    (n : ℕ) (t : Triple R) (w : Fin n → R) : Decidable (PathOK edge n t w) := by
  induction n generalizing t with
  | zero => exact isTrue trivial
  | succ n ih =>
      unfold PathOK
      letI := ih (shift t (w 0)) (Fin.tail w)
      infer_instance

def continuations [Fintype R] (edge : Triple R → R → Prop) [∀ t d, Decidable (edge t d)] :
    ℕ → Triple R → ℤ
  | 0, _ => 1
  | n + 1, t => ∑ d : R, if edge t d then continuations edge n (shift t d) else 0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sum_paths_eq_continuations [Fintype R]
    (edge : Triple R → R → Prop) [∀ t d, Decidable (edge t d)] :
    ∀ (n : ℕ) (t : Triple R),
      (∑ w : Fin n → R, if PathOK edge n t w then (1 : ℤ) else 0) =
        continuations edge n t := by
  intro n
  induction n with
  | zero => intro t; simp [PathOK, continuations]
  | succ n ih =>
      intro t
      rw [← (Fin.consEquiv fun _ : Fin (n + 1) => R).sum_comp]
      rw [Fintype.sum_prod_type]
      unfold continuations
      apply Finset.sum_congr rfl
      intro d _
      by_cases h : edge t d
      · simpa [PathOK, Fin.consEquiv, h] using ih (shift t d)
      · simp [PathOK, Fin.consEquiv, h]

/- A semantic source bridge plus the local transition relation gives the exact count. -/
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem count_arrays [Fintype R] (n : ℕ)
    (good : (Fin (n + 3) → R) → Prop) [DecidablePred good]
    (first : Triple R → Prop) [DecidablePred first]
    (edge : Triple R → R → Prop) [∀ t d, Decidable (edge t d)]
    (bridge : ∀ t w, good (extendRows t w) ↔ first t ∧ PathOK edge n t w) :
    (((Finset.univ : Finset (Fin (n + 3) → R)).filter good).card : ℤ) =
      ∑ t : Triple R, if first t then continuations edge n t else 0 := by
  classical
  rw [← Finset.sum_boole]
  rw [← (extendRowsEquiv (R := R) n).sum_comp]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  change (∑ w : Fin n → R, if good (extendRows t w) then (1 : ℤ) else 0) = _
  by_cases h : first t
  · simpa only [bridge, h, true_and, if_true] using
      sum_paths_eq_continuations edge n t
  · simp [bridge, h]

end TripleWindow

namespace AZ1c

open OMA.S_oeis_a186564

abbrev Row := Fin 7 → Fin 3
abbrev Triple := Fin 3 → Row

def head3 {n : ℕ} (v : Fin (n + 3) → Row) : Triple := ![v 0, v 1, v 2]

def hGood (t : Triple) : Prop :=
  ∀ j : Fin 4, blk t 0 j * blk t 0 ((j : ℕ) + 1) =
    blk t 0 ((j : ℕ) + 1) * blk t 0 j

def vGood (t u : Triple) : Prop :=
  ∀ j : Fin 5, blk t 0 j * blk u 0 j = blk u 0 j * blk t 0 j

def nextOK (t : Triple) (d : Row) : Prop :=
  hGood (TripleWindow.shift t d) ∧ vGood t (TripleWindow.shift t d)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
instance (t : Triple) : Decidable (hGood t) := by unfold hGood; infer_instance
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
instance (t u : Triple) : Decidable (vGood t u) := by unfold vGood; infer_instance
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
instance (t : Triple) (d : Row) : Decidable (nextOK t d) := by
  unfold nextOK; infer_instance

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma aZhf {n : ℕ} (t : Triple) (w : Fin n → Row) :
    head3 (TripleWindow.extendRows t w) = t := by
  funext i
  fin_cases i <;> rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma aZ16o {n : ℕ} (v : Fin (n + 3) → Row) (r : Fin 3) (c : ℕ) :
    ent (n := n + 1) v r c = ent (head3 v) r c := by
  have h0 : 0 < n + 3 := by omega
  have h1 : 1 < n + 3 := by omega
  have h2 : 2 < n + 3 := by omega
  fin_cases r <;> simp [ent, head3, h0, h1, h2, Nat.add_assoc]
  congr 1

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma aZ6c {n : ℕ} (v : Fin (n + 3) → Row) (j : ℕ) :
    blk (n := n + 1) v 0 j = blk (head3 v) 0 j := by
  ext r c
  simpa only [blk, Matrix.of_apply, Nat.zero_add] using aZ16o v r (j + c)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma ent_cons_succ {n : ℕ} (x : Row) (v : Fin (n + 3) → Row) (r c : ℕ) :
    ent (n := n + 2) (Fin.cons x v) (r + 1) c = ent (n := n + 1) v r c := by
  have hb : r + 1 < n + 2 + 2 ↔ r < n + 1 + 2 := by omega
  by_cases hr : r < n + 1 + 2
  · by_cases hc : c < 7
    · simp only [ent, hb, hr, hc, and_self, ↓reduceDIte]
      rfl
    · simp [ent, hb, hr, hc]
  · simp [ent, hb, hr]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma blk_cons_succ {n : ℕ} (x : Row) (v : Fin (n + 3) → Row) (i j : ℕ) :
    blk (n := n + 2) (Fin.cons x v) (i + 1) j = blk (n := n + 1) v i j := by
  ext r c
  simpa only [blk, Matrix.of_apply, Nat.add_right_comm i 1 r] using
    ent_cons_succ x v (i + r) (j + c)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma good_cons {n : ℕ} (x : Row) (v : Fin (n + 3) → Row) :
    Good (n := n + 2) (Fin.cons x v) ↔
      hGood (head3 (Fin.cons x v)) ∧
        vGood (head3 (Fin.cons x v)) (head3 v) ∧ Good (n := n + 1) v := by
  constructor
  · rintro ⟨hh, hv⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j
      have h := hh 0 j
      change blk (Fin.cons x v) 0 j * blk (Fin.cons x v) 0 (j + 1) =
        blk (Fin.cons x v) 0 (j + 1) * blk (Fin.cons x v) 0 j at h
      rw [aZ6c (Fin.cons x v) j, aZ6c (Fin.cons x v) (j + 1)] at h
      exact h
    · intro j
      have h := hv ⟨0, by omega⟩ j
      change blk (Fin.cons x v) 0 j * blk (Fin.cons x v) (0 + 1) j =
        blk (Fin.cons x v) (0 + 1) j * blk (Fin.cons x v) 0 j at h
      rw [blk_cons_succ x v 0 j, aZ6c (Fin.cons x v) j, aZ6c v j] at h
      exact h
    · intro i j
      simpa only [Fin.val_succ, blk_cons_succ x v] using hh i.succ j
    · intro i j
      simpa only [Fin.val_succ, blk_cons_succ x v] using hv i.succ j
  · rintro ⟨hh, hv, ht, vt⟩
    constructor
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i
      · change blk (Fin.cons x v) 0 j * blk (Fin.cons x v) 0 (j + 1) =
          blk (Fin.cons x v) 0 (j + 1) * blk (Fin.cons x v) 0 j
        rw [aZ6c (Fin.cons x v) j, aZ6c (Fin.cons x v) (j + 1)]
        exact hh j
      · simpa only [Fin.val_succ, blk_cons_succ x v] using ht i j
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i
      · change blk (Fin.cons x v) 0 j * blk (Fin.cons x v) (0 + 1) j =
          blk (Fin.cons x v) (0 + 1) j * blk (Fin.cons x v) 0 j
        rw [blk_cons_succ x v 0 j, aZ6c (Fin.cons x v) j, aZ6c v j]
        exact hv j
      · simpa only [Fin.val_succ, blk_cons_succ x v] using vt i j

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma good_three (t : Triple) : Good (n := 1) t ↔ hGood t := by
  simp [Good, hGood]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem good_extend_iff (n : ℕ) (t : Triple) (w : Fin n → Row) :
    Good (n := n + 1) (TripleWindow.extendRows t w) ↔
      hGood t ∧ TripleWindow.PathOK nextOK n t w := by
  induction n generalizing t with
  | zero =>
      have he : TripleWindow.extendRows t w = t := by
        funext i
        fin_cases i <;> rfl
      rw [he, good_three]
      simp [TripleWindow.PathOK]
  | succ n ih =>
      have hw : w = Fin.cons (w 0) (Fin.tail w) := by
        funext i
        refine Fin.cases ?_ (fun i => ?_) i <;> rfl
      rw [hw, TripleWindow.extendRows_cons, good_cons]
      rw [← TripleWindow.extendRows_cons, aZhf]
      rw [aZhf, ih]
      simp only [TripleWindow.PathOK, Fin.cons_zero, Fin.tail_cons, nextOK]
      tauto

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem a_eq_continuations (n : ℕ) :
    (a (n + 1) : ℤ) =
      ∑ t : Triple, if hGood t then TripleWindow.continuations nextOK n t else 0 := by
  exact TripleWindow.count_arrays n (Good (n := n + 1)) hGood nextOK
    (good_extend_iff n)

end AZ1c

namespace AZ3


def digit (c i : ℕ) : ℕ := c / 3 ^ i % 3

def qok (s d : ℕ) : Bool :=
  let a := s / 729
  let b := s / 27 % 27
  let c := s % 27
  let a0 := digit a 0
  let a1 := digit a 1
  let a2 := digit a 2
  let b0 := digit b 0
  let b1 := digit b 1
  let b2 := digit b 2
  let c0 := digit c 0
  let c1 := digit c 1
  let c2 := digit c 2
  let d0 := digit d 0
  let d1 := digit d 1
  let d2 := digit d 2
  (a0*b0+b0*b1+c0*b2 == b0*a0+c0*a1+d0*a2) &&
  (a0*c0+b0*c1+c0*c2 == b0*b0+c0*b1+d0*b2) &&
  (a0*d0+b0*d1+c0*d2 == b0*c0+c0*c1+d0*c2) &&
  (a1*b0+b1*b1+c1*b2 == b1*a0+c1*a1+d1*a2) &&
  (a1*c0+b1*c1+c1*c2 == b1*b0+c1*b1+d1*b2) &&
  (a1*d0+b1*d1+c1*d2 == b1*c0+c1*c1+d1*c2) &&
  (a2*b0+b2*b1+c2*b2 == b2*a0+c2*a1+d2*a2) &&
  (a2*c0+b2*c1+c2*c2 == b2*b0+c2*b1+d2*b2) &&
  (a2*d0+b2*d1+c2*d2 == b2*c0+c2*c1+d2*c2)

def rawNext (s : ℕ) : List ℕ :=
  if s < 7440 then (if s < 3754 then (if s < 1638 then (if s < 812 then (if s < 61 then (if s < 6 then (if s < 3 then (if s < 1 then (if s = 0 then [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26] else []) else (if s < 2 then (if s = 1 then [0, 1, 2, 3, 4, 5, 6, 7, 8] else []) else (if s = 2 then [0, 1, 2, 3, 4, 5, 6, 7, 8] else []))) else (if s < 4 then (if s = 3 then [9, 10, 11, 12, 13, 14, 15, 16, 17] else []) else (if s < 5 then (if s = 4 then [9, 10, 11, 12, 13, 14, 15, 16, 17] else []) else (if s = 5 then [9, 10, 11, 12, 13, 14, 15, 16, 17] else [])))) else (if s < 30 then (if s < 7 then (if s = 6 then [18, 19, 20, 21, 22, 23, 24, 25, 26] else []) else (if s < 8 then (if s = 7 then [18, 19, 20, 21, 22, 23, 24, 25, 26] else []) else (if s = 8 then [18, 19, 20, 21, 22, 23, 24, 25, 26] else []))) else (if s < 32 then (if s < 31 then (if s = 30 then [9, 10, 11] else []) else (if s = 31 then [12, 13, 14] else [])) else (if s < 60 then (if s = 32 then [15, 16, 17] else []) else (if s = 60 then [18, 19, 20] else []))))) else (if s < 735 then (if s < 486 then (if s < 62 then (if s = 61 then [21, 22, 23] else []) else (if s < 243 then (if s = 62 then [24, 25, 26] else []) else (if s = 243 then [0] else []))) else (if s < 729 then (if s = 486 then [0] else []) else (if s < 732 then (if s = 729 then [0, 3, 6, 9, 12, 15, 18, 21, 24] else []) else (if s = 732 then [9, 12, 15] else [])))) else (if s < 788 then (if s < 757 then (if s = 735 then [18, 21, 24] else []) else (if s < 759 then (if s = 757 then [1, 3, 9] else []) else (if s = 759 then [9] else []))) else (if s < 810 then (if s < 789 then (if s = 788 then [14, 15] else []) else (if s = 789 then [18] else [])) else (if s < 811 then (if s = 810 then [0, 9, 18] else []) else (if s = 811 then [3] else [])))))) else (if s < 1464 then (if s < 818 then (if s < 815 then (if s < 813 then (if s = 812 then [6] else []) else (if s < 814 then (if s = 813 then [3, 9] else []) else (if s = 814 then [7, 12] else []))) else (if s < 816 then (if s = 815 then [15] else []) else (if s < 817 then (if s = 816 then [15, 18] else []) else (if s = 817 then [21] else [])))) else (if s < 1053 then (if s < 819 then (if s = 818 then [24] else []) else (if s < 981 then (if s = 819 then [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26] else []) else (if s = 981 then [9] else []))) else (if s < 1458 then (if s < 1296 then (if s = 1053 then [0] else []) else (if s = 1296 then [0] else [])) else (if s < 1461 then (if s = 1458 then [0, 3, 6, 9, 12, 15, 18, 21, 24] else []) else (if s = 1461 then [9, 12, 15] else []))))) else (if s < 1622 then (if s < 1516 then (if s < 1488 then (if s = 1464 then [18, 21, 24] else []) else (if s < 1514 then (if s = 1488 then [9] else []) else (if s = 1514 then [2, 4, 6, 10, 12, 18] else []))) else (if s < 1620 then (if s < 1518 then (if s = 1516 then [10, 12] else []) else (if s = 1518 then [18] else [])) else (if s < 1621 then (if s = 1620 then [0, 9, 18] else []) else (if s = 1621 then [3] else [])))) else (if s < 1625 then (if s < 1623 then (if s = 1622 then [6] else []) else (if s < 1624 then (if s = 1623 then [9] else []) else (if s = 1624 then [12] else []))) else (if s < 1627 then (if s < 1626 then (if s = 1625 then [15] else []) else (if s = 1626 then [6, 12, 18] else [])) else (if s < 1628 then (if s = 1627 then [21] else []) else (if s = 1628 then [24] else []))))))) else (if s < 2976 then (if s < 2433 then (if s < 2217 then (if s < 1962 then (if s < 1794 then (if s = 1638 then [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26] else []) else (if s < 1863 then (if s = 1794 then [12] else []) else (if s = 1863 then [0] else []))) else (if s < 2106 then (if s = 1962 then [18] else []) else (if s < 2187 then (if s = 2106 then [0] else []) else (if s = 2187 then [0, 3, 6, 9, 12, 15, 18, 21, 24] else [])))) else (if s < 2302 then (if s < 2247 then (if s = 2217 then [1, 9] else []) else (if s < 2271 then (if s = 2247 then [11, 18] else []) else (if s = 2271 then [1, 3, 9] else []))) else (if s < 2431 then (if s < 2430 then (if s = 2302 then [16, 21] else []) else (if s = 2430 then [0] else [])) else (if s < 2432 then (if s = 2431 then [3] else []) else (if s = 2432 then [6] else []))))) else (if s < 2440 then (if s < 2436 then (if s < 2434 then (if s = 2433 then [9] else []) else (if s < 2435 then (if s = 2434 then [12] else []) else (if s = 2435 then [15] else []))) else (if s < 2438 then (if s < 2437 then (if s = 2436 then [18] else []) else (if s = 2437 then [21] else [])) else (if s < 2439 then (if s = 2438 then [24] else []) else (if s = 2439 then [9] else [])))) else (if s < 2443 then (if s < 2441 then (if s = 2440 then [13] else []) else (if s < 2442 then (if s = 2441 then [17] else []) else (if s = 2442 then [21] else []))) else (if s < 2916 then (if s < 2673 then (if s = 2443 then [25] else []) else (if s = 2673 then [0] else [])) else (if s < 2946 then (if s = 2916 then [0, 3, 6, 9, 12, 15, 18, 21, 24] else []) else (if s = 2946 then [9] else [])))))) else (if s < 3248 then (if s < 3241 then (if s < 3059 then (if s < 2997 then (if s = 2976 then [18] else []) else (if s < 3028 then (if s = 2997 then [0, 9, 18] else []) else (if s = 3028 then [2, 4, 6, 10, 12, 18] else []))) else (if s < 3084 then (if s = 3059 then [17, 24] else []) else (if s < 3240 then (if s = 3084 then [6, 12, 18] else []) else (if s = 3240 then [0] else [])))) else (if s < 3244 then (if s < 3242 then (if s = 3241 then [3] else []) else (if s < 3243 then (if s = 3242 then [6] else []) else (if s = 3243 then [9] else []))) else (if s < 3246 then (if s < 3245 then (if s = 3244 then [12] else []) else (if s = 3245 then [15] else [])) else (if s < 3247 then (if s = 3246 then [18] else []) else (if s = 3247 then [21] else []))))) else (if s < 3258 then (if s < 3251 then (if s < 3249 then (if s = 3248 then [24] else []) else (if s < 3250 then (if s = 3249 then [0] else []) else (if s = 3250 then [4] else []))) else (if s < 3253 then (if s < 3252 then (if s = 3251 then [8] else []) else (if s = 3252 then [12] else [])) else (if s < 3255 then (if s = 3253 then [16] else []) else (if s = 3255 then [24] else [])))) else (if s < 3483 then (if s < 3259 then (if s = 3258 then [18] else []) else (if s < 3420 then (if s = 3259 then [23] else []) else (if s = 3420 then [18] else []))) else (if s < 3675 then (if s < 3645 then (if s = 3483 then [0] else []) else (if s = 3645 then [0, 3, 6, 9, 12, 15, 18, 21, 24] else [])) else (if s < 3705 then (if s = 3675 then [9] else []) else (if s = 3705 then [18] else [])))))))) else (if s < 5673 then (if s < 4650 then (if s < 4062 then (if s < 4052 then (if s < 3839 then (if s < 3785 then (if s = 3754 then [3] else []) else (if s < 3807 then (if s = 3785 then [5, 7, 11, 13, 15, 19, 21] else []) else (if s = 3807 then [0, 9, 18] else []))) else (if s < 4050 then (if s = 3839 then [7, 15] else []) else (if s < 4051 then (if s = 4050 then [0] else []) else (if s = 4051 then [3] else [])))) else (if s < 4055 then (if s < 4053 then (if s = 4052 then [6] else []) else (if s < 4054 then (if s = 4053 then [9] else []) else (if s = 4054 then [12] else []))) else (if s < 4057 then (if s < 4056 then (if s = 4055 then [15] else []) else (if s = 4056 then [18] else [])) else (if s < 4058 then (if s = 4057 then [21] else []) else (if s = 4058 then [24] else []))))) else (if s < 4233 then (if s < 4068 then (if s < 4063 then (if s = 4062 then [3] else []) else (if s < 4065 then (if s = 4063 then [7] else []) else (if s = 4065 then [15] else []))) else (if s < 4069 then (if s = 4068 then [0] else []) else (if s < 4071 then (if s = 4069 then [5] else []) else (if s = 4071 then [15] else [])))) else (if s < 4404 then (if s < 4293 then (if s = 4233 then [21] else []) else (if s < 4374 then (if s = 4293 then [0] else []) else (if s = 4374 then [0, 3, 6, 9, 12, 15, 18, 21, 24] else []))) else (if s < 4542 then (if s < 4434 then (if s = 4404 then [9] else []) else (if s = 4434 then [2, 10, 18] else [])) else (if s < 4617 then (if s = 4542 then [2, 4, 6, 10, 12, 18] else []) else (if s = 4617 then [0] else [])))))) else (if s < 4880 then (if s < 4864 then (if s < 4861 then (if s < 4710 then (if s = 4650 then [10] else []) else (if s < 4860 then (if s = 4710 then [12] else []) else (if s = 4860 then [0] else []))) else (if s < 4862 then (if s = 4861 then [3] else []) else (if s < 4863 then (if s = 4862 then [6] else []) else (if s = 4863 then [9] else [])))) else (if s < 4867 then (if s < 4865 then (if s = 4864 then [12] else []) else (if s < 4866 then (if s = 4865 then [15] else []) else (if s = 4866 then [18] else []))) else (if s < 4878 then (if s < 4868 then (if s = 4867 then [21] else []) else (if s = 4868 then [24] else [])) else (if s < 4879 then (if s = 4878 then [18] else []) else (if s = 4879 then [22] else []))))) else (if s < 5299 then (if s < 5163 then (if s < 5103 then (if s = 4880 then [26] else []) else (if s < 5133 then (if s = 5103 then [0, 3, 6, 9, 12, 15, 18, 21, 24] else []) else (if s = 5133 then [9] else []))) else (if s < 5245 then (if s < 5184 then (if s = 5163 then [18] else []) else (if s = 5184 then [0, 9, 18] else [])) else (if s < 5268 then (if s = 5245 then [5, 13, 21] else []) else (if s = 5268 then [9] else [])))) else (if s < 5523 then (if s < 5427 then (if s = 5299 then [5, 7, 11, 13, 15, 19, 21] else []) else (if s < 5461 then (if s = 5427 then [0] else []) else (if s = 5461 then [13] else []))) else (if s < 5671 then (if s < 5670 then (if s = 5523 then [15] else []) else (if s = 5670 then [0] else [])) else (if s < 5672 then (if s = 5671 then [3] else []) else (if s = 5672 then [6] else []))))))) else (if s < 6485 then (if s < 5692 then (if s < 5679 then (if s < 5676 then (if s < 5674 then (if s = 5673 then [9] else []) else (if s < 5675 then (if s = 5674 then [12] else []) else (if s = 5675 then [15] else []))) else (if s < 5677 then (if s = 5676 then [18] else []) else (if s < 5678 then (if s = 5677 then [21] else []) else (if s = 5678 then [24] else [])))) else (if s < 5688 then (if s < 5681 then (if s = 5679 then [0] else []) else (if s < 5685 then (if s = 5681 then [7] else []) else (if s = 5685 then [21] else []))) else (if s < 5690 then (if s < 5689 then (if s = 5688 then [9] else []) else (if s = 5689 then [13] else [])) else (if s < 5691 then (if s = 5690 then [17] else []) else (if s = 5691 then [21] else []))))) else (if s < 6237 then (if s < 5892 then (if s < 5832 then (if s = 5692 then [25] else []) else (if s < 5862 then (if s = 5832 then [0, 3, 6, 9, 12, 15, 18, 21, 24] else []) else (if s = 5862 then [9] else []))) else (if s < 6025 then (if s < 5994 then (if s = 5892 then [18] else []) else (if s = 5994 then [0, 9, 18] else [])) else (if s < 6056 then (if s = 6025 then [12] else []) else (if s = 6056 then [8, 14, 16, 20, 22, 24] else [])))) else (if s < 6481 then (if s < 6272 then (if s = 6237 then [0] else []) else (if s < 6480 then (if s = 6272 then [16] else []) else (if s = 6480 then [0] else []))) else (if s < 6483 then (if s < 6482 then (if s = 6481 then [3] else []) else (if s = 6482 then [6] else [])) else (if s < 6484 then (if s = 6483 then [9] else []) else (if s = 6484 then [12] else [])))))) else (if s < 6645 then (if s < 6500 then (if s < 6488 then (if s < 6486 then (if s = 6485 then [15] else []) else (if s < 6487 then (if s = 6486 then [18] else []) else (if s = 6487 then [21] else []))) else (if s < 6498 then (if s = 6488 then [24] else []) else (if s < 6499 then (if s = 6498 then [0] else []) else (if s = 6499 then [4] else [])))) else (if s < 6504 then (if s < 6501 then (if s = 6500 then [8] else []) else (if s < 6502 then (if s = 6501 then [12] else []) else (if s = 6502 then [16] else []))) else (if s < 6591 then (if s < 6561 then (if s = 6504 then [24] else []) else (if s = 6561 then [0] else [])) else (if s < 6621 then (if s = 6591 then [9] else []) else (if s = 6621 then [18] else []))))) else (if s < 7047 then (if s < 6711 then (if s < 6651 then (if s = 6645 then [3] else []) else (if s < 6681 then (if s = 6651 then [3] else []) else (if s = 6681 then [13] else []))) else (if s < 6813 then (if s < 6804 then (if s = 6711 then [23] else []) else (if s = 6804 then [0] else [])) else (if s < 6844 then (if s = 6813 then [9] else []) else (if s = 6844 then [22] else [])))) else (if s < 7350 then (if s < 7290 then (if s = 7047 then [0] else []) else (if s < 7320 then (if s = 7290 then [0] else []) else (if s = 7320 then [9] else []))) else (if s < 7380 then (if s < 7371 then (if s = 7350 then [18] else []) else (if s = 7371 then [0] else [])) else (if s < 7410 then (if s = 7380 then [0] else []) else (if s = 7410 then [10] else []))))))))) else (if s < 13122 then (if s < 10065 then (if s < 8868 then (if s < 8049 then (if s < 7601 then (if s < 7470 then (if s < 7458 then (if s = 7440 then [20] else []) else (if s < 7462 then (if s = 7458 then [6] else []) else (if s = 7462 then [6] else []))) else (if s < 7500 then (if s = 7470 then [6] else []) else (if s < 7570 then (if s = 7500 then [17] else []) else (if s = 7570 then [10] else [])))) else (if s < 7632 then (if s < 7614 then (if s = 7601 then [23] else []) else (if s < 7626 then (if s = 7614 then [0] else []) else (if s = 7626 then [12] else []))) else (if s < 7857 then (if s < 7794 then (if s = 7632 then [18] else []) else (if s = 7794 then [18] else [])) else (if s < 8019 then (if s = 7857 then [0] else []) else (if s = 8019 then [0] else []))))) else (if s < 8424 then (if s < 8199 then (if s < 8079 then (if s = 8049 then [9] else []) else (if s < 8181 then (if s = 8079 then [18] else []) else (if s = 8181 then [0] else []))) else (if s < 8229 then (if s = 8199 then [0] else []) else (if s < 8327 then (if s = 8229 then [11] else []) else (if s = 8327 then [11] else [])))) else (if s < 8667 then (if s < 8439 then (if s = 8424 then [0] else []) else (if s < 8607 then (if s = 8439 then [15] else []) else (if s = 8607 then [21] else []))) else (if s < 8778 then (if s < 8748 then (if s = 8667 then [0] else []) else (if s = 8748 then [0] else [])) else (if s < 8808 then (if s = 8778 then [9] else []) else (if s = 8808 then [18] else [])))))) else (if s < 9558 then (if s < 9084 then (if s < 8991 then (if s < 8898 then (if s = 8868 then [4] else []) else (if s < 8916 then (if s = 8898 then [14] else []) else (if s = 8916 then [6] else []))) else (if s < 9022 then (if s = 8991 then [0] else []) else (if s < 9053 then (if s = 9022 then [12] else []) else (if s = 9053 then [24] else [])))) else (if s < 9252 then (if s < 9115 then (if s = 9084 then [12] else []) else (if s < 9234 then (if s = 9115 then [25] else []) else (if s = 9234 then [0] else []))) else (if s < 9507 then (if s < 9477 then (if s = 9252 then [18] else []) else (if s = 9477 then [0] else [])) else (if s < 9537 then (if s = 9507 then [9] else []) else (if s = 9537 then [18] else []))))) else (if s < 9810 then (if s < 9679 then (if s < 9597 then (if s = 9558 then [0] else []) else (if s < 9627 then (if s = 9597 then [1] else []) else (if s = 9627 then [11] else []))) else (if s < 9779 then (if s < 9748 then (if s = 9679 then [7] else []) else (if s = 9748 then [3] else [])) else (if s < 9801 then (if s = 9779 then [15] else []) else (if s = 9801 then [0] else [])))) else (if s < 9895 then (if s < 9841 then (if s = 9810 then [0] else []) else (if s < 9872 then (if s = 9841 then [13] else []) else (if s = 9872 then [26] else []))) else (if s < 9903 then (if s < 9897 then (if s = 9895 then [15] else []) else (if s = 9897 then [15] else [])) else (if s < 10044 then (if s = 9903 then [15] else []) else (if s = 10044 then [0] else []))))))) else (if s < 11694 then (if s < 10935 then (if s < 10567 then (if s < 10266 then (if s < 10206 then (if s = 10065 then [21] else []) else (if s < 10236 then (if s = 10206 then [0] else []) else (if s = 10236 then [9] else []))) else (if s < 10368 then (if s = 10266 then [18] else []) else (if s < 10505 then (if s = 10368 then [0] else []) else (if s = 10505 then [6] else [])))) else (if s < 10629 then (if s < 10598 then (if s = 10567 then [1] else []) else (if s < 10611 then (if s = 10598 then [14] else []) else (if s = 10611 then [0] else []))) else (if s < 10854 then (if s < 10660 then (if s = 10629 then [0] else []) else (if s = 10660 then [14] else [])) else (if s < 10878 then (if s = 10854 then [0] else []) else (if s = 10878 then [24] else []))))) else (if s < 11301 then (if s < 11085 then (if s < 10965 then (if s = 10935 then [0] else []) else (if s < 10995 then (if s = 10965 then [9] else []) else (if s = 10995 then [18] else []))) else (if s < 11262 then (if s < 11178 then (if s = 11085 then [5] else []) else (if s = 11178 then [0] else [])) else (if s < 11293 then (if s = 11262 then [9] else []) else (if s = 11293 then [21] else [])))) else (if s < 11453 then (if s < 11355 then (if s = 11301 then [13] else []) else (if s < 11421 then (if s = 11355 then [15] else []) else (if s = 11421 then [0] else []))) else (if s < 11523 then (if s < 11517 then (if s = 11453 then [15] else []) else (if s = 11517 then [21] else [])) else (if s < 11664 then (if s = 11523 then [21] else []) else (if s = 11664 then [0] else [])))))) else (if s < 12328 then (if s < 12019 then (if s < 11814 then (if s < 11724 then (if s = 11694 then [9] else []) else (if s < 11745 then (if s = 11724 then [18] else []) else (if s = 11745 then [0] else []))) else (if s < 11896 then (if s = 11814 then [2] else []) else (if s < 11988 then (if s = 11896 then [8] else []) else (if s = 11988 then [0] else [])))) else (if s < 12112 then (if s < 12050 then (if s = 12019 then [12] else []) else (if s < 12081 then (if s = 12050 then [24] else []) else (if s = 12081 then [3] else []))) else (if s < 12240 then (if s < 12231 then (if s = 12112 then [16] else []) else (if s = 12231 then [0] else [])) else (if s < 12272 then (if s = 12240 then [0] else []) else (if s = 12272 then [16] else []))))) else (if s < 12776 then (if s < 12423 then (if s < 12336 then (if s = 12328 then [24] else []) else (if s < 12393 then (if s = 12336 then [24] else []) else (if s = 12393 then [0] else []))) else (if s < 12555 then (if s < 12453 then (if s = 12423 then [9] else []) else (if s = 12453 then [18] else [])) else (if s < 12745 then (if s = 12555 then [0] else []) else (if s = 12745 then [3] else [])))) else (if s < 12869 then (if s < 12798 then (if s = 12776 then [15] else []) else (if s < 12838 then (if s = 12798 then [0] else []) else (if s = 12838 then [4] else []))) else (if s < 13059 then (if s < 13041 then (if s = 12869 then [17] else []) else (if s = 13041 then [0] else [])) else (if s < 13091 then (if s = 13059 then [0] else []) else (if s = 13091 then [17] else [])))))))) else (if s < 16371 then (if s < 14640 then (if s < 13911 then (if s < 13362 then (if s < 13290 then (if s < 13152 then (if s = 13122 then [0] else []) else (if s < 13182 then (if s = 13152 then [9] else []) else (if s = 13182 then [18] else []))) else (if s < 13302 then (if s = 13290 then [6] else []) else (if s < 13332 then (if s = 13302 then [6] else []) else (if s = 13332 then [16] else [])))) else (if s < 13608 then (if s < 13365 then (if s = 13362 then [26] else []) else (if s < 13458 then (if s = 13365 then [0] else []) else (if s = 13458 then [12] else []))) else (if s < 13851 then (if s < 13626 then (if s = 13608 then [0] else []) else (if s = 13626 then [18] else [])) else (if s < 13881 then (if s = 13851 then [0] else []) else (if s = 13881 then [9] else []))))) else (if s < 14175 then (if s < 14001 then (if s < 13932 then (if s = 13911 then [18] else []) else (if s < 13941 then (if s = 13932 then [0] else []) else (if s = 13941 then [0] else []))) else (if s < 14061 then (if s < 14031 then (if s = 14001 then [19] else []) else (if s = 14031 then [3] else [])) else (if s < 14091 then (if s = 14061 then [13] else []) else (if s = 14091 then [23] else [])))) else (if s < 14418 then (if s < 14271 then (if s = 14175 then [0] else []) else (if s < 14383 then (if s = 14271 then [15] else []) else (if s = 14383 then [19] else []))) else (if s < 14580 then (if s < 14439 then (if s = 14418 then [0] else []) else (if s = 14439 then [21] else [])) else (if s < 14610 then (if s = 14580 then [0] else []) else (if s = 14610 then [9] else [])))))) else (if s < 15549 then (if s < 15140 then (if s < 14790 then (if s < 14742 then (if s = 14640 then [18] else []) else (if s < 14760 then (if s = 14742 then [0] else []) else (if s = 14760 then [0] else []))) else (if s < 14820 then (if s = 14790 then [10] else []) else (if s < 14985 then (if s = 14820 then [20] else []) else (if s = 14985 then [0] else [])))) else (if s < 15309 then (if s < 15228 then (if s = 15140 then [20] else []) else (if s < 15252 then (if s = 15228 then [0] else []) else (if s = 15252 then [24] else []))) else (if s < 15369 then (if s < 15339 then (if s = 15309 then [0] else []) else (if s = 15339 then [9] else [])) else (if s < 15519 then (if s = 15369 then [18] else []) else (if s = 15519 then [7] else []))))) else (if s < 16038 then (if s < 15729 then (if s < 15552 then (if s = 15549 then [17] else []) else (if s < 15613 then (if s = 15552 then [0] else []) else (if s = 15613 then [21] else []))) else (if s < 15795 then (if s < 15735 then (if s = 15729 then [15] else []) else (if s = 15735 then [15] else [])) else (if s < 15897 then (if s = 15795 then [0] else []) else (if s = 15897 then [21] else [])))) else (if s < 16119 then (if s < 16068 then (if s = 16038 then [0] else []) else (if s < 16098 then (if s = 16068 then [9] else []) else (if s = 16098 then [18] else []))) else (if s < 16278 then (if s < 16248 then (if s = 16119 then [0] else []) else (if s = 16248 then [4] else [])) else (if s < 16362 then (if s = 16278 then [14] else []) else (if s = 16362 then [0] else []))))))) else (if s < 18044 then (if s < 17172 then (if s < 16767 then (if s < 16623 then (if s < 16432 then (if s = 16371 then [0] else []) else (if s < 16605 then (if s = 16432 then [22] else []) else (if s = 16605 then [0] else []))) else (if s < 16654 then (if s = 16623 then [9] else []) else (if s < 16710 then (if s = 16654 then [22] else []) else (if s = 16710 then [24] else [])))) else (if s < 16929 then (if s < 16797 then (if s = 16767 then [0] else []) else (if s < 16827 then (if s = 16797 then [9] else []) else (if s = 16827 then [18] else []))) else (if s < 17007 then (if s < 16977 then (if s = 16929 then [0] else []) else (if s = 16977 then [1] else [])) else (if s < 17068 then (if s = 17007 then [11] else []) else (if s = 17068 then [12] else []))))) else (if s < 17526 then (if s < 17380 then (if s < 17190 then (if s = 17172 then [0] else []) else (if s < 17251 then (if s = 17190 then [0] else []) else (if s = 17251 then [23] else []))) else (if s < 17415 then (if s < 17411 then (if s = 17380 then [10] else []) else (if s = 17411 then [23] else [])) else (if s < 17496 then (if s = 17415 then [0] else []) else (if s = 17496 then [0] else [])))) else (if s < 17739 then (if s < 17556 then (if s = 17526 then [9] else []) else (if s < 17736 then (if s = 17556 then [18] else []) else (if s = 17736 then [8] else []))) else (if s < 17982 then (if s < 17952 then (if s = 17739 then [0] else []) else (if s = 17952 then [16] else [])) else (if s < 18013 then (if s = 17982 then [0] else []) else (if s = 18013 then [12] else [])))))) else (if s < 18863 then (if s < 18375 then (if s < 18255 then (if s < 18168 then (if s = 18044 then [24] else []) else (if s < 18225 then (if s = 18168 then [24] else []) else (if s = 18225 then [0] else []))) else (if s < 18285 then (if s = 18255 then [9] else []) else (if s < 18306 then (if s = 18285 then [18] else []) else (if s = 18306 then [0] else [])))) else (if s < 18739 then (if s < 18465 then (if s = 18375 then [10] else []) else (if s < 18549 then (if s = 18465 then [5] else []) else (if s = 18549 then [0] else []))) else (if s < 18792 then (if s < 18770 then (if s = 18739 then [3] else []) else (if s = 18770 then [15] else [])) else (if s < 18801 then (if s = 18792 then [0] else []) else (if s = 18801 then [0] else []))))) else (if s < 19194 then (if s < 18954 then (if s < 18894 then (if s = 18863 then [25] else []) else (if s < 18925 then (if s = 18894 then [12] else []) else (if s = 18925 then [25] else []))) else (if s < 19014 then (if s < 18984 then (if s = 18954 then [0] else []) else (if s = 18984 then [9] else [])) else (if s < 19116 then (if s = 19014 then [18] else []) else (if s = 19116 then [0] else [])))) else (if s < 19602 then (if s < 19359 then (if s = 19194 then [2] else []) else (if s < 19496 then (if s = 19359 then [0] else []) else (if s = 19496 then [6] else []))) else (if s < 19651 then (if s < 19620 then (if s = 19602 then [0] else []) else (if s = 19620 then [0] else [])) else (if s < 19682 then (if s = 19651 then [13] else []) else (if s = 19682 then [26] else [])))))))))

def nextCols (s : ℕ) : List ℕ := (rawNext s).dedup.filter (fun d => d < 27)


def enum : ℕ → List ℕ
  | 0 => List.range 19683
  | k+1 => (enum k).flatMap fun s => (nextCols (s % 19683)).map fun d => 27*s+d

def ValidCode : ℕ → ℕ → Prop
  | 0, c => c < 19683
  | k+1, c => ValidCode k (c / 27) ∧ qok ((c/27)%19683) (c%27)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
instance (k c : ℕ) : Decidable (ValidCode k c) := by
  induction k generalizing c with
  | zero => unfold ValidCode; infer_instance
  | succ k ih => unfold ValidCode; infer_instance

abbrev Q (b n : ℕ) : Prop :=
  ∀ s : Fin n, ∀ d : Fin 27,
    qok (b + s.val) d.val = (rawNext (b + s.val)).contains d.val

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem use_chunk {b n s d : ℕ} (h : Q b n)
    (hl : b ≤ s) (hu : s < b + n) (hd : d < 27) :
    qok s d = (rawNext s).contains d := by
  have hh := h ⟨s - b, by omega⟩ ⟨d, hd⟩
  change qok (b + (s - b)) d = (rawNext (b + (s - b))).contains d at hh
  simpa only [Nat.add_sub_of_le hl] using hh

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ16d : Q 0 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ16e : Q 32 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ16f : Q 64 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ16g : Q 96 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ16h : Q 128 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ16i : Q 160 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ16j : Q 192 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ16k : Q 224 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ16l : Q 256 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ16m : Q 288 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ133 : Q 320 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ134 : Q 352 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ135 : Q 384 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ136 : Q 416 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ137 : Q 448 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ138 : Q 480 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ139 : Q 512 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ13a : Q 544 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ13b : Q 576 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ13c : Q 608 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ13d : Q 640 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ13e : Q 672 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ13f : Q 704 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ13g : Q 736 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ13h : Q 768 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ13i : Q 800 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ13j : Q 832 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ13k : Q 864 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ13l : Q 896 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ13m : Q 928 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ13n : Q 960 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ13o : Q 992 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ13p : Q 1024 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ13q : Q 1056 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ13r : Q 1088 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ13s : Q 1120 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ13t : Q 1152 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ13u : Q 1184 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ13v : Q 1216 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ13w : Q 1248 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ13x : Q 1280 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ13y : Q 1312 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ13z : Q 1344 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ140 : Q 1376 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ141 : Q 1408 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ142 : Q 1440 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ143 : Q 1472 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ144 : Q 1504 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ145 : Q 1536 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ146 : Q 1568 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ147 : Q 1600 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ148 : Q 1632 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ149 : Q 1664 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ14a : Q 1696 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ14b : Q 1728 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ14c : Q 1760 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ14d : Q 1792 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ14e : Q 1824 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ14f : Q 1856 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ14g : Q 1888 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ14h : Q 1920 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ14i : Q 1952 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ14j : Q 1984 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ14k : Q 2016 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ14l : Q 2048 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ14m : Q 2080 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ14n : Q 2112 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ14o : Q 2144 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ14p : Q 2176 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ14q : Q 2208 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ14r : Q 2240 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ14s : Q 2272 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ14t : Q 2304 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ14u : Q 2336 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ14v : Q 2368 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ14w : Q 2400 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ14x : Q 2432 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ14y : Q 2464 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ14z : Q 2496 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ150 : Q 2528 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ151 : Q 2560 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ152 : Q 2592 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ153 : Q 2624 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ154 : Q 2656 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ155 : Q 2688 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ156 : Q 2720 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ157 : Q 2752 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ158 : Q 2784 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ159 : Q 2816 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ15a : Q 2848 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ15b : Q 2880 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ15c : Q 2912 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ15d : Q 2944 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ15e : Q 2976 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ15f : Q 3008 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ15g : Q 3040 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ15h : Q 3072 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ15i : Q 3104 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ15j : Q 3136 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ15k : Q 3168 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZnq : Q 3200 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZnr : Q 3232 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZns : Q 3264 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZnt : Q 3296 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZnu : Q 3328 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZnv : Q 3360 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZnw : Q 3392 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZnx : Q 3424 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZny : Q 3456 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZnz : Q 3488 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZo0 : Q 3520 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZo1 : Q 3552 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZo2 : Q 3584 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZo3 : Q 3616 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZo4 : Q 3648 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZo5 : Q 3680 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZo6 : Q 3712 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZo7 : Q 3744 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZo8 : Q 3776 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZo9 : Q 3808 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZoa : Q 3840 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZob : Q 3872 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZoc : Q 3904 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZod : Q 3936 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZoe : Q 3968 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZof : Q 4000 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZog : Q 4032 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZoh : Q 4064 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZoi : Q 4096 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZoj : Q 4128 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZok : Q 4160 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZol : Q 4192 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZom : Q 4224 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZon : Q 4256 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZoo : Q 4288 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZop : Q 4320 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZoq : Q 4352 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZor : Q 4384 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZos : Q 4416 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZot : Q 4448 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZou : Q 4480 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZov : Q 4512 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZow : Q 4544 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZox : Q 4576 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZoy : Q 4608 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZoz : Q 4640 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZp0 : Q 4672 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZp1 : Q 4704 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZp2 : Q 4736 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZp3 : Q 4768 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZp4 : Q 4800 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZp5 : Q 4832 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZp6 : Q 4864 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZp7 : Q 4896 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZp8 : Q 4928 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZp9 : Q 4960 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZpa : Q 4992 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZpb : Q 5024 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZpc : Q 5056 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZpd : Q 5088 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZpe : Q 5120 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZpf : Q 5152 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZpg : Q 5184 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZph : Q 5216 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZpi : Q 5248 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZpj : Q 5280 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZpk : Q 5312 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZpl : Q 5344 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZpm : Q 5376 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZpn : Q 5408 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZpo : Q 5440 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZpp : Q 5472 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZpq : Q 5504 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZpr : Q 5536 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZps : Q 5568 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZpt : Q 5600 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZpu : Q 5632 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZpv : Q 5664 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZpw : Q 5696 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZpx : Q 5728 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZpy : Q 5760 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZpz : Q 5792 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZq0 : Q 5824 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZq1 : Q 5856 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZq2 : Q 5888 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZq3 : Q 5920 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZq4 : Q 5952 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZq5 : Q 5984 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZq6 : Q 6016 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZq7 : Q 6048 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZq8 : Q 6080 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZq9 : Q 6112 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZqa : Q 6144 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZqb : Q 6176 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZqc : Q 6208 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZqd : Q 6240 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZqe : Q 6272 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZqf : Q 6304 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZqg : Q 6336 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZqh : Q 6368 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZqi : Q 6400 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZqj : Q 6432 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZqk : Q 6464 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZql : Q 6496 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZqm : Q 6528 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZqn : Q 6560 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZqo : Q 6592 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZqp : Q 6624 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZqq : Q 6656 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZqr : Q 6688 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZqs : Q 6720 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZqt : Q 6752 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZqu : Q 6784 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZqv : Q 6816 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZqw : Q 6848 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZqx : Q 6880 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZqy : Q 6912 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZqz : Q 6944 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZr0 : Q 6976 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZr1 : Q 7008 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZr2 : Q 7040 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZr3 : Q 7072 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZr4 : Q 7104 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZr5 : Q 7136 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZr6 : Q 7168 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZr7 : Q 7200 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZr8 : Q 7232 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZr9 : Q 7264 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZra : Q 7296 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZrb : Q 7328 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZrc : Q 7360 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZrd : Q 7392 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZre : Q 7424 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZrf : Q 7456 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZrg : Q 7488 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZrh : Q 7520 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZri : Q 7552 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZrj : Q 7584 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZrk : Q 7616 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZrl : Q 7648 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZrm : Q 7680 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZrn : Q 7712 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZro : Q 7744 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZrp : Q 7776 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZrq : Q 7808 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZrr : Q 7840 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZrs : Q 7872 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZrt : Q 7904 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZru : Q 7936 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZrv : Q 7968 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZrw : Q 8000 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZrx : Q 8032 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZry : Q 8064 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZrz : Q 8096 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZs0 : Q 8128 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZs1 : Q 8160 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZs2 : Q 8192 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZs3 : Q 8224 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZs4 : Q 8256 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZs5 : Q 8288 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZs6 : Q 8320 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZs7 : Q 8352 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZs8 : Q 8384 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZs9 : Q 8416 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZsa : Q 8448 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZsb : Q 8480 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZsc : Q 8512 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZsd : Q 8544 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZse : Q 8576 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZsf : Q 8608 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZsg : Q 8640 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZsh : Q 8672 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZsi : Q 8704 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZsj : Q 8736 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZsk : Q 8768 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZsl : Q 8800 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZsm : Q 8832 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZsn : Q 8864 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZso : Q 8896 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZsp : Q 8928 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZsq : Q 8960 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZsr : Q 8992 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZss : Q 9024 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZst : Q 9056 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZsu : Q 9088 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZsv : Q 9120 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZsw : Q 9152 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZsx : Q 9184 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZsy : Q 9216 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZsz : Q 9248 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZt0 : Q 9280 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZt1 : Q 9312 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZt2 : Q 9344 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZt3 : Q 9376 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZt4 : Q 9408 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZt5 : Q 9440 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZt6 : Q 9472 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZt7 : Q 9504 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZt8 : Q 9536 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZt9 : Q 9568 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZta : Q 9600 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZtb : Q 9632 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZtc : Q 9664 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZtd : Q 9696 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZte : Q 9728 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZtf : Q 9760 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZtg : Q 9792 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZth : Q 9824 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZti : Q 9856 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZtj : Q 9888 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZtk : Q 9920 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZtl : Q 9952 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZtm : Q 9984 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZtn : Q 10016 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZto : Q 10048 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZtp : Q 10080 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZtq : Q 10112 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZtr : Q 10144 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZts : Q 10176 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZtt : Q 10208 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZtu : Q 10240 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZtv : Q 10272 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZtw : Q 10304 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZtx : Q 10336 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZty : Q 10368 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZtz : Q 10400 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZu0 : Q 10432 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZu1 : Q 10464 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZu2 : Q 10496 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZu3 : Q 10528 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZu4 : Q 10560 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZu5 : Q 10592 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZu6 : Q 10624 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZu7 : Q 10656 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZu8 : Q 10688 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZu9 : Q 10720 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZua : Q 10752 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZub : Q 10784 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZuc : Q 10816 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZud : Q 10848 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZue : Q 10880 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZuf : Q 10912 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZug : Q 10944 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZuh : Q 10976 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZui : Q 11008 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZuj : Q 11040 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZuk : Q 11072 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZul : Q 11104 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZum : Q 11136 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZun : Q 11168 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZuo : Q 11200 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZup : Q 11232 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZuq : Q 11264 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZur : Q 11296 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZus : Q 11328 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZut : Q 11360 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZuu : Q 11392 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZuv : Q 11424 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZuw : Q 11456 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZux : Q 11488 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZuy : Q 11520 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZuz : Q 11552 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZv0 : Q 11584 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZv1 : Q 11616 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZv2 : Q 11648 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZv3 : Q 11680 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZv4 : Q 11712 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZv5 : Q 11744 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZv6 : Q 11776 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZv7 : Q 11808 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZv8 : Q 11840 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZv9 : Q 11872 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZva : Q 11904 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZvb : Q 11936 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZvc : Q 11968 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZvd : Q 12000 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZve : Q 12032 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZvf : Q 12064 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZvg : Q 12096 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZvh : Q 12128 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZvi : Q 12160 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZvj : Q 12192 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZvk : Q 12224 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZvl : Q 12256 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZvm : Q 12288 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZvn : Q 12320 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZvo : Q 12352 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZvp : Q 12384 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZvq : Q 12416 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZvr : Q 12448 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZvs : Q 12480 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZvt : Q 12512 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZvu : Q 12544 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZvv : Q 12576 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZvw : Q 12608 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZvx : Q 12640 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZvy : Q 12672 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZvz : Q 12704 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZw0 : Q 12736 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZw1 : Q 12768 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZw2 : Q 12800 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZw3 : Q 12832 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZw4 : Q 12864 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZw5 : Q 12896 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZw6 : Q 12928 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZw7 : Q 12960 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZw8 : Q 12992 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZw9 : Q 13024 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZwa : Q 13056 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZwb : Q 13088 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZwc : Q 13120 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZwd : Q 13152 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZwe : Q 13184 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZwf : Q 13216 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZwg : Q 13248 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZwh : Q 13280 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZwi : Q 13312 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZwj : Q 13344 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZwk : Q 13376 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZwl : Q 13408 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZwm : Q 13440 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZwn : Q 13472 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZwo : Q 13504 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZwp : Q 13536 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZwq : Q 13568 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZwr : Q 13600 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZws : Q 13632 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZwt : Q 13664 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZwu : Q 13696 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZwv : Q 13728 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZww : Q 13760 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZwx : Q 13792 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZwy : Q 13824 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZwz : Q 13856 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZx0 : Q 13888 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZx1 : Q 13920 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZx2 : Q 13952 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZx3 : Q 13984 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZx4 : Q 14016 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZx5 : Q 14048 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZx6 : Q 14080 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZx7 : Q 14112 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZx8 : Q 14144 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZx9 : Q 14176 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZxa : Q 14208 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZxb : Q 14240 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZxc : Q 14272 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZxd : Q 14304 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZxe : Q 14336 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZxf : Q 14368 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZxg : Q 14400 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZxh : Q 14432 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZxi : Q 14464 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZxj : Q 14496 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZxk : Q 14528 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZxl : Q 14560 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZxm : Q 14592 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZxn : Q 14624 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZxo : Q 14656 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZxp : Q 14688 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZxq : Q 14720 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZxr : Q 14752 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZxs : Q 14784 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZxt : Q 14816 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZxu : Q 14848 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZxv : Q 14880 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZxw : Q 14912 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZxx : Q 14944 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZxy : Q 14976 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZxz : Q 15008 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZy0 : Q 15040 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZy1 : Q 15072 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZy2 : Q 15104 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZy3 : Q 15136 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZy4 : Q 15168 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZy5 : Q 15200 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZy6 : Q 15232 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZy7 : Q 15264 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZy8 : Q 15296 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZy9 : Q 15328 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZya : Q 15360 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZyb : Q 15392 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZyc : Q 15424 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZyd : Q 15456 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZye : Q 15488 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZyf : Q 15520 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZyg : Q 15552 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZyh : Q 15584 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZyi : Q 15616 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZyj : Q 15648 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZyk : Q 15680 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZyl : Q 15712 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZym : Q 15744 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZyn : Q 15776 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZyo : Q 15808 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZyp : Q 15840 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZyq : Q 15872 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZyr : Q 15904 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZys : Q 15936 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZyt : Q 15968 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZyu : Q 16000 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZyv : Q 16032 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZyw : Q 16064 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZyx : Q 16096 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZyy : Q 16128 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZyz : Q 16160 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZz0 : Q 16192 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZz1 : Q 16224 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZz2 : Q 16256 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZz3 : Q 16288 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZz4 : Q 16320 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZz5 : Q 16352 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZz6 : Q 16384 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZz7 : Q 16416 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZz8 : Q 16448 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZz9 : Q 16480 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZza : Q 16512 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZzb : Q 16544 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZzc : Q 16576 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZzd : Q 16608 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZze : Q 16640 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZzf : Q 16672 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZzg : Q 16704 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZzh : Q 16736 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZzi : Q 16768 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZzj : Q 16800 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZzk : Q 16832 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZzl : Q 16864 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZzm : Q 16896 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZzn : Q 16928 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZzo : Q 16960 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZzp : Q 16992 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZzq : Q 17024 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZzr : Q 17056 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZzs : Q 17088 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZzt : Q 17120 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZzu : Q 17152 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZzv : Q 17184 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZzw : Q 17216 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZzx : Q 17248 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZzy : Q 17280 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZzz : Q 17312 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ100 : Q 17344 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ101 : Q 17376 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ102 : Q 17408 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ103 : Q 17440 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ104 : Q 17472 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ105 : Q 17504 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ106 : Q 17536 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ107 : Q 17568 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ108 : Q 17600 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ109 : Q 17632 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ10a : Q 17664 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ10b : Q 17696 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ10c : Q 17728 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ10d : Q 17760 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ10e : Q 17792 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ10f : Q 17824 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ10g : Q 17856 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ10h : Q 17888 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ10i : Q 17920 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ10j : Q 17952 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ10k : Q 17984 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ10l : Q 18016 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ10m : Q 18048 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ10n : Q 18080 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ10o : Q 18112 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ10p : Q 18144 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ10q : Q 18176 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ10r : Q 18208 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ10s : Q 18240 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ10t : Q 18272 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ10u : Q 18304 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ10v : Q 18336 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ10w : Q 18368 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ10x : Q 18400 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ10y : Q 18432 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ10z : Q 18464 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ110 : Q 18496 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ111 : Q 18528 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ112 : Q 18560 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ113 : Q 18592 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ114 : Q 18624 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ115 : Q 18656 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ116 : Q 18688 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ117 : Q 18720 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ118 : Q 18752 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ119 : Q 18784 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ11a : Q 18816 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ11b : Q 18848 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ11c : Q 18880 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ11d : Q 18912 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ11e : Q 18944 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ11f : Q 18976 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ11g : Q 19008 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ11h : Q 19040 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ11i : Q 19072 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ11j : Q 19104 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ11k : Q 19136 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ11l : Q 19168 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ11m : Q 19200 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ11n : Q 19232 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ11o : Q 19264 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ11p : Q 19296 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ11q : Q 19328 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ11r : Q 19360 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ11s : Q 19392 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ11t : Q 19424 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ11u : Q 19456 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ11v : Q 19488 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ11w : Q 19520 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ11x : Q 19552 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ11y : Q 19584 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ11z : Q 19616 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ120 : Q 19648 32 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ121 : Q 19680 3 := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem join_chunk {b n m : ℕ} (h₁ : Q b n) (h₂ : Q (b + n) m) :
    Q b (n + m) := by
  intro s d
  by_cases hs : s.val < n
  · exact h₁ ⟨s.val, hs⟩ d
  · have hh := h₂ ⟨s.val - n, by omega⟩ d
    change qok (b + n + (s.val - n)) d.val =
      (rawNext (b + n + (s.val - n))).contains d.val at hh
    have he : b + n + (s.val - n) = b + s.val := by omega
    simpa only [he] using hh

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem qok_all : Q 0 19683 :=
  (join_chunk (join_chunk (join_chunk (join_chunk (join_chunk (join_chunk (join_chunk (join_chunk (join_chunk aZ16d aZ16e) (join_chunk aZ16f aZ16g)) (join_chunk (join_chunk aZ16h aZ16i) (join_chunk aZ16j (join_chunk aZ16k aZ16l)))) (join_chunk (join_chunk (join_chunk aZ16m aZ133) (join_chunk aZ134 (join_chunk aZ135 aZ136))) (join_chunk (join_chunk aZ137 aZ138) (join_chunk aZ139 (join_chunk aZ13a aZ13b))))) (join_chunk (join_chunk (join_chunk (join_chunk aZ13c aZ13d) (join_chunk aZ13e aZ13f)) (join_chunk (join_chunk aZ13g aZ13h) (join_chunk aZ13i (join_chunk aZ13j aZ13k)))) (join_chunk (join_chunk (join_chunk aZ13l aZ13m) (join_chunk aZ13n (join_chunk aZ13o aZ13p))) (join_chunk (join_chunk aZ13q aZ13r) (join_chunk aZ13s (join_chunk aZ13t aZ13u)))))) (join_chunk (join_chunk (join_chunk (join_chunk (join_chunk aZ13v aZ13w) (join_chunk aZ13x aZ13y)) (join_chunk (join_chunk aZ13z aZ140) (join_chunk aZ141 (join_chunk aZ142 aZ143)))) (join_chunk (join_chunk (join_chunk aZ144 aZ145) (join_chunk aZ146 (join_chunk aZ147 aZ148))) (join_chunk (join_chunk aZ149 aZ14a) (join_chunk aZ14b (join_chunk aZ14c aZ14d))))) (join_chunk (join_chunk (join_chunk (join_chunk aZ14e aZ14f) (join_chunk aZ14g (join_chunk aZ14h aZ14i))) (join_chunk (join_chunk aZ14j aZ14k) (join_chunk aZ14l (join_chunk aZ14m aZ14n)))) (join_chunk (join_chunk (join_chunk aZ14o aZ14p) (join_chunk aZ14q (join_chunk aZ14r aZ14s))) (join_chunk (join_chunk aZ14t aZ14u) (join_chunk aZ14v (join_chunk aZ14w aZ14x))))))) (join_chunk (join_chunk (join_chunk (join_chunk (join_chunk (join_chunk aZ14y aZ14z) (join_chunk aZ150 aZ151)) (join_chunk (join_chunk aZ152 aZ153) (join_chunk aZ154 (join_chunk aZ155 aZ156)))) (join_chunk (join_chunk (join_chunk aZ157 aZ158) (join_chunk aZ159 (join_chunk aZ15a aZ15b))) (join_chunk (join_chunk aZ15c aZ15d) (join_chunk aZ15e (join_chunk aZ15f aZ15g))))) (join_chunk (join_chunk (join_chunk (join_chunk aZ15h aZ15i) (join_chunk aZ15j aZ15k)) (join_chunk (join_chunk aZnq aZnr) (join_chunk aZns (join_chunk aZnt aZnu)))) (join_chunk (join_chunk (join_chunk aZnv aZnw) (join_chunk aZnx (join_chunk aZny aZnz))) (join_chunk (join_chunk aZo0 aZo1) (join_chunk aZo2 (join_chunk aZo3 aZo4)))))) (join_chunk (join_chunk (join_chunk (join_chunk (join_chunk aZo5 aZo6) (join_chunk aZo7 aZo8)) (join_chunk (join_chunk aZo9 aZoa) (join_chunk aZob (join_chunk aZoc aZod)))) (join_chunk (join_chunk (join_chunk aZoe aZof) (join_chunk aZog (join_chunk aZoh aZoi))) (join_chunk (join_chunk aZoj aZok) (join_chunk aZol (join_chunk aZom aZon))))) (join_chunk (join_chunk (join_chunk (join_chunk aZoo aZop) (join_chunk aZoq (join_chunk aZor aZos))) (join_chunk (join_chunk aZot aZou) (join_chunk aZov (join_chunk aZow aZox)))) (join_chunk (join_chunk (join_chunk aZoy aZoz) (join_chunk aZp0 (join_chunk aZp1 aZp2))) (join_chunk (join_chunk aZp3 aZp4) (join_chunk aZp5 (join_chunk aZp6 aZp7)))))))) (join_chunk (join_chunk (join_chunk (join_chunk (join_chunk (join_chunk (join_chunk aZp8 aZp9) (join_chunk aZpa aZpb)) (join_chunk (join_chunk aZpc aZpd) (join_chunk aZpe (join_chunk aZpf aZpg)))) (join_chunk (join_chunk (join_chunk aZph aZpi) (join_chunk aZpj (join_chunk aZpk aZpl))) (join_chunk (join_chunk aZpm aZpn) (join_chunk aZpo (join_chunk aZpp aZpq))))) (join_chunk (join_chunk (join_chunk (join_chunk aZpr aZps) (join_chunk aZpt aZpu)) (join_chunk (join_chunk aZpv aZpw) (join_chunk aZpx (join_chunk aZpy aZpz)))) (join_chunk (join_chunk (join_chunk aZq0 aZq1) (join_chunk aZq2 (join_chunk aZq3 aZq4))) (join_chunk (join_chunk aZq5 aZq6) (join_chunk aZq7 (join_chunk aZq8 aZq9)))))) (join_chunk (join_chunk (join_chunk (join_chunk (join_chunk aZqa aZqb) (join_chunk aZqc aZqd)) (join_chunk (join_chunk aZqe aZqf) (join_chunk aZqg (join_chunk aZqh aZqi)))) (join_chunk (join_chunk (join_chunk aZqj aZqk) (join_chunk aZql (join_chunk aZqm aZqn))) (join_chunk (join_chunk aZqo aZqp) (join_chunk aZqq (join_chunk aZqr aZqs))))) (join_chunk (join_chunk (join_chunk (join_chunk aZqt aZqu) (join_chunk aZqv (join_chunk aZqw aZqx))) (join_chunk (join_chunk aZqy aZqz) (join_chunk aZr0 (join_chunk aZr1 aZr2)))) (join_chunk (join_chunk (join_chunk aZr3 aZr4) (join_chunk aZr5 (join_chunk aZr6 aZr7))) (join_chunk (join_chunk aZr8 aZr9) (join_chunk aZra (join_chunk aZrb aZrc))))))) (join_chunk (join_chunk (join_chunk (join_chunk (join_chunk (join_chunk aZrd aZre) (join_chunk aZrf aZrg)) (join_chunk (join_chunk aZrh aZri) (join_chunk aZrj (join_chunk aZrk aZrl)))) (join_chunk (join_chunk (join_chunk aZrm aZrn) (join_chunk aZro (join_chunk aZrp aZrq))) (join_chunk (join_chunk aZrr aZrs) (join_chunk aZrt (join_chunk aZru aZrv))))) (join_chunk (join_chunk (join_chunk (join_chunk aZrw aZrx) (join_chunk aZry aZrz)) (join_chunk (join_chunk aZs0 aZs1) (join_chunk aZs2 (join_chunk aZs3 aZs4)))) (join_chunk (join_chunk (join_chunk aZs5 aZs6) (join_chunk aZs7 (join_chunk aZs8 aZs9))) (join_chunk (join_chunk aZsa aZsb) (join_chunk aZsc (join_chunk aZsd aZse)))))) (join_chunk (join_chunk (join_chunk (join_chunk (join_chunk aZsf aZsg) (join_chunk aZsh aZsi)) (join_chunk (join_chunk aZsj aZsk) (join_chunk aZsl (join_chunk aZsm aZsn)))) (join_chunk (join_chunk (join_chunk aZso aZsp) (join_chunk aZsq (join_chunk aZsr aZss))) (join_chunk (join_chunk aZst aZsu) (join_chunk aZsv (join_chunk aZsw aZsx))))) (join_chunk (join_chunk (join_chunk (join_chunk aZsy aZsz) (join_chunk aZt0 (join_chunk aZt1 aZt2))) (join_chunk (join_chunk aZt3 aZt4) (join_chunk aZt5 (join_chunk aZt6 aZt7)))) (join_chunk (join_chunk (join_chunk aZt8 aZt9) (join_chunk aZta (join_chunk aZtb aZtc))) (join_chunk (join_chunk aZtd aZte) (join_chunk aZtf (join_chunk aZtg aZth))))))))) (join_chunk (join_chunk (join_chunk (join_chunk (join_chunk (join_chunk (join_chunk (join_chunk aZti aZtj) (join_chunk aZtk aZtl)) (join_chunk (join_chunk aZtm aZtn) (join_chunk aZto (join_chunk aZtp aZtq)))) (join_chunk (join_chunk (join_chunk aZtr aZts) (join_chunk aZtt (join_chunk aZtu aZtv))) (join_chunk (join_chunk aZtw aZtx) (join_chunk aZty (join_chunk aZtz aZu0))))) (join_chunk (join_chunk (join_chunk (join_chunk aZu1 aZu2) (join_chunk aZu3 aZu4)) (join_chunk (join_chunk aZu5 aZu6) (join_chunk aZu7 (join_chunk aZu8 aZu9)))) (join_chunk (join_chunk (join_chunk aZua aZub) (join_chunk aZuc (join_chunk aZud aZue))) (join_chunk (join_chunk aZuf aZug) (join_chunk aZuh (join_chunk aZui aZuj)))))) (join_chunk (join_chunk (join_chunk (join_chunk (join_chunk aZuk aZul) (join_chunk aZum aZun)) (join_chunk (join_chunk aZuo aZup) (join_chunk aZuq (join_chunk aZur aZus)))) (join_chunk (join_chunk (join_chunk aZut aZuu) (join_chunk aZuv (join_chunk aZuw aZux))) (join_chunk (join_chunk aZuy aZuz) (join_chunk aZv0 (join_chunk aZv1 aZv2))))) (join_chunk (join_chunk (join_chunk (join_chunk aZv3 aZv4) (join_chunk aZv5 (join_chunk aZv6 aZv7))) (join_chunk (join_chunk aZv8 aZv9) (join_chunk aZva (join_chunk aZvb aZvc)))) (join_chunk (join_chunk (join_chunk aZvd aZve) (join_chunk aZvf (join_chunk aZvg aZvh))) (join_chunk (join_chunk aZvi aZvj) (join_chunk aZvk (join_chunk aZvl aZvm))))))) (join_chunk (join_chunk (join_chunk (join_chunk (join_chunk (join_chunk aZvn aZvo) (join_chunk aZvp aZvq)) (join_chunk (join_chunk aZvr aZvs) (join_chunk aZvt (join_chunk aZvu aZvv)))) (join_chunk (join_chunk (join_chunk aZvw aZvx) (join_chunk aZvy (join_chunk aZvz aZw0))) (join_chunk (join_chunk aZw1 aZw2) (join_chunk aZw3 (join_chunk aZw4 aZw5))))) (join_chunk (join_chunk (join_chunk (join_chunk aZw6 aZw7) (join_chunk aZw8 aZw9)) (join_chunk (join_chunk aZwa aZwb) (join_chunk aZwc (join_chunk aZwd aZwe)))) (join_chunk (join_chunk (join_chunk aZwf aZwg) (join_chunk aZwh (join_chunk aZwi aZwj))) (join_chunk (join_chunk aZwk aZwl) (join_chunk aZwm (join_chunk aZwn aZwo)))))) (join_chunk (join_chunk (join_chunk (join_chunk (join_chunk aZwp aZwq) (join_chunk aZwr aZws)) (join_chunk (join_chunk aZwt aZwu) (join_chunk aZwv (join_chunk aZww aZwx)))) (join_chunk (join_chunk (join_chunk aZwy aZwz) (join_chunk aZx0 (join_chunk aZx1 aZx2))) (join_chunk (join_chunk aZx3 aZx4) (join_chunk aZx5 (join_chunk aZx6 aZx7))))) (join_chunk (join_chunk (join_chunk (join_chunk aZx8 aZx9) (join_chunk aZxa (join_chunk aZxb aZxc))) (join_chunk (join_chunk aZxd aZxe) (join_chunk aZxf (join_chunk aZxg aZxh)))) (join_chunk (join_chunk (join_chunk aZxi aZxj) (join_chunk aZxk (join_chunk aZxl aZxm))) (join_chunk (join_chunk aZxn aZxo) (join_chunk aZxp (join_chunk aZxq aZxr)))))))) (join_chunk (join_chunk (join_chunk (join_chunk (join_chunk (join_chunk (join_chunk aZxs aZxt) (join_chunk aZxu aZxv)) (join_chunk (join_chunk aZxw aZxx) (join_chunk aZxy (join_chunk aZxz aZy0)))) (join_chunk (join_chunk (join_chunk aZy1 aZy2) (join_chunk aZy3 (join_chunk aZy4 aZy5))) (join_chunk (join_chunk aZy6 aZy7) (join_chunk aZy8 (join_chunk aZy9 aZya))))) (join_chunk (join_chunk (join_chunk (join_chunk aZyb aZyc) (join_chunk aZyd aZye)) (join_chunk (join_chunk aZyf aZyg) (join_chunk aZyh (join_chunk aZyi aZyj)))) (join_chunk (join_chunk (join_chunk aZyk aZyl) (join_chunk aZym (join_chunk aZyn aZyo))) (join_chunk (join_chunk aZyp aZyq) (join_chunk aZyr (join_chunk aZys aZyt)))))) (join_chunk (join_chunk (join_chunk (join_chunk (join_chunk aZyu aZyv) (join_chunk aZyw aZyx)) (join_chunk (join_chunk aZyy aZyz) (join_chunk aZz0 (join_chunk aZz1 aZz2)))) (join_chunk (join_chunk (join_chunk aZz3 aZz4) (join_chunk aZz5 (join_chunk aZz6 aZz7))) (join_chunk (join_chunk aZz8 aZz9) (join_chunk aZza (join_chunk aZzb aZzc))))) (join_chunk (join_chunk (join_chunk (join_chunk aZzd aZze) (join_chunk aZzf (join_chunk aZzg aZzh))) (join_chunk (join_chunk aZzi aZzj) (join_chunk aZzk (join_chunk aZzl aZzm)))) (join_chunk (join_chunk (join_chunk aZzn aZzo) (join_chunk aZzp (join_chunk aZzq aZzr))) (join_chunk (join_chunk aZzs aZzt) (join_chunk aZzu (join_chunk aZzv aZzw))))))) (join_chunk (join_chunk (join_chunk (join_chunk (join_chunk (join_chunk aZzx aZzy) (join_chunk aZzz aZ100)) (join_chunk (join_chunk aZ101 aZ102) (join_chunk aZ103 (join_chunk aZ104 aZ105)))) (join_chunk (join_chunk (join_chunk aZ106 aZ107) (join_chunk aZ108 (join_chunk aZ109 aZ10a))) (join_chunk (join_chunk aZ10b aZ10c) (join_chunk aZ10d (join_chunk aZ10e aZ10f))))) (join_chunk (join_chunk (join_chunk (join_chunk aZ10g aZ10h) (join_chunk aZ10i aZ10j)) (join_chunk (join_chunk aZ10k aZ10l) (join_chunk aZ10m (join_chunk aZ10n aZ10o)))) (join_chunk (join_chunk (join_chunk aZ10p aZ10q) (join_chunk aZ10r (join_chunk aZ10s aZ10t))) (join_chunk (join_chunk aZ10u aZ10v) (join_chunk aZ10w (join_chunk aZ10x aZ10y)))))) (join_chunk (join_chunk (join_chunk (join_chunk (join_chunk aZ10z aZ110) (join_chunk aZ111 aZ112)) (join_chunk (join_chunk aZ113 aZ114) (join_chunk aZ115 (join_chunk aZ116 aZ117)))) (join_chunk (join_chunk (join_chunk aZ118 aZ119) (join_chunk aZ11a (join_chunk aZ11b aZ11c))) (join_chunk (join_chunk aZ11d aZ11e) (join_chunk aZ11f (join_chunk aZ11g aZ11h))))) (join_chunk (join_chunk (join_chunk (join_chunk aZ11i aZ11j) (join_chunk aZ11k (join_chunk aZ11l aZ11m))) (join_chunk (join_chunk aZ11n aZ11o) (join_chunk aZ11p (join_chunk aZ11q aZ11r)))) (join_chunk (join_chunk (join_chunk aZ11s aZ11t) (join_chunk aZ11u (join_chunk aZ11v aZ11w))) (join_chunk (join_chunk aZ11x aZ11y) (join_chunk aZ11z (join_chunk aZ120 aZ121))))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem qok_next (s d : ℕ) (hs : s < 19683) (hd : d < 27) :
    qok s d = (rawNext s).contains d :=
  use_chunk qok_all (Nat.zero_le s) hs hd

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nextCols_good (s : ℕ) : (nextCols s).Nodup ∧ ∀ d ∈ nextCols s, d < 27 := by
  constructor
  · exact List.Nodup.filter _ (List.nodup_dedup _)
  · intro d hd
    simpa [nextCols] using (List.mem_filter.mp hd).2

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nextCols_mem (s d : ℕ) (hs : s < 19683) :
    d ∈ nextCols s ↔ d < 27 ∧ qok s d := by
  constructor
  · intro hm
    have hdata : d ∈ rawNext s ∧ d < 27 := by simpa [nextCols] using hm
    refine ⟨hdata.2,?_⟩
    rw [qok_next s d hs hdata.2]
    simpa using hdata.1
  · rintro ⟨hd,hq⟩
    rw [qok_next s d hs hd] at hq
    have hm : d ∈ rawNext s := by simpa using hq
    simpa [nextCols] using And.intro hm hd

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem enum_mem (k c : ℕ) : c ∈ enum k ↔ ValidCode k c := by
  induction k generalizing c with
  | zero => simp [enum, ValidCode]
  | succ k ih =>
    simp only [enum, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨s, hs, d, hd, rfl⟩
      obtain ⟨hdlt,hq⟩ := (nextCols_mem _ _ (Nat.mod_lt _ (by decide))).mp hd
      have hdiv : (27*s+d)/27 = s := by omega
      have hmod : (27*s+d)%27 = d := by omega
      simp only [ValidCode,hdiv,hmod]
      exact ⟨(ih _).mp hs,hq⟩
    · rintro ⟨hs,hq⟩
      refine ⟨c/27,(ih _).mpr hs,c%27,?_,?_⟩
      · exact (nextCols_mem _ _ (Nat.mod_lt _ (by decide))).mpr ⟨Nat.mod_lt _ (by decide),hq⟩
      · omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem enum_nodup (k : ℕ) : (enum k).Nodup := by
  induction k with
  | zero => exact List.nodup_range
  | succ k ih =>
    apply List.nodup_flatMap.mpr
    constructor
    · intro s _
      exact (nextCols_good _).1.map (by intro d e h; change 27*s+d = 27*s+e at h; omega)
    · apply ih.imp
      intro s t hne x hx hy
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
      obtain ⟨e, he, heq⟩ := List.mem_map.mp hy
      have hdlt := (nextCols_good (s % 19683)).2 d hd
      have helt := (nextCols_good (t % 19683)).2 e he
      apply hne
      omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem enum_bound (k c : ℕ) (hc : c ∈ enum k) : c < 27 ^ (k + 3) := by
  induction k generalizing c with
  | zero => simpa [enum] using hc
  | succ k ih =>
    simp only [enum, List.mem_flatMap, List.mem_map] at hc
    obtain ⟨s, hs, d, hd, rfl⟩ := hc
    have hslt := ih s hs
    have hdlt := (nextCols_good (s % 19683)).2 d hd
    rw [show k + 1 + 3 = (k + 3) + 1 by omega, Nat.pow_succ]
    omega


end AZ3

namespace AZ5

open AZ1c

/- Rows within a column are little endian in base three. -/
def colCode (t : Triple) (j : Fin 7) : Fin 27 :=
  finFunctionFinEquiv (fun r : Fin 3 => t r j)

def columnsEquiv : Triple ≃ (Fin 7 → Fin 27) where
  toFun t := colCode t
  invFun w := fun r j => finFunctionFinEquiv.symm (w j) r
  left_inv := by
    intro t
    funext r j
    exact congrFun (finFunctionFinEquiv.symm_apply_apply (fun r : Fin 3 => t r j)) r
  right_inv := by
    intro w
    funext j
    exact (finFunctionFinEquiv (m := 3) (n := 3)).apply_symm_apply (w j)

def reverseColumns : (Fin 7 → Fin 27) ≃ (Fin 7 → Fin 27) where
  toFun w j := w j.rev
  invFun w j := w j.rev
  left_inv := by intro w; funext j; simp
  right_inv := by intro w; funext j; simp

/- Columns are big endian in base 27, so appending a column is `27*s+d`. -/
def stripEquiv : Triple ≃ Fin (27 ^ 7) :=
  columnsEquiv.trans (reverseColumns.trans finFunctionFinEquiv)

def code (t : Triple) : ℕ := (stripEquiv t).val

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem code_lt (t : Triple) : code t < 27 ^ 7 := (stripEquiv t).isLt

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem code_injective : Function.Injective code := by
  intro t u h
  exact stripEquiv.injective (Fin.ext h)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem code_surjective (c : ℕ) (hc : c < 27 ^ 7) : ∃ t, code t = c := by
  refine ⟨stripEquiv.symm ⟨c, hc⟩, ?_⟩
  exact congrArg Fin.val (stripEquiv.apply_symm_apply ⟨c, hc⟩)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem col_digit (t : Triple) (j : Fin 7) (r : Fin 3) :
    (colCode t j : ℕ) / 3 ^ (r : ℕ) % 3 = (t r j : ℕ) := by
  exact congrArg Fin.val
    (congrFun (finFunctionFinEquiv.symm_apply_apply (fun r : Fin 3 => t r j)) r)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem code_column (t : Triple) (j : Fin 7) :
    code t / 27 ^ (j.rev : ℕ) % 27 = (colCode t j : ℕ) := by
  have h := congrFun
    (finFunctionFinEquiv.symm_apply_apply (fun k : Fin 7 => colCode t k.rev)) j.rev
  change (finFunctionFinEquiv (fun k : Fin 7 => colCode t k.rev) : ℕ) /
    27 ^ (j.rev : ℕ) % 27 = (colCode t j : ℕ)
  simpa only [finFunctionFinEquiv_symm_apply_val, Fin.rev_rev] using congrArg Fin.val h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem code_entry (t : Triple) (r : Fin 3) (j : Fin 7) :
    (code t / 27 ^ (j.rev : ℕ) % 27) / 3 ^ (r : ℕ) % 3 = (t r j : ℕ) := by
  rw [code_column, col_digit]

end AZ5

namespace AZ5

open AZ1c AZ3 OMA.S_oeis_a186564

def codeMat (a b c : ℕ) : Matrix (Fin 3) (Fin 3) ℤ :=
  fun r j => (digit (![a, b, c] j) r : ℤ)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem qok_codes (a b c d : ℕ) (hb : b < 27) (hc : c < 27) :
    qok (729 * a + 27 * b + c) d ↔
      codeMat a b c * codeMat b c d = codeMat b c d * codeMat a b c := by
  have h1 : (729 * a + 27 * b + c) / 729 = a := by omega
  have h2 : (729 * a + 27 * b + c) / 27 % 27 = b := by omega
  have h3 : (729 * a + 27 * b + c) % 27 = c := by omega
  rw [← Matrix.ext_iff]
  simp only [qok, h1, h2, h3, Bool.and_eq_true, beq_iff_eq]
  simp only [Fin.forall_fin_succ, codeMat, Matrix.mul_apply, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.tail_cons, Matrix.of_apply, add_zero, Fin.forall_fin_zero, and_true]
  norm_cast
  simp [add_assoc, and_assoc]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem block_codeMat (t : Triple) (j : Fin 5) :
    blk t 0 j = codeMat
      (colCode t ⟨j, by omega⟩) (colCode t ⟨j + 1, by omega⟩)
      (colCode t ⟨j + 2, by omega⟩) := by
  ext r c
  fin_cases c
  all_goals
    simp only [blk, Matrix.of_apply, Nat.zero_add, codeMat, Fin.cons_zero,
      Fin.cons_succ, Fin.tail_cons, Fin.val_zero, Fin.val_succ]
    have hb : (r : ℕ) < 1 + 2 := r.isLt
    unfold ent
    simp only [hb, true_and]
    rw [dif_pos (by omega)]
    congr 1
    symm
    exact col_digit t _ r

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem code_window (t : Triple) (j : Fin 4) :
    code t / 27 ^ (4 - (j : ℕ)) % 19683 =
      729 * (colCode t ⟨j, by omega⟩ : ℕ) +
      27 * (colCode t ⟨j + 1, by omega⟩ : ℕ) +
        (colCode t ⟨j + 2, by omega⟩ : ℕ) := by
  have h0 := code_column t ⟨j, by omega⟩
  have h1 := code_column t ⟨j + 1, by omega⟩
  have h2 := code_column t ⟨j + 2, by omega⟩
  fin_cases j <;> norm_num [Fin.val_rev] at h0 h1 h2 ⊢ <;> omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem qok_block (t : Triple) (j : Fin 4) :
    qok (code t / 27 ^ (4 - (j : ℕ)) % 19683)
      (code t / 27 ^ (3 - (j : ℕ)) % 27) ↔
      blk t 0 j * blk t 0 ((j : ℕ) + 1) =
        blk t 0 ((j : ℕ) + 1) * blk t 0 j := by
  rw [code_window]
  have hd := code_column t ⟨j + 3, by omega⟩
  have hd' : code t / 27 ^ (3 - (j : ℕ)) % 27 =
      (colCode t ⟨j + 3, by omega⟩ : ℕ) := by
    simpa [Fin.val_rev, show 7 - 1 - ((j : ℕ) + 3) = 3 - (j : ℕ) by omega] using hd
  rw [hd', qok_codes _ _ _ _ (colCode t _).isLt (colCode t _).isLt]
  rw [block_codeMat t ⟨j, by omega⟩, block_codeMat t ⟨j + 1, by omega⟩]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZ16n (c : ℕ) (hc : c < 27 ^ 7) :
    ValidCode 4 c ↔ ∀ j : Fin 4,
      qok (c / 27 ^ (4 - (j : ℕ)) % 19683) (c / 27 ^ (3 - (j : ℕ)) % 27) := by
  have hb : c / 531441 < 19683 := by norm_num at hc; omega
  simp only [ValidCode, Nat.div_div_eq_div_mul, Fin.forall_fin_succ, Fin.val_zero,
    Fin.val_succ]
  norm_num only
  simp only [hb, true_and, and_assoc, Nat.div_one, Fin.forall_fin_zero, and_true]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem hGood_iff_valid (t : Triple) : hGood t ↔ ValidCode 4 (code t) := by
  rw [aZ16n _ (code_lt t)]
  exact forall_congr' fun j => (qok_block t j).symm

end AZ5

/-!
Exact quotient certificate for the 32-class A186564 transfer operator.
The finite quotient itself must be connected to the actual strip graph separately.
Linear propagation adapted from the shared TransferCertificate template by Dolcruz agents.
-/
namespace AZ4
open scoped BigOperators

def weight (c d : Fin 32) : ℕ :=
  match c.val, d.val with
  | 1, 0 => 2
  | 1, 1 => 1
  | 2, 0 => 2
  | 2, 11 => 1
  | 3, 0 => 2
  | 3, 12 => 1
  | 4, 0 => 2
  | 4, 14 => 1
  | 5, 0 => 2
  | 5, 20 => 1
  | 6, 0 => 2
  | 6, 28 => 1
  | 7, 0 => 3
  | 8, 0 => 6
  | 8, 6 => 1
  | 8, 7 => 2
  | 9, 0 => 6
  | 9, 7 => 3
  | 10, 0 => 6
  | 10, 8 => 2
  | 10, 12 => 1
  | 11, 0 => 6
  | 11, 9 => 2
  | 11, 11 => 1
  | 12, 0 => 6
  | 12, 13 => 2
  | 12, 14 => 1
  | 13, 0 => 6
  | 13, 16 => 1
  | 13, 17 => 2
  | 14, 0 => 6
  | 14, 18 => 2
  | 14, 20 => 1
  | 15, 0 => 8
  | 15, 20 => 1
  | 16, 0 => 8
  | 16, 28 => 1
  | 17, 0 => 9
  | 18, 0 => 24
  | 18, 16 => 1
  | 18, 17 => 2
  | 19, 0 => 24
  | 19, 18 => 2
  | 19, 20 => 1
  | 20, 0 => 26
  | 20, 18 => 2
  | 20, 20 => 1
  | 21, 1 => 1
  | 22, 8 => 2
  | 22, 10 => 1
  | 23, 20 => 1
  | 24, 21 => 1
  | 25, 22 => 1
  | 26, 24 => 1
  | 27, 25 => 1
  | 28, 27 => 1
  | 28, 30 => 2
  | 29, 28 => 1
  | 30, 29 => 1
  | 31, 31 => 1
  | _, _ => 0

def multiplicities : List ℕ := AZ0.codes 32 0 0xc001661dbc760620716580871630000162d01f380a3818e07c0190bc001800c2e8aa17462

def classMultiplicity (c : Fin 32) : ℕ := multiplicities.getD c.val 0

def qstep (v : Fin 32 → ℤ) (c : Fin 32) : ℤ :=
  ∑ d : Fin 32, (weight c d : ℤ) * v d

def qvec : ℕ → Fin 32 → ℤ
  | 0 => fun _ => 1
  | n + 1 => qstep (qvec n)

def totalA : ℕ → ℤ
  | 0 => 0
  | n + 1 => ∑ c : Fin 32, (classMultiplicity c : ℤ) * qvec n c

def recurrenceCoefficients : List ℤ := [-2, 2, 2, -4, 2, -1, 2]

def recCoeff (j : Fin 7) : ℤ := recurrenceCoefficients.getD j.val 0

def vectorTable : List (List ℤ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [0, 3, 3, 3, 3, 3, 3, 3, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 27, 27, 29, 1, 3, 1, 1, 1, 1, 1, 3, 1, 1, 1],
  [0, 3, 9, 9, 9, 29, 3, 0, 9, 9, 27, 27, 27, 27, 83, 29, 3, 0, 27, 83, 83, 3, 27, 29, 1, 3, 1, 1, 3, 3, 1, 1],
  [0, 3, 27, 27, 83, 83, 3, 0, 3, 0, 45, 45, 137, 3, 137, 83, 3, 0, 3, 137, 137, 3, 45, 83, 3, 27, 1, 3, 3, 3, 3, 1],
  [0, 3, 45, 137, 137, 137, 3, 0, 3, 0, 143, 45, 143, 3, 143, 137, 3, 0, 3, 143, 143, 3, 51, 137, 3, 45, 3, 27, 9, 3, 3, 1],
  [0, 3, 45, 143, 143, 143, 9, 0, 3, 0, 149, 45, 149, 3, 149, 143, 9, 0, 3, 149, 149, 3, 149, 143, 3, 51, 3, 45, 33, 9, 3, 1],
  [0, 3, 45, 149, 149, 149, 33, 0, 9, 0, 155, 45, 155, 9, 155, 149, 33, 0, 9, 155, 155, 3, 155, 149, 3, 149, 3, 51, 51, 33, 9, 1],
  [0, 3, 45, 155, 155, 155, 51, 0, 33, 0, 173, 45, 173, 33, 173, 155, 51, 0, 33, 173, 173, 3, 173, 155, 3, 155, 3, 149, 69, 51, 33, 1],
  [0, 3, 45, 173, 173, 173, 69, 0, 51, 0, 239, 45, 239, 51, 239, 173, 69, 0, 51, 239, 239, 3, 239, 173, 3, 173, 3, 155, 215, 69, 51, 1],
  [0, 3, 45, 239, 239, 239, 215, 0, 69, 0, 341, 45, 341, 69, 341, 239, 215, 0, 69, 341, 341, 3, 341, 239, 3, 239, 3, 173, 257, 215, 69, 1],
  [0, 3, 45, 341, 341, 341, 257, 0, 215, 0, 479, 45, 479, 215, 479, 341, 257, 0, 215, 479, 479, 3, 479, 341, 3, 341, 3, 239, 311, 257, 215, 1],
  [0, 3, 45, 479, 479, 479, 311, 0, 257, 0, 909, 45, 909, 257, 909, 479, 311, 0, 257, 909, 909, 3, 909, 479, 3, 479, 3, 341, 669, 311, 257, 1],
  [0, 3, 45, 909, 909, 909, 669, 0, 311, 0, 1423, 45, 1423, 311, 1423, 909, 669, 0, 311, 1423, 1423, 3, 1423, 909, 3, 909, 3, 479, 855, 669, 311, 1],
  [0, 3, 45, 1423, 1423, 1423, 855, 0, 669, 0, 2045, 45, 2045, 669, 2045, 1423, 855, 0, 669, 2045, 2045, 3, 2045, 1423, 3, 1423, 3, 909, 1101, 855, 669, 1]
]

def certVec (n : ℕ) (c : Fin 32) : ℤ := (vectorTable.getD n []).getD c.val 0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem certificate_initial : ∀ c : Fin 32, qvec 0 c = certVec 0 c := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem certificate_steps : ∀ n : Fin 13, ∀ c : Fin 32,
    certVec (n.val + 1) c = qstep (certVec n.val) c := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem certificate_recurrence : ∀ c : Fin 32,
    certVec 13 c = ∑ j : Fin 7, recCoeff j * certVec (6 + j.val) c := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem qvec_eq_certVec (n : ℕ) (hn : n ≤ 13) : qvec n = certVec n := by
  induction n with
  | zero => funext c; exact certificate_initial c
  | succ n ih =>
    funext c
    rw [qvec, ih (by omega)]
    exact (certificate_steps ⟨n, by omega⟩ c).symm

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem qstep_sum {r : ℕ} (b : Fin r → ℤ) (u : Fin r → Fin 32 → ℤ) :
    qstep (fun c => ∑ j : Fin r, b j * u j c) =
      fun c => ∑ j : Fin r, b j * qstep (u j) c := by
  funext c
  simp only [qstep, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro d _
  ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem qvec_recurrence_base :
    qvec 13 = fun c => ∑ j : Fin 7, recCoeff j * qvec (6 + j.val) c := by
  funext c
  rw [qvec_eq_certVec 13 (by omega)]
  rw [certificate_recurrence]
  apply Finset.sum_congr rfl
  intro j _
  rw [qvec_eq_certVec (6 + j.val) (by omega)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem qvec_recurrence (n : ℕ) :
    qvec (n + 13) = fun c => ∑ j : Fin 7, recCoeff j * qvec (n + 6 + j.val) c := by
  induction n with
  | zero => simpa using qvec_recurrence_base
  | succ n ih =>
    simp only [Nat.succ_add]
    change qstep (qvec (n + 13)) =
      fun c => ∑ j : Fin 7, recCoeff j * qstep (qvec (n + 6 + j.val)) c
    rw [ih, qstep_sum]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem totalA_recurrence_sum (n : ℕ) :
    totalA (n + 14) = ∑ j : Fin 7, recCoeff j * totalA (n + 7 + j.val) := by
  have hleft : n + 14 = (n + 13) + 1 := by omega
  have hright : ∀ j : Fin 7, n + 7 + j.val = (n + 6 + j.val) + 1 := by omega
  rw [hleft]
  simp only [totalA, hright]
  rw [qvec_recurrence]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro c _
  ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem totalA_recurrence_shift (n : ℕ) :
    totalA (n + 14) = 2 * totalA (n + 13) - totalA (n + 12) +
      2 * totalA (n + 11) - 4 * totalA (n + 10) + 2 * totalA (n + 9) +
      2 * totalA (n + 8) - 2 * totalA (n + 7) := by
  rw [totalA_recurrence_sum]
  norm_num [Fin.sum_univ_succ, recCoeff, recurrenceCoefficients]
  ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem totalA_rec (n : ℕ) (hn : 14 ≤ n) :
    totalA n = 2 * totalA (n - 1) - totalA (n - 2) + 2 * totalA (n - 3) -
      4 * totalA (n - 4) + 2 * totalA (n - 5) + 2 * totalA (n - 6) -
      2 * totalA (n - 7) := by
  have h := totalA_recurrence_shift (n - 14)
  simpa only [show n - 14 + 14 = n by omega,
    show n - 14 + 13 = n - 1 by omega, show n - 14 + 12 = n - 2 by omega,
    show n - 14 + 11 = n - 3 by omega, show n - 14 + 10 = n - 4 by omega,
    show n - 14 + 9 = n - 5 by omega, show n - 14 + 8 = n - 6 by omega,
    show n - 14 + 7 = n - 7 by omega] using h

def initialValues : List ℕ := [0, 12122, 2617, 4807, 11557, 21007, 23389, 27391, 33445, 44263, 68269, 104335, 154693, 256359]

def certTotal (n : ℕ) : ℤ :=
  if n = 0 then 0 else ∑ c : Fin 32, (classMultiplicity c : ℤ) * certVec (n - 1) c

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem certificate_totals : ∀ n : Fin 14,
    certTotal n.val = (initialValues.getD n.val 0 : ℤ) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem totalA_eq_certTotal (n : ℕ) (hn : n ≤ 14) : totalA n = certTotal n := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [totalA, certTotal, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [qvec_eq_certVec n (by omega)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem totalA_initial (n : Fin 14) :
    totalA n.val = (initialValues.getD n.val 0 : ℤ) := by
  rw [totalA_eq_certTotal n.val (by omega)]
  exact certificate_totals n

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem totalA_initial_values :
    totalA 1 = 12122 ∧ totalA 2 = 2617 ∧ totalA 3 = 4807 ∧ totalA 4 = 11557 ∧ totalA 5 = 21007 ∧ totalA 6 = 23389 ∧ totalA 7 = 27391 ∧ totalA 8 = 33445 ∧ totalA 9 = 44263 ∧ totalA 10 = 68269 ∧ totalA 11 = 104335 ∧ totalA 12 = 154693 ∧ totalA 13 = 256359 := by
  have h := totalA_initial
  norm_num [initialValues] at h
  exact ⟨h ⟨1, by omega⟩, h ⟨2, by omega⟩, h ⟨3, by omega⟩, h ⟨4, by omega⟩, h ⟨5, by omega⟩, h ⟨6, by omega⟩, h ⟨7, by omega⟩, h ⟨8, by omega⟩, h ⟨9, by omega⟩, h ⟨10, by omega⟩, h ⟨11, by omega⟩, h ⟨12, by omega⟩, h ⟨13, by omega⟩⟩

end AZ4


/-!
The algebraic tail for OEIS A186564. The hypotheses are the actual initial
array counts and the recurrence; this file does not establish either counting
fact. Adapted from the shared A320494 coefficient proof by Dolcruz agents.
-/
namespace AZ12f

open PowerSeries

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coeff_X_pow_mul_left (k n : ℕ) (p : PowerSeries ℚ) :
    coeff n (X ^ k * p) = if k ≤ n then coeff (n - k) p else 0 := by
  by_cases hk : k ≤ n
  · rw [if_pos hk]
    have h : n = (n - k) + k := (Nat.sub_add_cancel hk).symm
    conv_lhs => rw [h]
    exact coeff_X_pow_mul p k (n - k)
  · rw [if_neg hk, coeff_mul]
    refine Finset.sum_eq_zero fun pq hpq => ?_
    have hp1 : pq.1 < k := by
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
      omega
    rw [coeff_X_pow, if_neg hp1.ne, zero_mul]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coeff_C_X_pow (c : ℚ) (k n : ℕ) :
    coeff n (C c * X ^ k) = if n = k then c else 0 := by
  rw [coeff_C_mul, coeff_X_pow]
  split_ifs <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem gf_of_recurrence (a : ℕ → ℕ)
    (hinit : a 1 = 12122 ∧ a 2 = 2617 ∧ a 3 = 4807 ∧ a 4 = 11557 ∧
      a 5 = 21007 ∧ a 6 = 23389 ∧ a 7 = 27391 ∧ a 8 = 33445 ∧
      a 9 = 44263 ∧ a 10 = 68269 ∧ a 11 = 104335 ∧ a 12 = 154693 ∧ a 13 = 256359)
    (hrec : ∀ n : ℕ, 14 ≤ n →
      (a n : ℤ) = 2 * a (n - 1) - a (n - 2) + 2 * a (n - 3) -
        4 * a (n - 4) + 2 * a (n - 5) + 2 * a (n - 6) - 2 * a (n - 7)) :
    (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        ((1 - X) * (1 - X - 2 * X ^ 3 + 2 * X ^ 4 - 2 * X ^ 6)) =
      X * (12122 - 21627 * X + 11695 * X ^ 2 - 19684 * X ^ 3 +
        45954 * X ^ 4 - 30458 * X ^ 5 - 31744 * X ^ 6 + 15662 * X ^ 7 +
        14520 * X ^ 8 - 3552 * X ^ 9 - 10944 * X ^ 10 + 16928 * X ^ 12) := by
  let f : PowerSeries ℚ := PowerSeries.mk fun n => if n = 0 then 0 else (a n : ℚ)
  change f * ((1 - X) * (1 - X - 2 * X ^ 3 + 2 * X ^ 4 - 2 * X ^ 6)) = _
  have hmul : f * ((1 - X) * (1 - X - 2 * X ^ 3 + 2 * X ^ 4 - 2 * X ^ 6)) =
      f - C 2 * (X ^ 1 * f) + X ^ 2 * f - C 2 * (X ^ 3 * f) +
      C 4 * (X ^ 4 * f) - C 2 * (X ^ 5 * f) - C 2 * (X ^ 6 * f) +
      C 2 * (X ^ 7 * f) := by
    simp only [map_ofNat]
    ring
  have hrhs : (X * (12122 - 21627 * X + 11695 * X ^ 2 - 19684 * X ^ 3 +
        45954 * X ^ 4 - 30458 * X ^ 5 - 31744 * X ^ 6 + 15662 * X ^ 7 +
        14520 * X ^ 8 - 3552 * X ^ 9 - 10944 * X ^ 10 + 16928 * X ^ 12) : PowerSeries ℚ) =
      C 12122 * X ^ 1 + C (-21627) * X ^ 2 + C 11695 * X ^ 3 +
      C (-19684) * X ^ 4 + C 45954 * X ^ 5 + C (-30458) * X ^ 6 +
      C (-31744) * X ^ 7 + C 15662 * X ^ 8 + C 14520 * X ^ 9 +
      C (-3552) * X ^ 10 + C (-10944) * X ^ 11 + C 16928 * X ^ 13 := by
    simp only [map_ofNat, map_neg]
    ring
  rw [hmul, hrhs]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul_left, coeff_X_pow,
    f, coeff_mk]
  by_cases hn : n < 14
  · interval_cases n <;> norm_num [hinit]
  · have hle1 : 1 ≤ n := by omega
    have hle2 : 2 ≤ n := by omega
    have hle3 : 3 ≤ n := by omega
    have hle4 : 4 ≤ n := by omega
    have hle5 : 5 ≤ n := by omega
    have hle6 : 6 ≤ n := by omega
    have hle7 : 7 ≤ n := by omega
    have hrecQ : (a n : ℚ) = 2 * a (n - 1) - a (n - 2) + 2 * a (n - 3) -
        4 * a (n - 4) + 2 * a (n - 5) + 2 * a (n - 6) - 2 * a (n - 7) := by
      exact_mod_cast hrec n (by omega)
    simp only [hle1, hle2, hle3, hle4, hle5, hle6, hle7, ↓reduceIte,
      show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega,
      show n ≠ 3 by omega, show n ≠ 4 by omega, show n ≠ 5 by omega,
      show n ≠ 6 by omega, show n ≠ 7 by omega, show n ≠ 8 by omega,
      show n ≠ 9 by omega, show n ≠ 10 by omega, show n ≠ 11 by omega,
      show n ≠ 13 by omega, show n - 1 ≠ 0 by omega, show n - 2 ≠ 0 by omega,
      show n - 3 ≠ 0 by omega, show n - 4 ≠ 0 by omega,
      show n - 5 ≠ 0 by omega, show n - 6 ≠ 0 by omega,
      show n - 7 ≠ 0 by omega]
    linarith

end AZ12f

namespace AZe6
open PowerSeries

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem complete_of_count (a : ℕ → ℕ)
    (hcount : ∀ n : ℕ, 1 ≤ n → (a n : ℤ) = AZ4.totalA n) :
    (∀ n : ℕ, 14 ≤ n →
      (a n : ℤ) = 2 * a (n - 1) - a (n - 2) + 2 * a (n - 3) -
        4 * a (n - 4) + 2 * a (n - 5) + 2 * a (n - 6) - 2 * a (n - 7)) ∧
    (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        ((1 - X) * (1 - X - 2 * X ^ 3 + 2 * X ^ 4 - 2 * X ^ 6)) =
      X * (12122 - 21627 * X + 11695 * X ^ 2 - 19684 * X ^ 3 +
        45954 * X ^ 4 - 30458 * X ^ 5 - 31744 * X ^ 6 + 15662 * X ^ 7 +
        14520 * X ^ 8 - 3552 * X ^ 9 - 10944 * X ^ 10 + 16928 * X ^ 12) := by
  have hr : ∀ n : ℕ, 14 ≤ n →
      (a n : ℤ) = 2 * a (n - 1) - a (n - 2) + 2 * a (n - 3) -
        4 * a (n - 4) + 2 * a (n - 5) + 2 * a (n - 6) - 2 * a (n - 7) := by
    intro n hn
    rw [hcount n (by omega), hcount (n - 1) (by omega), hcount (n - 2) (by omega), hcount (n - 3) (by omega), hcount (n - 4) (by omega), hcount (n - 5) (by omega), hcount (n - 6) (by omega), hcount (n - 7) (by omega)]
    exact AZ4.totalA_rec n hn
  rcases AZ4.totalA_initial_values with ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13⟩
  have hi : a 1 = 12122 ∧ a 2 = 2617 ∧ a 3 = 4807 ∧ a 4 = 11557 ∧ a 5 = 21007 ∧ a 6 = 23389 ∧ a 7 = 27391 ∧ a 8 = 33445 ∧ a 9 = 44263 ∧ a 10 = 68269 ∧ a 11 = 104335 ∧ a 12 = 154693 ∧ a 13 = 256359 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact_mod_cast ((hcount 1 (by omega)).trans v1)
    · exact_mod_cast ((hcount 2 (by omega)).trans v2)
    · exact_mod_cast ((hcount 3 (by omega)).trans v3)
    · exact_mod_cast ((hcount 4 (by omega)).trans v4)
    · exact_mod_cast ((hcount 5 (by omega)).trans v5)
    · exact_mod_cast ((hcount 6 (by omega)).trans v6)
    · exact_mod_cast ((hcount 7 (by omega)).trans v7)
    · exact_mod_cast ((hcount 8 (by omega)).trans v8)
    · exact_mod_cast ((hcount 9 (by omega)).trans v9)
    · exact_mod_cast ((hcount 10 (by omega)).trans v10)
    · exact_mod_cast ((hcount 11 (by omega)).trans v11)
    · exact_mod_cast ((hcount 12 (by omega)).trans v12)
    · exact_mod_cast ((hcount 13 (by omega)).trans v13)
  exact ⟨hr, AZ12f.gf_of_recurrence a hi hr⟩

end AZe6

namespace FiniteClassCount

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sum_by_class {A C : Type*} [Fintype A] [Fintype C] [DecidableEq C]
    (p : A → Prop) [DecidablePred p] (label : A → C) (v : C → ℤ) :
    (∑ x : A, if p x then v (label x) else 0) =
      ∑ c : C, (((Finset.univ : Finset A).filter
        (fun x => p x ∧ label x = c)).card : ℤ) * v c := by
  classical
  calc
    _ = ∑ x : A, ∑ c : C, if p x ∧ label x = c then v c else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : p x <;> simp [h]
    _ = ∑ c : C, ∑ x : A, if p x ∧ label x = c then v c else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c _
      rw [← Finset.sum_boole, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : p x ∧ label x = c <;> simp [h]

end FiniteClassCount

namespace AZe7

open AZ1c AZ4

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem continuations_eq_qvec (label : Triple → Fin 32)
    (hrow : ∀ t, hGood t → ∀ c : Fin 32,
      ((Finset.univ : Finset Row).filter (fun d =>
        nextOK t d ∧ label (TripleWindow.shift t d) = c)).card = weight (label t) c)
    (n : ℕ) (t : Triple) (ht : hGood t) :
    TripleWindow.continuations nextOK n t = qvec n (label t) := by
  classical
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
      change (∑ d : Row, if nextOK t d then
        TripleWindow.continuations nextOK n (TripleWindow.shift t d) else 0) =
          qstep (qvec n) (label t)
      calc
        _ = ∑ d : Row, if nextOK t d then qvec n (label (TripleWindow.shift t d)) else 0 := by
          apply Finset.sum_congr rfl
          intro d _
          by_cases hd : nextOK t d
          · simp only [hd, if_true]
            exact ih (TripleWindow.shift t d) hd.1
          · simp only [hd, if_false]
        _ = ∑ c : Fin 32,
            (((Finset.univ : Finset Row).filter (fun d =>
              nextOK t d ∧ label (TripleWindow.shift t d) = c)).card : ℤ) * qvec n c :=
          FiniteClassCount.sum_by_class (nextOK t)
            (fun d => label (TripleWindow.shift t d)) (qvec n)
        _ = qstep (qvec n) (label t) := by
          simp only [hrow t ht, qstep]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem count_of_cert (label : Triple → Fin 32)
    (hrow : ∀ t, hGood t → ∀ c : Fin 32,
      ((Finset.univ : Finset Row).filter (fun d =>
        nextOK t d ∧ label (TripleWindow.shift t d) = c)).card = weight (label t) c)
    (hstart : ∀ c : Fin 32,
      ((Finset.univ : Finset Triple).filter (fun t =>
        hGood t ∧ label t = c)).card = classMultiplicity c)
    (n : ℕ) (hn : 1 ≤ n) :
    (OMA.S_oeis_a186564.a n : ℤ) = totalA n := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [a_eq_continuations]
  calc
    _ = ∑ t : Triple, if hGood t then qvec m (label t) else 0 := by
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : hGood t
      · simp only [ht, if_true]
        exact continuations_eq_qvec label hrow m t ht
      · simp only [ht, if_false]
    _ = ∑ c : Fin 32,
        (((Finset.univ : Finset Triple).filter (fun t =>
          hGood t ∧ label t = c)).card : ℤ) * qvec m c :=
      FiniteClassCount.sum_by_class hGood label (qvec m)
    _ = totalA (m + 1) := by simp only [hstart, totalA]

end AZe7

namespace AZ2

/- Extract the first three entries of each base 81 column. -/
def top (k x : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, (x / 81 ^ i % 27) * 27 ^ i

/- Extract the last three entries of each base 81 column. -/
def bottom (k x : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, (x / 81 ^ i / 3 % 27) * 27 ^ i

end AZ2

namespace AZ2

open AZ1c

abbrev Quad := Fin 4 → Row

def qColCode (q : Quad) (j : Fin 7) : Fin 81 :=
  finFunctionFinEquiv (fun r : Fin 4 => q r j)

def qColumnsEquiv : Quad ≃ (Fin 7 → Fin 81) where
  toFun q := qColCode q
  invFun w := fun r j => finFunctionFinEquiv.symm (w j) r
  left_inv := by
    intro q
    funext r j
    exact congrFun (finFunctionFinEquiv.symm_apply_apply (fun r : Fin 4 => q r j)) r
  right_inv := by
    intro w
    funext j
    exact (finFunctionFinEquiv (m := 3) (n := 4)).apply_symm_apply (w j)

def qReverseColumns : (Fin 7 → Fin 81) ≃ (Fin 7 → Fin 81) where
  toFun w j := w j.rev
  invFun w j := w j.rev
  left_inv := by intro w; funext j; simp
  right_inv := by intro w; funext j; simp

def quadEquiv : Quad ≃ Fin (81 ^ 7) :=
  qColumnsEquiv.trans (qReverseColumns.trans finFunctionFinEquiv)

def qCode (q : Quad) : ℕ := (quadEquiv q).val

def pairEquiv : (Triple × Row) ≃ Quad where
  toFun p := ![p.1 0, p.1 1, p.1 2, p.2]
  invFun q := (![q 0, q 1, q 2], q 3)
  left_inv := by
    rintro ⟨t, d⟩
    apply Prod.ext
    · funext r
      fin_cases r <;> rfl
    · rfl
  right_inv := by
    intro q
    funext r
    fin_cases r <;> rfl

def pairCodeEquiv : (Triple × Row) ≃ Fin (81 ^ 7) := pairEquiv.trans quadEquiv

def pairCode (t : Triple) (d : Row) : ℕ := (pairCodeEquiv (t, d)).val

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
@[simp] theorem pairCode_eq (t : Triple) (d : Row) :
    pairCode t d = qCode (pairEquiv (t, d)) := rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem qCode_lt (q : Quad) : qCode q < 81 ^ 7 := (quadEquiv q).isLt

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pairCode_lt (t : Triple) (d : Row) : pairCode t d < 81 ^ 7 :=
  (pairCodeEquiv (t, d)).isLt

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pairCode_injective : Function.Injective (fun p : Triple × Row => pairCode p.1 p.2) := by
  intro p q h
  exact pairCodeEquiv.injective (Fin.ext h)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pairCode_surjective (x : ℕ) (hx : x < 81 ^ 7) :
    ∃ t d, pairCode t d = x := by
  let p := pairCodeEquiv.symm ⟨x, hx⟩
  refine ⟨p.1, p.2, ?_⟩
  exact congrArg Fin.val (pairCodeEquiv.apply_symm_apply ⟨x, hx⟩)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem qCol_digit (q : Quad) (j : Fin 7) (r : Fin 4) :
    (qColCode q j : ℕ) / 3 ^ (r : ℕ) % 3 = (q r j : ℕ) := by
  exact congrArg Fin.val
    (congrFun (finFunctionFinEquiv.symm_apply_apply (fun r : Fin 4 => q r j)) r)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem qCode_column (q : Quad) (j : Fin 7) :
    qCode q / 81 ^ (j.rev : ℕ) % 81 = (qColCode q j : ℕ) := by
  have h := congrFun
    (finFunctionFinEquiv.symm_apply_apply (fun k : Fin 7 => qColCode q k.rev)) j.rev
  change (finFunctionFinEquiv (fun k : Fin 7 => qColCode q k.rev) : ℕ) /
    81 ^ (j.rev : ℕ) % 81 = (qColCode q j : ℕ)
  simpa only [finFunctionFinEquiv_symm_apply_val, Fin.rev_rev] using congrArg Fin.val h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem qCol_pair_top (t : Triple) (d : Row) (j : Fin 7) :
    (qColCode (pairEquiv (t, d)) j : ℕ) % 27 = (AZ5.colCode t j : ℕ) := by
  have h0 := (t 0 j).isLt
  have h1 := (t 1 j).isLt
  have h2 := (t 2 j).isLt
  have h3 := (d j).isLt
  simp only [qColCode, AZ5.colCode, finFunctionFinEquiv_apply,
    Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    pairEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, Fin.tail_cons] at *
  change (((t 0 j : ℕ) * 1 + ((t 1 j : ℕ) * 3 +
    ((t 2 j : ℕ) * 9 + ((d j : ℕ) * 27 + 0)))) % 27) =
      (t 0 j : ℕ) * 1 + ((t 1 j : ℕ) * 3 + ((t 2 j : ℕ) * 9 + 0))
  omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem qCol_pair_bottom (t : Triple) (d : Row) (j : Fin 7) :
    (qColCode (pairEquiv (t, d)) j : ℕ) / 3 =
      (AZ5.colCode (TripleWindow.shift t d) j : ℕ) := by
  have h0 := (t 0 j).isLt
  have h1 := (t 1 j).isLt
  have h2 := (t 2 j).isLt
  have h3 := (d j).isLt
  simp only [qColCode, AZ5.colCode, finFunctionFinEquiv_apply,
    Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    pairEquiv, Equiv.coe_fn_mk, TripleWindow.shift,
    Fin.cons_zero, Fin.cons_succ, Fin.tail_cons] at *
  change (((t 0 j : ℕ) * 1 + ((t 1 j : ℕ) * 3 +
    ((t 2 j : ℕ) * 9 + ((d j : ℕ) * 27 + 0)))) / 3) =
      (t 1 j : ℕ) * 1 + ((t 2 j : ℕ) * 3 + ((d j : ℕ) * 9 + 0))
  omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem top_pairCode (t : Triple) (d : Row) :
    top 7 (pairCode t d) = AZ5.code t := by
  change (∑ i ∈ Finset.range 7, (pairCode t d / 81 ^ i % 27) * 27 ^ i) =
    (finFunctionFinEquiv (fun i : Fin 7 => AZ5.colCode t i.rev) : ℕ)
  rw [finFunctionFinEquiv_apply, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  have h := qCode_column (pairEquiv (t, d)) i.rev
  simp only [Fin.rev_rev, ← pairCode_eq] at h
  have htop := qCol_pair_top t d i.rev
  congr 1
  omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem bottom_pairCode (t : Triple) (d : Row) :
    bottom 7 (pairCode t d) = AZ5.code (TripleWindow.shift t d) := by
  change (∑ i ∈ Finset.range 7, (pairCode t d / 81 ^ i / 3 % 27) * 27 ^ i) =
    (finFunctionFinEquiv (fun i : Fin 7 =>
      AZ5.colCode (TripleWindow.shift t d) i.rev) : ℕ)
  rw [finFunctionFinEquiv_apply, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  have h := qCode_column (pairEquiv (t, d)) i.rev
  simp only [Fin.rev_rev, ← pairCode_eq] at h
  have hbottom := qCol_pair_bottom t d i.rev
  congr 1
  omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pair_good (t : Triple) (d : Row) :
    OMA.S_oeis_a186564.Good (n := 2) (pairEquiv (t, d)) ↔
      hGood t ∧ nextOK t d := by
  have hp : pairEquiv (t, d) = TripleWindow.extendRows t (fun _ : Fin 1 => d) := by
    funext r
    fin_cases r <;> rfl
  rw [hp]
  simpa only [TripleWindow.PathOK, and_true] using
    AZ1c.good_extend_iff 1 t (fun _ => d)

end AZ2

/- Base-81 four-row encodings, with little-endian row digits inside each column. -/
namespace AZ2

open AZ3

def row3 (s r : ℕ) : ℕ :=
  digit (s / 6561) r + 3 * digit (s / 81 % 81) r + 9 * digit (s % 81) r

def vok (s : ℕ) : Bool :=
  qok (729 * row3 s 0 + 27 * row3 s 1 + row3 s 2) (row3 s 3)

def step4 (s d : ℕ) : Bool :=
  vok ((s % 6561) * 81 + d) &&
    qok (top 3 s) (d % 27) && qok (bottom 3 s) (d / 3)

def ValidFourCode : ℕ → ℕ → Prop
  | 0, x => x < 531441 ∧ vok x
  | k+1, x => ValidFourCode k (x / 81) ∧ step4 ((x / 81) % 531441) (x % 81)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
instance (k x : ℕ) : Decidable (ValidFourCode k x) := by
  induction k generalizing x with
  | zero => unfold ValidFourCode; infer_instance
  | succ k ih => unfold ValidFourCode; infer_instance

def transposeCode (q : ℕ) : ℕ :=
  let r0 := q / 19683
  let r1 := q / 729 % 27
  let r2 := q / 27 % 27
  let r3 := q % 27
  let col := fun j => digit r0 j + 3 * digit r1 j + 9 * digit r2 j + 27 * digit r3 j
  6561 * col 0 + 81 * col 1 + col 2

def transposeBack (s : ℕ) : ℕ :=
  19683 * row3 s 0 + 729 * row3 s 1 + 27 * row3 s 2 + row3 s 3

end AZ2

namespace AZ2

open AZ1c AZ5 AZ3 OMA.S_oeis_a186564


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem row3_lt (s r : ℕ) : row3 s r < 27 := by
  have h0 : digit (s / 6561) r < 3 := Nat.mod_lt _ (by decide)
  have h1 : digit (s / 81 % 81) r < 3 := Nat.mod_lt _ (by decide)
  have h2 : digit (s % 81) r < 3 := Nat.mod_lt _ (by decide)
  unfold row3
  omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZ12r (a b c : ℕ) (ha : a < 3) (hb : b < 3) (hc : c < 3)
    (i : Fin 3) : digit (a + 3 * b + 9 * c) i = ![a, b, c] i := by
  fin_cases i
  · change (a + 3 * b + 9 * c) / 1 % 3 = a
    omega
  · change (a + 3 * b + 9 * c) / 3 % 3 = b
    omega
  · change (a + 3 * b + 9 * c) / 9 % 3 = c
    omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZeu (a b c r : ℕ) (hb : b < 81) (hc : c < 81) :
    row3 (6561 * a + 81 * b + c) r = digit a r + 3 * digit b r + 9 * digit c r := by
  have h0 : (6561 * a + 81 * b + c) / 6561 = a := by omega
  have h1 : (6561 * a + 81 * b + c) / 81 % 81 = b := by omega
  have h2 : (6561 * a + 81 * b + c) % 81 = c := by omega
  simp only [row3, h0, h1, h2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem qCode_window (q : Quad) (j : Fin 5) :
    qCode q / 81 ^ (4 - (j : ℕ)) % 531441 =
      6561 * (qColCode q ⟨j, by omega⟩ : ℕ) +
      81 * (qColCode q ⟨j + 1, by omega⟩ : ℕ) +
        (qColCode q ⟨j + 2, by omega⟩ : ℕ) := by
  have h0 := qCode_column q ⟨j, by omega⟩
  have h1 := qCode_column q ⟨j + 1, by omega⟩
  have h2 := qCode_column q ⟨j + 2, by omega⟩
  fin_cases j <;> norm_num [Fin.val_rev] at h0 h1 h2 ⊢ <;> omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZ6i (q : Quad) (j : Fin 5) (r : Fin 4) (c : Fin 3) :
    digit (row3 (qCode q / 81 ^ (4 - (j : ℕ)) % 531441) r) c =
      (q r ⟨j + c, by omega⟩ : ℕ) := by
  rw [qCode_window, aZeu _ _ _ _ (qColCode q _).isLt (qColCode q _).isLt]
  rw [aZ12r
    (digit (qColCode q ⟨j, by omega⟩) r)
    (digit (qColCode q ⟨j + 1, by omega⟩) r)
    (digit (qColCode q ⟨j + 2, by omega⟩) r)
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) c]
  fin_cases c
  · change (qColCode q ⟨j, by omega⟩ : ℕ) / 3 ^ (r : ℕ) % 3 = (q r ⟨j, by omega⟩ : ℕ)
    exact qCol_digit q _ r
  · change (qColCode q ⟨j + 1, by omega⟩ : ℕ) / 3 ^ (r : ℕ) % 3 = (q r ⟨j + 1, by omega⟩ : ℕ)
    exact qCol_digit q _ r
  · change (qColCode q ⟨j + 2, by omega⟩ : ℕ) / 3 ^ (r : ℕ) % 3 = (q r ⟨j + 2, by omega⟩ : ℕ)
    exact qCol_digit q _ r

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem block_entry (t : Triple) (j : Fin 5) (r c : Fin 3) :
    blk t 0 j r c = ((t r ⟨j + c, by omega⟩ : ℕ) : ℤ) := by
  simp only [blk, Matrix.of_apply, Nat.zero_add]
  unfold ent
  rw [dif_pos (by constructor <;> omega)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZjw (s : ℕ) (r c : Fin 3) :
    codeMat (row3 s 0) (row3 s 1) (row3 s 2) r c = (digit (row3 s c) r : ℤ) := by
  fin_cases c <;> rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZhe (s : ℕ) (r c : Fin 3) :
    codeMat (row3 s 1) (row3 s 2) (row3 s 3) r c =
      (digit (row3 s (c + 1 : ℕ)) r : ℤ) := by
  fin_cases c <;> rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem window_top_transpose (t : Triple) (d : Row) (j : Fin 5) :
    codeMat
      (row3 (pairCode t d / 81 ^ (4 - (j : ℕ)) % 531441) 0)
      (row3 (pairCode t d / 81 ^ (4 - (j : ℕ)) % 531441) 1)
      (row3 (pairCode t d / 81 ^ (4 - (j : ℕ)) % 531441) 2) =
        Matrix.transpose (blk t 0 j) := by
  ext r c
  rw [aZjw, Matrix.transpose_apply, block_entry]
  have h := aZ6i (pairEquiv (t, d)) j ⟨c, by omega⟩ r
  change digit (row3 (pairCode t d / 81 ^ (4 - (j : ℕ)) % 531441) c) r = _ at h
  rw [h]
  congr 1 <;> fin_cases c <;> rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem window_bottom_transpose (t : Triple) (d : Row) (j : Fin 5) :
    codeMat
      (row3 (pairCode t d / 81 ^ (4 - (j : ℕ)) % 531441) 1)
      (row3 (pairCode t d / 81 ^ (4 - (j : ℕ)) % 531441) 2)
      (row3 (pairCode t d / 81 ^ (4 - (j : ℕ)) % 531441) 3) =
        Matrix.transpose (blk (TripleWindow.shift t d) 0 j) := by
  ext r c
  rw [aZhe, Matrix.transpose_apply, block_entry]
  have h := aZ6i (pairEquiv (t, d)) j ⟨c + 1, by omega⟩ r
  change digit (row3 (pairCode t d / 81 ^ (4 - (j : ℕ)) % 531441) (c + 1 : ℕ)) r = _ at h
  rw [h]
  congr 1 <;> fin_cases c <;> rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem vok_block (t : Triple) (d : Row) (j : Fin 5) :
    vok (pairCode t d / 81 ^ (4 - (j : ℕ)) % 531441) ↔
      blk t 0 j * blk (TripleWindow.shift t d) 0 j =
        blk (TripleWindow.shift t d) 0 j * blk t 0 j := by
  unfold vok
  rw [qok_codes _ _ _ _ (row3_lt _ _) (row3_lt _ _)]
  rw [window_top_transpose, window_bottom_transpose]
  constructor
  · intro h
    have ht := congrArg Matrix.transpose h
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using ht.symm
  · intro h
    have ht := congrArg Matrix.transpose h
    simpa only [Matrix.transpose_mul] using ht.symm

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem top_threecols (a b c : ℕ) (ha : a < 81) (hb : b < 81) (hc : c < 81) :
    top 3 (6561 * a + 81 * b + c) = 729 * (a % 27) + 27 * (b % 27) + c % 27 := by
  simp only [top, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num only
  omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem bottom_threecols (a b c : ℕ) (ha : a < 81) (hb : b < 81) (hc : c < 81) :
    bottom 3 (6561 * a + 81 * b + c) = 729 * (a / 3) + 27 * (b / 3) + c / 3 := by
  simp only [bottom, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num only
  omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem top_window (t : Triple) (d : Row) (j : Fin 4) :
    top 3 (pairCode t d / 81 ^ (4 - (j : ℕ)) % 531441) =
      code t / 27 ^ (4 - (j : ℕ)) % 19683 := by
  rw [pairCode_eq, qCode_window _ ⟨j, by omega⟩, code_window]
  rw [top_threecols _ _ _ (qColCode _ _).isLt (qColCode _ _).isLt (qColCode _ _).isLt]
  simp only [qCol_pair_top]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem bottom_window (t : Triple) (d : Row) (j : Fin 4) :
    bottom 3 (pairCode t d / 81 ^ (4 - (j : ℕ)) % 531441) =
      code (TripleWindow.shift t d) / 27 ^ (4 - (j : ℕ)) % 19683 := by
  rw [pairCode_eq, qCode_window _ ⟨j, by omega⟩, code_window]
  rw [bottom_threecols _ _ _ (qColCode _ _).isLt (qColCode _ _).isLt (qColCode _ _).isLt]
  simp only [qCol_pair_bottom]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem top_next_column (t : Triple) (d : Row) (j : Fin 4) :
    (pairCode t d / 81 ^ (3 - (j : ℕ)) % 81) % 27 =
      code t / 27 ^ (3 - (j : ℕ)) % 27 := by
  have hq := qCode_column (pairEquiv (t, d)) ⟨j + 3, by omega⟩
  have ht := code_column t ⟨j + 3, by omega⟩
  have hp := qCol_pair_top t d ⟨j + 3, by omega⟩
  simpa only [← pairCode_eq, Fin.val_rev,
    show 7 - ((j : ℕ) + 3 + 1) = 3 - (j : ℕ) by omega] using
      (congrArg (fun x : ℕ => x % 27) hq).trans (hp.trans ht.symm)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem bottom_next_column (t : Triple) (d : Row) (j : Fin 4) :
    (pairCode t d / 81 ^ (3 - (j : ℕ)) % 81) / 3 =
      code (TripleWindow.shift t d) / 27 ^ (3 - (j : ℕ)) % 27 := by
  have hq := qCode_column (pairEquiv (t, d)) ⟨j + 3, by omega⟩
  have ht := code_column (TripleWindow.shift t d) ⟨j + 3, by omega⟩
  have hp := qCol_pair_bottom t d ⟨j + 3, by omega⟩
  simpa only [← pairCode_eq, Fin.val_rev,
    show 7 - ((j : ℕ) + 3 + 1) = 3 - (j : ℕ) by omega] using
      (congrArg (fun x : ℕ => x / 3) hq).trans (hp.trans ht.symm)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZ15l (t : Triple) (d : Row) (j : Fin 4) :
    step4 (pairCode t d / 81 ^ (4 - (j : ℕ)) % 531441)
      (pairCode t d / 81 ^ (3 - (j : ℕ)) % 81) ↔
    (blk t 0 ((j : ℕ) + 1) * blk (TripleWindow.shift t d) 0 ((j : ℕ) + 1) =
      blk (TripleWindow.shift t d) 0 ((j : ℕ) + 1) * blk t 0 ((j : ℕ) + 1)) ∧
    (blk t 0 j * blk t 0 ((j : ℕ) + 1) = blk t 0 ((j : ℕ) + 1) * blk t 0 j) ∧
    (blk (TripleWindow.shift t d) 0 j * blk (TripleWindow.shift t d) 0 ((j : ℕ) + 1) =
      blk (TripleWindow.shift t d) 0 ((j : ℕ) + 1) * blk (TripleWindow.shift t d) 0 j) := by
  have hs : (pairCode t d / 81 ^ (4 - (j : ℕ)) % 531441 % 6561) * 81 +
      pairCode t d / 81 ^ (3 - (j : ℕ)) % 81 =
        pairCode t d / 81 ^ (4 - ((j : ℕ) + 1)) % 531441 := by
    fin_cases j <;> norm_num only <;> omega
  simp only [step4, Bool.and_eq_true, hs, top_window, bottom_window,
    top_next_column, bottom_next_column]
  rw [vok_block t d ⟨j + 1, by omega⟩, qok_block, qok_block]
  tauto

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZjx (x : ℕ) (hx : x < 81 ^ 7) :
    ValidFourCode 4 x ↔
      vok (x / 81 ^ 4 % 531441) ∧ ∀ j : Fin 4,
        step4 (x / 81 ^ (4 - (j : ℕ)) % 531441) (x / 81 ^ (3 - (j : ℕ)) % 81) := by
  have hb : x / 43046721 < 531441 := by norm_num at hx; omega
  simp only [ValidFourCode, Nat.div_div_eq_div_mul, Fin.forall_fin_succ, Fin.val_zero,
    Fin.val_succ, Fin.forall_fin_zero, and_true]
  norm_num only
  simp only [hb, true_and, Nat.mod_eq_of_lt hb, and_assoc, Nat.div_one]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem validFour_pairCode (t : Triple) (d : Row) :
    ValidFourCode 4 (pairCode t d) ↔ hGood t ∧ nextOK t d := by
  rw [aZjx _ (pairCode_lt t d)]
  have hv := vok_block t d (0 : Fin 5)
  simp only [Fin.val_zero, Nat.sub_zero] at hv
  have hs := forall_congr' (fun j : Fin 4 => aZ15l t d j)
  rw [hv, hs]
  simp only [hGood, nextOK, vGood, Fin.forall_fin_succ, Fin.forall_fin_zero,
    Fin.val_zero, Fin.val_succ, and_true]
  norm_num only
  tauto

end AZ2

namespace AZ2

open AZ3


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem digit_lt (x r : ℕ) : digit x r < 3 := Nat.mod_lt _ (by decide)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZ12s (a b c d : ℕ)
    (ha : a < 3) (hb : b < 3) (hc : c < 3) (hd : d < 3) (i : Fin 4) :
    digit (a + 3 * b + 9 * c + 27 * d) i = ![a, b, c, d] i := by
  fin_cases i
  · change (a + 3 * b + 9 * c + 27 * d) / 1 % 3 = a
    omega
  · change (a + 3 * b + 9 * c + 27 * d) / 3 % 3 = b
    omega
  · change (a + 3 * b + 9 * c + 27 * d) / 9 % 3 = c
    omega
  · change (a + 3 * b + 9 * c + 27 * d) / 27 % 3 = d
    omega

def originalRow (q : ℕ) (r : Fin 4) : ℕ :=
  ![q / 19683, q / 729 % 27, q / 27 % 27, q % 27] r

def column4 (q j : ℕ) : ℕ :=
  digit (originalRow q 0) j + 3 * digit (originalRow q 1) j +
    9 * digit (originalRow q 2) j + 27 * digit (originalRow q 3) j

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem originalRow_lt (q : ℕ) (hq : q < 531441) (r : Fin 4) :
    originalRow q r < 27 := by
  fin_cases r
  · change q / 19683 < 27
    omega
  · exact Nat.mod_lt _ (by decide)
  · exact Nat.mod_lt _ (by decide)
  · exact Nat.mod_lt _ (by decide)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZ7p (q j : ℕ) : column4 q j < 81 := by
  have h0 := digit_lt (originalRow q 0) j
  have h1 := digit_lt (originalRow q 1) j
  have h2 := digit_lt (originalRow q 2) j
  have h3 := digit_lt (originalRow q 3) j
  unfold column4
  omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZ7q (q j : ℕ) (r : Fin 4) :
    digit (column4 q j) r = digit (originalRow q r) j := by
  unfold column4
  rw [aZ12s _ _ _ _ (digit_lt _ _) (digit_lt _ _) (digit_lt _ _) (digit_lt _ _) r]
  fin_cases r <;> rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem transposeCode_eq (q : ℕ) :
    transposeCode q = 6561 * column4 q 0 + 81 * column4 q 1 + column4 q 2 := rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem transposeCode_lt (q : ℕ) : transposeCode q < 531441 := by
  rw [transposeCode_eq]
  have h0 := aZ7p q 0
  have h1 := aZ7p q 1
  have h2 := aZ7p q 2
  omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem transposeBack_lt (s : ℕ) : transposeBack s < 531441 := by
  have h0 := row3_lt s 0
  have h1 := row3_lt s 1
  have h2 := row3_lt s 2
  have h3 := row3_lt s 3
  unfold transposeBack
  omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unpack3 (x : ℕ) (hx : x < 27) : digit x 0 + 3 * digit x 1 + 9 * digit x 2 = x := by
  unfold digit
  norm_num only
  omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZ1o (q : ℕ) (hq : q < 531441) (r : Fin 4) :
    row3 (transposeCode q) r = originalRow q r := by
  rw [transposeCode_eq, aZeu _ _ _ _ (aZ7p q 1) (aZ7p q 2)]
  rw [aZ7q, aZ7q, aZ7q]
  exact unpack3 _ (originalRow_lt q hq r)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem transposeBack_transposeCode (q : ℕ) (hq : q < 531441) :
    transposeBack (transposeCode q) = q := by
  unfold transposeBack
  have h0 := aZ1o q hq (0 : Fin 4)
  have h1 := aZ1o q hq (1 : Fin 4)
  have h2 := aZ1o q hq (2 : Fin 4)
  have h3 := aZ1o q hq (3 : Fin 4)
  change row3 (transposeCode q) 0 = q / 19683 at h0
  change row3 (transposeCode q) 1 = q / 729 % 27 at h1
  change row3 (transposeCode q) 2 = q / 27 % 27 at h2
  change row3 (transposeCode q) 3 = q % 27 at h3
  rw [h0, h1, h2, h3]
  omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem transposeCode_transposeBack (s : ℕ) (hs : s < 531441) :
    transposeCode (transposeBack s) = s := by
  let f : Fin 531441 → Fin 531441 := fun q => ⟨transposeCode q, transposeCode_lt q⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Fin.ext
    have h := congrArg (fun z : Fin 531441 => transposeBack z.val) hab
    change transposeBack (transposeCode a.val) = transposeBack (transposeCode b.val) at h
    rwa [transposeBack_transposeCode _ a.isLt, transposeBack_transposeCode _ b.isLt] at h
  obtain ⟨q, hq⟩ := Finite.surjective_of_injective hf ⟨s, hs⟩
  have he : transposeCode q.val = s := congrArg Fin.val hq
  rw [← he, transposeBack_transposeCode _ q.isLt]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem transposeBack_div_mod (s : ℕ) :
    transposeBack s / 27 = 729 * row3 s 0 + 27 * row3 s 1 + row3 s 2 ∧
      transposeBack s % 27 = row3 s 3 := by
  have h3 := row3_lt s 3
  unfold transposeBack
  constructor <;> omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem vok_transposeBack (s : ℕ) :
    vok s ↔ qok (transposeBack s / 27) (transposeBack s % 27) := by
  rw [(transposeBack_div_mod s).1, (transposeBack_div_mod s).2]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem valid_one_transposeBack (s : ℕ) :
    ValidCode 1 (transposeBack s) ↔ vok s := by
  have hb : transposeBack s / 27 < 19683 := by
    have h := transposeBack_lt s
    omega
  simp only [ValidCode, hb, true_and, Nat.mod_eq_of_lt hb]
  exact (vok_transposeBack s).symm

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem validFour_zero_iff (s : ℕ) :
    ValidFourCode 0 s ↔ ∃ q : ℕ, ValidCode 1 q ∧ transposeCode q = s := by
  constructor
  · rintro ⟨hs, hv⟩
    exact ⟨transposeBack s, (valid_one_transposeBack s).mpr hv,
      transposeCode_transposeBack s hs⟩
  · rintro ⟨q, hq, rfl⟩
    refine ⟨transposeCode_lt q, ?_⟩
    have hbound : q < 531441 := by
      have hb : q / 27 < 19683 := hq.1
      omega
    apply (valid_one_transposeBack (transposeCode q)).mp
    rwa [transposeBack_transposeCode q hbound]

end AZ2

namespace AZ1

inductive Tree (α : Type) where
  | nil : Tree α
  | node : Tree α → ℕ → α → Tree α → Tree α
  deriving Inhabited

def find {α : Type} : Tree α → ℕ → Option α
  | .nil, _ => none
  | .node l k v r, x =>
    if x < k then find l x else if x = k then some v else find r x

def entries {α : Type} : Tree α → List (ℕ × α)
  | .nil => []
  | .node l k v r => entries l ++ (k, v) :: entries r

def all {α : Type} (p : ℕ → α → Bool) : Tree α → Bool
  | .nil => true
  | .node l k v r => all p l && p k v && all p r

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem all_node {α : Type} (p : ℕ → α → Bool) (l : Tree α) (k : ℕ) (v : α) (r : Tree α)
    (hl : all p l = true) (hv : p k v = true) (hr : all p r = true) :
    all p (.node l k v r) = true := by
  simp only [all, Bool.and_eq_true]
  exact ⟨⟨hl, hv⟩, hr⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem find_mem {α : Type} (t : Tree α) (x : ℕ) (v : α)
    (h : find t x = some v) : (x, v) ∈ entries t := by
  induction t with
  | nil => simp [find] at h
  | node l k w r ihl ihr =>
    simp only [find] at h
    split_ifs at h with hlt heq
    · exact List.mem_append_left _ (ihl h)
    · have hv : w = v := Option.some.inj h
      subst x
      subst v
      simp [entries]
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (ihr h))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem all_find {α : Type} (p : ℕ → α → Bool) (t : Tree α) (x : ℕ) (v : α)
    (hall : all p t = true) (h : find t x = some v) : p x v = true := by
  induction t with
  | nil => simp [find] at h
  | node l k w r ihl ihr =>
    have hh : (all p l = true ∧ p k w = true) ∧ all p r = true := by
      simpa only [all, Bool.and_eq_true] using hall
    simp only [find] at h
    split_ifs at h with hlt heq
    · exact ihl hh.1.1 h
    · subst x
      cases Option.some.inj h
      exact hh.1.2
    · exact ihr hh.2 h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem all_getD {α : Type} (p : ℕ → α → Bool) (t : Tree α) (x : ℕ) (v₀ : α)
    (hall : all p t = true) (h₀ : p x v₀ = true) :
    p x ((find t x).getD v₀) = true := by
  cases h : find t x with
  | none => simpa [h] using h₀
  | some v => simpa [h] using all_find p t x v hall h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem find_iff_mem {α : Type} (t : Tree α)
    (hits : ∀ kv ∈ entries t, find t kv.1 = some kv.2) (x : ℕ) (v : α) :
    find t x = some v ↔ (x, v) ∈ entries t :=
  ⟨find_mem t x v, fun h => hits (x, v) h⟩

end AZ1

namespace AZ1n

open AZ1 AZ4



def aZ12g : AZ1.Tree (ℕ × List ℕ) := (.node (.node (.node (.node (.node .nil 0 (20, [0, 27, 54, 94143178827, 94143178854, 94143178881, 188286357654, 188286357681, 188286357708, 7625597484987, 7625597485014, 7625597485041, 7719740663814, 7719740663841, 7719740663868, 7720917453549, 7813883842641, 7813883842668, 7813883842695, 15251194969974, 15251194970001, 15251194970028, 15345338148801, 15345338148828, 15345338148855, 15439481327628, 15439481327655, 15439481327682, 15441834907098]) .nil) 1 (14, [1, 94143178828, 188286357655, 7625597484988, 7719740663815, 7813883842642, 15251194969975, 15345338148802, 15439481327629]) .nil) 2 (14, [2, 94143178829, 188286357656, 7625597484989, 7719740663816, 7813883842643, 15251194969976, 15345338148803, 15439481327630]) (.node .nil 3 (12, [3, 94143178830, 188286357657, 7625597484990, 7719740663817, 7813883842644, 15251194969977, 15345338148804, 15439481327631]) .nil)) 4 (12, [4, 94143178831, 188286357658, 7625597484991, 7719740663818, 7813883842645, 15251194969978, 15345338148805, 15439481327632]) (.node (.node (.node .nil 5 (12, [5, 94143178832, 188286357659, 7625597484992, 7719740663819, 7813883842646, 15251194969979, 15345338148806, 15439481327633]) .nil) 6 (12, [6, 94143178833, 188286357660, 7625597484993, 7719740663820, 7813883842647, 15251194969980, 15345338148807, 15439481327634]) .nil) 7 (12, [7, 94143178834, 188286357661, 7625597484994, 7719740663821, 7813883842648, 15251194969981, 15345338148808, 15439481327635]) (.node .nil 8 (12, [8, 94143178835, 188286357662, 7625597484995, 7719740663822, 7813883842649, 15251194969982, 15345338148809, 15439481327636]) .nil))) 13 (11, [40, 94143178867, 188286357694, 7625597485027, 7719740663854, 7813883842681, 15251194970014, 15345338148841, 15439481327668]) (.node (.node (.node (.node .nil 26 (11, [80, 94143178907, 188286357734, 7625597485067, 7719740663894, 7813883842721, 15251194970054, 15345338148881, 15439481327708]) .nil) 27 (19, [81, 108, 135, 94143178908, 94143178935, 94143178962, 188286357735, 188286357762, 188286357789, 7625597485068, 7625597485095, 7625597485122, 7719740663895, 7719740663922, 7719740663949, 7813883842722, 7813883842749, 7813883842776, 15251194970055, 15251194970082, 15251194970109, 15345338148882, 15345338148909, 15345338148936, 15439481327709, 15439481327736, 15439481327763]) .nil) 28 (14, [82, 94143178909, 188286357736, 7625597485069, 7719740663896, 7813883842723, 15251194970056, 15345338148883, 15439481327710]) (.node .nil 29 (14, [83, 94143178910, 188286357737, 7625597485070, 7719740663897, 7813883842724, 15251194970057, 15345338148884, 15439481327711]) .nil)) 30 (12, [84, 94143178911, 188286357738, 7625597485071, 7719740663898, 7813883842725, 15251194970058, 15345338148885, 15439481327712]) (.node (.node .nil 31 (12, [85, 94143178912, 188286357739, 7625597485072, 7719740663899, 7813883842726, 15251194970059, 15345338148886, 15439481327713]) .nil) 32 (12, [86, 94143178913, 188286357740, 7625597485073, 7719740663900, 7813883842727, 15251194970060, 15345338148887, 15439481327714]) (.node .nil 33 (12, [87, 94143178914, 188286357741, 7625597485074, 7719740663901, 7813883842728, 15251194970061, 15345338148888, 15439481327715]) .nil))))

def aZ12h : AZ1.Tree (ℕ × List ℕ) := (.node (.node (.node (.node (.node .nil 35 (12, [89, 94143178916, 188286357743, 7625597485076, 7719740663903, 7813883842730, 15251194970063, 15345338148890, 15439481327717]) .nil) 54 (19, [162, 189, 216, 94143178989, 94143179016, 94143179043, 188286357816, 188286357843, 188286357870, 7625597485149, 7625597485176, 7625597485203, 7719740663976, 7719740664003, 7719740664030, 7813883842803, 7813883842830, 7813883842857, 15251194970136, 15251194970163, 15251194970190, 15345338148963, 15345338148990, 15345338149017, 15439481327790, 15439481327817, 15439481327844]) .nil) 55 (14, [163, 94143178990, 188286357817, 7625597485150, 7719740663977, 7813883842804, 15251194970137, 15345338148964, 15439481327791]) (.node .nil 56 (14, [164, 94143178991, 188286357818, 7625597485151, 7719740663978, 7813883842805, 15251194970138, 15345338148965, 15439481327792]) .nil)) 57 (12, [165, 94143178992, 188286357819, 7625597485152, 7719740663979, 7813883842806, 15251194970139, 15345338148966, 15439481327793]) (.node (.node .nil 58 (12, [166, 94143178993, 188286357820, 7625597485153, 7719740663980, 7813883842807, 15251194970140, 15345338148967, 15439481327794]) .nil) 59 (12, [167, 94143178994, 188286357821, 7625597485154, 7719740663981, 7813883842808, 15251194970141, 15345338148968, 15439481327795]) (.node .nil 60 (12, [168, 94143178995, 188286357822, 7625597485155, 7719740663982, 7813883842809, 15251194970142, 15345338148969, 15439481327796]) .nil))) 61 (12, [169, 94143178996, 188286357823, 7625597485156, 7719740663983, 7813883842810, 15251194970143, 15345338148970, 15439481327797]) (.node (.node (.node (.node .nil 62 (12, [170, 94143178997, 188286357824, 7625597485157, 7719740663984, 7813883842811, 15251194970144, 15345338148971, 15439481327798]) .nil) 819 (10, [6813, 94143185640, 188286364467, 7625597491800, 7719740670627, 7813883849454, 15251194976787, 15345338155614, 15439481334441]) .nil) 820 (10, [6814, 94143185641, 188286364468, 7625597491801, 7719740670628, 7813883849455, 15251194976788, 15345338155615, 15439481334442]) (.node .nil 821 (10, [6815, 94143185642, 188286364469, 7625597491802, 7719740670629, 7813883849456, 15251194976789, 15345338155616, 15439481334443]) .nil)) 849 (10, [6897, 94143185724, 188286364551, 7625597491884, 7719740670711, 7813883849538, 15251194976871, 15345338155698, 15439481334525]) (.node (.node .nil 850 (10, [6898, 94143185725, 188286364552, 7625597491885, 7719740670712, 7813883849539, 15251194976872, 15345338155699, 15439481334526]) .nil) 851 (10, [6899, 94143185726, 188286364553, 7625597491886, 7719740670713, 7813883849540, 15251194976873, 15345338155700, 15439481334527]) (.node .nil 879 (10, [6981, 94143185808, 188286364635, 7625597491968, 7719740670795, 7813883849622, 15251194976955, 15345338155782, 15439481334609]) .nil))))

def aZ12i : AZ1.Tree (ℕ × List ℕ) := (.node (.node (.node (.node (.node .nil 881 (10, [6983, 94143185810, 188286364637, 7625597491970, 7719740670797, 7813883849624, 15251194976957, 15345338155784, 15439481334611]) .nil) 1638 (10, [13626, 94143192453, 188286371280, 7625597498613, 7719740677440, 7813883856267, 15251194983600, 15345338162427, 15439481341254]) .nil) 1639 (10, [13627, 94143192454, 188286371281, 7625597498614, 7719740677441, 7813883856268, 15251194983601, 15345338162428, 15439481341255]) (.node .nil 1640 (10, [13628, 94143192455, 188286371282, 7625597498615, 7719740677442, 7813883856269, 15251194983602, 15345338162429, 15439481341256]) .nil)) 1668 (10, [13710, 94143192537, 188286371364, 7625597498697, 7719740677524, 7813883856351, 15251194983684, 15345338162511, 15439481341338]) (.node (.node (.node .nil 1669 (10, [13711, 94143192538, 188286371365, 7625597498698, 7719740677525, 7813883856352, 15251194983685, 15345338162512, 15439481341339]) .nil) 1670 (10, [13712, 94143192539, 188286371366, 7625597498699, 7719740677526, 7813883856353, 15251194983686, 15345338162513, 15439481341340]) .nil) 1698 (10, [13794, 94143192621, 188286371448, 7625597498781, 7719740677608, 7813883856435, 15251194983768, 15345338162595, 15439481341422]) (.node .nil 1699 (10, [13795, 94143192622, 188286371449, 7625597498782, 7719740677609, 7813883856436, 15251194983769, 15345338162596, 15439481341423]) .nil))) 1700 (10, [13796, 94143192623, 188286371450, 7625597498783, 7719740677610, 7813883856437, 15251194983770, 15345338162597, 15439481341424]) (.node (.node (.node (.node .nil 22113 (22, [551880, 7625598036867, 15251195521854]) .nil) 22114 (22, [551881, 7625598036868, 15251195521855]) .nil) 22115 (22, [551882, 7625598036869, 15251195521856]) (.node .nil 44226 (22, [1103760, 7625598588747, 15251196073734]) .nil)) 44227 (22, [1103761, 7625598588748, 15251196073735]) (.node (.node .nil 44228 (22, [1103762, 7625598588749, 15251196073736]) .nil) 597051 (25, [44702280]) (.node .nil 597081 (25, [44702364]) .nil))))

def aZ12j : AZ1.Tree (ℕ × List ℕ) := (.node (.node (.node (.node (.node .nil 1194102 (25, [89404560]) .nil) 1194132 (25, [89404644]) .nil) 1194162 (25, [89404728]) (.node .nil 16120377 (27, [3620884680]) .nil)) 16121196 (27, [3620891493]) (.node (.node .nil 16122015 (27, [3620898306]) .nil) 32240754 (27, [7241769360]) (.node .nil 32241573 (27, [7241776173]) .nil))) 32242392 (27, [7241782986]) (.node (.node (.node (.node .nil 387420489 (15, [282429536481, 282429536508, 282429536535, 376572715308, 376572715335, 376572715362, 470715894135, 470715894162, 470715894189]) .nil) 387420490 (5, [282429536482, 376572715309, 470715894136]) .nil) 387420491 (5, [282429536483, 376572715310, 470715894137]) (.node .nil 387420492 (4, [282429536484, 376572715311, 470715894138]) .nil)) 387420493 (4, [282429536485, 376572715312, 470715894139]) (.node (.node .nil 387420494 (4, [282429536486, 376572715313, 470715894140]) .nil) 387420495 (4, [282429536487, 376572715314, 470715894141]) (.node .nil 387420496 (4, [282429536488, 376572715315, 470715894142]) .nil))))

def aZ12k : AZ1.Tree (ℕ × List ℕ) := (.node (.node (.node (.node (.node .nil 387420502 (2, [282429536521, 376572715348, 470715894175]) .nil) 387420515 (2, [282429536561, 376572715388, 470715894215]) .nil) 387420516 (15, [282429536562, 282429536589, 282429536616, 376572715389, 376572715416, 376572715443, 470715894216, 470715894243, 470715894270]) (.node .nil 387420517 (5, [282429536563, 376572715390, 470715894217]) .nil)) 387420518 (5, [282429536564, 376572715391, 470715894218]) (.node (.node (.node .nil 387420519 (4, [282429536565, 376572715392, 470715894219]) .nil) 387420520 (4, [282429536566, 376572715393, 470715894220]) .nil) 387420521 (4, [282429536567, 376572715394, 470715894221]) (.node .nil 387420522 (4, [282429536568, 376572715395, 470715894222]) .nil))) 387420523 (4, [282429536569, 376572715396, 470715894223]) (.node (.node (.node (.node .nil 387420524 (4, [282429536570, 376572715397, 470715894224]) .nil) 387420543 (15, [282429536643, 282429536670, 282429536697, 376572715470, 376572715497, 376572715524, 470715894297, 470715894324, 470715894351]) .nil) 387420544 (5, [282429536644, 376572715471, 470715894298]) (.node .nil 387420545 (5, [282429536645, 376572715472, 470715894299]) .nil)) 387420546 (4, [282429536646, 376572715473, 470715894300]) (.node (.node .nil 387420547 (4, [282429536647, 376572715474, 470715894301]) .nil) 387420548 (4, [282429536648, 376572715475, 470715894302]) (.node .nil 387420549 (4, [282429536649, 376572715476, 470715894303]) .nil))))

def aZ12l : AZ1.Tree (ℕ × List ℕ) := (.node (.node (.node (.node (.node .nil 387420551 (4, [282429536651, 376572715478, 470715894305]) .nil) 387421308 (3, [282429543294, 376572722121, 470715900948]) .nil) 387421309 (3, [282429543295, 376572722122, 470715900949]) (.node .nil 387421310 (3, [282429543296, 376572722123, 470715900950]) .nil)) 387421338 (3, [282429543378, 376572722205, 470715901032]) (.node (.node .nil 387421339 (3, [282429543379, 376572722206, 470715901033]) .nil) 387421340 (3, [282429543380, 376572722207, 470715901034]) (.node .nil 387421368 (3, [282429543462, 376572722289, 470715901116]) .nil))) 387421369 (3, [282429543463, 376572722290, 470715901117]) (.node (.node (.node (.node .nil 387421370 (3, [282429543464, 376572722291, 470715901118]) .nil) 387422127 (3, [282429550107, 376572728934, 470715907761]) .nil) 387422128 (3, [282429550108, 376572728935, 470715907762]) (.node .nil 387422129 (3, [282429550109, 376572728936, 470715907763]) .nil)) 387422157 (3, [282429550191, 376572729018, 470715907845]) (.node (.node .nil 387422158 (3, [282429550192, 376572729019, 470715907846]) .nil) 387422159 (3, [282429550193, 376572729020, 470715907847]) (.node .nil 387422187 (3, [282429550275, 376572729102, 470715907929]) .nil))))

def aZ12m : AZ1.Tree (ℕ × List ℕ) := (.node (.node (.node (.node (.node .nil 387422189 (3, [282429550277, 376572729104, 470715907931]) .nil) 402321277 (23, [285959905687]) .nil) 435250179 (28, [293291659080, 7918889144067, 15544486629054]) (.node .nil 435250180 (28, [293291659081, 7918889144068, 15544486629055]) .nil)) 435250181 (28, [293291659082, 7918889144069, 15544486629056]) (.node (.node .nil 435272292 (28, [293292210960, 7918889695947, 15544487180934]) .nil) 435272293 (28, [293292210961, 7918889695948, 15544487180935]) (.node .nil 435272294 (28, [293292210962, 7918889695949, 15544487180936]) .nil))) 435294405 (28, [293292762840, 7918890247827, 15544487732814]) (.node (.node (.node (.node .nil 435294406 (28, [293292762841, 7918890247828, 15544487732815]) .nil) 435294407 (28, [293292762842, 7918890247829, 15544487732816]) .nil) 774840978 (15, [564859072962, 564859072989, 564859073016, 659002251789, 659002251816, 659002251843, 753145430616, 753145430643, 753145430670]) (.node .nil 774840979 (5, [564859072963, 659002251790, 753145430617]) .nil)) 774840980 (5, [564859072964, 659002251791, 753145430618]) (.node (.node .nil 774840981 (4, [564859072965, 659002251792, 753145430619]) .nil) 774840982 (4, [564859072966, 659002251793, 753145430620]) (.node .nil 774840983 (4, [564859072967, 659002251794, 753145430621]) .nil))))

def aZ12n : AZ1.Tree (ℕ × List ℕ) := (.node (.node (.node (.node (.node .nil 774840985 (4, [564859072969, 659002251796, 753145430623]) .nil) 774840986 (4, [564859072970, 659002251797, 753145430624]) .nil) 774840991 (2, [564859073002, 659002251829, 753145430656]) (.node .nil 774841004 (2, [564859073042, 659002251869, 753145430696]) .nil)) 774841005 (15, [564859073043, 564859073070, 564859073097, 659002251870, 659002251897, 659002251924, 753145430697, 753145430724, 753145430751]) (.node (.node .nil 774841006 (5, [564859073044, 659002251871, 753145430698]) .nil) 774841007 (5, [564859073045, 659002251872, 753145430699]) (.node .nil 774841008 (4, [564859073046, 659002251873, 753145430700]) .nil))) 774841009 (4, [564859073047, 659002251874, 753145430701]) (.node (.node (.node (.node .nil 774841010 (4, [564859073048, 659002251875, 753145430702]) .nil) 774841011 (4, [564859073049, 659002251876, 753145430703]) .nil) 774841012 (4, [564859073050, 659002251877, 753145430704]) (.node .nil 774841013 (4, [564859073051, 659002251878, 753145430705]) .nil)) 774841032 (15, [564859073124, 564859073151, 564859073178, 659002251951, 659002251978, 659002252005, 753145430778, 753145430805, 753145430832]) (.node (.node .nil 774841033 (5, [564859073125, 659002251952, 753145430779]) .nil) 774841034 (5, [564859073126, 659002251953, 753145430780]) (.node .nil 774841035 (4, [564859073127, 659002251954, 753145430781]) .nil))))

def aZ12o : AZ1.Tree (ℕ × List ℕ) := (.node (.node (.node (.node (.node .nil 774841037 (4, [564859073129, 659002251956, 753145430783]) .nil) 774841038 (4, [564859073130, 659002251957, 753145430784]) .nil) 774841039 (4, [564859073131, 659002251958, 753145430785]) (.node .nil 774841040 (4, [564859073132, 659002251959, 753145430786]) .nil)) 774841797 (3, [564859079775, 659002258602, 753145437429]) (.node (.node (.node .nil 774841798 (3, [564859079776, 659002258603, 753145437430]) .nil) 774841799 (3, [564859079777, 659002258604, 753145437431]) .nil) 774841827 (3, [564859079859, 659002258686, 753145437513]) (.node .nil 774841828 (3, [564859079860, 659002258687, 753145437514]) .nil))) 774841829 (3, [564859079861, 659002258688, 753145437515]) (.node (.node (.node (.node .nil 774841857 (3, [564859079943, 659002258770, 753145437597]) .nil) 774841858 (3, [564859079944, 659002258771, 753145437598]) .nil) 774841859 (3, [564859079945, 659002258772, 753145437599]) (.node .nil 774842616 (3, [564859086588, 659002265415, 753145444242]) .nil)) 774842617 (3, [564859086589, 659002265416, 753145444243]) (.node (.node .nil 774842618 (3, [564859086590, 659002265417, 753145444244]) .nil) 774842646 (3, [564859086672, 659002265499, 753145444326]) (.node .nil 774842647 (3, [564859086673, 659002265500, 753145444327]) .nil))))

def aZ12p : AZ1.Tree (ℕ × List ℕ) := (.node (.node (.node (.node (.node .nil 774842676 (3, [564859086756, 659002265583, 753145444410]) .nil) 774842677 (3, [564859086757, 659002265584, 753145444411]) .nil) 774842678 (3, [564859086758, 659002265585, 753145444412]) (.node .nil 804642554 (23, [571919811374]) .nil)) 870500358 (28, [586583318160, 8212180803147, 15837778288134]) (.node (.node .nil 870500359 (28, [586583318161, 8212180803148, 15837778288135]) .nil) 870500360 (28, [586583318162, 8212180803149, 15837778288136]) (.node .nil 870522471 (28, [586583870040, 8212181355027, 15837778840014]) .nil))) 870522472 (28, [586583870041, 8212181355028, 15837778840015]) (.node (.node (.node (.node .nil 870522473 (28, [586583870042, 8212181355029, 15837778840016]) .nil) 870544584 (28, [586584421920, 8212181906907, 15837779391894]) .nil) 870544585 (28, [586584421921, 8212181906908, 15837779391895]) (.node .nil 870544586 (28, [586584421922, 8212181906909, 15837779391896]) .nil)) 1291401630 (16, [879831930519, 879831930546, 879831930573, 8505429415506, 8505429415533, 8505429415560, 16131026900493, 16131026900520, 16131026900547]) (.node (.node .nil 1291401631 (6, [879831930520, 8505429415507, 16131026900494]) .nil) 1291401632 (6, [879831930521, 8505429415508, 16131026900495]) (.node .nil 1291401633 (6, [879831930522, 8505429415509, 16131026900496]) .nil))))

def aZjz : AZ1.Tree (ℕ × List ℕ) := (.node (.node (.node (.node (.node .nil 1291401635 (6, [879831930524, 8505429415511, 16131026900498]) .nil) 1291401636 (6, [879831930525, 8505429415512, 16131026900499]) .nil) 1291401637 (6, [879831930526, 8505429415513, 16131026900500]) (.node .nil 1291401638 (6, [879831930527, 8505429415514, 16131026900501]) .nil)) 1291401643 (7, [879831930559, 8505429415546, 16131026900533]) (.node (.node .nil 1291401656 (7, [879831930599, 8505429415586, 16131026900573]) .nil) 1291401657 (16, [879831930600, 879831930627, 879831930654, 8505429415587, 8505429415614, 8505429415641, 16131026900574, 16131026900601, 16131026900628]) (.node .nil 1291401658 (6, [879831930601, 8505429415588, 16131026900575]) .nil))) 1291401659 (6, [879831930602, 8505429415589, 16131026900576]) (.node (.node (.node (.node .nil 1291401660 (6, [879831930603, 8505429415590, 16131026900577]) .nil) 1291401661 (6, [879831930604, 8505429415591, 16131026900578]) .nil) 1291401662 (6, [879831930605, 8505429415592, 16131026900579]) (.node .nil 1291401663 (6, [879831930606, 8505429415593, 16131026900580]) .nil)) 1291401664 (6, [879831930607, 8505429415594, 16131026900581]) (.node (.node .nil 1291401665 (6, [879831930608, 8505429415595, 16131026900582]) .nil) 1291401684 (16, [879831930681, 879831930708, 879831930735, 8505429415668, 8505429415695, 8505429415722, 16131026900655, 16131026900682, 16131026900709]) (.node .nil 1291401685 (6, [879831930682, 8505429415669, 16131026900656]) .nil))))

def aZk1 : AZ1.Tree (ℕ × List ℕ) := (.node (.node (.node (.node (.node .nil 1291401687 (6, [879831930684, 8505429415671, 16131026900658]) .nil) 1291401688 (6, [879831930685, 8505429415672, 16131026900659]) .nil) 1291401689 (6, [879831930686, 8505429415673, 16131026900660]) (.node .nil 1291401690 (6, [879831930687, 8505429415674, 16131026900661]) .nil)) 1291401691 (6, [879831930688, 8505429415675, 16131026900662]) (.node (.node .nil 1291401692 (6, [879831930689, 8505429415676, 16131026900663]) .nil) 1291998681 (29, [879876632799]) (.node .nil 1291998711 (29, [879876632883]) .nil))) 1291998741 (29, [879876632967]) (.node (.node (.node (.node .nil 1292595732 (29, [879921335079]) .nil) 1292595762 (29, [879921335163]) .nil) 1292595792 (29, [879921335247]) (.node .nil 1727271004 (31, [8798766328831]) .nil)) 2162543297 (31, [16717656024779]) (.node (.node .nil 2582803260 (16, [1759663861038, 1759663861065, 1759663861092, 9385261346025, 9385261346052, 9385261346079, 17010858831012, 17010858831039, 17010858831066]) .nil) 2582803261 (6, [1759663861039, 9385261346026, 17010858831013]) (.node .nil 2582803262 (6, [1759663861040, 9385261346027, 17010858831014]) .nil))))

def aZk3 : AZ1.Tree (ℕ × List ℕ) := (.node (.node (.node (.node (.node .nil 2582803264 (6, [1759663861042, 9385261346029, 17010858831016]) .nil) 2582803265 (6, [1759663861043, 9385261346030, 17010858831017]) .nil) 2582803266 (6, [1759663861044, 9385261346031, 17010858831018]) (.node .nil 2582803267 (6, [1759663861045, 9385261346032, 17010858831019]) .nil)) 2582803268 (6, [1759663861046, 9385261346033, 17010858831020]) (.node (.node (.node .nil 2582803273 (7, [1759663861078, 9385261346065, 17010858831052]) .nil) 2582803286 (7, [1759663861118, 9385261346105, 17010858831092]) .nil) 2582803287 (16, [1759663861119, 1759663861146, 1759663861173, 9385261346106, 9385261346133, 9385261346160, 17010858831093, 17010858831120, 17010858831147]) (.node .nil 2582803288 (6, [1759663861120, 9385261346107, 17010858831094]) .nil))) 2582803289 (6, [1759663861121, 9385261346108, 17010858831095]) (.node (.node (.node (.node .nil 2582803290 (6, [1759663861122, 9385261346109, 17010858831096]) .nil) 2582803291 (6, [1759663861123, 9385261346110, 17010858831097]) .nil) 2582803292 (6, [1759663861124, 9385261346111, 17010858831098]) (.node .nil 2582803293 (6, [1759663861125, 9385261346112, 17010858831099]) .nil)) 2582803294 (6, [1759663861126, 9385261346113, 17010858831100]) (.node (.node .nil 2582803295 (6, [1759663861127, 9385261346114, 17010858831101]) .nil) 2582803314 (16, [1759663861200, 1759663861227, 1759663861254, 9385261346187, 9385261346214, 9385261346241, 17010858831174, 17010858831201, 17010858831228]) (.node .nil 2582803315 (6, [1759663861201, 9385261346188, 17010858831175]) .nil))))

def aZk5 : AZ1.Tree (ℕ × List ℕ) := (.node (.node (.node (.node (.node .nil 2582803317 (6, [1759663861203, 9385261346190, 17010858831177]) .nil) 2582803318 (6, [1759663861204, 9385261346191, 17010858831178]) .nil) 2582803319 (6, [1759663861205, 9385261346192, 17010858831179]) (.node .nil 2582803320 (6, [1759663861206, 9385261346193, 17010858831180]) .nil)) 2582803321 (6, [1759663861207, 9385261346194, 17010858831181]) (.node (.node .nil 2582803322 (6, [1759663861208, 9385261346195, 17010858831182]) .nil) 2583400311 (29, [1759708563318]) (.node .nil 2583400341 (29, [1759708563402]) .nil))) 2583400371 (29, [1759708563486]) (.node (.node (.node (.node .nil 2583997362 (29, [1759753265598]) .nil) 2583997392 (29, [1759753265682]) .nil) 2583997422 (29, [1759753265766]) (.node .nil 3019269715 (31, [9678642961714]) .nil)) 3454542008 (31, [17597532657662]) (.node (.node .nil 3486784401 (18, [2541865828329, 2541865828356, 2541865828383, 2636009007156, 2636009007183, 2636009007210, 2730152185983, 2730152186010, 2730152186037, 10167463313316, 10167463313343, 10167463313370, 10261606492143, 10261606492170, 10261606492197, 10355749670970, 10355749670997, 10355749671024, 17793060798303, 17793060798330, 17793060798357, 17887203977130, 17887203977157, 17887203977184, 17981347155957, 17981347155984, 17981347156011]) .nil) 3486784402 (13, [2541865828330, 2636009007157, 2730152185984, 10167463313317, 10261606492144, 10355749670971, 17793060798304, 17887203977131, 17981347155958]) (.node .nil 3486784403 (13, [2541865828331, 2636009007158, 2730152185985, 10167463313318, 10261606492145, 10355749670972, 17793060798305, 17887203977132, 17981347155959]) .nil))))

def aZk7 : AZ1.Tree (ℕ × List ℕ) := (.node (.node (.node (.node (.node .nil 3486784405 (8, [2541865828333, 2636009007160, 2730152185987, 10167463313320, 10261606492147, 10355749670974, 17793060798307, 17887203977134, 17981347155961]) .nil) 3486784406 (8, [2541865828334, 2636009007161, 2730152185988, 10167463313321, 10261606492148, 10355749670975, 17793060798308, 17887203977135, 17981347155962]) .nil) 3486784407 (8, [2541865828335, 2636009007162, 2730152185989, 10167463313322, 10261606492149, 10355749670976, 17793060798309, 17887203977136, 17981347155963]) (.node .nil 3486784408 (8, [2541865828336, 2636009007163, 2730152185990, 10167463313323, 10261606492150, 10355749670977, 17793060798310, 17887203977137, 17981347155964]) .nil)) 3486784409 (8, [2541865828337, 2636009007164, 2730152185991, 10167463313324, 10261606492151, 10355749670978, 17793060798311, 17887203977138, 17981347155965]) (.node (.node .nil 3486784414 (9, [2541865828369, 2636009007196, 2730152186023, 10167463313356, 10261606492183, 10355749671010, 17793060798343, 17887203977170, 17981347155997]) .nil) 3486784427 (9, [2541865828409, 2636009007236, 2730152186063, 10167463313396, 10261606492223, 10355749671050, 17793060798383, 17887203977210, 17981347156037]) (.node .nil 3486784428 (18, [2541865828410, 2541865828437, 2541865828464, 2636009007237, 2636009007264, 2636009007291, 2730152186064, 2730152186091, 2730152186118, 10167463313397, 10167463313424, 10167463313451, 10261606492224, 10261606492251, 10261606492278, 10355749671051, 10355749671078, 10355749671105, 17793060798384, 17793060798411, 17793060798438, 17887203977211, 17887203977238, 17887203977265, 17981347156038, 17981347156065, 17981347156092]) .nil))) 3486784429 (13, [2541865828411, 2636009007238, 2730152186065, 10167463313398, 10261606492225, 10355749671052, 17793060798385, 17887203977212, 17981347156039]) (.node (.node (.node (.node .nil 3486784430 (13, [2541865828412, 2636009007239, 2730152186066, 10167463313399, 10261606492226, 10355749671053, 17793060798386, 17887203977213, 17981347156040]) .nil) 3486784431 (8, [2541865828413, 2636009007240, 2730152186067, 10167463313400, 10261606492227, 10355749671054, 17793060798387, 17887203977214, 17981347156041]) .nil) 3486784432 (8, [2541865828414, 2636009007241, 2730152186068, 10167463313401, 10261606492228, 10355749671055, 17793060798388, 17887203977215, 17981347156042]) (.node .nil 3486784433 (8, [2541865828415, 2636009007242, 2730152186069, 10167463313402, 10261606492229, 10355749671056, 17793060798389, 17887203977216, 17981347156043]) .nil)) 3486784434 (8, [2541865828416, 2636009007243, 2730152186070, 10167463313403, 10261606492230, 10355749671057, 17793060798390, 17887203977217, 17981347156044]) (.node (.node .nil 3486784435 (8, [2541865828417, 2636009007244, 2730152186071, 10167463313404, 10261606492231, 10355749671058, 17793060798391, 17887203977218, 17981347156045]) .nil) 3486784436 (8, [2541865828418, 2636009007245, 2730152186072, 10167463313405, 10261606492232, 10355749671059, 17793060798392, 17887203977219, 17981347156046]) (.node .nil 3486784455 (18, [2541865828491, 2541865828518, 2541865828545, 2636009007318, 2636009007345, 2636009007372, 2730152186145, 2730152186172, 2730152186199, 10167463313478, 10167463313505, 10167463313532, 10261606492305, 10261606492332, 10261606492359, 10355749671132, 10355749671159, 10355749671186, 17793060798465, 17793060798492, 17793060798519, 17887203977292, 17887203977319, 17887203977346, 17981347156119, 17981347156146, 17981347156173]) .nil))))

def aZk9 : AZ1.Tree (ℕ × List ℕ) := (.node (.node (.node (.node (.node .nil 3486784457 (13, [2541865828493, 2636009007320, 2730152186147, 10167463313480, 10261606492307, 10355749671134, 17793060798467, 17887203977294, 17981347156121]) .nil) 3486784458 (8, [2541865828494, 2636009007321, 2730152186148, 10167463313481, 10261606492308, 10355749671135, 17793060798468, 17887203977295, 17981347156122]) .nil) 3486784459 (8, [2541865828495, 2636009007322, 2730152186149, 10167463313482, 10261606492309, 10355749671136, 17793060798469, 17887203977296, 17981347156123]) (.node .nil 3486784460 (8, [2541865828496, 2636009007323, 2730152186150, 10167463313483, 10261606492310, 10355749671137, 17793060798470, 17887203977297, 17981347156124]) .nil)) 3486784461 (8, [2541865828497, 2636009007324, 2730152186151, 10167463313484, 10261606492311, 10355749671138, 17793060798471, 17887203977298, 17981347156125]) (.node (.node .nil 3486784462 (8, [2541865828498, 2636009007325, 2730152186152, 10167463313485, 10261606492312, 10355749671139, 17793060798472, 17887203977299, 17981347156126]) .nil) 3486784463 (8, [2541865828499, 2636009007326, 2730152186153, 10167463313486, 10261606492313, 10355749671140, 17793060798473, 17887203977300, 17981347156127]) (.node .nil 3486785220 (8, [2541865835142, 2636009013969, 2730152192796, 10167463320129, 10261606498956, 10355749677783, 17793060805116, 17887203983943, 17981347162770]) .nil))) 3486785221 (8, [2541865835143, 2636009013970, 2730152192797, 10167463320130, 10261606498957, 10355749677784, 17793060805117, 17887203983944, 17981347162771]) (.node (.node (.node (.node .nil 3486785222 (8, [2541865835144, 2636009013971, 2730152192798, 10167463320131, 10261606498958, 10355749677785, 17793060805118, 17887203983945, 17981347162772]) .nil) 3486785250 (8, [2541865835226, 2636009014053, 2730152192880, 10167463320213, 10261606499040, 10355749677867, 17793060805200, 17887203984027, 17981347162854]) .nil) 3486785251 (8, [2541865835227, 2636009014054, 2730152192881, 10167463320214, 10261606499041, 10355749677868, 17793060805201, 17887203984028, 17981347162855]) (.node .nil 3486785252 (8, [2541865835228, 2636009014055, 2730152192882, 10167463320215, 10261606499042, 10355749677869, 17793060805202, 17887203984029, 17981347162856]) .nil)) 3486785280 (8, [2541865835310, 2636009014137, 2730152192964, 10167463320297, 10261606499124, 10355749677951, 17793060805284, 17887203984111, 17981347162938]) (.node (.node .nil 3486785281 (8, [2541865835311, 2636009014138, 2730152192965, 10167463320298, 10261606499125, 10355749677952, 17793060805285, 17887203984112, 17981347162939]) .nil) 3486785282 (8, [2541865835312, 2636009014139, 2730152192966, 10167463320299, 10261606499126, 10355749677953, 17793060805286, 17887203984113, 17981347162940]) (.node .nil 3486786039 (8, [2541865841955, 2636009020782, 2730152199609, 10167463326942, 10261606505769, 10355749684596, 17793060811929, 17887203990756, 17981347169583]) .nil))))

def aZkb : AZ1.Tree (ℕ × List ℕ) := (.node (.node (.node (.node (.node .nil 3486786041 (8, [2541865841957, 2636009020784, 2730152199611, 10167463326944, 10261606505771, 10355749684598, 17793060811931, 17887203990758, 17981347169585]) .nil) 3486786069 (8, [2541865842039, 2636009020866, 2730152199693, 10167463327026, 10261606505853, 10355749684680, 17793060812013, 17887203990840, 17981347169667]) .nil) 3486786070 (8, [2541865842040, 2636009020867, 2730152199694, 10167463327027, 10261606505854, 10355749684681, 17793060812014, 17887203990841, 17981347169668]) (.node .nil 3486786071 (8, [2541865842041, 2636009020868, 2730152199695, 10167463327028, 10261606505855, 10355749684682, 17793060812015, 17887203990842, 17981347169669]) .nil)) 3486786099 (8, [2541865842123, 2636009020950, 2730152199777, 10167463327110, 10261606505937, 10355749684764, 17793060812097, 17887203990924, 17981347169751]) (.node (.node (.node .nil 3486786100 (8, [2541865842124, 2636009020951, 2730152199778, 10167463327111, 10261606505938, 10355749684765, 17793060812098, 17887203990925, 17981347169752]) .nil) 3486786101 (8, [2541865842125, 2636009020952, 2730152199779, 10167463327112, 10261606505939, 10355749684766, 17793060812099, 17887203990926, 17981347169753]) .nil) 3502904778 (30, [2639629891836]) (.node .nil 3502905597 (30, [2639629898649]) .nil))) 3502906416 (30, [2639629905462]) (.node (.node (.node (.node .nil 3519025155 (30, [2643250776516]) .nil) 3519025974 (30, [2643250783329]) .nil) 3519026793 (30, [2643250790142]) (.node .nil 3938177890 (31, [10558519594597]) .nil)) 4373450183 (31, [18477409290545]) (.node (.node .nil 4778186031 (17, [3515840937675, 3515840937702, 3515840937729, 11141438422662, 11141438422689, 11141438422716, 18767035907649, 18767035907676, 18767035907703]) .nil) 4778186032 (7, [3515840937676, 11141438422663, 18767035907650]) (.node .nil 4778186033 (7, [3515840937677, 11141438422664, 18767035907651]) .nil))))

def aZkd : AZ1.Tree (ℕ × List ℕ) := (.node (.node (.node (.node (.node .nil 4778186035 (7, [3515840937679, 11141438422666, 18767035907653]) .nil) 4778186036 (7, [3515840937680, 11141438422667, 18767035907654]) .nil) 4778186037 (7, [3515840937681, 11141438422668, 18767035907655]) (.node .nil 4778186038 (7, [3515840937682, 11141438422669, 18767035907656]) .nil)) 4778186039 (7, [3515840937683, 11141438422670, 18767035907657]) (.node (.node .nil 4778186044 (7, [3515840937715, 11141438422702, 18767035907689]) .nil) 4778186057 (7, [3515840937755, 11141438422742, 18767035907729]) (.node .nil 4778186058 (17, [3515840937756, 3515840937783, 3515840937810, 11141438422743, 11141438422770, 11141438422797, 18767035907730, 18767035907757, 18767035907784]) .nil))) 4778186059 (7, [3515840937757, 11141438422744, 18767035907731]) (.node (.node (.node (.node .nil 4778186060 (7, [3515840937758, 11141438422745, 18767035907732]) .nil) 4778186061 (7, [3515840937759, 11141438422746, 18767035907733]) .nil) 4778186062 (7, [3515840937760, 11141438422747, 18767035907734]) (.node .nil 4778186063 (7, [3515840937761, 11141438422748, 18767035907735]) .nil)) 4778186064 (7, [3515840937762, 11141438422749, 18767035907736]) (.node (.node .nil 4778186065 (7, [3515840937763, 11141438422750, 18767035907737]) .nil) 4778186066 (7, [3515840937764, 11141438422751, 18767035907738]) (.node .nil 4778186085 (17, [3515840937837, 3515840937864, 3515840937891, 11141438422824, 11141438422851, 11141438422878, 18767035907811, 18767035907838, 18767035907865]) .nil))))

def aZkf : AZ1.Tree (ℕ × List ℕ) := (.node (.node (.node (.node (.node .nil 4778186087 (7, [3515840937839, 11141438422826, 18767035907813]) .nil) 4778186088 (7, [3515840937840, 11141438422827, 18767035907814]) .nil) 4778186089 (7, [3515840937841, 11141438422828, 18767035907815]) (.node .nil 4778186090 (7, [3515840937842, 11141438422829, 18767035907816]) .nil)) 4778186091 (7, [3515840937843, 11141438422830, 18767035907817]) (.node (.node (.node .nil 4778186092 (7, [3515840937844, 11141438422831, 18767035907818]) .nil) 4778186093 (7, [3515840937845, 11141438422832, 18767035907819]) .nil) 4794904308 (31, [3519506531532]) (.node .nil 5036466357 (1, [11297181459240, 11297181459267, 11297181459294]) .nil))) 5036466358 (21, [11297181459241]) (.node (.node (.node (.node .nil 5036466359 (21, [11297181459242]) .nil) 5036466360 (24, [11297181459243]) .nil) 5036466361 (24, [11297181459244]) (.node .nil 5036466362 (24, [11297181459245]) .nil)) 5036466363 (24, [11297181459246]) (.node (.node .nil 5036466364 (24, [11297181459247]) .nil) 5036466365 (24, [11297181459248]) (.node .nil 5036466370 (31, [11297181459280]) .nil))))

def aZkh : AZ1.Tree (ℕ × List ℕ) := (.node (.node (.node (.node (.node .nil 5036466384 (1, [11297181459321, 11297181459348, 11297181459375]) .nil) 5036466385 (21, [11297181459322]) .nil) 5036466386 (21, [11297181459323]) (.node .nil 5036466387 (24, [11297181459324]) .nil)) 5036466388 (24, [11297181459325]) (.node (.node .nil 5036466389 (24, [11297181459326]) .nil) 5036466390 (24, [11297181459327]) (.node .nil 5036466391 (24, [11297181459328]) .nil))) 5036466392 (24, [11297181459329]) (.node (.node (.node (.node .nil 5036466411 (1, [11297181459402, 11297181459429, 11297181459456]) .nil) 5036466412 (21, [11297181459403]) .nil) 5036466413 (21, [11297181459404]) (.node .nil 5036466414 (24, [11297181459405]) .nil)) 5036466415 (24, [11297181459406]) (.node (.node .nil 5036466416 (24, [11297181459407]) .nil) 5036466417 (24, [11297181459408]) (.node .nil 5036466418 (24, [11297181459409]) .nil))))

def aZkj : AZ1.Tree (ℕ × List ℕ) := (.node (.node (.node (.node (.node .nil 5036467176 (26, [11297181466053]) .nil) 5036467177 (26, [11297181466054]) .nil) 5036467178 (26, [11297181466055]) (.node .nil 5036467206 (26, [11297181466137]) .nil)) 5036467207 (26, [11297181466138]) (.node (.node (.node .nil 5036467208 (26, [11297181466139]) .nil) 5036467236 (26, [11297181466221]) .nil) 5036467237 (26, [11297181466222]) (.node .nil 5036467238 (26, [11297181466223]) .nil))) 5036467995 (26, [11297181472866]) (.node (.node (.node (.node .nil 5036467996 (26, [11297181472867]) .nil) 5036467997 (26, [11297181472868]) .nil) 5036468025 (26, [11297181472950]) (.node .nil 5036468026 (26, [11297181472951]) .nil)) 5036468027 (26, [11297181472952]) (.node (.node .nil 5036468055 (26, [11297181473034]) .nil) 5036468056 (26, [11297181473035]) (.node .nil 5036468057 (26, [11297181473036]) .nil))))

def aZkl : AZ1.Tree (ℕ × List ℕ) := (.node (.node (.node (.node (.node .nil 5665448894 (31, [19357285923428]) .nil) 6069587661 (17, [4395672868194, 4395672868221, 4395672868248, 12021270353181, 12021270353208, 12021270353235, 19646867838168, 19646867838195, 19646867838222]) .nil) 6069587662 (7, [4395672868195, 12021270353182, 19646867838169]) (.node .nil 6069587663 (7, [4395672868196, 12021270353183, 19646867838170]) .nil)) 6069587664 (7, [4395672868197, 12021270353184, 19646867838171]) (.node (.node .nil 6069587665 (7, [4395672868198, 12021270353185, 19646867838172]) .nil) 6069587666 (7, [4395672868199, 12021270353186, 19646867838173]) (.node .nil 6069587667 (7, [4395672868200, 12021270353187, 19646867838174]) .nil))) 6069587668 (7, [4395672868201, 12021270353188, 19646867838175]) (.node (.node (.node (.node .nil 6069587669 (7, [4395672868202, 12021270353189, 19646867838176]) .nil) 6069587674 (7, [4395672868234, 12021270353221, 19646867838208]) .nil) 6069587687 (7, [4395672868274, 12021270353261, 19646867838248]) (.node .nil 6069587688 (17, [4395672868275, 4395672868302, 4395672868329, 12021270353262, 12021270353289, 12021270353316, 19646867838249, 19646867838276, 19646867838303]) .nil)) 6069587689 (7, [4395672868276, 12021270353263, 19646867838250]) (.node (.node .nil 6069587690 (7, [4395672868277, 12021270353264, 19646867838251]) .nil) 6069587691 (7, [4395672868278, 12021270353265, 19646867838252]) (.node .nil 6069587692 (7, [4395672868279, 12021270353266, 19646867838253]) .nil))))

def aZkn : AZ1.Tree (ℕ × List ℕ) := (.node (.node (.node (.node (.node .nil 6069587694 (7, [4395672868281, 12021270353268, 19646867838255]) .nil) 6069587695 (7, [4395672868282, 12021270353269, 19646867838256]) .nil) 6069587696 (7, [4395672868283, 12021270353270, 19646867838257]) (.node .nil 6069587715 (17, [4395672868356, 4395672868383, 4395672868410, 12021270353343, 12021270353370, 12021270353397, 19646867838330, 19646867838357, 19646867838384]) .nil)) 6069587716 (7, [4395672868357, 12021270353344, 19646867838331]) (.node (.node .nil 6069587717 (7, [4395672868358, 12021270353345, 19646867838332]) .nil) 6069587718 (7, [4395672868359, 12021270353346, 19646867838333]) (.node .nil 6069587719 (7, [4395672868360, 12021270353347, 19646867838334]) .nil))) 6069587720 (7, [4395672868361, 12021270353348, 19646867838335]) (.node (.node (.node (.node .nil 6069587721 (7, [4395672868362, 12021270353349, 19646867838336]) .nil) 6069587722 (7, [4395672868363, 12021270353350, 19646867838337]) .nil) 6069587723 (7, [4395672868364, 12021270353351, 19646867838338]) (.node .nil 6086903019 (31, [4399383164415]) .nil)) 6522175312 (31, [12318272860363]) (.node (.node .nil 6957447605 (31, [20237162556311]) .nil) 6973568802 (18, [5083731656658, 5083731656685, 5083731656712, 5177874835485, 5177874835512, 5177874835539, 5272018014312, 5272018014339, 5272018014366, 12709329141645, 12709329141672, 12709329141699, 12803472320472, 12803472320499, 12803472320526, 12897615499299, 12897615499326, 12897615499353, 20334926626632, 20334926626659, 20334926626686, 20429069805459, 20429069805486, 20429069805513, 20523212984286, 20523212984313, 20523212984340]) (.node .nil 6973568803 (13, [5083731656659, 5177874835486, 5272018014313, 12709329141646, 12803472320473, 12897615499300, 20334926626633, 20429069805460, 20523212984287]) .nil))))

def aZkp : AZ1.Tree (ℕ × List ℕ) := (.node (.node (.node (.node (.node .nil 6973568805 (8, [5083731656661, 5177874835488, 5272018014315, 12709329141648, 12803472320475, 12897615499302, 20334926626635, 20429069805462, 20523212984289]) .nil) 6973568806 (8, [5083731656662, 5177874835489, 5272018014316, 12709329141649, 12803472320476, 12897615499303, 20334926626636, 20429069805463, 20523212984290]) .nil) 6973568807 (8, [5083731656663, 5177874835490, 5272018014317, 12709329141650, 12803472320477, 12897615499304, 20334926626637, 20429069805464, 20523212984291]) (.node .nil 6973568808 (8, [5083731656664, 5177874835491, 5272018014318, 12709329141651, 12803472320478, 12897615499305, 20334926626638, 20429069805465, 20523212984292]) .nil)) 6973568809 (8, [5083731656665, 5177874835492, 5272018014319, 12709329141652, 12803472320479, 12897615499306, 20334926626639, 20429069805466, 20523212984293]) (.node (.node .nil 6973568810 (8, [5083731656666, 5177874835493, 5272018014320, 12709329141653, 12803472320480, 12897615499307, 20334926626640, 20429069805467, 20523212984294]) .nil) 6973568815 (9, [5083731656698, 5177874835525, 5272018014352, 12709329141685, 12803472320512, 12897615499339, 20334926626672, 20429069805499, 20523212984326]) (.node .nil 6973568828 (9, [5083731656738, 5177874835565, 5272018014392, 12709329141725, 12803472320552, 12897615499379, 20334926626712, 20429069805539, 20523212984366]) .nil))) 6973568829 (18, [5083731656739, 5083731656766, 5083731656793, 5177874835566, 5177874835593, 5177874835620, 5272018014393, 5272018014420, 5272018014447, 12709329141726, 12709329141753, 12709329141780, 12803472320553, 12803472320580, 12803472320607, 12897615499380, 12897615499407, 12897615499434, 20334926626713, 20334926626740, 20334926626767, 20429069805540, 20429069805567, 20429069805594, 20523212984367, 20523212984394, 20523212984421]) (.node (.node (.node (.node .nil 6973568830 (13, [5083731656740, 5177874835567, 5272018014394, 12709329141727, 12803472320554, 12897615499381, 20334926626714, 20429069805541, 20523212984368]) .nil) 6973568831 (13, [5083731656741, 5177874835568, 5272018014395, 12709329141728, 12803472320555, 12897615499382, 20334926626715, 20429069805542, 20523212984369]) .nil) 6973568832 (8, [5083731656742, 5177874835569, 5272018014396, 12709329141729, 12803472320556, 12897615499383, 20334926626716, 20429069805543, 20523212984370]) (.node .nil 6973568833 (8, [5083731656743, 5177874835570, 5272018014397, 12709329141730, 12803472320557, 12897615499384, 20334926626717, 20429069805544, 20523212984371]) .nil)) 6973568834 (8, [5083731656744, 5177874835571, 5272018014398, 12709329141731, 12803472320558, 12897615499385, 20334926626718, 20429069805545, 20523212984372]) (.node (.node .nil 6973568835 (8, [5083731656745, 5177874835572, 5272018014399, 12709329141732, 12803472320559, 12897615499386, 20334926626719, 20429069805546, 20523212984373]) .nil) 6973568836 (8, [5083731656746, 5177874835573, 5272018014400, 12709329141733, 12803472320560, 12897615499387, 20334926626720, 20429069805547, 20523212984374]) (.node .nil 6973568837 (8, [5083731656747, 5177874835574, 5272018014401, 12709329141734, 12803472320561, 12897615499388, 20334926626721, 20429069805548, 20523212984375]) .nil))))

def aZkr : AZ1.Tree (ℕ × List ℕ) := (.node (.node (.node (.node (.node .nil 6973568857 (13, [5083731656821, 5177874835648, 5272018014475, 12709329141808, 12803472320635, 12897615499462, 20334926626795, 20429069805622, 20523212984449]) .nil) 6973568858 (13, [5083731656822, 5177874835649, 5272018014476, 12709329141809, 12803472320636, 12897615499463, 20334926626796, 20429069805623, 20523212984450]) .nil) 6973568859 (8, [5083731656823, 5177874835650, 5272018014477, 12709329141810, 12803472320637, 12897615499464, 20334926626797, 20429069805624, 20523212984451]) (.node .nil 6973568860 (8, [5083731656824, 5177874835651, 5272018014478, 12709329141811, 12803472320638, 12897615499465, 20334926626798, 20429069805625, 20523212984452]) .nil)) 6973568861 (8, [5083731656825, 5177874835652, 5272018014479, 12709329141812, 12803472320639, 12897615499466, 20334926626799, 20429069805626, 20523212984453]) (.node (.node (.node .nil 6973568862 (8, [5083731656826, 5177874835653, 5272018014480, 12709329141813, 12803472320640, 12897615499467, 20334926626800, 20429069805627, 20523212984454]) .nil) 6973568863 (8, [5083731656827, 5177874835654, 5272018014481, 12709329141814, 12803472320641, 12897615499468, 20334926626801, 20429069805628, 20523212984455]) .nil) 6973568864 (8, [5083731656828, 5177874835655, 5272018014482, 12709329141815, 12803472320642, 12897615499469, 20334926626802, 20429069805629, 20523212984456]) (.node .nil 6973569621 (8, [5083731663471, 5177874842298, 5272018021125, 12709329148458, 12803472327285, 12897615506112, 20334926633445, 20429069812272, 20523212991099]) .nil))) 6973569622 (8, [5083731663472, 5177874842299, 5272018021126, 12709329148459, 12803472327286, 12897615506113, 20334926633446, 20429069812273, 20523212991100]) (.node (.node (.node (.node .nil 6973569623 (8, [5083731663473, 5177874842300, 5272018021127, 12709329148460, 12803472327287, 12897615506114, 20334926633447, 20429069812274, 20523212991101]) .nil) 6973569651 (8, [5083731663555, 5177874842382, 5272018021209, 12709329148542, 12803472327369, 12897615506196, 20334926633529, 20429069812356, 20523212991183]) .nil) 6973569652 (8, [5083731663556, 5177874842383, 5272018021210, 12709329148543, 12803472327370, 12897615506197, 20334926633530, 20429069812357, 20523212991184]) (.node .nil 6973569653 (8, [5083731663557, 5177874842384, 5272018021211, 12709329148544, 12803472327371, 12897615506198, 20334926633531, 20429069812358, 20523212991185]) .nil)) 6973569681 (8, [5083731663639, 5177874842466, 5272018021293, 12709329148626, 12803472327453, 12897615506280, 20334926633613, 20429069812440, 20523212991267]) (.node (.node .nil 6973569682 (8, [5083731663640, 5177874842467, 5272018021294, 12709329148627, 12803472327454, 12897615506281, 20334926633614, 20429069812441, 20523212991268]) .nil) 6973569683 (8, [5083731663641, 5177874842468, 5272018021295, 12709329148628, 12803472327455, 12897615506282, 20334926633615, 20429069812442, 20523212991269]) (.node .nil 6973570440 (8, [5083731670284, 5177874849111, 5272018027938, 12709329155271, 12803472334098, 12897615512925, 20334926640258, 20429069819085, 20523212997912]) .nil))))

def aZkt : AZ1.Tree (ℕ × List ℕ) := (.node (.node (.node (.node (.node .nil 6973570442 (8, [5083731670286, 5177874849113, 5272018027940, 12709329155273, 12803472334100, 12897615512927, 20334926640260, 20429069819087, 20523212997914]) .nil) 6973570470 (8, [5083731670368, 5177874849195, 5272018028022, 12709329155355, 12803472334182, 12897615513009, 20334926640342, 20429069819169, 20523212997996]) .nil) 6973570471 (8, [5083731670369, 5177874849196, 5272018028023, 12709329155356, 12803472334183, 12897615513010, 20334926640343, 20429069819170, 20523212997997]) (.node .nil 6973570472 (8, [5083731670370, 5177874849197, 5272018028024, 12709329155357, 12803472334184, 12897615513011, 20334926640344, 20429069819171, 20523212997998]) .nil)) 6973570500 (8, [5083731670452, 5177874849279, 5272018028106, 12709329155439, 12803472334266, 12897615513093, 20334926640426, 20429069819253, 20523212998080]) (.node (.node .nil 6973570501 (8, [5083731670453, 5177874849280, 5272018028107, 12709329155440, 12803472334267, 12897615513094, 20334926640427, 20429069819254, 20523212998081]) .nil) 6973570502 (8, [5083731670454, 5177874849281, 5272018028108, 12709329155441, 12803472334268, 12897615513095, 20334926640428, 20429069819255, 20523212998082]) (.node .nil 6989689179 (30, [5275638898992]) .nil))) 6989689998 (30, [5275638905805]) (.node (.node (.node (.node .nil 6989690817 (30, [5275638912618]) .nil) 7005809556 (30, [5279259783672]) .nil) 7005810375 (30, [5279259790485]) (.node .nil 7005811194 (30, [5279259797298]) .nil)) 7441083487 (31, [13198149493246]) (.node (.node .nil 7876355780 (31, [21117039189194]) .nil) 8264970432 (17, [6151849944831, 6151849944858, 6151849944885, 13777447429818, 13777447429845, 13777447429872, 21403044914805, 21403044914832, 21403044914859]) (.node .nil 8264970433 (7, [6151849944832, 13777447429819, 21403044914806]) .nil))))

def aZkv : AZ1.Tree (ℕ × List ℕ) := (.node (.node (.node (.node (.node .nil 8264970435 (7, [6151849944834, 13777447429821, 21403044914808]) .nil) 8264970436 (7, [6151849944835, 13777447429822, 21403044914809]) .nil) 8264970437 (7, [6151849944836, 13777447429823, 21403044914810]) (.node .nil 8264970438 (7, [6151849944837, 13777447429824, 21403044914811]) .nil)) 8264970439 (7, [6151849944838, 13777447429825, 21403044914812]) (.node (.node .nil 8264970440 (7, [6151849944839, 13777447429826, 21403044914813]) .nil) 8264970445 (7, [6151849944871, 13777447429858, 21403044914845]) (.node .nil 8264970458 (7, [6151849944911, 13777447429898, 21403044914885]) .nil))) 8264970459 (17, [6151849944912, 6151849944939, 6151849944966, 13777447429899, 13777447429926, 13777447429953, 21403044914886, 21403044914913, 21403044914940]) (.node (.node (.node (.node .nil 8264970460 (7, [6151849944913, 13777447429900, 21403044914887]) .nil) 8264970461 (7, [6151849944914, 13777447429901, 21403044914888]) .nil) 8264970462 (7, [6151849944915, 13777447429902, 21403044914889]) (.node .nil 8264970463 (7, [6151849944916, 13777447429903, 21403044914890]) .nil)) 8264970464 (7, [6151849944917, 13777447429904, 21403044914891]) (.node (.node .nil 8264970465 (7, [6151849944918, 13777447429905, 21403044914892]) .nil) 8264970466 (7, [6151849944919, 13777447429906, 21403044914893]) (.node .nil 8264970467 (7, [6151849944920, 13777447429907, 21403044914894]) .nil))))

def aZkx : AZ1.Tree (ℕ × List ℕ) := (.node (.node (.node (.node (.node .nil 8264970487 (7, [6151849944994, 13777447429981, 21403044914968]) .nil) 8264970488 (7, [6151849944995, 13777447429982, 21403044914969]) .nil) 8264970489 (7, [6151849944996, 13777447429983, 21403044914970]) (.node .nil 8264970490 (7, [6151849944997, 13777447429984, 21403044914971]) .nil)) 8264970491 (7, [6151849944998, 13777447429985, 21403044914972]) (.node (.node .nil 8264970492 (7, [6151849944999, 13777447429986, 21403044914973]) .nil) 8264970493 (7, [6151849945000, 13777447429987, 21403044914974]) (.node .nil 8264970494 (7, [6151849945001, 13777447429988, 21403044914975]) .nil))) 8297809905 (31, [6159136430181]) (.node (.node (.node (.node .nil 8733082198 (31, [14078026126129]) .nil) 9168354491 (31, [21996915822077]) .nil) 9556372062 (17, [7031681875350, 7031681875377, 7031681875404, 14657279360337, 14657279360364, 14657279360391, 22282876845324, 22282876845351, 22282876845378]) (.node .nil 9556372063 (7, [7031681875351, 14657279360338, 22282876845325]) .nil)) 9556372064 (7, [7031681875352, 14657279360339, 22282876845326]) (.node (.node .nil 9556372065 (7, [7031681875353, 14657279360340, 22282876845327]) .nil) 9556372066 (7, [7031681875354, 14657279360341, 22282876845328]) (.node .nil 9556372067 (7, [7031681875355, 14657279360342, 22282876845329]) .nil))))

def aZkz : AZ1.Tree (ℕ × List ℕ) := (.node (.node (.node (.node (.node .nil 9556372069 (7, [7031681875357, 14657279360344, 22282876845331]) .nil) 9556372070 (7, [7031681875358, 14657279360345, 22282876845332]) .nil) 9556372075 (7, [7031681875390, 14657279360377, 22282876845364]) (.node .nil 9556372088 (7, [7031681875430, 14657279360417, 22282876845404]) .nil)) 9556372089 (17, [7031681875431, 7031681875458, 7031681875485, 14657279360418, 14657279360445, 14657279360472, 22282876845405, 22282876845432, 22282876845459]) (.node (.node (.node .nil 9556372090 (7, [7031681875432, 14657279360419, 22282876845406]) .nil) 9556372091 (7, [7031681875433, 14657279360420, 22282876845407]) .nil) 9556372092 (7, [7031681875434, 14657279360421, 22282876845408]) (.node .nil 9556372093 (7, [7031681875435, 14657279360422, 22282876845409]) .nil))) 9556372094 (7, [7031681875436, 14657279360423, 22282876845410]) (.node (.node (.node (.node .nil 9556372095 (7, [7031681875437, 14657279360424, 22282876845411]) .nil) 9556372096 (7, [7031681875438, 14657279360425, 22282876845412]) .nil) 9556372097 (7, [7031681875439, 14657279360426, 22282876845413]) (.node .nil 9556372116 (17, [7031681875512, 7031681875539, 7031681875566, 14657279360499, 14657279360526, 14657279360553, 22282876845486, 22282876845513, 22282876845540]) .nil)) 9556372117 (7, [7031681875513, 14657279360500, 22282876845487]) (.node (.node .nil 9556372118 (7, [7031681875514, 14657279360501, 22282876845488]) .nil) 9556372119 (7, [7031681875515, 14657279360502, 22282876845489]) (.node .nil 9556372120 (7, [7031681875516, 14657279360503, 22282876845490]) .nil))))

def aZl1 : AZ1.Tree (ℕ × List ℕ) := (.node (.node (.node (.node (.node .nil 9556372122 (7, [7031681875518, 14657279360505, 22282876845492]) .nil) 9556372123 (7, [7031681875519, 14657279360506, 22282876845493]) .nil) 9556372124 (7, [7031681875520, 14657279360507, 22282876845494]) (.node .nil 9589808616 (31, [7039013063064]) .nil)) 10025080909 (31, [14957902759012]) (.node (.node .nil 10072932714 (1, [22594362918480, 22594362918507, 22594362918534]) .nil) 10072932715 (21, [22594362918481]) (.node .nil 10072932716 (21, [22594362918482]) .nil))) 10072932717 (24, [22594362918483]) (.node (.node (.node (.node .nil 10072932718 (24, [22594362918484]) .nil) 10072932719 (24, [22594362918485]) .nil) 10072932720 (24, [22594362918486]) (.node .nil 10072932721 (24, [22594362918487]) .nil)) 10072932722 (24, [22594362918488]) (.node (.node .nil 10072932727 (31, [22594362918520]) .nil) 10072932740 (31, [22594362918560]) (.node .nil 10072932741 (1, [22594362918561, 22594362918588, 22594362918615]) .nil))))

def aZl3 : AZ1.Tree (ℕ × List ℕ) := (.node (.node (.node (.node (.node .nil 10072932743 (21, [22594362918563]) .nil) 10072932744 (24, [22594362918564]) .nil) 10072932745 (24, [22594362918565]) (.node .nil 10072932746 (24, [22594362918566]) .nil)) 10072932747 (24, [22594362918567]) (.node (.node .nil 10072932748 (24, [22594362918568]) .nil) 10072932749 (24, [22594362918569]) (.node .nil 10072932768 (1, [22594362918642, 22594362918669, 22594362918696]) .nil))) 10072932769 (21, [22594362918643]) (.node (.node (.node (.node .nil 10072932770 (21, [22594362918644]) .nil) 10072932771 (24, [22594362918645]) .nil) 10072932772 (24, [22594362918646]) (.node .nil 10072932773 (24, [22594362918647]) .nil)) 10072932774 (24, [22594362918648]) (.node (.node .nil 10072932775 (24, [22594362918649]) .nil) 10072932776 (24, [22594362918650]) (.node .nil 10072933533 (26, [22594362925293]) .nil))))

def aZl5 : AZ1.Tree (ℕ × List ℕ) := (.node (.node (.node (.node (.node .nil 10072933535 (26, [22594362925295]) .nil) 10072933563 (26, [22594362925377]) .nil) 10072933564 (26, [22594362925378]) (.node .nil 10072933565 (26, [22594362925379]) .nil)) 10072933593 (26, [22594362925461]) (.node (.node .nil 10072933594 (26, [22594362925462]) .nil) 10072933595 (26, [22594362925463]) (.node .nil 10072934352 (26, [22594362932106]) .nil))) 10072934353 (26, [22594362932107]) (.node (.node (.node (.node .nil 10072934354 (26, [22594362932108]) .nil) 10072934382 (26, [22594362932190]) .nil) 10072934383 (26, [22594362932191]) (.node .nil 10072934384 (26, [22594362932192]) .nil)) 10072934412 (26, [22594362932274]) (.node (.node .nil 10072934413 (26, [22594362932275]) .nil) 10072934414 (26, [22594362932276]) (.node .nil 10460353202 (31, [22876792454960]) .nil))))

def liveTree : AZ1.Tree (ℕ × List ℕ) := (.node (.node (.node (.node (.node aZ12g 34 (12, [88, 94143178915, 188286357742, 7625597485075, 7719740663902, 7813883842729, 15251194970062, 15345338148889, 15439481327716]) aZ12h) 880 (10, [6982, 94143185809, 188286364636, 7625597491969, 7719740670796, 7813883849623, 15251194976956, 15345338155783, 15439481334610]) (.node aZ12i 597111 (25, [44702448]) aZ12j)) 387420497 (4, [282429536489, 376572715316, 470715894143]) (.node (.node aZ12k 387420550 (4, [282429536650, 376572715477, 470715894304]) aZ12l) 387422188 (3, [282429550276, 376572729103, 470715907930]) (.node aZ12m 774840984 (4, [564859072968, 659002251795, 753145430622]) aZ12n))) 774841036 (4, [564859073128, 659002251955, 753145430782]) (.node (.node (.node aZ12o 774842648 (3, [564859086674, 659002265501, 753145444328]) aZ12p) 1291401634 (6, [879831930523, 8505429415510, 16131026900497]) (.node aZjz 1291401686 (6, [879831930683, 8505429415670, 16131026900657]) aZk1)) 2582803263 (6, [1759663861041, 9385261346028, 17010858831015]) (.node (.node aZk3 2582803316 (6, [1759663861202, 9385261346189, 17010858831176]) aZk5) 3486784404 (8, [2541865828332, 2636009007159, 2730152185986, 10167463313319, 10261606492146, 10355749670973, 17793060798306, 17887203977133, 17981347155960]) (.node aZk7 3486784456 (13, [2541865828492, 2636009007319, 2730152186146, 10167463313479, 10261606492306, 10355749671133, 17793060798466, 17887203977293, 17981347156120]) aZk9)))) 3486786040 (8, [2541865841956, 2636009020783, 2730152199610, 10167463326943, 10261606505770, 10355749684597, 17793060811930, 17887203990757, 17981347169584]) (.node (.node (.node (.node aZkb 4778186034 (7, [3515840937678, 11141438422665, 18767035907652]) aZkd) 4778186086 (7, [3515840937838, 11141438422825, 18767035907812]) (.node aZkf 5036466383 (31, [11297181459320]) aZkh)) 5036466419 (24, [11297181459410]) (.node (.node aZkj 5230176601 (31, [11438396227480]) aZkl) 6069587693 (7, [4395672868280, 12021270353267, 19646867838254]) (.node aZkn 6973568804 (13, [5083731656660, 5177874835487, 5272018014314, 12709329141647, 12803472320474, 12897615499301, 20334926626634, 20429069805461, 20523212984288]) aZkp))) 6973568856 (18, [5083731656820, 5083731656847, 5083731656874, 5177874835647, 5177874835674, 5177874835701, 5272018014474, 5272018014501, 5272018014528, 12709329141807, 12709329141834, 12709329141861, 12803472320634, 12803472320661, 12803472320688, 12897615499461, 12897615499488, 12897615499515, 20334926626794, 20334926626821, 20334926626848, 20429069805621, 20429069805648, 20429069805675, 20523212984448, 20523212984475, 20523212984502]) (.node (.node (.node aZkr 6973570441 (8, [5083731670285, 5177874849112, 5272018027939, 12709329155272, 12803472334099, 12897615512926, 20334926640259, 20429069819086, 20523212997913]) aZkt) 8264970434 (7, [6151849944833, 13777447429820, 21403044914807]) (.node aZkv 8264970486 (17, [6151849944993, 6151849945020, 6151849945047, 13777447429980, 13777447430007, 13777447430034, 21403044914967, 21403044914994, 21403044915021]) aZkx)) 9556372068 (7, [7031681875356, 14657279360343, 22282876845330]) (.node (.node aZkz 9556372121 (7, [7031681875517, 14657279360504, 22282876845491]) aZl1) 10072932742 (21, [22594362918562]) (.node aZl3 10072933534 (26, [22594362925294]) aZl5)))))

def node (s : ℕ) : ℕ × List ℕ := (AZ1.find liveTree s).getD (0, [])

def classOf (s : ℕ) : Fin 32 := Fin.ofNat 32 (node s).1

def nextQuads (s : ℕ) : List ℕ := (node s).2

def edgeCodes : List ℕ := (AZ1.entries liveTree).flatMap (fun kv => kv.2.2)

def NodeOK (s : ℕ) (v : ℕ × List ℕ) : Prop :=
  v.2.Nodup ∧ (∀ q ∈ v.2, AZ2.top 7 q = s) ∧
    ∀ c : Fin 32, v.2.countP (fun q => classOf (AZ2.bottom 7 q) == c) =
      weight (Fin.ofNat 32 v.1) c

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
instance (s : ℕ) (v : ℕ × List ℕ) : Decidable (NodeOK s v) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZng : AZ1.all (fun s v => decide (NodeOK s v)) aZ12g = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZnh : AZ1.all (fun s v => decide (NodeOK s v)) aZ12h = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZni : AZ1.all (fun s v => decide (NodeOK s v)) aZ12i = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZnj : AZ1.all (fun s v => decide (NodeOK s v)) aZ12j = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZnk : AZ1.all (fun s v => decide (NodeOK s v)) aZ12k = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZnl : AZ1.all (fun s v => decide (NodeOK s v)) aZ12l = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZnm : AZ1.all (fun s v => decide (NodeOK s v)) aZ12m = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZnn : AZ1.all (fun s v => decide (NodeOK s v)) aZ12n = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZno : AZ1.all (fun s v => decide (NodeOK s v)) aZ12o = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZnp : AZ1.all (fun s v => decide (NodeOK s v)) aZ12p = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZk0 : AZ1.all (fun s v => decide (NodeOK s v)) aZjz = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZk2 : AZ1.all (fun s v => decide (NodeOK s v)) aZk1 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZk4 : AZ1.all (fun s v => decide (NodeOK s v)) aZk3 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZk6 : AZ1.all (fun s v => decide (NodeOK s v)) aZk5 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZk8 : AZ1.all (fun s v => decide (NodeOK s v)) aZk7 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZka : AZ1.all (fun s v => decide (NodeOK s v)) aZk9 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZkc : AZ1.all (fun s v => decide (NodeOK s v)) aZkb = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZke : AZ1.all (fun s v => decide (NodeOK s v)) aZkd = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZkg : AZ1.all (fun s v => decide (NodeOK s v)) aZkf = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZki : AZ1.all (fun s v => decide (NodeOK s v)) aZkh = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZkk : AZ1.all (fun s v => decide (NodeOK s v)) aZkj = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZkm : AZ1.all (fun s v => decide (NodeOK s v)) aZkl = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZko : AZ1.all (fun s v => decide (NodeOK s v)) aZkn = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZkq : AZ1.all (fun s v => decide (NodeOK s v)) aZkp = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZks : AZ1.all (fun s v => decide (NodeOK s v)) aZkr = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZku : AZ1.all (fun s v => decide (NodeOK s v)) aZkt = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZkw : AZ1.all (fun s v => decide (NodeOK s v)) aZkv = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZky : AZ1.all (fun s v => decide (NodeOK s v)) aZkx = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZl0 : AZ1.all (fun s v => decide (NodeOK s v)) aZkz = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZl2 : AZ1.all (fun s v => decide (NodeOK s v)) aZl1 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZl4 : AZ1.all (fun s v => decide (NodeOK s v)) aZl3 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZl6 : AZ1.all (fun s v => decide (NodeOK s v)) aZl5 = true := by decide +kernel

def liveTree_ok : AZ1.all (fun s v => decide (NodeOK s v)) liveTree = true :=
  (AZ1.all_node _ _ 3486786040 (8, [2541865841956, 2636009020783, 2730152199610, 10167463326943, 10261606505770, 10355749684597, 17793060811930, 17887203990757, 17981347169584]) _ (AZ1.all_node _ _ 774841036 (4, [564859073128, 659002251955, 753145430782]) _ (AZ1.all_node _ _ 387420497 (4, [282429536489, 376572715316, 470715894143]) _ (AZ1.all_node _ _ 880 (10, [6982, 94143185809, 188286364636, 7625597491969, 7719740670796, 7813883849623, 15251194976956, 15345338155783, 15439481334610]) _ (AZ1.all_node _ _ 34 (12, [88, 94143178915, 188286357742, 7625597485075, 7719740663902, 7813883842729, 15251194970062, 15345338148889, 15439481327716]) _ aZng (by decide +kernel) aZnh) (by decide +kernel) (AZ1.all_node _ _ 597111 (25, [44702448]) _ aZni (by decide +kernel) aZnj)) (by decide +kernel) (AZ1.all_node _ _ 387422188 (3, [282429550276, 376572729103, 470715907930]) _ (AZ1.all_node _ _ 387420550 (4, [282429536650, 376572715477, 470715894304]) _ aZnk (by decide +kernel) aZnl) (by decide +kernel) (AZ1.all_node _ _ 774840984 (4, [564859072968, 659002251795, 753145430622]) _ aZnm (by decide +kernel) aZnn))) (by decide +kernel) (AZ1.all_node _ _ 2582803263 (6, [1759663861041, 9385261346028, 17010858831015]) _ (AZ1.all_node _ _ 1291401634 (6, [879831930523, 8505429415510, 16131026900497]) _ (AZ1.all_node _ _ 774842648 (3, [564859086674, 659002265501, 753145444328]) _ aZno (by decide +kernel) aZnp) (by decide +kernel) (AZ1.all_node _ _ 1291401686 (6, [879831930683, 8505429415670, 16131026900657]) _ aZk0 (by decide +kernel) aZk2)) (by decide +kernel) (AZ1.all_node _ _ 3486784404 (8, [2541865828332, 2636009007159, 2730152185986, 10167463313319, 10261606492146, 10355749670973, 17793060798306, 17887203977133, 17981347155960]) _ (AZ1.all_node _ _ 2582803316 (6, [1759663861202, 9385261346189, 17010858831176]) _ aZk4 (by decide +kernel) aZk6) (by decide +kernel) (AZ1.all_node _ _ 3486784456 (13, [2541865828492, 2636009007319, 2730152186146, 10167463313479, 10261606492306, 10355749671133, 17793060798466, 17887203977293, 17981347156120]) _ aZk8 (by decide +kernel) aZka)))) (by decide +kernel) (AZ1.all_node _ _ 6973568856 (18, [5083731656820, 5083731656847, 5083731656874, 5177874835647, 5177874835674, 5177874835701, 5272018014474, 5272018014501, 5272018014528, 12709329141807, 12709329141834, 12709329141861, 12803472320634, 12803472320661, 12803472320688, 12897615499461, 12897615499488, 12897615499515, 20334926626794, 20334926626821, 20334926626848, 20429069805621, 20429069805648, 20429069805675, 20523212984448, 20523212984475, 20523212984502]) _ (AZ1.all_node _ _ 5036466419 (24, [11297181459410]) _ (AZ1.all_node _ _ 4778186086 (7, [3515840937838, 11141438422825, 18767035907812]) _ (AZ1.all_node _ _ 4778186034 (7, [3515840937678, 11141438422665, 18767035907652]) _ aZkc (by decide +kernel) aZke) (by decide +kernel) (AZ1.all_node _ _ 5036466383 (31, [11297181459320]) _ aZkg (by decide +kernel) aZki)) (by decide +kernel) (AZ1.all_node _ _ 6069587693 (7, [4395672868280, 12021270353267, 19646867838254]) _ (AZ1.all_node _ _ 5230176601 (31, [11438396227480]) _ aZkk (by decide +kernel) aZkm) (by decide +kernel) (AZ1.all_node _ _ 6973568804 (13, [5083731656660, 5177874835487, 5272018014314, 12709329141647, 12803472320474, 12897615499301, 20334926626634, 20429069805461, 20523212984288]) _ aZko (by decide +kernel) aZkq))) (by decide +kernel) (AZ1.all_node _ _ 9556372068 (7, [7031681875356, 14657279360343, 22282876845330]) _ (AZ1.all_node _ _ 8264970434 (7, [6151849944833, 13777447429820, 21403044914807]) _ (AZ1.all_node _ _ 6973570441 (8, [5083731670285, 5177874849112, 5272018027939, 12709329155272, 12803472334099, 12897615512926, 20334926640259, 20429069819086, 20523212997913]) _ aZks (by decide +kernel) aZku) (by decide +kernel) (AZ1.all_node _ _ 8264970486 (17, [6151849944993, 6151849945020, 6151849945047, 13777447429980, 13777447430007, 13777447430034, 21403044914967, 21403044914994, 21403044915021]) _ aZkw (by decide +kernel) aZky)) (by decide +kernel) (AZ1.all_node _ _ 10072932742 (21, [22594362918562]) _ (AZ1.all_node _ _ 9556372121 (7, [7031681875517, 14657279360504, 22282876845491]) _ aZl0 (by decide +kernel) aZl2) (by decide +kernel) (AZ1.all_node _ _ 10072933534 (26, [22594362925294]) _ aZl4 (by decide +kernel) aZl6)))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem default_ok (s : ℕ) : NodeOK s (0, []) := by
  constructor
  · simp
  constructor
  · simp
  · intro c
    have hw : ∀ c : Fin 32, weight 0 c = 0 := by decide +kernel
    simpa [weight] using (hw c).symm

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem node_ok (s : ℕ) : NodeOK s (node s) := by
  have h := AZ1.all_getD (fun s v => decide (NodeOK s v)) liveTree s (0, []) liveTree_ok
    (by simpa using (default_ok s))
  exact of_decide_eq_true h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def liveTree_hits : ∀ kv ∈ AZ1.entries liveTree, AZ1.find liveTree kv.1 = some kv.2 := by decide +kernel

end AZ1n

namespace AZ1n

open AZ1 AZ4 AZ2

def sourceCodes : List ℕ := (AZ1.entries liveTree).map Prod.fst

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem edgeCodes_eq_grouped : edgeCodes = sourceCodes.flatMap nextQuads := by
  simp only [edgeCodes, sourceCodes, List.flatMap_map]
  apply List.flatMap_congr
  intro kv hkv
  simp only [Function.comp_apply, nextQuads, node, liveTree_hits kv hkv, Option.getD_some]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nextQuads_default (s : ℕ) (hs : s ∉ sourceCodes) : nextQuads s = [] := by
  cases h : AZ1.find liveTree s with
  | none => simp only [nextQuads, node, h, Option.getD_none]
  | some v =>
    exfalso
    apply hs
    exact List.mem_map.mpr ⟨(s, v), AZ1.find_mem liveTree s v h, rfl⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nextQuads_nodup (s : ℕ) : (nextQuads s).Nodup := (node_ok s).1

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nextQuads_source (s q : ℕ) (hq : q ∈ nextQuads s) : top 7 q = s :=
  (node_ok s).2.1 q hq

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem row_count (s : ℕ) (c : Fin 32) :
    (nextQuads s).countP (fun q => classOf (bottom 7 q) == c) = weight (classOf s) c :=
  (node_ok s).2.2 c

end AZ1n

namespace AZ3



/- A packed numeral keeps large finite certificates small in the elaborator. -/
def unpackCodes : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, z => Nat.mod z 34359738368 :: unpackCodes n (Nat.div z 34359738368)

def expandCols (s : ℕ) : List ℕ :=
  (nextCols (s % 19683)).map (fun d => 27*s+d)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem enum_expand (n : ℕ) : enum (n+1) = (enum n).flatMap expandCols := rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem enum_zero_eq : enum 0 = List.range 19683 := rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem flatMap_range_append (f : ℕ → List ℕ) (s m n : ℕ) :
    (List.range' s (m+n)).flatMap f =
      (List.range' s m).flatMap f ++ (List.range' (s+m) n).flatMap f := by
  have h : List.range' s m ++ List.range' (s+m) n = List.range' s (m+n) := by
    simpa only [Nat.one_mul] using (@List.range'_append s m n 1)
  rw [← h, List.flatMap_append]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem flatMap_append_of_eq (f : ℕ → List ℕ) {a b c d : List ℕ}
    (ha : a.flatMap f = c) (hb : b.flatMap f = d) :
    (a ++ b).flatMap f = c ++ d := by
  rw [List.flatMap_append, ha, hb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem enum_succ_eq (n : ℕ) (a b c d : List ℕ)
    (he : enum n = a) (ha : a = b)
    (hx : b.flatMap expandCols = c) (hr : c = d) : enum (n+1) = d :=
  (enum_expand n).trans (((congrArg (fun xs : List ℕ => xs.flatMap expandCols) he).trans
    (congrArg (fun xs : List ℕ => xs.flatMap expandCols) ha)).trans (hx.trans hr))

def aZ5b : List ℕ := AZ0.codes 128 0 0xc183060c1830607361039b08157f4081380409c02045f50204e010270081128408102040810204981020408102040930204081020408138040810204081024c081020408102049810204081020409c0204081020408126040810204081020408102040810204081020408102040810204081020408100

def aZ5c : List ℕ := AZ0.codes 128 0 0xc0625603e3e01a919cf6050e602040810204081020408102040810204081020408102041f63c783062478f1e3c3048901ab800f80806e0c08202042bb89f20c181680c181440c183060c1830605236039b09e5e05225020408102040810204081020408102040810204081020419e3c0cd9e0a643183c304891194f0118d00760c0847b060c0b4060c274fa

def aZ5d : List ℕ := AZ0.codes 128 0 0x2066318ec183060c183060c0625663f8148f00a001800a201f8f816e78f1e3c78f1e3c05c721035a891223e8208081040435394783398c760c183060c183060523634cc0a3ec030015603f1f3e7cf833c78f1e3c78f1e02871060c298871a90302080810cea24488ca3398c760c183060c1830607361038349f3e7cf8c3c78f1e3c78f1e01d75851ab030213dc38cd820633060c183060c73ade

def aZ5e : List ℕ := AZ0.codes 128 0 0x75d8cea0dc01d81dc0ce833a03e62328ce633981cd840b56635903f80337819d067405884f919cc6732fac07e3e7cf9f07d8f1e3c78f1e3c780b7c03d08157fc102080830d4233f89120357019cc63b060c183060c18301eb59f3e7cf814a07d00fa0cf1e3c78f1e3c7807de46960ec603aeb041010208086a113844083388489119467318ec183060c183060c0bdd67cf845078f1e3c78f1e3c03fa632d87253edc3020808100dad0eaef0

def aZ5f : List ℕ := AZ0.codes 128 0 0xce603daa12b073e01bda00d1bc0634a33a0ce831d19ce0f988ca3398ce605f690fe007f4c033bb01dc67419d02a401b5c0ce63398ce837887cc054331ac887c128c6b102c1680d5c067319ccbeb06e0bf01bc01f301c7e8d643380d6235880cdb0062d875488ca3398ce603daa0588da61bbcde72dd01b01ac4063ca033aa019788ce633997d62b00163a06b30f982b11ac8d2501e7c80d5c067319cc07b5425600f6c016201d84e21ac86b207cc4a31ac4ea32be067420f846519cc67302fb487f0038f41ac86791ac46b13f8c3be19d0ca619cc6730189598fe0537e0d90068e0034b619d43e601ab80ce63398148d8d330291b02d015805500392744

def aZ5g : List ℕ := AZ0.codes 81 0 0xd6435907cc0366801e7c814b94060f80357019cc67317d86b219e0d6307cc4a31ac40b05a031b70197c9d622328ce633997d603a341ac46b118e80ba4e0548157c867319cc0625605a8d6403b2e34983e601af619e033a14620357019cc6732facbea1ac83ef02a349a4a0f980c6b867401d9f88ca3398ce603daa01adb994a0b100e1d8d24028067401fd38ce633997d62b000c9d00a1da052b319d06740f9806ae007060c4

def aZ6e : List ℕ := aZ5b ++ aZ5c ++ aZ5d ++ aZ5e ++ aZ5f ++ aZ5g


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZez : aZ6e = aZ5b ++ aZ5c ++ aZ5d ++ aZ5e ++ aZ5f ++ aZ5g := rfl

def aZb7 : List ℕ := AZ0.codes 119 0 0x39b08157f4081380409c02045f50204e010270081128408102040810204981020408102040930204081020408138040810204081024c081020408102049810204081020409c0204081020408126040810204081020408102040810204081020408102040810204081020408100

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZhg : (List.range' 0 512).flatMap expandCols = aZb7 := by decide +kernel

def aZb8 : List ℕ := AZ0.codes 64 0 0x148940810204081020408102040810204081020408102040810678f0336782990c60f0c12244653c0463401d830211ec18302d01830288183060c183060c273c6

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZhh : (List.range' 512 512).flatMap expandCols = aZb8 := by decide +kernel

def aZb9 : List ℕ := AZ0.codes 27 0 0x7c0403706041010215dc4f9060c0b4060c0a2060c183060c1830291b01cd8437c5e

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZhi : (List.range' 1024 512).flatMap expandCols = aZb9 := by decide +kernel

def aZba : List ℕ := AZ0.codes 43 0 0x6a4673d81439808102040810204081020408102040810204081020408107d8f1e0c1891e3c78f0c122456b78

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZhj : (List.range' 1536 512).flatMap expandCols = aZba := by decide +kernel

def aZbb : List ℕ := AZ0.codes 33 0 0xf9f3e7c61e3c78f1e3c78f00ebac28d5818109ee1c66c1031983060c183060c180c4ac6f87c

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZhk : (List.range' 2048 512).flatMap expandCols = aZbb := by decide +kernel

def aZbc : List ℕ := AZ0.codes 23 0 0x1c6a40c082020433a89122328ce631d83060c183060c181cd848e7d6

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZhl : (List.range' 2560 512).flatMap expandCols = aZbc := by decide +kernel

def aZbd : List ℕ := AZ0.codes 22 0 0x6998147d806002ac07e3e7cf9f0678f1e3c78f1e3c050e20c18a3554

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZhm : (List.range' 3072 512).flatMap expandCols = aZbd := by decide +kernel

def aZbe : List ℕ := AZ0.codes 39 0 0x140030014403f1f02dcf1e3c78f1e3c780b8e4206b5122447d041010208086a728f067318ec183060c183060cc21de

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZhn : (List.range' 3584 512).flatMap expandCols = aZbe := by decide +kernel

def aZbf : List ℕ := AZ0.codes 21 0 0x6041010201b5a08103318c760c183060c183060312b31fcdfa50

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZho : (List.range' 4096 512).flatMap expandCols = aZbf := by decide +kernel

def aZbg : List ℕ := AZ0.codes 24 0 0x60c183060c18302f759f3e1141e3c78f1e3c78f00fe98cb61c94f3be6

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZhp : (List.range' 4608 512).flatMap expandCols = aZbg := by decide +kernel

def aZ7r : List ℕ := AZ0.codes 19 0 0xd2c1d8c075d608202041010d42270881067109122328ce6030f5d0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZf0 : (List.range' 5120 512).flatMap expandCols = aZ7r := by decide +kernel

def aZ7s : List ℕ := AZ0.codes 38 0 0x810404186a119fc48901ab80ce631d83060c183060c180f5acf9f3e7c0a503e807d0678f1e3c78f1e3c032b844

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZf1 : (List.range' 5632 512).flatMap expandCols = aZ7s := by decide +kernel

def aZ7t : List ℕ := AZ0.codes 22 0 0x16213e467319ccbeb01f8f9f3e7c1f63c78f1e3c78f1e02df00f42034a75e

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZf2 : (List.range' 6144 512).flatMap expandCols = aZ7t := by decide +kernel

def aZ7u : List ℕ := AZ0.codes 6 0 0x5ab31ac81fc019bc0ce803622e0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZf3 : (List.range' 6656 512).flatMap expandCols = aZ7u := by decide +kernel

def aZ7v : List ℕ := AZ0.codes 16 0 0x2d015805503591d7633a8370076077033a0ce80f988ca3398ce6038237c

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZf4 : (List.range' 7168 512).flatMap expandCols = aZ7v := by decide +kernel

def aZ7w : List ℕ := AZ0.codes 6 0 0x357019cc6730291b1a66039b870

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZf5 : (List.range' 7680 512).flatMap expandCols = aZ7w := by decide +kernel

def aZ7x : List ℕ := AZ0.codes 7 0 0xc7f029bf06c80347001a5b0cea03b22fa

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZf6 : (List.range' 8192 512).flatMap expandCols = aZ7x := by decide +kernel

def aZ7y : List ℕ := AZ0.codes 11 0 0x3590cf23588d627f1877c33a194c3398ce603ceac8

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZf7 : (List.range' 8704 512).flatMap expandCols = aZ7y := by decide +kernel

def aZ7z : List ℕ := AZ0.codes 9 0 0x2be067420f846519cc67302fb487f003e77cc

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZf8 : (List.range' 9216 512).flatMap expandCols = aZ7z := by decide +kernel

def aZ80 : List ℕ := AZ0.codes 13 0 0xce603daa12b007b600b100ec2710d6435903e62518d62050307e

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZf9 : (List.range' 9728 512).flatMap expandCols = aZ80 := by decide +kernel

def aZ81 : List ℕ := AZ0.codes 8 0 0x35987cc1588d6469280f3e406ae0051eb60

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZfa : (List.range' 10240 512).flatMap expandCols = aZ81 := by decide +kernel

def aZ82 : List ℕ := AZ0.codes 8 0 0x18f280cea8065e23398ce65f58ac0053e344

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZfb : (List.range' 10752 512).flatMap expandCols = aZ82 := by decide +kernel

def aZ83 : List ℕ := AZ0.codes 11 0 0x119467319cc07b540b11b4c3779bce5ba03600553cc8

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZfc : (List.range' 11264 512).flatMap expandCols = aZ83 := by decide +kernel

def aZ84 : List ℕ := AZ0.codes 10 0 0x1bc01f301c7e8d643380d6235880cdb0062d8056f848

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZfd : (List.range' 11776 512).flatMap expandCols = aZ84 := by decide +kernel

def aZ85 : List ℕ := AZ0.codes 9 0 0x9463588160b406ae03398ce65f58370058b160

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZfe : (List.range' 12288 512).flatMap expandCols = aZ85 := by decide +kernel

def aZ86 : List ℕ := AZ0.codes 10 0 0x15200dae067319cc6741bc43e602a198d6405a684c

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZff : (List.range' 12800 512).flatMap expandCols = aZ86 := by decide +kernel

def aZ87 : List ℕ := AZ0.codes 6 0 0x1fc00fe980677603b8ce805bf8d8

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZfg : (List.range' 13312 512).flatMap expandCols = aZ87 := by decide +kernel

def aZ88 : List ℕ := AZ0.codes 11 0 0xd1bc0634a33a0ce831d19ce0f988ca3398ce605db372

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZfh : (List.range' 13824 512).flatMap expandCols = aZ88 := by decide +kernel

def aZ89 : List ℕ := AZ0.codes 10 0 0x33a0ce81f300d5c067319cc07b542560e7c05f7450

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZfi : (List.range' 14336 512).flatMap expandCols = aZ89 := by decide +kernel

def aZ8a : List ℕ := AZ0.codes 6 0 0x33997d62b000c9d00a1da07171e6

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZfj : (List.range' 14848 512).flatMap expandCols = aZ8a := by decide +kernel

def aZ8b : List ℕ := AZ0.codes 8 0 0x65282c40387634900a019d007f4e072b44a

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZfk : (List.range' 15360 512).flatMap expandCols = aZ8b := by decide +kernel

def aZ8c : List ℕ := AZ0.codes 9 0 0x1f3018d70ce803b3f119467319cc07b5407472f0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZfl : (List.range' 15872 512).flatMap expandCols = aZ8c := by decide +kernel

def aZ8d : List ℕ := AZ0.codes 8 0 0x67319ccbeb2fa86b20fbc0a8d207634cc

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZfm : (List.range' 16384 512).flatMap expandCols = aZ8d := by decide +kernel

def aZ8e : List ℕ := AZ0.codes 8 0 0x3b2e34983e601af619e033a1462077e5f6

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZfn : (List.range' 16896 512).flatMap expandCols = aZ8e := by decide +kernel

def aZ8f : List ℕ := AZ0.codes 7 0 0x152055f219cc67301895816a07971d0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZfo : (List.range' 17408 512).flatMap expandCols = aZ8f := by decide +kernel

def aZ8g : List ℕ := AZ0.codes 10 0 0xeb1119467319ccbeb01d1a0d623588c7407b35e0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZfp : (List.range' 17920 512).flatMap expandCols = aZ8g := by decide +kernel

def aZ8h : List ℕ := AZ0.codes 9 0 0xd6433c1ac60f989463588160b40636e07cee40

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZfq : (List.range' 18432 512).flatMap expandCols = aZ8h := by decide +kernel

def aZ8i : List ℕ := AZ0.codes 6 0 0x297280c1f006ae03398ce607e7c5c

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZfr : (List.range' 18944 512).flatMap expandCols = aZ8i := by decide +kernel

def aZ8j : List ℕ := AZ0.codes 5 0 518056332547866524109529340

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZfs : (List.range' 19456 227).flatMap expandCols = aZ8j := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZev : aZb7 ++ (aZb8 ++ (aZb9 ++ (aZba ++ (aZbb ++ (aZbc ++ (aZbd ++ (aZbe ++ (aZbf ++ (aZbg ++ (aZ7r ++ (aZ7s ++ (aZ7t ++ (aZ7u ++ (aZ7v ++ (aZ7w ++ (aZ7x ++ (aZ7y ++ (aZ7z ++ (aZ80 ++ (aZ81 ++ (aZ82 ++ (aZ83 ++ (aZ84 ++ (aZ85 ++ (aZ86 ++ (aZ87 ++ (aZ88 ++ (aZ89 ++ (aZ8a ++ (aZ8b ++ (aZ8c ++ (aZ8d ++ (aZ8e ++ (aZ8f ++ (aZ8g ++ (aZ8h ++ (aZ8i ++ (aZ8j)))))))))))))))))))))))))))))))))))))) = aZ6e := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZ6d : enum 1 = aZ6e := by

  rw [enum_expand 0, enum_zero_eq, List.range_eq_range']

  rw [flatMap_range_append expandCols 0 512 19171, aZhg]

  rw [flatMap_range_append expandCols 512 512 18659, aZhh]

  rw [flatMap_range_append expandCols 1024 512 18147, aZhi]

  rw [flatMap_range_append expandCols 1536 512 17635, aZhj]

  rw [flatMap_range_append expandCols 2048 512 17123, aZhk]

  rw [flatMap_range_append expandCols 2560 512 16611, aZhl]

  rw [flatMap_range_append expandCols 3072 512 16099, aZhm]

  rw [flatMap_range_append expandCols 3584 512 15587, aZhn]

  rw [flatMap_range_append expandCols 4096 512 15075, aZho]

  rw [flatMap_range_append expandCols 4608 512 14563, aZhp]

  rw [flatMap_range_append expandCols 5120 512 14051, aZf0]

  rw [flatMap_range_append expandCols 5632 512 13539, aZf1]

  rw [flatMap_range_append expandCols 6144 512 13027, aZf2]

  rw [flatMap_range_append expandCols 6656 512 12515, aZf3]

  rw [flatMap_range_append expandCols 7168 512 12003, aZf4]

  rw [flatMap_range_append expandCols 7680 512 11491, aZf5]

  rw [flatMap_range_append expandCols 8192 512 10979, aZf6]

  rw [flatMap_range_append expandCols 8704 512 10467, aZf7]

  rw [flatMap_range_append expandCols 9216 512 9955, aZf8]

  rw [flatMap_range_append expandCols 9728 512 9443, aZf9]

  rw [flatMap_range_append expandCols 10240 512 8931, aZfa]

  rw [flatMap_range_append expandCols 10752 512 8419, aZfb]

  rw [flatMap_range_append expandCols 11264 512 7907, aZfc]

  rw [flatMap_range_append expandCols 11776 512 7395, aZfd]

  rw [flatMap_range_append expandCols 12288 512 6883, aZfe]

  rw [flatMap_range_append expandCols 12800 512 6371, aZff]

  rw [flatMap_range_append expandCols 13312 512 5859, aZfg]

  rw [flatMap_range_append expandCols 13824 512 5347, aZfh]

  rw [flatMap_range_append expandCols 14336 512 4835, aZfi]

  rw [flatMap_range_append expandCols 14848 512 4323, aZfj]

  rw [flatMap_range_append expandCols 15360 512 3811, aZfk]

  rw [flatMap_range_append expandCols 15872 512 3299, aZfl]

  rw [flatMap_range_append expandCols 16384 512 2787, aZfm]

  rw [flatMap_range_append expandCols 16896 512 2275, aZfn]

  rw [flatMap_range_append expandCols 17408 512 1763, aZfo]

  rw [flatMap_range_append expandCols 17920 512 1251, aZfp]

  rw [flatMap_range_append expandCols 18432 512 739, aZfq]

  rw [flatMap_range_append expandCols 18944 512 227, aZfr]

  rw [aZfs]

  exact aZev

def aZ5h : List ℕ := AZ0.codes 128 0 0x408102040810204084fdf4081380409c02045f50204e010270081128408102040810204981020408102040930204081020408138040810204081024c081020408102049810204081020409c0204081020408126040810204081020408102040810204081020408102040810204081020408100

def aZ5i : List ℕ := AZ0.codes 128 0 0x20408102042b94e040810204081020408102040810204081020408102040995603b060413e3c0204081020408102c8081020408102040a0020408102040810204081020408102040810204081020406b5fec06b5fec06078fc0810204081020408102040810204081020408102040810ae538102040810204081020408102042b9d8

def aZ5j : List ℕ := AZ0.codes 128 0 0x4c9d40810204081020408102040810204081020408102040810adb281020408102040816404081020408102050010204081020408102040810204081020408102040810273ab201ad7fb19c161ce6d8f9f3e7c61e3c78f1e3c78f00ebac28d5818109ee1c66c1031983060c183060c183ceb408102040810204081020408102040810209662f4

def aZ5k : List ℕ := AZ0.codes 128 0 0x8102040810204081020da8566c0081020408102040b20204081020408102800810204081020408102040810204081020408102040811ceb499c0e08efc63166d37b5b1f3e1141e3c78f1e3c78f024be03020808100dad0408198c63b060c183060c1832487b01020408102040810204081020408102040810204081020393601f0100dc1810404116be68

def aZ5l : List ℕ := AZ0.codes 128 0 0x215ca702040810204081020408102040810204081020408102042b6ca0408102040810205901020408102040814004081020408102040810204081020408102040810204080d6bfd80d2e160d640357419d067418ec67319cce31da1810455a80810204081020408102040810204081020408102040810ae5381020408102040810204081021956940

def aZ5m : List ℕ := AZ0.codes 128 0 0x204081020408102040810204081020408102040856d94081020408102040b202040810204081028008102040810204081020408102040810204081020408139d590b4bbce756403cec1ac86791ac46b1019d08ce86530ce63399bdca03020808109fcf83020808105c4f4183060c183060c1e75a040810204081020408102040810204081020408102218f250

def aZ5n : List ℕ := AZ0.codes 128 0 0x20408102040810204081020408102040810adb281020408102040816404081020408102050010204081020408102040810204081020408102040810239d69158981cefd0da61bbcde734906b102ab780cbc467319cc065c0a44080bbd503060c183060c183f0a810404082020b87c88cf8c0810204081020408102040810204081020408102040810ae53810229728dc

def aZ5o : List ℕ := AZ0.codes 128 0 0x2040810215ca702040810204081020408102040810204081020408102042b6ca0408102040810205901020408102040814004081020408102040810204081020408102040810204080cfed081dec067419d0072783398ce66b3b615b1c05f8b46b37e1810404089a8e004081020408102040810204081020408102040810204086d41593d020408102317f878

def aZ5p : List ℕ := AZ0.codes 128 0 0x40810215ca702040810204081020408102040810204081020408102042b6ca0408102040810205901020408102040814004081020408102040810204081020408102040810204098f9e40a478039b834900a019d007f4e3398ce6691f7168d60651e0b6edc082020410109cfc840af1ac183060c183060c1e75a0408102040810204081020408102040810239ba17e

def aZ5q : List ℕ := AZ0.codes 128 0 0x810204081020408102040810204081020408102040810ae53810204081020408102040810204081020408102040810215ca702040810204081020408102040810204081020408102044fee203a341ac46b1039f50157c867319cc064f4e0335c603029fa0810404185a56c0c183060c18306490f6020408102040810204081020408102040810241c715e

def aZ1r : List ℕ := AZ0.codes 128 0 0x8102040810204081020409ceac85a5de73ab2029bf025bf03f0e847a6802ed800daf03020808108c2882ba4007329060c183060c183079d6810204081020408102040810204081020408102040810215ca702040810204081020408102040810204081020408102042b94e04081020408102040810204081020408102040810204080d6bfd80d395f01d4f4af36815d230291b060449f6bfe

def aZ1s : List ℕ := AZ0.codes 128 0 0x810204081020408102040810204085729c0810204081020408102040810204081020408102040811ceb48ac4c0efc600b8bb22b129178d82ba7c0d66a060c183060c1832487b010204081020408102040810204081020408102040810215ca702040810204081020408102040810204081020408102042b94e040810204081020408102599add2

def aZ1t : List ℕ := AZ0.codes 128 0 0x10204081020408102040810204081020408102040810ae53810204081020408102040810204081020408102040810215ca70204081020408102040810204081020408102040810204067f6841b4f46b3b61689805ccd46b37e181040408463782b2b402040810204081020408102040810204081020408102042b94e0408102040810261d36fe

def aZ1u : List ℕ := AZ0.codes 128 0 0x204081020408113fb88477e006277a02e7620d6a204b7e85cdc457ff061d7d060c183060c1832487b010204081020408102040810204081020408102040810215ca702040810204081020408102040810204081020408102042b94e04081020408102040810204081020408102040810204098f9e41f87263fbb0291e16e8273fc0b9b981cd844ba663182d1da3706f8d4183060c183060c1e75a6b0e072

def aZ1v : List ℕ := AZ0.codes 128 0 0x81020408102040810204081020408102042b94e04081020408102040810204081020408102040810204098f9e40a4782ddbe0bcd40bd2b84e7f857f712183f8ff7800810204081020408102040810204081020408102040810ae53810204081020408102040810204081020408102040810215ca702040810204081020408102040810279d2cd0

def aZ1w : List ℕ := AZ0.codes 128 0 0x408102040810204081020408102040810215ca702040810204081020408102040810204081020408102042b94e04081020408102040810204081020408102040810204089fdc40bb60290aa0bcf301cd84aa47e1736d15fb185ccb0834683b46e18cb083060c183060c183ceb40810204081020408102040810204081020408102040810ae5381020408101830b64c

def aZ1x : List ℕ := AZ0.codes 128 0 0x1020408102040810204081019fda106d3d1aced8868ca2d57304a3606041010226a38010204081020408102040810204081020408102040810215ca702040810204081020408102040810204081020408102042b94e04081020408102040810204081020408102040810204085738c2f4480d6a23cff805cdac3a9c025d330187ab0060c183060c1832487b010204081018b43f70

def aZ1y : List ℕ := AZ0.codes 128 0 0x10204081020408102040810204085729c08102040810204081020408102040810204081020408131f3c83f0e43266e4fee022b1219cdd82af442b9e20399483060c183060c183ceb40810204081020408102040810204081020408102040810ae53810204081020408102040810204081020408102040810215ca7020408102040810204081019b0abe2

def aZ1z : List ℕ := AZ0.codes 128 0 0x1020408102040810204081020408102040810ae53810204081020408102040810204081020408102040810215ca702040810204081020408102040810204081020408102044fee211df81f8741bdccceaef22ba2006b3503060c183060c19243d80810204081020408102040810204081020408102040810ae53810204081020408101a34354c

def aZ20 : List ℕ := AZ0.codes 128 0 0x102040810204081020408102040810227f7113fb808efc4f694a2d035039b09461a8b7ef20c183060c183060f3ad02040810204081020408102040810204081020408102042b94e04081020408102040810204081020408102040810204085729c08102040810204081020408102040810204081020408131f3c926688564e40523c299bb0affdc2f4ce6b3f8020408101ab7be7a

def aZ21 : List ℕ := AZ0.codes 128 0 0x81020408102040810204081020408102040810215ca7020408102040810204081020408102040810204081020473ad2031e038fb30b41cc1ad440316cda23176060c183060c1832487b010204081020408102040810204081020408102040810215ca702040810204081020408102040810204081020408102042b94e04081020408101bb42af4

def aZ22 : List ℕ := AZ0.codes 128 0 0xef4f8e354a0c183060c183060f3ad02040810204081020408102040810204081020408102042b94e04081020408102040810204081020408102040810204085729c08102040810204081020408102040810204081020408113fb89649805acd41576601990b53cecffe4804081020408102040810204081020408102040810204085729c08101c37b462

def aZ23 : List ℕ := AZ0.codes 101 0 0x16b73035a88974cc61db53adb08df288183060c183060c921ec04081020408102040810204081020408102040810204085729c0810204081020408102040810204081020408102040810ae53810204081020408102040810204081020408102040810213fb9168980b5aa00e6c225d3301d13aa6a

def aZ6f : List ℕ := aZ5h ++ aZ5i ++ aZ5j ++ aZ5k ++ aZ5l ++ aZ5m ++ aZ5n ++ aZ5o ++ aZ5p ++ aZ5q ++ aZ1r ++ aZ1s ++ aZ1t ++ aZ1u ++ aZ1v ++ aZ1w ++ aZ1x ++ aZ1y ++ aZ1z ++ aZ20 ++ aZ21 ++ aZ22 ++ aZ23


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZft : aZ6f = aZ5h ++ aZ5i ++ aZ5j ++ aZ5k ++ aZ5l ++ aZ5m ++ aZ5n ++ aZ5o ++ aZ5p ++ aZ5q ++ aZ1r ++ aZ1s ++ aZ1t ++ aZ1u ++ aZ1v ++ aZ1w ++ aZ1x ++ aZ1y ++ aZ1z ++ aZ20 ++ aZ21 ++ aZ22 ++ aZ23 := rfl

def aZ4v : List ℕ := AZ0.codes 218 0 0x81020408102040b202040810204081028008102040810204081020408102040810204081020408101ad7fb01ad7fb0181e3f02040810204081020408102040810204081020408102042b94e04081020408102040810204081020408102040810204084fdf4081380409c02045f50204e010270081128408102040810204981020408102040930204081020408138040810204081024c081020408102049810204081020409c0204081020408126040810204081020408102040810204081020408102040810204081020408100

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZhq : aZ5b.flatMap expandCols = aZ4v := by decide +kernel

def aZ4w : List ℕ := AZ0.codes 272 0 0x102040810204081400408102040810204081020408102040810204081020408e75a4ce070477e318b369bdad8f9f08a0f1e3c78f1e3c78125f018104040806d682040cc631d83060c183060c19243d808102040810204081020408102040810204081020408101c9b00f80806e0c08202041327502040810204081020408102040810204081020408102042b6ca040810204081020590102040810204081400408102040810204081020408102040810204081020409ceac806b5fec67058739b63e7cf9f1878f1e3c78f1e3c03aeb0a356060427b8719b040c660c183060c183060f3ad02040810204081020408102040810204081020408102042b94e040810204081020408102040810204081020408102040995603b06040936f52

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZhr : aZ5c.flatMap expandCols = aZ4w := by decide +kernel

def aZ4x : List ℕ := AZ0.codes 413 0 0x2b27a040810204081020408102040810204081020408102040856d94081020408102040b20204081020408102800810204081020408102040810204081020408102040811ceb48ac4c0e77e86d30dde6f39a483588155bc065e23398ce6032e05220405dea8183060c183060c1f854082020410105c3e4467c604081020408102040810204081020408102040810204085729c0810204081020408102040810204081020408102040810adb281020408102040816404081020408102050010204081020408102040810204081020408102040810273ab2169779ceac8079d83590cf23588d62033a119d0ca619cc67337b9406041010213f9f0604101020b89e83060c183060c183ceb40810204081020408102040810204081020408102040810ae53810204081020408102040810204081020408102040810215b650204081020408102c8081020408102040a0020408102040810204081020408102040810204081020406b5fec06970b06b201aba0ce833a0c763398ce6718ed0c0822ad404081020408102040810204081020408102040810204085729c08102040810204081020408102040810204081020408106d42b36004081020408102192b24e

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZhs : aZ5d.flatMap expandCols = aZ4x := by decide +kernel

def aZ4y : List ℕ := AZ0.codes 486 0 0x8f4d005db001b5e060410102118510574800e6520c183060c183060f3ad02040810204081020408102040810204081020408102042b94e04081020408102040810204081020408102040810204085729c08102040810204081020408102040810204081020408101ad7fb01a72be03a9e95e6d02ba46052360c0822ad404081020408102040810204081020408102040810204085729c0810204081020408102040810204081020408102040810ae53810204081020408102040810204081020408102040810227f7101d1a0d6235881cfa80abe43398ce60327a7019ae301814fd04082020c2d2b6060c183060c1832487b010204081020408102040810204081020408102040810215ca702040810204081020408102040810204081020408102042b6ca0408102040810205901020408102040814004081020408102040810204081020408102040810204098f9e40a478039b834900a019d007f4e3398ce6691f7168d60651e0b6edc082020410109cfc840af1ac183060c183060c1e75a04081020408102040810204081020408102040810204085729c0810204081020408102040810204081020408102040810adb2810204081020408164040810204081020500102040810204081020408102040810204081020408102033fb42077b019d067401c9e0ce63399aced856c7017e2d1acdf86041010226a38010204081020408102040810204081020408102040810231ab1d0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZht : aZ5e.flatMap expandCols = aZ4y := by decide +kernel

def aZ4z : List ℕ := AZ0.codes 925 0 0x810204081020408102040810204081020408102040810ae53810204081020408102040810204081020408102040810263e7907e1c864cdc9fdc045624339bb055e88573c407329060c183060c183079d6810204081020408102040810204081020408102040810215ca702040810204081020408102040810204081020408102042b94e04081020408102040810204081020408102040810204080cfed08369e8d676c4346516ab98251b0302080811351c00810204081020408102040810204081020408102040810ae53810204081020408102040810204081020408102040810215ca702040810204081020408102040810204081020408102042b9c617a2406b511e7fc02e6d61d4e012e9980c3d5803060c183060c19243d80810204081020408102040810204081020408102040810ae53810204081020408102040810204081020408102040810215ca702040810204081020408102040810204081020408102044fee205db01485505e7980e6c25523f0b9b68afd8c2e65841a341da370c6584183060c183060c1e75a04081020408102040810204081020408102040810204085729c0810204081020408102040810204081020408102040810ae53810204081020408102040810204081020408102040810263e790291e0b76f82f3502f4ae139fe15fdc4860fe3fde002040810204081020408102040810204081020408102042b94e04081020408102040810204081020408102040810204085729c08102040810204081020408102040810204081020408113fb88477e006277a02e7620d6a204b7e85cdc457ff061d7d060c183060c1832487b010204081020408102040810204081020408102040810215ca702040810204081020408102040810204081020408102042b94e04081020408102040810204081020408102040810204098f9e41f87263fbb0291e16e8273fc0b9b981cd844ba663182d1da3706f8d4183060c183060c1e75a04081020408102040810204081020408102040810204085729c0810204081020408102040810204081020408102040810ae538102040810204081020408102040810204081020408102033fb420da7a359db0b44c02e66a359bf0c0820204231bc1595a010204081020408102040810204081020408102040810215ca702040810204081020408102040810204081020408102042b94e0408102040810204081020408102040810204081020408e75a45626077e3005c5d9158948bc6c15d3e06b3503060c183060c19243d80810204081020408102040810204081020408102040810ae53810204081020408102040810204081020408102040810215ca70204081020408102040810204081020408102040810204e75642d2ef39d59014df812df8555a85c

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZhu : aZ5f.flatMap expandCols = aZ4z := by decide +kernel

def aZ50 : List ℕ := AZ0.codes 603 0 0x16b73035a88974cc61db53adb08df288183060c183060c921ec04081020408102040810204081020408102040810204085729c0810204081020408102040810204081020408102040810ae53810204081020408102040810204081020408102040810213fb9168980b5aa00e6c225d330187ae81de9f1c6a94183060c183060c1e75a04081020408102040810204081020408102040810204085729c0810204081020408102040810204081020408102040810ae53810204081020408102040810204081020408102040810227f712c9300b59a82aecc033216a79d9ffc900810204081020408102040810204081020408102040810ae53810204081020408102040810204081020408102040810215ca7020408102040810204081020408102040810204081020473ad2031e038fb30b41cc1ad440316cda23176060c183060c1832487b010204081020408102040810204081020408102040810215ca702040810204081020408102040810204081020408102042b94e04081020408102040810204081020408102040810204089fdc44fee023bf13da528b40d40e6c25186a2dfbc83060c183060c183ceb40810204081020408102040810204081020408102040810ae53810204081020408102040810204081020408102040810215ca70204081020408102040810204081020408102040810204c7cf2499a2159390148f0a66ec2bff70bd339acfe00810204081020408102040810204081020408102040810ae53810204081020408102040810204081020408102040810215ca702040810204081020408102040810204081020408102044fee211df81f8741bdccceaef22ba2006b3503060c183060c19243d808102040810204081020408102040810204081020408101a36ee6c

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZhv : aZ5g.flatMap expandCols = aZ50 := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZew : aZ4v ++ aZ4w ++ aZ4x ++ aZ4y ++ aZ4z ++ aZ50 = aZ6f := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZcx : (aZ5b ++ aZ5c ++ aZ5d ++ aZ5e ++ aZ5f ++ aZ5g).flatMap expandCols = aZ4v ++ aZ4w ++ aZ4x ++ aZ4y ++ aZ4z ++ aZ50 :=
  (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols aZhq aZhr) aZhs) aZht) aZhu) aZhv)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZe8 : enum 2 = aZ6f :=
  ((congrArg enum (show 1+1 = 2 from by decide)).symm).trans
    (enum_succ_eq 1 aZ6e (aZ5b ++ aZ5c ++ aZ5d ++ aZ5e ++ aZ5f ++ aZ5g) (aZ4v ++ aZ4w ++ aZ4x ++ aZ4y ++ aZ4z ++ aZ50) aZ6f
      aZ6d aZez aZcx aZew)

def aZ5r : List ℕ := AZ0.codes 128 0 0x408102040810204084fdf4081380409c02045f50204e010270081128408102040810204981020408102040930204081020408138040810204081024c081020408102049810204081020409c0204081020408126040810204081020408102040810204081020408102040810204081020408100

def aZ5s : List ℕ := AZ0.codes 128 0 0x408102497ed7e040810204081020408102040810204081020408102040925fb5f8102040810204081020408102040810204081020408102376235a7cf845078f1e3c78f1e3c098eb467cf9f3e30f1e3c78f1e3c78126fafc0810204081020408102040810204081020408102040810ae538102040810204081020408102042b9d8

def aZ5t : List ℕ := AZ0.codes 128 0 0xf1e159d7810204081020408102040810204081020408102040810265580ec181024dadb81020408102040930204081020408126040810204081027008102040810204981020408102040930204081020408138040810204081024c081020408102040810204081020408102040810204081020408101db7a9e0

def aZ5u : List ℕ := AZ0.codes 128 0 0x67338c7686041156a02040810204081020408102040810204081020408102042b94e040810204081020408102040810204081020408102040836a159b00204081020408102c8081020408102040a002040810204081020408102040810204081020408102040e1c99cf9f08a0f1e3c78f1e3c78131d68cf9f3e7c61e3c78f1e01e507c40

def aZ5v : List ℕ := AZ0.codes 128 0 0x10204981020408102040930204081020408138040810204081024c08102040810204081020408102040810204081020408102040810204081023153e58040810204081020408102040810204081020408102040925fb5f810204081020408102040810204081020408102040810215c34f6315316835900d5d067419d063b01f70227e

def aZ5w : List ℕ := AZ0.codes 128 0 0x20408102040a002040810204081020408102040810204081020408102043e6e7e8f9f08a0f1e3c78f1e3c78aaef004081020408102040810204081020408102040810204080e4d807c0403706041010203ef3bf3e7cf9f1878f1e3c78f1e3c098ed52040810204081024c081020408102049810204081020409c020408103b5f35d4

def aZ5x : List ℕ := AZ0.codes 128 0 0x810204081020408102040810204081022b869ec1dfa3d20408102040810204081020408102040810204081020408552db98bd989b01dec067419d0072783398ce603c63741810404089a8e004081020408102040810204081020408102040810204086d41593d02040810204081020408102040810204081020408102042b6ca040810204081020590103e74737a

def aZ5y : List ℕ := AZ0.codes 128 0 0xf1e3c78f0263ad19f3e7cf8c3c78f1e3c78f1e02e770804c19b30204081020408126040810204081024c08102040810204e010204081020409302040810204081260408102040810270081020408102049810204081020408102040810204081020408102040810204081020408102043255de4081020408104f942e44

def aZ5z : List ℕ := AZ0.codes 128 0 0x81020408102497ed7e04081020408102040810204081020408102040810204091c5cf0977bc42ba46157a802040810204081020408102040810204081020408102042b94e04081020408102040810204081020408102040810204085729c08102040810204081020408102040810204081020408117ef0380c080f0c5b4f9f08a0f1e05a38a1d6

def aZ60 : List ℕ := AZ0.codes 128 0 0x10204081020408102070e4ce7cf845078f1e3c78f1e3c098eb467cf9f3e30f1e3c78f1e3c78131daa408102040810204981020408102040930204081020408138040810204081024c081020408102049810204081020409c02040810204081260408102040810204081020408102040810204081020408106ebe66e8

def aZ2h : List ℕ := AZ0.codes 128 0 0x1595a010204081020408102040810204081020408102040810215ca702040810204081020408102040810204081020408102042b94e0408102040810204081020408102040810204081020408bd989506041010208b5f200c082020409aea66040810204081020590102040810204081400408102040810204081020408107850f654

def aZ2i : List ℕ := AZ0.codes 128 0 0x8102040930204081020408126040810204081027008102040810204981020408102040930204081020408138040810204081024c08102040810204081020408102040810204081020408102040810204081023153e5804081020408102040810204081020408102040810204084d6eb18c54fb31df8c05a2601733507cfe73e6

def aZ2j : List ℕ := AZ0.codes 128 0 0x408102040810204081020408102047f4d4d04027683081020408102040816404081020408102050010204081020408102040810204081020408102040810207472d20820204101026acb701020408102040810204081020408102040810204081020f46df27cf845078f1e3c78f1e3c098eb467cf9f3e30f1e3c78f1e3c78131daa408108c75f44e

def aZ2k : List ℕ := AZ0.codes 128 0 0x408102040810204081020408102040810204081020408102040810c95779020408102040810204081020408102040810204081020423c78ec62bc6885bb7c179a817a5700e09f60ff7800810204081020408102040810204081020408102040810ae53810204081020408102040810204081020408102040810215ca70204081020408109c12fd50

def aZ2l : List ℕ := AZ0.codes 128 0 0x81020408102040810204081020408102040810204085cecbb86041010210938263e7c2283c78f1e3c78f1e05cde0810097776e7cf9f3e30f1e3c78f1e3c78131daa408102040810204981020408102040930204081020408138040810204081024c081020408102049810204081020409c0204081020408126040810aa1d7ac4

def aZ2m : List ℕ := AZ0.codes 128 0 0x204081024c081020408102040810204081020408102040810204081020408102040810243af95203cefd0558ec02040810204081020408102040810204081020408102042b94e04081020408102040810204081020408102040810204085729c08102040810204081020408102040810204081020408116bb326098372a0581caf0aeb5686a

def aZ2n : List ℕ := AZ0.codes 128 0 0x408102040810205901020408102040814004081020408102040810204081020408102040810204081c39339f3e1141e3c78f1e3c78f0263ad19f3e7cf8c3c78f1e3c78f1e04c76a90204081020408126040810204081024c08102040810204e0102040810204093020408102040812604081020408102700810bfd524d2

def aZ2o : List ℕ := AZ0.codes 128 0 0x408ac3af71cefd0aeb642bff70bd339acfe00810204081020408102040810204081020408102040810ae53810204081020408102040810204081020408102040810215ca7020408102040810204081020408102040810204081020457fcff826a6c98165deec081020408102040810204081020408102040810204081139797f04101020808223ec904080ca7ab76c

def aZ2p : List ℕ := AZ0.codes 128 0 0x102040810f9b9fa3e7c2283c78f1e3c78f1e04c75a33e7cf9f1878f1e3c78f1e3c098ed52040810204081024c081020408102049810204081020409c0204081020408126040810204081024c08102040810204e0102040810204093020408102040810204081020408102040810204081020408102040810dd7cad76

def aZ2q : List ℕ := AZ0.codes 128 0 0x5729c0810204081020408102040810204081020408102040810ae5381020408102040810204081020408102040810204081023f267f00b5a5ce0408102040810204081020408102040810204081020408dc8cd382041010609adbe60204081020408102c8081020408102040a0020408102040810204081020408102040810e891ec48

def aZ2r : List ℕ := AZ0.codes 128 0 0x4081020408126040810204081024c08102040810204e0102040810204093020408102040812604081020408102700810204081020498102040810204081020408102040810204081020408102040810204081020422d7cccb24c02d66a01af7363ff92010204081020408102040810204081020408102040810f9b6fae6

def aZ2s : List ℕ := AZ0.codes 128 0 0x81020498102040810204081020408102040810204081020408102040810204081020492fdafc081020408102040810204081020408102040810204081238b9e101b3cfe02040810204081020408102040810204081020408102044acd28c131ff9ce77dc18101e18b69f3e1141e3c78f1e3c78f0263ad19f3e7cf8c3c78f1e3c78f1e04c76a90fb343aea

def aZ2t : List ℕ := AZ0.codes 128 0 0x4081020408102c8081020408102040a002040810204081020408102040810204081020408102040e1c99cf9f08a0f1e3c78f1e3c78131d68cf9f3e7c61e3c78f1e3c78f0263b548102040810204093020408102040812604081020408102700810204081020498102040810204093020408102040813804081118dbe1d2

def aZ2u : List ℕ := AZ0.codes 128 0 0x102040930204081020408138040810204081024c08102040810204081020408102040810204081020408102040810204081023153e5804081020408102040810204081020408102040810204084d6eb18c54fb31df8c007bf09808102040810204081020408102040810204081020408106c72f20f8567c0199ff026bf60604101020797eb804c7f2c01ad67f11a5e72fa

def aZ2v : List ℕ := AZ0.codes 128 0 0x40810204081020408102043b04bf03b6faa013255fc0b679e8081020408102040b20204081020408102800810204081020408102040810204081020408102040810f9b9fa3e7c2283c78f1e3c78f1e04c75a33e7cf9f1878f1e3c78f1e3c098ed52040810204081024c081020408102049810204081020409c02040810204081260408112e936c66

def aZ2w : List ℕ := AZ0.codes 128 0 0x4081024c08102040810204e010204081020409302040810204081260408102040810270081020408102049810204081020408102040810204081020408102040810204081020408102043255de408102040810204081020408102040810204081020408108f1e3b19a1d7602abb2e02040810204081020408113e30774c

def aZ2x : List ℕ := AZ0.codes 128 0 0x81020408102040810204081020408102040810204875f2a40b9e8d808102040810204081020408102040810204081020408116bb32609a7e7804dd56102040810204081020408102040810204081020408102042e765dc3020808103cdf9f047bc741f3e1141e3c78f1e3c78f0263ad19f3e7cf8c3c78f1e3c78f1e04c76a902040810204081260408114c3af770

def aZ2y : List ℕ := AZ0.codes 128 0 0xa002040810204081020408102040810204081020408102040e1c99cf9f08a0f1e3c78f1e3c78131d68cf9f3e7c61e3c78f1e3c78f0263b5481020408102040930204081020408126040810204081027008102040810204981020408102040930204081020408138040810204081024c08102040810204081169f27e50

def aZ2z : List ℕ := AZ0.codes 128 0 0x810204081020408102040810204081020408ac3af701d1c9f01020408102040810204081020408102040810204081022b1705473bf4139fe0447d9b026edf700d6bf081020408102040810204081020408102040810204081020ff25ce0408102040810204081020408102040810204081020408555d5c0656adc02f791601020408102040816404081020408116b752e7a

def aZ30 : List ℕ := AZ0.codes 128 0 0x1020408102040810204081020408102040810204087cdcfd1f3e1141e3c78f1e3c78f0263ad19f3e7cf8c3c78f1e3c78f1e04c76a90204081020408126040810204081024c08102040810204e0102040810204093020408102040812604081020408102700810204081020498102040810204081020408117f9a27e0

def aZ31 : List ℕ := AZ0.codes 128 0 0x204081020408102040810204081020408102116be6607bf0cc0408102040810204081020408102040810204081020408ec3a71026f930816cfde010204081020408102040810204081020408102040810203df8c209bb6e01347c6e0408102040810204081020408102040810204081020408a66fbd810204081020408164040810204081020500118a9f6672

def aZ32 : List ℕ := AZ0.codes 128 0 0x20408102040810204081020408102040810204086fbeb006dca369f3e1141e3c78f1e3c78f0263ad19f3e7cf8c3c78f1e3c78f1e04c76a90204081020408126040810204081024c08102040810204e0102040810204093020408102040812604081020408102700810204081020498102040810204081020408119d51b176

def aZ33 : List ℕ := AZ0.codes 128 0 0x40930204081020408126040810204081027008102040810204981020408102040930204081020408138040810204081024c08102040810204081020408102040810204081020408102040810204081022b0ebdc73bf409d32fa04f3223020408102040810204081020408102040810204081020427a71ac223ecd84b17cf80811a9d97f6c

def aZ34 : List ℕ := AZ0.codes 128 0 0x102040810204081020408102040810204478f1d437fdbf41374db40810204081020408102040810204081020408102040810de32340cad5b00aafdb90204081020408102c8081020408102040a002040810204081020408102040810204081020408102040e1c99cf9f08a0f1e3c78f1e3c78131d68cf9f3e7c61e3c78f1e3c78f0263b548102040811baf93e7a

def aZ35 : List ℕ := AZ0.codes 128 0 0x3c78f0263ad19f3e7cf8c3c78f1e3c78f1e04c76a90204081020408126040810204081024c08102040810204e0102040810204093020408102040812604081020408102700810204081020498102040810204081020408102040810204081020408102040810204081020422d7ccc0667fc022e7ee013ce2c006b5f8408102040811cd9ba652

def aZ36 : List ℕ := AZ0.codes 128 0 0x204081020408102040810204081020467771fc13768e41a1409c08102040810204081020408102040810204081020408107f92e70204081020408102040810204081020408102040810204731c9f0081020408102040b20204081020408102800810204081020408102040810204081020408102040810f9b9fa3e7c2283c78f1e1d9d2a852

def aZ37 : List ℕ := AZ0.codes 128 0 0xf1e3c78131d68cf9f3e7c61e3c78f1e3c78f0263b5481020408102040930204081020408126040810204081027008102040810204981020408102040930204081020408138040810204081024c0810204081020408102040810204081020408102040810204081020408102098f17409e7e4605b3f780408102040811ecd5bf4c

def aZ38 : List ℕ := AZ0.codes 128 0 0x102049810204081020409c0204081020408126040810204081020408102040810204081020408102040810204081020408121d7ca902e7a3602040810204081020408102040810204081020408102045aecc983a14ee408102040810204081020408102040810204081020408109b71bb01e77bc0c0820204212704c7cf845078f1e1ef7a3264

def aZ39 : List ℕ := AZ0.codes 128 0 0x20408102040810204081023506e72131efca035acfe0408102040810205901020408102040814004081020408102040810204081020408102040810204081c39339f3e1141e3c78f1e3c78f0263ad19f3e7cf8c3c78f1e3c78f1e04c76a90204081020408126040810204081024c08102040810204e0102040810204093020408120bfff9d4

def aZ3a : List ℕ := AZ0.codes 128 0 0x81024c08102040810204e01020408102040930204081020408126040810204081027008102040810204981020408102040810204081020408102040810204081020408102040810204561d7b80e8e4f808102040810204081020408102040810204081020408105935ba10ebe640ec12e102040810204081020408121a1a7556

def aZ3b : List ℕ := AZ0.codes 128 0 0x8102040810204081020436357905ecc3ec08102040810204081020408102040810204081020408118d58eb098fe3802d9e7a0204081020408102c8081020408102040a002040810204081020408102040810204081020408102043e6e7e8f9f08a0f1e3c78f1e3c78131d68cf9f3e7c61e3c78f1e3c78f0263b5481020408102040930204081229b7a4de

def aZ3c : List ℕ := AZ0.codes 128 0 0x3e7cf9f1878f1e3c78f1e3c098ed52040810204081024c081020408102049810204081020409c0204081020408126040810204081024c08102040810204e01020408102040930204081020408102040810204081020408102040810204081020408102040845af9981efc330102040810204081020408123ddc7c42

def aZ3d : List ℕ := AZ0.codes 128 0 0x40930204081020408138040810204081024c08102040810204081020408102040810204081020408102040810204081022b0ebdc1f721e2040810204081020408102040810204081020408102040847b83b9cefd046c71e8268f7e808102040810204081020408102040810204081020408104f563616bbb773e7c2283c78f1e3c78f1e24890ecfa

def aZ3e : List ℕ := AZ0.codes 128 0 0x8102040810204081020408124bf57d0204081020408102c8081020408102040a002040810204081020408102040810204081020408102040e1c99cf9f08a0f1e3c78f1e3c78131d68cf9f3e7c61e3c78f1e3c78f0263b5481020408102040930204081020408126040810204081027008102040810204981020408125d16b6d4

def aZ3f : List ℕ := AZ0.codes 128 0 0x102049810204081020409c0204081020408126040810204081024c08102040810204e01020408102040930204081020408102040810204081020408102040810204081020408102040845af99845af9903df873810204081020408102040810204081020408102040810233db4ee134a94e035afc2040810204081020408126b31325a

def aZ3g : List ℕ := AZ0.codes 128 0 0x2040810204081020408efca4620f4802696be80b67ef00810204081020408102040810204081020408102040811da3b76079ba270204081020408102c8081020408102040a002040810204081020408102040810204081020408102043e6e7e8f9f08a0f1e3c78f1e3c78131d68cf9f3e7c61e3c78f1e3c78f0263b548102040810204093020408127abe61e0

def aZ3h : List ℕ := AZ0.codes 128 0 0x1f3e7cf8c3c78f1e3c78f1e04c76a90204081020408126040810204081024c08102040810204e010204081020409302040810204081260408102040810270081020408102049810204081020408102040810204081020408102040810204081020408102043255de408102040810204081020408128ef33942

def aZ3i : List ℕ := AZ0.codes 128 0 0x2040930204081020408138040810204081024c0810204081020408102040810204081020408102040810204081020408102116be66259f9e01373578040810204081020408102040810204081020408102040825aa7910458f6810204081020408102040810204081020408102040810233ab11afd6fc3e7c2283c78f1e3c78f1e29997a9fc

def aZ3j : List ℕ := AZ0.codes 128 0 0x8102040810204081020408102497eafa0408102040810205901020408102040814004081020408102040810204081020408102040810204081c39339f3e1141e3c78f1e3c78f0263ad19f3e7cf8c3c78f1e3c78f1e04c76a90204081020408126040810204081024c08102040810204e010204081020409302040812ae1d73d8

def aZ3k : List ℕ := AZ0.codes 128 0 0x1020408126040810204081027008102040810204981020408102040810204081020408102040810204081020408102040810204126dea8269f9e026ec5a406b5f8408102040810204081020408102040810204081020408107f92e70204081020408102040810204081020408102040810204731cef8081020408102040812bc37ef5e

def aZ3l : List ℕ := AZ0.codes 128 0 0x1020408102040810204081020408c70ff485eeada0102040810204081640408102040810205001020408102040810204081020408102040810204081021f373f47cf845078f1e3c78f1e3c098eb467cf9f3e30f1e3c78f1e3c78131daa408102040810204981020408102040930204081020408138040810204081024c0812cbd4fd72

def aZ3m : List ℕ := AZ0.codes 66 0 0x4ddbde016cfde01020408102040810204081020408102040810204081021fe2bd00408102040810204081020408102040810204081020408a6785e81020408102040812db72285c

def aZ6g : List ℕ := aZ5r ++ aZ5s ++ aZ5t ++ aZ5u ++ aZ5v ++ aZ5w ++ aZ5x ++ aZ5y ++ aZ5z ++ aZ60 ++ aZ2h ++ aZ2i ++ aZ2j ++ aZ2k ++ aZ2l ++ aZ2m ++ aZ2n ++ aZ2o ++ aZ2p ++ aZ2q ++ aZ2r ++ aZ2s ++ aZ2t ++ aZ2u ++ aZ2v ++ aZ2w ++ aZ2x ++ aZ2y ++ aZ2z ++ aZ30 ++ aZ31 ++ aZ32 ++ aZ33 ++ aZ34 ++ aZ35 ++ aZ36 ++ aZ37 ++ aZ38 ++ aZ39 ++ aZ3a ++ aZ3b ++ aZ3c ++ aZ3d ++ aZ3e ++ aZ3f ++ aZ3g ++ aZ3h ++ aZ3i ++ aZ3j ++ aZ3k ++ aZ3l ++ aZ3m


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZfu : aZ6g = aZ5r ++ aZ5s ++ aZ5t ++ aZ5u ++ aZ5v ++ aZ5w ++ aZ5x ++ aZ5y ++ aZ5z ++ aZ60 ++ aZ2h ++ aZ2i ++ aZ2j ++ aZ2k ++ aZ2l ++ aZ2m ++ aZ2n ++ aZ2o ++ aZ2p ++ aZ2q ++ aZ2r ++ aZ2s ++ aZ2t ++ aZ2u ++ aZ2v ++ aZ2w ++ aZ2x ++ aZ2y ++ aZ2z ++ aZ30 ++ aZ31 ++ aZ32 ++ aZ33 ++ aZ34 ++ aZ35 ++ aZ36 ++ aZ37 ++ aZ38 ++ aZ39 ++ aZ3a ++ aZ3b ++ aZ3c ++ aZ3d ++ aZ3e ++ aZ3f ++ aZ3g ++ aZ3h ++ aZ3i ++ aZ3j ++ aZ3k ++ aZ3l ++ aZ3m := rfl

def aZ51 : List ℕ := AZ0.codes 182 0 0xf8c3c78f1e3c78f1e049bebf02040810204081020408102040810204081020408102042b94e04081020408102040810204081020408102040810204084fdf4081380409c02045f50204e010270081128408102040810204981020408102040930204081020408138040810204081024c081020408102049810204081020409c0204081020408126040810204081020408102040810204081020408102040810204081020408100

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZhw : aZ5h.flatMap expandCols = aZ51 := by decide +kernel

def aZ52 : List ℕ := AZ0.codes 220 0 0x1e3c78f1e3c098eb467cf9f3e30f1e3c78f1e3c785675e040810204081020408102040810204081020408102040995603b06040936b6e040810204081024c081020408102049810204081020409c0204081020408126040810204081024c08102040810204e01020408102040930204081020408102040810204081020408102040810204081020408102040925fb5f8102040810204081020408102040810204081020408102497ed7e0408102040810204081020408102040810204081020408dd88d69f3e1141e3c78f1e3c78f0263ad19f3e098f5ea

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZhx : aZ5i.flatMap expandCols = aZ52 := by decide +kernel

def aZ53 : List ℕ := AZ0.codes 290 0 0x3020808101f79df9f3e7cf8c3c78f1e3c78f1e04c76a90204081020408126040810204081024c08102040810204e0102040810204093020408102040812604081020408102700810204081020498102040810204081020408102040810204081020408102040810204081020462a7cb008102040810204081020408102040810204081020408124bf6bf02040810204081020408102040810204081020408102042b869ec62a62d06b201aba0ce833a0c763398ce6718ed0c0822ad404081020408102040810204081020408102040810204085729c08102040810204081020408102040810204081020408106d42b3600408102040810205901020408102040814004081020408102040810204081020408102040810204081c39339f3e1141e01ed96ee6

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZhy : aZ5j.flatMap expandCols = aZ53 := by decide +kernel

def aZ54 : List ℕ := AZ0.codes 324 0 0x3e7c61e3c78f1e3c78f0173b840260cd981020408102040930204081020408126040810204081027008102040810204981020408102040930204081020408138040810204081024c0810204081020408102040810204081020408102040810204081020408102192aef20408102040810204081020408102040810204081020408ae1a7b077e8f48102040810204081020408102040810204081020408102154b6e62f6626c077b019d067401c9e0ce633980f18dd06041010226a3801020408102040810204081020408102040810204081021b50564f40810204081020408102040810204081020408102040810adb28102040810204081640408102040810205001020408102040810204081020408102040810204081021f373f47cf845078f1e3c78f1e3c5577802040810204081020408102040810204081020408102040726c03e0203c75f2cc

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZhz : aZ5k.flatMap expandCols = aZ54 := by decide +kernel

def aZ55 : List ℕ := AZ0.codes 243 0 0xf0263ad19f3e7cf8c3c78f1e3c78f1e04c76a90204081020408126040810204081024c08102040810204e0102040810204093020408102040812604081020408102700810204081020498102040810204081020408102040810204081020408102040810204081020492fdafc081020408102040810204081020408102040810204081238b9e12ef7885748c2af5004081020408102040810204081020408102040810204085729c0810204081020408102040810204081020408102040810ae5381020408102040810204081020408102040810204081022fde07018101e18b69f3e1141e3c78f1e3c78f0263ad19f0599fb36a

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZi0 : aZ5l.flatMap expandCols = aZ55 := by decide +kernel

def aZ56 : List ℕ := AZ0.codes 294 0 0xf9f3e7c61e3c78f1e3c78f0263b5481020408102040930204081020408126040810204081027008102040810204981020408102040930204081020408138040810204081024c08102040810204081020408102040810204081020408102040810204081023153e5804081020408102040810204081020408102040810204084d6eb18c54fb31df8c05a260173352bdd58acad00810204081020408102040810204081020408102040810ae53810204081020408102040810204081020408102040810215ca702040810204081020408102040810204081020408102045ecc4a830208081045af9006041010204d75330204081020408102c8081020408102040a002040810204081020408102040810204081020408102040e1c99cf9f08a0f1e3c78f1e06ff0297c

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZi1 : aZ5m.flatMap expandCols = aZ56 := by decide +kernel

def aZ57 : List ℕ := AZ0.codes 320 0 0x3e7cf9f1878f1e3c78f1e3c098ed52040810204081024c081020408102049810204081020409c0204081020408126040810204081024c08102040810204e01020408102040930204081020408102040810204081020408102040810204081020408102040864abbc810204081020408102040810204081020408102040810211e3c76315e3442ddbe0bcd40bd2b80704fb07fbc004081020408102040810204081020408102040810204085729c0810204081020408102040810204081020408102040810ae5381020408102040810204081020408102040810204081023fa6a682013b4184081020408102040b202040810204081028008102040810204081020408102040810204081020408103a39690410102080813565b808102040810204081020408102040810204081020408107a36f93e7c2283c78f1e3c78f1e08d97b25a

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZi2 : aZ5n.flatMap expandCols = aZ57 := by decide +kernel

def aZ58 : List ℕ := AZ0.codes 252 0 0x78f1e3c78131d68cf9f3e7c61e3c78f1e3c78f0263b5481020408102040930204081020408126040810204081027008102040810204981020408102040930204081020408138040810204081024c081020408102040810204081020408102040810204081020408102040810243af95203cefd0558ec02040810204081020408102040810204081020408102042b94e04081020408102040810204081020408102040810204085729c08102040810204081020408102040810204081020408116bb326098372a0581caf02040810204081020408102040810204081020408102042e765dc302080810849c131f3e1141e3c78f1e3c78f02e6f04080ab3de858

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZi3 : aZ5o.flatMap expandCols = aZ58 := by decide +kernel

def aZ59 : List ℕ := AZ0.codes 294 0 0x3c78f1e04c75a33e7cf9f1878f1e3c78f1e3c098ed52040810204081024c081020408102049810204081020409c0204081020408126040810204081024c08102040810204e010204081020409302040810204081020408102040810204081020408102040810204081020408ac3af71cefd0aeb642bff70bd339acfe00810204081020408102040810204081020408102040810ae53810204081020408102040810204081020408102040810215ca7020408102040810204081020408102040810204081020457fcff826a6c98165deec081020408102040810204081020408102040810204081139797f04101020808223ec9040809990ba0204081020408102c8081020408102040a002040810204081020408102040810204081020408102040e1c99cf9f08a0f1e0c8f6e86e

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZi4 : aZ5p.flatMap expandCols = aZ59 := by decide +kernel

def aZ5a : List ℕ := AZ0.codes 296 0 0x3e7c2283c78f1e3c78f1e04c75a33e7cf9f1878f1e3c78f1e3c098ed52040810204081024c081020408102049810204081020409c0204081020408126040810204081024c08102040810204e01020408102040930204081020408102040810204081020408102040810204081020408102040845af999649805acd4035ee6c7ff2402040810204081020408102040810204081020408102042b94e04081020408102040810204081020408102040810204085729c0810204081020408102040810204081020408102040811f933f805ad2e702040810204081020408102040810204081020408102046e4669c1020808304d6df30102040810204081640408102040810205001020408102040810204081020408102040810204081021f373f47cf845078f1e0de9e71c8

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZi5 : aZ5q.flatMap expandCols = aZ5a := by decide +kernel

def aZ24 : List ℕ := AZ0.codes 397 0 0x40810204081024c081020408102049810204081020409c0204081020408126040810204081024c08102040810204e010204081020409302040810204081020408102040810204081020408102040810204081020408c54f960102040810204081020408102040810204081020408102135bac63153ecc77e3001efc2602040810204081020408102040810204081020408102041b1cbc83e159f00667fc09afd81810404081e5fae0131fcb006b59fc081020408102040b202040810204081028008102040810204081020408102040810204081020408103872673e7c2283c78f1e3c78f1e04c75a33e7cf9f1878f1e3c78f1e3c098ed52040810204081024c081020408102049810204081020409c0204081020408126040810204081024c08102040810204e01020408102040930204081020408102040810204081020408102040810204081020408102040925fb5f810204081020408102040810204081020408102040810247173c203679fc0408102040810204081020408102040810204081020408959a518263ff39cefb83020fcbe6478

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZfv : aZ1r.flatMap expandCols = aZ24 := by decide +kernel

def aZ25 : List ℕ := AZ0.codes 243 0 0xf9f3e7c61e3c78f1e3c78f0263b5481020408102040930204081020408126040810204081027008102040810204981020408102040930204081020408138040810204081024c0810204081020408102040810204081020408102040810204081020408102192aef20408102040810204081020408102040810204081020408478f1d8cd0ebb0155d9701020408102040810204081020408102040810204081021d825f81db7d500992afe05b3cf40408102040810205901020408102040814004081020408102040810204081020408102040810204087cdcfd1f3e1141e3c78f1e3c78f0263ad19f3e7cf8c3c78f1e3c78f1e12f1c3b68

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZfw : aZ1s.flatMap expandCols = aZ25 := by decide +kernel

def aZ26 : List ℕ := AZ0.codes 201 0 0x3e7c2283c78f1e3c78f1e04c75a33e7cf9f1878f1e3c78f1e3c098ed52040810204081024c081020408102049810204081020409c0204081020408126040810204081024c08102040810204e0102040810204093020408102040810204081020408102040810204081020408102040810204090ebe548173d1b01020408102040810204081020408102040810204081022d7664c134fcf009baac204081020408102040810204081020408102040810204085cecbb860410102079bf3e08f78e83e7c2283c78f1e3c78f1e14d5cb5f4

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZfx : aZ1t.flatMap expandCols = aZ26 := by decide +kernel

def aZ27 : List ℕ := AZ0.codes 489 0 0x40810204081024c081020408102049810204081020409c0204081020408126040810204081024c08102040810204e01020408102040930204081020408102040810204081020408102040810204081020408102040845af9981efc3301020408102040810204081020408102040810204081023b0e9c409be4c205b3f7804081020408102040810204081020408102040810204080f7e30826edb804d1f1b8102040810204081020408102040810204081020408102299bef60408102040810205901020408102040814004081020408102040810204081020408102040810204087cdcfd1f3e1141e3c78f1e3c78f0263ad19f3e7cf8c3c78f1e3c78f1e04c76a90204081020408126040810204081024c08102040810204e01020408102040930204081020408126040810204081027008102040810204981020408102040810204081020408102040810204081020408102040810204561d7b80e8e4f8081020408102040810204081020408102040810204081158b82a39dfa09cff0223ecd81376fb806b5f8408102040810204081020408102040810204081020408107f92e702040810204081020408102040810204081020408102042aaeae032b56e017bc8b0081020408102040b202040810204081028008102040810204081020408102040810204081020408116b752d44

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZfy : aZ1u.flatMap expandCols = aZ27 := by decide +kernel

def aZ28 : List ℕ := AZ0.codes 199 0 0x7cf9f3e30f1e3c78f1e3c78131daa408102040810204981020408102040930204081020408138040810204081024c081020408102049810204081020409c0204081020408126040810204081020408102040810204081020408102040810204081020408115875ee39dfa04e997d0279911810204081020408102040810204081020408102040810213d38d6111f66c258be7c04081020408102040810204081020408102040810204086fbeb006dca369f3e1141e3c78f1e3c78f0263ad19f3e7cf8c3c78f1e3c78f1e19ddaa240

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZfz : aZ1v.flatMap expandCols = aZ28 := by decide +kernel

def aZ29 : List ℕ := AZ0.codes 244 0 0x1f3e1141e3c78f1e3c78f0263ad19f3e7cf8c3c78f1e3c78f1e04c76a90204081020408126040810204081024c08102040810204e0102040810204093020408102040812604081020408102700810204081020498102040810204081020408102040810204081020408102040810204081020422d7ccc0667fc022e7ee013ce2c006b5f8408102040810204081020408102040810204081020408111e3c750dff6fd04dd36d0204081020408102040810204081020408102040810204378c8d032b56c02abf6e4081020408102040b202040810204081028008102040810204081020408102040810204081020408103872673e7c2283c78f1e3c78f1e1bc1afccc

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZg0 : aZ1w.flatMap expandCols = aZ29 := by decide +kernel

def aZ2a : List ℕ := AZ0.codes 417 0 0x8102040810204981020408102040930204081020408138040810204081024c081020408102049810204081020409c0204081020408126040810204081020408102040810204081020408102040810204081020408121d7ca902e7a3602040810204081020408102040810204081020408102045aecc983a14ee408102040810204081020408102040810204081020408109b71bb01e77bc0c0820204212704c7cf845078f1e3c78f1e3c098eb467cf9f3e30f1e3c78f1e3c78131daa408102040810204981020408102040930204081020408138040810204081024c081020408102049810204081020409c0204081020408126040810204081020408102040810204081020408102040810204081020408104c78ba04f3f2302d9fbc020408102040810204081020408102040810204081020467771fc13768e41a1409c08102040810204081020408102040810204081020408107f92e70204081020408102040810204081020408102040810204731c9f0081020408102040b20204081020408102800810204081020408102040810204081020408102040811dbb62342

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZg1 : aZ1x.flatMap expandCols = aZ2a := by decide +kernel

def aZ2b : List ℕ := AZ0.codes 243 0 0xf9f3e7c61e3c78f1e3c78f0263b5481020408102040930204081020408126040810204081027008102040810204981020408102040930204081020408138040810204081024c08102040810204081020408102040810204081020408102040810204081022b0ebdc074727c04081020408102040810204081020408102040810204082c9add0875f32076097081020408102040810204081020408102040810204081023506e72131efca035acfe0408102040810205901020408102040814004081020408102040810204081020408102040810204081c39339f3e1141e3c78f1e3c78f0263ad19f3e7cf8c3c78f1e3c78f1e20c98e8d8

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZg2 : aZ1y.flatMap expandCols = aZ2b := by decide +kernel

def aZ2c : List ℕ := AZ0.codes 240 0 0x1f3e1141e3c78f1e3c78f0263ad19f3e7cf8c3c78f1e3c78f1e04c76a90204081020408126040810204081024c08102040810204e0102040810204093020408102040812604081020408102700810204081020498102040810204081020408102040810204081020408102040810204081020422d7ccc0f7e1980810204081020408102040810204081020408102040810d8d5e417b30fb020408102040810204081020408102040810204081020463563ac263f8e00b679e8081020408102040b20204081020408102800810204081020408102040810204081020408102040810f9b9fa3e7c2283c78f1e3c78f1e22ad96364

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZg3 : aZ1z.flatMap expandCols = aZ2c := by decide +kernel

def aZ2d : List ℕ := AZ0.codes 386 0 0x8102040810204981020408102040930204081020408138040810204081024c081020408102049810204081020409c0204081020408126040810204081020408102040810204081020408102040810204081020408108b5f3308b5f3207bf0e7020408102040810204081020408102040810204081020467b69dc269529c06b5f8408102040810204081020408102040810204081020408124bf57d0204081020408102c8081020408102040a002040810204081020408102040810204081020408102040e1c99cf9f08a0f1e3c78f1e3c78131d68cf9f3e7c61e3c78f1e3c78f0263b5481020408102040930204081020408126040810204081027008102040810204981020408102040930204081020408138040810204081024c08102040810204081020408102040810204081020408102040810204081022b0ebdc1f721e2040810204081020408102040810204081020408102040847b83b9cefd046c71e8268f7e808102040810204081020408102040810204081020408104f563624b586cd4

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZg4 : aZ20.flatMap expandCols = aZ2d := by decide +kernel

def aZ2e : List ℕ := AZ0.codes 242 0 0x1f3e7cf8c3c78f1e3c78f1e04c76a90204081020408126040810204081024c08102040810204e010204081020409302040810204081260408102040810270081020408102049810204081020408102040810204081020408102040810204081020408102043255de40810204081020408102040810204081020408102040811df948c41e9004d2d7d016cfde01020408102040810204081020408102040810204081023b476ec0f3744e0408102040810205901020408102040814004081020408102040810204081020408102040810204087cdcfd1f3e1141e3c78f1e3c78f0263ad19f3e7cf8c3c78f1e3c78f1e27b572f70

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZg5 : aZ21.flatMap expandCols = aZ2e := by decide +kernel

def aZ2f : List ℕ := AZ0.codes 267 0 0x8102040810204081020408102040810204081020408124bf57d0204081020408102c8081020408102040a002040810204081020408102040810204081020408102040e1c99cf9f08a0f1e3c78f1e3c78131d68cf9f3e7c61e3c78f1e3c78f0263b5481020408102040930204081020408126040810204081027008102040810204981020408102040930204081020408138040810204081024c0810204081020408102040810204081020408102040810204081020408102116be66259f9e01373578040810204081020408102040810204081020408102040825aa7910458f6810204081020408102040810204081020408102040810233ab11afd6fc3e7c2283c78f1e3c78f1e29997a9fc

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZg6 : aZ22.flatMap expandCols = aZ2f := by decide +kernel

def aZ2g : List ℕ := AZ0.codes 311 0 0x1376f7805b3f7804081020408102040810204081020408102040810204087f8af40102040810204081020408102040810204081020408102299e17a0408102040810204081020408102040810204081020408c70ff485eeada0102040810204081640408102040810205001020408102040810204081020408102040810204081021f373f47cf845078f1e3c78f1e3c098eb467cf9f3e30f1e3c78f1e3c78131daa408102040810204981020408102040930204081020408138040810204081024c081020408102049810204081020409c02040810204081260408102040810204081020408102040810204081020408102040810204081049b7aa09a7e7809bb16901ad7e102040810204081020408102040810204081020408102041fe4b9c0810204081020408102040810204081020408102040812bfd0b6ee

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZg7 : aZ23.flatMap expandCols = aZ2g := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZex : aZ51 ++ aZ52 ++ aZ53 ++ aZ54 ++ aZ55 ++ aZ56 ++ aZ57 ++ aZ58 ++ aZ59 ++ aZ5a ++ aZ24 ++ aZ25 ++ aZ26 ++ aZ27 ++ aZ28 ++ aZ29 ++ aZ2a ++ aZ2b ++ aZ2c ++ aZ2d ++ aZ2e ++ aZ2f ++ aZ2g = aZ6g := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZcy : (aZ5h ++ aZ5i ++ aZ5j ++ aZ5k ++ aZ5l ++ aZ5m ++ aZ5n ++ aZ5o ++ aZ5p ++ aZ5q ++ aZ1r ++ aZ1s ++ aZ1t ++ aZ1u ++ aZ1v ++ aZ1w ++ aZ1x ++ aZ1y ++ aZ1z ++ aZ20 ++ aZ21 ++ aZ22 ++ aZ23).flatMap expandCols = aZ51 ++ aZ52 ++ aZ53 ++ aZ54 ++ aZ55 ++ aZ56 ++ aZ57 ++ aZ58 ++ aZ59 ++ aZ5a ++ aZ24 ++ aZ25 ++ aZ26 ++ aZ27 ++ aZ28 ++ aZ29 ++ aZ2a ++ aZ2b ++ aZ2c ++ aZ2d ++ aZ2e ++ aZ2f ++ aZ2g :=
  (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols aZhw aZhx) aZhy) aZhz) aZi0) aZi1) aZi2) aZi3) aZi4) aZi5) aZfv) aZfw) aZfx) aZfy) aZfz) aZg0) aZg1) aZg2) aZg3) aZg4) aZg5) aZg6) aZg7)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZe9 : enum 3 = aZ6g :=
  ((congrArg enum (show 2+1 = 3 from by decide)).symm).trans
    (enum_succ_eq 2 aZ6f (aZ5h ++ aZ5i ++ aZ5j ++ aZ5k ++ aZ5l ++ aZ5m ++ aZ5n ++ aZ5o ++ aZ5p ++ aZ5q ++ aZ1r ++ aZ1s ++ aZ1t ++ aZ1u ++ aZ1v ++ aZ1w ++ aZ1x ++ aZ1y ++ aZ1z ++ aZ20 ++ aZ21 ++ aZ22 ++ aZ23) (aZ51 ++ aZ52 ++ aZ53 ++ aZ54 ++ aZ55 ++ aZ56 ++ aZ57 ++ aZ58 ++ aZ59 ++ aZ5a ++ aZ24 ++ aZ25 ++ aZ26 ++ aZ27 ++ aZ28 ++ aZ29 ++ aZ2a ++ aZ2b ++ aZ2c ++ aZ2d ++ aZ2e ++ aZ2f ++ aZ2g) aZ6g
      aZe8 aZft aZcy aZex)

def aZ1d : List ℕ := AZ0.codes 182 0 0xf8c3c78f1e3c78f1e049bebf02040810204081020408102040810204081020408102042b94e04081020408102040810204081020408102040810204084fdf4081380409c02045f50204e010270081128408102040810204981020408102040930204081020408138040810204081024c081020408102049810204081020409c0204081020408126040810204081020408102040810204081020408102040810204081020408100

def aZ1e : List ℕ := AZ0.codes 291 0 0x1020408102040930204081020408138040810204081024c08102040810204081020408102040810204081020408102040810204081021f66866c408102040810204981020408102040930204081020408138040810204081024c081020408102049810204081020409c020408102040812604081020408102040810204081020408102040810204081020408102040810fb343362040810204081024c081020408102049810204081020409c0204081020408126040810204081024c08102040810204e0102040810204093020408102040810204081020408102040810204081020408102040810204085e39783703bd80ce833a00e4f067319cc07d7bc550d640357419d067418ec67319cc078f7f969f3e1141e3c78f1e3c78f0263ad19f3e098f5ea

def aZ1f : List ℕ := AZ0.codes 102 0 0x19cc67308fb43b3e7cf9f1878f1e3c78f1e3c2b3af0204081020408102040810204081020408102040810204cab01d830201e3abe600409c0204e01022fa810270081380408942040810204081024c081020408102049810204081020409c020408102040812e97ca772

def aZ1g : List ℕ := AZ0.codes 196 0 0x10204081020408102040810204081020408102040810215ca702040810204081020408102040810204081020408102045fbc0e030203c316d3e7c2283c78f1e3c78f1e04c75a33e7cf9f1878f1e3c78f1e3c05cee100983366040810204081024c081020408102049810204081020409c0204081020408126040810204081024c08102040810204e0102040810204093020408102040810204081020408102040810204081020408102040810204080d2abb3503bd80ce833a00e4f067319cc07d7bc550d640357419d0674308dcb446

def aZ1h : List ℕ := AZ0.codes 346 0 0x10270081380408bea0409c0204e010225081020408102040930204081020408126040810204081027008102040810204981020408102040930204081020408138040810204081024c08102040810204081020408102040810204081020408102040810204081021543aecc008102040810204981020408102040930204081020408138040810204081024c081020408102049810204081020409c020408102040812604081020408102040810204081020408102040810204081020408102040810fb343362040810204081024c081020408102049810204081020409c0204081020408126040810204081024c08102040810204e010204081020409302040810204081020408102040810204081020408102040810204081020408262c3a700aa1d7a445def10ae91855ea008102040810204081020408102040810204081020408133f30a34a

def aZ1i : List ℕ := AZ0.codes 162 0 0x204081020408126040810204081024c08102040810204e010204081020409302040810204081260408102040810270081020408102049810204081020408102040810204081020408102040810204081020408102041ad70cdb01dec067419d0072783398ce623eb3e07cf845078f1e3c78f1e3c5577802040810204081020408102040810204081020408102040726c03e0201b83020808100e8a98a01ac806ae833a0ce831d8ce633980dea58f356

def aZ1j : List ℕ := AZ0.codes 318 0 0x40810204081024c081020408102049810204081020409c0204081020408126040810204081024c08102040810204e0102040810204093020408102040810204081020408102040810204081020408102040810204084c5874e006a9369e2040810204081024c081020408102049810204081020409c0204081020408126040810204081024c08102040810204e010204081020409302040810204081020408102040810204081020408102040810204081020408255f33b509ef93f5803cefd0558ec02040810204081020408102040810204081020408102042b94e04081020408102040810204081020408102040810204085729c0810204081020408102040810204081020408102040812fdd0700c0820204212704c7cf845078f1e3c78f1e3c0b9bc102012eeedcf9f3e7c61e3c78f1e3c78f00e6d9f755e

def aZ1k : List ℕ := AZ0.codes 156 0 0x19cc67301f5ef15435900d5d067419d063b19cc6730197b2002040810204081020408102040810204081020408102041b501f3cb4cc0409c0204e01022fa810270081380408942040810204081024c081020408102049810204081020409c0204081020408126040810204081024c08102040810204e01020408102040930204081020408102040810204081020408102040810204081020408102040814ac75af76

def aZ1l : List ℕ := AZ0.codes 324 0 0x204081020408126040810204081027008102040810204981020408102040930204081020408138040810204081024c08102040810204081020408102040810204081020408102040810204081021f66866c408102040810204981020408102040930204081020408138040810204081024c081020408102049810204081020409c020408102040812604081020408102040810204081020408102040810204081020408102040810ee75eee427ce376098ffce096bac67cf845078f1e3c78f1e3c098eb467cf9f3e30f1e3c78f1e3c78131daa408102040810204981020408102040930204081020408138040810204081024c081020408102049810204081020409c020408102040812604081020408102040810204081020408102040810204081020408102040810a8936cc218100defd1ee03bd80ce833a014eb35ed5e

def aZ1m : List ℕ := AZ0.codes 141 0 0x40810204081024c081020408102049810204081020409c0204081020408126040810204081024c08102040810204e0102040810204093020408102040810204081020408102040810204081020408102040810204080d2abb3503bd80ce833a00e4f067319cc07d7bc550d640357419d067418ec67319cc07d7eb9a810270081380408bea0409c0204e0102250810204081020408178df2385c

def aZ6 : List ℕ := AZ0.codes 138 0 0x8f78e83e7c2283c78f1e3c78f1e04c75a33e7cf9f1878f1e3c78f1e3c098ed52040810204081024c081020408102049810204081020409c0204081020408126040810204081024c08102040810204e0102040810204093020408102040810204081020408102040810204081020408102040810204084f7c9fa00c0820204078ebe2d830208081017febdf7e4

def aZ7 : List ℕ := AZ0.codes 247 0 0x81380409c02045f50204e010270081128408102040810204981020408102040930204081020408138040810204081024c081020408102049810204081020409c020408102040812604081020408102040810204081020408102040810204081020408102040810aa1d7660040810204081024c081020408102049810204081020409c0204081020408126040810204081024c08102040810204e0102040810204093020408102040810204081020408102040810204081020408102040810204081fcd163f0aa1d7a443343aec134fcf009baac204081020408102040810204081020408102040810204081cdeb4f6c2

def aZ8 : List ℕ := AZ0.codes 237 0 0x1020408102040930204081020408126040810204081027008102040810204981020408102040930204081020408138040810204081024c08102040810204081020408102040810204081020408102040810204081021b5adf2fc4080285d39c4040810204081024c081020408102049810204081020409c0204081020408126040810204081024c08102040810204e0102040810204093020408102040810204081020408102040810204081020408102040810204080d8b5eee0410102080807efdfb29f3e7cf8c3c78f1e3c78f1e03895f0f6077b019d067401c9e0ce633980faf78aa1ac806ae833a0ce831d8ce633981e8ebea2cc

def aZ9 : List ℕ := AZ0.codes 262 0 0x81380408942040810204081024c081020408102049810204081020409c0204081020408126040810204081024c08102040810204e0102040810204093020408102040810204081020408102040810204081020408102040810204082c8b5caf0204081020408126040810204081024c08102040810204e010204081020409302040810204081260408102040810270081020408102049810204081020408102040810204081020408102040810204081020408102040f7fffd20551df8f609d32fa04f3223020408102040810204081020408102040810204081020427a71aca335fb836e51b4f9f08a0f1e3c78f1e3c78131d68cf9f3e7c61e3c78f1e3c78f0240d393bda

def aZa : List ℕ := AZ0.codes 160 0 0x1020408102040930204081020408126040810204081027008102040810204981020408102040930204081020408138040810204081024c081020408102040810204081020408102040810204081020408102040810209be543fc3020808103748372803bd80ce833a00e4f067319cc0abd8e80810204081020408102040810204081020408102040810da807c63f760d640357419d067418ec67319cc07d7eb9a810270081380408bea04082558db6cca

def aZb : List ℕ := AZ0.codes 237 0 0x409c0204e010225081020408102040930204081020408126040810204081027008102040810204981020408102040930204081020408138040810204081024c08102040810204081020408102040810204081020408102040810204081021d36f4d84c374c9047e7fc8f9f08a0f1e3c78f1e3c78131d68cf9f3e7c61e3c78f1e3c78f0263b5481020408102040930204081020408126040810204081027008102040810204981020408102040930204081020408138040810204081024c0810204081020408102040810204081020408102040810204081020408102137aa48d80f9e6f9a0266cf4ea64

def aZc : List ℕ := AZ0.codes 123 0 0x40810204081024c081020408102049810204081020409c0204081020408126040810204081024c08102040810204e0102040810204093020408102040810204081020408102040810204081020408102040810204080d2abb3503bd80ce833a00e4f067319cc07d7bc550d640357419d067418ec67319cc07d7eb9a8102700813804082c3a57fdca

def aZd : List ℕ := AZ0.codes 311 0 0x10204081020409302040810204081020408102040810204081020408102040810204081020408478b5e2518af1a212a586e09a3dfa020408102040810204081020408102040810204081020413d58d85aeeddcf9f08a0f1e3c78f1e3c78131d68cf9f3e7c61e3c78f1e3c78f0263b5481020408102040930204081020408126040810204081027008102040810204981020408102040930204081020408138040810204081024c081020408102040810204081020408102040810204081020408102040810213475edec0fdeed35014bed3ec0204081020408126040810204081024c08102040810204e01020408102040930204081020408126040810204081027008102040810204981020408102040810204081020408102040810204081020408102040810204222f999502080810404076e7f6a0402cca707672

def aZe : List ℕ := AZ0.codes 159 0 0x10204081020409302040810204081260408102040810270081020408102049810204081020408102040810204081020408102040810204081020408102041ad70cdb01dec067419d0072783398ce603ebde2a86b201aba0ce833a0c763398ce603ebf5cd4081380409c02045f50204e010270081128408102040810204981020408102040930204081020408138040810204081024c0810204081020498102040810204082f1bd46ac4

def aZf : List ℕ := AZ0.codes 247 0 0x263ad19f3e7cf8c3c78f1e3c78f1e04c76a90204081020408126040810204081024c08102040810204e0102040810204093020408102040812604081020408102700810204081020498102040810204081020408102040810204081020408102040810204081020436479d300150adf710204081020408126040810204081024c08102040810204e010204081020409302040810204081260408102040810270081020408102049810204081020408102040810204081020408102040810204081020408102042ee68a9a82041010603f9a28d8040810204081024c0810204081020498102040810204082fbdf1e5fc

def aZg : List ℕ := AZ0.codes 158 0 0x10270081380408bea0409c0204e010225081020408102040930204081020408126040810204081027008102040810204981020408102040930204081020408138040810204081024c0810204081020408102040810204081020408102040810204081020408102078ebe3a44b3f3c026e6af008102040810204081020408102040810204081020408124f31aa1afd6fc3e7c2283c78f1e3c78f035ad5bf3c8

def aZh : List ℕ := AZ0.codes 326 0 0x10270081380408942040810204081024c081020408102049810204081020409c0204081020408126040810204081024c08102040810204e0102040810204093020408102040810204081020408102040810204081020408102040810204087d9a19b10204081020408126040810204081024c08102040810204e010204081020409302040810204081260408102040810270081020408102049810204081020408102040810204081020408102040810204081020408102043b9d7bb912f991f81020408102040930204081020408126040810204081027008102040810204981020408102040930204081020408138040810204081024c081020408102040810204081020408102040810204081020408102040810213afb539462bc5f030201bdfa3dc077b019d067401c9e0ce633980faf78aa1ac806ae833a0ce831d8ce63398361cb0b754

def aZi : List ℕ := AZ0.codes 123 0 0x40810204081024c081020408102049810204081020409c0204081020408126040810204081024c08102040810204e0102040810204093020408102040810204081020408102040810204081020408102040810204080d2abb3503bd80ce833a00e4f067319cc07d7bc550d640357419d067418ec67319cc07d7eb9a8102700813804083cdebdad40

def aZj : List ℕ := AZ0.codes 355 0 0x10270081380408bea0409c0204e010225081020408102040930204081020408126040810204081027008102040810204981020408102040930204081020408138040810204081024c08102040810204081020408102040810204081020408102040810204081021543aecc008102040810204981020408102040930204081020408138040810204081024c081020408102049810204081020409c0204081020408126040810204081020408102040810204081020408102040810204081020408103f9a2c7e1543af48866875d8cb0e3e808102040810204981020408102040930204081020408138040810204081024c081020408102049810204081020409c0204081020408126040810204081020408102040810204081020408102040810204081020408102e1d7bf80d5a07ab082f72e0427d9803020808101c283d6c01f72aee804081020408102040810204081020408102040810204083d3c5bfe68

def aZk : List ℕ := AZ0.codes 242 0 0x8102040810204981020408102040930204081020408138040810204081024c081020408102049810204081020409c02040810204081260408102040810204081020408102040810204081020408102040810204081068f960520d36be4e007dd5a1b01020408102040810204081020408102040810204081020323f708008102040810204981020408102040930204081020408138040810204081024c081020408102049810204081020409c0204081020408126040810204081020408102040810204081020408102040810204081020408106b5c336c077b019d067401c9e0ce633980faf78aa1ac806ae833a0ce831d8ce633983fdf99e178

def aZl : List ℕ := AZ0.codes 218 0 0x204e01027008117d4081380409c02044a10204081020408126040810204081024c08102040810204e010204081020409302040810204081260408102040810270081020408102049810204081020408102040810204081020408102040810204081020408102041645ae5781020408102040930204081020408126040810204081027008102040810204981020408102040930204081020408138040810204081024c081020408102040810204081020408102040810204081020408102040810207bfffe902b546d3c0456d5e2cde

def aZm : List ℕ := AZ0.codes 322 0 0x8102040810204981020408102040930204081020408138040810204081024c081020408102049810204081020409c020408102040812604081020408102040810204081020408102040810204081020408102040810e9b7a6c2032f959c008102040810204981020408102040930204081020408138040810204081024c081020408102049810204081020409c0204081020408126040810204081020408102040810204081020408102040810204081020408109bd5246c07eecd7a007fe38d981020408102040930204081020408126040810204081027008102040810204981020408102040930204081020408138040810204081024c081020408102040810204081020408102040810204081020408102040810209be543fc3020808101c2f1c2c03e3235f8077b019d067401c9e0ce633980faf78aa1ac806ae833a0ce831d8ce6339846c91666ca

def aZn : List ℕ := AZ0.codes 132 0 0x1020408102040930204081020408126040810204081027008102040810204981020408102040930204081020408138040810204081024c0810204081020408102040810204081020408102040810204081020408102034aaecd40ef6033a0ce80393c19cc67301f5ef15435900d5d067419d063b19cc67301f5fae6a0409c0204e01022fa8102700813804084d8b332fd0

def aZo : List ℕ := AZ0.codes 371 0 0x204081020408126040810204081024c08102040810204e0102040810204093020408102040812604081020408102700810204081020498102040810204081020408102040810204081020408102040810204081020423c5af1280d8b5d2b0204081020408126040810204081024c08102040810204e0102040810204093020408102040812604081020408102700810204081020498102040810204081020408102040810204081020408102040810204081020423cd4cfc8c578d10447d9b01db9fdb201ffba05a040810204081020408102040810204081020408102040925fa9381020408102040930204081020408126040810204081027008102040810204981020408102040930204081020408138040810204081024c0810204081020408102040810204081020408102040810204081020408102075ac798cf9f3e7c61e3c78f1e3c78f02579307b059b6f2f604081020408102040810204081020408102040810204084dfffea05c

def aZp : List ℕ := AZ0.codes 132 0 0x1020408102040930204081020408126040810204081027008102040810204981020408102040930204081020408138040810204081024c08102040810204081020408102040810204081020408102040810204081020d6b866d80ef6033a0ce80393c19cc67301f5ef15435900d5d067419d063b19cc67301f5fae6a0409c0204e01022fa810270081380408546c9fb4e2

def aZq : List ℕ := AZ0.codes 366 0 0x8102040810204981020408102040930204081020408138040810204081024c081020408102049810204081020409c0204081020408126040810204081020408102040810204081020408102040810204081020408103c75f1d203961cf9808102040810204981020408102040930204081020408138040810204081024c081020408102049810204081020409c020408102040812604081020408102040810204081020408102040810204081020408102040810ca16615003ffc73bc0810204081020408102040810204081020408102040810191fb840040810204081024c081020408102049810204081020409c0204081020408126040810204081024c08102040810204e010204081020409302040810204081020408102040810204081020408102040810204081020409961d7680ffdb32402040810204081020408102040810204081020408102040fd62ffa9f3e1141e3c78f1e3c78f0559c54b45a

def aZr : List ℕ := AZ0.codes 133 0 0x8102040810204981020408102040930204081020408138040810204081024c081020408102049810204081020409c0204081020408126040810204081020408102040810204081020408102040810204081020408105f13eb620babe4a980ef6033a0ce80393c19cc67301f5ef15435900d5d067419d063b19cc67301f5fae6a0409c0204e01022fa810270081380408574e1c39f4

def aZs : List ℕ := AZ0.codes 221 0 0x81380409c02045f50204e010270081128408102040810204981020408102040930204081020408138040810204081024c081020408102049810204081020409c0204081020408126040810204081020408102040810204081020408102040810204081020408108f16bc4a315e3440912bfef80a246d3601020408102040930204081020408126040810204081027008102040810204981020408102040930204081020408138040810204081024c08102040810204081020408102040810204081020408102040810204081020926873e80edcfed905cbfdc6642

def aZt : List ℕ := AZ0.codes 342 0 0x8102040810204981020408102040930204081020408138040810204081024c081020408102049810204081020409c0204081020408126040810204081020408102040810204081020408102040810204081020408107bfffe4e0be7871d807fdff1a01020408102040930204081020408126040810204081027008102040810204981020408102040930204081020408138040810204081024c08102040810204081020408102040810204081020408102040810204081020bcf768b0166dbbf30102040810204081020408102040810204081020408102096235e9408102040810204981020408102040930204081020408138040810204081024c081020408102049810204081020409c0204081020408126040810204081020408102040810204081020408102040810204081020408101a55766a077b019d067401c9e0ce633980faf78aa1ac806ae833a0ce831d8ce633985e4ef87b52

def aZu : List ℕ := AZ0.codes 158 0 0xce633980faf78aa1ac806ae833a0ce831d8ce633980fafd7350204e01027008117d4081380409c02044a10204081020408126040810204081024c08102040810204e010204081020409302040810204081260408102040810270081020408102049810204081020408102040810204081020408102040810204081020408102040f1d7c74905ee5c01e49d7a80289471cc0408102040810204081020408102040810204081020408647b7fab60

def aZv : List ℕ := AZ0.codes 317 0 0x1020408102040930204081020408126040810204081027008102040810204981020408102040930204081020408138040810204081024c081020408102040810204081020408102040810204081020408102040810215db7c4d007feb9b88162ed52c0204081020408126040810204081024c08102040810204e010204081020409302040810204081260408102040810270081020408102049810204081020408102040810204081020408102040810204081020408102040eb58f319f3e7cf8c3c78f1e3c78f1e0c85df0ec040810204081024c081020408102049810204081020409c0204081020408126040810204081024c08102040810204e01020408102040930204081020408102040810204081020408102040810204081020408102040835ae19b603bd80ce833a0654fd5755a

def aZw : List ℕ := AZ0.codes 156 0 0x19cc67301f5ef15435900d5d067419d063b19cc67301f5fae6a0409c0204e01022fa810270081380408942040810204081024c081020408102049810204081020409c0204081020408126040810204081024c08102040810204e0102040810204093020408102040810204081020408102040810204081020408102040810204080faffaed028972b50040810204081020408102040810204081020408102040867ba9abb66

def aZx : List ℕ := AZ0.codes 328 0 0x10270081380408bea0409c0204e010225081020408102040930204081020408126040810204081027008102040810204981020408102040930204081020408138040810204081024c08102040810204081020408102040810204081020408102040810204081021d36f4d84065f2b3801020408102040930204081020408126040810204081027008102040810204981020408102040930204081020408138040810204081024c0810204081020408102040810204081020408102040810204081020408102137aa48d817d7cbbd81020408102040930204081020408126040810204081027008102040810204981020408102040930204081020408138040810204081024c081020408102040810204081020408102040810204081020408102040810207fadf89cc374be03020808103748372803bd80ce833a06c3951fa6c

def aZy : List ℕ := AZ0.codes 241 0 0x204081020408126040810204081024c08102040810204e010204081020409302040810204081260408102040810270081020408102049810204081020408102040810204081020408102040810204081020408102042bf6791801f695260020408102040810204081020408102040810204081020492fd49c08102040810204981020408102040930204081020408138040810204081024c081020408102049810204081020409c0204081020408126040810204081020408102040810204081020408102040810204081020408101a55766a077b019d067401c9e0ce633980faf78aa1ac806ae833a0ce831d8ce633986efb5e2ac8

def aZz : List ℕ := AZ0.codes 219 0 0x10270081380408bea0409c0204e010225081020408102040930204081020408126040810204081027008102040810204981020408102040930204081020408138040810204081024c081020408102040810204081020408102040810204081020408102040810211e2d789406c5ae9581020408102040930204081020408126040810204081027008102040810204981020408102040930204081020408138040810204081024c0810204081020408102040810204081020408102040810204081020408102052be67ac1e36f8d8074893275ee

def aZ10 : List ℕ := AZ0.codes 341 0 0x1020408102040930204081020408126040810204081027008102040810204981020408102040930204081020408138040810204081024c08102040810204081020408102040810204081020408102040810204081020b875efe027be4edc81020408102040930204081020408126040810204081027008102040810204981020408102040930204081020408138040810204081024c08102040810204081020408102040810204081020408102040810204081021567e79d40fb54f9101020408102040810204081020408102040810204081020323f708008102040810204981020408102040930204081020408138040810204081024c081020408102049810204081020409c0204081020408126040810204081020408102040810204081020408102040810204081020408106b5c336c077b019d067401c9e0ce633980faf78aa1ac806ae833a0ce831d8ce6339875dcdaafda

def aZ11 : List ℕ := AZ0.codes 126 0 0x1ac806ae833a0ce831d8ce633980fafd7350204e01027008117d4081380409c02044a10204081020408126040810204081024c08102040810204e010204081020409302040810204081260408102040810270081020408102049810204081020408102040810204081020408102040810204081020408102040f1d7c7487c6a917a68

def aZ12 : List ℕ := AZ0.codes 327 0 0x204e01027008117d4081380409c02044a10204081020408126040810204081024c08102040810204e0102040810204093020408102040812604081020408102700810204081020498102040810204081020408102040810204081020408102040810204081020423c5af128360ebbac0204081020408126040810204081024c08102040810204e010204081020409302040810204081260408102040810270081020408102049810204081020408102040810204081020408102040810204081020408102040f879dbc0c578d103d5bb03803f58b8fe040810204081024c081020408102049810204081020409c0204081020408126040810204081024c08102040810204e010204081020409302040810204081020408102040810204081020408102040810204081020408144d167d09bd8e374077b019d067401c9e0ce633987cddb6fdde

def aZ13 : List ℕ := AZ0.codes 213 0 0x1020408102040930204081020408126040810204081027008102040810204981020408102040930204081020408138040810204081024c08102040810204081020408102040810204081020408102040810204081021f66866c408102040810204981020408102040930204081020408138040810204081024c081020408102049810204081020409c0204081020408126040810204081020408102040810204081020408102040810204081020408101a55766a077b019d067401c9e0ce633980faf78aa1ac806ae833a0ce831d8ce633987f9fd3b9fe

def aZ14 : List ℕ := AZ0.codes 246 0 0x204e01027008117d4081380409c02044a10204081020408126040810204081024c08102040810204e010204081020409302040810204081260408102040810270081020408102049810204081020408102040810204081020408102040810204081020408102040f1d7c7481e3af8e803951b2fe040810204081024c081020408102049810204081020409c0204081020408126040810204081024c08102040810204e01020408102040930204081020408102040810204081020408102040810204081020408102040857a8797703f5b75f2040810204081020408102040810204081020408102040884d936b346

def aZ15 : List ℕ := AZ0.codes 368 0 0x40810204081024c081020408102049810204081020409c0204081020408126040810204081024c08102040810204e010204081020409302040810204081020408102040810204081020408102040810204081020408668b5e0548e1f2003f5e2f7604081020408102040810204081020408102040810204080c8fdc200204081020408126040810204081024c08102040810204e0102040810204093020408102040812604081020408102700810204081020498102040810204081020408102040810204081020408102040810204081020432b5ea1c0102040810204081020408102040810204081020408102070b954fc08102040810204981020408102040930204081020408138040810204081024c081020408102049810204081020409c0204081020408126040810204081020408102040810204081020408102040810204081020408106b5c336c077b019d067401c9e0ce633980faf78aa1ac806ae833a0ce831d8ce633988689503f50

def aZ16 : List ℕ := AZ0.codes 125 0 0x35900d5d067419d063b19cc67301f5fae6a0409c0204e01022fa810270081380408942040810204081024c081020408102049810204081020409c0204081020408126040810204081024c08102040810204e0102040810204093020408102040810204081020408102040810204081020408102040810204088d4b5cfb70

def aZ17 : List ℕ := AZ0.codes 326 0 0x409c0204e01022fa810270081380408942040810204081024c081020408102049810204081020409c0204081020408126040810204081024c08102040810204e0102040810204093020408102040810204081020408102040810204081020408102040810204081e3af8e907edcb76007fe354e008102040810204981020408102040930204081020408138040810204081024c081020408102049810204081020409c0204081020408126040810204081020408102040810204081020408102040810204081020408101ef1a7dc1b8a5578c08102040810204981020408102040930204081020408138040810204081024c081020408102049810204081020409c020408102040812604081020408102040810204081020408102040810204081020408102040810ae9ef30bb15b2c8077b019d067401c9e0ce633988d8a1cad54

def aZ18 : List ℕ := AZ0.codes 213 0 0x1020408102040930204081020408126040810204081027008102040810204981020408102040930204081020408138040810204081024c08102040810204081020408102040810204081020408102040810204081021f66866c408102040810204981020408102040930204081020408138040810204081024c081020408102049810204081020409c0204081020408126040810204081020408102040810204081020408102040810204081020408101a55766a077b019d067401c9e0ce633980faf78aa1ac806ae833a0ce831d8ce63398944c396974

def aZ19 : List ℕ := AZ0.codes 259 0 0x204e01027008117d4081380409c02044a10204081020408126040810204081024c08102040810204e01020408102040930204081020408126040810204081027008102040810204981020408102040810204081020408102040810204081020408102040810204078ebe3a81fbb35e803ff46764040810204081020408102040810204081020408102040925fa9381020408102040930204081020408126040810204081027008102040810204981020408102040930204081020408138040810204081024c0810204081020408102040810204081020408102040810204081020408102075ac798cf9f3e7c61e3c78f1e3c78f0963972695a

def aZ1a : List ℕ := AZ0.codes 240 0 0x204081020408126040810204081024c08102040810204e010204081020409302040810204081260408102040810270081020408102049810204081020408102040810204081020408102040810204081020408102042ae6ad7c810204081020408102040810204081020408102040810209f32f9f808102040810204981020408102040930204081020408138040810204081024c081020408102049810204081020409c0204081020408126040810204081020408102040810204081020408102040810204081020408106b5c336c077b019d067401c9e0ce633980faf78aa1ac806ae833a0ce831d8ce63398972db5eec6

def aZ1b : List ℕ := AZ0.codes 139 0 0x3ff720e804081020408102040810204081020408102040810204080c8fdc200204081020408126040810204081024c08102040810204e010204081020409302040810204081260408102040810270081020408102049810204081020408102040810204081020408102040810204081020408102041b671f101f3e1141e3c78f1e3c78f09d391f68f8

def aZ3o : List ℕ := aZ1d ++ aZ1e ++ aZ1f ++ aZ1g ++ aZ1h ++ aZ1i ++ aZ1j ++ aZ1k ++ aZ1l ++ aZ1m ++ aZ6 ++ aZ7 ++ aZ8 ++ aZ9 ++ aZa ++ aZb ++ aZc ++ aZd ++ aZe ++ aZf ++ aZg ++ aZh ++ aZi ++ aZj ++ aZk ++ aZl ++ aZm ++ aZn ++ aZo ++ aZp ++ aZq ++ aZr ++ aZs ++ aZt ++ aZu ++ aZv ++ aZw ++ aZx ++ aZy ++ aZz ++ aZ10 ++ aZ11 ++ aZ12 ++ aZ13 ++ aZ14 ++ aZ15 ++ aZ16 ++ aZ17 ++ aZ18 ++ aZ19 ++ aZ1a ++ aZ1b

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZ16c : aZ3o = aZ1d ++ aZ1e ++ aZ1f ++ aZ1g ++ aZ1h ++ aZ1i ++ aZ1j ++ aZ1k ++ aZ1l ++ aZ1m ++ aZ6 ++ aZ7 ++ aZ8 ++ aZ9 ++ aZa ++ aZb ++ aZc ++ aZd ++ aZe ++ aZf ++ aZg ++ aZh ++ aZi ++ aZj ++ aZk ++ aZl ++ aZm ++ aZn ++ aZo ++ aZp ++ aZq ++ aZr ++ aZs ++ aZt ++ aZu ++ aZv ++ aZw ++ aZx ++ aZy ++ aZz ++ aZ10 ++ aZ11 ++ aZ12 ++ aZ13 ++ aZ14 ++ aZ15 ++ aZ16 ++ aZ17 ++ aZ18 ++ aZ19 ++ aZ1a ++ aZ1b := rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZi6 : aZ5r.flatMap expandCols = aZ1d := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZi7 : aZ5s.flatMap expandCols = aZ1e := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZi8 : aZ5t.flatMap expandCols = aZ1f := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZi9 : aZ5u.flatMap expandCols = aZ1g := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZia : aZ5v.flatMap expandCols = aZ1h := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZib : aZ5w.flatMap expandCols = aZ1i := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZic : aZ5x.flatMap expandCols = aZ1j := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZid : aZ5y.flatMap expandCols = aZ1k := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZie : aZ5z.flatMap expandCols = aZ1l := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZif : aZ60.flatMap expandCols = aZ1m := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZg8 : aZ2h.flatMap expandCols = aZ6 := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZg9 : aZ2i.flatMap expandCols = aZ7 := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZga : aZ2j.flatMap expandCols = aZ8 := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZgb : aZ2k.flatMap expandCols = aZ9 := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZgc : aZ2l.flatMap expandCols = aZa := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZgd : aZ2m.flatMap expandCols = aZb := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZge : aZ2n.flatMap expandCols = aZc := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZgf : aZ2o.flatMap expandCols = aZd := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZgg : aZ2p.flatMap expandCols = aZe := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZgh : aZ2q.flatMap expandCols = aZf := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZgi : aZ2r.flatMap expandCols = aZg := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZgj : aZ2s.flatMap expandCols = aZh := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZgk : aZ2t.flatMap expandCols = aZi := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZgl : aZ2u.flatMap expandCols = aZj := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZgm : aZ2v.flatMap expandCols = aZk := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZgn : aZ2w.flatMap expandCols = aZl := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZgo : aZ2x.flatMap expandCols = aZm := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZgp : aZ2y.flatMap expandCols = aZn := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZgq : aZ2z.flatMap expandCols = aZo := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZgr : aZ30.flatMap expandCols = aZp := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZgs : aZ31.flatMap expandCols = aZq := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZgt : aZ32.flatMap expandCols = aZr := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZgu : aZ33.flatMap expandCols = aZs := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZgv : aZ34.flatMap expandCols = aZt := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZgw : aZ35.flatMap expandCols = aZu := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZgx : aZ36.flatMap expandCols = aZv := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZgy : aZ37.flatMap expandCols = aZw := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZgz : aZ38.flatMap expandCols = aZx := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZh0 : aZ39.flatMap expandCols = aZy := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZh1 : aZ3a.flatMap expandCols = aZz := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZh2 : aZ3b.flatMap expandCols = aZ10 := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZh3 : aZ3c.flatMap expandCols = aZ11 := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZh4 : aZ3d.flatMap expandCols = aZ12 := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZh5 : aZ3e.flatMap expandCols = aZ13 := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZh6 : aZ3f.flatMap expandCols = aZ14 := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZh7 : aZ3g.flatMap expandCols = aZ15 := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZh8 : aZ3h.flatMap expandCols = aZ16 := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZh9 : aZ3i.flatMap expandCols = aZ17 := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZha : aZ3j.flatMap expandCols = aZ18 := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZhb : aZ3k.flatMap expandCols = aZ19 := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZhc : aZ3l.flatMap expandCols = aZ1a := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZhd : aZ3m.flatMap expandCols = aZ1b := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZey : aZ1d ++ aZ1e ++ aZ1f ++ aZ1g ++ aZ1h ++ aZ1i ++ aZ1j ++ aZ1k ++ aZ1l ++ aZ1m ++ aZ6 ++ aZ7 ++ aZ8 ++ aZ9 ++ aZa ++ aZb ++ aZc ++ aZd ++ aZe ++ aZf ++ aZg ++ aZh ++ aZi ++ aZj ++ aZk ++ aZl ++ aZm ++ aZn ++ aZo ++ aZp ++ aZq ++ aZr ++ aZs ++ aZt ++ aZu ++ aZv ++ aZw ++ aZx ++ aZy ++ aZz ++ aZ10 ++ aZ11 ++ aZ12 ++ aZ13 ++ aZ14 ++ aZ15 ++ aZ16 ++ aZ17 ++ aZ18 ++ aZ19 ++ aZ1a ++ aZ1b = aZ3o := rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZcz : (aZ5r ++ aZ5s ++ aZ5t ++ aZ5u ++ aZ5v ++ aZ5w ++ aZ5x ++ aZ5y ++ aZ5z ++ aZ60 ++ aZ2h ++ aZ2i ++ aZ2j ++ aZ2k ++ aZ2l ++ aZ2m ++ aZ2n ++ aZ2o ++ aZ2p ++ aZ2q ++ aZ2r ++ aZ2s ++ aZ2t ++ aZ2u ++ aZ2v ++ aZ2w ++ aZ2x ++ aZ2y ++ aZ2z ++ aZ30 ++ aZ31 ++ aZ32 ++ aZ33 ++ aZ34 ++ aZ35 ++ aZ36 ++ aZ37 ++ aZ38 ++ aZ39 ++ aZ3a ++ aZ3b ++ aZ3c ++ aZ3d ++ aZ3e ++ aZ3f ++ aZ3g ++ aZ3h ++ aZ3i ++ aZ3j ++ aZ3k ++ aZ3l ++ aZ3m).flatMap expandCols = aZ1d ++ aZ1e ++ aZ1f ++ aZ1g ++ aZ1h ++ aZ1i ++ aZ1j ++ aZ1k ++ aZ1l ++ aZ1m ++ aZ6 ++ aZ7 ++ aZ8 ++ aZ9 ++ aZa ++ aZb ++ aZc ++ aZd ++ aZe ++ aZf ++ aZg ++ aZh ++ aZi ++ aZj ++ aZk ++ aZl ++ aZm ++ aZn ++ aZo ++ aZp ++ aZq ++ aZr ++ aZs ++ aZt ++ aZu ++ aZv ++ aZw ++ aZx ++ aZy ++ aZz ++ aZ10 ++ aZ11 ++ aZ12 ++ aZ13 ++ aZ14 ++ aZ15 ++ aZ16 ++ aZ17 ++ aZ18 ++ aZ19 ++ aZ1a ++ aZ1b :=
  (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols (flatMap_append_of_eq expandCols aZi6 aZi7) aZi8) aZi9) aZia) aZib) aZic) aZid) aZie) aZif) aZg8) aZg9) aZga) aZgb) aZgc) aZgd) aZge) aZgf) aZgg) aZgh) aZgi) aZgj) aZgk) aZgl) aZgm) aZgn) aZgo) aZgp) aZgq) aZgr) aZgs) aZgt) aZgu) aZgv) aZgw) aZgx) aZgy) aZgz) aZh0) aZh1) aZh2) aZh3) aZh4) aZh5) aZh6) aZh7) aZh8) aZh9) aZha) aZhb) aZhc) aZhd)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZ1q : enum 4 = aZ3o :=
  ((congrArg enum (show 3+1 = 4 from by decide)).symm).trans
    (enum_succ_eq 3 aZ6g (aZ5r ++ aZ5s ++ aZ5t ++ aZ5u ++ aZ5v ++ aZ5w ++ aZ5x ++ aZ5y ++ aZ5z ++ aZ60 ++ aZ2h ++ aZ2i ++ aZ2j ++ aZ2k ++ aZ2l ++ aZ2m ++ aZ2n ++ aZ2o ++ aZ2p ++ aZ2q ++ aZ2r ++ aZ2s ++ aZ2t ++ aZ2u ++ aZ2v ++ aZ2w ++ aZ2x ++ aZ2y ++ aZ2z ++ aZ30 ++ aZ31 ++ aZ32 ++ aZ33 ++ aZ34 ++ aZ35 ++ aZ36 ++ aZ37 ++ aZ38 ++ aZ39 ++ aZ3a ++ aZ3b ++ aZ3c ++ aZ3d ++ aZ3e ++ aZ3f ++ aZ3g ++ aZ3h ++ aZ3i ++ aZ3j ++ aZ3k ++ aZ3l ++ aZ3m) (aZ1d ++ aZ1e ++ aZ1f ++ aZ1g ++ aZ1h ++ aZ1i ++ aZ1j ++ aZ1k ++ aZ1l ++ aZ1m ++ aZ6 ++ aZ7 ++ aZ8 ++ aZ9 ++ aZa ++ aZb ++ aZc ++ aZd ++ aZe ++ aZf ++ aZg ++ aZh ++ aZi ++ aZj ++ aZk ++ aZl ++ aZm ++ aZn ++ aZo ++ aZp ++ aZq ++ aZr ++ aZs ++ aZt ++ aZu ++ aZv ++ aZw ++ aZx ++ aZy ++ aZz ++ aZ10 ++ aZ11 ++ aZ12 ++ aZ13 ++ aZ14 ++ aZ15 ++ aZ16 ++ aZ17 ++ aZ18 ++ aZ19 ++ aZ1a ++ aZ1b) aZ3o
      aZe9 aZfu aZcz aZey)

end AZ3

namespace AZ2

open AZ3

def rawNextFour (s : ℕ) : List ℕ := if s < 181521 then (if s < 40879 then (if s < 6643 then (if s < 168 then (if s < 84 then (if s < 1 then (if s = 0 then [0, 1, 2, 3, 4, 5, 6, 7, 8, 27, 40, 54, 80] else []) else (if s < 2 then (if s = 1 then [0, 1, 2, 3, 4, 5, 6, 7, 8, 27, 54] else []) else (if s = 2 then [0, 1, 2, 3, 4, 5, 6, 7, 8, 27, 54] else []))) else (if s < 85 then (if s = 84 then [9, 10, 11] else []) else (if s < 86 then (if s = 85 then [12, 13, 14] else []) else (if s = 86 then [15, 16, 17] else [])))) else (if s < 2187 then (if s < 169 then (if s = 168 then [18, 19, 20] else []) else (if s < 170 then (if s = 169 then [21, 22, 23] else []) else (if s = 170 then [24, 25, 26] else []))) else (if s < 4374 then (if s = 2187 then [0] else []) else (if s < 6561 then (if s = 4374 then [0] else []) else (if s = 6561 then [0, 3, 6, 27, 54] else []))))) else (if s < 13626 then (if s < 10935 then (if s < 6813 then (if s = 6643 then [1] else []) else (if s < 8748 then (if s = 6813 then [27, 28, 29] else []) else (if s = 8748 then [0] else []))) else (if s < 13122 then (if s = 10935 then [0] else []) else (if s < 13286 then (if s = 13122 then [0, 3, 6, 27, 54] else []) else (if s = 13286 then [2] else [])))) else (if s < 20439 then (if s < 15309 then (if s = 13626 then [54, 55, 56] else []) else (if s < 17496 then (if s = 15309 then [0] else []) else (if s = 17496 then [0] else []))) else (if s < 20441 then (if s < 20440 then (if s = 20439 then [0] else []) else (if s = 20440 then [3] else [])) else (if s < 40878 then (if s = 20441 then [6] else []) else (if s = 40878 then [0] else [])))))) else (if s < 118098 then (if s < 63423 then (if s < 61236 then (if s < 40880 then (if s = 40879 then [3] else []) else (if s < 59049 then (if s = 40880 then [6] else []) else (if s = 59049 then [0, 27, 54] else []))) else (if s < 61320 then (if s = 61236 then [0] else []) else (if s < 61404 then (if s = 61320 then [9] else []) else (if s = 61404 then [18] else [])))) else (if s < 81845 then (if s < 81675 then (if s = 63423 then [0] else []) else (if s < 81760 then (if s = 81675 then [0] else []) else (if s = 81760 then [12] else []))) else (if s < 102114 then (if s = 81845 then [24] else []) else (if s < 102200 then (if s = 102114 then [0] else []) else (if s = 102200 then [15] else []))))) else (if s < 143080 then (if s < 122556 then (if s < 120285 then (if s = 118098 then [0, 27, 54] else []) else (if s < 122472 then (if s = 120285 then [0] else []) else (if s = 122472 then [0] else []))) else (if s < 122640 then (if s = 122556 then [9] else []) else (if s < 142911 then (if s = 122640 then [18] else []) else (if s = 142911 then [0] else [])))) else (if s < 163520 then (if s < 163350 then (if s = 143080 then [21] else []) else (if s < 163435 then (if s = 163350 then [0] else []) else (if s = 163435 then [12] else []))) else (if s < 179334 then (if s < 177147 then (if s = 163520 then [24] else []) else (if s = 177147 then [0, 1, 2] else [])) else (if s < 179361 then (if s = 179334 then [0] else []) else (if s = 179361 then [27] else []))))))) else (if s < 356481 then (if s < 262440 then (if s < 224840 then (if s < 197586 then (if s < 183960 then (if s = 181521 then [0] else []) else (if s < 190773 then (if s = 183960 then [27, 28, 29] else []) else (if s = 190773 then [54, 55, 56] else []))) else (if s < 204400 then (if s = 197586 then [0] else []) else (if s < 218025 then (if s = 204400 then [31] else []) else (if s = 218025 then [0] else [])))) else (if s < 240570 then (if s < 236196 then (if s = 224840 then [34] else []) else (if s < 238383 then (if s = 236196 then [0] else []) else (if s = 238383 then [0] else []))) else (if s < 245280 then (if s = 240570 then [0] else []) else (if s < 258822 then (if s = 245280 then [37] else []) else (if s = 258822 then [0] else []))))) else (if s < 299619 then (if s < 286160 then (if s < 265720 then (if s = 262440 then [0] else []) else (if s < 279261 then (if s = 265720 then [40] else []) else (if s = 279261 then [0] else []))) else (if s < 295245 then (if s = 286160 then [43] else []) else (if s < 297432 then (if s = 295245 then [0] else []) else (if s = 297432 then [0] else [])))) else (if s < 327040 then (if s < 306600 then (if s = 299619 then [0] else []) else (if s < 320058 then (if s = 306600 then [46] else []) else (if s = 320058 then [0] else []))) else (if s < 347480 then (if s < 340497 then (if s = 327040 then [49] else []) else (if s = 340497 then [0] else [])) else (if s < 354294 then (if s = 347480 then [52] else []) else (if s = 354294 then [0, 1, 2] else [])))))) else (if s < 435969 then (if s < 388360 then (if s < 361107 then (if s < 358668 then (if s = 356481 then [0] else []) else (if s < 358722 then (if s = 358668 then [0] else []) else (if s = 358722 then [54] else []))) else (if s < 367920 then (if s = 361107 then [27, 28, 29] else []) else (if s < 374733 then (if s = 367920 then [54, 55, 56] else []) else (if s = 374733 then [0] else [])))) else (if s < 413343 then (if s < 395172 then (if s = 388360 then [59] else []) else (if s < 408800 then (if s = 395172 then [0] else []) else (if s = 408800 then [62] else []))) else (if s < 417717 then (if s < 415530 then (if s = 413343 then [0] else []) else (if s = 415530 then [0] else [])) else (if s < 429240 then (if s = 417717 then [0] else []) else (if s = 429240 then [65] else []))))) else (if s < 476766 then (if s < 470120 then (if s < 449680 then (if s = 435969 then [0] else []) else (if s < 456408 then (if s = 449680 then [68] else []) else (if s = 456408 then [0] else []))) else (if s < 472392 then (if s = 470120 then [71] else []) else (if s < 474579 then (if s = 472392 then [0] else []) else (if s = 474579 then [0] else [])))) else (if s < 511000 then (if s < 490560 then (if s = 476766 then [0] else []) else (if s < 497205 then (if s = 490560 then [74] else []) else (if s = 497205 then [0] else []))) else (if s < 524880 then (if s < 517644 then (if s = 511000 then [77] else []) else (if s = 517644 then [0] else [])) else (if s < 531440 then (if s = 524880 then [0] else []) else (if s = 531440 then [80] else [])))))))

def nextFour (s : ℕ) : List ℕ := (rawNextFour s).dedup.filter (fun d => d < 81)

def aZcn : List ℕ := [0, 177147, 354294, 2187, 179334, 356481, 4374, 181521]

def aZco : List ℕ := [358668, 27, 177174, 354321, 2214, 179361, 356508, 4401]

def aZcp : List ℕ := [181548, 358695, 54, 177201, 354348, 2241, 179388, 356535]

def aZcq : List ℕ := [4428, 181575, 358722, 59049, 236196, 413343, 61236, 238383]

def aZcr : List ℕ := [415530, 63423, 240570, 417717, 118098, 295245, 472392, 120285]

def aZcs : List ℕ := [297432, 474579, 122472, 299619, 476766, 756, 177903, 355050]

def aZct : List ℕ := [2943, 180090, 357237, 5130, 182277, 359424, 59805, 236952]

def aZcu : List ℕ := [414099, 61992, 239139, 416286, 64179, 241326, 418473, 118854]

def aZcv : List ℕ := [296001, 473148, 121041, 298188, 475335, 123228, 300375, 477522]

def aZcw : List ℕ := [1512, 178659, 355806, 3699, 180846, 357993, 5886, 183033]

def aZ8u : List ℕ := [360180, 60561, 237708, 414855, 62748, 239895, 417042, 64935]

def aZ8v : List ℕ := [242082, 419229, 119610, 296757, 473904, 121797, 298944, 476091]

def aZ8w : List ℕ := [123984, 301131, 478278, 20439, 197586, 374733, 81675, 258822]

def aZ8x : List ℕ := [435969, 142911, 320058, 497205, 40878, 218025, 395172, 102114]

def aZ8y : List ℕ := [279261, 456408, 163350, 340497, 517644, 3, 6, 6561]

def aZ8z : List ℕ := [8748, 10935, 6588, 8775, 10962, 6615, 8802, 10989]

def aZ90 : List ℕ := [7317, 9504, 11691, 8073, 10260, 12447, 262440, 87480]

def aZ91 : List ℕ := [85320, 27000, 521262, 169155, 47439, 6804, 6831, 6858]

def aZ92 : List ℕ := [68040, 129276, 9720, 7560, 248103, 68796, 130032, 12663]

def aZ93 : List ℕ := [8316, 69552, 130788, 6813, 183960, 361107, 9000, 186147]

def aZ94 : List ℕ := [363294, 11187, 188334, 365481, 6840, 183987, 361134, 9027]

def aZ95 : List ℕ := [186174, 363321, 11214, 188361, 365508, 6867, 184014, 361161]

def aZ96 : List ℕ := [9054, 186201, 363348, 11241, 188388, 365535, 6600, 6807]

def aZ97 : List ℕ := [6810, 13122, 15309, 17496, 13149, 15336, 17523, 13176]

def aZ98 : List ℕ := [15363, 17550, 13878, 16065, 18252, 14634, 16821, 19008]

def aZ99 : List ℕ := [33561, 524880, 349920, 174960, 347760, 172800, 170640, 289440]

def aZ9a : List ℕ := [114480, 54000, 13608, 13635, 13662, 74844, 136080, 14364]

def aZ9b : List ℕ := [75600, 136836, 19440, 17280, 15120, 76356, 137592, 13626]

def aZ9c : List ℕ := [190773, 367920, 15813, 192960, 370107, 18000, 195147, 372294]

def aZ9d : List ℕ := [13653, 190800, 367947, 15840, 192987, 370134, 18027, 195174]

def aZ9e : List ℕ := [372321, 13680, 190827, 367974, 15867, 193014, 370161, 18054]

def aZ9f : List ℕ := [195201, 372348, 16320, 13611, 13200, 13614, 81, 2268]

def aZ9g : List ℕ := [4455, 108, 2295, 4482, 135, 2322, 4509, 197640]

def aZ9h : List ℕ := [20520, 395226, 40959, 178200, 3240, 1080, 262062, 82755]

def aZ9i : List ℕ := [84, 61320, 122556, 840, 62076, 123312, 1596, 62832]

def aZ9j : List ℕ := [124068, 120, 238503, 476886, 3063, 241446, 87, 6642]

def aZ9k : List ℕ := [8829, 11016, 6669, 8856, 11043, 6696, 8883, 11070]

def aZ9l : List ℕ := [27081, 47520, 6885, 6912, 6939, 440640, 265680, 90720]

def aZ9m : List ℕ := [263520, 88560, 86400, 524502, 170235, 12960, 10800, 8640]

def aZ9n : List ℕ := [6888, 68124, 129360, 7644, 68880, 130116, 8400, 69636]

def aZ9o : List ℕ := [130872, 6897, 245280, 483663, 9840, 248223, 12783, 6960]

def aZ9p : List ℕ := [422490, 6720, 6891, 13203, 15390, 17577, 13230, 15417]

def aZ9q : List ℕ := [17604, 13257, 15444, 17631, 33642, 54081, 94365, 528120]

def aZ9r : List ℕ := [353160, 525960, 351000, 176040, 348840, 173880, 13689, 13716]

def aZ9s : List ℕ := [13743, 333720, 156600, 13692, 74928, 136164, 14448, 75684]

def aZ9t : List ℕ := [136920, 15204, 76440, 137676, 16617, 255000, 19560, 13710]

def aZ9u : List ℕ := [429240, 18840, 16440, 13695, 162, 2349, 4536, 189]

def aZ9v : List ℕ := [2376, 4563, 216, 2403, 4590, 20601, 395280, 218160]

def aZ9w : List ℕ := [41040, 356400, 181440, 6480, 179280, 4320, 2160, 165]

def aZ9x : List ℕ := [198480, 3360, 168, 61404, 122640, 924, 62160, 123396]

def aZ9y : List ℕ := [1680, 62916, 124152, 240, 238623, 477006, 6723, 8910]

def aZ9z : List ℕ := [11097, 6750, 8937, 11124, 6777, 8964, 11151, 27162]

def aZa0 : List ℕ := [47601, 6966, 6993, 7020, 463320, 286200, 109080, 7965]

def aZa1 : List ℕ := [443880, 268920, 441720, 266760, 91800, 264600, 89640, 6969]

def aZa2 : List ℕ := [266520, 13080, 6972, 68208, 129444, 7728, 68964, 130200]

def aZa3 : List ℕ := [8484, 69720, 130956, 6981, 306600, 10680, 7017, 245400]

def aZa4 : List ℕ := [483783, 9960, 248343, 13284, 15471, 17658, 13311, 15498]

def aZa5 : List ℕ := [17685, 13338, 15525, 17712, 33723, 54162, 13770, 13797]

def aZa6 : List ℕ := [13824, 95445, 531360, 529200, 354240, 527040, 352080, 177120]

def aZa7 : List ℕ := [13773, 334560, 13776, 75012, 136248, 14532, 75768, 137004]

def aZa8 : List ℕ := [15288, 76524, 137760, 13794, 252177, 490560, 16737, 255120]

def aZa9 : List ℕ := [19680, 1, 20440, 40879, 3160, 2440, 200026, 397612]

def aZaa : List ℕ := [4, 40, 258862, 7, 6562, 27001, 47440, 6805]

def aZab : List ℕ := [6814, 204400, 401986, 12880, 70480, 11440, 386173, 262480]

def aZac : List ℕ := [521302, 6808, 9760, 6880, 6640, 6811, 13123, 33562]

def aZad : List ℕ := [54001, 13609, 13627, 388360, 524920, 13612, 19480, 16360]

def aZae : List ℕ := [13615, 82, 20521, 40960, 200080, 397666, 6400, 85]

def aZaf : List ℕ := [81760, 163435, 3280, 262102, 88, 160, 6643, 27082]

def aZag : List ℕ := [47521, 6886, 204454, 402040, 268120, 87565, 169240, 6889]

def aZah : List ℕ := [6898, 265720, 524542, 71320, 13000, 12280, 6892, 9880]

def aZai : List ℕ := [13204, 33643, 54082, 13690, 175045, 269338, 528160, 13693]

def aZaj : List ℕ := [13711, 449680, 13696, 19600, 163, 20602, 41041, 397720]

def aZak : List ℕ := [166, 1165, 82840, 200920, 6520, 169, 143080, 4120]

def aZal : List ℕ := [3400, 6724, 27163, 47602, 6967, 402094, 465760, 6970]

def aZam : List ℕ := [88645, 170320, 10138, 268960, 6973, 6982, 327040, 72160]

def aZan : List ℕ := [13120, 13285, 33724, 54163, 13771, 94450, 176125, 13774]

def aZao : List ℕ := [272578, 531400, 13777, 13795, 511000, 2, 20441, 40880]

def aZap : List ℕ := [6320, 4880, 202466, 400052, 5, 3200, 8, 80]

def aZaq : List ℕ := [6563, 27002, 47441, 6806, 6815, 224840, 9254, 206840]

def aZar : List ℕ := [404426, 6809, 12920, 262520, 6812, 9800, 13124, 33563]

def aZas : List ℕ := [54002, 13610, 13628, 211214, 408800, 13613, 524960, 13616]

def aZat : List ℕ := [19520, 83, 20522, 40961, 202520, 400106, 86, 102200]

def aZau : List ℕ := [6440, 5720, 89, 3320, 6644, 27083, 47522, 6887]

def aZav : List ℕ := [206894, 404480, 6890, 6899, 286160, 6893, 6938, 265760]

def aZaw : List ℕ := [13040, 13205, 33644, 54083, 13691, 211268, 408854, 114566]

def aZax : List ℕ := [13694, 13712, 470120, 269378, 528200, 13697, 164, 20603]

def aZay : List ℕ := [41042, 400160, 167, 203360, 170, 81845, 163520, 6560]

def aZaz : List ℕ := [6725, 27164, 47603, 6968, 224975, 404534, 6971, 87650]

def aZb0 : List ℕ := [169325, 6974, 6983, 347480, 10178, 269000, 13286, 33725]

def aZb1 : List ℕ := [54164, 13772, 408908, 13775, 175130, 13778, 13796, 272618]

def aZb2 : List ℕ := [531440]

def startFourChunks : List (List ℕ) := [aZcn, aZco, aZcp, aZcq, aZcr, aZcs, aZct, aZcu, aZcv, aZcw, aZ8u, aZ8v, aZ8w, aZ8x, aZ8y, aZ8z, aZ90, aZ91, aZ92, aZ93, aZ94, aZ95, aZ96, aZ97, aZ98, aZ99, aZ9a, aZ9b, aZ9c, aZ9d, aZ9e, aZ9f, aZ9g, aZ9h, aZ9i, aZ9j, aZ9k, aZ9l, aZ9m, aZ9n, aZ9o, aZ9p, aZ9q, aZ9r, aZ9s, aZ9t, aZ9u, aZ9v, aZ9w, aZ9x, aZ9y, aZ9z, aZa0, aZa1, aZa2, aZa3, aZa4, aZa5, aZa6, aZa7, aZa8, aZa9, aZaa, aZab, aZac, aZad, aZae, aZaf, aZag, aZah, aZai, aZaj, aZak, aZal, aZam, aZan, aZao, aZap, aZaq, aZar, aZas, aZat, aZau, aZav, aZaw, aZax, aZay, aZaz, aZb0, aZb1, aZb2]

def startFour : List ℕ := startFourChunks.flatten

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ6b : startFour = aZ6e.map transposeCode := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def startFour_eq_map : startFour = (enum 1).map transposeCode := by
  rw [aZ6d]
  exact aZ6b

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ12t : ∀ s ∈ aZcn, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ12u : ∀ s ∈ aZco, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ12v : ∀ s ∈ aZcp, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ12w : ∀ s ∈ aZcq, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ12x : ∀ s ∈ aZcr, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ12y : ∀ s ∈ aZcs, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ12z : ∀ s ∈ aZct, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ130 : ∀ s ∈ aZcu, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ131 : ∀ s ∈ aZcv, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ132 : ∀ s ∈ aZcw, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZl7 : ∀ s ∈ aZ8u, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZl8 : ∀ s ∈ aZ8v, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZl9 : ∀ s ∈ aZ8w, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZla : ∀ s ∈ aZ8x, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZlb : ∀ s ∈ aZ8y, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZlc : ∀ s ∈ aZ8z, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZld : ∀ s ∈ aZ90, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZle : ∀ s ∈ aZ91, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZlf : ∀ s ∈ aZ92, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZlg : ∀ s ∈ aZ93, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZlh : ∀ s ∈ aZ94, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZli : ∀ s ∈ aZ95, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZlj : ∀ s ∈ aZ96, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZlk : ∀ s ∈ aZ97, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZll : ∀ s ∈ aZ98, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZlm : ∀ s ∈ aZ99, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZln : ∀ s ∈ aZ9a, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZlo : ∀ s ∈ aZ9b, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZlp : ∀ s ∈ aZ9c, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZlq : ∀ s ∈ aZ9d, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZlr : ∀ s ∈ aZ9e, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZls : ∀ s ∈ aZ9f, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZlt : ∀ s ∈ aZ9g, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZlu : ∀ s ∈ aZ9h, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZlv : ∀ s ∈ aZ9i, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZlw : ∀ s ∈ aZ9j, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZlx : ∀ s ∈ aZ9k, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZly : ∀ s ∈ aZ9l, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZlz : ∀ s ∈ aZ9m, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZm0 : ∀ s ∈ aZ9n, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZm1 : ∀ s ∈ aZ9o, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZm2 : ∀ s ∈ aZ9p, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZm3 : ∀ s ∈ aZ9q, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZm4 : ∀ s ∈ aZ9r, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZm5 : ∀ s ∈ aZ9s, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZm6 : ∀ s ∈ aZ9t, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZm7 : ∀ s ∈ aZ9u, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZm8 : ∀ s ∈ aZ9v, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZm9 : ∀ s ∈ aZ9w, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZma : ∀ s ∈ aZ9x, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZmb : ∀ s ∈ aZ9y, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZmc : ∀ s ∈ aZ9z, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZmd : ∀ s ∈ aZa0, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZme : ∀ s ∈ aZa1, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZmf : ∀ s ∈ aZa2, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZmg : ∀ s ∈ aZa3, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZmh : ∀ s ∈ aZa4, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZmi : ∀ s ∈ aZa5, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZmj : ∀ s ∈ aZa6, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZmk : ∀ s ∈ aZa7, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZml : ∀ s ∈ aZa8, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZmm : ∀ s ∈ aZa9, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZmn : ∀ s ∈ aZaa, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZmo : ∀ s ∈ aZab, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZmp : ∀ s ∈ aZac, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZmq : ∀ s ∈ aZad, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZmr : ∀ s ∈ aZae, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZms : ∀ s ∈ aZaf, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZmt : ∀ s ∈ aZag, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZmu : ∀ s ∈ aZah, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZmv : ∀ s ∈ aZai, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZmw : ∀ s ∈ aZaj, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZmx : ∀ s ∈ aZak, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZmy : ∀ s ∈ aZal, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZmz : ∀ s ∈ aZam, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZn0 : ∀ s ∈ aZan, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZn1 : ∀ s ∈ aZao, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZn2 : ∀ s ∈ aZap, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZn3 : ∀ s ∈ aZaq, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZn4 : ∀ s ∈ aZar, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZn5 : ∀ s ∈ aZas, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZn6 : ∀ s ∈ aZat, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZn7 : ∀ s ∈ aZau, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZn8 : ∀ s ∈ aZav, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZn9 : ∀ s ∈ aZaw, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZna : ∀ s ∈ aZax, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZnb : ∀ s ∈ aZay, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZnc : ∀ s ∈ aZaz, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZnd : ∀ s ∈ aZb0, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZne : ∀ s ∈ aZb1, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZnf : ∀ s ∈ aZb2, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem startFour_next : ∀ s ∈ startFour, ∀ d : Fin 81,
    step4 s d.val = (rawNextFour s).contains d.val := by
  have hchunks : ∀ cs ∈ startFourChunks, ∀ s ∈ cs, ∀ d : Fin 81,
      step4 s d.val = (rawNextFour s).contains d.val := by
    simp only [startFourChunks, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp]
    exact ⟨aZ12t, aZ12u, aZ12v, aZ12w, aZ12x, aZ12y, aZ12z, aZ130, aZ131, aZ132, aZl7, aZl8, aZl9, aZla, aZlb, aZlc, aZld, aZle, aZlf, aZlg, aZlh, aZli, aZlj, aZlk, aZll, aZlm, aZln, aZlo, aZlp, aZlq, aZlr, aZls, aZlt, aZlu, aZlv, aZlw, aZlx, aZly, aZlz, aZm0, aZm1, aZm2, aZm3, aZm4, aZm5, aZm6, aZm7, aZm8, aZm9, aZma, aZmb, aZmc, aZmd, aZme, aZmf, aZmg, aZmh, aZmi, aZmj, aZmk, aZml, aZmm, aZmn, aZmo, aZmp, aZmq, aZmr, aZms, aZmt, aZmu, aZmv, aZmw, aZmx, aZmy, aZmz, aZn0, aZn1, aZn2, aZn3, aZn4, aZn5, aZn6, aZn7, aZn8, aZn9, aZna, aZnb, aZnc, aZnd, aZne, (fun cs hcs => by subst cs; exact aZnf)⟩
  intro s hs d
  obtain ⟨cs, hcs, hs⟩ := List.mem_flatten.mp hs
  exact hchunks cs hcs s hs d

def enumFour : ℕ → List ℕ
  | 0 => startFour
  | k+1 => (enumFour k).flatMap (fun s =>
      (nextFour (s % 531441)).map (fun d => 81*s+d))

def aZ15m : List ℕ := AZ0.codes 128 0 0x668b138668ada1b260408102040810209be541e2078ebe3a00f1d7c7425ebef425ebef20204124ca93f40f1d7c740197d7b404bd7de84bd7de404081e3a93aa8204076dea74810203b6f53a408104f7f2eff09e71dbe006b5fec06b5e94d95060c0ebc38bec10203b6f53a408101db7a9d2040815dfd3bf82b76e742035aff6035af4a6ca830609efaeeea076dea7580edbd4eb02eb1b5c303b6f53ac076dea7581758dae181db7a9d603b6f53ac12d408bb40edbd4eb01db7a9d605d636b86076dea7580edbd4eb02eb1b5c303b6f53ac076dea75825a8117681db7a9d603b6f53ac0ece68dd40edbd4eb01db7a9d60767346ea076dea7580edbd475366c0bcca95940edbd4eb01db7a9d60767346ea076dea7580edbd4eb03b39a37503b6f53ac076dea3a9b3605e6654fa07775f1600eee7b7f81db7a9d603b6f53ac0ece68dd40edbd4eb01db7a9d60767346f208101db7a9d204080edbd43b34386930204081020408100

def aZ15n : List ℕ := AZ0.codes 45 0 0x2c09b6f8039d8754703c75f1d0caf53eccaf53e408104c56bd5903c75f1d0078ebe3a1fc6d90010207f327ee2078ebe3a00f1d7c740cd16270cd15b7364c0810204081020413df2b5140f1d7c7401e3af8e80362a4fb408104abcb14b03c75f1d00b046dbe00e0f3422b2bd4fb32bd4f902040f7fccd8c0f1d7c7401fd5265e

def aZ12q : List ℕ := aZ15m ++ aZ15n


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZb3 : enumFour 1 = aZ12q := by
  change (startFour.flatMap fun s => (nextFour (s % 531441)).map (fun d => 81*s+d)) = aZ12q
  decide +kernel

def aZ15o : List ℕ := AZ0.codes 128 0 0x8103d563364920a652995e702993eecd9a08102958eb5ee408102958eb5ee408104a76676ab208102958eb5ee408102958eb5ee408104a7667718ad9302040810204081366c9810204081020408134386930204081020408102958eb588cd9302040810204081366c9810204081020408134386930204081020408102958eb588cd9302040810204081366c9810204081020408134386930204081020408100

def aZ15p : List ℕ := AZ0.codes 128 0 0x14ac75af7607966dcc10c14ac75af76052b1d6bdd81e59b73043052b1d6bdd814ac75af760b93d479f3414ac75af76052b1d6bdd81e59b73043052b1d6bdd814ac75af7607966dcc10c14ac75af76052b1d6bdd82e4f51e7d1040814ac75af72040814ac75af720408253b33b559040814ac75af72040814ac75af720408253b33b6756870d2604081020408102052b1d6b959a1c34981020408102040814ac75ae566870d260408102040810207aaaf7b524102052b1d6bdc8102052b1d6bdc8102094ecced564102052b1d6bdc8102052b1d6bdc8102094ecced9d5a1c34981020408102040814ac75ae566870d2604081020408102052b1d6b959a1c3498102040812e97ca558

def aZ15q : List ℕ := AZ0.codes 128 0 0x2041a7eae5d21829fe2cf3dc0a7f8b3cf703dfceaebc20a7f8b3cf70395a30458ceb846a35c1efe7575e1053fc59e7b80fff34e5401ffe369dc3ffc6c968102059010205901020bff5ec955414ff1679ee053fc59e7b81025fe685dc80812ff342ee404082cfcbdb375053fc59e7b80dfff26b4404097f9a17720204bfcd0bb90102097f666932c16805a014ac75ace605a0168052b1d6b39816805a034fef8a05f6870d26040810204081020d33af68fb010203b6f53a408101db7a8766870d2604081020408102094257ac31c16805a014ac75ace605a0168052b1d6b39816805a01c7f7c60df6870d260408102040810207136dce17810203b6f53a408101db7a8766870d26040810204081020d3f7c0a554354ef6e658

def aZ15r : List ℕ := AZ0.codes 17 0 0x6ab4604a98122d8cd5ae829fe2cf3dc0f7f3abaf0829fe2cf3dc0a7f8b3cf703dfceaebc20a7f8b3cf7029fe2cf3dc3ffc6d3b87ff8d92d02040b202041b65c

def aZ16p : List ℕ := aZ15o ++ aZ15p ++ aZ15q ++ aZ15r


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZb4 : enumFour 2 = aZ16p := by
  rw [enumFour, aZb3]
  decide +kernel

def aZ15s : List ℕ := AZ0.codes 128 0 0x408102040810204d0e1a4c081020408102040b7d6df5a9ce0408164040816404081cfcc08102c808102c8081039d29b26040810204081026cd9302040810204081026870d260408102040810205beb6fad4e702040b202040b202040e7e60408164040816404081ce94d9302040810204081366c9810204081020408134386930204081020408100

def aZ15t : List ℕ := AZ0.codes 128 0 0x409b364c0810204081020409a1c34981020408102040816fadbee7bccd9302040810204081366c9810204081020408134386930204081020408102df5b7dcf799b26040810204081026cd9302040810204081026870d26040810204081020b7317bd553e82040b202040b202040e7e60408164040816404081ce94d9302040810204081366c16f6dbdea444

def aZ15u : List ℕ := AZ0.codes 128 0 0x1a1c349810204081020408268d3239f2aa0b8e383a6ce405c6fe3fbbf1b64c08102040810204d9b260408102040810204d0e1a4c081020408102040b7d6df73de66c9810204081020409b364c0810204081020409a1c34981020408102040816fadbee7bccd9302040810204081366c9810204081020408134386930204081020408105b98bde3d995b2604081020417078854346c

def aZ15v : List ℕ := AZ0.codes 128 0 0x2df5b7dcf799b26040810204081026cd9302040810204081026870d26040810204081020b7317bc7b32b64c08102040810204d9b260408102040810204d0e1a4c081020408102040b7d6df73de66c9810204081020409b364c0810204081020409a1c34981020408102040816fadbee7bccd9302040810204081366c9810204081020409d5cf57e1d4

def aZ15w : List ℕ := AZ0.codes 128 0 0x6c9810204081020408134386930204081020408102df5b7dcf799b26040810204081026cd9302040810204081026870d26040810204081020b7317bc7b32b64c08102040810204d9b260408102040810204d0e1a4c081020408102040b7d6df73de66c9810204081020409b364c0810204081020409a1c34981020408102040f5fe9b4b140

def aZ15x : List ℕ := AZ0.codes 128 0 0xe1a4c081020408102040b7d6df73de66c9810204081020409b364c0810204081020409a1c34981020408102040816fadbee7bccd9302040810204081366c9810204081020408134386930204081020408104d1975c89155b26040810204081026cd9302040810204081026870d260408102040810205beb6fb9ef3364c081020408102040f748e1a62f8

def aZ15y : List ℕ := AZ0.codes 128 0 0x6c9810204081020409b364c0810204081020409a1c34981020408102040816fadbee7bccd9302040810204081366c9810204081020408134386930204081020408102df5b7dcf799b26040810204081026cd9302040810204081026870d26040810204081020b7317bc7b32b64c08102040810204d9b2604081020408102041e9e7a7e2470

def aZ15z : List ℕ := AZ0.codes 128 0 0x102df5b7dd8548102098a3418996382040b7d6df76152040816fadbeec2a408104c51a0c4cb1c10205beb6fbb0a902040b7d6df7615204083c3db8e557bad9302040810204081366c9810204081020408134386930204081020408102df5b7dcf799b26040810204081026cd9302040810204081026870d260408102040810205beb6fb9ef3364c08102040810204d9b260408102040810204d0e1a4c0810204081020407ccef7abfd0

def aZ160 : List ℕ := AZ0.codes 128 0 0x1026cd9302040810204081026870d2604081020408102052b1d6b119b26040810204081026cd9302040810204081026870d2604081020408102052b1d6b119b26040810204081026cd9302040810204081026870d26040810204081020fe7d5faf37c82040b7d6df76152040816fadbeec2a408104c51a0c4cb1c10205beb6fbb0a902040b7d6df7615204082628d062658e08102df5b7dd854810205beb6fbb0a902041e1edc72a871040816fadbeec2a413e74c58ba78

def aZ161 : List ℕ := AZ0.codes 128 0 0x20408102052b1d6b119b26040810204081026cd9302040810204081026870d2604081020408102052b1d6b119b26040810204081026cd9302040810204081026870d26040810204081020b62ef487ef583a9e81d4f40b7d6df5ac620753d03a9e816fadbeb58c40ea7a0753d03fb0b47febbdb26040810204081026cd9302040810204081026870d260408102040810207e3ee1b3529364c081020408574e1c2fd8

def aZ122 : List ℕ := AZ0.codes 128 0 0x137dffd7235f05da358d577002ed1ac6abb8026fbffae46be0bb46b1aaee005da358d5770020452777b5ce5020452777b5ce502041fcf5954fc7f05da358d577002ed1ac6abb8026fbffae46be0bb46b1aaee00902ed0cd77a01955bbfc814c26fbffae46be0bb46b1aaee00587be19faa8020452777b5ce5020452777b5ce502041f2e6a5e62ef05da358d577002ed1ac6abb8016805a1e67bbd6d5805a0168799eef5b56016805a0368ddea3cafe0bb46b1aaee003e6f7ae9ee802d00b43ccf77adab00b402d0f33ddeb6ac02d00b405d91ee51d1bc1d4f40ea7a05beb6fad63103a9e81d4f40b7d6df5ac620753d03a9e83fa8b47fe4ded9302040810204081366c9810204081020408134386930204081020408107ed424dfdb01b26040810204081026cd9302040810204081026870d2604088d4b5cfb7c

def aZ123 : List ℕ := [184665466160, 7060738412, 282429536480]

def aZ16q : List ℕ := aZ15s ++ aZ15t ++ aZ15u ++ aZ15v ++ aZ15w ++ aZ15x ++ aZ15y ++ aZ15z ++ aZ160 ++ aZ161 ++ aZ122 ++ aZ123


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZb5 : enumFour 3 = aZ16q := by
  rw [enumFour, aZb4]
  decide +kernel

def aZ162 : List ℕ := AZ0.codes 128 0 0x130204081020408103bbef8fbab0690204126de98081048dbe402040b202040b202040e7e60408164040816404081ce94d9302040810204081366c9810204081020408134386930204081020408103bbef8fbab0690204126de98081048dbe402040b202040b202040e7e60408164040816404081ce94d9302040810204081366c9810204081020408134386930204081020408100

def aZ163 : List ℕ := AZ0.codes 128 0 0x9b364c0810204081020409a1c3498102040810204081ddf7ca1e99db810205901020590102073f302040b202040b202040e74a6c9810204081020409b364c0810204081020409a1c349810204081020408379913705debe41020936f4c0408246df2010205901020590102073f302040b202040b202040e74a6c9810204081020409b364c0810204081020409a1c0defbe48f7fe7c

def aZ164 : List ℕ := AZ0.codes 128 0 0x590102073f302040b202040b202040e74a6c9810204081020409b364c0810204081020409a1c3498102040810204083799136c49d17410205901020590102073f302040b202040b202040e74a6c9810204081020409b364c0810204081020409a1c3498102040810204081ddf7ca1e99db810205901020590102073f302040b202040b202040e74a6c98102040810207835c8e7362d4

def aZ165 : List ℕ := AZ0.codes 128 0 0x1026870d26040810204081020bdee44938b7e107836d58b66bda078347cc31ec450408164040816404081cfcc08102c808102c8081039d29b26040810204081026cd9302040810204081026870d26040810204081020777df287a676e0408164040816404081cfcc08102c808102c8081039d29b26040810204081026cd9302040810204081026870d26040810204081020777df287a676e04081640416f6dbf038ca

def aZ166 : List ℕ := AZ0.codes 128 0 0x81ce94d9302040810204081366c9810204081020408134386930204081020408103bbef943d33b702040b202040b202040e7e60408164040816404081ce94d9302040810204081366c9810204081020408134386930204081020408103bbef943d33b702040b202040b202040e7e60408164040816404081ce94d9302040810204081366c9810204081020327f6683420f8

def aZ167 : List ℕ := AZ0.codes 128 0 0x1020408103bbef943d33b702040b202040b202040e7e60408164040816404081ce94d9302040810204081366c9810204081020408134386930204081020408103bbef943d33b702040b202040b202040e7e60408164040816404081ce94d9302040810204081366c9810204081020408134386930204081020408106f3226d893a2e82040b202040b202040e7e6040816404081641117b4a91ce7fc

def aZ168 : List ℕ := AZ0.codes 128 0 0x20409b364c0810204081020409a1c3498102040810204081ddf7ca1e99db810205901020590102073f302040b202040b202040e74a6c9810204081020409b364c0810204081020409a1c3498102040810204083799136c49d17410205901020590102073f302040b202040b202040e74a6c9810204081020409b364c0810204081020409a1c349810211232e0f133ee0

def aZ169 : List ℕ := AZ0.codes 128 0 0x40816404081cfcc08102c808102c8081039d29b26040810204081026cd9302040810204081026870d26040810204081020bdebebcb4384d0408164040816404081cfcc08102c808102c8081039d29b26040810204081026cd9302040810204081026870d26040810204081020777df287a676e0408164040816404081cfcc08102c808102c8081039d29b26040810209b6cc5c7ea3c0

def aZ16a : List ℕ := AZ0.codes 128 0 0x4081020409a1c3498102040810204083799136c49d17410205901020590102073f302040b202040b202040e74a6c9810204081020409b364c0810204081020409a1c3498102040810204081ddf7ca1e99db810205901020590102073f302040b202040b202040e74a6c9810204081020409b364c0810204081020409a1c3498102040810204081ddf7ca1e99db8102054fecc859b6e8

def aZ16b : List ℕ := AZ0.codes 128 0 0x40816404081ce94d9302040810204081366c9810204081020408134386930204081020408103bbef943d33b702040b202040b202040e7e60408164040816404081ce94d9302040810204081366c9810204081020408134386930204081020408103bbef943d33b702040b202040b202040e7e60408164040816404081ce94d9302040810204081366c98102055b662e3f61e8

def aZ124 : List ℕ := AZ0.codes 128 0 0x4c081020408102040eefbe50f4cedc08102c808102c8081039f9810205901020590102073a5364c08102040810204d9b260408102040810204d0e1a4c081020408102040eefbe50f4cedc08102c808102c8081039f9810205901020590102073a5364c08102040810204d9b260408102040810204d0e1a4c081020408102041bcc89b624e8ba08102c808102c8081039f98102134b246f382b70

def aZ125 : List ℕ := AZ0.codes 128 0 0x409a1c3498102040810204081ddf7ca1efef19b26040810204081026cd9302040810204081026870d26040810204081020777df287bfbc66c9810204081020409b364c0810204081020409a1c34981020408102040847bd9a7045f35410205901020590102073f302040b202040b202040e74a6c9810204081020409b364c0810204081020409a1c13569ddd1ea04c

def aZ126 : List ℕ := AZ0.codes 128 0 0x8105df273d6e7039b64c08102040810204d9b260408102040810204d0e1a4c081020408102040eefbe50f7f78cd9302040810204081366c9810204081020408134386930204081020408103bbef943dfde3364c08102040810204d9b260408102040810204d0e1a4c08102040810204177c9cf5b9c0e6d9302040810204081366c9810204081020f56f58a16b9c0

def aZ127 : List ℕ := AZ0.codes 128 0 0x4d9b260408102040810204d0e1a4c0810204081020423decd37ffd0fad9302040810204081366c9810204081020408134386930204081020408103bbef943dfde3364c08102040810204d9b260408102040810204d0e1a4c081020408102040eefbe50f7f78cd9302040810204081366c98102040810204081343869302040810205ce16dd553c44

def aZ128 : List ℕ := AZ0.codes 128 0 0x134386930204081020408103bbef943dfde3364c08102040810204d9b260408102040810204d0e1a4c08102040810204177c9cf5b9c0e6d9302040810204081366c9810204081020408134386930204081020408103bbef943dfde3364c08102040810204d9b260408102040810204d0e1a4c081020408102040eefbe50f7f78cd9302040810204ce6e8a3d7764

def aZ129 : List ℕ := AZ0.codes 128 0 0x81ddf7ca1efef19b26040810204081026cd9302040810204081026870d26040810204081020777df287bfbc66c9810204081020409b364c0810204081020409a1c3498102040810204082ef939eb7381cdb26040810204081026cd9302040810204081026870d26040810204081020777df287bfbc66c9810204081020409b364c0810204081020b77bd78d4b5de

def aZ12a : List ℕ := AZ0.codes 128 0 0x5901020590102073a5364c08102040810204d9b260408102040810204d0e1a4c081020408102040b7d6df5a9ce0408164040816404081cfcc08102c808102c8081039d29b26040810204081026cd9302040810204081026870d260408102040810215029c1d9634456c9810204081020409b364c0810204081020409a1c3498102040810215230c5f5bf45c

def aZ12b : List ℕ := AZ0.codes 128 0 0x81ddf7c7dd583481020936f4c040824dbd301020b02855f1c67470408164040816404081cfcc08102c808102c8081039d29b26040810204081026cd9302040810204081026870d260408102040810209ee2f7a312f5a0408164040816404081cfcc08102c808102c8081039d29b26040810204081026cd9302040810204081026870d260408102040810205beb6fad4e702040b202040b202040e7e6042bedafbdf1e4

def aZ12c : List ℕ := AZ0.codes 128 0 0x2040810205beb6fad4e702040b202040b202040e7e60408164040816404081ce94d9302040810204081366c9810204081020408134386930204081020408102df5b7d6a73810205901020590102073f302040b202040b202040e74a6c9810204081020409b364c0810204081020409a1c349810204081020408373fbbbc7ec96c1020936f4c040824dbd301020777df1f7560d2040824dbd301020936f4c079af459387c4a

def aZ12d : List ℕ := AZ0.codes 128 0 0x1e675b5caa66be081049b7a60204126de9808103bbef8fbab0690204126de98081049b7a602040eefbe3eeac1a4081049b7a60204126de980810a81835f1b7b6382040b202040b202040e7e60408164040816404081ce94d9302040810204081366c9810204081020408134386930204081020408109f7aae4193c3402040b202040b202040e7e60408164040816404081ce94d9302040810204081366c981020408102040813438693020457d75f7a297c

def aZ12e : List ℕ := AZ0.codes 57 0 0x2a4ca8906be0881b16bfdcf449d60f35e8b377d6b01a047bd0724ffa0f35e8b377d6b00f35e8b377d6b01a047bd0724ffa0f35e8b377d6b00f35e8b377d6b00b402d06737491eb7de05a0168339ba48f5bef02d00b40a8132943972ec83cd7a2cddf5ac03cd7a2cddf5ac06811ef41c93fe83cd7a2cddf5ac058996140d7c2101bd1be72f967486811ef41c93fe83cd7a2cddf5ac0399de8c4e97e102d00b419cdd247adf7816805a0ce6e923d6fbc0b402d027365bbea854860f35e8b377d6b00f35e8b377d6b00ea7a0753d0199b7e70cd5fa03a9e81d4f40666df9c3357e80ea7a0753d08b38ebe389f6083cd7a2cddf5ac02b3c245cfdffb03a9e81d4f40666df9c3357e80ea7a0753d0199b7e70cd5fa03a9e836fd336dca

def aZjy : List ℕ := aZ162 ++ aZ163 ++ aZ164 ++ aZ165 ++ aZ166 ++ aZ167 ++ aZ168 ++ aZ169 ++ aZ16a ++ aZ16b ++ aZ124 ++ aZ125 ++ aZ126 ++ aZ127 ++ aZ128 ++ aZ129 ++ aZ12a ++ aZ12b ++ aZ12c ++ aZ12d ++ aZ12e


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZb6 : enumFour 4 = aZjy := by
  rw [enumFour, aZb5]
  decide +kernel

end AZ2

namespace AZ2

open AZ3

/- The base enumeration follows from the checked transpose map and horizontal completeness. -/
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem startFour_mem_of_cert
    (hStartEq : startFour = (enum 1).map transposeCode)
    (hEnum : ∀ q, q ∈ enum 1 ↔ ValidCode 1 q)
    (hTranspose : ∀ x, ValidFourCode 0 x ↔
      ∃ q, ValidCode 1 q ∧ transposeCode q = x)
    (x : ℕ) : x ∈ startFour ↔ ValidFourCode 0 x := by
  rw [hStartEq, List.mem_map, hTranspose]
  constructor
  · rintro ⟨q, hq, heq⟩
    exact ⟨q, (hEnum q).mp hq, heq⟩
  · rintro ⟨q, hq, heq⟩
    exact ⟨q, (hEnum q).mpr hq, heq⟩

/- Every valid prefix ends in a vertically commuting three-column window. -/
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem validFour_tail_vok (k x : ℕ) (hx : ValidFourCode k x) :
    vok (x % 531441) := by
  cases k with
  | zero =>
      have hb : x < 531441 := hx.1
      simpa only [Nat.mod_eq_of_lt hb] using hx.2
  | succ k =>
      have hstep := hx.2
      simp only [step4, Bool.and_eq_true, and_assoc] at hstep
      have hm : (((x / 81) % 531441) % 6561) * 81 + x % 81 =
          x % 531441 := by omega
      simpa only [hm] using hstep.1

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nextFour_good (s : ℕ) :
    (nextFour s).Nodup ∧ ∀ d ∈ nextFour s, d < 81 := by
  constructor
  · exact List.Nodup.filter _ (List.nodup_dedup _)
  · intro d hd
    simpa only [nextFour, List.mem_filter, decide_eq_true_eq] using
      (List.mem_filter.mp hd).2

/- Only vertically admissible prefixes need a finite next-column certificate. -/
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nextFour_mem_of_cert
    (hStart : ∀ x, x ∈ startFour ↔ ValidFourCode 0 x)
    (hNext : ∀ s ∈ startFour, ∀ d : Fin 81,
      step4 s d.val = (rawNextFour s).contains d.val)
    (s d : ℕ) (hs : s < 531441) (hv : vok s) :
    d ∈ nextFour s ↔ d < 81 ∧ step4 s d := by
  have hmem : s ∈ startFour := (hStart s).mpr ⟨hs, hv⟩
  constructor
  · intro hd
    have hdata : d ∈ rawNextFour s ∧ d < 81 := by
      simpa [nextFour] using hd
    refine ⟨hdata.2, ?_⟩
    have he := hNext s hmem ⟨d, hdata.2⟩
    change step4 s d = (rawNextFour s).contains d at he
    rw [he]
    simpa using hdata.1
  · rintro ⟨hd, hstep⟩
    have he := hNext s hmem ⟨d, hd⟩
    change step4 s d = (rawNextFour s).contains d at he
    rw [he] at hstep
    have hm : d ∈ rawNextFour s := by simpa using hstep
    simpa [nextFour] using And.intro hm hd

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem enumFour_mem_of_cert
    (hStart : ∀ x, x ∈ startFour ↔ ValidFourCode 0 x)
    (hNext : ∀ s ∈ startFour, ∀ d : Fin 81,
      step4 s d.val = (rawNextFour s).contains d.val)
    (k x : ℕ) : x ∈ enumFour k ↔ ValidFourCode k x := by
  induction k generalizing x with
  | zero => exact hStart x
  | succ k ih =>
      simp only [enumFour, List.mem_flatMap, List.mem_map]
      constructor
      · rintro ⟨s, hs, d, hd, rfl⟩
        have hvalid : ValidFourCode k s := (ih s).mp hs
        obtain ⟨hdlt, hstep⟩ :=
          (nextFour_mem_of_cert hStart hNext _ _
            (Nat.mod_lt _ (by decide)) (validFour_tail_vok k s hvalid)).mp hd
        have hdiv : (81 * s + d) / 81 = s := by omega
        have hmod : (81 * s + d) % 81 = d := by omega
        simp only [ValidFourCode, hdiv, hmod]
        exact ⟨hvalid, hstep⟩
      · rintro ⟨hvalid, hstep⟩
        refine ⟨x / 81, (ih _).mpr hvalid, x % 81, ?_, ?_⟩
        · exact (nextFour_mem_of_cert hStart hNext _ _
            (Nat.mod_lt _ (by decide))
            (validFour_tail_vok k (x / 81) hvalid)).mpr
              ⟨Nat.mod_lt _ (by decide), hstep⟩
        · omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem validFourCode_bound (k x : ℕ) (hx : ValidFourCode k x) :
    x < 81 ^ (k + 3) := by
  induction k generalizing x with
  | zero => exact hx.1
  | succ k ih =>
      have hb : x / 81 < 81 ^ (k + 3) := ih _ hx.1
      have hr : x % 81 < 81 := Nat.mod_lt _ (by decide)
      change x < 81 ^ (k + 1 + 3)
      have hk : k + 1 + 3 = (k + 3) + 1 := by omega
      rw [hk, Nat.pow_succ]
      omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem enumFour_bound_of_cert
    (hStart : ∀ x, x ∈ startFour ↔ ValidFourCode 0 x)
    (hNext : ∀ s ∈ startFour, ∀ d : Fin 81,
      step4 s d.val = (rawNextFour s).contains d.val)
    (k x : ℕ) (hx : x ∈ enumFour k) : x < 81 ^ (k + 3) :=
  validFourCode_bound k x ((enumFour_mem_of_cert hStart hNext k x).mp hx)

end AZ2

namespace AZ2

open AZ3

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem startFour_mem (x : ℕ) : x ∈ startFour ↔ ValidFourCode 0 x :=
  startFour_mem_of_cert startFour_eq_map (fun q => enum_mem 1 q) validFour_zero_iff x

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nextFour_mem (s d : ℕ) (hs : s < 531441) (hv : vok s) :
    d ∈ nextFour s ↔ d < 81 ∧ step4 s d :=
  nextFour_mem_of_cert startFour_mem startFour_next s d hs hv

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem enumFour_mem (k x : ℕ) : x ∈ enumFour k ↔ ValidFourCode k x :=
  enumFour_mem_of_cert startFour_mem startFour_next k x

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem enumFour_bound (k x : ℕ) (hx : x ∈ enumFour k) : x < 81 ^ (k + 3) :=
  enumFour_bound_of_cert startFour_mem startFour_next k x hx

end AZ2

namespace AZ1n

open AZ2

/- Structurally recursive merge; exhausted fuel still preserves every entry. -/
def mergeCodes : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
      if x ≤ y then x :: mergeCodes fuel xs (y :: ys)
      else y :: mergeCodes fuel (x :: xs) ys

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem mem_mergeCodes (fuel : ℕ) (xs ys : List ℕ) (q : ℕ) :
    q ∈ mergeCodes fuel xs ys ↔ q ∈ xs ∨ q ∈ ys := by
  induction fuel generalizing xs ys with
  | zero => simp [mergeCodes]
  | succ fuel ih =>
      cases xs with
      | nil => simp [mergeCodes]
      | cons x xs =>
          cases ys with
          | nil => simp [mergeCodes]
          | cons y ys =>
              by_cases h : x ≤ y
              · simp only [mergeCodes, if_pos h, List.mem_cons, ih]
                tauto
              · simp only [mergeCodes, if_neg h, List.mem_cons, ih]
                tauto

/- A kernel-computable sorting certificate. Membership is independent of fuel. -/
def sortCodes : ℕ → List ℕ → List ℕ
  | 0, xs => xs
  | fuel + 1, xs =>
      mergeCodes xs.length
        (sortCodes fuel (xs.take (xs.length / 2)))
        (sortCodes fuel (xs.drop (xs.length / 2)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem mem_sortCodes (fuel : ℕ) (xs : List ℕ) (q : ℕ) :
    q ∈ sortCodes fuel xs ↔ q ∈ xs := by
  induction fuel generalizing xs with
  | zero => rfl
  | succ fuel ih =>
      simp only [sortCodes, mem_mergeCodes, ih]
      rw [← List.mem_append, List.take_append_drop]

/- A sorted-list certificate transports the complete semantic enumeration. -/
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem mem_of_sorted_enum (edges states : List ℕ)
    (enumeration : ℕ → List ℕ) (valid : ℕ → ℕ → Prop) (fuel k : ℕ)
    (hsort : sortCodes fuel edges = sortCodes fuel states)
    (henum : enumeration k = states)
    (hmem : ∀ q, q ∈ enumeration k ↔ valid k q) (q : ℕ) :
    q ∈ edges ↔ valid k q := by
  calc
    q ∈ edges ↔ q ∈ sortCodes fuel edges := (mem_sortCodes fuel edges q).symm
    _ ↔ q ∈ sortCodes fuel states := by rw [hsort]
    _ ↔ q ∈ states := mem_sortCodes fuel states q
    _ ↔ q ∈ enumeration k := by rw [henum]
    _ ↔ valid k q := hmem q

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem bound_of_mem_certificate (edges : List ℕ) (valid : ℕ → Prop) (bound : ℕ)
    (hmem : ∀ q, q ∈ edges ↔ valid q)
    (hbound : ∀ q, valid q → q < bound) (q : ℕ) (hq : q ∈ edges) : q < bound :=
  hbound q ((hmem q).mp hq)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def edgeCodes_sorted : sortCodes 12 edgeCodes = sortCodes 12 aZjy :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem edgeCodes_mem (q : ℕ) : q ∈ edgeCodes ↔ ValidFourCode 4 q :=
  mem_of_sorted_enum edgeCodes aZjy enumFour ValidFourCode 12 4
    edgeCodes_sorted aZb6 (enumFour_mem 4) q

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem edgeCodes_bound (q : ℕ) (hq : q ∈ edgeCodes) : q < 81 ^ 7 :=
  bound_of_mem_certificate edgeCodes (ValidFourCode 4) (81 ^ 7)
    edgeCodes_mem (validFourCode_bound 4) q hq

end AZ1n

/-! Initial class multiplicities, certified without repeated tree lookups. -/

namespace AZ1n

open AZ3 AZ4

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem countP_labels (xs : List ℕ) (labels : List (Fin 32))
    (h : xs.map classOf = labels) (c : Fin 32) :
    xs.countP (fun x => classOf x == c) = labels.countP (fun x => x == c) := by
  simpa only [List.countP_map, Function.comp_def] using
    congrArg (fun ys : List (Fin 32) => ys.countP (fun y => y == c)) h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem countP_append_cert {xs ys : List ℕ} {a b : ℕ} (c : Fin 32)
    (hx : xs.countP (fun x => classOf x == c) = a)
    (hy : ys.countP (fun x => classOf x == c) = b) :
    (xs ++ ys).countP (fun x => classOf x == c) = a + b := by
  rw [List.countP_append, hx, hy]

def aZea : List (Fin 32) := (AZ0.codes 182 0 0xc4000640000000000000000000000000000000000000000560002c00000000000000000000000000000000000000002b0000c00000000000000000000000000000028000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b800000000060048e0000000000c0092058000000000000000000054b000000b80000000006005a8).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ61 : List ℕ := AZ0.codes 32 0 0x50c0058c0204200000058c4680fa40000000000000007ec1fc

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZeb : aZ1d.map classOf = aZea :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ8k : ∀ c : Fin 32,
    aZea.countP (fun x => x == c) = aZ61.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZjm (c : Fin 32) :
    aZ1d.countP (fun s => classOf s == c) = aZ61.getD c.val 0 :=
  (countP_labels _ _ aZeb c).trans (aZ8k c)

def aZec : List (Fin 32) := (AZ0.codes 291 0 0x3800000000020099600000000004013341000000000000000000000c20000003800000000020099e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d40006c0000000d40006c00000000000000c40006400000).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ62 : List ℕ := AZ0.codes 32 0 0x2c6050c00000000000000143000000000000000b2e901840fe43fa

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZed : aZ1e.map classOf = aZec :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ8l : ∀ c : Fin 32,
    aZec.countP (fun x => x == c) = aZ62.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZjn (c : Fin 32) :
    aZ1e.countP (fun s => classOf s == c) = aZ62.getD c.val 0 :=
  (countP_labels _ _ aZed c).trans (aZ8l c)

def aZee : List (Fin 32) := (AZ0.codes 102 0 0x5aa00000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ63 : List ℕ := AZ0.codes 32 0 0x41000000000000000000000000000000008d2000594166

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZef : aZ1f.map classOf = aZee :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ8m : ∀ c : Fin 32,
    aZee.countP (fun x => x == c) = aZ63.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZjo (c : Fin 32) :
    aZ1f.countP (fun s => classOf s == c) = aZ63.getD c.val 0 :=
  (countP_labels _ _ aZef c).trans (aZ8m c)

def aZeg : List (Fin 32) := (AZ0.codes 196 0 0x370001c00000000000000000000000000000000000000001b8000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ64 : List ℕ := AZ0.codes 32 0 0x16300000000000000000000000000000000000000000000000bec2fc

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZeh : aZ1g.map classOf = aZeg :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ8n : ∀ c : Fin 32,
    aZeg.countP (fun x => x == c) = aZ64.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZjp (c : Fin 32) :
    aZ1g.countP (fun s => classOf s == c) = aZ64.getD c.val 0 :=
  (countP_labels _ _ aZeh c).trans (aZ8n c)

def aZei : List (Fin 32) := (AZ0.codes 346 0 0x60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c0000000001004cb000000000020099a0800000000000000000000610000001c0000000001004cf00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006e00038).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ65 : List ℕ := AZ0.codes 32 0 0xa180000000000000000000143000000000000000b2e01004133c4d0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZej : aZ1h.map classOf = aZei :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ8o : ∀ c : Fin 32,
    aZei.countP (fun x => x == c) = aZ65.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZjq (c : Fin 32) :
    aZ1h.countP (fun s => classOf s == c) = aZ65.getD c.val 0 :=
  (countP_labels _ _ aZej c).trans (aZ8o c)

def aZek : List (Fin 32) := (AZ0.codes 162 0 418366390984209596416).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ66 : List ℕ := AZ0.codes 32 0 0x4100000000000000000000000000000000000000b042c2

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZel : aZ1i.map classOf = aZek :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ8p : ∀ c : Fin 32,
    aZek.countP (fun x => x == c) = aZ66.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZjr (c : Fin 32) :
    aZ1i.countP (fun s => classOf s == c) = aZ66.getD c.val 0 :=
  (countP_labels _ _ aZel c).trans (aZ8p c)

def aZem : List (Fin 32) := (AZ0.codes 318 0 0x370001c00000000000000000000000000000000000000001b8000e00000000000000000000000000000000000000000dc000700000000000000000000000000000000000000000000000000000000000000).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ67 : List ℕ := AZ0.codes 32 0 0x224800000000000000000000000000000000000000000000013a44ea

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZen : aZ1j.map classOf = aZem :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ8q : ∀ c : Fin 32,
    aZem.countP (fun x => x == c) = aZ67.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZjs (c : Fin 32) :
    aZ1j.countP (fun s => classOf s == c) = aZ67.getD c.val 0 :=
  (countP_labels _ _ aZen c).trans (aZ8q c)

def aZeo : List (Fin 32) := (AZ0.codes 156 0 0).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ68 : List ℕ := AZ0.codes 32 0 10338936

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZep : aZ1k.map classOf = aZeo :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ8r : ∀ c : Fin 32,
    aZeo.countP (fun x => x == c) = aZ68.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZjt (c : Fin 32) :
    aZ1k.countP (fun s => classOf s == c) = aZ68.getD c.val 0 :=
  (countP_labels _ _ aZep c).trans (aZ8r c)

def aZeq : List (Fin 32) := (AZ0.codes 324 0 0x720003a000000000000000001c8000e8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b0000000000001328000000000000264870000000000000000000068e000000b0000000000001340000000000000).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ69 : List ℕ := AZ0.codes 32 0 0xb1800000000000000000000a180000000000000d5b0000000013044c2

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZer : aZ1l.map classOf = aZeq :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ8s : ∀ c : Fin 32,
    aZeq.countP (fun x => x == c) = aZ69.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZju (c : Fin 32) :
    aZ1l.countP (fun s => classOf s == c) = aZ69.getD c.val 0 :=
  (countP_labels _ _ aZer c).trans (aZ8s c)

def aZes : List (Fin 32) := (AZ0.codes 141 0 0).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ6a : List ℕ := AZ0.codes 32 0 9847386

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZet : aZ1m.map classOf = aZes :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ8t : ∀ c : Fin 32,
    aZes.countP (fun x => x == c) = aZ6a.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZjv (c : Fin 32) :
    aZ1m.countP (fun s => classOf s == c) = aZ6a.getD c.val 0 :=
  (countP_labels _ _ aZet c).trans (aZ8t c)

def aZbh : List (Fin 32) := (AZ0.codes 138 0 0).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ3p : List ℕ := AZ0.codes 32 0 9749076

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZd0 : aZ6.map classOf = aZbh :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ6j : ∀ c : Fin 32,
    aZbh.countP (fun x => x == c) = aZ3p.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZig (c : Fin 32) :
    aZ6.countP (fun s => classOf s == c) = aZ3p.getD c.val 0 :=
  (countP_labels _ _ aZd0 c).trans (aZ6j c)

def aZbi : List (Fin 32) := (AZ0.codes 247 0 0x3d7c00000000000000000000000000000000000000000000000).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ3q : List ℕ := AZ0.codes 32 0 0x10000000000000000000000000000000000000000000000000000fac3ec

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZd1 : aZ7.map classOf = aZbi :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ6k : ∀ c : Fin 32,
    aZbi.countP (fun x => x == c) = aZ3q.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZih (c : Fin 32) :
    aZ7.countP (fun s => classOf s == c) = aZ3q.getD c.val 0 :=
  (countP_labels _ _ aZd1 c).trans (aZ6k c)

def aZbj : List (Fin 32) := (AZ0.codes 237 0 0).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ3r : List ℕ := AZ0.codes 32 0 16139226

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZd2 : aZ8.map classOf = aZbj :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ6l : ∀ c : Fin 32,
    aZbj.countP (fun x => x == c) = aZ3r.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZii (c : Fin 32) :
    aZ8.countP (fun s => classOf s == c) = aZ3r.getD c.val 0 :=
  (countP_labels _ _ aZd2 c).trans (aZ6l c)

def aZbk : List (Fin 32) := (AZ0.codes 262 0 0x3d7c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ3s : List ℕ := AZ0.codes 32 0 0x1000000000000000000000000000000000000000000000000000112444a

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZd3 : aZ9.map classOf = aZbk :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ6m : ∀ c : Fin 32,
    aZbk.countP (fun x => x == c) = aZ3s.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZij (c : Fin 32) :
    aZ9.countP (fun s => classOf s == c) = aZ3s.getD c.val 0 :=
  (countP_labels _ _ aZd3 c).trans (aZ6m c)

def aZbl : List (Fin 32) := (AZ0.codes 160 0 0).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ3t : List ℕ := AZ0.codes 32 0 10470080

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZd4 : aZa.map classOf = aZbl :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ6n : ∀ c : Fin 32,
    aZbl.countP (fun x => x == c) = aZ3t.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZik (c : Fin 32) :
    aZa.countP (fun s => classOf s == c) = aZ3t.getD c.val 0 :=
  (countP_labels _ _ aZd4 c).trans (aZ6n c)

def aZbm : List (Fin 32) := (AZ0.codes 237 0 0xe40007400000000000000000390001d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001600000000000026500000000000004c90e00000000000000000000d1c00000160000000000002680000).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ3u : List ℕ := AZ0.codes 32 0 0xb1800000000000000000000a180000000000000d5b000000000d4c354

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZd5 : aZb.map classOf = aZbm :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ6o : ∀ c : Fin 32,
    aZbm.countP (fun x => x == c) = aZ3u.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZil (c : Fin 32) :
    aZb.countP (fun s => classOf s == c) = aZ3u.getD c.val 0 :=
  (countP_labels _ _ aZd5 c).trans (aZ6o c)

def aZbn : List (Fin 32) := (AZ0.codes 123 0 0).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ3v : List ℕ := AZ0.codes 32 0 8208886

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZd6 : aZc.map classOf = aZbn :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ6p : ∀ c : Fin 32,
    aZbn.countP (fun x => x == c) = aZ3v.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZim (c : Fin 32) :
    aZc.countP (fun s => classOf s == c) = aZ3v.getD c.val 0 :=
  (countP_labels _ _ aZd6 c).trans (aZ6p c)

def aZbo : List (Fin 32) := (AZ0.codes 311 0 0x3d7c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ3w : List ℕ := AZ0.codes 32 0 0x100000000000000000000000000000000000000000000000000013ac4ec

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZd7 : aZd.map classOf = aZbo :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ6q : ∀ c : Fin 32,
    aZbo.countP (fun x => x == c) = aZ3w.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZin (c : Fin 32) :
    aZd.countP (fun s => classOf s == c) = aZ3w.getD c.val 0 :=
  (countP_labels _ _ aZd7 c).trans (aZ6q c)

def aZbp : List (Fin 32) := (AZ0.codes 159 0 0).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ3x : List ℕ := AZ0.codes 32 0 10437246

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZd8 : aZe.map classOf = aZbp :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ6r : ∀ c : Fin 32,
    aZbp.countP (fun x => x == c) = aZ3x.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZio (c : Fin 32) :
    aZe.countP (fun s => classOf s == c) = aZ3x.getD c.val 0 :=
  (countP_labels _ _ aZd8 c).trans (aZ6r c)

def aZbq : List (Fin 32) := (AZ0.codes 247 0 0).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ3y : List ℕ := AZ0.codes 32 0 16466926

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZd9 : aZf.map classOf = aZbq :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ6s : ∀ c : Fin 32,
    aZbq.countP (fun x => x == c) = aZ3y.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZip (c : Fin 32) :
    aZf.countP (fun s => classOf s == c) = aZ3y.getD c.val 0 :=
  (countP_labels _ _ aZd9 c).trans (aZ6s c)

def aZbr : List (Fin 32) := (AZ0.codes 158 0 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c00000000090024a00000000012004922400000000000000000002248000003c0000000009002523d7c00000000000000000000000000000000000000000000000000000000000000000000).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ3z : List ℕ := AZ0.codes 32 0 0x400000000000000000000a18000002c600000c0c303200000000000076c1dc

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZda : aZg.map classOf = aZbr :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ6t : ∀ c : Fin 32,
    aZbr.countP (fun x => x == c) = aZ3z.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZiq (c : Fin 32) :
    aZg.countP (fun s => classOf s == c) = aZ3z.getD c.val 0 :=
  (countP_labels _ _ aZda c).trans (aZ6t c)

def aZbs : List (Fin 32) := (AZ0.codes 326 0 8915832243113532562866236).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ40 : List ℕ := AZ0.codes 32 0 0x58c000000000000000000000000000000000000000000000000013fc540

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZdb : aZh.map classOf = aZbs :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ6u : ∀ c : Fin 32,
    aZbs.countP (fun x => x == c) = aZ40.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZir (c : Fin 32) :
    aZh.countP (fun s => classOf s == c) = aZ40.getD c.val 0 :=
  (countP_labels _ _ aZdb c).trans (aZ6u c)

def aZbt : List (Fin 32) := (AZ0.codes 123 0 0).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ41 : List ℕ := AZ0.codes 32 0 8208886

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZdc : aZi.map classOf = aZbt :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ6v : ∀ c : Fin 32,
    aZbt.countP (fun x => x == c) = aZ41.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZis (c : Fin 32) :
    aZi.countP (fun s => classOf s == c) = aZ41.getD c.val 0 :=
  (countP_labels _ _ aZdc c).trans (aZ6v c)

def aZbu : List (Fin 32) := (AZ0.codes 355 0 0x3d7c00000000000000000000000000000000000000000000000).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ42 : List ℕ := AZ0.codes 32 0 0x1000000000000000000000000000000000000000000000000000170c5c4

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZdd : aZj.map classOf = aZbu :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ6w : ∀ c : Fin 32,
    aZbu.countP (fun x => x == c) = aZ42.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZit (c : Fin 32) :
    aZj.countP (fun s => classOf s == c) = aZ42.getD c.val 0 :=
  (countP_labels _ _ aZdd c).trans (aZ6w c)

def aZbv : List (Fin 32) := (AZ0.codes 242 0 0xf5f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ43 : List ℕ := AZ0.codes 32 0 0x10000000000000000000000000000000000000000000000000000f843e2

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZde : aZk.map classOf = aZbv :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ6x : ∀ c : Fin 32,
    aZbv.countP (fun x => x == c) = aZ43.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZiu (c : Fin 32) :
    aZk.countP (fun s => classOf s == c) = aZ43.getD c.val 0 :=
  (countP_labels _ _ aZde c).trans (aZ6x c)

def aZbw : List (Fin 32) := (AZ0.codes 218 0 0).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ44 : List ℕ := AZ0.codes 32 0 14467956

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZdf : aZl.map classOf = aZbw :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ6y : ∀ c : Fin 32,
    aZbw.countP (fun x => x == c) = aZ44.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZiv (c : Fin 32) :
    aZl.countP (fun s => classOf s == c) = aZ44.getD c.val 0 :=
  (countP_labels _ _ aZdf c).trans (aZ6y c)

def aZbx : List (Fin 32) := (AZ0.codes 322 0 0x2f000000000180285a00000000030050edf00000000000000000001ebe000002f00000000018028040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f5f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a00000000000026500000000000004ca0e00000000000000000000d1c000001a000000000000268800000000000000000000000000000000000000).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ45 : List ℕ := AZ0.codes 32 0 0x3000000000469000b18000050c00000000000000cda000000005111c44e

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZdg : aZm.map classOf = aZbx :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ6z : ∀ c : Fin 32,
    aZbx.countP (fun x => x == c) = aZ45.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZiw (c : Fin 32) :
    aZm.countP (fun s => classOf s == c) = aZ45.getD c.val 0 :=
  (countP_labels _ _ aZdg c).trans (aZ6z c)

def aZby : List (Fin 32) := (AZ0.codes 132 0 0xcc0000000000000000000000000000034).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ46 : List ℕ := AZ0.codes 32 0 0x11a4000000000000000000000000000000000000000000078c1e4

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZdh : aZn.map classOf = aZby :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ70 : ∀ c : Fin 32,
    aZby.countP (fun x => x == c) = aZ46.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZix (c : Fin 32) :
    aZn.countP (fun s => classOf s == c) = aZ46.getD c.val 0 :=
  (countP_labels _ _ aZdh c).trans (aZ70 c)

def aZbz : List (Fin 32) := (AZ0.codes 371 0 0x1ebe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ47 : List ℕ := AZ0.codes 32 0 0x1000000000000000000000000000000000000000000000000000178c5e4

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZdi : aZo.map classOf = aZbz :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ71 : ∀ c : Fin 32,
    aZbz.countP (fun x => x == c) = aZ47.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZiy (c : Fin 32) :
    aZo.countP (fun s => classOf s == c) = aZ47.getD c.val 0 :=
  (countP_labels _ _ aZdi c).trans (aZ71 c)

def aZc0 : List (Fin 32) := (AZ0.codes 132 0 0).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ48 : List ℕ := AZ0.codes 32 0 9552456

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZdj : aZp.map classOf = aZc0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ72 : ∀ c : Fin 32,
    aZc0.countP (fun x => x == c) = aZ48.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZiz (c : Fin 32) :
    aZp.countP (fun s => classOf s == c) = aZ48.getD c.val 0 :=
  (countP_labels _ _ aZdj c).trans (aZ72 c)

def aZc1 : List (Fin 32) := (AZ0.codes 366 0 0x7af800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ49 : List ℕ := AZ0.codes 32 0 0x100000000000000000000000000000000000000000000000000017645da

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZdk : aZq.map classOf = aZc1 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ73 : ∀ c : Fin 32,
    aZc1.countP (fun x => x == c) = aZ49.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZj0 (c : Fin 32) :
    aZq.countP (fun s => classOf s == c) = aZ49.getD c.val 0 :=
  (countP_labels _ _ aZdk c).trans (aZ73 c)

def aZc2 : List (Fin 32) := (AZ0.codes 133 0 0).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ4a : List ℕ := AZ0.codes 32 0 9585226

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZdl : aZr.map classOf = aZc2 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ74 : ∀ c : Fin 32,
    aZc2.countP (fun x => x == c) = aZ4a.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZj1 (c : Fin 32) :
    aZr.countP (fun s => classOf s == c) = aZ4a.getD c.val 0 :=
  (countP_labels _ _ aZdl c).trans (aZ74 c)

def aZc3 : List (Fin 32) := (AZ0.codes 221 0 0xf5f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a00000000000026500000000000004ca0e00000000000000000000d1c000001a0000000000002688000).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ4b : List ℕ := AZ0.codes 32 0 0x1000000000000000000000050c00000000000000cda0000000000bf42fe

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZdm : aZs.map classOf = aZc3 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ75 : ∀ c : Fin 32,
    aZc3.countP (fun x => x == c) = aZ4b.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZj2 (c : Fin 32) :
    aZs.countP (fun s => classOf s == c) = aZ4b.getD c.val 0 :=
  (countP_labels _ _ aZdm c).trans (aZ75 c)

def aZc4 : List (Fin 32) := (AZ0.codes 342 0 0).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ4c : List ℕ := AZ0.codes 32 0 22725996

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZdn : aZt.map classOf = aZc4 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ76 : ∀ c : Fin 32,
    aZc4.countP (fun x => x == c) = aZ4c.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZj3 (c : Fin 32) :
    aZt.countP (fun s => classOf s == c) = aZ4c.getD c.val 0 :=
  (countP_labels _ _ aZdn c).trans (aZ76 c)

def aZc5 : List (Fin 32) := (AZ0.codes 158 0 0x3d7c00000000000000000000000000000000000000000000000).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ4d : List ℕ := AZ0.codes 32 0 0x100000000000000000000000000000000000000000000000000009e427a

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZdo : aZu.map classOf = aZc5 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ77 : ∀ c : Fin 32,
    aZc5.countP (fun x => x == c) = aZ4d.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZj4 (c : Fin 32) :
    aZu.countP (fun s => classOf s == c) = aZ4d.getD c.val 0 :=
  (countP_labels _ _ aZdo c).trans (aZ77 c)

def aZc6 : List (Fin 32) := (AZ0.codes 317 0 0).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ4e : List ℕ := AZ0.codes 32 0 20858106

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZdp : aZv.map classOf = aZc6 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ78 : ∀ c : Fin 32,
    aZc6.countP (fun x => x == c) = aZ4e.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZj5 (c : Fin 32) :
    aZv.countP (fun s => classOf s == c) = aZ4e.getD c.val 0 :=
  (countP_labels _ _ aZdp c).trans (aZ78 c)

def aZc7 : List (Fin 32) := (AZ0.codes 156 0 0x1e00000003b0001600000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000780000000012004940000000002400924480000000000000000000449000000780000000012004997c00000000000000000000000000000000000000000000000).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ4f : List ℕ := AZ0.codes 32 0 0x1230000000000000000000a18000002c600000c0c303200000000000072c1cc

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZdq : aZw.map classOf = aZc7 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ79 : ∀ c : Fin 32,
    aZc7.countP (fun x => x == c) = aZ4f.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZj6 (c : Fin 32) :
    aZw.countP (fun s => classOf s == c) = aZ4f.getD c.val 0 :=
  (countP_labels _ _ aZdq c).trans (aZ79 c)

def aZc8 : List (Fin 32) := (AZ0.codes 328 0 0).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ4g : List ℕ := AZ0.codes 32 0 22267216

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZdr : aZx.map classOf = aZc8 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ7a : ∀ c : Fin 32,
    aZc8.countP (fun x => x == c) = aZ4g.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZj7 (c : Fin 32) :
    aZx.countP (fun s => classOf s == c) = aZ4g.getD c.val 0 :=
  (countP_labels _ _ aZdr c).trans (aZ7a c)

def aZc9 : List (Fin 32) := (AZ0.codes 241 0 0xf5f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ4h : List ℕ := AZ0.codes 32 0 0x10000000000000000000000000000000000000000000000000000f7c3e0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZds : aZy.map classOf = aZc9 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ7b : ∀ c : Fin 32,
    aZc9.countP (fun x => x == c) = aZ4h.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZj8 (c : Fin 32) :
    aZy.countP (fun s => classOf s == c) = aZ4h.getD c.val 0 :=
  (countP_labels _ _ aZds c).trans (aZ7b c)

def aZca : List (Fin 32) := (AZ0.codes 219 0 0).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ4i : List ℕ := AZ0.codes 32 0 14500726

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZdt : aZz.map classOf = aZca :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ7c : ∀ c : Fin 32,
    aZca.countP (fun x => x == c) = aZ4i.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZj9 (c : Fin 32) :
    aZz.countP (fun s => classOf s == c) = aZ4i.getD c.val 0 :=
  (countP_labels _ _ aZdt c).trans (aZ7c c)

def aZcb : List (Fin 32) := (AZ0.codes 341 0 0xf5f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ4j : List ℕ := AZ0.codes 32 0 0x1000000000000000000000000000000000000000000000000000159c568

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZdu : aZ10.map classOf = aZcb :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ7d : ∀ c : Fin 32,
    aZcb.countP (fun x => x == c) = aZ4j.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZja (c : Fin 32) :
    aZ10.countP (fun s => classOf s == c) = aZ4j.getD c.val 0 :=
  (countP_labels _ _ aZdu c).trans (aZ7d c)

def aZcc : List (Fin 32) := (AZ0.codes 126 0 0).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ4k : List ℕ := AZ0.codes 32 0 8307196

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZdv : aZ11.map classOf = aZcc :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ7e : ∀ c : Fin 32,
    aZcc.countP (fun x => x == c) = aZ4k.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZjb (c : Fin 32) :
    aZ11.countP (fun s => classOf s == c) = aZ4k.getD c.val 0 :=
  (countP_labels _ _ aZdv c).trans (aZ7e c)

def aZcd : List (Fin 32) := (AZ0.codes 327 0 0x3d7c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000680000000000009940000000000001328380000000000000000000347000000680000000000009a200000000000000).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ4l : List ℕ := AZ0.codes 32 0 0x1000000000000000000000050c00000000000000cda00000000013444d2

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZdw : aZ12.map classOf = aZcd :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ7f : ∀ c : Fin 32,
    aZcd.countP (fun x => x == c) = aZ4l.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZjc (c : Fin 32) :
    aZ12.countP (fun s => classOf s == c) = aZ4l.getD c.val 0 :=
  (countP_labels _ _ aZdw c).trans (aZ7f c)

def aZce : List (Fin 32) := (AZ0.codes 213 0 0).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ4m : List ℕ := AZ0.codes 32 0 14304106

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZdx : aZ13.map classOf = aZce :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ7g : ∀ c : Fin 32,
    aZce.countP (fun x => x == c) = aZ4m.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZjd (c : Fin 32) :
    aZ13.countP (fun s => classOf s == c) = aZ4m.getD c.val 0 :=
  (countP_labels _ _ aZdx c).trans (aZ7g c)

def aZcf : List (Fin 32) := (AZ0.codes 246 0 0x3d7c00000000000000000000000000000000000000000000000).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ4n : List ℕ := AZ0.codes 32 0 0x10000000000000000000000000000000000000000000000000000fa43ea

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZdy : aZ14.map classOf = aZcf :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ7h : ∀ c : Fin 32,
    aZcf.countP (fun x => x == c) = aZ4n.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZje (c : Fin 32) :
    aZ14.countP (fun s => classOf s == c) = aZ4n.getD c.val 0 :=
  (countP_labels _ _ aZdy c).trans (aZ7h c)

def aZcg : List (Fin 32) := (AZ0.codes 368 0 0x3d7c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ4o : List ℕ := AZ0.codes 32 0 0x100000000000000000000000000000000000000000000000000017745de

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZdz : aZ15.map classOf = aZcg :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ7i : ∀ c : Fin 32,
    aZcg.countP (fun x => x == c) = aZ4o.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZjf (c : Fin 32) :
    aZ15.countP (fun s => classOf s == c) = aZ4o.getD c.val 0 :=
  (countP_labels _ _ aZdz c).trans (aZ7i c)

def aZch : List (Fin 32) := (AZ0.codes 125 0 0).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ4p : List ℕ := AZ0.codes 32 0 8274426

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZe0 : aZ16.map classOf = aZch :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ7j : ∀ c : Fin 32,
    aZch.countP (fun x => x == c) = aZ4p.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZjg (c : Fin 32) :
    aZ16.countP (fun s => classOf s == c) = aZ4p.getD c.val 0 :=
  (countP_labels _ _ aZe0 c).trans (aZ7j c)

def aZci : List (Fin 32) := (AZ0.codes 326 0 0x3d7c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000680000000000009940000000000001328380000000000000000000347000000680000000000009a2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ4q : List ℕ := AZ0.codes 32 0 0x1000000000000000000000050c00000000000000cda000000000133c4d0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZe1 : aZ17.map classOf = aZci :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ7k : ∀ c : Fin 32,
    aZci.countP (fun x => x == c) = aZ4q.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZjh (c : Fin 32) :
    aZ17.countP (fun s => classOf s == c) = aZ4q.getD c.val 0 :=
  (countP_labels _ _ aZe1 c).trans (aZ7k c)

def aZcj : List (Fin 32) := (AZ0.codes 213 0 0).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ4r : List ℕ := AZ0.codes 32 0 14304106

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZe2 : aZ18.map classOf = aZcj :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ7l : ∀ c : Fin 32,
    aZcj.countP (fun x => x == c) = aZ4r.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZji (c : Fin 32) :
    aZ18.countP (fun s => classOf s == c) = aZ4r.getD c.val 0 :=
  (countP_labels _ _ aZe2 c).trans (aZ7l c)

def aZck : List (Fin 32) := (AZ0.codes 259 0 0x1a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005e00000000030050b4000000000600a1dbe00000000000000000003d7c000005e0000000003005009ebe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ4s : List ℕ := AZ0.codes 32 0 0x30000011a4469000b180000000000000000000000000000000050d7c366

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZe3 : aZ19.map classOf = aZck :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ7m : ∀ c : Fin 32,
    aZck.countP (fun x => x == c) = aZ4s.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZjj (c : Fin 32) :
    aZ19.countP (fun s => classOf s == c) = aZ4s.getD c.val 0 :=
  (countP_labels _ _ aZe3 c).trans (aZ7m c)

def aZcl : List (Fin 32) := (AZ0.codes 240 0 0).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ4t : List ℕ := AZ0.codes 32 0 16237536

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZe4 : aZ1a.map classOf = aZcl :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ7n : ∀ c : Fin 32,
    aZcl.countP (fun x => x == c) = aZ4t.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZjk (c : Fin 32) :
    aZ1a.countP (fun s => classOf s == c) = aZ4t.getD c.val 0 :=
  (countP_labels _ _ aZe4 c).trans (aZ7n c)

def aZcm : List (Fin 32) := (AZ0.codes 139 0 0xf80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000).map (fun x => (⟨x % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32))

def aZ4u : List ℕ := AZ0.codes 32 0 0x1000000000000000000000000000000000000000000000000000094c254

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZe5 : aZ1b.map classOf = aZcm :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def aZ7o : ∀ c : Fin 32,
    aZcm.countP (fun x => x == c) = aZ4u.getD c.val 0 :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem aZjl (c : Fin 32) :
    aZ1b.countP (fun s => classOf s == c) = aZ4u.getD c.val 0 :=
  (countP_labels _ _ aZe5 c).trans (aZ7o c)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem initial_append : aZ3o = aZ1d ++ aZ1e ++ aZ1f ++ aZ1g ++ aZ1h ++ aZ1i ++ aZ1j ++ aZ1k ++ aZ1l ++ aZ1m ++ aZ6 ++ aZ7 ++ aZ8 ++ aZ9 ++ aZa ++ aZb ++ aZc ++ aZd ++ aZe ++ aZf ++ aZg ++ aZh ++ aZi ++ aZj ++ aZk ++ aZl ++ aZm ++ aZn ++ aZo ++ aZp ++ aZq ++ aZr ++ aZs ++ aZt ++ aZu ++ aZv ++ aZw ++ aZx ++ aZy ++ aZz ++ aZ10 ++ aZ11 ++ aZ12 ++ aZ13 ++ aZ14 ++ aZ15 ++ aZ16 ++ aZ17 ++ aZ18 ++ aZ19 ++ aZ1a ++ aZ1b := rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def initial_total : ∀ c : Fin 32,
    (((((((((((((((((((((((((((((((((((((((((((((((((((aZ61.getD c.val 0) + aZ62.getD c.val 0) + aZ63.getD c.val 0) + aZ64.getD c.val 0) + aZ65.getD c.val 0) + aZ66.getD c.val 0) + aZ67.getD c.val 0) + aZ68.getD c.val 0) + aZ69.getD c.val 0) + aZ6a.getD c.val 0) + aZ3p.getD c.val 0) + aZ3q.getD c.val 0) + aZ3r.getD c.val 0) + aZ3s.getD c.val 0) + aZ3t.getD c.val 0) + aZ3u.getD c.val 0) + aZ3v.getD c.val 0) + aZ3w.getD c.val 0) + aZ3x.getD c.val 0) + aZ3y.getD c.val 0) + aZ3z.getD c.val 0) + aZ40.getD c.val 0) + aZ41.getD c.val 0) + aZ42.getD c.val 0) + aZ43.getD c.val 0) + aZ44.getD c.val 0) + aZ45.getD c.val 0) + aZ46.getD c.val 0) + aZ47.getD c.val 0) + aZ48.getD c.val 0) + aZ49.getD c.val 0) + aZ4a.getD c.val 0) + aZ4b.getD c.val 0) + aZ4c.getD c.val 0) + aZ4d.getD c.val 0) + aZ4e.getD c.val 0) + aZ4f.getD c.val 0) + aZ4g.getD c.val 0) + aZ4h.getD c.val 0) + aZ4i.getD c.val 0) + aZ4j.getD c.val 0) + aZ4k.getD c.val 0) + aZ4l.getD c.val 0) + aZ4m.getD c.val 0) + aZ4n.getD c.val 0) + aZ4o.getD c.val 0) + aZ4p.getD c.val 0) + aZ4q.getD c.val 0) + aZ4r.getD c.val 0) + aZ4s.getD c.val 0) + aZ4t.getD c.val 0) + aZ4u.getD c.val 0 = classMultiplicity c := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def initial_count (c : Fin 32) :
    aZ3o.countP (fun s => classOf s == c) = classMultiplicity c := by
  exact (congrArg (fun xs : List ℕ => xs.countP (fun s => classOf s == c))
    initial_append).trans
      ((countP_append_cert c (countP_append_cert c (countP_append_cert c (countP_append_cert c (countP_append_cert c (countP_append_cert c (countP_append_cert c (countP_append_cert c (countP_append_cert c (countP_append_cert c (countP_append_cert c (countP_append_cert c (countP_append_cert c (countP_append_cert c (countP_append_cert c (countP_append_cert c (countP_append_cert c (countP_append_cert c (countP_append_cert c (countP_append_cert c (countP_append_cert c (countP_append_cert c (countP_append_cert c (countP_append_cert c (countP_append_cert c (countP_append_cert c (countP_append_cert c (countP_append_cert c (countP_append_cert c (countP_append_cert c (countP_append_cert c (countP_append_cert c (countP_append_cert c (countP_append_cert c (countP_append_cert c (countP_append_cert c (countP_append_cert c (countP_append_cert c (countP_append_cert c (countP_append_cert c (countP_append_cert c (countP_append_cert c (countP_append_cert c (countP_append_cert c (countP_append_cert c (countP_append_cert c (countP_append_cert c (countP_append_cert c (countP_append_cert c (countP_append_cert c (countP_append_cert c (aZjm c) (aZjn c)) (aZjo c)) (aZjp c)) (aZjq c)) (aZjr c)) (aZjs c)) (aZjt c)) (aZju c)) (aZjv c)) (aZig c)) (aZih c)) (aZii c)) (aZij c)) (aZik c)) (aZil c)) (aZim c)) (aZin c)) (aZio c)) (aZip c)) (aZiq c)) (aZir c)) (aZis c)) (aZit c)) (aZiu c)) (aZiv c)) (aZiw c)) (aZix c)) (aZiy c)) (aZiz c)) (aZj0 c)) (aZj1 c)) (aZj2 c)) (aZj3 c)) (aZj4 c)) (aZj5 c)) (aZj6 c)) (aZj7 c)) (aZj8 c)) (aZj9 c)) (aZja c)) (aZjb c)) (aZjc c)) (aZjd c)) (aZje c)) (aZjf c)) (aZjg c)) (aZjh c)) (aZji c)) (aZjj c)) (aZjk c)) (aZjl c)).trans (initial_total c))

end AZ1n

namespace AZ1p

open AZ1c AZ5 AZ2


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem start_count_encoded (S : Finset ℕ) (classOf : ℕ → Fin 32)
    (hS : ∀ t : Triple, code t ∈ S ↔ hGood t)
    (hbound : ∀ x ∈ S, x < 27 ^ 7) (c : Fin 32) :
    ((Finset.univ : Finset Triple).filter
      (fun t => hGood t ∧ classOf (code t) = c)).card =
      (S.filter (fun x => classOf x = c)).card := by
  classical
  apply Finset.card_bij (fun t _ => code t)
  · intro t ht
    have hp : hGood t ∧ classOf (code t) = c := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using ht
    exact Finset.mem_filter.mpr ⟨(hS t).mpr hp.1, hp.2⟩
  · intro t _ u _ h
    exact code_injective h
  · intro x hx
    obtain ⟨hx, hc⟩ := Finset.mem_filter.mp hx
    obtain ⟨t, ht⟩ := code_surjective x (hbound x hx)
    have hp : hGood t ∧ classOf (code t) = c := by
      constructor
      · apply (hS t).mp
        rwa [ht]
      · rwa [ht]
    refine ⟨t, ?_, ht⟩
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem row_count_encoded (E : Finset ℕ) (classOf : ℕ → Fin 32)
    (hE : ∀ t : Triple, ∀ d : Row,
      pairCode t d ∈ E ↔ hGood t ∧ nextOK t d)
    (hbound : ∀ x ∈ E, x < 81 ^ 7)
    (t : Triple) (ht : hGood t) (c : Fin 32) :
    ((Finset.univ : Finset Row).filter (fun d =>
      nextOK t d ∧ classOf (code (TripleWindow.shift t d)) = c)).card =
      (E.filter (fun x => top 7 x = code t ∧ classOf (bottom 7 x) = c)).card := by
  classical
  apply Finset.card_bij (fun d _ => pairCode t d)
  · intro d hd
    obtain ⟨_, hd⟩ := Finset.mem_filter.mp hd
    apply Finset.mem_filter.mpr
    refine ⟨(hE t d).mpr ⟨ht, hd.1⟩, top_pairCode t d, ?_⟩
    simpa only [bottom_pairCode] using hd.2
  · intro d _ e _ he
    exact congrArg Prod.snd (@pairCode_injective (t, d) (t, e) he)
  · intro x hx
    obtain ⟨hx, htop, hclass⟩ := Finset.mem_filter.mp hx
    obtain ⟨u, d, hud⟩ := pairCode_surjective x (hbound x hx)
    have hu : u = t := by
      apply code_injective
      calc
        code u = top 7 (pairCode u d) := (top_pairCode u d).symm
        _ = top 7 x := congrArg (top 7) hud
        _ = code t := htop
    subst u
    have hpair : pairCode t d ∈ E := by rwa [hud]
    refine ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hud⟩
    refine ⟨((hE t d).mp hpair).2, ?_⟩
    rwa [← bottom_pairCode, hud]

end AZ1p

/-! Source-grouped finite edge sets: reducing a global source filter to one bucket.
No disjointness or nodup hypotheses are needed for the finite-set equality.
-/
namespace AZ3n

variable {A B : Type*} [DecidableEq A] [DecidableEq B]

 theorem grouped_filter_eq (E : List B) (S : List A) (next : A → List B)
    (source : B → A) (hE : E = S.flatMap next)
    (hsrc : ∀ t ∈ S, ∀ x ∈ next t, source x = t)
    (s : A) (hs : s ∈ S) (P : B → Prop) [DecidablePred P] :
    E.toFinset.filter (fun x => source x = s ∧ P x) =
      (next s).toFinset.filter P := by
  ext x
  simp only [Finset.mem_filter, List.mem_toFinset]
  constructor
  · rintro ⟨hx, hxsrc, hxP⟩
    rw [hE] at hx
    obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.mp hx
    have hts : t = s := (hsrc t ht x hxt).symm.trans hxsrc
    subst t
    exact ⟨hxt, hxP⟩
  · rintro ⟨hxs, hxP⟩
    refine ⟨?_, hsrc s hs x hxs, hxP⟩
    rw [hE]
    exact List.mem_flatMap.mpr ⟨s, hs, hxs⟩

 theorem grouped_filter_card (E : List B) (S : List A) (next : A → List B)
    (source : B → A) (hE : E = S.flatMap next)
    (hsrc : ∀ t ∈ S, ∀ x ∈ next t, source x = t)
    (s : A) (hs : s ∈ S) (P : B → Prop) [DecidablePred P] :
    (E.toFinset.filter (fun x => source x = s ∧ P x)).card =
      ((next s).toFinset.filter P).card := by
  rw [grouped_filter_eq E S next source hE hsrc s hs P]

 theorem grouped_filter_eq_of_default (E : List B) (S : List A) (next : A → List B)
    (source : B → A) (hE : E = S.flatMap next)
    (hsrc : ∀ t ∈ S, ∀ x ∈ next t, source x = t)
    (hdefault : ∀ s, s ∉ S → next s = [])
    (s : A) (P : B → Prop) [DecidablePred P] :
    E.toFinset.filter (fun x => source x = s ∧ P x) =
      (next s).toFinset.filter P := by
  by_cases hs : s ∈ S
  · exact grouped_filter_eq E S next source hE hsrc s hs P
  · ext x
    simp only [Finset.mem_filter, List.mem_toFinset]
    constructor
    · rintro ⟨hx, hxsrc, hxP⟩
      rw [hE] at hx
      obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.mp hx
      have hts : t = s := (hsrc t ht x hxt).symm.trans hxsrc
      exact False.elim (hs (hts ▸ ht))
    · rintro ⟨hx, hxP⟩
      rw [hdefault s hs] at hx
      cases hx

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem grouped_filter_card_eq_length (E : List B) (S : List A)
    (next : A → List B) (source : B → A) (hE : E = S.flatMap next)
    (hsrc : ∀ t ∈ S, ∀ x ∈ next t, source x = t)
    (s : A) (hs : s ∈ S) (hN : (next s).Nodup)
    (P : B → Prop) [DecidablePred P] :
    (E.toFinset.filter (fun x => source x = s ∧ P x)).card =
      ((next s).filter (fun x => decide (P x))).length := by
  rw [grouped_filter_eq E S next source hE hsrc s hs P]
  rw [List.filter_toFinset]
  exact List.toFinset_card_of_nodup (hN.filter _)


end AZ3n

namespace AZ6h

open AZ1c AZ5 AZ2 AZ4


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem card_filter_class (l : List ℕ) (hn : l.Nodup)
    (classOf : ℕ → Fin 32) (c : Fin 32) :
    (l.toFinset.filter (fun x => classOf x = c)).card =
      l.countP (fun x => classOf x == c) := by
  classical
  have he : (fun x : ℕ => decide (classOf x = c)) = (fun x => classOf x == c) := by
    funext x
    by_cases h : classOf x = c <;> simp [h]
  rw [← he]
  exact hn.card_eq_countP

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem count_of_lists
    (S E sources : List ℕ) (nextQuads : ℕ → List ℕ) (classOf : ℕ → Fin 32)
    (hS : ∀ x : ℕ, x ∈ S ↔ AZ3.ValidCode 4 x)
    (hSbound : ∀ x ∈ S, x < 27 ^ 7) (hSnodup : S.Nodup)
    (hE : ∀ x : ℕ, x ∈ E ↔ ValidFourCode 4 x)
    (hEbound : ∀ x ∈ E, x < 81 ^ 7)
    (hgroup : E = sources.flatMap nextQuads)
    (hsource : ∀ s ∈ sources, ∀ x ∈ nextQuads s, top 7 x = s)
    (hdefault : ∀ s, s ∉ sources → nextQuads s = [])
    (hNextNodup : ∀ s, (nextQuads s).Nodup)
    (hNextCount : ∀ s : ℕ, ∀ c : Fin 32,
      (nextQuads s).countP (fun q => classOf (bottom 7 q) == c) = weight (classOf s) c)
    (hInitialCount : ∀ c : Fin 32,
      S.countP (fun s => classOf s == c) = classMultiplicity c)
    (n : ℕ) (hn : 1 ≤ n) :
    (OMA.S_oeis_a186564.a n : ℤ) = totalA n := by
  classical
  have hSsem : ∀ t : Triple, code t ∈ S.toFinset ↔ hGood t := by
    intro t
    rw [List.mem_toFinset, hS]
    exact (hGood_iff_valid t).symm
  have hEsem : ∀ t : Triple, ∀ d : Row,
      pairCode t d ∈ E.toFinset ↔ hGood t ∧ nextOK t d := by
    intro t d
    rw [List.mem_toFinset, hE, validFour_pairCode]
  apply AZe7.count_of_cert (fun t => classOf (code t)) ?_ ?_ n hn
  · intro t ht c
    rw [AZ1p.row_count_encoded E.toFinset classOf hEsem
      (fun x hx => hEbound x (List.mem_toFinset.mp hx)) t ht c]
    rw [AZ3n.grouped_filter_eq_of_default E sources nextQuads
      (top 7) hgroup hsource hdefault (code t) (fun x => classOf (bottom 7 x) = c)]
    rw [card_filter_class (nextQuads (code t)) (hNextNodup (code t))
      (fun q => classOf (bottom 7 q)) c]
    exact hNextCount (code t) c
  · intro c
    rw [AZ1p.start_count_encoded S.toFinset classOf hSsem
      (fun x hx => hSbound x (List.mem_toFinset.mp hx)) c]
    rw [card_filter_class S hSnodup classOf c]
    exact hInitialCount c

end AZ6h

namespace AZ6h

open AZ3 AZ1n AZ4

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem count (n : ℕ) (hn : 1 ≤ n) :
    (OMA.S_oeis_a186564.a n : ℤ) = totalA n := by
  apply count_of_lists aZ3o edgeCodes sourceCodes nextQuads classOf
    ?_ ?_ ?_ edgeCodes_mem edgeCodes_bound edgeCodes_eq_grouped
    ?_ nextQuads_default nextQuads_nodup row_count initial_count n hn
  · intro x
    rw [← aZ1q]
    exact enum_mem 4 x
  · intro x hx
    rw [← aZ1q] at hx
    exact enum_bound 4 x hx
  · simpa only [aZ1q] using enum_nodup 4
  · intro s _ q hq
    exact nextQuads_source s q hq

end AZ6h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_oeis_a186564.main :=
  AZe6.complete_of_count OMA.S_oeis_a186564.a AZ6h.count
