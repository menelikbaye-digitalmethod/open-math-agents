import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace LRCFullSound

open Finset

/- ### Section 1: Data Structures and Executable Checkers -/

inductive BMap where
  | z : BMap
  | l (v : ℕ) : BMap
  | n (lo hi : BMap) : BMap

def BMap.get (dflt : ℕ) : BMap → ℕ → ℕ
  | .z, _ => dflt
  | .l v, _ => v
  | .n lo hi, k => if Nat.beq (k % 2) 0 then lo.get dflt (k / 2) else hi.get dflt (k / 2)

def badMaskPAux (p s : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | a + 1, acc =>
    let r := (s * (a + 1)) % p
    let acc' := if Nat.ble p (7 * r) && Nat.ble (7 * r) (6 * p) then acc else acc ||| (1 <<< a)
    badMaskPAux p s a acc'

def checkBMapRange (p m : ℕ) (bm : BMap) : ℕ → ℕ → Bool
  | 0, s =>
    if Nat.ble 1 s && Nat.ble s m then
      Nat.beq (bm.get 0 s) (badMaskPAux p s m 0)
    else true
  | d + 1, s =>
    checkBMapRange p m bm d s && checkBMapRange p m bm d (s + (1 <<< d))

def fused1 (getB : ℕ → ℕ) (okS : ℕ → Bool) (chosenMask : ℕ) : List ℕ → ℕ → Bool × ℕ
  | [], c1 => (true, c1)
  | s :: ss, c1 =>
    let b := getB s
    if okS s && Nat.beq (b &&& chosenMask) 0 then
      fused1 getB okS chosenMask ss (c1 ||| b)
    else (false, 0)

def fused2 (getB : ℕ → ℕ) (okS : ℕ → Bool) (chosenMask : ℕ) : List ℕ → ℕ → ℕ → Bool × ℕ
  | [], _, c2 => (true, c2)
  | s :: ss, c1, c2 =>
    let b := getB s
    if okS s && Nat.beq (b &&& chosenMask) 0 then
      fused2 getB okS chosenMask ss (c1 ||| b) (c2 ||| (c1 &&& b))
    else (false, 0)

def fused3 (getB : ℕ → ℕ) (okS : ℕ → Bool) (chosenMask : ℕ) : List ℕ → ℕ → ℕ → ℕ → Bool × ℕ
  | [], _, _, c3 => (true, c3)
  | s :: ss, c1, c2, c3 =>
    let b := getB s
    if okS s && Nat.beq (b &&& chosenMask) 0 then
      fused3 getB okS chosenMask ss (c1 ||| b) (c2 ||| (c1 &&& b)) (c3 ||| (c2 &&& b))
    else (false, 0)

def fused4 (getB : ℕ → ℕ) (okS : ℕ → Bool) (chosenMask : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ → Bool × ℕ
  | [], _, _, _, c4 => (true, c4)
  | s :: ss, c1, c2, c3, c4 =>
    let b := getB s
    if okS s && Nat.beq (b &&& chosenMask) 0 then
      fused4 getB okS chosenMask ss (c1 ||| b) (c2 ||| (c1 &&& b)) (c3 ||| (c2 &&& b)) (c4 ||| (c3 &&& b))
    else (false, 0)

def fusedAll (getB : ℕ → ℕ) (okS : ℕ → Bool) (chosenMask : ℕ) : List ℕ → ℕ → Bool × ℕ
  | [], acc => (true, acc)
  | s :: ss, acc =>
    let b := getB s
    if okS s && Nat.beq (b &&& chosenMask) 0 then
      fusedAll getB okS chosenMask ss (acc &&& b)
    else (false, 0)

def fusedHeavy (getB : ℕ → ℕ) (okS : ℕ → Bool) (chosenMask d : ℕ) (S : List ℕ) (allowed : ℕ) : Bool × ℕ :=
  match d with
  | 0 => let r := fused1 getB okS chosenMask S 0; (r.1, r.2 &&& allowed)
  | 1 => let r := fused2 getB okS chosenMask S 0 0; (r.1, r.2 &&& allowed)
  | 2 => let r := fused3 getB okS chosenMask S 0 0 0; (r.1, r.2 &&& allowed)
  | 3 => let r := fused4 getB okS chosenMask S 0 0 0 0; (r.1, r.2 &&& allowed)
  | _ => (false, 0)

def clearBit (x pos : ℕ) : ℕ := x ^^^ (x &&& (1 <<< pos))
def clearRunner7 (allowed idx : ℕ) : ℕ := allowed ^^^ (allowed &&& (127 <<< (idx * 7)))

def foldP (p x : ℕ) : ℕ :=
  let r := x % p
  if Nat.ble r (p / 2) then r else p - r

def insSort (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if Nat.ble x y then x :: y :: ys else y :: insSort x ys

def sortList : List ℕ → List ℕ
  | [] => []
  | x :: xs => insSort x (sortList xs)

def listEqNat : List ℕ → List ℕ → Bool
  | [], [] => true
  | x :: xs, y :: ys => Nat.beq x y && listEqNat xs ys
  | _, _ => false

def listGetD : List (List ℕ) → ℕ → List ℕ
  | [], _ => []
  | x :: _, 0 => x
  | _ :: xs, n + 1 => listGetD xs n

def listLen : List ℕ → ℕ
  | [] => 0
  | _ :: xs => listLen xs + 1

inductive ModPCert where
  | d (deg : ℕ) (S : List ℕ) : ModPCert
  | b (deg : ℕ) (S : List ℕ) (kids : ModPCert) : ModPCert
  | x (S : List ℕ) (leaves : List (ℕ × ℕ × ℕ)) : ModPCert
  | k (a : ℕ) (ch : ModPCert) (rest : ModPCert) : ModPCert
  | e : ModPCert

def ModPCert.isKids : ModPCert → Bool
  | .k _ _ _ => true
  | .e => true
  | _ => false

def checkBadLeaves (p m : ℕ) (orbits : List (List ℕ)) (chosen : List ℕ) :
    List (ℕ × ℕ × ℕ) → ℕ → ℕ → Bool
  | [], rem, cov => Nat.beq (rem &&& cov) rem
  | (a, u, oi) :: rest, rem, cov =>
    let ok1 := Nat.ble 1 a && Nat.ble a m && Nat.ble 1 u && Nat.blt u p && Nat.blt oi orbits.length
    let mapped := sortList ((a :: chosen).map (fun c => foldP p (u * c)))
    let ok2 := listEqNat mapped (listGetD orbits oi)
    ok1 && ok2 && checkBadLeaves p m orbits chosen rest rem (cov ||| (1 <<< (a - 1)))

def checkModP (p m : ℕ) (getB : ℕ → ℕ) (orbits : List (List ℕ))
    (k_rem chosenMask allowed : ℕ) (chosen : List ℕ) (H cov : ℕ) : ModPCert → Bool
  | .d deg S =>
    if Nat.ble deg 3 && Nat.blt (k_rem * deg) (listLen S) then
      let r := fusedHeavy getB (fun s => Nat.ble 1 s && Nat.ble s m) chosenMask deg S allowed
      r.1 && Nat.beq r.2 0
    else false
  | .b deg S kids =>
    if kids.isKids && Nat.ble deg 3 && Nat.ble 1 k_rem && Nat.blt (k_rem * deg) (listLen S) then
      let r := fusedHeavy getB (fun s => Nat.ble 1 s && Nat.ble s m) chosenMask deg S allowed
      r.1 && checkModP p m getB orbits (k_rem - 1) chosenMask allowed chosen r.2 0 kids
    else false
  | .x S leaves =>
    if Nat.beq k_rem 1 then
      let r := fusedAll getB (fun s => Nat.ble 1 s && Nat.ble s m) chosenMask S allowed
      r.1 && checkBadLeaves p m orbits chosen leaves r.2 0
    else false
  | .k a ch rest =>
    (!ch.isKids) && rest.isKids && Nat.ble 1 a && Nat.ble a m &&
    checkModP p m getB orbits k_rem (chosenMask ||| (1 <<< (a - 1))) allowed (a :: chosen) 0 0 ch &&
    checkModP p m getB orbits k_rem chosenMask (clearBit allowed (a - 1)) chosen H (cov ||| (1 <<< (a - 1))) rest
  | .e => Nat.beq (H &&& cov) H

def good7Bool (p s x : ℕ) : Bool :=
  let r := (s * x) % (7 * p)
  Nat.ble p r && Nat.ble r (6 * p)

def crtVal (p inv7 invp a b : ℕ) : ℕ :=
  (a * 7 * inv7 + b * p * invp) % (7 * p)

private lemma ble_eq_false {a b : ℕ} (h : ¬ a ≤ b) : Nat.ble a b = false := by
  cases hc : Nat.ble a b
  · rfl
  · exact absurd (Nat.ble_eq.mp hc) h

private lemma blt_eq_false {a b : ℕ} (h : ¬ a < b) : Nat.blt a b = false := by
  cases hc : Nat.blt a b
  · rfl
  · exact absurd (Nat.blt_eq.mp hc) h

private lemma beq_eq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hc : Nat.beq a b
  · rfl
  · exact absurd (Nat.beq_eq.mp hc) h

private lemma listLen_eq (l : List ℕ) : listLen l = l.length := by
  induction l with
  | nil => rfl
  | cons _ xs ih => simp [listLen, ih]

private lemma listEqNat_eq {l1 l2 : List ℕ} (h : listEqNat l1 l2 = true) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil => cases l2 with | nil => rfl | cons _ _ => simp [listEqNat] at h
  | cons x xs ih =>
    cases l2 with
    | nil => simp [listEqNat] at h
    | cons y ys =>
      simp only [listEqNat, Bool.and_eq_true, Nat.beq_eq] at h
      rw [h.1, ih h.2]

private lemma listGetD_eq_getElem (l : List (List ℕ)) (i : ℕ) (hi : i < l.length) :
    listGetD l i = l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ n => exact ih n (Nat.lt_of_succ_lt_succ hi)

private lemma insSort_perm (x : ℕ) (l : List ℕ) : List.Perm (insSort x l) (x :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    simp only [insSort]
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

private lemma sortList_perm (l : List ℕ) : List.Perm (sortList l) l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (insSort_perm x (sortList xs)).trans (List.Perm.cons x ih)

private lemma testBit_one_shl (pos i : ℕ) : (1 <<< pos).testBit i = Nat.beq i pos := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  by_cases h : pos = i
  · subst h; simp
  · rw [beq_eq_false (Ne.symm h)]; simp [h]

private lemma testBit_clearBit (x pos i : ℕ) :
    (clearBit x pos).testBit i = (x.testBit i && !Nat.beq i pos) := by
  simp only [clearBit, Nat.testBit_xor, Nat.testBit_and, testBit_one_shl]
  cases x.testBit i <;> cases Nat.beq i pos <;> rfl

private lemma testBit_127_shl (idx i : ℕ) :
    (127 <<< (idx * 7)).testBit i = (Nat.ble (idx * 7) i && Nat.blt i (idx * 7 + 7)) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h1 : idx * 7 ≤ i
  · have hb1 : Nat.ble (idx * 7) i = true := Nat.ble_eq.mpr h1
    simp only [h1, decide_true, Bool.true_and, hb1]
    have h127 : ∀ k : ℕ, (127 : ℕ).testBit k = Nat.blt k 7 := by
      intro k
      rcases lt_or_ge k 7 with hk | hk
      · interval_cases k <;> rfl
      · have hlt : (127 : ℕ) < 2 ^ k := by
          have : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
          omega
        rw [Nat.testBit_eq_false_of_lt hlt, blt_eq_false (by omega)]
    rw [h127]
    by_cases h2 : i < idx * 7 + 7
    · rw [Nat.blt_eq.mpr (by omega), Nat.blt_eq.mpr h2]
    · rw [blt_eq_false (by omega), blt_eq_false h2]
  · rw [ble_eq_false h1]; simp [h1]

private lemma testBit_126_shl (idx i : ℕ) :
    (126 <<< (idx * 7)).testBit i = (Nat.ble (idx * 7 + 1) i && Nat.blt i (idx * 7 + 7)) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h1 : idx * 7 ≤ i
  · simp only [h1, decide_true, Bool.true_and]
    have h126 : ∀ k : ℕ, (126 : ℕ).testBit k = (Nat.ble 1 k && Nat.blt k 7) := by
      intro k
      rcases lt_or_ge k 7 with hk | hk
      · interval_cases k <;> rfl
      · have hlt : (126 : ℕ) < 2 ^ k := by
          have : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
          omega
        rw [Nat.testBit_eq_false_of_lt hlt, blt_eq_false (by omega)]; simp
    rw [h126]
    by_cases h2 : idx * 7 + 1 ≤ i ∧ i < idx * 7 + 7
    · rw [Nat.ble_eq.mpr (by omega), Nat.blt_eq.mpr (by omega), Nat.ble_eq.mpr h2.1, Nat.blt_eq.mpr h2.2]
    · by_cases ha : idx * 7 + 1 ≤ i
      · rw [blt_eq_false (by omega), blt_eq_false (by omega)]; simp
      · rw [ble_eq_false (by omega), ble_eq_false ha]; simp
  · rw [ble_eq_false (by omega)]; simp [h1]

private lemma testBit_clearRunner7 (allowed idx i : ℕ) :
    (clearRunner7 allowed idx).testBit i =
      (allowed.testBit i && !(Nat.ble (idx * 7) i && Nat.blt i (idx * 7 + 7))) := by
  simp only [clearRunner7, Nat.testBit_xor, Nat.testBit_and, testBit_127_shl]
  cases allowed.testBit i <;> cases (Nat.ble (idx * 7) i && Nat.blt i (idx * 7 + 7)) <;> rfl

def badCount (getB : ℕ → ℕ) (S : List ℕ) (i : ℕ) : ℕ :=
  (S.filter (fun s => (getB s).testBit i)).length

private lemma badCount_cons (getB : ℕ → ℕ) (s : ℕ) (ss : List ℕ) (i : ℕ) :
    badCount getB (s :: ss) i = (if (getB s).testBit i then 1 else 0) + badCount getB ss i := by
  simp only [badCount, List.filter_cons]
  split_ifs <;> simp [Nat.add_comm]

private lemma step2_bool (b c1 c2 : Bool) (n : ℕ) (hm : c2 = true → c1 = true) :
    ((c2 || (c1 && b)) || ((c1 || b) && Nat.ble 1 n) || Nat.ble 2 n) =
    (c2 || (c1 && Nat.ble 1 ((if b then 1 else 0) + n)) || Nat.ble 2 ((if b then 1 else 0) + n)) := by
  cases b <;> cases c1 <;> cases c2
  all_goals try (exfalso; exact Bool.false_ne_true (hm rfl))
  all_goals rcases n with _ | _ | n <;> rfl

private lemma step3_bool (b c1 c2 c3 : Bool) (n : ℕ)
    (hm2 : c2 = true → c1 = true) (hm3 : c3 = true → c2 = true) :
    ((c3 || (c2 && b)) || ((c2 || (c1 && b)) && Nat.ble 1 n) ||
     ((c1 || b) && Nat.ble 2 n) || Nat.ble 3 n) =
    (c3 || (c2 && Nat.ble 1 ((if b then 1 else 0) + n)) ||
     (c1 && Nat.ble 2 ((if b then 1 else 0) + n)) || Nat.ble 3 ((if b then 1 else 0) + n)) := by
  cases b <;> cases c1 <;> cases c2 <;> cases c3
  all_goals try (exfalso; exact Bool.false_ne_true (hm2 rfl))
  all_goals try (exfalso; exact Bool.false_ne_true (hm3 rfl))
  all_goals rcases n with _ | _ | _ | n <;> rfl

private lemma step4_bool (b c1 c2 c3 c4 : Bool) (n : ℕ)
    (hm2 : c2 = true → c1 = true) (hm3 : c3 = true → c2 = true) (hm4 : c4 = true → c3 = true) :
    ((c4 || (c3 && b)) || ((c3 || (c2 && b)) && Nat.ble 1 n) ||
     ((c2 || (c1 && b)) && Nat.ble 2 n) || ((c1 || b) && Nat.ble 3 n) || Nat.ble 4 n) =
    (c4 || (c3 && Nat.ble 1 ((if b then 1 else 0) + n)) ||
     (c2 && Nat.ble 2 ((if b then 1 else 0) + n)) ||
     (c1 && Nat.ble 3 ((if b then 1 else 0) + n)) || Nat.ble 4 ((if b then 1 else 0) + n)) := by
  cases b <;> cases c1 <;> cases c2 <;> cases c3 <;> cases c4
  all_goals try (exfalso; exact Bool.false_ne_true (hm2 rfl))
  all_goals try (exfalso; exact Bool.false_ne_true (hm3 rfl))
  all_goals try (exfalso; exact Bool.false_ne_true (hm4 rfl))
  all_goals rcases n with _ | _ | _ | _ | n <;> rfl

private lemma fused1_spec (getB : ℕ → ℕ) (okS : ℕ → Bool) (chosenMask : ℕ) (S : List ℕ) (c1 : ℕ)
    (hok : (fused1 getB okS chosenMask S c1).1 = true) :
    (∀ s ∈ S, okS s = true ∧ (getB s &&& chosenMask) = 0) ∧
    ∀ i, (fused1 getB okS chosenMask S c1).2.testBit i =
      (c1.testBit i || Nat.ble 1 (badCount getB S i)) := by
  induction S generalizing c1 with
  | nil =>
    refine ⟨fun _ h => absurd h (List.not_mem_nil), fun i => ?_⟩
    show c1.testBit i = (c1.testBit i || false)
    simp
  | cons s ss ih =>
    simp only [fused1] at hok ⊢
    split_ifs at hok ⊢ with h
    · simp only [Bool.and_eq_true, Nat.beq_eq] at h
      obtain ⟨hss, hbit⟩ := ih (c1 ||| getB s) hok
      refine ⟨fun x hx => ?_, fun i => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hmem
        · exact h
        · exact hss x hmem
      · rw [hbit i, Nat.testBit_or, badCount_cons]
        cases (getB s).testBit i <;> cases c1.testBit i <;> rcases badCount getB ss i with _ | n <;> rfl

private lemma fused2_spec (getB : ℕ → ℕ) (okS : ℕ → Bool) (chosenMask : ℕ) (S : List ℕ) (c1 c2 : ℕ)
    (hok : (fused2 getB okS chosenMask S c1 c2).1 = true) :
    (∀ s ∈ S, okS s = true ∧ (getB s &&& chosenMask) = 0) ∧
    ∀ i, (c2.testBit i = true → c1.testBit i = true) →
      (fused2 getB okS chosenMask S c1 c2).2.testBit i =
        (c2.testBit i || (c1.testBit i && Nat.ble 1 (badCount getB S i)) ||
         Nat.ble 2 (badCount getB S i)) := by
  induction S generalizing c1 c2 with
  | nil =>
    refine ⟨fun _ h => absurd h (List.not_mem_nil), fun i _ => ?_⟩
    show c2.testBit i = (c2.testBit i || (c1.testBit i && false) || false)
    simp
  | cons s ss ih =>
    simp only [fused2] at hok ⊢
    split_ifs at hok ⊢ with h
    · simp only [Bool.and_eq_true, Nat.beq_eq] at h
      obtain ⟨hss, hbit⟩ := ih (c1 ||| getB s) (c2 ||| (c1 &&& getB s)) hok
      refine ⟨fun x hx => ?_, fun i hmon => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hmem
        · exact h
        · exact hss x hmem
      · have hmon' : (c2 ||| (c1 &&& getB s)).testBit i = true → (c1 ||| getB s).testBit i = true := by
          simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true]
          rintro (h2 | ⟨h1, _⟩) <;> exact Or.inl (by first | exact hmon h2 | exact h1)
        rw [hbit i hmon', Nat.testBit_or, Nat.testBit_or, Nat.testBit_and, badCount_cons]
        exact step2_bool ((getB s).testBit i) (c1.testBit i) (c2.testBit i) (badCount getB ss i) hmon

private lemma fused3_spec (getB : ℕ → ℕ) (okS : ℕ → Bool) (chosenMask : ℕ) (S : List ℕ) (c1 c2 c3 : ℕ)
    (hok : (fused3 getB okS chosenMask S c1 c2 c3).1 = true) :
    (∀ s ∈ S, okS s = true ∧ (getB s &&& chosenMask) = 0) ∧
    ∀ i, (c2.testBit i = true → c1.testBit i = true) →
      (c3.testBit i = true → c2.testBit i = true) →
      (fused3 getB okS chosenMask S c1 c2 c3).2.testBit i =
        (c3.testBit i || (c2.testBit i && Nat.ble 1 (badCount getB S i)) ||
         (c1.testBit i && Nat.ble 2 (badCount getB S i)) || Nat.ble 3 (badCount getB S i)) := by
  induction S generalizing c1 c2 c3 with
  | nil =>
    refine ⟨fun _ h => absurd h (List.not_mem_nil), fun i _ _ => ?_⟩
    show c3.testBit i = (c3.testBit i || (c2.testBit i && false) || (c1.testBit i && false) || false)
    simp
  | cons s ss ih =>
    simp only [fused3] at hok ⊢
    split_ifs at hok ⊢ with h
    · simp only [Bool.and_eq_true, Nat.beq_eq] at h
      obtain ⟨hss, hbit⟩ := ih _ _ _ hok
      refine ⟨fun x hx => ?_, fun i hm2 hm3 => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hmem
        · exact h
        · exact hss x hmem
      · have hm2' : (c2 ||| (c1 &&& getB s)).testBit i = true → (c1 ||| getB s).testBit i = true := by
          simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true]
          rintro (h2 | ⟨h1, _⟩) <;> exact Or.inl (by first | exact hm2 h2 | exact h1)
        have hm3' : (c3 ||| (c2 &&& getB s)).testBit i = true → (c2 ||| (c1 &&& getB s)).testBit i = true := by
          simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true]
          rintro (h3 | ⟨h2, hb⟩)
          · exact Or.inl (hm3 h3)
          · exact Or.inr ⟨hm2 h2, hb⟩
        rw [hbit i hm2' hm3', Nat.testBit_or, Nat.testBit_or, Nat.testBit_or,
            Nat.testBit_and, Nat.testBit_and, badCount_cons]
        exact step3_bool ((getB s).testBit i) (c1.testBit i) (c2.testBit i) (c3.testBit i) (badCount getB ss i) hm2 hm3

private lemma fused4_spec (getB : ℕ → ℕ) (okS : ℕ → Bool) (chosenMask : ℕ) (S : List ℕ) (c1 c2 c3 c4 : ℕ)
    (hok : (fused4 getB okS chosenMask S c1 c2 c3 c4).1 = true) :
    (∀ s ∈ S, okS s = true ∧ (getB s &&& chosenMask) = 0) ∧
    ∀ i, (c2.testBit i = true → c1.testBit i = true) →
      (c3.testBit i = true → c2.testBit i = true) →
      (c4.testBit i = true → c3.testBit i = true) →
      (fused4 getB okS chosenMask S c1 c2 c3 c4).2.testBit i =
        (c4.testBit i || (c3.testBit i && Nat.ble 1 (badCount getB S i)) ||
         (c2.testBit i && Nat.ble 2 (badCount getB S i)) || (c1.testBit i && Nat.ble 3 (badCount getB S i)) ||
         Nat.ble 4 (badCount getB S i)) := by
  induction S generalizing c1 c2 c3 c4 with
  | nil =>
    refine ⟨fun _ h => absurd h (List.not_mem_nil), fun i _ _ _ => ?_⟩
    show c4.testBit i = (c4.testBit i || (c3.testBit i && false) || (c2.testBit i && false) || (c1.testBit i && false) || false)
    simp
  | cons s ss ih =>
    simp only [fused4] at hok ⊢
    split_ifs at hok ⊢ with h
    · simp only [Bool.and_eq_true, Nat.beq_eq] at h
      obtain ⟨hss, hbit⟩ := ih _ _ _ _ hok
      refine ⟨fun x hx => ?_, fun i hm2 hm3 hm4 => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hmem
        · exact h
        · exact hss x hmem
      · have hm2' : (c2 ||| (c1 &&& getB s)).testBit i = true → (c1 ||| getB s).testBit i = true := by
          simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true]
          rintro (h2 | ⟨h1, _⟩) <;> exact Or.inl (by first | exact hm2 h2 | exact h1)
        have hm3' : (c3 ||| (c2 &&& getB s)).testBit i = true → (c2 ||| (c1 &&& getB s)).testBit i = true := by
          simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true]
          rintro (h3 | ⟨h2, hb⟩)
          · exact Or.inl (hm3 h3)
          · exact Or.inr ⟨hm2 h2, hb⟩
        have hm4' : (c4 ||| (c3 &&& getB s)).testBit i = true → (c3 ||| (c2 &&& getB s)).testBit i = true := by
          simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true]
          rintro (h4 | ⟨h3, hb⟩)
          · exact Or.inl (hm4 h4)
          · exact Or.inr ⟨hm3 h3, hb⟩
        rw [hbit i hm2' hm3' hm4', Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or,
            Nat.testBit_and, Nat.testBit_and, Nat.testBit_and, badCount_cons]
        exact step4_bool ((getB s).testBit i) (c1.testBit i) (c2.testBit i) (c3.testBit i) (c4.testBit i) (badCount getB ss i) hm2 hm3 hm4

private lemma fusedAll_spec (getB : ℕ → ℕ) (okS : ℕ → Bool) (chosenMask : ℕ) (S : List ℕ) (acc : ℕ)
    (hok : (fusedAll getB okS chosenMask S acc).1 = true) :
    (∀ s ∈ S, okS s = true ∧ (getB s &&& chosenMask) = 0) ∧
    ∀ i, (fusedAll getB okS chosenMask S acc).2.testBit i =
      (acc.testBit i && S.all (fun s => (getB s).testBit i)) := by
  induction S generalizing acc with
  | nil => simp [fusedAll]
  | cons s ss ih =>
    simp only [fusedAll] at hok ⊢
    split_ifs at hok ⊢ with h
    · simp only [Bool.and_eq_true, Nat.beq_eq] at h
      obtain ⟨hss, hbit⟩ := ih (acc &&& getB s) hok
      refine ⟨fun x hx => ?_, fun i => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hmem
        · exact h
        · exact hss x hmem
      · rw [hbit i, Nat.testBit_and, List.all_cons, Bool.and_assoc]

private lemma fusedHeavy_spec (getB : ℕ → ℕ) (okS : ℕ → Bool) (chosenMask d : ℕ) (S : List ℕ) (allowed : ℕ)
    (hok : (fusedHeavy getB okS chosenMask d S allowed).1 = true) :
    (∀ s ∈ S, okS s = true ∧ (getB s &&& chosenMask) = 0) ∧
    ∀ i, allowed.testBit i = true → (fusedHeavy getB okS chosenMask d S allowed).2.testBit i = false →
      badCount getB S i ≤ d := by
  match d with
  | 0 =>
    simp only [fusedHeavy] at hok ⊢
    obtain ⟨hS, hbit⟩ := fused1_spec getB okS chosenMask S 0 hok
    refine ⟨hS, fun i hall hf => ?_⟩
    rw [Nat.testBit_and, hall, Bool.and_true, hbit i, Nat.zero_testBit, Bool.false_or] at hf
    have hnot : ¬ (1 ≤ badCount getB S i) := by intro hle; rw [Nat.ble_eq.mpr hle] at hf; exact Bool.noConfusion hf
    omega
  | 1 =>
    simp only [fusedHeavy] at hok ⊢
    obtain ⟨hS, hbit⟩ := fused2_spec getB okS chosenMask S 0 0 hok
    refine ⟨hS, fun i hall hf => ?_⟩
    rw [Nat.testBit_and, hall, Bool.and_true, hbit i (by simp), Nat.zero_testBit, Bool.false_and, Bool.false_or, Bool.false_or] at hf
    have hnot : ¬ (2 ≤ badCount getB S i) := by intro hle; rw [Nat.ble_eq.mpr hle] at hf; exact Bool.noConfusion hf
    omega
  | 2 =>
    simp only [fusedHeavy] at hok ⊢
    obtain ⟨hS, hbit⟩ := fused3_spec getB okS chosenMask S 0 0 0 hok
    refine ⟨hS, fun i hall hf => ?_⟩
    rw [Nat.testBit_and, hall, Bool.and_true, hbit i (by simp) (by simp), Nat.zero_testBit] at hf
    simp only [Bool.false_and, Bool.false_or] at hf
    have hnot : ¬ (3 ≤ badCount getB S i) := by intro hle; rw [Nat.ble_eq.mpr hle] at hf; exact Bool.noConfusion hf
    omega
  | 3 =>
    simp only [fusedHeavy] at hok ⊢
    obtain ⟨hS, hbit⟩ := fused4_spec getB okS chosenMask S 0 0 0 0 hok
    refine ⟨hS, fun i hall hf => ?_⟩
    rw [Nat.testBit_and, hall, Bool.and_true, hbit i (by simp) (by simp) (by simp), Nat.zero_testBit] at hf
    simp only [Bool.false_and, Bool.false_or] at hf
    have hnot : ¬ (4 ≤ badCount getB S i) := by intro hle; rw [Nat.ble_eq.mpr hle] at hf; exact Bool.noConfusion hf
    omega
  | _ + 4 => simp [fusedHeavy] at hok

private lemma exists_good_of_badCount_le {α : Type*} [DecidableEq α]
    (R : Finset α) (item : α → ℕ) (getB : ℕ → ℕ) (S : List ℕ) (d : ℕ)
    (hbound : ∀ r ∈ R, badCount getB S (item r) ≤ d)
    (hcard : R.card * d < S.length) :
    ∃ s ∈ S, ∀ r ∈ R, (getB s).testBit (item r) = false := by
  by_contra hno
  push Not at hno
  have h1 : ∀ s ∈ S, 1 ≤ (R.filter (fun r => (getB s).testBit (item r) = true)).card := by
    intro s hs
    obtain ⟨r, hr, htrue⟩ := hno s hs
    exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, by simpa using htrue⟩⟩
  have hsum_ge : S.length ≤ (S.map (fun s => (R.filter (fun r => (getB s).testBit (item r) = true)).card)).sum := by
    clear hbound hcard hno
    induction S with
    | nil => simp
    | cons s ss ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have hs1 := h1 s (List.mem_cons_self ..)
      have hss := ih (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
      omega
  have hswap : (S.map (fun s => (R.filter (fun r => (getB s).testBit (item r) = true)).card)).sum =
      ∑ r ∈ R, badCount getB S (item r) := by
    clear hbound hcard hno h1 hsum_ge
    induction S with
    | nil => simp [badCount]
    | cons s ss ih =>
      simp only [List.map_cons, List.sum_cons, badCount_cons, Finset.sum_add_distrib]
      rw [ih]
      congr 1
      rw [Finset.card_filter]
  have hsum_le : ∑ r ∈ R, badCount getB S (item r) ≤ R.card * d := by
    calc ∑ r ∈ R, badCount getB S (item r)
        ≤ ∑ _ ∈ R, d := Finset.sum_le_sum hbound
      _ = R.card * d := by rw [Finset.sum_const, smul_eq_mul]
  omega

private lemma testBit_false_of_land_eq_zero {a b i : ℕ} (h : a &&& b = 0) (hb : b.testBit i = true) :
    a.testBit i = false := by
  have hi := congr_arg (fun n => n.testBit i) h
  rw [Nat.testBit_and, hb, Bool.and_true, Nat.zero_testBit] at hi
  exact hi

private lemma testBit_false_of_land_eq_self {H cov i : ℕ} (h : H &&& cov = H) (hc : cov.testBit i = false) :
    H.testBit i = false := by
  have hi := congr_arg (fun n => n.testBit i) h
  rw [Nat.testBit_and, hc, Bool.and_false] at hi
  exact hi.symm

/- ### Section 3: Mod-p and 7p Certificate Soundness -/

private lemma badMaskPAux_mono (p s : ℕ) :
    ∀ k acc i, acc.testBit i = true → (badMaskPAux p s k acc).testBit i = true := by
  intro k
  induction k with
  | zero => intro acc i h; exact h
  | succ k ih =>
    intro acc i h
    simp only [badMaskPAux]
    apply ih
    split_ifs
    · exact h
    · rw [Nat.testBit_or, h]; rfl

private lemma badMaskPAux_spec (p s : ℕ) :
    ∀ k acc a, 1 ≤ a → a ≤ k →
      (badMaskPAux p s k acc).testBit (a - 1) = false →
      p ≤ 7 * ((s * a) % p) ∧ 7 * ((s * a) % p) ≤ 6 * p := by
  intro k
  induction k with
  | zero => intro _ a h1 h2; omega
  | succ k ih =>
    intro acc a h1 h2 hf
    simp only [badMaskPAux] at hf
    rcases eq_or_lt_of_le h2 with rfl | hlt
    · simp only [Nat.add_sub_cancel] at hf
      split_ifs at hf with hcond
      · simp only [Bool.and_eq_true, Nat.ble_eq] at hcond
        exact hcond
      · exfalso
        have htrue : (badMaskPAux p s k (acc ||| (1 <<< k))).testBit k = true := by
          apply badMaskPAux_mono
          rw [Nat.testBit_or, testBit_one_shl, Nat.beq_refl, Bool.or_true]
        rw [htrue] at hf
        exact Bool.noConfusion hf
    · exact ih _ a h1 (by omega) hf

private lemma checkBMapRange_spec (p m : ℕ) (bm : BMap) :
    ∀ d s0 s, checkBMapRange p m bm d s0 = true →
      s0 ≤ s → s < s0 + (1 <<< d) → 1 ≤ s → s ≤ m →
      bm.get 0 s = badMaskPAux p s m 0 := by
  intro d
  induction d with
  | zero =>
    intro s0 s h hlo hhi h1 hm
    have hs : s = s0 := by
      have : (1 <<< 0 : ℕ) = 1 := rfl
      omega
    subst hs
    simp only [checkBMapRange, Nat.ble_eq.mpr h1, Nat.ble_eq.mpr hm, Bool.and_self, ↓reduceIte,
      Nat.beq_eq] at h
    exact h
  | succ d ih =>
    intro s0 s h hlo hhi h1 hm
    simp only [checkBMapRange, Bool.and_eq_true] at h
    have hpow : (1 <<< (d + 1) : ℕ) = (1 <<< d) + (1 <<< d) := by
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul, pow_succ]; omega
    rcases lt_or_ge s (s0 + (1 <<< d)) with hlt | hge
    · exact ih s0 s h.1 hlo hlt h1 hm
    · exact ih (s0 + (1 <<< d)) s h.2 hge (by omega) h1 hm

private lemma checkBadLeaves_sound (p m : ℕ) (orbits : List (List ℕ)) (chosen : List ℕ)
    (leaves : List (ℕ × ℕ × ℕ)) :
    ∀ rem cov a, checkBadLeaves p m orbits chosen leaves rem cov = true →
      rem.testBit (a - 1) = true → cov.testBit (a - 1) = false → 1 ≤ a →
      ∃ u oi, 1 ≤ u ∧ u < p ∧ oi < orbits.length ∧
        sortList ((a :: chosen).map (fun c => foldP p (u * c))) = listGetD orbits oi := by
  induction leaves with
  | nil =>
    intro rem cov a h hrem hcov _
    simp only [checkBadLeaves, Nat.beq_eq] at h
    have hf := testBit_false_of_land_eq_self h hcov
    rw [hf] at hrem
    exact Bool.noConfusion hrem
  | cons entry rest ih =>
    rcases entry with ⟨b, u, oi⟩
    intro rem cov a h hrem hcov ha
    simp only [checkBadLeaves, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨hb1, _⟩, hu1⟩, hup⟩, hoi⟩, hmap⟩, hrest⟩
    by_cases hba : b = a
    · subst hba
      exact ⟨u, oi, hu1, hup, hoi, listEqNat_eq hmap⟩
    · apply ih rem (cov ||| (1 <<< (b - 1))) a hrest hrem _ ha
      rw [Nat.testBit_or, hcov, testBit_one_shl, beq_eq_false (by omega)]; rfl

def ModPGoal (p m : ℕ) (orbits : List (List ℕ)) (a : Fin 6 → ℕ) : Prop :=
  (∃ s : ℕ, 1 ≤ s ∧ s ≤ m ∧ ∀ i : Fin 6, p ≤ 7 * ((s * a i) % p) ∧ 7 * ((s * a i) % p) ≤ 6 * p) ∨
  (∃ u oi, 1 ≤ u ∧ u < p ∧ oi < orbits.length ∧
    (Finset.univ.val.map (fun i => foldP p (u * a i))) = ((listGetD orbits oi : List ℕ) : Multiset ℕ))

private lemma checkModP_sound (p m : ℕ) (getB : ℕ → ℕ) (orbits : List (List ℕ))
    (hgetB : ∀ s x, 1 ≤ s → s ≤ m → 1 ≤ x → x ≤ m → (getB s).testBit (x - 1) = false →
      p ≤ 7 * ((s * x) % p) ∧ 7 * ((s * x) % p) ≤ 6 * p)
    (a : Fin 6 → ℕ) (ha_lo : ∀ i, 1 ≤ a i) (ha_hi : ∀ i, a i ≤ m)
    (cert : ModPCert) :
    ∀ (k_rem chosenMask allowed : ℕ) (chosen : List ℕ) (H cov : ℕ) (C : Finset (Fin 6)),
      C.val.map a = (chosen : Multiset ℕ) →
      (∀ c ∈ C, chosenMask.testBit (a c - 1) = true) →
      (∀ r ∈ (Finset.univ \ C), allowed.testBit (a r - 1) = true) →
      checkModP p m getB orbits k_rem chosenMask allowed chosen H cov cert = true →
      if cert.isKids then
        (Finset.univ \ C).card = k_rem + 1 →
        (∀ r ∈ (Finset.univ \ C), cov.testBit (a r - 1) = false) →
        ModPGoal p m orbits a ∨ (∀ r ∈ (Finset.univ \ C), H.testBit (a r - 1) = false)
      else
        (Finset.univ \ C).card = k_rem →
        ModPGoal p m orbits a := by
  induction cert with
  | d deg S =>
    intro k_rem chosenMask allowed chosen H cov C _ hC hR hchk
    simp only [ModPCert.isKids, Bool.false_eq_true, ↓reduceIte]
    intro hcard
    simp only [checkModP] at hchk
    split_ifs at hchk with hcond
    · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, listLen_eq] at hcond
      simp only [Bool.and_eq_true, Nat.beq_eq] at hchk
      obtain ⟨hS, hbc⟩ := fusedHeavy_spec getB _ chosenMask deg S allowed hchk.1
      have hbound : ∀ r ∈ Finset.univ \ C, badCount getB S (a r - 1) ≤ deg := fun r hr =>
        hbc (a r - 1) (hR r hr) (by rw [hchk.2]; exact Nat.zero_testBit _)
      obtain ⟨s, hsS, hgoodR⟩ := exists_good_of_badCount_le (Finset.univ \ C) (fun i => a i - 1) getB S deg hbound (by rw [hcard]; exact hcond.2)
      obtain ⟨hs_ok, hs_C⟩ := hS s hsS
      simp only [Bool.and_eq_true, Nat.ble_eq] at hs_ok
      refine Or.inl ⟨s, hs_ok.1, hs_ok.2, fun i => ?_⟩
      apply hgetB s (a i) hs_ok.1 hs_ok.2 (ha_lo i) (ha_hi i)
      by_cases hiC : i ∈ C
      · exact testBit_false_of_land_eq_zero hs_C (hC i hiC)
      · exact hgoodR i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiC⟩)
  | b deg S kids ih_kids =>
    intro k_rem chosenMask allowed chosen H cov C hmap hC hR hchk
    simp only [ModPCert.isKids, Bool.false_eq_true, ↓reduceIte]
    intro hcard
    simp only [checkModP] at hchk
    split_ifs at hchk with hcond
    · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, listLen_eq] at hcond
      simp only [Bool.and_eq_true] at hchk
      obtain ⟨hS, hbc⟩ := fusedHeavy_spec getB _ chosenMask deg S allowed hchk.1
      have hkids_res := ih_kids (k_rem - 1) chosenMask allowed chosen
        (fusedHeavy getB (fun s => Nat.ble 1 s && Nat.ble s m) chosenMask deg S allowed).2 0 C hmap hC hR hchk.2
      rw [hcond.1.1.1] at hkids_res
      simp only [↓reduceIte] at hkids_res
      have hcard' : (Finset.univ \ C).card = (k_rem - 1) + 1 := by omega
      have hcov0 : ∀ r ∈ Finset.univ \ C, (0 : ℕ).testBit (a r - 1) = false := fun _ _ => Nat.zero_testBit _
      rcases hkids_res hcard' hcov0 with hgoal | hH0
      · exact hgoal
      · have hbound : ∀ r ∈ Finset.univ \ C, badCount getB S (a r - 1) ≤ deg := fun r hr =>
          hbc (a r - 1) (hR r hr) (hH0 r hr)
        obtain ⟨s, hsS, hgoodR⟩ := exists_good_of_badCount_le (Finset.univ \ C) (fun i => a i - 1) getB S deg hbound (by rw [hcard]; exact hcond.2)
        obtain ⟨hs_ok, hs_C⟩ := hS s hsS
        simp only [Bool.and_eq_true, Nat.ble_eq] at hs_ok
        refine Or.inl ⟨s, hs_ok.1, hs_ok.2, fun i => ?_⟩
        apply hgetB s (a i) hs_ok.1 hs_ok.2 (ha_lo i) (ha_hi i)
        by_cases hiC : i ∈ C
        · exact testBit_false_of_land_eq_zero hs_C (hC i hiC)
        · exact hgoodR i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiC⟩)
  | x S leaves =>
    intro k_rem chosenMask allowed chosen H cov C hmap hC hR hchk
    simp only [ModPCert.isKids, Bool.false_eq_true, ↓reduceIte]
    intro hcard
    simp only [checkModP] at hchk
    split_ifs at hchk with hcond
    · simp only [Nat.beq_eq] at hcond
      simp only [Bool.and_eq_true] at hchk
      obtain ⟨hS, hall⟩ := fusedAll_spec getB _ chosenMask S allowed hchk.1
      have hcard1 : (Finset.univ \ C).card = 1 := by omega
      obtain ⟨r5, hr5_eq⟩ := Finset.card_eq_one.mp hcard1
      have hr5_mem : r5 ∈ Finset.univ \ C := by rw [hr5_eq]; exact Finset.mem_singleton_self r5
      have hr5_notC : r5 ∉ C := (Finset.mem_sdiff.mp hr5_mem).2
      cases hrem : (fusedAll getB (fun s => Nat.ble 1 s && Nat.ble s m) chosenMask S allowed).2.testBit (a r5 - 1)
      · rw [hall (a r5 - 1), hR r5 hr5_mem, Bool.true_and, List.all_eq_false] at hrem
        obtain ⟨s, hsS, hbad⟩ := hrem
        obtain ⟨hs_ok, hs_C⟩ := hS s hsS
        simp only [Bool.and_eq_true, Nat.ble_eq] at hs_ok
        refine Or.inl ⟨s, hs_ok.1, hs_ok.2, fun i => ?_⟩
        apply hgetB s (a i) hs_ok.1 hs_ok.2 (ha_lo i) (ha_hi i)
        by_cases hiC : i ∈ C
        · exact testBit_false_of_land_eq_zero hs_C (hC i hiC)
        · have hi_mem : i ∈ Finset.univ \ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiC⟩
          rw [hr5_eq, Finset.mem_singleton] at hi_mem
          subst hi_mem
          simpa using hbad
      · obtain ⟨u, oi, hu1, hup, hoi, hsort⟩ :=
          checkBadLeaves_sound p m orbits chosen leaves _ 0 (a r5) hchk.2 hrem (Nat.zero_testBit _) (ha_lo r5)
        refine Or.inr ⟨u, oi, hu1, hup, hoi, ?_⟩
        have huniv : Finset.univ = insert r5 C := by
          ext i
          simp only [Finset.mem_univ, Finset.mem_insert, true_iff]
          by_cases hiC : i ∈ C
          · exact Or.inr hiC
          · have hi_mem : i ∈ Finset.univ \ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiC⟩
            rw [hr5_eq, Finset.mem_singleton] at hi_mem
            exact Or.inl hi_mem
        have hmap_univ : Finset.univ.val.map a = ((a r5 :: chosen : List ℕ) : Multiset ℕ) := by
          rw [huniv, Finset.insert_val_of_notMem hr5_notC, Multiset.map_cons, hmap]; rfl
        have hperm := (sortList_perm ((a r5 :: chosen).map (fun c => foldP p (u * c))))
        rw [hsort] at hperm
        have hms : ((listGetD orbits oi : List ℕ) : Multiset ℕ) =
            (((a r5 :: chosen).map (fun c => foldP p (u * c)) : List ℕ) : Multiset ℕ) :=
          Quot.sound hperm
        rw [hms, ← Multiset.map_coe, ← hmap_univ, Multiset.map_map]
        rfl
  | k b ch rest ih_ch ih_rest =>
    intro k_rem chosenMask allowed chosen H cov C hmap hC hR hchk
    simp only [ModPCert.isKids, ↓reduceIte]
    intro hcard hcov
    simp only [checkModP, Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨hch_nk, hrest_k⟩, hb1⟩, hbm⟩, hchk_ch⟩, hchk_rest⟩
    by_cases hex : ∃ r0 ∈ Finset.univ \ C, a r0 = b
    · obtain ⟨r0, hr0_mem, hr0_eq⟩ := hex
      have hr0_notC : r0 ∉ C := (Finset.mem_sdiff.mp hr0_mem).2
      let C' : Finset (Fin 6) := insert r0 C
      have hmap' : C'.val.map a = ((b :: chosen : List ℕ) : Multiset ℕ) := by
        have hval : C'.val = r0 ::ₘ C.val := Finset.insert_val_of_notMem hr0_notC
        rw [hval, Multiset.map_cons, hr0_eq, hmap]; rfl
      have hC' : ∀ c ∈ C', (chosenMask ||| (1 <<< (b - 1))).testBit (a c - 1) = true := by
        intro c hc
        rw [Nat.testBit_or]
        rcases Finset.mem_insert.mp hc with rfl | hcC
        · rw [hr0_eq, testBit_one_shl, Nat.beq_refl, Bool.or_true]
        · rw [hC c hcC, Bool.true_or]
      have hR_sub : Finset.univ \ C' = (Finset.univ \ C).erase r0 := by
        ext i; simp only [C', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, true_and]; tauto
      have hR' : ∀ r ∈ Finset.univ \ C', allowed.testBit (a r - 1) = true := fun r hr =>
        hR r (by rw [hR_sub] at hr; exact Finset.mem_of_mem_erase hr)
      have hcard' : (Finset.univ \ C').card = k_rem := by
        rw [hR_sub, Finset.card_erase_of_mem hr0_mem, hcard]; omega
      have hres := ih_ch k_rem (chosenMask ||| (1 <<< (b - 1))) allowed (b :: chosen) 0 0 C' hmap' hC' hR' hchk_ch
      rw [hch_nk] at hres
      simp only [Bool.false_eq_true, ↓reduceIte] at hres
      exact Or.inl (hres hcard')
    · push Not at hex
      have hR' : ∀ r ∈ Finset.univ \ C, (clearBit allowed (b - 1)).testBit (a r - 1) = true := by
        intro r hr
        have hne : a r ≠ b := hex r hr
        have hne' : a r - 1 ≠ b - 1 := by have := ha_lo r; omega
        rw [testBit_clearBit, hR r hr, beq_eq_false hne']; rfl
      have hcov' : ∀ r ∈ Finset.univ \ C, (cov ||| (1 <<< (b - 1))).testBit (a r - 1) = false := by
        intro r hr
        have hne : a r ≠ b := hex r hr
        have hne' : a r - 1 ≠ b - 1 := by have := ha_lo r; omega
        rw [Nat.testBit_or, hcov r hr, testBit_one_shl, beq_eq_false hne']; rfl
      have hres := ih_rest k_rem chosenMask (clearBit allowed (b - 1)) chosen H (cov ||| (1 <<< (b - 1))) C hmap hC hR' hchk_rest
      rw [hrest_k] at hres
      simp only [↓reduceIte] at hres
      exact hres hcard hcov'
  | e =>
    intro k_rem chosenMask allowed chosen H cov C _ _ _ hchk
    simp only [ModPCert.isKids, ↓reduceIte]
    intro _ hcov
    simp only [checkModP, Nat.beq_eq] at hchk
    exact Or.inr fun r hr => testBit_false_of_land_eq_self hchk (hcov r hr)

/- ### Section 4: 42-Bit 7p Lifting Soundness -/

def good7 (p s x : ℕ) : Prop :=
  p ≤ s * x % (7 * p) ∧ s * x % (7 * p) ≤ 6 * p

private lemma good7Bool_iff (p s x : ℕ) : good7Bool p s x = true ↔ good7 p s x := by
  simp only [good7Bool, good7, Bool.and_eq_true, Nat.ble_eq]

private lemma good7_mod_iff (p s x : ℕ) : good7 p s (x % (7 * p)) ↔ good7 p s x := by
  simp only [good7, Nat.mul_mod, Nat.mod_mod]

private lemma good7_neg_mod {p s x : ℕ} (hp : 0 < p) (hndvd : ¬ (7 * p ∣ x))
    (h : good7 p s (7 * p - x % (7 * p))) : good7 p s x := by
  let N := 7 * p
  let r := x % N
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
  have hr_lt : r < N := Nat.mod_lt x (by omega)
  have hsum : s * (N - r) + s * r = s * N := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hr_lt.le]
  let u := (s * r) % N
  have hu_lt : u < N := Nat.mod_lt _ (by omega)
  rcases Nat.eq_zero_or_pos u with hu0 | hu_pos
  · have hdvd1 : N ∣ s * r := Nat.dvd_of_mod_eq_zero hu0
    have hdvd2 : N ∣ s * (N - r) := (Nat.dvd_add_left hdvd1).mp (by rw [hsum]; exact dvd_mul_left N s)
    have h0 : (s * (N - r)) % N = 0 := Nat.mod_eq_zero_of_dvd hdvd2
    change p ≤ (s * (N - r)) % N ∧ _ at h
    rw [h0] at h
    omega
  · have hmod_neg : (s * (N - r)) % N = N - u := by
      have hdiv := Nat.div_add_mod (s * r) N
      have hq_lt : (s * r) / N < s := by
        have h1 : N * ((s * r) / N) < s * r := by omega
        have h2 : s * r < N * s := by rw [mul_comm N s]; exact Nat.mul_lt_mul_of_pos_left hr_lt (by
          rcases Nat.eq_zero_or_pos s with rfl | hs; simp [u] at hu_pos; exact hs)
        exact Nat.lt_of_mul_lt_mul_left (lt_trans h1 h2)
      have hrew_z : (((s * (N - r)) : ℕ) : ℤ) = ((((N - u) + N * (s - ((s * r) / N + 1))) : ℕ) : ℤ) := by
        have hdiv_z : (N : ℤ) * (((s * r) / N : ℕ) : ℤ) + (u : ℤ) = (s : ℤ) * (r : ℤ) := by exact_mod_cast hdiv
        have h1 : (((s * (N - r)) : ℕ) : ℤ) = (s : ℤ) * ((N : ℤ) - (r : ℤ)) := by
          rw [Nat.cast_mul, Nat.cast_sub hr_lt.le]
        have h2 : ((((N - u) + N * (s - ((s * r) / N + 1))) : ℕ) : ℤ) =
            ((N : ℤ) - (u : ℤ)) + (N : ℤ) * ((s : ℤ) - (((s * r) / N : ℕ) : ℤ) - 1) := by
          have hsub : ((s - ((s * r) / N + 1) : ℕ) : ℤ) = (s : ℤ) - ((((s * r) / N + 1 : ℕ) : ℤ)) :=
            Nat.cast_sub hq_lt
          have hmul_z : (((N * (s - ((s * r) / N + 1))) : ℕ) : ℤ) = (N : ℤ) * ((s - ((s * r) / N + 1) : ℕ) : ℤ) :=
            Nat.cast_mul N _
          rw [Nat.cast_add, Nat.cast_sub hu_lt.le, hmul_z, hsub, Nat.cast_add, Nat.cast_one]
          ring
        rw [h1, h2]
        linear_combination hdiv_z
      have hrew : s * (N - r) = (N - u) + N * (s - ((s * r) / N + 1)) := Int.ofNat.inj hrew_z
      rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    change p ≤ (s * (N - r)) % N ∧ (s * (N - r)) % N ≤ 6 * p at h
    rw [hmod_neg] at h
    have hu_eq : (s * x) % N = u := by
      dsimp [u, r]
      rw [Nat.mul_mod s x N, Nat.mul_mod s (x % N) N, Nat.mod_mod]
    change p ≤ (s * x) % N ∧ (s * x) % N ≤ 6 * p
    rw [hu_eq]
    omega

private lemma good7_of_goodP {p s x : ℕ} (h : p ≤ 7 * ((s * x) % p) ∧ 7 * ((s * x) % p) ≤ 6 * p) :
    good7 p (7 * s) x := by
  unfold good7
  rw [mul_assoc, Nat.mul_mod_mul_left]
  exact h

private lemma crtVal_spec {p inv7 invp : ℕ} (hp : Nat.Prime p) (hp7 : p ≠ 7)
    (hinv7 : (7 * inv7) % p = 1) (hinvp : (p * invp) % 7 = 1) (y : ℕ) :
    y % (7 * p) = crtVal p inv7 invp (y % p) (y % 7) := by
  have hcop : Nat.Coprime 7 p := (hp.coprime_iff_not_dvd.mpr fun hdvd => by
    have h7 : p ∣ 7 := hdvd
    have hle := Nat.le_of_dvd (by omega) h7
    have h2 := hp.two_le
    interval_cases p <;> simp_all).symm
  have hmod_p : crtVal p inv7 invp (y % p) (y % 7) % p = y % p := by
    unfold crtVal
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_left p 7)]
    have h1 : (y % p * 7 * inv7 + y % 7 * p * invp) = y % p * (7 * inv7) + p * (y % 7 * invp) := by ring
    rw [h1, Nat.add_mul_mod_self_left, Nat.mul_mod, hinv7, mul_one, Nat.mod_mod, Nat.mod_mod]
  have hmod_7 : crtVal p inv7 invp (y % p) (y % 7) % 7 = y % 7 := by
    unfold crtVal
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 7 p)]
    have h1 : (y % p * 7 * inv7 + y % 7 * p * invp) = y % 7 * (p * invp) + 7 * (y % p * inv7) := by ring
    rw [h1, Nat.add_mul_mod_self_left, Nat.mul_mod, hinvp, mul_one, Nat.mod_mod, Nat.mod_mod]
  have hmeq : y ≡ crtVal p inv7 invp (y % p) (y % 7) [MOD 7 * p] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmod_7.symm, hmod_p.symm⟩
  have hlt : crtVal p inv7 invp (y % p) (y % 7) < 7 * p :=
    Nat.mod_lt _ (Nat.mul_pos (by omega) hp.pos)
  rw [Nat.ModEq, Nat.mod_eq_of_lt hlt] at hmeq
  exact hmeq

private lemma exists_unit_mod_p {p x0 : ℕ} (hp : Nat.Prime p) (hp7 : p ≠ 7) (hx0 : ¬ p ∣ x0) :
    ∃ U : ℕ, (U * x0) % p = 1 ∧ ¬ 7 ∣ U := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcop : Nat.Coprime x0 p := (hp.coprime_iff_not_dvd.mpr hx0).symm
  let u0 : ℕ := ((x0 : ZMod p)⁻¹).val
  have hu0_mul : (u0 * x0) % p = 1 := by
    have hz : ((u0 * x0 : ℕ) : ZMod p) = 1 := by
      push_cast
      dsimp [u0]
      rw [ZMod.natCast_zmod_val]
      have hx_ne : (x0 : ZMod p) ≠ 0 := by
        intro h0
        exact hx0 ((ZMod.natCast_eq_zero_iff x0 p).mp h0)
      have : Fact p.Prime := ⟨hp⟩
      exact inv_mul_cancel₀ hx_ne
    have h1 : ((u0 * x0) % p : ℕ) = (1 : ZMod p).val := by
      rw [← ZMod.val_natCast, hz]
    have : Fact (1 < p) := ⟨hp.one_lt⟩
    rw [h1, ZMod.val_one]
  by_cases h7 : 7 ∣ u0
  · refine ⟨u0 + p, ?_, ?_⟩
    · rw [add_mul, Nat.add_mul_mod_self_left]; exact hu0_mul
    · intro hdvd
      have hp_dvd : 7 ∣ p := (Nat.dvd_add_right h7).mp hdvd
      rcases (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 7) hp).mp hp_dvd with rfl
      exact hp7 rfl
  · exact ⟨u0, hu0_mul, h7⟩

private lemma exists_scale_mod7 {p inv7 invp y0 : ℕ} (hp : Nat.Prime p) (hp7 : p ≠ 7)
    (hinv7 : (7 * inv7) % p = 1) (hinvp : (p * invp) % 7 = 1) (hy0 : ¬ 7 ∣ y0) :
    ∃ V : ℕ, V % p = 1 ∧ (V * y0) % 7 = 1 := by
  have hy_mod : y0 % 7 = 1 ∨ y0 % 7 = 2 ∨ y0 % 7 = 3 ∨ y0 % 7 = 4 ∨ y0 % 7 = 5 ∨ y0 % 7 = 6 := by
    have hlt := Nat.mod_lt y0 (by omega : 0 < 7)
    have hne : y0 % 7 ≠ 0 := fun h0 => hy0 (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hv : ∃ v : ℕ, (v * y0) % 7 = 1 := by
    rcases hy_mod with h | h | h | h | h | h
    · exact ⟨1, by rw [Nat.mul_mod, h]⟩
    · exact ⟨4, by rw [Nat.mul_mod, h]⟩
    · exact ⟨5, by rw [Nat.mul_mod, h]⟩
    · exact ⟨2, by rw [Nat.mul_mod, h]⟩
    · exact ⟨3, by rw [Nat.mul_mod, h]⟩
    · exact ⟨6, by rw [Nat.mul_mod, h]⟩
  obtain ⟨v, hv_mul⟩ := hv
  let V := crtVal p inv7 invp 1 v
  refine ⟨V, ?_, ?_⟩
  · have h1 : V % p = (1 * (7 * inv7) + p * (v * invp)) % p := by
      dsimp [V, crtVal]
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_left p 7)]
      congr 1; ring
    rw [h1, Nat.add_mul_mod_self_left, one_mul, hinv7]
  · have h2 : V % 7 = (v * (p * invp) + 7 * (1 * inv7)) % 7 := by
      dsimp [V, crtVal]
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 7 p)]
      congr 1; ring
    have hV7 : V % 7 = v % 7 := by
      rw [h2, Nat.add_mul_mod_self_left, Nat.mul_mod, hinvp, mul_one, Nat.mod_mod]
    rw [Nat.mul_mod, hV7, ← Nat.mul_mod, hv_mul]

private lemma exists_equiv_of_perm {α : Type*} {l1 l2 : List α} (h : List.Perm l1 l2) :
    ∃ e : Fin l1.length ≃ Fin l2.length, ∀ i : Fin l1.length, l1[i.val] = l2[(e i).val] := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | @cons x l1 l2 _ ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨{
      toFun := fun i => Fin.cases (0 : Fin (l2.length + 1)) (fun j => (e j).succ) i
      invFun := fun i => Fin.cases (0 : Fin (l1.length + 1)) (fun j => (e.symm j).succ) i
      left_inv := fun i => by cases i using Fin.cases <;> simp
      right_inv := fun i => by cases i using Fin.cases <;> simp
    }, fun i => by cases i using Fin.cases <;> simp [he]⟩
  | @swap x y l =>
    refine ⟨{
      toFun := fun i =>
        if h0 : i.val = 0 then ⟨1, by simp⟩
        else if h1 : i.val = 1 then ⟨0, by simp⟩
        else ⟨i.val, i.isLt⟩
      invFun := fun i =>
        if h0 : i.val = 0 then ⟨1, by simp⟩
        else if h1 : i.val = 1 then ⟨0, by simp⟩
        else ⟨i.val, i.isLt⟩
      left_inv := fun i => by
        rcases i with ⟨v, hv⟩
        rcases v with _ | _ | v <;> simp
      right_inv := fun i => by
        rcases i with ⟨v, hv⟩
        rcases v with _ | _ | v <;> simp
    }, fun i => by
      rcases i with ⟨v, hv⟩
      rcases v with _ | _ | v <;> simp⟩
  | @trans l1 l2 l3 _ _ ih1 ih2 =>
    obtain ⟨e1, he1⟩ := ih1
    obtain ⟨e2, he2⟩ := ih2
    exact ⟨e1.trans e2, fun i => by rw [he1 i, he2 (e1 i)]; rfl⟩

private lemma exists_perm_fin6_of_multiset_eq {f : Fin 6 → ℕ} {l : List ℕ}
    (h : Finset.univ.val.map f = (l : Multiset ℕ)) :
    ∃ (hl : l.length = 6) (σ : Equiv.Perm (Fin 6)), ∀ i : Fin 6, f (σ i) = l[i.val]'(by omega) := by
  have huniv : (Finset.univ : Finset (Fin 6)).val = ((List.finRange 6 : List (Fin 6)) : Multiset (Fin 6)) := by
    apply Multiset.ext.mpr
    intro i
    rw [Multiset.nodup_iff_count_eq_one.mp (Finset.univ : Finset (Fin 6)).nodup i (Finset.mem_univ i),
        Multiset.coe_count, List.count_finRange]
  rw [huniv, Multiset.map_coe] at h
  have hperm : List.Perm ((List.finRange 6).map f) l := Quotient.exact h
  have hlen : l.length = 6 := by
    have := hperm.length_eq
    simp at this
    exact this.symm
  obtain ⟨e, he⟩ := exists_equiv_of_perm hperm
  let e0 : Fin 6 ≃ Fin ((List.finRange 6).map f).length := finCongr (by simp)
  let e1 : Fin l.length ≃ Fin 6 := finCongr hlen
  let σ : Equiv.Perm (Fin 6) := ((e0.trans e).trans e1).symm
  refine ⟨hlen, σ, fun i => ?_⟩
  have hspec := he (e0 (σ i))
  have h1 : ((List.finRange 6).map f)[(e0 (σ i)).val] = f (σ i) := by
    simp [e0]
  have h2 : (e (e0 (σ i))).val = i.val := by
    have := Equiv.apply_symm_apply ((e0.trans e).trans e1) i
    simpa [σ, e1] using congr_arg Fin.val this
  rw [← h1, hspec]
  congr 1

def goodB7 (p inv7 invp s a : ℕ) : ℕ :=
  let N := 7 * p
  let hi := 6 * p
  let chk (b : ℕ) :=
    let r := (s * crtVal p inv7 invp a b) % N
    if Nat.ble p r && Nat.ble r hi then 1 else 0
  chk 0 ||| (chk 1 <<< 1) ||| (chk 2 <<< 2) ||| (chk 3 <<< 3) |||
    (chk 4 <<< 4) ||| (chk 5 <<< 5) ||| (chk 6 <<< 6)

def mkCov45 (g4 g5 : ℕ) : ℕ :=
  (if g4.testBit 0 then g5 else 0) |||
  (if g4.testBit 1 then g5 <<< 7 else 0) |||
  (if g4.testBit 2 then g5 <<< 14 else 0) |||
  (if g4.testBit 3 then g5 <<< 21 else 0) |||
  (if g4.testBit 4 then g5 <<< 28 else 0) |||
  (if g4.testBit 5 then g5 <<< 35 else 0) |||
  (if g4.testBit 6 then g5 <<< 42 else 0)

structure SRow where
  g0 : ℕ
  g1 : ℕ
  g2 : ℕ
  g3 : ℕ
  c45 : ℕ

def buildSRows (p inv7 invp a0 a1 a2 a3 a4 a5 : ℕ) : List ℕ → List SRow
  | [] => []
  | s :: ss =>
    let g4 := goodB7 p inv7 invp s a4
    let g5 := goodB7 p inv7 invp s a5
    ⟨goodB7 p inv7 invp s a0, goodB7 p inv7 invp s a1,
     goodB7 p inv7 invp s a2, goodB7 p inv7 invp s a3,
     mkCov45 g4 g5⟩ :: buildSRows p inv7 invp a0 a1 a2 a3 a4 a5 ss

def filterG (get : SRow → ℕ) (b : ℕ) : List SRow → List SRow
  | [] => []
  | r :: rs => if (get r).testBit b then r :: filterG get b rs else filterG get b rs

def orCov45 : List SRow → ℕ → ℕ
  | [], acc => acc
  | r :: rs, acc => orCov45 rs (acc ||| r.c45)

def checkCov (rows : List SRow) (target : ℕ) : Bool :=
  Nat.beq (orCov45 rows 0 &&& target) target

def target45 : ℕ → ℕ
  | 0 => 0x408102040ff
  | 1 => 0x1fffffffffffe
  | _ => 0x1fbf7efdfbf00

def checkAllB16 (f : ℕ → Bool) : Bool :=
  f 1 && f 2 && f 3 && f 4 && f 5 && f 6

def checkL3 (z3 : ℕ) (rows : List SRow) : Bool :=
  if Nat.beq z3 2 then
    checkAllB16 (fun b3 => checkCov (filterG SRow.g3 b3 rows) (target45 2))
  else
    checkCov (filterG SRow.g3 0 rows) (target45 (z3 + 1)) &&
    checkAllB16 (fun b3 => checkCov (filterG SRow.g3 b3 rows) (target45 z3))

def checkL2 (seen1 : Bool) (z2 : ℕ) (rows : List SRow) : Bool :=
  if !seen1 then
    checkL3 z2 (filterG SRow.g2 1 rows)
  else if Nat.beq z2 2 then
    checkAllB16 (fun b2 => checkL3 2 (filterG SRow.g2 b2 rows))
  else
    checkL3 (z2 + 1) (filterG SRow.g2 0 rows) &&
    checkAllB16 (fun b2 => checkL3 z2 (filterG SRow.g2 b2 rows))

def checkL1 (b0 : ℕ) (rows : List SRow) : Bool :=
  if Nat.beq b0 0 then
    checkL2 false 2 (filterG SRow.g1 0 rows) &&
    checkL2 true 1 (filterG SRow.g1 1 rows)
  else
    checkL2 true 1 (filterG SRow.g1 0 rows) &&
    checkAllB16 (fun b1 => checkL2 true 0 (filterG SRow.g1 b1 rows))

def checkLiftRows (rows : List SRow) : Bool :=
  checkL1 0 (filterG SRow.g0 0 rows) && checkL1 1 (filterG SRow.g0 1 rows)


private lemma testBit_boolBit (c : Bool) (k : ℕ) :
    (if c then (1 : ℕ) else 0).testBit k = (decide (k = 0) && c) := by
  cases c
  · simp
  · change (2 ^ 0 : ℕ).testBit k = (decide (k = 0) && true)
    rw [Nat.testBit_two_pow, Bool.and_true]
    by_cases hk : k = 0
    · subst k
      rfl
    · simp [hk, Ne.symm hk]

private lemma goodB7_spec {p inv7 invp s a b : ℕ} (hb : b < 7)
    (h : (goodB7 p inv7 invp s a).testBit b = true) :
    good7 p s (crtVal p inv7 invp a b) := by
  simp only [goodB7, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_boolBit] at h
  interval_cases b <;> simpa [good7, Nat.ble_eq, Bool.and_eq_true] using h

private lemma goodB7_lt (p inv7 invp s a : ℕ) : goodB7 p inv7 invp s a < 128 := by
  let n := goodB7 p inv7 invp s a
  have hbit (k : ℕ) (hk : 7 ≤ k) : n.testBit k = false := by
    simp only [n, goodB7, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_boolBit]
    simp [show k ≠ 0 by omega, show k - 1 ≠ 0 by omega, show k - 2 ≠ 0 by omega,
      show k - 3 ≠ 0 by omega, show k - 4 ≠ 0 by omega, show k - 5 ≠ 0 by omega,
      show k - 6 ≠ 0 by omega]
  change n < 128
  have hmask : n &&& (2 ^ 7 - 1) = n := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    by_cases hk : k < 7
    · simp [hk]
    · simp [hk, hbit k (by omega)]
  rw [Nat.and_two_pow_sub_one_eq_mod] at hmask
  calc
    n = n % 2 ^ 7 := hmask.symm
    _ < 128 := Nat.mod_lt _ (by norm_num)
private lemma mkCov45_spec {g4 g5 b4 b5 : ℕ} (h4 : b4 < 7) (h5 : b5 < 7) (hg5 : g5 < 128)
    (h : (mkCov45 g4 g5).testBit (b4 * 7 + b5) = true) :
    g4.testBit b4 = true ∧ g5.testBit b5 = true := by
  have hg5_hi : ∀ k, 7 ≤ k → g5.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hg5 (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk))
  have hif : ∀ (c : Bool) (sh k : ℕ),
      (if c then g5 <<< sh else 0).testBit k = (c && decide (sh ≤ k) && g5.testBit (k - sh)) := by
    intro c sh k; cases c <;> simp [Nat.testBit_shiftLeft]
  have hif0 : ∀ (c : Bool) (k : ℕ), (if c then g5 else 0).testBit k = (c && g5.testBit k) := by
    intro c k; cases c <;> simp
  unfold mkCov45 at h
  simp only [Nat.testBit_or, hif, hif0] at h
  interval_cases b4
  · simp only [zero_mul, zero_add, show ¬ 7 ≤ b5 by omega, show ¬ 14 ≤ b5 by omega,
      show ¬ 21 ≤ b5 by omega, show ¬ 28 ≤ b5 by omega, show ¬ 35 ≤ b5 by omega,
      show ¬ 42 ≤ b5 by omega, decide_false, Bool.and_false, Bool.false_and, Bool.or_false,
      Bool.and_eq_true] at h
    exact h
  · simp only [one_mul, hg5_hi (7 + b5) (by omega), show 7 ≤ 7 + b5 by omega,
      show ¬ 14 ≤ 7 + b5 by omega, show ¬ 21 ≤ 7 + b5 by omega, show ¬ 28 ≤ 7 + b5 by omega,
      show ¬ 35 ≤ 7 + b5 by omega, show ¬ 42 ≤ 7 + b5 by omega, show 7 + b5 - 7 = b5 by omega,
      decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.false_and, Bool.or_false,
      Bool.false_or, Bool.and_eq_true] at h
    exact h
  · simp only [hg5_hi (2 * 7 + b5) (by omega), hg5_hi (2 * 7 + b5 - 7) (by omega),
      show 7 ≤ 2 * 7 + b5 by omega, show 14 ≤ 2 * 7 + b5 by omega,
      show ¬ 21 ≤ 2 * 7 + b5 by omega, show ¬ 28 ≤ 2 * 7 + b5 by omega,
      show ¬ 35 ≤ 2 * 7 + b5 by omega, show ¬ 42 ≤ 2 * 7 + b5 by omega,
      show 2 * 7 + b5 - 14 = b5 by omega, decide_true, decide_false,
      Bool.and_true, Bool.and_false, Bool.false_and, Bool.or_false, Bool.false_or, Bool.and_eq_true] at h
    exact h
  · simp only [hg5_hi (3 * 7 + b5) (by omega), hg5_hi (3 * 7 + b5 - 7) (by omega),
      hg5_hi (3 * 7 + b5 - 14) (by omega), show 7 ≤ 3 * 7 + b5 by omega, show 14 ≤ 3 * 7 + b5 by omega,
      show 21 ≤ 3 * 7 + b5 by omega, show ¬ 28 ≤ 3 * 7 + b5 by omega,
      show ¬ 35 ≤ 3 * 7 + b5 by omega, show ¬ 42 ≤ 3 * 7 + b5 by omega,
      show 3 * 7 + b5 - 21 = b5 by omega, decide_true, decide_false,
      Bool.and_true, Bool.and_false, Bool.false_and, Bool.or_false, Bool.false_or, Bool.and_eq_true] at h
    exact h
  · simp only [hg5_hi (4 * 7 + b5) (by omega), hg5_hi (4 * 7 + b5 - 7) (by omega),
      hg5_hi (4 * 7 + b5 - 14) (by omega), hg5_hi (4 * 7 + b5 - 21) (by omega),
      show 7 ≤ 4 * 7 + b5 by omega, show 14 ≤ 4 * 7 + b5 by omega,
      show 21 ≤ 4 * 7 + b5 by omega, show 28 ≤ 4 * 7 + b5 by omega,
      show ¬ 35 ≤ 4 * 7 + b5 by omega, show ¬ 42 ≤ 4 * 7 + b5 by omega,
      show 4 * 7 + b5 - 28 = b5 by omega, decide_true, decide_false,
      Bool.and_true, Bool.and_false, Bool.false_and, Bool.or_false, Bool.false_or, Bool.and_eq_true] at h
    exact h
  · simp only [hg5_hi (5 * 7 + b5) (by omega), hg5_hi (5 * 7 + b5 - 7) (by omega),
      hg5_hi (5 * 7 + b5 - 14) (by omega), hg5_hi (5 * 7 + b5 - 21) (by omega),
      hg5_hi (5 * 7 + b5 - 28) (by omega), show 7 ≤ 5 * 7 + b5 by omega, show 14 ≤ 5 * 7 + b5 by omega,
      show 21 ≤ 5 * 7 + b5 by omega, show 28 ≤ 5 * 7 + b5 by omega,
      show 35 ≤ 5 * 7 + b5 by omega, show ¬ 42 ≤ 5 * 7 + b5 by omega,
      show 5 * 7 + b5 - 35 = b5 by omega, decide_true, decide_false,
      Bool.and_true, Bool.and_false, Bool.false_and, Bool.or_false, Bool.false_or, Bool.and_eq_true] at h
    exact h
  · simp only [hg5_hi (6 * 7 + b5) (by omega), hg5_hi (6 * 7 + b5 - 7) (by omega),
      hg5_hi (6 * 7 + b5 - 14) (by omega), hg5_hi (6 * 7 + b5 - 21) (by omega),
      hg5_hi (6 * 7 + b5 - 28) (by omega), hg5_hi (6 * 7 + b5 - 35) (by omega),
      show 7 ≤ 6 * 7 + b5 by omega, show 14 ≤ 6 * 7 + b5 by omega,
      show 21 ≤ 6 * 7 + b5 by omega, show 28 ≤ 6 * 7 + b5 by omega,
      show 35 ≤ 6 * 7 + b5 by omega, show 42 ≤ 6 * 7 + b5 by omega,
      show 6 * 7 + b5 - 42 = b5 by omega, decide_true, decide_false,
      Bool.and_true, Bool.and_false, Bool.false_and, Bool.or_false, Bool.false_or, Bool.and_eq_true] at h
    exact h

private lemma orCov45_spec (rows : List SRow) (acc k : ℕ)
    (h : (orCov45 rows acc).testBit k = true) :
    acc.testBit k = true ∨ ∃ r ∈ rows, r.c45.testBit k = true := by
  induction rows generalizing acc with
  | nil => exact Or.inl h
  | cons r rs ih =>
    rcases ih (acc ||| r.c45) h with h1 | ⟨r', hr', hk⟩
    · rw [Nat.testBit_or, Bool.or_eq_true] at h1
      rcases h1 with ha | hr
      · exact Or.inl ha
      · exact Or.inr ⟨r, List.mem_cons_self .., hr⟩
    · exact Or.inr ⟨r', List.mem_cons_of_mem _ hr', hk⟩

private lemma checkCov_spec {rows : List SRow} {target k : ℕ}
    (hcov : checkCov rows target = true) (ht : target.testBit k = true) :
    ∃ r ∈ rows, r.c45.testBit k = true := by
  have heq : (orCov45 rows 0 &&& target) = target := Nat.beq_eq.mp hcov
  have hbit : (orCov45 rows 0).testBit k = true := by
    have := congr_arg (fun n => n.testBit k) heq
    rw [Nat.testBit_and, ht, Bool.and_true] at this
    exact this
  rcases orCov45_spec rows 0 k hbit with h0 | hres
  · simp at h0
  · exact hres

private lemma filterG_spec {get : SRow → ℕ} {b : ℕ} {rows : List SRow} {r : SRow}
    (hr : r ∈ filterG get b rows) : r ∈ rows ∧ (get r).testBit b = true := by
  induction rows with
  | nil => simp [filterG] at hr
  | cons x xs ih =>
    simp only [filterG] at hr
    split_ifs at hr with hx
    · rcases List.mem_cons.mp hr with rfl | hr'
      · exact ⟨List.mem_cons_self .., hx⟩
      · exact ⟨List.mem_cons_of_mem _ (ih hr').1, (ih hr').2⟩
    · exact ⟨List.mem_cons_of_mem _ (ih hr).1, (ih hr).2⟩

private lemma checkAllB16_spec {f : ℕ → Bool} (h : checkAllB16 f = true) {b : ℕ} (hb1 : 1 ≤ b) (hb6 : b < 7) :
    f b = true := by
  simp only [checkAllB16, Bool.and_eq_true] at h
  interval_cases b
  · exact h.1.1.1.1.1
  · exact h.1.1.1.1.2
  · exact h.1.1.1.2
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

private lemma target45_spec :
    ∀ (z4 : Fin 3) (b4 b5 : Fin 7),
      1 ≤ z4.val + (if b4.val = 0 then 1 else 0) + (if b5.val = 0 then 1 else 0) →
      z4.val + (if b4.val = 0 then 1 else 0) + (if b5.val = 0 then 1 else 0) ≤ 2 →
      (target45 z4.val).testBit (b4.val * 7 + b5.val) = true := by
  decide

private lemma checkLiftRows_spec {rows : List SRow} (hok : checkLiftRows rows = true)
    (b0 b1 b2 b3 b4 b5 : ℕ)
    (h0 : b0 < 7) (h1 : b1 < 7) (h2 : b2 < 7) (h3 : b3 < 7) (h4 : b4 < 7) (h5 : b5 < 7)
    (hnorm : b0 = 1 ∨ (b0 = 0 ∧ b1 = 1) ∨ (b0 = 0 ∧ b1 = 0 ∧ b2 = 1))
    (hz1 : 1 ≤ (if b0 = 0 then 1 else 0) + (if b1 = 0 then 1 else 0) + (if b2 = 0 then 1 else 0) +
               (if b3 = 0 then 1 else 0) + (if b4 = 0 then 1 else 0) + (if b5 = 0 then 1 else 0))
    (hz2 : (if b0 = 0 then 1 else 0) + (if b1 = 0 then 1 else 0) + (if b2 = 0 then 1 else 0) +
           (if b3 = 0 then 1 else 0) + (if b4 = 0 then 1 else 0) + (if b5 = 0 then 1 else 0) ≤ 2) :
    ∃ r ∈ rows, r.g0.testBit b0 = true ∧ r.g1.testBit b1 = true ∧ r.g2.testBit b2 = true ∧
      r.g3.testBit b3 = true ∧ r.c45.testBit (b4 * 7 + b5) = true := by
  have stepL3 : ∀ (z3 : ℕ) (rs : List SRow),
      z3 = (if b0 = 0 then 1 else 0) + (if b1 = 0 then 1 else 0) + (if b2 = 0 then 1 else 0) →
      z3 ≤ 2 → checkL3 z3 rs = true →
      ∃ r ∈ rs, r.g3.testBit b3 = true ∧ r.c45.testBit (b4 * 7 + b5) = true := by
    intro z3 rs hz3 hz3le hL3
    set z4 := z3 + (if b3 = 0 then 1 else 0)
    have hz4_le : z4 ≤ 2 := by omega
    have ht45 : (target45 z4).testBit (b4 * 7 + b5) = true :=
      target45_spec ⟨z4, by omega⟩ ⟨b4, h4⟩ ⟨b5, h5⟩
        (by change 1 ≤ z4 + (if b4 = 0 then 1 else 0) + (if b5 = 0 then 1 else 0); omega)
        (by change z4 + (if b4 = 0 then 1 else 0) + (if b5 = 0 then 1 else 0) ≤ 2; omega)
    unfold checkL3 at hL3
    by_cases h2z : z3 = 2
    · rw [if_pos (Nat.beq_eq.mpr h2z)] at hL3
      have hb3_pos : 1 ≤ b3 := by
        by_contra! h
        have hb3 : b3 = 0 := by omega
        simp [z4, h2z, hb3] at hz4_le
      have hcov := checkAllB16_spec hL3 hb3_pos h3
      have hz4_eq : z4 = 2 := by omega
      rw [← hz4_eq] at hcov
      obtain ⟨r, hr, hrc⟩ := checkCov_spec hcov ht45
      obtain ⟨hr_in, hrg3⟩ := filterG_spec hr
      exact ⟨r, hr_in, hrg3, hrc⟩
    · rw [if_neg (by rw [beq_eq_false h2z]; exact Bool.false_ne_true)] at hL3
      simp only [Bool.and_eq_true] at hL3
      by_cases hb3 : b3 = 0
      · subst hb3
        have hz4_eq : z4 = z3 + 1 := by simp [z4]
        rw [← hz4_eq] at hL3
        obtain ⟨r, hr, hrc⟩ := checkCov_spec hL3.1 ht45
        obtain ⟨hr_in, hrg3⟩ := filterG_spec hr
        exact ⟨r, hr_in, hrg3, hrc⟩
      · have hz4_eq : z4 = z3 := by simp [z4, hb3]
        have hcov := checkAllB16_spec hL3.2 (by omega) h3
        rw [← hz4_eq] at hcov
        obtain ⟨r, hr, hrc⟩ := checkCov_spec hcov ht45
        obtain ⟨hr_in, hrg3⟩ := filterG_spec hr
        exact ⟨r, hr_in, hrg3, hrc⟩
  have stepL2 : ∀ (seen1 : Bool) (z2 : ℕ) (rs : List SRow),
      (seen1 = false → b2 = 1) →
      z2 = (if b0 = 0 then 1 else 0) + (if b1 = 0 then 1 else 0) →
      z2 ≤ 2 → checkL2 seen1 z2 rs = true →
      ∃ r ∈ rs, r.g2.testBit b2 = true ∧ r.g3.testBit b3 = true ∧ r.c45.testBit (b4 * 7 + b5) = true := by
    intro seen1 z2 rs hseen hzBefore hz2le hL2
    unfold checkL2 at hL2
    cases seen1
    · simp only [Bool.not_false, ↓reduceIte] at hL2
      have hb2 : b2 = 1 := hseen rfl
      subst hb2
      obtain ⟨r, hr, hg3, hc⟩ := stepL3 z2 _ (by simpa using hzBefore) hz2le hL2
      obtain ⟨hr_in, hg2⟩ := filterG_spec hr
      exact ⟨r, hr_in, hg2, hg3, hc⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hL2
      by_cases h2z : z2 = 2
      · rw [if_pos (Nat.beq_eq.mpr h2z)] at hL2
        have hb2_pos : 1 ≤ b2 := by
          by_contra! h
          have hb2 : b2 = 0 := by omega
          simp [hb2, ← hzBefore, h2z] at hz2
          omega
        have hL3 := checkAllB16_spec hL2 hb2_pos h2
        obtain ⟨r, hr, hg3, hc⟩ := stepL3 2 _ (by omega) (le_refl 2) hL3
        obtain ⟨hr_in, hg2⟩ := filterG_spec hr
        exact ⟨r, hr_in, hg2, hg3, hc⟩
      · rw [if_neg (by rw [beq_eq_false h2z]; exact Bool.false_ne_true)] at hL2
        simp only [Bool.and_eq_true] at hL2
        by_cases hb2 : b2 = 0
        · subst hb2
          obtain ⟨r, hr, hg3, hc⟩ := stepL3 (z2 + 1) _ (by simp [hzBefore]) (by omega) hL2.1
          obtain ⟨hr_in, hg2⟩ := filterG_spec hr
          exact ⟨r, hr_in, hg2, hg3, hc⟩
        · have hL3 := checkAllB16_spec hL2.2 (by omega) h2
          obtain ⟨r, hr, hg3, hc⟩ := stepL3 z2 _ (by simp [hzBefore, hb2]) hz2le hL3
          obtain ⟨hr_in, hg2⟩ := filterG_spec hr
          exact ⟨r, hr_in, hg2, hg3, hc⟩
  simp only [checkLiftRows, Bool.and_eq_true] at hok
  rcases hnorm with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have hL1 := hok.2
    simp only [checkL1, Nat.beq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hL1
    by_cases hb1 : b1 = 0
    · subst hb1
      obtain ⟨r, hr, hg2, hg3, hc⟩ := stepL2 true 1 _ (fun h => by cases h) (by simp) (by omega) hL1.1
      obtain ⟨hr1, hg1⟩ := filterG_spec hr
      obtain ⟨hr0, hg0⟩ := filterG_spec hr1
      exact ⟨r, hr0, hg0, hg1, hg2, hg3, hc⟩
    · have hL2 := checkAllB16_spec hL1.2 (by omega) h1
      obtain ⟨r, hr, hg2, hg3, hc⟩ := stepL2 true 0 _ (fun h => by cases h) (by simp [hb1]) (by omega) hL2
      obtain ⟨hr1, hg1⟩ := filterG_spec hr
      obtain ⟨hr0, hg0⟩ := filterG_spec hr1
      exact ⟨r, hr0, hg0, hg1, hg2, hg3, hc⟩
  · have hL1 := hok.1
    simp only [checkL1, Nat.beq, ↓reduceIte, Bool.and_eq_true] at hL1
    obtain ⟨r, hr, hg2, hg3, hc⟩ := stepL2 true 1 _ (fun h => by cases h) (by simp) (by omega) hL1.2
    obtain ⟨hr1, hg1⟩ := filterG_spec hr
    obtain ⟨hr0, hg0⟩ := filterG_spec hr1
    exact ⟨r, hr0, hg0, hg1, hg2, hg3, hc⟩
  · have hL1 := hok.1
    simp only [checkL1, Nat.beq, ↓reduceIte, Bool.and_eq_true] at hL1
    obtain ⟨r, hr, hg2, hg3, hc⟩ := stepL2 false 2 _ (fun _ => rfl) (by simp) (le_refl 2) hL1.1
    obtain ⟨hr1, hg1⟩ := filterG_spec hr
    obtain ⟨hr0, hg0⟩ := filterG_spec hr1
    exact ⟨r, hr0, hg0, hg1, hg2, hg3, hc⟩

private lemma mem_buildSRows_spec {p inv7 invp a0 a1 a2 a3 a4 a5 : ℕ} {S : List ℕ} {r : SRow}
    (hr : r ∈ buildSRows p inv7 invp a0 a1 a2 a3 a4 a5 S) :
    ∃ s ∈ S,
      r.g0 = goodB7 p inv7 invp s a0 ∧ r.g1 = goodB7 p inv7 invp s a1 ∧
      r.g2 = goodB7 p inv7 invp s a2 ∧ r.g3 = goodB7 p inv7 invp s a3 ∧
      r.c45 = mkCov45 (goodB7 p inv7 invp s a4) (goodB7 p inv7 invp s a5) := by
  induction S with
  | nil => simp [buildSRows] at hr
  | cons s ss ih =>
    simp only [buildSRows, List.mem_cons] at hr
    rcases hr with rfl | hr'
    · exact ⟨s, List.mem_cons_self .., rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨s', hs', heq⟩ := ih hr'
      exact ⟨s', List.mem_cons_of_mem _ hs', heq⟩

def OrbitGood (p : ℕ) (orb : List ℕ) : Prop :=
  ∃ hlen : orb.length = 6,
  ∀ w : Fin 6 → ℕ, (∀ i : Fin 6, w i % p = orb[i.val]'(by omega)) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ w i)).card →
    (Finset.univ.filter (fun i => 7 ∣ w i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i : Fin 6, good7 p s (w i)

private lemma orbitGood_of_checkLiftRows {p inv7 invp a0 a1 a2 a3 a4 a5 : ℕ}
    (hp : Nat.Prime p) (hp7 : p ≠ 7)
    (hinv7 : (7 * inv7) % p = 1) (hinvp : (p * invp) % 7 = 1)
    (S : List ℕ) (hok : checkLiftRows (buildSRows p inv7 invp a0 a1 a2 a3 a4 a5 S) = true) :
    OrbitGood p [a0, a1, a2, a3, a4, a5] := by
  refine ⟨rfl, fun w hw hcard1 hcard2 => ?_⟩
  have hnot_all012 : ¬ (7 ∣ w 0 ∧ 7 ∣ w 1 ∧ 7 ∣ w 2) := by
    rintro ⟨h0, h1, h2⟩
    have hsub : ({0, 1, 2} : Finset (Fin 6)) ⊆ Finset.univ.filter (fun i => 7 ∣ w i) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx with rfl | rfl | rfl <;> assumption
    have hc := Finset.card_le_card hsub
    have h3 : ({0, 1, 2} : Finset (Fin 6)).card = 3 := by decide
    omega
  have hex_j0 : ∃ j0 : Fin 6, ¬ 7 ∣ w j0 ∧
      ((j0 = 0) ∨ (j0 = 1 ∧ 7 ∣ w 0) ∨ (j0 = 2 ∧ 7 ∣ w 0 ∧ 7 ∣ w 1)) := by
    by_cases h0 : 7 ∣ w 0
    · by_cases h1 : 7 ∣ w 1
      · exact ⟨2, fun h2 => hnot_all012 ⟨h0, h1, h2⟩, Or.inr (Or.inr ⟨rfl, h0, h1⟩)⟩
      · exact ⟨1, h1, Or.inr (Or.inl ⟨rfl, h0⟩)⟩
    · exact ⟨0, h0, Or.inl rfl⟩
  obtain ⟨j0, hj0_not7, hj0_case⟩ := hex_j0
  obtain ⟨V, hVp, hV7⟩ := exists_scale_mod7 hp hp7 hinv7 hinvp hj0_not7
  have hV_not7 : ¬ 7 ∣ V := by
    intro hdvd
    have h0 : (V * w j0) % 7 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hdvd _)
    rw [hV7] at h0; omega
  let w' : Fin 6 → ℕ := fun i => V * w i
  have hw'_p : ∀ i : Fin 6, w' i % p = [a0, a1, a2, a3, a4, a5][i.val]'(by simpa using i.isLt) := fun i => by
    dsimp [w']; rw [Nat.mul_mod, hVp, one_mul, Nat.mod_mod, hw i]
  have hw'_7_iff : ∀ i : Fin 6, (w' i % 7 = 0) ↔ 7 ∣ w i := fun i => by
    rw [← Nat.dvd_iff_mod_eq_zero]
    dsimp [w']
    exact ⟨fun hdvd => ((by norm_num : Nat.Prime 7).dvd_mul.mp hdvd).resolve_left hV_not7,
           fun hdvd => dvd_mul_of_dvd_right hdvd V⟩
  have hsum_eq :
      (if w' 0 % 7 = 0 then 1 else 0) + (if w' 1 % 7 = 0 then 1 else 0) +
      (if w' 2 % 7 = 0 then 1 else 0) + (if w' 3 % 7 = 0 then 1 else 0) +
      (if w' 4 % 7 = 0 then 1 else 0) + (if w' 5 % 7 = 0 then 1 else 0) =
      (Finset.univ.filter (fun i => 7 ∣ w i)).card := by
    rw [Finset.card_filter]
    have h6 : ∑ i : Fin 6, (if 7 ∣ w i then 1 else 0) =
        (if 7 ∣ w 0 then 1 else 0) + (if 7 ∣ w 1 then 1 else 0) +
        (if 7 ∣ w 2 then 1 else 0) + (if 7 ∣ w 3 then 1 else 0) +
        (if 7 ∣ w 4 then 1 else 0) + (if 7 ∣ w 5 then 1 else 0) := by
      rw [Fin.sum_univ_six]
    rw [h6]
    simp only [hw'_7_iff]
  have hnorm : w' 0 % 7 = 1 ∨ (w' 0 % 7 = 0 ∧ w' 1 % 7 = 1) ∨ (w' 0 % 7 = 0 ∧ w' 1 % 7 = 0 ∧ w' 2 % 7 = 1) := by
    rcases hj0_case with rfl | ⟨rfl, h0⟩ | ⟨rfl, h0, h1⟩
    · exact Or.inl hV7
    · exact Or.inr (Or.inl ⟨(hw'_7_iff 0).mpr h0, hV7⟩)
    · exact Or.inr (Or.inr ⟨(hw'_7_iff 0).mpr h0, (hw'_7_iff 1).mpr h1, hV7⟩)
  obtain ⟨r, hr_mem, hg0, hg1, hg2, hg3, hc45⟩ :=
    checkLiftRows_spec hok (w' 0 % 7) (w' 1 % 7) (w' 2 % 7) (w' 3 % 7) (w' 4 % 7) (w' 5 % 7)
      (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
      (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
      hnorm (by omega) (by omega)
  obtain ⟨s, _, r0, r1, r2, r3, r45⟩ := mem_buildSRows_spec hr_mem
  rw [r0] at hg0; rw [r1] at hg1; rw [r2] at hg2; rw [r3] at hg3; rw [r45] at hc45
  obtain ⟨hg4, hg5⟩ := mkCov45_spec (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    (goodB7_lt p inv7 invp s a5) hc45
  refine ⟨s * V, fun i => ?_⟩
  have hcrt : good7 p s (w' i) := by
    rw [← good7_mod_iff, crtVal_spec hp hp7 hinv7 hinvp (w' i), hw'_p i]
    fin_cases i
    · exact goodB7_spec (Nat.mod_lt _ (by omega)) hg0
    · exact goodB7_spec (Nat.mod_lt _ (by omega)) hg1
    · exact goodB7_spec (Nat.mod_lt _ (by omega)) hg2
    · exact goodB7_spec (Nat.mod_lt _ (by omega)) hg3
    · exact goodB7_spec (Nat.mod_lt _ (by omega)) hg4
    · exact goodB7_spec (Nat.mod_lt _ (by omega)) hg5
  simpa [good7, w', mul_assoc] using hcrt

private lemma neg_mod7p_modp {p x : ℕ} (hp : 0 < p) (hndvd : ¬ p ∣ x) :
    (7 * p - x % (7 * p)) % p = p - x % p := by
  have hmod_y : (x % (7 * p)) % p = x % p := Nat.mod_mod_of_dvd x (dvd_mul_left p 7)
  have hr_pos : 0 < x % p := Nat.pos_of_ne_zero fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
  have hr_lt : x % p < p := Nat.mod_lt _ hp
  have hlt : x % (7 * p) < 7 * p := Nat.mod_lt _ (Nat.mul_pos (by omega) hp)
  have hdiv_lt : (x % (7 * p)) / p < 7 := by
    have hlt' : x % (7 * p) < p * 7 := by linarith
    exact Nat.div_lt_of_lt_mul hlt'
  have hdiv := Nat.div_add_mod (x % (7 * p)) p
  rw [hmod_y] at hdiv
  have hrew_z : (((7 * p - x % (7 * p)) : ℕ) : ℤ) =
      ((((p - x % p) + p * (7 - ((x % (7 * p)) / p + 1))) : ℕ) : ℤ) := by
    have hdiv_z : (p : ℤ) * (((x % (7 * p)) / p : ℕ) : ℤ) + ((x % p : ℕ) : ℤ) = ((x % (7 * p) : ℕ) : ℤ) := by
      exact_mod_cast hdiv
    have h1 : (((7 * p - x % (7 * p)) : ℕ) : ℤ) = 7 * (p : ℤ) - ((x % (7 * p) : ℕ) : ℤ) := by
      rw [Nat.cast_sub hlt.le, Nat.cast_mul]; norm_num
    have h2 : ((((p - x % p) + p * (7 - ((x % (7 * p)) / p + 1))) : ℕ) : ℤ) =
        ((p : ℤ) - ((x % p : ℕ) : ℤ)) + (p : ℤ) * (7 - (((x % (7 * p)) / p : ℕ) : ℤ) - 1) := by
      have hsub : ((7 - ((x % (7 * p)) / p + 1) : ℕ) : ℤ) = 7 - (((x % (7 * p)) / p + 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub hdiv_lt]; norm_num
      rw [Nat.cast_add, Nat.cast_sub hr_lt.le, Nat.cast_mul, hsub, Nat.cast_add, Nat.cast_one]
      ring
    rw [h1, h2]
    linarith
  have hrew : 7 * p - x % (7 * p) = (p - x % p) + p * (7 - ((x % (7 * p)) / p + 1)) :=
    Int.ofNat.inj hrew_z
  rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private lemma prime_sieve_of_certs {p m depth : ℕ} (hp : Nat.Prime p) (hp13 : 13 ≤ p)
    (hm : m = (p - 1) / 2) (hpow : m < 1 <<< depth)
    (bm : BMap) (orbits : List (List ℕ)) (cert : ModPCert)
    (hbm : checkBMapRange p m bm depth 0 = true)
    (hcert_nk : cert.isKids = false)
    (hcert : checkModP p m (bm.get 0) orbits 5 1 ((1 <<< m) - 1) [1] 0 0 cert = true)
    (horbits : ∀ oi (hoi : oi < orbits.length), OrbitGood p (orbits[oi]'hoi)) :
    ∀ x : Fin 6 → ℕ, (∀ i, ¬ p ∣ x i) →
      1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
      (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
      ∃ s : ℕ, ∀ i, p ≤ s * x i % (7 * p) ∧ s * x i % (7 * p) ≤ 6 * p := by
  intro x hndvd h7lo h7hi
  have hp7 : p ≠ 7 := by omega
  obtain ⟨U, hUx0, hU7⟩ := exists_unit_mod_p hp hp7 (hndvd 0)
  have hU_notp : ¬ p ∣ U := by
    intro hdvd
    have h0 : (U * x 0) % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hdvd _)
    rw [hUx0] at h0; omega
  let y : Fin 6 → ℕ := fun i => U * x i
  have hy_notp : ∀ i, ¬ p ∣ y i := fun i hdvd =>
    (hp.dvd_mul.mp hdvd).elim hU_notp (hndvd i)
  have hy_7_iff : ∀ i, 7 ∣ y i ↔ 7 ∣ x i := fun i =>
    ⟨fun hdvd => ((by norm_num : Nat.Prime 7).dvd_mul.mp hdvd).resolve_left hU7,
     fun hdvd => dvd_mul_of_dvd_right hdvd U⟩
  let z : Fin 6 → ℕ := fun i =>
    if y i % p ≤ p / 2 then y i % (7 * p) else 7 * p - y i % (7 * p)
  have hz_good : ∀ s i, good7 p s (z i) → good7 p s (y i) := by
    intro s i hg
    dsimp [z] at hg
    split_ifs at hg
    · exact (good7_mod_iff p s (y i)).mp hg
    · apply good7_neg_mod hp.pos _ hg
      intro hdvd
      exact hy_notp i (dvd_trans (dvd_mul_left p 7) hdvd)
  have hz_modp : ∀ i, z i % p = foldP p (y i) := by
    intro i
    dsimp [z, foldP]
    by_cases h1 : y i % p ≤ p / 2
    · rw [if_pos h1, if_pos (Nat.ble_eq.mpr h1)]
      exact Nat.mod_mod_of_dvd (y i) (dvd_mul_left p 7)
    · rw [if_neg h1, if_neg (by rw [ble_eq_false h1]; decide)]
      exact neg_mod7p_modp hp.pos (hy_notp i)
  have hz_7_iff : ∀ i, 7 ∣ z i ↔ 7 ∣ x i := by
    intro i
    rw [← hy_7_iff i]
    dsimp [z]
    have hd7 : (y i % (7 * p)) % 7 = y i % 7 := Nat.mod_mod_of_dvd (y i) (dvd_mul_right 7 p)
    split_ifs
    · simp only [Nat.dvd_iff_mod_eq_zero, hd7]
    · have hlt : y i % (7 * p) < 7 * p := Nat.mod_lt _ (Nat.mul_pos (by omega) hp.pos)
      constructor
      · intro hdvd
        have h1 : 7 ∣ (7 * p - y i % (7 * p)) + y i % (7 * p) := by
          rw [Nat.sub_add_cancel hlt.le]; exact dvd_mul_right 7 p
        have h2 : 7 ∣ y i % (7 * p) := (Nat.dvd_add_right hdvd).mp h1
        rw [Nat.dvd_iff_mod_eq_zero, hd7] at h2
        exact Nat.dvd_of_mod_eq_zero h2
      · intro hdvd
        have h2 : 7 ∣ y i % (7 * p) := by
          rw [Nat.dvd_iff_mod_eq_zero, hd7]; exact Nat.mod_eq_zero_of_dvd hdvd
        exact Nat.dvd_sub (dvd_mul_right 7 p) h2
  let a : Fin 6 → ℕ := fun i => z i % p
  have ha0 : a 0 = 1 := by
    dsimp [a]; rw [hz_modp 0]; dsimp [foldP, y]
    rw [hUx0, Nat.ble_eq.mpr (by omega)]; rfl
  have ha_lo : ∀ i, 1 ≤ a i := by
    intro i
    dsimp [a]; rw [hz_modp i]; dsimp [foldP]
    have hr_pos : 0 < y i % p := Nat.pos_of_ne_zero fun h0 => hy_notp i (Nat.dvd_of_mod_eq_zero h0)
    have hr_lt : y i % p < p := Nat.mod_lt _ hp.pos
    split_ifs <;> omega
  have ha_hi : ∀ i, a i ≤ m := by
    intro i
    dsimp [a]; rw [hz_modp i]; dsimp [foldP]
    have hodd : p % 2 = 1 := by
      have := hp.eq_two_or_odd
      omega
    split_ifs with h1
    · have := Nat.ble_eq.mp h1; omega
    · have hgt : p / 2 < y i % p := by
        by_contra hle; exact h1 (Nat.ble_eq.mpr (by omega))
      omega
  have hgetB : ∀ s x0, 1 ≤ s → s ≤ m → 1 ≤ x0 → x0 ≤ m → (bm.get 0 s).testBit (x0 - 1) = false →
      p ≤ 7 * ((s * x0) % p) ∧ 7 * ((s * x0) % p) ≤ 6 * p := by
    intro s x0 hs1 hsm hx1 hxm hf
    have hbm_eq := checkBMapRange_spec p m bm depth 0 s hbm (Nat.zero_le s) (by omega) hs1 hsm
    rw [hbm_eq] at hf
    exact badMaskPAux_spec p s m 0 x0 hx1 hxm hf
  have hC0 : ({0} : Finset (Fin 6)).val.map a = ([1] : Multiset ℕ) := by
    simp [ha0]
  have hC_bit : ∀ c ∈ ({0} : Finset (Fin 6)), (1 : ℕ).testBit (a c - 1) = true := by
    intro c hc; rw [Finset.mem_singleton.mp hc, ha0]; rfl
  have hR_bit : ∀ r ∈ Finset.univ \ ({0} : Finset (Fin 6)), ((1 <<< m) - 1).testBit (a r - 1) = true := by
    intro r _
    have hlt : a r - 1 < m := by have := ha_lo r; have := ha_hi r; omega
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hlt
  have hcard0 : (Finset.univ \ ({0} : Finset (Fin 6))).card = 5 := by decide
  have hres := checkModP_sound p m (bm.get 0) orbits hgetB a ha_lo ha_hi cert
    5 1 ((1 <<< m) - 1) [1] 0 0 {0} hC0 hC_bit hR_bit hcert
  rw [hcert_nk] at hres
  simp only [Bool.false_eq_true, ↓reduceIte] at hres
  rcases hres hcard0 with ⟨s, hs1, hsm, hgoodP⟩ | ⟨u, oi, hu1, hup, hoi, hms⟩
  · refine ⟨7 * s * U, fun i => ?_⟩
    have hg : good7 p (7 * s) (z i) := by
      apply good7_of_goodP
      have hmod : (s * z i) % p = (s * a i) % p := by
        dsimp [a]; rw [Nat.mul_mod s (z i) p, Nat.mul_mod s (z i % p) p, Nat.mod_mod]
      rw [hmod]
      exact hgoodP i
    have hgy := hz_good (7 * s) i hg
    simpa [good7, y, mul_assoc] using hgy
  · rw [listGetD_eq_getElem orbits oi hoi] at hms
    obtain ⟨horb_len, σ, hσ⟩ := exists_perm_fin6_of_multiset_eq hms
    have hu_notp : ¬ p ∣ u := fun hdvd => by have := Nat.le_of_dvd (by omega) hdvd; omega
    let U2 : ℕ := if 7 ∣ u then u + p else u
    have hU2_modp : U2 % p = u % p := by
      dsimp [U2]; split_ifs
      · rw [Nat.add_mod_right]
      · rfl
    have hU2_not7 : ¬ 7 ∣ U2 := by
      dsimp [U2]; split_ifs with h7u
      · intro hdvd
        have hp_dvd : 7 ∣ p := (Nat.dvd_add_right h7u).mp hdvd
        rcases (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 7) hp).mp hp_dvd with rfl
        exact hp7 rfl
      · exact h7u
    have hU2_notp : ¬ p ∣ U2 := by
      intro hdvd; rw [Nat.dvd_iff_mod_eq_zero, hU2_modp] at hdvd
      exact hu_notp (Nat.dvd_of_mod_eq_zero hdvd)
    let y2 : Fin 6 → ℕ := fun i => U2 * z (σ i)
    have hy2_notp : ∀ i, ¬ p ∣ y2 i := fun i hdvd => by
      rcases hp.dvd_mul.mp hdvd with h1 | h2
      · exact hU2_notp h1
      · have h0 : a (σ i) = 0 := Nat.mod_eq_zero_of_dvd h2
        have := ha_lo (σ i); omega
    let w : Fin 6 → ℕ := fun i =>
      if y2 i % p ≤ p / 2 then y2 i % (7 * p) else 7 * p - y2 i % (7 * p)
    have hw_modp : ∀ i : Fin 6, w i % p = (orbits[oi]'hoi)[i.val]'(by omega) := by
      intro i
      have h1 : w i % p = foldP p (y2 i) := by
        dsimp [w, foldP]
        by_cases hc1 : y2 i % p ≤ p / 2
        · rw [if_pos hc1, if_pos (Nat.ble_eq.mpr hc1)]
          exact Nat.mod_mod_of_dvd (y2 i) (dvd_mul_left p 7)
        · rw [if_neg hc1, if_neg (by rw [ble_eq_false hc1]; decide)]
          exact neg_mod7p_modp hp.pos (hy2_notp i)
      have h2 : y2 i % p = (u * a (σ i)) % p := by
        dsimp [y2, a]
        rw [Nat.mul_mod U2 (z (σ i)) p, hU2_modp, Nat.mul_mod u (z (σ i) % p) p, Nat.mod_mod]
      rw [h1]; dsimp [foldP]; rw [h2]; exact hσ i
    have hw_7_iff : ∀ i : Fin 6, 7 ∣ w i ↔ 7 ∣ x (σ i) := by
      intro i
      have hy2_7 : 7 ∣ y2 i ↔ 7 ∣ x (σ i) := by
        rw [← hz_7_iff (σ i)]
        exact ⟨fun hdvd => ((by norm_num : Nat.Prime 7).dvd_mul.mp hdvd).resolve_left hU2_not7,
               fun hdvd => dvd_mul_of_dvd_right hdvd U2⟩
      rw [← hy2_7]
      dsimp [w]
      have hd7 : (y2 i % (7 * p)) % 7 = y2 i % 7 := Nat.mod_mod_of_dvd (y2 i) (dvd_mul_right 7 p)
      split_ifs
      · simp only [Nat.dvd_iff_mod_eq_zero, hd7]
      · have hlt : y2 i % (7 * p) < 7 * p := Nat.mod_lt _ (Nat.mul_pos (by omega) hp.pos)
        constructor
        · intro hdvd
          have h1 : 7 ∣ (7 * p - y2 i % (7 * p)) + y2 i % (7 * p) := by
            rw [Nat.sub_add_cancel hlt.le]; exact dvd_mul_right 7 p
          have h2 : 7 ∣ y2 i % (7 * p) := (Nat.dvd_add_right hdvd).mp h1
          rw [Nat.dvd_iff_mod_eq_zero, hd7] at h2
          exact Nat.dvd_of_mod_eq_zero h2
        · intro hdvd
          have h2 : 7 ∣ y2 i % (7 * p) := by
            rw [Nat.dvd_iff_mod_eq_zero, hd7]; exact Nat.mod_eq_zero_of_dvd hdvd
          exact Nat.dvd_sub (dvd_mul_right 7 p) h2
    have hcard_eq : (Finset.univ.filter (fun i => 7 ∣ w i)).card =
        (Finset.univ.filter (fun i => 7 ∣ x i)).card := by
      refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact (hw_7_iff i).mp hi
      · intro i _ j _ hij; exact σ.injective hij
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hw_7_iff _).mpr (by simpa using hj)⟩, by simp⟩
    obtain ⟨_, horb_fn⟩ := horbits oi hoi
    obtain ⟨s, hs_good⟩ := horb_fn w hw_modp (by omega) (by omega)
    refine ⟨s * U2 * U, fun i => ?_⟩
    have hg_w : good7 p s (w (σ.symm i)) := hs_good (σ.symm i)
    have hg_y2 : good7 p s (y2 (σ.symm i)) := by
      dsimp [w] at hg_w
      split_ifs at hg_w
      · exact (good7_mod_iff p s _).mp hg_w
      · apply good7_neg_mod hp.pos _ hg_w
        intro hdvd
        exact hy2_notp (σ.symm i) (dvd_trans (dvd_mul_left p 7) hdvd)
    have hg_z : good7 p (s * U2) (z i) := by
      simpa [good7, y2, mul_assoc] using hg_y2
    have hg_y := hz_good (s * U2) i hg_z
    simpa [good7, y, mul_assoc] using hg_y

/- Reading the integer encodings only produces candidate certificates.
   The soundness lemmas use the results of checking those candidates. -/

structure BitReader where
  current : ℕ
  available : ℕ
  remaining : List ℕ

def splitExact : ℕ → ℕ → List ℕ → List ℕ
  | 0, x, acc => x :: acc
  | d + 1, x, acc =>
    let shift := 60 <<< d
    let low := x &&& ((1 <<< shift) - 1)
    splitExact d low (splitExact d (x >>> shift) acc)

def splitChunks : ℕ → ℕ → List ℕ
  | 0, x => [x]
  | d + 1, x =>
    let shift := 60 <<< d
    let high := x >>> shift
    let low := x &&& ((1 <<< shift) - 1)
    if Nat.beq high 0 then splitChunks d low
    else splitExact d low (splitChunks d high)

def startReader (x : ℕ) : BitReader :=
  match splitChunks 15 x with
  | [] => ⟨0, 0, []⟩
  | w :: ws => ⟨w, 60, ws⟩

def readBits (width : ℕ) (reader : BitReader) : ℕ × BitReader :=
  let mask := (1 <<< width) - 1
  if Nat.ble width reader.available then
    (reader.current &&& mask,
      ⟨reader.current >>> width, reader.available - width, reader.remaining⟩)
  else
    match reader.remaining with
    | [] => (reader.current &&& mask, ⟨0, 0, []⟩)
    | next :: tail =>
      let joined := reader.current ||| (next <<< reader.available)
      (joined &&& mask, ⟨joined >>> width, reader.available + 60 - width, tail⟩)

def readNats (width : ℕ) : ℕ → BitReader → List ℕ × BitReader
  | 0, reader => ([], reader)
  | n + 1, reader =>
    let (a, reader') := readBits width reader
    let (as, tail) := readNats width n reader'
    (a :: as, tail)


def decodeModLeaves (uw oiw H : ℕ) : ℕ → ℕ → BitReader → List (ℕ × ℕ × ℕ) × BitReader
  | 0, _, reader => ([], reader)
  | fuel + 1, a, reader =>
    if H.testBit (a - 1) then
      let (u, r1) := readBits uw reader
      let (o, r2) := readBits oiw r1
      let (tail, r3) := decodeModLeaves uw oiw H fuel (a + 1) r2
      ((a, u, o) :: tail, r3)
    else decodeModLeaves uw oiw H fuel (a + 1) reader

def decodeModChildren (step : ℕ → ℕ → BitReader → ModPCert × BitReader) (chosen H : ℕ) :
    ℕ → ℕ → ℕ → BitReader → ModPCert × BitReader
  | 0, _, _, reader => (.e, reader)
  | fuel + 1, a, allowed, reader =>
    if H.testBit (a - 1) then
      let (child, r1) := step (chosen ||| (1 <<< (a - 1))) allowed reader
      let (siblings, r2) := decodeModChildren step chosen H fuel (a + 1)
        (clearBit allowed (a - 1)) r1
      (.k a child siblings, r2)
    else decodeModChildren step chosen H fuel (a + 1) allowed reader

def decodeModStream (getBad : ℕ → ℕ) (m bw uw oiw : ℕ) :
    ℕ → ℕ → ℕ → BitReader → ModPCert × BitReader
  | 0, _, _, reader => (.e, reader)
  | 1, chosen, allowed, reader =>
    let (len, r1) := readBits 4 reader
    let (times, r2) := readNats bw len r1
    let h := (fusedAll getBad (fun _ => true) chosen times allowed).2
    let (leaves, r3) := decodeModLeaves uw oiw h m 1 r2
    (.x times leaves, r3)
  | k + 2, chosen, allowed, reader =>
    let (header, r1) := readBits 3 reader
    let deg := header >>> 1
    let (times, r2) := readNats bw (deg * (k + 2) + 1) r1
    if Nat.beq (header &&& 1) 0 then (.d deg times, r2)
    else
      let h := (fusedHeavy getBad (fun _ => true) chosen deg times allowed).2
      let (children, r3) :=
        decodeModChildren (decodeModStream getBad m bw uw oiw (k + 1)) chosen h m 1 allowed r2
      (.b deg times children, r3)

/- Large modular certificates are checked in subtrees. The types of the
   intermediate certificates keep the chosen runners and allowed residues. -/

structure ModContext where
  p : ℕ
  m : ℕ
  bad : ℕ → ℕ
  orbits : List (List ℕ)

structure CheckedMod (ctx : ModContext) (k chosen allowed : ℕ) (residues : List ℕ) where
  cert : ModPCert
  proper : cert.isKids = false
  checked : checkModP ctx.p ctx.m ctx.bad ctx.orbits k chosen allowed residues 0 0 cert = true

structure CheckedKids (ctx : ModContext) (k chosen allowed : ℕ) (residues : List ℕ) (H cov : ℕ) where
  cert : ModPCert
  proper : cert.isKids = true
  checked : checkModP ctx.p ctx.m ctx.bad ctx.orbits k chosen allowed residues H cov cert = true

private def CheckedKids.nil {ctx k chosen allowed residues H cov}
    (hc : Nat.beq (H &&& cov) H = true) :
    CheckedKids ctx k chosen allowed residues H cov :=
  ⟨.e, rfl, hc⟩

private def CheckedKids.cons {ctx k chosen allowed residues H cov a}
    (ha : (Nat.ble 1 a && Nat.ble a ctx.m) = true)
    (child : CheckedMod ctx k (chosen ||| (1 <<< (a - 1))) allowed (a :: residues))
    (siblings : CheckedKids ctx k chosen (clearBit allowed (a - 1)) residues H (cov ||| (1 <<< (a - 1)))) :
    CheckedKids ctx k chosen allowed residues H cov :=
  ⟨.k a child.cert siblings.cert, rfl, by
    have ha' : Nat.ble 1 a = true ∧ Nat.ble a ctx.m = true := by
      simpa only [Bool.and_eq_true] using ha
    change ((!child.cert.isKids) && siblings.cert.isKids && Nat.ble 1 a && Nat.ble a ctx.m &&
      checkModP ctx.p ctx.m ctx.bad ctx.orbits k (chosen ||| (1 <<< (a - 1))) allowed
        (a :: residues) 0 0 child.cert &&
      checkModP ctx.p ctx.m ctx.bad ctx.orbits k chosen (clearBit allowed (a - 1))
        residues H (cov ||| (1 <<< (a - 1))) siblings.cert) = true
    rw [child.proper, siblings.proper, ha'.1, ha'.2, child.checked, siblings.checked] <;> rfl⟩

private def CheckedMod.branch {ctx k chosen allowed residues} (deg : ℕ) (S : List ℕ)
    (hg : (Nat.ble deg 3 && Nat.ble 1 (k + 1) && Nat.blt ((k + 1) * deg) (listLen S)) = true)
    (hf : (fusedHeavy ctx.bad (fun s => Nat.ble 1 s && Nat.ble s ctx.m) chosen deg S allowed).1 = true)
    (kids : CheckedKids ctx k chosen allowed residues
      (fusedHeavy ctx.bad (fun s => Nat.ble 1 s && Nat.ble s ctx.m) chosen deg S allowed).2 0) :
    CheckedMod ctx (k + 1) chosen allowed residues :=
  ⟨.b deg S kids.cert, rfl, by
    simp only [checkModP, kids.proper, Bool.true_and, hg, ↓reduceIte, hf,
      Nat.add_sub_cancel, kids.checked]⟩

private def packedModCert (ctx : ModContext) (k chosen allowed bw uw oiw data : ℕ) : ModPCert :=
  (decodeModStream ctx.bad ctx.m bw uw oiw k chosen allowed (startReader data)).1

private def CheckedMod.packed {ctx k chosen allowed residues} (bw uw oiw data : ℕ)
    (hp : (packedModCert ctx k chosen allowed bw uw oiw data).isKids = false)
    (hc : checkModP ctx.p ctx.m ctx.bad ctx.orbits k chosen allowed residues 0 0
      (packedModCert ctx k chosen allowed bw uw oiw data) = true) :
    CheckedMod ctx k chosen allowed residues :=
  ⟨_, hp, hc⟩


private def bm_13 : BMap :=
  .n (.n (.n (.z) (.l 4)) (.n (.l 32) (.l 2))) (.n (.n (.l 1) (.l 16)) (.n (.l 8) (.z)))
private def orbs_13 : List (List ℕ) := [[1, 2, 3, 4, 5, 6]]
private def ctx13 : ModContext := ⟨13, 6, bm_13.get 0, orbs_13⟩

set_option maxRecDepth 8000 in
private lemma hbm_13 : checkBMapRange 13 6 bm_13 3 0 = true := rfl


set_option maxRecDepth 6000 in
private def root13 : CheckedMod ctx13 5 1 63 [1] :=
  CheckedMod.packed 3 4 1
    0xe1a61651
    rfl rfl

private lemma lift_13 {a b c d e f : ℕ} (S : List ℕ)
    (h : checkLiftRows (buildSRows 13 2 6 a b c d e f S) = true) :
    OrbitGood 13 [a,b,c,d,e,f] :=
  orbitGood_of_checkLiftRows (by norm_num) (by omega) rfl rfl S h

private lemma horb_13_0 : OrbitGood 13 [1, 2, 3, 4, 5, 6] :=
  lift_13 [17, 27, 44, 40, 33, 15, 16, 23, 41, 18, 22, 43, 29, 19, 1, 31, 45, 4, 36, 38, 5, 32, 20, 10, 24, 25, 30, 2, 8, 34, 37] rfl

set_option maxRecDepth 16000 in
private lemma sieve_13 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 13 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 13 ≤ s * x i % (7 * 13) ∧ s * x i % (7 * 13) ≤ 6 * 13 := by
  refine prime_sieve_of_certs (p := 13) (m := 6) (depth := 3)
    (by norm_num) (by omega) rfl (by change 6 < 8; omega)
    bm_13 orbs_13 root13.cert hbm_13 root13.proper root13.checked ?_
  intro oi hoi
  have hbound : oi < 1 := by simpa [orbs_13] using hoi
  interval_cases oi
  exacts [horb_13_0]


private def bm_19 : BMap :=
  .n (.n (.n (.n (.z) (.l 80)) (.n (.l 272) (.z))) (.n (.n (.l 257) (.z)) (.n (.l 36) (.z)))) (.n (.n (.n (.l 3) (.l 10)) (.n (.l 136) (.z))) (.n (.n (.l 96) (.z)) (.n (.l 132) (.z))))
private def orbs_19 : List (List ℕ) := [[1, 1, 3, 4, 5, 6], [1, 2, 3, 4, 5, 6], [1, 1, 2, 5, 6, 8], [1, 1, 4, 5, 6, 8], [1, 1, 3, 4, 5, 7], [1, 1, 3, 4, 7, 9], [1, 2, 3, 4, 7, 9], [1, 2, 3, 4, 5, 7], [1, 2, 3, 5, 7, 8]]
private def ctx19 : ModContext := ⟨19, 9, bm_19.get 0, orbs_19⟩

set_option maxRecDepth 8000 in
private lemma hbm_19 : checkBMapRange 19 9 bm_19 4 0 = true := rfl


set_option maxRecDepth 6000 in
private def root19 : CheckedMod ctx19 5 1 511 [1] :=
  CheckedMod.packed 4 5 4
    0x632251729ad0a0d60a8414c0645882525a900a6d70a0414a162f191828b5c54c168a306010323b1544109224563c1200422b28c20e4663416084329344201072a5099
    rfl rfl

private lemma lift_19 {a b c d e f : ℕ} (S : List ℕ)
    (h : checkLiftRows (buildSRows 19 11 3 a b c d e f S) = true) :
    OrbitGood 19 [a,b,c,d,e,f] :=
  orbitGood_of_checkLiftRows (by norm_num) (by omega) rfl rfl S h

private lemma horb_19_0 : OrbitGood 19 [1, 1, 3, 4, 5, 6] :=
  lift_19 [20, 41, 36, 22, 55, 29, 27, 48, 50, 64, 43, 34, 62, 59, 54, 66, 24, 65, 26, 30, 32, 39, 31, 23, 33] rfl

private lemma horb_19_1 : OrbitGood 19 [1, 2, 3, 4, 5, 6] :=
  lift_19 [20, 59, 30, 54, 39, 40, 44, 66, 46, 58, 61, 23, 25, 32, 26, 47, 13, 36, 22, 45, 41, 1, 31, 27, 29, 62, 52] rfl

private lemma horb_19_2 : OrbitGood 19 [1, 1, 2, 5, 6, 8] :=
  lift_19 [20, 22, 55, 54, 60, 51, 62, 59, 58, 48, 43, 33, 34, 23, 44, 29, 41, 26, 40, 50, 45, 24, 27, 30, 46] rfl

private lemma horb_19_3 : OrbitGood 19 [1, 1, 4, 5, 6, 8] :=
  lift_19 [29, 48, 27, 40, 41, 55, 33, 36, 43, 22, 62, 20, 34, 23, 60, 32, 66, 45, 25, 26, 31, 53, 50, 24, 64] rfl

private lemma horb_19_4 : OrbitGood 19 [1, 1, 3, 4, 5, 7] :=
  lift_19 [22, 41, 29, 27, 36, 48, 34, 43, 59, 55, 64, 26, 50, 51, 62, 47, 23, 60, 33, 52, 40, 32, 61] rfl

private lemma horb_19_5 : OrbitGood 19 [1, 1, 3, 4, 7, 9] :=
  lift_19 [20, 29, 41, 22, 39, 61, 34, 45, 27, 50, 30, 64, 54, 48, 23, 66, 62, 53, 37, 26, 58] rfl

private lemma horb_19_6 : OrbitGood 19 [1, 2, 3, 4, 7, 9] :=
  lift_19 [20, 61, 47, 55, 32, 41, 29, 60, 48, 27, 34, 26, 66, 44, 40, 62, 9, 22, 58, 8, 30, 64, 23, 54, 1, 33, 6, 11] rfl

private lemma horb_19_7 : OrbitGood 19 [1, 2, 3, 4, 5, 7] :=
  lift_19 [40, 27, 66, 60, 59, 32, 46, 29, 25, 47, 61, 26, 65, 23, 22, 37, 41, 1, 39, 54, 9, 33, 24, 15, 62, 64, 20] rfl

private lemma horb_19_8 : OrbitGood 19 [1, 2, 3, 5, 7, 8] :=
  lift_19 [40, 23, 66, 47, 25, 52, 59, 32, 41, 27, 61, 45, 22, 60, 20, 31, 30, 24, 53, 2, 33, 3, 50, 43, 62, 4, 36, 55] rfl

set_option maxRecDepth 16000 in
private lemma sieve_19 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 19 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 19 ≤ s * x i % (7 * 19) ∧ s * x i % (7 * 19) ≤ 6 * 19 := by
  refine prime_sieve_of_certs (p := 19) (m := 9) (depth := 4)
    (by norm_num) (by omega) rfl (by change 9 < 16; omega)
    bm_19 orbs_19 root19.cert hbm_19 root19.proper root19.checked ?_
  intro oi hoi
  have hbound : oi < 9 := by simpa [orbs_19] using hoi
  interval_cases oi
  exacts [horb_19_0, horb_19_1, horb_19_2, horb_19_3, horb_19_4, horb_19_5, horb_19_6, horb_19_7, horb_19_8]


private def bm_31 : BMap :=
  .n (.n (.n (.n (.z) (.l 18568)) (.n (.l 16577) (.l 4752))) (.n (.n (.l 24579) (.l 2340)) (.n (.l 17936) (.l 5378)))) (.n (.n (.n (.l 15) (.l 8772)) (.n (.l 6240) (.l 10320))) (.n (.n (.l 1793) (.l 9252)) (.n (.l 4376) (.l 170))))
private def orbs_31 : List (List ℕ) := [[1, 2, 3, 4, 5, 6], [1, 2, 3, 9, 10, 12], [1, 2, 9, 10, 12, 14], [1, 2, 5, 10, 12, 14], [1, 2, 3, 12, 13, 15], [1, 3, 4, 7, 11, 13], [1, 4, 5, 6, 7, 11], [1, 2, 3, 5, 13, 15], [1, 2, 5, 6, 7, 8], [1, 2, 4, 10, 12, 14], [1, 2, 3, 7, 13, 15], [1, 3, 4, 5, 7, 11], [1, 2, 10, 12, 13, 14], [1, 2, 3, 5, 6, 8], [1, 2, 3, 10, 12, 13], [1, 2, 3, 5, 10, 12], [1, 2, 5, 6, 8, 10], [1, 2, 5, 6, 8, 14], [1, 2, 3, 4, 10, 12], [1, 2, 3, 5, 6, 12], [1, 2, 3, 5, 6, 15], [1, 2, 5, 6, 10, 12], [1, 2, 3, 5, 12, 15], [1, 3, 4, 10, 12, 13], [1, 3, 4, 5, 11, 12], [1, 2, 5, 11, 12, 14], [1, 2, 3, 5, 12, 13], [1, 2, 3, 5, 11, 12], [1, 2, 3, 5, 7, 15], [1, 3, 4, 11, 12, 13], [1, 2, 3, 11, 12, 13], [1, 3, 5, 8, 11, 12], [1, 3, 4, 5, 7, 9], [1, 2, 5, 9, 12, 14], [1, 1, 6, 9, 10, 12], [1, 2, 3, 4, 7, 10], [1, 1, 2, 5, 12, 14], [1, 2, 4, 5, 12, 14], [1, 1, 7, 8, 9, 11], [1, 1, 3, 4, 5, 13], [1, 2, 3, 4, 5, 13], [1, 1, 6, 7, 13, 15], [1, 2, 3, 5, 12, 14], [1, 2, 5, 8, 12, 14], [1, 2, 5, 12, 13, 14], [1, 2, 11, 12, 13, 14], [1, 3, 4, 5, 9, 12], [1, 2, 3, 5, 9, 12], [1, 1, 6, 10, 12, 13], [1, 1, 2, 3, 5, 12], [1, 2, 3, 4, 5, 12], [1, 1, 3, 5, 8, 13], [1, 2, 3, 5, 7, 12], [1, 1, 6, 13, 14, 15], [1, 1, 4, 10, 11, 12], [1, 2, 3, 5, 8, 12], [1, 2, 3, 4, 5, 7], [1, 2, 3, 5, 7, 8]]
private def ctx31 : ModContext := ⟨31, 15, bm_31.get 0, orbs_31⟩

set_option maxRecDepth 8000 in
private lemma hbm_31 : checkBMapRange 31 15 bm_31 4 0 = true := rfl


set_option maxRecDepth 6000 in
private def root31 : CheckedMod ctx31 5 1 32767 [1] :=
  CheckedMod.packed 4 5 6
    0xa3be23f498907118c3a1dc3f27e0ec3076e25a9d37a077c5ba3d4f826696d3e0988e1f14d8d33166ecc98b33626b9c2ba3330821db19232b64ac8cf5329ccc88ab40670841d3479ef1df173a5779cb0be8b43e2fd0c8ee871c2f31d68ade1b58bb603f0c7d9a960676b218435862cca1a612043cb1758ff3c4be31cf13021043092171e3cf38e39c71ab8df37e60dd638f32e69c5b99a36081bc038a713e38f9b2491f630c619496c60e30b6c7c2bd785c91d5c2cb185d0dfce50c0706ee5c1c62e2205e0b09c1042905c560d416839b5b09e1bc3b870ce41dabac310863b3f32686bb17b73b5b637c5e6b4df131a7f0d41cdc17364027e1029bd31e412614c7931a081c658d919231f293ce48935c6a8cc1028e97104231c18cf765222e4b98c391198dc461bd8e918270b947b02616308a1078420b0e0dc98038c5c4a0c31461872703a0790f0181c767e68e3dda98334eb5dcf5bf72eea1093b5762651ab3b3267d57d97b48413e8fa42ba3256e89de728c9c139cb65de1bfb0f7479d71a73522ed0bd6c941628146b438c1a8628a1c765de16facf745ad6fad99ab74d67ccb58e96d1fac020bb2fd5dad182f76dee8d9aaf556a96d1c9f931e5d49a8ea1ea2080bc875013460bfa7b8ef1c870b7a6b8ce94870b1a3b8bf16870e9727f41e9dd4bbc2a640c9b94f3c21f42e99d27bc2ad43a9f5503c324dd11a47486b853d0fc432a87840d08d29a3b7854d1354aa9878649cc2e831110f0a4c2b88e500f082c14859080f09ec32a754d0f0c93182d0b3950e12582708c8f0e109830453890e10d81541a801e193058a9
    rfl rfl

private lemma lift_31 {a b c d e f : ℕ} (S : List ℕ)
    (h : checkLiftRows (buildSRows 31 9 5 a b c d e f S) = true) :
    OrbitGood 31 [a,b,c,d,e,f] :=
  orbitGood_of_checkLiftRows (by norm_num) (by omega) rfl rfl S h

private lemma horb_31_0 : OrbitGood 31 [1, 2, 3, 4, 5, 6] :=
  lift_31 [33, 97, 94, 89, 34, 67, 103, 106, 39, 88, 80, 108, 36, 44, 99, 87, 57, 92, 104, 11, 68, 40, 66, 46, 83, 32] rfl

private lemma horb_31_1 : OrbitGood 31 [1, 2, 3, 9, 10, 12] :=
  lift_31 [33, 73, 108, 106, 80, 104, 74, 99, 64, 50, 32, 76, 45, 66, 36, 97, 59, 67, 34, 43, 39, 82, 48, 37] rfl

private lemma horb_31_2 : OrbitGood 31 [1, 2, 9, 10, 12, 14] :=
  lift_31 [53, 99, 46, 87, 36, 108, 67, 40, 97, 102, 37, 57, 50, 33, 44, 61, 39, 32, 45, 85, 1, 34, 71, 59] rfl

private lemma horb_31_3 : OrbitGood 31 [1, 2, 5, 10, 12, 14] :=
  lift_31 [39, 80, 108, 67, 32, 74, 81, 73, 46, 101, 88, 60, 104, 51, 47, 99, 38, 87, 36, 68, 41, 89, 45] rfl

private lemma horb_31_4 : OrbitGood 31 [1, 2, 3, 12, 13, 15] :=
  lift_31 [33, 73, 108, 46, 50, 102, 74, 82, 75, 40, 101, 43, 97, 107, 68, 89, 39, 78, 2, 57, 76, 52, 11, 34, 36, 54] rfl

private lemma horb_31_5 : OrbitGood 31 [1, 3, 4, 7, 11, 13] :=
  lift_31 [51, 37, 54, 71, 33, 72, 40, 68, 61, 44, 79, 101, 43, 92, 67, 45, 87, 64, 73, 39, 104, 36, 9] rfl

private lemma horb_31_6 : OrbitGood 31 [1, 4, 5, 6, 7, 11] :=
  lift_31 [39, 53, 94, 67, 85, 57, 37, 68, 92, 86, 51, 61, 72, 99, 44, 58, 89, 104, 60, 71, 50, 27, 32, 46, 34] rfl

private lemma horb_31_7 : OrbitGood 31 [1, 2, 3, 5, 13, 15] :=
  lift_31 [33, 46, 97, 94, 74, 68, 43, 66, 64, 40, 103, 101, 36, 82, 95, 89, 37, 81, 32, 85, 73, 71, 29, 45] rfl

private lemma horb_31_8 : OrbitGood 31 [1, 2, 5, 6, 7, 8] :=
  lift_31 [32, 82, 101, 67, 46, 106, 61, 104, 88, 108, 94, 80, 78, 99, 87, 74, 33, 38, 52, 57, 36, 58, 2, 41] rfl

private lemma horb_31_9 : OrbitGood 31 [1, 2, 4, 10, 12, 14] :=
  lift_31 [39, 108, 80, 53, 67, 36, 46, 97, 85, 102, 50, 32, 75, 57, 61, 43, 74, 89, 87, 95, 60, 106, 4] rfl

private lemma horb_31_10 : OrbitGood 31 [1, 2, 3, 7, 13, 15] :=
  lift_31 [33, 46, 74, 104, 73, 39, 95, 101, 67, 51, 36, 66, 97, 81, 57, 34, 40, 54, 82, 47, 65, 1, 15, 5, 50] rfl

private lemma horb_31_11 : OrbitGood 31 [1, 3, 4, 5, 7, 11] :=
  lift_31 [66, 71, 57, 54, 81, 43, 74, 45, 53, 41, 61, 44, 92, 67, 32, 36, 106, 68, 37, 64, 47, 69, 1, 86, 2, 40] rfl

private lemma horb_31_12 : OrbitGood 31 [1, 2, 10, 12, 13, 14] :=
  lift_31 [46, 82, 89, 101, 74, 94, 81, 80, 108, 67, 73, 85, 78, 104, 88, 60, 102, 87, 54, 4, 11, 100, 64] rfl

private lemma horb_31_13 : OrbitGood 31 [1, 2, 3, 5, 6, 8] :=
  lift_31 [33, 32, 82, 97, 99, 57, 94, 88, 66, 108, 67, 95, 36, 43, 37, 80, 89, 69, 40, 39, 55, 8, 46, 52] rfl

private lemma horb_31_14 : OrbitGood 31 [1, 2, 3, 10, 12, 13] :=
  lift_31 [33, 106, 82, 108, 81, 97, 32, 43, 34, 40, 39, 38, 67, 72, 46, 37, 101, 36, 45, 102, 2, 58, 50, 6, 44] rfl

private lemma horb_31_15 : OrbitGood 31 [1, 2, 3, 5, 10, 12] :=
  lift_31 [66, 80, 108, 97, 106, 32, 81, 34, 87, 74, 104, 40, 67, 39, 101, 47, 46, 50, 44, 72, 11, 58, 2] rfl

private lemma horb_31_16 : OrbitGood 31 [1, 2, 5, 6, 8, 10] :=
  lift_31 [32, 46, 60, 94, 67, 99, 87, 101, 80, 78, 38, 106, 88, 36, 34, 39, 108, 37, 57, 82, 107, 59, 40, 52] rfl

private lemma horb_31_17 : OrbitGood 31 [1, 2, 5, 6, 8, 14] :=
  lift_31 [32, 87, 66, 106, 88, 67, 80, 108, 99, 37, 89, 101, 94, 53, 79, 51, 39, 104, 40, 102, 44, 38, 12] rfl

private lemma horb_31_18 : OrbitGood 31 [1, 2, 3, 4, 10, 12] :=
  lift_31 [33, 106, 82, 108, 40, 67, 39, 102, 88, 32, 74, 47, 75, 36, 48, 73, 95, 101, 37, 46, 11, 51, 8] rfl

private lemma horb_31_19 : OrbitGood 31 [1, 2, 3, 5, 6, 12] :=
  lift_31 [40, 57, 94, 97, 34, 66, 82, 108, 52, 67, 44, 106, 32, 43, 64, 99, 100, 46, 33, 45, 47, 15, 55] rfl

private lemma horb_31_20 : OrbitGood 31 [1, 2, 3, 5, 6, 15] :=
  lift_31 [33, 32, 87, 67, 94, 88, 66, 106, 95, 97, 57, 46, 99, 68, 51, 108, 74, 36, 40, 104, 16, 60, 34, 80] rfl

private lemma horb_31_21 : OrbitGood 31 [1, 2, 5, 6, 10, 12] :=
  lift_31 [32, 46, 36, 99, 87, 67, 53, 37, 47, 104, 57, 97, 51, 50, 44, 40, 79, 45, 108, 52, 88, 12, 16, 33] rfl

private lemma horb_31_22 : OrbitGood 31 [1, 2, 3, 5, 12, 15] :=
  lift_31 [40, 97, 57, 108, 46, 74, 99, 36, 82, 64, 47, 32, 68, 88, 106, 67, 94, 44, 73, 39, 11, 103, 90] rfl

private lemma horb_31_23 : OrbitGood 31 [1, 3, 4, 10, 12, 13] :=
  lift_31 [51, 74, 67, 73, 95, 50, 46, 64, 33, 36, 94, 57, 37, 44, 52, 78, 43, 54, 47, 48, 75, 4, 68] rfl

private lemma horb_31_24 : OrbitGood 31 [1, 3, 4, 5, 11, 12] :=
  lift_31 [66, 57, 71, 43, 92, 32, 50, 41, 74, 78, 53, 81, 102, 34, 44, 48, 51, 36, 80, 20, 89, 33, 54, 37] rfl

private lemma horb_31_25 : OrbitGood 31 [1, 2, 5, 11, 12, 14] :=
  lift_31 [32, 101, 80, 53, 67, 89, 108, 81, 46, 102, 39, 74, 87, 94, 50, 52, 95, 36, 104, 61, 40, 59] rfl

private lemma horb_31_26 : OrbitGood 31 [1, 2, 3, 5, 12, 13] :=
  lift_31 [73, 99, 43, 32, 74, 46, 68, 108, 40, 82, 76, 37, 104, 57, 36, 33, 94, 50, 47, 97, 45, 58] rfl

private lemma horb_31_27 : OrbitGood 31 [1, 2, 3, 5, 11, 12] :=
  lift_31 [40, 89, 97, 108, 50, 94, 74, 102, 46, 65, 80, 32, 81, 73, 99, 33, 52, 61, 39, 88, 13, 103, 38, 43] rfl

private lemma horb_31_28 : OrbitGood 31 [1, 2, 3, 5, 7, 15] :=
  lift_31 [40, 101, 97, 66, 39, 57, 36, 37, 99, 82, 58, 64, 108, 88, 73, 68, 32, 75, 47, 46, 33, 2, 44, 5] rfl

private lemma horb_31_29 : OrbitGood 31 [1, 3, 4, 11, 12, 13] :=
  lift_31 [51, 74, 97, 43, 92, 50, 71, 32, 104, 81, 82, 60, 39, 67, 73, 61, 94, 34, 47, 58, 2, 76, 11, 36] rfl

private lemma horb_31_30 : OrbitGood 31 [1, 2, 3, 11, 12, 13] :=
  lift_31 [33, 106, 73, 104, 32, 74, 51, 94, 97, 81, 61, 67, 87, 39, 46, 54, 53, 96, 4, 102, 99, 45, 103, 16] rfl

private lemma horb_31_31 : OrbitGood 31 [1, 3, 5, 8, 11, 12] :=
  lift_31 [50, 57, 92, 64, 43, 55, 71, 41, 85, 95, 67, 74, 32, 80, 106, 97, 96, 69, 39, 51, 44, 76] rfl

private lemma horb_31_32 : OrbitGood 31 [1, 3, 4, 5, 7, 9] :=
  lift_31 [51, 37, 88, 97, 76, 47, 78, 82, 92, 36, 50, 32, 81, 106, 89, 108, 80, 43, 18, 53, 38, 44, 46, 61] rfl

private lemma horb_31_33 : OrbitGood 31 [1, 2, 5, 9, 12, 14] :=
  lift_31 [32, 89, 66, 43, 80, 53, 108, 45, 101, 74, 71, 104, 47, 50, 97, 39, 78, 92, 51, 34, 40, 36, 41, 5, 46] rfl

private lemma horb_31_34 : OrbitGood 31 [1, 1, 6, 9, 10, 12] :=
  lift_31 [32, 95, 88, 81, 57, 71, 50, 64, 40, 87, 90, 86, 38, 89, 53, 48, 107, 68, 44, 75, 80, 94] rfl

private lemma horb_31_35 : OrbitGood 31 [1, 2, 3, 4, 7, 10] :=
  lift_31 [33, 82, 106, 39, 108, 74, 97, 88, 47, 87, 102, 73, 66, 78, 36, 89, 67, 104, 51, 46, 64, 18, 41] rfl

private lemma horb_31_36 : OrbitGood 31 [1, 1, 2, 5, 12, 14] :=
  lift_31 [32, 101, 44, 61, 80, 67, 52, 36, 103, 71, 99, 37, 87, 41, 83, 68, 94, 57, 38, 72, 74, 39] rfl

private lemma horb_31_37 : OrbitGood 31 [1, 2, 4, 5, 12, 14] :=
  lift_31 [39, 94, 53, 104, 41, 67, 66, 108, 88, 40, 74, 32, 71, 43, 99, 103, 87, 81, 73, 47, 46, 106, 37] rfl

private lemma horb_31_38 : OrbitGood 31 [1, 1, 7, 8, 9, 11] :=
  lift_31 [37, 68, 54, 51, 33, 58, 47, 44, 100, 107, 71, 61, 69, 94, 38, 40, 86, 36, 32, 72, 75, 46] rfl

private lemma horb_31_39 : OrbitGood 31 [1, 1, 3, 4, 5, 13] :=
  lift_31 [33, 54, 58, 68, 37, 89, 107, 76, 73, 82, 104, 79, 85, 74, 90, 92, 50, 64, 72, 34, 32, 57, 40] rfl

private lemma horb_31_40 : OrbitGood 31 [1, 2, 3, 4, 5, 13] :=
  lift_31 [33, 108, 87, 32, 97, 74, 82, 95, 88, 54, 57, 66, 104, 90, 39, 40, 101, 38, 43, 34, 11, 53, 41, 73] rfl

private lemma horb_31_41 : OrbitGood 31 [1, 1, 6, 7, 13, 15] :=
  lift_31 [32, 80, 81, 88, 87, 36, 85, 94, 69, 48, 64, 38, 74, 50, 103, 95, 61, 60, 53, 47, 76, 51] rfl

private lemma horb_31_42 : OrbitGood 31 [1, 2, 3, 5, 12, 14] :=
  lift_31 [40, 104, 73, 89, 108, 66, 67, 88, 32, 101, 57, 74, 34, 95, 81, 39, 94, 36, 99, 48, 46, 43, 38, 33] rfl

private lemma horb_31_43 : OrbitGood 31 [1, 2, 5, 8, 12, 14] :=
  lift_31 [32, 89, 80, 67, 108, 66, 53, 47, 43, 104, 50, 97, 106, 61, 88, 99, 46, 75, 85, 74, 58, 82, 38] rfl

private lemma horb_31_44 : OrbitGood 31 [1, 2, 5, 12, 13, 14] :=
  lift_31 [32, 74, 87, 80, 108, 101, 81, 53, 46, 85, 94, 50, 89, 102, 82, 43, 60, 96, 69, 51, 104, 37, 4, 34, 38] rfl

private lemma horb_31_45 : OrbitGood 31 [1, 2, 11, 12, 13, 14] :=
  lift_31 [39, 106, 32, 104, 94, 73, 75, 69, 80, 37, 101, 108, 66, 68, 76, 74, 36, 87, 59, 46, 67, 25, 41, 99] rfl

private lemma horb_31_46 : OrbitGood 31 [1, 3, 4, 5, 9, 12] :=
  lift_31 [51, 43, 88, 74, 97, 57, 58, 78, 46, 64, 36, 92, 50, 82, 32, 68, 37, 55, 41, 80, 47, 33, 4, 94] rfl

private lemma horb_31_47 : OrbitGood 31 [1, 2, 3, 5, 9, 12] :=
  lift_31 [40, 97, 74, 32, 34, 108, 106, 66, 45, 80, 46, 81, 89, 43, 47, 99, 33, 76, 39, 102, 36, 38, 2, 50] rfl

private lemma horb_31_48 : OrbitGood 31 [1, 1, 6, 10, 12, 13] :=
  lift_31 [32, 87, 47, 36, 67, 92, 44, 55, 99, 108, 79, 60, 78, 106, 48, 104, 94, 100, 45, 57, 88, 103, 34] rfl

private lemma horb_31_49 : OrbitGood 31 [1, 1, 2, 3, 5, 12] :=
  lift_31 [32, 61, 67, 87, 106, 44, 103, 68, 66, 36, 75, 99, 47, 57, 37, 48, 80, 100, 89, 41, 33, 65, 95] rfl

private lemma horb_31_50 : OrbitGood 31 [1, 2, 3, 4, 5, 12] :=
  lift_31 [40, 108, 82, 32, 36, 68, 50, 99, 104, 47, 66, 74, 88, 64, 39, 73, 76, 102, 57, 101, 43, 53, 18, 33, 48] rfl

private lemma horb_31_51 : OrbitGood 31 [1, 1, 3, 5, 8, 13] :=
  lift_31 [33, 57, 104, 43, 74, 85, 101, 76, 73, 89, 83, 68, 55, 78, 69, 41, 80, 36, 82, 37, 106, 32] rfl

private lemma horb_31_52 : OrbitGood 31 [1, 2, 3, 5, 7, 12] :=
  lift_31 [40, 104, 108, 50, 32, 73, 68, 99, 89, 81, 74, 47, 66, 88, 46, 43, 106, 57, 71, 44, 94, 33, 79, 34] rfl

private lemma horb_31_53 : OrbitGood 31 [1, 1, 6, 13, 14, 15] :=
  lift_31 [32, 80, 87, 39, 88, 95, 71, 101, 81, 52, 60, 36, 34, 59, 53, 38, 103, 108, 74, 64, 43, 33, 40] rfl

private lemma horb_31_54 : OrbitGood 31 [1, 1, 4, 10, 11, 12] :=
  lift_31 [36, 32, 67, 60, 95, 59, 87, 73, 106, 34, 33, 96, 102, 108, 107, 74, 97, 65, 78, 46, 101, 41, 43] rfl

private lemma horb_31_55 : OrbitGood 31 [1, 2, 3, 5, 8, 12] :=
  lift_31 [66, 32, 104, 43, 108, 53, 89, 80, 47, 79, 41, 107, 33, 94, 74, 39, 88, 46, 97, 71, 99, 67, 51, 87, 2] rfl

private lemma horb_31_56 : OrbitGood 31 [1, 2, 3, 4, 5, 7] :=
  lift_31 [40, 101, 66, 39, 97, 74, 53, 36, 64, 50, 103, 68, 104, 83, 46, 108, 81, 33, 73, 106, 34, 30, 37, 54, 4, 45, 102] rfl

private lemma horb_31_57 : OrbitGood 31 [1, 2, 3, 5, 7, 8] :=
  lift_31 [66, 87, 108, 106, 88, 80, 67, 46, 32, 97, 74, 37, 58, 47, 99, 33, 57, 71, 94, 43, 78, 2, 36, 51, 18] rfl

set_option maxRecDepth 16000 in
private lemma sieve_31 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 31 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 31 ≤ s * x i % (7 * 31) ∧ s * x i % (7 * 31) ≤ 6 * 31 := by
  refine prime_sieve_of_certs (p := 31) (m := 15) (depth := 4)
    (by norm_num) (by omega) rfl (by change 15 < 16; omega)
    bm_31 orbs_31 root31.cert hbm_31 root31.proper root31.checked ?_
  intro oi hoi
  have hbound : oi < 58 := by simpa [orbs_31] using hoi
  interval_cases oi
  exacts [horb_31_0, horb_31_1, horb_31_2, horb_31_3, horb_31_4, horb_31_5, horb_31_6, horb_31_7, horb_31_8, horb_31_9, horb_31_10, horb_31_11, horb_31_12, horb_31_13, horb_31_14, horb_31_15, horb_31_16, horb_31_17, horb_31_18, horb_31_19, horb_31_20, horb_31_21, horb_31_22, horb_31_23, horb_31_24, horb_31_25, horb_31_26, horb_31_27, horb_31_28, horb_31_29, horb_31_30, horb_31_31, horb_31_32, horb_31_33, horb_31_34, horb_31_35, horb_31_36, horb_31_37, horb_31_38, horb_31_39, horb_31_40, horb_31_41, horb_31_42, horb_31_43, horb_31_44, horb_31_45, horb_31_46, horb_31_47, horb_31_48, horb_31_49, horb_31_50, horb_31_51, horb_31_52, horb_31_53, horb_31_54, horb_31_55, horb_31_56, horb_31_57]


private def bm_37 : BMap :=
  .n (.n (.n (.n (.n (.z) (.l 41282)) (.n (.l 139544) (.z))) (.n (.n (.l 131969) (.z)) (.n (.l 18724) (.z)))) (.n (.n (.n (.l 229379) (.l 682)) (.n (.l 148552) (.z))) (.n (.n (.l 137312) (.z)) (.n (.l 37012) (.z))))) (.n (.n (.n (.n (.l 31) (.l 21762)) (.n (.l 100488) (.z))) (.n (.n (.l 24769) (.z)) (.n (.l 74788) (.z)))) (.n (.n (.n (.l 15361) (.z)) (.n (.l 70212) (.z))) (.n (.n (.l 34352) (.z)) (.n (.l 84496) (.z)))))
private def orbs_37 : List (List ℕ) := [[1, 2, 3, 4, 5, 6], [1, 2, 3, 4, 6, 10], [1, 2, 3, 4, 6, 12], [1, 2, 3, 4, 6, 15], [1, 2, 3, 4, 6, 17], [1, 2, 3, 11, 12, 14], [1, 2, 3, 9, 11, 12], [1, 2, 3, 4, 11, 12], [1, 2, 3, 5, 11, 12], [1, 2, 3, 11, 12, 18], [1, 2, 5, 7, 15, 17], [1, 2, 5, 11, 12, 17], [1, 2, 5, 7, 11, 12], [1, 2, 3, 15, 16, 18], [1, 4, 5, 6, 7, 9], [1, 3, 4, 10, 13, 14], [1, 4, 5, 6, 7, 13], [1, 2, 5, 7, 12, 17], [1, 3, 5, 7, 8, 11], [1, 2, 3, 12, 16, 18], [1, 2, 5, 7, 9, 17], [1, 4, 5, 6, 9, 13], [1, 2, 3, 5, 7, 17], [1, 2, 5, 6, 7, 17], [1, 2, 3, 5, 16, 18], [1, 2, 13, 14, 15, 16], [1, 2, 3, 4, 5, 18], [1, 2, 7, 9, 16, 17], [1, 2, 3, 5, 12, 18], [1, 3, 4, 13, 15, 16], [1, 4, 6, 10, 13, 14], [1, 4, 5, 7, 9, 17], [1, 2, 3, 5, 8, 18], [1, 3, 4, 10, 13, 16], [1, 3, 4, 5, 7, 9], [1, 2, 3, 6, 12, 18], [1, 2, 3, 10, 12, 18], [1, 4, 5, 6, 9, 17], [1, 4, 6, 9, 13, 17], [1, 2, 3, 10, 16, 18], [1, 2, 3, 4, 10, 18], [1, 2, 3, 8, 10, 18], [1, 3, 5, 7, 8, 9], [1, 4, 5, 9, 13, 17], [1, 2, 5, 6, 7, 8], [1, 2, 3, 5, 7, 12], [1, 2, 5, 6, 7, 12], [1, 2, 5, 6, 7, 16], [1, 2, 3, 5, 7, 16], [1, 2, 3, 4, 5, 7], [1, 2, 3, 5, 7, 8], [1, 2, 5, 6, 11, 17], [1, 3, 4, 5, 9, 13], [1, 2, 5, 6, 15, 17], [1, 3, 4, 9, 10, 13], [1, 2, 3, 4, 10, 12], [1, 3, 4, 5, 7, 13], [1, 2, 3, 5, 12, 15], [1, 3, 4, 5, 13, 14], [1, 2, 3, 4, 5, 13], [1, 2, 3, 4, 12, 16], [1, 2, 3, 4, 5, 12], [1, 3, 4, 5, 7, 11], [1, 2, 3, 4, 10, 13], [1, 6, 8, 10, 11, 14], [1, 2, 5, 12, 15, 17], [1, 2, 4, 12, 16, 17], [1, 2, 4, 5, 12, 17], [1, 2, 3, 4, 7, 10], [1, 3, 4, 7, 9, 10], [1, 3, 4, 7, 10, 11], [1, 2, 5, 13, 15, 17], [1, 3, 4, 5, 9, 12], [1, 3, 4, 9, 10, 12]]
private def ctx37 : ModContext := ⟨37, 18, bm_37.get 0, orbs_37⟩

set_option maxRecDepth 8000 in
private lemma hbm_37 : checkBMapRange 37 18 bm_37 5 0 = true := rfl


set_option maxRecDepth 6000 in
private def root37 : CheckedMod ctx37 5 1 262143 [1] :=
  CheckedMod.packed 5 6 7
    0xc23651c858c712371ca123b311a08cd47211b1c9c49e3531a88e4272c25a3151b44a466e34b8a0e6b0308084242e15109a852e2890b1852e26961011ca24be35918d0642f20e34bca127b2f1b58e220a16f0bd85e4291091a705482a0148c22972894386142991018cc02801340a46114b39592ae49051c141ca0429c945320c859b4545682ab152320554449247291b920a128a5b4c8822894140b483845b4a11ce0c6958271928ee4a25843221e724a8ec52859490c751f2222a43520a82d47897513b6d5466a3c525a59c6f91224a707c90986583a0bc50823c16c0bf06026c7740b405d83017c0ed5049db0b62b37719305ab29168e2272103110b10889a2d9c0d14571e0311594496a721c4489d443e28209c5dc4fe282083c4f626f140424402203102890322d226d1410525c911498a022410a086043828191598f1c5a4901734a04b44e891289944e85551385f44c627112289c2a31a18913e85c21e190cc58942d729c51e2d25b145c52416e0c6050735a0b93e2a2883c13e39f016c14dcc4d812a72402d5945706fe3820c305422c10710a3d627017208805e82a16ad4e505a99cb3164823272140d83218b10c00a9d03084858211913e4c6d458bc9127b69302998dec23429b41ec21d0a0150c4f1418ec3984ddb50d816e236e192dbc8833915b70bcb9127b2683b152e261145c4c219a10d0569c2f1084825c5161450a5c4d21da930c966442918e2be6a303141880c4629436b1c860cf1028b14503217a2c316492382bf6e492696a79d89b3721220af40602d18c9ac4b49613e0940642a4840426447e142da644d2e45747120550311822b805f02881889605802b41640b1052298c9b09cad8c8c6b9958888c6460df171bc5cc70637aca2578ac054b882c601f7a49ee49c4bd8c3c6f23051b8413e8c172ca1c70a37249eb4b810d1a160da865050bf61db1151388f6070a4051a8116562e98703ade5153dc56405f4111a88c44a186cc2662a2717c2a215c0ac4582cac5c310015bca2f53491319f50a2895f50a364e324d948ca85c4e464873a8284f42ad4582ad6562fe11f0be1db42a1796afa96411f53128893c4a104cbd65e32dd950b8938ddc2b79121550aea172cac4842e217ac8ac2c8566fb485e2a2929236f1c604d983a7b50602d182ac330602a22875c4960e5c71a7af1d62c872c3b11d80eb1511828e7d5b09a12e0c4570a4475a38c1d783115ef8d8963e5df5c0c4568a3ce3c72b85603114982d496adc5439f714a71128e284e3024a0a74e302714ae1d6130291380a670f8a954129c044c4722491234e0250724415049a701791c3a21d0c2813889f1cf02761389c04db86938c08c9e6138c09c4b8a58570957ca0a4e224d3c488a4011ed8e046a7118bdcc6322d9142c044b22190ec86642b2f10808304102041000bc6307b594131
    rfl rfl

private lemma lift_37 {a b c d e f : ℕ} (S : List ℕ)
    (h : checkLiftRows (buildSRows 37 16 4 a b c d e f S) = true) :
    OrbitGood 37 [a,b,c,d,e,f] :=
  orbitGood_of_checkLiftRows (by norm_num) (by omega) rfl rfl S h

private lemma horb_37_0 : OrbitGood 37 [1, 2, 3, 4, 5, 6] :=
  lift_37 [43, 116, 122, 45, 40, 95, 79, 66, 114, 78, 68, 82, 124, 86, 108, 52, 50, 53, 89, 61, 19, 125, 106, 57, 3, 44] rfl

private lemma horb_37_1 : OrbitGood 37 [1, 2, 3, 4, 6, 10] :=
  lift_37 [43, 116, 129, 95, 54, 75, 117, 66, 38, 128, 122, 53, 47, 55, 100, 82, 121, 93, 45, 12, 67, 123, 71, 39] rfl

private lemma horb_37_2 : OrbitGood 37 [1, 2, 3, 4, 6, 12] :=
  lift_37 [43, 99, 123, 75, 40, 129, 55, 114, 117, 93, 128, 79, 45, 53, 107, 97, 115, 59, 57, 19, 85, 66, 8, 38] rfl

private lemma horb_37_3 : OrbitGood 37 [1, 2, 3, 4, 6, 15] :=
  lift_37 [43, 99, 123, 93, 114, 117, 122, 75, 86, 55, 128, 38, 68, 79, 40, 113, 97, 103, 107, 19, 45, 57, 73, 48, 8, 51] rfl

private lemma horb_37_4 : OrbitGood 37 [1, 2, 3, 4, 6, 17] :=
  lift_37 [43, 99, 123, 75, 129, 55, 40, 79, 45, 93, 114, 110, 124, 66, 128, 86, 122, 67, 82, 50, 115, 19, 71, 52] rfl

private lemma horb_37_5 : OrbitGood 37 [1, 2, 3, 11, 12, 14] :=
  lift_37 [43, 93, 99, 89, 71, 106, 114, 82, 79, 96, 129, 123, 40, 38, 108, 116, 115, 66, 48, 45, 46, 5, 61, 64, 39] rfl

private lemma horb_37_6 : OrbitGood 37 [1, 2, 3, 9, 11, 12] :=
  lift_37 [43, 40, 123, 75, 114, 89, 39, 117, 100, 45, 128, 97, 93, 121, 127, 72, 113, 87, 59, 68, 92, 13, 44, 52, 60] rfl

private lemma horb_37_7 : OrbitGood 37 [1, 2, 3, 4, 11, 12] :=
  lift_37 [43, 99, 123, 114, 89, 46, 93, 47, 129, 75, 128, 117, 40, 122, 124, 50, 45, 60, 83, 59, 48, 4] rfl

private lemma horb_37_8 : OrbitGood 37 [1, 2, 3, 5, 11, 12] :=
  lift_37 [79, 114, 93, 89, 128, 59, 116, 106, 115, 55, 129, 78, 71, 43, 107, 47, 38, 41, 46, 69, 40, 39, 64, 45] rfl

private lemma horb_37_9 : OrbitGood 37 [1, 2, 3, 11, 12, 18] :=
  lift_37 [43, 93, 40, 89, 114, 68, 117, 59, 54, 55, 79, 52, 45, 78, 61, 66, 80, 51, 86, 115, 106, 75, 118] rfl

private lemma horb_37_10 : OrbitGood 37 [1, 2, 5, 7, 15, 17] :=
  lift_37 [47, 128, 86, 89, 114, 121, 75, 61, 100, 53, 93, 48, 115, 82, 124, 103, 87, 54, 50, 38, 34, 59, 55, 40] rfl

private lemma horb_37_11 : OrbitGood 37 [1, 2, 5, 11, 12, 17] :=
  lift_37 [40, 121, 86, 75, 110, 93, 100, 114, 116, 72, 128, 103, 129, 99, 89, 47, 43, 51, 113, 46, 54, 45] rfl

private lemma horb_37_12 : OrbitGood 37 [1, 2, 5, 7, 11, 12] :=
  lift_37 [40, 121, 54, 89, 52, 124, 115, 68, 75, 129, 46, 45, 87, 61, 100, 64, 114, 47, 128, 71, 73, 50, 97] rfl

private lemma horb_37_13 : OrbitGood 37 [1, 2, 3, 15, 16, 18] :=
  lift_37 [43, 79, 54, 128, 123, 89, 59, 55, 107, 61, 52, 129, 80, 78, 62, 86, 50, 121, 99, 101, 6, 103, 48, 110, 5] rfl

private lemma horb_37_14 : OrbitGood 37 [1, 4, 5, 6, 7, 9] :=
  lift_37 [54, 68, 82, 114, 122, 94, 124, 110, 100, 125, 85, 38, 52, 62, 51, 108, 59, 61, 80, 32, 48, 64, 65, 83, 69] rfl

private lemma horb_37_15 : OrbitGood 37 [1, 3, 4, 10, 13, 14] :=
  lift_37 [75, 117, 110, 124, 41, 89, 78, 66, 64, 121, 43, 68, 116, 79, 76, 48, 62, 45, 50, 83, 52, 55, 92, 103, 85] rfl

private lemma horb_37_16 : OrbitGood 37 [1, 4, 5, 6, 7, 13] :=
  lift_37 [47, 121, 75, 61, 110, 128, 100, 68, 48, 117, 72, 93, 108, 57, 94, 82, 53, 129, 120, 69, 38, 54, 12, 40] rfl

private lemma horb_37_17 : OrbitGood 37 [1, 2, 5, 7, 12, 17] :=
  lift_37 [47, 128, 61, 82, 54, 121, 87, 79, 89, 114, 110, 75, 124, 50, 99, 68, 51, 129, 83, 66, 96, 71, 1, 45] rfl

private lemma horb_37_18 : OrbitGood 37 [1, 3, 5, 7, 8, 11] :=
  lift_37 [48, 85, 80, 71, 43, 66, 53, 64, 69, 78, 101, 110, 93, 117, 96, 59, 40, 92, 58, 89, 61, 103, 127] rfl

private lemma horb_37_19 : OrbitGood 37 [1, 2, 3, 12, 16, 18] :=
  lift_37 [43, 54, 82, 128, 78, 79, 61, 73, 38, 53, 40, 45, 123, 66, 58, 108, 121, 92, 59, 26, 87, 48, 19, 83] rfl

private lemma horb_37_20 : OrbitGood 37 [1, 2, 5, 7, 9, 17] :=
  lift_37 [47, 115, 99, 89, 68, 121, 100, 96, 62, 79, 122, 116, 54, 82, 103, 43, 124, 71, 44, 114, 45, 48] rfl

private lemma horb_37_21 : OrbitGood 37 [1, 4, 5, 6, 9, 13] :=
  lift_37 [54, 68, 38, 122, 69, 85, 117, 75, 40, 52, 110, 124, 48, 73, 58, 47, 79, 65, 82, 114, 53, 59, 87, 41] rfl

private lemma horb_37_22 : OrbitGood 37 [1, 2, 3, 5, 7, 17] :=
  lift_37 [79, 123, 122, 52, 106, 86, 128, 89, 93, 58, 69, 57, 110, 54, 62, 73, 129, 44, 68, 5, 75, 24, 85, 40] rfl

private lemma horb_37_23 : OrbitGood 37 [1, 2, 5, 6, 7, 17] :=
  lift_37 [47, 115, 68, 93, 121, 82, 103, 100, 116, 129, 45, 85, 110, 61, 114, 107, 66, 101, 80, 52, 75, 40] rfl

private lemma horb_37_24 : OrbitGood 37 [1, 2, 3, 5, 16, 18] :=
  lift_37 [43, 54, 82, 116, 128, 89, 93, 47, 38, 121, 110, 46, 117, 113, 55, 100, 40, 86, 50, 6, 76, 107, 52] rfl

private lemma horb_37_25 : OrbitGood 37 [1, 2, 13, 14, 15, 16] :=
  lift_37 [43, 122, 114, 106, 99, 89, 128, 46, 121, 94, 44, 54, 40, 123, 96, 100, 93, 103, 75, 117, 102, 31] rfl

private lemma horb_37_26 : OrbitGood 37 [1, 2, 3, 4, 5, 18] :=
  lift_37 [43, 40, 45, 75, 122, 128, 46, 93, 117, 65, 57, 47, 123, 96, 79, 121, 38, 59, 53, 129, 12, 124, 54, 51] rfl

private lemma horb_37_27 : OrbitGood 37 [1, 2, 7, 9, 16, 17] :=
  lift_37 [43, 123, 107, 115, 47, 89, 68, 93, 96, 50, 117, 121, 61, 82, 54, 124, 39, 99, 102, 114, 38, 44] rfl

private lemma horb_37_28 : OrbitGood 37 [1, 2, 3, 5, 12, 18] :=
  lift_37 [86, 40, 52, 100, 79, 78, 128, 122, 123, 96, 54, 99, 117, 66, 45, 55, 73, 121, 114, 6, 43, 95, 11] rfl

private lemma horb_37_29 : OrbitGood 37 [1, 3, 4, 13, 15, 16] :=
  lift_37 [75, 59, 79, 128, 103, 52, 54, 110, 82, 89, 73, 47, 114, 85, 86, 107, 40, 115, 121, 108, 4, 38] rfl

private lemma horb_37_30 : OrbitGood 37 [1, 4, 6, 10, 13, 14] :=
  lift_37 [38, 117, 64, 78, 45, 50, 85, 92, 99, 68, 54, 73, 118, 51, 71, 129, 79, 66, 115, 82, 47, 69, 43, 57, 75, 40] rfl

private lemma horb_37_31 : OrbitGood 37 [1, 4, 5, 7, 9, 17] :=
  lift_37 [47, 128, 57, 61, 79, 82, 96, 54, 69, 89, 101, 123, 44, 41, 40, 52, 75, 103, 122, 66, 121, 67, 6] rfl

private lemma horb_37_32 : OrbitGood 37 [1, 2, 3, 5, 8, 18] :=
  lift_37 [43, 54, 116, 82, 64, 100, 89, 79, 40, 110, 99, 93, 117, 69, 114, 66, 38, 61, 41, 12, 106, 127, 44, 52] rfl

private lemma horb_37_33 : OrbitGood 37 [1, 3, 4, 10, 13, 16] :=
  lift_37 [75, 117, 116, 47, 93, 128, 72, 79, 89, 69, 68, 96, 54, 103, 121, 55, 82, 129, 5, 19, 81, 39] rfl

private lemma horb_37_34 : OrbitGood 37 [1, 3, 4, 5, 7, 9] :=
  lift_37 [79, 80, 59, 89, 103, 128, 117, 45, 73, 54, 60, 78, 82, 43, 48, 123, 50, 101, 94, 53, 5, 121, 88, 10, 44] rfl

private lemma horb_37_35 : OrbitGood 37 [1, 2, 3, 6, 12, 18] :=
  lift_37 [43, 93, 99, 50, 110, 40, 117, 115, 89, 79, 123, 45, 75, 95, 54, 87, 38, 41, 73, 26, 39, 51, 107] rfl

private lemma horb_37_36 : OrbitGood 37 [1, 2, 3, 10, 12, 18] :=
  lift_37 [86, 93, 122, 128, 54, 123, 38, 48, 79, 109, 103, 73, 116, 124, 72, 40, 129, 39, 89, 55, 92, 121, 3] rfl

private lemma horb_37_37 : OrbitGood 37 [1, 4, 5, 6, 9, 17] :=
  lift_37 [69, 45, 115, 114, 71, 41, 87, 108, 101, 66, 123, 53, 40, 92, 48, 59, 78, 113, 67, 57, 47, 52, 38] rfl

private lemma horb_37_38 : OrbitGood 37 [1, 4, 6, 9, 13, 17] :=
  lift_37 [38, 68, 75, 54, 124, 78, 107, 115, 58, 69, 86, 80, 73, 114, 100, 66, 47, 48, 117, 59, 81, 45, 129, 19] rfl

private lemma horb_37_39 : OrbitGood 37 [1, 2, 3, 10, 16, 18] :=
  lift_37 [43, 54, 93, 128, 85, 66, 115, 123, 92, 45, 122, 79, 55, 116, 96, 103, 40, 109, 38, 89, 50, 62, 104] rfl

private lemma horb_37_40 : OrbitGood 37 [1, 2, 3, 4, 10, 18] :=
  lift_37 [43, 121, 106, 82, 128, 48, 38, 79, 123, 86, 85, 54, 93, 103, 122, 45, 47, 73, 69, 40, 92, 88, 52, 62] rfl

private lemma horb_37_41 : OrbitGood 37 [1, 2, 3, 8, 10, 18] :=
  lift_37 [43, 54, 93, 115, 75, 128, 85, 110, 40, 79, 62, 66, 123, 61, 45, 41, 78, 59, 80, 44, 103, 39, 106, 46, 51] rfl

private lemma horb_37_42 : OrbitGood 37 [1, 3, 5, 7, 8, 9] :=
  lift_37 [48, 85, 78, 41, 66, 86, 128, 117, 45, 57, 106, 96, 116, 52, 121, 94, 55, 115, 124, 39, 81, 71, 40, 43] rfl

private lemma horb_37_43 : OrbitGood 37 [1, 4, 5, 9, 13, 17] :=
  lift_37 [47, 128, 57, 61, 89, 82, 54, 96, 75, 52, 68, 78, 110, 86, 71, 50, 80, 45, 108, 100, 43, 25, 46] rfl

private lemma horb_37_44 : OrbitGood 37 [1, 2, 5, 6, 7, 8] :=
  lift_37 [40, 100, 121, 54, 82, 68, 114, 45, 94, 51, 124, 116, 86, 92, 66, 107, 103, 99, 117, 39, 12, 13, 81, 75, 46, 60, 83] rfl

private lemma horb_37_45 : OrbitGood 37 [1, 2, 3, 5, 7, 12] :=
  lift_37 [86, 100, 40, 123, 45, 96, 79, 66, 122, 128, 57, 58, 110, 129, 93, 92, 47, 114, 82, 61, 89, 52, 104, 3, 4, 48, 50] rfl

private lemma horb_37_46 : OrbitGood 37 [1, 2, 5, 6, 7, 12] :=
  lift_37 [40, 100, 128, 61, 75, 107, 48, 129, 94, 66, 121, 99, 124, 115, 82, 68, 116, 81, 47, 55, 38, 1, 79, 39] rfl

private lemma horb_37_47 : OrbitGood 37 [1, 2, 5, 6, 7, 16] :=
  lift_37 [40, 100, 68, 128, 114, 54, 82, 103, 61, 45, 66, 94, 117, 79, 89, 50, 52, 93, 122, 101, 41, 20, 48, 39] rfl

private lemma horb_37_48 : OrbitGood 37 [1, 2, 3, 5, 7, 16] :=
  lift_37 [43, 106, 54, 79, 89, 117, 121, 48, 128, 45, 47, 78, 122, 116, 93, 123, 66, 86, 52, 44, 110, 114, 4] rfl

private lemma horb_37_49 : OrbitGood 37 [1, 2, 3, 4, 5, 7] :=
  lift_37 [43, 47, 121, 116, 45, 89, 80, 79, 59, 61, 95, 122, 128, 48, 123, 53, 73, 114, 107, 64, 5, 39, 117, 13, 15, 38] rfl

private lemma horb_37_50 : OrbitGood 37 [1, 2, 3, 5, 7, 8] :=
  lift_37 [43, 99, 40, 82, 116, 122, 64, 79, 100, 103, 117, 128, 89, 52, 54, 69, 123, 114, 80, 94, 48, 5, 86, 92, 95, 3] rfl

private lemma horb_37_51 : OrbitGood 37 [1, 2, 5, 6, 11, 17] :=
  lift_37 [40, 121, 75, 50, 107, 39, 114, 47, 61, 115, 116, 41, 53, 43, 93, 52, 97, 86, 125, 124, 67, 33, 51, 58, 10, 54] rfl

private lemma horb_37_52 : OrbitGood 37 [1, 3, 4, 5, 9, 13] :=
  lift_37 [75, 117, 89, 110, 57, 128, 52, 79, 73, 76, 41, 106, 116, 62, 48, 65, 85, 99, 108, 6, 78, 114, 115, 19, 45] rfl

private lemma horb_37_53 : OrbitGood 37 [1, 2, 5, 6, 15, 17] :=
  lift_37 [40, 107, 61, 116, 82, 100, 86, 85, 115, 52, 71, 73, 123, 48, 124, 66, 114, 67, 101, 117, 118, 10, 4, 46] rfl

private lemma horb_37_54 : OrbitGood 37 [1, 3, 4, 9, 10, 13] :=
  lift_37 [75, 117, 110, 124, 89, 41, 76, 116, 62, 54, 121, 79, 52, 55, 69, 57, 59, 103, 82, 92, 122, 94] rfl

private lemma horb_37_55 : OrbitGood 37 [1, 2, 3, 4, 10, 12] :=
  lift_37 [79, 123, 45, 99, 128, 93, 116, 86, 115, 57, 92, 100, 94, 38, 129, 51, 47, 12, 109, 44, 122, 55, 62, 40] rfl

private lemma horb_37_56 : OrbitGood 37 [1, 3, 4, 5, 7, 13] :=
  lift_37 [75, 103, 89, 117, 128, 57, 43, 38, 73, 48, 83, 59, 60, 80, 46, 94, 129, 39, 52, 11, 69, 55, 79, 110] rfl

private lemma horb_37_57 : OrbitGood 37 [1, 2, 3, 5, 12, 15] :=
  lift_37 [79, 123, 128, 54, 89, 93, 116, 45, 122, 40, 82, 46, 55, 69, 66, 57, 83, 106, 113, 121, 38, 61, 4] rfl

private lemma horb_37_58 : OrbitGood 37 [1, 3, 4, 5, 13, 14] :=
  lift_37 [75, 78, 110, 41, 66, 47, 89, 80, 65, 45, 62, 64, 52, 87, 115, 73, 71, 59, 60, 96, 127, 4, 113, 46] rfl

private lemma horb_37_59 : OrbitGood 37 [1, 2, 3, 4, 5, 13] :=
  lift_37 [43, 116, 47, 121, 89, 100, 79, 129, 117, 64, 75, 53, 95, 54, 50, 128, 103, 60, 61, 52, 80, 88, 5, 41, 65] rfl

private lemma horb_37_60 : OrbitGood 37 [1, 2, 3, 4, 12, 16] :=
  lift_37 [43, 99, 123, 54, 89, 114, 117, 59, 40, 128, 62, 93, 75, 64, 96, 122, 79, 108, 116, 129, 38, 47, 39, 6] rfl

private lemma horb_37_61 : OrbitGood 37 [1, 2, 3, 4, 5, 12] :=
  lift_37 [79, 123, 114, 66, 45, 78, 128, 100, 86, 82, 54, 58, 115, 57, 89, 117, 116, 40, 109, 80, 4, 41, 69, 10, 38] rfl

private lemma horb_37_62 : OrbitGood 37 [1, 3, 4, 5, 7, 11] :=
  lift_37 [75, 117, 96, 59, 128, 110, 89, 68, 54, 106, 43, 57, 69, 94, 78, 80, 116, 48, 51, 50, 79, 123, 92, 13] rfl

private lemma horb_37_63 : OrbitGood 37 [1, 2, 3, 4, 10, 13] :=
  lift_37 [43, 121, 116, 54, 78, 73, 38, 128, 79, 89, 69, 86, 99, 94, 123, 107, 41, 114, 51, 127, 61, 82, 46] rfl

private lemma horb_37_64 : OrbitGood 37 [1, 6, 8, 10, 11, 14] :=
  lift_37 [38, 80, 45, 64, 100, 122, 117, 129, 116, 67, 60, 85, 115, 86, 55, 82, 101, 47, 65, 8, 107, 51, 10] rfl

private lemma horb_37_65 : OrbitGood 37 [1, 2, 5, 12, 15, 17] :=
  lift_37 [40, 106, 75, 128, 54, 61, 38, 115, 107, 69, 110, 86, 124, 121, 57, 129, 73, 78, 83, 71, 53, 43, 108, 4, 68, 6] rfl

private lemma horb_37_66 : OrbitGood 37 [1, 2, 4, 12, 16, 17] :=
  lift_37 [47, 129, 93, 114, 75, 68, 86, 124, 103, 45, 116, 52, 54, 69, 41, 128, 99, 50, 43, 40, 55, 73, 38, 48] rfl

private lemma horb_37_67 : OrbitGood 37 [1, 2, 4, 5, 12, 17] :=
  lift_37 [47, 114, 66, 75, 129, 54, 116, 93, 64, 115, 62, 103, 86, 121, 110, 57, 61, 40, 85, 99, 50, 3, 38] rfl

private lemma horb_37_68 : OrbitGood 37 [1, 2, 3, 4, 7, 10] :=
  lift_37 [43, 128, 82, 47, 129, 48, 38, 46, 93, 123, 53, 122, 79, 124, 40, 85, 103, 54, 57, 4, 95, 75, 80, 78] rfl

private lemma horb_37_69 : OrbitGood 37 [1, 3, 4, 7, 9, 10] :=
  lift_37 [79, 82, 128, 86, 57, 52, 116, 69, 47, 89, 93, 51, 60, 59, 101, 97, 48, 94, 129, 40, 19, 67, 78] rfl

private lemma horb_37_70 : OrbitGood 37 [1, 3, 4, 7, 10, 11] :=
  lift_37 [75, 117, 66, 64, 48, 79, 82, 60, 51, 93, 101, 87, 52, 106, 96, 73, 39, 38, 99, 53, 19, 72, 6, 46, 61] rfl

private lemma horb_37_71 : OrbitGood 37 [1, 2, 5, 13, 15, 17] :=
  lift_37 [47, 100, 128, 75, 61, 89, 86, 121, 114, 96, 93, 101, 82, 87, 52, 68, 58, 78, 129, 51, 45, 6, 43, 53] rfl

private lemma horb_37_72 : OrbitGood 37 [1, 3, 4, 5, 9, 12] :=
  lift_37 [75, 40, 110, 89, 117, 52, 57, 128, 53, 78, 43, 73, 61, 45, 58, 41, 96, 55, 54, 50, 82, 93, 59, 38] rfl

private lemma horb_37_73 : OrbitGood 37 [1, 3, 4, 9, 10, 12] :=
  lift_37 [75, 86, 124, 41, 117, 110, 116, 107, 61, 78, 128, 73, 38, 40, 85, 79, 82, 60, 123, 69, 5, 45, 62] rfl

set_option maxRecDepth 16000 in
private lemma sieve_37 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 37 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 37 ≤ s * x i % (7 * 37) ∧ s * x i % (7 * 37) ≤ 6 * 37 := by
  refine prime_sieve_of_certs (p := 37) (m := 18) (depth := 5)
    (by norm_num) (by omega) rfl (by change 18 < 32; omega)
    bm_37 orbs_37 root37.cert hbm_37 root37.proper root37.checked ?_
  intro oi hoi
  have hbound : oi < 74 := by simpa [orbs_37] using hoi
  interval_cases oi
  exacts [horb_37_0, horb_37_1, horb_37_2, horb_37_3, horb_37_4, horb_37_5, horb_37_6, horb_37_7, horb_37_8, horb_37_9, horb_37_10, horb_37_11, horb_37_12, horb_37_13, horb_37_14, horb_37_15, horb_37_16, horb_37_17, horb_37_18, horb_37_19, horb_37_20, horb_37_21, horb_37_22, horb_37_23, horb_37_24, horb_37_25, horb_37_26, horb_37_27, horb_37_28, horb_37_29, horb_37_30, horb_37_31, horb_37_32, horb_37_33, horb_37_34, horb_37_35, horb_37_36, horb_37_37, horb_37_38, horb_37_39, horb_37_40, horb_37_41, horb_37_42, horb_37_43, horb_37_44, horb_37_45, horb_37_46, horb_37_47, horb_37_48, horb_37_49, horb_37_50, horb_37_51, horb_37_52, horb_37_53, horb_37_54, horb_37_55, horb_37_56, horb_37_57, horb_37_58, horb_37_59, horb_37_60, horb_37_61, horb_37_62, horb_37_63, horb_37_64, horb_37_65, horb_37_66, horb_37_67, horb_37_68, horb_37_69, horb_37_70, horb_37_71, horb_37_72, horb_37_73]


private def bm_41 : BMap :=
  .n (.n (.n (.n (.n (.z) (.l 135824)) (.n (.l 573968) (.z))) (.n (.n (.l 526081) (.l 682)) (.n (.l 74308) (.z)))) (.n (.n (.n (.l 917507) (.l 164162)) (.n (.l 559240) (.z))) (.n (.n (.l 536672) (.z)) (.n (.l 18724) (.z))))) (.n (.n (.n (.n (.l 31) (.l 329808)) (.n (.l 139544) (.z))) (.n (.n (.l 98689) (.z)) (.n (.l 299044) (.z)))) (.n (.n (.n (.l 30721) (.l 87042)) (.n (.l 279624) (.z))) (.n (.n (.l 199712) (.z)) (.n (.l 271492) (.z)))))
private def orbs_41 : List (List ℕ) := [[1, 2, 3, 4, 5, 6], [1, 2, 3, 7, 18, 20], [1, 2, 5, 6, 7, 8], [1, 3, 7, 8, 15, 18], [1, 4, 5, 6, 7, 11], [1, 2, 10, 12, 14, 19], [1, 2, 5, 12, 14, 19], [1, 3, 4, 7, 15, 18], [1, 3, 4, 13, 16, 17], [1, 2, 3, 5, 11, 20], [1, 2, 5, 7, 12, 19], [1, 2, 3, 5, 7, 12], [1, 3, 4, 5, 7, 11], [1, 2, 3, 7, 16, 18], [1, 3, 4, 7, 10, 11]]
private def ctx41 : ModContext := ⟨41, 20, bm_41.get 0, orbs_41⟩

set_option maxRecDepth 8000 in
private lemma hbm_41 : checkBMapRange 41 20 bm_41 5 0 = true := rfl


set_option maxRecDepth 6000 in
private def root41 : CheckedMod ctx41 5 1 1048575 [1] :=
  CheckedMod.packed 5 6 4
    0x1b3ada49735d20e6b99e6e219c2599c932738cd2f746909e9328d16e41950a344b29e712940ed69a1db0c07c5d1447549d264a0b0304148cd5441e38f0772520581d4948146876f2b4948151c51839cd7073a450a6a5ca327239aa4ba1ec2325a287ad3a82225442d51ae5322d09a29d193a4e492a254d0f280512293dcd661049649264909a500e5427c989a5b0d122e7d1227c98d65d4244a8fa54c8b255449d193425ca64a464c67385d14485948a9b45f46b44df46c305c1550948a1883a0a14532e21221a496b9b3a8495bb4ec10544a9be0a7390d2f2861092a17c1a687cdd0360bda507a12db34d1af528508524349546b92d0e2839af81524928273f01550a08a34ba8d6733615cf53bd65162db4ef9900cf494d307262e0f8764cb0774a2c27ae6d892d0c438ac9f14b9916929c52e07478a88478a89ec5393d514c71f24924a51231c864915f48b229702b52558f43c924f94d69b2ace4512cde527c5aa714b7c896a93835eb270d8e7b090730ca153983362dace6910e80a855d3850633e62f54d902f510aa00bd84b629ca6c534131
    rfl rfl

private lemma lift_41 {a b c d e f : ℕ} (S : List ℕ)
    (h : checkLiftRows (buildSRows 41 6 6 a b c d e f S) = true) :
    OrbitGood 41 [a,b,c,d,e,f] :=
  orbitGood_of_checkLiftRows (by norm_num) (by omega) rfl rfl S h

private lemma horb_41_0 : OrbitGood 41 [1, 2, 3, 4, 5, 6] :=
  lift_41 [45, 124, 135, 51, 43, 108, 87, 72, 139, 67, 83, 59, 92, 118, 134, 136, 97, 99, 15, 120, 29, 44, 107, 61] rfl

private lemma horb_41_1 : OrbitGood 41 [1, 2, 3, 7, 18, 20] :=
  lift_41 [45, 50, 108, 131, 51, 52, 115, 94, 132, 46, 139, 83, 116, 128, 93, 99, 54, 92, 65, 75, 95, 3, 53] rfl

private lemma horb_41_2 : OrbitGood 41 [1, 2, 5, 6, 7, 8] :=
  lift_41 [43, 64, 132, 138, 111, 85, 90, 118, 73, 142, 113, 72, 87, 108, 47, 51, 134, 69, 17, 104, 24, 92, 124, 48, 66] rfl

private lemma horb_41_3 : OrbitGood 41 [1, 3, 7, 8, 15, 18] :=
  lift_41 [53, 94, 50, 45, 131, 86, 97, 72, 68, 113, 73, 106, 120, 132, 57, 111, 85, 92, 90, 67, 75, 124, 58, 43] rfl

private lemma horb_41_4 : OrbitGood 41 [1, 4, 5, 6, 7, 11] :=
  lift_41 [57, 71, 92, 85, 53, 88, 139, 80, 129, 94, 108, 68, 100, 121, 135, 125, 58, 52, 95, 33, 130, 109, 5, 47, 32, 50] rfl

private lemma horb_41_5 : OrbitGood 41 [1, 2, 10, 12, 14, 19] :=
  lift_41 [57, 138, 122, 132, 118, 113, 52, 108, 120, 85, 45, 81, 83, 97, 134, 59, 127, 79, 74, 99, 43, 48] rfl

private lemma horb_41_6 : OrbitGood 41 [1, 2, 5, 12, 14, 19] :=
  lift_41 [43, 132, 99, 111, 47, 52, 71, 131, 59, 138, 90, 85, 124, 51, 120, 139, 44, 46, 45, 92, 57] rfl

private lemma horb_41_7 : OrbitGood 41 [1, 3, 4, 7, 15, 18] :=
  lift_41 [67, 86, 58, 114, 65, 93, 52, 54, 80, 90, 51, 100, 74, 66, 46, 53, 115, 94, 45, 111, 57, 61] rfl

private lemma horb_41_8 : OrbitGood 41 [1, 3, 4, 13, 16, 17] :=
  lift_41 [67, 124, 65, 107, 127, 95, 139, 86, 58, 118, 92, 68, 121, 44, 53, 93, 52, 80, 71, 94, 50, 4, 43] rfl

private lemma horb_41_9 : OrbitGood 41 [1, 2, 3, 5, 11, 20] :=
  lift_41 [45, 50, 124, 99, 111, 139, 47, 78, 115, 127, 106, 83, 131, 90, 52, 44, 141, 60, 64, 89, 81, 142] rfl

private lemma horb_41_10 : OrbitGood 41 [1, 2, 5, 7, 12, 19] :=
  lift_41 [43, 132, 111, 138, 64, 97, 58, 124, 135, 120, 93, 92, 74, 83, 115, 51, 45, 114, 103, 85, 100, 61, 95, 3] rfl

private lemma horb_41_11 : OrbitGood 41 [1, 2, 3, 5, 7, 12] :=
  lift_41 [52, 138, 43, 90, 51, 92, 141, 111, 93, 128, 99, 132, 72, 97, 113, 53, 124, 122, 50, 71, 44, 67, 25] rfl

private lemma horb_41_12 : OrbitGood 41 [1, 3, 4, 5, 7, 11] :=
  lift_41 [67, 131, 73, 58, 99, 108, 120, 81, 106, 66, 52, 92, 127, 100, 95, 65, 122, 87, 47, 53, 46, 48, 50] rfl

private lemma horb_41_13 : OrbitGood 41 [1, 2, 3, 7, 16, 18] :=
  lift_41 [45, 64, 131, 92, 135, 86, 54, 104, 50, 139, 142, 99, 72, 127, 122, 132, 43, 113, 60, 124, 47, 46, 2] rfl

private lemma horb_41_14 : OrbitGood 41 [1, 3, 4, 7, 10, 11] :=
  lift_41 [67, 92, 53, 86, 45, 132, 134, 73, 72, 90, 111, 44, 114, 85, 94, 102, 99, 50, 113, 48, 51, 65, 95, 2, 57] rfl

set_option maxRecDepth 16000 in
private lemma sieve_41 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 41 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 41 ≤ s * x i % (7 * 41) ∧ s * x i % (7 * 41) ≤ 6 * 41 := by
  refine prime_sieve_of_certs (p := 41) (m := 20) (depth := 5)
    (by norm_num) (by omega) rfl (by change 20 < 32; omega)
    bm_41 orbs_41 root41.cert hbm_41 root41.proper root41.checked ?_
  intro oi hoi
  have hbound : oi < 15 := by simpa [orbs_41] using hoi
  interval_cases oi
  exacts [horb_41_0, horb_41_1, horb_41_2, horb_41_3, horb_41_4, horb_41_5, horb_41_6, horb_41_7, horb_41_8, horb_41_9, horb_41_10, horb_41_11, horb_41_12, horb_41_13, horb_41_14]


private def bm_47 : BMap :=
  .n (.n (.n (.n (.n (.z) (.l 149796)) (.n (.l 4394016) (.z))) (.n (.n (.l 6298625) (.l 1321040)) (.n (.l 4753544) (.z)))) (.n (.n (.n (.l 7340039) (.l 1216656)) (.n (.l 4465424) (.z))) (.n (.n (.l 4243649) (.l 348170)) (.n (.l 594500) (.z))))) (.n (.n (.n (.n (.l 63) (.l 2368644)) (.n (.l 1099280) (.z))) (.n (.n (.l 918273) (.l 656706)) (.n (.l 2237512) (.z)))) (.n (.n (.n (.l 122883) (.l 2703888)) (.n (.l 1118600) (.z))) (.n (.n (.l 1585248) (.l 2730)) (.n (.l 2392356) (.z)))))
private def orbs_47 : List (List ℕ) := [[1, 2, 3, 4, 5, 6], [1, 2, 14, 16, 17, 18], [1, 2, 3, 14, 16, 17], [1, 2, 12, 14, 16, 17], [1, 2, 6, 14, 16, 17], [1, 2, 9, 14, 16, 17], [1, 2, 10, 12, 13, 22], [1, 4, 5, 6, 7, 11], [1, 2, 6, 14, 20, 21], [1, 4, 5, 6, 7, 19], [1, 4, 5, 6, 7, 22], [1, 2, 18, 19, 20, 21], [1, 4, 5, 6, 11, 13], [1, 3, 8, 11, 19, 20], [1, 4, 5, 6, 11, 20], [1, 2, 5, 12, 13, 22], [1, 3, 7, 10, 12, 13], [1, 4, 5, 6, 19, 20], [1, 4, 5, 6, 20, 22], [1, 2, 5, 6, 7, 8], [1, 3, 4, 14, 15, 18], [1, 5, 6, 7, 8, 17], [1, 4, 6, 19, 20, 21], [1, 3, 4, 10, 14, 18], [1, 3, 4, 5, 14, 18], [1, 3, 5, 7, 8, 17], [1, 2, 6, 7, 8, 10], [1, 3, 8, 14, 15, 18], [1, 3, 5, 7, 12, 17], [1, 2, 10, 12, 21, 22], [1, 3, 4, 5, 7, 12], [1, 3, 5, 7, 12, 13], [1, 3, 10, 12, 13, 18], [1, 2, 6, 8, 10, 14], [1, 3, 4, 5, 7, 17], [1, 3, 4, 5, 17, 20], [1, 4, 5, 7, 9, 11], [1, 3, 4, 5, 7, 11], [1, 2, 9, 11, 20, 21], [1, 3, 4, 5, 18, 20], [1, 3, 4, 5, 7, 18], [1, 3, 4, 5, 13, 18], [1, 3, 4, 10, 18, 21], [1, 3, 4, 7, 10, 18], [1, 3, 5, 12, 13, 18], [1, 3, 4, 5, 12, 20], [1, 4, 5, 13, 18, 19], [1, 2, 5, 9, 11, 20], [1, 3, 4, 10, 11, 21], [1, 3, 4, 5, 11, 20], [1, 3, 4, 5, 11, 14], [1, 3, 4, 5, 11, 13], [1, 4, 5, 9, 11, 13]]
private def ctx47 : ModContext := ⟨47, 23, bm_47.get 0, orbs_47⟩

set_option maxRecDepth 8000 in
private lemma hbm_47 : checkBMapRange 47 23 bm_47 5 0 = true := rfl


set_option maxRecDepth 6000 in
private def root47 : CheckedMod ctx47 5 1 8388607 [1] :=
  CheckedMod.packed 5 6 6
    0xbd6307cd05905c2465caa119026d60e4930122d21e42d53a468cb25e2e32066445976b65630bbdb945d06d5265a08adbedc85cc560ca2d9e56645d6241841076813ecc7a4588b17955e5a12889410f6d205b3695ecd77acd8d9503312a996522aa5803793351227576629adc5b3d562253548ad25ba2907654128b78490cc14b06e2a8dd870850802ac5f6a4574714818914184a1522fb51a6f15b1a258634180de0b6b88a092593d4b698b2b94ac53037832a15ed47053ef6a2ea76c22552af51222a670a80688a7c42c2919410dc31e313227a5471929dc9a42c5e5618f9917960aa224d5b3831836838828183d0e85a5f0d2f2b26ef5d7654acad312f2b3d6d37959120f5a1b1252add30ac494ab74c2c233c1820dc400eb72cc3943c830c1a8c0e92621d52a644648d0ceace3cbca91ce4b43ae59248505892b97986562c8c89a95c0de367adc41b1e5583dbaab2c5186dc2c915a487585a4b43e840d6e513d54949954ded64b36c18deaa09975b5015c16019a4b206722ac90ed35a1b8976a6e51a5d2daf4de95836dd8a37b27155b1d49665ca6b4485816816715833ba5bee4c86f614ee971b94eed2e8834cad0ebc6e8ae069062f263eee8589b9bef46caa6f09485e354b6910a1425445ba686608388708911813c1524aa6e16692284a458017c49212e76c05f125262eba2752d04904c259a49e9ab8d52d6c9dce074a599728100409e05e15e5088f3024d25225024e24c62123126a2790dec84be4cc4944c4498d4ece85a033a132f46f0968935156ece859833a132f470a5ded042b45b40181b5e33b25f0a25b2b9116da450db65dce69bb8caf07162d3c2c114d2484442aa7929e93b1ce2a625249f8ad16c8a69254e27583402a493e296a7b26b8a75cde3047ac9811ada630cb290aa32454f83ca16219309906205972526edf264537858db6a898e2dc5ea3b2a6d732c03bdb8a8aca9b9dbb844865c896a22869449f253b5b7c55c8ad159922582a00c5e5693dac222240659642927369368b6818b1b2e2678b689380be0bc0d964f29369dce0bbb94d6769c8d4f5b4469c0965491a762559ee72290194183c9509c9f592bbda0daac53a2879a42742c0b446941749a0806c31b2995455851ab58ab33471596a3aa9ce00d6d2a28b035d8a3653a28ab0ea0ead2a43a039c399b101a8c5aa7321dab895691670ce693a55362dac7a25a24b29282db7549d2a9b175638ce693232736a8ab42a2c96569299f6b144b86abcc91301b2f32454929b343265150c99526a6e94d4e3669c84d98558b1c62b645224c8add5ab3b52b15d861a3627091461562c710ac8ada9382af098336eba6586105a05b42b568e4514eac2825ab086b564d40d3218316b1bf45584f515613b6b94361b443062d63648548ab49875776ad259b54135351d4c1b0bacd690288284a799113813643012d37094092090d8e08c6444540440340240140006a358b9d98d5b4939
    rfl rfl

private lemma lift_47 {a b c d e f : ℕ} (S : List ℕ)
    (h : checkLiftRows (buildSRows 47 27 3 a b c d e f S) = true) :
    OrbitGood 47 [a,b,c,d,e,f] :=
  orbitGood_of_checkLiftRows (by norm_num) (by omega) rfl rfl S h

private lemma horb_47_0 : OrbitGood 47 [1, 2, 3, 4, 5, 6] :=
  lift_47 [48, 143, 158, 125, 51, 153, 138, 100, 64, 159, 90, 96, 53, 88, 69, 157, 149, 8, 74, 152, 109, 2, 61, 68, 17] rfl

private lemma horb_47_1 : OrbitGood 47 [1, 2, 14, 16, 17, 18] :=
  lift_47 [58, 139, 145, 132, 48, 159, 121, 152, 114, 123, 55, 157, 57, 74, 110, 158, 116, 164, 51, 59, 79, 60, 117] rfl

private lemma horb_47_2 : OrbitGood 47 [1, 2, 3, 14, 16, 17] :=
  lift_47 [48, 110, 164, 159, 158, 114, 95, 100, 58, 157, 62, 128, 59, 102, 132, 67, 60, 52, 79, 145, 115, 4, 54] rfl

private lemma horb_47_3 : OrbitGood 47 [1, 2, 12, 14, 16, 17] :=
  lift_47 [51, 145, 58, 143, 159, 96, 100, 86, 135, 152, 59, 48, 149, 83, 67, 74, 54, 69, 79, 153, 61, 15] rfl

private lemma horb_47_4 : OrbitGood 47 [1, 2, 6, 14, 16, 17] :=
  lift_47 [51, 145, 79, 143, 65, 138, 107, 156, 159, 100, 135, 48, 142, 62, 149, 164, 50, 81, 57, 55, 152, 78, 59] rfl

private lemma horb_47_5 : OrbitGood 47 [1, 2, 9, 14, 16, 17] :=
  lift_47 [48, 139, 55, 157, 150, 58, 144, 135, 132, 121, 149, 125, 148, 159, 78, 51, 50, 60, 118, 79, 117, 2] rfl

private lemma horb_47_6 : OrbitGood 47 [1, 2, 10, 12, 13, 22] :=
  lift_47 [48, 118, 79, 132, 69, 62, 135, 55, 150, 155, 81, 153, 117, 85, 60, 72, 152, 157, 78, 93, 61, 130, 65] rfl

private lemma horb_47_7 : OrbitGood 47 [1, 4, 5, 6, 7, 11] :=
  lift_47 [65, 79, 152, 100, 149, 107, 128, 116, 76, 124, 60, 117, 125, 51, 81, 143, 90, 137, 158, 78, 45, 53, 101, 36, 118, 150] rfl

private lemma horb_47_8 : OrbitGood 47 [1, 2, 6, 14, 20, 21] :=
  lift_47 [51, 158, 118, 152, 107, 131, 97, 124, 151, 60, 150, 89, 138, 74, 144, 50, 85, 93, 145, 52, 78, 86, 54] rfl

private lemma horb_47_9 : OrbitGood 47 [1, 4, 5, 6, 7, 19] :=
  lift_47 [65, 79, 100, 152, 156, 138, 57, 162, 52, 109, 163, 123, 128, 88, 118, 64, 115, 159, 76, 116, 121, 130, 45, 66] rfl

private lemma horb_47_10 : OrbitGood 47 [1, 4, 5, 6, 7, 22] :=
  lift_47 [65, 100, 79, 76, 111, 149, 64, 73, 103, 72, 51, 116, 152, 131, 95, 157, 92, 113, 83, 97, 93, 125, 101] rfl

private lemma horb_47_11 : OrbitGood 47 [1, 2, 18, 19, 20, 21] :=
  lift_47 [51, 145, 58, 152, 79, 74, 150, 124, 86, 54, 121, 64, 103, 110, 67, 131, 93, 62, 114, 76, 55] rfl

private lemma horb_47_12 : OrbitGood 47 [1, 4, 5, 6, 11, 13] :=
  lift_47 [65, 159, 149, 86, 100, 158, 135, 137, 114, 145, 90, 51, 93, 54, 69, 72, 142, 68, 50, 146, 82, 130, 16] rfl

private lemma horb_47_13 : OrbitGood 47 [1, 3, 8, 11, 19, 20] :=
  lift_47 [48, 102, 64, 124, 103, 65, 110, 159, 76, 88, 158, 150, 118, 143, 57, 97, 95, 78, 85, 156, 82, 22] rfl

private lemma horb_47_14 : OrbitGood 47 [1, 4, 5, 6, 11, 20] :=
  lift_47 [65, 159, 142, 100, 60, 76, 72, 117, 124, 104, 93, 152, 138, 99, 83, 86, 55, 103, 67, 50, 149, 90, 121] rfl

private lemma horb_47_15 : OrbitGood 47 [1, 2, 5, 12, 13, 22] :=
  lift_47 [51, 72, 118, 151, 138, 60, 152, 117, 85, 164, 143, 68, 86, 81, 65, 135, 103, 101, 150, 110, 96, 83] rfl

private lemma horb_47_16 : OrbitGood 47 [1, 3, 7, 10, 12, 13] :=
  lift_47 [55, 64, 97, 149, 57, 124, 83, 69, 104, 71, 111, 152, 78, 159, 50, 156, 100, 79, 120, 101, 150, 62, 10] rfl

private lemma horb_47_17 : OrbitGood 47 [1, 4, 5, 6, 19, 20] :=
  lift_47 [65, 156, 158, 137, 116, 78, 145, 115, 90, 152, 61, 67, 102, 121, 109, 72, 60, 83, 143, 51, 93, 31, 69, 50] rfl

private lemma horb_47_18 : OrbitGood 47 [1, 4, 5, 6, 20, 22] :=
  lift_47 [65, 93, 72, 100, 107, 142, 109, 60, 88, 152, 159, 99, 58, 151, 78, 128, 48, 116, 149, 124, 103] rfl

private lemma horb_47_19 : OrbitGood 47 [1, 2, 5, 6, 7, 8] :=
  lift_47 [51, 72, 164, 81, 60, 152, 66, 111, 143, 86, 69, 139, 116, 144, 55, 121, 145, 58, 78, 130, 100, 97, 107, 88, 76, 148] rfl

private lemma horb_47_20 : OrbitGood 47 [1, 3, 4, 14, 15, 18] :=
  lift_47 [71, 67, 95, 103, 100, 55, 145, 90, 64, 59, 83, 102, 74, 132, 81, 107, 68, 97, 152, 96, 37, 50, 69, 48] rfl

private lemma horb_47_21 : OrbitGood 47 [1, 5, 6, 7, 8, 17] :=
  lift_47 [69, 97, 107, 117, 152, 65, 124, 118, 53, 164, 163, 150, 71, 67, 137, 79, 57, 100, 55, 80, 58, 151, 81] rfl

private lemma horb_47_22 : OrbitGood 47 [1, 4, 6, 19, 20, 21] :=
  lift_47 [53, 90, 159, 142, 97, 66, 137, 76, 50, 73, 103, 71, 144, 118, 78, 62, 67, 85, 114, 80, 83, 48, 125] rfl

private lemma horb_47_23 : OrbitGood 47 [1, 3, 4, 10, 14, 18] :=
  lift_47 [78, 100, 142, 128, 124, 110, 152, 92, 96, 156, 90, 121, 83, 79, 130, 137, 107, 145, 64, 102, 65, 68, 8] rfl

private lemma horb_47_24 : OrbitGood 47 [1, 3, 4, 5, 14, 18] :=
  lift_47 [78, 143, 107, 130, 51, 124, 142, 53, 59, 114, 79, 58, 72, 109, 159, 86, 88, 52, 55, 95, 75, 110, 89, 1] rfl

private lemma horb_47_25 : OrbitGood 47 [1, 3, 5, 7, 8, 17] :=
  lift_47 [57, 81, 143, 97, 71, 159, 107, 106, 109, 59, 80, 62, 152, 96, 65, 64, 142, 58, 79, 137, 145, 151, 51] rfl

private lemma horb_47_26 : OrbitGood 47 [1, 2, 6, 7, 8, 10] :=
  lift_47 [55, 132, 151, 157, 81, 85, 131, 142, 96, 79, 51, 128, 156, 100, 138, 115, 60, 139, 114, 86, 113, 155, 145, 59, 71] rfl

private lemma horb_47_27 : OrbitGood 47 [1, 3, 8, 14, 15, 18] :=
  lift_47 [48, 67, 55, 149, 121, 103, 95, 51, 129, 83, 152, 57, 50, 64, 99, 53, 92, 156, 62, 73, 97, 74, 80, 54] rfl

private lemma horb_47_28 : OrbitGood 47 [1, 3, 5, 7, 12, 17] :=
  lift_47 [57, 104, 71, 143, 106, 88, 128, 107, 76, 118, 163, 135, 50, 158, 58, 72, 81, 92, 99, 100, 159, 55] rfl

private lemma horb_47_29 : OrbitGood 47 [1, 2, 10, 12, 21, 22] :=
  lift_47 [62, 118, 131, 164, 138, 123, 72, 79, 60, 162, 87, 69, 158, 142, 152, 74, 139, 130, 71, 59, 132, 16, 58] rfl

private lemma horb_47_30 : OrbitGood 47 [1, 3, 4, 5, 7, 12] :=
  lift_47 [71, 100, 163, 128, 117, 114, 164, 103, 127, 90, 57, 51, 79, 124, 152, 143, 159, 67, 109, 64, 150, 60, 76, 1] rfl

private lemma horb_47_31 : OrbitGood 47 [1, 3, 5, 7, 12, 13] :=
  lift_47 [57, 104, 71, 97, 100, 163, 64, 117, 50, 81, 108, 127, 157, 109, 72, 123, 153, 67, 162, 96, 83, 2, 155] rfl

private lemma horb_47_32 : OrbitGood 47 [1, 3, 10, 12, 13, 18] :=
  lift_47 [48, 71, 97, 95, 110, 81, 83, 152, 135, 149, 73, 148, 64, 67, 50, 156, 127, 74, 104, 111, 62, 8] rfl

private lemma horb_47_33 : OrbitGood 47 [1, 2, 6, 8, 10, 14] :=
  lift_47 [51, 132, 124, 48, 79, 100, 128, 93, 152, 138, 157, 149, 159, 65, 127, 118, 52, 81, 145, 54, 55, 67, 74] rfl

private lemma horb_47_34 : OrbitGood 47 [1, 3, 4, 5, 7, 17] :=
  lift_47 [71, 114, 67, 150, 159, 110, 135, 163, 79, 100, 139, 149, 104, 69, 50, 118, 80, 124, 64, 55, 123, 128, 53, 58, 54] rfl

private lemma horb_47_35 : OrbitGood 47 [1, 3, 4, 5, 17, 20] :=
  lift_47 [71, 143, 97, 159, 107, 96, 132, 130, 79, 57, 150, 103, 152, 135, 53, 58, 74, 163, 55, 131, 155, 142, 66, 15] rfl

private lemma horb_47_36 : OrbitGood 47 [1, 4, 5, 7, 9, 11] :=
  lift_47 [65, 79, 152, 145, 163, 131, 149, 73, 104, 93, 51, 57, 54, 103, 72, 58, 109, 80, 61, 74, 85] rfl

private lemma horb_47_37 : OrbitGood 47 [1, 3, 4, 5, 7, 11] :=
  lift_47 [71, 121, 100, 156, 124, 159, 65, 96, 79, 152, 135, 68, 107, 149, 81, 128, 60, 116, 109, 130, 52, 1, 54, 2, 3, 53] rfl

private lemma horb_47_38 : OrbitGood 47 [1, 2, 9, 11, 20, 21] :=
  lift_47 [48, 118, 151, 69, 164, 60, 81, 125, 117, 85, 54, 92, 150, 74, 158, 67, 86, 52, 124, 55, 148, 51, 59, 62] rfl

private lemma horb_47_39 : OrbitGood 47 [1, 3, 4, 5, 18, 20] :=
  lift_47 [71, 143, 107, 103, 99, 159, 149, 130, 74, 150, 52, 76, 151, 64, 62, 125, 163, 57, 118, 146, 51, 142] rfl

private lemma horb_47_40 : OrbitGood 47 [1, 3, 4, 5, 7, 18] :=
  lift_47 [71, 114, 150, 67, 95, 90, 152, 106, 163, 100, 58, 55, 97, 125, 57, 162, 83, 92, 64, 160, 51, 157, 11] rfl

private lemma horb_47_41 : OrbitGood 47 [1, 3, 4, 5, 13, 18] :=
  lift_47 [71, 100, 114, 67, 51, 143, 106, 149, 130, 88, 52, 72, 81, 121, 157, 107, 125, 96, 156, 73, 76, 55, 163] rfl

private lemma horb_47_42 : OrbitGood 47 [1, 3, 4, 10, 18, 21] :=
  lift_47 [71, 100, 58, 104, 48, 57, 163, 85, 62, 152, 67, 157, 53, 50, 95, 97, 110, 137, 115, 131, 51, 79, 52] rfl

private lemma horb_47_43 : OrbitGood 47 [1, 3, 4, 7, 10, 18] :=
  lift_47 [71, 104, 95, 55, 83, 69, 50, 79, 118, 62, 127, 57, 113, 92, 64, 159, 78, 152, 124, 68, 58, 75] rfl

private lemma horb_47_44 : OrbitGood 47 [1, 3, 5, 12, 13, 18] :=
  lift_47 [57, 104, 117, 149, 163, 50, 116, 139, 97, 71, 90, 88, 128, 81, 103, 138, 95, 52, 99, 93, 51, 61, 67] rfl

private lemma horb_47_45 : OrbitGood 47 [1, 3, 4, 5, 12, 20] :=
  lift_47 [71, 100, 97, 69, 156, 128, 85, 103, 81, 52, 102, 130, 108, 50, 90, 132, 137, 117, 57, 83, 72, 10] rfl

private lemma horb_47_46 : OrbitGood 47 [1, 4, 5, 13, 18, 19] :=
  lift_47 [65, 152, 90, 83, 137, 57, 86, 99, 72, 53, 64, 149, 148, 58, 88, 93, 113, 110, 145, 67, 74, 79] rfl

private lemma horb_47_47 : OrbitGood 47 [1, 2, 5, 9, 11, 20] :=
  lift_47 [51, 72, 152, 93, 81, 145, 60, 79, 111, 128, 124, 107, 65, 163, 142, 104, 74, 86, 159, 117, 88, 1, 53] rfl

private lemma horb_47_48 : OrbitGood 47 [1, 3, 4, 10, 11, 21] :=
  lift_47 [71, 100, 58, 156, 57, 107, 130, 117, 128, 53, 139, 90, 143, 96, 81, 60, 135, 72, 123, 163, 68, 55, 61] rfl

private lemma horb_47_49 : OrbitGood 47 [1, 3, 4, 5, 11, 20] :=
  lift_47 [71, 150, 74, 114, 123, 102, 52, 156, 88, 96, 65, 48, 151, 163, 69, 118, 143, 85, 64, 99, 107, 54] rfl

private lemma horb_47_50 : OrbitGood 47 [1, 3, 4, 5, 11, 14] :=
  lift_47 [96, 128, 159, 149, 100, 62, 76, 151, 156, 88, 99, 52, 97, 125, 109, 130, 81, 104, 127, 55, 50, 51, 1, 54] rfl

private lemma horb_47_51 : OrbitGood 47 [1, 3, 4, 5, 11, 13] :=
  lift_47 [71, 100, 57, 104, 90, 106, 55, 69, 92, 95, 85, 62, 127, 50, 97, 76, 64, 48, 130, 72, 153, 10] rfl

private lemma horb_47_52 : OrbitGood 47 [1, 4, 5, 9, 11, 13] :=
  lift_47 [65, 159, 149, 86, 145, 131, 163, 104, 57, 72, 51, 100, 73, 88, 55, 85, 71, 96, 151, 116, 61] rfl

set_option maxRecDepth 16000 in
private lemma sieve_47 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 47 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 47 ≤ s * x i % (7 * 47) ∧ s * x i % (7 * 47) ≤ 6 * 47 := by
  refine prime_sieve_of_certs (p := 47) (m := 23) (depth := 5)
    (by norm_num) (by omega) rfl (by change 23 < 32; omega)
    bm_47 orbs_47 root47.cert hbm_47 root47.proper root47.checked ?_
  intro oi hoi
  have hbound : oi < 53 := by simpa [orbs_47] using hoi
  interval_cases oi
  exacts [horb_47_0, horb_47_1, horb_47_2, horb_47_3, horb_47_4, horb_47_5, horb_47_6, horb_47_7, horb_47_8, horb_47_9, horb_47_10, horb_47_11, horb_47_12, horb_47_13, horb_47_14, horb_47_15, horb_47_16, horb_47_17, horb_47_18, horb_47_19, horb_47_20, horb_47_21, horb_47_22, horb_47_23, horb_47_24, horb_47_25, horb_47_26, horb_47_27, horb_47_28, horb_47_29, horb_47_30, horb_47_31, horb_47_32, horb_47_33, horb_47_34, horb_47_35, horb_47_36, horb_47_37, horb_47_38, horb_47_39, horb_47_40, horb_47_41, horb_47_42, horb_47_43, horb_47_44, horb_47_45, horb_47_46, horb_47_47, horb_47_48, horb_47_49, horb_47_50, horb_47_51, horb_47_52]


private def bm_53 : BMap :=
  .n (.n (.n (.n (.n (.z) (.l 4788804)) (.n (.l 34353248) (.l 11015426))) (.n (.n (.l 50362369) (.l 9474196)) (.n (.l 35787032) (.z)))) (.n (.n (.n (.l 62914567) (.l 1198372)) (.n (.l 34637360) (.l 10922))) (.n (.n (.l 33751937) (.l 10815568)) (.n (.l 38028424) (.z))))) (.n (.n (.n (.n (.l 127) (.l 19169572)) (.n (.l 12782624) (.l 1396746))) (.n (.n (.l 3673601) (.l 21643792)) (.n (.l 25725064) (.z)))) (.n (.n (.n (.l 1015811) (.l 18949252)) (.n (.l 8676112) (.z))) (.n (.n (.l 6340801) (.l 5284162)) (.n (.l 17966152) (.z)))))
private def orbs_53 : List (List ℕ) := [[1, 2, 3, 4, 5, 6], [1, 2, 3, 18, 24, 26], [1, 2, 5, 6, 7, 8], [1, 2, 5, 6, 11, 20], [1, 2, 5, 6, 23, 25], [1, 2, 3, 16, 18, 19], [1, 4, 5, 6, 9, 17], [1, 4, 5, 6, 7, 11], [1, 4, 5, 6, 11, 23], [1, 3, 4, 16, 20, 24], [1, 4, 5, 6, 14, 20], [1, 4, 5, 6, 7, 22], [1, 4, 5, 6, 22, 23], [1, 4, 20, 21, 24, 25], [1, 3, 4, 20, 21, 24], [1, 3, 4, 7, 10, 24], [1, 4, 6, 14, 20, 24], [1, 3, 4, 7, 10, 11], [1, 4, 6, 10, 16, 22], [1, 4, 5, 9, 11, 13], [1, 3, 4, 5, 20, 23], [1, 3, 4, 5, 13, 23], [1, 2, 9, 11, 20, 24], [1, 2, 8, 10, 18, 19], [1, 2, 5, 9, 11, 20], [1, 3, 4, 10, 14, 24], [1, 4, 5, 9, 17, 20], [1, 3, 4, 7, 11, 15], [1, 4, 6, 7, 24, 25], [1, 3, 4, 5, 7, 11], [1, 4, 5, 7, 9, 11], [1, 2, 6, 13, 19, 25], [1, 4, 5, 9, 13, 17], [1, 4, 5, 7, 9, 17], [1, 4, 5, 9, 14, 17], [1, 4, 5, 9, 14, 23], [1, 3, 12, 13, 15, 21], [1, 3, 4, 5, 11, 14], [1, 2, 3, 5, 11, 20]]
private def ctx53 : ModContext := ⟨53, 26, bm_53.get 0, orbs_53⟩

set_option maxRecDepth 8000 in
private lemma hbm_53 : checkBMapRange 53 26 bm_53 5 0 = true := rfl


set_option maxRecDepth 6000 in
private def root53 : CheckedMod ctx53 5 1 67108863 [1] :=
  CheckedMod.packed 5 6 6
    0x1a8ad51f6d4651b93b666e599add1f13c3efa8dc3ef15c1730067d497cdfa2a574e51d2dcd9cae49a48f16bb6335b34b49f4936f72979e6d239e24da999b68f3cce967d890f3ae880cc106af2cbf4f1779d7195be859d6e49ad8f09b5d75a9d5ecf5d812547688d04ac0e0622cd45920ce44cd65c9f1374a2c55bc74a65e0c8927516f4e8e0a34c29d98e977c756551500307249f4bb9cac799ba4fb33c6d76339474c8f756075925666f492a2b594da388a189754f24064e8a28a8e51e88581aa4dc599b9e94ca9d8eaf949893a3a6d02cba999280a6e528a677b2724d8066065129b9317dcea2f6b2cba8f105346aa24af49313752525cb843453669bd83b856043e136162b3832a7820761858ab0e0c4b6e9896786b297514d5a6a86db904351b33c4eec00daa25c1a4c8505aa284d4f10569c4751855a40eec835039309ba922a8d26b2ec90e4c228e39d35dac0a0cbb95186d831e8b276265254d88cd704fb34aa8e58536300f09b0ac0a928394ec28b0ab9d537734de0de5b9946919127d38b08708306b06898f10f36c56661b1ab9415d9912af66c5896596ad8cb36653460b72586e651aa2e8931d235662c6c0175c92a49594d4437436c3a28a8a49b2496c744d5a32c249f744a9153b662978730e545363a2748a9cc1bb046b386128f2433aa52ab1983440b9a586ba51b56c54dd496191a97191526859a49cb53244d65312b67272cc4b3b50f53d53b24e6a4cb19d42ca68e25fcf292ae5b84d133cd4a6a83ab2e264162aaa898e53c2898dce156506b626e58dd8525c0baead4a4f44a291a93a3a68e3151564e69635995eb354abce9ab3694d36671d59ea44a83391363a93eaa567b9948a8b5174d574e59ddae5aaca1b54576ccd90d852ea2d4d4e2e6986a0835e25a8ddd3b63a9157516de4fee5e8eb1d36f17197e89cbacb56f271b835e3236ca2e7d801bc647a945cfaa2063589039d66f35ddee7159998cea45e32532033893aab64623e2e594b8bb8baa537ad9283ae4ae31714ef173e958bae4a631714ef173ea8ead25ab49478d6e4f629e2c955590a9d624bbc58d8c58ae43e3438d45c760c5b626b141d4c16e8abab36caf6aea3525b9ab1266a357586ed2899356a36ae99e5537acd4f3a719e0ad55544c729c8ad5236ea4c47b2a29e5aad59a89789aa558b8e5b3c2b52edcd23ac4f481d16a37534f0a20c6ca89798e155d89a9e19a38e94db17625071a8e69903420b7455d29d63a93b0aab8e695c4f493177514547116fc9049465c4bad1cab9ac70a8ec4d4f3a91d34c5caaceea855cb572a707aa118fb645566a92ba613972e459d3172a7dd5c93c0d684dcd754ad82882e83559373566ac4a4e6f03701bc09d7638c99b09325e266f28098891898497e85d298e5ec6fbb8e77631439e4a7971c2ee7531230a3022f8371a621765691a30a93c1b5ec64614794eec73b941b89ded4d1e4660d815df074c5cdf86b2f5eb87b9db9b427316ee6cca8d61e26c769dd8e19a9b44a00c2a4c39750db0cd2b5d9c52119c5825b625d30886d48fc5625b6275aaed4ab1ab829839a4903973ce8fbba62e6fc3597a9d596165d436bac78b31a4839a589d0f387519676bb1c2753cd5cdb3b1b5f43ccdf6a51910528509ed9d696d427c266fb3674a30c08757923766a50cbed5aeb568dcfc9ce196260828e991b01d03b2579e5a255da4f761a18ddc479576914a1d89b8dde4f735980960c2e45024e30c11008e0c2e43022a53814f176202f69060bdc410307902d800ce04e835e7106b5941
    rfl rfl

private lemma lift_53 {a b c d e f : ℕ} (S : List ℕ)
    (h : checkLiftRows (buildSRows 53 38 2 a b c d e f S) = true) :
    OrbitGood 53 [a,b,c,d,e,f] :=
  orbitGood_of_checkLiftRows (by norm_num) (by omega) rfl rfl S h

private lemma horb_53_0 : OrbitGood 53 [1, 2, 3, 4, 5, 6] :=
  lift_53 [58, 162, 174, 62, 141, 97, 132, 135, 179, 73, 164, 143, 72, 115, 123, 83, 178, 68, 24, 138, 183, 37, 66, 86] rfl

private lemma horb_53_1 : OrbitGood 53 [1, 2, 3, 18, 24, 26] :=
  lift_53 [58, 123, 59, 176, 183, 69, 108, 89, 65, 66, 172, 143, 68, 142, 160, 111, 139, 104, 72, 179, 150, 61, 1] rfl

private lemma horb_53_2 : OrbitGood 53 [1, 2, 5, 6, 7, 8] :=
  lift_53 [59, 80, 183, 90, 169, 69, 165, 96, 65, 78, 144, 108, 116, 122, 86, 160, 92, 118, 24, 82, 117, 162, 19, 57, 87] rfl

private lemma horb_53_3 : OrbitGood 53 [1, 2, 5, 6, 11, 20] :=
  lift_53 [59, 79, 167, 69, 108, 183, 144, 73, 135, 162, 93, 107, 181, 64, 104, 172, 55, 72, 123, 121, 122, 9] rfl

private lemma horb_53_4 : OrbitGood 53 [1, 2, 5, 6, 23, 25] :=
  lift_53 [59, 80, 101, 62, 167, 179, 158, 137, 162, 71, 122, 181, 114, 107, 163, 150, 172, 129, 72, 185, 45, 61, 85] rfl

private lemma horb_53_5 : OrbitGood 53 [1, 2, 3, 16, 18, 19] :=
  lift_53 [58, 123, 149, 169, 183, 59, 132, 55, 129, 65, 62, 185, 176, 117, 90, 68, 66, 71, 109, 120, 57, 54, 15, 10, 83] rfl

private lemma horb_53_6 : OrbitGood 53 [1, 4, 5, 6, 9, 17] :=
  lift_53 [80, 108, 94, 68, 125, 116, 163, 73, 110, 61, 59, 151, 160, 83, 172, 130, 71, 89, 55, 36, 92, 100, 54] rfl

private lemma horb_53_7 : OrbitGood 53 [1, 4, 5, 6, 7, 11] :=
  lift_53 [73, 94, 185, 108, 172, 151, 164, 130, 131, 129, 87, 71, 81, 95, 80, 61, 3, 92, 75, 40, 170, 58, 55, 59, 114] rfl

private lemma horb_53_8 : OrbitGood 53 [1, 4, 5, 6, 11, 23] :=
  lift_53 [73, 101, 179, 174, 153, 62, 59, 115, 97, 135, 82, 139, 110, 109, 69, 80, 66, 165, 87, 79, 89, 81, 137] rfl

private lemma horb_53_9 : OrbitGood 53 [1, 3, 4, 16, 20, 24] :=
  lift_53 [82, 114, 162, 79, 109, 129, 179, 185, 123, 115, 55, 83, 142, 58, 108, 145, 76, 103, 136, 89, 157, 171, 10] rfl

private lemma horb_53_10 : OrbitGood 53 [1, 4, 5, 6, 14, 20] :=
  lift_53 [73, 115, 87, 61, 158, 94, 89, 59, 108, 144, 66, 58, 146, 179, 86, 80, 82, 114, 160, 153, 111, 57, 110] rfl

private lemma horb_53_11 : OrbitGood 53 [1, 4, 5, 6, 7, 22] :=
  lift_53 [73, 94, 185, 108, 151, 172, 130, 61, 164, 109, 87, 66, 59, 136, 163, 65, 129, 90, 134, 36, 88, 142, 54] rfl

private lemma horb_53_12 : OrbitGood 53 [1, 4, 5, 6, 22, 23] :=
  lift_53 [73, 115, 94, 153, 122, 101, 144, 80, 179, 59, 136, 100, 164, 55, 143, 171, 76, 172, 129, 81, 89, 92, 109] rfl

private lemma horb_53_13 : OrbitGood 53 [1, 4, 20, 21, 24, 25] :=
  lift_53 [55, 103, 172, 114, 132, 96, 109, 116, 176, 156, 128, 61, 80, 139, 86, 125, 163, 149, 57, 101, 54, 65, 120, 1, 59] rfl

private lemma horb_53_14 : OrbitGood 53 [1, 3, 4, 20, 21, 24] :=
  lift_53 [82, 83, 146, 169, 171, 118, 139, 90, 162, 128, 153, 135, 143, 134, 149, 72, 62, 157, 115, 64, 76, 93] rfl

private lemma horb_53_15 : OrbitGood 53 [1, 3, 4, 7, 10, 24] :=
  lift_53 [108, 75, 176, 121, 171, 80, 65, 139, 163, 185, 144, 164, 54, 123, 111, 172, 116, 57, 83, 97, 131, 146, 86, 58] rfl

private lemma horb_53_16 : OrbitGood 53 [1, 4, 6, 14, 20, 24] :=
  lift_53 [55, 101, 171, 172, 167, 164, 179, 151, 71, 185, 107, 72, 85, 83, 123, 108, 142, 94, 69, 158, 109, 78] rfl

private lemma horb_53_17 : OrbitGood 53 [1, 3, 4, 7, 10, 11] :=
  lift_53 [82, 115, 121, 58, 146, 66, 169, 179, 68, 117, 116, 111, 181, 178, 64, 62, 83, 129, 103, 75, 57, 5, 55, 86, 145] rfl

private lemma horb_53_18 : OrbitGood 53 [1, 4, 6, 10, 16, 22] :=
  lift_53 [55, 101, 96, 107, 115, 135, 100, 92, 61, 109, 164, 165, 178, 150, 169, 143, 146, 68, 80, 183, 86, 66] rfl

private lemma horb_53_19 : OrbitGood 53 [1, 4, 5, 9, 11, 13] :=
  lift_53 [73, 179, 94, 116, 165, 68, 85, 164, 185, 117, 153, 79, 125, 54, 83, 110, 151, 72, 103, 109, 1, 71, 3, 6] rfl

private lemma horb_53_20 : OrbitGood 53 [1, 3, 4, 5, 20, 23] :=
  lift_53 [82, 54, 115, 107, 185, 79, 110, 156, 164, 169, 160, 72, 121, 100, 75, 86, 179, 65, 109, 142, 104, 87] rfl

private lemma horb_53_21 : OrbitGood 53 [1, 3, 4, 5, 13, 23] :=
  lift_53 [82, 108, 107, 79, 185, 162, 109, 118, 156, 174, 164, 83, 172, 157, 114, 72, 96, 71, 100, 54, 97, 68] rfl

private lemma horb_53_22 : OrbitGood 53 [1, 2, 9, 11, 20, 24] :=
  lift_53 [58, 156, 167, 181, 83, 76, 176, 103, 183, 79, 104, 162, 111, 144, 78, 139, 136, 122, 135, 121, 160, 73, 96] rfl

private lemma horb_53_23 : OrbitGood 53 [1, 2, 8, 10, 18, 19] :=
  lift_53 [58, 169, 144, 165, 115, 87, 59, 111, 162, 86, 116, 108, 179, 136, 143, 176, 80, 151, 150, 130, 71] rfl

private lemma horb_53_24 : OrbitGood 53 [1, 2, 5, 9, 11, 20] :=
  lift_53 [59, 69, 167, 58, 129, 80, 178, 179, 73, 64, 90, 165, 87, 114, 109, 158, 185, 137, 103, 176, 54, 104, 74] rfl

private lemma horb_53_25 : OrbitGood 53 [1, 3, 4, 10, 14, 24] :=
  lift_53 [108, 171, 179, 150, 137, 146, 101, 164, 143, 109, 104, 55, 94, 59, 129, 178, 151, 111, 157, 62, 95, 57] rfl

private lemma horb_53_26 : OrbitGood 53 [1, 4, 5, 9, 17, 20] :=
  lift_53 [73, 87, 179, 109, 61, 151, 80, 114, 163, 172, 94, 185, 66, 68, 123, 76, 177, 107, 115, 81, 59] rfl

private lemma horb_53_27 : OrbitGood 53 [1, 3, 4, 7, 11, 15] :=
  lift_53 [82, 83, 72, 116, 111, 55, 137, 64, 185, 171, 121, 146, 115, 174, 90, 62, 104, 85, 108, 37, 58, 101, 87] rfl

private lemma horb_53_28 : OrbitGood 53 [1, 4, 6, 7, 24, 25] :=
  lift_53 [55, 171, 139, 181, 97, 73, 108, 179, 114, 132, 71, 90, 103, 145, 82, 172, 153, 86, 64, 75, 146, 137] rfl

private lemma horb_53_29 : OrbitGood 53 [1, 3, 4, 5, 7, 11] :=
  lift_53 [82, 122, 169, 179, 143, 100, 116, 117, 138, 164, 94, 146, 97, 115, 59, 61, 73, 75, 95, 72, 172, 22, 85, 156] rfl

private lemma horb_53_30 : OrbitGood 53 [1, 4, 5, 7, 9, 11] :=
  lift_53 [73, 94, 185, 165, 68, 122, 109, 125, 72, 108, 97, 69, 174, 117, 58, 62, 96, 110, 167, 134, 5, 157, 87] rfl

private lemma horb_53_31 : OrbitGood 53 [1, 2, 6, 13, 19, 25] :=
  lift_53 [59, 94, 108, 151, 167, 165, 123, 176, 89, 57, 153, 55, 58, 135, 144, 128, 101, 169, 68, 79, 111, 179, 76] rfl

private lemma horb_53_32 : OrbitGood 53 [1, 4, 5, 9, 13, 17] :=
  lift_53 [73, 179, 109, 94, 129, 80, 144, 142, 169, 86, 116, 122, 151, 150, 185, 54, 72, 130, 114, 167, 75, 74] rfl

private lemma horb_53_33 : OrbitGood 53 [1, 4, 5, 7, 9, 17] :=
  lift_53 [73, 87, 109, 179, 151, 165, 94, 167, 115, 59, 122, 78, 97, 92, 146, 114, 155, 101, 66, 68, 130, 3] rfl

private lemma horb_53_34 : OrbitGood 53 [1, 4, 5, 9, 14, 17] :=
  lift_53 [73, 87, 172, 116, 151, 179, 94, 136, 101, 83, 164, 68, 163, 55, 92, 125, 64, 150, 59, 80, 107, 57] rfl

private lemma horb_53_35 : OrbitGood 53 [1, 4, 5, 9, 14, 23] :=
  lift_53 [73, 179, 100, 158, 178, 122, 164, 125, 153, 144, 59, 117, 80, 132, 94, 123, 115, 169, 66, 68, 69, 41, 54, 58] rfl

private lemma horb_53_36 : OrbitGood 53 [1, 3, 12, 13, 15, 21] :=
  lift_53 [61, 75, 136, 107, 164, 93, 79, 171, 129, 128, 158, 80, 143, 66, 127, 169, 176, 162, 82, 149, 115] rfl

private lemma horb_53_37 : OrbitGood 53 [1, 3, 4, 5, 11, 14] :=
  lift_53 [108, 150, 59, 171, 129, 90, 146, 97, 172, 85, 76, 115, 176, 174, 87, 125, 67, 68, 164, 64, 136, 82] rfl

private lemma horb_53_38 : OrbitGood 53 [1, 2, 3, 5, 11, 20] :=
  lift_53 [58, 66, 181, 162, 129, 144, 116, 134, 149, 55, 109, 104, 107, 68, 178, 167, 83, 176, 110, 135, 179, 54] rfl

set_option maxRecDepth 16000 in
private lemma sieve_53 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 53 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 53 ≤ s * x i % (7 * 53) ∧ s * x i % (7 * 53) ≤ 6 * 53 := by
  refine prime_sieve_of_certs (p := 53) (m := 26) (depth := 5)
    (by norm_num) (by omega) rfl (by change 26 < 32; omega)
    bm_53 orbs_53 root53.cert hbm_53 root53.proper root53.checked ?_
  intro oi hoi
  have hbound : oi < 39 := by simpa [orbs_53] using hoi
  interval_cases oi
  exacts [horb_53_0, horb_53_1, horb_53_2, horb_53_3, horb_53_4, horb_53_5, horb_53_6, horb_53_7, horb_53_8, horb_53_9, horb_53_10, horb_53_11, horb_53_12, horb_53_13, horb_53_14, horb_53_15, horb_53_16, horb_53_17, horb_53_18, horb_53_19, horb_53_20, horb_53_21, horb_53_22, horb_53_23, horb_53_24, horb_53_25, horb_53_26, horb_53_27, horb_53_28, horb_53_29, horb_53_30, horb_53_31, horb_53_32, horb_53_33, horb_53_34, horb_53_35, horb_53_36, horb_53_37, horb_53_38]


private def bm_59 : BMap :=
  .n (.n (.n (.n (.n (.z) (.l 304235592)) (.n (.l 274751681) (.l 69814800))) (.n (.n (.l 402714627) (.l 9586980)) (.n (.l 294404624) (.l 22364170)))) (.n (.n (.n (.l 503316495) (.l 38310468)) (.n (.l 281218080) (.l 88244546))) (.n (.n (.l 270272257) (.l 75793556)) (.n (.l 286331272) (.z))))) (.n (.n (.n (.n (.l 255) (.l 143729220)) (.n (.l 101462112) (.l 169093200))) (.n (.n (.l 31464449) (.l 151594020)) (.n (.l 71446808) (.l 43690)))) (.n (.n (.n (.l 4128771) (.l 153356580)) (.n (.l 70288944) (.l 44061954))) (.n (.n (.l 50561409) (.l 172102288)) (.n (.l 210274440) (.z)))))
private def orbs_59 : List (List ℕ) := [[1, 2, 3, 4, 5, 6], [1, 2, 3, 26, 27, 29], [1, 2, 3, 5, 27, 29], [1, 4, 5, 6, 7, 9], [1, 4, 5, 6, 7, 11], [1, 4, 5, 6, 7, 13], [1, 3, 11, 12, 13, 25], [1, 3, 8, 11, 19, 27], [1, 4, 5, 6, 7, 24], [1, 2, 7, 18, 25, 27], [1, 2, 3, 18, 20, 21], [1, 2, 10, 11, 12, 13], [1, 4, 5, 6, 16, 24], [1, 4, 5, 6, 23, 24], [1, 2, 5, 6, 7, 8], [1, 3, 12, 13, 22, 25], [1, 4, 7, 9, 10, 11], [1, 3, 5, 16, 17, 26], [1, 4, 9, 10, 11, 14], [1, 3, 4, 7, 10, 11], [1, 3, 12, 13, 15, 27], [1, 4, 6, 7, 10, 11], [1, 3, 4, 5, 7, 11], [1, 3, 12, 13, 15, 16], [1, 4, 5, 7, 9, 11], [1, 2, 5, 24, 25, 26], [1, 2, 24, 25, 26, 27], [1, 4, 9, 10, 14, 24], [1, 3, 4, 19, 22, 23], [1, 4, 6, 7, 10, 24], [1, 4, 6, 10, 16, 26], [1, 2, 3, 5, 20, 29], [1, 4, 6, 10, 26, 27], [1, 3, 4, 10, 18, 26], [1, 4, 24, 26, 27, 28], [1, 4, 6, 24, 26, 27], [1, 3, 4, 24, 26, 27], [1, 4, 24, 25, 26, 27], [1, 4, 5, 24, 25, 26], [1, 4, 10, 24, 25, 26], [1, 2, 11, 13, 15, 28], [1, 4, 23, 24, 27, 28], [1, 4, 5, 9, 13, 17], [1, 2, 16, 17, 18, 19], [1, 3, 10, 11, 21, 27], [1, 4, 10, 24, 27, 28], [1, 2, 13, 14, 22, 24], [1, 4, 5, 7, 24, 28], [1, 3, 8, 12, 15, 27], [1, 4, 5, 7, 9, 17], [1, 3, 4, 5, 7, 24], [1, 4, 5, 7, 24, 25], [1, 3, 4, 7, 10, 24], [1, 4, 7, 10, 24, 25], [1, 3, 10, 17, 26, 27], [1, 4, 10, 14, 24, 25], [1, 3, 12, 25, 26, 27], [1, 2, 9, 11, 20, 28], [1, 3, 4, 5, 18, 26], [1, 3, 4, 5, 13, 18], [1, 3, 4, 18, 19, 22], [1, 3, 8, 18, 19, 22], [1, 2, 5, 7, 12, 17], [1, 2, 5, 12, 17, 26], [1, 2, 5, 7, 12, 25], [1, 3, 5, 12, 25, 26], [1, 3, 8, 19, 22, 23], [1, 2, 5, 7, 24, 25], [1, 3, 5, 8, 23, 26], [1, 3, 4, 5, 23, 26], [1, 2, 5, 13, 18, 28], [1, 2, 13, 22, 24, 28]]
private def ctx59 : ModContext := ⟨59, 29, bm_59.get 0, orbs_59⟩

set_option maxRecDepth 8000 in
private lemma hbm_59 : checkBMapRange 59 29 bm_59 5 0 = true := rfl


set_option maxRecDepth 6000 in
private def root59_6 : CheckedMod ctx59 4 33 536870911 [6, 1] :=
  CheckedMod.packed 5 6 7
    0xfb981cc785a6db98b1de6d88ff9cf0b59e5b16fbcdb92c5789b7b52b2e5488de51334c98cafb286e2e4db1df366ca2fef87de49b6cedf630b1b6fb8dae0b72af0c9a72af281a306f2c9bb99678a7649d7e1e9b2e66b52988fa691d2a1926854b2454a2651481b72d424dcdd71a60853e2c1c5a870efc93c1870b7ab1b6dc6f438f0b516db95d9b2781b6c4ec3dd89086e83d5ca17b36ef87a8c1bbe67df99b372e45c40f28c0b6ebc6175179caf136c5d27ddba262836bae7a83af1ae19d3da7a83ce5b83ef5d2898b29aeb9e9d08dee08d10fa96910c135691ba4d6dc436245c4b4a7c6c7a8bacda9c44052611f628bdc79b39b62b2e27e6d2753a23511a091c9474f3102331190998931c9840bc47d8b59b346225133124822e975225a22211614ad1559291141ed1d66516db94f1ef249a3de4b99734b1a48d1c68a3dc090950696e0d37b6cf7071bdc507b5a14b8d2d65a7bcf20da801de4868c7dede88f03bc91d04a83bb16b367c7c1d9b369c4e1223654244f8458be7712845ccd47a796f5283e998f4f2dea507de448c601302e616c370221815c0a184f0dc09d1832456de4451dbc8815b790f30703be171ee6341180cb442cc14a4a2425910087cc31814108083076209e02f0006512dea2f9a845f27561
    rfl rfl

set_option maxRecDepth 6000 in
private def root59_7 : CheckedMod ctx59 4 65 536870879 [7, 1] :=
  CheckedMod.packed 5 6 7
    0x5f28bb8b6eb1f359f66d5d6ed75e5df4a725edc8dc6f917101969a305a7e8c03214b0c1e8e2fd6aee2f33ed5ad522c33c2c98a2d41680cea4bc1660b206752baeaddc5d5bd4b1d59d5d8ecedab8ece446baf59b975eceb3b53581e2a4fed4ecbabdbdc6ceedcbb4315ade0848387acfbb5b74d5ba5133e549d6676b5334fd972d57edd3efb54f1de2eb6787776bad66e67d62db664fdd1b3a52e203951c98efb15d8b6747683b105fd27efa74ecdb597a766ba659ab1c7bbb990c88b4bb15564ce5aabbcb5eab8c6eeab90d9862c2ce099001d8c064c8af737063e07624b237972a4fda6a3f2a4edd5b6eeb6eabacc4cdf8776770f75271773c69321578b769081468a305e30998ad914c2f1c4c735f1e47ab66387763f9da32bc5099899943cb9f7611004c0376152f364c12c0dd84fe61cd677b69d9b51
    rfl rfl

set_option maxRecDepth 6000 in
private def root59_13 : CheckedMod ctx59 4 4097 536870815 [13, 1] :=
  CheckedMod.packed 5 6 7
    0x5ab8ece01e6712eda7a8dc72b68ccbd67cee33ab42920cf49ce598163b061e09e6a6b9f73aab209e6a6da0ae8b19d38e0ae073525d60f9aac1ab4bb52b568c4a538d4e15a366607192cb166fee570b69f68bac28513ab21abf2c51578c0f3a4cee1d9f93ee22cf87d8972dd9c69e694aec993f963c71eb9de3f26ec17f3a78ee58fe2fd4eb2fa762d7290206231133326533385b6b349be1acba1aa06cc59e9949aef6705b2a27190333c9011902262719038d60e2ca98e16362d56cc209c640cd726046408b09c640e30ab8c08e2f1e54f50ab1e0ae045012e0e965c66a0bb68556c360a01d7483a7a6163b4606000282835c29e3bacdc74828ba616353676891f4c27e7549b3bf142d3e66105d30b8fc69949fcbe860c51490b079a2e3f27a7f293a181668b1c7f59acf8951
    rfl rfl

set_option maxRecDepth 6000 in
private def root59_14 : CheckedMod ctx59 4 8193 536866719 [14, 1] :=
  CheckedMod.packed 5 6 7
    0x2765d3240d3a64ce28e8a9b47071da3b519cd3d5f8e61a664bd7659698b6d597a899b3c768e7c7ab570fd2dce0484474ca372eee830a9b9c1954728a05932ab96c0e11f28ece8c27b1d4b553032c507e0e70b3a3f071f92c2b985373f0cb3dbce938185bb7499ba0f6b3c56dd79c32b943772f4b5dcec6abce16a443bd0b5799b60f97277293bddaa14487146edf21a54fac801054ca714378752c304e847625d45bc51b157342d718e3e2a877751ddca3de2eea56cd718e38f2c19b3bedce1cb9c51235cab9438a3c32ee65dbd2a91cf2dd94b03c10d40dc180bb5369da7ecb9671edd36605d38a16d6dd4e09c8171e46c1240d944f872cab47aa6f97d9baecdaaf2f876a0bd77a8dcc79f197769eaf7640f1776d559bd5dd05ec3ee7c63f58bbbbf6b5391
    rfl rfl

set_option maxRecDepth 6000 in
private def root59_19 : CheckedMod ctx59 4 262145 536858527 [19, 1] :=
  CheckedMod.packed 5 6 7
    0x36e9282cd3a55545dda323aa8943947142b4dbad2441c1dc1475a424ab731058b8a1035a175d47dac12f72b171d5ee3ed56e3391458b8a38a1bf1da3aae14af76eafdd4f1baf6371124036de4bec5e24fea000f152dd7ac7b2a5c44e2a11660ac1d89e1b6f25c9fbed7a0c65532a362513dd56dc6bd28afae0ac1866545d0b962f58468ae45dca810018106a81031835c26002187c028c10678be1577593e05855d6f877ca30eba5751ec8ee2aa4c0cdd206ea5611ae7c2958adbf4e8774a30ebd636a5d25b5759e2b27bba8f1593d5167bbae92a8c6daa86746dd4860c206554b54abd5d66701780dd45ac5cf6b538969
    rfl rfl

set_option maxRecDepth 6000 in
private def root59_20 : CheckedMod ctx59 4 524289 536596383 [20, 1] :=
  CheckedMod.packed 5 6 7
    0x10550faea35b8b9ddadd5c83ce92adc8768f0c307a595b6b3821b80f5425516daea2daa7d7525a3cecd6ec1c35f4adc28f16aed52e27a52ce7a8d175aea2d930da076e943b36583641dba4281b4cb7d9b57cdedd38f72ebadd21c3240efd282baf5799eaf33ddeca9d5766d6703841c785175ce1cbbb45c76813b15d0b1712f6e71858a1eec5103b6d67c8af6ebcbc4e16e5d777ab1c75bbaeb4cf9b8f65270354f908da415b454386ede953873970f532281b00d512dea2cf8349c4e9099b953846f7508bc9
    rfl rfl

set_option maxRecDepth 6000 in
private def root59_26 : CheckedMod ctx59 4 33554433 536072095 [26, 1] :=
  CheckedMod.packed 5 6 7
    0x28beb793b662d28b73eb4b5d51b1bdb2aa2071a288bd96c3a698b55e396a78eacdea70936aca8b537c2bc95282681e8a081bd27383704e1a802bd95302641e8acf5446ed6d8895bd5137b8b2ab78de2469a7c62705a28da4ad2469134fb1358df98db152ca713db3169a637b4a3877afa765d0dbda3eb2c7a637b4b0f980392119c6c17e2ada50e3863c11612e4b07e0e86cc6b2f77584607eac84f205a063851c20ec12c3b164207663b21d78efe958ccf585ac39b4eb3e3ad3ef307a9f30ebdc169ac39f58e9d2d35873eb1bdd33d39a646be3ca8d9b891dc8107bc2700aba4901e3ba6c2ad30fad63d2966e575abae927b89b02f693b49083a5171ee53691078a71c1079a71c4074ae1c505d03a513f4e576e16d63a9
    rfl rfl

set_option maxRecDepth 6000 in
private def root59_27 : CheckedMod ctx59 4 67108865 502517663 [27, 1] :=
  CheckedMod.packed 5 6 7
    0x520e6a4e866bda8043c23ba44459f4ab1eba3987566611bb6762f9ba1a8c390205c8bc14e261daa904bee30cda4266ae4e11b3bd5998469fe774e1f36e35a0ed450729b48d5923b1ab25b865aeb59474c90d8c4473c96e196a635b1abae62c45542af8d81fc710fbb992a3b2ea4073be92b4e1d2db946aeb1ac061b51ee0a6276ec7bb93005d7283b7765040efa4ae40d7471e356c9dd83c991
    rfl rfl

set_option maxRecDepth 6000 in
private def root59 : CheckedMod ctx59 5 1 536870911 [1] :=
  CheckedMod.branch 0 [9] rfl rfl
    (CheckedKids.cons (a := 6) rfl root59_6
      (CheckedKids.cons (a := 7) rfl root59_7
      (CheckedKids.cons (a := 13) rfl root59_13
      (CheckedKids.cons (a := 14) rfl root59_14
      (CheckedKids.cons (a := 19) rfl root59_19
      (CheckedKids.cons (a := 20) rfl root59_20
      (CheckedKids.cons (a := 26) rfl root59_26
      (CheckedKids.cons (a := 27) rfl root59_27
      (CheckedKids.nil rfl)))))))))

private lemma lift_59 {a b c d e f : ℕ} (S : List ℕ)
    (h : checkLiftRows (buildSRows 59 17 5 a b c d e f S) = true) :
    OrbitGood 59 [a,b,c,d,e,f] :=
  orbitGood_of_checkLiftRows (by norm_num) (by omega) rfl rfl S h

private lemma horb_59_0 : OrbitGood 59 [1, 2, 3, 4, 5, 6] :=
  lift_59 [61, 181, 197, 173, 171, 110, 130, 122, 134, 79, 71, 106, 82, 192, 60, 95, 158, 4, 107, 194, 40, 149, 65, 92, 152, 75] rfl

private lemma horb_59_1 : OrbitGood 59 [1, 2, 3, 26, 27, 29] :=
  lift_59 [61, 129, 74, 195, 178, 157, 78, 179, 144, 68, 137, 166, 173, 199, 102, 86, 93, 201, 141, 197, 60, 85, 115] rfl

private lemma horb_59_2 : OrbitGood 59 [1, 2, 3, 5, 27, 29] :=
  lift_59 [61, 74, 130, 197, 64, 157, 206, 69, 72, 151, 136, 199, 188, 129, 166, 102, 109, 66, 153, 144, 173, 65] rfl

private lemma horb_59_3 : OrbitGood 59 [1, 4, 5, 6, 7, 9] :=
  lift_59 [88, 109, 130, 178, 131, 110, 190, 82, 107, 104, 74, 73, 152, 172, 99, 61, 144, 206, 81, 101, 60, 32, 64, 65] rfl

private lemma horb_59_4 : OrbitGood 59 [1, 4, 5, 6, 7, 11] :=
  lift_59 [74, 178, 199, 117, 93, 152, 187, 135, 164, 131, 95, 123, 165, 96, 130, 172, 176, 158, 78, 200, 192, 114, 64, 79, 127] rfl

private lemma horb_59_5 : OrbitGood 59 [1, 4, 5, 6, 7, 13] :=
  lift_59 [74, 95, 123, 109, 79, 137, 113, 171, 199, 162, 186, 83, 134, 99, 114, 62, 127, 75, 124, 190, 151, 204, 69] rfl

private lemma horb_59_6 : OrbitGood 59 [1, 3, 11, 12, 13, 25] :=
  lift_59 [72, 93, 143, 60, 136, 131, 114, 82, 195, 69, 122, 200, 145, 113, 68, 74, 71, 155, 186, 99, 129, 62, 64] rfl

private lemma horb_59_7 : OrbitGood 59 [1, 3, 8, 11, 19, 27] :=
  lift_59 [61, 127, 79, 110, 130, 131, 60, 117, 96, 97, 113, 136, 90, 134, 124, 156, 171, 152, 81, 158, 72] rfl

private lemma horb_59_8 : OrbitGood 59 [1, 4, 5, 6, 7, 24] :=
  lift_59 [74, 102, 123, 192, 79, 200, 157, 206, 178, 186, 187, 107, 64, 127, 124, 67, 164, 88, 135, 171, 69] rfl

private lemma horb_59_9 : OrbitGood 59 [1, 2, 7, 18, 25, 27] :=
  lift_59 [68, 152, 130, 178, 74, 75, 206, 102, 127, 185, 67, 131, 144, 195, 143, 82, 138, 122, 150, 193, 69, 2] rfl

private lemma horb_59_10 : OrbitGood 59 [1, 2, 3, 18, 20, 21] :=
  lift_59 [61, 129, 202, 166, 68, 130, 200, 159, 165, 67, 178, 75, 204, 141, 100, 85, 113, 122, 195, 69, 152, 95, 157, 65] rfl

private lemma horb_59_11 : OrbitGood 59 [1, 2, 10, 11, 12, 13] :=
  lift_59 [61, 204, 183, 152, 143, 64, 181, 78, 124, 173, 172, 123, 164, 150, 186, 159, 206, 141, 145, 114, 88, 83, 62] rfl

private lemma horb_59_12 : OrbitGood 59 [1, 4, 5, 6, 16, 24] :=
  lift_59 [74, 116, 178, 137, 88, 123, 102, 124, 158, 199, 67, 95, 65, 150, 171, 157, 107, 78, 100, 60, 81, 61] rfl

private lemma horb_59_13 : OrbitGood 59 [1, 4, 5, 6, 23, 24] :=
  lift_59 [74, 116, 176, 103, 124, 67, 130, 183, 109, 114, 197, 165, 172, 190, 122, 123, 64, 141, 113, 92, 65, 11, 76] rfl

private lemma horb_59_14 : OrbitGood 59 [1, 2, 5, 6, 7, 8] :=
  lift_59 [60, 88, 109, 178, 157, 78, 137, 191, 136, 79, 186, 197, 181, 153, 166, 183, 74, 82, 123, 192, 83, 95, 96, 1] rfl

private lemma horb_59_15 : OrbitGood 59 [1, 3, 12, 13, 22, 25] :=
  lift_59 [65, 179, 143, 93, 110, 124, 141, 86, 120, 116, 167, 190, 117, 72, 79, 171, 191, 151, 108, 69, 131, 68, 75] rfl

private lemma horb_59_16 : OrbitGood 59 [1, 4, 7, 9, 10, 11] :=
  lift_59 [81, 109, 95, 164, 179, 99, 181, 107, 152, 80, 131, 130, 100, 79, 178, 72, 122, 97, 64, 142, 117, 106] rfl

private lemma horb_59_17 : OrbitGood 59 [1, 3, 5, 16, 17, 26] :=
  lift_59 [72, 131, 150, 79, 188, 179, 192, 162, 143, 107, 65, 64, 68, 80, 194, 67, 178, 75, 113, 193, 117, 88] rfl

private lemma horb_59_18 : OrbitGood 59 [1, 4, 9, 10, 11, 14] :=
  lift_59 [93, 103, 72, 129, 74, 176, 89, 199, 158, 75, 170, 137, 122, 123, 88, 113, 136, 61, 166, 78, 79, 116, 80] rfl

private lemma horb_59_19 : OrbitGood 59 [1, 3, 4, 7, 10, 11] :=
  lift_59 [93, 72, 129, 103, 123, 188, 179, 143, 107, 163, 99, 128, 162, 61, 152, 108, 75, 127, 166, 64, 141, 68, 34, 62] rfl

private lemma horb_59_20 : OrbitGood 59 [1, 3, 12, 13, 15, 27] :=
  lift_59 [65, 120, 113, 117, 172, 157, 197, 79, 129, 137, 62, 75, 92, 136, 178, 88, 135, 131, 72, 138, 107, 93] rfl

private lemma horb_59_21 : OrbitGood 59 [1, 4, 6, 7, 10, 11] :=
  lift_59 [64, 155, 193, 138, 88, 97, 102, 116, 82, 72, 86, 120, 169, 199, 200, 73, 103, 158, 76, 95, 4, 61] rfl

private lemma horb_59_22 : OrbitGood 59 [1, 3, 4, 5, 7, 11] :=
  lift_59 [93, 130, 158, 122, 113, 134, 103, 188, 102, 69, 74, 169, 72, 193, 107, 129, 181, 76, 64, 85, 150, 1, 166] rfl

private lemma horb_59_23 : OrbitGood 59 [1, 3, 12, 13, 15, 16] :=
  lift_59 [65, 79, 144, 117, 124, 103, 159, 134, 195, 181, 176, 75, 143, 100, 129, 192, 82, 114, 151, 94, 74] rfl

private lemma horb_59_24 : OrbitGood 59 [1, 4, 5, 7, 9, 11] :=
  lift_59 [74, 178, 206, 102, 137, 88, 97, 192, 164, 193, 131, 172, 80, 134, 68, 116, 173, 101, 85, 60, 73, 100] rfl

private lemma horb_59_25 : OrbitGood 59 [1, 2, 5, 24, 25, 26] :=
  lift_59 [60, 150, 192, 188, 85, 116, 76, 197, 110, 88, 185, 109, 173, 151, 123, 68, 80, 157, 75, 193, 62, 65, 72] rfl

private lemma horb_59_26 : OrbitGood 59 [1, 2, 24, 25, 26, 27] :=
  lift_59 [61, 129, 68, 144, 157, 92, 197, 188, 195, 124, 79, 96, 67, 74, 100, 136, 138, 95, 198, 4, 97, 116, 11, 69] rfl

private lemma horb_59_27 : OrbitGood 59 [1, 4, 9, 10, 14, 24] :=
  lift_59 [89, 123, 122, 159, 137, 110, 141, 111, 102, 74, 121, 99, 97, 129, 117, 192, 66, 78, 93, 81, 64, 157, 96] rfl

private lemma horb_59_28 : OrbitGood 59 [1, 3, 4, 19, 22, 23] :=
  lift_59 [93, 123, 85, 127, 60, 129, 144, 92, 109, 122, 75, 64, 178, 206, 67, 120, 69, 74, 71, 169, 86] rfl

private lemma horb_59_29 : OrbitGood 59 [1, 4, 6, 7, 10, 24] :=
  lift_59 [64, 162, 103, 141, 102, 97, 65, 86, 193, 187, 83, 81, 134, 109, 179, 158, 176, 157, 82, 99, 144, 69, 62] rfl

private lemma horb_59_30 : OrbitGood 59 [1, 4, 6, 10, 16, 26] :=
  lift_59 [64, 155, 99, 134, 123, 97, 179, 204, 88, 109, 197, 81, 121, 172, 130, 143, 136, 171, 116, 78, 159, 74] rfl

private lemma horb_59_31 : OrbitGood 59 [1, 2, 3, 5, 20, 29] :=
  lift_59 [61, 74, 157, 144, 192, 78, 181, 129, 193, 166, 60, 137, 183, 150, 86, 107, 102, 188, 95, 158, 99] rfl

private lemma horb_59_32 : OrbitGood 59 [1, 4, 6, 10, 26, 27] :=
  lift_59 [64, 107, 152, 79, 117, 138, 71, 88, 106, 206, 113, 183, 82, 188, 110, 131, 89, 180, 120, 146, 157, 12] rfl

private lemma horb_59_33 : OrbitGood 59 [1, 3, 4, 10, 18, 26] :=
  lift_59 [93, 130, 158, 74, 143, 123, 206, 78, 61, 64, 162, 120, 99, 192, 193, 92, 104, 131, 136, 97, 129, 137, 69] rfl

private lemma horb_59_34 : OrbitGood 59 [1, 4, 24, 26, 27, 28] :=
  lift_59 [64, 185, 103, 81, 88, 197, 204, 134, 83, 123, 99, 155, 71, 61, 110, 174, 78, 139, 172, 141, 181, 173] rfl

private lemma horb_59_35 : OrbitGood 59 [1, 4, 6, 24, 26, 27] :=
  lift_59 [64, 93, 162, 193, 138, 185, 192, 85, 120, 158, 155, 68, 95, 67, 116, 145, 137, 113, 149, 190, 72, 80, 62] rfl

private lemma horb_59_36 : OrbitGood 59 [1, 3, 4, 24, 26, 27] :=
  lift_59 [93, 179, 123, 157, 89, 62, 120, 158, 102, 86, 127, 148, 64, 199, 71, 92, 162, 109, 61, 96, 146, 165, 188] rfl

private lemma horb_59_37 : OrbitGood 59 [1, 4, 24, 25, 26, 27] :=
  lift_59 [74, 155, 192, 144, 186, 97, 185, 130, 193, 199, 123, 67, 95, 137, 66, 86, 102, 85, 65, 72, 109, 11, 61] rfl

private lemma horb_59_38 : OrbitGood 59 [1, 4, 5, 24, 25, 26] :=
  lift_59 [74, 192, 117, 114, 186, 121, 65, 155, 206, 166, 92, 162, 107, 66, 110, 169, 101, 176, 80, 34, 64, 157, 183] rfl

private lemma horb_59_39 : OrbitGood 59 [1, 4, 10, 24, 25, 26] :=
  lift_59 [81, 109, 88, 107, 192, 171, 186, 148, 136, 199, 120, 146, 114, 206, 92, 74, 66, 116, 64, 65, 90, 67] rfl

private lemma horb_59_40 : OrbitGood 59 [1, 2, 11, 13, 15, 28] :=
  lift_59 [67, 116, 202, 85, 92, 171, 169, 192, 206, 155, 123, 185, 74, 138, 150, 136, 141, 167, 143, 152, 96, 46, 69] rfl

private lemma horb_59_41 : OrbitGood 59 [1, 4, 23, 24, 27, 28] :=
  lift_59 [71, 159, 193, 197, 93, 169, 171, 100, 76, 74, 87, 143, 79, 206, 68, 145, 107, 60, 89, 103, 88, 99, 4, 67, 160] rfl

private lemma horb_59_42 : OrbitGood 59 [1, 4, 5, 9, 13, 17] :=
  lift_59 [74, 179, 199, 178, 110, 169, 206, 61, 162, 151, 72, 190, 100, 93, 123, 183, 81, 143, 128, 107, 60, 78, 11] rfl

private lemma horb_59_43 : OrbitGood 59 [1, 2, 16, 17, 18, 19] :=
  lift_59 [60, 67, 206, 102, 192, 199, 74, 195, 66, 134, 130, 89, 122, 185, 79, 188, 81, 85, 116, 146, 88, 123, 2] rfl

private lemma horb_59_44 : OrbitGood 59 [1, 3, 10, 11, 21, 27] :=
  lift_59 [61, 134, 124, 86, 188, 102, 162, 155, 123, 193, 165, 96, 64, 65, 111, 66, 62, 87, 75, 25, 146, 97, 72] rfl

private lemma horb_59_45 : OrbitGood 59 [1, 4, 10, 24, 27, 28] :=
  lift_59 [71, 206, 169, 74, 65, 86, 107, 97, 67, 159, 141, 116, 204, 162, 183, 130, 88, 157, 101, 81, 155, 60, 66] rfl

private lemma horb_59_46 : OrbitGood 59 [1, 2, 13, 14, 22, 24] :=
  lift_59 [68, 81, 202, 173, 64, 185, 186, 109, 204, 158, 137, 206, 113, 67, 88, 69, 166, 89, 197, 61, 157, 184] rfl

private lemma horb_59_47 : OrbitGood 59 [1, 4, 5, 7, 24, 28] :=
  lift_59 [74, 192, 123, 95, 155, 151, 88, 186, 144, 92, 188, 185, 99, 64, 136, 65, 71, 69, 162, 110, 157] rfl

private lemma horb_59_48 : OrbitGood 59 [1, 3, 8, 12, 15, 27] :=
  lift_59 [61, 165, 206, 181, 99, 138, 129, 60, 122, 193, 97, 74, 197, 79, 135, 144, 78, 65, 159, 71, 134, 68] rfl

private lemma horb_59_49 : OrbitGood 59 [1, 4, 5, 7, 9, 17] :=
  lift_59 [74, 152, 89, 107, 110, 185, 151, 88, 100, 83, 71, 143, 85, 121, 197, 92, 102, 134, 190, 148, 61, 108] rfl

private lemma horb_59_50 : OrbitGood 59 [1, 3, 4, 5, 7, 24] :=
  lift_59 [122, 92, 144, 186, 188, 199, 123, 88, 97, 113, 76, 74, 102, 143, 120, 157, 86, 64, 58, 69, 73] rfl

private lemma horb_59_51 : OrbitGood 59 [1, 4, 5, 7, 24, 25] :=
  lift_59 [74, 102, 199, 185, 206, 81, 150, 73, 129, 100, 71, 67, 123, 137, 204, 143, 190, 122, 66, 178, 151] rfl

private lemma horb_59_52 : OrbitGood 59 [1, 3, 4, 7, 10, 24] :=
  lift_59 [122, 193, 150, 130, 165, 87, 89, 136, 107, 85, 181, 90, 159, 103, 74, 131, 123, 206, 86, 176, 64, 99, 191, 62] rfl

private lemma horb_59_53 : OrbitGood 59 [1, 4, 7, 10, 24, 25] :=
  lift_59 [81, 109, 96, 179, 138, 148, 127, 88, 114, 116, 85, 106, 72, 67, 149, 107, 171, 90, 159, 92, 121, 99, 5] rfl

private lemma horb_59_54 : OrbitGood 59 [1, 3, 10, 17, 26, 27] :=
  lift_59 [61, 120, 85, 141, 129, 188, 107, 179, 151, 192, 72, 92, 145, 165, 146, 82, 110, 75, 69, 79, 117, 90, 8] rfl

private lemma horb_59_55 : OrbitGood 59 [1, 4, 10, 14, 24, 25] :=
  lift_59 [71, 192, 134, 193, 88, 124, 97, 179, 82, 116, 72, 75, 171, 142, 102, 130, 103, 185, 151, 93, 120, 64, 61] rfl

private lemma horb_59_56 : OrbitGood 59 [1, 3, 12, 25, 26, 27] :=
  lift_59 [65, 86, 124, 117, 85, 93, 157, 68, 178, 139, 78, 60, 129, 150, 176, 106, 120, 165, 103, 67, 82, 64, 69] rfl

private lemma horb_59_57 : OrbitGood 59 [1, 2, 9, 11, 20, 28] :=
  lift_59 [60, 178, 166, 109, 199, 144, 74, 200, 78, 127, 186, 95, 202, 123, 150, 73, 82, 172, 61, 188, 204, 65] rfl

private lemma horb_59_58 : OrbitGood 59 [1, 3, 4, 5, 18, 26] :=
  lift_59 [93, 130, 158, 129, 99, 188, 178, 88, 120, 110, 137, 78, 179, 151, 206, 141, 201, 123, 180, 64, 90, 124, 169] rfl

private lemma horb_59_59 : OrbitGood 59 [1, 3, 4, 5, 13, 18] :=
  lift_59 [93, 130, 85, 117, 144, 172, 188, 120, 114, 135, 103, 129, 179, 181, 107, 190, 176, 75, 102, 121, 68, 79, 6] rfl

private lemma horb_59_60 : OrbitGood 59 [1, 3, 4, 18, 19, 22] :=
  lift_59 [93, 130, 79, 123, 193, 117, 120, 185, 151, 68, 61, 178, 186, 99, 75, 197, 83, 81, 100, 103, 87, 6, 64, 22, 55, 62, 65, 86] rfl

private lemma horb_59_61 : OrbitGood 59 [1, 3, 8, 18, 19, 22] :=
  lift_59 [61, 129, 60, 186, 157, 158, 67, 164, 130, 165, 150, 178, 90, 127, 93, 99, 79, 96, 114, 68, 72, 74, 71] rfl

private lemma horb_59_62 : OrbitGood 59 [1, 2, 5, 7, 12, 17] :=
  lift_59 [67, 157, 192, 136, 123, 165, 164, 95, 185, 87, 137, 193, 188, 116, 144, 79, 69, 173, 60, 109, 102, 71, 129] rfl

private lemma horb_59_63 : OrbitGood 59 [1, 2, 5, 12, 17, 26] :=
  lift_59 [60, 199, 157, 123, 102, 64, 74, 122, 72, 206, 165, 62, 95, 87, 183, 202, 81, 144, 172, 109] rfl

private lemma horb_59_64 : OrbitGood 59 [1, 2, 5, 7, 12, 25] :=
  lift_59 [60, 199, 88, 195, 71, 102, 130, 81, 206, 122, 165, 146, 141, 65, 78, 129, 178, 179, 136, 150, 82, 144] rfl

private lemma horb_59_65 : OrbitGood 59 [1, 3, 5, 12, 25, 26] :=
  lift_59 [72, 131, 113, 117, 86, 65, 138, 110, 93, 121, 200, 106, 76, 141, 129, 194, 130, 188, 101, 159, 82] rfl

private lemma horb_59_66 : OrbitGood 59 [1, 3, 8, 19, 22, 23] :=
  lift_59 [61, 79, 130, 110, 127, 155, 165, 202, 92, 60, 143, 172, 171, 157, 117, 197, 99, 206, 145, 200, 71, 1] rfl

private lemma horb_59_67 : OrbitGood 59 [1, 2, 5, 7, 24, 25] :=
  lift_59 [67, 159, 206, 92, 204, 188, 197, 110, 82, 144, 99, 102, 178, 157, 167, 171, 191, 100, 150, 155, 78, 62] rfl

private lemma horb_59_68 : OrbitGood 59 [1, 3, 5, 8, 23, 26] :=
  lift_59 [72, 131, 127, 99, 158, 117, 65, 114, 148, 176, 172, 120, 202, 106, 192, 124, 164, 162, 143, 107, 60, 142] rfl

private lemma horb_59_69 : OrbitGood 59 [1, 3, 4, 5, 23, 26] :=
  lift_59 [93, 144, 181, 129, 85, 113, 199, 148, 69, 121, 68, 89, 186, 157, 206, 86, 87, 82, 183, 202, 88, 2, 178] rfl

private lemma horb_59_70 : OrbitGood 59 [1, 2, 5, 13, 18, 28] :=
  lift_59 [60, 68, 137, 171, 197, 78, 195, 173, 183, 122, 117, 172, 188, 178, 109, 62, 131, 102, 180, 72, 108, 198, 26] rfl

private lemma horb_59_71 : OrbitGood 59 [1, 2, 13, 22, 24, 28] :=
  lift_59 [68, 143, 202, 64, 204, 173, 195, 206, 111, 85, 148, 159, 197, 166, 178, 150, 123, 74, 131, 120, 78, 67] rfl

set_option maxRecDepth 16000 in
private lemma sieve_59 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 59 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 59 ≤ s * x i % (7 * 59) ∧ s * x i % (7 * 59) ≤ 6 * 59 := by
  refine prime_sieve_of_certs (p := 59) (m := 29) (depth := 5)
    (by norm_num) (by omega) rfl (by change 29 < 32; omega)
    bm_59 orbs_59 root59.cert hbm_59 root59.proper root59.checked ?_
  intro oi hoi
  have hbound : oi < 72 := by simpa [orbs_59] using hoi
  interval_cases oi
  exacts [horb_59_0, horb_59_1, horb_59_2, horb_59_3, horb_59_4, horb_59_5, horb_59_6, horb_59_7, horb_59_8, horb_59_9, horb_59_10, horb_59_11, horb_59_12, horb_59_13, horb_59_14, horb_59_15, horb_59_16, horb_59_17, horb_59_18, horb_59_19, horb_59_20, horb_59_21, horb_59_22, horb_59_23, horb_59_24, horb_59_25, horb_59_26, horb_59_27, horb_59_28, horb_59_29, horb_59_30, horb_59_31, horb_59_32, horb_59_33, horb_59_34, horb_59_35, horb_59_36, horb_59_37, horb_59_38, horb_59_39, horb_59_40, horb_59_41, horb_59_42, horb_59_43, horb_59_44, horb_59_45, horb_59_46, horb_59_47, horb_59_48, horb_59_49, horb_59_50, horb_59_51, horb_59_52, horb_59_53, horb_59_54, horb_59_55, horb_59_56, horb_59_57, horb_59_58, horb_59_59, horb_59_60, horb_59_61, horb_59_62, horb_59_63, horb_59_64, horb_59_65, horb_59_66, horb_59_67, horb_59_68, horb_59_69, horb_59_70, horb_59_71]


private def bm_61 : BMap :=
  .n (.n (.n (.n (.n (.z) (.l 608453768)) (.n (.l 543211713) (.l 139088400))) (.n (.n (.l 805429251) (.l 9586980)) (.n (.l 588792336) (.l 44061954)))) (.n (.n (.n (.l 1006632975) (.l 76096068)) (.n (.l 562436128) (.l 169093200))) (.n (.n (.l 538707713) (.l 153166980)) (.n (.l 572723464) (.l 43690))))) (.n (.n (.n (.n (.l 255) (.l 287450184)) (.n (.l 202911840) (.l 337709648))) (.n (.n (.l 62921729) (.l 306710820)) (.n (.l 147071760) (.l 22364170)))) (.n (.n (.n (.l 8257539) (.l 302289444)) (.n (.l 203523120) (.l 84051266))) (.n (.n (.l 117637505) (.l 277909652)) (.n (.l 411601032) (.z)))))
private def orbs_61 : List (List ℕ) := [[1, 2, 3, 4, 5, 6], [1, 2, 3, 19, 20, 22], [1, 2, 19, 20, 22, 24], [1, 4, 5, 6, 7, 11], [1, 2, 10, 11, 12, 13], [1, 4, 5, 6, 11, 14], [1, 4, 5, 6, 11, 17], [1, 3, 12, 15, 18, 28], [1, 3, 10, 15, 18, 28], [1, 4, 5, 6, 11, 27], [1, 2, 3, 7, 28, 30], [1, 4, 5, 6, 9, 14], [1, 2, 3, 22, 28, 30], [1, 4, 5, 6, 9, 17], [1, 3, 8, 22, 25, 28], [1, 3, 4, 22, 25, 28], [1, 4, 5, 6, 24, 25], [1, 5, 7, 8, 9, 19], [1, 4, 24, 25, 28, 29], [1, 4, 9, 10, 24, 28], [1, 4, 5, 14, 18, 26], [1, 3, 4, 5, 7, 24], [1, 3, 4, 5, 24, 27], [1, 3, 4, 5, 13, 18], [1, 3, 4, 5, 11, 13], [1, 3, 5, 8, 13, 25], [1, 3, 4, 5, 7, 13], [1, 2, 3, 4, 5, 13], [1, 3, 4, 5, 9, 13], [1, 3, 4, 5, 13, 16], [1, 3, 4, 5, 13, 25], [1, 3, 4, 5, 13, 27], [1, 4, 5, 9, 13, 14], [1, 11, 13, 14, 21, 29]]
private def ctx61 : ModContext := ⟨61, 30, bm_61.get 0, orbs_61⟩

set_option maxRecDepth 8000 in
private lemma hbm_61 : checkBMapRange 61 30 bm_61 5 0 = true := rfl


set_option maxRecDepth 6000 in
private def root61 : CheckedMod ctx61 5 1 1073741823 [1] :=
  CheckedMod.packed 5 6 6
    0x6fbdf892076c27798fb9286f2dccf6f32192ab1ddcd99dabc70dd3ccad6d48a8e0af6ef6acf6ef22aa9c2b1a32ccc2a4b30ed9777568317a929d7dd6a6c42e498308f4d262372576ed50a1d611bd2f3b7a3ef3260766031c96fd96703cc91e0f3250f65f20e31c1e4187d730f7163e41c6403c8175ca3dc23c55778b7c51c23cf2ab3d95391ec69eaf27baee2ab168afe99f66a6e67abc9aaa6e5b051f619c475a57edbcda9396ec4df4edd5714bc5be55e5a986476d778ad5f3b54b8e79d1f675e87b5584e8d4f158d197d8bb1da373edf0ed1c1cf0c76734eee9c5b79789db973ebaef98bb1b3c7a84fc5e7ccf9e75275e65d62f46b6a5e7a349c581e289cfec79e57b766a7a31f71538ef62d58de2bd8b4ebb3bf4e25042a4ece2b6abaedd9c4f7b169bac1fc6fa7b90a9c78ac56b55837b6355627f7ec4dbe1caae20cc364f86d55a0f65eee511ee1ce3aa41764ee2642ee3a41ee45ce17aaae3c82d56ad87b78546f20bf46f89ee51e1de7be28dbbcf30b578bb98f2d56440df712d522f3db4f6df6a91ee5d21a9c9d0e1377a95b38675ea5ec33e8cece1ed4b667bd477a3a6c74df4ef4e754108103a041bd0b7ea3b2fc6ff4b757f12ef13cfa2f9bc9dedbcd2bbd48be7b309c6ba57abf8977c9f3d965757d143975eada133ef276f56e7da6cf5b99377d9c2bdd5f65c5c5ef938465dc4d9f6eebc6d8eed99eef66f173f0b3afceae6d8f5103933bd895dd5f33cd76f0f99e33d35f66d742cbe8f9dc6f2fa55c307cc519eb1cb3964eae4df99bbc2ab73e9b109f32fa582f07bc39a7a29cf705d86cf3bc3c66a70ce0dcc866b76b71ee153eaeae0bc1ef0e733b7516dd44c5e0d9c2eb26306f06b07707b05f073078e6f87573f1bcd298b1a8f584bec38caaedd59280dd650bf56fbcbf5739d864d9c866b44c05e49e43e46e47c5621559a93f355cebd9caf573b875fb38fe1c76cf1cbed751e19c26f95f97f96396b97b977970e21c7dbe1d390dae6d455629b252f844ab0db943796c89569e646afc37c35c31c345de3da2ad3cdd57f8a789968b3742f9a30bb47983d39a7684e705e9071d6155ec6db6a2fac69bd95ef9bafba78dfb2657db957eca9063f7612d6dc2b47ee2bc2dc41a51831bbba644decf4235bb22b616f668aad66b77d5a363063f5bf4b57add4756913cd1928dcd6060d4e735c97594cc2d9ac3ab69666b3e12d45b7d95082fc91bcbf25466581c18e14e75847747f5d6902b1bc17c758526b19bb99d3ea412c1f036e4f04242f03dc203d1ed5f4d5f53596f71d893e968fad76f3ed36f85af890e3b22a3fb2f5adbb48c1f9906b491eebd946977c00da44f82f02b82e82c02e02d83b1a5abb9587a516b30b61cc5fb291f61e3eda1e4c2fcd121cb25d2854babab9afd570e78d8bf3ed9fe46f6ebf5e76ebac9afd56ea136b476638e1875ab6d069b38db56aad5a3831a76671cdabb976d03eaef06d659c5cadcc3af5cd2832d8e39bd4e3b061f61635b1aeee59f6ee3872fd5d992623f9860a132be1709dc32c6c59220f9f63bf96df8b9c2f854ebd9e3eb1676833cbbd55a6ca05ed2e3fad8bc3bdd86c71ec5bbd9aa5bbd18b2541681e289bc62d57ae7c1bc6796af4f556a71edf589c6c777d6335fd3e5afdc5cef57ecb16fd296e37edb6e46c90fb5cf367cb71bf836e766e7b7b68f4dbb7cbb705d0972f1da867111d1ed2d432727c32dbc7cb0d2663c2632748a1c93b3b07b764e19c37c5a7b7c32dbc7cb0f91eeaee6e5faddca3bc9f1d7de6dbb1bc359dceda0ebb76f4e85f2dba913b7a936ea24eb6a39bbd15f7a936919a1cbb64b72af2ec93ddbbe6a79a8959c49f367b4d2e5f6b9baed71be5af9b8de111ab502776dae461efa79f5cf68edd89777a3e47ba75437d5cb96deaf5f6dc1dabd13b838a1be9dbae7c838e1be9dbae62e41303b84741e42664e4f1df2307d401dd88f64e6772234131fe6c8b04a7f9b224121c1fa1811411310c190854834800f3656e49cbaf736149
    rfl rfl

private lemma lift_61 {a b c d e f : ℕ} (S : List ℕ)
    (h : checkLiftRows (buildSRows 61 35 3 a b c d e f S) = true) :
    OrbitGood 61 [a,b,c,d,e,f] :=
  orbitGood_of_checkLiftRows (by norm_num) (by omega) rfl rfl S h

private lemma horb_61_0 : OrbitGood 61 [1, 2, 3, 4, 5, 6] :=
  lift_61 [62, 185, 200, 74, 65, 153, 85, 102, 118, 194, 135, 138, 172, 173, 198, 116, 206, 208, 143, 17, 148, 16, 107, 64, 22, 67] rfl

private lemma horb_61_1 : OrbitGood 61 [1, 2, 3, 19, 20, 22] :=
  lift_61 [62, 138, 206, 213, 76, 144, 116, 67, 208, 102, 205, 207, 156, 160, 64, 73, 109, 174, 92, 167, 118, 124, 1, 2] rfl

private lemma horb_61_2 : OrbitGood 61 [1, 2, 19, 20, 22, 24] :=
  lift_61 [69, 193, 124, 201, 181, 128, 207, 130, 177, 100, 185, 116, 72, 194, 67, 118, 104, 64, 75, 125, 68] rfl

private lemma horb_61_3 : OrbitGood 61 [1, 4, 5, 6, 7, 11] :=
  lift_61 [79, 107, 135, 179, 85, 101, 198, 208, 187, 159, 67, 158, 141, 184, 97, 100, 132, 65, 121, 78, 81, 102, 6, 94, 68] rfl

private lemma horb_61_4 : OrbitGood 61 [1, 2, 10, 11, 12, 13] :=
  lift_61 [62, 153, 167, 181, 187, 83, 184, 142, 212, 86, 163, 199, 74, 179, 69, 81, 130, 186, 127, 159, 201, 64] rfl

private lemma horb_61_5 : OrbitGood 61 [1, 4, 5, 6, 11, 14] :=
  lift_61 [79, 100, 128, 144, 142, 97, 124, 116, 81, 178, 191, 120, 166, 90, 85, 121, 78, 181, 71, 101, 141, 106] rfl

private lemma horb_61_6 : OrbitGood 61 [1, 4, 5, 6, 11, 17] :=
  lift_61 [79, 100, 128, 187, 184, 208, 159, 99, 173, 85, 116, 121, 65, 68, 124, 93, 89, 74, 80, 200, 170, 13] rfl

private lemma horb_61_7 : OrbitGood 61 [1, 3, 12, 15, 18, 28] :=
  lift_61 [71, 132, 130, 83, 118, 62, 177, 128, 181, 85, 146, 92, 99, 111, 97, 160, 191, 167, 104, 86, 64, 69] rfl

private lemma horb_61_8 : OrbitGood 61 [1, 3, 10, 15, 18, 28] :=
  lift_61 [62, 191, 170, 125, 102, 144, 69, 83, 113, 127, 142, 205, 158, 156, 73, 167, 88, 64, 72, 177, 135, 80] rfl

private lemma horb_61_9 : OrbitGood 61 [1, 4, 5, 6, 11, 27] :=
  lift_61 [79, 100, 179, 135, 121, 125, 188, 113, 205, 146, 85, 90, 118, 87, 187, 159, 92, 72, 97, 130, 86, 67, 15, 62] rfl

private lemma horb_61_10 : OrbitGood 61 [1, 2, 3, 7, 28, 30] :=
  lift_61 [69, 86, 199, 208, 160, 159, 92, 128, 163, 206, 201, 79, 74, 198, 131, 135, 62, 170, 152, 174, 124, 76] rfl

private lemma horb_61_11 : OrbitGood 61 [1, 4, 5, 6, 9, 14] :=
  lift_61 [93, 135, 114, 79, 173, 198, 187, 102, 65, 111, 177, 69, 87, 172, 113, 141, 144, 99, 64, 78, 116, 107, 128] rfl

private lemma horb_61_12 : OrbitGood 61 [1, 2, 3, 22, 28, 30] :=
  lift_61 [62, 131, 213, 208, 95, 72, 69, 160, 128, 99, 125, 65, 187, 118, 195, 138, 64, 81, 123, 17, 76, 111] rfl

private lemma horb_61_13 : OrbitGood 61 [1, 4, 5, 6, 9, 17] :=
  lift_61 [93, 128, 144, 78, 172, 107, 65, 194, 200, 67, 124, 121, 81, 170, 193, 111, 97, 118, 132, 192, 101, 68] rfl

private lemma horb_61_14 : OrbitGood 61 [1, 3, 8, 22, 25, 28] :=
  lift_61 [62, 132, 156, 191, 65, 102, 177, 137, 94, 135, 160, 111, 170, 71, 159, 207, 139, 99, 107, 76, 67, 123] rfl

private lemma horb_61_15 : OrbitGood 61 [1, 3, 4, 22, 25, 28] :=
  lift_61 [92, 135, 179, 109, 132, 156, 67, 80, 71, 128, 184, 118, 76, 113, 141, 111, 83, 124, 139, 100, 85, 90] rfl

private lemma horb_61_16 : OrbitGood 61 [1, 4, 5, 6, 24, 25] :=
  lift_61 [86, 114, 135, 194, 212, 173, 191, 159, 117, 170, 111, 64, 172, 207, 144, 179, 201, 142, 205, 80, 101, 193, 13, 65] rfl

private lemma horb_61_17 : OrbitGood 61 [1, 5, 7, 8, 9, 19] :=
  lift_61 [78, 113, 187, 99, 86, 170, 111, 135, 107, 179, 72, 145, 90, 212, 177, 132, 185, 95, 92, 73, 102, 88, 60] rfl

private lemma horb_61_18 : OrbitGood 61 [1, 4, 24, 25, 28, 29] :=
  lift_61 [67, 198, 208, 201, 191, 173, 107, 128, 170, 193, 145, 72, 100, 153, 176, 79, 90, 69, 121, 101, 2, 164, 92] rfl

private lemma horb_61_19 : OrbitGood 61 [1, 4, 9, 10, 24, 28] :=
  lift_61 [99, 151, 86, 142, 205, 160, 144, 173, 102, 165, 100, 123, 62, 149, 116, 128, 79, 93, 156, 159, 65, 9, 69] rfl

private lemma horb_61_20 : OrbitGood 61 [1, 4, 5, 14, 18, 26] :=
  lift_61 [79, 135, 93, 114, 104, 81, 142, 144, 100, 170, 128, 86, 65, 107, 138, 149, 145, 185, 96, 201, 2] rfl

private lemma horb_61_21 : OrbitGood 61 [1, 3, 4, 5, 7, 24] :=
  lift_61 [99, 71, 170, 128, 116, 134, 88, 104, 160, 191, 212, 132, 90, 151, 155, 172, 152, 120, 64, 74, 85, 72, 163, 192] rfl

private lemma horb_61_22 : OrbitGood 61 [1, 3, 4, 5, 24, 27] :=
  lift_61 [99, 159, 135, 185, 111, 149, 181, 74, 92, 76, 72, 142, 107, 212, 125, 172, 64, 134, 201, 83, 116, 73, 3, 184] rfl

private lemma horb_61_23 : OrbitGood 61 [1, 3, 4, 5, 13, 18] :=
  lift_61 [92, 128, 132, 90, 212, 123, 124, 103, 116, 170, 81, 78, 102, 67, 139, 83, 187, 193, 118, 130, 107, 62] rfl

private lemma horb_61_24 : OrbitGood 61 [1, 3, 4, 5, 11, 13] :=
  lift_61 [92, 128, 156, 118, 142, 170, 160, 102, 187, 185, 184, 212, 76, 81, 200, 65, 97, 71, 153, 211, 48, 107, 66] rfl

private lemma horb_61_25 : OrbitGood 61 [1, 3, 5, 8, 13, 25] :=
  lift_61 [78, 139, 177, 198, 102, 158, 179, 130, 207, 146, 71, 116, 88, 192, 86, 114, 103, 138, 164, 173, 94, 1] rfl

private lemma horb_61_26 : OrbitGood 61 [1, 3, 4, 5, 7, 13] :=
  lift_61 [92, 71, 132, 128, 212, 170, 143, 76, 116, 201, 67, 88, 137, 73, 90, 102, 158, 101, 125, 86, 72, 25, 145] rfl

private lemma horb_61_27 : OrbitGood 61 [1, 2, 3, 4, 5, 13] :=
  lift_61 [62, 208, 174, 173, 125, 128, 65, 200, 185, 177, 124, 83, 143, 67, 95, 191, 206, 79, 116, 85, 97, 30, 102, 80] rfl

private lemma horb_61_28 : OrbitGood 61 [1, 3, 4, 5, 9, 13] :=
  lift_61 [99, 185, 78, 130, 125, 179, 141, 120, 97, 191, 128, 116, 114, 132, 188, 83, 139, 193, 199, 198, 143, 65, 72] rfl

private lemma horb_61_29 : OrbitGood 61 [1, 3, 4, 5, 13, 16] :=
  lift_61 [92, 135, 125, 104, 124, 65, 88, 192, 141, 199, 187, 64, 191, 80, 102, 149, 76, 178, 118, 75, 1, 62, 66] rfl

private lemma horb_61_30 : OrbitGood 61 [1, 3, 4, 5, 13, 25] :=
  lift_61 [92, 135, 118, 88, 149, 185, 99, 141, 187, 177, 95, 65, 191, 208, 64, 127, 114, 71, 120, 172, 80, 131] rfl

private lemma horb_61_31 : OrbitGood 61 [1, 3, 4, 5, 13, 27] :=
  lift_61 [92, 128, 125, 90, 131, 212, 163, 191, 107, 81, 123, 187, 185, 211, 127, 62, 85, 86, 94, 72, 88, 68, 2, 8] rfl

private lemma horb_61_32 : OrbitGood 61 [1, 4, 5, 9, 13, 14] :=
  lift_61 [79, 201, 191, 114, 179, 149, 194, 102, 72, 172, 87, 173, 186, 116, 94, 73, 67, 111, 16, 142, 68, 144, 65, 80] rfl

private lemma horb_61_33 : OrbitGood 61 [1, 11, 13, 14, 21, 29] :=
  lift_61 [78, 95, 207, 99, 153, 173, 193, 159, 145, 72, 149, 71, 69, 152, 130, 108, 102, 117, 120, 167, 114, 64] rfl

set_option maxRecDepth 16000 in
private lemma sieve_61 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 61 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 61 ≤ s * x i % (7 * 61) ∧ s * x i % (7 * 61) ≤ 6 * 61 := by
  refine prime_sieve_of_certs (p := 61) (m := 30) (depth := 5)
    (by norm_num) (by omega) rfl (by change 30 < 32; omega)
    bm_61 orbs_61 root61.cert hbm_61 root61.proper root61.checked ?_
  intro oi hoi
  have hbound : oi < 34 := by simpa [orbs_61] using hoi
  interval_cases oi
  exacts [horb_61_0, horb_61_1, horb_61_2, horb_61_3, horb_61_4, horb_61_5, horb_61_6, horb_61_7, horb_61_8, horb_61_9, horb_61_10, horb_61_11, horb_61_12, horb_61_13, horb_61_14, horb_61_15, horb_61_16, horb_61_17, horb_61_18, horb_61_19, horb_61_20, horb_61_21, horb_61_22, horb_61_23, horb_61_24, horb_61_25, horb_61_26, horb_61_27, horb_61_28, horb_61_29, horb_61_30, horb_61_31, horb_61_32, horb_61_33]


private def bm_67 : BMap :=
  .n (.n (.n (.n (.n (.n (.z) (.l 89456682)) (.n (.l 4581300360) (.z))) (.n (.n (.l 4353786241) (.z)) (.n (.l 1226908804) (.z)))) (.n (.n (.n (.l 6442958851) (.z)) (.n (.l 608768580) (.z))) (.n (.n (.l 4435575856) (.z)) (.n (.l 1384450128) (.z))))) (.n (.n (.n (.n (.l 8321499151) (.z)) (.n (.l 4867769416) (.z))) (.n (.n (.l 4397215840) (.z)) (.n (.l 1245844112) (.z)))) (.n (.n (.n (.l 6449794561) (.z)) (.n (.l 76695844) (.z))) (.n (.n (.l 4572078864) (.z)) (.n (.l 1409942850) (.z)))))) (.n (.n (.n (.n (.n (.l 511) (.l 174762)) (.n (.l 3364391048) (.z))) (.n (.n (.l 811622593) (.z)) (.n (.l 2223277204) (.z)))) (.n (.n (.n (.l 251688961) (.z)) (.n (.l 2418315812) (.z))) (.n (.n (.l 1108919824) (.z)) (.n (.l 676372802) (.z))))) (.n (.n (.n (.n (.l 33030151) (.z)) (.n (.l 2299667528) (.z))) (.n (.n (.l 1636177952) (.z)) (.n (.l 2770878992) (.z)))) (.n (.n (.n (.l 940442369) (.z)) (.n (.l 2454194468) (.z))) (.n (.n (.l 1143091480) (.z)) (.n (.l 713118722) (.z))))))
private def orbs_67 : List (List ℕ) := [[1, 2, 3, 4, 5, 6], [1, 2, 3, 25, 31, 33], [1, 2, 5, 6, 7, 8], [1, 5, 6, 7, 8, 11], [1, 5, 6, 7, 8, 13], [1, 3, 12, 15, 27, 28], [1, 4, 20, 24, 28, 32], [1, 3, 9, 16, 25, 26], [1, 5, 6, 7, 8, 26], [1, 4, 18, 19, 20, 28], [1, 2, 11, 27, 29, 31], [1, 4, 5, 6, 7, 11], [1, 2, 10, 11, 12, 13], [1, 3, 15, 16, 21, 31], [1, 2, 11, 13, 24, 32], [1, 4, 5, 6, 7, 17], [1, 2, 10, 11, 12, 14], [1, 3, 4, 20, 24, 28], [1, 3, 7, 10, 17, 31], [1, 3, 14, 17, 30, 31], [1, 3, 5, 7, 12, 17], [1, 2, 11, 13, 20, 24], [1, 4, 6, 20, 24, 28], [1, 3, 14, 15, 17, 31], [1, 4, 6, 19, 20, 28], [1, 4, 5, 6, 7, 28], [1, 2, 10, 11, 12, 27], [1, 3, 4, 19, 20, 28], [1, 4, 15, 19, 20, 28], [1, 5, 6, 11, 13, 16], [1, 2, 5, 7, 12, 22], [1, 3, 4, 20, 23, 24], [1, 2, 3, 5, 7, 12], [1, 4, 27, 28, 29, 31], [1, 4, 5, 6, 11, 23], [1, 4, 6, 19, 30, 31], [1, 2, 11, 12, 13, 15], [1, 4, 5, 6, 11, 30], [1, 5, 6, 8, 11, 30], [1, 2, 5, 11, 12, 13], [1, 4, 5, 6, 9, 17], [1, 4, 5, 6, 20, 28], [1, 4, 5, 6, 27, 28], [1, 5, 6, 28, 29, 30], [1, 3, 5, 11, 12, 21], [1, 4, 6, 7, 10, 11], [1, 6, 7, 8, 10, 13], [1, 4, 5, 9, 11, 13], [1, 2, 13, 15, 17, 32], [1, 4, 5, 9, 13, 14], [1, 4, 5, 9, 13, 17], [1, 2, 17, 18, 19, 20], [1, 3, 10, 11, 21, 31], [1, 3, 4, 5, 9, 13], [1, 4, 5, 9, 13, 25], [1, 3, 4, 5, 7, 24], [1, 3, 4, 5, 20, 30], [1, 3, 4, 5, 27, 30], [1, 2, 11, 18, 20, 29], [1, 3, 4, 5, 7, 13], [1, 2, 3, 4, 5, 13]]
private def ctx67 : ModContext := ⟨67, 33, bm_67.get 0, orbs_67⟩

set_option maxRecDepth 8000 in
private lemma hbm_67 : checkBMapRange 67 33 bm_67 6 0 = true := rfl


set_option maxRecDepth 6000 in
private def root67_6 : CheckedMod ctx67 4 33 8589934591 [6, 1] :=
  CheckedMod.packed 6 7 6
    0x4105f5881c45b889c209906e23028264c9c9b9e0a481c6ca0a367585320c920fa46da0ca895b5c20d93283e7375d4944df39bac1ea1c4b1e3ce34187943abcc92689c7a0f33e48328540e2e9c721780a8224c268228ea27374f50d879075baa22736e571338399270f38d845e39a3d9f58571238d844e36127ce6abc9227be7379279139b8a34736dd649c69968324ea0c1ccd580a07a46ea0c34956009e813a7b46b9fb5cbac13ec3a8356e72e3e91baf9c67a49be7549968e6c1e9b48826e347550e24144db3abc9b66fbc834dd69b3938a26934d9d5d1af2d65427506544eb27a8730529c20e13cca0e296c187b25b84759275e4da66baf38a27116193bc4ec27513a38cd864271138113c506996c22f3a838a26d33de8281c4eb844f68dc3d039ab38c75a271d40e6a9cd9207a27375c41a371068dd3d068eae2079ba7a0a356f70eb648bae367551b68e68a44f32937903cdd45e41f3d3efa0cbc94bc6ba812ae0e70e9e48a0eb87d6513cee02cb089be81edf759375c2b40b0fb26f30e3acd4d241d7193ece3641a826460da8da2f158e11418345078d879375814942320d4052409a83481490279051a2915005d789349e68a44eb0f1a693ce771301940a28148e237b101450284da2a14031f088ba4f0c740a2e92883ad082e306d834e190280b0c171c8be4b04546a83131c93944220e0f02889c34d3e8b046382c0a28114989604011d50c105362010c0be2c20fb080b08a060a2000b0a1268a89215f51e612750a69
    rfl rfl

set_option maxRecDepth 6000 in
private def root67_7 : CheckedMod ctx67 4 65 8589934559 [7, 1] :=
  CheckedMod.packed 6 7 6
    0x1569733d785aa6ae7640697261a54c5eb0b91a81e62f603215da2f9c81b0979840f354d85b0dbe8aa5c3a812a9e59a0cb08aa5c3d63030fa26464e5ce0350657ac84a825210e34b472732a9a2a9acaf6055736e044d03976fa062a6a301cc2fe041737e03975ab472e67aeb33d7281a6d840f5fb672e6fc0730bd2d85d6679a71b011f81836a0399211f818335a81b7cf33b269c66c0780bf013501cdb30b480fb469d27193951c7d8269b3cd32b611f81833df6d881a3bc0d9c759c70240c1326366c0c1dd65f03279c0fb274af68d9ec930bd72301e4c3f01e6554c262aa131550166c2cc7d06d134c8740c146c037733b7da269b2ce06df60bac2061c211164b34197d180c2f96dc26c0c2b4f3613311859b092404f448e6cb461a79c59b67406f9e83500c005f809a30e7cd3e0ef97019c616f9a7c1cb308b30ba4db81ec0be593671a617514206e130bab42b985b
    rfl rfl

set_option maxRecDepth 6000 in
private def root67_13 : CheckedMod ctx67 4 4097 8589934495 [13, 1] :=
  CheckedMod.packed 6 7 6
    0x1685781b759c9aee9a2bbac1b6059c651365c758af1acb6e3ac53a16d74a001566ca139b6ba509cdc48fc0910ea533eb424c9d0ac9581984c20af324bbce42cd04fae916ef1e597365e499a614d9359b84e4d94ba2f326c3c99ccd6d834d379b5a160dee30f249b26d5a070d762f0c0c9b1180cc2473cc9aef390b35c5d1351671781e64de9bac9af0030ba4b2509aed792859362ef250b31649935d645e49937a6eb26bf02ae913072e9275b80c244b9cc3c956d85cce6205d2b09f6204cd781e713a51f61b4cec2ac3699b89a4db5ce36d858ce61e6dcab26f24dc59739118173a1b3856d680db5d635e071b3aae8b8702eb36e584e407144f633f03a50057cc40d93c15d7b0364eb673b5eace116f437b03a4ba303ae539170ce02a816d725d170e4026016ce259b71c2eb6e3821249685a4892f0248bb6049e361759caf667b03a4c4093ced4d14a182603743fb011606407103781cc8b03a8179d25d661e76ce0584d23f00a2912ec22b25615de45d592a61
    rfl rfl

set_option maxRecDepth 6000 in
private def root67_14 : CheckedMod ctx67 4 8193 8589930399 [14, 1] :=
  CheckedMod.packed 6 7 6
    0xb02a463e7018b3ea56507d55a5a11258995d2556a3c05c0b6911903eda15751f550316a98180c40d7550316a62c4d33022b568d31145cc69045573bcd40aa2e2d773063e91aeabeb255e5563d42bca2c6622b350c54da78c55445cea3cd3eab8b649171670349232026de54d078c560b88e6cd48db550378d55242b66aa6f18b9a863cd2b5741e692815adac83ca440d5cd17d0317ad9a81a2f2cfa14e30b204d18b3e856d758da588d45e696aa22faed98f20d2dd1320710869881bea20cb09104352294236895e11955235d245ae6aa663eab8a54a07d155442f614c54b70a6bed1a4d2ad949e7d58a987cc26da78d47de30d52d0f4180daa4d2aa37de64df7993502a260f7a31849e2c61322801805278c6dc0d19a940f195981579a494a59
    rfl rfl

set_option maxRecDepth 6000 in
private def root67_20 : CheckedMod ctx67 4 524289 8589922207 [20, 1] :=
  CheckedMod.packed 6 7 6
    0x10699093e742f35eca44b209409dc88aae91cfaa62d4c5563939042726d5621364e61570f87f0055588c695716b0ace26c87672c570de4d9ee124e2cce75285c8cbaaa50b8b575a84fa5ed425bc081d4cd0853702a81f0c180a695480881546080f816152a089e44154c344aaf61d275a55a499f0b4cf27d03da6793e81ecc725bc58f2b5e3a793e99eda7280e3483805978d81585f616375f31a5aac81e6c18834b267f84f09794bd0176026126607ebaab101d3b80ea04c24eaa852a084f087823c0de120501b9e3a8130e98fa1710828cd82641301f981747c09a84ec2247132724eab5c7d541a27107231c58e1e2a1164e54d254f694080e26a07d974e4fc0aba673a7b3de40a93503eaa75874e4d57cfa59
    rfl rfl

set_option maxRecDepth 6000 in
private def root67_21 : CheckedMod ctx67 4 1048577 8589397919 [21, 1] :=
  CheckedMod.packed 6 7 6
    0xf42c1b8c1d0995944c3748310934cb0621f098df80e1cb9a2f34742cafcf78c385731d699a60f3707b8c11cc2ed525a4e4263ed64522e131f6b38712395338b5ce14976c426196742c2b577da55f900080f4248b2f38fc277391c2a93ccb10b87abcb6217d58db07427bead0609e112389e48b84ea7a459a2c96d24dc3d744e379a6572ce87d011b5c9e6976e1a916b9b6d1c91e5afd53d8df06b2613e62eca57881cc079727de6572ef6f0f5c913d737cc7985ee23761ba8dc11e43571b9e9eb90a7095e13d21e88f4a363903c5c44f2d7a93cc985b0bd340990936742f58063648b8636757d230f402e1e4f24e185be7f7e127d244ec0293c48a459c2f16da3a16de30baa1
    rfl rfl

set_option maxRecDepth 6000 in
private def root67_26 : CheckedMod ctx67 4 33554433 8588349343 [26, 1] :=
  CheckedMod.packed 6 7 6
    0x109cec082c663a17942e043461212c8e7613cbac3c616ea0aa9650a05b2c2b214f0a72a4a3cac07d6d686040f2ee106f0b885d0ae6c760a70acf1ca1f680b90545d259d3d92c451e32309d8e054111db28986aa26290d7553915213ec415540993943810519cc2064296ce54d96d1550b20f39d26d9395445575dcece50ba63c84e02367140c1ca214c811515750a73a8170c51139d4228aba673a7b2db84e0551510ab3a81ede399590e78c355631d214b549e64b36d639e54b539cc2cdbc5ab8e59536d62d576ac7286c1cf16a531d2d4699
    rfl rfl

set_option maxRecDepth 6000 in
private def root67_27 : CheckedMod ctx67 4 67108865 8554794911 [27, 1] :=
  CheckedMod.packed 6 7 6
    0x21030a44d9c5e1254e85f90554c95490391338c6fbaaa6742653a0aee13a14b4897489e78695417271239b0fae93499d505dd31384050c28e24938205140aa25c2bb61585c4e4695844c35dd54d055875c5cced3ae26d7755341539cc94a02ec255a585a276168e4192a5751230654f5d688b2ec2d1aeeaa6834ab68642b952f587ab3d42125c7a0d13abb4dc54e69b89989f5e916503c5d02560a2bd380a3c197a445215d271f0bd74c8b757493adaf40632f5c5e68f680ba28a0e96bd7d85d275c4eecaa160b9028264bb09b4a12cd780c1c55225d02dab0beba5114173adeaae9425aed87cb7525d3a69
    rfl rfl

set_option maxRecDepth 6000 in
private def root67_33 : CheckedMod ctx67 4 4294967297 8487686047 [33, 1] :=
  CheckedMod.packed 6 7 6
    0x5a024d55a05eb0b2ad1b02f5c45537d535b07be9b8dad984dc855803d3d527cf4d536ad0aa6b58b34e174d6b32ea66c00236b916f36d2eb27dd6da5958aa6b9ad84de344f58df64f616b9c161380fa828be99968becc0e27dd3d95d8816b0ba4041040b69940dc2ea75a7db71380fc8c0489699bc8c30274282dba4e3c5ba6d44f80d6a1
    rfl rfl

set_option maxRecDepth 6000 in
private def root67 : CheckedMod ctx67 5 1 8589934591 [1] :=
  CheckedMod.branch 0 [10] rfl rfl
    (CheckedKids.cons (a := 6) rfl root67_6
      (CheckedKids.cons (a := 7) rfl root67_7
      (CheckedKids.cons (a := 13) rfl root67_13
      (CheckedKids.cons (a := 14) rfl root67_14
      (CheckedKids.cons (a := 20) rfl root67_20
      (CheckedKids.cons (a := 21) rfl root67_21
      (CheckedKids.cons (a := 26) rfl root67_26
      (CheckedKids.cons (a := 27) rfl root67_27
      (CheckedKids.cons (a := 33) rfl root67_33
      (CheckedKids.nil rfl))))))))))

private lemma lift_67 {a b c d e f : ℕ} (S : List ℕ)
    (h : checkLiftRows (buildSRows 67 48 2 a b c d e f S) = true) :
    OrbitGood 67 [a,b,c,d,e,f] :=
  orbitGood_of_checkLiftRows (by norm_num) (by omega) rfl rfl S h

private lemma horb_67_0 : OrbitGood 67 [1, 2, 3, 4, 5, 6] :=
  lift_67 [72, 204, 223, 83, 73, 170, 135, 118, 228, 103, 100, 150, 94, 185, 220, 193, 12, 219, 68, 138, 87, 214, 90, 38, 81] rfl

private lemma horb_67_1 : OrbitGood 67 [1, 2, 3, 25, 31, 33] :=
  lift_67 [72, 151, 218, 87, 207, 136, 213, 79, 225, 80, 171, 97, 108, 184, 178, 228, 170, 153, 159, 83, 3, 45, 131] rfl

private lemma horb_67_2 : OrbitGood 67 [1, 2, 5, 6, 7, 8] :=
  lift_67 [73, 101, 232, 144, 172, 186, 211, 207, 136, 124, 83, 167, 92, 87, 122, 206, 164, 123, 152, 3, 97, 191, 72] rfl

private lemma horb_67_3 : OrbitGood 67 [1, 5, 6, 7, 8, 11] :=
  lift_67 [73, 111, 82, 110, 185, 223, 124, 195, 128, 225, 90, 69, 188, 72, 120, 212, 115, 165, 78, 213, 146, 10] rfl

private lemma horb_67_4 : OrbitGood 67 [1, 5, 6, 7, 8, 13] :=
  lift_67 [100, 209, 149, 111, 232, 124, 103, 69, 159, 186, 135, 216, 110, 87, 177, 68, 212, 99, 80, 171, 139, 72, 74, 97, 211] rfl

private lemma horb_67_5 : OrbitGood 67 [1, 3, 12, 15, 27, 28] :=
  lift_67 [75, 135, 111, 157, 153, 206, 72, 86, 78, 108, 88, 125, 142, 89, 165, 164, 185, 71, 188, 74, 6, 93, 80] rfl

private lemma horb_67_6 : OrbitGood 67 [1, 4, 20, 24, 28, 32] :=
  lift_67 [69, 206, 137, 214, 104, 230, 167, 207, 232, 125, 209, 83, 159, 129, 107, 86, 92, 181, 204, 153, 78, 110, 80] rfl

private lemma horb_67_7 : OrbitGood 67 [1, 3, 9, 16, 25, 26] :=
  lift_67 [72, 149, 135, 73, 172, 192, 195, 156, 132, 209, 89, 128, 207, 164, 136, 118, 79, 165, 71, 99, 81, 95, 5] rfl

private lemma horb_67_8 : OrbitGood 67 [1, 5, 6, 7, 8, 26] :=
  lift_67 [73, 101, 111, 230, 193, 221, 218, 234, 213, 192, 158, 104, 173, 185, 166, 164, 69, 97, 118, 96, 76, 216] rfl

private lemma horb_67_9 : OrbitGood 67 [1, 4, 18, 19, 20, 28] :=
  lift_67 [69, 221, 103, 228, 137, 181, 72, 136, 101, 139, 163, 198, 205, 117, 110, 164, 193, 149, 106, 115, 75, 81, 73] rfl

private lemma horb_67_10 : OrbitGood 67 [1, 2, 11, 27, 29, 31] :=
  lift_67 [80, 186, 207, 136, 202, 122, 228, 164, 171, 151, 200, 135, 129, 87, 193, 90, 107, 213, 79, 104, 115, 78] rfl

private lemma horb_67_11 : OrbitGood 67 [1, 4, 5, 6, 7, 11] :=
  lift_67 [87, 115, 136, 221, 89, 145, 227, 156, 100, 128, 101, 212, 103, 86, 170, 73, 114, 187, 124, 68, 97, 3, 71] rfl

private lemma horb_67_12 : OrbitGood 67 [1, 2, 10, 11, 12, 13] :=
  lift_67 [72, 230, 170, 209, 69, 184, 198, 117, 228, 165, 157, 136, 214, 211, 71, 160, 174, 181, 207, 191, 85, 92, 8] rfl

private lemma horb_67_13 : OrbitGood 67 [1, 3, 15, 16, 21, 31] :=
  lift_67 [68, 213, 220, 172, 171, 174, 94, 118, 76, 157, 97, 135, 96, 104, 85, 184, 150, 139, 107, 164, 228, 71] rfl

private lemma horb_67_14 : OrbitGood 67 [1, 2, 11, 13, 24, 32] :=
  lift_67 [86, 170, 177, 79, 97, 204, 107, 164, 151, 221, 165, 80, 234, 94, 143, 228, 172, 99, 116, 76, 144, 95, 100, 3] rfl

private lemma horb_67_15 : OrbitGood 67 [1, 4, 5, 6, 7, 17] :=
  lift_67 [87, 108, 150, 143, 103, 142, 107, 118, 68, 212, 144, 86, 216, 153, 214, 195, 227, 222, 93, 128, 82, 2, 78, 97] rfl

private lemma horb_67_16 : OrbitGood 67 [1, 2, 10, 11, 12, 14] :=
  lift_67 [72, 184, 198, 93, 212, 207, 115, 69, 90, 129, 208, 206, 232, 117, 94, 101, 100, 214, 80, 132, 114, 113] rfl

private lemma horb_67_17 : OrbitGood 67 [1, 3, 4, 20, 24, 28] :=
  lift_67 [103, 136, 97, 80, 171, 143, 220, 92, 121, 172, 137, 198, 150, 188, 87, 107, 170, 68, 116, 73, 131] rfl

private lemma horb_67_18 : OrbitGood 67 [1, 3, 7, 10, 17, 31] :=
  lift_67 [79, 96, 75, 149, 114, 145, 80, 89, 135, 132, 106, 71, 82, 150, 144, 87, 176, 93, 76, 172, 178] rfl

private lemma horb_67_19 : OrbitGood 67 [1, 3, 14, 17, 30, 31] :=
  lift_67 [75, 156, 135, 86, 80, 87, 68, 142, 152, 206, 181, 186, 114, 179, 137, 121, 209, 158, 164, 73, 90, 100, 6] rfl

private lemma horb_67_20 : OrbitGood 67 [1, 3, 5, 7, 12, 17] :=
  lift_67 [82, 149, 96, 204, 150, 121, 125, 153, 185, 137, 228, 108, 186, 234, 218, 116, 115, 83, 164, 85, 160, 87, 76] rfl

private lemma horb_67_21 : OrbitGood 67 [1, 2, 11, 13, 20, 24] :=
  lift_67 [80, 221, 94, 218, 157, 228, 151, 69, 136, 87, 163, 234, 213, 177, 123, 164, 214, 100, 127, 200, 107, 1, 79] rfl

private lemma horb_67_22 : OrbitGood 67 [1, 4, 6, 20, 24, 28] :=
  lift_67 [69, 206, 223, 213, 156, 124, 163, 110, 184, 106, 129, 174, 205, 177, 89, 136, 97, 167, 121, 86, 93, 200] rfl

private lemma horb_67_23 : OrbitGood 67 [1, 3, 14, 15, 17, 31] :=
  lift_67 [75, 199, 220, 111, 160, 153, 146, 137, 208, 142, 117, 218, 76, 79, 151, 200, 125, 128, 114, 188, 93, 85, 82] rfl

private lemma horb_67_24 : OrbitGood 67 [1, 4, 6, 19, 20, 28] :=
  lift_67 [69, 221, 103, 177, 96, 110, 93, 83, 87, 143, 99, 171, 172, 214, 153, 108, 144, 136, 113, 209, 90, 76] rfl

private lemma horb_67_25 : OrbitGood 67 [1, 4, 5, 6, 7, 28] :=
  lift_67 [87, 108, 150, 207, 110, 179, 228, 142, 177, 166, 181, 212, 103, 215, 90, 163, 116, 195, 115, 227, 178, 94, 17] rfl

private lemma horb_67_26 : OrbitGood 67 [1, 2, 10, 11, 12, 27] :=
  lift_67 [72, 230, 218, 69, 184, 132, 232, 85, 206, 198, 117, 204, 94, 207, 89, 76, 158, 97, 145, 199, 177, 103, 71] rfl

private lemma horb_67_27 : OrbitGood 67 [1, 3, 4, 19, 20, 28] :=
  lift_67 [103, 150, 204, 96, 114, 90, 138, 87, 181, 211, 99, 177, 135, 220, 125, 143, 191, 97, 144, 86, 124, 6] rfl

private lemma horb_67_28 : OrbitGood 67 [1, 4, 15, 19, 20, 28] :=
  lift_67 [69, 174, 181, 184, 108, 111, 223, 163, 211, 128, 156, 73, 87, 177, 129, 100, 151, 152, 170, 110, 83, 93, 10] rfl

private lemma horb_67_29 : OrbitGood 67 [1, 5, 6, 11, 13, 16] :=
  lift_67 [73, 200, 202, 171, 179, 79, 129, 97, 207, 88, 165, 164, 124, 75, 223, 136, 216, 93, 96, 85, 94, 68, 111] rfl

private lemma horb_67_30 : OrbitGood 67 [1, 2, 5, 7, 12, 22] :=
  lift_67 [73, 101, 221, 170, 90, 211, 94, 214, 157, 78, 158, 220, 150, 80, 178, 108, 111, 207, 96, 197, 87] rfl

private lemma horb_67_31 : OrbitGood 67 [1, 3, 4, 20, 23, 24] :=
  lift_67 [103, 68, 150, 218, 213, 80, 164, 76, 151, 121, 156, 72, 184, 117, 146, 214, 75, 114, 79, 143, 106, 110, 97] rfl

private lemma horb_67_32 : OrbitGood 67 [1, 2, 3, 5, 7, 12] :=
  lift_67 [79, 177, 80, 204, 216, 83, 144, 213, 125, 214, 150, 228, 185, 172, 162, 75, 135, 186, 151, 110, 97, 12, 88] rfl

private lemma horb_67_33 : OrbitGood 67 [1, 4, 27, 28, 29, 31] :=
  lift_67 [69, 131, 214, 110, 137, 144, 104, 97, 150, 113, 92, 228, 94, 122, 117, 135, 159, 124, 212, 72, 158, 2] rfl

private lemma horb_67_34 : OrbitGood 67 [1, 4, 5, 6, 11, 23] :=
  lift_67 [87, 101, 136, 150, 206, 214, 232, 120, 128, 200, 228, 139, 137, 162, 172, 170, 68, 73, 111, 149, 69, 102, 2] rfl

private lemma horb_67_35 : OrbitGood 67 [1, 4, 6, 19, 30, 31] :=
  lift_67 [69, 181, 202, 160, 122, 220, 214, 92, 230, 174, 118, 76, 167, 113, 136, 162, 143, 204, 232, 79, 68] rfl

private lemma horb_67_36 : OrbitGood 67 [1, 2, 11, 12, 13, 15] :=
  lift_67 [80, 101, 228, 165, 69, 129, 207, 199, 213, 73, 218, 158, 155, 191, 85, 141, 177, 90, 68, 144, 113, 74] rfl

private lemma horb_67_37 : OrbitGood 67 [1, 4, 5, 6, 11, 30] :=
  lift_67 [87, 143, 221, 115, 207, 186, 213, 234, 106, 145, 129, 137, 125, 73, 153, 81, 94, 215, 107, 139, 135, 76, 71] rfl

private lemma horb_67_38 : OrbitGood 67 [1, 5, 6, 8, 11, 30] :=
  lift_67 [73, 200, 111, 216, 149, 230, 103, 188, 125, 219, 190, 195, 120, 228, 68, 186, 202, 104, 122, 129, 96, 72] rfl

private lemma horb_67_39 : OrbitGood 67 [1, 2, 5, 11, 12, 13] :=
  lift_67 [73, 101, 228, 87, 69, 172, 157, 170, 229, 68, 188, 158, 107, 81, 179, 165, 202, 204, 85, 135, 72, 83, 79] rfl

private lemma horb_67_40 : OrbitGood 67 [1, 4, 5, 6, 9, 17] :=
  lift_67 [101, 136, 149, 115, 82, 131, 87, 205, 206, 113, 198, 186, 72, 68, 97, 223, 137, 76, 79, 153, 121, 73] rfl

private lemma horb_67_41 : OrbitGood 67 [1, 4, 5, 6, 20, 28] :=
  lift_67 [87, 143, 101, 160, 221, 193, 75, 209, 128, 93, 108, 205, 150, 181, 68, 115, 120, 104, 200, 92, 138] rfl

private lemma horb_67_42 : OrbitGood 67 [1, 4, 5, 6, 27, 28] :=
  lift_67 [94, 150, 206, 207, 129, 107, 228, 185, 73, 186, 220, 144, 179, 116, 90, 69, 230, 188, 81, 82, 173] rfl

private lemma horb_67_43 : OrbitGood 67 [1, 5, 6, 28, 29, 30] :=
  lift_67 [73, 104, 186, 164, 192, 139, 108, 209, 190, 167, 101, 232, 92, 225, 111, 109, 185, 137, 213, 114, 170, 5] rfl

private lemma horb_67_44 : OrbitGood 67 [1, 3, 5, 11, 12, 21] :=
  lift_67 [82, 220, 111, 80, 150, 151, 178, 128, 186, 73, 172, 188, 185, 144, 83, 116, 121, 107, 165, 68, 89, 79] rfl

private lemma horb_67_45 : OrbitGood 67 [1, 4, 6, 7, 10, 11] :=
  lift_67 [69, 181, 110, 156, 124, 129, 232, 216, 89, 143, 179, 144, 108, 213, 87, 92, 195, 199, 113, 214, 79, 72, 9] rfl

private lemma horb_67_46 : OrbitGood 67 [1, 6, 7, 8, 10, 13] :=
  lift_67 [79, 107, 186, 172, 199, 110, 230, 76, 163, 82, 218, 93, 209, 114, 185, 111, 90, 106, 167, 75, 174, 223] rfl

private lemma horb_67_47 : OrbitGood 67 [1, 4, 5, 9, 11, 13] :=
  lift_67 [87, 221, 121, 193, 206, 207, 129, 209, 198, 110, 69, 199, 171, 72, 124, 214, 111, 82, 170, 142, 83, 219] rfl

private lemma horb_67_48 : OrbitGood 67 [1, 2, 13, 15, 17, 32] :=
  lift_67 [93, 218, 230, 125, 104, 232, 108, 117, 198, 193, 131, 164, 151, 107, 87, 228, 221, 96, 118, 186, 101, 121, 85] rfl

private lemma horb_67_49 : OrbitGood 67 [1, 4, 5, 9, 13, 14] :=
  lift_67 [87, 108, 195, 75, 129, 200, 159, 221, 207, 114, 117, 215, 199, 185, 136, 115, 139, 216, 90, 153, 89, 12, 104, 86] rfl

private lemma horb_67_50 : OrbitGood 67 [1, 4, 5, 9, 13, 17] :=
  lift_67 [87, 108, 188, 114, 75, 153, 186, 149, 118, 132, 167, 164, 101, 227, 181, 216, 113, 160, 97, 71, 151, 31] rfl

private lemma horb_67_51 : OrbitGood 67 [1, 2, 17, 18, 19, 20] :=
  lift_67 [79, 218, 170, 232, 87, 132, 228, 167, 221, 93, 199, 122, 211, 69, 174, 80, 230, 90, 153, 113, 124, 3, 83] rfl

private lemma horb_67_52 : OrbitGood 67 [1, 3, 10, 11, 21, 31] :=
  lift_67 [72, 136, 213, 157, 93, 78, 125, 149, 212, 73, 171, 111, 96, 185, 137, 170, 198, 167, 146, 218, 132, 81] rfl

private lemma horb_67_53 : OrbitGood 67 [1, 3, 4, 5, 9, 13] :=
  lift_67 [110, 136, 199, 164, 90, 80, 111, 101, 139, 69, 125, 99, 213, 150, 234, 85, 142, 138, 8, 120, 76, 82, 117] rfl

private lemma horb_67_54 : OrbitGood 67 [1, 4, 5, 9, 13, 25] :=
  lift_67 [87, 221, 206, 193, 121, 157, 167, 72, 205, 228, 214, 186, 198, 113, 188, 101, 142, 103, 170, 131, 89, 100] rfl

private lemma horb_67_55 : OrbitGood 67 [1, 3, 4, 5, 7, 24] :=
  lift_67 [110, 90, 174, 171, 150, 199, 115, 228, 95, 132, 144, 195, 220, 153, 82, 104, 138, 213, 69, 152, 212, 3, 118, 10] rfl

private lemma horb_67_56 : OrbitGood 67 [1, 3, 4, 5, 20, 30] :=
  lift_67 [103, 150, 204, 234, 135, 157, 192, 211, 101, 164, 170, 72, 200, 132, 69, 78, 181, 167, 121, 104, 73, 82] rfl

private lemma horb_67_57 : OrbitGood 67 [1, 3, 4, 5, 27, 30] :=
  lift_67 [103, 211, 135, 188, 125, 143, 68, 138, 232, 234, 192, 153, 202, 158, 200, 164, 107, 132, 221, 71, 99, 111] rfl

private lemma horb_67_58 : OrbitGood 67 [1, 2, 11, 18, 20, 29] :=
  lift_67 [80, 221, 73, 218, 204, 69, 184, 128, 220, 136, 144, 103, 227, 129, 122, 117, 207, 97, 232, 86, 96, 79, 110, 82] rfl

private lemma horb_67_59 : OrbitGood 67 [1, 3, 4, 5, 7, 13] :=
  lift_67 [103, 150, 178, 234, 211, 213, 125, 69, 181, 78, 90, 157, 221, 135, 86, 136, 80, 144, 116, 88, 111, 74, 76, 1] rfl

private lemma horb_67_60 : OrbitGood 67 [1, 2, 3, 4, 5, 13] :=
  lift_67 [72, 228, 191, 186, 142, 151, 164, 207, 199, 143, 108, 137, 139, 116, 87, 223, 211, 69, 206, 3, 178, 158, 174] rfl

set_option maxRecDepth 16000 in
private lemma sieve_67 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 67 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 67 ≤ s * x i % (7 * 67) ∧ s * x i % (7 * 67) ≤ 6 * 67 := by
  refine prime_sieve_of_certs (p := 67) (m := 33) (depth := 6)
    (by norm_num) (by omega) rfl (by change 33 < 64; omega)
    bm_67 orbs_67 root67.cert hbm_67 root67.proper root67.checked ?_
  intro oi hoi
  have hbound : oi < 61 := by simpa [orbs_67] using hoi
  interval_cases oi
  exacts [horb_67_0, horb_67_1, horb_67_2, horb_67_3, horb_67_4, horb_67_5, horb_67_6, horb_67_7, horb_67_8, horb_67_9, horb_67_10, horb_67_11, horb_67_12, horb_67_13, horb_67_14, horb_67_15, horb_67_16, horb_67_17, horb_67_18, horb_67_19, horb_67_20, horb_67_21, horb_67_22, horb_67_23, horb_67_24, horb_67_25, horb_67_26, horb_67_27, horb_67_28, horb_67_29, horb_67_30, horb_67_31, horb_67_32, horb_67_33, horb_67_34, horb_67_35, horb_67_36, horb_67_37, horb_67_38, horb_67_39, horb_67_40, horb_67_41, horb_67_42, horb_67_43, horb_67_44, horb_67_45, horb_67_46, horb_67_47, horb_67_48, horb_67_49, horb_67_50, horb_67_51, horb_67_52, horb_67_53, horb_67_54, horb_67_55, horb_67_56, horb_67_57, horb_67_58, horb_67_59, horb_67_60]


private def bm_71 : BMap :=
  .n (.n (.n (.n (.n (.n (.z) (.l 5639902466)) (.n (.l 18356506904) (.z))) (.n (.n (.l 17280992129) (.z)) (.n (.l 613566756) (.z)))) (.n (.n (.n (.l 30065786883) (.z)) (.n (.l 19479536712) (.z))) (.n (.n (.l 17997958176) (.z)) (.n (.l 4450832912) (.z))))) (.n (.n (.n (.n (.l 33285996575) (.l 357892138)) (.n (.l 20544260232) (.z))) (.n (.n (.l 17585692865) (.z)) (.n (.l 4901348484) (.z)))) (.n (.n (.n (.l 25801268225) (.z)) (.n (.l 2453967396) (.z))) (.n (.n (.l 18842403344) (.z)) (.n (.l 5411973200) (.z)))))) (.n (.n (.n (.n (.n (.l 1023) (.l 2852213770)) (.n (.l 13171234952) (.z))) (.n (.n (.l 3233857985) (.z)) (.n (.l 9802687524) (.z)))) (.n (.n (.n (.l 1006694403) (.z)) (.n (.l 9202901572) (.z))) (.n (.n (.l 6645974064) (.z)) (.n (.l 10806708816) (.z))))) (.n (.n (.n (.n (.l 133169159) (.l 699050)) (.n (.l 9162736840) (.z))) (.n (.n (.l 6493575264) (.z)) (.n (.l 8901398676) (.z)))) (.n (.n (.n (.l 1880884993) (.z)) (.n (.l 9816787236) (.z))) (.n (.n (.l 4710474512) (.z)) (.n (.l 2705498434) (.z))))))
private def orbs_71 : List (List ℕ) := [[1, 2, 3, 4, 5, 6], [1, 2, 3, 7, 33, 35], [1, 2, 3, 22, 33, 35], [1, 2, 3, 15, 33, 35], [1, 4, 5, 6, 7, 11], [1, 3, 10, 26, 29, 32], [1, 2, 17, 26, 28, 30], [1, 2, 3, 22, 24, 25], [1, 4, 5, 6, 9, 14], [1, 3, 8, 23, 31, 32], [1, 4, 5, 6, 9, 30], [1, 4, 5, 6, 11, 14], [1, 4, 5, 6, 13, 14], [1, 3, 11, 12, 23, 26], [1, 4, 5, 6, 14, 20], [1, 3, 20, 26, 29, 32], [1, 3, 5, 20, 25, 30], [1, 4, 5, 6, 14, 31], [1, 2, 26, 28, 30, 34], [1, 2, 6, 22, 24, 25], [1, 3, 11, 12, 23, 31], [1, 3, 5, 11, 12, 23], [1, 4, 5, 6, 16, 20], [1, 4, 5, 6, 20, 30], [1, 2, 12, 14, 26, 33], [1, 4, 5, 6, 13, 30], [1, 3, 18, 26, 29, 32], [1, 4, 5, 6, 29, 30], [1, 4, 5, 6, 30, 31], [1, 2, 12, 26, 28, 30], [1, 2, 5, 6, 7, 8], [1, 5, 6, 7, 8, 11], [1, 5, 6, 7, 8, 13], [1, 2, 10, 11, 12, 13], [1, 4, 13, 23, 27, 31], [1, 2, 3, 17, 26, 28], [1, 2, 17, 26, 27, 28], [1, 5, 6, 8, 11, 14], [1, 2, 5, 12, 14, 26], [1, 2, 5, 6, 8, 14], [1, 5, 6, 8, 13, 14], [1, 3, 4, 20, 24, 32], [1, 3, 5, 11, 12, 25], [1, 4, 9, 17, 26, 33], [1, 2, 10, 11, 12, 26], [1, 2, 5, 10, 11, 12], [1, 2, 3, 5, 11, 12], [1, 3, 18, 19, 21, 32], [1, 3, 4, 15, 18, 33], [1, 4, 6, 10, 13, 14], [1, 5, 6, 21, 30, 31], [1, 3, 4, 15, 23, 33], [1, 4, 15, 23, 33, 34], [1, 2, 3, 12, 26, 28], [1, 3, 5, 11, 16, 25], [1, 5, 6, 29, 30, 32], [1, 2, 12, 26, 27, 28], [1, 5, 6, 11, 17, 32], [1, 3, 4, 5, 29, 32], [1, 4, 23, 26, 27, 31], [1, 3, 5, 8, 29, 32], [1, 2, 26, 27, 28, 29], [1, 3, 5, 20, 21, 30], [1, 4, 6, 10, 16, 31], [1, 4, 6, 10, 16, 33], [1, 3, 4, 5, 11, 32], [1, 3, 4, 5, 7, 29], [1, 3, 12, 22, 25, 28], [1, 4, 16, 30, 33, 34], [1, 4, 5, 9, 17, 19], [1, 6, 7, 8, 9, 15], [1, 4, 5, 26, 30, 31], [1, 3, 4, 5, 20, 30], [1, 3, 12, 25, 26, 33], [1, 4, 5, 30, 31, 32], [1, 4, 5, 13, 30, 31], [1, 3, 4, 5, 13, 30], [1, 2, 12, 13, 28, 30], [1, 4, 5, 13, 30, 34], [1, 3, 4, 10, 23, 33], [1, 3, 4, 12, 25, 33], [1, 3, 4, 12, 30, 33], [1, 3, 4, 5, 18, 26], [1, 3, 5, 8, 11, 25], [1, 4, 23, 30, 33, 34], [1, 4, 6, 14, 20, 34], [1, 3, 4, 5, 7, 11], [1, 3, 4, 30, 32, 33], [1, 4, 30, 32, 33, 34], [1, 3, 4, 7, 10, 11], [1, 2, 5, 30, 32, 34], [1, 4, 14, 18, 22, 26], [1, 3, 10, 11, 25, 31], [1, 3, 4, 5, 18, 20], [1, 3, 4, 5, 12, 18], [1, 2, 7, 13, 28, 30], [1, 3, 4, 5, 18, 32], [1, 3, 4, 5, 7, 18], [1, 3, 4, 5, 13, 18], [1, 3, 4, 5, 18, 19], [1, 3, 4, 5, 18, 25], [1, 3, 4, 10, 18, 33], [1, 3, 7, 10, 17, 31], [1, 3, 4, 22, 30, 33], [1, 3, 4, 27, 30, 33], [1, 3, 4, 17, 30, 33], [1, 3, 4, 10, 30, 33], [1, 3, 4, 7, 30, 33], [1, 2, 20, 21, 22, 23], [1, 2, 5, 12, 14, 19], [1, 4, 6, 30, 33, 34], [1, 2, 11, 13, 15, 24], [1, 4, 13, 30, 33, 34], [1, 3, 7, 18, 25, 28], [1, 4, 29, 30, 33, 34], [1, 4, 22, 23, 26, 30], [1, 3, 4, 5, 11, 25], [1, 3, 5, 11, 20, 25], [1, 2, 3, 4, 5, 12], [1, 2, 3, 5, 7, 12], [1, 3, 4, 5, 9, 12], [1, 3, 4, 5, 20, 23], [1, 3, 4, 23, 31, 32], [1, 4, 9, 10, 11, 26], [1, 2, 5, 13, 28, 30], [1, 3, 4, 5, 13, 23], [1, 3, 4, 22, 23, 26], [1, 3, 4, 17, 25, 33], [1, 3, 4, 5, 25, 29]]
private def ctx71 : ModContext := ⟨71, 35, bm_71.get 0, orbs_71⟩

set_option maxRecDepth 8000 in
private lemma hbm_71 : checkBMapRange 71 35 bm_71 6 0 = true := rfl


set_option maxRecDepth 6000 in
private def root71_6 : CheckedMod ctx71 4 33 34359738367 [6, 1] :=
  CheckedMod.packed 6 7 8
    0xef15da2c2f937092a9bedc35a81b37dd81e6ebb03d0b71a75e85b8faa46b14e22ba991345188a5af5a3c9f4de6e17e2edaa99beeb66fbad9a8dc2df4bbe4269f27557cdedeb48b669ba8bedd6954cde8bbad928d3b0b75a3dd85b8665cd9bba99128b0b1658f5a3c9455a7dd3d3ee12e8aeb64dc05d6c946d06f25dd6c9d450379b41bb022f28da197863c0c75127718ec30f6c9278f75baa62dd45ba0b3de26d18ebc4542c98624e918212f0691e4a1eeb70b9975452e4a5c41b8296f30a8b7291d1893a4db15b0a35a96a52d2a53463429675290beea8da81f36a07cd454c0d226eab03e8d75a495814472a93a66a31a54f33dd269274f46be7a865c2cb45a4e93491e6ab4a1eed70b33685240da3e1380f41a4a17bb6d4099e82ba048f365070264da49c07c2f749526406c60d881b0836006be357818981845b7a1495ada091b699e6ba0d0813381279c27aa6d3681e9c0af6923ce04a169b40fee94d540d71eaafba6942ebe855b5ab50957c9a55375165ec0d2069c0ebe8549582141d3f42d3a6ac0e9a50c0aa14f74935526a13dde99ea9b491e6fa691eed70ac296d340e14dd357523e2db409f41d68c279a8dbe99f546df346179f3ec2fa06ac2c105a8e92283edbb5540c28142da66a85d4d71c0c45d24616ccd0b9bc2217a9ba4836eb85a74d17a16946dded207bad4415349b7d056a4d206a3493e82af76da7d14157b290381a40d446280c45a281a7cd469141fa92a81c08aa828d3ddb81534917d542a7974e84da249b1532124810ec5151633080d08d031b84150860624297092a1248c1c85020491085e140d923024da15b491347848c055509e69b5514692455a7945f6cd144bea426d22a42dd4452a3e91be92268631f814369281446a28134a428a14dd5349a0685020490382140df692850a822da4de33284926476a0e45b49128f3e9a55f6c90009f8181e23e84620606c9a81e7dbaf42da0e0852369f499e9c3c54765e0688e951c8181325534596c5218a59160448e0e1b81361702246a70d1099a18112320262e604894491650e431cc09118032f40aa450aad269586050c88b900d551281551346970c81422d185831f54a1815513a562617d432a1852121548a0093818212265a4a05f54a0554648708ce4291112882144c846410b4640047c08f018212692458e9c1c0236046950c81185b008b811602d3e42a30506099869521238220442107aa0e021a303008581804280848808020e61a54818e02aa0402d404069009200a40002d2a4fc0ab4d27d1671
    rfl rfl

set_option maxRecDepth 6000 in
private def root71_7 : CheckedMod ctx71 4 65 34359738335 [7, 1] :=
  CheckedMod.packed 6 7 8
    0x2036359890351acc481184f8996313c501030c44e227c701b175d645936362b5814a2266259a2b14112cdb8108cd651cca857c0c7112f19b1334f81158d899a7ef508c8f991d193481d1b14ed69ab918bd41826a134e15d86d211999323940d2069a1b1419249034e33596e4669a50c668404e349084e8cdae2f0b26c6c568e5a28d047406ad1a10b39a3978cd899ce2c69aeb1a701cb1acd7214115d68cd899ebc64922b9c2dc0bc751d6a30985824a14588ea2813d2839760e15d1610b0a319c6c8174a14588f333d69734da81836ce81836a11b06b6cf64d73e2691399eb4509b509a67c48c26d407ad1c4e205a589a9eb4b127bd6ce44e239a591ad2cbc50a26e3f510b24caf61648e8a1651a79cc9b08138d269639936a50b26b6cf48e6965f387b0701c7b0bd8103cda81240f8d6edb4c19f0349828126985ea4d10e28495c94a11d425a870e24610e1cb1b691cd2d541720793884072330181240dfd725046679d1b6168d7690a6264a1648e6e2859a736e44d20ce80e6d0458e68e241a701cb1c0736701cb19f0b2cf94c4c92d0b26737142cd39c40d314b8d11e734681edc0734b78a13ce086238f419f134c9bb818a180e16a0599a69446e91cb9b68a479cb2fd045834225ccf61768a079a2936cf58d240f8d6a73881882989c3cce3c8dc30d86341f12c4da079cb549b5cc15ea482e6c21136bd4141122b188a871138d289b371b48e8a35bac81560279c48c67a0e25178d85d6661
    rfl rfl

set_option maxRecDepth 6000 in
private def root71_12 : CheckedMod ctx71 4 2049 34359738271 [12, 1] :=
  CheckedMod.packed 6 7 8
    0x11d4a5295592460c9b250accb6e154ce6d5341551b70aa6b44ac2cd158438a45d48529031e3006213a24cc6893672c6842b389024902fc4a1c48286a2054009cf9270a8df65651a11127132d705c0da069c0aa0d571525a52b22db409b419339c55066c0e446e1cda089c4833db68e038f339b71a669e9b91348335be2b9217308e085016c62d0859d0b4a14d0310c0dad1215b908e8182222e845b0a0888d40bf0446ac4d35142da04fc0a99cdbeaa1558904e249a90c0b13eb1d0355389069c079c6a2d03e79d0f5842e28c9aba11f84a3247c0a1b6cc0a2d4f5094c41c0181f27cf50d5022a863d921b526ea4d02108b81c266051a901cfb6cc39b3d935684090a06c9f6606d4af9cb19f09ccc0b29ce7d9380e6ccf6ce7e0599e993740e324db911ecd4442faa48606239f359589b7eb672a68019b509b395385551a0c270e84cc94b91118866e12398476b0e889671b8a1ad9ca9bedb26e1edbe72ccf50f8596fc1107143456cd2099a681c6fb4734e5296a53c23ea140fb4632a4d97198481c26943d9f8681327d071a3d35bc0a386f8a5f421cd920e36dad0a8793d8b7ce50c961160b0b8499c4d2899e757a08d3699bedc0a274f6ce5a0513b09e819c7b9121029e23d43422660529d12a671ea1c2cb8aa96141438903d352b3283954ce1399388e3d94ec11387044819d12670b88449d6524e2a4a4499093092130cbc4988930125f80ba48f180e65ab0289b3d5a838448b48d6c47944e3681f4adb367920a9ec9c30f0641627e23967283c5000c2715b54824b81031402daa40cb5b40858336710406125a1c1804188860d02a8a072ac3d002a06d023c40b3679be81eca03060689c2200c44b22389b41c58ea4a182c3160189f23b08441226c8bd9181289021f0c0818840c4f936fa0ca4c2ca936a9c67481b8963390c410226c9c56258eafaa79ce281a351a28605946aaa2151928a051666b706855281455adb97e150d8c93eb347126b34a54254b284f21205093816694aa709d213ac285322a844c06280a285636d030c04603cbc944992d026cc4699068952385a6ab625882830ead170c060c6900e06544306940d895236843218cc7c4b1133918725a0627c9f5957140a195011502fc44bc05e00c0f917017602a2650c113e9d6557d3669
    rfl rfl

set_option maxRecDepth 6000 in
private def root71_13 : CheckedMod ctx71 4 4097 34359736223 [13, 1] :=
  CheckedMod.packed 6 7 8
    0xeb0baa87a6c3cad238a49141a2ae991ec54cd288d61bef26c9b1b15c00a70134f28de50d8923fa58174d3ce236350fafe85410c4f127a17c031464ebd1b79d88c45c9ae9e6bc4ea87d2928bc4441087a124b915ad4a225d288dd362698052888f49d7a3362ec97a3251e3636681314d9279d61466ae93a626c402103b148d239375262bef26c9b1b15e81848388e50cd3a3694aeb4f9a89c4fbb1b4a789d8cda3a24df763e820d334a27d7694a6a6e99d033c0674440a0e2348e4d788daebe99d1c46e64c6f28a3794471a9c6a414506c648889256334d53578eae93a6282c09084a848d239261336910179725ce34df409c692abbcc1b5579352360dad44919e94471b4f4c859baa69447aa99b5bc5bc9924a154e74da89e4ddb11ea9c473268a10f89e339288d2795899a7bcc9a511a6abd11acd620271a491d1266d5d364d6f46a24e323d74938e9ebbc6c610e5d2368e3d24ebc7a86934a3d1d28844f09748973933128a1a2c32100a10f0620b8221242c249b79f229067b042308e6173685873ca19eba8da7d730e84730b99cd3c67b0fbcbd6235136fbcbc67c8dd26f02fc5199cfbabc74886a472e62d0a2489d612897b13ec1ab837d724987de5eaaf3a69451bced54f7d84a275e8d7e61
    rfl rfl

set_option maxRecDepth 6000 in
private def root71_19 : CheckedMod ctx71 4 262145 34359732127 [19, 1] :=
  CheckedMod.packed 6 7 8
    0x81c60e33586fb8dc0cc5cd6e17d1633a6a271c0ebe8d55d6e085944d8d8e8464de3e070d351c42336c6ec06fcb5740d37108cd66a92d81d251c40d6686ad5d444d74913495abc0c9c6a408b35c76038d476046b6eb28b3a32461efa0c1bb1b0d2902ec13eeb06a3b0aec57d9249034d541f359b1a0e1c2fbaa1d19bd772164d8d8a8224e22846cd75f4508e2e6a268428b35f70df5cd380e7cd66a909acb3958184508f1cac0c2284794351342145c071a6baa7370306f4945608578d844de0ab419482043a124a135b6caa923a942c06287ad12521810202058411081c10e10d2eaa242051b649d4a178139125d94581c5152e34b47548d84190814106108b8438538236722638111c225844a08da24aba8b38d21608c6057559375b39936c2ca26b7d760d05e3518b1a101b8fa11af029e3420371f4235e8004075c91c426b94822fa96408c41184230045d08d8a6a94c089011b38a00221043a08936491cd9ba045608821126c972e3651a4e28864a0e5b46d921ae8d270d140a51a86736a38d280df41437608bc11e021c9138fa119d029db62051b6fa269c34e44928d168464e3eba11d028a285c2501c912abb673a923de9036ea26a9c89a51a2dc06aa811caae68d01539d37d771542be738c21cfba6dbafaabd423611661
    rfl rfl

set_option maxRecDepth 6000 in
private def root71_20 : CheckedMod ctx71 4 524289 34359469983 [20, 1] :=
  CheckedMod.packed 6 7 8
    0x5c06ba689ba0346222a06d2e482713530661e4b0815d026612099eb995d41ae9a06f267a0dd0f28bc449b08b512e6788f31b70a8c1c2a306f61147d034d775462ad2075434df513385460df75836937cd629b038547cd341751d7dae9beb99c2c3d5848b217ca175a341775f6ac2ba66790a16090a11d4240d23535d885077aab90e72a2e5010946898103ec2e70b4c28bbe9f78ae89e6eb511ec55113cc21caf113b11ed769835b62a2ef9baa3e6b157889641ab0375a34d47517cdb13a489eb995843e226a235ae2e7da2755cc2e454b94688f6145daaeb07994a089174d789f74fa6142160de60d41ab0bc4b489445736d74daa22735ae48961138ae6f1ad806112e06dc8986c9445885ba9c89c1120d11ad9288a0d376141d340d78d85d479da24894457351168e1458697aeb6d2ee161e522883ca1bac3cba96141d30b72626c19e63af314c748f40c384f5cc76bca266bbc830a1e9f30f60c5018a830d06eae4f18bb46251d78c5eb683112e999806044b93682f11b544de5cc8ef01479137de85132a0c266d36a2efbc9f5d044c7a020fae6db113cbd35389a78c5ec481870ba630f028984520624c9e4cc6a1e8bc88287bb13c6f745cc8ba0172099287be9bd5045f75e82004f80a88928993a817d124802f205740be61429be8994d8517dd31eab1
    rfl rfl

set_option maxRecDepth 6000 in
private def root71_25 : CheckedMod ctx71 4 16777217 34358945695 [25, 1] :=
  CheckedMod.packed 6 7 8
    0x3e2864649051840c33cc79c00366327f06d3299a80381a64d04e369a061aa8326267c7de04a0c92e9461030d561e65030fed26c9b0ac67030c991d6cb2aa46eb4f269541d48d035236214134ac2f326c20f1bac32f4282bda5b3cc930d3c6fed8d608d69961d795e6a0c9bc6a692b632ea4cc6c44206cc64eb4c9c0ec6dc823ad2a6f251d489969274fa4021a4a3365231d8ec0c24798ec76175a36da49c281a9a310369a550798375e86056bd0366ec0e075a360d6e056bc9a46000d2549075a495b193e178c621ee912b92c5b032481ef3acd4c1a3234f78a084f4cc799efc0e14dd37d070b249e0df06998341d242181d66a68306f20d04e0328109bc50307a6f54b1a9c04f6b61318345850a6e9a663a681903ac554b5c027726b64db0499a636c581b78da31b61ea980d201c2c936456706d40dac1a68d6906d00db5ca883404d4e0850699e918c99236066c46d90488d4d2310699e824c1c26b69c0931de49961bc03863207029a0e9c0ec6d336175124cf79dafe05242338133e37ac29186824e9a702463b5335e35c0299a61c281a6918f380030c64c806149333602a605d00a5192691870191b74c8de6b1
    rfl rfl

set_option maxRecDepth 6000 in
private def root71_26 : CheckedMod ctx71 4 33554433 34342168479 [26, 1] :=
  CheckedMod.packed 6 7 8
    0x6e08cc0d23c9f71280f323eb8a1a4894612823a2405a60c371a50cf69849c34cf113f6ee2717488c5e36c3aa2a92f1e75750d851549d5ccf111a02d2ea9a0377362ba44caa91bad24df98b0eaa6cec5d5d5371551bbc261d25e84ed09e211a912ec3ae254140b0d2e6cd01f698351735f6584b9e8161d54d775469c552f197008d3aa9b27bad25603cc7119760715abba91c063ae254d309f5d236973197e04bbab98d38aa5a32ca117489a8233846c64d211a022884685fc228045da23da49b584620225104e21c50973d4660118709b61134281822f270244bb8935da48d7612351a6204a830124024605a608f5d461a712f1981f30c7c440c13ac44e05d4356075852ab03ee98bb98d889602327ae67ab11ab841e107ae4ec4bb80d88df34f815522ee28bc4dcd4bacae68e05d35c38193d772a021760231d7e0629d81817273027aa9dc1bf01558235d8185ea00475724408d3a4b605954f35202d2ab99a7aed955f36326699019e6ab03f4f043261158169c27b02ab84cbad1a62ae77dc317689
    rfl rfl

set_option maxRecDepth 6000 in
private def root71_32 : CheckedMod ctx71 4 2147483649 34308614047 [32, 1] :=
  CheckedMod.packed 6 7 8
    0xbaada58031a0511c4646c44751e8aae04c38938d088eaca0d9cd660349b071aae308121424240b0a93d0161b54e36116d1f11ad8469354db3e2551ad1ed9a67b0e374c89c6db2d46bc49b981c1c699218369c289371c0ca312f1b99241c0d3271408b48331f89a44c401c4ca2702f134ca08f38c0b98e470c42347915a16573cda5d94d154cf6ad019408d110daa3192048042347e02e81346329a15568f331781572ab1a0e35e261372371309b9178906dc8aa50c7085ca07145d3240c5d372afc56284c30982129425d8480b1c2162913689c0644da1588973136d0c715a031c111aa84323268c8cd86a269c6a9a50168c54e2323455ad22a9b11a302b601534b940d466f625a4e336235db2424d85ce04584cc897f119199e0132088ce80b001410301849c68b6555d16f1
    rfl rfl

set_option maxRecDepth 6000 in
private def root71_33 : CheckedMod ctx71 4 4294967297 32161130399 [33, 1] :=
  CheckedMod.packed 6 7 8
    0x1d509c80bacae71984e48e1753551d395365239756a099c6f915f613cc2412285d4985eba92a747185d5351d4953abe4e85232306b9c99b69a4d085b4d2882a71aea2a8435500aaa260e234026a0d56c985d5375b5d53ab0baa6a3a92a758c988426c427385827d1a6264eb09b4338a2e48805d5c9051d897aa44c9b92a61438e154e6a2a4b5156422d92414289030d886a0a932644a2b574d539becb10b712f986d38948fb6827146180ba091c283e9a55c601f8431f261b5cd97db317aa2512ec02281010302ea651bb13e9d4a350e2423754b11d09a7124dd7c9b0bb4016702d205b49b5014d38e899814f02f871d388c00b2815f38e9c463e733108d44e27527ceeb1
    rfl rfl

set_option maxRecDepth 6000 in
private def root71 : CheckedMod ctx71 5 1 34359738367 [1] :=
  CheckedMod.branch 0 [11] rfl rfl
    (CheckedKids.cons (a := 6) rfl root71_6
      (CheckedKids.cons (a := 7) rfl root71_7
      (CheckedKids.cons (a := 12) rfl root71_12
      (CheckedKids.cons (a := 13) rfl root71_13
      (CheckedKids.cons (a := 19) rfl root71_19
      (CheckedKids.cons (a := 20) rfl root71_20
      (CheckedKids.cons (a := 25) rfl root71_25
      (CheckedKids.cons (a := 26) rfl root71_26
      (CheckedKids.cons (a := 32) rfl root71_32
      (CheckedKids.cons (a := 33) rfl root71_33
      (CheckedKids.nil rfl)))))))))))

private lemma lift_71 {a b c d e f : ℕ} (S : List ℕ)
    (h : checkLiftRows (buildSRows 71 61 1 a b c d e f S) = true) :
    OrbitGood 71 [a,b,c,d,e,f] :=
  orbitGood_of_checkLiftRows (by norm_num) (by omega) rfl rfl S h

private lemma horb_71_0 : OrbitGood 71 [1, 2, 3, 4, 5, 6] :=
  lift_71 [74, 219, 236, 186, 76, 144, 246, 197, 115, 75, 131, 148, 102, 240, 146, 90, 202, 181, 237, 47, 185, 129, 19, 72] rfl

private lemma horb_71_1 : OrbitGood 71 [1, 2, 3, 7, 33, 35] :=
  lift_71 [81, 90, 186, 233, 246, 197, 188, 167, 155, 82, 239, 223, 113, 124, 88, 132, 230, 97, 100, 226, 109] rfl

private lemma horb_71_2 : OrbitGood 71 [1, 2, 3, 22, 33, 35] :=
  lift_71 [74, 155, 247, 218, 124, 81, 75, 144, 90, 146, 239, 200, 145, 80, 148, 151, 93, 96, 216, 118, 166, 190, 129] rfl

private lemma horb_71_3 : OrbitGood 71 [1, 2, 3, 15, 33, 35] :=
  lift_71 [74, 193, 169, 225, 110, 118, 226, 188, 223, 167, 83, 229, 222, 152, 103, 146, 200, 145, 218, 151, 78, 12, 76] rfl

private lemma horb_71_4 : OrbitGood 71 [1, 4, 5, 6, 7, 11] :=
  lift_71 [90, 118, 146, 232, 197, 244, 218, 176, 173, 194, 127, 108, 174, 178, 104, 76, 129, 199, 137, 172, 88, 87, 153, 74, 75, 103] rfl

private lemma horb_71_5 : OrbitGood 71 [1, 3, 10, 26, 29, 32] :=
  lift_71 [73, 144, 88, 151, 74, 90, 216, 200, 187, 174, 153, 125, 158, 82, 223, 222, 159, 76, 104, 17, 132, 95] rfl

private lemma horb_71_6 : OrbitGood 71 [1, 2, 17, 26, 28, 30] :=
  lift_71 [74, 81, 179, 186, 88, 110, 200, 223, 230, 225, 247, 152, 111, 138, 132, 202, 141, 82, 75, 131, 118, 204, 76] rfl

private lemma horb_71_7 : OrbitGood 71 [1, 2, 3, 22, 24, 25] :=
  lift_71 [74, 183, 240, 83, 233, 174, 239, 181, 93, 167, 122, 117, 246, 155, 169, 150, 90, 79, 215, 106, 86, 38, 89] rfl

private lemma horb_71_8 : OrbitGood 71 [1, 4, 5, 6, 9, 14] :=
  lift_71 [111, 153, 166, 155, 197, 225, 76, 236, 132, 97, 160, 102, 246, 230, 93, 216, 121, 232, 125, 89, 104, 174] rfl

private lemma horb_71_9 : OrbitGood 71 [1, 3, 8, 23, 31, 32] :=
  lift_71 [73, 108, 151, 101, 187, 116, 144, 80, 129, 137, 122, 145, 96, 75, 123, 72, 153, 152, 131, 184, 117] rfl

private lemma horb_71_10 : OrbitGood 71 [1, 4, 5, 6, 9, 30] :=
  lift_71 [104, 132, 229, 136, 173, 92, 158, 232, 197, 179, 102, 137, 108, 81, 87, 164, 207, 166, 148, 73, 96, 111, 78] rfl

private lemma horb_71_11 : OrbitGood 71 [1, 4, 5, 6, 11, 14] :=
  lift_71 [90, 146, 118, 132, 204, 97, 160, 76, 232, 190, 127, 148, 87, 202, 223, 130, 237, 159, 218, 122, 220, 10] rfl

private lemma horb_71_12 : OrbitGood 71 [1, 4, 5, 6, 13, 14] :=
  lift_71 [90, 146, 118, 87, 132, 229, 197, 225, 122, 76, 127, 209, 153, 158, 167, 93, 121, 215, 221, 109, 94, 17] rfl

private lemma horb_71_13 : OrbitGood 71 [1, 3, 11, 12, 23, 26] :=
  lift_71 [87, 115, 158, 101, 144, 96, 218, 108, 94, 153, 137, 123, 122, 75, 160, 232, 193, 81, 156, 90, 80] rfl

private lemma horb_71_14 : OrbitGood 71 [1, 4, 5, 6, 14, 20] :=
  lift_71 [90, 132, 222, 218, 204, 137, 116, 239, 183, 201, 171, 100, 186, 165, 138, 75, 101, 79, 82, 131, 197, 5, 81] rfl

private lemma horb_71_15 : OrbitGood 71 [1, 3, 20, 26, 29, 32] :=
  lift_71 [73, 165, 230, 94, 145, 187, 223, 97, 80, 108, 179, 88, 103, 193, 173, 233, 247, 100, 53, 74, 128] rfl

private lemma horb_71_16 : OrbitGood 71 [1, 3, 5, 20, 25, 30] :=
  lift_71 [87, 158, 183, 223, 80, 187, 90, 124, 100, 134, 172, 173, 117, 236, 82, 123, 101, 162, 106, 121, 116, 89] rfl

private lemma horb_71_17 : OrbitGood 71 [1, 4, 5, 6, 14, 31] :=
  lift_71 [97, 125, 153, 75, 239, 223, 158, 214, 118, 130, 190, 108, 188, 222, 186, 129, 132, 86, 169, 76, 93, 88, 73] rfl

private lemma horb_71_18 : OrbitGood 71 [1, 2, 26, 28, 30, 34] :=
  lift_71 [88, 200, 81, 193, 226, 145, 103, 229, 96, 83, 243, 79, 75, 233, 236, 85, 151, 82, 131, 185, 92, 74] rfl

private lemma horb_71_19 : OrbitGood 71 [1, 2, 6, 22, 24, 25] :=
  lift_71 [76, 225, 211, 132, 160, 218, 83, 230, 183, 180, 125, 174, 139, 244, 202, 243, 124, 108, 102, 92, 233, 148, 72] rfl

private lemma horb_71_20 : OrbitGood 71 [1, 3, 11, 12, 23, 31] :=
  lift_71 [88, 144, 181, 76, 166, 108, 74, 243, 218, 96, 94, 151, 95, 101, 207, 174, 111, 159, 73, 152, 122, 72] rfl

private lemma horb_71_21 : OrbitGood 71 [1, 3, 5, 11, 12, 23] :=
  lift_71 [87, 117, 76, 162, 158, 176, 208, 137, 214, 136, 151, 212, 96, 145, 218, 167, 85, 157, 178, 195, 109, 216] rfl

private lemma horb_71_22 : OrbitGood 71 [1, 4, 5, 6, 16, 20] :=
  lift_71 [90, 132, 215, 116, 102, 218, 222, 108, 173, 104, 73, 143, 169, 122, 190, 204, 137, 193, 114, 93, 96, 118] rfl

private lemma horb_71_23 : OrbitGood 71 [1, 4, 5, 6, 20, 30] :=
  lift_71 [90, 132, 225, 236, 208, 223, 211, 244, 198, 83, 157, 229, 239, 114, 86, 97, 216, 221, 215, 76, 113, 115, 120] rfl

private lemma horb_71_24 : OrbitGood 71 [1, 2, 12, 14, 26, 33] :=
  lift_71 [76, 125, 183, 232, 226, 124, 246, 158, 90, 220, 159, 243, 75, 153, 80, 111, 81, 186, 95, 104, 78] rfl

private lemma horb_71_25 : OrbitGood 71 [1, 4, 5, 6, 13, 30] :=
  lift_71 [90, 146, 118, 211, 232, 223, 221, 244, 87, 150, 97, 246, 76, 197, 100, 186, 136, 108, 144, 215, 174, 96] rfl

private lemma horb_71_26 : OrbitGood 71 [1, 3, 18, 26, 29, 32] :=
  lift_71 [80, 230, 188, 246, 158, 216, 87, 173, 110, 244, 179, 101, 94, 81, 103, 72, 114, 166, 117, 172, 73] rfl

private lemma horb_71_27 : OrbitGood 71 [1, 4, 5, 6, 29, 30] :=
  lift_71 [90, 132, 208, 236, 218, 137, 158, 152, 228, 136, 207, 179, 232, 82, 94, 216, 234, 87, 85, 187, 6, 79] rfl

private lemma horb_71_28 : OrbitGood 71 [1, 4, 5, 6, 30, 31] :=
  lift_71 [111, 153, 166, 225, 244, 118, 190, 94, 109, 148, 160, 108, 127, 173, 184, 181, 115, 100, 139, 95, 216, 74] rfl

private lemma horb_71_29 : OrbitGood 71 [1, 2, 12, 26, 28, 30] :=
  lift_71 [76, 215, 81, 153, 218, 167, 190, 237, 204, 104, 174, 148, 86, 156, 229, 151, 165, 146, 109, 166, 78] rfl

private lemma horb_71_30 : OrbitGood 71 [1, 2, 5, 6, 7, 8] :=
  lift_71 [76, 111, 240, 232, 153, 88, 211, 244, 202, 148, 190, 118, 193, 82, 137, 83, 106, 139, 122, 127, 162, 131, 9, 86] rfl

private lemma horb_71_31 : OrbitGood 71 [1, 5, 6, 7, 8, 11] :=
  lift_71 [76, 117, 87, 202, 115, 188, 211, 228, 176, 234, 194, 74, 173, 179, 200, 247, 138, 197, 82, 225, 235, 73] rfl

private lemma horb_71_32 : OrbitGood 71 [1, 5, 6, 7, 8, 13] :=
  lift_71 [76, 200, 124, 247, 202, 211, 158, 215, 194, 153, 129, 94, 216, 156, 90, 229, 234, 82, 110, 58, 127, 74, 96, 235] rfl

private lemma horb_71_33 : OrbitGood 71 [1, 2, 10, 11, 12, 13] :=
  lift_71 [74, 243, 179, 222, 75, 193, 122, 207, 96, 169, 240, 219, 76, 163, 97, 80, 225, 172, 216, 93, 247, 124] rfl

private lemma horb_71_34 : OrbitGood 71 [1, 4, 13, 23, 27, 31] :=
  lift_71 [75, 216, 122, 94, 193, 139, 136, 138, 218, 143, 151, 97, 232, 80, 166, 204, 207, 174, 90, 73, 104, 88] rfl

private lemma horb_71_35 : OrbitGood 71 [1, 2, 3, 17, 26, 28] :=
  lift_71 [74, 207, 81, 179, 82, 226, 244, 88, 97, 202, 76, 216, 153, 239, 186, 159, 176, 115, 240, 141, 138, 103] rfl

private lemma horb_71_36 : OrbitGood 71 [1, 2, 17, 26, 27, 28] :=
  lift_71 [74, 226, 88, 131, 97, 82, 240, 81, 158, 207, 239, 230, 79, 104, 95, 244, 96, 204, 99, 87, 4, 72, 90] rfl

private lemma horb_71_37 : OrbitGood 71 [1, 5, 6, 8, 11, 14] :=
  lift_71 [76, 124, 136, 197, 88, 200, 121, 240, 229, 107, 115, 201, 158, 186, 160, 129, 87, 246, 81, 117, 223, 73, 13] rfl

private lemma horb_71_38 : OrbitGood 71 [1, 2, 5, 12, 14, 26] :=
  lift_71 [76, 197, 225, 153, 104, 167, 169, 233, 129, 202, 244, 218, 132, 232, 97, 209, 193, 83, 187, 117, 131, 73] rfl

private lemma horb_71_39 : OrbitGood 71 [1, 2, 5, 6, 8, 14] :=
  lift_71 [76, 190, 153, 218, 148, 125, 239, 159, 219, 111, 88, 115, 195, 236, 179, 97, 244, 240, 89, 101, 102, 74] rfl

private lemma horb_71_40 : OrbitGood 71 [1, 5, 6, 8, 13, 14] :=
  lift_71 [76, 200, 124, 151, 160, 223, 186, 209, 121, 155, 204, 169, 95, 174, 83, 138, 139, 136, 79, 75, 146, 2] rfl

private lemma horb_71_41 : OrbitGood 71 [1, 3, 4, 20, 24, 32] :=
  lift_71 [108, 146, 96, 230, 159, 188, 130, 153, 107, 139, 223, 90, 80, 114, 237, 226, 162, 222, 152, 155, 78, 208] rfl

private lemma horb_71_42 : OrbitGood 71 [1, 3, 5, 11, 12, 25] :=
  lift_71 [87, 117, 195, 176, 83, 155, 230, 76, 79, 179, 108, 153, 219, 188, 82, 130, 109, 125, 223, 236, 78, 81] rfl

private lemma horb_71_43 : OrbitGood 71 [1, 4, 9, 17, 26, 33] :=
  lift_71 [109, 230, 90, 246, 225, 204, 93, 137, 244, 88, 73, 209, 211, 108, 103, 96, 239, 173, 188, 120, 83, 86] rfl

private lemma horb_71_44 : OrbitGood 71 [1, 2, 10, 11, 12, 26] :=
  lift_71 [95, 236, 233, 247, 138, 117, 88, 79, 82, 179, 243, 183, 101, 111, 132, 109, 110, 215, 172, 32, 166, 137] rfl

private lemma horb_71_45 : OrbitGood 71 [1, 2, 5, 10, 11, 12] :=
  lift_71 [76, 215, 146, 95, 211, 232, 209, 219, 247, 183, 148, 73, 96, 111, 114, 248, 169, 200, 172, 171, 81, 72, 6] rfl

private lemma horb_71_46 : OrbitGood 71 [1, 2, 3, 5, 11, 12] :=
  lift_71 [88, 219, 83, 179, 215, 170, 75, 200, 148, 209, 118, 94, 233, 138, 244, 225, 74, 136, 246, 96, 101, 3] rfl

private lemma horb_71_47 : OrbitGood 71 [1, 3, 18, 19, 21, 32] :=
  lift_71 [80, 152, 226, 159, 145, 195, 232, 202, 95, 89, 138, 115, 180, 103, 194, 173, 216, 134, 114, 183, 92] rfl

private lemma horb_71_48 : OrbitGood 71 [1, 3, 4, 15, 18, 33] :=
  lift_71 [108, 87, 95, 223, 74, 158, 167, 93, 152, 116, 164, 122, 73, 109, 129, 232, 202, 201, 96, 246, 153] rfl

private lemma horb_71_49 : OrbitGood 71 [1, 4, 6, 10, 13, 14] :=
  lift_71 [75, 122, 223, 153, 151, 139, 82, 145, 232, 243, 121, 221, 104, 93, 194, 125, 86, 124, 115, 246, 111, 72] rfl

private lemma horb_71_50 : OrbitGood 71 [1, 5, 6, 21, 30, 31] :=
  lift_71 [76, 190, 181, 202, 81, 110, 131, 111, 132, 236, 158, 102, 219, 165, 226, 108, 246, 94, 121, 129, 122, 17] rfl

private lemma horb_71_51 : OrbitGood 71 [1, 3, 4, 15, 23, 33] :=
  lift_71 [115, 146, 74, 158, 226, 235, 173, 110, 152, 223, 201, 136, 229, 216, 116, 209, 101, 123, 80, 171, 150] rfl

private lemma horb_71_52 : OrbitGood 71 [1, 4, 15, 23, 33, 34] :=
  lift_71 [75, 82, 129, 144, 232, 173, 101, 240, 111, 166, 157, 215, 123, 247, 205, 186, 179, 80, 137, 136, 180, 73] rfl

private lemma horb_71_53 : OrbitGood 71 [1, 2, 3, 12, 26, 28] :=
  lift_71 [81, 200, 117, 233, 215, 76, 218, 183, 223, 167, 151, 83, 96, 241, 82, 87, 173, 247, 78, 108, 169] rfl

private lemma horb_71_54 : OrbitGood 71 [1, 3, 5, 11, 16, 25] :=
  lift_71 [87, 158, 145, 195, 137, 124, 136, 116, 101, 183, 73, 114, 187, 165, 216, 218, 173, 230, 102, 81, 72, 80] rfl

private lemma horb_71_55 : OrbitGood 71 [1, 5, 6, 29, 30, 32] :=
  lift_71 [76, 104, 145, 197, 204, 165, 174, 202, 139, 74, 117, 137, 100, 207, 132, 195, 240, 247, 116, 78, 51, 241, 72] rfl

private lemma horb_71_56 : OrbitGood 71 [1, 2, 12, 26, 27, 28] :=
  lift_71 [76, 215, 82, 83, 200, 75, 80, 233, 236, 104, 240, 209, 190, 218, 94, 124, 99, 226, 229, 239, 72] rfl

private lemma horb_71_57 : OrbitGood 71 [1, 5, 6, 11, 17, 32] :=
  lift_71 [76, 97, 209, 176, 232, 153, 211, 190, 74, 139, 145, 173, 239, 218, 186, 90, 111, 134, 78, 114, 24, 6, 115] rfl

private lemma horb_71_58 : OrbitGood 71 [1, 3, 4, 5, 29, 32] :=
  lift_71 [115, 219, 102, 151, 155, 185, 131, 194, 246, 82, 87, 136, 74, 216, 181, 218, 110, 153, 76, 186, 75, 90, 5] rfl

private lemma horb_71_59 : OrbitGood 71 [1, 4, 23, 26, 27, 31] :=
  lift_71 [90, 118, 187, 73, 194, 132, 174, 114, 225, 166, 129, 81, 171, 122, 181, 108, 103, 216, 74, 153, 80, 111] rfl

private lemma horb_71_60 : OrbitGood 71 [1, 3, 5, 8, 29, 32] :=
  lift_71 [103, 145, 124, 187, 226, 209, 114, 181, 208, 131, 152, 93, 180, 233, 236, 116, 155, 170, 216, 73] rfl

private lemma horb_71_61 : OrbitGood 71 [1, 2, 26, 27, 28, 29] :=
  lift_71 [76, 215, 139, 239, 82, 211, 79, 125, 240, 200, 227, 155, 216, 183, 230, 124, 149, 132, 110, 78, 193, 186, 187] rfl

private lemma horb_71_62 : OrbitGood 71 [1, 3, 5, 20, 21, 30] :=
  lift_71 [87, 158, 183, 123, 90, 101, 124, 155, 165, 190, 229, 74, 138, 145, 111, 81, 200, 73, 86, 131, 146] rfl

private lemma horb_71_63 : OrbitGood 71 [1, 4, 6, 10, 16, 31] :=
  lift_71 [75, 153, 239, 187, 179, 215, 144, 107, 223, 243, 166, 124, 100, 115, 194, 111, 157, 218, 96, 199, 104, 128] rfl

private lemma horb_71_64 : OrbitGood 71 [1, 4, 6, 10, 16, 33] :=
  lift_71 [75, 153, 232, 223, 204, 90, 139, 123, 209, 148, 152, 81, 183, 101, 243, 218, 180, 143, 171, 166, 78] rfl

private lemma horb_71_65 : OrbitGood 71 [1, 3, 4, 5, 11, 32] :=
  lift_71 [108, 146, 181, 137, 102, 165, 207, 230, 155, 125, 94, 201, 143, 123, 72, 88, 80, 225, 53, 81, 164, 82] rfl

private lemma horb_71_66 : OrbitGood 71 [1, 3, 4, 5, 7, 29] :=
  lift_71 [115, 87, 180, 219, 202, 170, 109, 82, 246, 81, 117, 216, 104, 174, 136, 173, 96, 83, 201, 152, 80, 233, 85] rfl

private lemma horb_71_67 : OrbitGood 71 [1, 3, 12, 22, 25, 28] :=
  lift_71 [80, 108, 169, 183, 158, 130, 201, 174, 240, 93, 145, 198, 164, 74, 102, 230, 223, 76, 88, 195, 87, 78] rfl

private lemma horb_71_68 : OrbitGood 71 [1, 4, 16, 30, 33, 34] :=
  lift_71 [97, 201, 104, 139, 73, 246, 116, 90, 143, 243, 216, 183, 187, 83, 172, 111, 88, 121, 233, 149, 102, 78] rfl

private lemma horb_71_69 : OrbitGood 71 [1, 4, 5, 9, 17, 19] :=
  lift_71 [90, 125, 160, 239, 148, 111, 121, 225, 194, 223, 181, 246, 95, 186, 197, 144, 138, 134, 174, 204, 74] rfl

private lemma horb_71_70 : OrbitGood 71 [1, 6, 7, 8, 9, 15] :=
  lift_71 [88, 109, 130, 247, 139, 229, 115, 74, 153, 186, 145, 166, 87, 201, 108, 240, 117, 242, 110, 6, 92, 53, 165] rfl

private lemma horb_71_71 : OrbitGood 71 [1, 4, 5, 26, 30, 31] :=
  lift_71 [90, 132, 208, 236, 225, 148, 181, 239, 176, 232, 187, 125, 216, 97, 153, 146, 229, 136, 110, 164, 76] rfl

private lemma horb_71_72 : OrbitGood 71 [1, 3, 4, 5, 20, 30] :=
  lift_71 [108, 153, 151, 131, 96, 225, 155, 83, 201, 130, 159, 160, 233, 192, 107, 236, 226, 87, 74, 90, 145, 79] rfl

private lemma horb_71_73 : OrbitGood 71 [1, 3, 12, 25, 26, 33] :=
  lift_71 [80, 151, 144, 73, 239, 246, 158, 122, 108, 94, 95, 109, 93, 87, 188, 129, 88, 179, 74, 223] rfl

private lemma horb_71_74 : OrbitGood 71 [1, 4, 5, 30, 31, 32] :=
  lift_71 [90, 232, 137, 136, 230, 143, 193, 204, 104, 139, 83, 124, 88, 72, 225, 214, 239, 95, 157, 229, 101, 75, 74] rfl

private lemma horb_71_75 : OrbitGood 71 [1, 4, 5, 13, 30, 31] :=
  lift_71 [90, 146, 118, 225, 167, 137, 246, 181, 193, 122, 197, 200, 190, 144, 155, 143, 109, 148, 179, 111, 159, 74] rfl

private lemma horb_71_76 : OrbitGood 71 [1, 3, 4, 5, 13, 30] :=
  lift_71 [108, 153, 144, 131, 102, 155, 246, 215, 185, 233, 83, 87, 82, 75, 95, 120, 216, 146, 101, 92, 157, 97] rfl

private lemma horb_71_77 : OrbitGood 71 [1, 2, 12, 13, 28, 30] :=
  lift_71 [76, 132, 104, 96, 225, 247, 244, 211, 118, 174, 146, 204, 237, 232, 115, 78, 103, 90, 81, 75, 117, 79, 82] rfl

private lemma horb_71_78 : OrbitGood 71 [1, 4, 5, 13, 30, 34] :=
  lift_71 [90, 146, 225, 216, 117, 121, 167, 111, 104, 247, 246, 87, 157, 201, 158, 218, 137, 172, 97, 85, 235] rfl

private lemma horb_71_79 : OrbitGood 71 [1, 3, 4, 10, 23, 33] :=
  lift_71 [115, 160, 195, 216, 246, 169, 139, 148, 167, 240, 87, 118, 90, 146, 76, 208, 172, 174, 72, 74, 89] rfl

private lemma horb_71_80 : OrbitGood 71 [1, 3, 4, 12, 25, 33] :=
  lift_71 [108, 153, 169, 208, 226, 201, 158, 240, 160, 115, 244, 174, 75, 80, 137, 129, 166, 146, 81, 104] rfl

private lemma horb_71_81 : OrbitGood 71 [1, 3, 4, 12, 30, 33] :=
  lift_71 [108, 81, 151, 237, 153, 73, 152, 209, 82, 180, 243, 109, 131, 215, 79, 129, 116, 159, 102, 89, 3] rfl

private lemma horb_71_82 : OrbitGood 71 [1, 3, 4, 5, 18, 26] :=
  lift_71 [108, 146, 151, 102, 244, 209, 145, 164, 218, 174, 117, 81, 90, 226, 89, 122, 109, 99, 72, 155, 79, 80] rfl

private lemma horb_71_83 : OrbitGood 71 [1, 3, 5, 8, 11, 25] :=
  lift_71 [87, 117, 145, 226, 155, 188, 83, 157, 209, 223, 246, 97, 179, 219, 176, 103, 138, 130, 148, 127, 181] rfl

private lemma horb_71_84 : OrbitGood 71 [1, 4, 23, 30, 33, 34] :=
  lift_71 [90, 153, 97, 82, 87, 243, 197, 232, 162, 129, 83, 104, 186, 181, 233, 95, 155, 158, 201, 72, 81] rfl

private lemma horb_71_85 : OrbitGood 71 [1, 4, 6, 14, 20, 34] :=
  lift_71 [75, 166, 122, 124, 186, 129, 173, 95, 192, 118, 144, 158, 88, 233, 179, 151, 167, 115, 102, 211, 125, 16] rfl

private lemma horb_71_86 : OrbitGood 71 [1, 3, 4, 5, 7, 11] :=
  lift_71 [108, 153, 181, 103, 137, 129, 88, 116, 159, 148, 192, 151, 225, 87, 157, 131, 234, 219, 239, 243, 150, 82, 97, 89] rfl

private lemma horb_71_87 : OrbitGood 71 [1, 3, 4, 30, 32, 33] :=
  lift_71 [108, 96, 180, 152, 117, 208, 100, 169, 75, 153, 130, 236, 176, 201, 80, 83, 76, 243, 99, 93, 82, 94] rfl

private lemma horb_71_88 : OrbitGood 71 [1, 4, 30, 32, 33, 34] :=
  lift_71 [82, 166, 153, 130, 123, 186, 121, 117, 104, 201, 108, 96, 221, 129, 101, 164, 173, 174, 232, 122, 206, 86, 79] rfl

private lemma horb_71_89 : OrbitGood 71 [1, 3, 4, 7, 10, 11] :=
  lift_71 [108, 87, 146, 233, 88, 123, 158, 193, 155, 136, 90, 157, 239, 131, 194, 137, 159, 94, 167, 95, 74, 100, 3, 82, 114] rfl

private lemma horb_71_90 : OrbitGood 71 [1, 2, 5, 30, 32, 34] :=
  lift_71 [83, 190, 155, 243, 153, 82, 247, 104, 219, 202, 129, 193, 215, 246, 200, 230, 181, 88, 117, 103, 76, 145] rfl

private lemma horb_71_91 : OrbitGood 71 [1, 4, 14, 18, 22, 26] :=
  lift_71 [90, 166, 237, 246, 236, 187, 97, 93, 208, 167, 153, 122, 207, 136, 164, 214, 244, 103, 157, 109, 159, 2] rfl

private lemma horb_71_92 : OrbitGood 71 [1, 3, 10, 11, 25, 31] :=
  lift_71 [74, 152, 94, 165, 226, 237, 243, 187, 208, 144, 88, 239, 132, 122, 124, 201, 169, 89, 145, 75, 93, 79] rfl

private lemma horb_71_93 : OrbitGood 71 [1, 3, 4, 5, 18, 20] :=
  lift_71 [108, 226, 167, 148, 90, 117, 143, 138, 123, 87, 179, 79, 160, 233, 193, 219, 75, 131, 185, 73, 76, 2] rfl

private lemma horb_71_94 : OrbitGood 71 [1, 3, 4, 5, 12, 18] :=
  lift_71 [108, 153, 151, 123, 87, 138, 93, 208, 143, 148, 88, 246, 225, 82, 96, 74, 111, 76, 162, 124, 79, 24] rfl

private lemma horb_71_95 : OrbitGood 71 [1, 2, 7, 13, 28, 30] :=
  lift_71 [97, 81, 179, 167, 186, 239, 88, 83, 241, 96, 219, 234, 101, 222, 117, 188, 74, 223, 111, 247, 108, 6, 78] rfl

private lemma horb_71_96 : OrbitGood 71 [1, 3, 4, 5, 18, 32] :=
  lift_71 [108, 153, 151, 96, 246, 102, 233, 127, 167, 209, 186, 76, 157, 148, 90, 195, 72, 124, 82, 103, 81] rfl

private lemma horb_71_97 : OrbitGood 71 [1, 3, 4, 5, 7, 18] :=
  lift_71 [108, 153, 151, 244, 87, 202, 83, 233, 201, 82, 145, 81, 225, 190, 124, 137, 94, 88, 73, 179, 76, 19] rfl

private lemma horb_71_98 : OrbitGood 71 [1, 3, 4, 5, 13, 18] :=
  lift_71 [108, 226, 167, 148, 102, 90, 117, 143, 138, 96, 179, 123, 120, 151, 146, 81, 82, 222, 166, 188, 30, 92, 23] rfl

private lemma horb_71_99 : OrbitGood 71 [1, 3, 4, 5, 18, 19] :=
  lift_71 [115, 226, 167, 180, 96, 131, 72, 186, 194, 81, 82, 244, 209, 216, 109, 100, 150, 73, 160, 78, 87, 165] rfl

private lemma horb_71_100 : OrbitGood 71 [1, 3, 4, 5, 18, 25] :=
  lift_71 [108, 153, 151, 80, 102, 155, 136, 233, 207, 239, 223, 164, 195, 209, 226, 94, 118, 81, 199, 95, 72, 74] rfl

private lemma horb_71_101 : OrbitGood 71 [1, 3, 4, 10, 18, 33] :=
  lift_71 [115, 160, 145, 226, 223, 155, 117, 100, 244, 166, 167, 93, 109, 209, 221, 139, 158, 239, 74, 152, 233, 73] rfl

private lemma horb_71_102 : OrbitGood 71 [1, 3, 7, 10, 17, 31] :=
  lift_71 [87, 209, 155, 244, 110, 108, 146, 158, 111, 233, 153, 136, 89, 88, 100, 179, 169, 193, 162, 138, 72] rfl

private lemma horb_71_103 : OrbitGood 71 [1, 3, 4, 22, 30, 33] :=
  lift_71 [108, 96, 209, 180, 87, 246, 153, 200, 117, 157, 131, 179, 194, 72, 115, 201, 192, 226, 197, 150, 169, 81, 85] rfl

private lemma horb_71_104 : OrbitGood 71 [1, 3, 4, 27, 30, 33] :=
  lift_71 [108, 103, 180, 219, 115, 152, 201, 124, 86, 75, 159, 130, 82, 208, 236, 81, 158, 220, 116, 72, 97] rfl

private lemma horb_71_105 : OrbitGood 71 [1, 3, 4, 17, 30, 33] :=
  lift_71 [108, 87, 81, 223, 146, 225, 209, 118, 167, 176, 239, 165, 97, 145, 211, 101, 73, 180, 125, 116, 120, 78] rfl

private lemma horb_71_106 : OrbitGood 71 [1, 3, 4, 10, 30, 33] :=
  lift_71 [146, 216, 117, 90, 167, 246, 176, 209, 229, 153, 232, 96, 115, 188, 138, 75, 143, 131, 208, 104, 110] rfl

private lemma horb_71_107 : OrbitGood 71 [1, 3, 4, 7, 30, 33] :=
  lift_71 [108, 87, 180, 223, 181, 226, 153, 129, 201, 243, 169, 193, 124, 123, 81, 104, 131, 80, 179, 93, 158] rfl

private lemma horb_71_108 : OrbitGood 71 [1, 2, 20, 21, 22, 23] :=
  lift_71 [81, 197, 95, 179, 229, 225, 195, 193, 207, 239, 233, 226, 219, 155, 76, 94, 166, 122, 103, 174, 108, 74, 75] rfl

private lemma horb_71_109 : OrbitGood 71 [1, 2, 5, 12, 14, 19] :=
  lift_71 [76, 197, 243, 153, 82, 193, 215, 148, 202, 233, 239, 208, 225, 226, 156, 204, 176, 160, 146, 123, 95, 72] rfl

private lemma horb_71_110 : OrbitGood 71 [1, 4, 6, 30, 33, 34] :=
  lift_71 [75, 223, 108, 201, 101, 152, 172, 129, 243, 118, 173, 157, 214, 97, 145, 130, 134, 88, 218, 136, 76, 72] rfl

private lemma horb_71_111 : OrbitGood 71 [1, 2, 11, 13, 15, 24] :=
  lift_71 [83, 139, 233, 81, 103, 110, 180, 236, 247, 159, 174, 232, 155, 181, 132, 246, 96, 152, 75, 145, 93, 149] rfl

private lemma horb_71_112 : OrbitGood 71 [1, 4, 13, 30, 33, 34] :=
  lift_71 [75, 223, 108, 201, 87, 129, 181, 232, 83, 193, 167, 93, 122, 246, 148, 74, 209, 73, 216, 174, 97, 104, 78] rfl

private lemma horb_71_113 : OrbitGood 71 [1, 3, 7, 18, 25, 28] :=
  lift_71 [87, 223, 155, 117, 188, 244, 115, 225, 160, 183, 195, 111, 122, 167, 239, 204, 186, 143, 138, 145, 72] rfl

private lemma horb_71_114 : OrbitGood 71 [1, 4, 29, 30, 33, 34] :=
  lift_71 [75, 230, 246, 223, 197, 125, 188, 129, 73, 207, 116, 187, 225, 239, 81, 79, 110, 118, 130, 155, 74, 6, 241] rfl

private lemma horb_71_115 : OrbitGood 71 [1, 4, 22, 23, 26, 30] :=
  lift_71 [97, 166, 153, 125, 158, 81, 88, 116, 110, 123, 148, 218, 122, 179, 229, 136, 149, 221, 86, 173, 124, 104] rfl

private lemma horb_71_116 : OrbitGood 71 [1, 3, 4, 5, 11, 25] :=
  lift_71 [108, 146, 181, 137, 106, 81, 124, 97, 87, 230, 150, 102, 229, 144, 176, 123, 226, 208, 118, 159, 94, 72] rfl

private lemma horb_71_117 : OrbitGood 71 [1, 3, 5, 11, 20, 25] :=
  lift_71 [87, 158, 187, 216, 73, 74, 188, 145, 226, 136, 129, 116, 81, 223, 123, 151, 102, 114, 86, 124, 80, 130] rfl

private lemma horb_71_118 : OrbitGood 71 [1, 2, 3, 4, 5, 12] :=
  lift_71 [88, 225, 155, 117, 219, 111, 108, 167, 83, 244, 79, 197, 151, 146, 145, 16, 233, 239, 75, 20, 120, 148, 100, 78] rfl

private lemma horb_71_119 : OrbitGood 71 [1, 2, 3, 5, 7, 12] :=
  lift_71 [88, 179, 200, 219, 82, 180, 131, 222, 160, 201, 230, 225, 90, 202, 246, 74, 162, 104, 188, 176, 109, 3, 128, 73, 89] rfl

private lemma horb_71_120 : OrbitGood 71 [1, 3, 4, 5, 9, 12] :=
  lift_71 [115, 96, 202, 146, 174, 218, 244, 131, 169, 104, 87, 240, 144, 145, 107, 75, 188, 34, 72, 92, 166, 151] rfl

private lemma horb_71_121 : OrbitGood 71 [1, 3, 4, 5, 20, 23] :=
  lift_71 [146, 216, 181, 194, 138, 110, 75, 74, 145, 144, 232, 223, 218, 107, 94, 143, 153, 226, 81, 237, 80, 97] rfl

private lemma horb_71_122 : OrbitGood 71 [1, 3, 4, 23, 31, 32] :=
  lift_71 [108, 103, 145, 162, 102, 132, 174, 123, 155, 244, 153, 86, 82, 138, 165, 96, 166, 115, 157, 239, 207] rfl

private lemma horb_71_123 : OrbitGood 71 [1, 4, 9, 10, 11, 26] :=
  lift_71 [109, 148, 229, 146, 232, 159, 223, 97, 129, 237, 173, 143, 111, 76, 181, 80, 150, 115, 107, 47, 169, 93, 2] rfl

private lemma horb_71_124 : OrbitGood 71 [1, 2, 5, 13, 28, 30] :=
  lift_71 [76, 132, 197, 96, 225, 236, 208, 179, 167, 226, 215, 110, 218, 79, 162, 82, 186, 188, 239, 139, 165, 81, 80] rfl

private lemma horb_71_125 : OrbitGood 71 [1, 3, 4, 5, 13, 23] :=
  lift_71 [115, 174, 223, 226, 103, 131, 187, 164, 173, 93, 201, 110, 229, 138, 89, 240, 101, 74, 235, 218, 24] rfl

private lemma horb_71_126 : OrbitGood 71 [1, 3, 4, 22, 23, 26] :=
  lift_71 [108, 165, 116, 81, 115, 164, 226, 101, 187, 219, 170, 122, 167, 123, 87, 159, 197, 158, 88, 244, 207, 198, 4, 104] rfl

private lemma horb_71_127 : OrbitGood 71 [1, 3, 4, 17, 25, 33] :=
  lift_71 [108, 146, 103, 76, 201, 158, 179, 74, 93, 109, 115, 138, 150, 246, 209, 172, 183, 75, 80, 82, 102, 83] rfl

private lemma horb_71_128 : OrbitGood 71 [1, 3, 4, 5, 25, 29] :=
  lift_71 [146, 216, 87, 244, 233, 76, 202, 82, 102, 144, 179, 246, 207, 122, 183, 229, 209, 180, 27, 108, 86, 78] rfl

set_option maxRecDepth 16000 in
private lemma sieve_71 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 71 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 71 ≤ s * x i % (7 * 71) ∧ s * x i % (7 * 71) ≤ 6 * 71 := by
  refine prime_sieve_of_certs (p := 71) (m := 35) (depth := 6)
    (by norm_num) (by omega) rfl (by change 35 < 64; omega)
    bm_71 orbs_71 root71.cert hbm_71 root71.proper root71.checked ?_
  intro oi hoi
  have hbound : oi < 129 := by simpa [orbs_71] using hoi
  interval_cases oi
  exacts [horb_71_0, horb_71_1, horb_71_2, horb_71_3, horb_71_4, horb_71_5, horb_71_6, horb_71_7, horb_71_8, horb_71_9, horb_71_10, horb_71_11, horb_71_12, horb_71_13, horb_71_14, horb_71_15, horb_71_16, horb_71_17, horb_71_18, horb_71_19, horb_71_20, horb_71_21, horb_71_22, horb_71_23, horb_71_24, horb_71_25, horb_71_26, horb_71_27, horb_71_28, horb_71_29, horb_71_30, horb_71_31, horb_71_32, horb_71_33, horb_71_34, horb_71_35, horb_71_36, horb_71_37, horb_71_38, horb_71_39, horb_71_40, horb_71_41, horb_71_42, horb_71_43, horb_71_44, horb_71_45, horb_71_46, horb_71_47, horb_71_48, horb_71_49, horb_71_50, horb_71_51, horb_71_52, horb_71_53, horb_71_54, horb_71_55, horb_71_56, horb_71_57, horb_71_58, horb_71_59, horb_71_60, horb_71_61, horb_71_62, horb_71_63, horb_71_64, horb_71_65, horb_71_66, horb_71_67, horb_71_68, horb_71_69, horb_71_70, horb_71_71, horb_71_72, horb_71_73, horb_71_74, horb_71_75, horb_71_76, horb_71_77, horb_71_78, horb_71_79, horb_71_80, horb_71_81, horb_71_82, horb_71_83, horb_71_84, horb_71_85, horb_71_86, horb_71_87, horb_71_88, horb_71_89, horb_71_90, horb_71_91, horb_71_92, horb_71_93, horb_71_94, horb_71_95, horb_71_96, horb_71_97, horb_71_98, horb_71_99, horb_71_100, horb_71_101, horb_71_102, horb_71_103, horb_71_104, horb_71_105, horb_71_106, horb_71_107, horb_71_108, horb_71_109, horb_71_110, horb_71_111, horb_71_112, horb_71_113, horb_71_114, horb_71_115, horb_71_116, horb_71_117, horb_71_118, horb_71_119, horb_71_120, horb_71_121, horb_71_122, horb_71_123, horb_71_124, horb_71_125, horb_71_126, horb_71_127, horb_71_128]


private def bm_73 : BMap :=
  .n (.n (.n (.n (.n (.n (.z) (.l 10758562114)) (.n (.l 36712882456) (.z))) (.n (.n (.l 34561524609) (.z)) (.n (.l 613566756) (.z)))) (.n (.n (.n (.l 60130557955) (.l 699050)) (.n (.l 38958941256) (.z))) (.n (.n (.l 35995916320) (.z)) (.n (.l 9966882960) (.z))))) (.n (.n (.n (.n (.l 66571993119) (.l 2852213770)) (.n (.l 40945354888) (.z))) (.n (.n (.l 35168215233) (.z)) (.n (.l 9815270436) (.z)))) (.n (.n (.n (.l 51602529281) (.z)) (.n (.l 4903735876) (.z))) (.n (.n (.l 37615617552) (.z)) (.n (.l 8936032848) (.z)))))) (.n (.n (.n (.n (.n (.l 1023) (.l 5639902466)) (.n (.l 9163575688) (.z))) (.n (.n (.l 6467715521) (.z)) (.n (.l 19633555748) (.z)))) (.n (.n (.n (.l 2013327363) (.z)) (.n (.l 18397340228) (.z))) (.n (.n (.l 13025479728) (.z)) (.n (.l 22167437840) (.z))))) (.n (.n (.n (.n (.l 133169159) (.l 1431568426)) (.n (.l 18325195912) (.z))) (.n (.n (.l 12986364000) (.z)) (.n (.l 17794630788) (.z)))) (.n (.n (.n (.l 3761768193) (.z)) (.n (.l 19614961700) (.z))) (.n (.n (.l 8884347408) (.z)) (.n (.l 21643929680) (.z))))))
private def orbs_73 : List (List ℕ) := [[1, 2, 3, 4, 5, 6], [1, 2, 3, 23, 24, 26], [1, 2, 6, 23, 24, 26], [1, 4, 5, 6, 7, 11], [1, 3, 10, 13, 23, 33], [1, 2, 5, 6, 7, 8], [1, 5, 6, 7, 8, 11], [1, 5, 6, 7, 8, 13], [1, 3, 12, 13, 15, 23], [1, 4, 30, 31, 34, 35], [1, 4, 11, 30, 34, 35], [1, 6, 8, 10, 11, 14], [1, 6, 8, 9, 10, 26], [1, 3, 12, 20, 23, 26], [1, 3, 12, 23, 26, 29], [1, 4, 5, 9, 17, 19], [1, 4, 6, 10, 16, 33], [1, 3, 4, 16, 24, 33], [1, 3, 12, 18, 25, 26], [1, 2, 3, 5, 12, 26], [1, 3, 4, 5, 13, 16], [1, 3, 4, 5, 7, 31], [1, 3, 4, 5, 13, 18], [1, 3, 4, 10, 18, 33], [1, 3, 4, 5, 18, 33], [1, 2, 13, 15, 24, 28], [1, 3, 4, 5, 13, 23], [1, 2, 3, 4, 5, 13], [1, 3, 4, 5, 13, 32], [1, 3, 4, 5, 7, 13], [1, 3, 4, 5, 13, 14], [1, 3, 4, 5, 13, 25], [1, 3, 4, 5, 9, 13], [1, 6, 7, 8, 9, 15], [1, 4, 5, 27, 31, 32], [1, 3, 11, 12, 23, 34], [1, 3, 18, 28, 31, 34], [1, 4, 5, 18, 20, 35], [1, 3, 4, 31, 33, 34], [1, 3, 4, 5, 18, 27], [1, 2, 13, 15, 22, 28], [1, 3, 4, 5, 18, 19], [1, 3, 4, 5, 7, 18], [1, 3, 4, 5, 14, 18], [1, 3, 4, 5, 18, 20], [1, 3, 4, 5, 18, 26], [1, 4, 7, 11, 13, 15], [1, 3, 4, 5, 9, 19], [1, 3, 4, 5, 25, 33], [1, 3, 4, 5, 20, 25], [1, 3, 4, 22, 25, 26], [1, 3, 4, 28, 31, 34], [1, 2, 13, 15, 27, 28], [1, 2, 25, 26, 27, 28], [1, 2, 19, 26, 27, 28], [1, 4, 27, 31, 34, 35], [1, 3, 4, 5, 14, 31], [1, 2, 3, 4, 5, 19]]
private def ctx73 : ModContext := ⟨73, 36, bm_73.get 0, orbs_73⟩

set_option maxRecDepth 8000 in
private lemma hbm_73 : checkBMapRange 73 36 bm_73 6 0 = true := rfl


set_option maxRecDepth 6000 in
private def root73_6 : CheckedMod ctx73 4 33 68719476735 [6, 1] :=
  CheckedMod.packed 6 7 6
    0xb4311a71e078f38163e272c27acdc09b99f85b3e255cd03af42f9f1675355c793085650f160fb05912c18287922a1eb39516d43d64dcc7b6a3e8aae6be03ca9e6b2ae9dc2d550a175550faea6ab8db894493ca1a481e7024fbc81ea741f6d15240b1e6b2511a0b3e7c55d6cf379d81b7d63fa2ec0da911f55852381585d3edb1ac8d5c6aa3531a85b3c6080c22dab0a47d79020c5c0a92d19e6d5341b5604ec303c6ebd0aa8598fbc990c2de4ca16dd349e7614eb702a6ec0dc2aac7f4164cf6eb6b268b2111a4dc11276048f36e14133ec2f2ca220f44ea9606ca181b58faa2711ed645334117e24ebaf2b0a099f96454341e89d52a519e54f355f78e56f0ba79baf3eb1f544e23da4b2b022da192560461924646127e045086b88140b38693eb388545f58d26df38deb69226ab6b248bef77dc58e24108171b255b7d259c7bc2da0f349640e071649e40ff03c7de3cf1d78e3c6de34f1962b0a302c6f40e2c7d62322f93a8a0e2d03fd78c91e5020f1ba940f2c81fd259c75e815c694317a4b12292c6e3af359e2483a68bae207d7d540f7140db88485b27d370cb76a877dc25134617db73a8f1351b381b71a6f626d1349ea315f6c93491680185f24e17d142b8da88a42db869a48b51370df51336d2719f0217c8e7b0c0a19af4c030a0458186250e085f389f41a5042fb6e215655236d45568934b94adb513345325955114ec2a2263bc89548d551b452a4ab8544cd344965544d1b12b01c2ab70235655236e25955134b90f60508702301140c3112d044aa9441418185b209882c40030c04b40dc2ad813491671
    rfl rfl

set_option maxRecDepth 6000 in
private def root73_7 : CheckedMod ctx73 4 65 68719476703 [7, 1] :=
  CheckedMod.packed 6 7 6
    0x248486d1c6a0899b239623471a6d324bc279acd48f4cd664721acb68e35044504cd92b8eb26d2e73b09acf35924504cd66c721acb5e42285b509e6e1cd2f2545230cf44e90cb0b4899c8b4bc96268c349b89a5e433b05a452890f3928cdaea269b6ea299f19bd245d36914cce45d4cdb9c569234cf5cd34d74a336c47a2d2367a489cd2fd92839219a8a10b7571492121b48186e486369190d085c364ad4691b6d231a46afd140d36a385044d33dc0508e4369b8e436af21a638d169b863a82267b6822bd74f40e389a37103e388e6ba27c2763741127504616a9e83671a0d19cdb4dc45038d15cdd3d1417a742da2834bd74d91b88f5f24e98671aec8db46789334dc4064049c23a290d6e90c9c3a4389c38d476489c6a9e94666c91b6d58cc69768c8482489b253a23cc491932321209226c9623d08d1909e84461b1e74f34d503501740c26138ec279c699d34a446334cac48c9a63
    rfl rfl

set_option maxRecDepth 6000 in
private def root73_13 : CheckedMod ctx73 4 4097 68719476639 [13, 1] :=
  CheckedMod.packed 6 7 6
    0x62428d2252441a51bada9335ac1c4ab0e9c8b556df365d7db6cc8846aa8ea4ff3a46636d05726c4873682b893faaddcfb2713503321c7abe464a341a34ce69c0cb469c11b2da0d778c91b667332309d613216240d91cdb1027468921c5b2d8243cf34f327d57e806090946643ceac818e428e33301c6a409c6cc8778d850e381b365b5204ebc55508e91b554ad24d9bed30aa1c93122b768ea2471bf21c91ea2bd95b2345ac7d16e7194389f91468ea20149f50db6946f149991f6224e9c703afc8cb4778c5a09b26ea47a7234cfa00c11c8680a8d2241f69ba7be693b026748ff61339a71b3230fc64f4d83a36ec07a7231a465b3d3814ce9e99a4c9e99d5b49f38d07cdb8d238106e47ea8730fb3db52076031c08614755b241551b3a9ea34d9d0788eb44aa84aa847c6eb4a58e06cd581a3253949e36c880304681a0db4e376051b68eac40f1a504681f23dc878aa4f9c0eb123f6055d91e8eb291cd19d8d938d261d7a88f2380f3161c0ea061c31a1c6e92a81eea0e93243c382340d28d881facc8fbcdb65236d98cd28c9a6528d5a72c65850e365534da8d456b2a2469a919b6c289475b6988144a3cc344db2c1b2e9c02f81680ac05402f01800c02d32dab056da49546c0a69286cb4c2aa5920554669
    rfl rfl

set_option maxRecDepth 6000 in
private def root73_14 : CheckedMod ctx73 4 8193 68719472543 [14, 1] :=
  CheckedMod.packed 6 7 6
    0x3a6ae6e44ea2bd59728538965eb8b11ae371a2b2fd389c59788bb0c4e1b1e60a46a26ea4c9ba8aede516375b8965ea4bd14292c592f6d25cd1597693ceb712cbe4d7bca2276af75448f8026baf1a2ec493d5837c4e621c9902bc0887265a47e222b10e48a88f4c4ae204be78954448588984438d23524db2e2e691c69c2cb89286afce5ee27199c926658a39c48d94a37644c621c691ee0e719385970d5ea8f46bb48d4ce14d2799b99f35284dc34e4a1459f13c936a2cce59c48de85634527a16dc5bc4f24da8e2d92788d72285349eec18e270cd4618d6714f1a29b88ea30c6b38a7e234472269c474e4ced88ea2b1ac72689b6145434d671936ab1a2709c5893763899716e8c6c9c50a2a23a6c68a8cadd175c38a17513a337ae745dc1f798288fa2f387138c3ccd891398434e6125ac4f1c8a50b19460a1748b869b26b0de89c335251c5abae142922a21cf450a4e1be159949c358aeb69ac874712cbd4ce44d239644daa1075358d9396348e8e25ac6ca6ba46dba9a1f1538d9348e5dd605758a34915d6af22b9ae36dc389c5db31de890447223711688fc4385a8913689badac723553f1b6b9a911d6d632c5c6dae70acbb3579828e8dc32e1c4e13b1c4e2d565ca344e597b14689bb12350976ec3785628a17518d45ba8ea27142ea887470ba8d517716661
    rfl rfl

set_option maxRecDepth 6000 in
private def root73_19 : CheckedMod ctx73 4 262145 68719464351 [19, 1] :=
  CheckedMod.packed 6 7 6
    0x2513124272d9e921396871a4a22c1a0e3111b50916346079261c5bb45235991e9cb645288d990d6848b1c09226c8f2df28b028819eda058af6d02c5122b3622796701c89c889cf314464748472901b323cf55db01860250e90e1391664b09c89c88bc731634e7304a1cf1c08bc731562720d1b3234ce41a366469a2eb3235296ca2321a319c464384e4646ab8a1a8a29190360335044dc50e35193916b185252447a4698e1de50d389e24193548227bdc1e058a2814696acc8d2ccb82728e1a0e30a41408bcc575920995716d8b43c9e2d316a8b64574788ba3c562ba913715e8ab4565e3515d8a909cca4dd41830595f15d64a08b0a047323593aa142cb0df8ae9c58c5520242139c75483ba7326e45320c3013073aa41548ae9cc99e05c74e385881a0eb0693881a8cb8ea4731e428444bc551884ee74cb109b092069450b81834d151281888df345459285180c782341160b8a130a40d149c62188dc830a1a311a7038c446d622e11526499418511c612814ae8771160d046038d9430527099452818ad189440dd3a1392141bce486eb921a88ba6b90c9de3a1389c850929c93ce450c99244d3a40c49226f2473a8d69944ea0712309bcea28436f02e1c69a4a3ae3d149ce710339e70f902a2489baa24e1b602a9
    rfl rfl

set_option maxRecDepth 6000 in
private def root73_20 : CheckedMod ctx73 4 524289 68719202207 [20, 1] :=
  CheckedMod.packed 6 7 6
    0x2246035d17e0569af26713d026bd80d5cd18db815b138d9b1aeae89e4e07e304d5ca07d9351181f5e8a1de35b36607a26d05f9afb6682303ebd35478f042c2189f26e279f5ea90120a3d03f582747028f438d80e288a9cf9a703ece8e03843aa73e69c0fb5154de81f5e9c9bc832a2b894c526355239170d65457c49a0ca20f3266c4f28836cf44d7cd16d5379c6d0569adaa6fc4f38da8af35078f102a2299b9126f3f582a4046c681d051231a991119c35f34533637ec4e12099a6ca26a6fd7233519e8cdc67634119715225cdc8917d7afc65117ccd65f342364d4537fae9c0fb78d8ce502f1c69a2746c44312269ae8627c9b3515dfa89d19a6cb67468afee8acc499871535ca528cbcb9c4f266af4d45f3b00bcf94713c9bf554d77d990e08d035234508acc85c54860e1876d426e345456b87406a4689a90367468afce6d038ce5cdc523417ae1d01ceded6f5370a1acdeb6f416545b720557a6818108ce25103a5bb8740689d1a905562417661
    rfl rfl

set_option maxRecDepth 6000 in
private def root73_26 : CheckedMod ctx73 4 33554433 68718677919 [26, 1] :=
  CheckedMod.packed 6 7 6
    0xa9f228606a35cd631a99e6a9ac367d7633646215606cfeea4c48bc358913c6a0b21ac13cef876b304eb07b8173646123ec2ac8ba50d90a335584f6a4e9c07af24adda0792683470a11b47d81a48f66c2a9a0c2af27643f0a446b691b09a4e160a180b1aa9a0ac26b17202c2ca9b70b06f2b09ac5d40aa913c930e42d3b09e31b08cd42482c9b5da84d7423810d6905e1813ed2f099a834bad0c1d38d0ac46c301b4bad0c1574d630230205a5c9d3536905d6f218de68db3d564c56d358f78af2c4b9eb3e63266ac6bb4b38d23ce28ada691badc6ba691fe349736e335349a5fdf1923cad02e9a79c66a691f554963dc67ae9d41b355b81a5aa10e154906e1556ad2a79a102a7ad6141b382385b41a5fc081e67017602480a2c5084930281e51c27b5e158f661
    rfl rfl

set_option maxRecDepth 6000 in
private def root73_27 : CheckedMod ctx73 4 67108865 68685123487 [27, 1] :=
  CheckedMod.packed 6 7 6
    0x12609445b813a12e639c6287244942a548f44e139151ab218e1e944d690c248f38d484f90ca8c853ae80f30dc3cc34913e4329a6046436519173ec8cc4e2b19688f3915d5ae447227c8666a464c6ca27af2480e44c922040f44a44ec9e71ae89cc38909e4a1e61a2c98ce80c385938d784f64cae48c98e152435da52432ba69e654569234d949734facc8698e25c74311a872e6ac50babd49bc4a2272a652284dc8a1551a73b01b8a1d0a3871e6bc27b74e68d755c88fb03489ed15d4492b0226352656032265a934b15a551365289746c4059817385954e7030c061b4b98e15159115ccaf9
    rfl rfl

set_option maxRecDepth 6000 in
private def root73_33 : CheckedMod ctx73 4 4294967297 68618014623 [33, 1] :=
  CheckedMod.packed 6 7 6
    0xc4647191b42230db4135ccaac6b98db60f591690f24246573ea0850920345078db910797b130b9ee46985244d9a0db0d33a435604246a9f1226c914da3b0a62511548e6da6722ac0836d630bcc122749120f31dc8a455b798c836523c836ad41b239141b56b899cda44e3cdab594de41b615a8c8504006346d1271a2d49728d13489c6d328a163917389391a5e9d034674636338d11d0346738c9b2d2ed0391664697b01f198b1e03c914e48cfa848530180f24627a04243fb87c8674079a702121f7002e1cf1c49a0f494e8d034409d03869c4e21257918cd702c0178e3ce28d14cfa74079c51a281f4c2d467ae63
    rfl rfl

set_option maxRecDepth 6000 in
private def root73_34 : CheckedMod ctx73 4 8589934593 64323047327 [34, 1] :=
  CheckedMod.packed 6 7 6
    0x1090e3280a119371d440e384e8d92052910351740d751237cb2a2e699d21c29ae748cc7d47c9790e8dfa92e9990e9985735134245eaa512074491c30e138a48984a138cea37230bc4feb9e18a306d9d22ec551f23a45d47ea911869370c4648bf54a09306919219d1b0d930e8e45d8c9429ae6332685d3a36d05f28c986dc7230bd7ca9120684532160d28d86a18da71aec65105cd385264cadc6a1c8ddb85738a36d05ea49ae71371b0bd7c811d37ca191f72013a34ce24e349fb1a109c60508c8e85d8908d4fab0cc0baf968ea875098473a642fd90c51f6b1
    rfl rfl

set_option maxRecDepth 6000 in
private def root73 : CheckedMod ctx73 5 1 68719476735 [1] :=
  CheckedMod.branch 0 [11] rfl rfl
    (CheckedKids.cons (a := 6) rfl root73_6
      (CheckedKids.cons (a := 7) rfl root73_7
      (CheckedKids.cons (a := 13) rfl root73_13
      (CheckedKids.cons (a := 14) rfl root73_14
      (CheckedKids.cons (a := 19) rfl root73_19
      (CheckedKids.cons (a := 20) rfl root73_20
      (CheckedKids.cons (a := 26) rfl root73_26
      (CheckedKids.cons (a := 27) rfl root73_27
      (CheckedKids.cons (a := 33) rfl root73_33
      (CheckedKids.cons (a := 34) rfl root73_34
      (CheckedKids.nil rfl)))))))))))

private lemma lift_73 {a b c d e f : ℕ} (S : List ℕ)
    (h : checkLiftRows (buildSRows 73 21 5 a b c d e f S) = true) :
    OrbitGood 73 [a,b,c,d,e,f] :=
  orbitGood_of_checkLiftRows (by norm_num) (by omega) rfl rfl S h

private lemma horb_73_0 : OrbitGood 73 [1, 2, 3, 4, 5, 6] :=
  lift_73 [75, 223, 239, 194, 74, 152, 255, 206, 134, 78, 114, 150, 103, 165, 76, 243, 2, 191, 128, 93, 13, 123, 198, 16, 110] rfl

private lemma horb_73_1 : OrbitGood 73 [1, 2, 3, 23, 24, 26] :=
  lift_73 [75, 157, 237, 244, 255, 148, 78, 95, 172, 93, 109, 158, 185, 90, 173, 141, 145, 184, 128, 82, 155, 5] rfl

private lemma horb_73_2 : OrbitGood 73 [1, 2, 6, 23, 24, 26] :=
  lift_73 [74, 234, 206, 246, 158, 130, 207, 150, 199, 81, 166, 242, 85, 134, 75, 123, 180, 141, 253, 97, 93, 104] rfl

private lemma horb_73_3 : OrbitGood 73 [1, 4, 5, 6, 7, 11] :=
  lift_73 [95, 130, 151, 100, 248, 85, 141, 235, 218, 120, 227, 118, 178, 206, 157, 97, 228, 246, 109, 78, 6, 247, 76, 99] rfl

private lemma horb_73_4 : OrbitGood 73 [1, 3, 10, 13, 23, 33] :=
  lift_73 [75, 148, 171, 214, 92, 100, 185, 145, 159, 114, 110, 255, 158, 220, 193, 85, 141, 99, 169, 167, 82, 90, 102] rfl

private lemma horb_73_5 : OrbitGood 73 [1, 2, 5, 6, 7, 8] :=
  lift_73 [74, 116, 127, 251, 230, 92, 220, 183, 192, 241, 180, 89, 158, 104, 130, 239, 213, 162, 166, 255, 141, 156, 109] rfl

private lemma horb_73_6 : OrbitGood 73 [1, 5, 6, 7, 8, 11] :=
  lift_73 [74, 120, 116, 95, 185, 184, 213, 241, 205, 169, 249, 227, 170, 75, 214, 106, 179, 235, 4, 109, 102, 181] rfl

private lemma horb_73_7 : OrbitGood 73 [1, 5, 6, 7, 8, 13] :=
  lift_73 [74, 127, 172, 116, 213, 130, 171, 248, 235, 190, 108, 185, 220, 113, 104, 88, 173, 106, 122, 186, 230] rfl

private lemma horb_73_8 : OrbitGood 73 [1, 3, 12, 13, 15, 23] :=
  lift_73 [99, 155, 100, 176, 214, 79, 145, 82, 173, 222, 235, 230, 116, 223, 194, 107, 180, 166, 243, 255, 89, 74] rfl

private lemma horb_73_9 : OrbitGood 73 [1, 4, 30, 31, 34, 35] :=
  lift_73 [85, 197, 248, 190, 113, 137, 253, 150, 221, 163, 95, 156, 155, 86, 241, 183, 138, 211, 194, 82, 74, 102, 79, 81] rfl

private lemma horb_73_10 : OrbitGood 73 [1, 4, 11, 30, 34, 35] :=
  lift_73 [78, 95, 145, 124, 255, 220, 199, 227, 107, 171, 253, 164, 89, 86, 155, 180, 244, 123, 179, 118, 176] rfl

private lemma horb_73_11 : OrbitGood 73 [1, 6, 8, 10, 11, 14] :=
  lift_73 [78, 92, 199, 151, 230, 246, 124, 155, 158, 214, 157, 244, 136, 118, 197, 176, 184, 218, 142, 132] rfl

private lemma horb_73_12 : OrbitGood 73 [1, 6, 8, 9, 10, 26] :=
  lift_73 [74, 158, 176, 213, 131, 207, 228, 230, 250, 135, 247, 155, 110, 95, 89, 185, 101, 206, 123, 186, 137, 75] rfl

private lemma horb_73_13 : OrbitGood 73 [1, 3, 12, 20, 23, 26] :=
  lift_73 [99, 134, 157, 171, 249, 204, 172, 90, 75, 83, 97, 107, 242, 106, 185, 176, 194, 79, 174, 244, 41, 88, 76] rfl

private lemma horb_73_14 : OrbitGood 73 [1, 3, 12, 23, 26, 29] :=
  lift_73 [89, 100, 103, 207, 192, 208, 156, 185, 179, 74, 145, 178, 235, 121, 221, 172, 243, 165, 78, 87, 138, 75] rfl

private lemma horb_73_15 : OrbitGood 73 [1, 4, 5, 9, 17, 19] :=
  lift_73 [95, 241, 130, 220, 157, 218, 239, 171, 206, 152, 144, 170, 81, 221, 97, 110, 104, 88, 85, 106, 76] rfl

private lemma horb_73_16 : OrbitGood 73 [1, 4, 6, 10, 16, 33] :=
  lift_73 [78, 158, 197, 107, 137, 255, 138, 111, 86, 127, 85, 95, 242, 220, 222, 148, 232, 184, 114, 108, 150, 88] rfl

private lemma horb_73_17 : OrbitGood 73 [1, 3, 4, 16, 24, 33] :=
  lift_73 [114, 172, 223, 242, 110, 150, 230, 169, 96, 187, 221, 180, 109, 200, 149, 171, 93, 206, 134, 138, 89, 6, 74] rfl

private lemma horb_73_18 : OrbitGood 73 [1, 3, 12, 18, 25, 26] :=
  lift_73 [89, 159, 121, 152, 145, 155, 134, 212, 114, 120, 100, 173, 86, 183, 232, 180, 110, 193, 123, 96, 6] rfl

private lemma horb_73_19 : OrbitGood 73 [1, 2, 3, 5, 12, 26] :=
  lift_73 [89, 246, 255, 151, 206, 74, 83, 179, 150, 100, 164, 227, 228, 152, 199, 88, 78, 254, 201, 2, 86] rfl

private lemma horb_73_20 : OrbitGood 73 [1, 3, 4, 5, 13, 16] :=
  lift_73 [114, 172, 223, 145, 162, 103, 225, 150, 78, 134, 99, 227, 120, 93, 178, 249, 241, 85, 207, 83, 65, 95] rfl

private lemma horb_73_21 : OrbitGood 73 [1, 3, 4, 5, 7, 31] :=
  lift_73 [114, 151, 179, 207, 249, 106, 162, 141, 234, 85, 79, 178, 131, 89, 83, 254, 221, 150, 95, 86, 74, 115, 213] rfl

private lemma horb_73_22 : OrbitGood 73 [1, 3, 4, 5, 13, 18] :=
  lift_73 [114, 150, 103, 166, 141, 76, 78, 255, 99, 100, 149, 120, 155, 197, 251, 223, 93, 227, 178, 94, 179, 185] rfl

private lemma horb_73_23 : OrbitGood 73 [1, 3, 4, 10, 18, 33] :=
  lift_73 [114, 99, 169, 223, 204, 193, 110, 187, 120, 156, 207, 244, 107, 190, 228, 249, 158, 232, 176, 155, 82, 220] rfl

private lemma horb_73_24 : OrbitGood 73 [1, 3, 4, 5, 18, 33] :=
  lift_73 [114, 159, 172, 223, 249, 96, 151, 116, 155, 150, 74, 99, 129, 199, 220, 221, 138, 82, 76, 88, 79] rfl

private lemma horb_73_25 : OrbitGood 73 [1, 2, 13, 15, 24, 28] :=
  lift_73 [82, 237, 96, 213, 244, 113, 242, 144, 106, 251, 102, 155, 215, 223, 75, 137, 249, 103, 221, 158, 87, 78] rfl

private lemma horb_73_26 : OrbitGood 73 [1, 3, 4, 5, 13, 23] :=
  lift_73 [114, 151, 179, 207, 255, 141, 82, 152, 215, 78, 187, 145, 223, 93, 142, 94, 158, 79, 103, 156, 113, 127, 89] rfl

private lemma horb_73_27 : OrbitGood 73 [1, 2, 3, 4, 5, 13] :=
  lift_73 [75, 248, 206, 95, 230, 172, 83, 164, 116, 159, 141, 78, 244, 151, 192, 86, 114, 109, 142, 155, 2, 110] rfl

private lemma horb_73_28 : OrbitGood 73 [1, 3, 4, 5, 13, 32] :=
  lift_73 [114, 86, 183, 134, 237, 225, 214, 158, 106, 248, 85, 152, 194, 211, 141, 251, 120, 96, 138, 172, 78, 80] rfl

private lemma horb_73_29 : OrbitGood 73 [1, 3, 4, 5, 7, 13] :=
  lift_73 [114, 86, 166, 141, 190, 85, 82, 207, 162, 127, 232, 242, 149, 145, 103, 117, 165, 116, 164, 198, 193, 76, 99] rfl

private lemma horb_73_30 : OrbitGood 73 [1, 3, 4, 5, 13, 14] :=
  lift_73 [121, 151, 193, 95, 134, 85, 120, 86, 83, 124, 178, 164, 97, 204, 106, 162, 169, 102, 251, 173, 82, 99] rfl

private lemma horb_73_31 : OrbitGood 73 [1, 3, 4, 5, 13, 25] :=
  lift_73 [121, 151, 214, 179, 106, 81, 144, 228, 249, 116, 79, 149, 230, 113, 248, 152, 211, 193, 194, 118, 223, 76] rfl

private lemma horb_73_32 : OrbitGood 73 [1, 3, 4, 5, 9, 13] :=
  lift_73 [114, 86, 151, 214, 249, 149, 120, 88, 157, 191, 106, 141, 179, 234, 237, 164, 100, 116, 87, 142, 82, 78, 90] rfl

private lemma horb_73_33 : OrbitGood 73 [1, 6, 7, 8, 9, 15] :=
  lift_73 [89, 110, 199, 155, 207, 172, 114, 249, 151, 123, 134, 234, 255, 85, 111, 187, 79, 99, 82, 223, 78, 32, 86, 76, 80, 157] rfl

private lemma horb_73_34 : OrbitGood 73 [1, 4, 5, 27, 31, 32] :=
  lift_73 [95, 117, 221, 151, 110, 130, 102, 74, 158, 213, 249, 166, 155, 157, 120, 164, 228, 250, 88, 206, 81, 87] rfl

private lemma horb_73_35 : OrbitGood 73 [1, 3, 11, 12, 23, 34] :=
  lift_73 [89, 221, 165, 193, 96, 95, 83, 169, 244, 74, 223, 172, 121, 171, 180, 179, 142, 103, 148, 25, 99, 80] rfl

private lemma horb_73_36 : OrbitGood 73 [1, 3, 18, 28, 31, 34] :=
  lift_73 [82, 152, 249, 93, 193, 176, 228, 225, 120, 221, 137, 121, 116, 166, 206, 162, 117, 100, 88, 85, 23, 78] rfl

private lemma horb_73_37 : OrbitGood 73 [1, 4, 5, 18, 20, 35] :=
  lift_73 [95, 248, 150, 145, 227, 92, 165, 149, 221, 138, 169, 246, 96, 97, 137, 172, 255, 198, 74, 121, 88, 78] rfl

private lemma horb_73_38 : OrbitGood 73 [1, 3, 4, 31, 33, 34] :=
  lift_73 [114, 113, 151, 235, 179, 171, 241, 186, 95, 148, 218, 144, 78, 106, 214, 230, 80, 120, 85, 141, 76, 2] rfl

private lemma horb_73_39 : OrbitGood 73 [1, 3, 4, 5, 18, 27] :=
  lift_73 [114, 165, 223, 204, 221, 230, 172, 248, 214, 170, 110, 179, 130, 249, 194, 88, 222, 76, 78, 174] rfl

private lemma horb_73_40 : OrbitGood 73 [1, 2, 13, 15, 22, 28] :=
  lift_73 [74, 248, 141, 230, 192, 75, 244, 107, 103, 113, 223, 99, 159, 137, 142, 205, 228, 89, 120, 234, 151, 2] rfl

private lemma horb_73_41 : OrbitGood 73 [1, 3, 4, 5, 18, 19] :=
  lift_73 [121, 200, 151, 81, 150, 130, 110, 223, 228, 165, 149, 95, 243, 191, 93, 249, 107, 103, 97, 96, 136, 74] rfl

private lemma horb_73_42 : OrbitGood 73 [1, 3, 4, 5, 7, 18] :=
  lift_73 [114, 223, 165, 157, 248, 178, 85, 200, 145, 194, 134, 93, 211, 128, 74, 159, 251, 162, 90, 86, 130, 234] rfl

private lemma horb_73_43 : OrbitGood 73 [1, 3, 4, 5, 14, 18] :=
  lift_73 [121, 193, 117, 228, 151, 192, 131, 172, 97, 130, 88, 178, 79, 85, 220, 106, 144, 148, 93, 234, 95, 1, 141] rfl

private lemma horb_73_44 : OrbitGood 73 [1, 3, 4, 5, 18, 20] :=
  lift_73 [121, 223, 165, 228, 190, 141, 104, 129, 75, 99, 142, 194, 173, 197, 234, 93, 221, 162, 97, 124, 110, 79, 83] rfl

private lemma horb_73_45 : OrbitGood 73 [1, 3, 4, 5, 18, 26] :=
  lift_73 [114, 158, 193, 131, 221, 227, 99, 172, 141, 237, 102, 255, 130, 164, 118, 181, 214, 179, 104, 242, 116, 11] rfl

private lemma horb_73_46 : OrbitGood 73 [1, 4, 7, 11, 13, 15] :=
  lift_73 [95, 116, 137, 151, 253, 204, 107, 158, 241, 179, 230, 221, 109, 75, 171, 74, 117, 142, 206, 185, 103] rfl

private lemma horb_73_47 : OrbitGood 73 [1, 3, 4, 5, 9, 19] :=
  lift_73 [121, 79, 200, 190, 134, 174, 237, 166, 204, 152, 194, 93, 128, 223, 109, 149, 165, 248, 78, 178, 11, 158] rfl

private lemma horb_73_48 : OrbitGood 73 [1, 3, 4, 5, 25, 33] :=
  lift_73 [121, 86, 152, 218, 141, 149, 131, 106, 184, 237, 158, 107, 88, 111, 165, 194, 116, 96, 81, 166, 236] rfl

private lemma horb_73_49 : OrbitGood 73 [1, 3, 4, 5, 20, 25] :=
  lift_73 [121, 86, 152, 103, 75, 215, 145, 249, 193, 158, 228, 220, 141, 85, 108, 204, 166, 234, 114, 235, 102, 200, 76] rfl

private lemma horb_73_50 : OrbitGood 73 [1, 3, 4, 22, 25, 26] :=
  lift_73 [114, 86, 221, 158, 163, 138, 89, 201, 165, 218, 223, 120, 248, 145, 151, 164, 107, 187, 97, 132, 109, 123, 108] rfl

private lemma horb_73_51 : OrbitGood 73 [1, 3, 4, 28, 31, 34] :=
  lift_73 [114, 106, 230, 162, 211, 113, 149, 235, 190, 121, 144, 155, 142, 200, 244, 88, 93, 167, 215, 110, 143] rfl

private lemma horb_73_52 : OrbitGood 73 [1, 2, 13, 15, 27, 28] :=
  lift_73 [74, 102, 244, 88, 237, 230, 213, 227, 167, 117, 128, 83, 144, 215, 99, 106, 228, 137, 78, 76, 134, 85, 86] rfl

private lemma horb_73_53 : OrbitGood 73 [1, 2, 25, 26, 27, 28] :=
  lift_73 [81, 220, 171, 234, 248, 88, 87, 101, 95, 179, 249, 123, 76, 164, 113, 130, 242, 137, 132, 4, 106, 128] rfl

private lemma horb_73_54 : OrbitGood 73 [1, 2, 19, 26, 27, 28] :=
  lift_73 [74, 237, 123, 106, 178, 227, 97, 251, 241, 96, 186, 187, 128, 155, 88, 164, 194, 151, 239, 122, 75, 80] rfl

private lemma horb_73_55 : OrbitGood 73 [1, 4, 27, 31, 34, 35] :=
  lift_73 [78, 204, 135, 138, 79, 194, 114, 197, 173, 145, 81, 124, 199, 186, 121, 158, 88, 177, 92, 94, 6, 85] rfl

private lemma horb_73_56 : OrbitGood 73 [1, 3, 4, 5, 14, 31] :=
  lift_73 [150, 103, 152, 237, 124, 86, 128, 100, 89, 149, 242, 116, 113, 141, 234, 169, 202, 85, 221, 225, 96] rfl

private lemma horb_73_57 : OrbitGood 73 [1, 2, 3, 4, 5, 19] :=
  lift_73 [82, 227, 141, 157, 223, 100, 102, 188, 239, 97, 248, 78, 151, 96, 228, 179, 255, 124, 178, 25, 186, 243, 76, 103] rfl

set_option maxRecDepth 16000 in
private lemma sieve_73 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 73 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 73 ≤ s * x i % (7 * 73) ∧ s * x i % (7 * 73) ≤ 6 * 73 := by
  refine prime_sieve_of_certs (p := 73) (m := 36) (depth := 6)
    (by norm_num) (by omega) rfl (by change 36 < 64; omega)
    bm_73 orbs_73 root73.cert hbm_73 root73.proper root73.checked ?_
  intro oi hoi
  have hbound : oi < 58 := by simpa [orbs_73] using hoi
  interval_cases oi
  exacts [horb_73_0, horb_73_1, horb_73_2, horb_73_3, horb_73_4, horb_73_5, horb_73_6, horb_73_7, horb_73_8, horb_73_9, horb_73_10, horb_73_11, horb_73_12, horb_73_13, horb_73_14, horb_73_15, horb_73_16, horb_73_17, horb_73_18, horb_73_19, horb_73_20, horb_73_21, horb_73_22, horb_73_23, horb_73_24, horb_73_25, horb_73_26, horb_73_27, horb_73_28, horb_73_29, horb_73_30, horb_73_31, horb_73_32, horb_73_33, horb_73_34, horb_73_35, horb_73_36, horb_73_37, horb_73_38, horb_73_39, horb_73_40, horb_73_41, horb_73_42, horb_73_43, horb_73_44, horb_73_45, horb_73_46, horb_73_47, horb_73_48, horb_73_49, horb_73_50, horb_73_51, horb_73_52, horb_73_53, horb_73_54, horb_73_55, horb_73_56, horb_73_57]


private def bm_79 : BMap :=
  .n (.n (.n (.n (.n (.n (.z) (.l 70953552400)) (.n (.l 301478724112) (.z))) (.n (.n (.l 276758791937) (.z)) (.n (.l 39229887044) (.z)))) (.n (.n (.n (.l 481040465923) (.l 91279070466)) (.n (.l 328708163720) (.z))) (.n (.n (.l 281421820000) (.z)) (.n (.l 78534747172) (.z))))) (.n (.n (.n (.n (.l 541165879327) (.l 86575718722)) (.n (.l 293167370520) (.z))) (.n (.n (.l 278111764929) (.z)) (.n (.l 4908534052) (.z)))) (.n (.n (.n (.l 412568549377) (.l 5726535722)) (.n (.l 311672579144) (.z))) (.n (.n (.l 283876854832) (.z)) (.n (.l 77620875412) (.z)))))) (.n (.n (.n (.n (.n (.l 2047) (.l 173183141968)) (.n (.l 75300741400) (.z))) (.n (.n (.l 60230402945) (.z)) (.n (.l 156919697444) (.z)))) (.n (.n (.n (.l 8053317635) (.l 45768593418)) (.n (.l 146603787464) (.z))) (.n (.n (.l 104715393056) (.z)) (.n (.l 142340301956) (.z))))) (.n (.n (.n (.n (.l 1069547527) (.l 43034248514)) (.n (.l 210739730568) (.z))) (.n (.n (.l 51945431233) (.z)) (.n (.l 157072509220) (.z)))) (.n (.n (.n (.l 30080503297) (.l 2796202)) (.n (.l 147179250244) (.z))) (.n (.n (.l 72042448432) (.z)) (.n (.l 176232223376) (.z))))))
private def orbs_79 : List (List ℕ) := [[1, 2, 3, 4, 5, 6], [1, 4, 5, 6, 7, 11], [1, 4, 5, 6, 7, 22], [1, 4, 5, 6, 7, 33], [1, 2, 3, 25, 26, 28], [1, 4, 5, 6, 16, 24], [1, 3, 5, 20, 25, 30], [1, 4, 5, 6, 14, 20], [1, 2, 5, 6, 7, 8], [1, 5, 6, 7, 8, 13], [1, 5, 6, 7, 13, 16], [1, 3, 4, 20, 28, 31], [1, 5, 6, 7, 32, 33], [1, 2, 11, 13, 24, 32], [1, 4, 5, 9, 13, 14], [1, 4, 7, 11, 13, 15], [1, 2, 5, 6, 36, 38], [1, 4, 6, 23, 24, 27], [1, 3, 4, 23, 24, 27], [1, 2, 31, 32, 33, 34], [1, 4, 27, 34, 35, 36], [1, 4, 6, 10, 16, 24], [1, 3, 5, 20, 29, 30], [1, 4, 5, 20, 30, 38], [1, 3, 4, 5, 20, 30], [1, 6, 7, 8, 9, 15], [1, 2, 5, 18, 20, 38], [1, 4, 11, 23, 24, 32], [1, 3, 4, 24, 27, 28], [1, 2, 3, 5, 7, 12], [1, 3, 4, 5, 7, 24], [1, 2, 3, 4, 5, 13], [1, 3, 4, 20, 23, 31], [1, 3, 4, 5, 13, 16], [1, 3, 4, 5, 9, 13], [1, 3, 4, 5, 7, 13], [1, 4, 33, 34, 37, 38], [1, 4, 7, 15, 22, 37], [1, 2, 13, 17, 30, 32], [1, 4, 9, 10, 19, 34], [1, 2, 5, 17, 30, 32], [1, 3, 4, 5, 7, 31], [1, 3, 4, 5, 9, 19], [1, 2, 8, 17, 30, 32], [1, 2, 3, 4, 5, 19], [1, 18, 19, 23, 24, 37]]
private def ctx79 : ModContext := ⟨79, 39, bm_79.get 0, orbs_79⟩

set_option maxRecDepth 8000 in
private lemma hbm_79 : checkBMapRange 79 39 bm_79 6 0 = true := rfl


set_option maxRecDepth 6000 in
private def root79_6 : CheckedMod ctx79 4 33 549755813887 [6, 1] :=
  CheckedMod.packed 6 7 6
    0x46c4a6ecd7555cdf763957b246f1baf432271afd855f852246139157a589387caba2f469c39d563361178dd61579245518dea8af2c6f480b0b4a6e347555cdf763957b4058de29c546b93afc2f271afdf556851f7a1345e59386caba2f469c396789845e359160dd55f59eabc6f1a2acafaeb3de02ea44fb0b24ea90f89848dd4a24e1b12499bf12d2289c3e50e8c499a68c26fa2a268c44a270d75190d6894345d50df598914a944b1cd0a245833613e9306922c1ba8c8b316024c22a12e912ea146a2e93f635174967a0c9c2f1a2ba8fbd65550c6b9a30a868aea470549180d65e44618e0f23cfc0d549738dd49752b0fae7246ec4fa4bf4557ce4952389550d85245627d2eaa2b9aa8ae72227d150d88df5d4b12aa1bb2286ec4f9a2c2b2295d49f39554639177fc05149891e954cea48af22af685250dd49186451fec244eaf21aa93cd469122a1a2ea868baa1aeaa8e2918385744e56125d1b148c1baf43148bbfe555e9145dfaea451c255894cf84abab1bf2c6ea55f553491561338938dd4aa2aac68816227ce54d2714249f2752289d551489f95d4aab1a672c699c713e68ab2c49c6ff75189547627ce184ec4a98e3a2458381c22ebe6b46fb7e12293e6acb1c4ea4ff80c4f246a841422e5227896952791abaa91c4bbaf226ea4f236285e35a295e4aacf2470baf1aeb2a9baf25dd59e385d78d3765792b13d29c2ba6f23c1174de35618937657baeb1221109290485527463811344ea250bb12e912cba2ad896465459748db0912c89b4521897396149746be5d89749189bb11c8c2ea3b0c5e45d34913917359745b09a4678b8e127a48544e34bbcea6ba289b0bad534913640c89226ea893c8d602ae1645ca475e38e17629185fad1470baa24c2e8f75548e3515396375286acf124f42d60a9aa89c7126ecab3de276439519154ac4b4a713b21bb2a71a355031c4e9a513b2a71a3d48d239138de4aa8ec26a2d11baa226ac51c28d51626abc72baa2a8a2cf1c2ecab3d6485e45c91311a30b14b1acd35e93445a2006290a24d5389354d7915713a99a6b1291309ad64549d923897515e7425d4295d9225d457a8a94b226a2b4f812b0a19c39795338985d44ecb246c245230bad4d166012d84aa11405d508902401925291d9544e8e05d5e231828a05790846aeb0b986042020817642000bac2e71c4c48bd5568d3681
    rfl rfl

set_option maxRecDepth 6000 in
private def root79_7 : CheckedMod ctx79 4 65 549755813855 [7, 1] :=
  CheckedMod.packed 6 7 6
    0x74f299d3a06dcf2a0cd9df94d27db9e5419e84ad9cefa4eca833e502a4c473a94ccd95d426664cbce7d035277d242697b44f49c65a903ae1b68a4ea0e33e43d034e43e74909bcc832e267b674ed751120d13adbd3b55f6d4345068de51a72b4489c99b6826735690273e81a33ca9a1593a7699d228f24e4d9b708e9db719aa2271bedce9a2733d23e737a09a76ea93b27224999f3b89b34e82637e450f3a74fbee4ccb79f68ce9da6d9ed1ba7c8f253b5e74473f29c8dca73554791376452743a47944919fbadc8d21edbef48735e53d46ce9daae3e53a533e754e79597ce473a7a6dcf3259270c9f39ca7a73a55d99c9536e7cfba71b67be6f016dc64e06cf399a8ca7a4fb8dcf333d23df9da903e4da4840fd3a725133ce47924cf3a7f238da6a34769139cdc4db9daa8267b674ed592581478e9b4a59070e340f6cdb389481c6cea11691d70e43dd812574f6514960719af28d9baf1f24ad9ddd66440f953d2ba71a0a3adc929ddd7a6390f41d6e653a0e9c6da079b923270367b27599b4ce734e734e46e7275a3db9eaadd16ce375b3da3ab8d12304cdb8d1dcf02836d1cca373b56098e38c0a079c6a4c7ce757143db9da3acaebe94d193d2371e65094f4bba83c6fb32bcea08f3df48d071f792b33a81b8ea0733889a281edd959381848ecc724ae99abc342584310c8e13a064966371999bc832723afb88327f4527de76499094fe69
    rfl rfl

set_option maxRecDepth 6000 in
private def root79_13 : CheckedMod ctx79 4 4097 549755813791 [13, 1] :=
  CheckedMod.packed 6 7 6
    0x1a9db997563c24d024b6a9453b6ab95745b9da3d5cda2a9af1428b47abcf8e139d15e38a173c11aae36a786675b5b4cd426eb509cf142cf89b36a76e25accd427042a4cdd82127569e086a31410b6948cd75636d4051293b5054549cd83c31e45c25cf0b262709551c713ad1e8a2e8ced1eaf46254e83cea2a9ae8b47ab545e735d170ce0b1a879c4e9ea39608d571ac79592ace47b4acf0574f84da9e171aadcf0469758e169654faead39c709e6bad0ce7d99a58db7635566a1e84f0c0d751a9e18ead39b6dcf9c87927c701b93c0c56eba95a127616963ebab4e70a879b8b4339f5e6ed3851a8eacd390f41471a9e182a2834a4ce1f9a40f399b7153ea91a26828a9b4a371ab5469c54f88a0d28bc8dc3ce645b8dc54fedb479c6a36d3881fe12d293208ac7e980cf313484f32b4f549a9d13d5b134a4f3208e41a58dd52741a58ff322b1cca1e73c4a4ceac7f464c483663856d068e36dd40fadaca9ed6750563933ab1c4e92313ab1f6442b2319b8b14d1b8b1f5992aaee9ae89e6d2945588e726aa2e9c4e9ee6456380a2e8386aa08aeb52d9992663c8392149064aa81112553ca642354fa844eb8b2a7d5214275e209209c8d02da301cd1373c1516e8b711b68c26a049a15cda8a1457adb51208a4cd228373f51084e66e039946a182ba1e689134d0cd1226549264cc812e8a0d26ea344e379a244e652136d16a286ceba2841143675265978dceaad1471b9e65568b2eb128e4ebad6580dce4e373aab56d454e36a6515ae344db847018db68e1031017c0c7113adaee2994697595a71
    rfl rfl

set_option maxRecDepth 6000 in
private def root79_14 : CheckedMod ctx79 4 8193 549755809695 [14, 1] :=
  CheckedMod.packed 6 7 6
    0x212c2a312695985a8834494d09cb0b4d9425626521d1a8d42de98e4da8a9e81b62d56492560399a7c902a932d64cf98d540f4daaac071822db55034a455066c89a13327355c66a40c9a6c40a354e689f955365569a702a835220a233393260e8d366c0c2a8331a6a1cd73ce98d43a39a0b3467270c3df8ce48d9349f82366bca1c6fa4c9a6cc2db91e7e3999cda70470cccd79854de615351a39d64682323452c8a347579268d46a165109146ce120c48a1cadb122aa35cf56439485aa94cc4a79d1e6e09926194f4c4657ce34a53cdb49894e3d5e8b8995296649356b734acb09279866695291c07b28fc0dc6c1ccf8d355969bf19cd481049b8cf3b30a40f3ed25944ce36144137cf3ba8c266dc69a8d59127cf6e34d439af09ed9aaa366f1cdb91560e094f919558eccc71a12c902931de141934e591e66a12c8a1e99d9b99839a4a93329e92b5f6583a82c6cb068332b0ad9237de6529b49293e83271a123f2b33741294cf923792959ef9f1b090047de48de40f6124423612af1ec9a123e71a0f3f232c7995498669
    rfl rfl

set_option maxRecDepth 6000 in
private def root79_19 : CheckedMod ctx79 4 262145 549755801503 [19, 1] :=
  CheckedMod.packed 6 7 6
    0xf624369b8226249fb6c4e7138c493d68f88c008f84b023ed926d3e7b6bc5dc6a435df68e071b37dc4db92b535e71335d84cf7dc9fb6e13e7a66d3e7b6e309f8caee266d4edc09d90f69b9e2e8246f2ee1e87c491c4848f255740e34cf9cde4d07273cef12739af136e4f4e6929dc4fced391a7a441f69106a3379f8da9ec8f3f1a51060e34d871f7a73bb011c9c938d789a727e73494eca0aba453a51b842c0fb4714f1bacf3e912efc4d25587e732441021470973df727a7a8d3ee30969237dc6929e9f236d4f0f91b6a78c2f148f3e9651e38d77cf3a7aa2f39c8a453a34c48dc4bcfce6929da8dc66c36846bd89b3d4489f3d847db68f5184fb4fc66db08271d6976d84138f44a346f9ed36a30bf10cc412a08fb647b4fbd136bf18ca8f30683edc6f34c77d04cd44227cf4e3ee1b40a0b936bdb50e360e5db6a307136a1e92309b79060e051360eadc899a102ec274f6d490e617cd9cb9cc7a3094846ce23d388e5ea0db0714651088ce8c848d99ef48db1509a82871c481e69a921e7570be9290453b1926d737925179ebe9a51413b19b7d2369b5cde49f897a834918a15b41a34df49b5ea891e4da37a248d910f2899b6a449a5607d39d108934a7a830bced8388f6a061c88ef2307c49030db47c4ff6cf5ce46d03e0617ed20b9a123c71c0e1e87b5246f40bf84236f9c7220e3f030779183cd07cf6db511ce05c78e391b8e271a3bb8c2e7501b00c91c46d38dc8c44bf7ce8976b1
    rfl rfl

set_option maxRecDepth 6000 in
private def root79_20 : CheckedMod ctx79 4 524289 549755539359 [20, 1] :=
  CheckedMod.packed 6 7 6
    0x4c92cd4b26655696932c4cae91b3342bad4e68ab5e73f09b2d42d75527e695959a879ccaa7a512f8e7954a24d9c38445223822a89367326ea48aacd75e9926515f4c79cf24cc92acaed13a633d348cf3a2355299b44e95b3796895669cf3272bcaad126cf39644df395395d59946dd45566ce116399339644de45d8964d9f2aac9bd2a6673cb26cd2c0c004e88a54d5896ad148f44d52132c4f4c922b579238e67de35c24cba66ba4fa6759022e7a46bac4dbc92eb57a6245726e144d379b9a15d1eb813ce78df6de5d9a72c89ac05358980279d09a47ccfad5945759c47b672bcdc4bd457214836b924f368af6c9929c89ab2b6693ef4add94e49147d295d6ec493aba30f761354f79d439e95d5ed53153e1394f84c6032c4a99c8ab1435a32b331cfc3e56e23a44f9c93595375358e65526eb27ac92a69398f58df759966556edb29ac92a6ac4b53a2274f6cdd3d931ca3ed9c713afb679ccf44841010929c4d0178f38e688e67bb09caebcac331dcf96239423a7b2711ea9aecaac308f4c4b9ea9a6eb67cd0abd74dd991995776688eef4a799e11396133d375e96167b672b3450b35f8929958b9ea9ccb2acf752897455c7bc94aeaeb67a54a6657472c50628c143e2279d5ceb10f3247bf11bebb2d64653e6559a69
    rfl rfl

set_option maxRecDepth 6000 in
private def root79_26 : CheckedMod ctx79 4 33554433 549755015071 [26, 1] :=
  CheckedMod.packed 6 7 6
    0x265237e5690cb3f2b48464e5ce63948d65e7e74cca91b4b67d98d09da5aad3109ca47506a7a8a0e1c5320e356041c392641c6aa074e71267488a13f65c9da683ab353c4d08d46a232b46b3447409a282cd73a240d38d1427ac9d3b4e651c9d18baca393c8d35d69e2f23ee411b3939998d15df59c9fb13179ca0985cc5ce251788e9ebf3219914c5da295f8915d46baefb46a2e8b53d7579cd298e4c39727e574e5179f8130402eaed1a2b9ca356439a9db914671cc7e544e6953463a73889b8f953320593395645c72a713ab238e9a337a61d2a26ccd1ac8d76641193a7446e4501ccbf1f39670d375634d944df716751b3981c5109a0931d98a574e993b5463a070c69902e81a8bc5038833d751c38a050dd917520719eec8b9cb23a744ba9e591081d714d120e1ba84112e733d342665a2bbf2c7339a25993783bab3268bf24ccd7e5751423672f2466ba131ad2213475d5e437e49578aa28386fbab20ba2cf89c4167e45e5999e69
    rfl rfl

set_option maxRecDepth 6000 in
private def root79_27 : CheckedMod ctx79 4 67108865 549721460639 [27, 1] :=
  CheckedMod.packed 6 7 6
    0x72a84ecc795266338722673ce1ce8aad4029a339a2932724ecb317b682a6f368ab154e764ce41c9de655f220938dbd3b312bce3624278a9d399aac2e4f597968958720c9b871a71366bccd4a195b7a764d895e932474eda4cd45e9cd67dc385c9dac7326f4ecb914bcd938d93ea3d0a2e37e17277999224db93bccd3649cd09dc73b850bcb4ee54a19cd09dc66c939a6c134a737969109ea0a6191e351278e59127a7b4874d484dc50d36dc4a9b866a8e1a10bca39592b2a4da0f9c8942aca754e484d691f6d348df2be8aa89a271b682cfa729ddb91654d8da529d0c8ae6cd5a4564289a6826fca9366f70c493c6b925394491b855499a742a9a30aa6b9568624d264dc99c8aa912cf2acd6e57928a15738da4f2a6b350856967495c9a889ac9a53a353355358d9d54ac89a129b3a5944e5922855c74ea9cab433ab5c029017ce2a17c911a683f24311c6f46254d6c1
    rfl rfl

set_option maxRecDepth 6000 in
private def root79_32 : CheckedMod ctx79 4 2147483649 549654351775 [32, 1] :=
  CheckedMod.packed 6 7 6
    0x78771054d272741dabce84cec49071a7645334eb4c0c539121ca0e94450a514e6d8ce88d2562727b11cf1c312ae75cd8958f4684eba471b12bce8d299e9dcc94253a724c8fa53490d9152673c6a8a58ec671271ce6fcef38d298ce99f9dcaf9d39be93870cee3ac0d005f78a49a37a7ab98c3b499a724293a6d6908cd34276a379df242f34ecebeb55469b86d814939ce349c376771cf1ba722139b1bcef7109d76725334e44a6364863a15540e37c2beab4760555f40d339a6d054d2255370ce7d349cafa072a86a4ac2e5202aa690015f6953402c881a6fc932a6d5cc70c492a6b9938ce56269dc72531a7194893c9cd1b9e47954a285dca9ce9c90c6eb95a4a634de68d9810a469c5324f1b6675a71c672a939e199f88dc9be71cf0c8fcd19dd34278e1915d3c2492719a12469c339be64127e3915d0bf1213cc6e3a254d6c1
    rfl rfl

set_option maxRecDepth 6000 in
private def root79_33 : CheckedMod ctx79 4 4294967297 547506868127 [33, 1] :=
  CheckedMod.packed 6 7 6
    0x1f9a92071cb3a074764033a891ad3c261076d484d94a16dab19ced9c92b1b3d052336e756366a89426824ac70d5cad04e714ecb5a0255b9ce37a0427ad126d488e56d55227a3edaca2b03cce3a58a78de66b884f0331b9523b09d44e16ce35529d821db34906d4721563e82901c2ab2d682365a4dac6dae71caaa509d5b85236d738e555284eb2a0e19adc272b6e2b0d302ac81a648559b235bac81a6d9aab9a6c61690ab1c41050c282156349c48d3a1a6cd0c3981cb2892c4ba4a9a0e2eb2b6032af3c3046e728a56cd99e0683cc99adcede0adc04d9a491adc305203bd2ae6ca4844bd5218909d782a9124f4725789c8557a3ac8735684db3525a2859eaacd9b8a9ada55638d356165c4f2a9470b3675948d2960a3846cee352734e78d39a4db26b89564e395b599b12ed9caa2f3b76259c356259766c6a2a73c6a2c93ca69c4a9adc6d79d5359a79
    rfl rfl

set_option maxRecDepth 6000 in
private def root79_39 : CheckedMod ctx79 4 274877906945 543211900831 [39, 1] :=
  CheckedMod.packed 6 7 6
    0x4f33468c1138d4e7f54f9d78267736ba2eb78f8cec9ae1e89cf1a2db3ca099b64fb04cfaf3b27e8db4579d93ecec9e938d768f92bb1c2e4ece7a07656a35e764ff2c8d1ccd38df92199a944dae6a2994afaa8a36fc08ca9b5e56ca645c382695b72ab2230cadb9939b23446bf31b724cd23572d3852ccd388d69c95166470b533b1b95e85199d71a67cf2cca08d3967551d3cb32226c7091b146723f0450c67f026ab0926a9a70229be6aa7f9274d59a18d194fec1
    rfl rfl

set_option maxRecDepth 6000 in
private def root79 : CheckedMod ctx79 5 1 549755813887 [1] :=
  CheckedMod.branch 0 [12] rfl rfl
    (CheckedKids.cons (a := 6) rfl root79_6
      (CheckedKids.cons (a := 7) rfl root79_7
      (CheckedKids.cons (a := 13) rfl root79_13
      (CheckedKids.cons (a := 14) rfl root79_14
      (CheckedKids.cons (a := 19) rfl root79_19
      (CheckedKids.cons (a := 20) rfl root79_20
      (CheckedKids.cons (a := 26) rfl root79_26
      (CheckedKids.cons (a := 27) rfl root79_27
      (CheckedKids.cons (a := 32) rfl root79_32
      (CheckedKids.cons (a := 33) rfl root79_33
      (CheckedKids.cons (a := 39) rfl root79_39
      (CheckedKids.nil rfl))))))))))))

private lemma lift_79 {a b c d e f : ℕ} (S : List ℕ)
    (h : checkLiftRows (buildSRows 79 34 4 a b c d e f S) = true) :
    OrbitGood 79 [a,b,c,d,e,f] :=
  orbitGood_of_checkLiftRows (by norm_num) (by omega) rfl rfl S h

private lemma horb_79_0 : OrbitGood 79 [1, 2, 3, 4, 5, 6] :=
  lift_79 [85, 242, 262, 94, 207, 143, 103, 204, 162, 268, 116, 106, 257, 173, 219, 163, 240, 263, 227, 57, 99, 4, 83, 267] rfl

private lemma horb_79_1 : OrbitGood 79 [1, 4, 5, 6, 7, 11] :=
  lift_79 [103, 131, 159, 254, 219, 271, 185, 236, 215, 257, 247, 141, 234, 194, 195, 173, 145, 162, 8, 143, 225, 178, 82, 170, 80, 85] rfl

private lemma horb_79_2 : OrbitGood 79 [1, 4, 5, 6, 7, 22] :=
  lift_79 [103, 138, 159, 261, 104, 250, 116, 136, 94, 120, 191, 212, 204, 255, 89, 134, 185, 271, 226, 109, 276, 143, 15] rfl

private lemma horb_79_3 : OrbitGood 79 [1, 4, 5, 6, 7, 33] :=
  lift_79 [110, 166, 138, 268, 226, 264, 215, 181, 250, 254, 128, 157, 104, 173, 206, 87, 243, 115, 136, 178, 249, 1, 82] rfl

private lemma horb_79_4 : OrbitGood 79 [1, 2, 3, 25, 26, 28] :=
  lift_79 [85, 198, 270, 82, 256, 268, 194, 208, 88, 269, 96, 122, 118, 191, 94, 184, 201, 95, 131, 241, 80, 239, 5] rfl

private lemma horb_79_5 : OrbitGood 79 [1, 4, 5, 6, 16, 24] :=
  lift_79 [110, 166, 138, 90, 226, 82, 124, 261, 173, 169, 89, 99, 253, 271, 103, 248, 102, 146, 247, 116, 257, 4] rfl

private lemma horb_79_6 : OrbitGood 79 [1, 3, 5, 20, 25, 30] :=
  lift_79 [97, 176, 164, 90, 162, 155, 234, 136, 226, 130, 143, 218, 183, 141, 169, 152, 129, 185, 209, 219, 144] rfl

private lemma horb_79_7 : OrbitGood 79 [1, 4, 5, 6, 14, 20] :=
  lift_79 [103, 166, 240, 138, 261, 155, 212, 234, 264, 97, 178, 141, 236, 180, 243, 146, 246, 176, 99, 215, 74, 139] rfl

private lemma horb_79_8 : OrbitGood 79 [1, 2, 5, 6, 7, 8] :=
  lift_79 [82, 124, 270, 170, 205, 101, 247, 249, 207, 192, 262, 261, 227, 103, 80, 171, 85, 145, 155, 122, 137, 5, 89] rfl

private lemma horb_79_9 : OrbitGood 79 [1, 5, 6, 7, 8, 13] :=
  lift_79 [82, 136, 187, 219, 229, 208, 191, 202, 276, 116, 262, 132, 176, 127, 233, 122, 159, 97, 146, 150, 83, 1, 10, 80, 128] rfl

private lemma horb_79_10 : OrbitGood 79 [1, 5, 6, 7, 13, 16] :=
  lift_79 [82, 212, 268, 229, 137, 222, 92, 171, 110, 145, 155, 96, 176, 197, 157, 255, 127, 97, 219, 152, 109, 83] rfl

private lemma horb_79_11 : OrbitGood 79 [1, 3, 4, 20, 28, 31] :=
  lift_79 [125, 183, 113, 257, 177, 249, 264, 190, 229, 106, 138, 166, 129, 236, 232, 254, 187, 146, 41, 104, 127] rfl

private lemma horb_79_12 : OrbitGood 79 [1, 5, 6, 7, 32, 33] :=
  lift_79 [82, 122, 124, 229, 176, 191, 204, 212, 219, 240, 261, 135, 195, 236, 97, 205, 255, 89, 108, 142, 93, 4] rfl

private lemma horb_79_13 : OrbitGood 79 [1, 2, 11, 13, 24, 32] :=
  lift_79 [89, 152, 198, 275, 177, 261, 159, 236, 276, 104, 87, 271, 242, 103, 187, 148, 180, 109, 225, 81, 110, 169, 3] rfl

private lemma horb_79_14 : OrbitGood 79 [1, 4, 5, 9, 13, 14] :=
  lift_79 [103, 261, 226, 141, 117, 204, 129, 240, 177, 174, 106, 169, 268, 137, 94, 255, 132, 180, 123, 124, 13, 83, 80, 92] rfl

private lemma horb_79_15 : OrbitGood 79 [1, 4, 7, 11, 13, 15] :=
  lift_79 [103, 131, 159, 254, 118, 268, 187, 117, 120, 148, 256, 270, 208, 220, 85, 173, 241, 132, 137, 204, 83, 92] rfl

private lemma horb_79_16 : OrbitGood 79 [1, 2, 5, 6, 36, 38] :=
  lift_79 [82, 219, 261, 124, 80, 159, 211, 128, 198, 241, 240, 276, 271, 199, 166, 102, 87, 169, 163, 131, 81, 106] rfl

private lemma horb_79_17 : OrbitGood 79 [1, 4, 6, 23, 24, 27] :=
  lift_79 [80, 125, 117, 190, 159, 111, 166, 270, 87, 150, 120, 177, 83, 250, 106, 92, 131, 275, 138, 170, 211, 81] rfl

private lemma horb_79_18 : OrbitGood 79 [1, 3, 4, 23, 24, 27] :=
  lift_79 [125, 194, 115, 171, 236, 106, 141, 159, 132, 101, 164, 227, 170, 157, 94, 148, 145, 86, 275, 108, 88, 13] rfl

private lemma horb_79_19 : OrbitGood 79 [1, 2, 31, 32, 33, 34] :=
  lift_79 [89, 131, 255, 85, 122, 212, 194, 268, 257, 81, 270, 150, 173, 264, 201, 99, 240, 138, 250, 92, 95] rfl

private lemma horb_79_20 : OrbitGood 79 [1, 4, 27, 34, 35, 36] :=
  lift_79 [80, 153, 185, 250, 127, 178, 257, 212, 118, 225, 139, 195, 204, 111, 132, 246, 216, 109, 83, 131, 88] rfl

private lemma horb_79_21 : OrbitGood 79 [1, 4, 6, 10, 16, 24] :=
  lift_79 [80, 206, 197, 257, 163, 116, 111, 173, 138, 152, 130, 236, 136, 146, 101, 213, 89, 174, 264, 211, 95, 104, 94] rfl

private lemma horb_79_22 : OrbitGood 79 [1, 3, 5, 20, 29, 30] :=
  lift_79 [97, 263, 136, 220, 183, 141, 143, 167, 211, 184, 155, 207, 215, 132, 208, 127, 176, 202, 104, 256, 33, 82] rfl

private lemma horb_79_23 : OrbitGood 79 [1, 4, 5, 20, 30, 38] :=
  lift_79 [103, 166, 268, 177, 261, 110, 167, 174, 117, 187, 184, 124, 194, 253, 138, 145, 183, 195, 132, 90] rfl

private lemma horb_79_24 : OrbitGood 79 [1, 3, 4, 5, 20, 30] :=
  lift_79 [159, 222, 257, 208, 82, 173, 243, 124, 194, 129, 254, 143, 163, 215, 152, 167, 95, 136, 195, 85, 81] rfl

private lemma horb_79_25 : OrbitGood 79 [1, 6, 7, 8, 9, 15] :=
  lift_79 [145, 83, 269, 255, 264, 155, 249, 125, 120, 143, 208, 191, 218, 80, 209, 192, 100, 242, 121, 96, 22, 85, 170] rfl

private lemma horb_79_26 : OrbitGood 79 [1, 2, 5, 18, 20, 38] :=
  lift_79 [82, 232, 263, 275, 241, 211, 179, 106, 143, 90, 108, 88, 85, 83, 254, 124, 215, 276, 242, 138, 213, 156] rfl

private lemma horb_79_27 : OrbitGood 79 [1, 4, 11, 23, 24, 32] :=
  lift_79 [80, 275, 146, 247, 163, 190, 115, 272, 199, 191, 148, 166, 125, 243, 131, 132, 201, 208, 233, 195, 4] rfl

private lemma horb_79_28 : OrbitGood 79 [1, 3, 4, 24, 27, 28] :=
  lift_79 [125, 159, 242, 257, 206, 83, 181, 153, 85, 162, 134, 96, 173, 220, 269, 271, 88, 171, 94, 87, 163, 118, 150] rfl

private lemma horb_79_29 : OrbitGood 79 [1, 2, 3, 5, 7, 12] :=
  lift_79 [99, 270, 275, 173, 163, 96, 262, 162, 212, 94, 211, 143, 83, 176, 113, 248, 171, 153, 80, 117, 82, 129, 197] rfl

private lemma horb_79_30 : OrbitGood 79 [1, 3, 4, 5, 7, 24] :=
  lift_79 [159, 215, 250, 143, 192, 194, 124, 122, 254, 177, 89, 257, 222, 101, 90, 106, 153, 118, 92, 204, 111, 116, 94] rfl

private lemma horb_79_31 : OrbitGood 79 [1, 2, 3, 4, 5, 13] :=
  lift_79 [85, 268, 219, 103, 249, 187, 177, 88, 80, 270, 208, 127, 200, 124, 191, 272, 269, 96, 108, 275, 145, 113, 20] rfl

private lemma horb_79_32 : OrbitGood 79 [1, 3, 4, 20, 23, 31] :=
  lift_79 [125, 83, 264, 159, 184, 191, 257, 215, 94, 81, 106, 192, 173, 220, 138, 229, 205, 101, 118, 87, 108, 86] rfl

private lemma horb_79_33 : OrbitGood 79 [1, 3, 4, 5, 13, 16] :=
  lift_79 [125, 159, 162, 134, 85, 104, 171, 225, 87, 275, 157, 229, 183, 261, 92, 97, 155, 103, 139, 249, 106, 89] rfl

private lemma horb_79_34 : OrbitGood 79 [1, 3, 4, 5, 9, 13] :=
  lift_79 [125, 159, 162, 271, 256, 97, 143, 124, 239, 170, 160, 113, 149, 115, 83, 102, 183, 146, 103, 191, 39, 87, 93] rfl

private lemma horb_79_35 : OrbitGood 79 [1, 3, 4, 5, 7, 13] :=
  lift_79 [125, 115, 194, 249, 192, 164, 127, 170, 109, 243, 124, 130, 113, 166, 268, 90, 136, 222, 92, 180, 107, 3, 82] rfl

private lemma horb_79_36 : OrbitGood 79 [1, 4, 33, 34, 37, 38] :=
  lift_79 [87, 153, 80, 83, 176, 155, 148, 85, 211, 263, 256, 111, 118, 137, 234, 185, 113, 132, 108, 146, 127, 96] rfl

private lemma horb_79_37 : OrbitGood 79 [1, 4, 7, 15, 22, 37] :=
  lift_79 [103, 261, 177, 240, 219, 275, 243, 170, 194, 268, 263, 82, 205, 89, 86, 250, 226, 124, 120, 187] rfl

private lemma horb_79_38 : OrbitGood 79 [1, 2, 13, 17, 30, 32] :=
  lift_79 [82, 198, 124, 275, 138, 201, 226, 194, 254, 271, 152, 205, 86, 264, 268, 110, 115, 131, 34, 191] rfl

private lemma horb_79_39 : OrbitGood 79 [1, 4, 9, 10, 19, 34] :=
  lift_79 [120, 141, 162, 159, 211, 183, 145, 160, 127, 268, 176, 234, 103, 108, 246, 155, 148, 113, 192, 97, 99] rfl

private lemma horb_79_40 : OrbitGood 79 [1, 2, 5, 17, 30, 32] :=
  lift_79 [82, 124, 254, 166, 87, 106, 256, 261, 109, 267, 242, 96, 143, 127, 275, 225, 80, 212, 208, 108, 243, 191] rfl

private lemma horb_79_41 : OrbitGood 79 [1, 3, 4, 5, 7, 31] :=
  lift_79 [125, 173, 215, 157, 134, 191, 103, 87, 255, 163, 146, 122, 109, 242, 185, 187, 138, 106, 141, 209, 108, 111, 93, 94] rfl

private lemma horb_79_42 : OrbitGood 79 [1, 3, 4, 5, 9, 19] :=
  lift_79 [125, 83, 148, 183, 85, 150, 160, 173, 103, 232, 97, 99, 211, 179, 129, 254, 82, 87, 185, 32, 88] rfl

private lemma horb_79_43 : OrbitGood 79 [1, 2, 8, 17, 30, 32] :=
  lift_79 [82, 240, 163, 138, 254, 94, 204, 261, 116, 270, 122, 108, 199, 150, 256, 214, 180, 247, 129, 151, 183] rfl

private lemma horb_79_44 : OrbitGood 79 [1, 2, 3, 4, 5, 19] :=
  lift_79 [92, 89, 173, 262, 211, 155, 226, 242, 268, 222, 170, 87, 143, 106, 194, 169, 270, 220, 184, 264, 5, 193, 83] rfl

private lemma horb_79_45 : OrbitGood 79 [1, 18, 19, 23, 24, 37] :=
  lift_79 [89, 262, 83, 124, 255, 241, 199, 201, 169, 185, 215, 127, 176, 101, 103, 90, 138, 145, 250, 94, 209, 81, 80] rfl

set_option maxRecDepth 16000 in
private lemma sieve_79 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 79 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 79 ≤ s * x i % (7 * 79) ∧ s * x i % (7 * 79) ≤ 6 * 79 := by
  refine prime_sieve_of_certs (p := 79) (m := 39) (depth := 6)
    (by norm_num) (by omega) rfl (by change 39 < 64; omega)
    bm_79 orbs_79 root79.cert hbm_79 root79.proper root79.checked ?_
  intro oi hoi
  have hbound : oi < 46 := by simpa [orbs_79] using hoi
  interval_cases oi
  exacts [horb_79_0, horb_79_1, horb_79_2, horb_79_3, horb_79_4, horb_79_5, horb_79_6, horb_79_7, horb_79_8, horb_79_9, horb_79_10, horb_79_11, horb_79_12, horb_79_13, horb_79_14, horb_79_15, horb_79_16, horb_79_17, horb_79_18, horb_79_19, horb_79_20, horb_79_21, horb_79_22, horb_79_23, horb_79_24, horb_79_25, horb_79_26, horb_79_27, horb_79_28, horb_79_29, horb_79_30, horb_79_31, horb_79_32, horb_79_33, horb_79_34, horb_79_35, horb_79_36, horb_79_37, horb_79_38, horb_79_39, horb_79_40, horb_79_41, horb_79_42, horb_79_43, horb_79_44, horb_79_45]


private def bm_83 : BMap :=
  .n (.n (.n (.n (.n (.n (.z) (.l 318940254352)) (.n (.l 1203699238416) (.z))) (.n (.n (.l 1103273395969) (.l 22906142762)) (.n (.l 155836293700) (.z)))) (.n (.n (.n (.l 1924153606147) (.l 346287022402)) (.n (.l 1172812404872) (.z))) (.n (.n (.l 1125484343392) (.z)) (.n (.l 4908534052) (.z))))) (.n (.n (.n (.n (.l 2164663517215) (.l 285953034832)) (.n (.l 1170517401880) (.z))) (.n (.n (.l 1112455348609) (.z)) (.n (.l 157037138468) (.z)))) (.n (.n (.n (.l 1649770788865) (.l 90238375170)) (.n (.l 1246115415176) (.z))) (.n (.n (.l 1151869323296) (.z)) (.n (.l 313685976196) (.z)))))) (.n (.n (.n (.n (.n (.l 2047) (.l 709358010896)) (.n (.l 283762254352) (.z))) (.n (.n (.l 240719889281) (.l 2796202)) (.n (.l 554659549764) (.z)))) (.n (.n (.n (.l 33286242307) (.l 172134925634)) (.n (.l 861284108424) (.z))) (.n (.n (.l 414515468384) (.z)) (.n (.l 627372007460) (.z))))) (.n (.n (.n (.n (.l 2139095047) (.l 692605691984)) (.n (.l 293704241416) (.z))) (.n (.n (.l 207775383745) (.z)) (.n (.l 628289980708) (.z)))) (.n (.n (.n (.l 128878386177) (.l 45635424266)) (.n (.l 586550486088) (.z))) (.n (.n (.l 416815350832) (.z)) (.n (.l 569158960276) (.z))))))
private def orbs_83 : List (List ℕ) := [[1, 2, 3, 4, 5, 6], [1, 2, 3, 26, 28, 29], [1, 4, 5, 6, 7, 11], [1, 4, 5, 6, 7, 22], [1, 4, 5, 6, 7, 33], [1, 5, 6, 7, 8, 13], [1, 5, 6, 11, 16, 17], [1, 3, 14, 15, 29, 39], [1, 2, 17, 19, 21, 40], [1, 3, 4, 5, 7, 24], [1, 3, 4, 5, 7, 35]]
private def ctx83 : ModContext := ⟨83, 41, bm_83.get 0, orbs_83⟩

set_option maxRecDepth 8000 in
private lemma hbm_83 : checkBMapRange 83 41 bm_83 6 0 = true := rfl


set_option maxRecDepth 6000 in
private def root83_6 : CheckedMod ctx83 4 33 2199023255551 [6, 1] :=
  CheckedMod.packed 6 7 4
    0xf4f2af047d89e5823c8cc7142c328cf3785f44e28647e5611e9bef4b3c2bccc41e581853b2b9a29bebc15589837a389959163a73bf2c50c1a17d635534677e183c72af3c2c41528d14a4491c5092694312d66864351384e2854918aa44b1cca4312c9bfd34a2856991cfb1322e659152590a4c9aab4cf4323fd59215d6991caa909a50ad323629147d76655a647c2cb06a3052a8cb08d7de9626124732a49131257a145128657d7911f3c2a4afc51a93e4aa909cf0a8fa3649d851f86249947aaca5146b23957a54a68dfcf4b142922fe4a295e5a4849a229559a286c4933323167e645ccbb0ca5228669d7611ca4cb1a89c270450b5204a15a64725143030caeb4c8f9585d94a4b0306f46ca92c0c78d47d39585f3c9b32a51af9f51837a392262aa9a9024afc0cc555520371cd220aa6913ca2503f645d262281fb3b091a8c42933628e7513459cc251473a89e860286028e181246c722271424c450a48d81888e1620651aaa6a31043124ca3d495359e9d2d2a8f1ca9c670292a6b3d1f5254d69de4b2aa2e72cd22aa26bf9e54cd4956553b24701bd34b24703fe39df49a6a4e985994d48f4aa1cd2aac295955339666575954fcd22c7109d630191529665d656c8bbcaa48bac722eb1b0b2ae591739585cd40cd3a66ccd2b13ae9f92560e4658340260480ccf109c0032cd21b333d2b167516958553a81
    rfl rfl

set_option maxRecDepth 6000 in
private def root83_7 : CheckedMod ctx83 4 65 2199023255519 [7, 1] :=
  CheckedMod.packed 6 7 4
    0x1a75c4fc0db4e469d714d0c0744149f3c29f45aa1d4d572a2a3eeb9114a885375cd32279d29510a75a6df4543dd4e973a4aad4c116a4926d55a9a92ab52e44a73dd725014113cde41b80f75cea414b8d069d3a5a4a876bcd207a207a4745293a1b82950f7750fc0d36a1fa669d35156a876a303491f43b504d237e96e04aa68386fcd052e5a5f48e07d333e049c305339f266de712779355ba5cf0b67a5052e5a124d4a61f3b6a532849352987ba9d094902db4e9a10b6d407bbd681ba673dda8be7b74c9e64dc47a76d44d173bc9a86521a4cf355f513a6cedaaa26e539f79a3d2644f36de41a72a13be9a2a1edd2e79d150d64265119cfed2279ab0ad42339fea74d0a86834aa87d42774e67e842769defaa79a8f3a6d3ea1eed5543cd09954549cfedcee9ed279c381e59c6ed0f40fd32841a34a871a6ec0f38d37128693a20a4e6816450a29ed2d42ae52dd44f48d09e03d2b0c08bb4207e4d17e76903f26b34fa489fa91ba9a070d0ea07d85344dda208524d1eea741cceb473d0f2c9bad77e08529da42874fe71
    rfl rfl

set_option maxRecDepth 6000 in
private def root83_13 : CheckedMod ctx83 4 4097 2199023255455 [13, 1] :=
  CheckedMod.packed 6 7 4
    0x3d4c8e31238a579d83440336a950dc4ab9515688e2957ceb0bb8e48e949c91c523ac440d0acd9bf42d139693dda16898d22cdc51d2e54127238a2b2c46b2ae21156d648f757732b22d2babb9914a98e542275773b09506fc74d12d6d054de41b455a5def2511b67b0bc7445d54226173ddd2c543ae4598a5290b0e19f2374b95641c350cfaa79b67acab95e42938503cd858fa63b236b30ad2e63e48cdb3d87e48dce9474b8d05a936d63d2a6c2b3b4250c320dac72a113742c7f4a889ba64adc50c87bb97a564a83ddb2b9126e928db3e972a2bd2683d1b74d61170e56c958db95ca82ad9caab71395562933d05635d88baf2c6dc54b9634286d88b3ee9c4b3d0c8e9fdc1ad23a6fa14491c4ef3d58cd679b8a33dde7ac850ab7167908e46e8556622f4b64bad4b68559570e455746959cead0dd2e4456a4d59635d6a5bf42a492b4474d85091e8e56f5082ce474b75e4254ea343e7c41f3d1065a140d87968645d0eb3091c342c70baf50c2cbf50f0b089c13788c1a8849d921628491ec2e542d29bb22cc2f5f95742874fa71
    rfl rfl

set_option maxRecDepth 6000 in
private def root83_14 : CheckedMod ctx83 4 8193 2199023251359 [14, 1] :=
  CheckedMod.packed 6 7 4
    0x2599039971ad44ad1a0fb66a36d36850a1f64a8399512551a684c74acb6d639694dc0a10ac72c2a39db59a69bf3b7147d588d35597ce9e2e82732ac9ca67d3826567674bba1b27e681ba1c579d136a34d680f7149b329b867c129ad0b8d63a534166cd395b6b38f50a882538195254ec0b2072210a8742c79d042a79a181995b52d0dc4a350e6d9954939e4fcec9b739eab35ba2195c55acdcec9b94367142736a58a53956da52a6b3467ad11bf12ce355358f34e064d03ce826665f326c9c0b38714f04ccd81a713415674f2b504cab35669b89489a0e1e734a67d36cf9e3f12cd3679da04166d1f5a899b81af39c7b6a40d5855a0f3a067367126ac4d9d5055c6d3894d42b34304ade5199a03db3ac0c94ab32681eb40cd95f59a44164e06acb3b473c2d1cafc2d21f3d0d335068a79a14d0f9d04dab02d0a092c344efa0cf5a73cd3a1f9a09cfe9cb0cd04e7e99a819669
    rfl rfl

set_option maxRecDepth 6000 in
private def root83_20 : CheckedMod ctx83 4 524289 2199023243167 [20, 1] :=
  CheckedMod.packed 6 7 4
    0x288a76939128493d3c4a58266a25220f4c939035903e77a681ac726a34d66e851a87ad246da9165a868e48dc6e849aeb1e91d07a6935566e87d44d2d126a34ce61438e65a852c5169ced9638986ce34206166ce4fc0e2671c0a1d07286b26a341b58e0a1e399b5a87ab879c68367d09d78f5136fb091a13b0939566249db493cfc131a504cc3d567d333df6e67924fb081e739efa0b30f74a73ce09e658f493ee48f26e25a48e7712d02ce19c7ace275194cd11f04cd256298a498e40f713efac79c0d14e71f0356681233a29963d24fb4e249b8e76288238b314411f72437d448ce5926da939a0fa91cf4020b6392239b58df6d68d2ad9c54124609c5189206cef44edbeb491a8c25e26e47d07a8c830b1c483edc8d2dcf9d47a4696cfa883d3c6d66283ce68a86d090fedbd14cc2ca68e469ba163eb9240946a4f9659ce286938d293d4da48e239b4e3692f23099b6749130a27dc69238dc81b6a84bcf4371a7034a309741b3e47237b4501d236fb19b68a47a06dab04c79cdc8c66a460dc69b8a3918f12071c081f224c79d2475f98e7a3918ab9
    rfl rfl

set_option maxRecDepth 6000 in
private def root83_21 : CheckedMod ctx83 4 1048577 2199022718879 [21, 1] :=
  CheckedMod.packed 6 7 4
    0x25332dad4c78e99637665d68ed2ea4d472559a8db6ca46732a9be8a4e665b389e76655947a27526abb4bcca2bf8a66ce799472731d4b6f24cae8f39344d63a9791a738ea49978ea63a99e8ac7531e6d665395179da63e91f49b6cd2d59526518f9cb9a4fbc737613d1354ea4d23cea51ad32f1cdd28d95258e649a5a9a79cfab4c94fa4dd49a5a9b13291ccb449b2947d365a4a38f9ecc6914d2b27351f55da636611021d291048a63ce00cd2d2671f4b89539ba61cbb273332bb4d9a238db3a65d9a7aadcb0bb4d49327999924ebe8ca6b42ea2ca52f6963dd466673a9a470bad22ca69775164cf591657afccc9bb34a8b3574e64a5459a69
    rfl rfl

set_option maxRecDepth 6000 in
private def root83_27 : CheckedMod ctx83 4 67108865 2199021670303 [27, 1] :=
  CheckedMod.packed 6 7 4
    0x9908cce41d6a3ab2ec253b51d9e96d752529a26ad33a2bd41b4d5a529f1c83a6f488b9175116a3083c7531e5a1766a54471cf3b4c7164136ce45e7698fa50b74b1001cf2526748a528d620a9cb9c8f2eda96139ea5b5d891447c7493b49ce6418355a4d89e3a7c91bb3b12649a5a4a63c740d253b123b4c7e641891489b14988385560ce817629aacd048c3b4e6d49a05d8921769f0a5330bacee7a14d05d8932d2313411e45835d891aec1209cd3a2bb1e0756457918a69
    rfl rfl

set_option maxRecDepth 6000 in
private def root83_28 : CheckedMod ctx83 4 134217729 2198954561439 [28, 1] :=
  CheckedMod.packed 6 7 4
    0x14ad2bb3b4be99f599a678f2cd46907666656a3ca4ed46e976445789cd0334bf3e75064e67e4651b42ea22d04d6a5d951cb474a0e4a6324dda6352a0e4aec714465a1641c7698fae89492a33d3681c837e929e9271f667a6c4e3f24aca3840b8fb27138bbeca88fa255116e20cc54c419a5472212b30e5a237209a266cf1caeb91a5a2a63959a852e9d149a481c4296750848702f2508394fa2450d792051cb1292b2d7910459934083e89c8fa0cd4d7a24425674132e8b320a274df95dd3509a0ba326691959669
    rfl rfl

set_option maxRecDepth 6000 in
private def root83_34 : CheckedMod ctx83 4 8589934593 2198820343711 [34, 1] :=
  CheckedMod.packed 6 7 4
    0x3949474a4df6106919423351a8da074cccad47975189526a3b339f41534cea645d54bbe826bb8aa98cb3e83c6720e48fbccf40e90d7a26552b432f24c4d4a852613a542934e56293aa0f4aa314c79e413525669c5392720c14cca0f30a47dc3a98d9d2b06bc8c349e611c7d2bc90a9a179c5e4614a8334a959418a624c12693271ccca4c54d23ce390e5523dced1eacacc91d2931e57176299230ca07d0ae5d82a1c526657639c9aa67a744ae2aa785c60d03dc918b4a0a38bc8c548f99a664632eca4f3121619320e9b4c1a4d3323153a2435e47a54a83faf2432a541f907a5657918a69
    rfl rfl

set_option maxRecDepth 6000 in
private def root83_35 : CheckedMod ctx83 4 17179869185 2190230409119 [35, 1] :=
  CheckedMod.packed 6 7 4
    0x4aa474b71952549da63c838ecb1c5907297678ece8b695899a5279dc84889af2253a35c9e07696d1b2d31bceca63295445b8b1eed2da354959a5c9dbca394a2dc8927a566247ce72a88b7a76d16e4f0329471680f4a78e2aece72b8ed33d5567228d267214c91c52b34f6e0a5c87aac9a0aa8cc9137d05dd3e0a59cbb92294c11372b3d04a5391682546a0b3c949033a43d0744f240e61e7449e4179519cfeba4f1a52226b20bc88d48f9e591e772094a68af22d04e7f751959669
    rfl rfl

set_option maxRecDepth 6000 in
private def root83_41 : CheckedMod ctx83 4 1099511627777 2173050539935 [41, 1] :=
  CheckedMod.packed 6 7 4
    0x13c0e4544a676e0663e9b74a31da5165b4e452a31f9a93598f2b0b4e528e7694596dca69a739edb56836974f9e06da67d30c8ba31f92985e6cdd1c9038d48657de71b6b51036d39e57dd72507b8ea72b7a03dfa2779dcdce9d0fca6bce3bc28af094d2c7443559a035e6811a2d32ceba4a9a2722e6ba639e03e4929a6bccaa72d06f3e1a0d6c1
    rfl rfl

set_option maxRecDepth 6000 in
private def root83 : CheckedMod ctx83 5 1 2199023255551 [1] :=
  CheckedMod.branch 0 [12] rfl rfl
    (CheckedKids.cons (a := 6) rfl root83_6
      (CheckedKids.cons (a := 7) rfl root83_7
      (CheckedKids.cons (a := 13) rfl root83_13
      (CheckedKids.cons (a := 14) rfl root83_14
      (CheckedKids.cons (a := 20) rfl root83_20
      (CheckedKids.cons (a := 21) rfl root83_21
      (CheckedKids.cons (a := 27) rfl root83_27
      (CheckedKids.cons (a := 28) rfl root83_28
      (CheckedKids.cons (a := 34) rfl root83_34
      (CheckedKids.cons (a := 35) rfl root83_35
      (CheckedKids.cons (a := 41) rfl root83_41
      (CheckedKids.nil rfl))))))))))))

private lemma lift_83 {a b c d e f : ℕ} (S : List ℕ)
    (h : checkLiftRows (buildSRows 83 12 6 a b c d e f S) = true) :
    OrbitGood 83 [a,b,c,d,e,f] :=
  orbitGood_of_checkLiftRows (by norm_num) (by omega) rfl rfl S h

private lemma horb_83_0 : OrbitGood 83 [1, 2, 3, 4, 5, 6] :=
  lift_83 [87, 250, 275, 100, 85, 213, 116, 142, 157, 265, 183, 188, 233, 237, 267, 156, 278, 286, 43, 194, 200, 148, 22, 88, 86] rfl

private lemma horb_83_1 : OrbitGood 83 [1, 2, 3, 26, 28, 29] :=
  lift_83 [87, 167, 285, 278, 279, 202, 191, 250, 204, 115, 92, 117, 103, 201, 99, 197, 237, 265, 101, 162, 232, 213] rfl

private lemma horb_83_2 : OrbitGood 83 [1, 4, 5, 6, 7, 11] :=
  lift_83 [106, 148, 240, 143, 116, 199, 267, 258, 193, 151, 124, 134, 92, 164, 202, 211, 100, 219, 87, 86, 108, 10, 178, 52] rfl

private lemma horb_83_3 : OrbitGood 83 [1, 4, 5, 6, 7, 22] :=
  lift_83 [106, 148, 169, 127, 190, 265, 225, 274, 253, 223, 86, 109, 153, 279, 185, 124, 233, 264, 277, 136, 144, 95, 19, 178] rfl

private lemma horb_83_4 : OrbitGood 83 [1, 4, 5, 6, 7, 33] :=
  lift_83 [106, 134, 176, 116, 151, 205, 149, 274, 251, 282, 183, 220, 178, 100, 239, 95, 261, 122, 174, 228, 3, 247] rfl

private lemma horb_83_5 : OrbitGood 83 [1, 5, 6, 7, 8, 13] :=
  lift_83 [85, 234, 149, 178, 213, 102, 164, 107, 151, 101, 275, 86, 129, 285, 209, 130, 270, 230, 207, 248, 135, 97, 88] rfl

private lemma horb_83_6 : OrbitGood 83 [1, 5, 6, 11, 16, 17] :=
  lift_83 [85, 149, 244, 246, 206, 113, 157, 241, 87, 258, 289, 176, 130, 136, 253, 102, 158, 209, 199, 101, 114, 121, 94, 198, 220] rfl

private lemma horb_83_7 : OrbitGood 83 [1, 3, 14, 15, 29, 39] :=
  lift_83 [95, 184, 121, 185, 233, 170, 87, 281, 96, 178, 116, 117, 223, 205, 114, 123, 134, 135, 188, 103, 130, 186] rfl

private lemma horb_83_8 : OrbitGood 83 [1, 2, 17, 19, 21, 40] :=
  lift_83 [99, 148, 167, 121, 264, 279, 158, 181, 204, 267, 234, 244, 278, 258, 185, 233, 163, 87, 113, 116, 169, 106] rfl

private lemma horb_83_9 : OrbitGood 83 [1, 3, 4, 5, 7, 24] :=
  lift_83 [137, 95, 239, 212, 192, 156, 227, 200, 233, 129, 141, 128, 88, 138, 260, 94, 264, 268, 211, 143, 103, 261] rfl

private lemma horb_83_10 : OrbitGood 83 [1, 3, 4, 5, 7, 35] :=
  lift_83 [130, 183, 178, 286, 193, 94, 102, 99, 257, 158, 233, 274, 109, 212, 253, 111, 142, 108, 127, 95, 103, 92, 232] rfl

set_option maxRecDepth 16000 in
private lemma sieve_83 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 83 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 83 ≤ s * x i % (7 * 83) ∧ s * x i % (7 * 83) ≤ 6 * 83 := by
  refine prime_sieve_of_certs (p := 83) (m := 41) (depth := 6)
    (by norm_num) (by omega) rfl (by change 41 < 64; omega)
    bm_83 orbs_83 root83.cert hbm_83 root83.proper root83.checked ?_
  intro oi hoi
  have hbound : oi < 11 := by simpa [orbs_83] using hoi
  interval_cases oi
  exacts [horb_83_0, horb_83_1, horb_83_2, horb_83_3, horb_83_4, horb_83_5, horb_83_6, horb_83_7, horb_83_8, horb_83_9, horb_83_10]


private def bm_89 : BMap :=
  .n (.n (.n (.n (.n (.n (.z) (.l 2512709035140)) (.n (.l 9083996439600) (.z))) (.n (.n (.l 13209179262465) (.l 2887630062850)) (.n (.l 9969191896136) (.z)))) (.n (.n (.n (.l 15393195819015) (.l 2270513676816)) (.n (.l 9398531526936) (.z))) (.n (.n (.l 9003063075009) (.l 11184810)) (.n (.l 1256565542948) (.z))))) (.n (.n (.n (.n (.l 17317308137535) (.l 2551513780368)) (.n (.l 9647319171600) (.z))) (.n (.n (.l 8847733752705) (.l 732293320714)) (.n (.l 1246690878020) (.z)))) (.n (.n (.n (.l 13196152860675) (.l 2770422999120)) (.n (.l 10482010851464) (.z))) (.n (.n (.l 9211681708128) (.z)) (.n (.l 39268272420) (.z)))))) (.n (.n (.n (.n (.n (.l 4095) (.l 4555425481860)) (.n (.l 2305358349840) (.z))) (.n (.n (.l 826514605825) (.l 1460467160066)) (.n (.l 4709583823944) (.z)))) (.n (.n (.n (.l 266288988163) (.l 5541858707536)) (.n (.l 2345640464776) (.z))) (.n (.n (.l 3324507598944) (.z)) (.n (.l 5026319845668) (.z))))) (.n (.n (.n (.n (.l 8556380175) (.l 5639431148048)) (.n (.l 2409623724816) (.z))) (.n (.n (.l 1655735157185) (.l 91624571050)) (.n (.l 4987032179268) (.z)))) (.n (.n (.n (.l 481162181633) (.l 1385148096834)) (.n (.l 4691249645704) (.z))) (.n (.n (.l 3350892578848) (.z)) (.n (.l 5016828584228) (.z))))))
private def orbs_89 : List (List ℕ) := [[1, 2, 3, 4, 5, 6], [1, 4, 5, 6, 7, 11], [1, 2, 5, 6, 7, 8], [1, 6, 7, 8, 9, 15], [1, 6, 26, 27, 28, 34], [1, 3, 4, 5, 13, 18], [1, 3, 12, 18, 34, 37], [1, 3, 4, 28, 29, 32], [1, 3, 4, 5, 38, 41], [1, 3, 4, 39, 41, 42], [1, 3, 4, 5, 31, 41], [1, 2, 19, 20, 34, 36], [1, 2, 26, 27, 28, 29], [1, 3, 4, 13, 34, 42]]
private def ctx89 : ModContext := ⟨89, 44, bm_89.get 0, orbs_89⟩

set_option maxRecDepth 8000 in
private lemma hbm_89 : checkBMapRange 89 44 bm_89 6 0 = true := rfl


set_option maxRecDepth 6000 in
private def root89_6 : CheckedMod ctx89 4 33 17592186044415 [6, 1] :=
  CheckedMod.packed 6 7 4
    0x39d512a8e96949d6a98ea4b0d4c48da64d66da519b1ad51a4bac70c6a52bad57606dc291cf0c6934dd3d7a9961c0bd1347533a781a55255d58d9a92aa1aedab2a95a5d536da5d6aaccbcf442b339b8123a278668da4ba8b54cb31e94253c6942c59d58cd28e69e1b4aa91b545314f0c9e26973a6399a8935fcd1c4d249afa96a23a294a391a8ba72311395449b69763411a7134bb1a99548a8697c952dcb14cc681268e9a1b89aa9a919c0a26946bc5e66e85da622acd3546942c66d54a78e19b52aa46b450d4953275073d511ac9d2cd5345d3499aa19a2cb3291aab52cc8dc5d391889ca92922f194e43956a196a48fd49486b269491d4029ad19cf5332a6947e56685a4692cd2e99c2a54ba413c2ccaa27e351a9174d2b250c4b0ac9e59484e05128d7b23699cf04724ab27e56123a219d85ea89313c91af96a21825612cb2919cea526b4f22904697a574d26da899c8a329275495999a4a3d528d1a8d30724ada4d50c7aa39a4668632b1a47334dcaca69782a9235134b532b0cc91b4a269751a58e19546d6ad42c9ab04314aca7e76a139e688e78933a1a8a14ea90ac72ab0a8d44b76d484d59da6d48a1f3a8d9cf028734eac0da9176a54cd9a203867959a164fb4a26744cd26860544c9b665513ab40dcb1289d8d65db6944b4a9af1351c9936d689a8e4d2c6b44da69655a50d79e6962513f32cbc8dc4d289a5e085436668548ab343154f2c5a065835d65264a168589aaf0ce7042a4f2da165544a59a169d48bd2b2a6b4331d50434ab34be86695549a5caad11d5452a22f455043129e7998865894b54142a8dd0aaecda1b54db59836a859562ced2e7540d2cbd0cf9db68d76da595a4069a2a35e9a16568819db68c00d344e70433d0dd2d762765a6d7a68595e89
    rfl rfl

set_option maxRecDepth 6000 in
private def root89_7 : CheckedMod ctx89 4 65 17592186044383 [7, 1] :=
  CheckedMod.packed 6 7 4
    0x38bd26938ed2b5a9cb127a2153abb94bda17d6342b7d472c295683eb3da3a5679a2a42692b0d8fd46b4154a17b20f949520fbd6846441174ec92a42bf0275a50d4fa163dec49741175503a1286c56343ae938eab63f9772b3a1749c56c7fc70a4eb95a1a98e149cad0ce2b61d2abb6395bfd3ad07dab4586ed9234df8cd67d18dea8aae9c3355e246a40d341e6b2a81c0b21623eaa09d960a22a9f41ecb4161d4fbc7050aaced8f78e4a9f42c7aaeb46765504685a547cd771d894b1fe8aef9d15b912963fd18d4375caab42d35c676468b9556875a9b0e0a9db1cadfe9d683ed74d67ac8aaf62557b13aaa89bd2086c38ea817b2a923a7222f1b1251340e94ea41eb0a0f1c28bc69c281d32270ba83dd64d5750b1eb1b881af1aa857545d03a1756a42a903f1d71471f3915a977ea2aae7048aa8bd487a1d46371f4348aaefa12ba9f41d48ba7229038ed59174e149159579df4d0abcec714b0e159537ab438a1c1444a5952aa0389182a49cb3aa8d8742b61a48d5444a59de72c75c94aeaa68579282a371259756a43c0e2cba26e2cfd75571f3915a977ea6b48aaf521a9815371292a4595a61920abd2e3e69270c8e3e8745540e45957d0b5d4fa0e34a271284978d171de8c6b44bbcee4d644e94d259c457f4a691d11d74a4f3be24ec34eb58e24dc352b4ec72a361571a475ace1c31d68a5639d44d1ad114d63a29592ad1b3bce58eb8144507d2af515451a2fa1955234508a46fa284aa488d256145489ce940fd2ac6a67d348e84e149f450f03f59d0ad4fa414aa74570d2abee78d286b55445f710e79
    rfl rfl

set_option maxRecDepth 6000 in
private def root89_13 : CheckedMod ctx89 4 4097 17592186044319 [13, 1] :=
  CheckedMod.packed 6 7 4
    0x163d2ad030bef1aefb0b3d5942b7da5a5c934c4eb3d2da11b0dd85246c7d9e8c2956fd8f649140e8ad286441ef440fbc95bacd8f54e66614ab7d0b1ef4275bf0cd66a174a19ddb326c346957334fd621acd285d42bb3ccc42958d5683fe861359ab1ecc2761a0fced30ed9e09d341f96ccec8b5084af68279107e57b332d8f38276a6b256834fd9269da4d9ae5d95ee34835902a1642b96a144a704cd5083f2f65fb25723acd8d479868e745eb1ab03abc93a76645778c432d0a06ead23c855d674d89a7790b0cec32ed8f64e659a919750b1ee92339d6c2544c84fd846b3a610c28989f92b99dac3324d02efe4a864d8a24ae665ff42e81d15a06c24bc95a0ef6205cd15e6919ad0f3aefa0d661281ab26d230c9bcc3563352a183692a2561eb3c29412b0ed9a496885859dd44929c12c2d4933bd99ac75c2fc884d2146534965da7e497b4fca692ed3ec492f4564935e697415ad23ed2196ad092590b15ac8a058ad638177d86accc20d2cbc8fc12f4a77ac9a4ec3d63328867b112a176277ace9570cec3b6645358e149846b5a6f456b1a48bd4315ade19e637924619e677b3358eb2a493281c2ca0d515349f619850cd30cc2849609bec1ce922fb0ca1d9bd6f9349ce6d26f99d191268ddcc895673be956d5a1161f4a166b690e79
    rfl rfl

set_option maxRecDepth 6000 in
private def root89_14 : CheckedMod ctx89 4 8193 17592186040223 [14, 1] :=
  CheckedMod.packed 6 7 4
    0x3d45689f539a8ae355c8019d45736e955b75a32d10d51aae75a8ad13ea73515c6ab91d6d1352a86356b75a32d10d51aae7456792a6263568baab45d4749049736d641279797c8c2e6a374bcc2e8f890acd441b33d65226eb97d2eb7130bcb5bad4565a18d5b6a1d2daf4314f76b7955e5c7aaa1c6baaa4b685dba55883d152dd12e414a5589b6285e5f1544f45524ada5688d27a959b898fb31b91e33e470e359e718a920d9a07b06b474a4db8c720cdaa4b1e844daae7aa38a96d572acc52124ab42a86ac94a683d5ca92e7f76459e428971e850f255cb948503a9d9165de43d72c271d6b252bcbfae494d43e89523524aea3dde950b9d4850b48bcbdc284af30bc42260e386241d617e8c6f30bc45da8cf769a97af3aa5494b719eed4c7a1b94d64288626e5e83d1514b72ea9059ba1e897625f42b4ba8571e4a955691d3f515ac8531bba85523a2250de5226cfaa24f1c4b3d23b5542b5a4a5bd12aa1b75aab5081fe3796ad56d141d3fa0da871374a95d42260e8a9b8e2615f1a151a48386a428555d45c50e3a9b341c6e3a9853a113670d14c7138dfaa1a6b8d552271be71
    rfl rfl

set_option maxRecDepth 6000 in
private def root89_20 : CheckedMod ctx89 4 524289 17592186032031 [20, 1] :=
  CheckedMod.packed 6 7 4
    0x1d4dc5576a6c7c4f2f538ae8255d372230cc6d4d3a6e5a9365c6f229b08f229b092d49b0ad4ea714d5bb0d49ab91961626a9cc7bae1a32bb3349b9d4621a9355caa3a8d6f213681ead89a3abce6a232b8185ccf81d627ad9f2b13ccd896b41d8bbc84b34ade8174d89b21b3e950d5a62525b13d29aec44a4b5a6153acf75a5e957a7128ec0d30bcb374e140ea790866b52704ec4a4f66748559d972d2f20c21e8454aac4dde86733d36558679bbccb0699f552ab1377189e66b9ec9c12bd5b368fbae134ea6683aba6e53d468d03e04d257605d3b3af2d753ce68255d3724e9ca70cf03b2a6e7a9365c68ae79c55434cb626177a588a153ac2f36aa16259a271288432cd94942d1e7542d2ec3a7f41e4d85e59acf5ba835193d541a92bf0e581a6b2811acde46b64fae0de54f381540e2a5e65540fecb454aaf23132d752074e9ad039d482b7503f88546ba4d1ad93527a5e76b67aad568a0e9f53ae142a899cc295a290b0d56aa2e771924eb45c66a6d447030a351546a85851a8b270ce7026e210a93fa5aad545073270346a26c34cd9e2699671
    rfl rfl

set_option maxRecDepth 6000 in
private def root89_21 : CheckedMod ctx89 4 1048577 17592185507743 [21, 1] :=
  CheckedMod.packed 6 7 4
    0xa2c7d35e41626fcf02acb0ba724aed8e58139686e97f2f2572d8db9a75d371d8dcb439287ec91c8ec2a27237663d64cddadb3856add9536fb0b3e70a92ad5bae7ae461db25a1b4dcedc0a4f64490b0eb92776ca91f39cab3a75b73b41692b9696f20b48bb12b7ac81d52792b9696fc0a3099f4d9975204936eccbd0fd36441760df4a05d8a1be99f59db749d94d776b95bae9ebbe9440ba92b0ff40f60dd5135d895bf64b4b6e141f4936ecd24e9b7649274dbb224e3f1c93b7a1592391c812b2c8b249b94b7a141f33d682761f739f1bf6253a6e52df4a05d0b23b2a6e59239e891741cca49039647619d24d75b26a4072a67ba9570775348cf9e47654dcf3d904aba6e53d64cd0a1660fb13e7a10d0dcb6651874c6ababbe682f4311a8ff625b0cf417625b1bf1d0ba6c4b667614d895fb2d721f1d90fa236ec902923b645aa92ce9d67bb3b75242ba5691bc7acf9d35d104eb3fe46e89d68e049fb3c91d7039239286107dcd1c94313c0de9e47cd29e95247dce9a8d9c34a143762ad558522adf4d28676fa124669a881d0c4e69574a91d52071b671
    rfl rfl

set_option maxRecDepth 6000 in
private def root89_27 : CheckedMod ctx89 4 67108865 17592184459167 [27, 1] :=
  CheckedMod.packed 6 7 4
    0x9ec70d64ac9d0a4eeb5884e8d3164e038cfa4e82a4a6f540719ec4f62b49dd346c9e6615a4e8bd89c472b0ac70531756c6273ce8b3111467c47626c53154115693a46714a7c469ab1b879d176693a27558e19ec22e58acde34553725b116154f9ec23358e379d6dc7dc12c761d2a48fb0e8b4eac6958dea906cd941571ba7d531b332ae2079de6b0e6dd2aa304761da761156c39bc8b2ad29cede76c995a4e6ed49587806548f39cfb1b91b27524e1ba838d24d938cf9dd49387054926b20e775264d2a8f34d281d3e8d28d370d34a0342a8ce749c4d9a81eed8e26cdb26394b058eb91698e3762a999663ba29326b2a8a503b6745570d1aa234a0a9889c67b12cce44ed5058779d3a983ec9b207a4ca764ba349938a33aa6279baa8a07b2959954d938d88aa49367ce79c75527b0cd877966b0e6fd313673
    rfl rfl

set_option maxRecDepth 6000 in
private def root89_28 : CheckedMod ctx89 4 134217729 17592117350303 [28, 1] :=
  CheckedMod.packed 6 7 4
    0x1d63c97a1f3ac892271bf556bc8d9deba2485fa95cf250d8dd075ad83e7491b325613124a6f4b634a47cdb51f92b95ee94ed9b15c4a4f237d77e7964b1bb5a363c74ad1b1e3a4963c6b9f257638f771844e4b0e79a323675c2a3f238df7ceb1b6f2a9376400754f61bee58df7a2aa16eccfd4f4f0c4de4a47ce81d4f91ef2afd5237dc92c6da55a93b11379f7246ce94311295b6aea144ab451790e752aae4b130ba2942f544dd90e6ce89df92271beace7295c9544e37d2b0a19d8722b0eebd0931158de89b272c6dc0549770e7a1771e4acf42871c036126ceba1e39bac50d9cec42a44e37d13ac6dcb5c4f39225277de8b9d0aaa4ef68ab84e9df7b56abe72b155709cff312bb071d754479d687dc79d53b0a5922a1852c87ab59a271f15754fe554ead12457558aeaee06438913e5a1129679283ceec2f148a1e76a189cf52a8a4b0eed1
    rfl rfl

set_option maxRecDepth 6000 in
private def root89_34 : CheckedMod ctx89 4 8589934593 17591983132575 [34, 1] :=
  CheckedMod.packed 6 7 4
    0x62ca203a48e594c10f389a6a75a2732d5bc75a1c51eae45a980ef5a27d8f4ad8a1b91c531efd68ccb3d916283864ad171b53b8dd722d16a1f8ec794acd17989f92cae6b43f648748e6858b243b26713ebcc71c273d5f5bf19bf4d072511bf657289a385fb2b90eebd361b07a6f240c58cf5df3c37356678a399fadeb4ae7d88dc13531d76779850cf5d87e08d4f453046a3f65a5746c6237b227d86fd8a39978cd645f8dea819f50a14dfb14abcd19acdc34cd1d9d8a1e8d47ecb0315c289d4e20b036b1b0171b25ce6dc9ab67130fa2d9d57a5f36d85e0a5f9bae9ac723899c0e2e9c95addba513a17e4ad69bc8e26bbd61dab91371e5eccf57246b3f6651c6cca8c8e286fc95a6e36a77ceb267240f1c702673d4f9288697ced240f1c70d1226e3dcf45f36e98e881f7ba31c0e3f113ce38e49a181c6fd319c67c94d0747377ce7a66c9
    rfl rfl

set_option maxRecDepth 6000 in
private def root89_35 : CheckedMod ctx89 4 17179869185 17583393197983 [35, 1] :=
  CheckedMod.packed 6 7 4
    0x79065fb1b3b3e8d8dab13b2a41d8aa1548da6768994ec6e83ac96209882592c93bf13a8b44dbb3a32f92078dce3ec3a6cbadc92d7d89e076c6f20fcf2c96376756c391fb1b30586c3d1550496756365b8964f2afd5236ca798aa781fb1bc827636d8663aa76cecc333c8dc89d41b56231c073f289d0652382a750919f1308a08ea1544dd39591b744563c748e2b1e3a4f1b2f45637969e34d9b1dc01584ce350ac26d9d0559324564ce6ea68b673b1426cc4df74eb1b72b0ed0f3eaea1e9dd664b43d15483b9542a81f975d858e3896a0e62777cac2d52312a06745520cd56240e79f66a161d1b32c9645a8563d24b644cc3964e5455434f41c6c5872d42acf8a3a255503ac4d9ed1
    rfl rfl

set_option maxRecDepth 6000 in
private def root89_41 : CheckedMod ctx89 4 1099511627777 17566213328799 [41, 1] :=
  CheckedMod.packed 6 7 4
    0x32fc2eb72aad078e855ea65739035d4a1a552161d5d421512a9fb1b3bc963ccc51345e34d178d546cadeaba281c2baa8a099df0d5c57932653ade3ac483c735214a85ec3b0ce5d588dd51737ec4a85eb2fd894354594552394f53ea1b3228f9d57854aa27cec8d8f9cd7910adeb19c92151d70a502752fe14d27508a570a56329d4ea1d5790b118ca161bf622eb41db128f28dba90295bd23a977e865541bb356aa07156f32aba8745b4ac55d42bea435a0ca5a15156e48fd5128826ce4d140e86e2a90b0a84fd5142a2a8791b8a15194d2550f656f19d43cd7ace3b0e79aafb2763ef3aab6e180e7f5742a70d6dd0ab2ff5ec6ce039b3aceb1b66af5b2700680d07154bd0ab35d7a83ac7d9b31
    rfl rfl

set_option maxRecDepth 6000 in
private def root89_42 : CheckedMod ctx89 4 2199023255553 16466701701023 [42, 1] :=
  CheckedMod.packed 6 7 4
    0x2b4ac41d964a55beb4edd92f612ae75296f3cb532b41cb13cfc2946b4f8c33ecb66c24cc75374f49941f79c6f594b8dbadc492ecb86c20746cd6e77503ab65f734ec1c83b54797a9d361076a8ea88366728e1d73a8e375275c6dbd4cee2d2786979c8a571d29376662775b722559d1a94b7a15a7a5d71baccb5a0f394e39070ea41479cb0bd5cb54eee3949ce59d47dcaca12d6b52e67e9a9486b79075ce15ce50ac3aaad4a758c4f1c9d88ec6654b574a52a18e6193b185ab66e1db6b2c653ca7531d5258d96d1
    rfl rfl

set_option maxRecDepth 6000 in
private def root89 : CheckedMod ctx89 5 1 17592186044415 [1] :=
  CheckedMod.branch 0 [13] rfl rfl
    (CheckedKids.cons (a := 6) rfl root89_6
      (CheckedKids.cons (a := 7) rfl root89_7
      (CheckedKids.cons (a := 13) rfl root89_13
      (CheckedKids.cons (a := 14) rfl root89_14
      (CheckedKids.cons (a := 20) rfl root89_20
      (CheckedKids.cons (a := 21) rfl root89_21
      (CheckedKids.cons (a := 27) rfl root89_27
      (CheckedKids.cons (a := 28) rfl root89_28
      (CheckedKids.cons (a := 34) rfl root89_34
      (CheckedKids.cons (a := 35) rfl root89_35
      (CheckedKids.cons (a := 41) rfl root89_41
      (CheckedKids.cons (a := 42) rfl root89_42
      (CheckedKids.nil rfl)))))))))))))

private lemma lift_89 {a b c d e f : ℕ} (S : List ℕ)
    (h : checkLiftRows (buildSRows 89 51 3 a b c d e f S) = true) :
    OrbitGood 89 [a,b,c,d,e,f] :=
  orbitGood_of_checkLiftRows (by norm_num) (by omega) rfl rfl S h

private lemma horb_89_0 : OrbitGood 89 [1, 2, 3, 4, 5, 6] :=
  lift_89 [90, 269, 291, 109, 93, 223, 120, 151, 167, 125, 162, 180, 297, 207, 198, 258, 271, 2, 268, 307, 17, 117, 225] rfl

private lemma horb_89_1 : OrbitGood 89 [1, 4, 5, 6, 7, 11] :=
  lift_89 [114, 156, 256, 153, 278, 284, 214, 215, 151, 125, 296, 306, 279, 128, 90, 130, 138, 286, 93, 237, 226, 59, 134, 55, 191] rfl

private lemma horb_89_2 : OrbitGood 89 [1, 2, 5, 6, 7, 8] :=
  lift_89 [93, 135, 304, 151, 116, 292, 228, 104, 269, 282, 95, 230, 121, 291, 202, 257, 172, 120, 221, 90, 240, 92, 108, 143] rfl

private lemma horb_89_3 : OrbitGood 89 [1, 6, 7, 8, 9, 15] :=
  lift_89 [104, 132, 160, 254, 92, 148, 90, 251, 310, 211, 169, 230, 258, 134, 293, 202, 106, 291, 223, 115, 1, 97, 191] rfl

private lemma horb_89_4 : OrbitGood 89 [1, 6, 26, 27, 28, 34] :=
  lift_89 [102, 222, 229, 257, 261, 99, 226, 132, 293, 100, 107, 184, 233, 167, 215, 242, 150, 214, 141, 142, 90] rfl

private lemma horb_89_5 : OrbitGood 89 [1, 3, 4, 5, 13, 18] :=
  lift_89 [134, 191, 188, 132, 310, 269, 122, 219, 282, 172, 180, 142, 179, 250, 170, 94, 240, 278, 97, 121, 275] rfl

private lemma horb_89_6 : OrbitGood 89 [1, 3, 12, 18, 34, 37] :=
  lift_89 [99, 127, 191, 275, 115, 221, 106, 160, 193, 304, 249, 184, 107, 291, 233, 265, 167, 247, 169, 216, 137, 200, 96] rfl

private lemma horb_89_7 : OrbitGood 89 [1, 3, 4, 28, 29, 32] :=
  lift_89 [134, 106, 283, 282, 146, 197, 111, 296, 216, 188, 263, 235, 223, 99, 299, 204, 229, 128, 153, 104, 298, 22] rfl

private lemma horb_89_8 : OrbitGood 89 [1, 3, 4, 5, 38, 41] :=
  lift_89 [141, 212, 269, 191, 165, 121, 194, 240, 282, 299, 149, 95, 118, 167, 278, 207, 110, 144, 102, 303, 113, 94, 92, 268] rfl

private lemma horb_89_9 : OrbitGood 89 [1, 3, 4, 39, 41, 42] :=
  lift_89 [134, 123, 193, 141, 212, 97, 167, 278, 114, 202, 163, 304, 130, 156, 118, 125, 183, 106, 95, 160, 100] rfl

private lemma horb_89_10 : OrbitGood 89 [1, 3, 4, 5, 31, 41] :=
  lift_89 [134, 198, 181, 276, 118, 310, 100, 187, 298, 135, 92, 268, 159, 111, 278, 179, 137, 102, 94, 282, 110] rfl

private lemma horb_89_11 : OrbitGood 89 [1, 2, 19, 20, 34, 36] :=
  lift_89 [93, 135, 177, 123, 292, 306, 121, 198, 285, 264, 180, 179, 309, 103, 278, 304, 237, 222, 113, 90, 4, 94] rfl

private lemma horb_89_12 : OrbitGood 89 [1, 2, 26, 27, 28, 29] :=
  lift_89 [93, 258, 130, 223, 97, 297, 270, 303, 226, 290, 250, 155, 116, 304, 142, 94, 104, 277, 214, 204, 90] rfl

private lemma horb_89_13 : OrbitGood 89 [1, 3, 4, 13, 34, 42] :=
  lift_89 [134, 276, 188, 184, 249, 123, 193, 95, 299, 113, 297, 141, 107, 303, 219, 275, 183, 223, 90, 94, 114, 92] rfl

set_option maxRecDepth 16000 in
private lemma sieve_89 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 89 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 89 ≤ s * x i % (7 * 89) ∧ s * x i % (7 * 89) ≤ 6 * 89 := by
  refine prime_sieve_of_certs (p := 89) (m := 44) (depth := 6)
    (by norm_num) (by omega) rfl (by change 44 < 64; omega)
    bm_89 orbs_89 root89.cert hbm_89 root89.proper root89.checked ?_
  intro oi hoi
  have hbound : oi < 14 := by simpa [orbs_89] using hoi
  interval_cases oi
  exacts [horb_89_0, horb_89_1, horb_89_2, horb_89_3, horb_89_4, horb_89_5, horb_89_6, horb_89_7, horb_89_8, horb_89_9, horb_89_10, horb_89_11, horb_89_12, horb_89_13]


private def bm_97 : BMap :=
  .n (.n (.n (.n (.n (.n (.z) (.l 314146179364)) (.n (.l 147439273510944) (.l 44739242))) (.n (.n (.l 211363959938049) (.l 36567697656400)) (.n (.l 167712173623432) (.z)))) (.n (.n (.n (.l 246290737790983) (.l 39739797570692)) (.n (.l 154215373365776) (.z))) (.n (.n (.l 142393223512513) (.l 46202047960322)) (.n (.l 19947045593668) (.z))))) (.n (.n (.n (.n (.l 279275953455167) (.l 40210595913764)) (.n (.l 145348206036016) (.z))) (.n (.n (.l 141700501341953) (.l 44324738867522)) (.n (.l 159507068240968) (.z)))) (.n (.n (.n (.l 211122338914307) (.l 36460115939984)) (.n (.l 150101693698328) (.z))) (.n (.n (.l 144061995954272) (.l 11725266305034)) (.n (.l 20102900912644) (.z)))))) (.n (.n (.n (.n (.n (.l 8191) (.l 80421383719204)) (.n (.l 53352490667056) (.z))) (.n (.n (.l 15400686325249) (.l 88653528574032)) (.n (.l 75059993823368) (.z)))) (.n (.n (.n (.l 2130307907587) (.l 72920257958032)) (.n (.l 38553912746264) (.z))) (.n (.n (.l 26595249119425) (.l 23365335208962)) (.n (.l 70992123204164) (.z))))) (.n (.n (.n (.n (.l 68585259023) (.l 79478522979460)) (.n (.l 36319906021904) (.z))) (.n (.n (.l 30837966046081) (.l 22033266804034)) (.n (.l 75353341174856) (.z)))) (.n (.n (.n (.l 8246840555521) (.l 90798310310416)) (.n (.l 37530247434632) (.z))) (.n (.n (.l 53195368566880) (.l 1466009911466)) (.n (.l 80274165891364) (.z))))))
private def orbs_97 : List (List ℕ) := [[1, 2, 3, 4, 5, 6], [1, 5, 6, 11, 16, 17], [1, 5, 6, 16, 17, 22], [1, 4, 6, 10, 11, 21], [1, 3, 4, 5, 20, 30], [1, 3, 4, 5, 7, 24], [1, 3, 4, 30, 33, 34], [1, 20, 21, 35, 36, 41]]
private def ctx97 : ModContext := ⟨97, 48, bm_97.get 0, orbs_97⟩

set_option maxRecDepth 8000 in
private lemma hbm_97 : checkBMapRange 97 48 bm_97 6 0 = true := rfl


set_option maxRecDepth 6000 in
private def root97_6 : CheckedMod ctx97 4 33 281474976710655 [6, 1] :=
  CheckedMod.packed 6 7 3
    0x315bcd5b340b9650d68d936e575952ad2d3746f359675b3245c689116169ce9716aee9daf1ad29dab475cf59714362559c7549fb36b4f311bb5a93f52b62a7a58cd4ea91b925391b7594725ad97ad8c48eaf5cfa95978eb527ccd4c46f58ed6a4fd671d52995ad632bd2a4556b6992a9f54bba6e2d5513d5645ad5d49f35548eaea4f5d925b9b994cc4f45d3352e91750e7a246a5aec96b754d3e91d5d49e573293b8de5a956395ccb4b19b1438e978dca187aca54f44d630f2d2e658ace3a68615ad4ef38a1b12d332955956ae9994b63345cdcca69e628eea279acea13ae50caf3a9d56e63b2a71b6669fa93950eb11aea4feb9949db92b0ea91d98ad65e766ab512312b8a6a9679d9a4ac2876eb4b4a724ae2ca5a5a64eaa183918a9a65c53d8ecca38eb76d5a7532b4315ccea9a79944cb51bcb4f36658ad5a275358ec8f56b5134ea7a646a6662ac92cf34ab363a689a56aed4aaf4ccc5e35a8a649746b3d24cd33aa8d738dc6e845a87259abcddb750b2ba058e878dc9647a9a26f7492b8cb5356daa6745e9a279aaee353291d55435a35689da53d8dad3a2aeb91ad3cdd76e63716a279add4ad44f3295e92835686175ab92b0ead237253915adca235fd4db07652acb1b0bfb2991ba9e5b494c75d0c2b9c7a83b2b7a9a1657b8f5072475d94bd477576259235a9568f5acaa9636985e957372d55b0bada369961794aea9b51aeb2b5b9583a6e9236a563d4d3775ab2b981aa994ed8ebb29925ecaf2b122d1d74abee65b35dd91baaaa268b3615ce36cb1657d765c6da880b8eae7636d3205e658375ca8dc65d617b230eb2db8d6b5960ee65837aeb19b585fc91bc600db5d46ed4f591d6e7a9a6ec65cadd617e99
    rfl rfl

set_option maxRecDepth 6000 in
private def root97_7 : CheckedMod ctx97 4 65 281474976710623 [7, 1] :=
  CheckedMod.packed 6 7 3
    0x5b3a8aac8c3a2b19b57c21d14256d92c8a230f5e7b56914bf0461f1bcae0bbf0656d430824494ca3ebda861078e5bac651c34532869472b0add87b1149f7a287288a51bd143944528de8a1d7a3842ed89f5b0895aae104418495b1f8345015b130ac1568a67d0c20af24aac8c8de495863f12f1bc92ba5593ba6651cb2509cebc692c9c3d77a2365f5e37a287ce8b293d1ad3450f4d279946493a7724fa3ad62c4d2799d75afb0926ce62f4935247f5ec26923275d13be750edbaf8e7511ebb111dd7c91bd13fde52ebd245fb648b3d1e096bd78ac7b04b3d13124a823975903b2344d55a3411b13cf9aabb17bd13fde5f03b2f9237a27fa5822fb9ef7de4a2b1c53def3f964de8d791fc9acb9bd23ed48d739944e3bd77fa893c774521d93452c9549a23be79a25a35fdb3d8f2513fa48e75ef7a64a27fdd3c6f4915faec119e34efc8bd19a97608b29c7de4503bad9594d143cf1bd7608a5a27b09d18d0cc5a91dc8e133c945ef41289aece09655762f470cbaa9a497dd3a292ecf517b5656ebf24a5e6bd8aa895d7f9d640ed4ecb92450ea4c81d036d881cb6d89a48a1d86705d2450b0c182283
    rfl rfl

set_option maxRecDepth 6000 in
private def root97_13 : CheckedMod ctx97 4 4097 281474976710559 [13, 1] :=
  CheckedMod.packed 6 7 3
    0x453c8e328e192a9a714461d3d5238a230e51c651865f8230b6d34ab4b9256ba7043a974d44d5341bf824d554d1e84098ab0a10afb081b74d5821684095630a10b01aee71b651c328ab06950ddd85b9ba1c56b87251c54d15c3996288a197a3842e78f0560974525286106aab8e27308332c20695d3bf055698a391f710c20e9dea9c492277349de8dad5289244d9a5a4dbbd1f3a4d9d51dc94eca3df4d1365a7ea6ef47d4d95c93e6abf5d2d54dfaa344d3a6b3aa97ef46ab59331dd3a513fe13124d50cd28eaaf7247d46b494a8fa32761939efa4d36129eaa59f3ded294c8fe72862f4d24732e3e6c46d1df133534e3fd489aaa7baf4917fdec2474c95211e097890c0eba68c12b7c95d54a08ebd58e8a50473142a6c20f9c57e0e3f5b89f372340e4c2b71fa9608bee44eb71f93d71aaa37566944a24ba49dbbd3afdca38722551c4a34e55558d46a26dcd72723e8d5c91df74e93f6a8ef9e2495adc7fe17334211a719a1088e0cd14c9da92ec18a35ccd271a6d24ca34f71b4ef4b0475cda97b4e25aebdb71a89a481c724f444939d8a50a194536da73a74d68b37619ba584ef4b0d3d0d32823869db46f4428a5a6eebfa89b66d54ddd7d527a8d0a29aeaac2689b4cb08228cb69a48a1eabf0b92450b0c182283
    rfl rfl

set_option maxRecDepth 6000 in
private def root97_14 : CheckedMod ctx97 4 8193 281474976706463 [14, 1] :=
  CheckedMod.packed 6 7 3
    0x3b7c12cf6bdab61a37d881d6aad6bcafba134ae961ad67bdc93c6eb16b4f541d96d59a7add7caea12877d384ef49d733eb2f04bee96c992875d7d8ebeba5a54e6412892e41d992e85933abc2954a1b907e2132e75bb324bd6ae9187664b26858edd0a5ac998757852b440fcb63a9e7dd62b4e2d6cb63b1ab273a2f4606ac77a3034763505e8be877ab4e562c76ac9beba1115ab3b5627e4b564ec94310d73af91a2b359e2ba1ad17d67bb2851748d3da741f5ed59ea8d8cd6bba864594cec65fad3ad3b65abb2fe95774e696d81775aecccb1a32d93335bfec6a0baf450c9defa0e04647eea2bd340958ec6689e47d743233317a5457a15e69d17d0d0df756ebe864a75e6beb7517d0f7592bab4d0e99a2651b658266bc0c592baf2d91ba134a199962c77d0c3ced8cb5967a8958b1dd6acf4d0b52b163bda5a4ba67d0c8a4c9a522c76cafdf448b74609ad5de4b42f206bccd3cfa2875adbaf81279f450e9cb59c1424ed757b614d896cd0aeb5b02296bd85edb114b4ceae70dab2f023679584e17575b5ac3a744c9316caefaec9585d286d59de79
    rfl rfl

set_option maxRecDepth 6000 in
private def root97_20 : CheckedMod ctx97 4 524289 281474976698271 [20, 1] :=
  CheckedMod.packed 6 7 3
    0xbaf597425b548d237ada0792b57990cd40abcbda9659c48eebde452ae357ae8c0f2d321e95de5a388b4b1b9334bad6571a385a5de5ade8c670230ab7af1f71a58ee811796b7ccf2ed46b56528cd08d2797afa0f46d44a34217a00a942555ebd10a51f65740e85d2b65990efd0bc293cd4c847da9114a188d4b1b57a2cdaaadeaa29b5f497dc0a322c743f25ab2b0f91f58d9aa1395259586cacd092536df2348a5ed59765a452ce2f0a4e942599a5e3cd46535a8af1d810bcee696bd7b2a0b1c14d532cd5fee81f450b56ce333208ded46bade48293b649a0a558fcc82ad23902ad2560923b69996ccb4b1d4e34cab6addd799c8ceea558dab020e32ac696aa07234b90a997236ba4d46b371258de460956a8a4ab8d4cb685ea606a55b22caa6e5091dc8a4ccd514a9a25556d75a95342ab67a068dea9c3661a9c6adb2ccb3bee72582494df6a3055a1466345054ee866411715f02e4f2325b4c0bf95ea554bde46665c57c94c0685f74b4c0bf4295cedbdc969817ef2281a36c277da842adba49ad9514354bc0ab6577d2ba88f25750d4728591270ef92a4ad723f42e91d2f50cae935ea65737ad5cd1a647afa9cf915f52474ded1bcfd54df235efb5765245ad1a2e34d95aa39af856829abbf32c6842bacada2685e8165f5d4b952d02b90816395f8175aa0f2c77bd3210acafa9e5ce879f371fa29a995fdf45272cc85175ee796a5de5ae82f715e8a04f408bf55087a2927dc828a6c2922755b0ca9230779f44e1452aa9af4281c93511c2823ec995e48e39a5b5f712f1c0f9c036a151bd0a153952a68850a9cad9
    rfl rfl

set_option maxRecDepth 6000 in
private def root97_21 : CheckedMod ctx97 4 1048577 281474976173983 [21, 1] :=
  CheckedMod.packed 6 7 3
    0xae77dec25f3b16bd1f51dbd869ecb368477baa65ad65bbd86b46a3f5cf6bdb059a79c4cd0ea4cdd0ee1559af365675b499dbdf6ec90a135eea9a355b3b1b8a1423bfd0ca11aaea9acc1d51d68347358d6115ad568ec56441fc1ae8c8f9cd636fe151b1b7e18b0d5ccc45242ee61a9218a58c34732281e15ceab7677dd6dd763afa08b799554b1d8cab1d6d58ee42f8e7b6c6f32828fab83b9e46b8ef554b1d6fc3160ab71492179a570cfb2a4496b113cd5a27421b627b30b2b3c36e113cdfbd199d47d1b1dc2b36d8ee12359d389a59f99dafa363a6cb563aa55a299ab1d536bc82d11b56ad1df5c5d98e2359a4268d48bd6a6113b18a117ddbf42dd15a2fa99885db1b42fd4571aaeb6a642c66356b7758a4eda2fa1afad47517d0b24cf3543b8686d615894c32d0b468c332cf34ef754286d79855d53daac470b56311545a91855d535983aa36ef8a1b3077510e071db5df64387611b0e65adb21470ec4535b5bb86b669e2b2b774d1c26b5114d0b0efbe7622b2146bc1de79
    rfl rfl

set_option maxRecDepth 6000 in
private def root97_27 : CheckedMod ctx97 4 67108865 281474975125407 [27, 1] :=
  CheckedMod.packed 6 7 3
    0x2da4b05236a9ac4f8291b4f66a92b908daa6b72daa60d539c69ea5c4aa86827754a575a25d334308a55db4fe154271610aea57ee5708a34f458211d4dafa1ba352a6d3b73e8378394e46198d58576e69f0e8b0b9b8c3f726bd3e1690b1b5e9d358e369c3160bd3f04de5826f255f9db8b04f5b53ea4f161ac9db8a3554d64b6bf154de61e9e3c2252a6d3f842d3ca486a71b4e5cd3914f82797a9c6e2c1ed6b0d43154de5116b08a1a9c6d3f722faf8529e8d75294e475614a7108d75298e2f81d4e35845656948b0aa9ac28d9dce36fa16a70a746a51f715ec28d9af354da91abe151b3d0e7b9039d45ec6e143c6a38bb6fa1919d73611b278d753cce54da2fa151b1ebb0529d642f5b82b4e45c54cd686c50d846a85c554f544a1b4e54a5361c1aa9c92c50ab834e29553ddd63070e78dc386d95b72b75611c56afadc116ea857d64f1c5854e69b0a8e785396c6eaedb856ca9b6e546c5d3862c2a6dce79
    rfl rfl

set_option maxRecDepth 6000 in
private def root97_28 : CheckedMod ctx97 4 134217729 281474908016543 [28, 1] :=
  CheckedMod.packed 6 7 3
    0xb32a615bd4e6dd52f81aa74f05ef531276fada7a9ab2e99d0b5d2416ec2285296297277ae9676f81275d374294ae9ba14a450b563abd393b1dc24ba1497a7d1026b335d9906ab34db51ac1dafb4a3a7036a3583b5f8b051682f773685e69a985eed4254ce24d681b51df65f5bada796865c13cb4b0c5846a47a5ae1c32f23c7750d3323c9f5946ce78a8850ab3cd4b1369e42b87089b4eb582cbde9d39dc1642f4e9ca5d81c0eb4be1548933b1476ba6c4d3362f828ed74f9e0a1d5e32dc073c0ddf220efb28ae1bdb53213d67033656ed521acec4a052f9ebecc37a502f5ebe874d0ba4bdb51deba95bade6a0a12770d0bd81d0d490c4a61e16ae49e59dd2dcf494a8ee96cb996a4a750cb5252a3bacc1475a764292f5c1a2c215d2b1dd3e112f0ad5ebd2c22856af32aba761a73c477a4bd8ed6d3c0ef6d3892c1df64b42497d15cf82e97816add679
    rfl rfl

set_option maxRecDepth 6000 in
private def root97_34 : CheckedMod ctx97 4 8589934593 281474773798815 [34, 1] :=
  CheckedMod.packed 6 7 3
    0x2dbd27298db091c2c3b6bd025d0be35ad7a9b82d21a6b491c159566bd2cc15be3852ecd4dd935e9676f8126e2450b6e529585c5a6c15a730ea4763a9d29556927704d5a6c290b6e9e10b163adb9e649b715929a83d1d4dcc2c7556136f58cad6bb82b9e5afc1d615d63a51d8f1daf211a763be355eb5bbd362c77b2b2076b73e0f556d5a7c2a734954f83d30172178d9615716c1eeeddb3b870a0e1ad6aadb96485baad615d538da6c5e9a074f0b5d76f4781333386b531e0e5a964ce6bea8d64ddf54d81df02d553827ed429397a08ea35a342aa6ba82d6a71e0e554fb186dc827290b2e1bb6255395ba9c532551c6dd50b293be076c612be66ea73d8ee152d02bad7a9c26816ccb8940acb12a8ed49875caa9ecb0e9b2c38735a960ec94f85e65d4b58761c2a73ac9436bb82b4d4e7c26a9c82f4b5ab3871a76ad036e76ea714c95470c69c0954e7bd849d5ad99ba9ce79
    rfl rfl

set_option maxRecDepth 6000 in
private def root97_35 : CheckedMod ctx97 4 17179869185 281466183864223 [35, 1] :=
  CheckedMod.packed 6 7 3
    0x1020d2891baa354dba56aba660ea95b4f535b5e2823554cdbeb9aa860fbaba5ea8b08d07d7c9cafdca61140ba5da76b7ee4a9d726aa54c8b075b41f5f4c92f4b61fab075a9730a567428f9a6c3f4576a6a2a1879fcdc0d46aa8ee42557089a7d4added571609ca2250ee55b697894ec4553682efe4e57ab6b089751ff5c52db4aefe99daf089aa5751ff43ac2b02efe5eb7d3683abc6aa9a361d36d0a2e49d53babbe75b0eb682eff56b49d5d47eab160733092b4e0ef569514cf526d5492b4d95250e6792b55754f05d5256ab4ec2e80de62236a0898ab077d10615536b0abaa76254ab7650c4a69d52b0ed5f04eb952ab516ae6dcd6b0bd15f958493c1bab2b66db7014715b336bbbe2497628adda79
    rfl rfl

set_option maxRecDepth 6000 in
private def root97_41 : CheckedMod ctx97 4 1099511627777 281449003995039 [41, 1] :=
  CheckedMod.packed 6 7 3
    0x102961b7060a2ecd9e542ec145e2c94b741644be0a3bc854b090e9ae2c1db52d5a2a6116811ad476411571a383b8fc1475bd04f8452c430381eb14c2cf656a3b169de6208acc1477e0a3a9baa7914c11c95d02e8d67e0a3bd75a2b9d95a4b9ebb1ae79d52a55aec9fe5d95258e78d758fa92d1c4bd6ee4658e23eb775c8b2b1f5bb699f0b128b493e0a45a950eba6cc14b4d47b33ac963e750e4aa996b9d4e86159b2c1e70375607d4a0a6c6ea9d4c0fec531c49407e42c6574a03f315c71411196234976563ea0cae7732b30bd71796b3d14a08b5d4b764ac2e9411762aa57c2e3f4f8335aca2398aea5a5491c84eb1d93aea1eb23d95ea6eec0fca5764a8227e4aec1752b65158fee1
    rfl rfl

set_option maxRecDepth 6000 in
private def root97_42 : CheckedMod ctx97 4 2199023255553 280349492367263 [42, 1] :=
  CheckedMod.packed 6 7 3
    0x812bd60b5afa95d3b08d4add812cfbaa5f5b54d4e480d652382499ff0a57ccfcc14a9b992bf3a9417b41647ca191a99fa9baf9a54b4ec88bff0ada3992a5c5856eccb42d494f811c1dad46b23044a351daef45f95a91609b505e8bfea6d3c1f8c2959a35429d76885a35a28516ac4c3e74270e1128ff6114cedc226d3b5b48beed7d48d1c13cd515de9c81abd17e4583aa573357a2ff626bd17e497d15bf2439a074e151d6e046feed6a22fc6589a451daef45ff242ca3048b08594653442d41244a835a477046ccd44b48a3b9aa94c1190bad54a61125023d676d86f893b8428c6129ad5ab773102d7c29a5adbeb7564d2cc437d6eca21bd1679
    rfl rfl

set_option maxRecDepth 6000 in
private def root97_48 : CheckedMod ctx97 4 140737488355329 278150469111711 [48, 1] :=
  CheckedMod.packed 6 7 3
    0x247d73ba59a27d777e10df749044fd0ef9d37d1b30773f15ef595bba089fa1d97a385b03f15743bed7a038e7c2b76a382f5bb15c2da1d87c6adb2af75743bdebcfba2ad7d29eed6bc1769961399e8a176c69dd2a27bba37e1897adda9c8f1d77c936163ddf9b0ae59256fcd84aa478d9b27a9379fe2dab3c267ab79d93c37cd5e81534deb273e07fcb2437e164ef4cff8ab5607e5b4c97d48bfa9be286d8d5cd9f11ca8df4c91c5eb86fba49628117fd8ae175f17c2d568aefc8cb65d85aaeacfa8e59eca2ba6ae2fb33ca6bb279aa9b6cca89feeae7bd1c0fae1
    rfl rfl

set_option maxRecDepth 6000 in
private def root97 : CheckedMod ctx97 5 1 281474976710655 [1] :=
  CheckedMod.branch 0 [14] rfl rfl
    (CheckedKids.cons (a := 6) rfl root97_6
      (CheckedKids.cons (a := 7) rfl root97_7
      (CheckedKids.cons (a := 13) rfl root97_13
      (CheckedKids.cons (a := 14) rfl root97_14
      (CheckedKids.cons (a := 20) rfl root97_20
      (CheckedKids.cons (a := 21) rfl root97_21
      (CheckedKids.cons (a := 27) rfl root97_27
      (CheckedKids.cons (a := 28) rfl root97_28
      (CheckedKids.cons (a := 34) rfl root97_34
      (CheckedKids.cons (a := 35) rfl root97_35
      (CheckedKids.cons (a := 41) rfl root97_41
      (CheckedKids.cons (a := 42) rfl root97_42
      (CheckedKids.cons (a := 48) rfl root97_48
      (CheckedKids.nil rfl))))))))))))))

private lemma lift_97 {a b c d e f : ℕ} (S : List ℕ)
    (h : checkLiftRows (buildSRows 97 14 6 a b c d e f S) = true) :
    OrbitGood 97 [a,b,c,d,e,f] :=
  orbitGood_of_checkLiftRows (by norm_num) (by omega) rfl rfl S h

private lemma horb_97_0 : OrbitGood 97 [1, 2, 3, 4, 5, 6] :=
  lift_97 [101, 292, 317, 121, 99, 248, 130, 163, 178, 136, 335, 267, 218, 311, 279, 309, 239, 19, 176, 276, 151, 199, 216, 118] rfl

private lemma horb_97_1 : OrbitGood 97 [1, 5, 6, 11, 16, 17] :=
  lift_97 [99, 177, 288, 220, 193, 122, 276, 166, 137, 163, 179, 290, 211, 143, 176, 113, 141, 128, 115, 158, 108, 3, 118, 103] rfl

private lemma horb_97_2 : OrbitGood 97 [1, 5, 6, 16, 17, 22] :=
  lift_97 [99, 281, 177, 193, 101, 258, 122, 179, 297, 173, 121, 276, 334, 309, 211, 267, 213, 113, 253, 142, 158, 164] rfl

private lemma horb_97_3 : OrbitGood 97 [1, 4, 6, 10, 11, 21] :=
  lift_97 [100, 254, 204, 331, 316, 202, 151, 177, 227, 108, 198, 240, 137, 248, 321, 157, 286, 328, 326, 232, 165, 243] rfl

private lemma horb_97_4 : OrbitGood 97 [1, 3, 4, 5, 20, 30] :=
  lift_97 [195, 313, 225, 288, 337, 199, 143, 146, 191, 151, 275, 183, 114, 233, 138, 323, 246, 282, 103, 157, 198, 107] rfl

private lemma horb_97_5 : OrbitGood 97 [1, 3, 4, 5, 7, 24] :=
  lift_97 [158, 116, 274, 247, 184, 255, 135, 220, 157, 200, 130, 115, 316, 163, 282, 103, 120, 107, 218, 314, 122, 99, 305] rfl

private lemma horb_97_6 : OrbitGood 97 [1, 3, 4, 30, 33, 34] :=
  lift_97 [151, 116, 299, 309, 157, 214, 316, 212, 216, 142, 248, 144, 122, 220, 150, 202, 99, 289, 139, 148, 102, 135] rfl

private lemma horb_97_7 : OrbitGood 97 [1, 20, 21, 35, 36, 41] :=
  lift_97 [120, 190, 106, 216, 313, 202, 209, 100, 162, 113, 267, 293, 219, 277, 272, 282, 123, 212, 1, 186, 101, 9] rfl

set_option maxRecDepth 16000 in
private lemma sieve_97 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 97 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 97 ≤ s * x i % (7 * 97) ∧ s * x i % (7 * 97) ≤ 6 * 97 := by
  refine prime_sieve_of_certs (p := 97) (m := 48) (depth := 6)
    (by norm_num) (by omega) rfl (by change 48 < 64; omega)
    bm_97 orbs_97 root97.cert hbm_97 root97.proper root97.checked ?_
  intro oi hoi
  have hbound : oi < 8 := by simpa [orbs_97] using hoi
  interval_cases oi
  exacts [horb_97_0, horb_97_1, horb_97_2, horb_97_3, horb_97_4, horb_97_5, horb_97_6, horb_97_7]


private def bm_101 : BMap :=
  .n (.n (.n (.n (.n (.n (.z) (.l 80421268525092)) (.n (.l 589547662743648) (.l 46901065236490))) (.n (.n (.l 844906092313601) (.l 145295141388816)) (.n (.l 600480200855944) (.z)))) (.n (.n (.n (.l 1055531429003271) (.l 160813390832676)) (.n (.l 617428946534928) (.z))) (.n (.n (.l 570659470279041) (.l 177367674822978)) (.n (.l 638303294596168) (.z))))) (.n (.n (.n (.n (.l 1117103813820543) (.l 2513169434916)) (.n (.l 581379798666288) (.l 178956970))) (.n (.n (.l 564875979654913) (.l 181463719151696)) (.n (.l 638009947244680) (.z)))) (.n (.n (.n (.l 844491502632963) (.l 158950575084692)) (.n (.l 599304910020888) (.z))) (.n (.n (.l 576247577993409) (.l 186939536315650)) (.n (.l 79792515387972) (.z)))))) (.n (.n (.n (.n (.n (.l 16383) (.l 321685535476004)) (.n (.l 214457125111840) (.l 5864056422570))) (.n (.n (.l 61602731658753) (.l 362909773941264)) (.n (.l 449187150334088) (.z)))) (.n (.n (.n (.l 8658662326275) (.l 291512921662596)) (.n (.l 145561013740304) (.z))) (.n (.n (.l 105969203855553) (.l 88133081924930)) (.n (.l 301422022304324) (.z))))) (.n (.n (.n (.n (.l 274609471503) (.l 321626785251620)) (.n (.l 147405528925744) (.z))) (.n (.n (.l 123386022200193) (.l 354614143887440)) (.n (.l 300244556596424) (.z)))) (.n (.n (.n (.l 32986355527683) (.l 290590009987728)) (.n (.l 150376504561944) (.z))) (.n (.n (.l 212768487125088) (.l 93461340574730)) (.n (.l 319172211413508) (.z))))))
private def orbs_101 : List (List ℕ) := [[1, 2, 3, 4, 5, 6], [1, 2, 3, 32, 34, 35], [1, 4, 5, 6, 7, 33], [1, 4, 5, 6, 16, 24], [1, 4, 5, 6, 14, 20], [1, 5, 6, 11, 16, 17], [1, 5, 6, 16, 17, 22], [1, 3, 4, 33, 36, 37], [1, 4, 6, 7, 10, 11], [1, 5, 7, 16, 42, 43], [1, 5, 16, 30, 31, 40], [1, 3, 4, 5, 7, 42], [1, 4, 6, 20, 48, 49], [1, 3, 4, 5, 7, 24], [1, 3, 4, 32, 33, 36], [1, 3, 4, 5, 7, 35], [1, 2, 19, 23, 40, 42], [1, 2, 30, 31, 32, 33], [1, 2, 18, 19, 40, 42], [1, 3, 4, 12, 36, 48], [1, 2, 10, 19, 40, 42], [1, 2, 5, 19, 40, 42]]
private def ctx101 : ModContext := ⟨101, 50, bm_101.get 0, orbs_101⟩

set_option maxRecDepth 8000 in
private lemma hbm_101 : checkBMapRange 101 50 bm_101 6 0 = true := rfl


set_option maxRecDepth 6000 in
private def root101_6 : CheckedMod ctx101 4 33 1125899906842623 [6, 1] :=
  CheckedMod.packed 6 7 5
    0x185af1ceedaf375fc2a9e88bdafe1653469ab5dd6edab5f3ab84d4d1ac79ba1af6bc6adf6bd457219a826dda1cd5bc6daee4d5bccf5de6cd755e39ad6d77157bb741357cf4dadd1e5bd59e6a68ced76b2f3745567a0dfc2c9e8ad504e54fb545ad7a67459fc2c9ed6b5ce60f51ae62a5d2561c55ead7ed4f62b4bee60f51dd69fb70727cedaf9b36e06f3f85b3d7d9ba74adab9c9edb3934eb36e0e4fde6a737edc1c9ebaad33576af9865e36ab65f5707bd04486d6096be83aafb58a2d97ceadadd1966aebe9aa7cc3575b4d53e6efb5faa9a35adaa73dcd5afb747758a686aad41df63cc515a5ec96f7a8d32cb9b575765ebd3d5a4a599a617569ebbd7aadd346510adb68ec9ab6ae6e8eeb14d0edbe65b0795c90f62cd9ccb3eab76659b3a9e5a66296fd4cb12deacf9fc253b30725bdfa7d52ad360ad3ad9969efc15cfb139db65277d8c5b3533fc2d59fbd5a7373ab4b7d6aed61b7b3ee3c7636f3b5960eb71f96f628f2bf7e135346aedb1ba238fb6f511f956998a68cabd636c53459a7595c23ad2c754d5b56acaf66758eab5a9a7595eecea9cd5cf82b5d9ab5eda55d75afaeb52ae7579e9472675f5eda7b4e4e784ceb4e3f4fc1ab96ae6b67569e3c2d2eb1bcb4d7ab6aaeebd69a9d2d779df392b74f7bf5a7a73bab55e6d77fb6f2d7577cf9b85a5a9375a995a6b37aa6ad24ddd7ab4d19065da4ea59d69b569efccb5f3ab4d99d5d66f0573abacde11c7703966a9d5afc3d73557b53ad9c61b757bd5c620520e3a53b8c58eaf7f99c9cd581c59536a65a771b57b00d932a764aa9d534e75cb358eceaf61d58d87273a97ae65a757e0d5eab587b1d58e67d63726a9d7ed5bcb5b2c3d6adaeae5998597d2d6cb0f5ab6b1d71961f5f38cb0edd6ada5b98366b62d5ed55b0753af9caf595dccb1e5756375c254666da8e56563725aabb595bd5338f232e3a75b939cd2bef3ae4fe67e59d2d79db27abdab4eeb5ed96669bd6b0d1e0bdb3356faa6bb071bcc5f69b365a69217b931b2c2f325d62f6cd6faaead871bd834c9d95b0d32badeba9c3bafb6ba975bdebac72b17b4caeb796bb4eeaea3b2ba8d006e9663b2eb65aab9bcade153575b5ccb73a1b18273079ab2d63dce3cd592b19f71b65a7acc522622eb4585ce3acb56fb9e68dd6da37ee6da66bce366602502e36583d73ae36c775a6cf079d71a65bf7bae1bf6dd63ceb9f06993c1fbcee6af658a40363a430373ce9880dd2be61440036dd61bd2dd6bf63bed6da76c658aa1
    rfl rfl

set_option maxRecDepth 6000 in
private def root101_7 : CheckedMod ctx101 4 65 1125899906842591 [7, 1] :=
  CheckedMod.packed 6 7 5
    0x9e18127f2532d3df129216a04b0be2cc2d3c18c696bda8d84a08b414357b070611e515a54ca26a5109cd43194366c244d8ca1c95109cd43194356954cb14a3ccbe9e29311e9542c729134b07fdccb06adcb4f9609788cd9293c0b25998ef9d6814d92ea1caa630e4951da955c5265578f1954eb4cae4d4696481959ca04581bd9c4e1ca0c63b45ea4ab4f062947d988a949aa329a2e9d111cf735431945df8156923655cae6928fa793069a519cd93094764c1236a89b27f04bdcd513e5825a19b04a3ca2b2511a5949288d2ca30d5d4429659595739a9b9a8ead2353314479599a39584e181a4bd2c6294720a6ec9a4a3b32b7cb0e49656fc1f8724b3385e70b2c5f15955a4d656f3ca996f4aca9b0724cb3ec6497670c8d6a55658ca2efc311bc0ab4a4734b2434a5174f0a6562f852ca2ecce91bf22f82556c6e56791ad4cd91b38646b538650da5f597cb06b40ae471aa96195ba75b18d2cb271a47741246935cac13c6975718539306b28d2f24145eb4596c1aa214a2cb27734784b4c48a434af835179d395749e048e4656ba74b2f22911dd0a6a41125d9be85a1822cb04bcb23f824c53a1c569e08d2d24b0d0d60969e885fbf04b2d3c725f835b19136258d2d4b4b9b1460d473add4812368152948e58688278d2f7a784b2314b51a5e9617966862d24abb09c10ec589a4be287292ae77c94e2ac197a57be2864122e69c121e336524ac2fd9a723c5380d4ca6c69824f72b49a6c2e78dcadf4b1978a0ca1734a9612314e56348d5bd2396f8e6c604ba92a47848d5cc4a9755460efc248d8812f1b4ca6975f2a695619563c2f9334ab26a418ab4b2c755348ee8248d148159298d2e9e12c97e2c531a5e688ae6a6862aa4ad3e9c10e65fa1a9a2876302a7032d1a8caafc0d65d382551f99ad3d111dca2a774509aca2b14353c7239eecb159f83e344ea26334069cca658bf0766e58ee6b23556b93694cbc50650b9689d3920c729062954d838e7926c2863c722e77ad25ca2f8f956bf09d3632b0266fd0c1ad7e11c09b1e59d33ba58cd6ba75658d3ea491ab2debe81fc4d6b959e04f1f72899cb1ab240a27f0c64620513a89
    rfl rfl

set_option maxRecDepth 6000 in
private def root101_13 : CheckedMod ctx101 4 4097 1125899906842527 [13, 1] :=
  CheckedMod.packed 6 7 5
    0x6111256b4a64e45f26dd3521cb0adc77c6d286b4ae1e49476b54b9f28f1b6b75cd6a519b78c6a456b6a9b5d722acc44eb746515c65b146ea8b598a51bb955b04a3a2c6ddcaa8be29650ad2a9b1b523a1ab726d54b9e0d92ac76ad928dd89766868ec6a3a16954edd94469472c48e88d23cadc634ab2d466cb519cb638ddb8c7ea392569d3824edb945e455d36a4a6da328bb49426938a9bae44dc74b2b5c763b45b11c295b1c55271d3a7049aa1c77b2d506e536ab960978d5b61c9c8a92bb74a46b49952ed8974dba0f26dd35a1caba2a7237646d3b9b8d2b2894d852b519b6ae269d8dab4e31f6da8cf275a4a3b8d163ad251db5b5b04a2cb494cb6250e5b05a2356458d9aa269c291db0d2ca5545e4a6a386da6c4aa8bb956513af1c298f2ab5b1a595515c29b634b2d85369ab8634d56c7d6c1234f0c5271dabc94e0d3b6c6965576e8ca16ac4b294426dd18650d6f0a2c4b28732dd0d53625935b234d6c8d01d396c365348ddb127160d52ed89596870e8a7139296ebb714bb72586d2d4498db67adca1bb568f498634250db9369236da4d64ae19696a34ba6d246a4b2538e0976d69296a34b5984693aa4cadc538b376d59430c595ca43b6baa45328bd6a6395b4c5ab55bcada62ca64523309aada99435d6e2357175b89c87a6ee36d7955a99316e2aeab7287b2ad2d25196e3a9ab12cccb51a7836a574d5ec6e3570a52d5d44a2b5d35566948d48f176ca52f8ba9d95d496c5b74f09236dab1df8354d8ed4956eb7288b2b734ae46e511656d89384d65723ad68a1caa6ab71395d99466c395469956bb3aab446de359b8a44b635c3da6623a1984d36e2671b61edd789b89a95a4aca6a578e5d366b35655224d987d96e50bc2c5a54530964b6ac9e344b25b9b51c3c5b52444d4b2472b6b486ac78a6b4b276e590e8c144d6964f850dbb639266615954ce375339558d675b4faadd8eb9231b152d38f06ed4eaaee26ae161c6b3a6a60ac78d8efb5c564c708e5513e89
    rfl rfl

set_option maxRecDepth 6000 in
private def root101_14 : CheckedMod ctx101 4 8193 1125899906838431 [14, 1] :=
  CheckedMod.packed 6 7 5
    0x630df3c1307ae9e08ba709daca70dd3bdf1a66c20985a9c77cf06a937b1661bee9e0f382f4e4f3099d2fbc784e9bef56a34dec2783438d2c4117aa034f1c2782a314075457438e1076a28e962783518e0f5d3c15f612871be3d1248cd8de9e7417d844ed6127e645bf350c5b1a49e4a26ce05d24c9a5218af493efa98c36b69e62250df6a13687c5fa8e86226aaaf0ed44d9bf7db8c51b7eabe34dbd8cf7c711c67bd38f3e953322de6a74cd98a3493b0a974f7a49e9ae8717db4f28bc33e34d599c613bee7b18a36fd57c69b627bdf822894476bf7c55569264d84ad6a3899ea8f43501b095f1c154b6a362e68e78ae6aaac4f6af7bf065114aa4ba7be28eb16df3dcd55998aa81b094276e2a350d49e5ed6e86b4ec3cfb76af9889baad4a1ca2371ac1bf6c46d5ca2f157d76ed51a87256d46f633dcc5abf7d445a479f6daaadd0b5536e2826c127b50dc06fb17c5058a8c1146d1a187adb4cd023f8536c6941d14f0b5b8dec8a501ccc251414c18a1a26ca67db8a0a9dad9b0ca269516e09a2df8efa1e4d9892620ecb091daca2f31025f0a26a548a0d335853546a180d98b1b54860ecbd8da9550665185882514c2cb0d251550749b8e2bda8722ca54b7135929ee34527a7b9b8bb7154943118e23bee6998aa6ca2946dc59349a36daa527ef87a4fbc69a519a68a5525cf26fb2955d14de7db6aad742d54e9c6149e8bb291a2bb093d689f13b98be7c6947df3dccb09239f5d13be3899c6947b0cdd7c2923a7c6f8e9612c9b311dca27162cc3dec594d2851b3a8ddcbe18e4d8c4d352f399fbd4c6d0f2e78276bef30bf79fbcd3c1eb67bd8f1bd79a783d03f7b1debaf393b9ae78df5ef6fc13dd6b78e5132b6380ed81f792751381eabb101a8fae9b103defbb09e0c5ea81
    rfl rfl

set_option maxRecDepth 6000 in
private def root101_20 : CheckedMod ctx101 4 524289 1125899906830239 [20, 1] :=
  CheckedMod.packed 6 7 5
    0x6133763b118a03755be782e3344de10a7ab8e18e58d55c91bd539576d582ae9d6765754f05a63c2174ec75bc20b5ab84d7cf0555caa55e783555944c3554f657dc557395ab1c59583e0aaf3ad557918a0386c71897083a6c576392ab84f074b19acbea5b22ad677a48a78b75f4d5acd869275c56bf322d9b9635154da7da76c71b952561c4942ed5657d66ea75cb2bb32d158e46d7893b168722dccbc55b9994626ec35a29acaedf3934dd869df3c4b571a5cea4ac3bdcb175aa4d5678a6dd7656916cd24536aa6ebf0b9656d276a39e554d78b096aa92359cb3a2bb15c1d855c7576abcabab9b4eaf7ab5c1e7bcb095561c9efec2ad1c4bb92e1535e781c362baa55dd73a33c068c501a52cf5c5541ef69cae2aa0a9c183089aa8a478c49356584f0852c5db54b09ced426bcb8c29569d2ae056a74e545aaa7c5df84b11e0aa470cb5449545aa8f069d385b5e7a9a77b0d5468c2bcad553f5e096a245aa8e56d5349795aaab08b470c4d9b18ba70a2dbad5ace0ad86dab82694b677184cd889c357049caeaac2669c057b1627058924cf056562c713f822d9a52e08aadd7f056c372557045b4fdead8784cc5ead95f455acf04567156ebf039656e049a39a269246bae2b1258359c765996470cb4294aed8d67a38602c5d7188aa83acab472ad0ccd2b074a259d730573ae162e3b625541f0b1a4a2aa0a9c4954b4452955ae3702eaa4733ad2692b5f5da4cd16da4ea756e8b551b6ba71352d5d26eb349bacd575799baabe4a2eb509a32ba6d3689c57bad4b0a3e55aaade363912e8a5ac9c9376cc62467eeb089df3390a26eb90a357c5d4d8852c9bab9d9138edeba3dcb1233c099348e2613491b0a6e9df138eaf418031525c8582f71132604912b1cc6f5d247df8b09d8ea5a29ac33602e089c28b184c78228533b317214ebae158e944e58edf0a3e74a145d8e4e9ab02d9755c39d85e675c4faeacf2deeb9b15db395d5715f06fcd2e162ae37a76173be7b1d72b0eac7030aac93e18aabbab7be575b4c1bb1d72d93cc74b73aae9a73d8704d3caad8ef5af9a09db56c75ce81
    rfl rfl

set_option maxRecDepth 6000 in
private def root101_21 : CheckedMod ctx101 4 1048577 1125899906305951 [21, 1] :=
  CheckedMod.packed 6 7 5
    0x2d6e3bdfca0ccdb1e5246e8b59823cbbeddb4d991c643a1ba7192d92634b2ac155ca35ae8bbd92b048e5717b29832b43c6ae2f1c6b2b63d5cc6038dc6974b1c5ae6aa83b55406f658bf4d507ba98f2b1c796560f1db4499451a8edb1b7322a486d556c8b56a425236cecc648dba8a991ad5646d2ab62a47977d48ceda243aa88edb1493b8b6523c6aa64ca38fe478b8b36fa9976a4b1971b5b254c86d9afa961c74d8a495e65cb29c548f293d12d59471752d7e08ac973594706564b65a9fcb292ae6d2921a5940ef49c35548cee554724ad38aa925b1e5541dbb54baac9ed52793e5462a64fd694a9eca5d228f6528b577e5524cd5ad9a2d54774b53525b92b546aacb2afbd8a99496c796b68472d6c7064fca65b1e4652b29a1ecbdadc06cab0376bd97be36d57a07f22b3c6aad1b6e50f7b528cd96e0346c4ad6e383dead86922daae59977e87ad6e3caa89406f256b50566e48d4c6a66c952f652a5b72506b6c7254a292c86e5d4c96d507594b4d96a87acb64eb3d73924656a8e9a2c79aaa0f734e50f5895b541d64973bb249e5ec791375479256e7ef96aa72ccb48cb55296bdf58d956f7d67aae39ad2d91b2b2a7736fcab2b9765a78df6ee69e8f2ebd29472d595c6f7e8a64cb5aa531e52ca54b577dec952ce28c8f65dfa2da6393594646cdce50fa99746e70d166334aec59b6393b34e2922a659e8e4c9dcdad4472c9ad6ee95c8adf2aeb3ef651e90d67e87ad8e4eaa91cb245567cd75a07deabaae1b6b5c78a9736ad8e782d6e8916b9f71ee81
    rfl rfl

set_option maxRecDepth 6000 in
private def root101_26 : CheckedMod ctx101 4 33554433 1125899905257375 [26, 1] :=
  CheckedMod.packed 6 7 5
    0x18c0c24f4bada2062a7b5ca5b4411246e38a66ae7ae2ac07155050f590a55c2c6072ad11e32e115d584625915aa236a862ac568bcac54e5d14198c6a89ab9ec8ab01a34406c237430585544d68b1c2aa1ef4c173ce684ac4a55319a1f3424e589298cd0f6ad54e6c2cb6836b180d6565b6aa20ee2541b56aaca5441d95a537165284b566b19a883c3016295aacd0c1e8560386024a6a2182bc54a31a4a27123854c527aa2cbc78a48bd2586425944b146193d8d546e58ce2954f7a7145499abb34ca26b28f1c36338c553deeaa479ccc486e2d25515599b6a7a4b6526acab48f562a90f0b19349571866193d94c86e590b3148f7b2555c5a47b614db2d5132b48f76125a5c268b4d1139650931345e95a239685a96208bb8ac0c232931045519623a5688e6822692d31dae33025b4ab84c941d94a0346661282bc6cc629709a1cd5909a2c298c5343f1a4adb29a98962f2a2c1b4aa2c292c5e688aca515259a2f73555b4e13652160ca2dc455347098ecb95851c26ef181c90f1b68a64b8da9510c8c6494b65a2183256386d294d8e4327b14a29731c3030cb0d26bc2fc294241472c254a509d5dc1dd1dcab134b252c35872435a548e0c5c6255a4e94b09c16c32a94c9f062991ab6ad7590459ab9c559822d6c257516c3155a584e084ac6a85a0b61f2b2a9d8a4c6d33028ad51688ee515373159456287e32dd6a38b5c6ce36ad74d07b2e80d6b6e994815ee332cc8ec2d4c47c3438a1d12b8d29341e68a181e30552ad1899ac24b61d54ac3924506470b1c921834d2ac6944b4c8cb0fb1284e661c9122671911b61e95529b0cc87725848903536164b275b1c229a0461964f4a36ab862ce5a960d4a6d658b6514d56e2c6a5a60ee4aca29c58e8b4c1dc95155b8b1d46ac3a5464d2a306ae599f3c372ab1dcd326952ab572ccf46e58ed4b0a55b1cf4da91da8d8745d5536a5677316586e9
    rfl rfl

set_option maxRecDepth 6000 in
private def root101_27 : CheckedMod ctx101 4 67108865 1125899871702943 [27, 1] :=
  CheckedMod.packed 6 7 5
    0x13c184394be19f0822b840a39ac3cabb24ba783d73368c93c195c9186fba6c2783ab0138bc0792ae4f05560286c72782aa8ce6ad6c1e14433b15d9e54d17303af29f082ab01555d90dd3c1df5e1372b62782b19595b8add84f074b2ad8764d65e9475659b46636ec84d872c9a36eaf4395d8dc72657272cae49954eb965751499724cabd94857d4fb7665277d990dcb21ca4afb761cee593368c3d48f291cb2bb04f7c794454c8df8efaf2aacee1c63aec12974ee3ebb1d956b3ba781572bcbc8e2b841557925603ba791f82aafb12655b85bc8d58529ea6f2eba991bf864772eed18579745b5cd46d73c1f6d762dca646da991dd0beab75e5d192b38544aa4755acdf454864aabe8a921bea5668c321cf0c955758932addeab10652c71baf29458e3f7d79646c70d5b3071bb85eab2c595e466acd19a03455acdf815b2ba960dc0ab8c65657d186f4b235ef48c58665723455bee4b2aba4dd668b6ae55d9977d16f2af3e8e4732efdf1e55f4916d58f2af42fcf7dd1b75655f52c9cd186662e727f438bbec5f3e6687e662f9f205ccea4ca5895d7bec33e875cb98be7c8b97437b2c686c75c5dfbf4c93e70a574d3d8ef7d274e1a2662771df9191cb14824f738fd1247989a7c24b1ccc36e9cf849436bbfef7cae9dd997bdfeab921aeadd036e3bdf626be7b1dcab939d0c5d7cf608db9ec71da81
    rfl rfl

set_option maxRecDepth 6000 in
private def root101_33 : CheckedMod ctx101 4 4294967297 1125899804594079 [33, 1] :=
  CheckedMod.packed 6 7 5
    0x12469e56613ebde4e1cac835504395b1eb13c2081c600d3c2d9a2f2f3e0dbbd97918539e0d6e13c0f29d337115e0479a9e04ec2d2cf593c19ab13c2081070b0f1e50a6c4151a56310663078e7718869796f534f2784f06b18853c2782b6d5a793b6b49dca662c76d5b309e50db1b69db1388bab1c90b7538eade4caa6da753d0d8d5aeac9d532a567a393c8a52b3d9a9219969948e58f45114cd9a5a45b593f3536650c8d3cb27d9bf235ddbe3cab8bb47854bb4c56b2220652770d97148276b2e8c901d4e486a391c905b678e4821c0a96ce6c2f6a8d5597ca48ef62782badaf0e5229aa9d747285ace02f3b09af942eb5400edc8a792d872ac3ad1b6a34783ca48d55e484f0457511852439d491186dabba680d6cf91b0bbd6d5949ed45a854ca4ab369c7946164e0ca477b2c39065a205845b3b5ec1bcae0e58c3d6a7af459361959eb6b0dac77b8c1e0db8f2d58c664e3381378c61a0b533463b5e4eb29e102cf5adc79745669e4d7cb348a677b4b3a9af975dbc93ab3cd4d7cf9d65a36dd69e4eaeb32db5115de36065a14cef756463793eea6f1c33a671a309a33c6f27676e3c9df3c94d993ba9b544e3c9dd6cf1a6f4523b6f6274f32a2673a8e4296c29a995bed84d99233b2691186a6c6468b2c536a9977a48f273daf26ec8e78145ad7b292477ce9bdaf9dd4de93a65638d9aca40ddb3a7d85db381758e36dc916b6493c76bc9ec1d613681
    rfl rfl

set_option maxRecDepth 6000 in
private def root101_34 : CheckedMod ctx101 4 8589934593 1125895509626783 [34, 1] :=
  CheckedMod.packed 6 7 5
    0xcb0460c624f5195abc528cad5e298264a4d73582687c13472422c9c4839b0c978e24f51946bc525c5da325e2d360ea773e86754a1049b07f242ac9c4836a05e8c728f58a2ecac8659a5f236949714a25b545f1cbad4206ce344ab21979a350e76669633b65a2342cca4b42f1a1af8f241d8b6472ad42195b96a10ca5b73ab3e8659a4d63b655a8bdf43defa66d5d7be85462c9077beb449cb1c656bd0cb4b7e469ad7a1957836839722c257cc2070c8a2b657f2b42702784451c7226e2c81e0b5f1216240acb5f953890f8332acfde9c5921ec9a989098af2d934686c1a5ed9638b5a8ca6fdcbdb8cb1795a40f0c534657d0f82f6b49a2868d389078e4a449c8f22b28994b63cbbb6479273147235ddc8d4c9f6bbb6459289ea5c88dd7148e9c62e8b389aecc4775f6c6ce3177eda728d4671893f6acecae5efe5207cd75a6b65b9fee5131d8e4ab4d5c96ebdf8eaf29a96cabbf71a1f3516b689af7fdce28ba4c1c6a3a77e142d738ef38370359f28287cd4757a1fb64b19e18db32f2add32edad452bf96bb18e58907f231c478631a11571d2bdf2c658e0baf7fa38646e2281d97dd921608a3caf7d0b59
    rfl rfl

set_option maxRecDepth 6000 in
private def root101_40 : CheckedMod ctx101 4 549755813889 1125886919692191 [40, 1] :=
  CheckedMod.packed 6 7 5
    0x5b213b3ab6c96a4dd6ed97ce9b72446280e9c724559e0eea2ab724f06c64b5b7d5bee9e0f8cb54f04a1a5674b9a6274ed8c626b455518b13f5608aaa564f62d59025cfe58c4c41e5aa95a2c5362783d19378ab6ad9a91b4f2896cab6ed98a6c6932a9b753c73f6ba7458edb5449fb587568b14eb1865395954e6dd4b5f3d745a9158f2aa9593b53699b52376538a7ee6a43aa26eec645bb56378a5cfb68e58c9e79295a2c53b434c652496a6a7622b2b474452dd3b597b6280eea22b6a824eedd6d504f26bf2a9882792d0c4f55b235a8bb162791bced4d4ec658eb5d88e8aa23ba8b6a92a33c86ed16cb54f2795b6aeab2b589e4f95b2ab04bdf6f2b138b3f4446dd0c3f94b175ad80d3b727e0aaacf9df65ac2ab45d405654915983551a6246d85568aa2da743e74c0f9a29d0dc17bfd561334695ad6d5cbc0c271359a4cee5aac9a4e2f7aca9cb92b7cf51953345674d695d4f2b7d32a68ecb55f127979dd88ef9ea6d6762f73511acd552c5566933baf9d56eacbbeecab349c56316fc6c3801901a81a272b6f9eccadf6d1923b6d39276f7ca7ba8b647f2f8bb4313defe46774ef9e8769c62e8e311e28c874028c911dd7db8c567b323baf9d14d8cbd2fc99629c5609133bafb569184fdf3daacb2f9ee6d38b3aab13defe5b17cd6827361559dc687fb6b5c6b40c1c0dc877636b12ad27b9d55b7ef827613e81
    rfl rfl

set_option maxRecDepth 6000 in
private def root101_41 : CheckedMod ctx101 4 1099511627777 1125337163878303 [41, 1] :=
  CheckedMod.packed 6 7 5
    0x9e3c95424d9491c526c10ca74ddcc2713ad89a291f893531da946ae50cdd3c9d86694250e4913a9b4a389c763eac9946d4d138ef6635724a5b5e0e4793b9a71f3b9a7189e38bab43e774eab8edae4572c128e271deae56b49c5d0ca67e5cd5aeab93f92c109d3c9dcaa519dd3aae3b6399fc9571da95b5b13be866987cd362b5dfa9b15bf2471740dab63427b0e09db5c686c124eb4b5262b7287fb49266bc291b50be69c35aefd91741f6d27121946ad661550cb5ad2683f2666d853c9fd72159b91210d756edc7cae9d335687cdcba6a1fb5e483eed49cc2b621d3455b92465271048665dab6343c712584ce57a35e63b9984d2ba19aba844497782f19b2842c576e91c8709abad3082a892b9309d41548dc415ca7a83959e095abd750b574eb973591db72076b2e5cc64879d362b6f1
    rfl rfl

set_option maxRecDepth 6000 in
private def root101_47 : CheckedMod ctx101 4 70368744177665 1124237652250527 [47, 1] :=
  CheckedMod.packed 6 7 5
    0x2f3627163236e6c3286a97450ba752f09a763b243709d3c6ca9bd2e2ecf6650c9537d3c4a89624f1b2af39b12ae784ab389fb214622cb0961c7c554b64e9c3b0a935a5c61aaa516324caab164e2c73ada671cca64c270f7ec6ea9325314a1f3dcdc494ca19aa59b4f44a6332d198b13b32527c6a5bbeddd9498c393c5285e52ba6ae524b15565ca3924f5651c912c175258e4cfcaa1b32c46adca64fcb17495c8e76123b996144b2abd514b1e4a49686e7ca4971d0e4a4b8c75288d284ae51d8aa4a1f72551c52d494358c24ab2525c5287d12a46cab2a5159b04d69728f459614252bfb2962361394d5653962ac2ab36947164df48db6539530a1f4a5acaca9a763782b925ec7e3ca6c169624bc495d95515952c9b89a51e4dc2617db25d39526eaab4c713309beb4d3aacc3df5e138d9a8dd5aa9e28f2f744ec28b3b52714297b9b96aca14ad136469271338d9269d8ca32a646fc991cf3258e553b1239235138a14ba76247246a27142978d9531893632852f8aeaa698b6e9b6ace9bb6653136e35545a5c7a6a486b2edc725b9655348db9dd4eaafa67762a3edce9f5e458e5916c585dbf6292c93c69ec1d613681
    rfl rfl

set_option maxRecDepth 6000 in
private def root101_48 : CheckedMod ctx101 4 140737488355329 1053868908072863 [48, 1] :=
  CheckedMod.packed 6 7 5
    0x24a4478a57b1929174b15328e42c258e51bbadca1498bdfc20edc455e4a2cdc4ef7eb8db89c76de9446a656b915ca3b5c9e5b1e4eb91896334988f276a994eedf2c5985256af7ddcfc4e3ad64b23b56c5282e295b3a1947b1823c9d8b38f9a5842e6483fd674a1812ad6c9de86109e2d536c683fdfadc75defcb0d73161036af48e05b1b52ac413b92defe5b18609d8af252c2c4e85efb95f69688ed432722ab5b3b88650eca12831950ca1afc0d2078a8f9cb8be857715a751b81fd143920fb95db6b89b82631a5136e57966a14a296bd7dad471215e73148edbd8c624a1f7db19cab636b71c1d04b196262085cafced3677ad9375d9d8bf2c65b5952b5b85ee57e2867aca6054b673928aa8a2842d24909edae831cedd669368313b95fc316f2610be772bef1
    rfl rfl

set_option maxRecDepth 6000 in
private def root101 : CheckedMod ctx101 5 1 1125899906842623 [1] :=
  CheckedMod.branch 0 [15] rfl rfl
    (CheckedKids.cons (a := 6) rfl root101_6
      (CheckedKids.cons (a := 7) rfl root101_7
      (CheckedKids.cons (a := 13) rfl root101_13
      (CheckedKids.cons (a := 14) rfl root101_14
      (CheckedKids.cons (a := 20) rfl root101_20
      (CheckedKids.cons (a := 21) rfl root101_21
      (CheckedKids.cons (a := 26) rfl root101_26
      (CheckedKids.cons (a := 27) rfl root101_27
      (CheckedKids.cons (a := 33) rfl root101_33
      (CheckedKids.cons (a := 34) rfl root101_34
      (CheckedKids.cons (a := 40) rfl root101_40
      (CheckedKids.cons (a := 41) rfl root101_41
      (CheckedKids.cons (a := 47) rfl root101_47
      (CheckedKids.cons (a := 48) rfl root101_48
      (CheckedKids.nil rfl)))))))))))))))

private lemma lift_101 {a b c d e f : ℕ} (S : List ℕ)
    (h : checkLiftRows (buildSRows 101 29 5 a b c d e f S) = true) :
    OrbitGood 101 [a,b,c,d,e,f] :=
  orbitGood_of_checkLiftRows (by norm_num) (by omega) rfl rfl S h

private lemma horb_101_0 : OrbitGood 101 [1, 2, 3, 4, 5, 6] :=
  lift_101 [103, 307, 330, 120, 264, 102, 169, 156, 325, 208, 221, 145, 206, 347, 284, 234, 249, 348, 20, 185, 204, 342, 128, 137] rfl

private lemma horb_101_1 : OrbitGood 101 [1, 2, 3, 32, 34, 35] :=
  lift_101 [103, 213, 349, 339, 351, 299, 155, 249, 321, 110, 204, 187, 264, 138, 167, 136, 250, 323, 11, 205, 109, 111, 5, 108] rfl

private lemma horb_101_2 : OrbitGood 101 [1, 4, 5, 6, 7, 33] :=
  lift_101 [130, 165, 214, 318, 135, 163, 353, 283, 233, 116, 152, 201, 117, 264, 260, 269, 160, 342, 337, 97, 230, 177] rfl

private lemma horb_101_3 : OrbitGood 101 [1, 4, 5, 6, 16, 24] :=
  lift_101 [130, 163, 304, 207, 158, 114, 208, 226, 166, 295, 204, 194, 225, 288, 309, 233, 179, 290, 339, 272, 107, 135] rfl

private lemma horb_101_4 : OrbitGood 101 [1, 4, 5, 6, 14, 20] :=
  lift_101 [130, 172, 304, 214, 169, 160, 228, 305, 290, 187, 318, 102, 213, 339, 276, 333, 232, 261, 249, 122, 120, 136] rfl

private lemma horb_101_5 : OrbitGood 101 [1, 5, 6, 11, 16, 17] :=
  lift_101 [102, 183, 297, 298, 250, 137, 163, 229, 269, 306, 121, 159, 307, 107, 103, 191, 316, 106, 142, 11, 146, 157] rfl

private lemma horb_101_6 : OrbitGood 101 [1, 5, 6, 16, 17, 22] :=
  lift_101 [102, 291, 305, 332, 277, 221, 130, 116, 326, 311, 103, 148, 237, 290, 190, 269, 108, 310, 124, 183, 242] rfl

private lemma horb_101_7 : OrbitGood 101 [1, 3, 4, 33, 36, 37] :=
  lift_101 [156, 207, 148, 211, 102, 163, 120, 155, 249, 234, 221, 113, 295, 172, 124, 111, 235, 146, 349, 326, 4, 106] rfl

private lemma horb_101_8 : OrbitGood 101 [1, 4, 6, 7, 10, 11] :=
  lift_101 [106, 184, 149, 257, 221, 128, 193, 172, 144, 163, 269, 227, 270, 131, 313, 158, 351, 173, 255, 148, 102] rfl

private lemma horb_101_9 : OrbitGood 101 [1, 5, 7, 16, 42, 43] :=
  lift_101 [128, 184, 162, 311, 278, 334, 109, 176, 330, 236, 267, 155, 141, 220, 142, 246, 179, 218, 131, 325, 327, 106] rfl

private lemma horb_101_10 : OrbitGood 101 [1, 5, 16, 30, 31, 40] :=
  lift_101 [102, 316, 256, 270, 117, 339, 131, 159, 327, 226, 127, 232, 337, 155, 332, 167, 222, 255, 282, 138, 325, 8, 104] rfl

private lemma horb_101_11 : OrbitGood 101 [1, 3, 4, 5, 7, 42] :=
  lift_101 [156, 249, 221, 148, 190, 346, 240, 116, 328, 208, 281, 144, 241, 136, 257, 121, 162, 212, 117, 152, 109, 1] rfl

private lemma horb_101_12 : OrbitGood 101 [1, 4, 6, 20, 48, 49] :=
  lift_101 [106, 194, 325, 193, 107, 158, 173, 270, 283, 326, 227, 102, 302, 337, 163, 328, 225, 184, 233, 149, 138, 12] rfl

private lemma horb_101_13 : OrbitGood 101 [1, 3, 4, 5, 7, 24] :=
  lift_101 [163, 121, 284, 260, 141, 190, 264, 339, 207, 219, 135, 117, 337, 113, 326, 236, 302, 102, 162, 107, 208, 319, 120] rfl

private lemma horb_101_14 : OrbitGood 101 [1, 3, 4, 32, 33, 36] :=
  lift_101 [156, 121, 319, 214, 335, 219, 222, 302, 295, 204, 346, 110, 344, 163, 179, 241, 113, 102, 149, 74, 144, 254] rfl

private lemma horb_101_15 : OrbitGood 101 [1, 3, 4, 5, 7, 35] :=
  lift_101 [156, 221, 256, 347, 284, 172, 307, 228, 116, 129, 206, 178, 128, 159, 246, 148, 184, 302, 127, 9, 118, 113, 2, 104] rfl

private lemma horb_101_16 : OrbitGood 101 [1, 2, 19, 23, 40, 42] :=
  lift_101 [102, 311, 290, 158, 318, 179, 130, 256, 277, 332, 151, 263, 304, 144, 207, 244, 142, 325, 333, 104] rfl

private lemma horb_101_17 : OrbitGood 101 [1, 2, 30, 31, 32, 33] :=
  lift_101 [102, 285, 299, 325, 353, 103, 256, 309, 321, 249, 104, 184, 314, 268, 307, 316, 110, 108, 145, 115, 340, 4] rfl

private lemma horb_101_18 : OrbitGood 101 [1, 2, 18, 19, 40, 42] :=
  lift_101 [109, 117, 290, 165, 228, 349, 285, 111, 351, 353, 207, 170, 309, 176, 337, 122, 128, 292, 173, 120, 115, 284] rfl

private lemma horb_101_19 : OrbitGood 101 [1, 3, 4, 12, 36, 48] :=
  lift_101 [156, 221, 305, 263, 159, 141, 232, 117, 132, 233, 111, 109, 249, 120, 183, 104, 155, 165, 107, 260, 128, 108] rfl

private lemma horb_101_20 : OrbitGood 101 [1, 2, 10, 19, 40, 42] :=
  lift_101 [110, 179, 321, 207, 332, 206, 353, 263, 255, 227, 102, 121, 291, 123, 314, 221, 106, 319, 109, 169] rfl

private lemma horb_101_21 : OrbitGood 101 [1, 2, 5, 19, 40, 42] :=
  lift_101 [102, 297, 316, 207, 337, 141, 255, 342, 146, 249, 288, 349, 346, 145, 162, 159, 108, 321, 262, 309, 345] rfl

set_option maxRecDepth 16000 in
private lemma sieve_101 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 101 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 101 ≤ s * x i % (7 * 101) ∧ s * x i % (7 * 101) ≤ 6 * 101 := by
  refine prime_sieve_of_certs (p := 101) (m := 50) (depth := 6)
    (by norm_num) (by omega) rfl (by change 50 < 64; omega)
    bm_101 orbs_101 root101.cert hbm_101 root101.proper root101.checked ?_
  intro oi hoi
  have hbound : oi < 22 := by simpa [orbs_101] using hoi
  interval_cases oi
  exacts [horb_101_0, horb_101_1, horb_101_2, horb_101_3, horb_101_4, horb_101_5, horb_101_6, horb_101_7, horb_101_8, horb_101_9, horb_101_10, horb_101_11, horb_101_12, horb_101_13, horb_101_14, horb_101_15, horb_101_16, horb_101_17, horb_101_18, horb_101_19, horb_101_20, horb_101_21]


private def bm_103 : BMap :=
  .n (.n (.n (.n (.n (.n (.z) (.l 160823205204516)) (.n (.l 1143910903322720) (.l 93461340574730))) (.n (.n (.l 1689880778258433) (.l 326590559031952)) (.n (.l 1200950739014024) (.z)))) (.n (.n (.n (.l 2111062858006535) (.l 321684767318052)) (.n (.l 1232588003395088) (.z))) (.n (.n (.l 1141318889996673) (.l 354614143887440)) (.n (.l 1276056562713672) (.z))))) (.n (.n (.n (.n (.l 2234207627640959) (.l 2513169434916)) (.n (.l 1179252397509680) (.l 5864056422570))) (.n (.n (.l 1129751959308033) (.l 292824497080848)) (.n (.l 1346388638599304) (.z)))) (.n (.n (.n (.l 1688916432764931) (.l 322312132134020)) (.n (.l 1198678274745104) (.z))) (.n (.n (.l 1152392076746945) (.l 370157797639490)) (.n (.l 159576365277764) (.z)))))) (.n (.n (.n (.n (.n (.l 16383) (.l 643224119312676)) (.n (.l 428914250221600) (.l 46901065236490))) (.n (.n (.l 123175381769729) (.l 726386898125328)) (.n (.l 863189928609928) (.z)))) (.n (.n (.n (.l 17317316395011) (.l 635828185408644)) (.n (.l 290572548719120) (.z))) (.n (.n (.l 211934100111809) (.l 177298955477314)) (.n (.l 602843909334088) (.z))))) (.n (.n (.n (.n (.l 549218942991) (.l 643371069753636)) (.n (.l 294813068002352) (.l 178956970))) (.n (.n (.l 246497233732353) (.l 709358149503056)) (.n (.l 600481059849352) (.z)))) (.n (.n (.n (.l 65972710993923) (.l 582820897525908)) (.n (.l 299652425593112) (.z))) (.n (.n (.l 425536972664928) (.l 184808192349442)) (.n (.l 567971378958916) (.z))))))
private def orbs_103 : List (List ℕ) := [[1, 2, 3, 4, 5, 6], [1, 2, 3, 33, 34, 36], [1, 4, 5, 6, 7, 11], [1, 4, 5, 6, 7, 22], [1, 2, 5, 6, 7, 8], [1, 5, 6, 11, 16, 17], [1, 5, 6, 11, 17, 32], [1, 5, 6, 11, 17, 48], [1, 3, 4, 5, 13, 18], [1, 6, 7, 8, 9, 15], [1, 3, 4, 5, 20, 30], [1, 3, 4, 5, 7, 24], [1, 3, 4, 5, 18, 20], [1, 3, 4, 5, 7, 37], [1, 2, 15, 28, 43, 45], [1, 3, 4, 5, 38, 48], [1, 3, 4, 5, 20, 25], [1, 3, 4, 5, 20, 48], [1, 3, 4, 5, 45, 48], [1, 3, 4, 38, 46, 49]]
private def ctx103 : ModContext := ⟨103, 51, bm_103.get 0, orbs_103⟩

set_option maxRecDepth 8000 in
private lemma hbm_103 : checkBMapRange 103 51 bm_103 6 0 = true := rfl


set_option maxRecDepth 6000 in
private def root103_6 : CheckedMod ctx103 4 33 2251799813685247 [6, 1] :=
  CheckedMod.packed 6 7 5
    0x3f7612ab8d1a6c1e36eb9707adaad06cbb7beacb47aabc1ea25b64f4d131bddaa97a8b3baae344b5bace75eb9ad65ef6b37beeab467275eaadea34ee506ab935b3d347c6f76aa5ea2b2e2b3af4bd9c9567da56bd3aca9cb3d782ab3decc1c9d592d3534bacf665566a94f0b29372aa655ed5495d4d55b982bee9e959795e73057ad8b473d38bed5567c5c5e9ab374ae6c5cd9d8c532af5db9f55aa57cabb79b6eaa6b4b7b7559d8a5695c5736b5ceb4fabaabac6ef7e569757db4d98371992959c3b569b0729ab16b3d6123254f4e77d4cbd64ee77afc2c6e30ce06fb8c1d33b874d4f60e59ec78edaa97967d5ee3782af19dc9ad7d5ccb4ecce60ae771b0efb96767c5cf7317b2ee0e6bac9ceda6ab967d5ec633593dab3982bd769655e9334eaaf496d7e6696772eb2a72beb2af5c6eb677d57b5abcc6b096b2e9b755cfbb5b69f365a54ea6ee65a7d5eb4d39d32cd8cebabeb76a5a95d5d3acf3ad3eada957e6b6f6f5352d760fab8f59c5aa3a1696bbeeabd72dae2d82b96a6abeec15cb4ce4ad3eae9b0b5bbaf95a7d5eeb0b9ccbda6ac533d69b35b0bdb66c1cae75d6cc5969bd2e0dd8bdbe565635ed59b2c2c75d9430f2eb796cb4dcc256ecb57f36151d984ce3ced5dc6ea3c26727ae8abcd3b8ebd455ad9d6a9af63675aec53660df5eb70dd5b1c1cab3ce1d0b5755d2b9debecc1b8ed7552bacaeba8aa9970733ef554d0b2b9c6f055b1334f5f42d9ab5766fa1fcc2ed4a933cd31457a599a627a35afcd5debcfad95f3b19b5761fa3bcedf74b34f99766369994ee59979a9a5ebbaf1dd5be69037aeb1d8faf5deeaddd6683bdd62e6685bcefd0b36b1b58ae75b3ca930bb4f2b59a163657acdab6ca68ad6f8db631553465d8b6a9e9a3335526d3ccacadb2aad89e8a565d5f34f61bb3d8c2f5bb673ba59adae75fb934b6d8c2fadb0aeae7b6cb74ab9b6e5a6d4b6e15debf66f60e6c6bbe7b98f6d959cae3775b657da9a775cb2bd8b6c9df34e78357e334ebfbd8b6cae75ecd7306cb1736ed71e64d155ab9c395a79c66e63cb6dcdb92f65a6d896bed19c0980940dad162f3f6b4cb1e66d9379c69b66df6bae2618dafbaf39db688806fc703670be66b163db7ca76bef18c0880df29062800df75a733f6dd2def775c6af79bb59b98ea1
    rfl rfl

set_option maxRecDepth 6000 in
private def root103_7 : CheckedMod ctx103 4 65 2251799813685215 [7, 1] :=
  CheckedMod.packed 6 7 5
    0x12cc985d3492f55a4b3b4b1434be71e930557bd28f52ac673490d37a51f6176a65528f649671b593ccd86d54b3b5614b0de71e5a0bd28e2d05e947189a04a399259c6d45f3351968e46173853cdd10e0b279a39b921c164f3d8c90e13e68ea168709f3474471be795a4b3d52f89b4b32bcf8e7e3cc945f18f3b24302d7af1e593a258248f43240bc7324b38db2a5f230bc7996ef620923d362acebc71692389418aec4ea2324717ca8c604e65463027245e03525a584a683b6bc06936c538c09f52484f0a97ca14a0ea92a2f09e0be2a490a7d44a135d848f2c58a29921f1946484e599aa91ce1e922be70c9206aa992cf52dc06daab9c95408cd7afe0c1bc9a491cdaab9debe5854923e5920be1491d0e0bc0d65566923e6c5492089aac32b43066155324a48762b4cd32a419a9969208a5f09b152874e332d0d9f165699287529b2d4d0439a513391a64e79144dac92edcb21d2dad855925db82485a5992294cce75899a6739932b9e48ccca5ec2ed281a3456ca881a67a4c2e6922b4897cb22d930bf452a326996324895eb26bc1243d246f960921d2e69ad934bc1243e1916c939042b28bdf3ec57a54853834ca4ebc90c19656435155d6ca487b7426782cbd2a270f9185cd5c16bd7adaa99caa26b53243d86e03cb1be582487cf4e09ad92f0490f931491cd383673e32c127473653960cca499b52299249e7f26949e6ce0d55321b75654532c9f1c9a9e6964c96301a2a538a7241d9a1baa96a696483d49678b3125da4d86f3c964db5862cea9149a6f2cf2cbd2d37967b05955d8c72caa48debe38651148dd61a05606f44a9a16bd3491eda689b4db0b26923f1632cd3491b1671a48b
    rfl rfl

set_option maxRecDepth 6000 in
private def root103_13 : CheckedMod ctx103 4 4097 2251799813685151 [13, 1] :=
  CheckedMod.packed 6 7 5
    0x3f138e92ad3a967547733a5e6a67738fdae3caba94793523356eb528eccd3caba947b24b38de4b2b9c712ce34de56251c91bccf2864ce3b4d59589671daf389390ad6c8f679d79c8628cb68dce4316b9da9a5a486bce2eb3a563b9bc5c79dce2992475639429391f5cf4d278ee5a14a5923f958f3a9671d9238952ab6e2324593562352eb557a38bdd5387926a38f491f6555117238b5ae3c8c91c552aad3c94731b2d4fc8da674bb562e5a9fa5465bbacb73ada675494d88dd376363a9f521b5cb2a7748e5b0dd53b926dc366484d466c6ee85cf196d5b8d6ca1baacd2eaca89db5668c35a46135adaa986d79d53391ac96bad491cddae437668ea5cae1baab73491ea64d25548f6aa96de465bad2aa47bb75246d2c9c92d993cac4c5acacad397acd4d8b35259bae43c55c944e47ba893c7335557648f759b6b2b247b64ab66ab561a9934dd94c3e96da4f24a1d2bd242da4ad3c9286daeac93c6cdb0b3b7b9344da9644f3491f2676b29230e593b5186499a46f2574d9d95f66d4f34a4c8e6735d69acd6565b743ddbb2b1e491cccc8a76576dd243ee594cad91ed8aa9e56c8f6c557564e497296ca7962e2c9db2f59d24d5b6e91677a8ab89db23d8821c52435a478e651671391ef95b72cec8f6c9671bb6e872addc6910ad309cca53939743e57a485a8f246e3cee49556c95c7a2b2b8f251b77355395eceb92bd2446c74f372b4e5b52929b7652d272bdec6dc3c9152c99c77b6e268a51945e3c5591acac7bc894cabae3d5672bb734b2d5259db745114f3b6329239db1c51b4d2bb3c8038b4c9d8da99349a5d6c92376a71bb914ba8eb869b8b2adbb77595b4ebc6a6b2b2df4ac89b6e269236ecf2b53491b1671a48b
    rfl rfl

set_option maxRecDepth 6000 in
private def root103_14 : CheckedMod ctx103 4 8193 2251799813681055 [14, 1] :=
  CheckedMod.packed 6 7 5
    0xa1f8b0563f7b712b4c199ba7c22a1fcecb74050dd8e555107baf7e882330a278337b69c68fa59be2a3082e3950c3f12b9b522399851f46cd1d6db512ba18d331e0160c94acda8d3aefb0a8e1bea38da74982b6113a1a7ef4ed71308a62ae4d3f1a3dc56f51f69b4e347a5195cda51a76171f45a8d3cfa889dca613cc923f09ee7f1851d0a499e1746938da7da95ac513a5a8cd969f8d1b7b6d271a48d8afc9a7e863409346a54d1d4964d335481837e0bd866a88c070b9164d549f721470832293f15f4419849a7d98afa3083ccdc075cd3a48d10761444ea6286da8d1f1e101c29406c3692b0e10752a68d8aa66da8d1eac089a8ddcc411a3ea6946eb620c92b8c28e1066ae9d28d1628c20f952c3e8c51954e14a266fb730adefa48e51854e986e631995eddcfe30b08ead59b185247637b892298c26ca97259630f9b2a71bd98a1491f8dc9450b2ae69348e96da4e2491f3449435dcae69344db7ee671851f132a9e33bf72b5a4d135e0c6126da7e346a6d3e79250b2d3eafca34916dd4fdc9c4968af4db620af289df5c173fb04db6af51fcd510315c6966d4b8dabee6e0b4475b1034fe4aaad8baf6e069fe9d119cf8e55c16248b24a36cc5323925068709d8a1c4736c466dc0db089d4c511a3726d98928d1c93101cd8c2c56dc1dca20623491aa4f94494bf25224e511cea5d525a37e8622513d3a97b0cc696a2ebdfc2a4b5f128795345ce4ea7baa629a224b551be7944d31446ff1d16988cefc22c9a8dfe9b3124e74df8286efc9c2f9aae42fc0c5df285b7e062fd3dcf9e33a70dcabfdb620385b4cdc6d3a20b0d101d30b0ad103fdb4e161328719efb98f3b699a996303f54be8b9881fa81
    rfl rfl

set_option maxRecDepth 6000 in
private def root103_20 : CheckedMod ctx103 4 524289 2251799813672863 [20, 1] :=
  CheckedMod.packed 6 7 5
    0x328ad95d95b10e51392ec5c867c164b4b0a470610a4ed9e27b26ed733cb247840dbce44975ad26168718b27bbae42b5b1255871d386d62b7287796ba332c71b88c29ad476eb60eac6b72d613e8bae454496a62d59d72b8a8e186cbd41d52db4455b4709e8793cb22c1c35c543159a96b65793c0c55d04dad6d52d747591a0e382145d8a8e9b103b5c545a9826d34aa62c31a4b26dbda7aa149893411da9638b5a9d8326e3716b73cc550b792692d6faad7540c14eb266e6112cc409f723c275924f333446c62e4d12c9781c4ce672d38a68d84dcb7cf83934492796b4998f19d85adeea4b5af1c2bb23b68d0328b88cb8c1c382cd1b1d371162049d5ba6c3969633a31b0e5bd8ae795cb2dd424b5ae395e722860c9b8c1d52b8eb1141d19deb2685cc8bced53450e76381161c87552b871bceb8c5b2a65c44dc60ebaac45d718f365540ed7142e31d18e0c9ec16cbc4e9693a53e304493ab76e246088d96ed38f29f189eb7e53d8f3b1282834a058f04724abb56e8d8e9e494f5db63be84acb5e59da9bd54b8590ec6748f2a9e4d2acd699cace305782dd99aa831ad8d627043556c6792acec671c20ad6ecca91d4cb078649a4c54629b284cb84d84f8729c9bb27860c96f0a4c2ce589349c379dc9c66bcdb269e5022f3acfa31813b1e774c94e75c144f8bcef6d14cec79d692744ee3d66ab2c288114b633d9938f3b61c7275892b8f62cc45b70f046171ec59f0c583af62c66d1c5d4cb165e76c6dc4f240f307837046e3cc799c80ed73036f2821711c3a2db87164dc3038ef818c7271e76c2f46745af433251f6628e28624d228134528aa68d16cef45928de3825a278ec7bca9da73250d8902764b6a51fa2086ab5247270a46b4af1cf2bc704d2d8f59e54e14a204d6b657bdb6150b267102a03002c028da49275db658e29e645296db1eeb9
    rfl rfl

set_option maxRecDepth 6000 in
private def root103_21 : CheckedMod ctx103 4 1048577 2251799813148575 [21, 1] :=
  CheckedMod.packed 6 7 5
    0x7eece497257434e725b92baeaed9217f3d45355b0bf9ea68baf9557f5d6c872da8c325aaf6ebbb3a74061ceb3565b5b77bed552db9a5733721c8d185acaaaf3f238b64acb6d9a9cdf465c93545f9ad9ac284a1a73d0b525f5ad9e91bb9f46d7bceb929b9bbd1f33709d374383943fe45f0be1491cb608c34c99db5247081fcf556e10a2fe7978333a2f824cebebb88a2abdefc15cc1fa2098657b524b6e5528517d7832b9bf7d18416ac1a833955725adaf06ba66a0ce24de075aeaa297374558248f9a15f091b6b2b0a26be10355180d54603b5246192883b79b52518415bbd55b394377435ab9e851ad5ce5cfacae717be437ee6ebbd547ccde50a4343e774d4cae50ff92144d244aebe1491ab648c34c99dcad6924624b4aac373fa95513b557d246ccb4b6ab0a3a685535b24a1b5f57af9247754d2d9250f5ed54eeaab3a5f5edc9547b54db2ab73f0a48f71bad681fcf40bd4fe724ccafa16cd2b6923720ad2ced782d75103f9781f3ad681fcedf5c8782f7d6db5279aa5ef6e0bab7f3f2dd9be94725a73b9a7f4db5b54a64c56d181df6cb8676daaf3a57b4e4a6abeeb5ff4d58657dd9ecaeccdaa6dcafbb3ebd399d523595afe7eaa25391c969a1a7fc8d5d4cb6de93f9f5f07e85a5ebc142d2456dbdf817d0bf6aeb472554dc86e3830a61bee57c90ae77612436debfcb0a1c9557f5b03e78370df740ffb685b0565bd781fe81
    rfl rfl

set_option maxRecDepth 6000 in
private def root103_27 : CheckedMod ctx103 4 67108865 2251799812099999 [27, 1] :=
  CheckedMod.packed 6 7 5
    0xadb65f04c7392355db34b6b275e72616ceefa63be5559b6c760ea579b16d8ee698c4ebbd457162cf7e75dac58ee4568e4aedb346e639d6c2aedb679e8a52bf3af22b531e75d9a7ce9bec98cea499d6b63625198cf1864a5952ced6719b37c99c754beb8e4ceca9670c0ec819873b24903b9d918bd95208ab961a2c5eed961524cd5bdd66db3e71ab2c0c2395b65c608a491e6c2aee864af3c625840c472679a55481118f381da92252c91d105c5881d78a34e724461718af3b3299d877c38a8e676752860d552f858af3e92258b289aca495d969871bd8454933b3aad2278ad6aad248faf1467b55774ed251a3298563853b598cd56569ed4a3eae2cad0a48e9d5b71663470c208225694b4daca51bbd26953a61c5666557cb6aceaad331a48f9e3933b260a393d79c9a8bf335188f3b2802050b4b246b2559a0246d2c6c08a09008d4655b53a51d6844a32728620923b3ac95677b4c668a5e9319d76782f923cebb2da934734ca5a91e12359a559a733bd9764a734bdac299a4f45eccb1e7e590ad6a5933ae536b2c472671a5334a5dbd49e3cfbd352e4676df4a8ec91f512ccd8a6d4b3b2a4d532479da557204a20a6476c2e406acb42d7c0a79e9be4620533c2482395ceb14425b0ba74e36ceaacef7319d8764b0ad022b6ce77c34a925c2861c86982459de81
    rfl rfl

set_option maxRecDepth 6000 in
private def root103_28 : CheckedMod ctx103 4 134217729 2251799744991135 [28, 1] :=
  CheckedMod.packed 6 7 5
    0xb9f8d3c977b46fa7141237938a08be499b6ae56a75bca27935e0ae2b11bdbc9bc5bb80df6928ddeadb545eb56dc584e2d5a921df92678c69b472b4dcb55bd4ca2f8d6dab95a9e7f28936a335dcfccf645b4cee9f17d3b352e4ea231e7d778e6be77ee793f8d37b28b69e8f179365b86b87b8ba84caf7a8fd72450d7bd9520aaaf11e4bc57bf6462d5ef662c2b8aa901a2a3e6ca2e41928ff56d6205d9894bdff2476d75368e5585178e47b5b1c078ccba88c707b67c58923833755a78dd6d4c288f9de4585246e35e0ea315e2fc71e63246e7f5f72913cce398bd46518bb0f1a91318bd5971e399566f7d87bb8a2274e572b7a88f93165e62fb9f511f8a36ab344f6a62ba75517f2f8daaa713da75ea65319f24deb53f1a29c4f6c72aa65e37f2abc4792f3cd156edacd7572c6d4d1efe4f4eadb8b31a3d77d89d4922d0391a8fcd165e75248dc7b313cd7dcfbda08e489e9047244f462f6cd7bd43ad85cee6d36dcd3a8fdcc44e3dd4b9eaaf899ca30f449cb54b8d85275e391eea44bda9bef6b69bb29d48b4ebe51c913d94c933b985325ed4fbe9cea65731138f76e056d5d47b2afc0c2f2f7d479793b09dd6aafec724e05e5caa8fbd2d627c53c97d7bf72b6a6f6614b727d756671ee81
    rfl rfl

set_option maxRecDepth 6000 in
private def root103_34 : CheckedMod ctx103 4 8589934593 2251799610773407 [34, 1] :=
  CheckedMod.packed 6 7 5
    0x11df8c4ce766061bec2cec75df4c49cb6d9b27d38b0af381db3e4e56d479bb9cb63b3399396d8ec6abb0ef59f693cacf7bf1272db668b376c6cdefd14e69e654cd64e514ad5d930bd78d3aecccdcf9df822d46fe7d47f3b1a8fc16b2ed9a2bdf76c92defdb646998b082f7f376cebc18a97239e8115f3762b241993f24724b24781032040c7015b8411e74986b97039b18306adb1c072a901dd6ca8c7441f15e3af381db7297bebd79ecec266f7f3b2b7239d2f24d994d7666a577239d9546684c66a65728b3cb356a25efa95d9658b3366f465b9fcfc55e763b514f25a34bb272db8b2b5a6d4ce54f135e24f176c324d1da72b532f1e2ef4e364ee9a989a65df1ccd2f92cee4e35f2c59772d2da9bf1a39f65675a97bf1af5e7964e3bdfcecd02f1d79c7e658d77e6696ae2f026a3f1af66aec269f8144ebb3c175ed46fe7a2af3b1b36cafaf9c5ad9578f38e5a9a8fc6be6998cedb9f8e2b3c984ad1d39297cad3fd4973365a7cd397251dcdff45a99b2a2f7bb4e7ef8974e37f3ae4a572ce40bdf2f9a0c0d45e697081df32f7cafcc2e74d6760c94b9fea5d03932cee5977cc3929ca03b725e07ee57ba6bd37d182cef4e69707ef5e059de81
    rfl rfl

set_option maxRecDepth 6000 in
private def root103_35 : CheckedMod ctx103 4 17179869185 2251791020838815 [35, 1] :=
  CheckedMod.packed 6 7 5
    0x8a792841fcf449b77550bfa7b9051f8c490b685d5299bfe24e453395635dafa79e69bb6b89387244ad6be7148d576a8ff4687cd872baa895ff0a99bedd6139d06f3d1492bf9c7176cd8c674e495fe8a681e355c83f51b9f396ab907eb55377219bf6a6a2933937316656c399b4a450e76ac2895f8ba921cebcb242a3fd99e292176a5337fdcca782d9bf989eea9d933c8499a69388d676ea9fa9b4f9b18d483f6d4f1627b9fd1219bef0c5885051fceb6e21254fe6e1ab0628434a9e383142197b53376eaa17ec90dd520a3f51a339dd5e2cdb8b1cedc2e5ab67dc5173b5cb9d8505f872cf093684e6da8b4283c22c2da04d293a10d45d5276d0cf5d1510bab67628645143225db4e7ba287228486db8d4f2a127c179d08a192dae22a66bbbaa59cb506f3d6b8ce0be6ee6d440ea65061b513eb32c639a0be41c74d962e41bcddf522a1a37206b576d575087c6ead44dd5b35d0ef1
    rfl rfl

set_option maxRecDepth 6000 in
private def root103_41 : CheckedMod ctx103 4 1099511627777 2251773840969631 [41, 1] :=
  CheckedMod.packed 6 7 5
    0x630377bf9c59b81c7d08d5f1259be858aa5df4a417d29c59a197be06e2cd0d8a71259be8576f7f3563f9a09371f3a5c5df42b4bdf2211a56f4b37d0a2c43c4aa04aa681df9a0ef551ce28ead7e6842e281d240d95b60cf8a061034db41ceb266c40dde854566d38b342cb02478cec3b0259faae91d812cf3b9940cd52a26dd4ea39d62e6e0a92cf5cdae92415246c3702eed49761aa8e06b19d8552e8b521af3b08a55547349baaa673c49bab56df9d35564b54eced2a8a5914897595892b53699d2dae6fb6bd4956ae9699d35734b3eecebaa9c4975e5cd2aa5ebcefa79a597be57e2cd2d3c4e9cefa4773ed4495a5d5cdaa67389dbe75e9cfd4c3b3c94a71669762971d5a5bf4122c6c4ebbab596754f1627557afdcdc0c2e9ec677d5b9677494acc4eaaf9f6d3381c6df9d54fdebaa9bb9d7efcd0935cde67131740de687b9a88d54d94e34db7ca56ee7ddb2672dcfdeee45a7ce0922c7341fe86399a37206eb57b77668782f45b925bb37d0f61
    rfl rfl

set_option maxRecDepth 6000 in
private def root103_42 : CheckedMod ctx103 4 2199023255553 2250674329341855 [42, 1] :=
  CheckedMod.packed 6 7 5
    0x19bf94294ce1c284266fe1421179a3c9285fd221728ae6fdae1933525ad2a7934fc36d69f4e08d52ae86248df57db9434579bfadca3921cdfca2b9beedcdf5219308d3e59bea3ca862f4957f5ed3b2439bf92872515cdfaae09b0fcb6f54d0ba3bd2573e85cede9a59e8dd54d275a55fb246ae6fc9af7525737ee10a1946bbf99913b6349fce4284ca651e4939214147f393472210bfa8b52ca351faa6775084c94563ce8772f6ab0e743ba3c95421a73cd654dcac2ee5d4ccda5e3372ea338eab7a073357d2a210f41dba8a7386a77570a11cb598d2850ceb091e4942cc81d69035e676142debd6d4c947935e33c928db8ec86bdf95cec90f992ca342486a6c2aee514b5755097d74274e696ad85f34957738a2e782f5d09e69741c74d9c1c6b2cddeadc81da92b7dd421e9c9d56f5d0af1
    rfl rfl

set_option maxRecDepth 6000 in
private def root103_48 : CheckedMod ctx103 4 140737488355329 2248475306086303 [48, 1] :=
  CheckedMod.packed 6 7 5
    0x995d6f338718b28f37fb71250a116c14ca2852cdf43c9d329e67927166854a24d55df43373d19271259be87a988a7513cf44b61421225b0a1090b2a27166859e5c155e3cf314611aeee7959d43c589f05614bcf2a46a2a91c732b0a55d9d75246158f34bbb3e51252e66135b19e14ae313752cec3a36ea892932d9429455dcaa8a14aa59c69851349329df52aa9d13bafe6968f25e74e24b291e5567125719d7955982c9e33a8be4d69d5c21cb3ec293af24593955527cee4b26baaa318cff1990bb3922d243126d084f295f399f42486c8ebe6ddd09b173b243596d03766925cd07fb7995c83a7202f037204c3b95cde6878e26e4761bb37d0f61
    rfl rfl

set_option maxRecDepth 6000 in
private def root103_49 : CheckedMod ctx103 4 281474976710657 2107737817730975 [49, 1] :=
  CheckedMod.packed 6 7 5
    0x296ac6c64a458e6b772daef6f37f5f1a99579cb947cadbeb8a151fedc794ab5b5a99bfd26af532822c95ef9c2966a3f5286f81f8c2529db8439a52c1f24a535328734a583c52c0fbc164b37e314b53df141af4a381f8c633c493ab6703ff26203b54c92c5883b895a83afc1b14b0371b49f48528d47ee2c64942a3fa58e07db594479a903bdd5a3a7383270badc66e20d9df1e4dc56fca1cdd5a0cea97d30c5066e7523cb3a618a0e86111b49658c5839dd9f06e2c92d7bb8350c4decaf9d885277579318cf143af4259e24a1ce371e33e1944943c1970bcabb5b76fb302c3981d6e2d8539a1f262d72b52fcc5799db8295bb9a5eb5923b696b259d4bb0ea86b62c537e4a761ab4d662bb69cd0f83481b0dde76b4dde85494bd06f1
    rfl rfl

set_option maxRecDepth 6000 in
private def root103 : CheckedMod ctx103 5 1 2251799813685247 [1] :=
  CheckedMod.branch 0 [15] rfl rfl
    (CheckedKids.cons (a := 6) rfl root103_6
      (CheckedKids.cons (a := 7) rfl root103_7
      (CheckedKids.cons (a := 13) rfl root103_13
      (CheckedKids.cons (a := 14) rfl root103_14
      (CheckedKids.cons (a := 20) rfl root103_20
      (CheckedKids.cons (a := 21) rfl root103_21
      (CheckedKids.cons (a := 27) rfl root103_27
      (CheckedKids.cons (a := 28) rfl root103_28
      (CheckedKids.cons (a := 34) rfl root103_34
      (CheckedKids.cons (a := 35) rfl root103_35
      (CheckedKids.cons (a := 41) rfl root103_41
      (CheckedKids.cons (a := 42) rfl root103_42
      (CheckedKids.cons (a := 48) rfl root103_48
      (CheckedKids.cons (a := 49) rfl root103_49
      (CheckedKids.nil rfl)))))))))))))))

private lemma lift_103 {a b c d e f : ℕ} (S : List ℕ)
    (h : checkLiftRows (buildSRows 103 59 3 a b c d e f S) = true) :
    OrbitGood 103 [a,b,c,d,e,f] :=
  orbitGood_of_checkLiftRows (by norm_num) (by omega) rfl rfl S h

private lemma horb_103_0 : OrbitGood 103 [1, 2, 3, 4, 5, 6] :=
  lift_103 [104, 311, 340, 123, 272, 107, 172, 155, 334, 209, 226, 146, 208, 352, 289, 236, 254, 127, 346, 144, 190, 24, 241] rfl

private lemma horb_103_1 : OrbitGood 103 [1, 2, 3, 33, 34, 36] :=
  lift_103 [104, 222, 353, 348, 354, 307, 226, 118, 188, 360, 249, 221, 172, 240, 134, 123, 253, 132, 157, 109, 108, 107, 244] rfl

private lemma horb_103_2 : OrbitGood 103 [1, 4, 5, 6, 7, 11] :=
  lift_103 [135, 184, 212, 141, 359, 334, 146, 324, 340, 109, 256, 250, 158, 114, 265, 156, 285, 222, 200, 254, 188, 41, 104] rfl

private lemma horb_103_3 : OrbitGood 103 [1, 4, 5, 6, 7, 22] :=
  lift_103 [135, 184, 212, 134, 156, 174, 249, 292, 111, 334, 169, 239, 265, 202, 172, 152, 106, 253, 324, 200, 113, 107] rfl

private lemma horb_103_4 : OrbitGood 103 [1, 2, 5, 6, 7, 8] :=
  lift_103 [107, 156, 353, 222, 137, 264, 330, 311, 153, 352, 209, 293, 258, 118, 296, 312, 167, 219, 135, 240, 143, 328, 106] rfl

private lemma horb_103_5 : OrbitGood 103 [1, 5, 6, 11, 16, 17] :=
  lift_103 [107, 186, 204, 303, 257, 304, 251, 299, 254, 305, 184, 318, 313, 319, 249, 195, 307, 167, 114, 200, 127, 111, 108] rfl

private lemma horb_103_6 : OrbitGood 103 [1, 5, 6, 11, 17, 32] :=
  lift_103 [107, 296, 261, 265, 250, 151, 275, 106, 244, 278, 264, 109, 181, 170, 156, 341, 319, 155, 269, 232, 165] rfl

private lemma horb_103_7 : OrbitGood 103 [1, 5, 6, 11, 17, 48] :=
  lift_103 [114, 197, 296, 298, 193, 104, 293, 310, 178, 285, 345, 116, 258, 134, 144, 204, 341, 121, 171, 200, 185] rfl

private lemma horb_103_8 : OrbitGood 103 [1, 3, 4, 5, 13, 18] :=
  lift_103 [155, 219, 289, 359, 332, 233, 107, 254, 137, 156, 311, 229, 184, 326, 200, 249, 151, 108, 160, 208, 253, 270] rfl

private lemma horb_103_9 : OrbitGood 103 [1, 6, 7, 8, 9, 15] :=
  lift_103 [125, 160, 278, 214, 242, 188, 186, 226, 198, 177, 157, 330, 228, 311, 169, 111, 359, 342, 120, 221, 141, 48, 107, 172] rfl

private lemma horb_103_10 : OrbitGood 103 [1, 3, 4, 5, 20, 30] :=
  lift_103 [155, 226, 193, 144, 209, 327, 222, 332, 291, 179, 296, 164, 121, 174, 317, 237, 123, 221, 134, 157, 145] rfl

private lemma horb_103_11 : OrbitGood 103 [1, 3, 4, 5, 7, 24] :=
  lift_103 [169, 120, 296, 263, 237, 186, 163, 338, 151, 109, 153, 141, 118, 225, 144, 188, 222, 352, 155, 257, 300, 127, 326] rfl

private lemma horb_103_12 : OrbitGood 103 [1, 3, 4, 5, 18, 20] :=
  lift_103 [155, 311, 233, 305, 216, 200, 207, 195, 109, 143, 222, 332, 234, 331, 355, 134, 330, 132, 212, 107, 114] rfl

private lemma horb_103_13 : OrbitGood 103 [1, 3, 4, 5, 7, 37] :=
  lift_103 [162, 219, 275, 172, 222, 174, 142, 214, 324, 146, 347, 120, 129, 254, 339, 107, 170, 137, 132, 331, 178, 194] rfl

private lemma horb_103_14 : OrbitGood 103 [1, 2, 15, 28, 43, 45] :=
  lift_103 [104, 279, 354, 272, 334, 215, 123, 240, 278, 198, 319, 317, 359, 120, 190, 286, 109, 303, 205, 277, 172] rfl

private lemma horb_103_15 : OrbitGood 103 [1, 3, 4, 5, 38, 48] :=
  lift_103 [162, 254, 325, 215, 179, 146, 208, 207, 108, 144, 225, 310, 164, 237, 352, 181, 340, 111, 132, 30, 163] rfl

private lemma horb_103_16 : OrbitGood 103 [1, 3, 4, 5, 20, 25] :=
  lift_103 [155, 113, 223, 352, 218, 118, 318, 215, 139, 160, 237, 214, 134, 204, 307, 338, 296, 328, 277, 226] rfl

private lemma horb_103_17 : OrbitGood 103 [1, 3, 4, 5, 20, 48] :=
  lift_103 [155, 106, 153, 209, 215, 318, 197, 214, 188, 312, 104, 137, 348, 310, 157, 160, 172, 268, 226, 241, 113, 114] rfl

private lemma horb_103_18 : OrbitGood 103 [1, 3, 4, 5, 45, 48] :=
  lift_103 [155, 311, 209, 247, 193, 104, 355, 272, 291, 116, 146, 181, 172, 127, 109, 135, 214, 275, 215, 124, 353, 310] rfl

private lemma horb_103_19 : OrbitGood 103 [1, 3, 4, 38, 46, 49] :=
  lift_103 [155, 226, 118, 216, 174, 221, 181, 333, 318, 141, 317, 341, 198, 233, 338, 303, 219, 305, 213, 351, 111, 123] rfl

set_option maxRecDepth 16000 in
private lemma sieve_103 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 103 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 103 ≤ s * x i % (7 * 103) ∧ s * x i % (7 * 103) ≤ 6 * 103 := by
  refine prime_sieve_of_certs (p := 103) (m := 51) (depth := 6)
    (by norm_num) (by omega) rfl (by change 51 < 64; omega)
    bm_103 orbs_103 root103.cert hbm_103 root103.proper root103.checked ?_
  intro oi hoi
  have hbound : oi < 20 := by simpa [orbs_103] using hoi
  interval_cases oi
  exacts [horb_103_0, horb_103_1, horb_103_2, horb_103_3, horb_103_4, horb_103_5, horb_103_6, horb_103_7, horb_103_8, horb_103_9, horb_103_10, horb_103_11, horb_103_12, horb_103_13, horb_103_14, horb_103_15, horb_103_16, horb_103_17, horb_103_18, horb_103_19]


private def bm_107 : BMap :=
  .n (.n (.n (.n (.n (.n (.z) (.l 638340123136580)) (.n (.l 4610814998229088) (.l 1478432234538306))) (.n (.n (.l 6759522861348865) (.l 1271604600673428)) (.n (.l 4812048141791512) (.z)))) (.n (.n (.n (.l 8444250370867207) (.l 20105355479332)) (.n (.l 4648943571994160) (.l 23456225690282))) (.n (.n (.l 4530039681385345) (.l 1171263697521232)) (.n (.l 5104080150350984) (.z))))) (.n (.n (.n (.n (.l 8972014882652287) (.l 643369074463012)) (.n (.l 4718056752482336) (.l 373845362299914))) (.n (.n (.l 6770800123710977) (.l 1166758069293712)) (.n (.l 4803839603083400) (.z)))) (.n (.n (.n (.l 7881565636886531) (.l 1286507139245092)) (.n (.l 4934891947713040) (.z))) (.n (.n (.l 4556790127706305) (.l 1418456575549762)) (.n (.l 5106443670922312) (.z)))))) (.n (.n (.n (.n (.n (.l 32767) (.l 2553377691308548)) (.n (.l 1697855383672928) (.l 739236930147586))) (.n (.n (.l 527894459718657) (.l 2333448518930576)) (.n (.l 1201088177967496) (.z)))) (.n (.n (.n (.l 34634632790023) (.l 2573014282076452)) (.n (.l 1162236992733712) (.l 715827882))) (.n (.n (.l 848288278479233) (.l 2836917209278544)) (.n (.l 2402506762241096) (.z))))) (.n (.n (.n (.n (.l 1098437885983) (.l 2573485349161252)) (.n (.l 1707279705508912) (.l 187604260945962))) (.n (.n (.l 986125431473921) (.l 2905548077416976)) (.n (.l 3598188452284552) (.z)))) (.n (.n (.n (.l 272682910343171) (.l 2613578349945988)) (.n (.l 1233727347106072) (.z))) (.n (.n (.l 851073945329857) (.l 709470703485250)) (.n (.l 2411384836006468) (.z))))))
private def orbs_107 : List (List ℕ) := [[1, 2, 3, 4, 5, 6], [1, 2, 3, 34, 36, 37], [1, 5, 6, 7, 8, 13], [1, 5, 6, 11, 16, 17], [1, 4, 6, 7, 13, 25], [1, 3, 4, 5, 7, 24], [1, 3, 4, 5, 7, 35], [1, 3, 4, 34, 35, 38], [1, 7, 8, 9, 10, 17], [1, 3, 4, 5, 7, 48], [1, 8, 9, 17, 25, 26]]
private def ctx107 : ModContext := ⟨107, 53, bm_107.get 0, orbs_107⟩

set_option maxRecDepth 8000 in
private lemma hbm_107 : checkBMapRange 107 53 bm_107 6 0 = true := rfl


set_option maxRecDepth 6000 in
private def root107_6 : CheckedMod ctx107 4 33 9007199254740991 [6, 1] :=
  CheckedMod.packed 6 7 4
    0xc62d1e4b40e637b5f259a3746fd24b3ed1cf942c52fb5f1b5885fbdac769c81e39de81d49dc80dd716829b7b4593d8bf3ded787171f9ef6b30f4274bef1e54b8fad717297da816d59b6e68d982e6abac8ddacb07ee6da5abec32b1db4613df4bfee76fb705abcb565434cad5d81dbdaa2e7d95abf0b0b1b2bd26bc2c9b70dccad6e78b1628b6e796ede0b1b98538dcb57edb89b718a2dbabf4dab1b2c36f616addcc6136f1730859afad5962e31432b57e07adb995abae5905d5b2d65a8a4e8c1f371f65df73ae60b57acbb07e05abcb565434cad5da2ea5f816af3ad4143973ecad5f5ed66f86ca738cdebdb6539a7a1b29906109af6b583ccc3d775c39f0b4f27185edaeb169af8346de109cf030bdb6f9ed3caf9dc617b7c2cb46f4ec417b54f62f68dd81836e0bdaa6b97b47042e9b705ed53562ebd59cf0e2d5f5adea6ab799974f59c2db4bd8b57f275ba1aaabd02cd1c0eb2752d732d5b9e7564c9ebd645ec816aed4b569ea1b66ebdaa96afd14963552dc62d69307d762aa1aefb141c363ec3d453df62835df731a18abc2e3470b8d1b78d0d2d5cc1fbda5d6d82ef9debbe6be109d98c2fe0bade985ac70a96b0313ded56b67dcacdb82caabae3f51dd4317b552de779a379c5d647ef6aa5ad97517b55ad9b71fbd8aabd3c1650d56b6c2aad66cb101d98e502f6d62cca9817d650c42fe356721b2a7f26f5ce4363f937a9c6a62065fca11d8593a1d72181867d2c32753ae43030cf631aadba8a73ee3a6bb8d9e163ebbae37dfa293403660f9e3540fd371c9b5e07e9ae3b0b1056b671da2db2aaf5ae546c58e42ed4b7c6c76a4b6c72176a5bc0bdf5a310babd95adf2727bd8aabceb901bb62e70d0eb15585b58ebc6171b816f85752cd7be9b687aaced2bdf43d56b1f71d6215f5d7d2fd192f9dbaa37f1a58aacecc277b0eb90d7d960f1ca9a18acbb51bf8d2c555cc61372ea0ecba8661b638e99db9dc5cedb9d71fb17f45d09cf762fd90d5f2621a9bae3ec415ad9f719b6caabce3151e2c3ee3b52ded65f71da96d02ef56993cb1babd95ad717e7718aabcfb2c1b8fae78c0fb8eb15771d25d8a8f17ea3c9c758aacf656fb902db0aea59d2c5f3b505bae82762fa2dd3af61c2c3ebd95e7d8a2c8cb569b105d6d95b5ed36677d77aeb7b37ae73b4cb08d40f1dd0c0c5f3afe079f36d87ee7a0b3c14346cded9e0cc162537b4dc3059d96295d28ba1c1e81fed50c1b6d2e70b0b9d14cf0a333d2c3542feda17b1bb45a6e5345abd7686ad623b4393af2e7b2a29718d76339e58dcf2f3d1da6de375ec5b69963b2d5078e4d3ae53475da70e76ae79d6dcf6d2db497dadb0cb4bfb5d60f1bad3b7274ef772617b75b49cf8e175b4d1e7732c69b586a85fbec9437be78433df93ecfbdb64de75b719b940e1dcf36e336f9de6d20b9ecb16daf062d9c383ef62db5f2bb179b65ad940e1cf8b670c0eb8dd30375ed9e30dcf3ae37e17de386074e78593bb285f79d67c2fbc64061c72382e85e7f277cf8c2629000df8dc70633e10deff71a7d96a9
    rfl rfl

set_option maxRecDepth 6000 in
private def root107_7 : CheckedMod ctx107 4 65 9007199254740959 [7, 1] :=
  CheckedMod.packed 6 7 4
    0x21d5b8a493b35e344b26667c739a593674d134ba45a34f5ce6964cacd09e69e53aba37f255b3a74553cf16fc51eb5433678b727a725f59238cae7147ad2bd727ad962593355b92d2bc99cd4a155339e9adcd6c4d652b9ac9a40d2aa671533aa9cb276225eba5c4e5d64faca5462b6b2d6a8c585659350c4c6b46c6754d274f384ea713863a24f42b0e69cb2651c84d3735ab39a1eb27a9e2aa66e2b9a7ad9a5d646acfa9a716ae7d258b58ae2d1d0acfa4b582d54466b3542ade92f653d2a46235a7d1397b556a7926ae93d1af51694f28954e5ba3151b49ea6b62d64aa7af8a88f4d5396b92a726b1c9539358a4ce2d2c9ae6147176e3d750cd79ad2c99785338d7513cf293a934a78c32c88b289cb256d6cd397592ac9d079a6d6b45c6bcd36a9d72934a6e44d53adad75b4cd3972d9a675a8bad9a72fce3d748a697358d74e69eba8ae38b4a75cd397acce71eb26656732935cc36bb59c9ae65acd48d693310b86ba6b648db0e65ad65785a4f3d7291ac70a899b018e690ea4e39d45a4f3a91aeb3726c9bcd38f592c4b4a7a44a46e672f6164cd48b45a8693f12c99af0b78b59a7e25daa659aacc50b52d2e9e71894d4998a295a5ea2d29b54539e8b4bf19a53d1b871cda97d59ca9b6584cdb922d53aaafa9a954ce4526bea8b16e4cf5ca4799aaa4f1c8ce7e66e436d7cce35e46d5cb3f3b0e1e4db0ba6e6be88933c554ce65245628d3eda899b8dc8ac51a7f58f34dd7128e4b9c7a966251296133af453289a4fc4aae70aa99b0bb59a75c894a659aad3aac52d2e9e626cf25228f30ae675cece90e71f50393399cccc39e9147eace54dd0b311234da9147556a99d48e4d4b592aa451e5686a48e37a446b31a4d46b1766690f15a33632c6b5a48fcd4346a4d11cf46ace9345e7a35355498e9c96d28d66f4b0a1e2d6a6b358d35b1af922d636dc2aa71359e5b168db4f1855a1aee373e69a2d3449e6d79532d1b7254ead4346ae2dc4a34cf855ccf47156f2cdaeb39168dca9e6669f3d254f38ab7966d27969d33855966489694f19949d5953eca99c4d4a9d6155a2d647350bad5e9ac7a2a56ab5724cbd3ac75ad566dc9f4ad653313e874cf469ad5e78ce971b3a298e291c6fc0155650d85575a2914f8c3a3916b1eab45a452b722d63f0e939ab2ce6cb0acba2f3f673558a259f64acac2914daa5a239e62d2b898a279bc38b07a4aba895692b18e4a7a1694d7d33a68966f9c2a1d79d3a45929e1cd5367488d8aa55d6d22eb2ab9b3a6678d2b288c654e99aea79b19d4691
    rfl rfl

set_option maxRecDepth 6000 in
private def root107_13 : CheckedMod ctx107 4 4097 9007199254740895 [13, 1] :=
  CheckedMod.packed 6 7 4
    0x1aa6a9e7359ac957bd539ee96c56f77cb7eb63f2676fbad6e4d5beedf1eb65adc9ec6a5d64974f86a8e5dacb65c3572eae5b3473b975b649a779cd52e725d64a9d6e5d6b52d9ac9d5b9e756d65d7bef5936b2ed2c98deb9c6ac9a4ee5af3b63f2656f75ab25933975ad592d99a96cd64aa2d29b57bb2eb5e6f0bdf6accde8f9b56dedab537ac38d475f4bde75fb2e92e0f3afd9a379b951a4e5bddbae0aa6edf2bed59d3ce6c16d64ca39a9c7836e2dacbdc5a5d648e2e99c6a26e5d6c9e54c9ebadd73953f339a9dce60f4bac9eb6e3b56cd397593b8bea9cad59b0bdf693d5dca4cbe72a7ae99c94ebbdfc2c8f5eb4ae9e75e92d983bef7d672ed25d7bf6577272e5dd6ac7efd734e5ed5986b249e34cde6938f5b7c6d3724597bcddc2db17bf5ebc699df9bb1db649d75a4399e77092cd6d879eb6b5655306af6ed8ecd64f85e9bed45f078e36ef5b0b1ef6e12ac9e6f6b547257dacf2c9b471b763cd5d1b71f4e5b32fa4a6e377db34b675a6b0d0cbea4a77db34b657decd36a5b2aaa4d26b9a7948f5cdb91fce5d6c9ac69ebd79d4cf58f2b26ae5ebbf9c5233b559f38d493b73afaa376ea6e5b7ea9d7eb6efb63935cd3e9bca9ba9e77ab5376f3b939ef6add1e66a5cf4d9ca9fc1e9abcd5bf4ba2f1a3ae5d2a7579a53beb9f47254fcea5c6e46edf7669f95328f499dce54fab3ded672a75bb3591e8eb5a9ccde16b51ebddc1a3af07ec6a3d7cd6a8dc91ebb055e3c148ceb515c1e8daeb5b31e15d93db36becb5d3523b2475f7bab1b47836e9c8dc76355652439eb930b6c8fbcb372616b566b1f4ee50d6cd33554cda4eb97592a6d5b969d4355c9eece553d8e3f7359a7b4ae7691b59339d64cecb95693ab3929ad728764d2dd9aaa772c7ee6b34f4edcca356d99cd1bb56953ce4ad1cee3e735cdcae3ed7b5fcd46a54eaaf6a77c8b29739afba7d1b523d72b7393eb16735355bbe4727d7ab7393eb236d438dc6cd65ed8d471bfa2d69bab5a71c8bacf616f5636cf05233d1491c6ea975a6aad7bb75b1fae7bd46ee72dd63fa5f3d7329765abccf07579b3aeef828f1deae0a4efbdd65709f37decbe19a93ccf68b4fab31dcb6934eae7ea8cb83e7a2eee0fa97751d78f49949f07defa4f31cf33a6bcb7cf84cefad4cceb565752b5257530beb974cddeae8b9c09556d0ef9567d7d33f2dca1ad83e6adf35d2cea7797aee9b3d259d4e91
    rfl rfl

set_option maxRecDepth 6000 in
private def root107_14 : CheckedMod ctx107 4 8193 9007199254736799 [14, 1] :=
  CheckedMod.packed 6 7 4
    0x4b2677b8a43b16a23cb1bda8148bbb4c479358a51c317add88daae3522ae3b19a5a4075e8e251e3076a388f3a5d4a3722fa56e1d2e62d5f5a9e181c89e9258964a61996d43b244b4a5d53c7650d42ea99aab395dc14ccd519b6ae674559e5236a765549a455b8ce5a5d6de6ac39514e673ab04a3774b9c8de8947b086976cca46e553b4926ac98399256f725914d5e30d49a51eca8acd4adac63b026a1d0d32a243825a272a9e86aa493ad4d03919c2ce0e68947eabf0ae349392553a6d5e692742b95f276dd54ec7643a7156f92a544069bb4b795f274a954dac69376b6b156993b58d26eab95325a2154f149d91208686b1564e9a543a96578c1442efbd38284d12b204b1282146a982886a6ac076654c0ed10f4d2a4f2c696abbddf19725cafa666aa70df308a1cd54e9cdd599d19459ab688553c2287356d9245950ad392728b328a1d8450df42b4e932b0f0aa47125caa9304d2f2c90b8894509b7924e44cc3d3a6f5728b3a1987bb567a251aba03a723a69c911e9124f0a63366470e0a538dcacc6e1d523b4a71b9e4c123573831c2a4bb2ac67a6113a94e9260eab1f4f388f4c294dace2ee2ba26947154e488dda92a22b654eca95116ce5c6b6688734cc277b4da90d81390d2ce23aac91a8ae394479e52511574d5d4ec896569e6ecb2752488e5cdd920862f7b291d55b4da89a5daa2189b91a7a519c9acc28cd28e2d7e0de89c7162c793921a52446d396657c91769c6e3bf09364da71a371c46d2694715b2b71bd134b57837267a2694717a5b90f1c216dc493ee2921d8929a392c9f06dc493964d832e510c696759aa18d34b36a486da8cd0995363b2511fc2884eac1d928863f85299b7a289a560725d1b9144e34bc95696331a5acd258198d3c9264ab6d634a49f8d32c24a606e34fd56538c8cdf9a6d4c2a8d2caa891c986354b025f05233c7091b6ac8fb785e753b83725f1f6954cdbd144d2b7a71a4d5cacce58ca701c4cc29b5441e155337216f16b34fe4d58a44e4bb2c5bb136a0cdb309b8dab16564bf25716da4e5d5e561a8ab78e5635e87223d144cf28548b4cd3fa56e1a9a38de30c5f15533c946f4cd54fc19ca9bcea953b0a86cc5a64a5307add570ce1c7510e26ec392b8d307c2f569cb397571619a5756477d596705cb12754c8f4ad93a30571cac54e275e10d58d534ccf0520366188e2d33a60b2bb01d4ed2a243544ed14c1f296acf1a60a89
    rfl rfl

set_option maxRecDepth 6000 in
private def root107_20 : CheckedMod ctx107 4 524289 9007199254728607 [20, 1] :=
  CheckedMod.packed 6 7 4
    0x5393ac5f15b9f7583caf61d7a2b7e2946ebd15bb2a5875e8add8c31a4a456ecdc8ad6fe8ec97291eb2e7d8a67cf5523ea5d3e7b48ea6297f3c9510e4eb0be52ed237585f510d59539bba449439eeb214a353b3968946ba952a24a9e89691aea48d97974a128d752e2fa678bf21a52390e2fafd3d2371f517ce2541bee330a51a9c82e51a869c31aea5c6170e349985c7def695de2be87577acfa64694343ac657fa5260d42c90ae78c2eb0bda744a3bd85f4b0852d0e74f286875ee96309d345f3a6947d2a21349d5ce3b21a27797f9478b17517cef2fe4a9fa589f3d4309450b36eaad65f7a3ee1454b8fb16f9d2a2161ed44599df938fd3684a2c9872dc9d549a514269a54590c56f7a2ced78e893156716c748d2b5c7f5d6938c538b39dbeea584f48d2cc5919a79cf24765bd3ce77348e2c9a569bb63975b5f8b44a39ec72eb7a8cc363b22f9491d4e28a6511d576543abc5de9d4753892966573d169e874e16719dea1df21648573baa90efab2928b9ef0df21e6bc46cdebc91552778e1b2a49284f39deb8a713cf39e34aa9a2694f7c7d39cdc9f38a44d2f44899e6c2f2239446ba723ddf61235f39d8aa34bd11b97a5da26e5efafdf6123a32cde8a34bcefbc6c499591c4f7aaf9f4cd34a389ef9291a56c5e34ada258bbf4b18a5b2a54617b2dcee569a71a575b6a529617994693162f6e65d8ce348a165c9348d2f45975add4e937f1b93b2993d4fdcc289479f7ae5248fdd7b11a926a5fb9e4d28f6953078b04f274a9237714af62d4a246fa899bef2474e8a2695bd97a9d245138d2f0cfa1c5a2994f9dbd46683d1fc59cada3e2fdd6390c5949f2873b2dcca715a93e394315d6fb94d327218b18bb94220c9bf61b29a8681b4b9f3c6e4cf17ecd2e513f3b961b39a678cee5a8fe39596d661c67b9c7f5165d6b51fb9866690e2bbcfb3b252e5df622cbb171d18b0f5d6785937a17735d963c2a3cca4f9e2cb168cf2a5fb9ed0aec1e915f92f8b1e751f386874e9d33c9d7def0d511e30a972635293dd7bfe266ec5e7d8a89
    rfl rfl

set_option maxRecDepth 6000 in
private def root107_21 : CheckedMod ctx107 4 1048577 9007199254204319 [21, 1] :=
  CheckedMod.packed 6 7 4
    0xbe088ddbeb9758adf03094bac56e858bddadc8b252eb03115bb2871d60722cb3915af5d12752c5f53a2675aec4c746ac4f35ca898f45d6966ab6ac1d4b4a6ba4c6b2d4b498d29e638675b59ad4c2faa2553b82eb6bf09d6625d66b85129eb3250af6649c857801704f53aa5d70b6d186a75eb3616dbd2aab725d66c2deeae4b6abbbd6d4ebbd89b5a94eb1d1657a2d031e7c61ad65f5c930b9e543ac2f67860d53182f85d9b5e92d31ce9c302635df3c0b4df45d6818d66ae4365bac722856d66513077d4c64e450fcaa493c16b724e5079309de9616fbd2872896b73786a6960e4f7cbafa16d6d7a3969d9adae2aa05b58c25a9c18d58256ebf1498b205adceb914154cc64a660dc8984b09adfa44e2584dae996d6d6bad5450e2de82574f19ecae1816f5c311bb04275bb11ae9bb0c5565ef36eb58ea85b816b5d501babac72bb664bc0b749d5cd34a234936ce5a22caf757e9cab1c193b0c4badd24d639e84e58225ba4bac7050ec2bc4b7d4d152c69d4b1e97cc6c68b5535a2a80d34979934aea9a0adcd01b0bccb416fa96349b4f2a968bb0b4c7856b4d154ab58e77203b2b7289e05ba53cc6bdec513cd177184d644f058ebbdb7305d6f3c0be9344b586cb577346f3945a78258d96d72a60d2c9cd1babbb81e9942e2eeb1e181b34a56cdcd1b6e63924c2fa6b726dc7585f4b6a593ac2f938703812b4f1a214d2c2deed969cae50eae95bf5354ba9d69cb86b6a61d4efc35d64d5b18e1ae82b94e0a923adb98db966aab4aff525a9d90246dd7a9a7a2536b6b765aa6612d8df857524c4b36beb960387189c82cedcc7a2cdcb359dccac8254f459592cd1b8603d228716e583d72c074633b8b4b07aeccb1a279b36e4475e2d9ada38de30c5eb8623b746e589683b9a2678b79596d9937256d682d154475bb55134507a185a145f16265a183d18d5331141a87623d16c26c588be8b4c70d53572ad075dda189a58b693cc7425d9e63aa199682d4b6077d4c1e5a2c6edf5e8be0b79588718aa9b05a0e89
    rfl rfl

set_option maxRecDepth 6000 in
private def root107_26 : CheckedMod ctx107 4 33554433 9007199253155743 [26, 1] :=
  CheckedMod.packed 6 7 4
    0x8f2b22d24c36522e726054659c9859e8bb4ce4c3571c46da711804ae78ceeaa28d7b65119e4de91c5261f2ce37d7930c9d191d95d4de7a65e0b1737db80eb4e7b237d7f798f37f2b246f3f258da5188ec3b1a2aa392c6ac79bf63532c243cf29b059b93d4c6473551e6d56d85cd6d246d8aa3fa673d5360b649ac1669c912544d7eba29ceb6223834c8d3d248a7b82579b585746535fdb4d639308265adcfce6c40fcf445276d34a64c1a81bbe693e8dad8355df969a7bddce278572359f6139a4cdacdae91b8b66766091cebad82556b1a389f6d64f06bb8bb46b3ee5d258d7c1772446d760d6ad889c6e4ec4cb1d714d82d524ebce26a69305bc09451b11b7263aea4a88268bcd73943f1b19b5e33c2bce89a363e4d44693939dcfb93cd736d734a89ceaaf36a2ae2ed1b71ae79bed38dc137adc7e0a279b375306d66de5524c7c239e6a9262c51df85d168b38ebbdad340b9ccbde71699d6faf7f7e3ad7c2f6b2796069e179d112cfe585fd37f3d175b0d02d99a6e68b579b5e059a34e28df5d66bdcb60d3d2ac0e382ec27b1fe9d8f9cd9bf62563ab0822b1ad7491e6fd8d662058d3ba48305a6ee273e1366d673458eeab48a45b0fa2d56784f36496c1a77b09e534898c8ea8ae7184f2ebd119b79df3d51c5d7a233c9c98d3cf28e6adc0f9d5445030bbfe44f339e488db4f2ce48a0e31ab9e339dc80e4723be7620f5b939c75b97cebb1d3a983c9bad8471bccebbeacf25d8efdf3ccf44a37dc818d55cfb8c4b2ecb471f5f59946968bb1a44a03a32da6b9d105d66522ff48183b2472062c793e721128caab934a37d7f64781e4dc87a47664dbec77137ce80e8d925a64dc0e3ff06dc81f5d8b5e7a4ee44eeb32d27733f050792cd513db9f9ceb6b3a27b134b4e95b59d13d708dad39a6d455ad3cdd8239413705cfe4e51eb81a36d37cecae0692ed1b826b9ad01dd5ad1226fdcb4504deb6da34d6b8dc5b4c9bcdaee513cce2cdb92f7d7da451af03176ae06a3bdf5f2d23f7aed5da459b6112bd838aa7ef62c895e75c695ec57e368d67d83b1b6a48e263d703ed258b37044d5df38167d128d681f5d8edad01d6b366940b3e9568de6d5ba36dabd68177d8f047148fc822a247e5532d14973fa65a0c2493df82d051264ee8ce74935a28dfe9dd19e154f347141d29e63aea9a89e07fd782c77d78249ad77a23893930816b9fef1
    rfl rfl

set_option maxRecDepth 6000 in
private def root107_27 : CheckedMod ctx107 4 67108865 9007199219601311 [27, 1] :=
  CheckedMod.packed 6 7 4
    0x7a22c52c96d5e8bc2b5a6d6b1bd6dc6b6b5a568b6293c72e33bd5ad6f4b58e27a531d7abd15b6acae5e98f5ccb519adac6cbf52d4a79755dfb52cd4d1aefe6618ce96a335596928ebad466caad4b35b96757a758f24ad26d25a9d573ab2fad3e64b58da07d5264e1ae6d5a66df5eb8b4bcae68f57a6af1356cdabd53c528d59adcbcb8bcd2b1eb35be76954de8f5d3af4c6f4dae85b8d65de9b2cabc73d2ac6d56f74ab9b58ee7ab352d16a93d9655239d38625b54bb6b4f0eaf25995a538b25a5d697fe54ceb5babdadd49956d36d35597f5b7a72d392b13d95d5e39d68a9b757bca95bad2fbd6356d9b591c4b5bac892d4da7eeb75acab69b54aab5b6e4e28daa55cea569b33ccb5b624b53c5a8a64a3d7d316b32d75b71ca1757975c93af1afabcd24dd36e17566756bc4b4babd1d65a3a9665ad6e29ea78ae9c495d592e8cd73afadb9e2add78f24a25d6b9ee9cab1d73a49c312dde6a75d6975b95491e29a46cd58a5ad75b4f548577e9c52d7b2ba7aa3b4dccbf1ebf16ddd5214f16e54b5e8113c5736e98717d7b7e4ec26eb319dd5330ba9c7ed4a3d5b495573d36b9eb939758db529e2d52fbd5fb938f58f3291e2d335bd1a5e9c5a7de8f5ced573f4a6f251ebf1c9a4d5b99cfb529ad8e51356cbd3ad939b1562b5f67c29ceae2fddab4e19f156ecdacc9b56cd0b3568b16da4e5cb2ac9db92b8b4fb3eeb495c6d38559ee46f15aeb6b6b2a6fb6d1a6b3792ad5be566eb5ab8bd32d179de3565859a6e7be4ec34cccada55e299327579559e6ebc38cf73ef6c6298e79b1c95b7554e394aee9a7a59b9f7b537326faeb4b0b2af59ea7199d961655e89
    rfl rfl

set_option maxRecDepth 6000 in
private def root107_33 : CheckedMod ctx107 4 4294967297 9007199152492447 [33, 1] :=
  CheckedMod.packed 6 7 4
    0x1ad6f5314bded63523ee539c51688afd637de894efbc4c46b579bef7be94b58eb7a2cd4eca4a6734655a4f2955629d63ecb719ab83f1a9486b0b467753ac6a5b99ccd8c95c29cd4efcd2b096b4c79a9ebc25566d63d0b2fe1464a67dcc1515c7ab9329af7e33aef4b58ebce4aae136a946a78f52615a167a3d7c2c531bd36ba86de3bd8a5b8de9bd8c5e9475bd92ae6d63b9eafbc4b61966c3ef7a1f56f49697d6570bfc4e50c52fbdafc98cd5c35a5f7bc616198cdf559896d63e966ae0fb1ae71fc15a666128f5edc3464a67aeb2e8ab95ed743a9251666b450e7ad85bcafcded73296a756a25b33b995928b3d7d79666b56cbd9d4abbce1516bd21494389696eb2bbfa512c7124a1b342d13d68caf7a2af35a5d7a5664c51729aca753a5424aca2952b8dc26c5895386b0fb194b546128f5a6c6c286fb9736a47af49994d06c6e306938f9c6932fb1707d98528f5ca31a9dd9527829952931af868c989695128f5f7b1647abd368f57dec2312a5abef61944b53975b2e7aaac6a75dec4ca47afb2bbd84a3d75384cf251eb61cdf3b216e5572a3d76391330aba271baec855cb5709b79576510abdc6d67d9855d62ca9e6e5cfb2b2bdf6d5386ea0d6728855b5e6f998672b58e69567dcaecf9dd0becacae722cce88993caea0e56e6651cbb3a22999ee42c9c373e7936e5cfc2cf50d10defe14ab9fc15385551d77e173f4a9ab896b99854d33d49bef5d7d14abee7d6661554d2bcc56cbeb6b9e9a5a68636173e6f5cfc2cd615a54689
    rfl rfl

set_option maxRecDepth 6000 in
private def root107_34 : CheckedMod ctx107 4 8589934593 9007194857525151 [34, 1] :=
  CheckedMod.packed 6 7 4
    0x17493e8a4d73964522eaeb4693c99fb943757bb452e773aacb229aace7974914b5350eb9c8a6631474ce49722ec2ae7a299175a565914d72bacba48a561168d59335d1c5aeae7ad68cc52cf556747375eabe30a3b091a5738942f9e18c2bbf5bc1a76e91fd3c28e2d2efd9ddb925759762a5d24b1a5e752493bf0ea8e8a6c5a5df9d1d2e914eacbacf24906a0e8d4b0a1f975a00f3d498ce47b5b142c1b0ae66c0d88553ab395d0ae66dc399b6abe73d12ab0e6ffc2790d5968c2791fe93146724f2eaf3fe2851d2a7a5cd4583e8c2a6cdac317d1872f4346f62d510d63168f362ac5fc1af15489e2c5079bea350ec22f9e99be6be956383cff6917cd85e13aa1ce56977fa98d4d518439bcff7a7d70525123d5eb1fc1d93588bd81b6c3ef63829e7509d7b09d4ba3723e8ab542323cffb55ada4a277cdb69f3c6751b51486db4f9b116aaa323fd4930af579fb44573daa8aea2e791d548757aa87745423aaaa7c22a0f446bd54ada309eb0a8ea6223d2454ddc2eb62575f3e369e15633e88c9e155b8b4914abd11499e28ec17c5aa25933144b2451ace73c1e6b392747db73b4312c99d6e4369bbb162593a4eda6ea4db499bd3b54248fcee6286b19d1964f56782ac25ae7035aa91bb73cab096bc40e1a967a2275e0eea8daab76e792d7319da6d558b08dc2a60ebc1d6aa611f73555783daecf1b4db571cdabadec60ae6f5ca6b52d51701
    rfl rfl

set_option maxRecDepth 6000 in
private def root107_40 : CheckedMod ctx107 4 549755813889 9007186267590559 [40, 1] :=
  CheckedMod.packed 6 7 4
    0x764cb1a62b74aeb871392d2a5952b4f5a5e8adbac97bef44e65a272d7635748a476564f595a554bacb32ad2ea6d269d65e353526aceb55352a797498eed24765d66f4af228debf5954932bac2be2d64a6b4d779f65c9aded2925eab92eb35bf25a7bf5795d18e6d4925e76a6d55eb2ed5f4cdaec5a25e6a716aa4b2e73aeb3d3592f569d5e9aac93d92badfa2929575958efa4aa7dc5afb69f958e4ecad6e71f7a7975bf2cabc6cbcfaae536fca9bd5975b6ab6b936b195958ad6b5d8b36b8ab54e9d95a6b64912b32d75ba2a749f57265aeb7eb7a924517d655248cb511e3ab5245566a43a965dabe593d4cad3af2c9a779a3b32aa759ed7a572c6edebad73daf962d6f5979da524efbba9d4cdb2eb72b1dd512cae764a75ebe349af8d26fd58c2e294f7d4a4f2914a75b8b32bb6af264ad76a729d7252c8775aebeba927b9cd65a5492bd359534a53aa9a4bd5535cfbb21b2ecb369549e676569266a936646b1a6bafbd758a49b199e9756a4cab5acb4a925b5ac6752633d87959362d555f64f2b1c9d67d9eb4ee95a39a555cbad6bab3b87768e4ea555f6aeb5667438a995975b995269f172c6aeb7d516973d0b3959f13b9f5e7a719bbb54595ca4d95c9f35b2a5579f67ad3a86acb8d2f4ea7aa9c6e7a7532cfd272af4dcfaccf9b16567ae7f2a54e89
    rfl rfl

set_option maxRecDepth 6000 in
private def root107_41 : CheckedMod ctx107 4 1099511627777 9006636511776671 [41, 1] :=
  CheckedMod.packed 6 7 4
    0x123336aa4a6464f2a6e8f5859f2cd1eaa4ca6964ce88f64b4c72672ad346cf5b586652366a336b467229a5d5eb6e92b1467246a6593ce49668f439bd6eb329ae5a5d668d4b2579eb0ca53ce4af59b398d3867add916133192dac89e2c37826b6bd8c333a518734c58ad6c24cfad86669b19e28c9376d759145d898e1613591926f743accdcd64953985169b19d1adb72a65cd392a658374c9aca9f96164d8a29ce5599f0cb21e524bae70b3d6d68933953af2899ae8b19a38b608a89e7d771336dca51513cfa94a6734289ad6e0a428a7e163336e1c334eb133cb371a7945a53a7162696a2b2673528a90e69f8f395372628eb4ccc6d639a86232b6a6f36b2895bdac8a5ad650edad936d666652d36b2b6b5b1b16e37b5999d5c94c6924731a94c942d1cddeb72a54d635999bb9ae12231ead65f5923cc2d21d0c398495cd70923973cb2faa926adbb944716badc6153dabb08a5d6a8c428ebf15d437a860eec56af0854ee6ab1b90a86f570a2b6aa78d191479da58e54db9c91f61eba89138f33448773d9d09cb2761b8cdec244e3adcb31db3398b72a7e8669c58966cc5b2677331e4f3b5b7a99b608c94669c7717adce9d54dae16b2a45d6b8d3af5b98c51eb62c57abd76593c0f3c16d53619f6dd8b0cc59350dc6f03b58c6952b8bda6f5d49e6f5b723953dec583b5667247163eb9226a53926b6a8fb94651701
    rfl rfl

set_option maxRecDepth 6000 in
private def root107_46 : CheckedMod ctx107 4 35184372088833 9005537000148895 [46, 1] :=
  CheckedMod.packed 6 7 4
    0xc4991eb3c97334e5d64ae39d94ae52b2b64fcfa29a1a1d927d14cc53734fa4ce9ae9277d4a72499f723a990759174e8d6e754a8eb35d6baa6b964684874464a1a9bb17686edd368a5bd1b8f446e92f69ff734f9a325ceded3fd3934519854b526e746e496d7cf74dabf1190a15ab691d4916a4b13ad1e15dcea2d27d66263c1db8d69df3ae1766ba77fc89b4fb62dd4e1c29d64b931460fa5ae627be891fd7319527944c1b33de69d37b8a77cd365f35a24e88597fa53be79313a6924eb32fdbd64b58597ed1152a4d7bfb44e189a9823152913779d1829152b5fe26d436289a26ab0a3e68c54309deff5344cdbc215294dff82c89c8760eb264c688e0b26ff5a14f0bda7eeaec8a44c3f94d5845f943b253accc65a250dd922535599f45289e54c9422d3ff25a635348966997fac8be7aada293b4ffc1165f6ec90a9acc24854d65b74ea6b2d854361b8748a953db75e8c9453adb9bd22854cec9a1ad5e08c93e9e1af05a2914d4eb3c5a48a5a6dbb06a29322ede78248cf7dc242769b98a3093dad446cdb727435174d160e7999349db599b093a56cc74d0d256cf37bda6289a292db7349a3ad3af6ad4b588a5aa530be96a28c5f75a8ebb0bd44e9691cda8b3375ad659244d8c96d13491eed6c1e14a87a32c5d952a74a976fb6ed56651f01
    rfl rfl

set_option maxRecDepth 6000 in
private def root107_47 : CheckedMod ctx107 4 70368744177665 8970352628060063 [47, 1] :=
  CheckedMod.packed 6 7 4
    0x396c7ac91d5a3d648a42edec391ec5c7cdac6559cd1ff0e72e2c3cfe63558ef62dd16d54fabeb479c8a5bb42711ba3d2a2fdcd6325728b1f5b5ce0e572f35116b3beed3ca9c6732ce3f1d8a7a2fbb57f4ce3b14f223aa6a4b23d654c22f669c79cb0a6b5a85472ce20e162a3996aa152dbab4b556479c8a7bb5913cdab351743aded59a8d5492acd3cf3aa349448a356592a5ae521d74af4352639bd52d729e56aab33914b2b89c7622d68e6b2f6a554317bee599c8d6c6a854d2b151bec2d8d50a9df45ac738e1aac53cbac8a5b357e472c97630d1ac766975723b226c547a3173b542a7b9f631aa1535b45d655229584e5b23d2ac8e699bec499e2e59d162a399c97347668f3aab12392a6b55a475eb1266317de8ecee3eea71ad56d31cd38d6aab1acaf5d6d9a6d65b5490eb9bf64858a1ed66b35ec23a299a7ad854345ed6eb5853e76dcf3ea5964453791a4de3ba379362cb8b49d11bd9c6b3c53758c8c999c79db73d6eb716b3a13c8c999dad66775f6b51e6c7b718ce59133ba694d1ba88d3aebcc519c69d6a4475ce4ba949a3b2b91ebe17f33871ccda731d33af5da1df73ef3ba67e17ef385f44f1851b9fbe3ef3e4eb8d2292b9234fbd1fd5ece36a9
    rfl rfl

set_option maxRecDepth 6000 in
private def root107_53 : CheckedMod ctx107 4 4503599627370497 8899983883882399 [53, 1] :=
  CheckedMod.packed 6 7 4
    0x691c99cb2e9e45f4a23cfe5666ac96ab339a366e7abf24f13b95c61d6bc13cbab99b6faa70aefe6ac93785fb33566164f748ebe9e6af953bdf859574facb9ab32b25d617d9d9d325f6653becabe28df3d23cef7ed5169647308715f3b1fcbcb99de9cb9d96ac61a23b1fd3479a72ca26ce3bec7ee144ccaa8d9a48a7d358dfda6b332ac6fe8ab64d9aec3a248b2b2c55b273534693becf46c7cdd8a3572b1fe8d31b7a4eae563fe9d6189583a4035b395f54fad36faa7d68862d5dede34eaae9f090f49cb1b579349e3f12ea9deeaa76aeec3146afd28d618a356e384b2509c7b1c259284e3d34a8c94671ec709646d38f532cd7cf4619b9579198a3c9bb31db9d274676e54cf379e29284f38ee3ae77db953b1a55cf09ae362eae54eaf3a9dbec5f6a8e39531bc6dd13cd5d7237e0995dadfa67870d2ed749ba8b269af6bb4b2afaaed2f4ed770cd5f01
    rfl rfl

set_option maxRecDepth 6000 in
private def root107 : CheckedMod ctx107 5 1 9007199254740991 [1] :=
  CheckedMod.branch 0 [16] rfl rfl
    (CheckedKids.cons (a := 6) rfl root107_6
      (CheckedKids.cons (a := 7) rfl root107_7
      (CheckedKids.cons (a := 13) rfl root107_13
      (CheckedKids.cons (a := 14) rfl root107_14
      (CheckedKids.cons (a := 20) rfl root107_20
      (CheckedKids.cons (a := 21) rfl root107_21
      (CheckedKids.cons (a := 26) rfl root107_26
      (CheckedKids.cons (a := 27) rfl root107_27
      (CheckedKids.cons (a := 33) rfl root107_33
      (CheckedKids.cons (a := 34) rfl root107_34
      (CheckedKids.cons (a := 40) rfl root107_40
      (CheckedKids.cons (a := 41) rfl root107_41
      (CheckedKids.cons (a := 46) rfl root107_46
      (CheckedKids.cons (a := 47) rfl root107_47
      (CheckedKids.cons (a := 53) rfl root107_53
      (CheckedKids.nil rfl))))))))))))))))

private lemma lift_107 {a b c d e f : ℕ} (S : List ℕ)
    (h : checkLiftRows (buildSRows 107 46 4 a b c d e f S) = true) :
    OrbitGood 107 [a,b,c,d,e,f] :=
  orbitGood_of_checkLiftRows (by norm_num) (by omega) rfl rfl S h

private lemma horb_107_0 : OrbitGood 107 [1, 2, 3, 4, 5, 6] :=
  lift_107 [113, 326, 353, 129, 110, 274, 146, 185, 197, 155, 195, 240, 236, 344, 361, 152, 299, 359, 18, 201, 256, 143, 167] rfl

private lemma horb_107_1 : OrbitGood 107 [1, 2, 3, 34, 36, 37] :=
  lift_107 [113, 261, 374, 302, 136, 264, 110, 334, 275, 366, 250, 340, 204, 159, 195, 215, 120, 124, 109, 116, 122, 3, 114] rfl

private lemma horb_107_2 : OrbitGood 107 [1, 5, 6, 7, 8, 13] :=
  lift_107 [110, 302, 185, 368, 306, 246, 165, 296, 195, 268, 356, 338, 136, 353, 359, 243, 113, 177, 233, 272, 10, 124, 1] rfl

private lemma horb_107_3 : OrbitGood 107 [1, 5, 6, 11, 16, 17] :=
  lift_107 [110, 192, 209, 320, 268, 368, 215, 310, 132, 152, 338, 229, 309, 344, 335, 260, 108, 118, 142, 134, 206, 191, 111] rfl

private lemma horb_107_4 : OrbitGood 107 [1, 4, 6, 7, 13, 25] :=
  lift_107 [108, 211, 248, 304, 181, 246, 157, 155, 197, 125, 281, 344, 183, 216, 267, 295, 334, 145, 146, 158, 109] rfl

private lemma horb_107_5 : OrbitGood 107 [1, 3, 4, 5, 7, 24] :=
  lift_107 [174, 125, 299, 215, 256, 197, 206, 281, 150, 195, 257, 285, 183, 333, 236, 341, 146, 152, 362, 233, 171, 234, 137, 5, 337] rfl

private lemma horb_107_6 : OrbitGood 107 [1, 3, 4, 5, 7, 35] :=
  lift_107 [167, 236, 232, 326, 369, 244, 132, 299, 209, 134, 124, 233, 229, 191, 288, 373, 148, 13, 123, 249, 136, 135] rfl

private lemma horb_107_7 : OrbitGood 107 [1, 3, 4, 34, 35, 38] :=
  lift_107 [167, 118, 340, 264, 327, 176, 341, 220, 216, 115, 219, 164, 226, 127, 367, 326, 239, 274, 114, 192, 5, 162, 155] rfl

private lemma horb_107_8 : OrbitGood 107 [1, 7, 8, 9, 10, 17] :=
  lift_107 [127, 325, 297, 178, 288, 374, 346, 250, 362, 202, 347, 299, 179, 164, 129, 233, 241, 115, 138, 249, 34] rfl

private lemma horb_107_9 : OrbitGood 107 [1, 3, 4, 5, 7, 48] :=
  lift_107 [174, 278, 171, 215, 297, 131, 180, 340, 341, 359, 218, 304, 125, 115, 261, 223, 183, 123, 172, 282, 113, 108] rfl

private lemma horb_107_10 : OrbitGood 107 [1, 8, 9, 17, 25, 26] :=
  lift_107 [110, 215, 325, 327, 348, 233, 177, 138, 363, 115, 209, 278, 261, 334, 296, 122, 116, 137, 164, 222, 127, 109, 121] rfl

set_option maxRecDepth 16000 in
private lemma sieve_107 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 107 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 107 ≤ s * x i % (7 * 107) ∧ s * x i % (7 * 107) ≤ 6 * 107 := by
  refine prime_sieve_of_certs (p := 107) (m := 53) (depth := 6)
    (by norm_num) (by omega) rfl (by change 53 < 64; omega)
    bm_107 orbs_107 root107.cert hbm_107 root107.proper root107.checked ?_
  intro oi hoi
  have hbound : oi < 11 := by simpa [orbs_107] using hoi
  interval_cases oi
  exacts [horb_107_0, horb_107_1, horb_107_2, horb_107_3, horb_107_4, horb_107_5, horb_107_6, horb_107_7, horb_107_8, horb_107_9, horb_107_10]


private def PrimeSieve (p : ℕ) : Prop :=
  ∀ x : Fin 6 → ℕ, (∀ i, ¬ p ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, p ≤ s * x i % (7 * p) ∧ s * x i % (7 * p) ≤ 6 * p

/-- A point `q + f` with `q` an integer and `1/7 ≤ f ≤ 6/7` is at distance at least `1/7` from
`0` on the unit circle. -/
private lemma dist_ge_seventh (y f : ℝ) (q : ℤ) (hy : y = q + f) (h1 : 1 / 7 ≤ f) (h2 : f ≤ 6 / 7) :
    dist (y : UnitAddCircle) 0 ≥ 1 / ((6 + 1 : ℕ) : ℝ) := by
  rw [dist_zero_right, UnitAddCircle.norm_eq, hy]
  have h7 : ((6 + 1 : ℕ) : ℝ) = 7 := by norm_num
  rw [h7, ge_iff_le]
  generalize round ((q : ℝ) + f) = m
  rcases le_or_gt (m - q) 0 with h | h
  · have h' : ((m : ℝ) - q) ≤ 0 := by exact_mod_cast h
    rw [le_abs]
    left
    linarith
  · have h0 : (1 : ℤ) ≤ m - q := h
    have h' : (1 : ℝ) ≤ (m : ℝ) - q := by exact_mod_cast h0
    rw [le_abs]
    right
    linarith

/-- A residue `s x mod 7p` in `[p, 6p]` makes `s / (7p)` a lonely time for the speed `x`. -/
private lemma lonely_of_mod (p s x : ℕ) (hp : 0 < p) (h1 : p ≤ s * x % (7 * p))
    (h2 : s * x % (7 * p) ≤ 6 * p) :
    dist ((((s : ℝ) / (7 * p : ℝ)) * (x : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 + 1 : ℕ) : ℝ) := by
  have hN : (0 : ℝ) < 7 * p := by positivity
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = s * x / (7 * p) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = s * x % (7 * p) := ⟨_, rfl⟩
  rw [← hr] at h1 h2
  have hdm : ((s : ℝ) * x) = (7 * p : ℝ) * (q : ℝ) + (r : ℝ) := by
    have := (Nat.div_add_mod (s * x) (7 * p)).symm
    rw [← hq, ← hr] at this
    exact_mod_cast this
  have h1' : (p : ℝ) ≤ (r : ℝ) := by exact_mod_cast h1
  have h2' : (r : ℝ) ≤ 6 * (p : ℝ) := by exact_mod_cast h2
  refine dist_ge_seventh _ ((r : ℝ) / (7 * p : ℝ)) (q : ℤ) ?_ ?_ ?_
  · rw [Int.cast_natCast]
    field_simp
    linear_combination hdm
  · rw [le_div_iff₀ hN]
    linarith
  · rw [div_le_iff₀ hN]
    linarith

/-- AM-GM for six nonnegative reals. -/
private lemma amgm6 (z : Fin 6 → ℝ) (hz : ∀ i, 0 ≤ z i) : ∏ i, z i ≤ ((∑ i, z i) / 6) ^ 6 := by
  have h := Real.geom_mean_le_arith_mean_weighted (s := Finset.univ) (fun _ => (1 / 6 : ℝ)) z
    (fun _ _ => by norm_num) (by simp) (fun i _ => hz i)
  have hl : (∏ i, z i ^ (1 / 6 : ℝ)) ^ 6 = ∏ i, z i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hz i)]
    norm_num
  have hr : ∑ i, (1 / 6 : ℝ) * z i = (∑ i, z i) / 6 := by
    rw [← Finset.mul_sum]
    ring
  rw [← hl, ← hr]
  exact pow_le_pow_left₀ (Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hz i) _)) h 6

/-- AM-GM in natural numbers: `6^6 ∏ w ≤ (∑ w)^6`. -/
private lemma amgm6_nat (w : Fin 6 → ℕ) : 6 ^ 6 * ∏ i, w i ≤ (∑ i, w i) ^ 6 := by
  have h := amgm6 (fun i => (w i : ℝ)) (fun i => by positivity)
  have h' : (6 : ℝ) ^ 6 * ∏ i, (w i : ℝ) ≤ (∑ i, (w i : ℝ)) ^ 6 := by
    have h6 : ((∑ i, (w i : ℝ)) / 6) ^ 6 = (∑ i, (w i : ℝ)) ^ 6 / 6 ^ 6 := by ring
    rw [h6, le_div_iff₀ (by norm_num)] at h
    linarith
  exact_mod_cast h'

/-- The sum of the speeds is at most the subset-gcd sum. -/
private lemma sum_le_gcd_sum (w : Fin 6 → ℕ) :
    ∑ i, w i ≤ ∑ S ∈ (Finset.univ : Finset (Fin 6)).powerset.erase ∅, S.gcd w := by
  have himg : ∑ i, w i = ∑ S ∈ (Finset.univ : Finset (Fin 6)).image (fun i => ({i} : Finset (Fin 6))),
      S.gcd w := by
    rw [Finset.sum_image (fun a _ b _ hab => Finset.singleton_injective hab)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.gcd_singleton, normalize_eq]
  rw [himg]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro S hS
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hS
    obtain ⟨i, rfl⟩ := hS
    simp
  · intro _ _ _
    exact Nat.zero_le _


end LRCFullSound

open Finset LRCFullSound

-- Step H2 of reduction LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R1 (reductions/LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R1.lean)
-- Credit: @julianibarz

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1.H2 := by
  intro w hpos _ _ _ hdiv _ h7hi _ hsum
  by_contra hno
  have h7lo : 1 ≤ (Finset.univ.filter (fun i => 7 ∣ w i)).card := by
    obtain ⟨i, hi⟩ := hdiv 7 (by norm_num) (by norm_num)
    exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩
  have forceDivisor (p : ℕ) (hp : 0 < p) (hsieve : PrimeSieve p) : p ∣ ∏ i, w i := by
    by_cases hd : ∃ i, p ∣ w i
    · obtain ⟨i, hi⟩ := hd
      exact dvd_trans hi (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    · obtain ⟨s, hs⟩ := hsieve w (fun i hi => hd ⟨i, hi⟩) h7lo h7hi
      exact False.elim (hno ⟨(s : ℝ) / (7 * p : ℝ), by positivity,
        fun i => lonely_of_mod p s (w i) hp (hs i).1 (hs i).2⟩)
  have smallDivisor (j : ℕ) (hj2 : 2 ≤ j) (hj7 : j ≤ 7) : j ∣ ∏ i, w i := by
    obtain ⟨i, hi⟩ := hdiv j hj2 hj7
    exact dvd_trans hi (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  have h12 : 12 ∣ ∏ i, w i := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (by norm_num : Nat.Coprime 4 3) (smallDivisor 4 (by norm_num) (by norm_num))
    (smallDivisor 3 (by norm_num) (by norm_num))
  have h60 : 60 ∣ ∏ i, w i := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (by norm_num : Nat.Coprime 12 5) h12 (smallDivisor 5 (by norm_num) (by norm_num))
  have h420 : 420 ∣ ∏ i, w i := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (by norm_num : Nat.Coprime 60 7) h60 (smallDivisor 7 (by norm_num) (by norm_num))
  have h5460 : 5460 ∣ ∏ i, w i :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 420 13) h420
      (forceDivisor 13 (by norm_num) sieve_13)
  have h103740 : 103740 ∣ ∏ i, w i :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 5460 19) h5460
      (forceDivisor 19 (by norm_num) sieve_19)
  have h3215940 : 3215940 ∣ ∏ i, w i :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 103740 31) h103740
      (forceDivisor 31 (by norm_num) sieve_31)
  have h118989780 : 118989780 ∣ ∏ i, w i :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 3215940 37) h3215940
      (forceDivisor 37 (by norm_num) sieve_37)
  have h4878580980 : 4878580980 ∣ ∏ i, w i :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 118989780 41) h118989780
      (forceDivisor 41 (by norm_num) sieve_41)
  have h229293306060 : 229293306060 ∣ ∏ i, w i :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 4878580980 47) h4878580980
      (forceDivisor 47 (by norm_num) sieve_47)
  have h12152545221180 : 12152545221180 ∣ ∏ i, w i :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 229293306060 53) h229293306060
      (forceDivisor 53 (by norm_num) sieve_53)
  have h717000168049620 : 717000168049620 ∣ ∏ i, w i :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 12152545221180 59) h12152545221180
      (forceDivisor 59 (by norm_num) sieve_59)
  have h43737010251026820 : 43737010251026820 ∣ ∏ i, w i :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 717000168049620 61) h717000168049620
      (forceDivisor 61 (by norm_num) sieve_61)
  have h2930379686818796940 : 2930379686818796940 ∣ ∏ i, w i :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 43737010251026820 67) h43737010251026820
      (forceDivisor 67 (by norm_num) sieve_67)
  have h208056957764134582740 : 208056957764134582740 ∣ ∏ i, w i :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 2930379686818796940 71) h2930379686818796940
      (forceDivisor 71 (by norm_num) sieve_71)
  have h15188157916781824540020 : 15188157916781824540020 ∣ ∏ i, w i :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 208056957764134582740 73) h208056957764134582740
      (forceDivisor 73 (by norm_num) sieve_73)
  have h1199864475425764138661580 : 1199864475425764138661580 ∣ ∏ i, w i :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 15188157916781824540020 79) h15188157916781824540020
      (forceDivisor 79 (by norm_num) sieve_79)
  have h99588751460338423508911140 : 99588751460338423508911140 ∣ ∏ i, w i :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 1199864475425764138661580 83) h1199864475425764138661580
      (forceDivisor 83 (by norm_num) sieve_83)
  have h8863398879970119692293091460 : 8863398879970119692293091460 ∣ ∏ i, w i :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 99588751460338423508911140 89) h99588751460338423508911140
      (forceDivisor 89 (by norm_num) sieve_89)
  have h859749691357101610152429871620 : 859749691357101610152429871620 ∣ ∏ i, w i :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 8863398879970119692293091460 97) h8863398879970119692293091460
      (forceDivisor 97 (by norm_num) sieve_97)
  have h86834718827067262625395417033620 : 86834718827067262625395417033620 ∣ ∏ i, w i :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 859749691357101610152429871620 101) h859749691357101610152429871620
      (forceDivisor 101 (by norm_num) sieve_101)
  have h8943976039187928050415727954462860 : 8943976039187928050415727954462860 ∣ ∏ i, w i :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 86834718827067262625395417033620 103) h86834718827067262625395417033620
      (forceDivisor 103 (by norm_num) sieve_103)
  have h957005436193108301394482891127526020 : 957005436193108301394482891127526020 ∣ ∏ i, w i :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 8943976039187928050415727954462860 107) h8943976039187928050415727954462860
      (forceDivisor 107 (by norm_num) sieve_107)
  have hlarge : 957005436193108301394482891127526020 ≤ ∏ i, w i :=
    Nat.le_of_dvd (Finset.prod_pos (fun i _ => hpos i)) h957005436193108301394482891127526020
  have hS : ∑ i, w i ≤ 21 ^ 5 := by
    have h75 : (Nat.choose 7 2) ^ 5 = 21 ^ 5 := rfl
    rw [h75] at hsum
    exact (sum_le_gcd_sum w).trans hsum
  have hfinal : 6 ^ 6 * 957005436193108301394482891127526020 ≤ (21 ^ 5) ^ 6 :=
    (Nat.mul_le_mul_left _ hlarge).trans ((amgm6_nat w).trans (Nat.pow_le_pow_left hS 6))
  norm_num at hfinal
