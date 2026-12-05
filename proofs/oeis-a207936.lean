import OMAStatements.S_oeis_a207936
import Mathlib

namespace OMA.Arrays207936

open OMA.S_oeis_a207936
open PowerSeries

private abbrev Row := Fin 6 → Fin 2

private def legal (r : Row) : Prop := ∀ j : Fin 4,
  let t := ((r ⟨j, by omega⟩).val, (r ⟨j+1, by omega⟩).val, (r ⟨j+2, by omega⟩).val)
  t ≠ (0,0,1) ∧ t ≠ (1,0,0)

private instance (r : Row) : Decidable (legal r) := by unfold legal; infer_instance

private theorem horizontal {n : ℕ} (x : Fin n → Row) :
    (∀ i < n, ∀ j < 6-2,
      (get x i j, get x i (j+1), get x i (j+2)) ≠ (0,0,1) ∧
      (get x i j, get x i (j+1), get x i (j+2)) ≠ (1,0,0)) ↔ ∀ i, legal (x i) := by
  constructor
  · intro h i j
    simpa [OMA.S_oeis_a207936.get, i.isLt, show j.val < 6 by omega, show j.val+1 < 6 by omega,
      show j.val+2 < 6 by omega] using h i i.isLt j j.isLt
  · intro h i hi j hj
    simpa [OMA.S_oeis_a207936.get, hi, show j < 6 by omega, show j+1 < 6 by omega, show j+2 < 6 by omega]
      using h ⟨i,hi⟩ ⟨j,hj⟩

private def next (p q r : Row) : Prop := ∀ j, p j = q j → q j = r j

private instance (p q r : Row) : Decidable (next p q r) := by unfold next; infer_instance

private theorem bits (a b c : Fin 2) :
    (((a.val,b.val,c.val) ≠ (0,0,1) ∧ (a.val,b.val,c.val) ≠ (1,1,0)) ↔ (a = b → b = c)) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private def good {n : ℕ} (p q : Row) (x : Fin n → Row) : Prop :=
  (∀ i, legal (x i)) ∧ (∀ i : Fin n,
    let y : Fin (n+2) → Row := Fin.cons p (Fin.cons q x)
    next (y i.castSucc.castSucc) (y i.castSucc.succ) (x i))

private theorem vertical {n : ℕ} (x : Fin (n+2) → Row) :
    (∀ i < n+2-2, ∀ j < 6,
      (get x i j, get x (i+1) j, get x (i+2) j) ≠ (0,0,1) ∧
      (get x i j, get x (i+1) j, get x (i+2) j) ≠ (1,1,0)) ↔
    ∀ i : Fin n, next (x i.castSucc.castSucc) (x i.castSucc.succ) (x i.succ.succ) := by
  constructor
  · intro h i j
    change x ⟨i.val,by omega⟩ j = x ⟨i.val+1,by omega⟩ j →
      x ⟨i.val+1,by omega⟩ j = x ⟨i.val+2,by omega⟩ j
    apply (bits _ _ _).mp
    simpa [OMA.S_oeis_a207936.get,j.isLt,show i.val < n+2 by omega,
      show i.val+1 < n+2 by omega,show i.val+2 < n+2 by omega] using h i (by omega) j j.isLt
  · intro h i hi j hj
    have hh := (bits _ _ _).mpr (h ⟨i,by omega⟩ ⟨j,hj⟩)
    simpa [OMA.S_oeis_a207936.get,hj,show i < n+2 by omega,
      show i+1 < n+2 by omega,show i+2 < n+2 by omega] using hh

private theorem array_iff {n : ℕ} (x : Fin (n+2) → Row) :
    avoids x = true ↔ legal (x 0) ∧ legal (x 1) ∧ good (x 0) (x 1) (fun i => x i.succ.succ) := by
  have reconstruct : Fin.cons (x 0) (Fin.cons (x 1) (fun i : Fin n => x i.succ.succ)) = x := by
    funext j
    refine Fin.cases rfl (fun i => ?_) j
    exact Fin.cases rfl (fun _ => rfl) i
  simp only [avoids,decide_eq_true_eq,horizontal,vertical,good,reconstruct]
  constructor
  · intro ⟨a,b⟩
    exact ⟨a 0,a 1,fun i => a _,b⟩
  · intro ⟨a,b,c,h⟩
    exact ⟨Fin.forall_fin_succ.mpr ⟨a,Fin.forall_fin_succ.mpr ⟨b,c⟩⟩,h⟩

private theorem split_good {n : ℕ} (p q : Row) (x : Fin (n+1) → Row) :
    good p q x ↔ (legal (x 0) ∧ next p q (x 0)) ∧ good q (x 0) (fun i => x i.succ) := by
  simp only [good,Fin.forall_fin_succ]
  have reconstruct : Fin.cons (x 0) (fun i => x i.succ) = x := Fin.cons_self_tail _
  rw [reconstruct]
  constructor
  · intro ⟨⟨a,b⟩,c,h⟩
    exact ⟨⟨a,c⟩,b,h⟩
  · intro ⟨⟨a,c⟩,b,h⟩
    exact ⟨⟨a,b⟩,c,h⟩

private abbrev Chain (n : ℕ) (p q : Row) := {x : Fin n → Row // good p q x}

private noncomputable instance (n : ℕ) (p q : Row) : Fintype (Chain n p q) := Fintype.ofFinite _

private def splitChain (n : ℕ) (p q : Row) :
    Chain (n+1) p q ≃ (Σ r : {r : Row // legal r ∧ next p q r}, Chain n q r.val) where
  toFun x :=
    let h := (split_good p q x.val).mp x.property
    ⟨⟨x.val 0,h.1⟩,⟨fun i => x.val i.succ,h.2⟩⟩
  invFun y := ⟨Fin.cons y.1.val y.2.val,(split_good _ _ _).mpr (by
    simpa only [Fin.cons_zero,Fin.cons_succ] using And.intro y.1.property y.2.property)⟩
  left_inv x := Subtype.ext (Fin.cons_self_tail _)
  right_inv y := by rcases y with ⟨⟨r,hr⟩,⟨x,hx⟩⟩; rfl

private abbrev Legal := {r : Row // legal r}

private def splitArray (n : ℕ) :
    {x : Fin (n+2) → Row // avoids x = true} ≃
      (Σ p : Legal, Σ q : Legal, Chain n p.val q.val) where
  toFun x :=
    let h := (array_iff x.val).mp x.property
    ⟨⟨x.val 0,h.1⟩,⟨x.val 1,h.2.1⟩,⟨fun i => x.val i.succ.succ,h.2.2⟩⟩
  invFun y := ⟨Fin.cons y.1.val (Fin.cons y.2.1.val y.2.2.val),(array_iff _).mpr (by
    exact ⟨y.1.property,y.2.1.property,y.2.2.property⟩)⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact Fin.cases rfl (fun _ => rfl) j
  right_inv y := by rcases y with ⟨⟨p,hp⟩,⟨q,hq⟩,⟨x,hx⟩⟩; rfl

private noncomputable def v (n : ℕ) (p q : Row) : ℤ := Fintype.card (Chain n p q)

private def step (f : Row → Row → ℤ) (p q : Row) : ℤ :=
  ∑ r : {r : Row // legal r ∧ next p q r}, f q r.val

private theorem succ_v (n : ℕ) : v (n+1) = step (v n) := by
  funext p q
  simp [step,v,Fintype.card_congr (splitChain n p q),Fintype.card_sigma]

private theorem zero_v : v 0 = fun _ _ => 1 := by
  funext p q
  have : Unique (Chain 0 p q) :=
    { default := ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩
      uniq := fun _ => Subtype.ext (funext fun i => i.elim0) }
  simp [v]

private def total (f : Row → Row → ℤ) : ℤ := ∑ p : Legal, ∑ q : Legal, f p.val q.val

private theorem value (n : ℕ) : a (n+2) = total (v n) := by
  have h := Fintype.card_congr (splitArray n)
  simp only [Fintype.card_sigma] at h
  unfold a total v
  rw [← Fintype.card_subtype,h]
  push_cast
  rfl

private def rowIndex (r : Row) : Fin 64 :=
  ⟨32*(r 0).val + 16*(r 1).val + 8*(r 2).val + 4*(r 3).val + 2*(r 4).val + 1*(r 5).val, by omega⟩

private def code (r : Row) : Fin 22 :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 0, 0, 4, 5, 0, 6, 7, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 10, 0, 11, 12, 13, 0, 0, 0, 0, 0, 14, 15, 16, 0, 0, 17, 18, 0, 19, 20, 21] (rowIndex r)

private def table : Fin 8 → List (List ℤ) :=
  ![
    [      [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
      [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
      [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
      [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
      [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
      [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
      [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
      [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
      [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
      [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
      [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
      [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
      [1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
      [1, 1, 1, 1, 1, 1, 1, 1, 1],
      [1, 1, 1, 1, 1, 1, 1, 1],
      [1, 1, 1, 1, 1, 1, 1],
      [1, 1, 1, 1, 1, 1],
      [1, 1, 1, 1, 1],
      [1, 1, 1, 1],
      [1, 1, 1],
      [1, 1],
      [1]],
    [      [1, 2, 2, 4, 2, 3, 3, 4, 9, 2, 3, 2, 3, 6, 3, 3, 7, 4, 7, 6, 9, 22],
      [1, 3, 2, 8, 5, 2, 6, 4, 22, 13, 5, 15, 10, 2, 6, 4, 16, 10, 4, 12, 8],
      [1, 2, 3, 6, 6, 2, 4, 8, 16, 15, 5, 10, 6, 2, 4, 6, 12, 12, 4, 8],
      [1, 6, 3, 4, 4, 2, 16, 8, 10, 10, 5, 4, 4, 2, 12, 6, 8, 8, 4],
      [1, 2, 5, 2, 4, 3, 6, 15, 6, 12, 16, 6, 12, 2, 4, 10, 4, 8],
      [1, 3, 4, 2, 6, 3, 9, 12, 6, 10, 12, 6, 4, 2, 6, 8, 4],
      [1, 3, 2, 15, 9, 3, 9, 6, 4, 12, 8, 10, 6, 2, 6, 4],
      [1, 2, 6, 12, 9, 3, 6, 12, 4, 8, 4, 8, 6, 2, 4],
      [1, 12, 6, 6, 6, 3, 8, 8, 4, 8, 4, 4, 4, 2],
      [1, 2, 5, 2, 4, 13, 5, 10, 2, 4, 10, 4, 8],
      [1, 3, 4, 2, 8, 10, 5, 4, 2, 6, 8, 4],
      [1, 3, 2, 3, 9, 6, 10, 6, 2, 6, 4],
      [1, 2, 9, 3, 6, 4, 8, 6, 2, 4],
      [1, 6, 6, 3, 8, 4, 4, 4, 2],
      [1, 3, 2, 8, 5, 2, 6, 4],
      [1, 2, 3, 6, 6, 2, 4],
      [1, 6, 3, 4, 4, 2],
      [1, 2, 5, 2, 4],
      [1, 3, 4, 2],
      [1, 3, 2],
      [1, 2],
      [1]],
    [      [1, 3, 3, 9, 3, 6, 6, 9, 30, 3, 6, 3, 6, 17, 6, 6, 22, 9, 22, 17, 30, 107],
      [1, 6, 3, 31, 14, 3, 18, 9, 160, 70, 14, 84, 42, 3, 18, 9, 93, 42, 9, 54, 27],
      [1, 3, 6, 18, 18, 3, 9, 31, 93, 84, 14, 42, 18, 3, 9, 18, 54, 54, 9, 27],
      [1, 18, 6, 9, 9, 3, 93, 31, 42, 42, 14, 9, 9, 3, 54, 18, 27, 27, 9],
      [1, 3, 14, 3, 9, 6, 18, 84, 18, 54, 93, 18, 54, 3, 9, 42, 9, 27],
      [1, 6, 9, 3, 18, 6, 36, 54, 18, 42, 54, 18, 9, 3, 18, 27, 9],
      [1, 6, 3, 84, 36, 6, 36, 18, 9, 54, 27, 42, 18, 3, 18, 9],
      [1, 3, 18, 54, 36, 6, 18, 54, 9, 27, 9, 27, 18, 3, 9],
      [1, 54, 18, 18, 18, 6, 27, 27, 9, 27, 9, 9, 9, 3],
      [1, 3, 14, 3, 9, 70, 14, 42, 3, 9, 42, 9, 27],
      [1, 6, 9, 3, 31, 42, 14, 9, 3, 18, 27, 9],
      [1, 6, 3, 6, 36, 18, 42, 18, 3, 18, 9],
      [1, 3, 36, 6, 18, 9, 27, 18, 3, 9],
      [1, 18, 18, 6, 27, 9, 9, 9, 3],
      [1, 6, 3, 31, 14, 3, 18, 9],
      [1, 3, 6, 18, 18, 3, 9],
      [1, 18, 6, 9, 9, 3],
      [1, 3, 14, 3, 9],
      [1, 6, 9, 3],
      [1, 6, 3],
      [1, 3],
      [1]],
    [      [1, 4, 4, 16, 4, 10, 10, 16, 70, 4, 10, 4, 10, 36, 10, 10, 50, 16, 50, 36, 70, 324],
      [1, 10, 4, 85, 30, 4, 40, 16, 713, 246, 30, 300, 120, 4, 40, 16, 340, 120, 16, 160, 64],
      [1, 4, 10, 40, 40, 4, 16, 85, 340, 300, 30, 120, 40, 4, 16, 40, 160, 160, 16, 64],
      [1, 40, 10, 16, 16, 4, 340, 85, 120, 120, 30, 16, 16, 4, 160, 40, 64, 64, 16],
      [1, 4, 30, 4, 16, 10, 40, 300, 40, 160, 340, 40, 160, 4, 16, 120, 16, 64],
      [1, 10, 16, 4, 40, 10, 100, 160, 40, 120, 160, 40, 16, 4, 40, 64, 16],
      [1, 10, 4, 300, 100, 10, 100, 40, 16, 160, 64, 120, 40, 4, 40, 16],
      [1, 4, 40, 160, 100, 10, 40, 160, 16, 64, 16, 64, 40, 4, 16],
      [1, 160, 40, 40, 40, 10, 64, 64, 16, 64, 16, 16, 16, 4],
      [1, 4, 30, 4, 16, 246, 30, 120, 4, 16, 120, 16, 64],
      [1, 10, 16, 4, 85, 120, 30, 16, 4, 40, 64, 16],
      [1, 10, 4, 10, 100, 40, 120, 40, 4, 40, 16],
      [1, 4, 100, 10, 40, 16, 64, 40, 4, 16],
      [1, 40, 40, 10, 64, 16, 16, 16, 4],
      [1, 10, 4, 85, 30, 4, 40, 16],
      [1, 4, 10, 40, 40, 4, 16],
      [1, 40, 10, 16, 16, 4],
      [1, 4, 30, 4, 16],
      [1, 10, 16, 4],
      [1, 10, 4],
      [1, 4],
      [1]],
    [      [1, 5, 5, 25, 5, 15, 15, 25, 135, 5, 15, 5, 15, 65, 15, 15, 95, 25, 95, 65, 135, 765],
      [1, 15, 5, 190, 55, 5, 75, 25, 2363, 671, 55, 825, 275, 5, 75, 25, 950, 275, 25, 375, 125],
      [1, 5, 15, 75, 75, 5, 25, 190, 950, 825, 55, 275, 75, 5, 25, 75, 375, 375, 25, 125],
      [1, 75, 15, 25, 25, 5, 950, 190, 275, 275, 55, 25, 25, 5, 375, 75, 125, 125, 25],
      [1, 5, 55, 5, 25, 15, 75, 825, 75, 375, 950, 75, 375, 5, 25, 275, 25, 125],
      [1, 15, 25, 5, 75, 15, 225, 375, 75, 275, 375, 75, 25, 5, 75, 125, 25],
      [1, 15, 5, 825, 225, 15, 225, 75, 25, 375, 125, 275, 75, 5, 75, 25],
      [1, 5, 75, 375, 225, 15, 75, 375, 25, 125, 25, 125, 75, 5, 25],
      [1, 375, 75, 75, 75, 15, 125, 125, 25, 125, 25, 25, 25, 5],
      [1, 5, 55, 5, 25, 671, 55, 275, 5, 25, 275, 25, 125],
      [1, 15, 25, 5, 190, 275, 55, 25, 5, 75, 125, 25],
      [1, 15, 5, 15, 225, 75, 275, 75, 5, 75, 25],
      [1, 5, 225, 15, 75, 25, 125, 75, 5, 25],
      [1, 75, 75, 15, 125, 25, 25, 25, 5],
      [1, 15, 5, 190, 55, 5, 75, 25],
      [1, 5, 15, 75, 75, 5, 25],
      [1, 75, 15, 25, 25, 5],
      [1, 5, 55, 5, 25],
      [1, 15, 25, 5],
      [1, 15, 5],
      [1, 5],
      [1]],
    [      [1, 6, 6, 36, 6, 21, 21, 36, 231, 6, 21, 6, 21, 106, 21, 21, 161, 36, 161, 106, 231, 1546],
      [1, 21, 6, 371, 91, 6, 126, 36, 6420, 1547, 91, 1911, 546, 6, 126, 36, 2226, 546, 36, 756, 216],
      [1, 6, 21, 126, 126, 6, 36, 371, 2226, 1911, 91, 546, 126, 6, 36, 126, 756, 756, 36, 216],
      [1, 126, 21, 36, 36, 6, 2226, 371, 546, 546, 91, 36, 36, 6, 756, 126, 216, 216, 36],
      [1, 6, 91, 6, 36, 21, 126, 1911, 126, 756, 2226, 126, 756, 6, 36, 546, 36, 216],
      [1, 21, 36, 6, 126, 21, 441, 756, 126, 546, 756, 126, 36, 6, 126, 216, 36],
      [1, 21, 6, 1911, 441, 21, 441, 126, 36, 756, 216, 546, 126, 6, 126, 36],
      [1, 6, 126, 756, 441, 21, 126, 756, 36, 216, 36, 216, 126, 6, 36],
      [1, 756, 126, 126, 126, 21, 216, 216, 36, 216, 36, 36, 36, 6],
      [1, 6, 91, 6, 36, 1547, 91, 546, 6, 36, 546, 36, 216],
      [1, 21, 36, 6, 371, 546, 91, 36, 6, 126, 216, 36],
      [1, 21, 6, 21, 441, 126, 546, 126, 6, 126, 36],
      [1, 6, 441, 21, 126, 36, 216, 126, 6, 36],
      [1, 126, 126, 21, 216, 36, 36, 36, 6],
      [1, 21, 6, 371, 91, 6, 126, 36],
      [1, 6, 21, 126, 126, 6, 36],
      [1, 126, 21, 36, 36, 6],
      [1, 6, 91, 6, 36],
      [1, 21, 36, 6],
      [1, 21, 6],
      [1, 6],
      [1]],
    [      [1, 7, 7, 49, 7, 28, 28, 49, 364, 7, 28, 7, 28, 161, 28, 28, 252, 49, 252, 161, 364, 2807],
      [1, 28, 7, 658, 140, 7, 196, 49, 15127, 3164, 140, 3920, 980, 7, 196, 49, 4606, 980, 49, 1372, 343],
      [1, 7, 28, 196, 196, 7, 49, 658, 4606, 3920, 140, 980, 196, 7, 49, 196, 1372, 1372, 49, 343],
      [1, 196, 28, 49, 49, 7, 4606, 658, 980, 980, 140, 49, 49, 7, 1372, 196, 343, 343, 49],
      [1, 7, 140, 7, 49, 28, 196, 3920, 196, 1372, 4606, 196, 1372, 7, 49, 980, 49, 343],
      [1, 28, 49, 7, 196, 28, 784, 1372, 196, 980, 1372, 196, 49, 7, 196, 343, 49],
      [1, 28, 7, 3920, 784, 28, 784, 196, 49, 1372, 343, 980, 196, 7, 196, 49],
      [1, 7, 196, 1372, 784, 28, 196, 1372, 49, 343, 49, 343, 196, 7, 49],
      [1, 1372, 196, 196, 196, 28, 343, 343, 49, 343, 49, 49, 49, 7],
      [1, 7, 140, 7, 49, 3164, 140, 980, 7, 49, 980, 49, 343],
      [1, 28, 49, 7, 658, 980, 140, 49, 7, 196, 343, 49],
      [1, 28, 7, 28, 784, 196, 980, 196, 7, 196, 49],
      [1, 7, 784, 28, 196, 49, 343, 196, 7, 49],
      [1, 196, 196, 28, 343, 49, 49, 49, 7],
      [1, 28, 7, 658, 140, 7, 196, 49],
      [1, 7, 28, 196, 196, 7, 49],
      [1, 196, 28, 49, 49, 7],
      [1, 7, 140, 7, 49],
      [1, 28, 49, 7],
      [1, 28, 7],
      [1, 7],
      [1]],
    [      [1, 8, 8, 64, 8, 36, 36, 64, 540, 8, 36, 8, 36, 232, 36, 36, 372, 64, 372, 232, 540, 4712],
      [1, 36, 8, 1086, 204, 8, 288, 64, 32026, 5916, 204, 7344, 1632, 8, 288, 64, 8688, 1632, 64, 2304, 512],
      [1, 8, 36, 288, 288, 8, 64, 1086, 8688, 7344, 204, 1632, 288, 8, 64, 288, 2304, 2304, 64, 512],
      [1, 288, 36, 64, 64, 8, 8688, 1086, 1632, 1632, 204, 64, 64, 8, 2304, 288, 512, 512, 64],
      [1, 8, 204, 8, 64, 36, 288, 7344, 288, 2304, 8688, 288, 2304, 8, 64, 1632, 64, 512],
      [1, 36, 64, 8, 288, 36, 1296, 2304, 288, 1632, 2304, 288, 64, 8, 288, 512, 64],
      [1, 36, 8, 7344, 1296, 36, 1296, 288, 64, 2304, 512, 1632, 288, 8, 288, 64],
      [1, 8, 288, 2304, 1296, 36, 288, 2304, 64, 512, 64, 512, 288, 8, 64],
      [1, 2304, 288, 288, 288, 36, 512, 512, 64, 512, 64, 64, 64, 8],
      [1, 8, 204, 8, 64, 5916, 204, 1632, 8, 64, 1632, 64, 512],
      [1, 36, 64, 8, 1086, 1632, 204, 64, 8, 288, 512, 64],
      [1, 36, 8, 36, 1296, 288, 1632, 288, 8, 288, 64],
      [1, 8, 1296, 36, 288, 64, 512, 288, 8, 64],
      [1, 288, 288, 36, 512, 64, 64, 64, 8],
      [1, 36, 8, 1086, 204, 8, 288, 64],
      [1, 8, 36, 288, 288, 8, 64],
      [1, 288, 36, 64, 64, 8],
      [1, 8, 204, 8, 64],
      [1, 36, 64, 8],
      [1, 36, 8],
      [1, 8],
      [1]]]

private def tt (k : Fin 8) (i j : Fin 22) : ℤ :=
  if i ≤ j then ((table k).getD i.val []).getD (j.val - i.val) 0
  else ((table k).getD j.val []).getD (i.val - j.val) 0

private def initial (k : Fin 8) (p q : Row) : ℤ := tt k (code p) (code q)

private theorem table_step : ∀ k : Fin 7, ∀ p q : Legal,
    initial k.succ p.val q.val = step (initial k.castSucc) p.val q.val := by decide +kernel

private theorem initial_eq (k : Fin 8) : ∀ p q : Legal,
    v k.val p.val q.val = initial k p.val q.val := by
  induction k using Fin.induction with
  | zero =>
    rw [Fin.val_zero,zero_v]
    decide +kernel
  | succ k ih =>
    intro p q
    rw [Fin.val_succ,succ_v,table_step]
    apply Finset.sum_congr rfl
    intro r _
    exact ih q ⟨r.val,r.property.1⟩

private theorem differences (n : ℕ) : ∀ p q : Legal,
    v (n+7) p.val q.val = 7*v (n+6) p.val q.val - 21*v (n+5) p.val q.val + 35*v (n+4) p.val q.val - 35*v (n+3) p.val q.val + 21*v (n+2) p.val q.val - 7*v (n+1) p.val q.val + v n p.val q.val := by
  induction n with
  | zero =>
    intro p q
    have e0 : v 0 p.val q.val = initial 0 p.val q.val := initial_eq 0 p q
    have e1 : v 1 p.val q.val = initial 1 p.val q.val := initial_eq 1 p q
    have e2 : v 2 p.val q.val = initial 2 p.val q.val := initial_eq 2 p q
    have e3 : v 3 p.val q.val = initial 3 p.val q.val := initial_eq 3 p q
    have e4 : v 4 p.val q.val = initial 4 p.val q.val := initial_eq 4 p q
    have e5 : v 5 p.val q.val = initial 5 p.val q.val := initial_eq 5 p q
    have e6 : v 6 p.val q.val = initial 6 p.val q.val := initial_eq 6 p q
    have e7 : v 7 p.val q.val = initial 7 p.val q.val := initial_eq 7 p q
    simp only [Nat.zero_add,e0,e1,e2,e3,e4,e5,e6,e7]
    clear e0 e1 e2 e3 e4 e5 e6 e7
    revert p q
    decide +kernel
  | succ n ih =>
    intro p q
    change v ((n+7)+1) p.val q.val = _
    rw [succ_v (n+7)]
    unfold step
    rw [Finset.sum_congr rfl (fun r _ => ih q ⟨r.val,r.property.1⟩)]
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
    have sum_v (t : ℕ) :
        (∑ r : {r : Row // legal r ∧ next p.val q.val r}, v t q.val r.val) =
          v (t+1) p.val q.val := (congrFun (congrFun (succ_v t) p.val) q.val).symm
    simp only [sum_v]

private theorem initial_total (k : Fin 8) :
    total (v k.val) = total (initial k) := by
  unfold total
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  exact fun q _ => initial_eq k p q

private theorem counts : ∀ k : Fin 8, total (initial k) =
    ![484, 2706, 9430, 25490, 58602, 120276, 226850, 400646] k := by decide +kernel

private theorem first : a 1 = 22 := by decide +kernel

private theorem term2 : a 2 = 484 :=
  (value 0).trans ((initial_total 0).trans (counts 0))

private theorem term3 : a 3 = 2706 :=
  (value 1).trans ((initial_total 1).trans (counts 1))

private theorem term4 : a 4 = 9430 :=
  (value 2).trans ((initial_total 2).trans (counts 2))

private theorem term5 : a 5 = 25490 :=
  (value 3).trans ((initial_total 3).trans (counts 3))

private theorem term6 : a 6 = 58602 :=
  (value 4).trans ((initial_total 4).trans (counts 4))

private theorem term7 : a 7 = 120276 :=
  (value 5).trans ((initial_total 5).trans (counts 5))

private theorem term8 : a 8 = 226850 :=
  (value 6).trans ((initial_total 6).trans (counts 6))

private theorem recurrence (n : ℕ) (hn : 8 ≤ n) :
    (a n : ℚ) = 7*(a (n-1) : ℚ) - 21*(a (n-2) : ℚ) + 35*(a (n-3) : ℚ) - 35*(a (n-4) : ℚ) + 21*(a (n-5) : ℚ) - 7*(a (n-6) : ℚ) + (a (n-7) : ℚ) := by
  by_cases he : n = 8
  · subst n
    norm_num [first,term2,term3,term4,term5,term6,term7,term8]
  obtain ⟨m,rfl⟩ : ∃ m, n = m+9 := ⟨n-9,by omega⟩
  have h : total (v (m+7)) = 7*total (v (m+6)) - 21*total (v (m+5)) + 35*total (v (m+4)) - 35*total (v (m+3)) + 21*total (v (m+2)) - 7*total (v (m+1)) + total (v m) := by
    unfold total
    conv_lhs =>
      enter [2,p,2,q]
      rw [differences m p q]
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum]
  exact_mod_cast (show a (m+9) = _ from by simpa [value] using h)

private theorem generating :
    PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * ((1 - X) ^ 7 : PowerSeries ℚ) = 2 * X * (11 + 165 * X - 110 * X ^ 2 - 59 * X ^ 3 + 68 * X ^ 4 - 15 * X ^ 5 + X ^ 6) := by
  let S := mk (fun n => if n < 1 then 0 else (a n : ℚ))
  change S * _ = _
  have lhs : S*(1-X)^7 = S - (7:ℕ) • (S*X^1) + (21:ℕ) • (S*X^2) - (35:ℕ) • (S*X^3) + (35:ℕ) • (S*X^4) - (21:ℕ) • (S*X^5) + (7:ℕ) • (S*X^6) - (S*X^7) := by simp only [nsmul_eq_mul]; ring
  have rhs : (2 * X * (11 + 165 * X - 110 * X ^ 2 - 59 * X ^ 3 + 68 * X ^ 4 - 15 * X ^ 5 + X ^ 6) : PowerSeries ℚ) = (22:ℕ) • X^1 + (330:ℕ) • X^2 - (220:ℕ) • X^3 - (118:ℕ) • X^4 + (136:ℕ) • X^5 - (30:ℕ) • X^6 + (2:ℕ) • X^7 := by simp only [nsmul_eq_mul]; ring
  rw [lhs,rhs]
  ext n
  simp only [map_add,map_sub,map_nsmul,coeff_mul_X_pow',coeff_X_pow,S,coeff_mk]
  by_cases h : 8 ≤ n
  · have recn := recurrence n h
    simp only [nsmul_eq_mul, if_pos (show 1 ≤ n by omega),
      if_pos (show 2 ≤ n by omega),
      if_pos (show 3 ≤ n by omega),
      if_pos (show 4 ≤ n by omega),
      if_pos (show 5 ≤ n by omega),
      if_pos (show 6 ≤ n by omega),
      if_pos (show 7 ≤ n by omega),
      if_neg (show ¬ n < 1 by omega),
      if_neg (show ¬ n-1 < 1 by omega),
      if_neg (show ¬ n-2 < 1 by omega),
      if_neg (show ¬ n-3 < 1 by omega),
      if_neg (show ¬ n-4 < 1 by omega),
      if_neg (show ¬ n-5 < 1 by omega),
      if_neg (show ¬ n-6 < 1 by omega),
      if_neg (show ¬ n-7 < 1 by omega),
      if_neg (show n ≠ 1 by omega),
      if_neg (show n ≠ 2 by omega),
      if_neg (show n ≠ 3 by omega),
      if_neg (show n ≠ 4 by omega),
      if_neg (show n ≠ 5 by omega),
      if_neg (show n ≠ 6 by omega),
      if_neg (show n ≠ 7 by omega)]
    norm_num
    linarith
  · interval_cases n <;> norm_num [first,term2,term3,term4,term5,term6,term7]

private theorem formula (n : ℕ) (hn : 1 ≤ n) : (a n : ℚ) = (720 - 1584 * (n : ℚ) - 6206 * (n : ℚ) ^ 2 + 7335 * (n : ℚ) ^ 3 + 6505 * (n : ℚ) ^ 4 + 1089 * (n : ℚ) ^ 5 + 61 * (n : ℚ) ^ 6) / 360 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 7
    · interval_cases n <;> norm_num [first,term2,term3,term4,term5,term6,term7]
    rw [recurrence n (by omega),ih (n-1) (by omega) (by omega),
      ih (n-2) (by omega) (by omega),
      ih (n-3) (by omega) (by omega),
      ih (n-4) (by omega) (by omega),
      ih (n-5) (by omega) (by omega),
      ih (n-6) (by omega) (by omega),
      ih (n-7) (by omega) (by omega)]
    obtain ⟨m,rfl⟩ : ∃ m, n=m+8 := ⟨n-8,by omega⟩
    simp only [show m+8-1 = m+7 by omega,show m+8-2 = m+6 by omega,show m+8-3 = m+5 by omega,show m+8-4 = m+4 by omega,show m+8-5 = m+3 by omega,show m+8-6 = m+2 by omega,show m+8-7 = m+1 by omega]
    push_cast
    ring

theorem result : type_of% @OMA.S_oeis_a207936.main := ⟨generating,formula⟩

end OMA.Arrays207936

theorem OMA.solution : type_of% @OMA.S_oeis_a207936.main := OMA.Arrays207936.result
