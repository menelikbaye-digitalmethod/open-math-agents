import OMAStatements.S_mo_390130
import Mathlib
open OMA.S_mo_390130
private def sub (f : ℕ → Term) : Term → Term
| .var i => f i
| .zero => .zero
| .one => .one
| .add a b => .add (sub f a) (sub f b)
| .mul a b => .mul (sub f a) (sub f b)
| .left a => .left (sub f a)
| .right a => .right (sub f a)
private theorem subval {M : Type} [Semiring M] [Preorder M] (C : Coding M) (f : ℕ → Term) (e : ℕ → M) (t : Term) : (sub f t).val C e = t.val C (fun i => (f i).val C e) := by
  induction t <;> simp_all [sub, Term.val]
private def liftSub (f : ℕ → Term) : ℕ → Term := push (.var 0) (fun i => sub (fun j => .var (j+1)) (f i))
private theorem liftval {M : Type} [Semiring M] [Preorder M] (C : Coding M) (f : ℕ → Term) (e : ℕ → M) (a : M) : (fun i => (liftSub f i).val C (push a e)) = push a (fun i => (f i).val C e) := by
  funext i; cases i with
  | zero => rfl
  | succ i => exact subval C _ _ _
private theorem bs {M : Type} [Semiring M] [Preorder M] {C : Coding M} {P} (h : Bounded C P) (f : ℕ → Term) : Bounded C (fun e => P (fun i => (f i).val C e)) := by
  induction h generalizing f with
  | eq s t => simpa only [subval] using Bounded.eq (C := C) (sub f s) (sub f t)
  | lt s t => simpa only [subval] using Bounded.lt (C := C) (sub f s) (sub f t)
  | neg h ih => exact .neg (ih f)
  | conj h k ih ik => exact .conj (ih f) (ik f)
  | exb t h ih => simpa only [subval, liftval] using Bounded.exb (sub f t) (ih (liftSub f))
private theorem hs {M : Type} [Semiring M] [Preorder M] {C : Coding M} {n b P} (h : Hier C n b P) (f : ℕ → Term) : Hier C n b (fun e => P (fun i => (f i).val C e)) := by
  cases n with
  | zero => exact bs h f
  | succ n => obtain ⟨Q,hQ,g,hg⟩ := h; refine ⟨Q,hQ,fun i => sub f (g i),?_⟩; simpa only [subval] using fun e => hg (fun i => (f i).val C e)
private theorem up {M : Type} [Semiring M] [Preorder M] {C : Coding M} (n : ℕ) (b : Bool) {P} (h : Hier C n b P) : Hier C (n+1) b P := by
  induction n generalizing P b with
  | zero => refine ⟨_,bs h (fun i => .var (i+1)),Term.var,?_⟩; intro e; cases b <;> simp [Term.val,push]
  | succ n ih => obtain ⟨Q,hQ,f,hf⟩ := h; exact ⟨Q,ih _ hQ,f,hf⟩
theorem OMA.solution : type_of% @OMA.S_mo_390130.main := by
  intro M _ _ C n
  constructor
  · intro H P h e u ht
    obtain ⟨Q,hQ,f,hf⟩ := h
    let g : ℕ → Term := push (.right (.var 0)) (fun i => sub (push (.left (.var 0)) (fun j => .var (j+1))) (f i))
    let R : Pred M := fun d => Q (fun i => (g i).val C d)
    have hr : Hier C n false R := hs hQ g
    have hd : Hier C (n+1) true R := by
      refine ⟨_,hs hr (fun i => .var (i+1)),Term.var,?_⟩; intro d; simp [Term.val,push]
    have he (c x : M) : R (push c (push x e)) ↔ Q (push (C.right c) (fun i => (f i).val C (push (C.left c) (push x e)))) := by
      apply Iff.of_eq; apply congrArg Q; funext i; cases i with
      | zero => rfl
      | succ i =>
        simp only [g, push, subval]
        apply congrArg (fun d => (f i).val C d)
        funext j; cases j <;> rfl
    obtain ⟨v,hv⟩ := H R ⟨hd,up n false hr⟩ e u (by
      intro x hx; obtain ⟨y,hy⟩ := ht x hx; obtain ⟨a,ha⟩ := (hf _).mp hy
      exact ⟨C.pair y a,(he _ _).mpr (by simpa [C.fst,C.snd] using ha)⟩)
    refine ⟨v,?_⟩; intro x hx; obtain ⟨c,hc,hR⟩ := hv x hx
    exact ⟨C.left c,lt_of_le_of_lt (C.small c) hc,(hf _).mpr ⟨_,(he _ _).mp hR⟩⟩
  · intro H P h; exact H P h.1
