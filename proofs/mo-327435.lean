import OMAStatements.S_mo_327435
import Mathlib
open OMA.S_mo_327435
private theorem shift_valid : Valid shift := ⟨by intro x; dsimp [shift]; omega, by intro x; dsimp [shift]; omega⟩
private theorem shift_act (x : ℤ) (w : Word) : act shift x w = x + expn w := by
  induction w generalizing x with
  | nil => simp [act, expn]
  | cons b w ih => rw [act, ih, expn]; cases b <;> simp [shift] <;> omega
private def perm {X} (A : Alg X) (h : Valid A) : Equiv.Perm X := ⟨A.p,A.m,h.2,h.1⟩
private theorem act_perm {X} (A : Alg X) (h : Valid A) (x : X) (w : Word) : act A x w = (perm A h ^ expn w) x := by
  induction w generalizing x with
  | nil => simp [act, expn]
  | cons b w ih => cases b <;> simp [act, expn, ih, add_comm (1 : ℤ), add_comm (-1 : ℤ), zpow_add, Equiv.Perm.mul_apply, perm]
private theorem act_same {X} (A : Alg X) (h : Valid A) {u v : Word} (he : expn u = expn v) (x : X) : act A x u = act A x v := by rw [act_perm A h, act_perm A h x v, he]
private theorem replicate_exp (b : Bool) (n : ℕ) : expn (List.replicate n b) = if b then (n : ℤ) else -n := by
  induction n with
  | zero => simp [expn]
  | succ n ih => cases b <;> simp_all [List.replicate_succ, expn] <;> omega
private def valS (p : Bool) (s : List Unit) : ℤ := if p then s.length else -(s.length : ℤ)-1
private theorem scan_ok (w : Word) (p : Bool) (s : List Unit) : ∃ q r, tick^[w.length] (.scan w p s) = .scan [] q r ∧ valS q r = valS p s + expn w ∧ r.length ≤ s.length+w.length := by
  induction w generalizing p s with
  | nil => exact ⟨p,s,rfl,by simp [expn],by simp⟩
  | cons b w ih =>
    simp only [List.length_cons, Function.iterate_succ_apply]
    cases p <;> cases b <;> cases s <;> simp only [tick, Bool.not_false, Bool.not_true, if_true, if_false, Bool.false_eq_true, Bool.true_eq_false] <;>
      (obtain ⟨q,r,h,e,l⟩ := ih _ _; exact ⟨q,r,h, by simp [valS, expn] at *; omega, by simp at *; omega⟩)
private theorem emit_ok (s o : List Unit) : ∃ r, tick^[s.length+1] (.emit s o) = .done r ∧ r.length = o.length+2*s.length := by
  induction s generalizing o with
  | nil => exact ⟨o,rfl,by simp⟩
  | cons a s ih =>
    obtain ⟨r,h,e⟩ := ih (()::()::o)
    exact ⟨r,h,by simp at *; omega⟩
 theorem OMA.solution : type_of% @OMA.S_mo_327435.main := by
  refine ⟨inferInstance, shift_valid, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    cases z with
    | ofNat n => exact ⟨List.replicate n true, by rw [shift_act, replicate_exp]; simp⟩
    | negSucc n => refine ⟨List.replicate (n+1) false, ?_⟩; rw [shift_act, replicate_exp]; simp; omega
  · intro u v
    simp only [code]; split <;> split <;> omega
  · intro w
    obtain ⟨q,s,h,e,l⟩ := scan_ok w true []
    obtain ⟨r,hr,er⟩ := emit_ok s (if q then [] else [()])
    refine ⟨(s.length+1+1)+w.length,by simp at l; omega,r,?_,?_⟩
    · rw [Function.iterate_add_apply,h,Function.iterate_succ_apply]; exact hr
    · unfold code
      cases q <;> simp [valS] at e er <;> split <;> omega
  · intro u v
    exact ⟨fun h => by simpa [shift_act] using h ℤ shift shift_valid 0, fun h X A ha => act_same A ha h⟩
  · intro X A
    refine ⟨fun h u v => act_same A h, fun h => ⟨fun x => h [false,true] [] (by decide) x, fun x => h [true,false] [] (by decide) x⟩⟩
  · intro i j u v
    constructor
    · intro h
      have he : expn u = expn v := by simpa [shift_act] using h ℤ shift shift_valid (fun _ => 0)
      have hh := h ℤ shift shift_valid (fun k => (k : ℤ))
      rw [shift_act, shift_act] at hh
      exact ⟨by omega, he⟩
    · rintro ⟨rfl, he⟩ X A ha a
      exact act_same A ha he _
