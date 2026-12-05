import OMAStatements.S_mo_261797
import Mathlib
open OMA.S_mo_261797
namespace OMA.BarProof
variable {X Y A : Type*} [AddCommGroup A]
private theorem natD (f : X → Y) (c : List Y → A) (l : List X) : diff (pull f c) l = pull f (diff c) l := by
  induction l generalizing c with
  | nil => rfl
  | cons x l ih => exact congrArg (c (l.map f) - ·) (ih (fun t => c (f x :: t)))
private theorem homot (f : X → X) (c : List X → A) (l : List X) : diff (prism f c) l + prism f (diff c) l = c l - c (l.map f) := by
  induction l generalizing c with
  | nil => simp [diff, prism]
  | cons x l ih =>
    have aux : ∀ (a b : List X → A) (s : List X), diff (fun t => a t - b t) s = diff a s - diff b s := by
      intro a b s
      induction s generalizing a b with
      | nil => simp [diff]
      | cons y s ind => simp only [diff, ind]; abel
    have auxP : ∀ (a b : List X → A) (s : List X), prism f (fun t => a t - b t) s = prism f a s - prism f b s := by
      intro a b s
      induction s generalizing a b with
      | nil => simp [prism]
      | cons y s ind => simp only [prism, ind]; abel
    simp only [diff, prism, List.map_cons, aux, auxP]
    have E := ih (fun t => c (f x :: t))
    rw [← sub_eq_zero] at E ⊢
    linear_combination (norm := abel) E
private theorem zeroP (f : X → X) (s : List X) : prism f (fun _ => (0 : A)) s = 0 := by
  induction s with
  | nil => rfl
  | cons x s ih => simp [prism, ih]
private theorem normP (f : X → X) (c : List X → A) (hc : Normal c) : Normal (prism f c) := by
  intro s x t
  induction s generalizing c with
  | nil =>
    have Z : (fun l => c (f x :: f x :: l)) = fun _ => (0 : A) := funext (hc [] (f x))
    have a : c (f x :: x :: x :: t) = 0 := hc [f x] x t
    have b : c (f x :: f x :: x :: t) = 0 := hc [] (f x) (x :: t)
    simp only [List.nil_append, prism, a, b, Z, zeroP, sub_zero]
  | cons y s ih =>
    change c ((f y :: y :: s) ++ x :: x :: t) - prism f (fun l => c (f y :: l)) (s ++ x :: x :: t) = 0
    rw [hc, ih _ (fun a b d => hc (f y :: a) b d), sub_zero]
private theorem symP (f m : X → X) (hm : ∀ x, f (m x) = m (f x)) (c d : List X → A) (u : A →+ A) (h : ∀ l, c (l.map m) = u (d l)) (l : List X) : prism f c (l.map m) = u (prism f d l) := by
  induction l generalizing c d with
  | nil => simp [prism]
  | cons x l ih =>
    simp only [List.map_cons, prism, hm, map_sub]
    exact congrArg₂ (· - ·) (h (f x :: x :: l)) (ih _ _ (fun t => h (f x :: t)))
end OMA.BarProof
open OMA.BarProof

theorem OMA.solution : type_of% @OMA.S_mo_261797.main := by
  classical
  intro G _ _ H k _ _ _ _
  let q := Quotient.mk (QuotientGroup.rightRel H)
  let rep := fun t : Quotient (QuotientGroup.rightRel H) => if t = q 1 then 1 else t.out
  have hr (t) : q (rep t) = t := by by_cases h : t = q 1 <;> simp [rep, h, q, Quotient.out_eq]
  let r (x : G) : H := ⟨x * (rep (q x))⁻¹, QuotientGroup.rightRel_apply.mp (Quotient.exact (hr (q x)))⟩
  have fix (h : H) : r h = h := by
    have e : q (h : G) = q 1 := Quotient.sound (QuotientGroup.rightRel_apply.mpr (by simpa using H.inv_mem h.property))
    apply Subtype.ext
    simp [r, rep, e]
  have eqv (h : H) (x : G) : r (h • x) = h * r x := by
    change r (↑h * x) = _
    have e : q (↑h * x) = q x := Quotient.sound (QuotientGroup.rightRel_apply.mpr (by simpa [mul_assoc] using H.inv_mem h.property))
    apply Subtype.ext
    simp [r, e, mul_assoc]
  refine ⟨r, fix, eqv, ?_, ?_⟩
  · intro c
    refine ⟨?_, funext (natD r c), ?_, ?_⟩
    · funext l
      simp only [pull, List.map_map, Function.comp_def, fix]
      change c (l.map id) = c l
      rw [List.map_id]
    · intro hc s x t; simpa [pull] using hc (s.map r) (r x) (t.map r)
    · intro hc h l; simpa [pull, List.map_map, Function.comp_def, eqv, smul_eq_mul] using hc h (l.map r)
  · intro c
    refine ⟨normP _ c, ?_, ?_⟩
    · intro hc h l
      exact symP _ _ (fun x => congrArg Subtype.val (eqv h x)) c c (DistribMulAction.toAddMonoidHom _ h) (hc h) l
    · intro l; simpa [pull, List.map_map, Function.comp_def] using homot (fun x => (r x : G)) c l
