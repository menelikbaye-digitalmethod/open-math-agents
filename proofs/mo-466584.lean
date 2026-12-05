import OMAStatements.S_mo_466584
import Mathlib
open OMA.S_mo_466584
namespace NF466584
variable {X : Type}
def cat (k : Bool) (a b : E X) : E X := match a with
| .op j l r => if j = k then .op k l (cat k r b) else .op k (.op j l r) b
| a => .op k a b
theorem liveCat (k : Bool) (a b : E X) : (cat k a b).live := by
 cases a with
 | op j l r => dsimp [cat]; split <;> trivial
 | _ => trivial
theorem gc (k : Bool) (a b : E X) (ha : a.good) (hb : b.good) (la : a.live) (lb : b.live) : (cat k a b).good := by
 induction a with
 | op j l r il ir =>
   obtain ⟨hl,hr,al,lr⟩ := ha
   by_cases h : j = k
   · subst j; simpa [cat,E.good] using And.intro hl (And.intro (ir hr lr) (And.intro al (liveCat k r b)))
   · simpa [cat,h,E.good,E.arg] using And.intro (And.intro hl (And.intro hr (And.intro al lr))) (And.intro hb lb)
 | c => exact False.elim la
 | v => exact ⟨ha,hb,trivial,lb⟩
 | neg => exact ⟨ha,hb,trivial,lb⟩
theorem ec {A : Type} [BooleanAlgebra A] (f : X → A) (k : Bool) (a b : E X) : (cat k a b).ev f = (E.op k a b).ev f := by
 induction a with
 | op j l r il ir => cases k <;> cases j <;> simp_all [cat,E.ev,inf_assoc,sup_assoc]
 | _ => rfl
theorem nc [DecidableEq X] (x : X) (k : Bool) (a b : E X) : (cat k a b).num x = a.num x + b.num x := by
 induction a with
 | op j l r il ir => by_cases h : j = k <;> simp [cat,h,E.num,ir,Nat.add_assoc]
 | _ => rfl
def mix (k : Bool) (a b : E X) := match a,b with
| .c v, _ => if v = k then b else a
| _, .c v => if v = k then a else b
| _, _ => cat k a b
theorem gm (k : Bool) (a b : E X) (ha : a.good) (hb : b.good) : (mix k a b).good := by
 cases a <;> cases b <;> simp only [mix] <;> first | (split <;> assumption) | exact gc _ _ _ ha hb trivial trivial
theorem em {A : Type} [BooleanAlgebra A] (f : X → A) (k : Bool) (a b : E X) : (mix k a b).ev f = (E.op k a b).ev f := by
 cases a <;> cases b <;> simp only [mix]
 all_goals first | exact ec .. | (split <;> cases k <;> simp_all [E.ev])
theorem nm [DecidableEq X] (x : X) (k : Bool) (a b : E X) : (mix k a b).num x ≤ a.num x + b.num x := by
 cases a <;> cases b <;> first | exact (nc ..).le | (simp only [mix]; split <;> simp [E.num])
def norm (p : Bool) : E X → E X
| .c v => .c (if p then !v else v)
| .v x => if p then .neg (.v x) else .v x
| .neg a => norm (!p) a
| .op k a b => mix (if p then !k else k) (norm p a) (norm p b)
theorem gn (a : E X) (p : Bool) : (norm p a).good := by
 induction a generalizing p with
 | op _ _ _ ia ib => exact gm _ _ _ (ia _) (ib _)
 | neg _ ia => exact ia _
 | _ => cases p <;> trivial
theorem en {A : Type} [BooleanAlgebra A] (f : X → A) (a : E X) (p : Bool) : (norm p a).ev f = if p then (a.ev f)ᶜ else a.ev f := by
 induction a generalizing p with
 | op k a b ia ib => cases p <;> cases k <;> simp [norm,em,E.ev,ia,ib]
 | neg a ia => cases p <;> simp [norm,ia,E.ev]
 | c v => cases p <;> cases v <;> simp [norm,E.ev]
 | v => cases p <;> rfl
theorem nn [DecidableEq X] (x : X) (a : E X) (p : Bool) : (norm p a).num x ≤ a.num x := by
 induction a generalizing p with
 | op k a b ia ib => exact (nm ..).trans (Nat.add_le_add (ia _) (ib _))
 | neg a ia => exact ia _
 | c => rfl
 | v => cases p <;> rfl
end NF466584
open NF466584
theorem OMA.solution : type_of% @OMA.S_mo_466584.main := by
 refine ⟨fun t => norm false t, fun t => ⟨gn _ _, ?_, fun x => nn x _ _⟩⟩
 intro A _ f
 simpa using en f t false
