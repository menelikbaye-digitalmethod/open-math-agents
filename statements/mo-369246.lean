import Mathlib
/-! # Deduction theorem for the modal mu-calculus
Source: https://mathoverflow.net/questions/369246
-/
namespace OMA.S_mo_369246
/-- Positive normal form, with separate names for propositional letters and fixpoint variables. -/
inductive F where
| atom : Nat → F
| negAtom : Nat → F
| var : Nat → F
| meet : F → F → F
| join : F → F → F
| box : F → F
| dia : F → F
| mu : Nat → F → F
| nu : Nat → F → F

def Env (W : Type) := Nat → W → Prop
def upd {W} (e : Env W) (i : Nat) (s : W → Prop) : Env W := fun j => if j = i then s else e j
/-- Knaster-Tarski interpretations (intersection of prefixed / union of postfixed points). -/
def lfp {W : Type} (f : (W → Prop) → W → Prop) (w : W) := ∀ s, (∀ v, f s v → s v) → s w
def gfp {W : Type} (f : (W → Prop) → W → Prop) (w : W) := ∃ s, s w ∧ ∀ v, s v → f s v

def sat {W : Type} (R : W → W → Prop) (a : Env W) : F → Env W → W → Prop
| .atom i, _, w => a i w
| .negAtom i, _, w => ¬ a i w
| .var i, e, w => e i w
| .meet p q, e, w => sat R a p e w ∧ sat R a q e w
| .join p q, e, w => sat R a p e w ∨ sat R a q e w
| .box p, e, w => ∀ v, R w v → sat R a p e v
| .dia p, e, w => ∃ v, R w v ∧ sat R a p e v
| .mu i p, e, w => lfp (fun s => sat R a p (upd e i s)) w
| .nu i p, e, w => gfp (fun s => sat R a p (upd e i s)) w

def Global (p q : F) := ∀ (W : Type) (R : W → W → Prop) (a e : Env W), (∀ v, sat R a p e v) → ∀ w, sat R a q e w
/-- Validity of the implication from νX.(p ∧ □X) to q. The semantic binder s is fresh for p by construction. -/
def Ded (p q : F) := ∀ (W : Type) (R : W → W → Prop) (a e : Env W) (w : W), gfp (fun s v => sat R a p e v ∧ ∀ u, R v u → s u) w → sat R a q e w

def Local (p q : F) := ∀ (W : Type) (R : W → W → Prop) (a e : Env W) (w : W), sat R a p e w → sat R a q e w

theorem main : (∀ p q, Global p q ↔ Ded p q) ∧ ¬ (∀ p q, Global p q ↔ Local p q) := by sorry
end OMA.S_mo_369246
