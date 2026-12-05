import Mathlib

/-! # Automated rewriting of string diagrams in symmetric monoidal categories
Source: https://mathoverflow.net/questions/360793

We use strict string diagrams: objects are words of wire colours. Strictification
allows associators and unitors to be suppressed. Generator ports are ordered;
a permutation requires an explicit symmetry. -/
namespace OMA.S_mo_360793

abbrev Word := List Nat
inductive Diagram where
  | box : Nat → Diagram
  | wire : Word → Diagram
  | swap : Word → Word → Diagram
  | seq : Diagram → Diagram → Diagram
  | par : Diagram → Diagram → Diagram
  deriving DecidableEq, Encodable
abbrev Equation := Diagram × Diagram
structure Presentation where
  generators : List (Word × Word)
  equations : List Equation

def ports (P : Presentation) : Diagram → Option (Word × Word)
  | .box i => P.generators[i]?
  | .wire a => some (a,a)
  | .swap a b => some (a ++ b,b ++ a)
  | .seq f g => do
      let (a,b) ← ports P f
      let (c,d) ← ports P g
      if b = c then some (a,d) else none
  | .par f g => do
      let (a,b) ← ports P f
      let (c,d) ← ports P g
      some (a ++ c,b ++ d)
def Parallel (P : Presentation) (q : Equation) : Prop :=
  (ports P q.1).isSome = true ∧ ports P q.1 = ports P q.2
instance (P : Presentation) (q : Equation) : Decidable (Parallel P q) := by
  unfold Parallel
  infer_instance
open Diagram
inductive Law where
  | leftId : Word → Diagram → Law
  | rightId : Diagram → Word → Law
  | assoc : Diagram → Diagram → Diagram → Law
  | leftUnit : Diagram → Law
  | rightUnit : Diagram → Law
  | parAssoc : Diagram → Diagram → Diagram → Law
  | parId : Word → Word → Law
  | interchange : Diagram → Diagram → Diagram → Diagram → Law
  | involution : Word → Word → Law
  | unitSwap : Word → Law
  | hexagon : Word → Word → Word → Law
  | naturality : Word → Word → Word → Word → Diagram → Diagram → Law
  deriving Encodable

def Law.equation : Law → Equation
  | .leftId a f => (Diagram.seq (wire a) f,f)
  | .rightId f b => (Diagram.seq f (wire b),f)
  | .assoc f g h => (Diagram.seq (Diagram.seq f g) h,Diagram.seq f (Diagram.seq g h))
  | .leftUnit f => (par (wire []) f,f)
  | .rightUnit f => (par f (wire []),f)
  | .parAssoc f g h => (par (par f g) h,par f (par g h))
  | .parId a b => (par (wire a) (wire b),wire (a ++ b))
  | .interchange f g h i => (Diagram.seq (par f g) (par h i),par (Diagram.seq f h) (Diagram.seq g i))
  | .involution a b => (Diagram.seq (swap a b) (swap b a),wire (a ++ b))
  | .unitSwap a => (swap a [],wire a)
  | .hexagon a b c => (swap a (b ++ c),Diagram.seq (par (swap a b) (wire c)) (par (wire b) (swap a c)))
  | .naturality a b c d f g => (Diagram.seq (par f g) (swap b d),Diagram.seq (swap a c) (par g f))

def Law.admissible (P : Presentation) (l : Law) : Bool :=
  match l with
  | .naturality a b c d f g => decide (ports P f = some (a,b) ∧ ports P g = some (c,d))
  | _ => true

inductive Derives (P : Presentation) : Equation → Prop where
  | given {q} : q ∈ P.equations → Parallel P q → Derives P q
  | coherence (l : Law) : Law.admissible P l = true → Parallel P (Law.equation l) → Derives P (Law.equation l)
  | refl (f) : Parallel P (f,f) → Derives P (f,f)
  | flip {a b} : Derives P (a,b) → Derives P (b,a)
  | chain {a b c} : Derives P (a,b) → Derives P (b,c) → Derives P (a,c)
  | tensor {a b c d} : Derives P (a,b) → Derives P (c,d) → Parallel P (par a c,par b d) → Derives P (par a c,par b d)
  | compose {a b c d} : Derives P (a,b) → Derives P (c,d) → Parallel P (Diagram.seq a c,Diagram.seq b d) → Derives P (Diagram.seq a c,Diagram.seq b d)
inductive Certificate where
  | given : Equation → Certificate
  | coherence : Law → Certificate
  | refl : Diagram → Certificate
  | flip : Certificate → Certificate
  | chain : Certificate → Certificate → Certificate
  | tensor : Certificate → Certificate → Certificate
  | compose : Certificate → Certificate → Certificate
  deriving Encodable

def checked (P : Presentation) (q : Equation) : Option Equation :=
  if Parallel P q then some q else none

def replay (P : Presentation) : Certificate → Option Equation
  | .given q => if q ∈ P.equations then checked P q else none
  | .coherence l => if l.admissible P then checked P l.equation else none
  | .refl f => checked P (f,f)
  | .flip t => do
      let (a,b) ← replay P t
      some (b,a)
  | .chain t u => do
      let (a,b) ← replay P t
      let (c,d) ← replay P u
      if b = c then some (a,d) else none
  | .tensor t u => do
      let (a,b) ← replay P t
      let (c,d) ← replay P u
      checked P (par a c,par b d)
  | .compose t u => do
      let (a,b) ← replay P t
      let (c,d) ← replay P u
      checked P (Diagram.seq a c,Diagram.seq b d)

def probe (P : Presentation) (q : Equation) (n : Nat) : Option Certificate := do
  let t ← Encodable.decode n
  if replay P t = some q then some t else none

def search (P : Presentation) (q : Equation) : Nat → Option Certificate
  | 0 => none
  | n+1 => match probe P q n with
    | some t => some t
    | none => search P q n

theorem main : ∀ (P : Presentation) (q : Equation),
    (∀ fuel t, search P q fuel = some t → replay P t = some q ∧ Derives P q) ∧
    (Derives P q ↔ ∃ fuel t, search P q fuel = some t) := by sorry
end OMA.S_mo_360793
