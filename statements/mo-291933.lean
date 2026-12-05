import Mathlib

/-! # What are the axioms of the diagrammatic calculus for containers?
https://mathoverflow.net/questions/291933 -/

universe u
namespace OMA.S_mo_291933

/-- Sets are represented by types in a fixed universe. -/
structure Container where
  Shape : Type u
  Pos : Shape → Type u

abbrev Eval (A : Container.{u}) (X : Type u) := (s : A.Shape) × (A.Pos s → X)
def act (A : Container.{u}) {X Y : Type u} (f : X → Y) : Eval A X → Eval A Y
  | ⟨s, k⟩ => ⟨s, f ∘ k⟩

structure Wire (A B : Container.{u}) where
  shape : A.Shape → B.Shape
  pos : (s : A.Shape) → B.Pos (shape s) → A.Pos s

def run {A B : Container.{u}} (w : Wire A B) {X : Type u} : Eval A X → Eval B X
  | ⟨s,k⟩ => ⟨w.shape s, k ∘ w.pos s⟩

def I : Container.{u} := ⟨ULift.{u} PUnit.{1}, fun _ => ULift.{u} PUnit.{1}⟩
def tensor (A B : Container.{u}) : Container.{u} :=
  ⟨(s : A.Shape) × (A.Pos s → B.Shape), fun s => (p : A.Pos s.1) × B.Pos (s.2 p)⟩

def wid (A : Container.{u}) : Wire A A := ⟨id, fun _ => id⟩
def seq {A B C : Container.{u}} (f : Wire A B) (g : Wire B C) : Wire A C :=
  ⟨g.shape ∘ f.shape, fun s => f.pos s ∘ g.pos (f.shape s)⟩
def par {A B C D : Container.{u}} (f : Wire A B) (g : Wire C D) :
    Wire (tensor A C) (tensor B D) :=
  ⟨fun s => ⟨f.shape s.1, fun p => g.shape (s.2 (f.pos s.1 p))⟩,
   fun s p => ⟨f.pos s.1 p.1, g.pos (s.2 (f.pos s.1 p.1)) p.2⟩⟩

def star : ULift.{u} PUnit.{1} := ⟨PUnit.unit⟩
def left (A : Container.{u}) : Wire (tensor I A) A :=
  ⟨fun s => s.2 star, fun _ p => ⟨star,p⟩⟩
def right (A : Container.{u}) : Wire (tensor A I) A :=
  ⟨fun s => s.1, fun _ p => ⟨p,star⟩⟩
def leftInv (A : Container.{u}) : Wire A (tensor I A) :=
  ⟨fun s => ⟨star,fun _ => s⟩, fun _ p => p.2⟩
def rightInv (A : Container.{u}) : Wire A (tensor A I) :=
  ⟨fun s => ⟨s,fun _ => star⟩, fun _ p => p.1⟩
def assoc (A B C : Container.{u}) : Wire (tensor (tensor A B) C) (tensor A (tensor B C)) :=
  ⟨fun s => ⟨s.1.1, fun p => ⟨s.1.2 p, fun q => s.2 ⟨p,q⟩⟩⟩,
    fun _ p => ⟨⟨p.1,p.2.1⟩,p.2.2⟩⟩

def unpack (A B : Container.{u}) (X : Type u) : Eval (tensor A B) X ≃ Eval A (Eval B X) where
  toFun v := ⟨v.1.1, fun p => ⟨v.1.2 p, fun q => v.2 ⟨p,q⟩⟩⟩
  invFun v := ⟨⟨v.1, fun p => (v.2 p).1⟩, fun p => (v.2 p.1).2 p.2⟩
  left_inv := by rintro ⟨⟨s,t⟩,k⟩; rfl
  right_inv := by rintro ⟨s,k⟩; rfl

def unitEval (X : Type u) : Eval I X ≃ X where
  toFun v := v.2 star
  invFun x := ⟨star, fun _ => x⟩
  left_inv := by rintro ⟨⟨⟨⟩⟩,k⟩; exact congrArg (Sigma.mk star) (funext fun ⟨⟨⟩⟩ => rfl)
  right_inv := by intro; rfl

/-- Equality on shapes and on backward position maps over the equality of shapes. -/
def Same {A B : Container.{u}} (f g : Wire A B) : Prop :=
  ∀ s, ∃ h : f.shape s = g.shape s, ∀ p : B.Pos (f.shape s),
    f.pos s p = g.pos s (h ▸ p)

def Natural {A B : Container.{u}} (t : ∀ X : Type u, Eval A X → Eval B X) : Prop :=
  ∀ (X Y : Type u) (f : X → Y) (v : Eval A X), act B f (t X v) = t Y (act A f v)

/-- Monad laws in the strict composition category of set endofunctors. -/
def MonadLaws (A : Container.{u}) (η : Wire I A) (μ : Wire (tensor A A) A) : Prop :=
  let e := fun X => run η ∘ (unitEval X).symm
  let m := fun X => run μ ∘ (unpack A A X).symm
  (∀ X (v : Eval A X), m X (e (Eval A X) v) = v) ∧
  (∀ X (v : Eval A X), m X (act A (e X) v) = v) ∧
  (∀ X (v : Eval A (Eval A (Eval A X))),
    m X (m (Eval A X) v) = m X (act A (m X) v))

/-- Comonad laws in the strict composition category of set endofunctors. -/
def ComonadLaws (A : Container.{u}) (ε : Wire A I) (δ : Wire A (tensor A A)) : Prop :=
  let e := fun X => unitEval X ∘ run ε
  let d := fun X => unpack A A X ∘ run δ
  (∀ X (v : Eval A X), e (Eval A X) (d X v) = v) ∧
  (∀ X (v : Eval A X), act A (e X) (d X v) = v) ∧
  (∀ X (v : Eval A X), d (Eval A X) (d X v) = act A (d X) (d X v))

/-- Natural transformations are exactly container wirings. Identity, vertical
composition and horizontal composition are interpreted faithfully. The monad
relations are the two unit laws and associativity, and the comonad relations
are the two counit laws and coassociativity. -/
theorem main :
    (∀ (A B : Container.{u}) (t : ∀ X : Type u, Eval A X → Eval B X),
      Natural t ↔ ∃! w : Wire A B, ∀ X v, run w (X := X) v = t X v) ∧
    (∀ (A B : Container.{u}) (f g : Wire A B), Same f g ↔ f = g) ∧
    (∀ (A : Container.{u}) (X : Type u) (v : Eval A X), run (wid A) v = v) ∧
    (∀ (A B C : Container.{u}) (f : Wire A B) (g : Wire B C) (X : Type u) (v : Eval A X),
      run (seq f g) v = run g (run f v)) ∧
    (∀ (A B C D : Container.{u}) (f : Wire A B) (g : Wire C D)
      (X : Type u) (v : Eval (tensor A C) X),
      unpack B D X (run (par f g) v) = act B (run g) (run f (unpack A C X v))) ∧
    (∀ (A : Container.{u}) (η : Wire I A) (μ : Wire (tensor A A) A),
      (Same (seq (par η (wid A)) μ) (left A) ∧
       Same (seq (par (wid A) η) μ) (right A) ∧
       Same (seq (par μ (wid A)) μ) (seq (assoc A A A) (seq (par (wid A) μ) μ))) ↔
      MonadLaws A η μ) ∧
    (∀ (A : Container.{u}) (ε : Wire A I) (δ : Wire A (tensor A A)),
      (Same (seq δ (par ε (wid A))) (leftInv A) ∧
       Same (seq δ (par (wid A) ε)) (rightInv A) ∧
       Same (seq δ (seq (par δ (wid A)) (assoc A A A))) (seq δ (par (wid A) δ))) ↔
      ComonadLaws A ε δ) := by sorry
end OMA.S_mo_291933
