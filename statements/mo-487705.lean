import Mathlib

/-! # Differential calculus on Frölicher Groups
https://mathoverflow.net/questions/487705
-/
namespace OMA.S_mo_487705

structure Fro (X : Type*) where
  curve : (ℝ → X) → Prop
  test : (X → ℝ) → Prop
  curve_iff : ∀ c, curve c ↔ ∀ p, test p → ContDiff ℝ ⊤ (p ∘ c)
  test_iff : ∀ p, test p ↔ ∀ c, curve c → ContDiff ℝ ⊤ (p ∘ c)

def Smooth {X Y : Type*} (A : Fro X) (B : Fro Y) (f : X → Y) :=
  ∀ c, A.curve c → B.curve (f ∘ c)

def Based {X : Type*} (A : Fro X) (x : X) := {c : ℝ → X // A.curve c ∧ c 0 = x}

def rel {X : Type*} {A : Fro X} {x : X} (c d : Based A x) :=
  ∀ p, A.test p → deriv (p ∘ c.val) 0 = deriv (p ∘ d.val) 0

def jets {X : Type*} (A : Fro X) (x : X) : Setoid (Based A x) where
  r := rel
  iseqv := ⟨fun _ _ _ => rfl, fun h p hp => (h p hp).symm, fun h k p hp => (h p hp).trans (k p hp)⟩

abbrev Tangent {X : Type*} (A : Fro X) (x : X) := Quotient (jets A x)

def push {X Y : Type*} {A : Fro X} {B : Fro Y} {f : X → Y} (h : Smooth A B f) {x} (c : Based A x) : Based B (f x) :=
  ⟨f ∘ c.val, h _ c.property.1, congrArg f c.property.2⟩

/-- The kinematic differential exists for all smooth maps of Frölicher spaces,
so in particular for smooth maps between Frölicher groups. -/
theorem main : ∃ D : ∀ {X Y : Type} {A : Fro X} {B : Fro Y} {f : X → Y}, Smooth A B f → ∀ x, Tangent A x → Tangent B (f x),
  (∀ {X Y : Type} {A : Fro X} {B : Fro Y} {f : X → Y} (h : Smooth A B f) x (c : Based A x), D h x (Quotient.mk _ c) = Quotient.mk _ (push h c)) ∧
  (∀ {X : Type} {A : Fro X} x (v : Tangent A x), D (f := id) (fun c hc => hc) x v = v) ∧
  (∀ {X Y Z : Type} {A : Fro X} {B : Fro Y} {C : Fro Z} {f : X → Y} {g : Y → Z} (h : Smooth A B f) (k : Smooth B C g) x (v : Tangent A x), D (f := g ∘ f) (fun c hc => k _ (h c hc)) x v = D k (f x) (D h x v)) := by sorry
end OMA.S_mo_487705
