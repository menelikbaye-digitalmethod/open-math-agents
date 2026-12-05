import Mathlib

/-!
# Can the equational theory of commutative rings be unpacked from the equational theory of exponentiation?

Source: https://mathoverflow.net/questions/432486
Credit: @marcusbuffett
-/

namespace OMA.S_mo_432486

open scoped BigOperators

inductive Term
  | var (i : ℕ)
  | pow (a b : Term)
  | add (a b : Term)
  | mul (a b : Term)
  | neg (a : Term)
  | zero
  | one

inductive ExpOnly : Term → Prop
  | var (i : ℕ) : ExpOnly (.var i)
  | pow {a b} : ExpOnly a → ExpOnly b → ExpOnly (.pow a b)

inductive RingOnly : Term → Prop
  | var (i : ℕ) : RingOnly (.var i)
  | add {a b} : RingOnly a → RingOnly b → RingOnly (.add a b)
  | mul {a b} : RingOnly a → RingOnly b → RingOnly (.mul a b)
  | neg {a} : RingOnly a → RingOnly (.neg a)
  | zero : RingOnly .zero
  | one : RingOnly .one

structure Operations (α : Type) where
  pow : α → α → α
  add : α → α → α
  mul : α → α → α
  neg : α → α
  zero : α
  one : α

def evaluate {α : Type} (op : Operations α) (v : ℕ → α) : Term → α
  | .var i => v i
  | .pow a b => op.pow (evaluate op v a) (evaluate op v b)
  | .add a b => op.add (evaluate op v a) (evaluate op v b)
  | .mul a b => op.mul (evaluate op v a) (evaluate op v b)
  | .neg a => op.neg (evaluate op v a)
  | .zero => op.zero
  | .one => op.one

def naturalOperations : Operations ℕ :=
  ⟨HPow.hPow, Add.add, Mul.mul, fun _ => 0, 0, 1⟩

def ringOperations (α : Type) [CommRing α] : Operations α :=
  ⟨fun a _ => a, Add.add, Mul.mul, Neg.neg, 0, 1⟩

def Satisfies {α : Type} (op : Operations α) (s t : Term) : Prop :=
  ∀ v, evaluate op v s = evaluate op v t

def ExpModel {α : Type} (op : Operations α) : Prop :=
  ∀ {s t}, ExpOnly s → ExpOnly t → Satisfies naturalOperations s t → Satisfies op s t

def RingLaw (s t : Term) : Prop :=
  ∀ (α : Type) [CommRing α], Satisfies (ringOperations α) s t

theorem main : ∃ E : Set (Term × Term),
    (∀ e ∈ E, ExpOnly e.1) ∧
    ∀ s t, RingOnly s → RingOnly t →
      (RingLaw s t ↔ ∀ (α : Type) (op : Operations α), ExpModel op →
        (∀ e ∈ E, Satisfies op e.1 e.2) → Satisfies op s t) := by
  sorry

end OMA.S_mo_432486
