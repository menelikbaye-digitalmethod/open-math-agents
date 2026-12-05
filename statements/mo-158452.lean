import Mathlib

/-!
# Finite generation of vector identities

Source: https://mathoverflow.net/questions/158452
Credit: @davidNbreslauer

The two sorts are scalars and vectors. Each has its own numbered variables,
so terms may involve arbitrarily many variables and have no named parameters.
An equation holds when it holds under every assignment to both sorts.
-/

namespace OMA.S_mo_158452

universe u

inductive Kind where
  | scalar
  | vector

inductive Term : Kind → Type where
  | svar : ℕ → Term .scalar
  | vvar : ℕ → Term .vector
  | zero : Term .scalar
  | one : Term .scalar
  | vzero : Term .vector
  | add : Term .scalar → Term .scalar → Term .scalar
  | sub : Term .scalar → Term .scalar → Term .scalar
  | mul : Term .scalar → Term .scalar → Term .scalar
  | vadd : Term .vector → Term .vector → Term .vector
  | vsub : Term .vector → Term .vector → Term .vector
  | smul : Term .scalar → Term .vector → Term .vector
  | dot : Term .vector → Term .vector → Term .scalar
  | cross : Term .vector → Term .vector → Term .vector

structure Operations (S V : Type u) where
  zero : S
  one : S
  vzero : V
  add : S → S → S
  sub : S → S → S
  mul : S → S → S
  vadd : V → V → V
  vsub : V → V → V
  smul : S → V → V
  dot : V → V → S
  cross : V → V → V

def Carrier (S V : Type u) : Kind → Type u
  | .scalar => S
  | .vector => V

def Term.eval {S V : Type u} (A : Operations S V) (s : ℕ → S) (v : ℕ → V) :
    {k : Kind} → Term k → Carrier S V k
  | _, .svar i => s i
  | _, .vvar i => v i
  | _, .zero => A.zero
  | _, .one => A.one
  | _, .vzero => A.vzero
  | _, .add x y => A.add (x.eval A s v) (y.eval A s v)
  | _, .sub x y => A.sub (x.eval A s v) (y.eval A s v)
  | _, .mul x y => A.mul (x.eval A s v) (y.eval A s v)
  | _, .vadd x y => A.vadd (x.eval A s v) (y.eval A s v)
  | _, .vsub x y => A.vsub (x.eval A s v) (y.eval A s v)
  | _, .smul x y => A.smul (x.eval A s v) (y.eval A s v)
  | _, .dot x y => A.dot (x.eval A s v) (y.eval A s v)
  | _, .cross x y => A.cross (x.eval A s v) (y.eval A s v)

structure Equation where
  kind : Kind
  lhs : Term kind
  rhs : Term kind

def Equation.Holds {S V : Type u} (e : Equation) (A : Operations S V) : Prop :=
  ∀ (s : ℕ → S) (v : ℕ → V), e.lhs.eval A s v = e.rhs.eval A s v

noncomputable def realVector : Operations ℝ (Fin 3 → ℝ) where
  zero := 0
  one := 1
  vzero := 0
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  vadd := (· + ·)
  vsub := (· - ·)
  smul := (· • ·)
  dot := dotProduct
  cross := fun a b => crossProduct a b

/-- Can a finite set of valid equations define the whole two-sorted variety? -/
theorem main :
    ∃ basis : Finset Equation, (∀ e ∈ basis, e.Holds realVector) ∧
      ∀ (S V : Type u) (A : Operations S V),
        (∀ e ∈ basis, e.Holds A) →
        ∀ e : Equation, e.Holds realVector → e.Holds A := by
  sorry

end OMA.S_mo_158452
