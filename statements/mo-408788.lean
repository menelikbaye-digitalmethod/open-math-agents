import Mathlib

/-! # Operads and Inverses
Source: https://mathoverflow.net/questions/408788 -/

namespace OMA.S_mo_408788

/-- The operation data of an ordinary symmetric operad. The composite is
specified with a bijection identifying the disjoint union of incoming slots
with the slots of the result. We need no axioms on this data for the
obstruction, so in particular it applies to every symmetric operad. -/
structure OperadData where
  Op : ℕ → Type
  id : Op 1
  reindex : ∀ n, Equiv.Perm (Fin n) → Op n → Op n
  comp : ∀ (n k : ℕ) (m : Fin n → ℕ),
    ((Σ i : Fin n, Fin (m i)) ≃ Fin k) → Op n → (∀ i, Op (m i)) → Op k

/-- Actions preserve identity, permutations, and every operadic composite. -/
def OperadData.Models (P : OperadData) (A : Type) (mul : A → A → A) (one : A)
    (b : P.Op 2) (u : P.Op 0) : Prop :=
  ∃ a : ∀ n, P.Op n → (Fin n → A) → A,
    (∀ x, a 1 P.id x = x 0) ∧
    (∀ n (σ : Equiv.Perm (Fin n)) (o : P.Op n) x,
      a n (P.reindex n σ o) x = a n o (x ∘ σ)) ∧
    (∀ (n k : ℕ) (m : Fin n → ℕ) (e : (Σ i : Fin n, Fin (m i)) ≃ Fin k)
      (o : P.Op n) (p : ∀ i, P.Op (m i)) (x : Fin k → A),
      a k (P.comp n k m e o p) x = a n o (fun i => a (m i) (p i) (fun j => x (e ⟨i,j⟩)))) ∧
    (∀ x, a 2 b x = mul (x 0) (x 1)) ∧ (∀ x, a 0 u x = one)

/-- Cartesian operadic syntax: an input variable can be reused or omitted.
Substitution is simultaneous, as for a clone (Lawvere theory). -/
inductive Term (Op : ℕ → Type) (V : Type) : Type
  | var : V → Term Op V
  | app (n : ℕ) : Op n → (Fin n → Term Op V) → Term Op V

def Term.subst {Op : ℕ → Type} {V W : Type} (s : V → Term Op W) :
    Term Op V → Term Op W
  | .var v => s v
  | .app n o t => .app n o (fun k => subst s (t k))

def Term.eval {Op : ℕ → Type} {V A : Type}
    (a : ∀ n, Op n → (Fin n → A) → A) (x : V → A) : Term Op V → A
  | .var v => x v
  | .app n o t => a n o (fun k => eval a x (t k))

structure CartesianPresentation where
  Op : ℕ → Type
  Eqn : ℕ → Type
  lhs : ∀ n, Eqn n → Term Op (Fin n)
  rhs : ∀ n, Eqn n → Term Op (Fin n)

def CartesianPresentation.Satisfies (P : CartesianPresentation) {A : Type}
    (a : ∀ n, P.Op n → (Fin n → A) → A) : Prop :=
  ∀ n (e : P.Eqn n) (x : Fin n → A), (P.lhs n e).eval a x = (P.rhs n e).eval a x

inductive GOp : ℕ → Type
  | one : GOp 0
  | inv : GOp 1
  | mul : GOp 2

abbrev GTerm (n : ℕ) := Term GOp (Fin n)

def gOne {n : ℕ} : GTerm n := .app 0 .one Fin.elim0

def gInv {n : ℕ} (x : GTerm n) : GTerm n := .app 1 .inv (fun _ => x)

def gMul {n : ℕ} (x y : GTerm n) : GTerm n := .app 2 .mul (Fin.cases x (fun _ => y))

inductive GEqn : ℕ → Type
  | assoc : GEqn 3
  | leftUnit : GEqn 1
  | rightUnit : GEqn 1
  | leftInv : GEqn 1
  | rightInv : GEqn 1

/-- A cartesian operad presentation of groups. The cancellation relations
use the variable twice on the left and not at all on the right. -/
def groupPresentation : CartesianPresentation where
  Op := GOp
  Eqn := GEqn
  lhs := fun _ e => match e with
    | .assoc => gMul (gMul (.var 0) (.var 1)) (.var 2)
    | .leftUnit => gMul gOne (.var 0)
    | .rightUnit => gMul (.var 0) gOne
    | .leftInv => gMul (gInv (.var 0)) (.var 0)
    | .rightInv => gMul (.var 0) (gInv (.var 0))
  rhs := fun _ e => match e with
    | .assoc => gMul (.var 0) (gMul (.var 1) (.var 2))
    | .leftUnit | .rightUnit => .var 0
    | .leftInv | .rightInv => gOne

def groupAction {M : Type} [Monoid M] (i : M → M) :
    ∀ n, GOp n → (Fin n → M) → M
  | _, .one, _ => 1
  | _, .inv, x => i (x 0)
  | _, .mul, x => x 0 * x 1

/-- No ordinary operad extending the operations of a monoid can have exactly
the groups as its underlying monoids: the terminal-operad action on any
commutative monoid is available by restriction. In cartesian syntax,
substitution is sound and the indicated presentation gives exactly the
invertible monoids, with unique expansion and automatic preservation of inverse. -/
theorem main :
    (∀ (P : OperadData) (b : P.Op 2) (u : P.Op 0),
      P.Models ℤ (· + ·) 0 b u → P.Models ℕ (· + ·) 0 b u) ∧
    (¬ ∃ i : ℕ → ℕ, ∀ x, x + i x = 0) ∧
    (∀ (Op : ℕ → Type) (V W A : Type) (t : Term Op V) (s : V → Term Op W)
      (a : ∀ n, Op n → (Fin n → A) → A) (x : W → A),
      (t.subst s).eval a x = t.eval a (fun v => (s v).eval a x)) ∧
    (∀ (M : Type) [Monoid M], (∀ x : M, IsUnit x) ↔ ∃! i : M → M,
      groupPresentation.Satisfies (groupAction i)) ∧
    (∀ (M N : Type) [Monoid M] [Monoid N] (f : M →* N) (i : M → M) (j : N → N),
      groupPresentation.Satisfies (groupAction i) →
      groupPresentation.Satisfies (groupAction j) →
      ∀ x, f (i x) = j (f x)) := by sorry

end OMA.S_mo_408788
