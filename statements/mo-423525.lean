import Mathlib

namespace OMA.S_mo_423525

universe u v

/-- Ring terms with free individual variables in V. -/
inductive Term (V : Type v) where
  | var : V → Term V
  | zero | one
  | add : Term V → Term V → Term V
  | mul : Term V → Term V → Term V
  | neg : Term V → Term V

def Term.eval {R : Type u} [Ring R] {V : Type v} (x : V → R) : Term V → R
  | .var i => x i
  | .zero => 0
  | .one => 1
  | .add a b => a.eval x + b.eval x
  | .mul a b => a.eval x * b.eval x
  | .neg a => -a.eval x

/-- Infinitary second-order formulas of the ring language. P n indexes free
n-ary relation variables. Binding a block adds its names on the left of a sum,
so that scope is tracked by the type of the body. -/
inductive Formula : Type v → (ℕ → Type v) → Type (v+1) where
  | equal {V P} (a b : Term V) : Formula V P
  | rel {V P n} (p : P n) (a : Fin n → Term V) : Formula V P
  | conj {V P} (a b : Formula V P) : Formula V P
  | imp {V P} (a b : Formula V P) : Formula V P
  | iff' {V P} (a b : Formula V P) : Formula V P
  | neg {V P} (a : Formula V P) : Formula V P
  | allOf {V P} {I : Type v} (f : I → Formula V P) : Formula V P
  | anyOf {V P} {I : Type v} (f : I → Formula V P) : Formula V P
  | allV {V P} (I : Type v) (f : Formula (I ⊕ V) P) : Formula V P
  | exV {V P} (I : Type v) (f : Formula (I ⊕ V) P) : Formula V P
  | allR {V P} (I : ℕ → Type v) (f : Formula V (fun n => I n ⊕ P n)) : Formula V P
  | exR {V P} (I : ℕ → Type v) (f : Formula V (fun n => I n ⊕ P n)) : Formula V P

/-- Full semantics. In particular the relation assignments are unrestricted. -/
def Formula.Realize {R : Type u} [Ring R] {V : Type v} {P : ℕ → Type v}
    (f : Formula V P) (x : V → R) (p : ∀ n, P n → (Fin n → R) → Prop) : Prop :=
  match f with
  | .equal a b => a.eval x = b.eval x
  | .rel s a => p _ s (fun i => (a i).eval x)
  | .conj a b => a.Realize x p ∧ b.Realize x p
  | .imp a b => a.Realize x p → b.Realize x p
  | .iff' a b => a.Realize x p ↔ b.Realize x p
  | .neg a => ¬ a.Realize x p
  | .allOf g => ∀ i, (g i).Realize x p
  | .anyOf g => ∃ i, (g i).Realize x p
  | .allV _ g => ∀ y, g.Realize (Sum.elim y x) p
  | .exV _ g => ∃ y, g.Realize (Sum.elim y x) p
  | .allR I g => ∀ q : ∀ n, I n → (Fin n → R) → Prop, g.Realize x (fun n => Sum.elim (q n) (p n))
  | .exR I g => ∃ q : ∀ n, I n → (Fin n → R) → Prop, g.Realize x (fun n => Sum.elim (q n) (p n))

abbrev Sentence := Formula Empty (fun _ => Empty)

def Sentence.Holds (f : Sentence) (R : Type u) [Ring R] : Prop :=
  f.Realize (R := R) Empty.elim (fun _ => Empty.elim)

def Spatial (R : Type u) [Ring R] : Prop :=
  ∃ (X : Type u) (_ : TopologicalSpace X), Nonempty (R ≃+* ContinuousMap X ℝ)

theorem main : ∃ f : Sentence, ∀ (R : Type u) [Ring R], f.Holds R ↔ Spatial R := by
  sorry

end OMA.S_mo_423525
