import Mathlib
/-! # Faithful group actions on tuples from algebraic structures
https://mathoverflow.net/questions/327435

Unary algebras with inverse operations; the acting group is the infinite cyclic
group. The normalizer is a finite-control stack machine with unary output.
-/
namespace OMA.S_mo_327435
abbrev Word := List Bool
structure Alg (X : Type) where
  p : X → X
  m : X → X
def Valid {X} (A : Alg X) := Function.LeftInverse A.p A.m ∧ Function.LeftInverse A.m A.p
def act {X} (A : Alg X) (x : X) : Word → X
  | [] => x
  | b :: w => act A (if b then A.p x else A.m x) w
def expn : Word → ℤ
  | [] => 0
  | b :: w => (if b then 1 else -1) + expn w
def shift : Alg ℤ := ⟨(· + 1), (· - 1)⟩
inductive Config where
  | scan (input : Word) (positive : Bool) (stack : List Unit)
  | emit (stack output : List Unit)
  | done (output : List Unit)
def tick : Config → Config
  | .scan [] p s => .emit s (if p then [] else [()])
  | .scan (b::w) p s => if b = p then .scan w p (()::s) else match s with
    | [] => .scan w (!p) []
    | _::t => .scan w p t
  | .emit [] o => .done o
  | .emit (_::t) o => .emit t (()::()::o)
  | .done o => .done o
def code (w : Word) : ℕ := if expn w ≥ 0 then 2*(expn w).toNat else 2*(-expn w-1).toNat+1
theorem main :
  Infinite ℤ ∧ Valid shift ∧ (∀ z : ℤ, ∃ w, act shift 0 w = z) ∧
  (∀ u v : Word, code u = code v ↔ expn u = expn v) ∧
  (∀ w, ∃ t ≤ 2*w.length+2, ∃ o, tick^[t] (.scan w true []) = .done o ∧ o.length = code w) ∧
  (∀ u v : Word, (∀ (X : Type) (A : Alg X), Valid A → ∀ x, act A x u = act A x v) ↔ expn u = expn v) ∧
  (∀ (X : Type) (A : Alg X), Valid A ↔ ∀ u v, expn u = expn v → ∀ x, act A x u = act A x v) ∧
  (∀ (i j : ℕ) (u v : Word), (∀ (X : Type) (A : Alg X), Valid A → ∀ a : ℕ → X, act A (a i) u = act A (a j) v) ↔ i = j ∧ expn u = expn v) := by sorry
end OMA.S_mo_327435
