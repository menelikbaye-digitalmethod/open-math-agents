import Mathlib
/-! # When are localizations of Lawvere theories flat?
https://mathoverflow.net/questions/94372

Models of the free theory have an arbitrary tuple of operations. In the commutative variant we impose the interchange laws on every pair of components. -/
namespace OMA.S_mo_94372
structure Alg (n : ℕ) where
  carrier : Type
  op : (Fin n → carrier) → Fin n → carrier

def Comm {n} (A : Alg n) := ∀ (x : Fin n → Fin n → A.carrier) i j,
  A.op (fun r => A.op (x r) j) i = A.op (fun s => A.op (fun r => x r s) i) j

def Hom {n} (A B : Alg n) (f : A.carrier → B.carrier) := ∀ x i, f (A.op x i) = B.op (fun j => f (x j)) i

def Local {n} (A : Alg n) := Function.Bijective A.op

def Reflection {n} (c : Bool) (A R : Alg n) (u : A.carrier → R.carrier) :=
  (c = true → Comm R) ∧ Local R ∧ Hom A R u ∧ ∀ B : Alg n, (c = true → Comm B) → Local B → ∀ f, Hom A B f → ∃! g, Hom R B g ∧ g ∘ u = f

/-- Failure of pullback preservation in both free theories: the disjoint singleton legs have empty pullback, already local, but after reflection their legs into P coincide. -/
theorem main : ∀ n : ℕ, 2 ≤ n → ∀ c : Bool, ∃ (A P E : Alg n) (u : A.carrier → P.carrier) (l r : P.carrier → A.carrier),
  Comm A ∧ Comm P ∧ Comm E ∧ Local E ∧ IsEmpty E.carrier ∧ Nonempty P.carrier ∧ Subsingleton P.carrier ∧ Hom P A l ∧ Hom P A r ∧ (∀ x y, l x ≠ r y) ∧ Reflection c A P u ∧ u ∘ l = u ∘ r := by sorry
end OMA.S_mo_94372
