import Mathlib

/-!
# Closing Subsets Under Operations

Source: https://mathoverflow.net/questions/298971
Credit: @marcusbuffett
-/

namespace OMA.S_mo_298971

open scoped BigOperators

abbrev Operation (A : Type*) := Σ n : ℕ, (Fin n → A) → A

def ClosedUnder {A : Type*} (f : Operation A) (S : Set A) : Prop :=
  ∀ x : Fin f.1 → A, (∀ i, x i ∈ S) → f.2 x ∈ S

/-- The elements obtainable from S by finitely many applications of f. -/
inductive Generated {A : Type*} (f : Operation A) (S : Set A) : A → Prop
  | base {a} : a ∈ S → Generated f S a
  | step (x : Fin f.1 → A) : (∀ i, Generated f S (x i)) → Generated f S (f.2 x)

def closure {A : Type*} (f : Operation A) (S : Set A) : Set A := {a | Generated f S a}

/-- The later operation distributes through the earlier operation in every
argument, including the constant identity when the later operation is nullary. -/
def Distributes {A : Type*} (f g : Operation A) : Prop :=
  ∀ (y : Fin g.1 → A) (i : Fin g.1) (x : Fin f.1 → A),
    g.2 (Function.update y i (f.2 x)) =
      f.2 (fun j => g.2 (Function.update y i (x j)))

theorem main :
    (∀ {A : Type*} (f g : Operation A) (S : Set A),
      Distributes f g → ClosedUnder g S → ClosedUnder g (closure f S)) ∧
    (∀ {A : Type*} (fs : List (Operation A)) (S : Set A),
      fs.Pairwise (fun g f => Distributes f g) →
      ∀ g ∈ fs, ClosedUnder g (fs.foldl (fun T f => closure f T) S)) := by
  sorry

end OMA.S_mo_298971
