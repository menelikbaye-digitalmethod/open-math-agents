import Mathlib

/-! # Order theory as a foundation of mathematics?
https://mathoverflow.net/questions/203975

A uniform first-order interpretation of set theory in the language of order.
For any set of membership axioms (including axiom schemes), semantic
consequence is preserved and reflected. The two parameters used by the
interpretation are ordinary variables in the order language. -/
namespace OMA.S_mo_203975
universe u

/-- First-order syntax with equality and one binary predicate. The newest
bound variable has index zero. Negation, conjunction and existence suffice. -/
inductive F where
  | eq (i j : Nat) | atom (i j : Nat) | neg (p : F) | conj (p q : F) | ex (p : F)

def push {A : Type*} (x : A) (s : Nat → A) : Nat → A
  | 0 => x
  | n+1 => s n

def holds {A : Type*} (R : A → A → Prop) (s : Nat → A) : F → Prop
  | .eq i j => s i = s j
  | .atom i j => R (s i) (s j)
  | .neg p => ¬ holds R s p
  | .conj p q => holds R s p ∧ holds R s q
  | .ex p => ∃ x, holds R (push x s) p

def objF (l r i : Nat) : F := .conj (.neg (.eq i l)) (.conj (.neg (.eq i r))
  (.neg (.ex (.conj (.atom 0 (i+1)) (.neg (.eq 0 (i+1)))))))

def edgeF (l r i j : Nat) : F := .ex (.ex (.ex
  (.conj (.atom (i+3) 2) (.conj (.atom (l+3) 2) (.conj (.neg (.atom (r+3) 2))
   (.conj (.atom (j+3) 1) (.conj (.atom (r+3) 1) (.conj (.neg (.atom (l+3) 1))
   (.conj (.atom 2 0) (.atom 1 0))))))))))

def translate (l r : Nat) (v : Nat → Nat) : F → F
  | .eq i j => .eq (v i) (v j)
  | .atom i j => edgeF l r (v i) (v j)
  | .neg p => .neg (translate l r v p)
  | .conj p q => .conj (translate l r v p) (translate l r v q)
  | .ex p => .ex (.conj (objF (l+1) (r+1) 0)
      (translate (l+1) (r+1) (push 0 (fun i => v i + 1)) p))

/-- Semantic entailment over arbitrary membership structures versus entailment
of the translated formulas over partial orders. Variables 0,1 are the tags;
all source variables range over objects of the interpreted domain. -/
theorem main : ∀ (T : Set F) (p : F),
  (∀ (A : Type u) (R : A → A → Prop) (s : Nat → A),
    (∀ q ∈ T, holds R s q) → holds R s p) ↔
  (∀ (P : Type u) [PartialOrder P] (s : Nat → P),
    (∀ i : Nat, holds (· ≤ ·) s (objF 0 1 (i+2))) →
    (∀ q ∈ T, holds (· ≤ ·) s (translate 0 1 (·+2) q)) →
    holds (· ≤ ·) s (translate 0 1 (·+2) p)) := by sorry
end OMA.S_mo_203975
