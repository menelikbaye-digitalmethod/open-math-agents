import Mathlib

/-! # Composition law in the colored operad whose algebras are (symmetric) operads
https://mathoverflow.net/questions/215056

A node numbered `i` has ordered ports `Fin (k i)`. Leaf values are the external input numbers (not necessarily in planar order). At vertex `i` insert `u i`, plugging branch `j` of the old vertex into the leaf *numbered* `j`. Composite vertex numbers are block numbers `(i,h)` in lexicographic enumeration. The external number on a surviving branch is inherited from the outer tree. -/
namespace OMA.S_mo_215056

inductive Tree {A : Type} (k : A → ℕ) (B : Type) where
  | leaf (b : B)
  | node (a : A) (branches : Fin (k a) → Tree k B)

namespace Tree
variable {A B C D : Type} {k : A → ℕ} {l : C → ℕ}

def leaves [DecidableEq B] : Tree k B → B → ℕ
  | .leaf b, x => if b = x then 1 else 0
  | .node _ f, x => ∑ j, leaves (f j) x

def vertices [DecidableEq A] : Tree k B → A → ℕ
  | .leaf _, _ => 0
  | .node a f, x => (if a = x then 1 else 0) + ∑ j, vertices (f j) x

def Numbered [DecidableEq A] [DecidableEq B] (t : Tree k B) : Prop :=
  (∀ a, vertices t a = 1) ∧ (∀ b, leaves t b = 1)

/-- Relabel the inserted vertices and plug old branches into numbered leaves. -/
def plug (v : A → C) (e : ∀ a, k a = l (v a)) (f : B → Tree l D) : Tree k B → Tree l D
  | .leaf b => f b
  | .node a g => .node (v a) (fun j => plug v e f (g (Fin.cast (e a).symm j)))

variable {n : ℕ} {K : Fin n → ℕ} {m : Fin n → ℕ} {L : (i : Fin n) → Fin (m i) → ℕ}

def compose (u : (i : Fin n) → Tree (L i) (Fin (K i))) : Tree K B → Tree (fun p : Sigma (fun i => Fin (m i)) => L p.1 p.2) B
  | .leaf b => .leaf b
  | .node i g => plug (fun a => ⟨i,a⟩) (fun _ => rfl) (fun j => compose u (g j)) (u i)

/-- Forget external numbers, retaining the full planar tree and its vertex numbering. -/
def forget : Tree k B → Tree k ℕ
  | .leaf _ => .leaf 0
  | .node a g => .node a (fun j => forget (g j))
end Tree
open OMA.S_mo_215056.Tree

/-- External input numbers are inherited exactly once, but the numbered planar shape is not in general independent of the input-edge numberings of the inserted trees. -/
theorem main : (∀ {n r : ℕ} {K m : Fin n → ℕ} {L : (i : Fin n) → Fin (m i) → ℕ}
    (t : Tree K (Fin r)) (u : (i : Fin n) → Tree (L i) (Fin (K i))),
    t.Numbered → (∀ i, (u i).Numbered) → ∀ b, (compose u t).leaves b = t.leaves b) ∧
  (∃ (n r : ℕ) (K m : Fin n → ℕ) (L : (i : Fin n) → Fin (m i) → ℕ)
    (t : Tree K (Fin r)) (u v : (i : Fin n) → Tree (L i) (Fin (K i))),
    t.Numbered ∧ (∀ i, (u i).Numbered ∧ (v i).Numbered ∧ (u i).forget = (v i).forget) ∧
    (compose u t).forget ≠ (compose v t).forget) := by sorry

end OMA.S_mo_215056
