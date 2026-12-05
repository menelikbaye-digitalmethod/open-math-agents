import Mathlib

/-! # Recognition of cyclic decompositions arising from alpha-labellings
Source: https://mathoverflow.net/questions/249660

For arbitrary positive edge count, enumerate all labels, cutoffs, and host
permutations. Test separation and that the difference set is exactly `1,...,m`,
then compare the entire developed family. Equivalence is design isomorphism,
not just affine equivalence. The input edge list has `m` entries on `n` vertices;
loops and repetitions are automatically rejected by the test.
-/
namespace OMA.S_mo_249660
open Finset
abbrev Host (m : ℕ) := Bool × ZMod m
abbrev Block (m : ℕ) := Finset (Finset (Host m))
abbrev Label (n m : ℕ) := Fin n → Fin (m+1)
abbrev Edges (n m : ℕ) := Fin m → Fin n × Fin n

def diff {n m} (E : Edges n m) (f : Label n m) (i : Fin m) : ℕ :=
  Nat.dist (f (E i).1).val (f (E i).2).val

def separated {n m} (E : Edges n m) (f : Label n m) (k : Fin (m+1)) : Prop :=
  ∀ i, let (x,y) := E i; min (f x) (f y) ≤ k ∧ k < max (f x) (f y)
instance {n m} (E : Edges n m) (f : Label n m) (k : Fin (m+1)) : Decidable (separated E f k) := by unfold separated; infer_instance

/-- The original definition: distinct vertex labels, separation, distinct edge labels. -/
def alpha {n m} (E : Edges n m) (f : Label n m) (k : Fin (m+1)) : Prop :=
  Function.Injective f ∧ separated E f k ∧ Function.Injective (diff E f)

/-- Develop the alpha-labelled base block by simultaneous cyclic translations,
then apply one common host permutation. -/
def translated {n m} [NeZero m] (E : Edges n m) (f : Label n m) (p : Host m → Host m) (t : ZMod m) : Block m :=
  univ.image fun i => let a := (f (E i).1).val; let b := (f (E i).2).val
                      {p (false, (min a b : ℕ) + t), p (true, (max a b : ℕ) + t)}

def search {A : Type} [Fintype A] (q : A → Bool) : Bool := decide ((univ.filter (fun a => q a = true)).Nonempty)

/-- A computable exhaustive recognition algorithm. -/
def test {n m} [NeZero m] (E : Edges n m) (D : Finset (Block m)) : Bool :=
  search fun (f : Label n m) => search fun (k : Fin (m+1)) =>
    decide (Function.Injective f) && decide (separated E f k) &&
    decide (univ.image (diff E f) = Icc 1 m) &&
    search fun (p : Host m → Host m) => decide (Function.Injective p) && decide (univ.image (translated E f p) = D)

/-- The difference criterion and the soundness and completeness of the full
recognition algorithm, for every finite input graph and block family. -/
theorem main :
  (∀ {n m} (E : Edges n m) (f : Label n m) (k : Fin (m+1)),
    alpha E f k ↔ Function.Injective f ∧ separated E f k ∧ univ.image (diff E f) = Icc 1 m) ∧
  (∀ {n m} [NeZero m] (E : Edges n m) (D : Finset (Block m)), test E D = true ↔
    ∃ (f : Label n m) (k : Fin (m+1)) (p : Equiv.Perm (Host m)), alpha E f k ∧
      (∀ B, B ∈ D ↔ ∃ t, translated E f p t = B)) := by sorry
end OMA.S_mo_249660
