import Mathlib

/-!
# Towards a Singular Value Decomposition and spectral theory for all rings

Ran Gutin, https://arxiv.org/abs/2112.10247, §5, Conjectures 1 and 2.

Freeness is expressed by a surjective multiset label on matrices. Equality of
labels is precisely the equivalence relation defining the quotient, and block
sum is sent to multiset addition.
-/

namespace OMA.S_arxiv_2112_10247

open Matrix

abbrev Rect (R : Type) (m n : ℕ) := Matrix (Fin m) (Fin n) R
variable {R : Type}

def OrthogonalUnit [Ring R] [StarRing R] {n : ℕ} (U : Rect R n n) : Prop :=
  U * Uᴴ = 1 ∧ Uᴴ * U = 1

def blockSum [Zero R] {m n p q : ℕ} (A : Rect R m n) (B : Rect R p q) :
    Rect R (m + p) (n + q) :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 B)

abbrev Herm (R : Type) [Star R] := Σ n, {A : Rect R n n // A.IsHermitian}

abbrev Mat (R : Type) := Σ m, Σ n, Rect R m n

def hermSum [Ring R] [StarRing R] (A B : Herm R) : Herm R :=
  ⟨A.1 + B.1, blockSum A.2.1 B.2.1, by
    have h := A.2.2.fromBlocks (B := (0 : Matrix (Fin A.1) (Fin B.1) R))
      (C := 0) (by simp) B.2.2
    apply Matrix.ext
    intro i j
    exact congrFun (congrFun h (finSumFinEquiv.symm i)) (finSumFinEquiv.symm j)⟩

def matSum [Zero R] (A B : Mat R) : Mat R :=
  ⟨A.1 + B.1, A.2.1 + B.2.1, blockSum A.2.2 B.2.2⟩

def HermEquivalent [Ring R] [StarRing R] (A B : Herm R) : Prop :=
  ∃ (h : B.1 = A.1) (U : Rect R A.1 A.1),
    OrthogonalUnit U ∧ A.2.1 = U * (h ▸ B.2.1) * Uᴴ

def MatEquivalent [Ring R] [StarRing R] (A B : Mat R) : Prop :=
  ∃ (hm : B.1 = A.1) (hn : B.2.1 = A.2.1)
    (U : Rect R A.1 A.1) (V : Rect R A.2.1 A.2.1),
    OrthogonalUnit U ∧ OrthogonalUnit V ∧ A.2.2 = U * (hm ▸ hn ▸ B.2.2) * Vᴴ

def FreeQuotient {M : Type} (add : M → M → M) (rel : M → M → Prop) : Prop :=
  ∃ (G : Type) (label : M → Multiset G),
    Function.Surjective label ∧
    (∀ A B, label A = label B ↔ rel A B) ∧
    ∀ A B, label (add A B) = label A + label B

/-- The quotients by unitary similarity and unitary equivalence, respectively,
are free commutative monoids for every star ring. -/
theorem main :
    ∀ (R : Type) [Ring R] [StarRing R],
      FreeQuotient (@hermSum R _ _) (@HermEquivalent R _ _) ∧
      FreeQuotient (@matSum R _) (@MatEquivalent R _ _) := by
  sorry

end OMA.S_arxiv_2112_10247
