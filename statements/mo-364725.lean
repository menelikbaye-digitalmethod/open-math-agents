import Mathlib

/-!
# Acyclic extensions of acyclic simplicial complexes

Source: https://mathoverflow.net/questions/364725
Credit: Sudharsan Rajendiran

A simplicial complex `X` is acyclic if its reduced integral simplicial homology groups vanish in
all degrees `p ≥ 0`. The asker asks whether, for every `n > 0`, every `n`-dimensional acyclic
simplicial complex `X` with vertex set `V` extends to an `n`-dimensional acyclic simplicial
complex `Y` on `V` with complete `(n-1)`-skeleton (every `n`-element subset of `V` is a face),
and says they suspect this is true. We state this suspected positive answer.

Formalization conventions:
* The vertex set is `V = Fin m` (finite); a complex is a finite set of nonempty finsets closed
  under nonempty subsets, and `X` has vertex set `V` when every singleton is a face.
* `p`-chains are integer-valued functions supported on the faces with `p + 1` vertices. A face is
  oriented by the order of `Fin m`; the boundary of a face `s` is
  `∑_{v ∈ s} (-1)^#{w ∈ s | w < v} • (s \ {v})`. Evaluating the boundary of a `0`-chain at the
  empty set gives the augmentation, so vanishing of reduced homology in degree `p` says: every
  `p`-chain with zero (augmented) boundary is the boundary of a `(p+1)`-chain of the complex.
* Dimension `n` means some face has `n + 1` vertices and none has more.
-/

namespace OMA.S_mo_364725

/-- A simplicial complex on `Fin m`: nonempty faces, closed under nonempty subsets. -/
def IsComplex {m : ℕ} (X : Finset (Finset (Fin m))) : Prop :=
  (∀ s ∈ X, s.Nonempty) ∧ ∀ s ∈ X, ∀ t : Finset (Fin m), t.Nonempty → t ⊆ s → t ∈ X

/-- Dimension exactly `n`. -/
def HasDim {m : ℕ} (X : Finset (Finset (Fin m))) (n : ℕ) : Prop :=
  (∃ s ∈ X, s.card = n + 1) ∧ ∀ s ∈ X, s.card ≤ n + 1

/-- The orientation sign of the vertex `v` in the face `s`. -/
def sgn {m : ℕ} (s : Finset (Fin m)) (v : Fin m) : ℤ :=
  (-1) ^ (s.filter (· < v)).card

/-- The coefficient of `t` in the boundary of the chain `c`. -/
def bd {m : ℕ} (c : Finset (Fin m) → ℤ) (t : Finset (Fin m)) : ℤ :=
  ∑ v ∈ Finset.univ \ t, sgn (insert v t) v * c (insert v t)

/-- `c` is a `p`-chain of `X`. -/
def IsChain {m : ℕ} (X : Finset (Finset (Fin m))) (p : ℕ) (c : Finset (Fin m) → ℤ) : Prop :=
  ∀ s, c s ≠ 0 → s ∈ X ∧ s.card = p + 1

/-- All reduced integral homology groups `H̃_p`, `p ≥ 0`, vanish. -/
def Acyclic {m : ℕ} (X : Finset (Finset (Fin m))) : Prop :=
  ∀ p : ℕ, ∀ c : Finset (Fin m) → ℤ, IsChain X p c → (∀ t, bd c t = 0) →
    ∃ d : Finset (Fin m) → ℤ, IsChain X (p + 1) d ∧ ∀ s, bd d s = c s

theorem main :
    ∀ (n m : ℕ) (X : Finset (Finset (Fin m))), 0 < n → IsComplex X → HasDim X n →
      (∀ v : Fin m, {v} ∈ X) → Acyclic X →
      ∃ Y : Finset (Finset (Fin m)), X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
        ∀ s : Finset (Fin m), s.card = n → s ∈ Y := by
  sorry

end OMA.S_mo_364725
