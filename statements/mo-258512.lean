import Mathlib

/-! # Which permutation relations preserve a quantum complete intersection?

Mare asks when an algebra with generator power relations, scalar two-letter
swaps on selected pairs, and higher permutation relations in distinct letters
has an admissible ideal and simple socle. This is the displayed presentation
in the source. The generator i has nilpotence exponent m i + 1. An active
pair has x_i x_j = (s i j / s j i) x_j x_i. Both factors are units; this
parametrizes every possible nonzero swap scalar. A higher relation identifies
its source word with a unit multiple of a permutation of that word.

NilpotentWords says that every sufficiently long word dies in the presented
quotient of the free associative algebra. All relations are homogeneous of
length at least two. Under admissibility the generator ideal is the radical
and its simple residue module is K, so the simultaneous kernel of left
multiplication by all generators is the left socle.

The last paragraph of the source also mentions permutations without excluding
the identity. In degree two a nontrivial identity-permutation relation can
annihilate a product in just one order. That broader input is different from
the displayed scalar swap family. The attached proof includes a separate
eight-dimensional multiplication table illustrating the distinction.

Source: https://mathoverflow.net/questions/258512
Credit: Venkateshwar Reddy Jambula (@Venkat-RJ), with Codex assistance.
-/
namespace OMA.S_mo_258512
namespace QuantumNormalize
variable {K ι A : Type*} [Field K] [Ring A] [Algebra K A]
def weight (s : ι → ι → Kˣ) (i : ι) (w : List ι) := (w.map (s i)).prod

def coeff (s : ι → ι → Kˣ) : List ι → Kˣ
  | [] => 1
  | i::w => weight s i w * coeff s w

def eval (g : ι → A) (w : List ι) : A := (w.map g).prod
end QuantumNormalize
namespace QuantumExterior
open Finset QuantumNormalize
abbrev Exp (n : ℕ) := Fin n → ℕ
variable {K : Type*} [Field K] {n : ℕ}
structure Bin (K : Type*) [Field K] (n : ℕ) where
  src : List (Fin n)
  dst : List (Fin n)
  perm : src.Perm dst
  nodup : src.Nodup
  mixed : 2 ≤ src.length
  scalar : Kˣ

def fits (s : Fin n → Fin n → Kˣ) (r : Bin K n) := coeff s r.src = r.scalar * coeff s r.dst

abbrev Free (K : Type*) [Field K] (n : ℕ) := FreeAlgebra K (Fin n)
variable (m : Exp n) (s : Fin n → Fin n → Kˣ) (R : List (Bin K n)) (pairs : Finset (Finset (Fin n)))
inductive SparseRel : Free K n → Free K n → Prop where
  | power (i : Fin n) : SparseRel ((FreeAlgebra.ι K i)^(m i+1)) 0
  | swap (i j : Fin n) (ne : i≠j) (edge : {i,j}∈pairs) :
      SparseRel ((s j i : K) • (FreeAlgebra.ι K i*FreeAlgebra.ι K j))
        ((s i j : K) • (FreeAlgebra.ι K j*FreeAlgebra.ι K i))
  | extra (r : Bin K n) (hr : r∈R) : SparseRel (eval (FreeAlgebra.ι K) r.src)
      ((r.scalar : K) • eval (FreeAlgebra.ι K) r.dst)

abbrev SparseQ := RingQuot (SparseRel m s R pairs)

noncomputable def sparseGen (i : Fin n) : SparseQ m s R pairs :=
  RingQuot.mkAlgHom K (SparseRel m s R pairs) (FreeAlgebra.ι K i)

def covered (P : Finset (Finset (Fin n))) := ∀ i j : Fin n, i≠j → {i,j}∈P

noncomputable def sparseSocle : Submodule K (SparseQ m s R pairs) :=
  ⨅ i : Fin n, LinearMap.ker (LinearMap.mulLeft K (sparseGen m s R pairs i))

def nilpotentWords : Prop := ∃ L : ℕ, ∀ w : List (Fin n), L≤w.length → eval (sparseGen m s R pairs) w=0
end QuantumExterior
open QuantumExterior
theorem main :
    ∀ (K : Type) [Field K] (n : ℕ) (m : Exp n)
      (s : Fin n → Fin n → Kˣ) (R : List (Bin K n)) (pairs : Finset (Finset (Fin n))),
      (∀ i, 1 ≤ m i) → (∀ r∈R, 3≤r.src.length) →
      (nilpotentWords m s R pairs ∧ Module.finrank K (sparseSocle m s R pairs)=1 ↔
        covered pairs ∧ ∀r∈R, fits s r) := by
  sorry
end OMA.S_mo_258512
