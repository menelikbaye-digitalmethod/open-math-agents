import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic

open Matrix

namespace OMA.S_mo_247580

def SymmetricScheme {V : Type} [Fintype V] [DecidableEq V]
    (C : Subalgebra ℝ (Matrix V V ℝ)) : Prop :=
  Matrix.of (fun _ _ => (1 : ℝ)) ∈ C ∧
  (∀ A ∈ C, Aᵀ = A) ∧
  ∀ A ∈ C, ∀ B ∈ C, Matrix.hadamard A B ∈ C

noncomputable def minimalScheme {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) : Subalgebra ℝ (Matrix V V ℝ) :=
  sInf {C | SymmetricScheme C ∧ A ∈ C}

noncomputable def markedAdjacency {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) : minimalScheme A :=
  ⟨A, Algebra.mem_sInf.mpr fun _ h => h.2⟩

def circulant {n : ℕ} (S : Set (ZMod n)) (hzero : 0 ∉ S)
    (hsymm : ∀ t, t ∈ S ↔ -t ∈ S) : SimpleGraph (ZMod n) where
  Adj u v := v - u ∈ S
  symm := ⟨fun {u v} h => by
    simpa only [neg_sub] using (hsymm (v - u)).mp h⟩
  loopless := ⟨fun u => by simpa only [sub_self] using hzero⟩

noncomputable def adjacency {V : Type} (G : SimpleGraph V) : Matrix V V ℝ := by
  classical
  exact G.adjMatrix ℝ

def PreservesSchemeOperations {V : Type} [Fintype V] [DecidableEq V]
    {C D : Subalgebra ℝ (Matrix V V ℝ)} (φ : C ≃ₐ[ℝ] D) : Prop :=
  (∀ (A B : C) (h : Matrix.hadamard A.val B.val ∈ C),
    (φ ⟨Matrix.hadamard A.val B.val, h⟩).val = Matrix.hadamard (φ A).val (φ B).val) ∧
  (∀ (A : C) (h : (A.val)ᵀ ∈ C), (φ ⟨(A.val)ᵀ, h⟩).val = ((φ A).val)ᵀ)

/--
For two undirected circulants of the same order, take the smallest real
symmetric association schemes containing their adjacency matrices. The question
asks whether the circulants can be nonisomorphic when there is a scheme
isomorphism sending the first adjacency matrix to the second. The isomorphism
preserves ordinary multiplication, entrywise multiplication, and transpose.
Source: https://mathoverflow.net/questions/247580
-/
theorem main :
    ∃ (n : ℕ) (hn : NeZero n) (S T : Set (ZMod n))
      (hS0 : 0 ∉ S) (hT0 : 0 ∉ T)
      (hS : ∀ t, t ∈ S ↔ -t ∈ S) (hT : ∀ t, t ∈ T ↔ -t ∈ T),
      letI := hn
      let X := circulant S hS0 hS
      let Y := circulant T hT0 hT
      let AX := adjacency X
      let AY := adjacency Y
      SymmetricScheme (minimalScheme AX) ∧ SymmetricScheme (minimalScheme AY) ∧
      (∃ φ : minimalScheme AX ≃ₐ[ℝ] minimalScheme AY,
        PreservesSchemeOperations φ ∧ φ (markedAdjacency AX) = markedAdjacency AY) ∧
      ¬ Nonempty (X ≃g Y) := by
  sorry

end OMA.S_mo_247580
