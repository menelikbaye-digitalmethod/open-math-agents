import Mathlib

/-!
# Partition into two induced trees and Hamiltonian plane duals

Source: https://mathoverflow.net/questions/308344
Credit: @romechenko

A connected plane graph can be partitioned into two induced trees
exactly when its dual has a Hamiltonian cycle. A rotation system gives
the embedding. The dual retains parallel edges and loops so the criterion
also applies when there are two faces or when the graph is a tree.
-/

namespace OMA.S_mo_308344

def InSameOrbit {D : Type*} (permutation : Equiv.Perm D) (d e : D) : Prop :=
  ∃ k : ℕ, (permutation ^ k) d = e

def faceStep {V : Type*} {G : SimpleGraph V} (rotation : Equiv.Perm G.Dart) :
    Equiv.Perm G.Dart where
  toFun d := rotation d.symm
  invFun d := (rotation.symm d).symm
  left_inv d := by simp
  right_inv d := by simp

theorem main :
    ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
      G.Connected → ∀ rotation : Equiv.Perm G.Dart,
      (∀ d e : G.Dart, InSameOrbit rotation d e ↔ d.fst = e.fst) →
      ∀ (f : ℕ) (positiveFaces : 0 < f) (face : G.Dart → Fin f),
      Function.Surjective face →
      (∀ d e : G.Dart, InSameOrbit (faceStep rotation) d e ↔ face d = face e) →
      Fintype.card V + f = G.edgeSet.ncard + 2 →
    (∃ A : Set V, (G.induce A).IsTree ∧ (G.induce Aᶜ).IsTree) ↔
    ∃ (order : Equiv.Perm (Fin f)) (dart : Fin f → G.Dart),
      Function.Injective (fun i => (dart i).edge) ∧
        ∀ i : Fin f, face (dart i) = order i ∧
          face (dart i).symm = order ⟨(i.val + 1) % f, Nat.mod_lt _ positiveFaces⟩ := by
  sorry

end OMA.S_mo_308344
