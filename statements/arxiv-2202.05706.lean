import Mathlib

/-!
# Compatibility graphs and κ-inversions of standard tiered trees

Michele D'Adderio, Alessandro Iraci, Yvan LeBorgne, Marino Romero, and
Anna Vanden Wyngaerd, *Tiered trees and Theta operators*, Remark 3.14
and Proposition 3.15.
https://arxiv.org/abs/2202.05706

The vertex labels identify the compatibility graph with the inversion graph
of the word whose entries are the vertex count minus the corresponding level.
These differences are written as integers to preserve their order. For a
standard tiered rooted tree, the tiered inversion count equals the κ-inversion
count in the compatibility graph.
-/

namespace OMA.S_arxiv_2202_05706

def compatibility {V : Type} {n : ℕ} (w : V → Fin n) (lv : V → ℕ) : SimpleGraph V where
  Adj u v := (lv u < lv v ∧ w u < w v) ∨ (lv v < lv u ∧ w v < w u)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun v => by simp⟩

def inversionGraph {n : ℕ} (word : Fin n → ℤ) : SimpleGraph (Fin n) where
  Adj i j := (i < j ∧ word j < word i) ∨ (j < i ∧ word i < word j)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun v => by simp⟩

def descendant {V : Type} (parent : V → V) (u v : V) : Prop :=
  ∃ k > 0, parent^[k] v = u

open SimpleGraph

theorem main : ∀ (V : Type) [Fintype V] (T : SimpleGraph V)
    (w : V ≃ Fin (Fintype.card V)) (lv : V → ℕ),
    T.IsTree → T ≤ compatibility w lv →
    (∃ φ : compatibility w lv ≃g
      inversionGraph (fun i => (Fintype.card V : ℤ) - lv (w.symm i)),
      ∀ v, φ v = w v) ∧
    ∀ (root : V) (parent : V → V), (∀ v, lv v = 0 ↔ v = root) →
      parent root = root → (∀ v ≠ root, T.Adj v (parent v)) →
      (∀ v, ∃ k, parent^[k] v = root) →
      Nat.card {p : V × V // p.1 ≠ root ∧ p.2 ≠ root ∧
        descendant parent p.1 p.2 ∧ (compatibility w lv).Adj (parent p.1) p.2 ∧
        (w p.2 < w p.1 ∨ (w p.2 = w p.1 ∧ lv p.1 < lv p.2))} =
      Nat.card {p : V × V // p.1 ≠ root ∧ descendant parent p.1 p.2 ∧
        w p.2 < w p.1 ∧ (compatibility w lv).Adj (parent p.1) p.2} := by
  sorry

end OMA.S_arxiv_2202_05706
