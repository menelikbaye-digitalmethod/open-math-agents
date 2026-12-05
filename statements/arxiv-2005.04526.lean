import Mathlib

/-!
# Monadic definability of frame matroids

Source: Conjecture 1.1 of Funk, Mayhew and Newman, https://arxiv.org/abs/2005.04526.

We use the paper's language MS₀, in which every variable ranges over subsets of the
ground set. A finite frame matroid is a restriction of a finite matroid with a
basis such that every element lies in the closure of at most two basis elements.
This is the framed-extension characterization of the authors' biased-graph
definition. Finite ground sets are labeled by `Fin n`.
-/

namespace OMA.S_arxiv_2005_04526

/-- MS₀ formulas in a context of `k` set variables. -/
inductive MSO : ℕ → Type
  | independent {k} : Fin k → MSO k
  | subset {k} : Fin k → Fin k → MSO k
  | neg {k} : MSO k → MSO k
  | conj {k} : MSO k → MSO k → MSO k
  | existsSet {k} : MSO (k + 1) → MSO k

/-- Satisfaction of an MS₀ formula under a set assignment. The matroid's ground
set is the whole ambient type in the statement below. -/
def Satisfies {n : ℕ} (M : Matroid (Fin n)) {k : ℕ}
    (env : Fin k → Set (Fin n)) : MSO k → Prop
  | .independent i => M.Indep (env i)
  | .subset i j => env i ⊆ env j
  | .neg φ => ¬ Satisfies M env φ
  | .conj φ ψ => Satisfies M env φ ∧ Satisfies M env ψ
  | .existsSet φ => ∃ S : Set (Fin n), Satisfies M (Fin.cons S env) φ

/-- The input occurs as a restriction of a matroid with a frame. -/
def IsFrame {n : ℕ} (M : Matroid (Fin n)) : Prop :=
  ∃ (m : ℕ) (N : Matroid (Fin m)) (embed : Fin n ↪ Fin m) (B : Set (Fin m)),
    Set.range embed ⊆ N.E ∧
    (∀ X : Set (Fin n), M.Indep X ↔ N.Indep (embed '' X)) ∧
    N.IsBase B ∧
    ∀ e ∈ N.E, ∃ S : Finset (Fin m),
      (↑S : Set (Fin m)) ⊆ B ∧ S.card ≤ 2 ∧ e ∈ N.closure S

theorem main : ∃ φ : MSO 0, ∀ (n : ℕ) (M : Matroid (Fin n)),
    M.E = Set.univ → (Satisfies M (fun i => Fin.elim0 i) φ ↔ IsFrame M) := by
  sorry

end OMA.S_arxiv_2005_04526
