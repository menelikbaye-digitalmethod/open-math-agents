import Mathlib

/-!
# Digraphs with no crossing and no nesting

Source: https://oeis.org/A326251 (Gus Wiseman, 2019).

The code in the source enumerates subsets of all ordered pairs, so loops and
both directions are available. The vertex order on `Fin n` corresponds to
that on `{1, …, n}`. The strict inequalities in a crossing or nesting force
both edges in such a pair to be increasing.
-/

namespace OMA.S_oeis_a326251

abbrev Arc (n : ℕ) := Fin n × Fin n
abbrev Digraph (n : ℕ) := Finset (Arc n)

def Crosses {n : ℕ} (e f : Arc n) : Prop :=
  (e.1 < f.1 ∧ f.1 < e.2 ∧ e.2 < f.2) ∨
  (f.1 < e.1 ∧ e.1 < f.2 ∧ f.2 < e.2)

def Nests {n : ℕ} (e f : Arc n) : Prop :=
  (e.1 < f.1 ∧ f.1 < f.2 ∧ f.2 < e.2) ∨
  (f.1 < e.1 ∧ e.1 < e.2 ∧ e.2 < f.2)

def Noncrossing {n : ℕ} (g : Digraph n) : Prop :=
  ∀ e ∈ g, ∀ f ∈ g, ¬ Crosses e f

def Nonnesting {n : ℕ} (g : Digraph n) : Prop :=
  ∀ e ∈ g, ∀ f ∈ g, ¬ Nests e f

noncomputable def noncrossingGraphs (n : ℕ) : Finset (Digraph n) := by
  classical exact Finset.univ.filter Noncrossing

noncomputable def noncrossingNonnestingGraphs (n : ℕ) : Finset (Digraph n) := by
  classical exact Finset.univ.filter (fun g => Noncrossing g ∧ Nonnesting g)

theorem main : ∀ n : ℕ, (noncrossingGraphs n).card = (noncrossingNonnestingGraphs n).card := by
  sorry

end OMA.S_oeis_a326251
