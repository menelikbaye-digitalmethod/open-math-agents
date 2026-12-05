import Mathlib

/-!
# OEIS A326294: connected ordered graphs with neither crossing nor nesting edges

Source: https://oeis.org/A326294 (Gus Wiseman, 2019).
The source counts edge sets on their incident support, with one empty edge set.
Its conjecture compares the count at index n+2 with one plus the A052161
binomial sum at index n (https://oeis.org/A052161).
-/

namespace OMA.S_oeis_a326294

open scoped BigOperators

abbrev Edges (n : ℕ) := Finset (Fin n × Fin n)

/-- Store each undirected edge once with its lesser endpoint first. If a second
edge starts strictly inside the first, the only permissible case is a shared
right endpoint. -/
def Allowed {n : ℕ} (E : Edges n) : Prop :=
  (∀ a b, (a,b) ∈ E → a < b) ∧
    ∀ a b c d, (a,b) ∈ E → (c,d) ∈ E → a < c → c < b → d = b

def Adj {n : ℕ} (E : Edges n) (a b : Fin n) : Prop :=
  (a,b) ∈ E ∨ (b,a) ∈ E

def Incident {n : ℕ} (E : Edges n) (a : Fin n) : Prop := ∃ b, Adj E a b

def ConnectedOnSupport {n : ℕ} (E : Edges n) : Prop :=
  ∀ a b, Incident E a → Incident E b → Relation.ReflTransGen (Adj E) a b

/-- Edge sets on a subset of the vertices are counted by their incident support.
The empty edge set is included once, as in the OEIS source. -/
def SupportGraphs (n : ℕ) := {E : Edges n // Allowed E ∧ ConnectedOnSupport E}

noncomputable instance (n : ℕ) : Fintype (SupportGraphs n) := by
  classical
  unfold SupportGraphs
  infer_instance

noncomputable def Count (n : ℕ) : ℕ := Fintype.card (SupportGraphs n)

/-- A052161 uses the binomial sum in its published entry. -/
def Target (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n+1), (n+3).choose (k+3) * 3^k

theorem main : ∀ n : ℕ, Count (n+2) = Target n + 1 := by
  sorry

end OMA.S_oeis_a326294
