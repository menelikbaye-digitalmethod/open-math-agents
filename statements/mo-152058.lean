import Mathlib

namespace OMA.S_mo_152058

/-- A potential undirected edge, written with its smaller endpoint first. -/
abbrev Edge (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}

def biclique {n : ℕ} (R : Finset (Edge n)) : Prop :=
  ∃ A B : Finset (Fin n), Disjoint A B ∧ ∀ e : Edge n, e ∈ R ↔
    (e.val.1 ∈ A ∧ e.val.2 ∈ B) ∨ (e.val.2 ∈ A ∧ e.val.1 ∈ B)

def hit {n : ℕ} (R G : Finset (Edge n)) : Prop :=
  ∃ e ∈ R, e ∈ G

def verifies {n : ℕ} (G : Finset (Edge n)) (Q : Finset (Finset (Edge n))) : Prop :=
  ∀ H : Finset (Edge n), (∀ R ∈ Q, hit R H ↔ hit R G) → H = G

/-- The query budget suffices exactly when it pays for every edge
and a biclique cover of all nonedges. -/
theorem main : ∀ (n : ℕ) (G : Finset (Edge n)) (k : ℕ),
    (∃ Q : Finset (Finset (Edge n)), Q.card ≤ k ∧
      (∀ R ∈ Q, biclique R) ∧ verifies G Q) ↔
    ∃ C : Finset (Finset (Edge n)), G.card + C.card ≤ k ∧
      (∀ R ∈ C, biclique R) ∧
      (∀ e : Edge n, e ∉ G ↔ ∃ R ∈ C, e ∈ R) := by
  sorry

end OMA.S_mo_152058
