import Mathlib

namespace OMA.S_mo_353308

def eligible {n : ℕ} (D : ℕ) (G : SimpleGraph (Fin n)) : Prop := by
  classical
  exact G.Connected ∧ G.maxDegree = D

abbrev Graphs (n D : ℕ) := {G : SimpleGraph (Fin n) // eligible D G}

def isoRel (n D : ℕ) : Setoid (Graphs n D) where
  r G H := Nonempty (G.val ≃g H.val)
  iseqv := ⟨fun _ => ⟨.refl⟩, fun ⟨f⟩ => ⟨f.symm⟩, fun ⟨f⟩ ⟨g⟩ => ⟨f.trans g⟩⟩

noncomputable def fixedCount {n : ℕ} (D : ℕ) (p : Equiv.Perm (Fin n)) : ℕ := by
  classical
  exact (Finset.univ.filter fun G : SimpleGraph (Fin n) =>
    eligible D G ∧ ∀ u v, G.Adj u v ↔ G.Adj (p u) (p v)).card

theorem main : ∀ n D : ℕ, Nat.card (Quotient (isoRel n D)) =
    (∑ p : Equiv.Perm (Fin n), fixedCount D p) / n.factorial := by
  sorry

end OMA.S_mo_353308
