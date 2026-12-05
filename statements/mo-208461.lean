import Mathlib

/-! # The Class of Strong Resolving Graphs of Hamiltonian Outerplanar Graphs
https://mathoverflow.net/questions/208461 -/
namespace OMA.S_mo_208461

/-- Edges of the cyclic order on `Fin n`. -/
def Boundary {n : ℕ} (u v : Fin n) : Prop :=
  u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
  (u.val = 0 ∧ v.val + 1 = n) ∨ (v.val = 0 ∧ u.val + 1 = n)

/-- A Hamiltonian outerplanar graph in the order of its outer cycle.
The second condition forbids chords with alternating endpoints. -/
def Noncrossing {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  (∀ ⦃u v⦄, Boundary u v → G.Adj u v) ∧
  ∀ ⦃a b c d : Fin n⦄, a < b → b < c → c < d → G.Adj a c → ¬ G.Adj b d

noncomputable def graphDistance {V : Type*} (G : SimpleGraph V) (u v : V) : ℕ :=
  sInf {k | ∃ p : G.Walk u v, p.length = k}

noncomputable def strongResolving {V : Type*} (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧
    (∀ w, G.Adj u w → graphDistance G w v ≤ graphDistance G u v) ∧
    (∀ w, G.Adj v w → graphDistance G w u ≤ graphDistance G v u)
  symm := ⟨by
    intro u v h
    exact ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨by intro u h; exact h.1 rfl⟩

/-- An upper class: apart from the triangle, the complement of every such strong
resolving graph is Hamiltonian, with the very same outer cycle witnessing it. -/
theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 3 ≤ n → Noncrossing G →
    (n = 3 ∧ strongResolving G = ⊤) ∨
    (4 ≤ n ∧ ∀ ⦃u v⦄, Boundary u v → (strongResolving G)ᶜ.Adj u v) := by
  sorry

end OMA.S_mo_208461
