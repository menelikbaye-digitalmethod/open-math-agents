import Mathlib

/-!
# Crossing-free Hamiltonian cycles and paths in simple drawings

Source: https://arxiv.org/html/2303.15610, Conjectures 1 and 2.
Edge curves are simple arcs. A proper crossing has a local chart
identifying the two arcs with the horizontal and vertical diameters.
A Hamiltonian order is a permutation of the vertices.
-/

namespace OMA.S_arxiv_2303_15610

abbrev Plane := ℝ × ℝ

abbrev Edge (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}

abbrev Square := Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1

def ProperCrossing (A B : Set Plane) (p : Plane) : Prop :=
  ∃ (U : Set Plane) (hp : p ∈ U) (chart : U ≃ₜ Square),
    IsOpen U ∧
    (chart ⟨p, hp⟩ : Plane) = (0, 0) ∧
    ∀ x : U, ((x : Plane) ∈ A ↔ (chart x : Plane).2 = 0) ∧
      ((x : Plane) ∈ B ↔ (chart x : Plane).1 = 0)

structure Drawing (n : ℕ) where
  vertex : Fin n → Plane
  edge : Edge n → C(unitInterval, Plane)
  distinctVertices : Function.Injective vertex
  injectiveEdges : ∀ e, Function.Injective (edge e)
  endpoints : ∀ e, Sym2.map vertex e.val = s(edge e 0, edge e 1)
  avoidsVertices : ∀ e (t : unitInterval), (t : ℝ) ∈ Set.Ioo 0 1 →
    ∀ v, edge e t ≠ vertex v
  atMostOneMeeting : ∀ e f, e ≠ f →
    (Set.range (edge e) ∩ Set.range (edge f)).Subsingleton
  meetingsProper : ∀ e f, e ≠ f → ∀ p,
    p ∈ Set.range (edge e) ∩ Set.range (edge f) →
      (∃ v : Fin n, v ∈ e.val ∧ v ∈ f.val ∧ p = vertex v) ∨
        ProperCrossing (Set.range (edge e)) (Set.range (edge f)) p

def CrossingFree {n : ℕ} (D : Drawing n) (S : Set (Edge n)) : Prop :=
  ∀ e ∈ S, ∀ f ∈ S, e ≠ f → ∀ (t u : unitInterval),
    (t : ℝ) ∈ Set.Ioo 0 1 → (u : ℝ) ∈ Set.Ioo 0 1 → D.edge e t ≠ D.edge f u

def PathEdges {n : ℕ} (p : Equiv.Perm (Fin n)) : Set (Edge n) :=
  {e | ∃ (i : ℕ) (hi : i + 1 < n),
    e.val = s(p ⟨i, by omega⟩, p ⟨i + 1, hi⟩)}

def CycleEdges {n : ℕ} (p : Equiv.Perm (Fin n)) : Set (Edge n) :=
  {e | ∃ i : Fin n, e.val = s(p i, p ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)}

theorem main :
    (∀ n : ℕ, 3 ≤ n → ∀ D : Drawing n, ∃ p : Equiv.Perm (Fin n),
      CrossingFree D (CycleEdges p)) ∧
    (∀ (n : ℕ) (hn : 2 ≤ n) (D : Drawing n) (a b : Fin n), a ≠ b →
      ∃ p : Equiv.Perm (Fin n), p ⟨0, by omega⟩ = a ∧ p ⟨n - 1, by omega⟩ = b ∧
        CrossingFree D (PathEdges p)) := by
  sorry

end OMA.S_arxiv_2303_15610
