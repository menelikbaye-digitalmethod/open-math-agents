import OMAReductions.R_LovaszConjecture_lovasz_conjecture_R1
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# The cubic and higher-degree cases of Lovász's conjecture

Credit: @max-x-x

Vertex transitivity makes every vertex degree equal. A longest path in a connected
finite graph of maximum degree two already visits every vertex. The two remaining
hypotheses ask for Hamiltonian paths in cubic graphs and in graphs of degree at
least four, with the same order restriction as the parent step.
-/

namespace OMA.R_LovaszConjecture_lovasz_conjecture_R1_H2_R1

open SimpleGraph

/-- The step restricted to cubic graphs. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∃ p q r m : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 0 < m ∧ Fintype.card V = p * q * r * m) →
    G.Connected → LovaszConjecture.IsVertexTransitive G → G.IsRegularOfDegree 3 →
    LovaszConjecture.HasHamiltonianPath G

/-- The step restricted to graphs in which every vertex has degree at least four. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∃ p q r m : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 0 < m ∧ Fintype.card V = p * q * r * m) →
    G.Connected → LovaszConjecture.IsVertexTransitive G → (∀ v, 4 ≤ G.degree v) →
    LovaszConjecture.HasHamiltonianPath G

theorem hasHamiltonianPath_of_degree_le_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hdeg : ∀ v, G.degree v ≤ 2) : ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian := by
  classical
  let _ : Nonempty V := hconn.nonempty
  obtain ⟨a, b, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  refine ⟨a, b, p, hp.isHamiltonian_of_mem ?_⟩
  intro w
  by_contra hw
  obtain ⟨walk⟩ := hconn.preconnected a w
  obtain ⟨⟨⟨u, v⟩, huv⟩, _, hu, hv⟩ :=
    walk.exists_boundary_dart {x | x ∈ p.support} p.start_mem_support hw
  change u ∈ p.support at hu
  change v ∉ p.support at hv
  have hua : u ≠ a := by
    rintro rfl
    have hlong := hmax v b (p.cons huv.symm) (hp.cons hv)
    simp only [Walk.length_cons] at hlong
    omega
  have hub : u ≠ b := by
    rintro rfl
    have hlong := hmax a v (p.concat huv) (hp.concat hv huv)
    simp only [Walk.length_concat] at hlong
    omega
  obtain ⟨i, hi, hbound⟩ := Walk.mem_support_iff_exists_getVert.mp hu
  have hi0 : 0 < i := by
    by_contra! h
    have heq : i = 0 := by omega
    exact hua (by simpa only [heq, Walk.getVert_zero] using hi.symm)
  have hiend : i < p.length := by
    by_contra! h
    have heq : i = p.length := by omega
    exact hub (by simpa only [heq, Walk.getVert_length] using hi.symm)
  let left := p.getVert (i - 1)
  let right := p.getVert (i + 1)
  have hl : G.Adj u left := by
    have e : i - 1 + 1 = i := by omega
    have adj := (p.adj_getVert_succ (i := i - 1) (by omega)).symm
    rw [e, hi] at adj
    exact adj
  have hr : G.Adj u right := by
    exact hi ▸ p.adj_getVert_succ hiend
  have hlr : left ≠ right := by
    intro h
    have heq := hp.getVert_injOn (by change i - 1 ≤ p.length; omega)
      (by change i + 1 ≤ p.length; omega) h
    omega
  have hlv : left ≠ v := fun h ↦ hv (h ▸ p.getVert_mem_support (i - 1))
  have hrv : right ≠ v := fun h ↦ hv (h ▸ p.getVert_mem_support (i + 1))
  have hsub : ({left, right, v} : Finset V) ⊆ G.neighborFinset u := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact (G.mem_neighborFinset u _).mpr hl
    · exact (G.mem_neighborFinset u _).mpr hr
    · exact (G.mem_neighborFinset u _).mpr huv
  have hcard := Finset.card_le_card hsub
  have hthree : ({left, right, v} : Finset V).card = 3 := by simp [hlr, hlv, hrv]
  rw [hthree, G.card_neighborFinset_eq_degree] at hcard
  exact Nat.not_succ_le_self 2 (hcard.trans (hdeg u))

theorem main : H1 → H2 → OMA.R_LovaszConjecture_lovasz_conjecture_R1.H2 := by
  intro cubic higher V _ _ G _ horder hconn htrans
  obtain ⟨v₀⟩ := hconn.nonempty
  have hdegree (v : V) : G.degree v = G.degree v₀ := by
    obtain ⟨e, he⟩ := htrans v v₀
    simpa only [card_neighborSet_eq_degree, he] using Fintype.card_congr (e.mapNeighborSet v)
  by_cases hlow : G.degree v₀ ≤ 2
  · exact hasHamiltonianPath_of_degree_le_two G hconn (fun v ↦ hdegree v ▸ hlow)
  by_cases hcubic : G.degree v₀ = 3
  · exact cubic G horder hconn htrans (fun v ↦ (hdegree v).trans hcubic)
  exact higher G horder hconn htrans (fun v ↦ by rw [hdegree v]; omega)

end OMA.R_LovaszConjecture_lovasz_conjecture_R1_H2_R1
