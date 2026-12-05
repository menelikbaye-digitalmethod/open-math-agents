import Mathlib

/-!
# Finding three perfect matchings with empty common intersection

Source: https://mathoverflow.net/questions/152033/complexity-of-finding-three-perfect-matchings-with-no-edge-in-common-in-a-bridge
Credit: @romechenko

The main question asks for a search algorithm, with a correct negative
answer on an instance without a solution. Subexponential time is measured
in the number of vertices. The input is a row-major adjacency matrix.
The output is a failure bit or a success bit followed by three matching
matrices. The three matchings may share edges in pairs.
-/

namespace OMA.S_mo_152033

abbrev GraphInput := Σ n : ℕ, SimpleGraph (Fin n)

noncomputable def encodeMatrix {n : ℕ} (adj : Fin n → Fin n → Prop) : List Bool := by
  classical
  exact (List.ofFn fun i => List.ofFn fun j => decide (adj i j)).flatten

noncomputable def encodeGraph (x : GraphInput) : List Bool :=
  encodeMatrix x.2.Adj

noncomputable def encodeMatchings {n : ℕ} {G : SimpleGraph (Fin n)}
    (M : Fin 3 → G.Subgraph) : List Bool :=
  (List.ofFn fun i => encodeMatrix (M i).Adj).flatten

def IsSolution {n : ℕ} {G : SimpleGraph (Fin n)} (M : Fin 3 → G.Subgraph) : Prop :=
  (∀ i, (M i).IsPerfectMatching) ∧ ∀ e, ∃ i, e ∉ (M i).edgeSet

theorem main :
    ∃ (solve : GraphInput → List Bool) (machine : Turing.TM2ComputableInTime encodeGraph id solve),
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
        (machine.time (n * n) : ℝ) ≤ C * Real.exp (ε * n)) ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        (∀ v, (G.neighborSet v).ncard = 3) →
        (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) →
        let answer := solve ⟨n, G⟩
        (answer = [false] ∧ ¬ ∃ M : Fin 3 → G.Subgraph, IsSolution M) ∨
          ∃ M : Fin 3 → G.Subgraph, IsSolution M ∧ answer = true :: encodeMatchings M := by
  sorry

end OMA.S_mo_152033
