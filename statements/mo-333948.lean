import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# Normal five-edge-colorings and Hamiltonian paths

Source — https://mathoverflow.net/questions/333948

The question asks whether a bridgeless cubic graph with a Hamiltonian path
admits a proper five-edge-coloring in which the edges incident with either
endpoint of each edge use three or five distinct colors. Edges carry
separate indices so the formulation permits parallel edges.
-/

namespace OMA.S_mo_333948

open scoped Classical

structure LooplessGraph (n m : ℕ) where
  ends : Fin m → Sym2 (Fin n)
  noLoops : ∀ e, ¬ (ends e).IsDiag

def LooplessGraph.underlying {n m : ℕ} (G : LooplessGraph n m)
    (keep : Fin m → Prop) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v => ∃ e, keep e ∧ G.ends e = s(u, v)

noncomputable def LooplessGraph.incident {n m : ℕ} (G : LooplessGraph n m)
    (v : Fin n) : Finset (Fin m) :=
  Finset.univ.filter fun e => v ∈ G.ends e

def LooplessGraph.bridgeless {n m : ℕ} (G : LooplessGraph n m) : Prop :=
  ∀ (e : Fin m) (u v : Fin n), G.ends e = s(u, v) →
    (G.underlying (fun f => f ≠ e)).Reachable u v

def LooplessGraph.hasHamiltonianPath {n m : ℕ} (G : LooplessGraph n m) : Prop :=
  let underlying := G.underlying (fun _ => True)
  ∃ u v : Fin n, ∃ path : underlying.Walk u v, path.IsHamiltonian

def IsNormalColoring {n m : ℕ} (G : LooplessGraph n m) (color : Fin m → Fin 5) : Prop :=
  (∀ v : Fin n, Set.InjOn color (G.incident v : Set (Fin m))) ∧
  ∀ (e : Fin m) (u v : Fin n), G.ends e = s(u, v) →
    let colors := (G.incident u ∪ G.incident v).image color
    colors.card = 3 ∨ colors.card = 5

theorem main :
    ∀ (n m : ℕ) (G : LooplessGraph n m), (∀ v, (G.incident v).card = 3) →
      G.bridgeless → G.hasHamiltonianPath → ∃ color : Fin m → Fin 5, IsNormalColoring G color := by
  sorry

end OMA.S_mo_333948
