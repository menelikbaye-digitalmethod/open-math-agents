import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1

/-! Fix the largest bridge-free component after deleting the degree-two root.
The terminal path inventories of its blocks are read by a finite binary
carry automaton. A shortest rejected word yields a bounded counterexample
at the same component size. -/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R4
open SimpleGraph
open scoped Classical

/-- Compress a failing inventory while retaining a largest block. -/
def H1 : Prop :=
  let blockWidth {V : Type} [Fintype V] (G : SimpleGraph V) (r : V) : ℕ := by
    classical
    let J := G.induce {v : V | v ≠ r}
    let K := J.deleteEdges {e | J.IsBridge e}
    exact Finset.univ.sup (fun v : {w : V // w ≠ r} =>
      (Finset.univ.filter (fun w => K.Reachable v w)).card)


  let orderBound (d : ℕ) : ℕ :=
    let types := 2 ^ d
    let carries := 2 * (d + 1) ^ types * (d ^ 2 * types + 2)
    1 + d * types * 2 ^ (2 * 2 ^ carries)

  let rooted {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) : Prop :=
    G.Connected ∧ G.degree r = 2 ∧ (∀ v, v ≠ r → G.degree v = 3) ∧
    ∀ ⦃u v⦄, G.Adj u v → ¬ G.IsBridge s(u,v)

  let dyadic {V : Type} (G : SimpleGraph V) : Prop :=
    ∃ (k : ℕ) (v : V) (w : G.Walk v v), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k

  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V),
    rooted G r → ¬ dyadic G →
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj) (s : Fin n),
      rooted H s ∧ blockWidth H s = blockWidth G r ∧
      n ≤ orderBound (blockWidth H s) ∧ ¬ dyadic H

/-- Only finitely many rooted graphs must be excluded at each fixed width. -/
def H2 : Prop :=
  let blockWidth {V : Type} [Fintype V] (G : SimpleGraph V) (r : V) : ℕ := by
    classical
    let J := G.induce {v : V | v ≠ r}
    let K := J.deleteEdges {e | J.IsBridge e}
    exact Finset.univ.sup (fun v : {w : V // w ≠ r} =>
      (Finset.univ.filter (fun w => K.Reachable v w)).card)


  let orderBound (d : ℕ) : ℕ :=
    let types := 2 ^ d
    let carries := 2 * (d + 1) ^ types * (d ^ 2 * types + 2)
    1 + d * types * 2 ^ (2 * 2 ^ carries)

  let rooted {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) : Prop :=
    G.Connected ∧ G.degree r = 2 ∧ (∀ v, v ≠ r → G.degree v = 3) ∧
    ∀ ⦃u v⦄, G.Adj u v → ¬ G.IsBridge s(u,v)

  let dyadic {V : Type} (G : SimpleGraph V) : Prop :=
    ∃ (k : ℕ) (v : V) (w : G.Walk v v), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k

  ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (s : Fin n),
    rooted H s → n ≤ orderBound (blockWidth H s) → dyadic H

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R1.H2 := by
  intro compress finiteCase V G instV instAdj conn r dr deg br
  by_contra h
  obtain ⟨n, H, instH, s, hr, _, bound, bad⟩ :=
    compress V G r ⟨conn, dr, deg, br⟩ h
  exact bad (@finiteCase n H instH s hr bound)

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R4
