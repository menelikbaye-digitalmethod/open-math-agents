import OMAStatements.S_mo_261273

/-!
# Reduction R1 for `mo-261273`

The target says that there is no `u`-`v` Hamiltonian gadget: no finite simple connected graph with
`deg u = deg v = 3`, every other vertex of degree `4`, and exactly one Hamiltonian `u`-`v` path.

The problem text points at the standard way of turning such a gadget into a counterexample to
Sheehan's conjecture at `r = 4`: take two copies `G₁`, `G₂` of the gadget and add the edges
`u₁u₂` and `v₁v₂`. The result `F` is connected and `4`-regular, and the pair `{u₁u₂, v₁v₂}` is a
`2`-edge cut of `F`: a Hamiltonian cycle of `F` crosses a cut an even number of times, and it cannot
avoid the cut (it has to visit both copies), so it uses both cut edges. Cutting them out turns such a
cycle into a Hamiltonian `u₁`-`v₁` path in `G₁` and a Hamiltonian `u₂`-`v₂` path in `G₂`, and every
such pair of paths closes back into a Hamiltonian cycle. Hence `F` has exactly one Hamiltonian cycle
(up to reversal) precisely because the gadget has exactly one Hamiltonian `u`-`v` path.

So the reduction splits the target into

* `H1` -- the doubling construction: a gadget yields a connected `4`-regular graph with a unique
  Hamiltonian cycle (up to reversal). This is an unconditional construction, but it is not formal:
  it needs the `2`-edge-cut analysis of the Hamiltonian cycles of `F`.
* `H2` -- Sheehan's conjecture at `r = 4` in the form needed here: there is no connected `4`-regular
  graph with a unique Hamiltonian cycle. This is the open content, and it is *not* a restatement of
  the target: it is a statement about `4`-regular graphs, not about gadgets.

Together they give the target, because a gadget would produce the graph forbidden by `H2`.
-/

namespace OMA.R_mo_261273_R1

open SimpleGraph

/-- A gadget (the body of the target) yields a connected `4`-regular graph with a unique Hamiltonian
cycle, up to the choice of the starting point and of the direction of travel. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (u v : Fin n),
    G.Connected → u ≠ v → Nat.card (G.neighborSet u) = 3 → Nat.card (G.neighborSet v) = 3 →
      (∀ w, w ≠ u → w ≠ v → Nat.card (G.neighborSet w) = 4) →
      (∃! p : G.Walk u v, p.IsHamiltonian) →
      ∃ (m : ℕ) (F : SimpleGraph (Fin m)) (a : Fin m),
        F.Connected ∧ (∀ w : Fin m, Nat.card (F.neighborSet w) = 4) ∧
          ∃ p : F.Walk a a,
            p.IsHamiltonianCycle ∧ ∀ q : F.Walk a a, q.IsHamiltonianCycle → q = p ∨ q = p.reverse

/-- Sheehan's conjecture at `r = 4` in the form used by the doubling construction: no connected
`4`-regular graph has exactly one Hamiltonian cycle. -/
def H2 : Prop :=
  ¬ ∃ (m : ℕ) (F : SimpleGraph (Fin m)) (a : Fin m),
      F.Connected ∧ (∀ w : Fin m, Nat.card (F.neighborSet w) = 4) ∧
        ∃ p : F.Walk a a,
          p.IsHamiltonianCycle ∧ ∀ q : F.Walk a a, q.IsHamiltonianCycle → q = p ∨ q = p.reverse

theorem main : H1 → H2 → type_of% @OMA.S_mo_261273.main := by
  intro h1 h2
  rintro ⟨n, G, u, v, hconn, huv, hu, hv, hrest, hp⟩
  exact h2 (h1 n G u v hconn huv hu hv hrest hp)

end OMA.R_mo_261273_R1
