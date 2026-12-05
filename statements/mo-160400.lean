import Mathlib

/-!
# Balancing out edge multiplicites in a graph

Source: https://mathoverflow.net/questions/160400
Credit: @JeremyDevs

Question (MathOverflow 160400, 2014). Let `G` be a multigraph with maximum edge multiplicity `t`
and minimum edge multiplicity `1` (so that there is at least one ordinary edge). Is there some
simple graph `H` such that the `t`-fold multigraph `H^{(t)}` edge-decomposes into copies of `G`?

`main` states that the answer is no in general: not every such `G` admits such an `H`.

Conventions:
* A (loopless) multigraph `G` on the vertex set `Fin k` is given by its multiplicity function
  `m : Sym2 (Fin k) → ℕ` with `m s(i, i) = 0`; its maximum multiplicity is `t` (all `m e ≤ t`
  and some `m e = t`) and its minimum (nonzero) multiplicity is `1` (some `m e = 1`).
* `H` is a finite simple graph on `Fin N`. A copy of `G` in `H` is an injective map
  `φ : Fin k → Fin N` sending every edge of `G` to an edge of `H`. An edge-decomposition of
  `H^{(t)}` into the copies `φ_1, …, φ_C` means: for every edge `f` of `H`, the multiplicities
  of the `G`-edges sent to `f` (over all copies) add up to `t`, i.e. the `t` parallel copies of
  `f` are used exactly once.
* At least one copy is required (`0 < C`), which excludes the trivial decomposition of an
  edgeless `H` by zero copies.
-/

namespace OMA.S_mo_160400

/-- `H^{(t)}` edge-decomposes into (at least one) copies of the multigraph `m`. -/
def Decomposes {k N : ℕ} (m : Sym2 (Fin k) → ℕ) (t : ℕ) (H : SimpleGraph (Fin N)) : Prop :=
  ∃ (C : ℕ) (φ : Fin C → Fin k → Fin N), 0 < C ∧ (∀ c, Function.Injective (φ c)) ∧
    (∀ c e, m e ≠ 0 → Sym2.map (φ c) e ∈ H.edgeSet) ∧
    ∀ f ∈ H.edgeSet, ∑ c, ∑ e ∈ Finset.univ.filter (fun e => Sym2.map (φ c) e = f), m e = t

/-- Not every multigraph with maximum multiplicity `t` and minimum multiplicity `1` has a
simple graph `H` such that `H^{(t)}` edge-decomposes into copies of it. -/
theorem main : ¬ ∀ (k : ℕ) (m : Sym2 (Fin k) → ℕ) (t : ℕ),
    (∀ i, m s(i, i) = 0) → (∀ e, m e ≤ t) → (∃ e, m e = t) → (∃ e, m e = 1) →
    ∃ (N : ℕ) (H : SimpleGraph (Fin N)), Decomposes m t H := by
  sorry

end OMA.S_mo_160400
