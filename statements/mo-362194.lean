import Mathlib

/-!
# Enlarging a compact set in order to improve its shape

Source: https://mathoverflow.net/questions/362194 (erz, 2020-06-04; CC BY-SA).
Credit: @Toolbloxindex

The question asks whether every Peano continuum in a metrizable, connected, locally path
connected space with trivial homotopy in degrees $0$ through $n$ lies in a compact subset
with the same vanishing, and whether every Peano continuum in a contractible such space
lies in a compact contractible subset.
“If $K\subset X$ is a Peano continuum, can we find a compact $L\subset X$ such that $K\subset L$ and $\pi_k(L)$ is trivial, for $k=0,...,n$ (resp $L$ is contractible)?”

Conventions: The ambient space has an arbitrary Lean universe and carries its given topology.
Metrizability is `TopologicalSpace.MetrizableSpace`. Connectedness and local path connectedness
are `ConnectedSpace` and `LocallyPathConnectedSpace`. Subsets have their subtype topologies and
inclusions allow equality. In a metrizable space a Peano continuum is a nonempty compact
connected locally connected subset, using `IsCompact`, `IsConnected` and
`LocallyConnectedSpace`. The bound and degrees are natural numbers. Trivial degree zero
means `PathConnectedSpace`, and each positive degree through the bound uses `Subsingleton`
on `HomotopyGroup.Pi` at every basepoint. Contractibility is `ContractibleSpace`.
The two variants are conjoined, with a separate compact witness in each variant.

Not stated here: The prior Peano-continuum enlargement result, the proposed contraction-image
construction, the Whitehead manifold and QSF discussion, and the finite-subcomplex question.
-/

namespace OMA.S_mo_362194

universe u

/-- A nonempty compact connected locally connected subset of a metrizable ambient space. -/
def IsPeanoContinuum {X : Type u} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    (K : Set X) : Prop :=
  IsCompact K ∧ IsConnected K ∧ LocallyConnectedSpace K

/-- The space has one path component and trivial based homotopy groups through degree `n`. -/
def HasTrivialHomotopyThrough (Y : Type u) [TopologicalSpace Y] (n : ℕ) : Prop :=
  PathConnectedSpace Y ∧
    ∀ k : ℕ, (0 < k → (k ≤ n → ∀ y : Y, Subsingleton (HomotopyGroup.Pi k Y y)))

theorem main :
    ∀ (X : Type u) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
      [ConnectedSpace X] [LocallyPathConnectedSpace X],
      (∀ n : ℕ, (HasTrivialHomotopyThrough X n →
        ∀ K : Set X, (IsPeanoContinuum K →
          ∃ L : Set X, IsCompact L ∧ K ⊆ L ∧ HasTrivialHomotopyThrough L n))) ∧
      (ContractibleSpace X →
        ∀ K : Set X, (IsPeanoContinuum K →
          ∃ L : Set X, IsCompact L ∧ K ⊆ L ∧ ContractibleSpace L)) := by
  sorry

end OMA.S_mo_362194
