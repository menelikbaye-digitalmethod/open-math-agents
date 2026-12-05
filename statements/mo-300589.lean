import Mathlib

/-!
# Singular compactness for stationary reflection

Source: https://mathoverflow.net/questions/300589 (Otto, 2018-05-19; CC BY-SA).
Credit: @Toolbloxindex

The claim is that failure of bounded weak reflection at every specified finite aleph
stage implies failure at `ℵ_{ω+1}` with bound `ℵ_ω`. The catalogue asks
 Suppose $\neg WRP([\aleph_{n+1}]^\omega, <\aleph_{n})$ for all 
 $n\in \omega, n\geq 2$, can we conclude 
 $\neg WRP([\aleph_{\omega+1}]^\omega, <\aleph_\omega)$?

Conventions: The finite index is a natural number, cast to `Ordinal` for Mathlib's
`Cardinal.aleph`. The limit index is the ordinal `Ordinal.omega0` and its successor
is `Ordinal.omega0 + 1`. All cardinal and ordinal parameters share a universe.
A cardinal `λ` is represented by the Mathlib type of its initial ordinal `λ.ord`.
The required inclusion of `ω₁` means that the subset contains
every element whose ordinal rank is below `Ordinal.omega 1`. Subset inclusion is
non-strict. The members of `[W]^ω` are subsets of `W` of cardinality `Cardinal.aleph0`.
A club in `[W]^ω` is cofinal under inclusion and closed under unions of increasing
sequences indexed by `ℕ`. Stationarity means meeting every such club. Reflection of
`S` to `W` tests the trace `S ∩ [W]^ω` for stationarity in `[W]^ω`. The size of `W`
is the Mathlib cardinality of its subtype, with a strict upper bound. The ambient
cardinals in the implication are regular successors at least `ℵ₂`.

Not stated here: The introductory equivalence with the ordinary weak reflection
principle, the observation about each fixed finite bound at `ℵ_{ω+1}`, and the
negative answer for ordinary stationary reflection on ordinals of cofinality `ω`.
-/

namespace OMA.S_mo_300589

universe u

/-- The countably infinite subsets of `W`, represented as subsets of the ambient type. -/
def countablyInfiniteSubsets {α : Type u} (W : Set α) : Set (Set α) :=
  {a | a ⊆ W ∧ Cardinal.mk ↥a = Cardinal.aleph0}

/-- A club of countably infinite subsets of `W` is cofinal under inclusion and closed
under unions of increasing sequences. -/
def IsOmegaClub {α : Type u} (W : Set α) (C : Set (Set α)) : Prop :=
  (C ⊆ countablyInfiniteSubsets W) ∧
    (∀ a ∈ countablyInfiniteSubsets W, ∃ b ∈ C, a ⊆ b) ∧
    (∀ f : ℕ → Set α, (Monotone f → (∀ n, f n ∈ C) → (⋃ n, f n) ∈ C))

/-- A family is stationary in `[W]^ω` if it is contained there and meets every club there. -/
def IsOmegaStationary {α : Type u} (W : Set α) (S : Set (Set α)) : Prop :=
  (S ⊆ countablyInfiniteSubsets W) ∧
    (∀ C : Set (Set α), (IsOmegaClub W C → (S ∩ C).Nonempty))

/-- Bounded weak reflection for the countably infinite subsets of `λ`. -/
def weakReflection (ambient bound : Cardinal.{u}) : Prop :=
  ∀ S : Set (Set ambient.ord.ToType), (IsOmegaStationary Set.univ S →
    ∃ W : Set ambient.ord.ToType,
      (∀ x : ambient.ord.ToType, ((Ordinal.ToType.mk.symm x).val < Ordinal.omega 1 → x ∈ W)) ∧
      Cardinal.mk ↥W < bound ∧
      IsOmegaStationary W (S ∩ countablyInfiniteSubsets W))

theorem main :
    ((∀ n : ℕ, (2 ≤ n →
      ¬ weakReflection (Cardinal.aleph ((n + 1 : ℕ) : Ordinal.{u}))
        (Cardinal.aleph (n : Ordinal.{u})))) →
    ¬ weakReflection (Cardinal.aleph (Ordinal.omega0 + 1 : Ordinal.{u}))
      (Cardinal.aleph (Ordinal.omega0 : Ordinal.{u}))) := by
  sorry

end OMA.S_mo_300589
