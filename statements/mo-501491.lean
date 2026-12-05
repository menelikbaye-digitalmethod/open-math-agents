import Mathlib

/-!
# Intersections of Mathieu and linear subgroups in $\mathrm{J}_4$

Source: https://mathoverflow.net/questions/501491 (Daniel Sebald, 2025-10-11; CC BY-SA).
Credit: @Toolbloxindex

Is it possible to construct $2^4:\mathrm{A}_8$ and $2^6:(\mathrm{L}_3(2)\times\mathrm{S}_3)$ as intersections of some copies of $\mathrm{M}_{24}$ and $\mathrm{L}_5(2)$ inside $\mathrm{J}_4$?
Each type is to be realized by an intersection of one copy of each group inside the same
$\mathrm{J}_4$, with the pair of copies chosen separately for each type.

Conventions: The ambient group and each Mathieu subgroup are identified up to isomorphism
by finiteness, Mathlib's `IsSimpleGroup`, and their respective orders `Nat.card`.
The field of two elements is `ZMod 2`. The group $\mathrm{L}_5(2)$ is the group
of linear automorphisms of its five-dimensional vector space, since over this field
the determinant and scalar quotients are trivial. For $k=1,2$ the two target types
are the setwise stabilizers of the span of the first $k$ coordinate vectors, with coordinates
indexed by `Fin 5` from zero. The block upper triangular form gives normal elementary
abelian kernels of ranks $4$ and $6$, with the block diagonal actions. The complements
are $\mathrm{GL}_1(2)\times\mathrm{GL}_4(2)\cong\mathrm{A}_8$ and
$\mathrm{GL}_2(2)\times\mathrm{GL}_3(2)\cong\mathrm{S}_3\times\mathrm{L}_3(2)$.
Copies are `Subgroup`s, their intersection is their infimum, and isomorphism is
`Nonempty` of Mathlib's multiplicative equivalence type.

Not stated here: The classification of the common maximal-subgroup types, the background
assertions about embedding chains, and the observation about other sporadic groups.
-/

namespace OMA.S_mo_501491

open scoped Pointwise

/-- The linear automorphism group of the coordinate space of dimension `n` over `ZMod 2`. -/
abbrev BinaryLinearGroup (n : ℕ) :=
  (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)

/-- The vectors whose coordinates of index at least `k` vanish. -/
def coordinateVectors (n k : ℕ) : Finset (Fin n → ZMod 2) :=
  Finset.univ.filter fun v => ∀ i : Fin n, k ≤ i.val → v i = 0

/-- The subgroup of linear automorphisms that preserve the coordinate subspace setwise. -/
def coordinateStabilizer (n k : ℕ) : Subgroup (BinaryLinearGroup n) :=
  MulAction.stabilizer (BinaryLinearGroup n) (coordinateVectors n k)

/-- The finite simple Mathieu group of order 244823040, specified up to isomorphism. -/
def IsMathieu24 (M : Type*) [Group M] [Finite M] : Prop :=
  IsSimpleGroup M ∧ Nat.card M = 244823040

/-- The finite simple fourth Janko group, specified up to isomorphism by its order. -/
def IsJanko4 (J : Type*) [Group J] [Finite J] : Prop :=
  IsSimpleGroup J ∧ Nat.card J = 86775571046077562880

theorem main :
    ∃ (J : Type) (group : Group J) (finite : Finite J),
      letI := group
      letI := finite
      IsJanko4 J ∧
        (∃ (M L : Subgroup J),
          IsMathieu24 M ∧ Nonempty (L ≃* BinaryLinearGroup 5) ∧
            Nonempty (↥(M ⊓ L) ≃* ↥(coordinateStabilizer 5 1))) ∧
        (∃ (M L : Subgroup J),
          IsMathieu24 M ∧ Nonempty (L ≃* BinaryLinearGroup 5) ∧
            Nonempty (↥(M ⊓ L) ≃* ↥(coordinateStabilizer 5 2))) := by
  sorry

end OMA.S_mo_501491
