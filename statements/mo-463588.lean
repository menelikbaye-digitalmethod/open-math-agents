import Mathlib

/-!
# Cocompact lattices and finite-index commensurability with GL(n, Z)

Source: https://mathoverflow.net/questions/463588
Credit: @Andyi955

Reading a claim that the vanishing of l^2-Betti numbers passes from cocompact lattices of
`GL(n, ℝ)` (for `n ≥ 3`) to `GL(n, ℤ)` via an l^2-proportionality principle for finite-index
subgroups, the question asks whether either of the following two claims holds:
1. `GL(n, ℤ)` is a finite-index subgroup of a cocompact lattice of `GL(n, ℝ)`.
2. `GL(n, ℤ)` has a finite-index subgroup which is a cocompact lattice of `GL(n, ℝ)`.

Conventions:
* `GL(n, ℝ)` is `Matrix.GeneralLinearGroup (Fin n) ℝ` with its standard topological group
  structure (induced from `Matrix (Fin n) (Fin n) ℝ`).
* `glZ n` is the subgroup `GL(n, ℤ)` embedded in `GL(n, ℝ)` via the canonical ring
  homomorphism `ℤ →+* ℝ`.
* A subgroup `Γ ≤ GL(n, ℝ)` is a cocompact lattice (`IsCocompactLattice Γ`) if it is discrete
  (`DiscreteTopology Γ`) and the quotient `GL(n, ℝ) ⧸ Γ` is compact (`CompactSpace`).
* For subgroups `H ≤ K` of `GL(n, ℝ)`, finite index of `H` in `K` is expressed by
  `H.relIndex K ≠ 0` (equivalently `Finite (K ⧸ H.subgroupOf K)`).
* `main` states that at least one of the two claims holds for some `n ≥ 3`; a disproof
  therefore establishes that both claims fail for every `n ≥ 3`.
-/

namespace OMA.S_mo_463588

/-- The subgroup `GL(n, ℤ)` inside `GL(n, ℝ)`. -/
def glZ (n : ℕ) : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ)).range

/-- A subgroup `Γ` of `GL(n, ℝ)` is a cocompact lattice if it is discrete and `GL(n, ℝ) ⧸ Γ`
is compact. -/
def IsCocompactLattice {n : ℕ} (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ)) : Prop :=
  DiscreteTopology Γ ∧ CompactSpace (Matrix.GeneralLinearGroup (Fin n) ℝ ⧸ Γ)

/-- Claim (1): `GL(n, ℤ)` is a finite-index subgroup of a cocompact lattice of `GL(n, ℝ)`. -/
def IsFiniteIndexInCocompactLattice (n : ℕ) : Prop :=
  ∃ Γ : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ),
    IsCocompactLattice Γ ∧ glZ n ≤ Γ ∧ (glZ n).relIndex Γ ≠ 0

/-- Claim (2): `GL(n, ℤ)` has a finite-index subgroup that is a cocompact lattice of `GL(n, ℝ)`. -/
def HasFiniteIndexCocompactLattice (n : ℕ) : Prop :=
  ∃ H : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ),
    IsCocompactLattice H ∧ H ≤ glZ n ∧ H.relIndex (glZ n) ≠ 0

/-- Does either claim (1) or claim (2) hold for some `n ≥ 3`? -/
theorem main :
    ∃ n : ℕ, 3 ≤ n ∧
      (IsFiniteIndexInCocompactLattice n ∨ HasFiniteIndexCocompactLattice n) := by
  sorry

end OMA.S_mo_463588
