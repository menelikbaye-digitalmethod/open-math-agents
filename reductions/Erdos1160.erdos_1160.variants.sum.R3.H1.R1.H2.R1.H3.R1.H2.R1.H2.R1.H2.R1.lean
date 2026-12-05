import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.Index

/-!
Decompose Pyber's solvable prescribed-Sylow enumeration `R3.H1.R1.H2.R1.H3.R1.H2.R1.H2`
(Pyber, *Ann. of Math.* 137 (1993), Section 2) into three steps:
* `H1` (Wolf–Pyber irreducible solvable linear tuple bound): for an elementary abelian
  `p`-group `V` of order `p^d` (`d ≥ 1`) and `m ≥ 1`, the number of `m`-tuples in `MulAut V`
  generating an irreducible solvable subgroup is at most `p^(C₁ * d * m + D₁ * d^2)`.
* `H2` (Central-flag / Gaschütz `p`-group automorphism tuple bound): assuming the irreducible
  linear tuple bound, for any finite `p`-group `K` of order `p^f` (`f ≤ e`) and subgroup
  `S ≤ MulAut K` of order dividing `p^e`, the number of `m`-tuples in `MulAut K` generating a
  solvable subgroup `L` in which `S` is a Sylow `p`-subgroup is at most
  `p^(C₂ * e * m + D₂ * e^2)`.
* `H3` (Self-centralizing nilpotent radical & Sylow-restriction cohomology assembly): assuming
  the `p`-group automorphism tuple bound, the number of isomorphism classes of `(μ(n) + 1)`-
  generated solvable groups of order `n` admitting a self-centralizing normal nilpotent
  subgroup is at most `n^(C * μ(n) + D) * ∏ p ∈ n.primeFactors, g (p ^ n.factorization p)`.
-/

open Finset Erdos1160 CategoryTheory

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-- Wolf–Pyber bound on `m`-tuples generating an irreducible solvable subgroup of `MulAut V`
for an elementary abelian `p`-group `V` of order `p^d`. -/
def H1 : Prop :=
  ∃ C₁ D₁ : ℕ, ∀ (p d m : ℕ), p.Prime → 1 ≤ d → 1 ≤ m →
    ∀ V : FiniteGrp.{0}, Nat.card V = p ^ d → IsMulCommutative V → (∀ x : V, x ^ p = 1) →
      Nat.card {u : Fin m → MulAut V //
        Group.IsSolvable (Subgroup.closure (Set.range u)) ∧
        ∀ W : Subgroup V, (∀ i, W.map (u i).toMonoidHom = W) → W = ⊥ ∨ W = ⊤} ≤
      p ^ (C₁ * d * m + D₁ * d ^ 2)

/-- Central-series filtration and Gaschütz derivation bound for `m`-tuples in `MulAut K`
generating a solvable subgroup with prescribed Sylow `p`-subgroup `S`. -/
def H2 : Prop :=
  (∃ C₁ D₁ : ℕ, ∀ (p d m : ℕ), p.Prime → 1 ≤ d → 1 ≤ m →
    ∀ V : FiniteGrp.{0}, Nat.card V = p ^ d → IsMulCommutative V → (∀ x : V, x ^ p = 1) →
      Nat.card {u : Fin m → MulAut V //
        Group.IsSolvable (Subgroup.closure (Set.range u)) ∧
        ∀ W : Subgroup V, (∀ i, W.map (u i).toMonoidHom = W) → W = ⊥ ∨ W = ⊤} ≤
      p ^ (C₁ * d * m + D₁ * d ^ 2)) →
  ∃ C₂ D₂ : ℕ, ∀ (p f e m : ℕ), p.Prime → f ≤ e → 1 ≤ m →
    ∀ (K : FiniteGrp.{0}) (S : Subgroup (MulAut K)),
      Nat.card K = p ^ f → Nat.card S ∣ p ^ e →
      Nat.card {u : Fin m → MulAut K //
        Group.IsSolvable (Subgroup.closure (Set.range u)) ∧
        S ≤ Subgroup.closure (Set.range u) ∧
        ¬ p ∣ (S.subgroupOf (Subgroup.closure (Set.range u))).index} ≤
      p ^ (C₂ * e * m + D₂ * e ^ 2)

/-- Assembly of `(μ(n) + 1)`-generated solvable groups of order `n` with a self-centralizing
normal nilpotent subgroup from the `p`-group automorphism tuple bound and Sylow cohomology
restriction. -/
def H3 : Prop :=
  (∃ C₂ D₂ : ℕ, ∀ (p f e m : ℕ), p.Prime → f ≤ e → 1 ≤ m →
    ∀ (K : FiniteGrp.{0}) (S : Subgroup (MulAut K)),
      Nat.card K = p ^ f → Nat.card S ∣ p ^ e →
      Nat.card {u : Fin m → MulAut K //
        Group.IsSolvable (Subgroup.closure (Set.range u)) ∧
        S ≤ Subgroup.closure (Set.range u) ∧
        ¬ p ∣ (S.subgroupOf (Subgroup.closure (Set.range u))).index} ≤
      p ^ (C₂ * e * m + D₂ * e ^ 2)) →
  ∃ C D : ℕ, ∀ n : ℕ, 0 < n →
    (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n ∧ Group.IsSolvable G ∧
        (∃ v : Fin (n.primeFactors.sup n.factorization + 1) → G,
          Subgroup.closure (Set.range v) = ⊤) ∧
        ∃ F : Subgroup G, F.Normal ∧ Group.IsNilpotent F ∧
          Subgroup.centralizer (F : Set G) ≤ F}).ncard ≤
    n ^ (C * (n.primeFactors.sup n.factorization) + D) *
      ∏ p ∈ n.primeFactors, g (p ^ n.factorization p)

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3
  exact h3 (h2 h1)

end OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
