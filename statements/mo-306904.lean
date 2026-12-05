import Mathlib

/-!
# Absolute power-sum coefficients of a monomial symmetric function

Source: https://mathoverflow.net/questions/306904
Credit: @Ajaypal260

Label the positive parts of the input partition. In the standard partition-lattice
inversion formula for the transition from monomial to power-sum symmetric functions,
a block of size `k` contributes the signed weight `(-1)^(k-1) * (k-1)!`.
Equivalently, sum over permutations of the labels, with one block per cycle, including
fixed points. The power-sum index is the multiset of the sums of the parts along the
cycles. Dividing by the product of factorials of the multiplicities in the input
partition removes the labeling of equal parts. For the partition-lattice formula, see
Merca, *Augmented monomials in terms of power sums*, Theorem 2,
https://pmc.ncbi.nlm.nih.gov/articles/PMC4656270/.
-/

namespace OMA.S_mo_306904

/-- The cycle set of a permutation, with one class for each fixed point. -/
abbrev Cycles {m : ℕ} (σ : Equiv.Perm (Fin m)) :=
  Quotient (Equiv.Perm.SameCycle.setoid σ)

/-- Add the input parts along each cycle to obtain the output power-sum index. -/
noncomputable def mergedParts {m : ℕ} (a : Fin m → ℕ)
    (σ : Equiv.Perm (Fin m)) : Multiset ℕ := by
  classical
  letI := Fintype.ofFinite (Cycles σ)
  exact (Finset.univ : Finset (Cycles σ)).val.map fun c =>
    ∑ i : Fin m, if Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i = c then a i else 0

/-- The labeling factor of a partition specified by its parts in any order. -/
def labelingFactor {m : ℕ} (a : Fin m → ℕ) : ℕ :=
  let p := (Finset.univ : Finset (Fin m)).val.map a
  ∏ j ∈ p.toFinset, (p.count j).factorial

/-- The monomial-to-power-sum coefficient, using the partition-lattice inversion formula. -/
noncomputable def coefficient {m : ℕ} (a : Fin m → ℕ) (b : Multiset ℕ) : ℝ := by
  classical
  exact (∑ σ : Equiv.Perm (Fin m),
    if mergedParts a σ = b then (-1 : ℝ) ^ (m - Nat.card (Cycles σ)) else 0) /
      labelingFactor a

/-- The absolute coefficient generating function depends only on the input length
and the multiplicities of its parts. -/
theorem main : ∀ (m : ℕ) (a : Fin m → ℕ), (∀ i, 0 < a i) → ∀ (z : ℝ), 0 < z →
    (∑ b : Nat.Partition (∑ i, a i), |coefficient a b.parts| * z ^ b.parts.card) =
      (∏ i : Fin m, (z + i.val)) / labelingFactor a := by
  sorry

end OMA.S_mo_306904
