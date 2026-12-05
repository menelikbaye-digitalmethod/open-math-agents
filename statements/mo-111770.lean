import Mathlib

namespace OMA.S_mo_111770

/-- Non-singleton part sizes of partitions of n. The remaining vertices are singletons. -/
noncomputable def shapes (n : ℕ) : Finset (Multiset ℕ) :=
  (Finset.range (n + 1)).biUnion fun k =>
    (Nat.Partition.restricted k (2 ≤ ·)).image Nat.Partition.parts

/-- Appell polynomial in its signed cycle-index coefficient form. -/
noncomputable def appell (n : ℕ) (z : ℂ) : ℂ :=
  ∑ m ∈ shapes n,
    ((Nat.factorial n : ℂ) / ((Nat.factorial (n - m.sum) * m.prod *
      ∏ j ∈ m.toFinset, Nat.factorial (m.count j) : ℕ) : ℂ)) *
    ((((-1 : ℤˣ) ^ (m.sum + m.card) : ℤˣ) : ℤ) : ℂ) *
    (z + Real.eulerMascheroniConstant) ^ (n - m.sum) *
    (m.map fun j => riemannZeta (j : ℂ)).prod

theorem main : ∀ (n : ℕ) (z : ℂ), appell n z =
    ∑ σ : Equiv.Perm (Fin n),
      (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) *
      (z + Real.eulerMascheroniConstant) ^ (Fintype.card (Function.fixedPoints σ)) *
      (σ.cycleType.map fun j => riemannZeta (j : ℂ)).prod := by
  sorry

end OMA.S_mo_111770
