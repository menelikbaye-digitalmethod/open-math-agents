import Mathlib

namespace OMA.S_mo_359597

def coins (k n : ℕ) : Finset ℕ :=
  (Finset.range n).filter (· ∈ Nat.smoothNumbers (k + 1))

noncomputable def minTerms (k n : ℕ) : ℕ → ℕ∞
  | 0 => 0
  | t + 1 => Finset.univ.inf fun j : Fin (t + 1) =>
      if t + 1 - j.val ∈ coins k n then minTerms k n j.val + 1 else ⊤
termination_by t => t

def represented (k n i t : ℕ) : Prop :=
  ∃ L : List ℕ, (∀ a ∈ L, a ∈ coins k n) ∧ L.length = i ∧ L.sum = t

noncomputable def sumsetBelow (k n i : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 n).filter (represented k n i)

theorem main : ∀ k n i : ℕ,
    (sumsetBelow k n i).card =
      ((Finset.Icc 1 n).filter fun t => minTerms k n t ≤ i ∧ i ≤ t).card := by
  sorry

end OMA.S_mo_359597
