import Mathlib

/-! # A265731: Powers C^z = A^x + B^y without multiplicity
Source: https://oeis.org/A265731 -/
namespace OMA.S_oeis_a265731

 def Qualifies (m : ℕ) : Prop :=
  ∃ a b c x y z : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
    1 < x ∧ 1 < y ∧ 1 < z ∧ c^z = m ∧ m = a^x + b^y

def Bounded (m : ℕ) : Prop :=
  ∃ a ∈ Finset.Icc 1 m, ∃ b ∈ Finset.Icc 1 m, ∃ c ∈ Finset.Icc 1 m,
  ∃ x ∈ Finset.Icc 2 m, ∃ y ∈ Finset.Icc 2 m, ∃ z ∈ Finset.Icc 2 m,
    c^z = m ∧ m = a^x + b^y

instance (m : ℕ) : Decidable (Bounded m) := by unfold Bounded; infer_instance

/-- Executable finite enumeration of all sequence terms up to a cutoff. -/
def termsThrough (N : ℕ) : List ℕ :=
  ((Finset.Icc 1 N).filter Bounded).sort (· ≤ ·)

/-- The algorithm lists exactly all qualifying powers, in increasing order without
multiplicity. A cutoff of `25*n^2` always suffices to obtain the first `n` terms. -/
theorem main :
    (∀ N, (termsThrough N).Pairwise (· ≤ ·) ∧ (termsThrough N).Nodup ∧
      ∀ m, m ∈ termsThrough N ↔ Qualifies m ∧ m ≤ N) ∧
    (∀ n : ℕ, 0 < n → n ≤ (termsThrough (25*n^2)).length) := by
  sorry

end OMA.S_oeis_a265731
