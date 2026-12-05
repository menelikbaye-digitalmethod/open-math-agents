import Mathlib

/-!
# Sunflower conjecture for the sunflower numbers Sun(m,n) (OEIS A332077)

Source: https://oeis.org/A332077
Credit: @max-otc

Claim: Sun(m,n) ≤ (n * O(1))^m, i.e. there is an absolute constant C such that
Sun(m,n) ≤ (C*n)^m for all m, n ≥ 1.
Conventions: Sun(m,n) is the least N such that every family of N distinct finite sets of
size ≤ m (over ℕ) contains a sunflower with at least n members. A sunflower is a family
in which all pairwise intersections of distinct members equal one common core.
C is taken as a natural number, and the bound is stated for all m, n ≥ 1.
-/

namespace OMA.S_oeis_a332077

/-- Sunflower number: least `N` such that every family of at least `N` distinct sets, each of
cardinality at most `m`, contains a sunflower consisting of at least `n` sets. -/
noncomputable def Sun (m n : ℕ) : ℕ :=
  sInf {N : ℕ | ∀ F : Finset (Finset ℕ), (∀ A ∈ F, A.card ≤ m) → N ≤ F.card →
    ∃ S ⊆ F, n ≤ S.card ∧ ∃ core : Finset ℕ, ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = core}

theorem main : ∃ C : ℕ, ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Sun m n ≤ (C * n) ^ m := by
  sorry

end OMA.S_oeis_a332077
