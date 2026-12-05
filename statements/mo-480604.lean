import Mathlib

/-!
# Disjoint longest increasing and decreasing subsequences

Mikhail Tikhomirov asks about the proportion of permutations admitting disjoint
longest increasing and longest decreasing subsequences. We state the two
asymptotic questions with proposed affirmative answers: eventual strict growth
and convergence to one half. The source also asks for an efficient enumeration.

Source: https://mathoverflow.net/questions/480604
Credit: @ThomasMWWalker
-/

namespace OMA.S_mo_480604

/-- A subsequence is specified by its positions, read in increasing order.
Each chosen set has maximum size among all subsequences of its own kind. -/
def hasDisjointLongest {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ inc dec : Finset (Fin n),
    Disjoint inc dec ∧ StrictMonoOn σ (inc : Set (Fin n)) ∧
    StrictAntiOn σ (dec : Set (Fin n)) ∧
    (∀ s : Finset (Fin n), StrictMonoOn σ (s : Set (Fin n)) → s.card ≤ inc.card) ∧
    (∀ s : Finset (Fin n), StrictAntiOn σ (s : Set (Fin n)) → s.card ≤ dec.card)

/-- The proportion among all permutations. Using positions numbered from zero
preserves their order and the lengths and disjointness of subsequences. -/
noncomputable def proportion (n : ℕ) : ℝ := by
  classical
  exact ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => hasDisjointLongest σ).card : ℝ) /
    (n.factorial : ℝ)

theorem main :
    (∀ᶠ n in Filter.atTop, proportion n < proportion (n + 1)) ∧
      Filter.Tendsto proportion Filter.atTop (nhds (1 / 2 : ℝ)) := by
  sorry

end OMA.S_mo_480604
