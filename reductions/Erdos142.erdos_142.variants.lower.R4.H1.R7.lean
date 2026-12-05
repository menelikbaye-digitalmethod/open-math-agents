import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4
import Mathlib

/-!
# It suffices to save a power of the logarithm along an unbounded set of lengths

A set without `k`-term progressions has no `(k + 1)`-term progressions either, so
`r_k(N) ≤ r_(k+1)(N)` for `k ≥ 2` (`H1`; it fails for `k = 1`, where `r_1(N) = N` and
`r_2(N) = 1`). Hence an upper bound for one length is an upper bound for every shorter length,
and `R4.H1` (a saving of `(log N) ^ (1 + ε)` for every `k ≥ 3`) follows from the same saving for
arbitrarily long progressions only (`H2`). In particular the lengths `k = 3, 4, 5, …` need not be
treated one by one: any infinite family of lengths, such as `k = 2 ^ m + 1`, is enough.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7

open Erdos142 Filter Real

/-- Forbidding longer progressions allows larger sets. -/
def H1 : Prop :=
  ∀ k N : ℕ, 2 ≤ k → r k N ≤ r (k + 1) N

/-- The power saving beyond one logarithm for arbitrarily long progressions. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N : ℕ in atTop,
    (r k N : ℝ) ≤ (N : ℝ) / log (N : ℝ) ^ (1 + ε)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4.H1 := by
  intro hMono hCofinal k hk
  obtain ⟨m, hkm, ε, hε, hbound⟩ := hCofinal k
  have hle : ∀ j : ℕ, k ≤ j → ∀ N : ℕ, r k N ≤ r j N := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun N => le_rfl
    | succ j hj ih => exact fun N => (ih N).trans (hMono j N (by omega))
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hbound] with N hN
  exact (Nat.cast_le.mpr (hle m hkm N)).trans hN

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7
