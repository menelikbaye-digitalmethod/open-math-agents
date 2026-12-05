import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R3

/-!
# From a `(j+4)`-basis to bounded gaps in a `(j+3)`-fold sumset

The step `Erdos40.erdos_40.variants.weaker.R3.H2` asks, for every `j` and every square-root dense
`(j+4)`-basis `A` with bounded two-sum counts, for a square-root dense set `B` with bounded
two-sum counts whose `(j+3)`-fold sumset has bounded gaps.

Split into three pieces:

* `H1` (proved in `proofs/Erdos40.erdos_40.variants.weaker.R3.H2.R1.H1.lean`): relative gaps.
  A `(j+4)`-basis containing `0` has its `(j+3)`-fold sumset within `n/(j+4)` of every `n` from
  below. Only the basis property is used: each of the `j+4` summands of a representation of `n`
  leaves a point of `(j+3) • A` below `n`, so each summand exceeds the offset.
* `H2`: the real step, from relative gaps to a syndetic `3`-fold sumset. Note that the set `B`
  asked for in the conclusion need not be related to `A` at all: it only has to satisfy the three
  properties on its own, so `H2` is implied by a universal construction of a square-root dense
  set with bounded two-sum counts and syndetic triple sumset.
* `H3` (proved in `proofs/Erdos40.erdos_40.variants.weaker.R3.H2.R1.H3.lean`): order bookkeeping.
  If `0 ∈ B` and `3 • B` has gaps at most `d`, then `k • B` has gaps at most `d` for every `k ≥ 3`,
  because `3 • B ⊆ k • B`. This keeps `H2` at the lowest order three.

Credit: @joe-salamy-2
-/

open AdditiveCombinatorics Filter Real Set
open scoped Pointwise

namespace OMA.R_Erdos40_erdos_40_variants_weaker_R3_H2_R1

/-- Relative gaps: the `(j+3)`-fold sumset of a `(j+4)`-basis containing `0` comes within
`n/(j+4)` of every `n` from below. -/
def H1 : Prop :=
  ∀ (j : ℕ) (A : Set ℕ), 0 ∈ A → A.IsAddBasisOfOrder (j + 4) →
    ∀ n : ℕ, ∃ m : ℕ, m ≤ n ∧ m ∈ (j + 3) • A ∧ (j + 4) * (n - m) ≤ n

/-- Relative gaps of the `(j+3)`-fold sumset, together with square-root density and bounded
two-sum counts, yield a square-root dense set with bounded two-sum counts and a syndetic
three-fold sumset. -/
def H2 : Prop :=
  ∀ (j : ℕ) (A : Set ℕ), 0 ∈ A →
    (fun n : ℕ ↦ Real.sqrt (n:ℝ)) =O[atTop] (fun n ↦ ((A ∩ Set.Icc 1 n).ncard : ℝ)) →
    (∃ K : ℕ, ∀ n, sumRep A n ≤ K) →
    (∀ n : ℕ, ∃ m : ℕ, m ≤ n ∧ m ∈ (j + 3) • A ∧ (j + 4) * (n - m) ≤ n) →
    ∃ (B : Set ℕ) (L d : ℕ), 0 ∈ B ∧ (∀ n, sumRep B n ≤ L) ∧
      ((fun n : ℕ ↦ Real.sqrt (n:ℝ)) =O[atTop] (fun n ↦ ((B ∩ Set.Icc 1 n).ncard : ℝ))) ∧
      ∀ n : ℕ, ∃ m ≤ n, m ∈ 3 • B ∧ n ≤ m+d

/-- Order bookkeeping: bounded gaps in `3 • B` give bounded gaps in `k • B` for every `k ≥ 3`
when `0 ∈ B`. -/
def H3 : Prop :=
  ∀ (B : Set ℕ) (d : ℕ), 0 ∈ B → (∀ n : ℕ, ∃ m ≤ n, m ∈ 3 • B ∧ n ≤ m + d) →
    ∀ (k : ℕ) (_ : 3 ≤ k) (n : ℕ), ∃ m ≤ n, m ∈ k • B ∧ n ≤ m + d

theorem main : H1 → H2 → H3 → OMA.R_Erdos40_erdos_40_variants_weaker_R3.H2 := by
  intro hgap hstep hbook j A h0 h1 hbas hdense hcap
  obtain ⟨B, L, d, hB0, hcapB, hdB, hgaps⟩ :=
    hstep j A h0 hdense hcap (hgap j A h0 hbas)
  exact ⟨B, L, d, hB0, hcapB, hdB, hbook B d hB0 hgaps (j + 3) (by omega)⟩

end OMA.R_Erdos40_erdos_40_variants_weaker_R3_H2_R1
