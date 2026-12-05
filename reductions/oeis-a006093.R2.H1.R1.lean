import OMAReductions.R_oeis_a006093_R2

-- Reduction oeis-a006093.R2.H1.R1 of step oeis-a006093.R2.H1
-- Credit: @givanse

/-! # Step oeis-a006093.R2.H1.R1: split by a unique maximal prime valuation

Write `a k = p_k - 1` and let `U` be the union of the two disjoint index intervals.
H1 is the case where some prime `r` has a unique maximal valuation on `U`: one index `k`
has `v_r (a k)` strictly larger than `v_r (a l)` for every other `l ∈ U`. Then the term
`1/(a k)^m` has `r`-adic valuation `-m v_r (a k)`, every other term is strictly larger,
so the difference of the two sums cannot vanish.
H2 is the remaining case: for every prime `r` and every `k ∈ U` the value `v_r (a k)`
is attained or exceeded at another index of `U`, i.e. each `a k` divides the least
common multiple of the other bases.
-/

open OMA.S_oeis_a006093
open Finset

namespace OMA.R_oeis_a006093_R2_H1_R1

def H1 : Prop :=
  ∀ m i j s t : ℕ, 0 < m → 0 < i → i ≤ j → j < s → s ≤ t →
    let a (k : ℕ) := Nat.nth Nat.Prime (k - 1) - 1
    (∃ r k, r.Prime ∧ k ∈ Icc i j ∪ Icc s t ∧
      ∀ l ∈ Icc i j ∪ Icc s t, l ≠ k → padicValNat r (a l) < padicValNat r (a k)) →
    intervalSum (-1) m i j ≠ intervalSum (-1) m s t

def H2 : Prop :=
  ∀ m i j s t : ℕ, 0 < m → 0 < i → i ≤ j → j < s → s ≤ t →
    let a (k : ℕ) := Nat.nth Nat.Prime (k - 1) - 1
    (∀ k ∈ Icc i j ∪ Icc s t, ∀ r : ℕ, r.Prime →
      ∃ l ∈ Icc i j ∪ Icc s t, l ≠ k ∧ padicValNat r (a k) ≤ padicValNat r (a l)) →
    intervalSum (-1) m i j ≠ intervalSum (-1) m s t

theorem main : H1 → H2 → OMA.R_oeis_a006093_R2.H1 := by
  intro h1 h2 m i j s t hm hi hij hjs hst
  by_cases hex : ∃ r k, r.Prime ∧ k ∈ Icc i j ∪ Icc s t ∧
      ∀ l ∈ Icc i j ∪ Icc s t, l ≠ k →
        padicValNat r (Nat.nth Nat.Prime (l - 1) - 1) <
          padicValNat r (Nat.nth Nat.Prime (k - 1) - 1)
  · exact h1 m i j s t hm hi hij hjs hst hex
  · push Not at hex
    refine h2 m i j s t hm hi hij hjs hst ?_
    intro k hk r hr
    obtain ⟨l, hl, hlk, hv⟩ := hex r k hr hk
    exact ⟨l, hl, hlk, hv⟩

end OMA.R_oeis_a006093_R2_H1_R1
