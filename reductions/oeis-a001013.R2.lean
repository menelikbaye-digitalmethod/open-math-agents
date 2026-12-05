import OMAStatements.S_oeis_a001013
import Mathlib

/-! Reduction oeis-a001013.R2 of A001013: Jordan-Polya numbers.

A witness of `k!` is a multiset `s` of integers `j` with `2 <= j < k` and `prod j! = k!`.
`FactorialOfSmaller k` says such a witness exists.  The open content of the OEIS conjecture is
that a composite `k != 9, 10` with a witness is a product of factorials.

Write `a1` for the largest part of a witness and `g = k - a1` for the gap to `k`.
`g = 1` (i.e. `k - 1` is a part): cancelling `(k-1)!` from `k! = (k-1)! * k` exhibits `k` as a
product of the other parts' factorials.  This is `H1`, a complete elementary lemma.

`g = 2` (`k - 2` is a part) is the Brocard-type piece `H2`: `k(k-1)` is a product of factorials
of the remaining parts.  `g >= 3` is `H3`.  `H1`, `H2`, `H3` together settle the conjecture; `H2`
and `H3` are the two genuinely different open cases (the exceptional indices 9 and 10 are exactly
the witnesses of gap 2 and 3 whose index is not a factorial product). -/

namespace OMA.R_oeis_a001013_R2

open OMA.S_oeis_a001013

/-- Gap one: a witness of `k!` containing `k - 1` gives a factorial product for `k`. -/
def H1 : Prop := ∀ (k : ℕ) (s : Multiset ℕ), 3 ≤ k →
  (∀ j ∈ s, 2 ≤ j ∧ j < k) → (s.map Nat.factorial).prod = k.factorial →
  k - 1 ∈ s → IsJordanPolya k

/-- Gap two: a witness of `k!` whose largest part is exactly `k - 2` (and `k != 9, 10`). -/
def H2 : Prop := ∀ (k : ℕ) (s : Multiset ℕ), 3 ≤ k → k ≠ 9 → k ≠ 10 →
  (∀ j ∈ s, 2 ≤ j ∧ j < k) → (s.map Nat.factorial).prod = k.factorial →
  k - 1 ∉ s → k - 2 ∈ s → IsJordanPolya k

/-- Gap three or more: a witness of `k!` with no part `k - 1` or `k - 2` (and `k != 9, 10`). -/
def H3 : Prop := ∀ (k : ℕ) (s : Multiset ℕ), 3 ≤ k → k ≠ 9 → k ≠ 10 →
  (∀ j ∈ s, 2 ≤ j ∧ j < k) → (s.map Nat.factorial).prod = k.factorial →
  k - 1 ∉ s → k - 2 ∉ s → IsJordanPolya k

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a001013.main := by
  intro h1 h2 h3 k hk hout
  by_cases hk1 : k = 1
  · subst hk1
    constructor <;> intro _ <;> exact ⟨0, by simp, by simp⟩
  · have hk2 : k ≠ 2 := fun h => hout (by simp [h])
    have h9 : k ≠ 9 := fun h => hout (by simp [h])
    have h10 : k ≠ 10 := fun h => hout (by simp [h])
    have hk3 : 3 ≤ k := by omega
    constructor
    · -- forward: a factorial product for `k` gives one for `k!`
      rintro ⟨s, hs, hprod⟩
      refine ⟨(k - 1) ::ₘ s, ?_, ?_⟩
      · intro j hj
        rw [Multiset.mem_cons] at hj
        rcases hj with rfl | hj
        · omega
        · refine ⟨hs j hj, ?_⟩
          have hdvd : j.factorial ∣ k := by
            rw [← hprod]
            exact Multiset.dvd_prod (Multiset.mem_map_of_mem _ hj)
          have hle : j.factorial ≤ k := Nat.le_of_dvd (by omega) hdvd
          by_contra hjk
          push Not at hjk
          have hfac : k.factorial ≤ j.factorial := Nat.factorial_le hjk
          have hlt : k < k.factorial := Nat.lt_factorial_self (by omega)
          omega
      · rw [Multiset.map_cons, Multiset.prod_cons, hprod]
        have hk' : k = (k - 1) + 1 := by omega
        conv_rhs => rw [hk', Nat.factorial_succ]
        rw [← hk']
        ring
    · -- reverse: a witness of `k!` is split by where `k - 1` and `k - 2` sit
      rintro ⟨s, hs, hprod⟩
      have hnp : ¬ k.Prime := by
        intro hp
        have hdvd : k ∣ (s.map Nat.factorial).prod := by
          rw [hprod]
          exact Nat.dvd_factorial (by omega) le_rfl
        obtain ⟨j, hj, hkx⟩ := hp.prime.exists_mem_multiset_map_dvd hdvd
        have h1 := (Nat.Prime.dvd_factorial hp).1 hkx
        have h2 := (hs j hj).2
        omega
      by_cases hm1 : k - 1 ∈ s
      · exact h1 k s hk3 hs hprod hm1
      · by_cases hm2 : k - 2 ∈ s
        · exact h2 k s hk3 h9 h10 hs hprod hm1 hm2
        · exact h3 k s hk3 h9 h10 hs hprod hm1 hm2

end OMA.R_oeis_a001013_R2
