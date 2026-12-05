import OMAStatements.S_oeis_a399375

/-!
# Prime shifts and the remaining composite case of A399375

In the binary tree, a zero bit introduces a prime factor and a one bit
shifts all current factors to their successors. The least positive ancestor
is two exactly on primes. Square inputs cannot have the same least
ancestor as their tree values. Any remaining collision therefore concerns
an odd nonsquare composite with a prescribed number of factors.
-/

namespace OMA.R_oeis_a399375_R1

open OMA.S_oeis_a399375

/-- Prime classification, comparability under iteration, and restrictions on a collision. -/
def H1 : Prop := ∀ k : ℕ, 0 < k →
  (A348717 k = 2 ↔ k.Prime) ∧
  (A348717 (A163511 k) = 2 ↔ ∃ p : ℕ, mersenne p = k) ∧
  (A348717 (A163511 k) = A348717 k ↔
    (∃ i, A003961^[i] k = A163511 k) ∨ ∃ i, A003961^[i] (A163511 k) = k) ∧
  (A348717 (A163511 k) = A348717 k →
    ¬ IsSquare k ∧ k.primeFactorsList.length = k.bits.count false + 1)

/-- For the remaining composites, neither number is obtained by uniformly
shifting the prime factors of the other. Binary digits omit leading zeros. -/
def H2 : Prop := ∀ k : ℕ, Odd k → ¬ k.Prime → ¬ IsSquare k →
  k.primeFactorsList.length = k.bits.count false + 1 →
  (∀ i, A003961^[i] k ≠ A163511 k) ∧ (∀ i, A003961^[i] (A163511 k) ≠ k)

theorem criterion (h1 : H1) : (type_of% @OMA.S_oeis_a399375.main) ↔ H2 := by
  constructor
  · intro h k ho hnp _ _
    have hk : 0 < k := by obtain ⟨m, hm⟩ := ho; omega
    have hc := (h1 k hk).2.2.1
    have hne : A348717 (A163511 k) ≠ A348717 k := fun e => hnp ((h k ho).mp e).1
    exact ⟨fun i hi => hne (hc.mpr (.inl ⟨i, hi⟩)), fun i hi => hne (hc.mpr (.inr ⟨i, hi⟩))⟩
  · intro h2 k ho
    have hk : 0 < k := by obtain ⟨m, hm⟩ := ho; omega
    obtain ⟨hprime, htree, hcomp, hnecessary⟩ := h1 k hk
    constructor
    · intro he
      by_cases hp : k.Prime
      · exact ⟨hp, htree.mp (he.trans (hprime.mpr hp))⟩
      · obtain ⟨hs, hcount⟩ := hnecessary he
        obtain ⟨hforward, hback⟩ := h2 k ho hp hs hcount
        rcases hcomp.mp he with ⟨i, hi⟩ | ⟨i, hi⟩
        · exact False.elim (hforward i hi)
        · exact False.elim (hback i hi)
    · rintro ⟨hp, hmer⟩
      exact (htree.mpr hmer).trans (hprime.mpr hp).symm

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a399375.main :=
  fun h1 => (criterion h1).mpr

end OMA.R_oeis_a399375_R1
