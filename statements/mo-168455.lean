import Mathlib

/-!
# Prime convergents with prime partial quotients

Source: https://mathoverflow.net/questions/168455
Question by Stanley Yao Xiao.
Credit: @IndigoDosSantos

The alphabet is a set of primes. The question imposes no finiteness condition on it.
-/

namespace OMA.S_mo_168455

/-- The continued fraction of a real in `[0, 1]` has head zero and has a partial
quotient from `A` at every position after the head. -/
def UsesPartialQuotients (A : Set ℕ) (x : ℝ) : Prop :=
  x ∈ Set.Icc (0 : ℝ) 1 ∧
    (GenContFract.of x).h = 0 ∧
      ∀ i : ℕ, ∃ a ∈ A, (GenContFract.of x).partDens.get? i = some (a : ℝ)

theorem main :
    ∃ A : Set ℕ, A ⊆ {p | Nat.Prime p} ∧
      Set.Infinite {pq : ℕ × ℕ | Nat.Prime pq.1 ∧ Nat.Prime pq.2 ∧ pq.1 < pq.2 ∧
        ∃ x : ℝ, UsesPartialQuotients A x ∧
          ∃ n : ℕ, (GenContFract.of x).convs n = (pq.1 : ℝ) / (pq.2 : ℝ)} := by
  sorry

end OMA.S_mo_168455
