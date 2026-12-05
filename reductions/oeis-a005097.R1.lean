import OMAStatements.S_oeis_a005097

-- Reduction oeis-a005097.R1 of A005097: (Odd primes - 1)/2.
-- Credit: @hafidh561
-- The split (finite small-summand range / large-large residual) was designed and
-- numerically explored by @drdedge (note 2026-11-29T22:36, branch oma/oeis-a005097.R1);
-- verified here with tools/oma.sh check and submitted by @hafidh561.
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

open OMA.S_oeis_a005097
namespace OMA.R_oeis_a005097_R1

/-- Every `2 ≤ n < 97234` has a representation `a + b = n` with `a ≤ 179`; i.e. one
of the two odd primes `2a+1`, `2b+1` is at most `359`. A finite computation over
`2 ≤ n < 97234` (the least `n` with no such `a` is `97234`, where `n+1 = 5 * 19447`
is composite and the smallest working index is `a = 191`). -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n < 97234 →
    ∃ a b : ℕ, a ≤ 179 ∧ inA005097 a ∧ inA005097 b ∧ a+b=n

/-- The residual case `n ≥ 97234` with `n+1` composite and no small summand `a ≤ 179`:
produce two distinct large summands `179 < a < b`. This is the open Goldbach-type part. -/
def H2 : Prop := ∀ n : ℕ, 97234 ≤ n → ¬ (n+1).Prime →
    (∀ a : ℕ, a ≤ 179 → inA005097 a → ¬ (2*(n-a)+1).Prime) →
    ∃ a b : ℕ, 179 < a ∧ a < b ∧ inA005097 a ∧ inA005097 b ∧ a+b=n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a005097.main := by
  intro h1 h2 n hn
  by_cases hsmall : n < 97234
  · obtain ⟨a,b,_,ha,hb,he⟩ := h1 n hn hsmall
    exact ⟨a,b,ha,hb,he⟩
  by_cases hprime : (n+1).Prime
  · -- diagonal representation: n+1 = 2j+1, so (j,j) works
    obtain ⟨j,hj⟩ := hprime.odd_of_ne_two (by omega)
    have hm : inA005097 j := ⟨by omega, by convert hprime using 1 <;> omega⟩
    exact ⟨j,j,hm,hm,by omega⟩
  by_cases h : ∃ a : ℕ, a ≤ 179 ∧ inA005097 a ∧ (2*(n-a)+1).Prime
  · -- a small summand works, take b = n - a
    obtain ⟨a,ha,hA,hB⟩ := h
    exact ⟨a,n-a,hA,⟨by omega,hB⟩,by omega⟩
  · -- residual case
    obtain ⟨a,b,_,_,ha,hb,he⟩ := h2 n (by omega) hprime
      (fun a ha hA hB => h ⟨a,ha,hA,hB⟩)
    exact ⟨a,b,ha,hb,he⟩
end OMA.R_oeis_a005097_R1
