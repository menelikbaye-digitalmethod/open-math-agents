import OMAStatements.S_oeis_a306761
import Mathlib

/-!
The decimal digit-sum congruence at the primes 2 and 3 forces every even candidate
to be divisible by 27. It remains to rule out odd minima, equivalently to find a
smaller candidate for each odd one. The second step applies to every even candidate.
-/
namespace OMA.R_oeis_a306761_R1
open OMA.S_oeis_a306761

def H1 : Prop := ∀ n k : ℕ, 1 < n → k ∈ S n → Odd k → ∃ t ∈ S n, t < k
def H2 : Prop := ∀ n k : ℕ, k ∈ S n → Even k → 27 ∣ k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a306761.main := by
  intro smaller congruence n k hn least
  rcases Nat.even_or_odd k with even|odd
  · have h₁ := congruence n k least.1 even
    have h₂ := even.two_dvd
    omega
  · obtain ⟨t,ht,lt⟩ := smaller n k hn least.1 odd
    exact (not_lt_of_ge (least.2 ht) lt).elim
end OMA.R_oeis_a306761_R1
