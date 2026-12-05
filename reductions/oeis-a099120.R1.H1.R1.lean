import OMAReductions.R_oeis_a099120_R1

-- Reduction oeis-a099120.R1.H1.R1 of step oeis-a099120.R1.H1
-- Credit: @DataCraftsmanAU

/-!
Splits the even case of the Tutescu conjecture into the structure a solution must carry, and the
impossibility of that structure. It mirrors the reduction oeis-a099120.R1.H2.R1 of the odd case,
and the structure half is proved by the same mechanism.

Let k be even, let k and k + 1 be composite, and suppose m = S k = S (k + 1). Minimality of S gives
k | m! with k not dividing (m - 1)!, and the same for k + 1. Passing from (m - 1)! to m! multiplies
by m alone, so every divisibility a side gains at m sits in a prime dividing m. Hence some prime
p | k and some prime q | k + 1 divide m, each occurring in its own side to a power strictly above
its valuation in (m - 1)!. Neither can be m itself: then m is prime, both divide m, so p = q,
against k coprime to k + 1. So p and q are below m, each occurs squared, and pq | m. Finally
S k < k, because k is composite and k <> 4: k = 4 is ruled out here since 4 + 1 = 5 is prime, and
any other composite k divides (k - 1)!.
-/

namespace OMA.R_oeis_a099120_R1_H1_R1

open OMA.S_oeis_a099120

/-- Two squared prime factors, one on each side, whose product divides S k. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → Even k → ¬ k.Prime → ¬ (k + 1).Prime → kempner k = kempner (k + 1) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p * p ∣ k ∧ q * q ∣ k + 1 ∧ p * q ∣ kempner k ∧ kempner k < k

/-- No even k carrying that structure is a solution. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → Even k → ¬ k.Prime → ¬ (k + 1).Prime →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p * p ∣ k ∧ q * q ∣ k + 1 ∧ p * q ∣ kempner k ∧ kempner k < k) →
    kempner k ≠ kempner (k + 1)

theorem main : H1 → H2 → OMA.R_oeis_a099120_R1.H1 := by
  intro h1 h2 k hk he hkp hk1p heq
  exact h2 k hk he hkp hk1p (h1 k hk he hkp hk1p heq) heq

end OMA.R_oeis_a099120_R1_H1_R1