import OMAReductions.R_oeis_a284760_R2

namespace OMA.R_oeis_a284760_R2_H2_R1

open Nat Finset

/-! The open core is the quartic power-sum nondivisibility; the parent's proved
`original_iff` transfers it to the Bernoulli numerator divisibility of the step. -/

/-- Open core: for odd n with no aligned proper divisor, the quartic power sum
is not divisible by `n^4`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n →
    (∀ d : ℕ, 1 < d → d ∣ n → d < n →
      ¬ ∀ p : ℕ, p.Prime → p ∣ d → n ≡ d [MOD (p^(2*d.factorization p)).totient]) →
    ¬ n^4 ∣ ∑ i ∈ Ico 1 n, i^(n-2)

/-- Upstream-proved equivalence between the quartic power-sum congruence and
the Bernoulli numerator square divisibility. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n →
    (n^4 ∣ ∑ i ∈ Ico 1 n, i^(n-2) ↔
      n^2 ∣ (bernoulli (n-3)).num.natAbs)

theorem main : H1 → H2 → OMA.R_oeis_a284760_R2.H2 := by
  intro hcore hbridge n hn hon hdiv hbern
  exact hcore n hn hon hdiv ((hbridge n hon).mpr hbern)

end OMA.R_oeis_a284760_R2_H2_R1
