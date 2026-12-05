import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4_H1_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R3.H2.R4.H1.R2.H1: at most k primes p divide m with m < p ^ k.
-- For k = 0 no prime qualifies, as m < p ^ 0 = 1 is impossible. For k >= 1, if there were more than
-- k such primes, pick k of them: their product P divides m, so P <= m, while P ^ k is the product
-- of the p ^ k, each above m, so P ^ k > m ^ k and P > m.

namespace OMAStepE1052PrimeCount

open Finset

theorem count (m k : ℕ) (hm : 0 < m) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ p ∣ m ∧ m < p ^ k) : s.card ≤ k := by
  by_contra hlt
  push_neg at hlt
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨p, hp⟩ := card_pos.mp (by omega : 0 < s.card)
    have := (hs p hp).2.2
    rw [pow_zero] at this
    omega
  · obtain ⟨t, hts, htc⟩ := exists_subset_card_eq hlt.le
    have hdvd : (∏ p ∈ t, p) ∣ m :=
      Finset.prod_primes_dvd m (fun p hp => (hs p (hts hp)).1.prime)
        (fun p hp => (hs p (hts hp)).2.1)
    have hle : ∏ p ∈ t, p ≤ m := Nat.le_of_dvd hm hdvd
    have hne : t.Nonempty := card_pos.mp (by omega)
    have hlt2 : ∏ _p ∈ t, m < ∏ p ∈ t, p ^ k :=
      prod_lt_prod_of_nonempty (fun _ _ => hm) (fun p hp => (hs p (hts hp)).2.2) hne
    rw [prod_const, htc, prod_pow] at hlt2
    have := lt_of_pow_lt_pow_left₀ k (Nat.zero_le _) hlt2
    omega

end OMAStepE1052PrimeCount

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4_H1_R2.H1 := by
  intro m k hm s hs
  exact OMAStepE1052PrimeCount.count m k hm s hs
