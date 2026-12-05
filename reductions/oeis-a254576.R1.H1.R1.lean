import OMAReductions.R_oeis_a254576_R1
import Mathlib

-- Reduction oeis-a254576.R1.H1.R1 of step oeis-a254576.R1.H1
-- Credit: @ds-oeis-2

/-!
# A254576, step H1: the equation `p - 1 = 3 phi(p - 2)`

Write `k = p - 2`, so the equation is `k + 1 = 3 phi(k)`.  If `k` is not squarefree, some prime
`q` satisfies `q^2 | k`.  Then `phi(q^2) | phi(k)` and `q | phi(q^2)`, so `q | phi(k)` and hence
`q | k + 1`, while `q | k`; this forces `q | 1`, a contradiction.

Thus only squarefree `k` remain.  They are split by `3 | k` (`H1`) and `3 ∤ k` (`H2`).
-/

namespace OMA.R_oeis_a254576_R1_H1_R1

/-- The squarefree case with `3 | p - 2`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → Squarefree (p - 2) → 3 ∣ p - 2 →
    p - 1 ≠ Nat.totient (p - 2) * 3

/-- The squarefree case with `3 ∤ p - 2`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → Squarefree (p - 2) → ¬ 3 ∣ p - 2 →
    p - 1 ≠ Nat.totient (p - 2) * 3

lemma prime_dvd_totient_of_sq_dvd {q k : ℕ} (hq : q.Prime) (h : q ^ 2 ∣ k) :
    q ∣ Nat.totient k := by
  have hdvd : Nat.totient (q ^ 2) ∣ Nat.totient k := Nat.totient_dvd_of_dvd h
  have hq_phi : q ∣ Nat.totient (q ^ 2) := by
    rw [Nat.totient_prime_pow hq (by norm_num : 0 < 2)]
    simpa using dvd_mul_right q (q - 1)
  exact dvd_trans hq_phi hdvd

theorem main : H1 → H2 → OMA.R_oeis_a254576_R1.H1 := by
  intro h1 h2 p hp
  by_cases hsq : Squarefree (p - 2)
  · by_cases h3 : 3 ∣ p - 2
    · exact h1 p hp hsq h3
    · exact h2 p hp hsq h3
  · have hex : ∃ q : ℕ, q.Prime ∧ q ^ 2 ∣ p - 2 := by
      by_contra h
      apply hsq
      rw [Nat.squarefree_iff_prime_squarefree]
      intro q hq hq2
      exact h ⟨q, hq, by simpa [pow_two] using hq2⟩
    obtain ⟨q, hq, hq2⟩ := hex
    have hqphi : q ∣ Nat.totient (p - 2) := prime_dvd_totient_of_sq_dvd hq hq2
    intro heq
    have hqk : q ∣ p - 2 := dvd_trans (by exact dvd_pow_self q (by norm_num : (2 : ℕ) ≠ 0)) hq2
    have hqk1 : q ∣ p - 1 := by
      rw [heq]
      exact dvd_mul_of_dvd_left hqphi 3
    have hp2 : 2 ≤ p := hp.two_le
    have hsub : p - 1 - (p - 2) = 1 := by omega
    have hone : q ∣ 1 := by
      simpa [hsub] using Nat.dvd_sub hqk1 hqk
    exact hq.not_dvd_one hone

end OMA.R_oeis_a254576_R1_H1_R1
