import OMAReductions.R_oeis_a114785_R1

-- Reduction oeis-a114785.R1.H2.R1 of step oeis-a114785.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a114785_R1_H2_R1

open OMA.S_oeis_a114785 (prefixed prime)

/-- Every finite prime sieve leaves a candidate among the first `B!` prefixes. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → prime 100 < p → ∀ B : ℕ,
    ∃ k : ℕ, 0 < k ∧ k ≤ B.factorial ∧ (prefixed k p).Coprime B.factorial

/-- If every candidate is composite, the least prime factors have a common bound. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → prime 100 < p →
    (∀ k : ℕ, 0 < k → (prefixed k p).minFac < prefixed k p) →
    ∃ B : ℕ, ∀ k : ℕ, 0 < k → (prefixed k p).minFac ≤ B

theorem main : H1 → H2 → OMA.R_oeis_a114785_R1.H2 := by
  intro hSieve hBound n hn
  have hp : (prime n).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)
  have hpLarge : prime 100 < prime n :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (show 99 < n - 1 by omega)
  have hCandidate (k : ℕ) : 2 ≤ prefixed k (prime n) := by
    unfold prefixed
    exact hp.two_le.trans (Nat.le_add_left _ _)
  change ∃ k : ℕ, 1 ≤ k ∧ (prefixed k (prime n)).Prime
  by_contra hNone
  have hComposite (k : ℕ) (hk : 0 < k) :
      (prefixed k (prime n)).minFac < prefixed k (prime n) :=
    (Nat.not_prime_iff_minFac_lt (hCandidate k)).mp (fun hPrime => hNone ⟨k, hk, hPrime⟩)
  obtain ⟨B, hB⟩ := hBound (prime n) hp hpLarge hComposite
  obtain ⟨k, hk, _, hCoprime⟩ := hSieve (prime n) hp hpLarge B
  have hEscape : B < (prefixed k (prime n)).minFac :=
    (Nat.coprime_factorial_iff (ne_of_gt (hCandidate k))).mp hCoprime
  exact (Nat.not_lt_of_ge (hB k hk)) hEscape

end OMA.R_oeis_a114785_R1_H2_R1
