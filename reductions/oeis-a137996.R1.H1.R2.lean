import OMAReductions.R_oeis_a137996_R1

-- Reduction oeis-a137996.R1.H1.R2 of step oeis-a137996.R1.H1
-- Credit: @Alewawa

namespace OMA.R_oeis_a137996_R1_H1_R2

private def triangular (k : ℕ) : ℕ := k * (k + 1) / 2

private def hasSmallResidual (n : ℕ) : Prop :=
  ∃ k p : ℕ, p + triangular k = n ∧ (p = 0 ∨ p.Prime ∧ p ^ 3 ≤ n)

private def sifted (n : ℕ) : Finset ℕ :=
  (Finset.range ((2 * n).sqrt + 1)).filter fun k =>
    2 ≤ n - triangular k ∧ n < (n - triangular k).minFac ^ 3

private def semiprimes (n : ℕ) : Finset ℕ :=
  (sifted n).filter fun k =>
    ((n - triangular k) / (n - triangular k).minFac).Prime

/-- The cube-root sieve leaves a candidate whenever there is no small residual. -/
def H1 : Prop :=
  ∀ n : ℕ, 216 < n → Even n → ¬ hasSmallResidual n → 0 < (sifted n).card

/-- At most four fifths of the surviving candidates are products of two primes. -/
def H2 : Prop :=
  ∀ n : ℕ, 216 < n → Even n → ¬ hasSmallResidual n →
    5 * (semiprimes n).card ≤ 4 * (sifted n).card

private theorem quotient_prime_of_composite {r n : ℕ}
    (hr : 2 ≤ r) (hrn : r ≤ n) (hcut : n < r.minFac ^ 3) (hnp : ¬ r.Prime) :
    (r / r.minFac).Prime := by
  let p := r.minFac
  let q := r / p
  change q.Prime
  have hpq : p * q = r := Nat.mul_div_cancel' (Nat.minFac_dvd r)
  have hp : 2 ≤ p := (Nat.minFac_prime (by omega : r ≠ 1)).two_le
  have hpqle : p ≤ q := Nat.minFac_le_div (by omega : 0 < r) hnp
  have hq : 2 ≤ q := hp.trans hpqle
  by_contra hnq
  have hdiv : q ∣ r := ⟨p, by simpa only [Nat.mul_comm] using hpq.symm⟩
  have hmin : p ≤ q.minFac := Nat.minFac_le_of_dvd
    (Nat.minFac_prime (by omega : q ≠ 1)).two_le
    ((Nat.minFac_dvd q).trans hdiv)
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < q) hnq
  have hcube : p ^ 3 ≤ r := calc
    p ^ 3 = p * (p * p) := by rw [pow_succ, pow_two, Nat.mul_assoc]
    _ ≤ p * (q.minFac * q.minFac) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hmin hmin)
    _ ≤ p * q := Nat.mul_le_mul_left _ (by simpa only [pow_two] using hsq)
    _ = r := hpq
  change n < p ^ 3 at hcut
  omega

theorem main : H1 → H2 → OMA.R_oeis_a137996_R1.H1 := by
  intro h₁ h₂ n hn he
  by_cases hs : hasSmallResidual n
  · obtain ⟨k, p, hsum, hp | ⟨hp, _⟩⟩ := hs
    · exact ⟨p, k, Or.inl hp, hsum⟩
    · exact ⟨p, k, Or.inr hp, hsum⟩
  have hpos := h₁ n hn he hs
  have hbound := h₂ n hn he hs
  have hlt : (semiprimes n).card < (sifted n).card := by omega
  obtain ⟨k, hk, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hmem := (Finset.mem_filter.mp hk).2
  change 2 ≤ n - triangular k ∧ n < (n - triangular k).minFac ^ 3 at hmem
  have hp : (n - triangular k).Prime := by
    by_contra hnp
    exact hnot (Finset.mem_filter.mpr
      ⟨hk, quotient_prime_of_composite hmem.1 (Nat.sub_le _ _) hmem.2 hnp⟩)
  refine ⟨n - triangular k, k, Or.inr hp, ?_⟩
  change n - triangular k + triangular k = n
  omega

end OMA.R_oeis_a137996_R1_H1_R2
