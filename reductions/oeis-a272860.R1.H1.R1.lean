import OMAReductions.R_oeis_a272860_R1

namespace OMA.R_oeis_a272860_R1_H1_R1

open scoped Nat.Prime

/-- The surplus can fall by at most one at each integer. Every zero is coprime to the rank. -/
def H1 : Prop :=
  ∀ p a b : ℕ, p.Prime → a ≤ b → p + a ≤ π p * π a → π p * π b ≤ p + b →
    ∃ t : ℕ, a ≤ t ∧ t ≤ b ∧ p + t = π p * π t ∧ t.Coprime (π p)

/-- A bracketing interval on which a finite sieve removes every possible composite.
The sieve only tests the progression of multiples of π(p) and primes outside that rank. -/
def H2 : Prop :=
  ∀ bound : ℕ, ∃ p a b : ℕ, p.Prime ∧ p ≤ a ∧ a ≤ b ∧ bound < p + a ∧
    p + a ≤ π p * π a ∧ π p * π b ≤ p + b ∧
    ∀ j ℓ : ℕ, p + a ≤ π p * j → π p * j ≤ p + b → ℓ.Prime → ¬ ℓ ∣ π p →
      ℓ ^ 2 + p ≤ π p * j → ¬ ℓ ∣ (π p * j - p)

theorem main : H1 → H2 → OMA.R_oeis_a272860_R1.H1 := by
  intro cross windows bound
  obtain ⟨p, a, b, hp, hpa, hab, large, left, right, sieve⟩ := windows bound
  obtain ⟨t, ha, hb, hit, cop⟩ := cross p a b hp hab left right
  have ht : t.Prime := by
    by_contra composite
    have ht2 := hp.two_le.trans (hpa.trans ha)
    have factor := Nat.minFac_prime (show t ≠ 1 by omega)
    have divides := Nat.minFac_dvd t
    have offRank : ¬ t.minFac ∣ π p := fun h =>
      (Nat.Prime.not_coprime_iff_dvd.mpr ⟨_, factor, divides, h⟩) cop
    have square := Nat.minFac_sq_le_self (by omega : 0 < t) composite
    have bad := sieve (π t) t.minFac (by omega) (by omega) factor offRank (by omega)
    exact bad (by simpa [← hit] using divides)
  exact ⟨p+t, p, t, by omega, hp, ht, hpa.trans ha, rfl, hit.symm⟩

/-- Taking a singleton interval shows that the finite-sieve criterion is also necessary. -/
theorem windows_of_abundance (h : OMA.R_oeis_a272860_R1.H1) : H2 := by
  intro bound
  obtain ⟨n, p, q, hn, hp, hq, hpq, hsum, hprod⟩ := h bound
  refine ⟨p, q, q, hp, hpq, le_rfl, by omega, by omega, by omega, ?_⟩
  intro j ℓ low high hℓ _ small divisor
  have value : π p * j = p + q := by omega
  have dq : ℓ ∣ q := by simpa [value] using divisor
  rcases (Nat.dvd_prime hq).mp dq with one | eq
  · exact hℓ.ne_one one
  · subst ℓ
    have two := hq.two_le
    rw [value] at small
    nlinarith

end OMA.R_oeis_a272860_R1_H1_R1
