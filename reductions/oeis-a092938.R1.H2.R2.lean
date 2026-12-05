import OMAReductions.R_oeis_a092938_R1

-- Reduction oeis-a092938.R1.H2.R2 of step oeis-a092938.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a092938_R1_H2_R2

/-- First sieve stage: some reflected summand has no prime factor at most `√q`. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → q % 6 = 5 → ¬ (2 * q - 3).Prime →
    ∃ p < q, p.Prime ∧ q < (2 * q - p).minFac ^ 2

/-- A prime in the remaining sieve range cannot remove every surviving candidate. -/
def H2 : Prop :=
  ∀ q d : ℕ, q.Prime → q % 6 = 5 → ¬ (2 * q - 3).Prime →
    d.Prime → q < d ^ 2 → d ^ 2 < 2 * q →
    (∃ p < q, p.Prime ∧ (2 * q - p).minFac = d) →
    ∃ r < q, r.Prime ∧ d ≤ (2 * q - r).minFac ∧ r % d ≠ (2 * q) % d

theorem main : H1 → H2 → OMA.R_oeis_a092938_R1.H2 := by
  intro h1 h2 q hq hqmod
  by_cases hthree : (2 * q - 3).Prime
  · exact ⟨3, Nat.prime_three, by omega, hthree⟩
  obtain ⟨p, hpq, hp, hrough⟩ := h1 q hq hqmod hthree
  let candidates := (Finset.range q).filter Nat.Prime
  have hmem (r : ℕ) : r ∈ candidates ↔ r < q ∧ r.Prime := by
    simp [candidates]
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image candidates
    (fun r => (2 * q - r).minFac) ⟨p, (hmem p).2 ⟨hpq, hp⟩⟩
  obtain ⟨haq, hap⟩ := (hmem a).1 ha
  refine ⟨a, hap, haq, ?_⟩
  by_contra hcomposite
  let d := (2 * q - a).minFac
  have hdprime : d.Prime := Nat.minFac_prime (by omega)
  have hpd : (2 * q - p).minFac ≤ d := hmax p ((hmem p).2 ⟨hpq, hp⟩)
  have hdlo : q < d ^ 2 := hrough.trans_le (Nat.pow_le_pow_left hpd 2)
  have hdhi : d ^ 2 < 2 * q :=
    (Nat.minFac_sq_le_self (by omega) hcomposite).trans_lt (by
      have := hap.two_le
      omega)
  obtain ⟨r, hrq, hrp, hrd, hrmod⟩ :=
    h2 q d hq hqmod hthree hdprime hdlo hdhi ⟨a, haq, hap, rfl⟩
  have heq : (2 * q - r).minFac = d :=
    le_antisymm (hmax r ((hmem r).2 ⟨hrq, hrp⟩)) hrd
  have hdvd : d ∣ 2 * q - r := heq ▸ Nat.minFac_dvd _
  have hle : r ≤ 2 * q := by omega
  exact hrmod ((Nat.modEq_iff_dvd' hle).2 hdvd)

end OMA.R_oeis_a092938_R1_H2_R2
