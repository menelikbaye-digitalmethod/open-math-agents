import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1

/-! Valuation split at `1 + q` for seed-root forks: eliminate `q = 3` and a factor `2`,
then reduce odd-odd children by whether `4` divides `1 + q`. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R5

/-- Odd-odd children when `1 + q` has exact `2`-adic valuation one. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      ∀ q ∈ S, 3 < q → q ∣ 2 ^ a + 1 →
      ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p ≠ r → p ≠ 2 → r ≠ 2 →
        p < q → r < q → ¬ 4 ∣ 1 + q → p * r ∣ 1 + q → min p r ≤ B

/-- Odd-odd children when `4` divides `1 + q`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      ∀ q ∈ S, 3 < q → q ∣ 2 ^ a + 1 →
      ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p ≠ r → p ≠ 2 → r ≠ 2 →
        p < q → r < q → 4 ∣ 1 + q → p * r ∣ 1 + q → min p r ≤ B

/-- Two distinct odd primes multiply above `4`. -/
lemma odd_odd_prime_dvd_four {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (_hne : p ≠ r)
    (hp2 : p ≠ 2) (hr2 : r ≠ 2) (hdvd : p * r ∣ 4) : False := by
  have hle : p * r ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  nlinarith

/-- `q = 3` admits no distinct prime pair dividing `1 + q`. -/
lemma fork_seed_three {q p r : ℕ} (hq : q = 3) (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r)
    (hdvd : p * r ∣ 1 + q) : False := by
  subst hq
  have hle : p * r ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  by_cases hp2 : p = 2
  · subst hp2
    by_cases hr2 : r = 2
    · exact hne hr2.symm
    · have := hr.two_le
      omega
  · by_cases hr2 : r = 2
    · subst hr2
      by_cases hp22 : p = 2
      · exact hne hp22
      · have := hp.two_le
        omega
    · exact odd_odd_prime_dvd_four hp hr hne hp2 hr2 hdvd

/-- Distinct fork factors lie strictly below the seed when `3 < q`. -/
lemma fork_lt_seed {q p r : ℕ} (hq : 3 < q) (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r)
    (hdvd : p * r ∣ 1 + q) : p < q ∧ r < q := by
  have hprod : p * r ≤ 1 + q := Nat.le_of_dvd (by omega) hdvd
  constructor
  · by_contra hpq
    have hpge : q ≤ p := not_lt.mp hpq
    by_cases hr2 : r = 2
    · subst hr2
      have hle : 2 * q ≤ 1 + q :=
        le_trans (Nat.mul_le_mul_left 2 hpge) (by simpa [mul_comm, two_mul] using hprod)
      omega
    have hr3 : 3 ≤ r := by have := hr.two_le; omega
    nlinarith [hprod, hq, hr3, hpge]
  · by_contra hrq
    have hrge : q ≤ r := not_lt.mp hrq
    by_cases hp2 : p = 2
    · subst hp2
      have hle : 2 * q ≤ 1 + q :=
        le_trans (Nat.mul_le_mul_left 2 hrge) (by simpa using hprod)
      omega
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    nlinarith [hprod, hq, hp3, hrge]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1.H1 := by
  intro h1 h2 c hc hpow
  obtain ⟨B₁, hB₁⟩ := h1 c hc hpow
  obtain ⟨B₂, hB₂⟩ := h2 c hc hpow
  refine ⟨max (max B₁ B₂) 2, ?_⟩
  intro a S b u ha hcard hsub hS heq q hqS hq_seed p r hp hr hpS hrS hpr hdvd
  have hqlo : 3 ≤ q := (Finset.mem_Icc.mp (hsub hqS)).1
  by_cases hq3 : q ≤ 3
  · have hEq : q = 3 := by omega
    exact False.elim (fork_seed_three hEq hp hr hpr hdvd)
  have hqgt : 3 < q := by omega
  have hlt := fork_lt_seed hqgt hp hr hpr hdvd
  by_cases hp2 : p = 2
  · exact le_trans (min_le_left p r) (by omega)
  by_cases hr2 : r = 2
  · exact le_trans (min_le_right p r) (by omega)
  by_cases h4 : 4 ∣ 1 + q
  · exact (hB₂ a S ha hcard hsub hS heq q hqS hqgt hq_seed p r hp hr hpS hrS hpr hp2 hr2 hlt.1 hlt.2 h4 hdvd).trans
      (by omega)
  · have hnot4 : ¬ 4 ∣ 1 + q := h4
    exact (hB₁ a S ha hcard hsub hS heq q hqS hqgt hq_seed p r hp hr hpS hrS hpr hp2 hr2 hlt.1 hlt.2 hnot4 hdvd).trans
      (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R5