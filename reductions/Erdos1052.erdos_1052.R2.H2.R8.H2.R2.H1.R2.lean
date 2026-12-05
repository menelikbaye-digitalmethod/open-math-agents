import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R2_H1_R2

/-- A positive endpoint records a balance on the distinct primes peeled. -/
def H1 : Prop :=
  let peel (s : ℕ × ℕ) : ℕ × ℕ :=
    let p := (s.1.primeFactors \ {2,3,139}).sup id
    if p = 0 then s else if p < s.2 ∧ p ∉ ({5,19,23,137,151,547,4831,9661} : Finset ℕ)
    then (s.1 / p * (p+1), p) else (0,0)
  ∀ n b k v : ℕ, 0 < v → ((peel^[k]) (n,b)).1 = v →
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p < b ∧
      p ∉ ({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ)) ∧
      n * (∏ p ∈ P, (p+1)) = v * ∏ p ∈ P, p

/-- Uniform support bound for the odd-exponent balance. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ (a : ℕ) (P : Finset ℕ), Odd a → a % 6 ≠ 3 →
    (∀ p ∈ P, p.Prime ∧ p ∉ ({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ)) →
    2^20 * (2^a+1) * (∏ p ∈ P, (p+1)) = 2^a * 1565001 * ∏ p ∈ P, p →
    P.card ≤ B

/-- Products of boundedly many factors (p+1)/p admit no strictly increasing
infinite sequence. Here the prescribed ratios increase with the exponent. -/
def H3 : Prop :=
  ∀ C D B : ℕ, 0 < C → 0 < D →
    {a : ℕ | ∃ P : Finset ℕ, (∀ p ∈ P, 0 < p) ∧ P.card ≤ B ∧
      C * (2^a+1) * (∏ p ∈ P, (p+1)) = 2^a * D * ∏ p ∈ P, p}.Finite

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R2.H1 := by
  intro record ⟨B, bound⟩ finite
  apply (finite (2^20) 1565001 B (by decide) (by decide)).subset
  rintro a ⟨odd, modSix, terminal⟩
  let n := 2^20 * ((2^a+1)/3)
  obtain ⟨P, primes, balance⟩ := record n (n+1) (a-20) (2^a*521667) (by positivity) terminal
  have three : 3 ∣ 2^a+1 := by simpa using odd.nat_add_dvd_pow_add_pow 2 1
  have cancel := Nat.div_mul_cancel three
  have eqn : 2^20 * (2^a+1) * (∏ p ∈ P, (p+1)) = 2^a * 1565001 * ∏ p ∈ P, p := by
    rw [← cancel]
    dsimp [n] at balance
    linarith only [balance]
  exact ⟨P, fun p hp => (primes p hp).1.pos,
    bound a P odd modSix (fun p hp => ⟨(primes p hp).1, (primes p hp).2.2⟩) eqn, eqn⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R2_H1_R2
