import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R2_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ t k h : ℕ, ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p % 3 = 1) →
    5 ∣ 1 + 2 * 2^t * (2^t - 1) →
    1 + 2 * 2^t * (2^t + 1) ∣ (19^k * 181^h) * ∏ p ∈ T, p →
    t % 4 = 1

def H2 : Prop :=
  ∀ k h : ℕ, 2 ≤ k → 2 ≤ h → ∃ B : ℕ, ∀ u d : ℕ, d ∣ 19^k * 181^h →
    ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p % 3 = 1 ∧ p ≠ 19 ∧ p ≠ 181) →
    (8 * (16^u)^2 + 4 * 16^u + 1) * (∏ p ∈ T, ordCompl[2] (p+1)) =
      d * ∏ p ∈ T, p →
    (∏ p ∈ T, (1 + 1 / (p : ℚ))) ≤ 5/4 → u ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R2.H2 := by
  intro sieve bound k h hk hh
  obtain ⟨B, hB⟩ := bound k h hk hh
  refine ⟨4*B+1, ?_⟩
  intro t d hm hd T hg he hgain
  change (1 + 2 * 2^t * (2^t+1)) * (∏ p ∈ T, ordCompl[2] (p+1)) =
    d * ∏ p ∈ T, p at he
  have hs : 1 + 2 * 2^t * (2^t+1) ∣ d * ∏ p ∈ T, p :=
    ⟨_, he.symm⟩
  have hr := sieve t k h T (fun p hp => ⟨(hg p hp).1, (hg p hp).2.1⟩) hm
    (hs.trans (mul_dvd_mul hd (dvd_refl _)))
  let u := t / 4
  have ht : t = 4*u+1 := by dsimp [u]; omega
  have hp : (2:ℕ)^t = 16^u * 2 := by rw [ht, pow_succ, pow_mul]; rfl
  rw [hp] at he
  have hu := hB u d hd T hg (by convert he using 1 <;> ring) hgain
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R2_H2_R1
