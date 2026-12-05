import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R4

/-! A reduction of the exponent bound to the size of divisors supported on small primes. -/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R3

/-- For a fixed prime cutoff, the smooth part of the binary power sum grows
at most linearly in the exponent. Lifting the exponent bounds each odd
prime contribution by a fixed prime power times its contribution to a. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ C : ℕ, ∀ a d : ℕ, 0 < a → d ∣ 1 + 2 ^ a →
    (∀ p ∈ d.primeFactors, p ≤ B) → d ≤ C * a

/-- On the unitary perfect locus, primes below a single cutoff account for
at least half the logarithmic size of the binary power sum. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    1 ≤ a → 1 + 2 ^ a ∣ n →
    (∀ q ∈ (1 + 2 ^ a).primeFactors,
      q ∈ n.primeFactors ∧ q ≠ 2 ∧ 2 ^ (a.factorization 2 + 1) ∣ q - 1) →
    ∃ d : ℕ, d ∣ 1 + 2 ^ a ∧ (∀ p ∈ d.primeFactors, p ≤ B) ∧ 1 + 2 ^ a ≤ d ^ 2

lemma cube_le_two_pow {a : ℕ} (ha : 10 ≤ a) : a ^ 3 ≤ 2 ^ a := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ (2 : ℕ)]
    have h : k ^ 2 * 3 + k * 3 + 1 ≤ k ^ 3 := by
      nlinarith [Nat.mul_le_mul_right (k ^ 2) hk, Nat.mul_le_mul_right k hk]
    nlinarith

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R4.H2 := by
  intro h1 h2
  obtain ⟨B, hB⟩ := h2
  obtain ⟨C, hC⟩ := h1 B
  refine ⟨max 10 (C ^ 2), ?_⟩
  intro n hn a ha hd hq
  obtain ⟨d, hdvd, hsmooth, hmass⟩ := hB n hn ha hd hq
  change 1 + 2 ^ a ≤ d ^ 2 at hmass
  have hsmall := hC a d ha hdvd hsmooth
  by_contra! hlarge
  have ha10 : 10 ≤ a := le_trans (le_max_left _ _) hlarge.le
  have hc : C ^ 2 ≤ a := le_trans (le_max_right _ _) hlarge.le
  have hsq : d ^ 2 ≤ (C * a) ^ 2 := Nat.pow_le_pow_left hsmall 2
  rw [mul_pow] at hsq
  have hcube := cube_le_two_pow ha10
  nlinarith [Nat.mul_le_mul_right (a ^ 2) hc]

end OMA.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R3
