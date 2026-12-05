import OMAReductions.R_Erdos672_erdos_672_R1

-- Reduction Erdos672.erdos_672.R1.H2.R1 of step Erdos672.erdos_672.R1.H2
-- Credit: @Alewawa

/-! # Reduction to ternary equations with bounded coefficients -/

namespace OMA.R_Erdos672_erdos_672_R1_H2_R1

/-- A system of ternary equations in powers with coefficients dividing a fixed primorial power. -/
def H1 : Prop :=
  ∃ (k p : ℕ) (a x : ℕ → ℕ),
    let t := fun i => a i * x i ^ p
    4 ≤ k ∧ p.Prime ∧
    (∀ i < k, 0 < t i) ∧
    (t 0).Coprime (t 1) ∧ t 0 < t 1 ∧
    (∀ i, i + 2 < k → t (i + 2) + t i = 2 * t (i + 1)) ∧
    (∀ i < k, a i ∣ primorial (k - 1) ^ (p - 1)) ∧
    ∀ r < k, r.Prime → p ∣ ∑ i ∈ Finset.range k, (a i).factorization r

/-- Reconstructing a power from the valuations of a nonzero natural number. -/
def H2 : Prop :=
  ∀ m p : ℕ, m ≠ 0 →
    (∀ r ∈ m.primeFactors, p ∣ m.factorization r) →
    ∃ b : ℕ, m = b ^ p

theorem main : H1 → H2 → OMA.R_Erdos672_erdos_672_R1.H2 := by
  intro hSystem hRoot
  obtain ⟨k, p, a, x, hk, hp, hPos, hCoprime, hIncreasing, hRec, hBound, hBalance⟩ :=
    hSystem
  let t := fun i => a i * x i ^ p
  let n := t 0
  let d := t 1 - t 0
  change ∀ i < k, 0 < t i at hPos
  change n.Coprime (t 1) at hCoprime
  change n < t 1 at hIncreasing
  change ∀ i, i + 2 < k → t (i + 2) + t i = 2 * t (i + 1) at hRec
  have hFirst : t 1 = n + d := by
    dsimp [d]
    omega
  have hAP (i : ℕ) : i < k → t i = n + i * d := by
    induction i using Nat.twoStepInduction with
    | zero => simp [n]
    | one =>
      intro _
      simpa using hFirst
    | more i hi hi' =>
      intro hlt
      have hStep := hRec i hlt
      rw [hi (by omega), hi' (by omega)] at hStep
      simp only [Nat.add_mul] at hStep ⊢
      omega
  have hCoeff (i : ℕ) (hi : i ∈ Finset.range k) : a i ≠ 0 := by
    intro hz
    have ht := hPos i (Finset.mem_range.mp hi)
    simp [t, hz] at ht
  let m := ∏ i ∈ Finset.range k, a i
  have hM : m ≠ 0 := Finset.prod_ne_zero_iff.mpr hCoeff
  obtain ⟨b, hb⟩ := hRoot m p hM (by
    intro r hr
    have hrPrime := Nat.prime_of_mem_primeFactors hr
    have hVal : m.factorization r = ∑ i ∈ Finset.range k, (a i).factorization r :=
      Nat.factorization_prod_apply hCoeff
    have hSum : (∑ i ∈ Finset.range k, (a i).factorization r) ≠ 0 := by
      rw [← hVal]
      exact Finsupp.mem_support_iff.mp hr
    obtain ⟨i, hi, hri⟩ := Finset.exists_ne_zero_of_sum_ne_zero hSum
    have hDiv := (Nat.dvd_of_factorization_pos hri).trans (hBound i (Finset.mem_range.mp hi))
    have hLe := hrPrime.dvd_primorial_iff.mp (hrPrime.dvd_of_dvd_pow hDiv)
    have hlt : r < k := by omega
    rw [hVal]
    exact hBalance r hlt hrPrime)
  have hn : 1 ≤ n := hPos 0 (by omega)
  have hd : 1 ≤ d := by
    dsimp [d]
    omega
  have hGcd : n.gcd d = 1 := by
    rw [hFirst, Nat.coprime_self_add_right] at hCoprime
    exact hCoprime
  refine ⟨k, p, n, d, b * ∏ i ∈ Finset.range k, x i, hk, hp, hn, hd, hGcd, ?_⟩
  calc
    (∏ i ∈ Finset.range k, (n + i * d)) = ∏ i ∈ Finset.range k, t i := by
      exact Finset.prod_congr rfl fun i hi => (hAP i (Finset.mem_range.mp hi)).symm
    _ = m * (∏ i ∈ Finset.range k, x i) ^ p := by
      simp only [t, m, Finset.prod_mul_distrib, Finset.prod_pow]
    _ = (b * ∏ i ∈ Finset.range k, x i) ^ p := by rw [hb, mul_pow]

end OMA.R_Erdos672_erdos_672_R1_H2_R1
