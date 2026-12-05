import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R2

/-! Factor the second shift into a bounded odd cofactor and a power of two. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R2_H2_R1

/-- Bound the simple prime factors of the second shift. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ d : ℕ, Odd d → ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      4 ∣ a → ∀ q ∈ S, q ∣ 2 ^ a + 1 →
      (∀ t ∈ (2 ^ a + 1).primeFactors, t ≤ q) →
      ∀ r ∈ S, ¬ r ∣ 2 ^ a + 1 → q + 1 = 2 * d * r →
        ∀ t ∈ S, t ∣ r + 1 → t ≤ B

/-- Bound the dyadic exponent when the odd part of the second shift is fixed. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ d : ℕ, Odd d → ∀ e : ℕ, Odd e → ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      4 ∣ a → ∀ q ∈ S, q ∣ 2 ^ a + 1 →
      (∀ t ∈ (2 ^ a + 1).primeFactors, t ≤ q) →
      ∀ r ∈ S, ¬ r ∣ 2 ^ a + 1 → q + 1 = 2 * d * r →
        ∀ k : ℕ, r + 1 = 2 ^ k * e → k ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R2.H2 := by
  classical
  intro factors exponents c hc powerful d hd
  obtain ⟨B, hB⟩ := factors c hc powerful d hd
  let D := c * B.factorial
  let K (e : ℕ) := if he : Odd e then (exponents c hc powerful d hd e he).choose else 0
  let L := (Finset.range (D+1)).sup K
  refine ⟨2^L * D, ?_⟩
  intro a S b u ha hcard hsub hpr E hfour q hq hseed hmax r hr hnot hlin
  obtain ⟨k, e, he, hshift⟩ := Nat.exists_eq_two_pow_mul_odd (n := r+1) (by omega)
  have hed : e ∣ r+1 := ⟨2^k, by rw [hshift, mul_comm]⟩
  have hprod : r+1 ∣ ∏ p ∈ S, (1+p) := by
    simpa only [Nat.add_comm r 1] using Finset.dvd_prod_of_mem (fun p : ℕ => 1+p) hr
  have hbudget := (hed.trans hprod).mul_left u
  rw [E] at hbudget
  have hodd : e ∣ c * ∏ p ∈ S, p := by
    apply (he.coprime_two_right.pow_right (a+1)).dvd_of_dvd_mul_left
    simpa only [b, pow_succ, mul_assoc, mul_left_comm, mul_comm] using hbudget
  obtain ⟨f, hf, T, hT, heq⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R2.split_divisor
    (fun p hp => (hpr p hp).1) hodd
  have hsmall : T ⊆ Finset.Ico 1 (B+1) := by
    intro t ht
    have hte : t ∣ e := heq ▸ (Finset.dvd_prod_of_mem (fun p : ℕ => p) ht).mul_left f
    have htB := hB a S ha hcard hsub hpr E hfour q hq hseed hmax r hr hnot hlin
      t (hT ht) (hte.trans hed)
    exact Finset.mem_Ico.mpr ⟨(hpr t (hT ht)).1.pos, Nat.lt_succ_of_le htB⟩
  have hfac : (∏ t ∈ T, t) ≤ B.factorial := by
    apply Nat.le_of_dvd (Nat.factorial_pos _)
    rw [← Finset.prod_Ico_id_eq_factorial]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsmall
  have heD : e ≤ D := heq ▸ Nat.mul_le_mul (Nat.le_of_dvd hc.pos hf) hfac
  have hk := (exponents c hc powerful d hd e he).choose_spec a S ha hcard hsub hpr E
    hfour q hq hseed hmax r hr hnot hlin k hshift
  have hkK : k ≤ K e := by simpa [K, he] using hk
  have hkL : k ≤ L := hkK.trans (Finset.le_sup (f := K) (Finset.mem_range.mpr (by omega)))
  calc
    r ≤ r+1 := Nat.le_succ _
    _ = 2^k * e := hshift
    _ ≤ 2^L * D := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hkL) heD

end OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R2_H2_R1
