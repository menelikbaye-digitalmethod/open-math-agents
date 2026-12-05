import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R3

/-! Separate the size of prime divisors from their multiplicities in a passing index. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R3_H2_R2

/- Passing indices descend along odd divisors. The quotient at the smaller
index divides that at the larger, and expansion dominates the cofactor. -/
def H1 : Prop :=
  ∀ W : ℕ → ℕ → ℕ,
    (∀ r, W r 1 = 0) →
    (∀ r a b, 0 < a → 0 < b → W r (a*b) = W r a + W r b) →
    (∀ r, W r 2 = if r = 2 then 1 else 0) →
    (∀ r p, Nat.Prime p → 3 ≤ p →
      W r p = (if p = r then 1 else 0) + W r (1+p)) →
    ∀ c k : ℕ,
    let P := fun d : ℕ =>
      let x := (2^((2^k)*d) + 1) / (2^(2^k : ℕ) + 1)
      2 ^ W 2 x ≤ 2 * 2 ^ W 2 c * x ∧
      ∀ r, Nat.Prime r → 3 ≤ r → W r x ≤ 1 + W r c
    ∀ a b : ℕ, Odd b → a ∣ b → P b → P a

/- Bound the prime indices for each fixed forest and dyadic index. -/
def H2 : Prop :=
  ∀ W : ℕ → ℕ → ℕ,
    (∀ r, W r 1 = 0) →
    (∀ r a b, 0 < a → 0 < b → W r (a*b) = W r a + W r b) →
    (∀ r, W r 2 = if r = 2 then 1 else 0) →
    (∀ r p, Nat.Prime p → 3 ≤ p →
      W r p = (if p = r then 1 else 0) + W r (1+p)) →
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ k : ℕ,
    let P := fun d : ℕ =>
      let x := (2^((2^k)*d) + 1) / (2^(2^k : ℕ) + 1)
      2 ^ W 2 x ≤ 2 * 2 ^ W 2 c * x ∧
      ∀ r, Nat.Prime r → 3 ≤ r → W r x ≤ 1 + W r c
    ∃ B : ℕ, ∀ p : ℕ, p.Prime → Odd p → P p → p ≤ B

/- Bound the height on each individual odd prime tower. -/
def H3 : Prop :=
  ∀ W : ℕ → ℕ → ℕ,
    (∀ r, W r 1 = 0) →
    (∀ r a b, 0 < a → 0 < b → W r (a*b) = W r a + W r b) →
    (∀ r, W r 2 = if r = 2 then 1 else 0) →
    (∀ r p, Nat.Prime p → 3 ≤ p →
      W r p = (if p = r then 1 else 0) + W r (1+p)) →
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ k : ℕ,
    let P := fun d : ℕ =>
      let x := (2^((2^k)*d) + 1) / (2^(2^k : ℕ) + 1)
      2 ^ W 2 x ≤ 2 * 2 ^ W 2 c * x ∧
      ∀ r, Nat.Prime r → 3 ≤ r → W r x ≤ 1 + W r c
    ∀ p : ℕ, p.Prime → Odd p → ∃ E : ℕ, ∀ e : ℕ, P (p^e) → e ≤ E

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R3.H2 := by
  classical
  intro hdesc hbase htower W h1 hm h2 hp c hc hpow k
  obtain ⟨B, hB⟩ := hbase W h1 hm h2 hp c hc hpow k
  let S := Finset.Iic B
  have towers := htower W h1 hm h2 hp c hc hpow k
  let E (p : ℕ) := if h : p.Prime ∧ Odd p then (towers p h.1 h.2).choose else 0
  apply (Set.finite_Iic (∏ p ∈ S, p ^ E p)).subset
  rintro d ⟨hd, hpass⟩
  have descend := hdesc W h1 hm h2 hp c k
  have localBounds (p : ℕ) (h : p ∈ d.primeFactors) :
      p ∈ S ∧ d.factorization p ≤ E p := by
    obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp h
    have ho : Odd p := hd.of_dvd_nat hdvd
    refine ⟨Finset.mem_Iic.mpr (hB p hprime ho (descend p d hd hdvd hpass)), ?_⟩
    simp only [E, dif_pos (And.intro hprime ho)]
    exact (towers p hprime ho).choose_spec _ (descend _ d hd (Nat.ordProj_dvd _ _) hpass)
  change d ≤ _
  calc
    d = ∏ p ∈ d.primeFactors, p ^ d.factorization p :=
      (Nat.prod_factorization_pow_eq_self hd.pos.ne').symm.trans
        (Nat.prod_factorization_eq_prod_primeFactors _)
    _ ≤ ∏ p ∈ d.primeFactors, p ^ E p := Finset.prod_le_prod' fun p h =>
      Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors h).pos (localBounds p h).2
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le' (fun p h => (localBounds p h).1)
      (fun p h hn => by
        by_cases hpo : p.Prime ∧ Odd p
        · exact Nat.one_le_pow _ _ hpo.1.pos
        · simp [E, hpo])

end OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R3_H2_R2
