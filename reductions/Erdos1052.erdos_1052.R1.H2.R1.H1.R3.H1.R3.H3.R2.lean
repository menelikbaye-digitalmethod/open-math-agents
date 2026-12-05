import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H1.R3.H3.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H1.R3.H3
-- Credit: @tsik2011-dev

/-!
# Exact Simple-Repeated Abundancy Factorization, Quadratic Core Ceiling, and Seed Half-Order Bounds

For `OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R3.H3`, we prove unconditionally inside this
reduction:
1. `simple_complement_factorization_one`: every odd prime factor of `n` outside `S` has exact
   exponent `n.factorization p = 1`.
2. `abundancy_split_simple_repeated`: the odd unitary abundancy product factors into simple odd
   primes `(1 + p⁻¹)` times repeated odd primes `(1 + (z ^ v_z(n))⁻¹)`.
3. `repeated_square_ceiling`: the repeated-prime abundancy factor is bounded above by the
   quadratic reciprocal product `∏ z ∈ S, (1 + (z ^ 2)⁻¹)`.

We combine these proved decompositions with two self-contained structural lemmas:
- `H1`: `S ⊆ n.primeFactors.erase 2`, `∀ z ∈ S, 2 ≤ n.factorization z`, and strict sub-product
  bound `∏ z ∈ S, (1 + (z ^ n.factorization z)⁻¹) < 2`.
- `H2`: Fermat seed half-order divisibility `2 * d ∣ z - 1`, `2 * d + 1 ≤ z`, exact 2-adic
  matching `d.factorization 2 = a.factorization 2`, and 2-part ceiling `2 ^ (v_2(a) + 1) + 1 ≤ z`.
- `H3`: Uniform `padicValNat 2 n ≤ A₁` equipped with all of these invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R3_H3_R2

open scoped BigOperators

/-- Repeated odd prime support `S ⊆ n.primeFactors.erase 2`, exponent bound `2 ≤ v_z(n)`,
and strict rational sub-product bound `< 2`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) < 2 →
    S ⊆ n.primeFactors.erase 2 ∧
    (∀ z ∈ S, 2 ≤ n.factorization z) ∧
    ∏ z ∈ S, (1 + ((z : ℚ) ^ n.factorization z)⁻¹) < 2

/-- Fermat seed multiplicative half-order divisibility `2 * d ∣ z - 1`, linear lower bound
`2 * d + 1 ≤ z`, 2-adic valuation matching, and 2-part ceiling `2 ^ (v_2(a) + 1) + 1 ≤ z`. -/
def H2 : Prop :=
  ∀ a z : ℕ, 1 ≤ a → z.Prime → z ≠ 2 →
    let d := orderOf (2 : ZMod z) / 2
    0 < d → Even (orderOf (2 : ZMod z)) ∧ d ∣ a ∧ Odd (a / d) →
    2 * d ∣ z - 1 ∧ 2 * d + 1 ≤ z ∧
    d.factorization 2 = a.factorization 2 ∧
    2 ^ (a.factorization 2 + 1) + 1 ≤ z

/-- Uniform bound `padicValNat 2 n ≤ A₁` equipped with the simple-repeated abundancy split,
quadratic reciprocal ceiling, and Fermat seed 2-part invariants. -/
def H3 : Prop :=
  ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    1 ≤ padicValNat 2 n →
    S.Nonempty →
    S ⊆ n.primeFactors.erase 2 →
    (∀ z ∈ S, 2 ≤ n.factorization z) →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    (4 / 3 : ℚ) ≤
      (∏ p ∈ (n.primeFactors.erase 2) \ S, (1 + (p : ℚ)⁻¹)) *
        (∏ z ∈ S, (1 + ((z : ℚ) ^ n.factorization z)⁻¹)) →
    ∏ z ∈ S, (1 + ((z : ℚ) ^ n.factorization z)⁻¹) ≤
      ∏ z ∈ S, (1 + ((z : ℚ) ^ 2)⁻¹) →
    ∏ z ∈ S, (1 + ((z : ℚ) ^ n.factorization z)⁻¹) < 2 →
    (∃ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 ∧
      let d := orderOf (2 : ZMod z) / 2
      0 < d ∧ Even (orderOf (2 : ZMod z)) ∧ d ∣ padicValNat 2 n ∧
        Odd (padicValNat 2 n / d) ∧ 2 * d ∣ z - 1 ∧ 2 * d + 1 ≤ z ∧
        d.factorization 2 = (padicValNat 2 n).factorization 2 ∧
        2 ^ ((padicValNat 2 n).factorization 2 + 1) + 1 ≤ z) →
    padicValNat 2 n ≤ A₁

theorem simple_complement_factorization_one {n : ℕ} (hn0 : n ≠ 0) {S : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    {p : ℕ} (hp : p ∈ (n.primeFactors.erase 2) \ S) :
    n.factorization p = 1 := by
  obtain ⟨hpE, hpnotS⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp hpE
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpf
  have hpdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hpf
  have h1 : 1 ≤ n.factorization p := (hpp.dvd_iff_one_le_factorization hn0).mp hpdvd
  have hnot2 : ¬ 2 ≤ n.factorization p := by
    intro h2
    have hsq : p ^ 2 ∣ n := (Nat.pow_dvd_pow p h2).trans (Nat.ordProj_dvd n p)
    exact hpnotS ((hS p).mpr ⟨hpp, hp2, hsq⟩)
  exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge hnot2)) h1

theorem abundancy_split_simple_repeated {n : ℕ} (hn0 : n ≠ 0) {S : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hsub : S ⊆ n.primeFactors.erase 2) :
    (∏ p ∈ (n.primeFactors.erase 2) \ S, (1 + (p : ℚ)⁻¹)) *
      (∏ z ∈ S, (1 + ((z : ℚ) ^ n.factorization z)⁻¹)) =
    ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) := by
  have hsimp : (∏ p ∈ (n.primeFactors.erase 2) \ S, (1 + (p : ℚ)⁻¹)) =
      ∏ p ∈ (n.primeFactors.erase 2) \ S, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [simple_complement_factorization_one hn0 hS hp, pow_one]
  rw [hsimp]
  exact Finset.prod_sdiff hsub

theorem repeated_square_ceiling {n : ℕ} {S : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hge2 : ∀ z ∈ S, 2 ≤ n.factorization z) :
    ∏ z ∈ S, (1 + ((z : ℚ) ^ n.factorization z)⁻¹) ≤
      ∏ z ∈ S, (1 + ((z : ℚ) ^ 2)⁻¹) := by
  refine Finset.prod_le_prod (fun z _ => by positivity) (fun z hz => ?_)
  have hzpr : z.Prime := ((hS z).mp hz).1
  have hz1 : (1 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hzpr.one_lt.le
  have hz2_pos : (0 : ℚ) < (z : ℚ) ^ 2 := by
    have : (0 : ℚ) < (z : ℚ) := by exact_mod_cast hzpr.pos
    positivity
  have hpow_le : (z : ℚ) ^ 2 ≤ (z : ℚ) ^ n.factorization z :=
    pow_le_pow_right₀ hz1 (hge2 z hz)
  have hinv : ((z : ℚ) ^ n.factorization z)⁻¹ ≤ ((z : ℚ) ^ 2)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hz2_pos hpow_le
  linarith

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R3.H3 := by
  intro h1 h2 ⟨A₁, h3⟩
  refine ⟨A₁, fun n hn hnsq S hS hnot hseed ha1 h43 hlt2 hSne hsub2 => ?_⟩
  obtain ⟨hS_sub, hge2, hS_lt2⟩ := h1 n hn S hS hlt2
  have hsplit := abundancy_split_simple_repeated hn.2.ne' hS hS_sub
  have h43_split : (4 / 3 : ℚ) ≤
      (∏ p ∈ (n.primeFactors.erase 2) \ S, (1 + (p : ℚ)⁻¹)) *
        (∏ z ∈ S, (1 + ((z : ℚ) ^ n.factorization z)⁻¹)) := by
    rw [hsplit]
    exact h43
  have hsq_ceil := repeated_square_ceiling hS hge2
  obtain ⟨z, hzS, hzdvd, hd0, hord_ev, hda, hqodd⟩ := hseed
  obtain ⟨hzpr, hz2, _⟩ := (hS z).mp hzS
  obtain ⟨h2ddvd, h2dle, hv2eq, hzceil⟩ :=
    h2 (padicValNat 2 n) z ha1 hzpr hz2 hd0 ⟨hord_ev, hda, hqodd⟩
  exact h3 n hn hnsq S hS hnot ha1 hSne hS_sub hge2 hsub2 h43_split hsq_ceil hS_lt2
    ⟨z, hzS, hzdvd, hd0, hord_ev, hda, hqodd, h2ddvd, h2dle, hv2eq, hzceil⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R3_H3_R2
