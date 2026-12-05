import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R3.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R3.H3
-- Credit: @tsik2011-dev

/-!
# Small-prime witness extraction and 2-adic / 3-adic structural bounds for R2.H2.R3.H3

Splits `OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R3.H3` by extracting unconditional
unitary-balance arithmetic invariants from `∏ (1 + p ^ v_p) = 2 * n` and the minimal
repeated odd prime witness `p₀ ∈ S`:
- `H1`: Small repeated prime witness `∃ w ∈ S, w ≤ M` from `S.Nonempty`, `S.card ≤ K`,
  and the Kobayashi-Wall complement condition.
- `H2`: Global 2-adic valuation balance `∑_{erase 2} v_2(1 + p^v_p) = a + 1`, parity-1 rule
  for even exponents or `p % 4 = 1`, `S ⊆ n.primeFactors.erase 2`, `n.factorization p = 1`
  outside `S`, and the 3-adic `mod 3` class budget `≤ v_3(n)`.
- `H3`: Uniform `padicValNat 2 n ≤ A` bound equipped with minimal prime `p₀ ≤ M`, split
  2-adic balance, parity-1 valuation law, and `mod 3` class budget.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R3_H3_R1

open scoped BigOperators

/-- From a small witness `w ∈ S`, extract the minimum repeated odd prime `p₀ ∈ S`
together with `p₀.Prime`, `3 ≤ p₀`, `p₀ ≤ M`, and minimality `∀ r ∈ S, p₀ ≤ r`. -/
theorem least_repeated_odd_prime_spec {n M : ℕ} {S : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hSne : S.Nonempty)
    (hw : ∃ w ∈ S, w ≤ M) :
    ∃ p₀ ∈ S, p₀.Prime ∧ 3 ≤ p₀ ∧ p₀ ≤ M ∧ ∀ r ∈ S, p₀ ≤ r := by
  obtain ⟨w, hwS, hwM⟩ := hw
  refine ⟨S.min' hSne, Finset.min'_mem S hSne, ?_, ?_, ?_, fun r hr => Finset.min'_le S r hr⟩
  · exact ((hS _).1 (Finset.min'_mem S hSne)).1
  · have hprop := (hS _).1 (Finset.min'_mem S hSne)
    have h2 : 2 ≤ S.min' hSne := hprop.1.two_le
    omega
  · exact (Finset.min'_le S w hwS).trans hwM

/-- Decompose the global 2-adic valuation balance into repeated odd primes `S` and simple
odd primes `(n.primeFactors.erase 2) \ S`. -/
theorem split_two_adic_balance {n : ℕ} {S : Finset ℕ}
    (hsum : ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      padicValNat 2 n + 1)
    (hsub : S ⊆ n.primeFactors.erase 2)
    (hsimp : ∀ p ∈ (n.primeFactors.erase 2) \ S, n.factorization p = 1) :
    ∑ p ∈ S, (1 + p ^ n.factorization p).factorization 2 +
      ∑ p ∈ (n.primeFactors.erase 2) \ S, (1 + p).factorization 2 =
      padicValNat 2 n + 1 := by
  have hpart := Finset.sum_sdiff hsub (f := fun p => (1 + p ^ n.factorization p).factorization 2)
  have hcongr :
      ∑ p ∈ (n.primeFactors.erase 2) \ S, (1 + p ^ n.factorization p).factorization 2 =
      ∑ p ∈ (n.primeFactors.erase 2) \ S, (1 + p).factorization 2 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [hsimp p hp, pow_one]
  rw [hcongr, hsum, add_comm] at hpart
  exact hpart

/-- Stage 1: any nonempty `S` with `S.card ≤ K` violating Kobayashi-Wall admissibility has `w ≤ M`. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ M : ℕ, ∀ S : Finset ℕ, S.Nonempty → S.card ≤ K →
    ¬ ((∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q) ∧
      ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ∃ w ∈ S, w ≤ M

/-- Stage 2: unconditional 2-adic balance, parity-1 valuation law, support split, and `mod 3` budget. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      padicValNat 2 n + 1) ∧
    (∀ p ∈ n.primeFactors.erase 2, (Even (n.factorization p) ∨ p % 4 = 1) →
      (1 + p ^ n.factorization p).factorization 2 = 1) ∧
    S ⊆ n.primeFactors.erase 2 ∧
    (∀ p ∈ (n.primeFactors.erase 2) \ S, n.factorization p = 1) ∧
    (n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤
      n.factorization 3

/-- Stage 3: target bound equipped with minimal repeated prime `p₀ ≤ M`, split 2-adic balance,
parity-1 valuation law, and `mod 3` class budget. -/
def H3 : Prop :=
  (∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e)) →
  (∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1) →
  ∀ K M z : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q) ∧
      ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ K → z ∈ S →
    (∃ p₀ ∈ S, p₀.Prime ∧ 3 ≤ p₀ ∧ p₀ ≤ M ∧ ∀ r ∈ S, p₀ ≤ r) →
    ∑ p ∈ S, (1 + p ^ n.factorization p).factorization 2 +
      ∑ p ∈ (n.primeFactors.erase 2) \ S, (1 + p).factorization 2 = padicValNat 2 n + 1 →
    (∀ p ∈ n.primeFactors.erase 2, (Even (n.factorization p) ∨ p % 4 = 1) →
      (1 + p ^ n.factorization p).factorization 2 = 1) →
    (n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤
      n.factorization 3 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R3.H3 := by
  intro h1 h2 h3 hcop hcard2 K z
  obtain ⟨M, hM⟩ := h1 K
  obtain ⟨A, hA⟩ := h3 hcop hcard2 K M z
  refine ⟨A, fun n hn hnsq S hS hnot hcard hz => ?_⟩
  have hSne : S.Nonempty := ⟨z, hz⟩
  have hmin := hM S hSne hcard hnot
  have hspec := least_repeated_odd_prime_spec hS hSne hmin
  obtain ⟨hsum, hval, hSsub, hsimp, hmod3⟩ := h2 n hn S hS
  have hsplit := split_two_adic_balance hsum hSsub hsimp
  exact hA n hn hnsq S hS hnot hcard hz hspec hsplit hval hmod3

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R3_H3_R1
