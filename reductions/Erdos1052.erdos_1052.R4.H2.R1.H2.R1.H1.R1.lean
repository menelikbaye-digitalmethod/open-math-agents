import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1

/-!
-- Credit: @LiJiaHua1024

# Modulo-12 classification and 2-adic valuation split of `q ≡ 2 (mod 3)` odd-exponent primes

Reduction `Erdos1052.erdos_1052.R4.H2.R1.H2.R1.H1.R1` of
`Erdos1052.erdos_1052.R4.H2.R1.H2.R1.H1` (uniform upper bound on the number of
`q ≡ 2 (mod 3)` odd-exponent repeated prime factors `q ^ e ∥ n` with `3 ≤ e` and `Odd e`
in `9`-divisible unitary perfect numbers `n`).

Every prime `q` with `q ≠ 2` and `q % 3 = 2` is odd and therefore falls into exactly two
residue classes modulo `12`:
1. **`q % 12 = 5` (`5 ≤ q`, `q ≡ 1 (mod 4)`):**
   `1 + q ≡ 2 (mod 4)`, so `(1 + q).factorization 2 = 1`. Together with the odd-exponent
   2-adic preservation `(1 + q ^ e).factorization 2 = (1 + q).factorization 2`, each such
   prime contributes exact 2-adic valuation `(1 + q ^ e).factorization 2 = 1` to `v₂(σ*(n))`.
2. **`q % 12 = 11` (`11 ≤ q`, `q ≡ 3 (mod 4)`):**
   `4 ∣ 1 + q`, so `2 ≤ (1 + q).factorization 2`. Together with
   `(1 + q ^ e).factorization 2 = (1 + q).factorization 2`, each such prime contributes at
   least `2` to `v₂(σ*(n))`.

Both subsets `O₅` and `O₁₁` inherit the ternary-valuation cap `≤ n.factorization 3`,
cleanly splitting `R4.H2.R1.H2.R1.H1` into:
- `H1`: `q ≡ 5 (mod 12)` (`5 ≤ q`, `(1 + q ^ e).factorization 2 = 1`), and
- `H2`: `q ≡ 11 (mod 12)` (`11 ≤ q`, `2 ≤ (1 + q ^ e).factorization 2`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H1_R1

/-- Every odd prime `q ≡ 2 (mod 3)` satisfies either `q % 12 = 5` or `q % 12 = 11`. -/
lemma mod_twelve_cases_of_prime_ne_two_mod_three_two {q : ℕ} (hq : q.Prime)
    (hq2 : q ≠ 2) (hq3 : q % 3 = 2) :
    q % 12 = 5 ∨ q % 12 = 11 := by
  obtain ⟨k, hk⟩ := hq.odd_of_ne_two hq2
  omega

/-- If `q % 12 = 5`, then `1 + q ≡ 2 (mod 4)` has exact 2-adic valuation `1`. -/
lemma factorization_two_one_add_eq_one_of_mod_twelve_five {q : ℕ} (hq12 : q % 12 = 5) :
    (1 + q).factorization 2 = 1 := by
  have hne : 1 + q ≠ 0 := by omega
  have hge1 : 1 ≤ (1 + q).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp (by omega : 2 ^ 1 ∣ 1 + q)
  have hlt2 : ¬ 2 ≤ (1 + q).factorization 2 := by
    intro hle
    have h4 : 2 ^ 2 ∣ 1 + q := (Nat.prime_two.pow_dvd_iff_le_factorization hne).mpr hle
    omega
  omega

/-- If `q % 12 = 11`, then `4 ∣ 1 + q`, so its 2-adic valuation is at least `2`. -/
lemma two_le_factorization_two_one_add_of_mod_twelve_eleven {q : ℕ} (hq12 : q % 12 = 11) :
    2 ≤ (1 + q).factorization 2 := by
  have hne : 1 + q ≠ 0 := by omega
  exact (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp (by omega : 2 ^ 2 ∣ 1 + q)

/-- Uniform bound on `q ≡ 5 (mod 12)` odd-exponent repeated prime factors in unitary perfect
numbers divisible by `9` (`2 ≤ n.factorization 3`), each contributing exact 2-adic valuation
`(1 + q ^ e).factorization 2 = 1`. -/
def H1 : Prop :=
  ∃ D₅ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    2 ≤ n.factorization 3 →
    let O₅ := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 5 ≤ q ∧ 3 ≤ n.factorization q ∧ Odd (n.factorization q) ∧ q % 12 = 5 ∧
        (1 + q) ∣ 1 + q ^ n.factorization q ∧
        (1 + q ^ n.factorization q).factorization 2 = 1)
    O₅.card ≤ n.factorization 3 →
    O₅.card ≤ D₅

/-- Uniform bound on `q ≡ 11 (mod 12)` odd-exponent repeated prime factors in unitary perfect
numbers divisible by `9` (`2 ≤ n.factorization 3`), each contributing 2-adic valuation
`2 ≤ (1 + q ^ e).factorization 2`. -/
def H2 : Prop :=
  ∃ D₁₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    2 ≤ n.factorization 3 →
    let O₁₁ := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 11 ≤ q ∧ 3 ≤ n.factorization q ∧ Odd (n.factorization q) ∧ q % 12 = 11 ∧
        (1 + q) ∣ 1 + q ^ n.factorization q ∧
        (1 + q ^ n.factorization q).factorization 2 = (1 + q).factorization 2 ∧
        2 ≤ (1 + q ^ n.factorization q).factorization 2)
    O₁₁.card ≤ n.factorization 3 →
    O₁₁.card ≤ D₁₁

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1.H1 := by
  intro h1 h2
  obtain ⟨D₅, hD₅⟩ := h1
  obtain ⟨D₁₁, hD₁₁⟩ := h2
  refine ⟨D₅ + D₁₁, fun n hn hv3 hcap => ?_⟩
  let O₂ := n.primeFactors.filter
    (fun q => q ≠ 2 ∧ 3 ≤ n.factorization q ∧ Odd (n.factorization q) ∧ q % 3 = 2 ∧
      (1 + q) ∣ 1 + q ^ n.factorization q ∧
      (1 + q ^ n.factorization q).factorization 2 = (1 + q).factorization 2)
  let O₅ := n.primeFactors.filter
    (fun q => q ≠ 2 ∧ 5 ≤ q ∧ 3 ≤ n.factorization q ∧ Odd (n.factorization q) ∧ q % 12 = 5 ∧
      (1 + q) ∣ 1 + q ^ n.factorization q ∧
      (1 + q ^ n.factorization q).factorization 2 = 1)
  let O₁₁ := n.primeFactors.filter
    (fun q => q ≠ 2 ∧ 11 ≤ q ∧ 3 ≤ n.factorization q ∧ Odd (n.factorization q) ∧ q % 12 = 11 ∧
      (1 + q) ∣ 1 + q ^ n.factorization q ∧
      (1 + q ^ n.factorization q).factorization 2 = (1 + q).factorization 2 ∧
      2 ≤ (1 + q ^ n.factorization q).factorization 2)
  have hsub : O₂ ⊆ O₅ ∪ O₁₁ := by
    intro q hq
    obtain ⟨hq_pf, hq2, he3, hodd, hq3, hdvd, hv2⟩ := Finset.mem_filter.mp hq
    have hpr : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
    rw [Finset.mem_union]
    rcases mod_twelve_cases_of_prime_ne_two_mod_three_two hpr hq2 hq3 with h5 | h11
    · left
      have hq5 : 5 ≤ q := by omega
      have hv2_eq1 : (1 + q ^ n.factorization q).factorization 2 = 1 :=
        hv2.trans (factorization_two_one_add_eq_one_of_mod_twelve_five h5)
      exact Finset.mem_filter.mpr ⟨hq_pf, hq2, hq5, he3, hodd, h5, hdvd, hv2_eq1⟩
    · right
      have hq11 : 11 ≤ q := by omega
      have hv2_ge2 : 2 ≤ (1 + q ^ n.factorization q).factorization 2 := by
        rw [hv2]
        exact two_le_factorization_two_one_add_of_mod_twelve_eleven h11
      exact Finset.mem_filter.mpr ⟨hq_pf, hq2, hq11, he3, hodd, h11, hdvd, hv2, hv2_ge2⟩
  have hO₅_sub : O₅ ⊆ O₂ := by
    intro q hq
    obtain ⟨hq_pf, hq2, _, he3, hodd, h5, hdvd, hv2_1⟩ := Finset.mem_filter.mp hq
    have hq3 : q % 3 = 2 := by omega
    have hv2 : (1 + q ^ n.factorization q).factorization 2 = (1 + q).factorization 2 :=
      hv2_1.trans (factorization_two_one_add_eq_one_of_mod_twelve_five h5).symm
    exact Finset.mem_filter.mpr ⟨hq_pf, hq2, he3, hodd, hq3, hdvd, hv2⟩
  have hO₁₁_sub : O₁₁ ⊆ O₂ := by
    intro q hq
    obtain ⟨hq_pf, hq2, _, he3, hodd, h11, hdvd, hv2, _⟩ := Finset.mem_filter.mp hq
    have hq3 : q % 3 = 2 := by omega
    exact Finset.mem_filter.mpr ⟨hq_pf, hq2, he3, hodd, hq3, hdvd, hv2⟩
  have hO₅_cap : O₅.card ≤ n.factorization 3 := (Finset.card_le_card hO₅_sub).trans hcap
  have hO₁₁_cap : O₁₁.card ≤ n.factorization 3 := (Finset.card_le_card hO₁₁_sub).trans hcap
  have hb5 : O₅.card ≤ D₅ := hD₅ n hn hv3 hO₅_cap
  have hb11 : O₁₁.card ≤ D₁₁ := hD₁₁ n hn hv3 hO₁₁_cap
  calc
    O₂.card ≤ (O₅ ∪ O₁₁).card := Finset.card_le_card hsub
    _ ≤ O₅.card + O₁₁.card := Finset.card_union_le O₅ O₁₁
    _ ≤ D₅ + D₁₁ := Nat.add_le_add hb5 hb11

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H1_R1
