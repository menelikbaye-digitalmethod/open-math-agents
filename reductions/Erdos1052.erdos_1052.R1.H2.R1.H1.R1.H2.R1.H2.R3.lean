import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R3

-- A seed prime dividing the exponent must be a repeated component (by lifting).
def H1 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ padicValNat 2 n → q ∣ 2 ^ padicValNat 2 n + 1 → q = 5

-- Horizontal obstruction: arbitrarily large non-seed primes in the exponent.
def H2 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    Even (padicValNat 2 n) → 128 ≤ padicValNat 2 n →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    ∀ q : ℕ, q.Prime → q ∣ padicValNat 2 n → ¬ q ∣ 2 ^ padicValNat 2 n + 1 → q ≤ B

-- Vertical obstruction: arbitrarily large powers of a single fixed prime.
def H3 : Prop := ∀ q : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    Even (padicValNat 2 n) → 128 ≤ padicValNat 2 n →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (padicValNat 2 n).factorization q ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.H2 := by
  classical
  intro hc hb hk
  obtain ⟨B, hB⟩ := hb
  change ∀ q : ℕ, ∃ K : ℕ, _ at hk
  choose K hK using hk
  let S := Finset.range (max B 5 + 1)
  refine ⟨∏ q ∈ S, (q + 1) ^ K q, ?_⟩
  intro n hn hS h5 he h128 hr
  let a := padicValNat 2 n
  have ha : a ≠ 0 := by dsimp [a]; omega
  have sub : a.primeFactors ⊆ S := by
    intro q hq
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hq
    apply Finset.mem_range.mpr
    by_cases hs : q ∣ 2 ^ padicValNat 2 n + 1
    · by_cases h2 : q = 2
      · omega
      · have := hc n hn hS q hp h2 hd hs
        omega
    · have := hB n hn hS h5 he h128 hr q hp hd hs
      omega
  calc
    a = ∏ q ∈ a.primeFactors, q ^ a.factorization q := (Nat.prod_factorization_pow_eq_self ha).symm
    _ ≤ ∏ q ∈ a.primeFactors, (q + 1) ^ K q := by
      apply Finset.prod_le_prod' 
      intro q hq
      exact (Nat.pow_le_pow_left (Nat.le_succ q) _).trans
        (Nat.pow_le_pow_right (by omega) (hK q n hn hS h5 he h128 hr))
    _ ≤ ∏ q ∈ S, (q + 1) ^ K q :=
      Finset.prod_le_prod_of_subset_of_one_le' sub (fun q _ _ => Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (Nat.succ_ne_zero q)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R3
