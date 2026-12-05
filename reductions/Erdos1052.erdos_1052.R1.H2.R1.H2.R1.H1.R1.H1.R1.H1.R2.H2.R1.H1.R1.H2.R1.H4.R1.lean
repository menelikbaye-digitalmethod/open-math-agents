import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1

/-!
Separate the power of 3 from the prime powers in the other residue class.
The quotient k is odd because the divisor 2^r removes the full 2-part of a.
This leaves only primes at least 5 in the other factor.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H4_R1

private theorem odd_quotient {a r d : ℕ} (ha : 0 < a)
    (hr : padicValNat 2 a = r) (hd : d ∣ a / 2 ^ r) :
    ¬ 2 ∣ (a / 2 ^ r) / d := by
  have hodd : ¬ 2 ∣ a / 2 ^ r := by
    rw [← hr, ← Nat.factorization_def a Nat.prime_two]
    exact Nat.not_dvd_ordCompl Nat.prime_two ha.ne'
  intro htwo
  apply hodd
  rw [← Nat.div_mul_cancel hd]
  exact dvd_mul_of_dvd_left htwo d

private theorem combine_parts {k a A B : ℕ} (hk : ¬ 2 ∣ k)
    (hA : k.factorization 3 ≤ A)
    (hB : (∏ q ∈ (k.primeFactors.filter (fun q => ¬ (q % 3 = 2 ∧ q ∣ 2 ^ a + 1))).filter
      (fun q => q % 3 = 2 ∧ 5 ≤ q), q ^ k.factorization q) ≤ B) :
    (∏ q ∈ (k.primeFactors.filter (fun q => ¬ (q % 3 = 2 ∧ q ∣ 2 ^ a + 1))).filter
      (fun q => q % 3 ≠ 1), q ^ k.factorization q) ≤ 3 ^ A * B := by
  let T := k.primeFactors.filter (fun q => ¬ (q % 3 = 2 ∧ q ∣ 2 ^ a + 1))
  let F := T.filter (fun q => q % 3 ≠ 1)
  let f := fun q : ℕ => q ^ k.factorization q
  have hparts : F.filter (fun q => q ≠ 3) = T.filter (fun q => q % 3 = 2 ∧ 5 ≤ q) := by
    ext q
    simp only [F, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hq, hmod⟩, h3⟩
      have hqPrime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).1
      have h2 : q ≠ 2 := by
        intro eq
        subst q
        exact hk (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).2.1
      have h0 : q % 3 ≠ 0 := by
        intro h
        exact h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqPrime).mp
          (Nat.dvd_of_mod_eq_zero h)).symm
      have hq5 : 5 ≤ q := by
        by_contra! hlt
        have hle := hqPrime.two_le
        interval_cases q <;> contradiction
      exact ⟨hq, by omega, hq5⟩
    · rintro ⟨hq, hmod, hq5⟩
      exact ⟨⟨hq, by omega⟩, by omega⟩
  have h3sub : F.filter (fun q => q = 3) ⊆ ({3} : Finset ℕ) := by
    intro q hq
    exact Finset.mem_singleton.mpr (Finset.mem_filter.mp hq).2
  have hp3 : (∏ q ∈ F.filter (fun q => q = 3), f q) ≤ 3 ^ A := by
    calc (∏ q ∈ F.filter (fun q => q = 3), f q) ≤ ∏ q ∈ ({3} : Finset ℕ), f q :=
          Finset.prod_le_prod_of_subset_of_one_le h3sub
            (fun q _ => Nat.zero_le _) (fun q hq _ => by
              have e := Finset.mem_singleton.mp hq
              subst q
              exact Nat.one_le_pow _ _ (by decide))
      _ = 3 ^ k.factorization 3 := Finset.prod_singleton f 3
      _ ≤ 3 ^ A := Nat.pow_le_pow_right (by decide) hA
  change (∏ q ∈ F, f q) ≤ 3 ^ A * B
  rw [← Finset.prod_filter_mul_prod_filter_not F (fun q => q = 3) f, hparts]
  exact Nat.mul_le_mul hp3 hB

def H1 : Prop :=
  ∀ z r p : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) →
    ¬ Squarefree (n/2^a) → (∀ q ∈ S, 128 ≤ q ∧ S.card+3 ≤ q) →
    (∏ q ∈ S, (((q:ℚ)+1)/((q:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 → q ∈ ({2,3,5,7,19,31,223,607} : Finset ℕ)) →
    16 ∣ a → a%64 ≠ 32 → 48 ≤ a → padicValNat 2 a = r →
    5001/5000 < (∏ q ∈ S, (1+5/(q:ℚ))) → S.card ≤ 44 →
    z ∈ S → (∀ w ∈ S, z ≤ w) → 2100 ≤ z → z < 1100108 →
    p ∈ S → p ≤ 2000000 → ¬ p ∣ Nat.fermatNumber r →
    p ∣ 2^a+1 → r ≤ 19 →
    let d := orderOf (-((2 : ZMod p)^(2^r)))
    1 < d → Odd d → d ∣ p-1 → d ∣ a/2^r →
    (∀ b ∈ n.primeFactors, b ≠ 5 → ¬ 3 ∣ 1+b^n.factorization b) →
    (∀ b ∈ n.primeFactors, b ≠ 19 → ¬ 5 ∣ 1+b^n.factorization b) →
    (∀ b ∈ n.primeFactors, b ≠ 223 → ¬ 7 ∣ 1+b^n.factorization b) →
    (∀ b ∈ n.primeFactors, b ≠ 607 → ¬ 19 ∣ 1+b^n.factorization b) →
    a + 1 = 23 + ∑ z ∈ S, (1 + z ^ n.factorization z).factorization 2 +
      ∑ p ∈ n.primeFactors \ insert 2 ({3, 5, 7, 19, 31, 223, 607} ∪ S),
        (1 + p).factorization 2 →
    (∀ s ∈ ({31, 223, 607} : Finset ℕ), ∃ b ∈ n.primeFactors, 2100 ≤ b ∧
      s ∣ 1 + b ^ n.factorization b ∧
      ∀ c ∈ n.primeFactors, c ≠ b → ¬ s ∣ 1 + c ^ n.factorization c) →
    let k := (a/2^r)/d
    k.factorization 3 ≤ K

def H2 : Prop :=
  ∀ z r p : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) →
    ¬ Squarefree (n/2^a) → (∀ q ∈ S, 128 ≤ q ∧ S.card+3 ≤ q) →
    (∏ q ∈ S, (((q:ℚ)+1)/((q:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 → q ∈ ({2,3,5,7,19,31,223,607} : Finset ℕ)) →
    16 ∣ a → a%64 ≠ 32 → 48 ≤ a → padicValNat 2 a = r →
    5001/5000 < (∏ q ∈ S, (1+5/(q:ℚ))) → S.card ≤ 44 →
    z ∈ S → (∀ w ∈ S, z ≤ w) → 2100 ≤ z → z < 1100108 →
    p ∈ S → p ≤ 2000000 → ¬ p ∣ Nat.fermatNumber r →
    p ∣ 2^a+1 → r ≤ 19 →
    let d := orderOf (-((2 : ZMod p)^(2^r)))
    1 < d → Odd d → d ∣ p-1 → d ∣ a/2^r →
    (∀ b ∈ n.primeFactors, b ≠ 5 → ¬ 3 ∣ 1+b^n.factorization b) →
    (∀ b ∈ n.primeFactors, b ≠ 19 → ¬ 5 ∣ 1+b^n.factorization b) →
    (∀ b ∈ n.primeFactors, b ≠ 223 → ¬ 7 ∣ 1+b^n.factorization b) →
    (∀ b ∈ n.primeFactors, b ≠ 607 → ¬ 19 ∣ 1+b^n.factorization b) →
    a + 1 = 23 + ∑ z ∈ S, (1 + z ^ n.factorization z).factorization 2 +
      ∑ p ∈ n.primeFactors \ insert 2 ({3, 5, 7, 19, 31, 223, 607} ∪ S),
        (1 + p).factorization 2 →
    (∀ s ∈ ({31, 223, 607} : Finset ℕ), ∃ b ∈ n.primeFactors, 2100 ≤ b ∧
      s ∣ 1 + b ^ n.factorization b ∧
      ∀ c ∈ n.primeFactors, c ≠ b → ¬ s ∣ 1 + c ^ n.factorization c) →
    let k := (a/2^r)/d
    let T := k.primeFactors.filter (fun q => ¬(q%3=2 ∧ q ∣ 2^a+1))
    (∏ q ∈ T.filter (fun q => q%3=2 ∧ 5≤q), q^k.factorization q) ≤ K

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1.H4 := by
  intro hA hB z r p
  obtain ⟨A, hA⟩ := hA z r p
  obtain ⟨B, hB⟩ := hB z r p
  refine ⟨3 ^ A * B, ?_⟩
  intro n hn a S hS ns low rat h3 h5 h7 h19 h31 h223 h607 excl h16 rem age rank mass card
    zin zm zlo zhi pin phi nf seedp r19 d d1 dodd dp1 ddiv u3 u5 u7 u19 balance sources k T
  have hk : ¬ 2 ∣ k := odd_quotient (lt_of_lt_of_le (by decide : 0 < 48) age) rank ddiv
  exact combine_parts hk
    (hA n hn S hS ns low rat h3 h5 h7 h19 h31 h223 h607 excl h16 rem age rank mass card
      zin zm zlo zhi pin phi nf seedp r19 d1 dodd dp1 ddiv u3 u5 u7 u19 balance sources)
    (hB n hn S hS ns low rat h3 h5 h7 h19 h31 h223 h607 excl h16 rem age rank mass card
      zin zm zlo zhi pin phi nf seedp r19 d1 dodd dp1 ddiv u3 u5 u7 u19 balance sources)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H4_R1
