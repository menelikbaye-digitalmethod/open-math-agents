import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2

/-! Split the odd 5-supply condition according to the components that supply the copies. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R2.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R2.H3
-- Credit: @CataP97

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H3_R1

open Finset

/-- Two copies in a product come either from one factor or from two
distinct factors with valuation one. -/
private theorem one_double_or_two_singles {T : Finset ℕ} (f : ℕ → ℕ)
    (hNZ : ∀ q ∈ T, f q ≠ 0) (hProd : 5^2 ∣ ∏ q ∈ T, f q) :
    (∃ q ∈ T, 5^2 ∣ f q) ∨
      (∀ q ∈ T, ¬ 5^2 ∣ f q) ∧
      ∃ q ∈ T, ∃ r ∈ T, q ≠ r ∧ (f q).factorization 5 = 1 ∧ (f r).factorization 5 = 1 := by
  classical
  by_cases hDouble : ∃ q ∈ T, 5^2 ∣ f q
  · exact Or.inl hDouble
  refine Or.inr ⟨fun q hq hd => hDouble ⟨q, hq, hd⟩, ?_⟩
  have hp : Nat.Prime 5 := by decide
  have hAtMostOne (q : ℕ) (hq : q ∈ T) : (f q).factorization 5 ≤ 1 := by
    by_contra! h
    exact hDouble ⟨q, hq, (hp.pow_dvd_iff_le_factorization (hNZ q hq)).mpr (by omega)⟩
  have hTotal : 2 ≤ ∑ q ∈ T, (f q).factorization 5 := by
    have hNonzero : (∏ q ∈ T, f q) ≠ 0 := Finset.prod_ne_zero_iff.mpr hNZ
    rw [← Nat.factorization_prod_apply hNZ]
    exact (hp.pow_dvd_iff_le_factorization hNonzero).mp hProd
  let U := T.filter (fun q => (f q).factorization 5 = 1)
  have hCard : U.card = ∑ q ∈ T, (f q).factorization 5 := by
    rw [Finset.card_eq_sum_ones]
    dsimp [U]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q hq
    have hBound := hAtMostOne q hq
    split <;> omega
  obtain ⟨q, r, hq, hr, hne⟩ := Finset.one_lt_card_iff.mp (show 1 < U.card by omega)
  obtain ⟨hqT, hqV⟩ := Finset.mem_filter.mp hq
  obtain ⟨hrT, hrV⟩ := Finset.mem_filter.mp hr
  exact ⟨q, hqT, r, hrT, hne, hqV, hrV⟩

/-- A component divisible by 25 has a lifted root modulo 25 at exponent
one or two, or its exponent is divisible by 5. -/
private theorem five_square_supplier_cases {q e : ℕ} (h : 5^2 ∣ 1 + q^e) :
    ((q % 25 = 24 ∧ e % 2 = 1) ∨
      ((q % 25 = 7 ∨ q % 25 = 18) ∧ e % 4 = 2)) ∨ 5 ∣ e := by
  have he : e ≠ 0 := by
    intro hz
    subst e
    norm_num at h
  have hDiv5 : 5 ∣ 1 + q^e := (by decide : 5 ∣ (5 : ℕ)^2).trans h
  have hq5 : q % 5 ≠ 0 := by
    intro hz
    have hMod := Nat.dvd_iff_mod_eq_zero.mp hDiv5
    rw [Nat.add_mod, Nat.pow_mod q, hz, zero_pow he] at hMod
    norm_num at hMod
  have hqMod : (q % 25) % 5 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ (25 : ℕ))]
    exact hq5
  have hFinitePeriod : ∀ r : Fin 25, r.val % 5 ≠ 0 → r.val^20 % 25 = 1 := by
    decide +kernel
  have hPeriod := hFinitePeriod ⟨q % 25, Nat.mod_lt _ (by decide)⟩ hqMod
  change (q % 25)^20 % 25 = 1 at hPeriod
  have hPow : (1 + q^e) % 25 = (1 + (q % 25)^(e % 20)) % 25 := by
    conv_lhs => rw [← Nat.div_add_mod e 20]
    rw [Nat.add_mod, Nat.pow_mod q, pow_add, pow_mul, Nat.mul_mod,
      Nat.pow_mod ((q % 25)^20), hPeriod, one_pow, show 1 % 25 = 1 from rfl,
      one_mul, Nat.mod_mod]
    simp
  have hTable : ∀ r : Fin 25, ∀ c : Fin 20, (1 + r.val^c.val) % 25 = 0 →
      ((r.val = 24 ∧ c.val % 2 = 1) ∨
        ((r.val = 7 ∨ r.val = 18) ∧ c.val % 4 = 2)) ∨ c.val % 5 = 0 := by
    decide +kernel
  have hMod : (1 + q^e) % 25 = 0 := Nat.dvd_iff_mod_eq_zero.mp h
  rw [hPow] at hMod
  have hCases := hTable ⟨q % 25, Nat.mod_lt _ (by decide)⟩
    ⟨e % 20, Nat.mod_lt _ (by decide)⟩ hMod
  dsimp at hCases
  rcases hCases with (⟨hq, he⟩ | ⟨hq, he⟩) | he
  · exact Or.inl (Or.inl ⟨hq, by omega⟩)
  · exact Or.inl (Or.inr ⟨hq, by omega⟩)
  · exact Or.inr (Nat.dvd_iff_mod_eq_zero.mpr (by omega))

/-- An unrepeated odd supplier in the required mod-three class that
supplies two copies of 5 belongs to the class 49 modulo 150. -/
private theorem simple_supplier_residue {q : ℕ} (hp : q.Prime) (hq2 : q ≠ 2)
    (hq3 : q % 3 = 1) (hDiv : 5^2 ∣ 1 + q) :
    q % 150 = 49 ∧ 199 ≤ q := by
  have hOdd := Nat.odd_iff.mp (hp.odd_of_ne_two hq2)
  obtain ⟨r, hr⟩ := hDiv
  change 1 + q = 25 * r at hr
  have hrMod : r % 6 = 2 := by omega
  have hForm : q = 150 * (r / 6) + 49 := by omega
  have hRes : q % 150 = 49 := by
    rw [hForm, Nat.mul_add_mod]
  have hReject : q ≠ 49 := by
    intro he
    have hp49 : Nat.Prime 49 := he ▸ hp
    have hTwo := hp49.eq_one_or_self_of_dvd 7 (show 7 ∣ 49 from ⟨7, rfl⟩)
    omega
  exact ⟨hRes, by omega⟩

/-- A single unrepeated prime provides both copies. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ 3 ∣ n → padicValNat 2 n % 8 = 0 → 488 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    (∀ t : ℕ, 2 ≤ t → 2 ^ t ∣ padicValNat 2 n → ∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 →
      2 ^ (t + 2) ∣ q - 1) →
    (∃ z ∈ S, z % 3 = 2 ∧ 257 ≤ z ∧ z % 96 = 65 ∧ Odd ((2 ^ padicValNat 2 n + 1).factorization z) ∧
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ Odd ((1 + q ^ n.factorization q).factorization z)) →
    (padicValNat 2 n % 16 = 8 → 257 ∈ S) →
    (padicValNat 2 n % 32 = 16 → 65537 ∈ S) →
    (padicValNat 2 n % 64 = 32 → 641 ∈ S ∧ 6700417 ∣ n) →
    (padicValNat 2 n % 128 = 64 → 274177 ∣ n ∧ 67280421310721 ∈ S) →
    (257 ∈ S →
      (n.factorization 257 % 4 = 2 → 5 ∈ S) ∧
      (n.factorization 257 % 8 = 4 → 17 ∈ S) ∧
      (n.factorization 257 % 16 = 8 → 1601 ∈ S ∧ 15377 ∈ S) ∧
      (n.factorization 257 % 32 = 16 → 25409 ∈ S)) →
    (65537 ∈ S →
      (n.factorization 65537 % 4 = 2 → 5 ∈ S ∧ 8681 ∈ S) ∧
      (n.factorization 65537 % 8 = 4 → 17 ∈ S) ∧
      (n.factorization 65537 % 16 = 8 → 257 ∈ S ∧ 311537 ∈ S)) →
    (641 ∈ S →
      (n.factorization 641 % 8 = 4 → 81569 ∈ S ∧ 1034849 ∈ S) ∧
      (n.factorization 641 % 16 = 8 → 17 ∈ S)) →
    5 ∈ S → n.factorization 7 ≠ 1 →
    (∃ q ∈ n.primeFactors, n.factorization q = 1 ∧ q % 150 = 49 ∧ 199 ≤ q) →
    padicValNat 2 n ≤ A

/-- A repeated prime provides both copies already at its initial residue modulo 25. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ 3 ∣ n → padicValNat 2 n % 8 = 0 → 488 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    (∀ t : ℕ, 2 ≤ t → 2 ^ t ∣ padicValNat 2 n → ∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 →
      2 ^ (t + 2) ∣ q - 1) →
    (∃ z ∈ S, z % 3 = 2 ∧ 257 ≤ z ∧ z % 96 = 65 ∧ Odd ((2 ^ padicValNat 2 n + 1).factorization z) ∧
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ Odd ((1 + q ^ n.factorization q).factorization z)) →
    (padicValNat 2 n % 16 = 8 → 257 ∈ S) →
    (padicValNat 2 n % 32 = 16 → 65537 ∈ S) →
    (padicValNat 2 n % 64 = 32 → 641 ∈ S ∧ 6700417 ∣ n) →
    (padicValNat 2 n % 128 = 64 → 274177 ∣ n ∧ 67280421310721 ∈ S) →
    (257 ∈ S →
      (n.factorization 257 % 4 = 2 → 5 ∈ S) ∧
      (n.factorization 257 % 8 = 4 → 17 ∈ S) ∧
      (n.factorization 257 % 16 = 8 → 1601 ∈ S ∧ 15377 ∈ S) ∧
      (n.factorization 257 % 32 = 16 → 25409 ∈ S)) →
    (65537 ∈ S →
      (n.factorization 65537 % 4 = 2 → 5 ∈ S ∧ 8681 ∈ S) ∧
      (n.factorization 65537 % 8 = 4 → 17 ∈ S) ∧
      (n.factorization 65537 % 16 = 8 → 257 ∈ S ∧ 311537 ∈ S)) →
    (641 ∈ S →
      (n.factorization 641 % 8 = 4 → 81569 ∈ S ∧ 1034849 ∈ S) ∧
      (n.factorization 641 % 16 = 8 → 17 ∈ S)) →
    5 ∈ S → n.factorization 7 ≠ 1 →
    (∃ q ∈ S, (q % 25 = 24 ∧ n.factorization q % 2 = 1) ∨
      ((q % 25 = 7 ∨ q % 25 = 18) ∧ n.factorization q % 4 = 2)) →
    padicValNat 2 n ≤ A

/-- The extra copy is supplied by the exponent of a repeated prime. -/
def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ 3 ∣ n → padicValNat 2 n % 8 = 0 → 488 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    (∀ t : ℕ, 2 ≤ t → 2 ^ t ∣ padicValNat 2 n → ∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 →
      2 ^ (t + 2) ∣ q - 1) →
    (∃ z ∈ S, z % 3 = 2 ∧ 257 ≤ z ∧ z % 96 = 65 ∧ Odd ((2 ^ padicValNat 2 n + 1).factorization z) ∧
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ Odd ((1 + q ^ n.factorization q).factorization z)) →
    (padicValNat 2 n % 16 = 8 → 257 ∈ S) →
    (padicValNat 2 n % 32 = 16 → 65537 ∈ S) →
    (padicValNat 2 n % 64 = 32 → 641 ∈ S ∧ 6700417 ∣ n) →
    (padicValNat 2 n % 128 = 64 → 274177 ∣ n ∧ 67280421310721 ∈ S) →
    (257 ∈ S →
      (n.factorization 257 % 4 = 2 → 5 ∈ S) ∧
      (n.factorization 257 % 8 = 4 → 17 ∈ S) ∧
      (n.factorization 257 % 16 = 8 → 1601 ∈ S ∧ 15377 ∈ S) ∧
      (n.factorization 257 % 32 = 16 → 25409 ∈ S)) →
    (65537 ∈ S →
      (n.factorization 65537 % 4 = 2 → 5 ∈ S ∧ 8681 ∈ S) ∧
      (n.factorization 65537 % 8 = 4 → 17 ∈ S) ∧
      (n.factorization 65537 % 16 = 8 → 257 ∈ S ∧ 311537 ∈ S)) →
    (641 ∈ S →
      (n.factorization 641 % 8 = 4 → 81569 ∈ S ∧ 1034849 ∈ S) ∧
      (n.factorization 641 % 16 = 8 → 17 ∈ S)) →
    5 ∈ S → n.factorization 7 ≠ 1 →
    (∃ q ∈ S, 5 ∣ n.factorization q ∧ 5 ∣ 1 + q ^ n.factorization q ∧
      ¬ ((q % 25 = 24 ∧ n.factorization q % 2 = 1) ∨
        ((q % 25 = 7 ∨ q % 25 = 18) ∧ n.factorization q % 4 = 2))) →
    padicValNat 2 n ≤ A

/-- No component supplies two copies, and two distinct components each supply one. -/
def H4 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ 3 ∣ n → padicValNat 2 n % 8 = 0 → 488 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    (∀ t : ℕ, 2 ≤ t → 2 ^ t ∣ padicValNat 2 n → ∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 →
      2 ^ (t + 2) ∣ q - 1) →
    (∃ z ∈ S, z % 3 = 2 ∧ 257 ≤ z ∧ z % 96 = 65 ∧ Odd ((2 ^ padicValNat 2 n + 1).factorization z) ∧
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ Odd ((1 + q ^ n.factorization q).factorization z)) →
    (padicValNat 2 n % 16 = 8 → 257 ∈ S) →
    (padicValNat 2 n % 32 = 16 → 65537 ∈ S) →
    (padicValNat 2 n % 64 = 32 → 641 ∈ S ∧ 6700417 ∣ n) →
    (padicValNat 2 n % 128 = 64 → 274177 ∣ n ∧ 67280421310721 ∈ S) →
    (257 ∈ S →
      (n.factorization 257 % 4 = 2 → 5 ∈ S) ∧
      (n.factorization 257 % 8 = 4 → 17 ∈ S) ∧
      (n.factorization 257 % 16 = 8 → 1601 ∈ S ∧ 15377 ∈ S) ∧
      (n.factorization 257 % 32 = 16 → 25409 ∈ S)) →
    (65537 ∈ S →
      (n.factorization 65537 % 4 = 2 → 5 ∈ S ∧ 8681 ∈ S) ∧
      (n.factorization 65537 % 8 = 4 → 17 ∈ S) ∧
      (n.factorization 65537 % 16 = 8 → 257 ∈ S ∧ 311537 ∈ S)) →
    (641 ∈ S →
      (n.factorization 641 % 8 = 4 → 81569 ∈ S ∧ 1034849 ∈ S) ∧
      (n.factorization 641 % 16 = 8 → 17 ∈ S)) →
    5 ∈ S → n.factorization 7 ≠ 1 →
    (∀ q ∈ (n.primeFactors.erase 2).erase 5, ¬ 5^2 ∣ 1 + q ^ n.factorization q) →
    (∃ q ∈ (n.primeFactors.erase 2).erase 5, ∃ r ∈ (n.primeFactors.erase 2).erase 5,
      q ≠ r ∧ (1 + q ^ n.factorization q).factorization 5 = 1 ∧
      (1 + r ^ n.factorization r).factorization 5 = 1) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2.H3 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max (max A1 A2) (max A3 A4), ?_⟩
  intro n hn S hS hCard _ hNo3 hEight hLarge hSimple hEven hOdd hSupplier
    hOrder hOddSupply hF3 hF4 hF5 hF6 hF3out hF4out hF5out h5 h7 hProd
  specialize h1 n hn S hS hCard hNo3 hEight hLarge hSimple hEven hOdd hSupplier
    hOrder hOddSupply hF3 hF4 hF5 hF6 hF3out hF4out hF5out h5 h7
  specialize h2 n hn S hS hCard hNo3 hEight hLarge hSimple hEven hOdd hSupplier
    hOrder hOddSupply hF3 hF4 hF5 hF6 hF3out hF4out hF5out h5 h7
  specialize h3 n hn S hS hCard hNo3 hEight hLarge hSimple hEven hOdd hSupplier
    hOrder hOddSupply hF3 hF4 hF5 hF6 hF3out hF4out hF5out h5 h7
  specialize h4 n hn S hS hCard hNo3 hEight hLarge hSimple hEven hOdd hSupplier
    hOrder hOddSupply hF3 hF4 hF5 hF6 hF3out hF4out hF5out h5 h7
  let T := (n.primeFactors.erase 2).erase 5
  let f (q : ℕ) := 1 + q ^ n.factorization q
  have hSupply := one_double_or_two_singles (T := T) f (by intro q _; dsimp [f]; omega) hProd
  rcases hSupply with ⟨q, hq, hDouble⟩ | ⟨hNoDouble, hPair⟩
  · have hqRest := (Finset.mem_erase.mp hq).2
    obtain ⟨hq2, hqPF⟩ := Finset.mem_erase.mp hqRest
    obtain ⟨hqPrime, hqDvd, hnZero⟩ := Nat.mem_primeFactors.mp hqPF
    by_cases hUnit : n.factorization q = 1
    · have hD : 5^2 ∣ 1 + q := by simpa only [f, hUnit, pow_one] using hDouble
      obtain ⟨hResidue, hMin⟩ := simple_supplier_residue hqPrime hq2 (hSimple q hqPF hq2 hUnit) hD
      exact (h1 ⟨q, hqPF, hUnit, hResidue, hMin⟩).trans
        ((le_max_left A1 A2).trans (le_max_left _ _))
    · have hPositive := hqPrime.factorization_pos_of_dvd hnZero hqDvd
      have hqS := (hS q).mpr ⟨hqPrime, hq2,
        (hqPrime.pow_dvd_iff_le_factorization hnZero).mpr (by omega)⟩
      by_cases hBase : (q % 25 = 24 ∧ n.factorization q % 2 = 1) ∨
          ((q % 25 = 7 ∨ q % 25 = 18) ∧ n.factorization q % 4 = 2)
      · exact (h2 ⟨q, hqS, hBase⟩).trans ((le_max_right A1 A2).trans (le_max_left _ _))
      · have hExtra : 5 ∣ n.factorization q := (five_square_supplier_cases hDouble).resolve_left hBase
        have hFive : 5 ∣ f q := (by decide : 5 ∣ (5 : ℕ)^2).trans hDouble
        exact (h3 ⟨q, hqS, hExtra, hFive, hBase⟩).trans
          ((le_max_left A3 A4).trans (le_max_right _ _))
  · exact (h4 hNoDouble hPair).trans ((le_max_right A3 A4).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H3_R1
