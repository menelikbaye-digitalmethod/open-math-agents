import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3

/-! Separate the sources of the second factor of five in the branch a = 2 mod 4. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H2
-- Credit: @CataP97

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

private theorem successor_valuation_balance {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (p : ℕ) :
    (∑ q ∈ n.primeFactors, (1+q^n.factorization q).factorization p) =
      (2 : ℕ).factorization p + n.factorization p := by
  have hNZ (q : ℕ) (_ : q ∈ n.primeFactors) : 1+q^n.factorization q ≠ 0 := by omega
  rw [← Nat.factorization_prod_apply hNZ, prod_eq_two_mul h,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) h.2.ne', Finsupp.add_apply]

private theorem two_mem_primeFactors {n a : ℕ} (hn0 : n ≠ 0) (ha : n.factorization 2 = a)
    (hPos : 0 < a) : 2 ∈ n.primeFactors := by
  have hDiv := (Nat.prime_two.pow_dvd_iff_le_factorization (k := 1) hn0).mpr (by omega)
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by simpa using hDiv, hn0⟩

private theorem seed_exponent_le {n a p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : n.factorization 2 = a) (hTwo : 2 ∈ n.primeFactors) (hp : p.Prime) (hp2 : p ≠ 2) :
    (1 + 2^a).factorization p ≤ n.factorization p := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hSeed : 1 + 2^a ∣ 2*n := by
    rw [← prod_eq_two_mul hn, ← ha]
    exact Finset.dvd_prod_of_mem (fun q => 1 + q^n.factorization q) hTwo
  have hPow := (hp.pow_dvd_iff_le_factorization (by positivity : 1 + 2^a ≠ 0)).mpr
    (le_rfl : (1 + 2^a).factorization p ≤ (1 + 2^a).factorization p)
  have hLe := (hp.pow_dvd_iff_le_factorization (mul_ne_zero (by decide) hn0)).mp
    (hPow.trans hSeed)
  have hZero : (2 : ℕ).factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun hd => hp2
      (((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left hp.ne_one))
  simpa [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn0, Finsupp.add_apply, hZero] using hLe

private theorem periodic_two_power {a modulus period : ℕ}
    (hPeriod : 2^period ≡ 1 [MOD modulus]) :
    2^a ≡ 2^(a % period) [MOD modulus] := by
  conv_lhs => rw [← Nat.mod_add_div a period, pow_add, pow_mul]
  simpa using (Nat.ModEq.refl (2^(a % period))).mul (hPeriod.pow (a / period))

theorem five_square_in_seed_iff (a : ℕ) : 5^2 ∣ 1 + 2^a ↔ a % 20 = 10 := by
  have hPeriod : 2^20 ≡ 1 [MOD 25] := by decide
  have hCongruence := (Nat.ModEq.refl 1).add (periodic_two_power (a := a) hPeriod)
  have hBase : ∀ r : Fin 20, 25 ∣ 1 + 2^r.val ↔ r.val = 10 := by decide
  exact (hCongruence.dvd_iff dvd_rfl).trans (hBase ⟨a % 20, Nat.mod_lt _ (by decide)⟩)

theorem forty_one_in_seed {a : ℕ} (hResidue : a % 20 = 10) : 41 ∣ 1 + 2^a := by
  have hPeriod : 2^20 ≡ 1 [MOD 41] := by decide
  have hCongruence := (Nat.ModEq.refl 1).add (periodic_two_power (a := a) hPeriod)
  rw [hResidue] at hCongruence
  exact (hCongruence.dvd_iff dvd_rfl).mpr (by decide)

private theorem five_component_balance {n a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : n.factorization 2 = a) (hPos : 0 < a) :
    (1 + 2^a).factorization 5 +
      (∑ q ∈ n.primeFactors.erase 2, (1+q^n.factorization q).factorization 5) =
        n.factorization 5 := by
  have hTwo := two_mem_primeFactors hn.2.ne' ha hPos
  have hZero : (2 : ℕ).factorization 5 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by decide)
  have hBalance := successor_valuation_balance hn 5
  rw [← insert_erase hTwo, sum_insert (by simp : 2 ∉ n.primeFactors.erase 2), ha,
    hZero, zero_add] at hBalance
  exact hBalance

/-- The three branch constraints distinguish a simple five, repetition
already supplied by the even seed, and repetition supplied by an odd prime. -/
theorem five_source_cases {n a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : n.factorization 2 = a) (hPos : 0 < a) (hFiveSeed : 5 ∣ 1 + 2^a) :
    (¬ 5^2 ∣ n ∧ a % 20 ≠ 10 ∧
      (∀ q ∈ n.primeFactors.erase 2, ¬ 5 ∣ 1 + q^n.factorization q)) ∨
    (a % 20 = 10 ∧ 5^2 ∣ n ∧ 41 ∣ n) ∨
    (5^2 ∣ n ∧ a % 20 ≠ 10 ∧
      ∃ q ∈ n.primeFactors.erase 2, q ≠ 5 ∧ 5 ∣ 1 + q^n.factorization q) := by
  have hPrimeFive : Nat.Prime 5 := by decide
  have hNonzero : 1 + 2^a ≠ 0 := by positivity
  have hN := hn.2.ne'
  have hTwo := two_mem_primeFactors hN ha hPos
  have hValSeed : 1 ≤ (1 + 2^a).factorization 5 :=
    hPrimeFive.factorization_pos_of_dvd hNonzero hFiveSeed
  have hBalance := five_component_balance hn ha hPos
  by_cases hResidue : a % 20 = 10
  · have h5 := seed_exponent_le hn ha hTwo hPrimeFive (by decide)
    have h41 := seed_exponent_le hn ha hTwo (by decide : Nat.Prime 41) (by decide)
    refine Or.inr (Or.inl ⟨hResidue, ?_, ?_⟩)
    · have hLift := (five_square_in_seed_iff a).mpr hResidue
      exact (hPrimeFive.pow_dvd_iff_le_factorization hN).mpr
        (((hPrimeFive.pow_dvd_iff_le_factorization hNonzero).mp hLift).trans h5)
    · have hVal : 1 ≤ (1 + 2^a).factorization 41 :=
        (by decide : Nat.Prime 41).factorization_pos_of_dvd hNonzero
        (forty_one_in_seed hResidue)
      have hD := ((by decide : Nat.Prime 41).pow_dvd_iff_le_factorization (k := 1) hN).mpr
        (hVal.trans h41)
      simpa using hD
  · have hSeedExact : (1 + 2^a).factorization 5 = 1 := by
      by_contra h
      have hTwoSeed : 2 ≤ (1 + 2^a).factorization 5 := by omega
      exact hResidue ((five_square_in_seed_iff a).mp
        ((hPrimeFive.pow_dvd_iff_le_factorization hNonzero).mpr hTwoSeed))
    rw [hSeedExact] at hBalance
    by_cases hSquare : 5^2 ∣ n
    · refine Or.inr (Or.inr ⟨hSquare, hResidue, ?_⟩)
      have hNVal := (hPrimeFive.pow_dvd_iff_le_factorization hN).mp hSquare
      have hSupplier : ∃ q ∈ n.primeFactors.erase 2, 5 ∣ 1 + q^n.factorization q := by
        by_contra! hNone
        have hZero : (∑ q ∈ n.primeFactors.erase 2, (1+q^n.factorization q).factorization 5) = 0 :=
          sum_eq_zero (fun q hq => Nat.factorization_eq_zero_of_not_dvd (hNone q hq))
        omega
      obtain ⟨q, hq, hd⟩ := hSupplier
      refine ⟨q, hq, ?_, hd⟩
      intro hEq
      subst q
      have hExp := hPrimeFive.factorization_pos_of_dvd hN
        (Nat.dvd_of_mem_primeFactors (mem_erase.mp hq).2)
      have hPow : 5 ∣ 5^n.factorization 5 := dvd_pow_self _ hExp.ne'
      exact (by decide : ¬ 5 ∣ 1) ((Nat.dvd_add_left hPow).mp hd)
    · refine Or.inl ⟨hSquare, hResidue, ?_⟩
      have hNVal : n.factorization 5 < 2 :=
        Nat.lt_of_not_ge (fun h => hSquare ((hPrimeFive.pow_dvd_iff_le_factorization hN).mpr h))
      intro q hq hd
      have hVal := hPrimeFive.factorization_pos_of_dvd (by positivity : 1+q^n.factorization q ≠ 0) hd
      have hLe := single_le_sum (f := fun q => (1+q^n.factorization q).factorization 5)
        (fun _ _ => Nat.zero_le _) hq
      omega


/-- Five is simple and no odd component contributes another copy. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    padicValNat 2 n % 4 = 2 →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    5 ∣ 2 ^ padicValNat 2 n + 1 → 5 ∣ n → ¬ 3 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 4 = 1) →
    (¬ 5^2 ∣ n) → padicValNat 2 n % 20 ≠ 10 →
    (∀ q ∈ n.primeFactors.erase 2, ¬ 5 ∣ 1 + q^n.factorization q) →
    padicValNat 2 n ≤ A

/-- The even component already supplies a second copy of five. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    padicValNat 2 n % 4 = 2 →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    5 ∣ 2 ^ padicValNat 2 n + 1 → 5 ∣ n → ¬ 3 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 4 = 1) →
    padicValNat 2 n % 20 = 10 → 5^2 ∣ n → 41 ∣ n →
    padicValNat 2 n ≤ A

/-- Five repeats and its additional copy comes from an odd component. -/
def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    padicValNat 2 n % 4 = 2 →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    5 ∣ 2 ^ padicValNat 2 n + 1 → 5 ∣ n → ¬ 3 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 4 = 1) →
    5^2 ∣ n → padicValNat 2 n % 20 ≠ 10 →
    (∃ q ∈ n.primeFactors.erase 2, q ≠ 5 ∧ 5 ∣ 1 + q^n.factorization q) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩
  refine ⟨max A1 (max A2 A3), ?_⟩
  intro n hn S hS hCard hNonAdmissible hMod hLedger hFiveSeed hFive hNoThree hPrimeMod
  have hPos : 0 < padicValNat 2 n := by omega
  have hFact := Nat.factorization_def n Nat.prime_two
  have hSeed : 5 ∣ 1 + 2^padicValNat 2 n := by simpa only [add_comm] using hFiveSeed
  rcases five_source_cases hn hFact hPos hSeed with
    ⟨hSquare, hRes, hNone⟩ | ⟨hRes, hSquare, h41⟩ | ⟨hSquare, hRes, hSupplier⟩
  · exact (h1 n hn S hS hCard hNonAdmissible hMod hLedger hFiveSeed hFive hNoThree hPrimeMod
      hSquare hRes hNone).trans (le_max_left _ _)
  · exact (h2 n hn S hS hCard hNonAdmissible hMod hLedger hFiveSeed hFive hNoThree hPrimeMod
      hRes hSquare h41).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (h3 n hn S hS hCard hNonAdmissible hMod hLedger hFiveSeed hFive hNoThree hPrimeMod
      hSquare hRes hSupplier).trans ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H2_R1
