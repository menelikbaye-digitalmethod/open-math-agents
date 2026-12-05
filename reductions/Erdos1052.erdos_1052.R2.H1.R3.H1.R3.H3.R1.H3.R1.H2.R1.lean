import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R1_H3_R1
import Mathlib.NumberTheory.Multiplicity

/-!
# A 5-adic reduction for Erdős Problem 1052

The 5-adic valuation of the unitary-divisor product separates the seed contribution
from the contributions of odd prime-power components.

Credit: @wkangg
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R1_H3_R1_H2_R1

-- The seed calculation uses the lifting-the-exponent argument of
-- manolosake's low_five_valuation in the terminal-13 reduction.
private theorem seed_factorization_five {a : ℕ} (ha : a % 4 = 2) :
    (2 ^ a + 1).factorization 5 = 1 + a.factorization 5 := by
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hOdd : Odd (a / 2) := Nat.odd_iff.mpr (by omega)
  have hExp : 2 * (a / 2) = a := by omega
  have hPow : (4 : ℕ) ^ (a / 2) = 2 ^ a := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, hExp]
  have hVal := padicValNat.pow_add_pow (p := 5) (x := 4) (y := 1)
    (by decide) (by decide) (by decide) hOdd
  have hSingle : padicValNat 5 5 = 1 := by
    rw [← Nat.factorization_def _ Nat.prime_five, Nat.prime_five.factorization_self]
  rw [one_pow, hPow, show 4 + 1 = 5 by decide, hSingle] at hVal
  have hA : a.factorization 5 = padicValNat 5 (a / 2) := by
    have hHalf : a / 2 ≠ 0 := by omega
    calc
      a.factorization 5 = (2 * (a / 2)).factorization 5 := congrArg (fun n : ℕ => n.factorization 5) hExp.symm
      _ = padicValNat 5 (a / 2) := by
        rw [Nat.factorization_mul (by decide) hHalf, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 2), zero_add,
          Nat.factorization_def _ Nat.prime_five]
  rw [hA, Nat.factorization_def _ Nat.prime_five]
  exact hVal

private lemma forty_one_dvd_seed {a : ℕ} (ha : a % 4 = 2) (h5 : 5 ∣ a) :
    41 ∣ 2 ^ a + 1 := by
  have hExp : 10 * (a / 10) = a := by omega
  have hOdd : Odd (a / 10) := Nat.odd_iff.mpr (by omega)
  have h := hOdd.nat_add_dvd_pow_add_pow (2 ^ 10) 1
  rw [← pow_mul, hExp, one_pow] at h
  exact dvd_trans (by decide : 41 ∣ 2 ^ 10 + 1) h

private theorem product_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  exact (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn.2.ne').symm.trans
    (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).2

private theorem factorization_five_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hTwo : 2 ∈ n.primeFactors) (ha : n.factorization 2 % 4 = 2) :
    n.factorization 5 = 1 + (n.factorization 2).factorization 5 +
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 5 := by
  let f : ℕ → ℕ := fun p => (1 + p ^ n.factorization p).factorization 5
  have hMul : (2 * n).factorization 5 = n.factorization 5 := by
    rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 2), zero_add]
  have hSeed : f 2 = 1 + (n.factorization 2).factorization 5 := by
    simpa [f, Nat.add_comm 1 (2 ^ n.factorization 2)] using seed_factorization_five ha
  calc
    n.factorization 5 = (2 * n).factorization 5 := hMul.symm
    _ = ∑ p ∈ n.primeFactors, f p := by
      rw [← product_balance hn]
      exact Nat.factorization_prod_apply (fun _ _ => by positivity)
    _ = 1 + (n.factorization 2).factorization 5 + ∑ p ∈ n.primeFactors.erase 2, f p := by
      calc
        _ = (∑ p ∈ n.primeFactors.erase 2, f p) + f 2 := (Finset.sum_erase_add _ f hTwo).symm
        _ = _ := by rw [hSeed, Nat.add_comm]

private theorem prime_dvd_of_component {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hp : p ∈ n.primeFactors)
    (hd : q ∣ 1 + p ^ n.factorization p) : q ∣ n := by
  have h : q ∣ 2 * n := by
    rw [← product_balance hn]
    exact hd.trans (Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hp)
  exact (hq.dvd_mul.mp h).resolve_left
    (fun hd2 => hq2 ((Nat.prime_two.dvd_iff_eq hq.ne_one).mp hd2).symm)

/-- All factors of 5 come from the first power of 5 in the seed. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    1 ≤ n.factorization 2 →
    n.factorization 2 + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∀ q ∈ R, Even (n.factorization q) → (1 + q ^ n.factorization q).factorization 2 = 1) →
    (∀ p ∈ S, p % 4 = 3 → 2 ≤ (1 + p).factorization 2) →
    (S.filter (fun p => p % 4 = 3)).card + S.card + R.card ≤ n.factorization 2 + 1 →
    2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 →
    (2 ^ n.factorization 2 + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    9 ≤ 2 ^ n.factorization 2 + 1 →
    n.factorization 2 % 4 = 2 →
    5 ∣ 2 ^ n.factorization 2 + 1 →
    n.factorization 5 = 1 →
    ¬ 5 ∣ n.factorization 2 →
    (∀ p ∈ n.primeFactors.erase 2, ¬ 5 ∣ 1 + p ^ n.factorization p) →
    3 ∣ n →
    R.card ≤ K

/-- The seed supplies at least two factors of 5 and also supplies 41. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    1 ≤ n.factorization 2 →
    n.factorization 2 + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∀ q ∈ R, Even (n.factorization q) → (1 + q ^ n.factorization q).factorization 2 = 1) →
    (∀ p ∈ S, p % 4 = 3 → 2 ≤ (1 + p).factorization 2) →
    (S.filter (fun p => p % 4 = 3)).card + S.card + R.card ≤ n.factorization 2 + 1 →
    2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 →
    (2 ^ n.factorization 2 + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    9 ≤ 2 ^ n.factorization 2 + 1 →
    n.factorization 2 % 4 = 2 →
    5 ∣ 2 ^ n.factorization 2 + 1 →
    5 ∣ n.factorization 2 →
    2 ≤ n.factorization 5 →
    41 ∣ n →
    R.card ≤ K

/-- An odd prime-power component supplies an additional factor of 5. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    1 ≤ n.factorization 2 →
    n.factorization 2 + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∀ q ∈ R, Even (n.factorization q) → (1 + q ^ n.factorization q).factorization 2 = 1) →
    (∀ p ∈ S, p % 4 = 3 → 2 ≤ (1 + p).factorization 2) →
    (S.filter (fun p => p % 4 = 3)).card + S.card + R.card ≤ n.factorization 2 + 1 →
    2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 →
    (2 ^ n.factorization 2 + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    9 ≤ 2 ^ n.factorization 2 + 1 →
    n.factorization 2 % 4 = 2 →
    5 ∣ 2 ^ n.factorization 2 + 1 →
    ¬ 5 ∣ n.factorization 2 →
    (∃ p ∈ n.primeFactors.erase 2, 5 ∣ 1 + p ^ n.factorization p) →
    n.factorization 5 =
      1 + ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 5 →
    R.card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R1_H3_R1.H2 := by
  rintro ⟨K1, h1⟩ ⟨K2, h2⟩ ⟨K3, h3⟩
  refine ⟨max K1 (max K2 K3), ?_⟩
  intro n hn
  dsimp only
  intro hS hA hsum heven hmod hcount hseed hsupport hlarge ha h5seed
  have hTwo : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hBudget := factorization_five_budget hn hTwo ha
  by_cases h5a : 5 ∣ n.factorization 2
  · have hVal := Nat.prime_five.factorization_pos_of_dvd (by omega : n.factorization 2 ≠ 0) h5a
    have h5 : 2 ≤ n.factorization 5 := by omega
    have h41 : 41 ∣ n := prime_dvd_of_component hn (by decide) (by decide) hTwo (by
      simpa [Nat.add_comm 1 (2 ^ n.factorization 2)] using forty_one_dvd_seed ha h5a)
    exact (h2 n hn hS hA hsum heven hmod hcount hseed hsupport hlarge ha h5seed h5a h5 h41).trans
      ((le_max_left K2 K3).trans (le_max_right K1 (max K2 K3)))
  · have hZero := Nat.factorization_eq_zero_of_not_dvd h5a
    rw [hZero, Nat.add_zero] at hBudget
    by_cases hSupplier : ∃ p ∈ n.primeFactors.erase 2, 5 ∣ 1 + p ^ n.factorization p
    · exact (h3 n hn hS hA hsum heven hmod hcount hseed hsupport hlarge ha h5seed h5a hSupplier
        hBudget).trans ((le_max_right K2 K3).trans (le_max_right K1 (max K2 K3)))
    · have hNone : ∀ p ∈ n.primeFactors.erase 2, ¬ 5 ∣ 1 + p ^ n.factorization p := by
        intro p hp hd
        exact hSupplier ⟨p, hp, hd⟩
      have hSumZero : ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 5 = 0 :=
        Finset.sum_eq_zero (fun p hp => Nat.factorization_eq_zero_of_not_dvd (hNone p hp))
      have hFive : n.factorization 5 = 1 := by simpa [hSumZero] using hBudget
      have hMem : 5 ∈ n.primeFactors := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff, hFive]
        decide
      have hThree : 3 ∣ n := prime_dvd_of_component hn Nat.prime_three (by decide) hMem (by
        rw [hFive]
        decide)
      exact (h1 n hn hS hA hsum heven hmod hcount hseed hsupport hlarge ha h5seed hFive h5a hNone
        hThree).trans (le_max_left K1 (max K2 K3))
end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R1_H3_R1_H2_R1
