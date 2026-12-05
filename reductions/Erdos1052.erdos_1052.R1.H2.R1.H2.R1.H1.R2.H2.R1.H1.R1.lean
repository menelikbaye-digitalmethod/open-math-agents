import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R1

/-!
# Sources of the square of 65537

Two copies of 65537 either come from the binary component, or one comes
from a different simple or repeated prime component. The binary case
forces a divisibility condition on the exponent. The other cases force
a large simple source or a second prime in the repeated core.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R2.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R2.H2.R1.H1
-- Credit: @kumagi

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1


open scoped BigOperators

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2 (prod_eq_two_mul_up)

-- The linear term of the expansion of (q - 1)^k modulo q². This is
-- the binomial congruence used by @heavydawson in PR #50015 for a different residue family.
private theorem sub_one_pow_mod_square (q : ℤ) (k : ℕ) :
    q ^ 2 ∣ (q - 1)^k - (-1 : ℤ)^k * (1 - (k : ℤ) * q) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t * (q - 1) - (-1 : ℤ)^k * k, ?_⟩
    have expansion : (q - 1)^k = (-1 : ℤ)^k * (1 - (k : ℤ) * q) + q ^ 2 * t := by
      linarith
    rw [pow_succ, expansion, pow_succ]
    push_cast
    ring

theorem seed_square_iff {a : ℕ} (phase : a % 32 = 16) :
    65537 ^ 2 ∣ 2 ^ a + 1 ↔ 65537 ∣ a / 16 := by
  let k := a / 16
  have split : a = 16 * k := by dsimp [k]; omega
  have oddK : Odd k := ⟨a / 32, by dsimp [k]; omega⟩
  have power : (2 : ℤ)^a = (65537 - 1 : ℤ)^k := by
    rw [split, pow_mul]
    norm_num
  have remainder := sub_one_pow_mod_square 65537 k
  rw [oddK.neg_one_pow, ← power] at remainder
  have congruence : (65537 : ℤ)^2 ∣ (2 : ℤ)^a + 1 - (k : ℤ) * 65537 := by
    convert remainder using 1
    ring
  have quotient : (65537 : ℤ)^2 ∣ (2 : ℤ)^a + 1 ↔ (65537 : ℤ) ∣ (k : ℤ) := by
    constructor
    · intro divides
      have product : (65537 : ℤ)^2 ∣ (k : ℤ) * 65537 := by
        have difference := dvd_sub divides congruence
        rwa [show (2 : ℤ)^a + 1 - ((2 : ℤ)^a + 1 - (k : ℤ) * 65537) =
          (k : ℤ) * 65537 by ring] at difference
      obtain ⟨t, ht⟩ := product
      exact ⟨t, by nlinarith⟩
    · rintro ⟨t, ht⟩
      have product : (65537 : ℤ)^2 ∣ (k : ℤ) * 65537 := ⟨t, by rw [ht]; ring⟩
      have sum := dvd_add congruence product
      rwa [show (2 : ℤ)^a + 1 - (k : ℤ) * 65537 + (k : ℤ) * 65537 =
        (2 : ℤ)^a + 1 by ring] at sum
  exact_mod_cast quotient

private theorem secondary_source {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (two : 2 ∈ n.primeFactors) (sq : 65537 ^ 2 ∣ n)
    (seed : ¬ 65537 ^ 2 ∣ 2 ^ padicValNat 2 n + 1) :
    ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 65537 ∧ 65537 ∣ 1 + r ^ n.factorization r := by
  have prime : Nat.Prime 65537 := by norm_num
  have hbal := prod_eq_two_mul_up hn
  rw [← Finset.prod_erase_mul _ _ two, Nat.factorization_def n Nat.prime_two] at hbal
  have whole : 65537 ^ 2 ∣
      (∏ r ∈ n.primeFactors.erase 2, (1 + r ^ n.factorization r)) * (1 + 2 ^ padicValNat 2 n) := by
    rw [hbal]
    exact dvd_mul_of_dvd_right sq 2
  by_contra! none
  have notProduct : ¬ 65537 ∣ ∏ r ∈ n.primeFactors.erase 2, (1 + r ^ n.factorization r) := by
    intro divides
    obtain ⟨r, hr, hit⟩ := (prime.prime.dvd_finsetProd_iff _).mp divides
    have neTwo := Finset.ne_of_mem_erase hr
    have mem := Finset.mem_of_mem_erase hr
    by_cases self : r = 65537
    · subst r
      have positive := prime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors mem)
      have own : 65537 ∣ 65537 ^ n.factorization 65537 := dvd_pow_self _ (by omega)
      have one : 65537 ∣ 1 := by simpa using Nat.dvd_sub hit own
      exact prime.not_dvd_one one
    · exact none r mem neTwo self hit
  apply seed
  rw [Nat.add_comm]
  exact ((prime.coprime_iff_not_dvd.mpr notProduct).pow_left 2).dvd_of_dvd_mul_left whole

private theorem simple_source_min {r : ℕ} (rp : r.Prime) (r2 : r ≠ 2)
    (source : 65537 ∣ r + 1) : 262147 ≤ r := by
  have even := even_iff_two_dvd.mp (rp.odd_of_ne_two r2).add_one
  have coprime : Nat.Coprime 2 65537 := Nat.coprime_two_left.mpr ⟨32768, by decide⟩
  have product := coprime.mul_dvd_of_dvd_of_dvd even source
  obtain ⟨k, hk⟩ := product
  have positive : 0 < k := Nat.pos_of_ne_zero (fun zero => by
    rw [zero, mul_zero] at hk
    exact Nat.succ_ne_zero r hk)
  have notOne : k ≠ 1 := by
    intro h
    have successor : r + 1 = 131074 := by simpa only [h, mul_one] using hk
    have eq : r = 131073 := Nat.succ.inj successor
    have impossible := (Nat.dvd_prime (eq ▸ rp)).mp (show 3 ∣ 131073 from ⟨43691, rfl⟩)
    norm_num at impossible
  have two : 2 ≤ k := Nat.succ_le_of_lt (lt_of_le_of_ne positive notOne.symm)
  exact Nat.le_of_succ_le_succ ((Nat.mul_le_mul_left (2 * 65537) two).trans hk.ge)

private theorem binary_exponent_divisibility {a : ℕ} (phase : a % 32 = 16)
    (divides : 65537 ∣ a / 16) : 1048592 ∣ a := by
  have multiple : a = 16 * (a / 16) := by
    clear divides
    omega
  obtain ⟨k, hk⟩ := divides
  refine ⟨k, ?_⟩
  calc
    a = 16 * (a / 16) := multiple
    _ = 16 * (65537 * k) := by rw [hk]
    _ = 1048592 * k := by rw [← mul_assoc, show (16 * 65537 : ℕ) = 1048592 by norm_num]

-- Two copies of the Fermat prime are supplied by the binary component.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → padicValNat 2 n % 32 = 16 → 65537 ∈ S → 65537 ^ 2 ∣ n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧ 55 ≤ q ∧ q % 42 = 13 ∧ 7 ∣ 1 + q ∧
      ∀ r ∈ n.primeFactors.erase q, ¬ 7 ∣ 1 + r ^ n.factorization r) →
    (∃ p ∈ n.primeFactors, p ∉ S ∧ n.factorization p = 1 ∧ 37 ≤ p ∧ p % 114 = 37 ∧ 19 ∣ 1 + p ∧
      ∀ r ∈ n.primeFactors.erase p, ¬ 19 ∣ 1 + r ^ n.factorization r) →
    1048592 ∣ padicValNat 2 n → 65537 ^ 2 ∣ 2 ^ padicValNat 2 n + 1 →
    padicValNat 2 n ≤ A

-- The extra factor comes from a simple odd prime.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → padicValNat 2 n % 32 = 16 → 65537 ∈ S → 65537 ^ 2 ∣ n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧ 55 ≤ q ∧ q % 42 = 13 ∧ 7 ∣ 1 + q ∧
      ∀ r ∈ n.primeFactors.erase q, ¬ 7 ∣ 1 + r ^ n.factorization r) →
    (∃ p ∈ n.primeFactors, p ∉ S ∧ n.factorization p = 1 ∧ 37 ≤ p ∧ p % 114 = 37 ∧ 19 ∣ 1 + p ∧
      ∀ r ∈ n.primeFactors.erase p, ¬ 19 ∣ 1 + r ^ n.factorization r) →
    ¬ 65537 ^ 2 ∣ 2 ^ padicValNat 2 n + 1 →
    (∃ r ∈ n.primeFactors, r ∉ S ∧ n.factorization r = 1 ∧ 262147 ≤ r ∧ 65537 ∣ r + 1) →
    padicValNat 2 n ≤ A

-- The extra factor comes from a different repeated prime.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → padicValNat 2 n % 32 = 16 → 65537 ∈ S → 65537 ^ 2 ∣ n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧ 55 ≤ q ∧ q % 42 = 13 ∧ 7 ∣ 1 + q ∧
      ∀ r ∈ n.primeFactors.erase q, ¬ 7 ∣ 1 + r ^ n.factorization r) →
    (∃ p ∈ n.primeFactors, p ∉ S ∧ n.factorization p = 1 ∧ 37 ≤ p ∧ p % 114 = 37 ∧ 19 ∣ 1 + p ∧
      ∀ r ∈ n.primeFactors.erase p, ¬ 19 ∣ 1 + r ^ n.factorization r) →
    ¬ 65537 ^ 2 ∣ 2 ^ padicValNat 2 n + 1 → 2 ≤ S.card →
    (∃ z ∈ S, z ≠ 65537 ∧ 65537 ∣ 1 + z ^ n.factorization z) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R1.H1 := by
  rintro ⟨A₁, bound₁⟩ ⟨A₂, bound₂⟩ ⟨A₃, bound₃⟩
  refine ⟨max A₁ (max A₂ A₃), ?_⟩
  intro n hn nonsquare S hS size budget minA phase fermatMem fermatSq h3 h5 h7 h19 h13 simple q p
  by_cases seed : 65537 ^ 2 ∣ 2 ^ padicValNat 2 n + 1
  · have largeDivisor := binary_exponent_divisibility phase ((seed_square_iff phase).mp seed)
    exact (bound₁ n hn nonsquare S hS size budget minA phase fermatMem fermatSq
      h3 h5 h7 h19 h13 simple q p largeDivisor seed).trans (le_max_left _ _)
  · have two : 2 ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, Nat.factorization_def n Nat.prime_two]
      exact (lt_of_lt_of_le (by decide : 0 < 16) minA).ne'
    obtain ⟨r, mem, r2, rFermat, divides⟩ := secondary_source hn two fermatSq seed
    by_cases repeated : r ∈ S
    · have twoCore : 2 ≤ S.card := by
        exact Finset.one_lt_card.mpr ⟨r, repeated, 65537, fermatMem, rFermat⟩
      exact (bound₃ n hn nonsquare S hS size budget minA phase fermatMem fermatSq
        h3 h5 h7 h19 h13 simple q p seed twoCore ⟨r, repeated, rFermat, divides⟩).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    · have rp := Nat.prime_of_mem_primeFactors mem
      have positive := rp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors mem)
      have exponent : n.factorization r = 1 := by
        by_contra unequal
        have two : 2 ≤ n.factorization r :=
          Nat.succ_le_of_lt (lt_of_le_of_ne positive (fun eq => unequal eq.symm))
        exact repeated ((hS r).mpr ⟨rp, r2, (rp.pow_dvd_iff_le_factorization hn.2.ne').mpr two⟩)
      have hit : 65537 ∣ r + 1 := by simpa [exponent, Nat.add_comm] using divides
      have lower := simple_source_min rp r2 hit
      exact (bound₂ n hn nonsquare S hS size budget minA phase fermatMem fermatSq
        h3 h5 h7 h19 h13 simple q p seed ⟨r, mem, repeated, exponent, lower, hit⟩).trans
        ((le_max_left _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1
