import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H3_R1

/-!
# The repeated prime 5 and a double supplier

At exponent two, the component 25 forces 13 to divide n. If 13 is simple,
its successor forces 7 into the repeated core. A component supplying 25
then has exact 5-adic valuation two and exhausts the 5-adic balance.
The other branch has exponent at least four.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R2.H3.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R2.H3.R1.H2
-- Credit: @kumagi

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H3_R1_H2_R1


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

private theorem component_forces_prime {n q r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (contains : q ∈ n.primeFactors) (prime : r.Prime) (odd : r ≠ 2)
    (divides : r ∣ 1 + q^n.factorization q) : r ∣ n := by
  have hit := divides.trans (Finset.dvd_prod_of_mem (fun p => 1 + p^n.factorization p) contains)
  rw [prod_eq_two_mul h] at hit
  exact (prime.dvd_mul.mp hit).resolve_left (fun two =>
    odd ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp two))

theorem paired_core_prime {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n)
    (five : n.factorization 5 = 2) (notSimpleSeven : n.factorization 7 ≠ 1) :
    13 ∣ n ∧ (13 ∈ S ∨ 7 ∈ S) := by
  have mem5 : 5 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, five]
    decide
  have thirteen : 13 ∣ n := component_forces_prime h mem5 (by norm_num) (by decide)
    (by rw [five]; decide)
  refine ⟨thirteen, ?_⟩
  by_cases repeated : 13 ∈ S
  · exact Or.inl repeated
  have prime13 : Nat.Prime 13 := by norm_num
  have nz := h.2.ne'
  have mem13 := Nat.mem_primeFactors.mpr ⟨prime13, thirteen, nz⟩
  have positive13 := prime13.factorization_pos_of_dvd nz thirteen
  have simple13 : n.factorization 13 = 1 := by
    by_contra unequal
    exact repeated ((hS 13).mpr ⟨prime13, by decide,
      (prime13.pow_dvd_iff_le_factorization nz).mpr (by omega)⟩)
  have prime7 : Nat.Prime 7 := by norm_num
  have seven : 7 ∣ n := component_forces_prime h mem13 prime7 (by decide)
    (by rw [simple13]; decide)
  have positive7 := prime7.factorization_pos_of_dvd nz seven
  exact Or.inr ((hS 7).mpr ⟨prime7, by decide, (prime7.pow_dvd_iff_le_factorization nz).mpr (by omega)⟩)

theorem unique_five_supplier {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (five : n.factorization 5 = 2) (contains : q ∈ n.primeFactors)
    (twice : 5^2 ∣ 1 + q^n.factorization q) :
    (1 + q^n.factorization q).factorization 5 = 2 ∧
      ∀ r ∈ n.primeFactors.erase q, ¬ 5 ∣ 1 + r^n.factorization r := by
  let f := fun p : ℕ => 1 + p^n.factorization p
  have nonzero (p : ℕ) : f p ≠ 0 := by dsimp [f]; positivity
  have sum : ∑ p ∈ n.primeFactors, (f p).factorization 5 = 2 := by
    rw [← Nat.factorization_prod_apply (fun p _ => nonzero p)]
    change ((∏ p ∈ n.primeFactors, (1 + p^n.factorization p))).factorization 5 = 2
    rw [prod_eq_two_mul h, Nat.factorization_mul (by decide) h.2.ne', Finsupp.add_apply,
      Nat.prime_two.factorization]
    simp [five]
  have split := Finset.sum_erase_add _ (fun p => (f p).factorization 5) contains
  have prime : Nat.Prime 5 := by norm_num
  have two : 2 ≤ (f q).factorization 5 := (prime.pow_dvd_iff_le_factorization (nonzero q)).mp twice
  have rest : ∑ p ∈ n.primeFactors.erase q, (f p).factorization 5 = 0 := by omega
  refine ⟨by change (f q).factorization 5 = 2; omega, ?_⟩
  intro r member divides
  have lower := prime.factorization_pos_of_dvd (nonzero r) divides
  have upper := Finset.single_le_sum (f := fun p => (f p).factorization 5)
    (fun p _ => Nat.zero_le _) member
  omega

theorem double_five_of_residue {q e : ℕ}
    (residue : (q % 25 = 24 ∧ e % 2 = 1) ∨ ((q % 25 = 7 ∨ q % 25 = 18) ∧ e % 4 = 2)) :
    5^2 ∣ 1 + q^e := by
  have power : (q : ZMod 25)^e = -1 := by
    rcases residue with ⟨modQ, modE⟩ | ⟨modQ, modE⟩
    · have oddE : Odd e := Nat.odd_iff.mpr modE
      have neg : (q : ZMod 25) = -1 := by
        rw [← ZMod.natCast_mod q 25, modQ]
        decide
      rw [neg, oddE.neg_one_pow]
    · have square : (q : ZMod 25)^2 = -1 := by
        rw [← ZMod.natCast_mod q 25]
        rcases modQ with mod7 | mod18 <;> rw [‹q % 25 = _›] <;> decide
      have split : e = 2*(e/2) := by omega
      have oddHalf : Odd (e/2) := ⟨e/4, by omega⟩
      calc
        _ = (q : ZMod 25)^(2*(e/2)) := congrArg ((q : ZMod 25) ^ ·) split
        _ = -1 := by rw [pow_mul, square, oddHalf.neg_one_pow]
  apply (ZMod.natCast_eq_zero_iff (1 + q^e) 25).mp
  push_cast
  rw [power]
  ring

private theorem at_least_four {e : ℕ} (low : 2 ≤ e) (even : e % 2 = 0)
    (different : e ≠ 2) : 4 ≤ e := by omega

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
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
    n.factorization 5 = 2 → 13 ∣ n → (13 ∈ S ∨ 7 ∈ S) →
    (∃ q ∈ S,
      ((q % 25 = 24 ∧ n.factorization q % 2 = 1) ∨
        ((q % 25 = 7 ∨ q % 25 = 18) ∧ n.factorization q % 4 = 2)) ∧
      (1 + q ^ n.factorization q).factorization 5 = 2 ∧
      ∀ r ∈ n.primeFactors.erase q, ¬ 5 ∣ 1 + r ^ n.factorization r) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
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
    4 ≤ n.factorization 5 →
    (∃ q ∈ S, (q % 25 = 24 ∧ n.factorization q % 2 = 1) ∨
      ((q % 25 = 7 ∨ q % 25 = 18) ∧ n.factorization q % 4 = 2)) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H3_R1.H2 := by

  rintro ⟨A₁, bound₁⟩ ⟨A₂, bound₂⟩
  refine ⟨max A₁ A₂, ?_⟩
  intro n hn S hS cardLow noThree phase minA simple even card sources binaryOrder
    twoSources h257 h65537 h641 h274177 successors257 successors65537 successors641
    fiveMem notSimpleSeven witness
  by_cases small : n.factorization 5 = 2
  · obtain ⟨q, member, residue⟩ := witness
    obtain ⟨qPrime, _, sqDvd⟩ := (hS q).mp member
    have qDvd : q ∣ n := (dvd_pow_self q (by decide : 2 ≠ 0)).trans sqDvd
    have qMem := Nat.mem_primeFactors.mpr ⟨qPrime, qDvd, hn.2.ne'⟩
    obtain ⟨h13, paired⟩ := paired_core_prime hn hS small notSimpleSeven
    obtain ⟨exactTwo, unique⟩ := unique_five_supplier hn small qMem (double_five_of_residue residue)
    exact (bound₁ n hn S hS cardLow noThree phase minA simple even card sources binaryOrder
      twoSources h257 h65537 h641 h274177 successors257 successors65537 successors641
      fiveMem notSimpleSeven small h13 paired ⟨q, member, residue, exactTwo, unique⟩).trans
      (le_max_left _ _)
  · obtain ⟨fivePrime, _, sqDvd⟩ := (hS 5).mp fiveMem
    have fiveDvd : 5 ∣ n := (dvd_pow_self 5 (by decide : 2 ≠ 0)).trans sqDvd
    have primeMem := Nat.mem_primeFactors.mpr ⟨fivePrime, fiveDvd, hn.2.ne'⟩
    have low := (fivePrime.pow_dvd_iff_le_factorization hn.2.ne').mp sqDvd
    have big := at_least_four low (even 5 primeMem (by decide)) small
    exact (bound₂ n hn S hS cardLow noThree phase minA simple even card sources binaryOrder
      twoSources h257 h65537 h641 h274177 successors257 successors65537 successors641
      fiveMem notSimpleSeven big witness).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H3_R1_H2_R1
