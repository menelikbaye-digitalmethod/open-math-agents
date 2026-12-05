import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2

-- uses note #300045
-- uses note #302627

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H4_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts three_dvd_two_pow_add_one)

/-- The binary factor spends at least one of the eight powers of three. -/
private theorem shift_budget {d : ℕ} {T : Finset ℕ} (odd : Odd d)
    (prime : ∀ r ∈ T, r.Prime ∧ 3 < r)
    (balance : (2^d + 1) * (∏ r ∈ T, (r + 1)) = 2^(d-12) * 3^8 * (∏ r ∈ T, r)) :
    (∑ r ∈ T, (r+1).factorization 3) ≤ 7 := by
  have nonzero : (∏ r ∈ T, r) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r hr => (prime r hr).1.ne_zero
  have shifts_nonzero : (∏ r ∈ T, (r+1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r _ => Nat.succ_ne_zero r
  have no_three : ¬ 3 ∣ ∏ r ∈ T, r := by
    intro dvd
    obtain ⟨r, hr, rd⟩ := Nat.prime_three.prime.exists_mem_finset_dvd dvd
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (prime r hr).1).mp rd
    exact (prime r hr).2.ne eq
  have no_three_in_two : ¬ 3 ∣ 2^(d-12) :=
    fun dvd => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow dvd)
  have val := congrArg (fun x : ℕ => x.factorization 3) balance
  rw [Nat.factorization_mul (by positivity) shifts_nonzero, Finsupp.add_apply,
    Nat.factorization_prod_apply (fun r _ => Nat.succ_ne_zero r),
    Nat.factorization_mul (by positivity) nonzero, Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd no_three,
    Nat.factorization_eq_zero_of_not_dvd no_three_in_two,
    Nat.factorization_pow_self Nat.prime_three] at val
  have paid := Nat.prime_three.factorization_pos_of_dvd (n := 2^d+1) (by positivity)
    (three_dvd_two_pow_add_one (Nat.odd_iff.mp odd))
  change (2^d+1).factorization 3 + (∑ r ∈ T, (r+1).factorization 3) = 0 + 8 + 0 at val
  omega

/-- The balance puts the ratio of the shift and support products in a strict dyadic window. -/
private theorem weight_window {d e P Q : ℕ} (large : 12 ≤ d) (cut : e < d) (pos : 0 < P)
    (balance : (2^d+1)*P = 2^(d-12)*6561*Q) :
    4096*P < 6561*Q ∧ 6561*2^e*Q < 4096*(2^e+1)*P := by
  have scale : 2^(d-12)*4096 = (2:ℕ)^d := by
    change (2:ℕ)^(d-12)*2^12 = 2^d
    rw [← pow_add, Nat.sub_add_cancel large]
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a := 2^(d-12))
    rw [← mul_assoc, scale, ← mul_assoc, ← balance]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) pos
  · apply Nat.lt_of_mul_lt_mul_left (a := 2^(d-12))
    calc
      2^(d-12)*(6561*2^e*Q) = 2^e*((2^d+1)*P) := by rw [balance]; ring
      _ < 2^d*(2^e+1)*P := by
        have powers : (2:ℕ)^e < 2^d := Nat.pow_lt_pow_right (by decide) cut
        rw [← mul_assoc]
        apply Nat.mul_lt_mul_of_pos_right _ pos
        rw [mul_add, mul_add, mul_one, mul_one, mul_comm (2^d) (2^e)]
        exact Nat.add_lt_add_left powers _
      _ = 2^(d-12)*(4096*(2^e+1)*P) := by rw [← scale]; ring

/-- After removing the four prescribed primes, two powers of three have been spent. -/
private theorem four_shifts :
    (∑ r ∈ ({5,11,19,31} : Finset ℕ), (r+1).factorization 3) = 2 := by
  have single {n : ℕ} (nz : n ≠ 0) (nd : ¬ 3 ∣ n) : (3*n).factorization 3 = 1 := by
    rw [Nat.factorization_mul (by decide) nz, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_three, Nat.factorization_eq_zero_of_not_dvd nd]
  have h6 : (6 : ℕ).factorization 3 = 1 := single (n := 2) (by decide) (by decide)
  have h12 : (12 : ℕ).factorization 3 = 1 := single (n := 4) (by decide) (by decide)
  have h20 : (20 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  have h32 : (32 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  have s5 : 5 ∉ ({11,19,31} : Finset ℕ) := by decide
  have s11 : 11 ∉ ({19,31} : Finset ℕ) := by decide
  have s19 : 19 ∉ ({31} : Finset ℕ) := by decide
  rw [Finset.sum_insert s5, Finset.sum_insert s11, Finset.sum_insert s19, Finset.sum_singleton]
  change (6 : ℕ).factorization 3 + ((12 : ℕ).factorization 3 +
    ((20 : ℕ).factorization 3 + (32 : ℕ).factorization 3)) = 2
  rw [h6, h12, h20, h32]

/-- Exclude supports missing at least one of the four small primes using the wider window. -/
def H1 : Prop :=
  ∀ T : Finset ℕ, ¬ ({5,11,19,31} : Finset ℕ) ⊆ T →
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (∀ p : ℕ, p.Prime → 3 < p → ∀ r ∈ T, p ∣ r+1 → p ∈ T) →
    (∀ p ∈ T, ∀ r ∈ T, ∀ s ∈ T, p ∣ r+1 → p ∣ s+1 → r = s) →
    (∀ p ∈ T, ∀ r ∈ T, ¬ p*p ∣ r+1) →
    (∑ r ∈ T, (r+1).factorization 3) ≤ 7 →
    4096*(∏ r ∈ T, (r+1)) < 6561*(∏ r ∈ T, r) →
    6561*2^96*(∏ r ∈ T, r) < 4096*(2^96+1)*(∏ r ∈ T, (r+1)) →
    False

/-- With the four primes present, exclude the residual weight using five available threes. -/
def H2 : Prop :=
  ∀ T : Finset ℕ, ({5,11,19,31} : Finset ℕ) ⊆ T → 29 ∉ T →
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (∀ p : ℕ, p.Prime → 3 < p → ∀ r ∈ T, p ∣ r+1 → p ∈ T) →
    (∀ p ∈ T, ∀ r ∈ T, ∀ s ∈ T, p ∣ r+1 → p ∣ s+1 → r = s) →
    (∀ p ∈ T, ∀ r ∈ T, ¬ p*p ∣ r+1) →
    let U := T \ ({5,11,19,31} : Finset ℕ)
    (∑ r ∈ U, (r+1).factorization 3) ≤ 5 →
    4194304*(∏ r ∈ U, (r+1)) < 4723191*(∏ r ∈ U, r) →
    4723191*2^180*(∏ r ∈ U, r) < 4194304*(2^180+1)*(∏ r ∈ U, (r+1)) →
    False

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2.H4 := by
  classical
  intro missing present
  refine ⟨180, ?_⟩
  intro d large odd _ T allowed balance
  by_contra outside
  have d180 : 180 < d := by omega
  have prime (r : ℕ) (hr : r ∈ T) : r.Prime ∧ 3 < r := ⟨(allowed r hr).1, (allowed r hr).2.1⟩
  have fixed (p : ℕ) (hp : p.Prime) (dvd : p ∣ 2^(d-12)*3^8) : p ∈ ({2,3} : Finset ℕ) := by
    rcases hp.dvd_mul.mp dvd with left | right
    · have eq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow left)
      simp [eq]
    · have eq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow right)
      simp [eq]
  have padded : (2^0+1)*(2^d+1)*(∏ r ∈ T, (r+1)) =
      2^(0+1)*(2^(d-12)*3^8)*(∏ r ∈ T, r) := by
    linear_combination 2 * balance
  obtain ⟨closed, _, unique, _, _, square, _, _⟩ := facts
    (fun r hr => ⟨(allowed r hr).1, by have := (allowed r hr).2.1; omega⟩) fixed padded
  have ordinary (p : ℕ) (h : 3 < p) : p ∉ ({2,3} : Finset ℕ) := by
    simp
    omega
  have close (p : ℕ) (hp : p.Prime) (high : 3 < p) (r : ℕ) (hr : r ∈ T) (dvd : p ∣ r+1) :
      p ∈ T := closed p hp (by omega) (ordinary p high) r hr dvd
  have supplier (p : ℕ) (hp : p ∈ T) := unique p (prime p hp).1
    (by have := (prime p hp).2; omega) (ordinary p (prime p hp).2)
  have no_square (p : ℕ) (hp : p ∈ T) := square p (prime p hp).1
    (by have := (prime p hp).2; omega) (ordinary p (prime p hp).2)
  have budget := shift_budget odd prime balance
  have pos : 0 < ∏ r ∈ T, (r+1) :=
    Finset.prod_pos fun r _ => Nat.succ_pos r
  let A : Finset ℕ := {5,11,19,31}
  by_cases sub : A ⊆ T
  · have five : 5 ∈ T := sub (by decide)
    have nineteen : 19 ∈ T := sub (by decide)
    have no29 : 29 ∉ T := by
      intro h29
      have eq := supplier 5 five 19 nineteen 29 h29 (by decide : 5 ∣ 19+1) (by decide)
      omega
    let U := T \ A
    have sum_split :
        (∑ r ∈ U, (r+1).factorization 3) + 2 = ∑ r ∈ T, (r+1).factorization 3 := by
      rw [← four_shifts]
      exact Finset.sum_sdiff sub
    have remaining : (∑ r ∈ U, (r+1).factorization 3) ≤ 5 := by omega
    have shifts : (∏ r ∈ U, (r+1))*46080 = ∏ r ∈ T, (r+1) := by
      have value : (∏ r ∈ A, (r+1)) = 46080 := by decide
      rw [← value]
      exact Finset.prod_sdiff sub
    have primes : (∏ r ∈ U, r)*32395 = ∏ r ∈ T, r := by
      have value : (∏ r ∈ A, r) = 32395 := by decide
      rw [← value]
      exact Finset.prod_sdiff sub
    obtain ⟨upper, lower⟩ := weight_window (by omega) d180 pos balance
    rw [← shifts, ← primes] at upper lower
    refine present T sub no29 allowed close supplier no_square remaining ?_ ?_
    · apply Nat.lt_of_mul_lt_mul_left (a := 45)
      calc
        _ = 4096*((∏ r ∈ U, (r+1))*46080) := by ring
        _ < 6561*((∏ r ∈ U, r)*32395) := upper
        _ = _ := by ring
    · apply Nat.lt_of_mul_lt_mul_left (a := 45)
      calc
        _ = 6561*2^180*((∏ r ∈ U, r)*32395) := by ring
        _ < 4096*(2^180+1)*((∏ r ∈ U, (r+1))*46080) := lower
        _ = _ := by ring
  · have d96 : 96 < d := by omega
    obtain ⟨upper, lower⟩ := weight_window (by omega) d96 pos balance
    exact missing T sub allowed close supplier no_square budget upper lower

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H4_R2
