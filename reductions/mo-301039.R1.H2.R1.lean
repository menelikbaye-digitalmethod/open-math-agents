import OMAReductions.R_mo_301039_R1

namespace OMA.R_mo_301039_R1_H2_R1

open Nat (centralBinom)

private theorem binom_order_dvd {modulus left right : ℕ} (prime : modulus.Prime)
    (fits : Nat.centralBinom left + Nat.centralBinom right < modulus) :
    orderOf ((Nat.centralBinom left + Nat.centralBinom right : ℕ) : ZMod modulus) ∣ modulus - 1 := by
  let : Fact modulus.Prime := ⟨prime⟩
  apply orderOf_dvd_of_pow_eq_one
  apply ZMod.pow_card_sub_one_eq_one
  intro zero
  have divides := (ZMod.natCast_eq_zero_iff _ _).mp zero
  exact fits.not_ge (Nat.le_of_dvd (Nat.add_pos_left (Nat.centralBinom_pos _) _) divides)

private theorem divisors_twice_prime {value factor : ℕ} (prime : factor.Prime)
    (divides : value ∣ 2 * factor) : value = 1 ∨ value = 2 ∨ value = factor ∨ value = 2 * factor := by
  by_cases even : 2 ∣ value
  · obtain ⟨half, rfl⟩ := even
    have dividesHalf := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).1 divides
    rcases (Nat.dvd_prime prime).1 dividesHalf with unit | same
    · simp [unit]
    · simp [same]
  · have cop := (Nat.prime_two.coprime_iff_not_dvd.mpr even).symm
    rcases (Nat.dvd_prime prime).1 (cop.dvd_of_dvd_mul_left divides) with unit | same
    · exact Or.inl unit
    · exact Or.inr (Or.inr (Or.inl same))

private theorem order_two_endpoint {modulus value : ℕ} (prime : modulus.Prime)
    (fits : value < modulus) (ord : orderOf (value : ZMod modulus) = 2) : value + 1 = modulus := by
  let : Fact modulus.Prime := ⟨prime⟩
  have squared : (value : ZMod modulus) ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp (ord ▸ dvd_rfl)
  rcases sq_eq_one_iff.mp squared with pos | neg
  · rw [pos, orderOf_one] at ord
    omega
  · have zero : ((value + 1 : ℕ) : ZMod modulus) = 0 := by simp [Nat.cast_add, neg]
    have lower := Nat.le_of_dvd (Nat.succ_pos value) ((ZMod.natCast_eq_zero_iff _ _).mp zero)
    omega

private theorem binom_parity (index : ℕ) : Nat.centralBinom index = 1 ∨ 2 ∣ Nat.centralBinom index := by
  cases index with
  | zero => simp
  | succ previous => exact Or.inr (Nat.two_dvd_centralBinom_succ previous)

private theorem endpoint_primitive {modulus factor left right : ℕ} (prime : modulus.Prime)
    (subprime : factor.Prime) (odd : Odd factor) (shape : modulus = 2 * factor + 1)
    (endpoint : Nat.centralBinom left + Nat.centralBinom right + 1 = modulus) :
    ∃ first second : ℕ, Nat.centralBinom first + Nat.centralBinom second < modulus ∧
      orderOf ((Nat.centralBinom first + Nat.centralBinom second : ℕ) : ZMod modulus) = modulus - 1 := by
  let : Fact modulus.Prime := ⟨prime⟩
  obtain ⟨big, small, sorted, ends⟩ : ∃ big small : ℕ,
      Nat.centralBinom small ≤ Nat.centralBinom big ∧
      Nat.centralBinom big + Nat.centralBinom small + 1 = modulus := by
    rcases le_total (Nat.centralBinom right) (Nat.centralBinom left) with lo | hi
    · exact ⟨left, right, lo, endpoint⟩
    · exact ⟨right, left, hi, by omega⟩
  have factorLarge := subprime.two_le
  have positive := Nat.centralBinom_pos small
  have notUnit : 1 < Nat.centralBinom small := by
    rcases binom_parity big with unit | even <;> omega
  have strict : Nat.centralBinom small < Nat.centralBinom big := by
    obtain ⟨turn, hv⟩ := odd
    rcases binom_parity small with unit | even <;> omega
  by_contra noRoot
  have small_power (first second : ℕ) (inside : Nat.centralBinom first + Nat.centralBinom second + 1 < modulus) :
      ((Nat.centralBinom first + Nat.centralBinom second : ℕ) : ZMod modulus) ^ factor = 1 := by
    apply orderOf_dvd_iff_pow_eq_one.mp
    have divides := binom_order_dvd prime (show Nat.centralBinom first + Nat.centralBinom second < modulus by omega)
    rw [show modulus - 1 = 2 * factor by omega] at divides
    rcases divisors_twice_prime subprime divides with unit | two | sub | full
    · rw [unit]; exact one_dvd _
    · have tip := order_two_endpoint prime (show Nat.centralBinom first + Nat.centralBinom second < modulus by omega) two
      omega
    · rw [sub]
    · exact (noRoot ⟨first, second, by omega, by omega⟩).elim
  have twoPower : (2 : ZMod modulus) ^ factor = 1 := by
    simpa using small_power 0 0 (by simp; omega)
  have doublePower : ((2 : ZMod modulus) * (Nat.centralBinom small : ZMod modulus)) ^ factor = 1 := by
    simpa [two_mul] using small_power small small (by omega)
  have bottom : (Nat.centralBinom small : ZMod modulus) ^ factor = 1 := by
    rwa [mul_pow, twoPower, one_mul] at doublePower
  have upper : ((Nat.centralBinom big : ZMod modulus) + 1) ^ factor = 1 := by
    simpa using small_power big 0 (by simp; omega)
  have reflected : (Nat.centralBinom big : ZMod modulus) + 1 = -(Nat.centralBinom small : ZMod modulus) := by
    have zero : ((Nat.centralBinom big + Nat.centralBinom small + 1 : ℕ) : ZMod modulus) = 0 := by
      rw [ends]; exact ZMod.natCast_self modulus
    push_cast at zero
    linear_combination zero
  rw [reflected, odd.neg_pow, bottom] at upper
  have zero : (2 : ZMod modulus) = 0 := by linear_combination -upper
  have divides := (ZMod.natCast_eq_zero_iff 2 modulus).mp (by simpa using zero)
  have := Nat.le_of_dvd (by decide : 0 < 2) divides
  omega

private theorem comparable_prime_powers {base top first second : ℕ} (prime : base.Prime)
    (one : first ∣ base ^ top) (two : second ∣ base ^ top) : first ∣ second ∨ second ∣ first := by
  obtain ⟨low, _, rfl⟩ := (Nat.dvd_prime_pow prime).mp one
  obtain ⟨high, _, rfl⟩ := (Nat.dvd_prime_pow prime).mp two
  exact (le_total low high).imp (Nat.pow_dvd_pow base) (Nat.pow_dvd_pow base)

private theorem safe_directed {modulus factor left right third fourth : ℕ} (prime : modulus.Prime)
    (subprime : factor.Prime) (odd : Odd factor) (shape : modulus = 2 * factor + 1)
    (first : centralBinom left + centralBinom right < modulus)
    (second : centralBinom third + centralBinom fourth < modulus) :
    ∃ top bottom : ℕ, centralBinom top + centralBinom bottom < modulus ∧
      orderOf ((centralBinom left + centralBinom right : ℕ) : ZMod modulus) ∣
        orderOf ((centralBinom top + centralBinom bottom : ℕ) : ZMod modulus) ∧
      orderOf ((centralBinom third + centralBinom fourth : ℕ) : ZMod modulus) ∣
        orderOf ((centralBinom top + centralBinom bottom : ℕ) : ZMod modulus) := by
  by_cases root : ∃ top bottom : ℕ, centralBinom top + centralBinom bottom < modulus ∧
      orderOf ((centralBinom top + centralBinom bottom : ℕ) : ZMod modulus) = modulus - 1
  · obtain ⟨top, bottom, fits, full⟩ := root
    exact ⟨top, bottom, fits, full ▸ binom_order_dvd prime first, full ▸ binom_order_dvd prime second⟩
  have allSmall (big small : ℕ) (fits : centralBinom big + centralBinom small < modulus) :
      orderOf ((centralBinom big + centralBinom small : ℕ) : ZMod modulus) ∣ factor := by
    have divides := binom_order_dvd prime fits
    rw [show modulus - 1 = 2 * factor by omega] at divides
    rcases divisors_twice_prime subprime divides with unit | two | sub | full
    · rw [unit]; exact one_dvd _
    · exact (root (endpoint_primitive prime subprime odd shape (order_two_endpoint prime fits two))).elim
    · rw [sub]
    · exact (root ⟨big, small, fits, by omega⟩).elim
  have compare := comparable_prime_powers (top := 1) subprime
    (by simpa only [pow_one] using allSmall left right first) (by simpa only [pow_one] using allSmall third fourth second)
  rcases compare with lo | hi
  · exact ⟨third, fourth, second, lo, dvd_rfl⟩
  · exact ⟨left, right, first, dvd_rfl, hi⟩

def H1 : Prop := ∀ modulus : ℕ, modulus.Prime → 2 < modulus → ¬ ((modulus - 1) / 2).Prime →
  (∀ level : ℕ, modulus - 1 ≠ 2 ^ level) →
  let orders : Set ℕ := {value | ∃ left right : ℕ, centralBinom left + centralBinom right < modulus ∧
    orderOf ((centralBinom left + centralBinom right : ℕ) : ZMod modulus) = value}
  ∀ smaller ∈ orders, ∀ other ∈ orders, ∀ exponent : ℕ,
    2 ^ exponent ∣ other → ¬ 2 ^ exponent ∣ smaller → ∃ larger ∈ orders, smaller < larger

def H2 : Prop := ∀ modulus : ℕ, modulus.Prime → 2 < modulus → ¬ ((modulus - 1) / 2).Prime →
  (∀ level : ℕ, modulus - 1 ≠ 2 ^ level) →
  let orders : Set ℕ := {value | ∃ left right : ℕ, centralBinom left + centralBinom right < modulus ∧
    orderOf ((centralBinom left + centralBinom right : ℕ) : ZMod modulus) = value}
  ∀ smaller ∈ orders, ∀ other ∈ orders, ∀ testPrime exponent : ℕ, testPrime.Prime → testPrime ≠ 2 →
    testPrime ^ exponent ∣ other → ¬ testPrime ^ exponent ∣ smaller → ∃ larger ∈ orders, smaller < larger

theorem main : H1 → H2 → OMA.R_mo_301039_R1.H2 := by
  classical
  intro binary oddParts modulus prime neqTwo left right third fourth first second
  have large : 2 < modulus := lt_of_le_of_ne prime.two_le neqTwo.symm
  by_cases powers : ∃ level : ℕ, modulus - 1 = 2 ^ level
  · obtain ⟨level, form⟩ := powers
    have one := binom_order_dvd prime first
    have two := binom_order_dvd prime second
    rw [form] at one two
    rcases comparable_prime_powers Nat.prime_two one two with lo | hi
    · exact ⟨third, fourth, second, lo, dvd_rfl⟩
    · exact ⟨left, right, first, dvd_rfl, hi⟩
  let factor := (modulus - 1) / 2
  by_cases safe : factor.Prime
  · have oddPrime := prime.eq_two_or_odd.resolve_left neqTwo
    have form : modulus = 2 * factor + 1 := by dsimp [factor]; omega
    have neq : factor ≠ 2 := by
      intro two
      exact powers ⟨2, by omega⟩
    exact safe_directed prime safe (safe.odd_of_ne_two neq) form first second
  have noPower : ∀ level : ℕ, modulus - 1 ≠ 2 ^ level := not_exists.mp powers
  let orders : Set ℕ := {value | ∃ low high : ℕ, centralBinom low + centralBinom high < modulus ∧
    orderOf ((centralBinom low + centralBinom high : ℕ) : ZMod modulus) = value}
  let candidates := (Finset.range modulus).filter (fun value => value ∈ orders)
  have listed {value : ℕ} (mem : value ∈ orders) : value ∈ candidates := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, mem⟩
    obtain ⟨low, high, fit, rfl⟩ := mem
    have bound := Nat.le_of_dvd (show 0 < modulus - 1 by omega) (binom_order_dvd prime fit)
    omega
  have firstIn : orderOf ((centralBinom left + centralBinom right : ℕ) : ZMod modulus) ∈ orders :=
    ⟨left, right, first, rfl⟩
  have secondIn : orderOf ((centralBinom third + centralBinom fourth : ℕ) : ZMod modulus) ∈ orders :=
    ⟨third, fourth, second, rfl⟩
  have has : candidates.Nonempty := ⟨_, listed firstIn⟩
  let best := candidates.max' has
  have atMax : best ∈ candidates := candidates.max'_mem has
  have bestIn : best ∈ orders := (Finset.mem_filter.mp atMax).2
  have all {value : ℕ} (mem : value ∈ orders) : value ∣ best := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd best value).2
    intro testPrime exponent isPrime witnessed
    by_contra missing
    have more : ∃ larger ∈ orders, best < larger := by
      by_cases isTwo : testPrime = 2
      · subst testPrime
        exact binary modulus prime large safe noPower best bestIn value mem exponent witnessed missing
      · exact oddParts modulus prime large safe noPower best bestIn value mem testPrime exponent isPrime isTwo witnessed missing
    obtain ⟨larger, valid, growth⟩ := more
    exact growth.not_ge (Finset.le_max' candidates larger (listed valid))
  obtain ⟨top, bottom, fit, attained⟩ := bestIn
  exact ⟨top, bottom, fit, attained ▸ all firstIn, attained ▸ all secondIn⟩

end OMA.R_mo_301039_R1_H2_R1
