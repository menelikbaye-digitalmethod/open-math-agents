import OMAReductions.R_oeis_a391055_R1
import Mathlib

namespace OMA.R_oeis_a391055_R1_H2_R1

open Finset Filter OMA.S_oeis_a391055

def H1 : Prop := ∀ period minimum : ℕ, 8 < period → minimum.Prime → 2 < minimum →
  minimum ≤ 4 ^ period → (∃ halfProduct : ℕ, ¬ 3 ∣ halfProduct ∧
    3 ^ period < 2 ^ period * halfProduct ∧
    2 ^ period * halfProduct * minimum ^ period ≤ (3 * minimum + 1) ^ period) →
  (∀ index < period, minimum ≤ f^[index] minimum) → f^[period] minimum ≠ minimum

def H2 : Prop := ∀ prime : ℕ, prime.Prime → prime % 3 = 2 →
  ¬ Tendsto (fun index : ℕ => f^[index] prime) atTop atTop

theorem orbit_prime {start : ℕ} (primality : start.Prime) (index : ℕ) : (f^[index] start).Prime := by
  induction index with
  | zero => exact primality
  | succ index ih =>
    rw [Function.iterate_succ_apply']
    have positive := ih.pos
    exact (OMA.R_oeis_a391055_R1.gpf_spec (3 * f^[index] start + 1) (by omega)).1

theorem cycle_arithmetic {minimum period : ℕ} (primality : minimum.Prime) (large : 2 < minimum)
    (positive : 0 < period) (least : ∀ index : ℕ, minimum ≤ f^[index] minimum)
    (closed : f^[period] minimum = minimum) : ∃ halfProduct : ℕ, ¬ 3 ∣ halfProduct ∧
      3 ^ period < 2 ^ period * halfProduct ∧
      2 ^ period * halfProduct * minimum ^ period ≤ (3 * minimum + 1) ^ period := by
  let point (index : ℕ) := f^[index] minimum
  let cofactor (index : ℕ) := (3 * point index + 1) / point (index + 1)
  let half (index : ℕ) := cofactor index / 2
  let product (length : ℕ) := ∏ index ∈ range length, cofactor index
  have start : point 0 = minimum := rfl
  have finish : point period = minimum := closed
  have leastPoint (index : ℕ) : minimum ≤ point index := least index
  have oddPoint (index : ℕ) : point index % 2 = 1 := by
    have isPrime : (point index).Prime := orbit_prime primality index
    exact isPrime.eq_two_or_odd.resolve_left (by have := leastPoint index; omega)
  have weight (index : ℕ) : cofactor index * point (index + 1) = 3 * point index + 1 := by
    apply Nat.div_mul_cancel
    have next : point (index + 1) = f (point index) := Function.iterate_succ_apply' f index minimum
    rw [next]
    exact (OMA.R_oeis_a391055_R1.gpf_spec _ (by have := leastPoint index; omega)).2
  have double (index : ℕ) : 2 * half index = cofactor index := by
    apply Nat.mul_div_cancel'
    have divides : 2 ∣ cofactor index * point (index + 1) := by rw [weight]; have := oddPoint index; omega
    exact (Nat.prime_two.dvd_mul.mp divides).resolve_right (by have := oddPoint (index + 1); omega)
  have threeFree (index : ℕ) : ¬ 3 ∣ half index := by
    intro divides
    have factorDiv : 3 ∣ cofactor index := by rw [← double]; exact dvd_mul_of_dvd_right divides _
    have impossible := dvd_mul_of_dvd_left factorDiv (point (index + 1))
    rw [weight] at impossible
    omega
  have productFree (length : ℕ) : ¬ 3 ∣ ∏ index ∈ range length, half index := by
    induction length with
    | zero => norm_num
    | succ length ih => rw [prod_range_succ, Nat.prime_three.dvd_mul]; exact not_or_intro ih (threeFree length)
  have factorProduct : product period = 2 ^ period * ∏ index ∈ range period, half index := calc
    _ = ∏ index ∈ range period, 2 * half index := prod_congr rfl (fun index _ => (double index).symm)
    _ = _ := by rw [prod_mul_distrib]; simp
  have prodPositive (length : ℕ) : 0 < product length := by
    apply prod_pos
    intro index _
    by_contra! empty
    have eq := weight index
    rw [show cofactor index = 0 by omega, zero_mul] at eq
    omega
  have step (length : ℕ) : product (length + 1) * point (length + 1) =
      product length * (3 * point length + 1) := by
    dsimp only [product]; rw [prod_range_succ, mul_assoc, weight]
  have lower (length : ℕ) : 3 ^ length * minimum ≤ product length * point length := by
    induction length with
    | zero => simp [product, start]
    | succ length ih =>
      calc
        _ = 3 * (3 ^ length * minimum) := by rw [pow_succ]; ring
        _ ≤ 3 * (product length * point length) := Nat.mul_le_mul_left 3 ih
        _ ≤ product (length + 1) * point (length + 1) := by rw [step]; nlinarith
  have strict : 3 ^ period < product period := by
    obtain ⟨previous, eq⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
    apply (Nat.mul_lt_mul_right primality.pos).mp
    calc
      _ = 3 * (3 ^ previous * minimum) := by rw [eq, pow_succ]; ring
      _ ≤ 3 * (product previous * point previous) := Nat.mul_le_mul_left 3 (lower previous)
      _ < product previous * (3 * point previous + 1) := by nlinarith only [prodPositive previous]
      _ = product period * minimum := by rw [← step, show previous + 1 = period by omega, finish]
  have upper (length : ℕ) : product length * point length * minimum ^ length ≤
      minimum * (3 * minimum + 1) ^ length := by
    induction length with
    | zero => simp [product, start]
    | succ length ih =>
      have localBound : (3 * point length + 1) * minimum ≤ (3 * minimum + 1) * point length := by
        nlinarith only [leastPoint length]
      calc
        _ = (product length * minimum ^ length) * ((3 * point length + 1) * minimum) := by
          rw [step, pow_succ]; ring
        _ ≤ (product length * minimum ^ length) * ((3 * minimum + 1) * point length) :=
          Nat.mul_le_mul_left _ localBound
        _ = (product length * point length * minimum ^ length) * (3 * minimum + 1) := by ring
        _ ≤ (minimum * (3 * minimum + 1) ^ length) * (3 * minimum + 1) := Nat.mul_le_mul_right _ ih
        _ = _ := by rw [pow_succ]; ring
  refine ⟨_, productFree period, factorProduct ▸ strict, ?_⟩
  rw [← factorProduct]
  apply Nat.le_of_mul_le_mul_left (c := minimum) _ primality.pos
  simpa only [finish, mul_left_comm, mul_comm, mul_assoc] using upper period

private theorem power_margin (minimum : ℕ) (positive : 0 < minimum) (length : ℕ) :
    (3 * minimum + 1) ^ (length + 1) ≤
    (3 * minimum) ^ (length + 1) + 4 ^ (length + 1) * minimum ^ length := by
  induction length with
  | zero => simp
  | succ length ih =>
    have crude := Nat.pow_le_pow_left (show 3 * minimum + 1 ≤ 4 * minimum by omega) (length + 1)
    rw [mul_pow] at crude
    calc
      _ = 3 * minimum * (3 * minimum + 1) ^ (length + 1) + (3 * minimum + 1) ^ (length + 1) := by
        rw [pow_succ (3 * minimum + 1) (length + 1)]; ring
      _ ≤ 3 * minimum * ((3 * minimum) ^ (length + 1) + 4 ^ (length + 1) * minimum ^ length) +
          4 ^ (length + 1) * minimum ^ (length + 1) := Nat.add_le_add (Nat.mul_le_mul_left _ ih) crude
      _ = _ := by simp only [pow_succ]; ring

theorem finite_minimum {period minimum product : ℕ} (periodPos : 0 < period) (minimumPos : 0 < minimum)
    (lower : 3 ^ period < product) (upper : product * minimum ^ period ≤ (3 * minimum + 1) ^ period) :
    minimum ≤ 4 ^ period := by
  obtain ⟨previous, rfl⟩ := Nat.exists_eq_succ_of_ne_zero periodPos.ne'
  have bounds : 3 ^ (previous + 1) * minimum ^ (previous + 1) + minimum ^ (previous + 1) ≤
      3 ^ (previous + 1) * minimum ^ (previous + 1) + 4 ^ (previous + 1) * minimum ^ previous := calc
    _ = (3 ^ (previous + 1) + 1) * minimum ^ (previous + 1) := by ring
    _ ≤ product * minimum ^ (previous + 1) := Nat.mul_le_mul_right _ lower
    _ ≤ _ := upper.trans (by simpa only [mul_pow] using power_margin minimum minimumPos previous)
  have cancelled := Nat.le_of_add_le_add_left bounds
  rw [pow_succ minimum previous, mul_comm (minimum ^ previous) minimum] at cancelled
  exact Nat.le_of_mul_le_mul_right cancelled (pow_pos minimumPos _)

theorem ratio_transfer {period minimum cutoff product : ℕ} (positive : 0 < minimum)
    (below : cutoff ≤ minimum) (upper : product * minimum ^ period ≤ (3 * minimum + 1) ^ period) :
    product * cutoff ^ period ≤ (3 * cutoff + 1) ^ period := by
  have ratio : (3 * minimum + 1) * cutoff ≤ (3 * cutoff + 1) * minimum := by nlinarith only [below]
  have comparison := Nat.pow_le_pow_left ratio period
  rw [mul_pow, mul_pow] at comparison
  apply Nat.le_of_mul_le_mul_right (c := minimum ^ period) _ (pow_pos positive _)
  calc
    _ = (product * minimum ^ period) * cutoff ^ period := by ring
    _ ≤ (3 * minimum + 1) ^ period * cutoff ^ period := Nat.mul_le_mul_right _ upper
    _ ≤ _ := comparison

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem low_prime_descent : ∀ prime : Fin 186, prime.val.Prime → 2 < prime.val →
    ∃ index : Fin 8, f^[index.val] prime.val < prime.val := by
  have trial : f = (fun value : ℕ => ((range (3 * value + 2)).filter
      (fun divisor => divisor ∣ 3 * value + 1 ∧ divisor.Prime)).sup id) := by
    funext value
    change (3 * value + 1).primeFactors.sup id = _
    congr 1
    ext divisor
    simp only [Nat.mem_primeFactors, mem_filter, mem_range]
    constructor
    · rintro ⟨isPrime, divides, nz⟩
      have bound := Nat.le_of_dvd (show 0 < 3 * value + 1 by omega) divides
      exact ⟨by omega, divides, isPrime⟩
    · rintro ⟨_, divides, isPrime⟩; exact ⟨isPrime, divides, by omega⟩
  rw [trial]
  decide

theorem cycle_longer_than_eight {minimum period halfProduct : ℕ} (primality : minimum.Prime)
    (large : 2 < minimum) (positive : 0 < period) (least : ∀ index : ℕ, minimum ≤ f^[index] minimum)
    (lower : 3 ^ period < 2 ^ period * halfProduct)
    (upper : 2 ^ period * halfProduct * minimum ^ period ≤ (3 * minimum + 1) ^ period) : 8 < period := by
  by_contra! short
  have small : minimum < 186 := by
    by_contra! high
    have test := ratio_transfer primality.pos high upper
    interval_cases period <;> norm_num at lower test <;> omega
  obtain ⟨index, descends⟩ := low_prime_descent ⟨minimum, small⟩ primality large
  exact (not_lt_of_ge (least index.val)) descends

theorem prime_reaches (noCycles : H1) (noEscape : H2) {prime : ℕ} (primality : prime.Prime)
    (residue : prime % 3 = 2) : ∃ index : ℕ, f^[index] prime = 2 := by
  classical
  by_contra! avoids
  have repetition : ¬ Function.Injective (fun index : ℕ => f^[index] prime) :=
    fun injection => noEscape prime primality residue injection.nat_tendsto_atTop
  obtain ⟨first, second, same, different⟩ := Function.not_injective_iff.mp repetition
  have periodic : ∃ offset period : ℕ, 0 < period ∧ f^[period] (f^[offset] prime) = f^[offset] prime := by
    rcases lt_or_gt_of_ne different with earlier | later
    · refine ⟨first, second - first, by omega, ?_⟩
      rw [← Function.iterate_add_apply, show second - first + first = second by omega]
      exact same.symm
    · refine ⟨second, first - second, by omega, ?_⟩
      rw [← Function.iterate_add_apply, show first - second + second = first by omega]
      exact same
  obtain ⟨offset, period, positive, returns⟩ := periodic
  let base := f^[offset] prime
  have occurs : ∃ candidate : ℕ, ∃ index : ℕ, f^[index] base = candidate := ⟨base, 0, rfl⟩
  let minimum := Nat.find occurs
  obtain ⟨whenMin, found⟩ : ∃ index : ℕ, f^[index] base = minimum := Nat.find_spec occurs
  have minPrime : minimum.Prime := found ▸ orbit_prime (orbit_prime primality offset) whenMin
  have large : 2 < minimum := by
    have notTwo : minimum ≠ 2 := by
      intro equal
      apply avoids (whenMin + offset)
      rw [Function.iterate_add_apply]
      exact found.trans equal
    have lower := minPrime.two_le
    omega
  have least (index : ℕ) : minimum ≤ f^[index] minimum := by
    apply Nat.find_min' occurs
    exact ⟨index + whenMin, by rw [Function.iterate_add_apply, found]⟩
  have closed : f^[period] minimum = minimum := calc
    _ = f^[period] (f^[whenMin] base) := by rw [found]
    _ = f^[period + whenMin] base := (Function.iterate_add_apply f period whenMin base).symm
    _ = f^[whenMin + period] base := by rw [Nat.add_comm period whenMin]
    _ = f^[whenMin] (f^[period] base) := Function.iterate_add_apply f whenMin period base
    _ = minimum := by rw [show f^[period] base = base from returns, found]
  obtain ⟨halfProduct, free, lower, upper⟩ := cycle_arithmetic minPrime large positive least closed
  have long := cycle_longer_than_eight minPrime large positive least lower upper
  exact noCycles period minimum long minPrime large (finite_minimum positive minPrime.pos lower upper)
    ⟨halfProduct, free, lower, upper⟩ (fun index _ => least index) closed

theorem main : H1 → H2 → OMA.R_oeis_a391055_R1.H2 := by
  intro noCycles noEscape start _ oddStart primality
  let prime := (3 * start + 1) / 2
  have factorization : 3 * start + 1 = 2 * prime := by dsimp [prime]; omega
  have residue : prime % 3 = 2 := by omega
  have first : f start = prime := by
    change (3 * start + 1).primeFactors.sup id = prime
    rw [factorization, Nat.primeFactors_mul (by decide) primality.ne_zero,
        Nat.prime_two.primeFactors, primality.primeFactors]
    simp [prime, primality.two_le]
  obtain ⟨index, reaches⟩ := prime_reaches noCycles noEscape primality residue
  exact ⟨index + 1, by rw [Function.iterate_succ_apply, first]; exact reaches⟩

end OMA.R_oeis_a391055_R1_H2_R1
