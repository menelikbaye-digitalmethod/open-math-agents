-- Credit: @zhibuzhibu
import OMAStatements.S_oeis_a368916

open Filter
open scoped BigOperators Topology

namespace OMA.Work

open OMA.S_oeis_a368916

noncomputable abbrev primorial := OMA.S_oeis_a368916.primorial

theorem primeAt_prime (index : ℕ) : (primeAt index).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime index

theorem primeAt_two_le (index : ℕ) : 2 ≤ primeAt index :=
  (primeAt_prime index).two_le

theorem primeAt_pos (index : ℕ) : 0 < primeAt index :=
  (primeAt_prime index).pos

theorem primeAt_strictMono : StrictMono primeAt :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

theorem primorial_zero : primorial 0 = 1 := by
  simp [primorial, OMA.S_oeis_a368916.primorial]

theorem primorial_succ (index : ℕ) :
    primorial (index + 1) = primorial index * primeAt index := by
  simp [primorial, OMA.S_oeis_a368916.primorial, Finset.prod_range_succ]

theorem primorial_pos (index : ℕ) : 0 < primorial index := by
  exact Finset.prod_pos fun entry _ => primeAt_pos entry

theorem two_pow_le_primorial (index : ℕ) : 2 ^ index ≤ primorial index := by
  induction index with
  | zero => simp [primorial_zero]
  | succ index inductionHypothesis =>
    rw [primorial_succ, pow_succ]
    exact Nat.mul_le_mul inductionHypothesis (primeAt_two_le index)

theorem primorial_dvd {lower upper : ℕ} (bound : lower ≤ upper) :
    primorial lower ∣ primorial upper := by
  induction upper, bound using Nat.le_induction with
  | base => exact dvd_rfl
  | succ upper bound inductionHypothesis =>
    rw [primorial_succ]
    exact dvd_mul_of_dvd_left inductionHypothesis _

theorem primorial_mono : Monotone primorial := by
  intro lower upper bound
  exact Nat.le_of_dvd (primorial_pos upper) (primorial_dvd bound)

noncomputable def digit (number index : ℕ) : ℕ :=
  number / primorial index % primeAt index

theorem digit_lt (number index : ℕ) : digit number index < primeAt index :=
  Nat.mod_lt _ (primeAt_pos index)

theorem digit_eq_zero_of_lt_primorial (number index : ℕ)
    (bound : number < primorial index) : digit number index = 0 := by
  simp [digit, Nat.div_eq_of_lt bound]

theorem digit_eq_zero_of_log2_lt (number index : ℕ)
    (bound : number.log2 < index) : digit number index = 0 := by
  apply digit_eq_zero_of_lt_primorial
  exact Nat.lt_log2_self.trans_le
    ((Nat.pow_le_pow_right (by decide : 0 < 2) bound).trans
      (two_pow_le_primorial index))

theorem digit_split (number index : ℕ) :
    number / primorial index * primorial index =
      digit number index * primorial index +
        number / primorial (index + 1) * primorial (index + 1) := by
  rw [primorial_succ, ← Nat.div_div_eq_div_mul]
  unfold digit
  have division := Nat.mod_add_div (number / primorial index) (primeAt index)
  nlinarith

theorem digit_reconstruct (number length : ℕ) :
    (∑ index ∈ Finset.range length, digit number index * primorial index) +
      number / primorial length * primorial length = number := by
  induction length with
  | zero => simp [primorial_zero]
  | succ length inductionHypothesis =>
    rw [Finset.sum_range_succ]
    have split := digit_split number length
    omega

theorem digit_injective (length left right : ℕ)
    (leftBound : left < primorial length) (rightBound : right < primorial length)
    (sameDigits : ∀ index < length, digit left index = digit right index) : left = right := by
  have sameSum :
      (∑ index ∈ Finset.range length, digit left index * primorial index) =
        ∑ index ∈ Finset.range length, digit right index * primorial index := by
    apply Finset.sum_congr rfl
    intro index membership
    rw [sameDigits index (Finset.mem_range.mp membership)]
  have leftReconstruct := digit_reconstruct left length
  have rightReconstruct := digit_reconstruct right length
  rw [Nat.div_eq_of_lt leftBound] at leftReconstruct
  rw [Nat.div_eq_of_lt rightBound] at rightReconstruct
  omega

theorem primeBaseExp_pos (number : ℕ) : 0 < primeBaseExp number := by
  exact Finset.prod_pos fun index _ => pow_pos (primeAt_pos index) _

theorem primeBaseExp_factorization (number index : ℕ) :
    (primeBaseExp number).factorization (primeAt index) = digit number index := by
  classical
  unfold primeBaseExp
  rw [Nat.factorization_prod_apply
    (fun entry _ => pow_ne_zero _ (primeAt_pos entry).ne')]
  simp_rw [(primeAt_prime _).factorization_pow]
  rw [Finset.sum_eq_single index]
  · simp [digit]
  · intro other _ different
    have primeDifferent : primeAt other ≠ primeAt index :=
      fun equality => different (primeAt_strictMono.injective equality)
    simp [primeDifferent]
  · intro outside
    have bound : number.log2 < index := by
      have : ¬ index < number.log2 + 1 := by
        simpa only [Finset.mem_range] using outside
      omega
    simp only [Finsupp.single_eq_same]
    exact digit_eq_zero_of_log2_lt number index bound

theorem primeBaseExp_factorization_lt (number prime : ℕ) (isPrime : prime.Prime) :
    (primeBaseExp number).factorization prime < prime := by
  obtain ⟨index, _, equality⟩ := Nat.exists_lt_card_nth_eq isPrime
  change primeAt index = prime at equality
  rw [← equality, primeBaseExp_factorization]
  exact digit_lt number index

theorem arithmeticDerivative_not_dvd_factorization_power
    (number prime : ℕ) (nonzero : number ≠ 0) (isPrime : prime.Prime)
    (divides : prime ∣ number) (exponentBound : number.factorization prime < prime) :
    ¬ prime ^ number.factorization prime ∣ arithmeticDerivative number := by
  classical
  have exponentPositive : 0 < number.factorization prime :=
    isPrime.factorization_pos_of_dvd nonzero divides
  have quotientPositive : 0 < number / prime :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero nonzero) divides) isPrime.pos
  have termPositive : 0 < number.factorization prime * (number / prime) :=
    Nat.mul_pos exponentPositive quotientPositive
  have termFactorization :
      (number.factorization prime * (number / prime)).factorization prime =
        number.factorization prime - 1 := by
    rw [Nat.factorization_mul exponentPositive.ne' quotientPositive.ne',
      Finsupp.add_apply, Nat.factorization_eq_zero_of_lt exponentBound,
      Nat.factorization_div divides, Finsupp.tsub_apply,
      isPrime.factorization_self, zero_add]
  have termNotDivisible :
      ¬ prime ^ number.factorization prime ∣
        number.factorization prime * (number / prime) := by
    rw [isPrime.pow_dvd_iff_le_factorization termPositive.ne', termFactorization]
    omega
  have restDivisible :
      prime ^ number.factorization prime ∣
        ∑ other ∈ number.factorization.support.erase prime,
          number.factorization other * (number / other) := by
    apply Finset.dvd_sum
    intro other membership
    obtain ⟨different, supportMember⟩ := Finset.mem_erase.mp membership
    have otherPrime : other.Prime := Nat.prime_of_mem_primeFactors supportMember
    have otherDivides : other ∣ number := Nat.dvd_of_mem_primeFactors supportMember
    have quotientNonzero : number / other ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero nonzero) otherDivides)
        otherPrime.pos).ne'
    have quotientFactorization :
        (number / other).factorization prime = number.factorization prime := by
      rw [Nat.factorization_div otherDivides, Finsupp.tsub_apply,
        otherPrime.factorization]
      simp [Ne.symm different]
    apply dvd_mul_of_dvd_right
    apply (isPrime.pow_dvd_iff_le_factorization quotientNonzero).mpr
    rw [quotientFactorization]
  have supportMember : prime ∈ number.factorization.support :=
    Finsupp.mem_support_iff.mpr exponentPositive.ne'
  intro bad
  apply termNotDivisible
  unfold arithmeticDerivative at bad
  rw [← Finset.sum_erase_add _ _ supportMember] at bad
  exact (Nat.dvd_add_iff_right restDivisible).mpr bad

theorem bad_prime_not_dvd (number prime : ℕ) (isPrime : prime.Prime)
    (bad : prime ^ prime ∣ arithmeticDerivative (primeBaseExp number)) :
    ¬ prime ∣ primeBaseExp number := by
  intro divides
  have exponentBound := primeBaseExp_factorization_lt number prime isPrime
  apply arithmeticDerivative_not_dvd_factorization_power (primeBaseExp number) prime
    (primeBaseExp_pos number).ne' isPrime divides exponentBound
  exact (pow_dvd_pow prime exponentBound.le).trans bad

theorem bad_prime_digit_zero (number index : ℕ)
    (bad : primeAt index ^ primeAt index ∣ arithmeticDerivative (primeBaseExp number)) :
    digit number index = 0 := by
  rw [← primeBaseExp_factorization]
  exact Nat.factorization_eq_zero_of_not_dvd
    (bad_prime_not_dvd number (primeAt index) (primeAt_prime index) bad)

theorem primeBaseExp_eq_prod (number length : ℕ) (bound : number < primorial length) :
    primeBaseExp number =
      ∏ index ∈ Finset.range length, primeAt index ^ digit number index := by
  classical
  change (∏ index ∈ Finset.range (number.log2 + 1), primeAt index ^ digit number index) = _
  rcases le_total (number.log2 + 1) length with short | long
  · apply Finset.prod_subset (Finset.range_mono short)
    intro index _ outside
    have high : number.log2 < index := by
      have : ¬ index < number.log2 + 1 := by simpa only [Finset.mem_range] using outside
      omega
    rw [digit_eq_zero_of_log2_lt number index high, pow_zero]
  · symm
    apply Finset.prod_subset (Finset.range_mono long)
    intro index _ outside
    have high : length ≤ index := by simpa only [Finset.mem_range, not_lt] using outside
    rw [digit_eq_zero_of_lt_primorial number index (bound.trans_le (primorial_mono high)),
      pow_zero]

theorem primeBaseExp_factorization_eq_sum (number length : ℕ)
    (bound : number < primorial length) :
    (primeBaseExp number).factorization =
      ∑ index ∈ Finset.range length, Finsupp.single (primeAt index) (digit number index) := by
  classical
  rw [primeBaseExp_eq_prod number length bound,
    Nat.factorization_prod (fun index _ => pow_ne_zero _ (primeAt_pos index).ne')]
  apply Finset.sum_congr rfl
  intro index _
  exact (primeAt_prime index).factorization_pow

theorem arithmeticDerivative_eq_sum (number length : ℕ)
    (bound : number < primorial length) :
    arithmeticDerivative (primeBaseExp number) =
      ∑ index ∈ Finset.range length,
        digit number index * (primeBaseExp number / primeAt index) := by
  classical
  change (primeBaseExp number).factorization.sum
    (fun prime exponent => exponent * (primeBaseExp number / prime)) = _
  rw [primeBaseExp_factorization_eq_sum number length bound,
    ← Finsupp.sum_finsetSum_index (fun _ => zero_mul _)
      (fun _ _ _ => add_mul _ _ _)]
  apply Finset.sum_congr rfl
  intro index _
  exact Finsupp.sum_single_index (zero_mul _)

theorem primeAt_dvd_primorial (index length : ℕ) (bound : index < length) :
    primeAt index ∣ primorial length :=
  Finset.dvd_prod_of_mem primeAt (Finset.mem_range.mpr bound)

noncomputable def scaledDerivative (number length : ℕ) : ℕ :=
  ∑ index ∈ Finset.range length, digit number index * (primorial length / primeAt index)

theorem scaledDerivative_identity (number length : ℕ)
    (bound : number < primorial length) :
    arithmeticDerivative (primeBaseExp number) * primorial length =
      primeBaseExp number * scaledDerivative number length := by
  classical
  rw [arithmeticDerivative_eq_sum number length bound, scaledDerivative,
    Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro index membership
  by_cases zeroDigit : digit number index = 0
  · simp [zeroDigit]
  · have dividesValue : primeAt index ∣ primeBaseExp number := by
      apply Nat.dvd_of_factorization_pos
      rw [primeBaseExp_factorization]
      exact zeroDigit
    have dividesRadix : primeAt index ∣ primorial length :=
      primeAt_dvd_primorial index length (Finset.mem_range.mp membership)
    have cross :
        primeBaseExp number / primeAt index * primorial length =
          primeBaseExp number * (primorial length / primeAt index) := by
      calc
        primeBaseExp number / primeAt index * primorial length =
            primeBaseExp number / primeAt index *
              ((primorial length / primeAt index) * primeAt index) := by
                rw [Nat.div_mul_cancel dividesRadix]
        _ = (primeBaseExp number / primeAt index * primeAt index) *
            (primorial length / primeAt index) := by ring
        _ = _ := by rw [Nat.div_mul_cancel dividesValue]
    calc
      digit number index * (primeBaseExp number / primeAt index) * primorial length =
          digit number index *
            (primeBaseExp number / primeAt index * primorial length) := by ring
      _ = digit number index *
          (primeBaseExp number * (primorial length / primeAt index)) := by rw [cross]
      _ = _ := by ring

theorem scaledDerivative_le (number length : ℕ) :
    scaledDerivative number length ≤ length * primorial length := by
  classical
  calc
    scaledDerivative number length ≤ ∑ _index ∈ Finset.range length, primorial length := by
      apply Finset.sum_le_sum
      intro index membership
      calc
        digit number index * (primorial length / primeAt index) ≤
            primeAt index * (primorial length / primeAt index) :=
          Nat.mul_le_mul_right _ (digit_lt number index).le
        _ = primorial length := by
          rw [Nat.mul_div_cancel' (primeAt_dvd_primorial index length
            (Finset.mem_range.mp membership))]
    _ = length * primorial length := by simp

theorem primorial_factorization (length index : ℕ) (bound : index < length) :
    (primorial length).factorization (primeAt index) = 1 := by
  classical
  change (∏ entry ∈ Finset.range length, primeAt entry).factorization (primeAt index) = 1
  rw [Nat.factorization_prod_apply (fun entry _ => (primeAt_pos entry).ne')]
  simp_rw [(primeAt_prime _).factorization]
  rw [Finset.sum_eq_single index]
  · simp
  · intro other _ different
    have primeDifferent : primeAt other ≠ primeAt index :=
      fun equality => different (primeAt_strictMono.injective equality)
    simp [primeDifferent]
  · exact fun outside => False.elim (outside (Finset.mem_range.mpr bound))

theorem primorial_quotient_coprime (length index : ℕ) (bound : index < length) :
    (primeAt index).Coprime (primorial length / primeAt index) := by
  have divides := primeAt_dvd_primorial index length bound
  have quotientPositive : 0 < primorial length / primeAt index :=
    Nat.div_pos (Nat.le_of_dvd (primorial_pos length) divides) (primeAt_pos index)
  apply (primeAt_prime index).coprime_iff_not_dvd.mpr
  rw [(primeAt_prime index).dvd_iff_one_le_factorization quotientPositive.ne',
    Nat.factorization_div divides, Finsupp.tsub_apply,
    primorial_factorization length index bound, (primeAt_prime index).factorization_self]
  decide

theorem primeAt_dvd_other_quotient (length index other : ℕ)
    (bound : index < length) (otherBound : other < length) (different : other ≠ index) :
    primeAt index ∣ primorial length / primeAt other := by
  have divides := primeAt_dvd_primorial other length otherBound
  have quotientPositive : 0 < primorial length / primeAt other :=
    Nat.div_pos (Nat.le_of_dvd (primorial_pos length) divides) (primeAt_pos other)
  apply ((primeAt_prime index).dvd_iff_one_le_factorization quotientPositive.ne').mpr
  rw [Nat.factorization_div divides, Finsupp.tsub_apply,
    primorial_factorization length index bound, (primeAt_prime other).factorization]
  have primeDifferent : primeAt other ≠ primeAt index :=
    fun equality => different (primeAt_strictMono.injective equality)
  simp [primeDifferent]

theorem scaledDerivative_mod (number length index : ℕ) (bound : index < length) :
    scaledDerivative number length % primeAt index =
      (digit number index * (primorial length / primeAt index)) % primeAt index := by
  classical
  have restDivisible : primeAt index ∣
      ∑ other ∈ (Finset.range length).erase index,
        digit number other * (primorial length / primeAt other) := by
    apply Finset.dvd_sum
    intro other membership
    obtain ⟨different, otherMember⟩ := Finset.mem_erase.mp membership
    exact dvd_mul_of_dvd_right (primeAt_dvd_other_quotient length index other bound
      (Finset.mem_range.mp otherMember) different) _
  rw [scaledDerivative, ← Finset.sum_erase_add _ _ (Finset.mem_range.mpr bound),
    Nat.add_mod, Nat.mod_eq_zero_of_dvd restDivisible, zero_add, Nat.mod_mod]

theorem scaledDerivative_injective (length left right : ℕ)
    (leftBound : left < primorial length) (rightBound : right < primorial length)
    (same : scaledDerivative left length = scaledDerivative right length) : left = right := by
  apply digit_injective length left right leftBound rightBound
  intro index bound
  have congruence :
      Nat.ModEq (primeAt index)
        (digit left index * (primorial length / primeAt index))
        (digit right index * (primorial length / primeAt index)) := by
    change _ % _ = _ % _
    rw [← scaledDerivative_mod left length index bound,
      ← scaledDerivative_mod right length index bound, same]
  have cancelled := Nat.ModEq.cancel_right_of_coprime
    (primorial_quotient_coprime length index bound) congruence
  change digit left index % primeAt index = digit right index % primeAt index at cancelled
  rwa [Nat.mod_eq_of_lt (digit_lt left index), Nat.mod_eq_of_lt (digit_lt right index)]
    at cancelled

theorem scaledDerivative_zero (length : ℕ) : scaledDerivative 0 length = 0 := by
  simp [scaledDerivative, digit]

theorem scaledDerivative_pos (number length : ℕ)
    (positive : 0 < number) (bound : number < primorial length) :
    0 < scaledDerivative number length := by
  apply Nat.pos_of_ne_zero
  intro zero
  have same : scaledDerivative number length = scaledDerivative 0 length := by
    rw [zero, scaledDerivative_zero]
  exact positive.ne' (scaledDerivative_injective length number 0 bound (primorial_pos length) same)

theorem bad_prime_dvd_scaledDerivative (number length prime : ℕ)
    (bound : number < primorial length) (isPrime : prime.Prime)
    (bad : prime ^ prime ∣ arithmeticDerivative (primeBaseExp number)) :
    prime ^ prime ∣ scaledDerivative number length := by
  have coprime : prime.Coprime (primeBaseExp number) :=
    isPrime.coprime_iff_not_dvd.mpr (bad_prime_not_dvd number prime isPrime bad)
  have divides : prime ^ prime ∣ primeBaseExp number * scaledDerivative number length := by
    rw [← scaledDerivative_identity number length bound]
    exact dvd_mul_of_dvd_left bad _
  exact (coprime.pow_left prime).dvd_of_dvd_mul_left divides

noncomputable def primeWeight (prime : {value : ℕ // value.Prime}) : ℝ :=
  1 / (prime.val : ℝ) ^ (1 + prime.val)

theorem primeWeight_nonneg (prime : {value : ℕ // value.Prime}) :
    0 ≤ primeWeight prime := by
  unfold primeWeight
  positivity

theorem primeWeight_le_geometric (prime : {value : ℕ // value.Prime}) :
    primeWeight prime ≤ (1 / 2 : ℝ) ^ prime.val := by
  have primeBound : (2 : ℝ) ≤ prime.val := by exact_mod_cast prime.property.two_le
  have powerBound : (2 : ℝ) ^ prime.val ≤ (prime.val : ℝ) ^ (1 + prime.val) := by
    calc
      (2 : ℝ) ^ prime.val ≤ (prime.val : ℝ) ^ prime.val :=
        pow_le_pow_left₀ (by norm_num) primeBound _
      _ ≤ (prime.val : ℝ) ^ (1 + prime.val) := by
        apply pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ prime.val)
        omega
  unfold primeWeight
  rw [div_pow, one_pow]
  exact one_div_le_one_div_of_le (by positivity) powerBound

theorem primeWeight_summable : Summable primeWeight := by
  have geometric : Summable (fun number : ℕ => (1 / 2 : ℝ) ^ number) :=
    summable_geometric_of_norm_lt_one (by norm_num)
  exact Summable.of_nonneg_of_le primeWeight_nonneg primeWeight_le_geometric
    (geometric.subtype Nat.Prime)

theorem primeFactors_multipliable :
    Multipliable (fun prime : {value : ℕ // value.Prime} =>
      1 - 1 / (prime.val : ℝ) ^ (1 + prime.val)) := by
  simpa only [primeWeight, sub_eq_add_neg] using
    Real.multipliable_one_add_of_summable primeWeight_summable.neg

def primesBelow (bound : ℕ) : Finset {value : ℕ // value.Prime} :=
  (Finset.range bound).subtype Nat.Prime

theorem mem_primesBelow (bound : ℕ) (prime : {value : ℕ // value.Prime}) :
    prime ∈ primesBelow bound ↔ prime.val < bound := by
  simp [primesBelow]

theorem primesBelow_tendsto : Tendsto primesBelow atTop atTop := by
  apply Filter.tendsto_atTop_finset_of_monotone
  · intro lower upper bound prime membership
    rw [mem_primesBelow] at membership ⊢
    omega
  · intro prime
    exact ⟨prime.val + 1, (mem_primesBelow _ _).mpr (by omega)⟩

noncomputable def finiteProduct (bound : ℕ) : ℝ :=
  ∏ prime ∈ primesBelow bound, (1 - primeWeight prime)

theorem finiteProduct_tendsto :
    Tendsto finiteProduct atTop
      (𝓝 (tprod (fun prime : {value : ℕ // value.Prime} =>
        1 - 1 / (prime.val : ℝ) ^ (1 + prime.val)))) := by
  exact primeFactors_multipliable.hasProd.comp primesBelow_tendsto

noncomputable def finiteMean (bound count : ℕ) : ℝ := by
  classical
  exact (((Finset.range count).filter fun number =>
    ∀ prime ∈ primesBelow bound,
      ¬ prime.val ^ prime.val ∣ arithmeticDerivative (primeBaseExp number)).card : ℝ) /
    (count : ℝ)

noncomputable def tailFrequency (bound count : ℕ) : ℝ := by
  classical
  exact (((Finset.range count).filter fun number =>
    ∃ prime : ℕ, prime.Prime ∧ bound ≤ prime ∧
      prime ^ prime ∣ arithmeticDerivative (primeBaseExp number)).card : ℝ) /
    (count : ℝ)

theorem mean_le_finiteMean (bound count : ℕ) : mean count ≤ finiteMean bound count := by
  classical
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg count)
  exact_mod_cast Finset.card_le_card (show
    ((Finset.range count).filter fun number =>
      ∀ prime : ℕ, prime.Prime →
        ¬ prime ^ prime ∣ arithmeticDerivative (primeBaseExp number)) ⊆
    ((Finset.range count).filter fun number =>
      ∀ prime ∈ primesBelow bound,
        ¬ prime.val ^ prime.val ∣ arithmeticDerivative (primeBaseExp number)) from by
      intro number membership
      obtain ⟨inRange, good⟩ := Finset.mem_filter.mp membership
      exact Finset.mem_filter.mpr ⟨inRange, fun prime _ => good prime.val prime.property⟩)

theorem finiteMean_le_mean_add_tail (bound count : ℕ) :
    finiteMean bound count ≤ mean count + tailFrequency bound count := by
  classical
  let finiteGood := (Finset.range count).filter fun number =>
    ∀ prime ∈ primesBelow bound,
      ¬ prime.val ^ prime.val ∣ arithmeticDerivative (primeBaseExp number)
  let allGood := (Finset.range count).filter fun number =>
    ∀ prime : ℕ, prime.Prime →
      ¬ prime ^ prime ∣ arithmeticDerivative (primeBaseExp number)
  let tailBad := (Finset.range count).filter fun number =>
    ∃ prime : ℕ, prime.Prime ∧ bound ≤ prime ∧
      prime ^ prime ∣ arithmeticDerivative (primeBaseExp number)
  have cover : finiteGood ⊆ allGood ∪ tailBad := by
    intro number membership
    obtain ⟨inRange, good⟩ := Finset.mem_filter.mp membership
    by_cases globallyGood : ∀ prime : ℕ, prime.Prime →
        ¬ prime ^ prime ∣ arithmeticDerivative (primeBaseExp number)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨inRange, globallyGood⟩)
    · push Not at globallyGood
      obtain ⟨prime, isPrime, bad⟩ := globallyGood
      have large : bound ≤ prime := by
        by_contra! small
        exact good ⟨prime, isPrime⟩ ((mem_primesBelow _ _).mpr small) bad
      exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨inRange, prime, isPrime, large, bad⟩)
  have cardBound : (finiteGood.card : ℝ) ≤ (allGood.card : ℝ) + (tailBad.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have ratioBound := div_le_div_of_nonneg_right cardBound (Nat.cast_nonneg count)
  simpa only [finiteMean, mean, tailFrequency, finiteGood, allGood, tailBad, add_div]
    using ratioBound

theorem mean_limit_of_finite_limits_and_uniform_tail
    (finiteLimits : ∀ bound : ℕ,
      Tendsto (finiteMean bound) atTop (𝓝 (finiteProduct bound)))
    (uniformTail : ∀ epsilon : ℝ, 0 < epsilon →
      ∃ cutoff : ℕ, ∀ bound ≥ cutoff,
        ∀ᶠ count in atTop, tailFrequency bound count < epsilon) :
    Tendsto mean atTop
      (𝓝 (tprod (fun prime : {value : ℕ // value.Prime} =>
        1 - 1 / (prime.val : ℝ) ^ (1 + prime.val)))) := by
  apply Metric.tendsto_nhds.mpr
  intro epsilon positive
  have thirdPositive : 0 < epsilon / 3 := by linarith
  obtain ⟨tailCutoff, tailBound⟩ := uniformTail (epsilon / 3) thirdPositive
  obtain ⟨productCutoff, productBound⟩ :=
    Metric.tendsto_atTop.mp finiteProduct_tendsto (epsilon / 3) thirdPositive
  let bound := max tailCutoff productCutoff
  have closeProduct := productBound bound (le_max_right _ _)
  have closeFinite := Metric.tendsto_nhds.mp (finiteLimits bound)
    (epsilon / 3) thirdPositive
  filter_upwards [closeFinite, tailBound bound (le_max_left _ _)] with count close tailSmall
  rw [Real.dist_eq] at closeProduct close ⊢
  obtain ⟨finiteLower, finiteUpper⟩ := abs_lt.mp close
  obtain ⟨productLower, productUpper⟩ := abs_lt.mp closeProduct
  have upper := mean_le_finiteMean bound count
  have lower := finiteMean_le_mean_add_tail bound count
  apply abs_lt.mpr
  constructor <;> linarith

abbrev DigitVector (length : ℕ) := (index : Fin length) → Fin (primeAt index.val)

noncomputable def digitsOf (length : ℕ) (number : Fin (primorial length)) :
    DigitVector length :=
  fun index => ⟨digit number.val index.val, digit_lt number.val index.val⟩

theorem card_digitVector (length : ℕ) : Fintype.card (DigitVector length) = primorial length := by
  simp only [DigitVector, Fintype.card_pi, Fintype.card_fin]
  exact Fin.prod_univ_eq_prod_range primeAt length

theorem digitsOf_bijective (length : ℕ) : Function.Bijective (digitsOf length) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro left right same
    apply Fin.ext
    apply digit_injective length left.val right.val left.isLt right.isLt
    intro index bound
    exact congrArg Fin.val (congrFun same ⟨index, bound⟩)
  · simp only [Fintype.card_fin, card_digitVector]

noncomputable def digitEquiv (length : ℕ) : Fin (primorial length) ≃ DigitVector length :=
  Equiv.ofBijective (digitsOf length) (digitsOf_bijective length)

theorem digit_add_primorial_mul (number block index length : ℕ) (bound : index < length) :
    digit (number + primorial length * block) index = digit number index := by
  obtain ⟨multiplier, equality⟩ := primorial_dvd (Nat.succ_le_of_lt bound)
  have rewriteNumber : number + primorial length * block =
      number + primorial index * (primeAt index * multiplier * block) := by
    rw [equality, primorial_succ]
    ring
  unfold digit
  rw [rewriteNumber, Nat.add_mul_div_left _ _ (primorial_pos index)]
  simp [Nat.add_mod, Nat.mul_mod]

theorem sum_over_digits (length : ℕ) (function : DigitVector length → ℝ) :
    (∑ number : Fin (primorial length), function (digitsOf length number)) =
      ∑ vector : DigitVector length, function vector :=
  Equiv.sum_comp (digitEquiv length) function

theorem digit_eq_of_div_primorial_eq (left right length index : ℕ)
    (bound : length ≤ index) (same : left / primorial length = right / primorial length) :
    digit left index = digit right index := by
  obtain ⟨multiplier, equality⟩ := primorial_dvd bound
  simp only [digit, equality, ← Nat.div_div_eq_div_mul, same]

theorem digit_block_split (residue block length index : ℕ)
    (bound : residue < primorial length) :
    digit (residue + primorial length * block) index =
      digit residue index + digit (primorial length * block) index := by
  rcases lt_or_ge index length with lower | upper
  · have highZero : digit (primorial length * block) index = 0 := by
      simpa only [zero_add, digit, Nat.zero_div, Nat.zero_mod] using
        digit_add_primorial_mul 0 block index length lower
    rw [digit_add_primorial_mul residue block index length lower, highZero, add_zero]
  · have lowZero : digit residue index = 0 :=
      digit_eq_zero_of_lt_primorial residue index (bound.trans_le (primorial_mono upper))
    rw [lowZero, zero_add]
    apply digit_eq_of_div_primorial_eq _ _ length index upper
    rw [Nat.add_mul_div_left _ _ (primorial_pos length), Nat.div_eq_of_lt bound, zero_add]
    exact (Nat.mul_div_right block (primorial_pos length)).symm

noncomputable def modularLog (modulus number length : ℕ) : ZMod modulus :=
  ∑ index ∈ Finset.range length,
    (digit number index : ZMod modulus) * (primeAt index : ZMod modulus)⁻¹

theorem arithmeticDerivative_modularLog (modulus number length : ℕ)
    (bound : number < primorial length) (coprime : (primeBaseExp number).Coprime modulus) :
    (arithmeticDerivative (primeBaseExp number) : ZMod modulus) =
      (primeBaseExp number : ZMod modulus) * modularLog modulus number length := by
  classical
  rw [arithmeticDerivative_eq_sum number length bound, Nat.cast_sum, modularLog, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro index _
  by_cases zeroDigit : digit number index = 0
  · simp [zeroDigit]
  · have divides : primeAt index ∣ primeBaseExp number := by
      apply Nat.dvd_of_factorization_pos
      rw [primeBaseExp_factorization]
      exact zeroDigit
    have primeCoprime := Nat.Coprime.of_dvd_left divides coprime
    have productCast :
        ((primeBaseExp number / primeAt index : ℕ) : ZMod modulus) * (primeAt index : ZMod modulus) =
          (primeBaseExp number : ZMod modulus) := by
      simpa only [Nat.cast_mul] using
        congrArg (fun value : ℕ => (value : ZMod modulus)) (Nat.div_mul_cancel divides)
    rw [Nat.cast_mul]
    calc
      (digit number index : ZMod modulus) * ((primeBaseExp number / primeAt index : ℕ) : ZMod modulus) =
          (digit number index : ZMod modulus) *
            (((primeBaseExp number / primeAt index : ℕ) : ZMod modulus) *
              ((primeAt index : ZMod modulus) * (primeAt index : ZMod modulus)⁻¹)) := by
                rw [ZMod.coe_mul_inv_eq_one _ primeCoprime, mul_one]
      _ = (((primeBaseExp number / primeAt index : ℕ) : ZMod modulus) * (primeAt index : ZMod modulus)) *
          ((digit number index : ZMod modulus) * (primeAt index : ZMod modulus)⁻¹) := by ring
      _ = _ := by rw [productCast]

theorem derivative_dvd_iff_modularLog_zero (modulus number length : ℕ)
    (bound : number < primorial length) (coprime : (primeBaseExp number).Coprime modulus) :
    modulus ∣ arithmeticDerivative (primeBaseExp number) ↔ modularLog modulus number length = 0 := by
  rw [← ZMod.natCast_eq_zero_iff,
    arithmeticDerivative_modularLog modulus number length bound coprime]
  have inverse : (primeBaseExp number : ZMod modulus)⁻¹ * (primeBaseExp number : ZMod modulus) = 1 := by
    rw [mul_comm, ZMod.coe_mul_inv_eq_one _ coprime]
  constructor
  · intro zero
    calc
      modularLog modulus number length = 1 * modularLog modulus number length := (one_mul _).symm
      _ = ((primeBaseExp number : ZMod modulus)⁻¹ * (primeBaseExp number : ZMod modulus)) *
          modularLog modulus number length := by rw [inverse]
      _ = (primeBaseExp number : ZMod modulus)⁻¹ *
          ((primeBaseExp number : ZMod modulus) * modularLog modulus number length) := by ring
      _ = 0 := by rw [zero, mul_zero]
  · intro zero
    rw [zero, mul_zero]

theorem modularLog_block_split (modulus residue block length truncation : ℕ)
    (bound : residue < primorial length) :
    modularLog modulus (residue + primorial length * block) truncation =
      modularLog modulus residue truncation +
        modularLog modulus (primorial length * block) truncation := by
  unfold modularLog
  simp_rw [digit_block_split residue block length _ bound, Nat.cast_add, add_mul]
  exact Finset.sum_add_distrib

theorem residue_count_bounds (modulus residue count : ℕ)
    (positive : 0 < modulus) (residueBound : residue < modulus) :
    count / modulus ≤ ((Finset.range count).filter (fun number => number % modulus = residue)).card ∧
      ((Finset.range count).filter (fun number => number % modulus = residue)).card ≤
        count / modulus + 1 := by
  constructor
  · have maps : Set.MapsTo (fun quotient => modulus * quotient + residue)
        (Finset.range (count / modulus))
        ((Finset.range count).filter (fun number => number % modulus = residue)) := by
      intro quotient membership
      have quotientBound := Finset.mem_range.mp membership
      have completeBound := Nat.mul_div_le count modulus
      have stepBound := Nat.mul_le_mul_left modulus (Nat.succ_le_of_lt quotientBound)
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_range.mpr
        nlinarith
      · simp [Nat.add_mod, Nat.mod_eq_of_lt residueBound]
    have injective : Set.InjOn (fun quotient => modulus * quotient + residue)
        (Finset.range (count / modulus)) := by
      intro left _ right _ same
      nlinarith
    simpa only [Finset.card_range] using
      Finset.card_le_card_of_injOn _ maps injective
  · have maps : Set.MapsTo (fun number => number / modulus)
        ((Finset.range count).filter (fun number => number % modulus = residue))
        (Finset.range (count / modulus + 1)) := by
      intro number membership
      have numberBound := Finset.mem_range.mp (Finset.mem_filter.mp membership).1
      apply Finset.mem_range.mpr
      change number / modulus < count / modulus + 1
      have quotientBound : number / modulus ≤ count / modulus :=
        Nat.div_le_div_right (Nat.le_of_lt numberBound)
      omega
    have injective : Set.InjOn (fun number => number / modulus)
        ((Finset.range count).filter (fun number => number % modulus = residue)) := by
      intro left leftMember right rightMember same
      change left / modulus = right / modulus at same
      have leftRemainder := (Finset.mem_filter.mp leftMember).2
      have rightRemainder := (Finset.mem_filter.mp rightMember).2
      have leftReconstruction := Nat.mod_add_div left modulus
      have rightReconstruction := Nat.mod_add_div right modulus
      rw [leftRemainder, same] at leftReconstruction
      rw [rightRemainder] at rightReconstruction
      omega
    simpa only [Finset.card_range] using
      Finset.card_le_card_of_injOn _ maps injective

theorem residue_count_error (modulus residue count : ℕ)
    (positive : 0 < modulus) (residueBound : residue < modulus) :
    |((((Finset.range count).filter (fun number => number % modulus = residue)).card : ℝ) -
      (count : ℝ) / (modulus : ℝ))| ≤ 1 := by
  obtain ⟨lower, upper⟩ := residue_count_bounds modulus residue count positive residueBound
  have lowerReal : (count / modulus : ℕ) ≤
      (((Finset.range count).filter (fun number => number % modulus = residue)).card : ℝ) := by
    exact_mod_cast lower
  have upperReal :
      (((Finset.range count).filter (fun number => number % modulus = residue)).card : ℝ) ≤
        (count / modulus : ℕ) + (1 : ℝ) := by exact_mod_cast upper
  have modulusPositive : (0 : ℝ) < modulus := by exact_mod_cast positive
  have reconstruction :
      ((count % modulus : ℕ) : ℝ) + (modulus : ℝ) * (count / modulus : ℕ) = (count : ℝ) := by
    exact_mod_cast Nat.mod_add_div count modulus
  have remainderNonnegative : (0 : ℝ) ≤ ((count % modulus : ℕ) : ℝ) := by positivity
  have remainderBound : ((count % modulus : ℕ) : ℝ) < modulus := by
    exact_mod_cast Nat.mod_lt count positive
  have quotientLower : ((count / modulus : ℕ) : ℝ) ≤ (count : ℝ) / modulus := by
    apply (le_div_iff₀ modulusPositive).mpr
    nlinarith
  have quotientUpper : (count : ℝ) / modulus < (count / modulus : ℕ) + (1 : ℝ) := by
    apply (div_lt_iff₀ modulusPositive).mpr
    nlinarith
  apply abs_le.mpr
  constructor <;> linarith

def zeroDigit (index : ℕ) : Fin (primeAt index) := ⟨0, primeAt_pos index⟩

theorem sum_digit_weights (length : ℕ) (weight : Fin length → ℝ) :
    (∑ vector : DigitVector length, ∏ index : Fin length,
      (1 - if vector index = zeroDigit index.val then weight index else 0)) =
      ∏ index : Fin length, ((primeAt index.val : ℝ) - weight index) := by
  rw [← Fintype.prod_sum (fun (index : Fin length) (entry : Fin (primeAt index.val)) =>
    (1 : ℝ) - if entry = zeroDigit index.val then weight index else 0)]
  apply Finset.prod_congr rfl
  intro index _
  simp [Finset.sum_sub_distrib]

theorem average_digit_weights (length : ℕ) (weight : Fin length → ℝ) :
    (∑ vector : DigitVector length, ∏ index : Fin length,
      (1 - if vector index = zeroDigit index.val then weight index else 0)) /
        (primorial length : ℝ) =
      ∏ index : Fin length, (1 - weight index / (primeAt index.val : ℝ)) := by
  rw [sum_digit_weights]
  have productCast : (∏ index : Fin length, (primeAt index.val : ℝ)) = primorial length := by
    calc
      (∏ index : Fin length, (primeAt index.val : ℝ)) =
          ∏ index ∈ Finset.range length, (primeAt index : ℝ) :=
            Fin.prod_univ_eq_prod_range (fun index => (primeAt index : ℝ)) length
      _ = _ := (Nat.cast_prod _ _).symm
  rw [← productCast, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro index _
  have nonzero : (primeAt index.val : ℝ) ≠ 0 := by
    exact_mod_cast (primeAt_pos index.val).ne'
  field_simp

theorem affine_residue_class (modulus : ℕ) (positive : 0 < modulus)
    (coefficient : (ZMod modulus)ˣ) (shift : ZMod modulus) :
    ∃ residue < modulus, ∀ number : ℕ,
      (coefficient : ZMod modulus) * (number : ZMod modulus) + shift = 0 ↔
        number % modulus = residue := by
  let : NeZero modulus := ⟨positive.ne'⟩
  let root : ZMod modulus := -((↑coefficient⁻¹ : ZMod modulus) * shift)
  refine ⟨root.val, ZMod.val_lt root, ?_⟩
  intro number
  have equation :
      (coefficient : ZMod modulus) * (number : ZMod modulus) + shift = 0 ↔
        (number : ZMod modulus) = root := by
    constructor
    · intro zero
      have transformed : (number : ZMod modulus) + (↑coefficient⁻¹ : ZMod modulus) * shift = 0 := by
        simpa [mul_add, ← mul_assoc] using
          congrArg (fun value => (↑coefficient⁻¹ : ZMod modulus) * value) zero
      exact eq_neg_of_add_eq_zero_left transformed
    · intro equality
      rw [equality]
      simp [root, mul_neg, ← mul_assoc]
  rw [equation]
  constructor
  · intro equality
    simpa only [ZMod.val_natCast] using congrArg ZMod.val equality
  · intro equality
    apply ZMod.val_injective modulus
    simpa only [ZMod.val_natCast] using equality

theorem affine_count_error (modulus count : ℕ) (positive : 0 < modulus)
    (coefficient : (ZMod modulus)ˣ) (shift : ZMod modulus) :
    |((((Finset.range count).filter (fun number : ℕ =>
      (coefficient : ZMod modulus) * (number : ZMod modulus) + shift = 0)).card : ℝ) -
        (count : ℝ) / (modulus : ℝ))| ≤ 1 := by
  obtain ⟨residue, residueBound, residueClass⟩ :=
    affine_residue_class modulus positive coefficient shift
  have sameSet :
      (Finset.range count).filter (fun number : ℕ =>
        (coefficient : ZMod modulus) * (number : ZMod modulus) + shift = 0) =
      (Finset.range count).filter (fun number => number % modulus = residue) := by
    apply Finset.filter_congr
    intro number _
    exact residueClass number
  rw [sameSet]
  exact residue_count_error modulus residue count positive residueBound

theorem sum_range_blocks (function : ℕ → ℝ) (length blocks : ℕ) :
    (∑ number ∈ Finset.range (length * blocks), function number) =
      ∑ block ∈ Finset.range blocks,
        ∑ offset ∈ Finset.range length, function (length * block + offset) := by
  induction blocks with
  | zero => simp
  | succ blocks inductionHypothesis =>
    rw [Nat.mul_succ, Finset.sum_range_add, Finset.sum_range_succ, inductionHypothesis]

theorem block_prefix_error (function : ℕ → ℝ) (density error : ℝ)
    (bounded : ∀ number, 0 ≤ function number ∧ function number ≤ 1)
    (densityNonnegative : 0 ≤ density) (densityBound : density ≤ 1)
    (errorNonnegative : 0 ≤ error) (length blocks remainder : ℕ)
    (remainderBound : remainder < length)
    (blockBound : ∀ block < blocks,
      |(∑ offset ∈ Finset.range length, function (length * block + offset)) -
        (length : ℝ) * density| ≤ (length : ℝ) * error) :
    |(∑ number ∈ Finset.range (length * blocks + remainder), function number) -
      (length * blocks + remainder : ℕ) * density| ≤
        (length * blocks + remainder : ℕ) * error + (length : ℝ) := by
  have lowerSum := Finset.sum_le_sum (s := Finset.range blocks)
    (f := fun _ => (length : ℝ) * density - (length : ℝ) * error)
    (g := fun block => ∑ offset ∈ Finset.range length, function (length * block + offset))
    (fun block membership => by
      have lower := (abs_le.mp (blockBound block (Finset.mem_range.mp membership))).1
      linarith)
  have upperSum := Finset.sum_le_sum (s := Finset.range blocks)
    (f := fun block => ∑ offset ∈ Finset.range length, function (length * block + offset))
    (g := fun _ => (length : ℝ) * density + (length : ℝ) * error)
    (fun block membership => by
      have upper := (abs_le.mp (blockBound block (Finset.mem_range.mp membership))).2
      linarith)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at lowerSum upperSum
  have tailNonnegative :
      0 ≤ ∑ offset ∈ Finset.range remainder, function (length * blocks + offset) :=
    Finset.sum_nonneg (fun offset _ => (bounded _).1)
  have tailBound :
      (∑ offset ∈ Finset.range remainder, function (length * blocks + offset)) ≤ (remainder : ℝ) := by
    calc
      _ ≤ ∑ _offset ∈ Finset.range remainder, (1 : ℝ) :=
        Finset.sum_le_sum (fun offset _ => (bounded _).2)
      _ = _ := by simp
  have remainderReal : (remainder : ℝ) ≤ length := by exact_mod_cast remainderBound.le
  have remainderNonnegative : (0 : ℝ) ≤ remainder := by positivity
  have lengthNonnegative : (0 : ℝ) ≤ length := by positivity
  have blocksNonnegative : (0 : ℝ) ≤ blocks := by positivity
  rw [Finset.sum_range_add, sum_range_blocks]
  simp only [Nat.cast_add, Nat.cast_mul]
  apply abs_le.mpr
  constructor <;> nlinarith

theorem block_average_error (function : ℕ → ℝ) (density error : ℝ)
    (bounded : ∀ number, 0 ≤ function number ∧ function number ≤ 1)
    (densityNonnegative : 0 ≤ density) (densityBound : density ≤ 1)
    (errorNonnegative : 0 ≤ error) (length count : ℕ)
    (lengthPositive : 0 < length) (countPositive : 0 < count)
    (blockBound : ∀ block,
      |(∑ offset ∈ Finset.range length, function (length * block + offset)) -
        (length : ℝ) * density| ≤ (length : ℝ) * error) :
    |(∑ number ∈ Finset.range count, function number) / (count : ℝ) - density| ≤
      error + (length : ℝ) / (count : ℝ) := by
  have raw := block_prefix_error function density error bounded densityNonnegative densityBound
    errorNonnegative length (count / length) (count % length) (Nat.mod_lt count lengthPositive)
    (fun block _ => blockBound block)
  rw [Nat.div_add_mod] at raw
  have countReal : (0 : ℝ) < count := by exact_mod_cast countPositive
  have ratio := div_le_div_of_nonneg_right raw countReal.le
  have rewriteRatio :
      (∑ number ∈ Finset.range count, function number) / (count : ℝ) - density =
        ((∑ number ∈ Finset.range count, function number) - (count : ℝ) * density) /
          (count : ℝ) := by field_simp
  rw [rewriteRatio, abs_div, abs_of_pos countReal]
  calc
    _ ≤ ((count : ℝ) * error + (length : ℝ)) / (count : ℝ) := ratio
    _ = error + (length : ℝ) / (count : ℝ) := by
      rw [add_div]
      simp [countReal.ne']

theorem average_limit_of_block_counts (function : ℕ → ℝ) (density : ℝ)
    (bounded : ∀ number, 0 ≤ function number ∧ function number ≤ 1)
    (densityNonnegative : 0 ≤ density) (densityBound : density ≤ 1)
    (blocksApproximate : ∀ error : ℝ, 0 < error → ∃ length : ℕ, 0 < length ∧
      ∀ block, |(∑ offset ∈ Finset.range length, function (length * block + offset)) -
        (length : ℝ) * density| ≤ (length : ℝ) * error) :
    Tendsto (fun count : ℕ => (∑ number ∈ Finset.range count, function number) / (count : ℝ))
      atTop (𝓝 density) := by
  apply Metric.tendsto_nhds.mpr
  intro epsilon positive
  obtain ⟨length, lengthPositive, blockBound⟩ :=
    blocksApproximate (epsilon / 2) (by linarith)
  have vanishing : Tendsto (fun count : ℕ => (length : ℝ) / (count : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have small := Metric.tendsto_nhds.mp vanishing (epsilon / 2) (by linarith)
  filter_upwards [small, eventually_gt_atTop 0] with count small positiveCount
  have approximation := block_average_error function density (epsilon / 2) bounded
    densityNonnegative densityBound (by linarith) length count lengthPositive positiveCount blockBound
  rw [Real.dist_eq] at small ⊢
  have quotientSmall : (length : ℝ) / (count : ℝ) < epsilon / 2 := by
    exact lt_of_le_of_lt (le_abs_self _) (by simpa only [sub_zero] using small)
  linarith

theorem card_filter_dvd_of_injective {Index : Type*} (indices : Finset Index)
    (value : Index → ℕ) (bound divisor : ℕ) (divisorPositive : 0 < divisor)
    (injective : Set.InjOn value indices)
    (positive : ∀ index ∈ indices, 0 < value index)
    (bounded : ∀ index ∈ indices, value index ≤ bound) :
    (indices.filter (fun index => divisor ∣ value index)).card ≤ bound / divisor := by
  classical
  have maps : Set.MapsTo (fun index => value index / divisor)
      (indices.filter (fun index => divisor ∣ value index)) (Finset.Icc 1 (bound / divisor)) := by
    intro index membership
    obtain ⟨indexMember, divides⟩ := Finset.mem_filter.mp membership
    apply Finset.mem_Icc.mpr
    constructor
    · exact Nat.div_pos (Nat.le_of_dvd (positive index indexMember) divides) divisorPositive
    · exact Nat.div_le_div_right (bounded index indexMember)
  have quotientInjective : Set.InjOn (fun index => value index / divisor)
      (indices.filter (fun index => divisor ∣ value index)) := by
    intro left leftMember right rightMember same
    change value left / divisor = value right / divisor at same
    obtain ⟨leftIndex, leftDivides⟩ := Finset.mem_filter.mp leftMember
    obtain ⟨rightIndex, rightDivides⟩ := Finset.mem_filter.mp rightMember
    apply injective leftIndex rightIndex
    calc
      value left = value left / divisor * divisor := (Nat.div_mul_cancel leftDivides).symm
      _ = value right / divisor * divisor := by rw [same]
      _ = value right := Nat.div_mul_cancel rightDivides
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using
    Finset.card_le_card_of_injOn _ maps quotientInjective

theorem positive_bad_prime_count (count length prime : ℕ)
    (bound : count ≤ primorial length) (isPrime : prime.Prime) :
    (((Finset.range count).erase 0).filter (fun number =>
      prime ^ prime ∣ arithmeticDerivative (primeBaseExp number))).card ≤
        (length * primorial length) / (prime ^ prime) := by
  classical
  let indices := (Finset.range count).erase 0
  have numberBound : ∀ number ∈ indices, number < primorial length := by
    intro number membership
    exact (Finset.mem_range.mp (Finset.mem_erase.mp membership).2).trans_le bound
  have injective : Set.InjOn (fun number => scaledDerivative number length) indices := by
    intro left leftMember right rightMember same
    exact scaledDerivative_injective length left right
      (numberBound left leftMember) (numberBound right rightMember) same
  have positive : ∀ number ∈ indices, 0 < scaledDerivative number length := by
    intro number membership
    exact scaledDerivative_pos number length
      (Nat.pos_of_ne_zero (Finset.mem_erase.mp membership).1) (numberBound number membership)
  have countBound := card_filter_dvd_of_injective indices
    (fun number => scaledDerivative number length) (length * primorial length) (prime ^ prime)
    (pow_pos isPrime.pos _) injective positive
    (fun number _ => scaledDerivative_le number length)
  apply le_trans _ countBound
  apply Finset.card_le_card
  intro number membership
  obtain ⟨indexMember, bad⟩ := Finset.mem_filter.mp membership
  exact Finset.mem_filter.mpr ⟨indexMember,
    bad_prime_dvd_scaledDerivative number length prime (numberBound number indexMember) isPrime bad⟩

theorem positive_bad_primes_count (count length : ℕ) (bound : count ≤ primorial length)
    (primes : Finset ℕ) (allPrime : ∀ prime ∈ primes, prime.Prime) :
    (((Finset.range count).erase 0).filter (fun number => ∃ prime ∈ primes,
      prime ^ prime ∣ arithmeticDerivative (primeBaseExp number))).card ≤
        ∑ prime ∈ primes, (length * primorial length) / (prime ^ prime) := by
  classical
  revert allPrime
  induction primes using Finset.induction_on with
  | empty => simp
  | @insert prime primes outside inductionHypothesis =>
    intro allPrime
    have unionEquality :
        ((Finset.range count).erase 0).filter (fun number => ∃ divisor ∈ insert prime primes,
          divisor ^ divisor ∣ arithmeticDerivative (primeBaseExp number)) =
        (((Finset.range count).erase 0).filter (fun number =>
          prime ^ prime ∣ arithmeticDerivative (primeBaseExp number))) ∪
        (((Finset.range count).erase 0).filter (fun number => ∃ divisor ∈ primes,
          divisor ^ divisor ∣ arithmeticDerivative (primeBaseExp number))) := by
      ext number
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert]
      aesop
    rw [unionEquality, Finset.sum_insert outside]
    apply (Finset.card_union_le _ _).trans
    exact Nat.add_le_add
      (positive_bad_prime_count count length prime bound (allPrime prime (Finset.mem_insert_self _ _)))
      (inductionHypothesis (fun divisor membership => allPrime divisor (Finset.mem_insert_of_mem membership)))

open scoped Classical in
theorem tail_card_bound (cutoff count length : ℕ) (bound : count ≤ primorial length) :
    ((Finset.range count).filter (fun number => ∃ prime : ℕ,
      prime.Prime ∧ cutoff ≤ prime ∧
        prime ^ prime ∣ arithmeticDerivative (primeBaseExp number))).card ≤
      1 + ∑ prime ∈ (Finset.range (length * primorial length + 1)).filter
        (fun prime => prime.Prime ∧ cutoff ≤ prime),
          (length * primorial length) / (prime ^ prime) := by
  classical
  let primes := (Finset.range (length * primorial length + 1)).filter
    (fun prime => prime.Prime ∧ cutoff ≤ prime)
  let positiveBad := ((Finset.range count).erase 0).filter (fun number => ∃ prime ∈ primes,
    prime ^ prime ∣ arithmeticDerivative (primeBaseExp number))
  have cover :
      (Finset.range count).filter (fun number => ∃ prime : ℕ,
        prime.Prime ∧ cutoff ≤ prime ∧
          prime ^ prime ∣ arithmeticDerivative (primeBaseExp number)) ⊆
      {0} ∪ positiveBad := by
    intro number membership
    by_cases zero : number = 0
    · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr zero)
    · obtain ⟨inRange, prime, isPrime, aboveCutoff, bad⟩ := Finset.mem_filter.mp membership
      have numberBound : number < primorial length := (Finset.mem_range.mp inRange).trans_le bound
      have valuePositive := scaledDerivative_pos number length (Nat.pos_of_ne_zero zero) numberBound
      have primeDivides : prime ∣ scaledDerivative number length :=
        (dvd_pow_self prime isPrime.ne_zero).trans
          (bad_prime_dvd_scaledDerivative number length prime numberBound isPrime bad)
      have primeBound : prime ≤ length * primorial length :=
        (Nat.le_of_dvd valuePositive primeDivides).trans (scaledDerivative_le number length)
      have primeMember : prime ∈ primes :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), isPrime, aboveCutoff⟩
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨zero, inRange⟩, prime, primeMember, bad⟩)
  have positiveBound := positive_bad_primes_count count length bound primes
    (fun prime membership => (Finset.mem_filter.mp membership).2.1)
  exact (Finset.card_le_card cover).trans
    ((Finset.card_union_le _ _).trans (by
      simpa only [Finset.card_singleton] using Nat.add_le_add_left positiveBound 1))

theorem primeAt_succ_le_twice (index : ℕ) : primeAt (index + 1) ≤ 2 * primeAt index := by
  obtain ⟨prime, isPrime, lower, upper⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (primeAt index) (primeAt_pos index).ne'
  have nextBound : primeAt (index + 1) ≤ prime := by
    by_contra! tooSmall
    have oldBound := Nat.le_nth_of_lt_nth_succ tooSmall isPrime
    change prime ≤ primeAt index at oldBound
    omega
  exact nextBound.trans upper

theorem primeAt_add_two_le_four_mul (index : ℕ) :
    primeAt (index + 2) ≤ 4 * primeAt index := by
  have first := primeAt_succ_le_twice index
  have second := primeAt_succ_le_twice (index + 1)
  have indexEquality : index + 1 + 1 = index + 2 := by omega
  rw [indexEquality] at second
  omega

theorem index_add_two_le_primeAt (index : ℕ) : index + 2 ≤ primeAt index := by
  induction index with
  | zero => simp [primeAt]
  | succ index inductionHypothesis =>
    have growth := primeAt_strictMono (Nat.lt_succ_self index)
    change primeAt index < primeAt (index + 1) at growth
    change index + 1 + 2 ≤ primeAt (index + 1)
    omega

theorem modularLog_truncate (modulus number length truncation : ℕ)
    (bound : number < primorial length) (lengthBound : length ≤ truncation) :
    modularLog modulus number truncation = modularLog modulus number length := by
  classical
  symm
  apply Finset.sum_subset (Finset.range_mono lengthBound)
  intro index _ outside
  have high : length ≤ index := by simpa only [Finset.mem_range, not_lt] using outside
  have zeroDigit := digit_eq_zero_of_lt_primorial number index
    (bound.trans_le (primorial_mono high))
  simp [zeroDigit]

theorem digit_at_last (residue entry index : ℕ)
    (bound : residue < primorial index) (entryBound : entry < primeAt index) :
    digit (residue + primorial index * entry) index = entry := by
  unfold digit
  rw [Nat.add_mul_div_left _ _ (primorial_pos index), Nat.div_eq_of_lt bound, zero_add,
    Nat.mod_eq_of_lt entryBound]

theorem modularLog_last (modulus residue entry index : ℕ)
    (bound : residue < primorial index) (entryBound : entry < primeAt index) :
    modularLog modulus (residue + primorial index * entry) (index + 1) =
      modularLog modulus residue index +
        (entry : ZMod modulus) * (primeAt index : ZMod modulus)⁻¹ := by
  unfold modularLog
  rw [Finset.sum_range_succ, digit_at_last residue entry index bound entryBound]
  congr 1
  apply Finset.sum_congr rfl
  intro other membership
  rw [digit_add_primorial_mul residue entry other index (Finset.mem_range.mp membership)]

theorem modularLog_block_affine (modulus residue entry block index truncation : ℕ)
    (bound : residue < primorial index) (entryBound : entry < primeAt index)
    (truncationBound : index + 1 ≤ truncation) :
    modularLog modulus
        ((residue + primorial index * entry) + primorial (index + 1) * block) truncation =
      (entry : ZMod modulus) * (primeAt index : ZMod modulus)⁻¹ +
        (modularLog modulus residue index +
          modularLog modulus (primorial (index + 1) * block) truncation) := by
  have residueBound : residue + primorial index * entry < primorial (index + 1) := by
    rw [primorial_succ]
    have scaled := Nat.mul_le_mul_left (primorial index) (Nat.succ_le_of_lt entryBound)
    nlinarith [primorial_pos index]
  rw [modularLog_block_split modulus _ block (index + 1) truncation residueBound,
    modularLog_truncate modulus _ (index + 1) truncation residueBound truncationBound,
    modularLog_last modulus residue entry index bound entryBound]
  ring

theorem primeBaseExp_coprime_of_digit_zero (number index : ℕ)
    (zero : digit number index = 0) :
    (primeBaseExp number).Coprime (primeAt index) := by
  apply Nat.Coprime.symm
  apply (primeAt_prime index).coprime_iff_not_dvd.mpr
  rw [(primeAt_prime index).dvd_iff_one_le_factorization (primeBaseExp_pos number).ne',
    primeBaseExp_factorization, zero]
  decide

noncomputable def badModulus (indices : Finset ℕ) : ℕ :=
  ∏ index ∈ indices, primeAt index ^ primeAt index

theorem badModulus_pos (indices : Finset ℕ) : 0 < badModulus indices :=
  Finset.prod_pos (fun index _ => pow_pos (primeAt_pos index) _)

theorem badModulus_coprime (number : ℕ) (indices : Finset ℕ)
    (zero : ∀ index ∈ indices, digit number index = 0) :
    (primeBaseExp number).Coprime (badModulus indices) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro index membership
  exact (primeBaseExp_coprime_of_digit_zero number index (zero index membership)).pow_right _

theorem badModulus_prime_coprime (indices : Finset ℕ) (index : ℕ) (outside : index ∉ indices) :
    (primeAt index).Coprime (badModulus indices) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro other membership
  have different : primeAt index ≠ primeAt other := by
    intro equality
    exact outside (primeAt_strictMono.injective equality ▸ membership)
  exact ((Nat.coprime_primes (primeAt_prime index) (primeAt_prime other)).mpr different).pow_right _

theorem badModulus_dvd_iff (indices : Finset ℕ) (value : ℕ) :
    badModulus indices ∣ value ↔ ∀ index ∈ indices, primeAt index ^ primeAt index ∣ value := by
  classical
  constructor
  · intro divides index membership
    exact (Finset.dvd_prod_of_mem _ membership).trans divides
  · intro divides
    induction indices using Finset.induction_on with
    | empty => simp [badModulus]
    | @insert index indices outside inductionHypothesis =>
      rw [badModulus, Finset.prod_insert outside]
      have coprime := (badModulus_prime_coprime indices index outside).pow_left (primeAt index)
      apply coprime.mul_dvd_of_dvd_of_dvd
      · exact divides index (Finset.mem_insert_self _ _)
      · apply inductionHypothesis
        exact fun other membership => divides other (Finset.mem_insert_of_mem membership)

theorem bad_intersection_iff (number length : ℕ) (indices : Finset ℕ)
    (bound : number < primorial length) :
    (∀ index ∈ indices, primeAt index ^ primeAt index ∣ arithmeticDerivative (primeBaseExp number)) ↔
      (∀ index ∈ indices, digit number index = 0) ∧
        modularLog (badModulus indices) number length = 0 := by
  constructor
  · intro bad
    have zeros : ∀ index ∈ indices, digit number index = 0 :=
      fun index membership => bad_prime_digit_zero number index (bad index membership)
    exact ⟨zeros,
      (derivative_dvd_iff_modularLog_zero (badModulus indices) number length bound
        (badModulus_coprime number indices zeros)).mp ((badModulus_dvd_iff indices _).mpr bad)⟩
  · intro condition
    exact (badModulus_dvd_iff indices _).mp
      ((derivative_dvd_iff_modularLog_zero (badModulus indices) number length bound
        (badModulus_coprime number indices condition.1)).mpr condition.2)

theorem digit_block_lower (residue entry block index lower : ℕ)
    (lowerBound : lower < index) :
    digit ((residue + primorial index * entry) + primorial (index + 1) * block) lower =
      digit residue lower := by
  rw [digit_add_primorial_mul _ block lower (index + 1) (by omega),
    digit_add_primorial_mul residue entry lower index lowerBound]

theorem bad_intersection_slice (residue entry block index truncation : ℕ)
    (indices : Finset ℕ) (residueBound : residue < primorial index)
    (entryBound : entry < primeAt index) (indicesBound : ∀ lower ∈ indices, lower < index)
    (truncationBound : index + 1 ≤ truncation)
    (numberBound : (residue + primorial index * entry) + primorial (index + 1) * block <
      primorial truncation) :
    (∀ lower ∈ indices, primeAt lower ^ primeAt lower ∣ arithmeticDerivative
      (primeBaseExp ((residue + primorial index * entry) + primorial (index + 1) * block))) ↔
      (∀ lower ∈ indices, digit residue lower = 0) ∧
        (entry : ZMod (badModulus indices)) * (primeAt index : ZMod (badModulus indices))⁻¹ +
          (modularLog (badModulus indices) residue index +
            modularLog (badModulus indices) (primorial (index + 1) * block) truncation) = 0 := by
  rw [bad_intersection_iff _ truncation indices numberBound,
    modularLog_block_affine _ residue entry block index truncation residueBound entryBound truncationBound]
  apply and_congr_left
  intro _
  apply forall_congr'
  intro lower
  apply forall_congr'
  intro membership
  rw [digit_block_lower residue entry block index lower (indicesBound lower membership)]

noncomputable def badIndicator (indices : Finset ℕ) (number : ℕ) : ℝ := by
  classical
  exact if ∀ index ∈ indices,
    primeAt index ^ primeAt index ∣ arithmeticDerivative (primeBaseExp number) then 1 else 0

noncomputable def zeroIndicator (indices : Finset ℕ) (number : ℕ) : ℝ := by
  classical
  exact if ∀ index ∈ indices, digit number index = 0 then 1 else 0

theorem badIndicator_bounds (indices : Finset ℕ) (number : ℕ) :
    0 ≤ badIndicator indices number ∧ badIndicator indices number ≤ 1 := by
  classical
  unfold badIndicator
  split_ifs <;> norm_num

theorem zeroIndicator_bounds (indices : Finset ℕ) (number : ℕ) :
    0 ≤ zeroIndicator indices number ∧ zeroIndicator indices number ≤ 1 := by
  classical
  unfold zeroIndicator
  split_ifs <;> norm_num

theorem bad_intersection_slice_error (residue block index : ℕ) (indices : Finset ℕ)
    (residueBound : residue < primorial index) (indicesBound : ∀ lower ∈ indices, lower < index) :
    |(∑ entry ∈ Finset.range (primeAt index), badIndicator indices
        ((residue + primorial index * entry) + primorial (index + 1) * block)) -
      zeroIndicator indices residue * ((primeAt index : ℝ) / (badModulus indices : ℝ))| ≤
        zeroIndicator indices residue := by
  classical
  let upper := primorial (index + 1) * (block + 1)
  let truncation := upper.log2 + 1 + (index + 1)
  have truncationBound : index + 1 ≤ truncation := by omega
  have allBound : ∀ entry < primeAt index,
      (residue + primorial index * entry) + primorial (index + 1) * block < primorial truncation := by
    intro entry entryBound
    have residueEntryBound : residue + primorial index * entry < primorial (index + 1) := by
      rw [primorial_succ]
      have := Nat.mul_le_mul_left (primorial index) (Nat.succ_le_of_lt entryBound)
      nlinarith
    have numberBound : (residue + primorial index * entry) + primorial (index + 1) * block < upper := by
      dsimp [upper]
      nlinarith
    apply numberBound.trans_le
    exact (Nat.lt_log2_self.trans_le ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (show upper.log2 + 1 ≤ truncation by omega)).trans (two_pow_le_primorial truncation))).le
  by_cases zeros : ∀ lower ∈ indices, digit residue lower = 0
  · have outside : index ∉ indices := by
      intro membership
      have := indicesBound index membership
      omega
    let coefficient := (ZMod.unitOfCoprime (primeAt index)
      (badModulus_prime_coprime indices index outside))⁻¹
    let shift := modularLog (badModulus indices) residue index +
      modularLog (badModulus indices) (primorial (index + 1) * block) truncation
    have sameSum :
        (∑ entry ∈ Finset.range (primeAt index), badIndicator indices
          ((residue + primorial index * entry) + primorial (index + 1) * block)) =
        (((Finset.range (primeAt index)).filter (fun entry : ℕ =>
          (coefficient : ZMod (badModulus indices)) * (entry : ZMod (badModulus indices)) + shift = 0)).card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      simp only [Finset.sum_filter, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      apply Finset.sum_congr rfl
      intro entry membership
      have characterization := bad_intersection_slice residue entry block index truncation indices
        residueBound (Finset.mem_range.mp membership) indicesBound truncationBound
        (allBound entry (Finset.mem_range.mp membership))
      unfold badIndicator
      simp only [characterization, and_iff_right zeros]
      dsimp [coefficient, shift, ZMod.unitOfCoprime]
      rw [mul_comm]
      apply ite_congr
      · apply propext
        constructor <;> intro condition <;> exact condition
      · intro _
        rfl
      · intro _
        rfl
    rw [sameSum]
    simp only [zeroIndicator, if_pos zeros, one_mul]
    exact affine_count_error (badModulus indices) (primeAt index)
      (badModulus_pos indices) coefficient shift
  · have zeroSum :
        (∑ entry ∈ Finset.range (primeAt index), badIndicator indices
          ((residue + primorial index * entry) + primorial (index + 1) * block)) = 0 := by
      apply Finset.sum_eq_zero
      intro entry membership
      have characterization := bad_intersection_slice residue entry block index truncation indices
        residueBound (Finset.mem_range.mp membership) indicesBound truncationBound
        (allBound entry (Finset.mem_range.mp membership))
      simp only [badIndicator, characterization, zeros, false_and, if_false]
    rw [zeroSum]
    simp [zeroIndicator, zeros]

theorem zeroIndicator_eq_digit_product (indices : Finset ℕ) (length : ℕ)
    (indicesBound : ∀ index ∈ indices, index < length) (number : Fin (primorial length)) :
    zeroIndicator indices number.val =
      ∏ index : Fin length, (if index.val ∈ indices then
        if digitsOf length number index = zeroDigit index.val then (1 : ℝ) else 0 else 1) := by
  classical
  by_cases zeros : ∀ index ∈ indices, digit number.val index = 0
  · rw [zeroIndicator, if_pos zeros]
    symm
    apply Finset.prod_eq_one
    intro index _
    by_cases membership : index.val ∈ indices
    · have same : digitsOf length number index = zeroDigit index.val := by
        apply Fin.ext
        exact zeros index.val membership
      simp [membership, same]
    · simp [membership]
  · rw [zeroIndicator, if_neg zeros]
    push Not at zeros
    obtain ⟨index, membership, nonzero⟩ := zeros
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ (⟨index, indicesBound index membership⟩ : Fin length))
    have different : digitsOf length number ⟨index, indicesBound index membership⟩ ≠ zeroDigit index := by
      intro same
      exact nonzero (congrArg Fin.val same)
    simp [membership, different]

set_option maxHeartbeats 1000000 in
theorem sum_zeroIndicator (indices : Finset ℕ) (length : ℕ)
    (indicesBound : ∀ index ∈ indices, index < length) :
    (∑ number ∈ Finset.range (primorial length), zeroIndicator indices number) =
      ∏ index : Fin length, (if index.val ∈ indices then (1 : ℝ) else primeAt index.val) := by
  classical
  calc
    _ = ∑ number : Fin (primorial length), zeroIndicator indices number.val :=
      (Fin.sum_univ_eq_sum_range _ _).symm
    _ = ∑ number : Fin (primorial length), ∏ index : Fin length,
        (if index.val ∈ indices then
          if digitsOf length number index = zeroDigit index.val then (1 : ℝ) else 0 else 1) := by
      apply Finset.sum_congr rfl
      intro number _
      exact zeroIndicator_eq_digit_product indices length indicesBound number
    _ = ∑ vector : DigitVector length, ∏ index : Fin length,
        (if index.val ∈ indices then
          if vector index = zeroDigit index.val then (1 : ℝ) else 0 else 1) :=
      sum_over_digits length (fun vector => ∏ index : Fin length,
        if index.val ∈ indices then
          if vector index = zeroDigit index.val then (1 : ℝ) else 0 else 1)
    _ = ∏ index : Fin length, ∑ entry : Fin (primeAt index.val),
        (if index.val ∈ indices then if entry = zeroDigit index.val then (1 : ℝ) else 0 else 1) :=
      (Fintype.prod_sum (fun (index : Fin length) (entry : Fin (primeAt index.val)) =>
        if index.val ∈ indices then if entry = zeroDigit index.val then (1 : ℝ) else 0 else 1)).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro index _
      by_cases membership : index.val ∈ indices <;> simp [membership]

theorem average_zeroIndicator (indices : Finset ℕ) (length : ℕ)
    (indicesBound : ∀ index ∈ indices, index < length) :
    (∑ number ∈ Finset.range (primorial length), zeroIndicator indices number) /
      (primorial length : ℝ) = ∏ index ∈ indices, (1 / (primeAt index : ℝ)) := by
  classical
  rw [sum_zeroIndicator indices length indicesBound]
  have productCast : (∏ index : Fin length, (primeAt index.val : ℝ)) = primorial length := by
    calc
      _ = ∏ index ∈ Finset.range length, (primeAt index : ℝ) :=
        Fin.prod_univ_eq_prod_range (fun index => (primeAt index : ℝ)) length
      _ = _ := (Nat.cast_prod _ _).symm
  rw [← productCast, ← Finset.prod_div_distrib]
  calc
    _ = ∏ index : Fin length,
        (if index.val ∈ indices then (1 / (primeAt index.val : ℝ)) else 1) := by
      apply Finset.prod_congr rfl
      intro index _
      have nonzero : (primeAt index.val : ℝ) ≠ 0 := by exact_mod_cast (primeAt_pos index.val).ne'
      by_cases membership : index.val ∈ indices <;> simp [membership, nonzero]
    _ = ∏ index ∈ Finset.range length,
        (if index ∈ indices then (1 / (primeAt index : ℝ)) else 1) :=
      Fin.prod_univ_eq_prod_range
        (fun index => if index ∈ indices then (1 / (primeAt index : ℝ)) else 1) length
    _ = ∏ index ∈ indices, (1 / (primeAt index : ℝ)) := by
      symm
      have subset : indices ⊆ Finset.range length := by
        intro index membership
        exact Finset.mem_range.mpr (indicesBound index membership)
      calc
        _ = ∏ index ∈ indices, (if index ∈ indices then (1 / (primeAt index : ℝ)) else 1) := by
          apply Finset.prod_congr rfl
          intro index membership
          rw [if_pos membership]
        _ = _ := Finset.prod_subset subset (fun index _ outside => if_neg outside)

noncomputable def intersectionDensity (indices : Finset ℕ) : ℝ :=
  (∏ index ∈ indices, (1 / (primeAt index : ℝ))) / (badModulus indices : ℝ)

theorem intersectionDensity_bounds (indices : Finset ℕ) :
    0 ≤ intersectionDensity indices ∧ intersectionDensity indices ≤ 1 := by
  have productNonnegative : (0 : ℝ) ≤ ∏ index ∈ indices, (1 / (primeAt index : ℝ)) :=
    Finset.prod_nonneg (fun index _ => by positivity)
  have productBound : (∏ index ∈ indices, (1 / (primeAt index : ℝ))) ≤ (1 : ℝ) := by
    apply Finset.prod_le_one
    · intro index _
      positivity
    · intro index _
      have primeBound : (1 : ℝ) ≤ primeAt index := by exact_mod_cast (primeAt_two_le index).trans' (by decide)
      simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) primeBound
  have modulusPositive : (0 : ℝ) < badModulus indices := by exact_mod_cast badModulus_pos indices
  have modulusBound : (1 : ℝ) ≤ badModulus indices := by exact_mod_cast badModulus_pos indices
  constructor
  · exact div_nonneg productNonnegative modulusPositive.le
  · apply (div_le_iff₀ modulusPositive).mpr
    nlinarith

theorem intersection_block_error (block index : ℕ) (indices : Finset ℕ)
    (indicesBound : ∀ lower ∈ indices, lower < index) :
    |(∑ offset ∈ Finset.range (primorial (index + 1)),
        badIndicator indices (primorial (index + 1) * block + offset)) -
      (primorial (index + 1) : ℝ) * intersectionDensity indices| ≤ (primorial index : ℝ) := by
  classical
  let zeroTotal := ∑ residue ∈ Finset.range (primorial index), zeroIndicator indices residue
  have zeroTotalBound : zeroTotal ≤ (primorial index : ℝ) := by
    calc
      _ ≤ ∑ _residue ∈ Finset.range (primorial index), (1 : ℝ) :=
        Finset.sum_le_sum (fun residue _ => (zeroIndicator_bounds indices residue).2)
      _ = _ := by simp
  have zeroTotalEquality : zeroTotal = (primorial index : ℝ) *
      (∏ lower ∈ indices, (1 / (primeAt lower : ℝ))) := by
    have average := average_zeroIndicator indices index indicesBound
    have nonzero : (primorial index : ℝ) ≠ 0 := by exact_mod_cast (primorial_pos index).ne'
    apply (div_eq_iff nonzero).mp at average
    simpa only [mul_comm] using average
  have blockSum :
      (∑ offset ∈ Finset.range (primorial (index + 1)),
        badIndicator indices (primorial (index + 1) * block + offset)) =
      ∑ residue ∈ Finset.range (primorial index),
        ∑ entry ∈ Finset.range (primeAt index),
          badIndicator indices ((residue + primorial index * entry) + primorial (index + 1) * block) := by
    rw [primorial_succ, sum_range_blocks, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro residue _
    apply Finset.sum_congr rfl
    intro entry _
    congr 1
    ring
  have center : (primorial (index + 1) : ℝ) * intersectionDensity indices =
      zeroTotal * ((primeAt index : ℝ) / (badModulus indices : ℝ)) := by
    rw [zeroTotalEquality, intersectionDensity, primorial_succ, Nat.cast_mul]
    ring
  rw [blockSum, center]
  have sumCenter : zeroTotal * ((primeAt index : ℝ) / (badModulus indices : ℝ)) =
      ∑ residue ∈ Finset.range (primorial index),
        zeroIndicator indices residue * ((primeAt index : ℝ) / (badModulus indices : ℝ)) := by
    rw [← Finset.sum_mul]
  rw [sumCenter, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ residue ∈ Finset.range (primorial index),
        |(∑ entry ∈ Finset.range (primeAt index), badIndicator indices
          ((residue + primorial index * entry) + primorial (index + 1) * block)) -
          zeroIndicator indices residue * ((primeAt index : ℝ) / (badModulus indices : ℝ))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ zeroTotal := Finset.sum_le_sum (fun residue membership =>
      bad_intersection_slice_error residue block index indices (Finset.mem_range.mp membership) indicesBound)
    _ ≤ _ := zeroTotalBound

theorem intersection_average_tendsto (indices : Finset ℕ) :
    Tendsto (fun count : ℕ => (∑ number ∈ Finset.range count, badIndicator indices number) / (count : ℝ))
      atTop (𝓝 (intersectionDensity indices)) := by
  apply average_limit_of_block_counts _ _ (badIndicator_bounds indices)
    (intersectionDensity_bounds indices).1 (intersectionDensity_bounds indices).2
  intro error positive
  have primesGrow : Tendsto (fun index : ℕ => (primeAt index : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp primeAt_strictMono.tendsto_atTop
  have vanishing : Tendsto (fun index : ℕ => (1 : ℝ) / (primeAt index : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop primesGrow
  have eventuallySmall := Metric.tendsto_nhds.mp vanishing error positive
  obtain ⟨index, small⟩ := Filter.eventually_atTop.mp eventuallySmall
  let chosen := max index (indices.sup id + 1)
  have chosenBound : ∀ lower ∈ indices, lower < chosen := by
    intro lower membership
    have bound : lower ≤ indices.sup id := Finset.le_sup (f := id) membership
    exact (Nat.lt_succ_of_le bound).trans_le (le_max_right _ _)
  have chosenSmall : (1 : ℝ) / (primeAt chosen : ℝ) < error := by
    have close := small chosen (le_max_left _ _)
    rw [Real.dist_eq, sub_zero] at close
    exact lt_of_le_of_lt (le_abs_self _) close
  refine ⟨primorial (chosen + 1), primorial_pos _, ?_⟩
  intro block
  apply (intersection_block_error block chosen indices chosenBound).trans
  have primePositive : (0 : ℝ) < primeAt chosen := by exact_mod_cast primeAt_pos chosen
  have reciprocalBound : 1 ≤ (primeAt chosen : ℝ) * error := by
    have := (div_lt_iff₀ primePositive).mp chosenSmall
    nlinarith
  rw [primorial_succ, Nat.cast_mul]
  simpa only [mul_one, mul_assoc] using
    mul_le_mul_of_nonneg_left reciprocalBound (Nat.cast_nonneg (primorial chosen) : (0 : ℝ) ≤ _)

theorem intersectionDensity_eq (indices : Finset ℕ) :
    intersectionDensity indices = ∏ index ∈ indices, (1 / (primeAt index : ℝ) ^ (1 + primeAt index)) := by
  classical
  simp only [intersectionDensity, badModulus, Nat.cast_prod, Nat.cast_pow,
    ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro index _
  rw [pow_add, pow_one]
  rw [div_div]

theorem badIndicator_prod (indices : Finset ℕ) (number : ℕ) :
    badIndicator indices number = ∏ index ∈ indices, badIndicator {index} number := by
  classical
  induction indices using Finset.induction_on with
  | empty => simp [badIndicator]
  | @insert index indices outside ih =>
    rw [Finset.prod_insert outside, ← ih]
    simp only [badIndicator, Finset.mem_insert, forall_eq_or_imp, Finset.mem_singleton,
      forall_eq]
    split_ifs <;> simp_all

noncomputable def goodIndicator (indices : Finset ℕ) (number : ℕ) : ℝ := by
  classical
  exact if ∀ index ∈ indices,
    ¬ primeAt index ^ primeAt index ∣ arithmeticDerivative (primeBaseExp number) then 1 else 0

theorem goodIndicator_expansion (indices : Finset ℕ) (number : ℕ) :
    goodIndicator indices number =
      ∑ subset ∈ indices.powerset, (-1 : ℝ) ^ subset.card * badIndicator subset number := by
  classical
  have product : goodIndicator indices number =
      ∏ index ∈ indices, (1 - badIndicator {index} number) := by
    induction indices using Finset.induction_on with
    | empty => simp [goodIndicator]
    | @insert index indices outside ih =>
      rw [Finset.prod_insert outside, ← ih]
      simp only [goodIndicator, badIndicator, Finset.mem_insert, forall_eq_or_imp,
        Finset.mem_singleton, forall_eq]
      split_ifs <;> simp_all
  rw [product, Finset.prod_sub]
  simp only [Finset.prod_const_one, mul_one, ← badIndicator_prod]

theorem good_average_tendsto (indices : Finset ℕ) :
    Tendsto (fun count : ℕ => (∑ number ∈ Finset.range count, goodIndicator indices number) /
      (count : ℝ)) atTop
      (𝓝 (∏ index ∈ indices, (1 - 1 / (primeAt index : ℝ) ^ (1 + primeAt index)))) := by
  classical
  have limits := tendsto_finsetSum indices.powerset (fun subset _ =>
    (intersection_average_tendsto subset).const_mul ((-1 : ℝ) ^ subset.card))
  simp only [intersectionDensity_eq] at limits
  rw [Finset.prod_sub]
  simp only [Finset.prod_const_one, mul_one]
  convert limits using 1
  ext count
  simp_rw [goodIndicator_expansion]
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro subset _
  rw [← Finset.mul_sum, mul_div_assoc]

noncomputable def indicesBelow (bound : ℕ) : Finset ℕ :=
  (Finset.range bound).filter (fun index => primeAt index < bound)

theorem finiteMean_limit (bound : ℕ) :
    Tendsto (finiteMean bound) atTop (𝓝 (finiteProduct bound)) := by
  classical
  have correspondence : ∀ prime ∈ primesBelow bound,
      ∃ index ∈ indicesBelow bound, primeAt index = prime.val := by
    intro prime membership
    obtain ⟨index, _, equality⟩ := Nat.exists_lt_card_nth_eq prime.property
    change primeAt index = prime.val at equality
    have small := (mem_primesBelow bound prime).mp membership
    refine ⟨index, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, equality⟩
    · have := index_add_two_le_primeAt index
      omega
    · omega
  have product : (∏ index ∈ indicesBelow bound,
      (1 - 1 / (primeAt index : ℝ) ^ (1 + primeAt index))) = finiteProduct bound := by
    apply Finset.prod_bij (fun index _ => ⟨primeAt index, primeAt_prime index⟩)
    · intro index membership
      exact (mem_primesBelow _ _).mpr (Finset.mem_filter.mp membership).2
    · intro left _ right _ same
      exact primeAt_strictMono.injective (congrArg Subtype.val same)
    · intro prime membership
      obtain ⟨index, indexMember, same⟩ := correspondence prime membership
      exact ⟨index, indexMember, Subtype.ext same⟩
    · intro index _
      rfl
  rw [← product]
  convert good_average_tendsto (indicesBelow bound) using 1
  ext count
  unfold finiteMean
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  simp only [Finset.sum_filter, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro number _
  unfold goodIndicator
  congr 1
  apply propext
  constructor
  · intro good index membership
    exact good ⟨primeAt index, primeAt_prime index⟩
      ((mem_primesBelow _ _).mpr (Finset.mem_filter.mp membership).2)
  · intro good prime membership
    obtain ⟨index, indexMember, same⟩ := correspondence prime membership
    simpa only [same] using good index indexMember

theorem geometric_tail_bound (indices : Finset ℕ) (cutoff : ℕ)
    (above : ∀ number ∈ indices, cutoff ≤ number) :
    (∑ number ∈ indices, (2 : ℝ)⁻¹ ^ number) ≤ 2 * (2 : ℝ)⁻¹ ^ cutoff := by
  have summable : Summable (fun number : ℕ => if cutoff ≤ number then (2 : ℝ)⁻¹ ^ number else 0) := by
    apply Summable.of_nonneg_of_le (f := fun number : ℕ => (2 : ℝ)⁻¹ ^ number)
    · intro number
      split_ifs <;> positivity
    · intro number
      split_ifs
      · exact le_rfl
      · positivity
    · simpa only [one_div] using summable_geometric_two
  calc
    _ = ∑ number ∈ indices, (if cutoff ≤ number then (2 : ℝ)⁻¹ ^ number else 0) := by
      apply Finset.sum_congr rfl
      intro number membership
      rw [if_pos (above number membership)]
    _ ≤ ∑' number : ℕ, (if cutoff ≤ number then (2 : ℝ)⁻¹ ^ number else 0) :=
      summable.sum_le_tsum _ (fun number _ => by positivity)
    _ = _ := tsum_geometric_inv_two_ge cutoff

theorem reciprocal_power_le (prime : ℕ) (isPrime : prime.Prime) :
    1 / (prime : ℝ) ^ prime ≤ (2 : ℝ)⁻¹ ^ prime := by
  have bound : (2 : ℝ) ≤ prime := by exact_mod_cast isPrime.two_le
  rw [inv_pow, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by norm_num) bound prime)

theorem singleton_block_upper (lower index block : ℕ) (bound : lower < index) :
    (∑ offset ∈ Finset.range (primorial (index + 1)),
      badIndicator {lower} (primorial (index + 1) * block + offset)) ≤
    (primorial (index + 1) : ℝ) *
      (1 / (primeAt lower : ℝ) ^ (1 + primeAt lower) +
        1 / ((primeAt lower : ℝ) * primeAt index)) := by
  classical
  have indicesBound : ∀ other ∈ ({lower} : Finset ℕ), other < index := by simpa
  have upper := fun residue membership =>
    (abs_le.mp (bad_intersection_slice_error residue block index {lower}
      (Finset.mem_range.mp membership) indicesBound)).2
  have blockSum :
      (∑ offset ∈ Finset.range (primorial (index + 1)),
        badIndicator {lower} (primorial (index + 1) * block + offset)) =
      ∑ residue ∈ Finset.range (primorial index),
        ∑ entry ∈ Finset.range (primeAt index),
          badIndicator {lower} ((residue + primorial index * entry) + primorial (index + 1) * block) := by
    rw [primorial_succ, sum_range_blocks, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro residue _
    apply Finset.sum_congr rfl
    intro entry _
    congr 1
    ring
  have average := average_zeroIndicator {lower} index indicesBound
  simp only [Finset.prod_singleton] at average
  have nonzero : (primorial index : ℝ) ≠ 0 := by exact_mod_cast (primorial_pos index).ne'
  have total := (div_eq_iff nonzero).mp average
  rw [blockSum]
  calc
    _ ≤ ∑ residue ∈ Finset.range (primorial index),
        zeroIndicator {lower} residue * ((primeAt index : ℝ) / badModulus {lower} + 1) := by
      apply Finset.sum_le_sum
      intro residue membership
      have := upper residue membership
      linarith
    _ = _ := by
      rw [← Finset.sum_mul, total, primorial_succ, Nat.cast_mul]
      simp only [badModulus, Finset.prod_singleton, Nat.cast_pow]
      have pzero : (primeAt lower : ℝ) ≠ 0 := by exact_mod_cast (primeAt_pos lower).ne'
      have qzero : (primeAt index : ℝ) ≠ 0 := by exact_mod_cast (primeAt_pos index).ne'
      rw [pow_add, pow_one]
      field_simp
      <;> ring

noncomputable def unionIndicator (indices : Finset ℕ) (number : ℕ) : ℝ := by
  classical
  exact if ∃ index ∈ indices,
    primeAt index ^ primeAt index ∣ arithmeticDerivative (primeBaseExp number) then 1 else 0

theorem unionIndicator_bounds (indices : Finset ℕ) (number : ℕ) :
    0 ≤ unionIndicator indices number ∧ unionIndicator indices number ≤ 1 := by
  classical
  unfold unionIndicator
  split_ifs <;> norm_num

theorem unionIndicator_le_sum (indices : Finset ℕ) (number : ℕ) :
    unionIndicator indices number ≤ ∑ index ∈ indices, badIndicator {index} number := by
  classical
  unfold unionIndicator
  split_ifs with bad
  · obtain ⟨index, membership, bad⟩ := bad
    have value : badIndicator {index} number = 1 := by simp [badIndicator, bad]
    rw [← value]
    exact Finset.single_le_sum (fun other _ => (badIndicator_bounds {other} number).1) membership
  · exact Finset.sum_nonneg (fun index _ => (badIndicator_bounds {index} number).1)

theorem middle_block_upper (cutoff index block : ℕ) (cutoffPositive : 0 < cutoff) :
    (∑ offset ∈ Finset.range (primorial (index + 1)),
      unionIndicator ((Finset.range index).filter (fun lower => cutoff ≤ primeAt lower))
        (primorial (index + 1) * block + offset)) ≤
    (primorial (index + 1) : ℝ) * (2 * (2 : ℝ)⁻¹ ^ cutoff + 1 / cutoff) := by
  classical
  let indices := (Finset.range index).filter (fun lower => cutoff ≤ primeAt lower)
  have weightBound : (∑ lower ∈ indices, 1 / (primeAt lower : ℝ) ^ (1 + primeAt lower)) ≤
      2 * (2 : ℝ)⁻¹ ^ cutoff := by
    calc
      _ ≤ ∑ lower ∈ indices, (2 : ℝ)⁻¹ ^ primeAt lower := by
        apply Finset.sum_le_sum
        intro lower _
        simpa only [primeWeight, one_div] using primeWeight_le_geometric ⟨primeAt lower, primeAt_prime lower⟩
      _ = ∑ prime ∈ indices.image primeAt, (2 : ℝ)⁻¹ ^ prime := by
        rw [Finset.sum_image]
        exact fun _ _ _ _ same => primeAt_strictMono.injective same
      _ ≤ _ := geometric_tail_bound _ cutoff (by
        intro prime membership
        obtain ⟨lower, lowerMember, rfl⟩ := Finset.mem_image.mp membership
        exact (Finset.mem_filter.mp lowerMember).2)
  have errorBound : (∑ lower ∈ indices, 1 / ((primeAt lower : ℝ) * primeAt index)) ≤ 1 / cutoff := by
    have termBound : ∀ lower ∈ indices,
        1 / ((primeAt lower : ℝ) * primeAt index) ≤ 1 / ((cutoff : ℝ) * primeAt index) := by
      intro lower membership
      apply one_div_le_one_div_of_le (mul_pos (by exact_mod_cast cutoffPositive) (by exact_mod_cast primeAt_pos index))
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_filter.mp membership).2)
        (by positivity)
    have cardBound : indices.card ≤ primeAt index :=
      (Finset.card_filter_le _ _).trans (by simpa using (index_add_two_le_primeAt index).trans' (by omega : index ≤ index + 2))
    calc
      _ ≤ ∑ _lower ∈ indices, 1 / ((cutoff : ℝ) * primeAt index) :=
        Finset.sum_le_sum termBound
      _ = (indices.card : ℝ) / ((cutoff : ℝ) * primeAt index) := by simp [div_eq_mul_inv]
      _ ≤ (primeAt index : ℝ) / ((cutoff : ℝ) * primeAt index) :=
        div_le_div_of_nonneg_right (by exact_mod_cast cardBound) (by positivity)
      _ = _ := by
        have qzero : (primeAt index : ℝ) ≠ 0 := by exact_mod_cast (primeAt_pos index).ne'
        field_simp
  calc
    _ ≤ ∑ offset ∈ Finset.range (primorial (index + 1)),
        ∑ lower ∈ indices, badIndicator {lower} (primorial (index + 1) * block + offset) :=
      Finset.sum_le_sum (fun offset _ => unionIndicator_le_sum indices _)
    _ = ∑ lower ∈ indices, ∑ offset ∈ Finset.range (primorial (index + 1)),
        badIndicator {lower} (primorial (index + 1) * block + offset) := Finset.sum_comm
    _ ≤ ∑ lower ∈ indices, (primorial (index + 1) : ℝ) *
        (1 / (primeAt lower : ℝ) ^ (1 + primeAt lower) + 1 / ((primeAt lower : ℝ) * primeAt index)) :=
      Finset.sum_le_sum (fun lower membership =>
        singleton_block_upper lower index block (Finset.mem_range.mp (Finset.mem_filter.mp membership).1))
    _ = (primorial (index + 1) : ℝ) *
        ((∑ lower ∈ indices, 1 / (primeAt lower : ℝ) ^ (1 + primeAt lower)) +
          ∑ lower ∈ indices, 1 / ((primeAt lower : ℝ) * primeAt index)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add weightBound errorBound) (by positivity)

theorem large_tail_bound (cutoff count length : ℕ)
    (countPositive : 0 < count) (bound : count ≤ primorial length) :
    tailFrequency cutoff count ≤ 1 / (count : ℝ) +
      ((length : ℝ) * primorial length / count) * (2 * (2 : ℝ)⁻¹ ^ cutoff) := by
  classical
  let primes := (Finset.range (length * primorial length + 1)).filter
    (fun prime => prime.Prime ∧ cutoff ≤ prime)
  have raw := tail_card_bound cutoff count length bound
  have realBound : (((Finset.range count).filter (fun number => ∃ prime : ℕ,
      prime.Prime ∧ cutoff ≤ prime ∧
        prime ^ prime ∣ arithmeticDerivative (primeBaseExp number))).card : ℝ) ≤
      1 + (length : ℝ) * primorial length * (2 * (2 : ℝ)⁻¹ ^ cutoff) := by
    calc
      _ ≤ (1 : ℝ) + ∑ prime ∈ primes, (((length * primorial length) / (prime ^ prime) : ℕ) : ℝ) := by
        exact_mod_cast raw
      _ ≤ 1 + ∑ prime ∈ primes, ((length : ℝ) * primorial length) / (prime : ℝ) ^ prime := by
        apply add_le_add_right
        apply Finset.sum_le_sum
        intro prime _
        simpa only [Nat.cast_mul, Nat.cast_pow] using
          (Nat.cast_div_le (m := length * primorial length) (n := prime ^ prime) :
            (((length * primorial length) / (prime ^ prime) : ℕ) : ℝ) ≤ _)
      _ ≤ 1 + (length : ℝ) * primorial length * (∑ prime ∈ primes, (2 : ℝ)⁻¹ ^ prime) := by
        rw [Finset.mul_sum]
        apply add_le_add_right
        apply Finset.sum_le_sum
        intro prime membership
        simpa only [mul_one_div] using
          mul_le_mul_of_nonneg_left (reciprocal_power_le prime (Finset.mem_filter.mp membership).2.1)
            (show (0 : ℝ) ≤ (length : ℝ) * primorial length by positivity)
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left
        (geometric_tail_bound primes cutoff (fun prime membership => (Finset.mem_filter.mp membership).2.2))
        (show (0 : ℝ) ≤ (length : ℝ) * primorial length by positivity)) 1
  have ratio := div_le_div_of_nonneg_right realBound (Nat.cast_nonneg count : (0 : ℝ) ≤ count)
  unfold tailFrequency
  calc
    _ ≤ (1 + (length : ℝ) * primorial length * (2 * (2 : ℝ)⁻¹ ^ cutoff)) / count := ratio
    _ = _ := by ring

theorem tail_split (cutoff index count : ℕ) :
    tailFrequency cutoff count ≤
      (∑ number ∈ Finset.range count,
        unionIndicator ((Finset.range index).filter (fun lower => cutoff ≤ primeAt lower)) number) /
        (count : ℝ) + tailFrequency (primeAt index) count := by
  classical
  let middle := (Finset.range count).filter (fun number =>
    ∃ lower ∈ (Finset.range index).filter (fun lower => cutoff ≤ primeAt lower),
      primeAt lower ^ primeAt lower ∣ arithmeticDerivative (primeBaseExp number))
  let large := (Finset.range count).filter (fun number => ∃ prime : ℕ,
    prime.Prime ∧ primeAt index ≤ prime ∧
      prime ^ prime ∣ arithmeticDerivative (primeBaseExp number))
  have cover : (Finset.range count).filter (fun number => ∃ prime : ℕ,
      prime.Prime ∧ cutoff ≤ prime ∧
        prime ^ prime ∣ arithmeticDerivative (primeBaseExp number)) ⊆ middle ∪ large := by
    intro number membership
    obtain ⟨inRange, prime, isPrime, above, bad⟩ := Finset.mem_filter.mp membership
    by_cases high : primeAt index ≤ prime
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨inRange, prime, isPrime, high, bad⟩)
    · obtain ⟨lower, _, same⟩ := Nat.exists_lt_card_nth_eq isPrime
      change primeAt lower = prime at same
      have lowerBound : lower < index := by
        by_contra! opposite
        have := primeAt_strictMono.monotone opposite
        omega
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨inRange, lower, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lowerBound, by omega⟩,
          by simpa only [same] using bad⟩)
  have cardBound := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have realBound : (((Finset.range count).filter (fun number => ∃ prime : ℕ,
      prime.Prime ∧ cutoff ≤ prime ∧
        prime ^ prime ∣ arithmeticDerivative (primeBaseExp number))).card : ℝ) ≤
      (middle.card : ℝ) + large.card := by exact_mod_cast cardBound
  have middleEq : (middle.card : ℝ) = ∑ number ∈ Finset.range count,
      unionIndicator ((Finset.range index).filter (fun lower => cutoff ≤ primeAt lower)) number := by
    simp only [middle, Finset.card_eq_sum_ones, Nat.cast_sum,
      Finset.sum_filter, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, unionIndicator]
  rw [middleEq] at realBound
  simpa only [tailFrequency, large, add_div] using
    div_le_div_of_nonneg_right realBound (Nat.cast_nonneg count : (0 : ℝ) ≤ count)

theorem tail_bound_at_level (cutoff index count : ℕ) (cutoffPositive : 0 < cutoff)
    (lower : primorial (index + 2) ≤ count) (upper : count ≤ primorial (index + 3)) :
    tailFrequency cutoff count ≤ 2 * (2 : ℝ)⁻¹ ^ cutoff + 1 / cutoff +
      1 / (primeAt (index + 1) : ℝ) + 1 / count +
        16 * (primeAt index : ℝ) ^ 2 * (2 : ℝ)⁻¹ ^ primeAt index := by
  have countPositive : 0 < count := (primorial_pos _).trans_le lower
  have countReal : (0 : ℝ) < count := by exact_mod_cast countPositive
  let indices := (Finset.range index).filter (fun lower => cutoff ≤ primeAt lower)
  let error := 2 * (2 : ℝ)⁻¹ ^ cutoff + 1 / cutoff
  have approximation := block_average_error (unionIndicator indices) 0 error
    (unionIndicator_bounds indices) (by norm_num) (by norm_num) (by dsimp [error]; positivity)
    (primorial (index + 1)) count (primorial_pos _) countPositive (by
      intro block
      rw [mul_zero, sub_zero, abs_of_nonneg (Finset.sum_nonneg
        (fun number _ => (unionIndicator_bounds indices _).1))]
      exact middle_block_upper cutoff index block cutoffPositive)
  have remainderBound : (primorial (index + 1) : ℝ) / count ≤ 1 / (primeAt (index + 1) : ℝ) := by
    apply (div_le_iff₀ countReal).mpr
    have qpositive : (0 : ℝ) < primeAt (index + 1) := by exact_mod_cast primeAt_pos _
    rw [one_div_mul_eq_div, le_div_iff₀ qpositive]
    have realLower : (primorial (index + 2) : ℝ) ≤ count := by exact_mod_cast lower
    simpa only [show index + 2 = (index + 1) + 1 by omega, primorial_succ, Nat.cast_mul]
      using realLower
  have largeBound := large_tail_bound (primeAt index) count (index + 3) countPositive upper
  have scaleBound : ((index + 3 : ℕ) : ℝ) * primorial (index + 3) / count ≤
      8 * (primeAt index : ℝ) ^ 2 := by
    have adjacent := primeAt_add_two_le_four_mul index
    have indexBound := index_add_two_le_primeAt index
    have ib : ((index + 3 : ℕ) : ℝ) ≤ 2 * primeAt index := by
      have : index + 3 ≤ 2 * primeAt index := by omega
      exact_mod_cast this
    have pb : (primeAt (index + 2) : ℝ) ≤ 4 * primeAt index := by exact_mod_cast adjacent
    have realLower : (primorial (index + 2) : ℝ) ≤ count := by exact_mod_cast lower
    apply (div_le_iff₀ countReal).mpr
    rw [show index + 3 = (index + 2) + 1 by omega, primorial_succ, Nat.cast_mul]
    have productBound := mul_le_mul ib pb (Nat.cast_nonneg _) (by positivity)
    have timesLower := mul_le_mul_of_nonneg_right productBound
      (Nat.cast_nonneg (primorial (index + 2)) : (0 : ℝ) ≤ _)
    have timesCount := mul_le_mul_of_nonneg_left realLower
      (show (0 : ℝ) ≤ 8 * (primeAt index : ℝ) ^ 2 by positivity)
    nlinarith
  have largeError := mul_le_mul_of_nonneg_right scaleBound
    (show (0 : ℝ) ≤ 2 * (2 : ℝ)⁻¹ ^ primeAt index by positivity)
  have split := tail_split cutoff index count
  rw [sub_zero] at approximation
  have averageBound := (le_abs_self _).trans approximation
  dsimp [error, indices] at averageBound
  linarith

theorem exists_primorial_level (count threshold : ℕ)
    (large : primorial (threshold + 3) ≤ count) :
    ∃ index ≥ threshold, primorial (index + 2) ≤ count ∧ count ≤ primorial (index + 3) := by
  have existsUpper : ∃ index : ℕ, count < primorial (index + 3) := by
    refine ⟨count, ?_⟩
    have grows := count.lt_two_pow_self
    exact grows.trans_le ((Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : count ≤ count + 3)).trans
      (two_pow_le_primorial _))
  let index := Nat.find existsUpper
  have upper : count < primorial (index + 3) := Nat.find_spec existsUpper
  have indexBound : threshold ≤ index := by
    by_contra! small
    have := primorial_mono (by omega : index + 3 ≤ threshold + 3)
    omega
  refine ⟨index, indexBound, ?_, upper.le⟩
  by_cases zero : index = 0
  · have := primorial_mono (by omega : index + 2 ≤ threshold + 3)
    omega
  · have previous := Nat.find_min existsUpper (show index - 1 < index by omega)
    have same : index - 1 + 3 = index + 2 := by omega
    rw [same] at previous
    omega

theorem uniform_tail : ∀ epsilon : ℝ, 0 < epsilon →
    ∃ cutoff : ℕ, ∀ bound ≥ cutoff,
      ∀ᶠ count in atTop, tailFrequency bound count < epsilon := by
  intro epsilon positive
  have primesGrow : Tendsto (fun index : ℕ => (primeAt index : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp primeAt_strictMono.tendsto_atTop
  have reciprocal : Tendsto (fun index : ℕ => (1 : ℝ) / index) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have geometric : Tendsto (fun index : ℕ => (2 : ℝ)⁻¹ ^ index) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have cutoffLimit : Tendsto (fun bound : ℕ => 2 * (2 : ℝ)⁻¹ ^ bound + 1 / (bound : ℝ))
      atTop (𝓝 0) := by
    simpa using (geometric.const_mul 2).add reciprocal
  have polynomial := tendsto_pow_const_mul_const_pow_of_lt_one 2
    (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
  have largeLimit : Tendsto (fun index : ℕ =>
      1 / (primeAt (index + 1) : ℝ) +
        16 * (primeAt index : ℝ) ^ 2 * (2 : ℝ)⁻¹ ^ primeAt index) atTop (𝓝 0) := by
    have first : Tendsto (fun index : ℕ => (1 : ℝ) / primeAt (index + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (primesGrow.comp (tendsto_add_atTop_nat 1))
    have second := (polynomial.comp primeAt_strictMono.tendsto_atTop).const_mul 16
    simpa only [Function.comp_apply, mul_assoc, zero_add, mul_zero] using first.add second
  obtain ⟨cutoff, smallCutoff⟩ := Metric.tendsto_atTop.mp cutoffLimit (epsilon / 3) (by linarith)
  obtain ⟨threshold, smallLarge⟩ := Metric.tendsto_atTop.mp largeLimit (epsilon / 3) (by linarith)
  refine ⟨max cutoff 1, ?_⟩
  intro bound boundLarge
  have cutoffSmall := smallCutoff bound (by omega : cutoff ≤ bound)
  rw [Real.dist_eq, sub_zero] at cutoffSmall
  have countSmall := Metric.tendsto_nhds.mp reciprocal (epsilon / 3) (by linarith)
  filter_upwards [countSmall, eventually_ge_atTop (primorial (threshold + 3))] with count close large
  obtain ⟨index, above, lower, upper⟩ := exists_primorial_level count threshold large
  have largeSmall := smallLarge index above
  rw [Real.dist_eq, sub_zero] at largeSmall close
  have estimate := tail_bound_at_level bound index count (by omega) lower upper
  have a := le_abs_self (2 * (2 : ℝ)⁻¹ ^ bound + 1 / (bound : ℝ))
  have b := le_abs_self (1 / (primeAt (index + 1) : ℝ) +
    16 * (primeAt index : ℝ) ^ 2 * (2 : ℝ)⁻¹ ^ primeAt index)
  have c := le_abs_self (1 / (count : ℝ))
  linarith

end OMA.Work

theorem OMA.solution : type_of% @OMA.S_oeis_a368916.main := by
  intro valuation
  exact OMA.Work.mean_limit_of_finite_limits_and_uniform_tail OMA.Work.finiteMean_limit OMA.Work.uniform_tail
