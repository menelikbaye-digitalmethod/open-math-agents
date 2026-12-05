import OMAStatements.S_oeis_a373848

namespace OMA.R_oeis_a373848_R1

open OMA.S_oeis_a373848

private theorem sum_over {value : ℕ} (support : Finset ℕ) (included : value.primeFactors ⊆ support) :
    ∑ prime ∈ support, value.factorization prime * (value / prime) = D value := by
  unfold D
  symm
  refine Finset.sum_subset included ?_
  intro prime _ absent
  have vanish : value.factorization prime = 0 := Finsupp.notMem_support_iff.mp absent
  simp [vanish]

theorem derivative_mul (left right : ℕ) : D (left * right) = D left * right + left * D right := by
  by_cases leftZero : left = 0
  · simp [leftZero, D]
  by_cases rightZero : right = 0
  · simp [rightZero, D]
  let support := (left * right).primeFactors
  have productNonzero := mul_ne_zero leftZero rightZero
  have leftIn : left.primeFactors ⊆ support := Nat.primeFactors_mono (dvd_mul_right left right) productNonzero
  have rightIn : right.primeFactors ⊆ support := Nat.primeFactors_mono (dvd_mul_left right left) productNonzero
  have fromLeft (prime : ℕ) : left.factorization prime * (left * right / prime) =
      (left.factorization prime * (left / prime)) * right := by
    by_cases divides : prime ∣ left
    · rw [Nat.mul_comm left right, Nat.mul_div_assoc right divides]; ring
    · simp [Nat.factorization_eq_zero_of_not_dvd divides]
  have fromRight (prime : ℕ) : right.factorization prime * (left * right / prime) =
      left * (right.factorization prime * (right / prime)) := by
    by_cases divides : prime ∣ right
    · rw [Nat.mul_div_assoc left divides]; ring
    · simp [Nat.factorization_eq_zero_of_not_dvd divides]
  calc
    D (left * right) = ∑ prime ∈ support, (left.factorization prime + right.factorization prime) *
        (left * right / prime) := by simp [D, support, Nat.factorization_mul leftZero rightZero]
    _ = ∑ prime ∈ support, ((left.factorization prime * (left / prime)) * right +
        left * (right.factorization prime * (right / prime))) := by
      apply Finset.sum_congr rfl
      intro prime _
      rw [add_mul, fromLeft, fromRight]
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sum_over _ leftIn, sum_over _ rightIn]

theorem derivative_prime {prime : ℕ} (isPrime : prime.Prime) : D prime = 1 := by
  simp [D, isPrime.primeFactors, isPrime.factorization_self, Nat.div_self isPrime.pos]

private theorem go_spec (value index : ℕ) : 0 < go value index ∧ (go value index = 1 → value = 0) := by
  induction value using Nat.strong_induction_on generalizing index with
  | h value inductionHyp =>
    cases value with
    | zero => simp [go]
    | succ value =>
      let radix := Nat.nth Nat.Prime index
      have prime : radix.Prime := Nat.prime_nth_prime index
      have tail := inductionHyp ((value + 1) / radix) (Nat.div_lt_self (by omega) prime.one_lt) (index + 1)
      rw [go]
      refine ⟨Nat.mul_pos (pow_pos prime.pos _) tail.1, fun equal => ?_⟩
      have quotient := tail.2 (Nat.eq_one_of_mul_eq_one_left equal)
      have power : radix ^ ((value + 1) % radix) = 1 := Nat.eq_one_of_mul_eq_one_right equal
      have remZero : (value + 1) % radix = 0 := by
        by_contra nonzero
        exact (one_lt_pow₀ prime.one_lt nonzero).ne' power
      have total := Nat.mod_add_div (value + 1) radix
      simp [quotient, remZero] at total

private theorem tail_odd (value index : ℕ) (nonfirst : 0 < index) : Odd (go value index) := by
  induction value using Nat.strong_induction_on generalizing index with
  | h value inductionHyp =>
    cases value with
    | zero => simp [go]
    | succ value =>
      let radix := Nat.nth Nat.Prime index
      have prime : radix.Prime := Nat.prime_nth_prime index
      have lower : index + 2 ≤ radix := Nat.add_two_le_nth_prime index
      have odd := prime.odd_of_ne_two (by omega)
      rw [go]
      exact odd.pow.mul (inductionHyp _ (Nat.div_lt_self (by omega) prime.one_lt) _ (by omega))

theorem tail_factor_parity (value index : ℕ) (nonfirst : 0 < index) :
    ArithmeticFunction.cardFactors (go value index) % 2 = value % 2 := by
  induction value using Nat.strong_induction_on generalizing index with
  | h value inductionHyp =>
    cases value with
    | zero => simp [go]
    | succ value =>
      let radix := Nat.nth Nat.Prime index
      have prime : radix.Prime := Nat.prime_nth_prime index
      have lower : index + 2 ≤ radix := Nat.add_two_le_nth_prime index
      have odd : radix % 2 = 1 := Nat.odd_iff.mp (prime.odd_of_ne_two (by omega))
      have nextParity := inductionHyp ((value + 1) / radix) (Nat.div_lt_self (by omega) prime.one_lt) (index + 1) (by omega)
      have divided := congrArg (fun number : ℕ => number % 2) (Nat.mod_add_div (value + 1) radix)
      change (((value + 1) % radix + radix * ((value + 1) / radix)) % 2) = (value + 1) % 2 at divided
      rw [Nat.add_mod, Nat.mul_mod, odd, one_mul, Nat.mod_mod] at divided
      rw [go]
      change ArithmeticFunction.cardFactors (radix ^ ((value + 1) % radix) * go ((value + 1) / radix) (index + 1)) % 2 = _
      rw [ArithmeticFunction.cardFactors_mul (pow_ne_zero _ prime.ne_zero) (go_spec _ _).1.ne',
        ArithmeticFunction.cardFactors_apply_prime_pow prime, Nat.add_mod, nextParity]
      exact divided

theorem first_digit (value : ℕ) : pbe value = 2 ^ (value % 2) * go (value / 2) 1 := by
  cases value <;> simp [pbe, go, Nat.nth_prime_zero_eq_two]

private theorem tail_avoids {prime : ℕ} (isPrime : prime.Prime) (value index : ℕ)
    (before : prime < Nat.nth Nat.Prime index) : ¬ prime ∣ go value index := by
  induction value using Nat.strong_induction_on generalizing index with
  | h value inductionHyp =>
    cases value with
    | zero => simpa [go] using isPrime.not_dvd_one
    | succ value =>
      let radix := Nat.nth Nat.Prime index
      have radixPrime : radix.Prime := Nat.prime_nth_prime index
      have increasing : radix < Nat.nth Nat.Prime (index + 1) := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self index)
      rw [go]
      intro multiple
      rcases isPrime.dvd_mul.mp multiple with digit | tail
      · exact before.ne ((Nat.prime_dvd_prime_iff_eq isPrime radixPrime).mp (isPrime.dvd_of_dvd_pow digit))
      · exact inductionHyp _ (Nat.div_lt_self (by omega) radixPrime.one_lt) _ (before.trans increasing) tail

theorem digit_exponent_lt {prime : ℕ} (isPrime : prime.Prime) (value index : ℕ) :
    (go value index).factorization prime < prime := by
  induction value using Nat.strong_induction_on generalizing index with
  | h value inductionHyp =>
    cases value with
    | zero => simpa [go] using isPrime.pos
    | succ value =>
      let radix := Nat.nth Nat.Prime index
      have radixPrime : radix.Prime := Nat.prime_nth_prime index
      rw [go]
      change (radix ^ ((value + 1) % radix) * go ((value + 1) / radix) (index + 1)).factorization prime < prime
      rw [Nat.factorization_mul (pow_ne_zero _ radixPrime.ne_zero) (go_spec _ _).1.ne', Finsupp.add_apply]
      by_cases same : prime = radix
      · have before : prime < Nat.nth Nat.Prime (index + 1) := same ▸ (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self index))
        rw [Nat.factorization_eq_zero_of_not_dvd (tail_avoids isPrime _ _ before), add_zero, same, Nat.factorization_pow_self radixPrime]
        exact Nat.mod_lt _ radixPrime.pos
      · have absent : ¬ prime ∣ radix ^ ((value + 1) % radix) := fun divides =>
          same ((Nat.prime_dvd_prime_iff_eq isPrime radixPrime).mp (isPrime.dvd_of_dvd_pow divides))
        rw [Nat.factorization_eq_zero_of_not_dvd absent, zero_add]
        exact inductionHyp _ (Nat.div_lt_self (by omega) radixPrime.one_lt) _

theorem derivative_prime_power {prime : ℕ} (isPrime : prime.Prime) (exponent : ℕ) :
    D (prime ^ (exponent + 1)) = (exponent + 1) * prime ^ exponent := by
  induction exponent with
  | zero => simpa using derivative_prime isPrime
  | succ exponent inductionHyp =>
    rw [pow_succ prime (exponent + 1), derivative_mul, inductionHyp, derivative_prime isPrime, pow_succ prime exponent]
    ring

theorem high_prime_power_ne {value prime : ℕ} (isPrime : prime.Prime) (multiple : prime ^ prime ∣ value) :
    D value ≠ pbe value := by
  intro fixed
  let pred := prime - 1
  have asSucc : prime = pred + 1 := by have := isPrime.pos; dsimp [pred]; omega
  have primePower : D (prime ^ prime) = prime ^ prime := by
    calc
      _ = D (prime ^ (pred + 1)) := congrArg (fun exponent : ℕ => D (prime ^ exponent)) asSucc
      _ = (pred + 1) * prime ^ pred := derivative_prime_power isPrime pred
      _ = prime ^ pred * prime := by rw [← asSucc, mul_comm]
      _ = prime ^ (pred + 1) := (pow_succ prime pred).symm
      _ = prime ^ prime := congrArg (fun exponent : ℕ => prime ^ exponent) asSucc.symm
  obtain ⟨unit, repr⟩ := multiple
  have divides : prime ^ prime ∣ D value := by
    rw [repr, derivative_mul, primePower]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)
  rw [fixed] at divides
  exact (not_le_of_gt (digit_exponent_lt isPrime value 0)) ((isPrime.pow_dvd_iff_le_factorization (go_spec value 0).1.ne').mp divides)

theorem fixed_multiplicity {value prime : ℕ} (nonzero : value ≠ 0) (fixed : D value = pbe value)
    (isPrime : prime.Prime) (divides : prime ∣ value) : value.factorization prime < prime ∧
      value.factorization prime = (pbe value).factorization prime + 1 := by
  have small : value.factorization prime < prime := by
    by_contra! large
    exact high_prime_power_ne isPrime ((isPrime.pow_dvd_iff_le_factorization nonzero).2 large) fixed
  let pred := value.factorization prime - 1
  have asSucc : value.factorization prime = pred + 1 := by
    have := isPrime.factorization_pos_of_dvd nonzero divides
    dsimp [pred]; omega
  obtain ⟨unit, repr⟩ := (isPrime.pow_dvd_iff_le_factorization nonzero).2 asSucc.ge
  have unitFree : ¬ prime ∣ unit := by
    rintro ⟨rest, hrest⟩
    apply Nat.pow_succ_factorization_not_dvd nonzero isPrime
    refine ⟨rest, ?_⟩
    rw [asSucc, repr, hrest, pow_succ prime (pred + 1)]; ring
  have expression : D value = prime ^ pred * ((pred + 1) * unit + prime * D unit) := by
    rw [repr, derivative_mul, derivative_prime_power isPrime, pow_succ prime pred]; ring
  have partFree : ¬ prime ∣ (pred + 1) * unit + prime * D unit := by
    intro dividesSum
    have dividesProduct := (Nat.dvd_add_iff_left (dvd_mul_right prime (D unit))).2 dividesSum
    rcases isPrime.dvd_mul.mp dividesProduct with exponentDiv | inUnit
    · have lower := Nat.le_of_dvd (Nat.succ_pos pred) exponentDiv; omega
    · exact unitFree inUnit
  have partNonzero : (pred + 1) * unit + prime * D unit ≠ 0 := by
    intro zero; apply partFree; rw [zero]; exact dvd_zero _
  refine ⟨small, ?_⟩
  rw [← fixed, expression, Nat.factorization_mul (pow_ne_zero _ isPrime.ne_zero) partNonzero,
    Finsupp.add_apply, Nat.factorization_pow_self isPrime, Nat.factorization_eq_zero_of_not_dvd partFree, add_zero]
  exact asSucc

theorem six_fixed : D 6 = pbe 6 := by
  have left : D 6 = 5 := by
    change D (2 * 3) = 5
    rw [derivative_mul, derivative_prime Nat.prime_two, derivative_prime Nat.prime_three]
  have right : pbe 6 = 5 := by norm_num [pbe, go, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five]
  exact left.trans right.symm

theorem prime_square_ne {prime : ℕ} (isPrime : prime.Prime) : D (prime * prime) ≠ pbe (prime * prime) := by
  intro fixed
  have equal : prime + prime = 2 ^ ((prime * prime) % 2) * go ((prime * prime) / 2) 1 := by
    simpa [derivative_mul, derivative_prime isPrime, first_digit] using fixed
  by_cases two : prime = 2
  · subst prime
    have odd := tail_odd 2 1 (by decide)
    have value : 4 = go 2 1 := by simpa using equal
    rw [← value] at odd
    exact (by decide : ¬ Odd (4 : ℕ)) odd
  · obtain ⟨half, form⟩ := isPrime.odd_of_ne_two two
    have square : prime * prime = 4 * (half * half + half) + 1 := by rw [form]; ring
    have oddSquare : (prime * prime) % 2 = 1 := by rw [square]; omega
    rw [oddSquare, pow_one] at equal
    have tailValue : go ((prime * prime) / 2) 1 = prime := by omega
    have parity := tail_factor_parity ((prime * prime) / 2) 1 (by decide)
    rw [tailValue, ArithmeticFunction.cardFactors_apply_prime isPrime, square] at parity
    omega

def H1 : Prop := ∀ small large : ℕ, small.Prime → large.Prime → small < large →
  pbe (small * large) = small + large → small * large = 6

def H2 : Prop := ∀ cofactor prime : ℕ, 1 < cofactor → ¬ cofactor.Prime → prime.Prime →
  (∀ divisor ∈ cofactor.primeFactors, divisor ≤ prime) →
  (∀ divisor ∈ (cofactor * prime).primeFactors, (cofactor * prime).factorization divisor < divisor ∧
    (cofactor * prime).factorization divisor = (pbe (cofactor * prime)).factorization divisor + 1) →
  pbe (cofactor * prime) ≠ cofactor + prime * D cofactor

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a373848.main := by
  intro pair many value fixed
  have positive : 1 < value := by
    by_contra! small
    have vanish : D value = 0 := by interval_cases value <;> simp [D]
    have nonzero : 0 < pbe value := (go_spec value 0).1
    omega
  have composite : ¬ value.Prime := by
    intro prime
    have only : go value 0 = 1 := fixed.symm.trans (derivative_prime prime)
    have := (go_spec value 0).2 only
    omega
  let existsPrime := Nat.nonempty_primeFactors.mpr positive
  let prime := value.primeFactors.max' existsPrime
  have member : prime ∈ value.primeFactors := Finset.max'_mem _ _
  have primeProof := Nat.prime_of_mem_primeFactors member
  let cofactor := value / prime
  have product : cofactor * prime = value := Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors member)
  have greater : 1 < cofactor := by
    by_contra notGreater
    have cases := Nat.le_one_iff_eq_zero_or_eq_one.mp (le_of_not_gt notGreater)
    rcases cases with absent | one
    · rw [absent, zero_mul] at product; omega
    · rw [one, one_mul] at product; exact composite (product ▸ primeProof)
  have maximal (divisor : ℕ) (inside : divisor ∈ cofactor.primeFactors) : divisor ≤ prime :=
    Finset.le_max' _ _ (Nat.primeFactors_mono (show cofactor ∣ value from ⟨prime, product.symm⟩) (by omega) inside)
  have linear : pbe (cofactor * prime) = cofactor + prime * D cofactor := by
    calc
      _ = D (cofactor * prime) := by rw [product]; exact fixed.symm
      _ = _ := by rw [derivative_mul, derivative_prime primeProof]; ring
  by_cases primeCofactor : cofactor.Prime
  · have order := maximal cofactor primeCofactor.mem_primeFactors_self
    by_cases same : cofactor = prime
    · rw [same] at product
      exact (prime_square_ne primeProof (product ▸ fixed)).elim
    · rw [← product]
      exact pair cofactor prime primeCofactor primeProof (by omega) (by simpa [derivative_prime primeCofactor] using linear)
  · apply False.elim
    apply many cofactor prime greater primeCofactor primeProof maximal _ linear
    rw [product]
    intro divisor included
    exact fixed_multiplicity (by omega) fixed (Nat.prime_of_mem_primeFactors included) (Nat.dvd_of_mem_primeFactors included)

end OMA.R_oeis_a373848_R1
