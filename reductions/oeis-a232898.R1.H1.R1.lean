import OMAReductions.R_oeis_a232898_R1

namespace OMA.R_oeis_a232898_R1_H1_R1

def H1 : Prop := ∀ prime residue : ℕ, prime.Prime → 7 ≤ prime → 2 * residue < prime →
  ∃ high low : ℕ, 2 * high < prime ∧ 2 * low < prime ∧ 0 < low + prime * high ∧
    (low + Nat.centralBinom low * Nat.centralBinom high) % prime = residue

def H2 : Prop := ∀ prime exponent residue : ℕ, prime.Prime → 2 ≤ exponent → Odd (prime ^ exponent) →
  residue < prime ^ exponent → (∀ index : ℕ, 0 < index → index ≤ exponent → 2 * (residue % prime ^ index) < prime ^ index) →
  ∃ witness : ℕ, 1 ≤ witness ∧ 2 * witness ≤ (prime ^ exponent) ^ 2 + 6 ∧
    (Nat.centralBinom witness + witness) % (prime ^ exponent) = residue

def H3 : Prop := ∀ modulus residue : ℕ, 1 < modulus → Odd modulus → ¬ IsPrimePow modulus → residue < modulus →
  (∀ prime ∈ modulus.primeFactors, ∀ index : ℕ, 0 < index → index ≤ modulus.factorization prime →
    2 * (residue % prime ^ index) < prime ^ index) →
  (∀ prime ∈ modulus.primeFactors, 7 ≤ prime →
    (modulus / prime ^ modulus.factorization prime) ^ 2 % prime = 1 ∨
    (modulus / prime ^ modulus.factorization prime) ^ 2 % prime + 1 = prime) →
  ∃ witness : ℕ, 1 ≤ witness ∧ 2 * witness ≤ modulus ^ 2 + 6 ∧
    (Nat.centralBinom witness + witness) % modulus = residue

open Finset
open scoped Function

theorem carries_bound {prime witness : ℕ} (isPrime : prime.Prime) (places : Finset ℕ)
    (carry : ∀ index ∈ places, 0 < index ∧ prime ^ index ≤ witness % prime ^ index + witness % prime ^ index) :
    places.card ≤ (Nat.centralBinom witness).factorization prime := by
  have kummer : (Nat.centralBinom witness).factorization prime =
      ((Ico 1 (Nat.log prime (witness + witness) + 1)).filter
        fun index => prime ^ index ≤ witness % prime ^ index + witness % prime ^ index).card := by
    simpa only [Nat.centralBinom, two_mul] using
      (Nat.factorization_choose' (n := witness) (k := witness) isPrime (Nat.lt_succ_self _))
  rw [kummer]
  apply Finset.card_le_card
  intro index member
  obtain ⟨positive, enough⟩ := carry index member
  have powerBound := enough.trans (Nat.add_le_add (Nat.mod_le _ _) (Nat.mod_le _ _))
  have indexBound := Nat.le_log_of_pow_le isPrime.one_lt powerBound
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨positive, by omega⟩, enough⟩

theorem high_carry {prime exponent extra witness digit index : ℕ} (isPrime : prime.Prime)
    (digitBound : digit < prime ^ exponent) (low : exponent < index) (high : index ≤ exponent + extra)
    (aligned : witness + prime ^ exponent ≡ digit [MOD prime ^ (exponent + extra)]) :
    prime ^ index ≤ witness % prime ^ index + witness % prime ^ index := by
  have gap : 2 * prime ^ exponent ≤ prime ^ index := calc
    _ ≤ prime * prime ^ exponent := Nat.mul_le_mul_right _ isPrime.two_le
    _ = prime ^ (exponent + 1) := by ring
    _ ≤ _ := Nat.pow_le_pow_right isPrime.pos low
  have one := aligned.of_dvd (pow_dvd_pow prime high)
  have target : (prime ^ index - prime ^ exponent + digit) + prime ^ exponent ≡ digit [MOD prime ^ index] := by
    rw [show (prime ^ index - prime ^ exponent + digit) + prime ^ exponent = digit + prime ^ index by omega]
    exact Nat.ModEq.add_left digit (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
  have cancel := Nat.ModEq.add_right_cancel' (prime ^ exponent) (one.trans target.symm)
  change witness % prime ^ index = (prime ^ index - prime ^ exponent + digit) % prime ^ index at cancel
  rw [Nat.mod_eq_of_lt (by omega : prime ^ index - prime ^ exponent + digit < prime ^ index)] at cancel
  omega

theorem full_block {prime exponent witness digit : ℕ} (isPrime : prime.Prime)
    (digitBound : digit < prime ^ exponent)
    (aligned : witness + prime ^ exponent ≡ digit [MOD prime ^ (exponent + exponent)]) :
    prime ^ exponent ∣ Nat.centralBinom witness := by
  apply (isPrime.pow_dvd_iff_le_factorization (Nat.centralBinom_pos witness).ne').mpr
  have size : (Ico (exponent + 1) (exponent + exponent + 1)).card = exponent := by simp
  rw [← size]
  apply carries_bound isPrime
  intro index member
  obtain ⟨lower, upper⟩ := mem_Ico.mp member
  exact ⟨by omega, high_carry isPrime digitBound (by omega) (by omega) aligned⟩

theorem saved_block {prime exponent witness digit index : ℕ} (isPrime : prime.Prime)
    (digitBound : digit < prime ^ exponent) (indexPos : 0 < index) (indexBound : index ≤ exponent)
    (lowCarry : prime ^ index ≤ witness % prime ^ index + witness % prime ^ index)
    (aligned : witness + prime ^ exponent ≡ digit [MOD prime ^ (exponent + (exponent - 1))]) :
    prime ^ exponent ∣ Nat.centralBinom witness := by
  apply (isPrime.pow_dvd_iff_le_factorization (Nat.centralBinom_pos witness).ne').mpr
  let upper := Ico (exponent + 1) (exponent + (exponent - 1) + 1)
  have fresh : index ∉ upper := fun member => by have := (mem_Ico.mp member).1; omega
  have size : (insert index upper).card = exponent := by
    rw [card_insert_of_notMem fresh]
    simp [upper]; omega
  rw [← size]
  apply carries_bound isPrime
  intro place member
  rcases mem_insert.mp member with same | rest
  · subst place; exact ⟨indexPos, lowCarry⟩
  · obtain ⟨lower, higher⟩ := mem_Ico.mp rest
    exact ⟨by omega, high_carry isPrime digitBound (by omega) (by omega) aligned⟩

theorem prime_power_congruences {modulus left right : ℕ} (positive : 0 < modulus)
    (locally : ∀ prime ∈ modulus.primeFactors, left ≡ right [MOD prime ^ modulus.factorization prime]) :
    left ≡ right [MOD modulus] := by
  let power := fun prime => prime ^ modulus.factorization prime
  let factors := modulus.primeFactors.toList
  have coprime : factors.Pairwise (Nat.Coprime on power) := by
    apply List.Nodup.pairwise_of_forall_ne (Finset.nodup_toList _)
    intro first firstMem second secondMem different
    exact Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors (by simpa [factors] using firstMem))
      (Nat.prime_of_mem_primeFactors (by simpa [factors] using secondMem)) different
  have product := Nat.prod_factorization_pow_eq_self positive.ne'
  rw [Nat.prod_factorization_eq_prod_primeFactors] at product
  have equals : (factors.map power).prod = modulus := by simpa [factors, power] using product
  rw [← equals]
  apply (Nat.modEq_list_map_prod_iff coprime).mpr
  intro prime member
  exact locally prime (by simpa [factors] using member)

open Finset
open scoped Function

theorem split_anchor {modulus residue special : ℕ} (positive : 0 < modulus)
    (chosen : special ∈ modulus.primeFactors) :
    let localSize := fun prime => prime ^ (modulus.factorization prime + if prime = special then modulus.factorization prime - 1 else modulus.factorization prime)
    ∃ witness spacing : ℕ, witness < spacing ∧ spacing * special = modulus ^ 2 ∧
      (∀ prime ∈ modulus.primeFactors, localSize prime ∣ spacing) ∧
      ∀ prime ∈ modulus.primeFactors, witness + prime ^ modulus.factorization prime ≡
        residue % prime ^ modulus.factorization prime [MOD localSize prime] := by
  let exponent : ℕ → ℕ := fun prime => modulus.factorization prime
  let power : ℕ → ℕ := fun prime => prime ^ exponent prime
  let extra : ℕ → ℕ := fun prime => if prime = special then exponent prime - 1 else exponent prime
  let localMod : ℕ → ℕ := fun prime => prime ^ (exponent prime + extra prime)
  let target : ℕ → ℕ := fun prime => localMod prime - power prime + residue % power prime
  have pos (prime : ℕ) (member : prime ∈ modulus.primeFactors) : 0 < prime :=
    (Nat.prime_of_mem_primeFactors member).pos
  have nonzero (prime : ℕ) (member : prime ∈ modulus.primeFactors) : localMod prime ≠ 0 :=
    pow_ne_zero _ (pos prime member).ne'
  have coprime : Set.Pairwise (modulus.primeFactors : Set ℕ) (Nat.Coprime on localMod) := by
    intro first firstMem second secondMem different
    exact Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors firstMem) (Nat.prime_of_mem_primeFactors secondMem) different
  let solution := Nat.chineseRemainderOfFinset target localMod modulus.primeFactors nonzero coprime
  let witness := solution.val
  have witnessBound : witness < ∏ prime ∈ modulus.primeFactors, localMod prime :=
    Nat.chineseRemainderOfFinset_lt_prod target localMod nonzero coprime
  have expPositive : 0 < exponent special := (Nat.prime_of_mem_primeFactors chosen).factorization_pos_of_dvd
    positive.ne' (Nat.dvd_of_mem_primeFactors chosen)
  have prodEq : (∏ prime ∈ modulus.primeFactors, localMod prime) * special = modulus ^ 2 := by
    have baseEq := Nat.prod_factorization_pow_eq_self positive.ne'
    rw [Nat.prod_factorization_eq_prod_primeFactors] at baseEq
    calc
      _ = ∏ prime ∈ modulus.primeFactors, localMod prime * (if prime = special then special else 1) := by
        rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos chosen]
      _ = ∏ prime ∈ modulus.primeFactors, (power prime) ^ 2 := by
        apply Finset.prod_congr rfl
        intro prime member
        by_cases samePrime : prime = special
        · subst prime
          have exponents : exponent special + (exponent special - 1) + 1 = exponent special + exponent special := by omega
          simp [localMod, extra, power, pow_two]
          rw [← pow_succ, exponents, pow_add]
        · simp [localMod, extra, power, samePrime, pow_two, pow_add]
      _ = modulus ^ 2 := by rw [Finset.prod_pow]; exact congrArg (· ^ 2) baseEq
  have aligned (prime : ℕ) (member : prime ∈ modulus.primeFactors) :
      witness + power prime ≡ residue % power prime [MOD localMod prime] := by
    have enough : power prime ≤ localMod prime := Nat.pow_le_pow_right (pos prime member) (Nat.le_add_right _ _)
    have identity : target prime + power prime = localMod prime + residue % power prime := by dsimp [target]; omega
    have congruence := (solution.prop prime member).add_right (power prime)
    rw [identity] at congruence
    exact congruence.trans (by simp [Nat.ModEq])
  exact ⟨witness, ∏ prime ∈ modulus.primeFactors, localMod prime, witnessBound, prodEq,
    fun prime member => Finset.dvd_prod_of_mem localMod member, aligned⟩

theorem witness_from_carry {modulus residue special index : ℕ} (positive : 0 < modulus)
    (bounded : residue < modulus) (chosen : special ∈ modulus.primeFactors)
    (indexPos : 0 < index) (indexBound : index ≤ modulus.factorization special)
    (carry : special ^ index ≤ residue % special ^ index + residue % special ^ index) :
    ∃ witness : ℕ, 0 < witness ∧ special * witness < modulus ^ 2 ∧
      modulus ∣ Nat.centralBinom witness ∧ witness % modulus = residue := by
  let exponent : ℕ → ℕ := fun prime => modulus.factorization prime
  let power : ℕ → ℕ := fun prime => prime ^ exponent prime
  let localSize := fun prime => prime ^ (exponent prime + if prime = special then exponent prime - 1 else exponent prime)
  obtain ⟨witness, spacing, witnessBound, prodEq, _, aligned⟩ := split_anchor (residue := residue) positive chosen
  have pos (prime : ℕ) (member : prime ∈ modulus.primeFactors) := (Nat.prime_of_mem_primeFactors member).pos
  have short : special * witness < modulus ^ 2 := by
    rw [← prodEq, Nat.mul_comm _ special]
    exact Nat.mul_lt_mul_of_pos_left witnessBound (pos special chosen)
  have divides (prime : ℕ) : power prime ∣ localSize prime :=
    pow_dvd_pow prime (Nat.le_add_right _ _)
  have keep (prime : ℕ) (member : prime ∈ modulus.primeFactors) : witness ≡ residue [MOD power prime] := by
    have smaller := (aligned prime member).of_dvd (divides prime)
    simpa [Nat.ModEq, power, exponent] using smaller
  have preserved : witness ≡ residue [MOD special ^ index] :=
    (keep special chosen).of_dvd (pow_dvd_pow special indexBound)
  change witness % special ^ index = residue % special ^ index at preserved
  have lowCarry : special ^ index ≤ witness % special ^ index + witness % special ^ index := by simpa only [preserved] using carry
  have witnessPos : 0 < witness := by
    have powerPos := pow_pos (pos special chosen) index
    have below := Nat.mod_le witness (special ^ index)
    omega
  have binomial (prime : ℕ) (member : prime ∈ modulus.primeFactors) : power prime ∣ Nat.centralBinom witness := by
    have digitBound := Nat.mod_lt residue (pow_pos (pos prime member) (exponent prime))
    by_cases samePrime : prime = special
    · subst prime
      apply saved_block (Nat.prime_of_mem_primeFactors member) digitBound indexPos indexBound lowCarry
      simpa [power, exponent] using aligned special member
    · apply full_block (Nat.prime_of_mem_primeFactors member) digitBound
      simpa only [if_neg samePrime] using aligned prime member
  have binomialZero : Nat.centralBinom witness ≡ 0 [MOD modulus] :=
    prime_power_congruences positive fun prime member => Nat.modEq_zero_iff_dvd.mpr (binomial prime member)
  have witnessCongruent : witness ≡ residue [MOD modulus] := prime_power_congruences positive keep
  exact ⟨witness, witnessPos, short, Nat.modEq_zero_iff_dvd.mp binomialZero,
    Eq.trans witnessCongruent (Nat.mod_eq_of_lt bounded)⟩

theorem residue_from_carry {modulus residue special index : ℕ} (positive : 0 < modulus)
    (bounded : residue < modulus) (chosen : special ∈ modulus.primeFactors)
    (indexPos : 0 < index) (indexBound : index ≤ modulus.factorization special)
    (carry : special ^ index ≤ residue % special ^ index + residue % special ^ index) :
    ∃ witness : ℕ, 1 ≤ witness ∧ 2 * witness ≤ modulus ^ 2 + 6 ∧
      (Nat.centralBinom witness + witness) % modulus = residue := by
  obtain ⟨witness, witnessPos, short, binomial, right⟩ := witness_from_carry positive bounded chosen indexPos indexBound carry
  have product := Nat.mul_le_mul_right witness (Nat.prime_of_mem_primeFactors chosen).two_le
  exact ⟨witness, witnessPos, by omega, by simp [Nat.add_mod, Nat.mod_eq_zero_of_dvd binomial, right, Nat.mod_eq_of_lt bounded]⟩

theorem digit_formula {prime high low : ℕ} (isPrime : prime.Prime) (lower : 2 * low < prime) :
    (Nat.centralBinom (low + prime * high) + (low + prime * high)) % prime =
      (low + Nat.centralBinom low * Nat.centralBinom high) % prime := by
  let _ : Fact prime.Prime := ⟨isPrime⟩
  have lowLt : low < prime := by omega
  have doubled : 2 * (low + prime * high) = 2 * low + prime * (2 * high) := by ring
  have central : Nat.centralBinom (low + prime * high) ≡
      Nat.centralBinom low * Nat.centralBinom high [MOD prime] := by
    have lucas := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := prime)
      (n := 2 * (low + prime * high)) (k := low + prime * high)
    simpa only [Nat.centralBinom, doubled, Nat.add_mul_mod_self_left,
      Nat.add_mul_div_left _ _ isPrime.pos, Nat.mod_eq_of_lt lower, Nat.mod_eq_of_lt lowLt,
      Nat.div_eq_of_lt lower, Nat.div_eq_of_lt lowLt, zero_add] using lucas
  have digit : low + prime * high ≡ low [MOD prime] := by simp [Nat.ModEq]
  simpa only [Nat.ModEq, Nat.add_comm (Nat.centralBinom low * Nat.centralBinom high) low] using central.add digit

theorem digit_witness_bound {prime high low : ℕ} (upper : 2 * high < prime) (lower : 2 * low < prime) :
    2 * (low + prime * high) < prime ^ 2 := by
  have product := Nat.mul_le_mul_left prime (show 2 * high + 1 ≤ prime by omega)
  nlinarith

theorem first_carry_divides {prime witness : ℕ} (isPrime : prime.Prime)
    (carry : prime ≤ 2 * (witness % prime)) : prime ∣ Nat.centralBinom witness := by
  have enough := carries_bound (places := {1}) (witness := witness) isPrime (by
    intro place member
    have one : place = 1 := Finset.mem_singleton.mp member
    subst place
    exact ⟨by decide, by simpa only [pow_one, two_mul] using carry⟩)
  simpa only [pow_one] using (isPrime.pow_dvd_iff_le_factorization (Nat.centralBinom_pos witness).ne').mpr
    (show 1 ≤ (Nat.centralBinom witness).factorization prime by simpa using enough)

theorem prime_rectangle_iff {prime residue : ℕ} (isPrime : prime.Prime)
    (large : 7 ≤ prime) (odd : Odd prime) (lowerTarget : 2 * residue < prime) :
    (∃ witness : ℕ, 1 ≤ witness ∧ 2 * witness ≤ prime ^ 2 + 6 ∧
      (Nat.centralBinom witness + witness) % prime = residue) ↔
    ∃ high low : ℕ, 2 * high < prime ∧ 2 * low < prime ∧ 0 < low + prime * high ∧
      (low + Nat.centralBinom low * Nat.centralBinom high) % prime = residue := by
  constructor
  · rintro ⟨witness, positive, short, hits⟩
    let low := witness % prime
    let high := witness / prime
    have base : low + prime * high = witness := Nat.mod_add_div witness prime
    have upper : 2 * high < prime := by
      by_contra! opposite
      obtain ⟨half, parity⟩ := odd
      have nextDigit : prime + 1 ≤ 2 * high := by omega
      have scaled := Nat.mul_le_mul_left prime nextDigit
      nlinarith
    have lower : 2 * low < prime := by
      by_contra! opposite
      have divides := first_carry_divides isPrime opposite
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd divides, zero_add, Nat.mod_mod] at hits
      change low = residue at hits
      omega
    refine ⟨high, low, upper, lower, by rw [base]; omega, ?_⟩
    rw [← digit_formula (high := high) isPrime lower, base]
    exact hits
  · rintro ⟨high, low, upper, lower, positive, hits⟩
    exact ⟨low + prime * high, positive, by have := digit_witness_bound upper lower; omega,
      (digit_formula isPrime lower).trans hits⟩

open Finset

theorem progression_hits_upper {prime half start jump : ℕ} (parity : prime = 2 * half + 1)
    (large : 3 ≤ half) (minimum : 2 ≤ jump % prime) (maximum : jump % prime + 2 ≤ prime) :
    ∃ turn : ℕ, turn < half ∧ half < (start + turn * jump) % prime := by
  let value := fun turn : ℕ => (start + turn * jump) % prime
  let delta := jump % prime
  have transition (turn : ℕ) : value (turn + 1) = (value turn * 1 + delta) % prime := by
    dsimp [value, delta]
    rw [show start + (turn + 1) * jump = (start + turn * jump) + jump by ring]
    simpa only [Nat.mul_one] using Nat.add_mod (start + turn * jump) jump prime
  by_contra! missing
  have bounded (turn : ℕ) (inside : turn < half) : value turn ≤ half := missing turn inside
  change 2 ≤ delta at minimum
  change delta + 2 ≤ prime at maximum
  by_cases small : delta ≤ half
  · have advance (turn : ℕ) (inside : turn + 1 < half) : value turn + 2 ≤ value (turn + 1) := by
      have previous := bounded turn (by omega)
      rw [transition, Nat.mul_one, Nat.mod_eq_of_lt (by omega)]
      omega
    have growth : ∀ turn, turn < half → 2 * turn ≤ value turn := by
      intro turn
      induction turn with
      | zero => simp
      | succ previous ih =>
        intro inside
        have old := ih (by omega)
        have next := advance previous inside
        omega
    have endLow := growth (half - 1) (by omega)
    have endHigh := bounded (half - 1) (by omega)
    omega
  · have retreat (turn : ℕ) (inside : turn + 1 < half) : value (turn + 1) + 2 ≤ value turn := by
      have previous := bounded turn (by omega)
      have next := bounded (turn + 1) inside
      have wraps : prime ≤ value turn + delta := by
        by_contra! below
        rw [transition, Nat.mul_one, Nat.mod_eq_of_lt below] at next
        omega
      rw [transition, Nat.mul_one, Nat.mod_eq_sub_mod wraps, Nat.mod_eq_of_lt (by omega)]
      omega
    have shrink : ∀ turn, turn < half → value turn + 2 * turn ≤ value 0 := by
      intro turn
      induction turn with
      | zero => simp
      | succ previous ih =>
        intro inside
        have old := ih (by omega)
        have next := retreat previous inside
        omega
    have endHigh := shrink (half - 1) (by omega)
    have initial := bounded 0 (by omega)
    omega

theorem last_carry_block {prime exponent witness digit : ℕ} (isPrime : prime.Prime)
    (digitBound : digit < prime ^ exponent)
    (aligned : witness + prime ^ exponent ≡ digit [MOD prime ^ (exponent + (exponent - 1))])
    (top : prime ^ (exponent + exponent) ≤ witness % prime ^ (exponent + exponent) + witness % prime ^ (exponent + exponent)) :
    prime ^ exponent ∣ Nat.centralBinom witness := by
  apply (isPrime.pow_dvd_iff_le_factorization (Nat.centralBinom_pos witness).ne').mpr
  have size : (Ico (exponent + 1) (exponent + exponent + 1)).card = exponent := by simp
  rw [← size]
  apply carries_bound isPrime
  intro place inside
  obtain ⟨low, high⟩ := mem_Ico.mp inside
  refine ⟨by omega, ?_⟩
  by_cases last : place = exponent + exponent
  · simpa only [last] using top
  · exact high_carry isPrime digitBound (by omega) (by omega) aligned

theorem witness_from_stride {modulus residue special : ℕ} (positive : 0 < modulus)
    (bounded : residue < modulus) (chosen : special ∈ modulus.primeFactors) (large : 7 ≤ special)
    (minimum : 2 ≤ (modulus / special ^ modulus.factorization special) ^ 2 % special)
    (maximum : (modulus / special ^ modulus.factorization special) ^ 2 % special + 2 ≤ special) :
    ∃ witness : ℕ, 1 ≤ witness ∧ 2 * witness < modulus ^ 2 ∧
      modulus ∣ Nat.centralBinom witness ∧ witness % modulus = residue := by
  let exponent := modulus.factorization special
  let basePower := special ^ exponent
  let shortBlock := special ^ (exponent + (exponent - 1))
  let cofactor := modulus / basePower
  let localSize := fun prime => prime ^ (modulus.factorization prime + if prime = special then modulus.factorization prime - 1 else modulus.factorization prime)
  have isPrime := Nat.prime_of_mem_primeFactors chosen
  have expPositive : 0 < exponent := isPrime.factorization_pos_of_dvd positive.ne' (Nat.dvd_of_mem_primeFactors chosen)
  have shortPositive : 0 < shortBlock := pow_pos isPrime.pos _
  have blockEq : shortBlock * special = basePower ^ 2 := by
    dsimp [shortBlock, basePower]
    rw [← pow_succ, show exponent + (exponent - 1) + 1 = exponent + exponent by omega, pow_add, pow_two]
  have decompose : basePower * cofactor = modulus := Nat.mul_div_cancel' (Nat.ordProj_dvd modulus special)
  obtain ⟨anchor, spacing, anchorBound, size, blocksDivide, initial⟩ := split_anchor (residue := residue) positive chosen
  have stepEq : spacing = shortBlock * cofactor ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_right isPrime.pos
    calc
      _ = modulus ^ 2 := size
      _ = (basePower * cofactor) ^ 2 := by rw [decompose]
      _ = (shortBlock * special) * cofactor ^ 2 := by rw [blockEq, mul_pow]
      _ = _ := by ring
  obtain ⟨half, parity⟩ := isPrime.odd_of_ne_two (by omega)
  obtain ⟨turn, earlier, good⟩ := progression_hits_upper (start := anchor / shortBlock)
    (jump := cofactor ^ 2) parity (by omega) minimum maximum
  let witness := anchor + turn * spacing
  have quotient : witness / shortBlock = anchor / shortBlock + turn * cofactor ^ 2 := by
    dsimp only [witness]
    rw [stepEq, show turn * (shortBlock * cofactor ^ 2) = shortBlock * (turn * cofactor ^ 2) by ring,
      Nat.add_mul_div_left _ _ shortPositive]
  rw [← quotient] at good
  have topPower : special ^ (exponent + exponent) = shortBlock * special := by rw [blockEq, pow_add, pow_two]
  have top : special ^ (exponent + exponent) ≤
      witness % special ^ (exponent + exponent) + witness % special ^ (exponent + exponent) := by
    rw [topPower, Nat.mod_mul]
    have enough := Nat.mul_le_mul_left shortBlock (show special ≤ 2 * (witness / shortBlock % special) by omega)
    nlinarith only [enough, Nat.zero_le (witness % shortBlock)]
  have witnessPos : 1 ≤ witness := by
    have powPositive := pow_pos isPrime.pos (exponent + exponent)
    have below := Nat.mod_le witness (special ^ (exponent + exponent))
    omega
  have witnessBound : 2 * witness < modulus ^ 2 := by
    have first : witness < (turn + 1) * spacing := by dsimp only [witness]; rw [Nat.add_mul, one_mul]; omega
    have second := Nat.mul_le_mul_right spacing (show turn + 1 ≤ half by omega)
    have third := Nat.mul_le_mul_right spacing (show 2 * half ≤ special by omega)
    nlinarith only [first, second, third, size]
  have aligned (prime : ℕ) (member : prime ∈ modulus.primeFactors) :
      witness + prime ^ modulus.factorization prime ≡ residue % prime ^ modulus.factorization prime [MOD localSize prime] := by
    have divides : localSize prime ∣ spacing := blocksDivide prime member
    have preserved : turn * spacing ≡ 0 [MOD localSize prime] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right divides _)
    dsimp only [witness]
    rw [Nat.add_right_comm anchor]
    simpa only [Nat.add_zero] using (initial prime member).add preserved
  have right : witness ≡ residue [MOD modulus] := by
    apply prime_power_congruences positive
    intro prime member
    have divides : prime ^ modulus.factorization prime ∣ localSize prime :=
      pow_dvd_pow prime (Nat.le_add_right _ _)
    simpa [Nat.ModEq] using (aligned prime member).of_dvd divides
  have zero : Nat.centralBinom witness ≡ 0 [MOD modulus] := by
    apply prime_power_congruences positive
    intro prime member
    apply Nat.modEq_zero_iff_dvd.mpr
    have digitBound := Nat.mod_lt residue (pow_pos (Nat.prime_of_mem_primeFactors member).pos (modulus.factorization prime))
    by_cases samePrime : prime = special
    · subst prime
      apply last_carry_block isPrime digitBound _ top
      simpa [localSize] using aligned special member
    · apply full_block (Nat.prime_of_mem_primeFactors member) digitBound
      simpa only [localSize, if_neg samePrime] using aligned prime member
  exact ⟨witness, witnessPos, witnessBound, Nat.modEq_zero_iff_dvd.mp zero, Eq.trans right (Nat.mod_eq_of_lt bounded)⟩

theorem large_prime_extension {cofactor prime exponent residue : ℕ} (cofactorLarge : 3 ≤ cofactor)
    (isPrime : prime.Prime) (far : cofactor ^ 2 + 1 < prime) (expPositive : 0 < exponent)
    (bounded : residue < cofactor * prime ^ exponent) :
    ∃ witness : ℕ, 1 ≤ witness ∧ 2 * witness < (cofactor * prime ^ exponent) ^ 2 ∧
      cofactor * prime ^ exponent ∣ Nat.centralBinom witness ∧ witness % (cofactor * prime ^ exponent) = residue := by
  have cofactorPos : 0 < cofactor := by omega
  have square : 9 ≤ cofactor ^ 2 := by nlinarith
  have cle : cofactor < prime := by nlinarith
  have notDivides : ¬ prime ∣ cofactor := fun divides => (not_le.mpr cle) (Nat.le_of_dvd cofactorPos divides)
  have powerPos := pow_pos isPrime.pos exponent
  have positive := Nat.mul_pos cofactorPos powerPos
  have chosen := Nat.mem_primeFactors.mpr ⟨isPrime, dvd_mul_of_dvd_right (dvd_pow_self prime expPositive.ne') cofactor, positive.ne'⟩
  have value : (cofactor * prime ^ exponent).factorization prime = exponent := by
    simp [Nat.factorization_mul cofactorPos.ne' powerPos.ne', Nat.factorization_eq_zero_of_not_dvd notDivides, isPrime.factorization_pow]
  have reduced : (cofactor * prime ^ exponent / prime ^ (cofactor * prime ^ exponent).factorization prime) ^ 2 % prime = cofactor ^ 2 := by
    rw [value, Nat.mul_div_cancel _ powerPos, Nat.mod_eq_of_lt (by omega)]
  apply witness_from_stride positive bounded chosen (by omega) <;> rw [reduced] <;> omega

theorem small_odd_prime {prime residue : ℕ} (isPrime : prime.Prime) (odd : Odd prime)
    (small : prime < 7) (bounded : residue < prime) : ∃ witness : ℕ, 1 ≤ witness ∧
    2 * witness ≤ prime ^ 2 + 6 ∧ (Nat.centralBinom witness + witness) % prime = residue := by
  have alternatives : prime = 3 ∨ prime = 5 := by obtain ⟨half, parity⟩ := odd; have := isPrime.two_le; omega
  rcases alternatives with rfl | rfl <;> interval_cases residue <;>
    first | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩ | exact ⟨4, by decide⟩ |
          exact ⟨5, by decide⟩ | exact ⟨6, by decide⟩ | exact ⟨7, by decide⟩ | exact ⟨10, by decide⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a232898_R1.H1 := by
  intro primeImage primePowers mixed modulus residue nontrivial odd bounded
  have positive : 0 < modulus := by omega
  by_cases isPrime : modulus.Prime
  · by_cases large : 7 ≤ modulus
    · by_cases low : 2 * residue < modulus
      · exact (prime_rectangle_iff isPrime large odd low).mpr (primeImage modulus residue isPrime large low)
      · have divisible := first_carry_divides (witness := residue) isPrime (by rw [Nat.mod_eq_of_lt bounded]; omega)
        refine ⟨residue, by omega, ?_, ?_⟩
        · nlinarith [Nat.mul_le_mul_left modulus (show 2 ≤ modulus by omega)]
        · simp [Nat.add_mod, Nat.mod_eq_zero_of_dvd divisible, Nat.mod_eq_of_lt bounded]
    · exact small_odd_prime isPrime odd (by omega) bounded
  by_cases carries : ∃ prime ∈ modulus.primeFactors, ∃ index : ℕ, 0 < index ∧
      index ≤ modulus.factorization prime ∧ prime ^ index ≤ 2 * (residue % prime ^ index)
  · obtain ⟨prime, chosen, index, indexPos, indexBound, carry⟩ := carries
    exact residue_from_carry positive bounded chosen indexPos indexBound (by simpa only [two_mul] using carry)
  have clear (prime : ℕ) (chosen : prime ∈ modulus.primeFactors) (index : ℕ)
      (indexPos : 0 < index) (indexBound : index ≤ modulus.factorization prime) :
      2 * (residue % prime ^ index) < prime ^ index := by
    by_contra! opposite
    exact carries ⟨prime, chosen, index, indexPos, indexBound, opposite⟩
  by_cases pure : IsPrimePow modulus
  · obtain ⟨prime, exponent, primeProof, expPositive, equals⟩ := (isPrimePow_nat_iff modulus).mp pure
    subst modulus
    have expLarge : 2 ≤ exponent := by
      by_contra! below
      have one : exponent = 1 := by omega
      exact isPrime (by simpa only [one, pow_one] using primeProof)
    apply primePowers prime exponent residue primeProof expLarge odd bounded
    intro index indexPos indexBound
    have chosen := Nat.mem_primeFactors.mpr ⟨primeProof, dvd_pow_self prime expPositive.ne', positive.ne'⟩
    exact clear prime chosen index indexPos (by simpa [primeProof.factorization_pow] using indexBound)
  by_cases wide : ∃ prime ∈ modulus.primeFactors, 7 ≤ prime ∧
      2 ≤ (modulus / prime ^ modulus.factorization prime) ^ 2 % prime ∧
      (modulus / prime ^ modulus.factorization prime) ^ 2 % prime + 2 ≤ prime
  · obtain ⟨prime, chosen, large, minimum, maximum⟩ := wide
    obtain ⟨witness, witnessPos, short, divides, right⟩ := witness_from_stride positive bounded chosen large minimum maximum
    exact ⟨witness, witnessPos, by omega, by simp [Nat.add_mod, Nat.mod_eq_zero_of_dvd divides, right, Nat.mod_eq_of_lt bounded]⟩
  apply mixed modulus residue nontrivial odd pure bounded clear
  intro prime chosen large
  have primeProof := Nat.prime_of_mem_primeFactors chosen
  let cofactor := modulus / prime ^ modulus.factorization prime
  have limit := Nat.mod_lt (cofactor ^ 2) primeProof.pos
  have nonzero : cofactor ^ 2 % prime ≠ 0 := fun vanish =>
    (Nat.not_dvd_ordCompl primeProof positive.ne') (primeProof.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero vanish))
  change cofactor ^ 2 % prime = 1 ∨ cofactor ^ 2 % prime + 1 = prime
  by_contra! exceptional
  exact wide ⟨prime, chosen, large, by change 2 ≤ cofactor ^ 2 % prime; omega,
    by change cofactor ^ 2 % prime + 2 ≤ prime; omega⟩

end OMA.R_oeis_a232898_R1_H1_R1
