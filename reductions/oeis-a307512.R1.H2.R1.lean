import OMAReductions.R_oeis_a307512_R1

namespace OMA.R_oeis_a307512_R1_H2_R1

theorem mersenne_period (degree exponent : ℕ) (large : 2 ≤ degree) :
    2 ^ exponent ≡ 1 [MOD 2 ^ degree - 1] ↔ degree ∣ exponent := by
  let modulus := 2 ^ degree - 1
  have threshold : 4 ≤ 2 ^ degree := (Nat.pow_le_pow_right (by decide : 0 < 2) large : 2 ^ 2 ≤ 2 ^ degree)
  have period : 2 ^ degree ≡ 1 [MOD modulus] :=
    (Nat.modEq_iff_dvd' (by omega : 1 ≤ 2 ^ degree)).mpr (dvd_refl _) |>.symm
  have folded : 2 ^ exponent ≡ 2 ^ (exponent % degree) [MOD modulus] := by
    have split := Nat.mod_add_div exponent degree
    calc
      2 ^ exponent = 2 ^ (exponent % degree) * (2 ^ degree) ^ (exponent / degree) := by
        rw [← pow_mul, ← pow_add, split]
      _ ≡ 2 ^ (exponent % degree) * 1 ^ (exponent / degree) [MOD modulus] :=
        (period.pow _).mul_left _
      _ = _ := by simp
  constructor
  · intro hits
    have remainder := folded.symm.trans hits
    have smaller := Nat.mod_lt exponent (by omega : 0 < degree)
    have doubled : 2 ^ (exponent % degree) * 2 ≤ 2 ^ degree := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) smaller
    have positive : 1 ≤ 2 ^ (exponent % degree) := Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2 : ℕ)) _)
    have below : 2 ^ (exponent % degree) < modulus := by dsimp [modulus]; omega
    change 2 ^ (exponent % degree) % modulus = 1 % modulus at remainder
    rw [Nat.mod_eq_of_lt below, Nat.mod_eq_of_lt (show 1 < modulus by dsimp [modulus]; omega)] at remainder
    apply Nat.dvd_of_mod_eq_zero
    by_contra nonzero
    have twoLe := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ exponent % degree by omega)
    omega
  · intro divides
    simpa [Nat.mod_eq_zero_of_dvd divides] using folded

theorem product_test (degree candidate : ℕ) (large : 2 ≤ degree) (above : 2 ^ degree < candidate) :
    2 ^ (candidate - 1) ≡ 1 [MOD (2 ^ degree - 1) * candidate] ↔
      degree ∣ candidate - 1 ∧ (2 ^ degree - 1).Coprime candidate ∧ 2 ^ (candidate - 1) ≡ 1 [MOD candidate] := by
  let base := 2 ^ degree
  have baseLarge : 4 ≤ base := Nat.pow_le_pow_right (by decide : 0 < 2) large
  constructor
  · intro hits
    have progression := (mersenne_period degree (candidate - 1) large).mp (hits.of_mul_right candidate)
    refine ⟨progression, ?_, hits.of_mul_left (2 ^ degree - 1)⟩
    obtain ⟨length, eqn⟩ := progression
    have repunit : candidate ∣ ∑ index ∈ Finset.range length, base ^ index := by
      have divides := hits.symm.dvd'
      rw [eqn, pow_mul] at divides
      change (base - 1) * candidate ∣ base ^ length - 1 at divides
      rw [← geom_sum_mul_of_one_le (by omega : 1 ≤ base), mul_comm (∑ index ∈ Finset.range length, base ^ index)] at divides
      exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < base - 1)).mp divides
    apply Nat.coprime_of_dvd
    intro prime isPrime common dividesCandidate
    have baseOne : base ≡ 1 [MOD prime] := ((Nat.modEq_iff_dvd' (by omega : 1 ≤ base)).mpr common).symm
    have sumMod (size : ℕ) : (∑ index ∈ Finset.range size, base ^ index) ≡ size [MOD prime] := by
      induction size with
      | zero => simp [Nat.ModEq]
      | succ size induction =>
        rw [Finset.sum_range_succ]; simpa using induction.add (baseOne.pow size)
    have dividesLength := Nat.modEq_zero_iff_dvd.mp ((sumMod length).symm.trans (Nat.modEq_zero_iff_dvd.mpr (dividesCandidate.trans repunit)))
    have dividesPred : prime ∣ candidate - 1 := eqn ▸ dividesLength.trans (dvd_mul_left _ _)
    have dividesOne : prime ∣ 1 := by
      have pos : 0 < candidate := by omega
      have both := Nat.dvd_sub dividesCandidate dividesPred
      rwa [show candidate - (candidate - 1) = 1 by omega] at both
    exact isPrime.not_dvd_one dividesOne
  · rintro ⟨progression, coprime, fermat⟩
    exact (Nat.modEq_and_modEq_iff_modEq_mul coprime).mp ⟨(mersenne_period degree _ large).mpr progression, fermat⟩

theorem prime_first (degree prime : ℕ) (large : 2 ≤ degree) (above : 2 ^ degree < prime)
    (isPrime : prime.Prime) (progression : degree ∣ prime - 1) :
    2 ^ (prime - 1) ≡ 1 [MOD (2 ^ degree - 1) * prime] := by
  have baseLarge : 4 ≤ 2 ^ degree := Nat.pow_le_pow_right (by decide : 0 < 2) large
  have coprime : (2 ^ degree - 1).Coprime prime := isPrime.coprime_iff_not_dvd.mpr
    (fun h => by have := Nat.le_of_dvd (by omega : 0 < 2 ^ degree - 1) h; omega) |>.symm
  have twoCop : Nat.Coprime 2 prime := (isPrime.coprime_iff_not_dvd.mpr
    (fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega)).symm
  exact (product_test degree prime large above).mpr ⟨progression, coprime, by simpa [Nat.totient_prime isPrime] using Nat.ModEq.pow_totient twoCop⟩

theorem squared_factor_wieferich (candidate prime : ℕ) (isPrime : prime.Prime) (big : 2 < candidate)
    (square : prime ^ 2 ∣ candidate) (fermat : 2 ^ (candidate - 1) ≡ 1 [MOD candidate]) :
    2 ^ (prime - 1) ≡ 1 [MOD prime ^ 2] := by
  have primeDiv := (dvd_pow_self prime (by decide : 2 ≠ 0)).trans square
  have odd : prime ≠ 2 := by
    rintro rfl
    have reduced := fermat.of_dvd primeDiv
    have even : 2 ∣ 2 ^ (candidate - 1) := dvd_pow_self _ (by omega)
    exact (by decide : ¬ 2 ∣ 1) ((Nat.modEq_zero_iff_dvd).mp (reduced.symm.trans (Nat.modEq_zero_iff_dvd.mpr even)))
  have coprime : Nat.Coprime 2 (prime ^ 2) := ((Nat.coprime_primes Nat.prime_two isPrime).mpr (Ne.symm odd)).pow_right _
  let order := orderOf (2 : ZMod (prime ^ 2))
  have orderIff (power : ℕ) : order ∣ power ↔ 2 ^ power ≡ 1 [MOD prime ^ 2] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
    exact orderOf_dvd_iff_pow_eq_one
  have divisor := (orderIff _).mpr (fermat.of_dvd square)
  have small : ¬ prime ∣ order := by
    intro divides
    have pred := divides.trans divisor
    have both := Nat.dvd_sub primeDiv pred
    rw [show candidate - (candidate - 1) = 1 by omega] at both
    exact isPrime.not_dvd_one both
  have euler := (orderIff _).mpr (Nat.ModEq.pow_totient coprime)
  rw [Nat.totient_prime_pow isPrime (by decide : 0 < 2)] at euler
  have factors : order ∣ prime * (prime - 1) := by simpa using euler
  exact (orderIff _).mp ((isPrime.coprime_iff_not_dvd.mpr small).symm.dvd_of_dvd_mul_left factors)

def H1 : Prop := ∀ degree candidate : ℕ, 2 ≤ degree → Even degree → (∀ index : ℕ, degree ≠ 2 ^ index) →
  2 ^ degree < candidate → degree ∣ candidate - 1 → (2 ^ degree - 1).Coprime candidate → Squarefree candidate →
  ¬ candidate.Prime → (∀ prime ∈ candidate.primeFactors, 2 ^ (candidate - 1) ≡ 1 [MOD prime]) →
  ∃ prime : ℕ, prime.Prime ∧ 2 ^ degree < prime ∧ prime < candidate ∧ degree ∣ prime - 1

def H2 : Prop := ∀ degree candidate : ℕ, 2 ≤ degree → Even degree → (∀ index : ℕ, degree ≠ 2 ^ index) →
  2 ^ degree < candidate → degree ∣ candidate - 1 → (2 ^ degree - 1).Coprime candidate →
  (∃ prime : ℕ, prime.Prime ∧ prime ^ 2 ∣ candidate ∧ 2 ^ (prime - 1) ≡ 1 [MOD prime ^ 2]) →
  (∀ prime ∈ candidate.primeFactors, 2 ^ (candidate - 1) ≡ 1 [MOD prime ^ candidate.factorization prime]) →
  ∃ prime : ℕ, prime.Prime ∧ 2 ^ degree < prime ∧ prime < candidate ∧ degree ∣ prime - 1

theorem main : H1 → H2 → OMA.R_oeis_a307512_R1.H2 := by
  intro squarefreeCase repeatedCase degree candidate even notPower least
  obtain ⟨above, modHit⟩ := least.1
  have large : 2 ≤ degree := by
    by_contra! small
    interval_cases degree
    · simp [Nat.ModEq] at modHit
      have growth := Nat.lt_two_pow_self (n := candidate - 1)
      simp at above; omega
    · exact notPower 0 (by decide)
  obtain ⟨progression, coprime, fermat⟩ := (product_test degree candidate large above).mp modHit
  by_contra composite
  have baseLarge : 4 ≤ 2 ^ degree := Nat.pow_le_pow_right (by decide : 0 < 2) large
  have previous : ∃ prime : ℕ, prime.Prime ∧ 2 ^ degree < prime ∧ prime < candidate ∧ degree ∣ prime - 1 := by
    by_cases squarefree : Squarefree candidate
    · exact squarefreeCase degree candidate large even notPower above progression coprime squarefree composite
        (fun _ member => fermat.of_dvd (Nat.dvd_of_mem_primeFactors member))
    · rw [Nat.squarefree_iff_prime_squarefree] at squarefree
      push Not at squarefree
      obtain ⟨prime, isPrime, square⟩ := squarefree
      have primeSquare : prime ^ 2 ∣ candidate := by simpa [pow_two] using square
      exact repeatedCase degree candidate large even notPower above progression coprime
        ⟨prime, isPrime, primeSquare, squared_factor_wieferich candidate prime isPrime (by omega) primeSquare fermat⟩
        (fun prime member => fermat.of_dvd ((Nat.prime_of_mem_primeFactors member).pow_dvd_iff_le_factorization (by omega) |>.mpr (le_refl _)))
  obtain ⟨prime, isPrime, afterBase, earlier, progressionPrime⟩ := previous
  exact (not_lt_of_ge (least.2 ⟨afterBase, prime_first degree prime large afterBase isPrime progressionPrime⟩)) earlier

end OMA.R_oeis_a307512_R1_H2_R1
