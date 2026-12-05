import OMAStatements.S_oeis_a176187

namespace OMA.R_oeis_a176187_R1

open OMA.S_oeis_a176187

private theorem generatorImage {Source Target : Type*} [Group Source] [Finite Source]
    [Group Target] (morphism : Source →* Target) (onto : Function.Surjective morphism)
    (generator : Source) (full : orderOf generator = Nat.card Source) :
    orderOf (morphism generator) = Nat.card Target := by
  have generates : Subgroup.zpowers generator = ⊤ :=
    (Subgroup.card_eq_iff_eq_top _).mp ((Nat.card_zpowers _).trans full)
  apply orderOf_eq_card_of_forall_mem_zpowers
  intro target
  obtain ⟨source, rfl⟩ := onto target
  have member : source ∈ Subgroup.zpowers generator := by rw [generates]; trivial
  obtain ⟨exponent, power⟩ := Subgroup.mem_zpowers_iff.mp member
  exact Subgroup.mem_zpowers_iff.mpr ⟨exponent, by rw [← map_zpow, power]⟩

private theorem primeResidue {prime : ℕ} (primality : prime.Prime) (odd : Odd prime)
    (primitive : orderOf (2 : ZMod prime) = prime - 1) :
    prime % 8 = 3 ∨ prime % 8 = 5 := by
  let : Fact prime.Prime := ⟨primality⟩
  have modTwo := Nat.odd_iff.mp odd
  have lower := primality.two_le
  have twoNonzero : (2 : ZMod prime) ≠ 0 := by
    intro zero
    have divides := (ZMod.natCast_eq_zero_iff 2 prime).mp (by simpa using zero)
    have := Nat.le_of_dvd (by omega : 0 < 2) divides
    omega
  by_contra excluded
  have square := (ZMod.exists_sq_eq_two_iff (by omega : prime ≠ 2)).mpr (by omega)
  obtain ⟨root, rootEq⟩ := square
  have rootNonzero : root ≠ 0 := by
    rintro rfl
    exact twoNonzero (by simpa using rootEq)
  have double : 2 * ((prime - 1) / 2) = prime - 1 := by omega
  have powered : (2 : ZMod prime) ^ ((prime - 1) / 2) = 1 := calc
    _ = (root ^ 2) ^ ((prime - 1) / 2) := by rw [pow_two, ← rootEq]
    _ = root ^ (prime - 1) := by rw [← pow_mul, double]
    _ = 1 := ZMod.pow_card_sub_one_eq_one rootNonzero
  have := Nat.le_of_dvd (by omega : 0 < (prime - 1) / 2) (orderOf_dvd_of_pow_eq_one powered)
  omega

theorem strictIncrease_shape {value : ℕ} (positive : 0 < value) (growth : value < f value) :
    f value = (2 * value + 1).totient ∧ ∃ prime exponent : ℕ,
      prime.Prime ∧ (prime % 8 = 3 ∨ prime % 8 = 5) ∧ 0 < exponent ∧
      2 * value + 1 = prime ^ exponent := by
  let modulus := 2 * value + 1
  have large : 1 < modulus := by dsimp [modulus]; omega
  let : NeZero modulus := ⟨by omega⟩
  have odd : Odd modulus := ⟨value, rfl⟩
  let generator := ZMod.unitOfCoprime 2 odd.coprime_two_left
  have order : orderOf generator = f value := by
    rw [← orderOf_units]; simp [generator, f, modulus]
  have card : Nat.card (ZMod modulus)ˣ = modulus.totient := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have divides := orderOf_dvd_natCard generator
  rw [order, card] at divides
  obtain ⟨copies, multiple⟩ := divides
  have upper := Nat.totient_lt modulus large
  have positivePhi := Nat.totient_pos.mpr (by omega : 0 < modulus)
  have one : copies = 1 := by
    by_cases zero : copies = 0
    · simp [zero] at multiple
    by_contra unequal
    have := Nat.mul_le_mul_left (f value) (by omega : 2 ≤ copies)
    dsimp [modulus] at upper multiple
    omega
  have exactOrder : f value = modulus.totient := by simpa [one] using multiple.symm
  have full : orderOf generator = Nat.card (ZMod modulus)ˣ := order.trans (exactOrder.trans card.symm)
  obtain ⟨prime, exponent, primality, primeOdd, power⟩ :=
    (ZMod.isCyclic_units_iff_of_odd odd).mp (isCyclic_of_orderOf_eq_card generator full)
  have nonzero : exponent ≠ 0 := by rintro rfl; simp at power; omega
  have divisor : prime ∣ modulus := power ▸ dvd_pow_self _ nonzero
  let : Fact prime.Prime := ⟨primality⟩
  have image : ((ZMod.unitsMap divisor generator : (ZMod prime)ˣ) : ZMod prime) = 2 := by
    rw [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime, ZMod.cast_natCast divisor]; norm_num
  have imageOrder := generatorImage (ZMod.unitsMap divisor) (ZMod.unitsMap_surjective divisor) generator full
  have primitive : orderOf (2 : ZMod prime) = prime - 1 := by
    rw [← image, orderOf_units, imageOrder, Nat.card_eq_fintype_card, ZMod.card_units]
  exact ⟨exactOrder, prime, exponent, primality, primeResidue primality primeOdd primitive, by omega, power⟩

private theorem repeatFrom {start earlier later : ℕ} (before : earlier < later)
    (collision : f^[earlier] start = f^[later] start) :
    ∃ cutoff period : ℕ, 0 < period ∧ ∀ time ≥ cutoff, f^[time + period] start = f^[time] start := by
  refine ⟨earlier, later - earlier, by omega, ?_⟩
  intro time after
  rw [show time + (later - earlier) = (time - earlier) + later by omega,
    Function.iterate_add_apply, ← collision, ← Function.iterate_add_apply, Nat.sub_add_cancel after]

def H1 : Prop := ∀ start : ℕ, ∃ bound : ℕ, ∀ time prime : ℕ,
  prime.Prime → (prime % 8 = 3 ∨ prime % 8 = 5) → prime = 2 * (f^[time] start) + 1 →
  f (f^[time] start) = prime - 1 → prime ≤ bound

def H2 : Prop := ∀ start : ℕ, ∃ bound : ℕ, ∀ time prime exponent : ℕ,
  prime.Prime → (prime % 8 = 3 ∨ prime % 8 = 5) → 2 ≤ exponent →
  prime ^ exponent = 2 * (f^[time] start) + 1 →
  f (f^[time] start) = (prime ^ exponent).totient → prime ^ exponent ≤ bound

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a176187.main := by
  intro primes powers start
  obtain ⟨primeBound, boundPrime⟩ := primes start
  obtain ⟨powerBound, boundPower⟩ := powers start
  let bound := max (max start 1) (max primeBound powerBound)
  have allBounded (time : ℕ) : f^[time] start ≤ bound := by
    induction time with
    | zero => simp [bound]
    | succ time previous =>
      rw [Function.iterate_succ_apply']
      let current := f^[time] start
      change current ≤ bound at previous
      change f current ≤ bound
      by_cases growth : current < f current
      · by_cases zero : current = 0
        · have initial : f 0 = 1 := by simp [f, Subsingleton.elim (2 : ZMod 1) 1]
          rw [zero, initial]; dsimp [bound]; omega
        obtain ⟨exactOrder, prime, exponent, primality, residue, positive, shape⟩ :=
          strictIncrease_shape (by omega : 0 < current) growth
        by_cases first : exponent = 1
        · have primeEq : prime = 2 * current + 1 := by simpa [first] using shape.symm
          have exactPrime : f current = prime - 1 := by rw [exactOrder, ← primeEq, Nat.totient_prime primality]
          have := boundPrime time prime primality residue primeEq exactPrime
          dsimp [bound]; omega
        · have exactPower : f current = (prime ^ exponent).totient := by rw [exactOrder, shape]
          have := boundPower time prime exponent primality residue (by omega) shape.symm exactPower
          have small := Nat.totient_lt (prime ^ exponent) (by omega)
          dsimp [bound]; omega
      · omega
  let orbit (time : ℕ) : Fin (bound + 1) := ⟨f^[time] start, Nat.lt_succ_of_le (allBounded time)⟩
  obtain ⟨left, right, distinct, equal⟩ := Finite.exists_ne_map_eq_of_infinite orbit
  have collision := congrArg Fin.val equal
  change f^[left] start = f^[right] start at collision
  rcases lt_or_gt_of_ne distinct with before | after
  · exact repeatFrom before collision
  · exact repeatFrom after collision.symm

end OMA.R_oeis_a176187_R1
