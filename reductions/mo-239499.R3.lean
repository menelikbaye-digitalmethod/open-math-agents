import OMAStatements.S_mo_239499
import Mathlib

namespace OMA.R_mo_239499_R3

private theorem negativePower {candidate divisor : ℕ} (factor : divisor ∣ candidate)
    (passed : candidate ∣ 2 ^ ((candidate - 1) / 2) + 1) :
    (2 : ZMod divisor) ^ ((candidate - 1) / 2) = -1 := by
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr (factor.trans passed)
  push_cast at zero
  linear_combination zero

theorem primePowerFermat {candidate prime exponent : ℕ} (odd : candidate % 2 = 1)
    (primality : prime.Prime) (positive : 0 < exponent) (factor : prime ^ exponent ∣ candidate)
    (passed : candidate ∣ 2 ^ ((candidate - 1) / 2) + 1) :
    (2 : ZMod (prime ^ exponent)) ^ (prime - 1) = 1 := by
  have divides := (dvd_pow_self prime (by omega : exponent ≠ 0)).trans factor
  have notTwo : prime ≠ 2 := by
    rintro rfl
    have even := Nat.mod_eq_zero_of_dvd divides
    omega
  have primeOdd := primality.odd_of_ne_two notTwo
  have cop := primeOdd.coprime_two_left.pow_right exponent
  have euler := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient cop)
  have totientOrder : orderOf (2 : ZMod (prime ^ exponent)) ∣ prime ^ (exponent - 1) * (prime - 1) := by
    rw [← Nat.totient_prime_pow primality positive]
    exact orderOf_dvd_of_pow_eq_one (by simpa using euler)
  have orderDiv : orderOf (2 : ZMod (prime ^ exponent)) ∣ candidate - 1 := by
    apply orderOf_dvd_of_pow_eq_one
    rw [show candidate - 1 = (candidate - 1) / 2 * 2 by omega, pow_mul,
      negativePower factor passed]
    norm_num
  have nondiv : ¬ prime ∣ orderOf (2 : ZMod (prime ^ exponent)) := by
    intro hypothetical
    have one := Nat.dvd_sub divides (hypothetical.trans orderDiv)
    rw [show candidate - (candidate - 1) = 1 by omega] at one
    exact primality.not_dvd_one one
  have copOrder := (primality.coprime_iff_not_dvd.mpr nondiv).symm.pow_right (exponent - 1)
  exact orderOf_dvd_iff_pow_eq_one.mp (copOrder.dvd_of_dvd_mul_left totientOrder)

theorem signedCofactor {prime cofactor : ℕ} (primality : prime.Prime)
    (primeOdd : prime % 2 = 1) (cofactorOdd : cofactor % 2 = 1) :
    prime ∣ 2 ^ ((prime * cofactor - 1) / 2) + 1 ↔
    (2 : ZMod prime) ^ ((cofactor - 1) / 2) * (2 : ZMod prime) ^ (prime / 2) = -1 := by
  let : Fact prime.Prime := ⟨primality⟩
  have split : prime * cofactor = 2 * (prime * ((cofactor - 1) / 2) + (prime - 1) / 2) + 1 := by
    calc
      prime * cofactor = prime * (2 * ((cofactor - 1) / 2) + 1) := by
        congr 1; omega
      _ = 2 * (prime * ((cofactor - 1) / 2)) + prime := by ring
      _ = _ := by omega
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [show (prime * cofactor - 1) / 2 = prime * ((cofactor - 1) / 2) + prime / 2 by omega,
    pow_add, pow_mul, ZMod.pow_card]
  exact add_eq_zero_iff_eq_neg

private theorem liftUnity {prime exponent degree : ℕ} {number : ℤ}
    (primality : prime.Prime) (odd : Odd prime) (copDegree : ¬ prime ∣ degree)
    (root : (number : ZMod prime) = 1)
    (powered : (number : ZMod (prime ^ exponent)) ^ degree = 1) :
    (number : ZMod (prime ^ exponent)) = 1 := by
  let : Fact prime.Prime := ⟨primality⟩
  have divides : (prime : ℤ) ∣ number - 1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast; rw [root, sub_self]
  have unit : ¬ (prime : ℤ) ∣ number := by
    intro h
    have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
    rw [root] at zero
    exact one_ne_zero zero
  have divisible : (prime : ℤ) ^ exponent ∣ number ^ degree - 1 := by
    have cast := (ZMod.intCast_zmod_eq_zero_iff_dvd (number ^ degree - 1) (prime ^ exponent)).mp
      (by push_cast; rw [powered, sub_self])
    simpa using cast
  have equality := Int.emultiplicity_pow_sub_pow primality odd divides unit degree
  simp only [one_pow, emultiplicity_eq_zero.mpr copDegree, add_zero] at equality
  have result : (prime : ℤ) ^ exponent ∣ number - 1 := by
    rwa [pow_dvd_iff_le_emultiplicity, ← equality, ← pow_dvd_iff_le_emultiplicity]
  have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd (number - 1) (prime ^ exponent)).mpr
    (by simpa using result)
  push_cast at zero
  exact sub_eq_zero.mp zero

theorem exactTest {candidate : ℕ} (odd : candidate % 2 = 1) :
    candidate ∣ 2 ^ ((candidate - 1) / 2) + 1 ↔
    (∀ prime cofactor : ℕ, prime.Prime → candidate = prime * cofactor →
      (2 : ZMod prime) ^ ((cofactor - 1) / 2) * (2 : ZMod prime) ^ (prime / 2) = -1) ∧
    (∀ prime exponent : ℕ, prime.Prime → 2 ≤ exponent → prime ^ exponent ∣ candidate →
      (2 : ZMod (prime ^ exponent)) ^ (prime - 1) = 1) := by
  constructor
  · intro passed
    refine ⟨?_, fun prime exponent primality large factor =>
      primePowerFermat odd primality (by omega) factor passed⟩
    intro prime cofactor primality shape
    subst candidate
    obtain ⟨primeOdd, cofactorOdd⟩ := Nat.odd_mul.mp (Nat.odd_iff.mpr odd)
    exact (signedCofactor primality (Nat.odd_iff.mp primeOdd) (Nat.odd_iff.mp cofactorOdd)).mp
      ((dvd_mul_right prime cofactor).trans passed)
  · rintro ⟨localTest, powers⟩
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro prime exponent primality factor
    by_cases zeroExp : exponent = 0
    · simp [zeroExp]
    obtain ⟨cofactor, shape⟩ := (dvd_pow_self prime zeroExp).trans factor
    have parity : Odd (prime * cofactor) := shape ▸ Nat.odd_iff.mpr odd
    obtain ⟨primeOdd, cofactorOdd⟩ := Nat.odd_mul.mp parity
    have base := (signedCofactor primality (Nat.odd_iff.mp primeOdd) (Nat.odd_iff.mp cofactorOdd)).mpr
      (localTest prime cofactor primality shape)
    rw [← shape] at base
    by_cases once : exponent = 1
    · simpa [once] using base
    let number : ℤ := -(2 : ℤ) ^ ((candidate - 1) / 2)
    have value := (ZMod.natCast_eq_zero_iff _ _).mpr base
    push_cast at value
    have root : (number : ZMod prime) = 1 := by
      dsimp [number]; push_cast; linear_combination -value
    have primeMod := Nat.odd_iff.mp primeOdd
    have even : Even (prime - 1) := Nat.even_iff.mpr (by omega)
    have powered : (number : ZMod (prime ^ exponent)) ^ (prime - 1) = 1 := by
      dsimp [number]; push_cast
      rw [even.neg_pow, pow_right_comm, powers prime exponent primality (by omega) factor, one_pow]
    have noDiv : ¬ prime ∣ prime - 1 := by
      intro h
      have le := Nat.le_of_dvd (by have := primality.two_le; omega : 0 < prime - 1) h
      have := primality.two_le
      omega
    have lifted := liftUnity primality primeOdd noDiv root powered
    dsimp [number] at lifted
    push_cast at lifted
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination -lifted

private theorem candidateModEight {root : ℕ} (odd : root % 2 = 1) :
    (4 + root ^ 2) % 8 = 5 := by
  have choices : root % 8 = 1 ∨ root % 8 = 3 ∨ root % 8 = 5 ∨ root % 8 = 7 := by omega
  rw [Nat.add_mod, Nat.pow_mod]
  rcases choices with first | second | third | fourth <;> norm_num [*]

theorem factorModFour {root prime : ℕ} (odd : root % 2 = 1) (primality : prime.Prime)
    (factor : prime ∣ 4 + root ^ 2) : prime % 4 = 1 := by
  let : Fact prime.Prime := ⟨primality⟩
  have candidateMod := candidateModEight odd
  have notTwo : prime ≠ 2 := by
    rintro rfl
    have := Nat.mod_eq_zero_of_dvd factor
    omega
  have twoNonzero : (2 : ZMod prime) ≠ 0 := by
    intro zero
    have divides := (ZMod.natCast_eq_zero_iff 2 prime).mp (by simpa using zero)
    have := Nat.le_of_dvd (by decide : 0 < 2) divides
    have := primality.two_le
    omega
  have vanishes := (ZMod.natCast_eq_zero_iff _ _).mpr factor
  push_cast at vanishes
  have square : IsSquare (-1 : ZMod prime) := by
    refine ⟨(root : ZMod prime) / 2, ?_⟩
    field_simp [twoNonzero]
    linear_combination -vanishes
  have notThree := (ZMod.exists_sq_eq_neg_one_iff (p := prime)).mp square
  have primeOdd := Nat.odd_iff.mp (primality.odd_of_ne_two notTwo)
  omega

private theorem eulerFive {prime : ℕ} (primality : prime.Prime) (residue : prime % 8 = 5) :
    (2 : ZMod prime) ^ (prime / 2) = -1 := by
  let : Fact prime.Prime := ⟨primality⟩
  have cast : (prime : ZMod 8) = 5 := by
    exact (ZMod.natCast_eq_natCast_iff prime 5 8).mpr (by simpa [Nat.ModEq] using residue)
  have character : legendreSym prime 2 = -1 := by
    rw [legendreSym.at_two (by omega : prime ≠ 2)]
    norm_cast
    rw [cast]
    decide
  have power := legendreSym.eq_pow prime 2
  rw [character] at power
  simpa using power.symm

theorem korseltPasses {root : ℕ} (odd : root % 2 = 1) (squarefree : Squarefree (4 + root ^ 2))
    (korselt : ∀ prime : ℕ, prime.Prime → prime ∣ 4 + root ^ 2 → prime - 1 ∣ 4 + root ^ 2 - 1) :
    4 + root ^ 2 ∣ 2 ^ ((4 + root ^ 2 - 1) / 2) + 1 := by
  let candidate := 4 + root ^ 2
  have residue : candidate % 8 = 5 := candidateModEight odd
  change candidate ∣ 2 ^ ((candidate - 1) / 2) + 1
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro prime exponent primality powerFactor
  by_cases zero : exponent = 0
  · simp [zero]
  have factor := (dvd_pow_self prime zero).trans powerFactor
  have once : exponent = 1 := by
    by_contra unequal
    have squareFactor := (pow_dvd_pow prime (by omega : 2 ≤ exponent)).trans powerFactor
    exact (Nat.squarefree_iff_prime_squarefree.mp squarefree prime primality) (by simpa [candidate, pow_two] using squareFactor)
  subst exponent
  rw [pow_one]
  have four := factorModFour odd primality factor
  have divides : prime - 1 ∣ candidate - 1 := korselt prime primality factor
  have five : prime % 8 = 5 := by
    by_contra notFive
    have eight : 8 ∣ prime - 1 := Nat.dvd_of_mod_eq_zero (by omega)
    have := Nat.mod_eq_zero_of_dvd (eight.trans divides)
    omega
  obtain ⟨multiple, equation⟩ := divides
  have multipleOdd : Odd multiple := by
    apply Nat.odd_iff.mpr
    by_contra notOdd
    have even : 2 ∣ multiple := Nat.dvd_of_mod_eq_zero (by omega)
    have fourDiv : 4 ∣ prime - 1 := Nat.dvd_of_mod_eq_zero (by omega)
    have eight : 8 ∣ candidate - 1 := equation ▸ Nat.mul_dvd_mul fourDiv even
    have := Nat.mod_eq_zero_of_dvd eight
    omega
  have half : (candidate - 1) / 2 = (prime / 2) * multiple := by
    have double : 2 * ((prime / 2) * multiple) = candidate - 1 := by
      rw [← mul_assoc, show 2 * (prime / 2) = prime - 1 by omega, ← equation]
    omega
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [half, pow_mul, eulerFive primality five, multipleOdd.neg_one_pow, neg_add_cancel]

theorem tripleRootBound {root first second third : ℕ} (nontrivial : 1 < first * second)
    (thirdLarge : 1 < third) (shape : 4 + root ^ 2 = first * second * third)
    (korselt : third - 1 ∣ 4 + root ^ 2 - 1) : root < first * second := by
  let pair := first * second
  have shape' : 4 + root ^ 2 = pair * third := shape
  have expand : pair * third = pair * (third - 1) + pair := by
    conv_lhs => rw [show third = (third - 1) + 1 by omega]
    ring
  have multiple : third - 1 ∣ pair * (third - 1) := dvd_mul_left _ _
  have difference := Nat.dvd_sub korselt multiple
  change 1 < pair at nontrivial
  have bound : third ≤ pair := by
    have identity : 4 + root ^ 2 - 1 - pair * (third - 1) = pair - 1 := by omega
    rw [identity] at difference
    have := Nat.le_of_dvd (by omega : 0 < pair - 1) difference
    omega
  have squareBound := Nat.mul_le_mul_left pair bound
  change root < pair
  by_contra! contrary
  have := Nat.mul_le_mul contrary contrary
  nlinarith

def H1 : Prop := ∀ root : ℕ, root % 2 = 1 →
  let candidate := 4 + root ^ 2
  Squarefree candidate → ¬ candidate.Prime → ∃ prime cofactor : ℕ,
    prime.Prime ∧ candidate = prime * cofactor ∧
    (2 : ZMod prime) ^ ((cofactor - 1) / 2) * (2 : ZMod prime) ^ (prime / 2) ≠ -1

def H2 : Prop := ∀ root : ℕ, root % 2 = 1 →
  let candidate := 4 + root ^ 2
  ¬ Squarefree candidate →
  (∀ prime cofactor : ℕ, prime.Prime → candidate = prime * cofactor →
    (2 : ZMod prime) ^ ((cofactor - 1) / 2) * (2 : ZMod prime) ^ (prime / 2) = -1) →
  ∃ prime exponent : ℕ, prime.Prime ∧ 2 ≤ exponent ∧ prime ^ exponent ∣ candidate ∧
    (2 : ZMod (prime ^ exponent)) ^ (prime - 1) ≠ 1

theorem main : H1 → H2 → type_of% @OMA.S_mo_239499.main := by
  intro flatCase raisedCase root odd
  change (4 + root ^ 2).Prime ↔ 4 + root ^ 2 ∣ 2 ^ ((4 + root ^ 2 - 1) / 2) + 1
  constructor
  · intro primality
    apply korseltPasses odd primality.squarefree
    intro prime factorPrime factor
    rw [(Nat.prime_dvd_prime_iff_eq factorPrime primality).mp factor]
  · intro passed
    have residue := candidateModEight odd
    obtain ⟨signed, lifted⟩ := (exactTest (by omega : (4 + root ^ 2) % 2 = 1)).mp passed
    by_contra composite
    by_cases flat : Squarefree (4 + root ^ 2)
    · obtain ⟨prime, cofactor, primality, shape, excluded⟩ := flatCase root odd flat composite
      exact excluded (signed prime cofactor primality shape)
    · obtain ⟨prime, exponent, primality, large, factor, excluded⟩ := raisedCase root odd flat signed
      exact excluded (lifted prime exponent primality large factor)

end OMA.R_mo_239499_R3
