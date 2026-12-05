import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H2_R1_H2_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2_H2_R2 (seed_divisibility)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1 (mem_S_of_dvd_succ)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2
  (mem_S_of_dvd_c_mul_prod dvd_c_of_sq_dvd_c_mul_prod three_dvd_two_pow_odd_add_one)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H2_R1 (mem_S_mod_three_eq_one_of_three_mem_S)

private theorem primeOutsideOne {modulus : ℕ} (large : 1 < modulus) : ∀ number : ℕ,
    0 < number → number % modulus ≠ 1 → ∃ prime, prime.Prime ∧ prime ∣ number ∧ prime % modulus ≠ 1 := by
  intro number
  induction number using Nat.strong_induction_on with
  | h number smaller =>
    intro positive outside
    have nonunit : number ≠ 1 := fun equal => outside (by simpa [equal] using Nat.mod_eq_of_lt large)
    have firstPrime := Nat.minFac_prime nonunit
    obtain ⟨rest, decomposition⟩ := Nat.minFac_dvd number
    by_cases good : number.minFac % modulus = 1
    · have restPos : 0 < rest := Nat.pos_of_ne_zero fun zero => by
        have : number = 0 := by simpa [zero] using decomposition
        omega
      have less : rest < number := calc
        rest = 1 * rest := (one_mul _).symm
        _ < number.minFac * rest := Nat.mul_lt_mul_of_pos_right firstPrime.one_lt restPos
        _ = number := decomposition.symm
      have same := congrArg (fun value : ℕ => value % modulus) decomposition
      simp only [Nat.mul_mod, good, one_mul, Nat.mod_mod] at same
      obtain ⟨prime, isPrime, divides, residue⟩ := smaller rest less restPos (fun equal => outside (same.trans equal))
      exact ⟨prime, isPrime, divides.trans (decomposition ▸ dvd_mul_left rest number.minFac), residue⟩
    · exact ⟨number.minFac, firstPrime, Nat.minFac_dvd _, good⟩

private theorem allowedSeedResidue {prime exponent : ℕ} (isPrime : prime.Prime) (large : 3 < prime)
    (oddExponent : Odd exponent) (divides : prime ∣ 2 ^ exponent + 1) : prime % 8 = 1 ∨ prime % 8 = 3 := by
  let : Fact prime.Prime := ⟨isPrime⟩
  have zero := (ZMod.natCast_eq_zero_iff (2 ^ exponent + 1) prime).mpr divides
  push_cast at zero
  have power : (2 : ZMod prime) ^ exponent = -1 := eq_neg_of_add_eq_zero_left zero
  obtain ⟨half, shape⟩ := oddExponent
  refine (ZMod.exists_sq_eq_neg_two_iff (by omega : prime ≠ 2)).mp ⟨(2 : ZMod prime) ^ (half + 1), ?_⟩
  rw [← pow_add, show half + 1 + (half + 1) = exponent + 1 by omega, pow_succ, power]
  ring

theorem coreObstruction {core exponent : ℕ} {support : Finset ℕ} (large : 2 ≤ exponent)
    (oddExponent : Odd exponent) (oddCore : Odd core)
    (simple : ∀ prime ∈ support, Nat.Prime prime ∧ ¬ prime ∣ 2 ^ exponent * core)
    (balance : (∏ prime ∈ (2 ^ exponent * core).primeFactors, (1 + prime ^ (2 ^ exponent * core).factorization prime)) *
      (∏ prime ∈ support, (1 + prime)) = (2 * (2 ^ exponent * core)) * ∏ prime ∈ support, prime) :
    ∃ prime ∈ core.primeFactors, prime % 4 = 3 ∨ prime % 3 = 2 := by
  by_cases containsThree : 3 ∣ core
  · exact ⟨3, Nat.mem_primeFactors.mpr ⟨Nat.prime_three, containsThree, oddCore.pos.ne'⟩, Or.inl (by decide)⟩
  have seedDiv : 2 ^ exponent + 1 ∣ core * ∏ prime ∈ support, prime :=
    (dvd_mul_right _ _).trans (seed_divisibility (by omega) oddCore support balance)
  have threeSeed := three_dvd_two_pow_odd_add_one oddExponent
  have threeMem := mem_S_of_dvd_c_mul_prod (fun prime member => (simple prime member).1)
    Nat.prime_three containsThree (threeSeed.trans seedDiv)
  have residueOne {prime : ℕ} (member : prime ∈ support) (notThree : prime ≠ 3) : prime % 3 = 1 :=
    mem_S_mod_three_eq_one_of_three_mem_S (by omega) oddCore threeMem threeSeed simple balance member notThree
  obtain ⟨cofactor, seedEq⟩ := threeSeed
  have fourDiv : 4 ∣ 2 ^ exponent := pow_dvd_pow 2 large
  have cofactorFour : cofactor % 4 = 3 := by omega
  obtain ⟨companion, companionPrime, inCofactor, outsideFour⟩ := primeOutsideOne (by decide : 1 < 4)
    cofactor (by omega) (by omega)
  have notTwo : companion ≠ 2 := by rintro rfl; omega
  have oddCompanion := Nat.odd_iff.mp (companionPrime.odd_of_ne_two notTwo)
  have companionFour : companion % 4 = 3 := by omega
  have companionSeed : companion ∣ 2 ^ exponent + 1 := seedEq ▸ inCofactor.mul_left 3
  by_cases direct : companion ∣ core
  · exact ⟨companion, Nat.mem_primeFactors.mpr ⟨companionPrime, direct, oddCore.pos.ne'⟩, Or.inl companionFour⟩
  have notThree : companion ≠ 3 := by
    rintro rfl
    have twice : 3 * 3 ∣ 2 ^ exponent + 1 := seedEq ▸ Nat.mul_dvd_mul_left 3 inCofactor
    exact containsThree (dvd_c_of_sq_dvd_c_mul_prod (fun prime member => (simple prime member).1)
      Nat.prime_three (twice.trans seedDiv))
  have beyond : 3 < companion := by have := companionPrime.two_le; omega
  have companionMem := mem_S_of_dvd_c_mul_prod (fun prime member => (simple prime member).1)
    companionPrime direct (companionSeed.trans seedDiv)
  have companionThree := residueOne companionMem notThree
  have companionEight := allowedSeedResidue companionPrime beyond oddExponent companionSeed
  have companionResidue : companion % 24 = 19 := by omega
  let quarter := (1 + companion) / 4
  have quarterThree : quarter % 3 = 2 := by dsimp [quarter]; omega
  have quarterOdd : quarter % 2 = 1 := by dsimp [quarter]; omega
  obtain ⟨child, childPrime, inQuarter, outsideThree⟩ := primeOutsideOne (by decide : 1 < 3)
    quarter (by omega) (by omega)
  have childNotTwo : child ≠ 2 := by rintro rfl; omega
  have notDivThree : ¬ 3 ∣ child := fun divides => by have := divides.trans inQuarter; omega
  have childResidue : child % 3 = 2 := by omega
  have inShift : child ∣ 1 + companion := inQuarter.trans (Nat.div_dvd_of_dvd (by omega : 4 ∣ 1 + companion))
  have inCore : child ∣ core := by
    by_contra missing
    have found := mem_S_of_dvd_succ simple balance companionMem childPrime childNotTwo missing inShift
    have := residueOne found (by omega)
    omega
  exact ⟨child, Nat.mem_primeFactors.mpr ⟨childPrime, inCore, oddCore.pos.ne'⟩, Or.inr childResidue⟩

private theorem crossBound {small large : ℕ} (order : small ≤ large) :
    (large + 1) * small ≤ large * (small + 1) := by nlinarith only [order]

private theorem fourthBound {width : ℕ} (large : 5 ≤ width) :
    (width + 1) ^ 2 * (width ^ 2 + 1) ^ 2 ≤ (width + 3) * width ^ 5 := by
  obtain ⟨offset, rfl⟩ := Nat.exists_eq_add_of_le large
  apply Nat.le.intro (k := offset ^ 5 + 22 * offset ^ 4 + 186 * offset ^ 3 +
    737 * offset ^ 2 + 1293 * offset + 664)
  ring

private theorem lowerFactor {mass weight first second root power : ℕ}
    (positive : 0 < second * root * power)
    (balance : mass * (first + 1) * (second + 1) * (root + 1) * (power + 1) =
      2 * weight * first * second * root * power) : mass * (first + 1) ≤ 2 * weight * first := by
  apply Nat.le_of_mul_le_mul_right (c := second * root * power) _ positive
  calc
    _ = mass * (first + 1) * second * root * power := by ring
    _ ≤ mass * (first + 1) * (second + 1) * (root + 1) * (power + 1) := by gcongr <;> omega
    _ = _ := by rw [balance]; ring

theorem deficitBounds {mass weight first second root power : ℕ} (positive : 0 < mass)
    (wide : 5 ≤ min first second) (largeRoot : (min first second) ^ 2 ≤ root)
    (largePower : (min first second) ^ 2 ≤ power)
    (balance : mass * (first + 1) * (second + 1) * (root + 1) * (power + 1) =
      2 * weight * first * second * root * power) :
    mass < 2 * weight ∧ mass ≤ min first second * (2 * weight - mass) ∧
      min first second * (2 * weight - mass) ≤ 3 * mass := by
  let width := min first second
  change 5 ≤ width at wide
  change width ^ 2 ≤ root at largeRoot
  change width ^ 2 ≤ power at largePower
  have firstBound : width ≤ first := min_le_left _ _
  have secondBound : width ≤ second := min_le_right _ _
  have widthPos : 0 < width := by omega
  have firstPos : 0 < first := by omega
  have secondPos : 0 < second := by omega
  have rootPos : 0 < root := (pow_pos widthPos 2).trans_le largeRoot
  have powerPos : 0 < power := (pow_pos widthPos 2).trans_le largePower
  have low : mass * (width + 1) ≤ 2 * weight * width := by
    by_cases small : first ≤ second
    · simpa [width, min_eq_left small] using lowerFactor (by positivity : 0 < second * root * power) balance
    · have reverse : mass * (second + 1) * (first + 1) * (root + 1) * (power + 1) =
          2 * weight * second * first * root * power := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using balance
      simpa [width, min_eq_right (le_of_not_ge small)] using lowerFactor (by positivity : 0 < first * root * power) reverse
  have product := Nat.mul_le_mul (Nat.mul_le_mul (crossBound firstBound) (crossBound secondBound))
    (Nat.mul_le_mul (crossBound largeRoot) (crossBound largePower))
  have scaled : ((first + 1) * (second + 1) * (root + 1) * (power + 1)) * width ^ 6 ≤
      (first * second * root * power) * ((width + 1) ^ 2 * (width ^ 2 + 1) ^ 2) := by
    convert product using 1 <;> ring
  have upper : 2 * weight * width ≤ mass * (width + 3) := by
    apply Nat.le_of_mul_le_mul_right (c := first * second * root * power * width ^ 5) _ (by positivity)
    calc
      _ = (2 * weight * first * second * root * power) * width ^ 6 := by ring
      _ = mass * (((first + 1) * (second + 1) * (root + 1) * (power + 1)) * width ^ 6) := by rw [← balance]; ring
      _ ≤ mass * ((first * second * root * power) * ((width + 1) ^ 2 * (width ^ 2 + 1) ^ 2)) := Nat.mul_le_mul_left _ scaled
      _ ≤ mass * ((first * second * root * power) * ((width + 3) * width ^ 5)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (fourthBound wide))
      _ = _ := by ring
  have gap : mass < 2 * weight := by
    by_contra! wrong
    have impossible := low.trans (Nat.mul_le_mul_right width wrong)
    nlinarith only [impossible, positive]
  have restore : (2 * weight - mass) * width + mass * width = 2 * weight * width := by
    rw [← Nat.add_mul, Nat.sub_add_cancel gap.le]
  change mass < 2 * weight ∧ mass ≤ width * (2 * weight - mass) ∧ width * (2 * weight - mass) ≤ 3 * mass
  refine ⟨gap, ?_, ?_⟩ <;> nlinarith only [low, upper, restore]

private theorem coreProduct {core exponent : ℕ} (positive : 0 < exponent) (oddCore : Odd core) :
    (∏ prime ∈ (2 ^ exponent * core).primeFactors, (1 + prime ^ (2 ^ exponent * core).factorization prime)) =
    (2 ^ exponent + 1) * ∏ prime ∈ core.primeFactors, (1 + prime ^ core.factorization prime) := by
  have notEven : ¬ 2 ∣ core := by obtain ⟨part, shape⟩ := oddCore; omega
  have missing : 2 ∉ core.primeFactors := fun member => notEven (Nat.dvd_of_mem_primeFactors member)
  have factors : (2 ^ exponent * core).primeFactors = insert 2 core.primeFactors := by
    rw [Nat.primeFactors_mul (Nat.two_pow_pos _).ne' oddCore.pos.ne', Nat.primeFactors_prime_pow positive.ne' Nat.prime_two]
    simp
  have atTwo : (2 ^ exponent * core).factorization 2 = exponent := by
    rw [Nat.factorization_mul (Nat.two_pow_pos _).ne' oddCore.pos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd notEven, add_zero]
  rw [factors, Finset.prod_insert missing, atTwo, add_comm 1]
  apply congrArg (fun value : ℕ => (2 ^ exponent + 1) * value)
  apply Finset.prod_congr rfl
  intro prime member
  have different : prime ≠ 2 := fun same => missing (same ▸ member)
  rw [Nat.factorization_mul (Nat.two_pow_pos _).ne' oddCore.pos.ne', Finsupp.add_apply, Nat.prime_two.factorization_pow,
    Finsupp.single_eq_of_ne different, zero_add]

private theorem stripThree {support : Finset ℕ} {root first second : ℕ} (rootMem : root ∈ support)
    (firstMem : first ∈ support) (secondMem : second ∈ support) (distinct : first ≠ second)
    (firstSmall : first < root) (secondSmall : second < root) (value : ℕ → ℕ) :
    (∏ prime ∈ support, value prime) = value root * value first * value second *
      ∏ prime ∈ ((support.erase root).erase first).erase second, value prime := by
  have firstRem := Finset.mem_erase.mpr ⟨firstSmall.ne, firstMem⟩
  have secondRem := Finset.mem_erase.mpr ⟨Ne.symm distinct, Finset.mem_erase.mpr ⟨secondSmall.ne, secondMem⟩⟩
  calc
    _ = value root * ∏ prime ∈ support.erase root, value prime := (Finset.mul_prod_erase _ _ rootMem).symm
    _ = value root * (value first * ∏ prime ∈ (support.erase root).erase first, value prime) := by rw [Finset.mul_prod_erase _ _ firstRem]
    _ = _ := by rw [← Finset.mul_prod_erase _ value secondRem]; ring

theorem forkDeficit {core exponent root first second : ℕ} {support : Finset ℕ} (exponentPos : 0 < exponent)
    (oddCore : Odd core) (simple : ∀ prime ∈ support, Nat.Prime prime) (rootMem : root ∈ support)
    (firstMem : first ∈ support) (secondMem : second ∈ support) (distinct : first ≠ second)
    (firstLarge : 3 < first) (secondLarge : 3 < second) (firstSmall : first < root) (secondSmall : second < root)
    (seed : 3 * root ∣ 2 ^ exponent + 1) (valuation : (1 + root).factorization 2 = 1)
    (children : first * second ∣ ordCompl[2] (1 + root))
    (balance : (∏ prime ∈ (2 ^ exponent * core).primeFactors, (1 + prime ^ (2 ^ exponent * core).factorization prime)) *
      (∏ prime ∈ support, (1 + prime)) = (2 * (2 ^ exponent * core)) * ∏ prime ∈ support, prime) :
    let rest := ((support.erase root).erase first).erase second
    let mass := (∏ prime ∈ core.primeFactors, (1 + prime ^ core.factorization prime)) * ∏ prime ∈ rest, (1 + prime)
    let weight := core * ∏ prime ∈ rest, prime
    mass < 2 * weight ∧ mass ≤ min first second * (2 * weight - mass) ∧ min first second * (2 * weight - mass) ≤ 3 * mass := by
  dsimp only
  have product := stripThree rootMem firstMem secondMem distinct firstSmall secondSmall
  rw [coreProduct exponentPos oddCore, product (fun prime => 1 + prime), product (fun prime => prime)] at balance
  have mixed := Nat.le_of_dvd (Nat.ordCompl_pos 2 (show 0 < 1 + root by omega).ne') children
  change first * second ≤ (1 + root) / 2 ^ (1 + root).factorization 2 at mixed
  rw [valuation, pow_one] at mixed
  have square : (min first second) ^ 2 ≤ first * second := by
    rw [pow_two]; exact Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)
  have seedBound := Nat.le_of_dvd (show 0 < 2 ^ exponent + 1 by positivity) seed
  have firstFive : 5 ≤ first := by
    by_contra! small
    have same : first = 4 := by omega
    exact (by decide : ¬ Nat.Prime 4) (same ▸ simple first firstMem)
  have secondFive : 5 ≤ second := by
    by_contra! small
    have same : second = 4 := by omega
    exact (by decide : ¬ Nat.Prime 4) (same ▸ simple second secondMem)
  apply deficitBounds (root := root) (power := 2 ^ exponent) (by apply Nat.mul_pos <;> exact Finset.prod_pos (fun _ _ => by positivity)) (le_min firstFive secondFive)
    (by omega) (by omega)
  simpa [id, add_comm, mul_assoc, mul_comm, mul_left_comm] using balance

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    (∃ prime ∈ c.primeFactors, prime % 4 = 3) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
      5 ≤ a → Odd a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      (3 ∣ c ∨ 3 ∈ S) →
      ∀ q ∈ S, 3 < q → 3 * q ∣ 2 ^ a + 1 →
      q % 8 = 1 → (1 + q).factorization 2 = 1 →
      ∀ p r : ℕ, p ∈ S → r ∈ S → 3 < p → 3 < r → p ≠ r → p < q → r < q →
      ¬ p ∣ 2 ^ a + 1 → ¬ r ∣ 2 ^ a + 1 →
      (∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
      p * r ∣ ordCompl[2] (1 + q) →
      (¬ 3 ∣ c → q % 24 = 1 ∧ p % 3 = 1 ∧ r % 3 = 1) →
      (q % 3 = 2 → 3 ∣ c ∧ 3 * p * r ∣ ordCompl[2] (1 + q)) →
      let rest := ((S.erase q).erase p).erase r
      let mass := (∏ t ∈ c.primeFactors, (1 + t ^ c.factorization t)) * ∏ t ∈ rest, (1 + t)
      let weight := c * ∏ t ∈ rest, t
      mass ≤ B * (2 * weight - mass)

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    (¬ ∃ prime ∈ c.primeFactors, prime % 4 = 3) → (∃ prime ∈ c.primeFactors, prime % 3 = 2) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
      5 ≤ a → Odd a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      (3 ∣ c ∨ 3 ∈ S) →
      ∀ q ∈ S, 3 < q → 3 * q ∣ 2 ^ a + 1 →
      q % 8 = 1 → (1 + q).factorization 2 = 1 →
      ∀ p r : ℕ, p ∈ S → r ∈ S → 3 < p → 3 < r → p ≠ r → p < q → r < q →
      ¬ p ∣ 2 ^ a + 1 → ¬ r ∣ 2 ^ a + 1 →
      (∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
      p * r ∣ ordCompl[2] (1 + q) →
      (¬ 3 ∣ c → q % 24 = 1 ∧ p % 3 = 1 ∧ r % 3 = 1) →
      (q % 3 = 2 → 3 ∣ c ∧ 3 * p * r ∣ ordCompl[2] (1 + q)) →
      let rest := ((S.erase q).erase p).erase r
      let mass := (∏ t ∈ c.primeFactors, (1 + t ^ c.factorization t)) * ∏ t ∈ rest, (1 + t)
      let weight := c * ∏ t ∈ rest, t
      mass ≤ B * (2 * weight - mass)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H2_R1.H2 := by
  intro direct shifted core oddCore powerful
  have fromGap (bound : ℕ) (gap :
      ∀ a : ℕ, ∀ S : Finset ℕ,
        let b := 2 ^ a * core
        let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
        5 ≤ a → Odd a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) → u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
        (3 ∣ core ∨ 3 ∈ S) → ∀ q ∈ S, 3 < q → 3 * q ∣ 2 ^ a + 1 →
        q % 8 = 1 → (1 + q).factorization 2 = 1 →
        ∀ p r : ℕ, p ∈ S → r ∈ S → 3 < p → 3 < r → p ≠ r → p < q → r < q →
        ¬ p ∣ 2 ^ a + 1 → ¬ r ∣ 2 ^ a + 1 → (∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
        p * r ∣ ordCompl[2] (1 + q) → (¬ 3 ∣ core → q % 24 = 1 ∧ p % 3 = 1 ∧ r % 3 = 1) →
        (q % 3 = 2 → 3 ∣ core ∧ 3 * p * r ∣ ordCompl[2] (1 + q)) →
        let rest := ((S.erase q).erase p).erase r
        let mass := (∏ t ∈ core.primeFactors, (1 + t ^ core.factorization t)) * ∏ t ∈ rest, (1 + t)
        let weight := core * ∏ t ∈ rest, t
        mass ≤ bound * (2 * weight - mass)) :
      ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * core
      let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
      5 ≤ a → Odd a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      (3 ∣ core ∨ 3 ∈ S) →
      ∀ q ∈ S, 3 < q → 3 * q ∣ 2 ^ a + 1 →
      q % 8 = 1 → (1 + q).factorization 2 = 1 →
      ∀ p r : ℕ, p ∈ S → r ∈ S → 3 < p → 3 < r → p ≠ r → p < q → r < q →
      ¬ p ∣ 2 ^ a + 1 → ¬ r ∣ 2 ^ a + 1 →
      (∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
      p * r ∣ ordCompl[2] (1 + q) →
      (¬ 3 ∣ core → q % 24 = 1 ∧ p % 3 = 1 ∧ r % 3 = 1) →
      (q % 3 = 2 → 3 ∣ core ∧ 3 * p * r ∣ ordCompl[2] (1 + q)) →
      min p r ≤ 3 * bound := by
    intro a S
    dsimp only
    intro large oddExponent card interval simple balance three q memberQ qLarge seed modEight valuation p r
      memberP memberR pLarge rLarge distinct pSmall rSmall notSeedP notSeedR unique parents rigid residue
    have lower := gap a S large oddExponent card interval simple balance three q memberQ qLarge seed modEight valuation
      p r memberP memberR pLarge rLarge distinct pSmall rSmall notSeedP notSeedR unique parents rigid residue
    obtain ⟨positive, _, upper⟩ := forkDeficit (by omega) oddCore (fun t ht => (simple t ht).1) memberQ memberP
      memberR distinct pLarge rLarge pSmall rSmall seed valuation parents balance
    have scaled := upper.trans (Nat.mul_le_mul_left 3 lower)
    apply Nat.le_of_mul_le_mul_right _ (Nat.sub_pos_of_lt positive)
    simpa only [Nat.mul_assoc] using scaled
  by_cases first : ∃ prime ∈ core.primeFactors, prime % 4 = 3
  · obtain ⟨bound, gap⟩ := direct core oddCore powerful first
    exact ⟨3 * bound, fromGap bound gap⟩
  by_cases second : ∃ prime ∈ core.primeFactors, prime % 3 = 2
  · obtain ⟨bound, gap⟩ := shifted core oddCore powerful first second
    exact ⟨3 * bound, fromGap bound gap⟩
  refine ⟨0, ?_⟩
  intro exponent support
  dsimp only
  intro large oddExponent _ _ simple balance
  obtain ⟨prime, member, bad | bad⟩ := coreObstruction (by omega) oddExponent oddCore simple balance
  · exact (first ⟨prime, member, bad⟩).elim
  · exact (second ⟨prime, member, bad⟩).elim

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H2_R1_H2_R1
