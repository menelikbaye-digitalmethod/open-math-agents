import OMAStatements.S_mo_360496
import Mathlib

namespace OMA.R_mo_360496_R2

open OMA.S_mo_360496

-- uses note #478294

/-- A single classical prime-interval input: Cullinan and Hajir, INTEGERS 12 (2012),
Theorem 1 and Table 1, row q = 12, a = 11, give a prime between x and 1.048x
for x ≥ 1792. The small intervals needed here are certified in this file. -/
def H1 : Prop := ∀ bound : ℕ, 1792 ≤ bound → ∃ prime : ℕ, prime.Prime ∧
  bound < prime ∧ prime < 2 * bound ∧ (prime : ℤ) ≡ -1 [ZMOD 12]

/-- A positive suffix witness at the remaining moduli. At each prefix its exact
gcd is removed from the modulus. -/
def H2 : Prop := ∀ size : ℕ, 1 < size →
  let modulus := size / (P (size - 1)).gcd size
  4 < modulus → modulus ≠ 6 →
  ∃ first ∈ Finset.Icc 1 (size - 1),
    ((∏ index ∈ Finset.Ico first size, Nat.nth Nat.Prime index : ℕ) : ℤ) ≡ 1
      [ZMOD ((size / (P first).gcd size : ℕ) : ℤ)]

/-- The independent negative suffix witness at the same remaining moduli. -/
def H3 : Prop := ∀ size : ℕ, 1 < size →
  let modulus := size / (P (size - 1)).gcd size
  4 < modulus → modulus ≠ 6 →
  ∃ second ∈ Finset.Icc 1 (size - 1),
    ((∏ index ∈ Finset.Ico second size, Nat.nth Nat.Prime index : ℕ) : ℤ) ≡ -1
      [ZMOD ((size / (P second).gcd size : ℕ) : ℤ)]

theorem appendPrimes {start stop : ℕ} (order : start ≤ stop) :
    P start * (∏ index ∈ Finset.Ico start stop, Nat.nth Nat.Prime index) = P stop :=
  Finset.prod_range_mul_prod_Ico (Nat.nth Nat.Prime) order

private theorem liftSign {size start : ℕ} {sign : ℤ} (order : start ≤ size)
    (residue : ((∏ index ∈ Finset.Ico start size, Nat.nth Nat.Prime index : ℕ) : ℤ)
      ≡ sign [ZMOD ((size / (P start).gcd size : ℕ) : ℤ)]) :
    (P size : ℤ) ≡ (P start : ℤ) * sign [ZMOD (size : ℤ)] := by
  let common := (P start).gcd size
  let tail := ∏ index ∈ Finset.Ico start size, Nat.nth Nat.Prime index
  change (tail : ℤ) ≡ sign [ZMOD ((size / common : ℕ) : ℤ)] at residue
  have mus : (common : ℤ) * ((size / common : ℕ) : ℤ) = size := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right (P start) size)
  have lifted : (common : ℤ) * tail ≡ (common : ℤ) * sign
      [ZMOD (common : ℤ) * ((size / common : ℕ) : ℤ)] := residue.mul_left'
  rw [mus] at lifted
  obtain ⟨factor, eqFactor⟩ := Nat.gcd_dvd_left (P start) size
  have pref : (P start : ℤ) = (factor : ℤ) * common := by
    exact_mod_cast eqFactor.trans (Nat.mul_comm _ _)
  have split : P start * tail = P size := appendPrimes order
  rw [← split, Nat.cast_mul, pref, mul_assoc, mul_assoc]
  exact lifted.mul_left _

theorem suffixCriterion {size start : ℕ} {sign : ℤ} (positive : 0 < size) (order : start ≤ size) :
    (P size : ℤ) ≡ (P start : ℤ) * sign [ZMOD (size : ℤ)] ↔
    ((∏ index ∈ Finset.Ico start size, Nat.nth Nat.Prime index : ℕ) : ℤ)
      ≡ sign [ZMOD ((size / (P start).gcd size : ℕ) : ℤ)] := by
  refine ⟨?_, liftSign order⟩
  intro congruence
  rw [← appendPrimes order, Nat.cast_mul] at congruence
  have reduced := Int.ModEq.cancel_left_div_gcd (by exact_mod_cast positive) congruence
  simpa only [Int.gcd_natCast_natCast, Int.natCast_ediv, Nat.gcd_comm size (P start)] using reduced

/-- Equal residues from a common block origin give a positive witness. This permits
counting first occurrences without evaluating any primorial modulo the full index. -/
theorem blockCollision {origin first size : ℕ} (before : origin ≤ first) (order : first ≤ size)
    (collision : ((∏ index ∈ Finset.Ico origin size, Nat.nth Nat.Prime index : ℕ) : ℤ) ≡
      ((∏ index ∈ Finset.Ico origin first, Nat.nth Nat.Prime index : ℕ) : ℤ)
      [ZMOD ((size / (P origin).gcd size : ℕ) : ℤ)]) :
    (P size : ℤ) ≡ P first [ZMOD (size : ℤ)] := by
  rw [← appendPrimes before, Nat.cast_mul]
  exact liftSign (before.trans order) collision

private theorem tailCoprime {size start stop : ℕ} (positive : 0 < size)
    (beyond : size < Nat.nth Nat.Prime start) :
    (∏ index ∈ Finset.Ico start stop, Nat.nth Nat.Prime index).Coprime size := by
  apply Nat.coprime_prod_left_iff.mpr
  intro index member
  have lower := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
    (Finset.mem_Ico.mp member).1
  exact (Nat.prime_nth_prime index).coprime_iff_not_dvd.mpr
    (fun divides => (beyond.trans_le lower).not_ge (Nat.le_of_dvd positive divides))

private theorem stableGcd {size start stop : ℕ} (pos : 0 < size)
    (beyond : size < Nat.nth Nat.Prime start) (order : start ≤ stop) :
    (P stop).gcd size = (P start).gcd size := by
  rw [← appendPrimes order]
  exact Nat.Coprime.gcd_mul_right_cancel _ (tailCoprime pos beyond)

private theorem largeNth (index : ℕ) (large : 4 ≤ index) :
    2 * index + 3 ≤ Nat.nth Nat.Prime index := by
  induction index, large using Nat.le_induction with
  | base => simp [Nat.nth_prime_four_eq_eleven]
  | succ index large previous =>
    have inc : Nat.nth Nat.Prime index < Nat.nth Nat.Prime (index + 1) :=
      (Nat.nth_lt_nth (p := Nat.Prime) Nat.infinite_setOfPred_prime).mpr (Nat.lt_succ_self index)
    have last : Nat.nth Nat.Prime index % 2 = 1 :=
      (Nat.prime_nth_prime index).eq_two_or_odd.resolve_left (by omega)
    have next : Nat.nth Nat.Prime (index + 1) % 2 = 1 :=
      (Nat.prime_nth_prime (index + 1)).eq_two_or_odd.resolve_left (by omega)
    omega

private theorem possibleRemainder {modulus residue : ℕ}
    (small : modulus = 3 ∨ modulus = 4 ∨ modulus = 6)
    (bound : residue < modulus) (unit : residue.gcd modulus = 1) :
    residue = 1 ∨ residue + 1 = modulus := by
  rcases small with rfl | rfl | rfl <;> revert unit <;> interval_cases residue <;> decide

private theorem unitSigns {modulus value : ℕ}
    (small : modulus = 3 ∨ modulus = 4 ∨ modulus = 6) (unit : value.Coprime modulus) :
    (value : ℤ) ≡ 1 [ZMOD (modulus : ℤ)] ∨ (value : ℤ) ≡ -1 [ZMOD (modulus : ℤ)] := by
  have remainder := possibleRemainder small (Nat.mod_lt value (by omega : 0 < modulus))
    ((Nat.gcd_rec modulus value).symm.trans unit.symm)
  rcases small with rfl | rfl | rfl <;> change (_ % _ = _ % _ ∨ _ % _ = _ % _) <;> omega

private theorem coverChain (points : List ℕ) (lower bound modulus : ℕ)
    (above : lower ≤ bound) (below : bound < points.foldl (fun _ point => point) lower)
    (valid : ((points.zip (lower :: points)).all (fun item => decide
      (item.1.Prime ∧ item.1 < 2 * item.2 ∧ (item.1 : ℤ) ≡ -1 [ZMOD (modulus : ℤ)]))) = true) :
    ∃ prime : ℕ, prime.Prime ∧ bound < prime ∧ prime < 2 * bound ∧
      (prime : ℤ) ≡ -1 [ZMOD (modulus : ℤ)] := by
  induction points generalizing lower with
  | nil => change bound < lower at below; omega
  | cons point more ih =>
    change (decide (point.Prime ∧ point < 2 * lower ∧ (point : ℤ) ≡ -1 [ZMOD (modulus : ℤ)]) && _) = true at valid
    rw [Bool.and_eq_true, decide_eq_true_eq] at valid
    by_cases hit : bound < point
    · exact ⟨point, valid.1.1, hit, by omega, valid.1.2.2⟩
    · exact ih point (by omega) below valid.2

private theorem primeInterval (known : H1) {bound modulus : ℕ} (above : 7 ≤ bound)
    (small : modulus = 3 ∨ modulus = 4 ∨ modulus = 6) :
    ∃ prime : ℕ, prime.Prime ∧ bound < prime ∧ prime < 2 * bound ∧
      (prime : ℤ) ≡ -1 [ZMOD (modulus : ℤ)] := by
  by_cases large : 1792 ≤ bound
  · obtain ⟨prime, hp, lower, upper, residue⟩ := known bound large
    have divides : (modulus : ℤ) ∣ 12 := by rcases small with rfl | rfl | rfl <;> decide
    exact ⟨prime, hp, lower, upper, residue.of_dvd divides⟩
  let third : List ℕ := [11,17,29,53,101,197,389,773,1523,3041]
  let fourth : List ℕ := [11,19,31,59,107,211,419,827,1627,3251]
  rcases small with rfl | rfl | rfl
  · exact coverChain third 7 bound 3 above (by change bound < 3041; omega)
      (by norm_num [third, List.zip, List.zipWith, List.all, Int.ModEq])
  · exact coverChain fourth 7 bound 4 above (by change bound < 3251; omega)
      (by norm_num [fourth, List.zip, List.zipWith, List.all, Int.ModEq])
  · exact coverChain third 7 bound 6 above (by change bound < 3041; omega)
      (by norm_num [third, List.zip, List.zipWith, List.all, Int.ModEq])

private theorem smallSigns {size : ℕ} (large : 1 < size)
    (small : size / (P (size - 1)).gcd size ≤ 2) :
    (P size : ℤ) ≡ P (size - 1) [ZMOD (size : ℤ)] ∧
    (P size : ℤ) ≡ -(P (size - 1) : ℤ) [ZMOD (size : ℤ)] := by
  let start := size - 1
  let modulus := size / (P start).gcd size
  change modulus ≤ 2 at small
  have factor : (P start).gcd size * modulus = size :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right (P start) size)
  have pos : modulus ≠ 0 := by intro zero; rw [zero, Nat.mul_zero] at factor; omega
  have splitSmall (number : ℕ) (upper : number ≤ 2) (nonzero : number ≠ 0) :
      number = 1 ∨ number = 2 := by omega
  have options := splitSmall modulus small pos
  have succ : start + 1 = size := by dsimp [start]; omega
  have singleton : (∏ index ∈ Finset.Ico start size, Nat.nth Nat.Prime index) =
      Nat.nth Nat.Prime start := by rw [← succ]; simp
  have odd := (Nat.prime_nth_prime start).eq_two_or_odd.resolve_left (by
    have low := Nat.add_two_le_nth_prime start; dsimp [start] at *; omega)
  have pair : (Nat.nth Nat.Prime start : ℤ) ≡ 1 [ZMOD (modulus : ℤ)] ∧
      (Nat.nth Nat.Prime start : ℤ) ≡ -1 [ZMOD (modulus : ℤ)] := by
    change (_ % _ = _ % _ ∧ _ % _ = _ % _)
    rcases options with eqOne | eqTwo
    · rw [eqOne]; omega
    · rw [eqTwo]; omega
  rw [← singleton] at pair
  exact ⟨by simpa using liftSign (by omega : start ≤ size) pair.1,
    by simpa using liftSign (by omega : start ≤ size) pair.2⟩

private theorem flipSigns (interval : H1) {size : ℕ} (large : 1 < size)
    (small : let modulus := size / (P (size - 1)).gcd size
      modulus = 3 ∨ modulus = 4 ∨ modulus = 6) :
    ∃ first ∈ Finset.Icc 1 (size - 1), ∃ second ∈ Finset.Icc 1 (size - 1),
      (P size : ℤ) ≡ P first [ZMOD (size : ℤ)] ∧
      (P size : ℤ) ≡ -(P second : ℤ) [ZMOD (size : ℤ)] := by
  let modulus := size / (P (size - 1)).gcd size
  change modulus = 3 ∨ modulus = 4 ∨ modulus = 6 at small
  have sizeSeven : 7 ≤ size := by
    by_contra! below
    change size / (P (size - 1)).gcd size = 3 ∨ size / (P (size - 1)).gcd size = 4 ∨
      size / (P (size - 1)).gcd size = 6 at small
    revert small
    interval_cases size <;> norm_num [P, Finset.prod_range_succ,
      Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five,
      Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven]
  obtain ⟨prime, hp, above, below, flip⟩ := primeInterval interval sizeSeven small
  obtain ⟨start, rfl⟩ := Nat.subset_range_nth (p := Nat.Prime) hp
  have lastBound := largeNth (size - 1) (by omega)
  have before := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp
    (show Nat.nth Nat.Prime start < Nat.nth Nat.Prime (size - 1) by omega)
  have positive : 1 ≤ start := by
    by_contra! zero
    rw [show start = 0 by omega, Nat.nth_prime_zero_eq_two] at above
    omega
  have nextAbove := above.trans ((Nat.nth_strictMono Nat.infinite_setOfPred_prime)
    (Nat.lt_succ_self start))
  have firstMod : size / (P start).gcd size = modulus := by
    dsimp [modulus]; rw [stableGcd (by omega) above before.le]
  have nextMod : size / (P (start + 1)).gcd size = modulus := by
    dsimp [modulus]; rw [stableGcd (by omega) nextAbove (by omega : start + 1 ≤ size - 1)]
  let tail := ∏ index ∈ Finset.Ico (start + 1) size, Nat.nth Nat.Prime index
  have modDiv : modulus ∣ size := ⟨(P (size - 1)).gcd size,
    (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm⟩
  have unit : tail.Coprime modulus := Nat.Coprime.of_dvd_right modDiv
    (tailCoprime (by omega : 0 < size) nextAbove)
  have prefixSplit : (∏ index ∈ Finset.Ico start size, Nat.nth Nat.Prime index) =
      Nat.nth Nat.Prime start * tail := Finset.prod_eq_prod_Ico_succ_bot (by omega) _
  have firstIn : start ∈ Finset.Icc 1 (size - 1) := Finset.mem_Icc.mpr ⟨positive, before.le⟩
  have nextIn : start + 1 ∈ Finset.Icc 1 (size - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rcases unitSigns small unit with plus | minus
  · refine ⟨start + 1, nextIn, start, firstIn, ?_, ?_⟩
    · rw [← nextMod] at plus
      simpa using liftSign (by omega : start + 1 ≤ size) plus
    · have alt := flip.mul plus
      rw [← firstMod] at alt
      have res : ((∏ index ∈ Finset.Ico start size, Nat.nth Nat.Prime index : ℕ) : ℤ) ≡ -1
          [ZMOD ((size / (P start).gcd size : ℕ) : ℤ)] := by simpa [prefixSplit] using alt
      simpa using liftSign (by omega : start ≤ size) res
  · refine ⟨start, firstIn, start + 1, nextIn, ?_, ?_⟩
    · have alt := flip.mul minus
      rw [← firstMod] at alt
      have res : ((∏ index ∈ Finset.Ico start size, Nat.nth Nat.Prime index : ℕ) : ℤ) ≡ 1
          [ZMOD ((size / (P start).gcd size : ℕ) : ℤ)] := by simpa [prefixSplit] using alt
      simpa using liftSign (by omega : start ≤ size) res
    · rw [← nextMod] at minus
      simpa using liftSign (by omega : start + 1 ≤ size) minus

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_360496.main := by
  intro interval positiveTail negativeTail size large
  let modulus := size / (P (size - 1)).gcd size
  by_cases tiny : modulus ≤ 2
  · have inside : size - 1 ∈ Finset.Icc 1 (size - 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    exact ⟨size - 1, inside, size - 1, inside, smallSigns large tiny⟩
  by_cases small : modulus = 3 ∨ modulus = 4 ∨ modulus = 6
  · exact flipSigns interval large small
  have greater : 4 < modulus := by omega
  have notSix : modulus ≠ 6 := by omega
  obtain ⟨first, firstIn, plus⟩ := positiveTail size large greater notSix
  obtain ⟨second, secondIn, minus⟩ := negativeTail size large greater notSix
  have firstLe := (Finset.mem_Icc.mp firstIn).2
  have secondLe := (Finset.mem_Icc.mp secondIn).2
  exact ⟨first, firstIn, second, secondIn, by simpa using liftSign (by omega : first ≤ size) plus,
    by simpa using liftSign (by omega : second ≤ size) minus⟩

end OMA.R_mo_360496_R2
