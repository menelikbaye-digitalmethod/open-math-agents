import OMAReductions.R_oeis_a006318_R1

/-!
Write `F(d) = X^(p^d)-X` and `G = gcd(f,F(n))`. A monic degree-`n` polynomial is
irreducible exactly when `G` does not divide the product of the maximal proper-subfield
polynomials `F(n/r)`. Thus one nonzero remainder suffices: neither complete splitting nor
individual Bézout certificates need be assumed. For prime-power degrees the product has one term.
-/

open Polynomial Finset OMA.S_oeis_a006318

namespace OMA.R_oeis_a006318_R1_H2_R1

def H1 : Prop :=
  ∀ base exponent : ℕ, base.Prime → 0 < exponent → 3 < base ^ (exponent + 1) → base ^ (exponent + 1) ≠ 16 →
    ∃ (prime : ℕ) (primeIs : prime.Prime), prime ≠ 2 ∧
      prime < base ^ (exponent + 1) * (base ^ (exponent + 1) + 1) ∧
      letI : Fact prime.Prime := ⟨primeIs⟩
      ¬ GCDMonoid.gcd (schroderPoly prime (base ^ (exponent + 1)))
          (X ^ (prime ^ (base ^ (exponent + 1))) - X) ∣ (X ^ (prime ^ (base ^ exponent)) - X)

def H2 : Prop :=
  ∀ degree : ℕ, 3 < degree → ¬ IsPrimePow degree → degree ≠ 12 →
    ∃ (prime : ℕ) (primeIs : prime.Prime), prime ≠ 2 ∧ prime < degree * (degree + 1) ∧
      letI : Fact prime.Prime := ⟨primeIs⟩
      ¬ GCDMonoid.gcd (schroderPoly prime degree) (X ^ (prime ^ degree) - X) ∣
          ∏ factor ∈ degree.primeFactors, (X ^ (prime ^ (degree / factor)) - X)

theorem uncoveredFactor {field : Type*} [Field field] {common excluded : field[X]}
    (nonzero : common ≠ 0) (free : Squarefree common) (uncovered : ¬ common ∣ excluded) :
    ∃ factor : field[X], Irreducible factor ∧ factor ∣ common ∧ ¬ factor ∣ excluded := by
  by_contra! cover
  apply uncovered
  clear uncovered
  induction common using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (nonzero rfl).elim
  | unit value unit => exact unit.dvd
  | mul rest factor restNe prime induction =>
    refine (IsRelPrime.of_squarefree_mul free).mul_dvd (cover factor prime (dvd_mul_right _ _)) ?_
    exact induction restNe free.of_mul_right fun other otherPrime divides =>
      cover other otherPrime (divides.trans (dvd_mul_left _ _))

theorem fieldDegree {prime : ℕ} [Fact prime.Prime] {factor : (ZMod prime)[X]} (irr : Irreducible factor)
    (index : ℕ) : factor.natDegree ∣ index ↔ factor ∣ X ^ (prime ^ index) - X := by
  have card : Nat.card (ZMod prime) = prime := by rw [Nat.card_eq_fintype_card, ZMod.card]
  simpa only [card] using irr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := index)

theorem fullDegree {degree : ℕ} (positive : 0 < degree) {size : ℕ} (divides : size ∣ degree)
    (avoids : ∀ factor ∈ degree.primeFactors, ¬ size ∣ degree / factor) : size = degree := by
  obtain ⟨quotient, decomposition⟩ := divides
  by_cases one : quotient = 1
  · simpa only [one, mul_one] using decomposition.symm
  obtain ⟨factor, primeIs, inQuotient⟩ := Nat.exists_prime_and_dvd one
  have inDegree : factor ∣ degree := decomposition ▸ dvd_mul_of_dvd_right inQuotient _
  apply False.elim (avoids factor (Nat.mem_primeFactors.mpr ⟨primeIs, inDegree, positive.ne'⟩) ?_)
  rw [decomposition, Nat.mul_div_assoc _ inQuotient]
  exact dvd_mul_right _ _

theorem exactDegreeCriterion {prime degree : ℕ} [Fact prime.Prime] {poly : (ZMod prime)[X]}
    (positive : 0 < degree) (size : poly.natDegree = degree) :
    (¬ GCDMonoid.gcd poly (X ^ (prime ^ degree) - X) ∣
      ∏ factor ∈ degree.primeFactors, (X ^ (prime ^ (degree / factor)) - X)) ↔
    poly ∣ X ^ (prime ^ degree) - X ∧
      ∀ factor : ℕ, factor.Prime → factor ∣ degree → IsCoprime poly (X ^ (prime ^ (degree / factor)) - X) := by
  let fieldPoly : (ZMod prime)[X] := X ^ (prime ^ degree) - X
  let common := GCDMonoid.gcd poly fieldPoly
  let subfield := fun factor : ℕ => (X ^ (prime ^ (degree / factor)) - X : (ZMod prime)[X])
  let excluded := ∏ factor ∈ degree.primeFactors, subfield factor
  have polyPos : 0 < poly.natDegree := size ▸ positive
  have polyNe := ne_zero_of_natDegree_gt polyPos
  have intoPoly : common ∣ poly := gcd_dvd_left _ _
  have intoField : common ∣ fieldPoly := gcd_dvd_right _ _
  constructor
  · intro escapes
    have free : Squarefree common := Squarefree.squarefree_of_dvd intoField
      (galois_poly_separable (K := ZMod prime) prime (prime ^ degree) (dvd_pow_self prime positive.ne')).squarefree
    obtain ⟨factor, irr, intoCommon, outside⟩ := uncoveredFactor (excluded := excluded)
      (ne_zero_of_dvd_ne_zero polyNe intoPoly) free escapes
    have factorInto := intoCommon.trans intoPoly
    have divides := (fieldDegree irr degree).mpr (intoCommon.trans intoField)
    have equal := fullDegree positive divides fun cut member dividesCut => outside
      (((fieldDegree irr (degree / cut)).mp dividesCut).trans (Finset.dvd_prod_of_mem subfield member))
    have irreducible : Irreducible poly := (associated_of_dvd_of_natDegree_le factorInto polyNe
      (by rw [size, equal])).irreducible_iff.mp irr
    refine ⟨(fieldDegree irreducible degree).mp (size ▸ dvd_rfl), ?_⟩
    intro cut cutPrime inDegree
    rcases irreducible.isCoprime_or_dvd (subfield cut) with coprime | bad
    · exact coprime
    · exact (outside ((factorInto.trans bad).trans (Finset.dvd_prod_of_mem subfield
        (Nat.mem_primeFactors.mpr ⟨cutPrime, inDegree, positive.ne'⟩)))).elim
  · rintro ⟨splits, coprime⟩ contained
    obtain ⟨factor, irr, intoPoly⟩ := exists_irreducible_of_natDegree_pos polyPos
    have intoCommon : factor ∣ common := dvd_gcd intoPoly (intoPoly.trans splits)
    obtain ⟨cut, member, intoCut⟩ := (irr.prime.dvd_finsetProd_iff subfield).mp (intoCommon.trans contained)
    exact irr.not_isUnit ((coprime cut (Nat.prime_of_mem_primeFactors member)
      (Nat.dvd_of_mem_primeFactors member)).isUnit_of_dvd' intoPoly intoCut)

theorem schroderDegree (prime degree : ℕ) [Fact prime.Prime] : (schroderPoly prime degree).natDegree = degree := by
  unfold schroderPoly
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_sum_le_of_forall_le _ _ fun index _ => (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
  · rw [finsetSum_coeff, Finset.sum_eq_single 0]
    · simp [schroder]
    · intro index member nonzero
      have bound := Finset.mem_range.mp member
      have different : degree ≠ degree - index := by omega
      simp [different]
    · simp

theorem singleSubfield {base : ℕ} (basePrime : base.Prime) (exponent prime : ℕ) :
    (∏ factor ∈ (base ^ (exponent + 1)).primeFactors,
      (X ^ (prime ^ (base ^ (exponent + 1) / factor)) - X : (ZMod prime)[X])) =
      X ^ (prime ^ (base ^ exponent)) - X := by
  rw [Nat.primeFactors_prime_pow (by omega) basePrime, Finset.prod_singleton]
  rw [pow_succ, Nat.mul_div_cancel _ basePrime.pos]

theorem quotientCertificate {prime degree : ℕ} [Fact prime.Prime] {poly : (ZMod prime)[X]}
    (positive : 0 < degree) (size : poly.natDegree = degree) (splits : poly ∣ X ^ (prime ^ degree) - X)
    (nonzero : (AdjoinRoot.mk poly) (∏ factor ∈ degree.primeFactors, (X ^ (prime ^ (degree / factor)) - X)) ≠ 0) :
    poly ∣ X ^ (prime ^ degree) - X ∧
      ∀ factor : ℕ, factor.Prime → factor ∣ degree → IsCoprime poly (X ^ (prime ^ (degree / factor)) - X) :=
  (exactDegreeCriterion positive size).mp fun includes =>
    nonzero (AdjoinRoot.mk_eq_zero.mpr ((dvd_gcd (dvd_refl poly) splits).trans includes))

theorem certifiedSchroder {prime degree : ℕ} [Fact prime.Prime] {listed : (ZMod prime)[X]}
    (positive : 0 < degree) (original : schroderPoly prime degree = listed)
    (splits : listed ∣ X ^ (prime ^ degree) - X)
    (nonzero : (AdjoinRoot.mk listed) (∏ factor ∈ degree.primeFactors, (X ^ (prime ^ (degree / factor)) - X)) ≠ 0) :
    schroderPoly prime degree ∣ (X ^ (prime ^ degree) - X : (ZMod prime)[X]) ∧
      ∀ factor : ℕ, factor.Prime → factor ∣ degree → IsCoprime (schroderPoly prime degree) (X ^ (prime ^ (degree / factor)) - X) := by
  rw [original]
  exact quotientCertificate positive ((congrArg natDegree original.symm).trans (schroderDegree prime degree)) splits nonzero

theorem finiteEquality {field : Type*} [Field field] {lhs rhs : field[X]} {limit : ℕ}
    (leftBound : lhs.natDegree ≤ limit) (rightBound : rhs.natDegree ≤ limit)
    (tested : ∀ index : Fin (limit + 1), lhs.coeff index = rhs.coeff index) : lhs = rhs := by
  ext index
  by_cases inside : index ≤ limit
  · exact tested ⟨index, by omega⟩
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt leftBound (by omega)),
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt rightBound (by omega))]

section Tables

variable {prime : ℕ} [Fact prime.Prime]
variable (row : List (ZMod prime) → (ZMod prime)[X])
variable (expand : ∀ values, row values = ∑ index ∈ Finset.range values.length,
    C (values[index]?.getD 0) * X ^ index)
include expand

theorem rowLookup (values : List (ZMod prime)) (index : ℕ) :
    (row values).coeff index = values[index]?.getD 0 := by
  rw [expand, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with inside
  · rfl
  · simp [List.getElem?_eq_none_iff.mpr (by omega : values.length ≤ index)]

theorem rowDegree (values : List (ZMod prime)) : (row values).natDegree ≤ values.length - 1 := by
  rw [expand]
  apply natDegree_sum_le_of_forall_le
  intro index member
  exact (natDegree_C_mul_X_pow_le _ _).trans (by have := Finset.mem_range.mp member; omega)

theorem rowProductCoeff (first second : List (ZMod prime)) (index : ℕ) :
    (row first * row second).coeff index = ∑ term ∈ Finset.range first.length,
      (first[term]?.getD 0) * (if term ≤ index then second[index-term]?.getD 0 else 0) := by
  conv_lhs => rw [expand first, Finset.sum_mul, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro term _
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', rowLookup row expand]

theorem rowFrobenius (modulus quotient source destination : List (ZMod prime))
    (tested : ∀ index : Fin (prime * source.length + modulus.length + quotient.length + destination.length + 1),
      (∑ term ∈ Finset.range source.length, if index.val = term * prime then source[term]?.getD 0 else 0) =
      (∑ term ∈ Finset.range modulus.length, (modulus[term]?.getD 0) *
        (if term ≤ index.val then quotient[index.val-term]?.getD 0 else 0)) + destination[index.val]?.getD 0) :
    ((AdjoinRoot.mk (row modulus)) (row source)) ^ prime = (AdjoinRoot.mk (row modulus)) (row destination) := by
  have powers : (row source) ^ prime = ∑ term ∈ Finset.range source.length,
      C (source[term]?.getD 0) * X ^ (term * prime) := by
    rw [expand, sum_pow_char]
    apply Finset.sum_congr rfl
    intro term _
    rw [mul_pow, ← map_pow, ZMod.pow_card, ← pow_mul]
  have lhsBound : ((row source) ^ prime).natDegree ≤ prime * source.length :=
    (natDegree_pow_le ..).trans (Nat.mul_le_mul_left _ ((rowDegree row expand source).trans (Nat.sub_le _ _)))
  have rhsBound : (row modulus * row quotient + row destination).natDegree ≤
      modulus.length + quotient.length + destination.length := by
    have mulBound := natDegree_mul_le (p := row modulus) (q := row quotient)
    have := rowDegree row expand modulus; have := rowDegree row expand quotient; have := rowDegree row expand destination
    exact natDegree_add_le_of_degree_le (by omega) (by omega)
  have equal : (row source) ^ prime = row modulus * row quotient + row destination := by
    apply finiteEquality (limit := prime * source.length + modulus.length + quotient.length + destination.length) (by omega) (by omega)
    intro index
    rw [powers, finsetSum_coeff, coeff_add, rowProductCoeff row expand, rowLookup row expand]
    simpa only [coeff_C_mul_X_pow] using tested index
  simpa only [map_pow, map_add, map_mul, AdjoinRoot.mk_self, zero_mul, zero_add] using
    congrArg (AdjoinRoot.mk (row modulus)) equal

theorem rowProduct (modulus quotient first second destination : List (ZMod prime))
    (tested : ∀ index : Fin (first.length + second.length + modulus.length + quotient.length + destination.length + 1),
      (∑ term ∈ Finset.range first.length, (first[term]?.getD 0) *
        (if term ≤ index.val then second[index.val-term]?.getD 0 else 0)) =
      (∑ term ∈ Finset.range modulus.length, (modulus[term]?.getD 0) *
        (if term ≤ index.val then quotient[index.val-term]?.getD 0 else 0)) + destination[index.val]?.getD 0) :
    (AdjoinRoot.mk (row modulus)) (row first) * (AdjoinRoot.mk (row modulus)) (row second) =
      (AdjoinRoot.mk (row modulus)) (row destination) := by
  have firstBound := rowDegree row expand first; have secondBound := rowDegree row expand second
  have modulusBound := rowDegree row expand modulus; have quotientBound := rowDegree row expand quotient
  have dstBound := rowDegree row expand destination
  have mulLeft := natDegree_mul_le (p := row first) (q := row second)
  have mulRight := natDegree_mul_le (p := row modulus) (q := row quotient)
  have equal : row first * row second = row modulus * row quotient + row destination := by
    apply finiteEquality (limit := first.length + second.length + modulus.length + quotient.length + destination.length)
      (by omega) (natDegree_add_le_of_degree_le (by omega) (by omega))
    intro index
    simpa only [coeff_add, rowProductCoeff row expand, rowLookup row expand] using tested index
  simpa only [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, zero_add] using congrArg (AdjoinRoot.mk (row modulus)) equal

theorem rowMinusX (before after : List (ZMod prime))
    (tested : ∀ index : Fin (before.length + after.length + 2),
      before[index.val]?.getD 0 - (if 1 = index.val then 1 else 0) = after[index.val]?.getD 0) :
    row before - X = row after := by
  have := rowDegree row expand before; have := rowDegree row expand after
  have lhsBound : (row before - X).natDegree ≤ max (row before).natDegree 1 := by
    simpa only [natDegree_X] using natDegree_sub_le (row before) (X : (ZMod prime)[X])
  apply finiteEquality (lhs := row before - X) (rhs := row after) (limit := before.length + after.length + 1)
    (lhsBound.trans (max_le (by omega) (by omega))) (by omega)
  intro index
  simpa only [coeff_sub, coeff_X, rowLookup row expand] using tested index

theorem rowNonzero {modulus : (ZMod prime)[X]} (values : List (ZMod prime)) (index : ℕ)
    (short : values.length - 1 < modulus.natDegree) (present : values[index]?.getD 0 ≠ 0) :
    (AdjoinRoot.mk modulus) (row values) ≠ 0 := by
  intro vanishes
  have nonzero : row values ≠ 0 := by
    intro zero
    exact present (by rw [← rowLookup row expand, zero, coeff_zero])
  exact (not_lt_of_ge (natDegree_le_of_dvd (AdjoinRoot.mk_eq_zero.mp vanishes) nonzero))
    ((rowDegree row expand values).trans_lt short)

theorem schroderRow (degree : ℕ) (values : List (ZMod prime)) (count : values.length = degree + 1)
    (tested : ∀ index : Fin (degree + 1), (schroder (degree - index.val) : ZMod prime) = values[index.val]?.getD 0) :
    schroderPoly prime degree = row values := by
  have small : (row values).natDegree ≤ degree := by simpa only [count, Nat.add_sub_cancel] using rowDegree row expand values
  apply finiteEquality (lhs := schroderPoly prime degree) (rhs := row values) (limit := degree) (schroderDegree prime degree).le small
  intro index
  rw [schroderPoly, finsetSum_coeff, Finset.sum_eq_single (degree - index.val), rowLookup row expand]
  · simpa only [coeff_C_mul_X_pow, show degree - (degree - index.val) = index.val by omega, if_true] using tested index
  · intro other member different
    have bound := Finset.mem_range.mp member
    simp only [coeff_C_mul_X_pow, if_neg (by omega : index.val ≠ degree - other)]
  · simp

end Tables

theorem orbitWitness {prime degree : ℕ} [Fact prime.Prime] (positive : 0 < degree)
    (odd : prime ≠ 2) (bound : prime < degree * (degree + 1)) {listed : (ZMod prime)[X]}
    (original : schroderPoly prime degree = listed) (orbit : ℕ → AdjoinRoot listed)
    (starts : orbit 0 = (AdjoinRoot.mk listed) X) (next : ∀ index, orbit (index + 1) = (orbit index) ^ prime)
    (returns : orbit degree = (AdjoinRoot.mk listed) X)
    (escapes : (∏ factor ∈ degree.primeFactors, (orbit (degree / factor) - (AdjoinRoot.mk listed) X)) ≠ 0) :
    ∃ witness : ℕ, witness.Prime ∧ witness ≠ 2 ∧ witness < degree * (degree + 1) ∧
      schroderPoly witness degree ∣ (X ^ (witness ^ degree) - X : (ZMod witness)[X]) ∧
      ∀ factor : ℕ, factor.Prime → factor ∣ degree → IsCoprime (schroderPoly witness degree) (X ^ (witness ^ (degree / factor)) - X) := by
  have powers (index : ℕ) : orbit index = ((AdjoinRoot.mk listed) X) ^ (prime ^ index) := by
    induction index with
    | zero => simpa only [pow_zero, pow_one] using starts
    | succ index before => rw [next, before, ← pow_mul, pow_succ]
  have splits : listed ∣ X ^ (prime ^ degree) - X := AdjoinRoot.mk_eq_zero.mp (by
    rw [map_sub, map_pow, sub_eq_zero, ← powers, returns])
  have avoids : (AdjoinRoot.mk listed) (∏ factor ∈ degree.primeFactors, (X ^ (prime ^ (degree / factor)) - X)) ≠ 0 := by
    simpa only [map_prod, map_sub, map_pow, powers] using escapes
  exact ⟨prime, Fact.out, odd, bound, certifiedSchroder positive original splits avoids⟩

set_option maxRecDepth 4096 in
theorem degree12 : (fun degree : ℕ => ∃ prime : ℕ, prime.Prime ∧ prime ≠ 2 ∧ prime < degree * (degree + 1) ∧
    schroderPoly prime degree ∣ (X ^ (prime ^ degree) - X : (ZMod prime)[X]) ∧
    ∀ factor : ℕ, factor.Prime → factor ∣ degree → IsCoprime (schroderPoly prime degree) (X ^ (prime ^ (degree / factor)) - X)) 12 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let row := fun values : List (ZMod 7) => ∑ index ∈ Finset.range values.length, C (values[index]?.getD 0) * X ^ index
  have expand : ∀ values, row values = ∑ index ∈ Finset.range values.length, C (values[index]?.getD 0) * X ^ index := fun _ => rfl
  let modulus : List (ZMod 7) := [6,4,3,4,6,4,0,2,6,1,6,2,1]
  have original : schroderPoly 7 12 = row modulus := schroderRow row expand 12 modulus rfl (by
    simp only [modulus, schroder, catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose_eq_descFactorial_div_factorial]; decide +kernel)
  let image := fun values => (AdjoinRoot.mk (row modulus)) (row values)
  let root := (AdjoinRoot.mk (row modulus)) X
  let orbit := fun index : ℕ => ((fun value : AdjoinRoot (row modulus) => value ^ 7)^[index]) root
  have next (index : ℕ) : orbit (index + 1) = (orbit index) ^ 7 := Function.iterate_succ_apply' _ _ _
  let row0 : List (ZMod 7) := [0,1]
  have start : image row0 = root := by simp [image, root, row, row0, Finset.sum_range_succ]
  have val0 : image row0 = orbit 0 := start
  have advance (step : ℕ) {before after : List (ZMod 7)} (old : image before = orbit step)
      (checked : (image before) ^ 7 = image after) : image after = orbit (step + 1) := by
    rw [next, ← old, checked]

  let row1 : List (ZMod 7) := [0,0,0,0,0,0,0,1]
  have val1 : image row1 = orbit 1 := advance 0 val0
    (rowFrobenius row expand modulus [] row0 row1 (by dsimp only [modulus, row0, row1]; decide +kernel))
  let row2 : List (ZMod 7) := [1,6,2,1,3,0,0,6,3,2,0,4]
  have val2 : image row2 = orbit 2 := advance 1 val1
    (rowFrobenius row expand modulus [1,3,3,5,1,4,6,6,1,3,2,0,1,5,6,0,2,1,0,2,3,5,6,0,6,3,4,3,1,3,0,5,1,6,1,5,5,1] row1 row2 (by dsimp only [modulus, row1, row2]; decide +kernel))
  let row3 : List (ZMod 7) := [1,2,4,2,6,1,1,4,0,3,2]
  have val3 : image row3 = orbit 3 := advance 2 val2
    (rowFrobenius row expand modulus [0,2,5,0,1,2,1,4,2,2,1,2,0,1,2,0,0,2,1,2,0,5,4,1,6,1,0,4,2,6,2,0,5,5,3,4,6,4,0,2,2,1,6,0,4,0,2,6,0,2,6,2,3,5,2,5,4,5,0,6,4,3,4,6,6,4] row2 row3 (by dsimp only [modulus, row2, row3]; decide +kernel))
  let row4 : List (ZMod 7) := [6,4,5,3,0,4,0,3,3,6,0,3]
  have val4 : image row4 = orbit 4 := advance 3 val3
    (rowFrobenius row expand modulus [5,3,4,6,1,3,5,5,4,5,2,1,1,4,4,3,0,1,2,0,0,4,6,2,3,1,5,5,4,5,6,6,4,4,2,5,3,1,6,2,2,1,6,0,0,6,2,5,2,3,0,3,3,2,5,2,3,3,2] row3 row4 (by dsimp only [modulus, row3, row4]; decide +kernel))
  let row5 : List (ZMod 7) := [2,0,5,0,3,5,5,0,6,2,0,2]
  have val5 : image row5 = orbit 5 := advance 4 val4
    (rowFrobenius row expand modulus [3,5,6,2,4,2,5,3,3,4,5,6,3,1,3,1,0,2,4,1,4,4,1,4,0,5,0,4,1,1,0,5,1,5,6,3,0,5,1,0,3,1,4,5,2,5,6,0,1,3,6,6,4,2,5,2,3,2,0,1,3,4,3,1,1,3] row4 row5 (by dsimp only [modulus, row4, row5]; decide +kernel))
  let row6 : List (ZMod 7) := [6,1,4,4,6,2,4,0,6,6,3,5]
  have val6 : image row6 = orbit 6 := advance 5 val5
    (rowFrobenius row expand modulus [4,3,0,1,4,6,0,6,0,0,3,2,4,6,3,4,5,4,4,1,1,5,4,0,6,0,0,6,6,4,1,6,6,1,1,0,4,6,4,5,4,1,2,1,3,5,2,2,1,6,1,2,5,6,1,6,2,6,0,3,2,5,2,3,3,2] row5 row6 (by dsimp only [modulus, row5, row6]; decide +kernel))
  let row7 : List (ZMod 7) := [6,5,3,6,6,5,0,3,2,5,1,3]
  have val7 : image row7 = orbit 7 := advance 6 val6
    (rowFrobenius row expand modulus [0,5,2,1,1,1,1,6,4,3,1,0,3,4,5,4,5,4,6,6,6,1,5,1,5,5,0,6,4,4,5,3,2,3,4,0,3,0,2,3,1,2,4,3,2,4,1,2,2,2,6,6,3,4,3,4,6,2,3,4,5,2,5,4,4,5] row6 row7 (by dsimp only [modulus, row6, row7]; decide +kernel))
  let row8 : List (ZMod 7) := [3,1,2,1,3,4,4,6,2,3,5,1]
  have val8 : image row8 = orbit 8 := advance 7 val7
    (rowFrobenius row expand modulus [4,3,5,4,0,0,6,0,3,1,0,4,5,1,1,4,6,3,5,1,5,5,1,3,2,6,1,2,3,3,1,0,5,0,5,3,5,0,5,3,2,0,3,3,1,6,1,5,3,6,4,5,2,3,4,3,1,0,1,1,3,4,3,1,1,3] row7 row8 (by dsimp only [modulus, row7, row8]; decide +kernel))
  let row9 : List (ZMod 7) := [1,5,6,2,5,2,3,6,4,0,1,4]
  have val9 : image row9 = orbit 9 := advance 8 val8
    (rowFrobenius row expand modulus [5,4,2,0,1,2,0,5,6,4,4,5,6,5,4,3,0,2,1,5,6,0,4,3,1,0,4,0,1,2,0,4,6,3,3,6,6,5,0,4,0,3,2,0,4,4,4,5,0,4,1,3,3,1,6,1,5,0,5,5,1,6,1,5,5,1] row8 row9 (by dsimp only [modulus, row8, row9]; decide +kernel))
  let row10 : List (ZMod 7) := [1,6,6,2,6,4,4,5,0,4,2,2]
  have val10 : image row10 = orbit 10 := advance 9 val9
    (rowFrobenius row expand modulus [0,6,2,0,1,3,6,3,4,3,6,0,4,3,0,3,5,4,4,4,1,6,3,2,2,5,1,6,2,0,4,6,1,6,5,1,4,6,1,4,2,6,0,5,5,3,3,5,1,0,6,0,1,6,1,6,2,3,1,6,4,3,4,6,6,4] row9 row10 (by dsimp only [modulus, row9, row10]; decide +kernel))
  let row11 : List (ZMod 7) := [6,4,5,0,4,1,0,1,2,4,0,4]
  have val11 : image row11 = orbit 11 := advance 10 val10
    (rowFrobenius row expand modulus [5,3,4,3,0,1,3,5,6,1,1,1,2,2,5,0,4,2,4,1,2,2,6,6,4,2,5,3,0,1,3,1,0,6,4,6,2,1,2,5,1,0,5,3,4,6,3,1,2,4,3,4,1,1,6,1,5,2,2,3,2,5,2,3,3,2] row10 row11 (by dsimp only [modulus, row10, row11]; decide +kernel))
  have val12 : image row0 = orbit 12 := advance 11 val11
    (rowFrobenius row expand modulus [1,5,2,6,0,4,2,6,2,2,3,0,6,3,2,6,1,3,4,5,0,5,2,6,0,0,1,3,4,6,6,6,4,3,1,2,4,6,0,0,4,6,3,1,3,3,4,4,2,5,2,4,3,5,2,5,4,5,0,6,4,3,4,6,6,4] row11 row0 (by dsimp only [modulus, row11, row0]; decide +kernel))
  have returns : orbit 12 = root := val12.symm.trans start
  have size : (row modulus).natDegree = 12 := (congrArg natDegree original.symm).trans (schroderDegree 7 12)
  let diff6 : List (ZMod 7) := [6,0,4,4,6,2,4,0,6,6,3,5]
  have polyDiff6 : row row6 - X = row diff6 := rowMinusX row expand _ _ (by dsimp only [row6, diff6]; decide +kernel)
  have fieldDiff6 : orbit 6 - root = image diff6 := by
    rw [← val6]; change _ = (AdjoinRoot.mk (row modulus)) (row diff6); rw [← polyDiff6, map_sub]
  let diff4 : List (ZMod 7) := [6,3,5,3,0,4,0,3,3,6,0,3]
  have polyDiff4 : row row4 - X = row diff4 := rowMinusX row expand _ _ (by dsimp only [row4, diff4]; decide +kernel)
  have fieldDiff4 : orbit 4 - root = image diff4 := by
    rw [← val4]; change _ = (AdjoinRoot.mk (row modulus)) (row diff4); rw [← polyDiff4, map_sub]
  let remainder : List (ZMod 7) := [2,6,3,0,4,0,0,1,2,0,4,1]
  have product : image diff6 * image diff4 = image remainder := rowProduct row expand modulus [1,6,4,5,5,5,3,1,0,0,1] diff6 diff4 remainder (by
    dsimp only [modulus, diff6, diff4, remainder]; decide +kernel)
  have nonzero : image remainder ≠ 0 := rowNonzero row expand remainder 0 (by rw [size]; decide) (by decide)
  have support : (12 : ℕ).primeFactors = {2,3} := by decide +kernel
  let cut := fun factor : ℕ => orbit (12 / factor) - root
  have equality : (∏ factor ∈ (12 : ℕ).primeFactors, cut factor) = cut 2 * cut 3 := by
    rw [support, Finset.prod_insert (by decide), Finset.prod_singleton]
  have firstCut : cut 2 = orbit 6 - root := congrArg (fun degree : ℕ => orbit degree - root) (by decide : 12 / 2 = 6)
  have nextCut : cut 3 = orbit 4 - root := congrArg (fun degree : ℕ => orbit degree - root) (by decide : 12 / 3 = 4)
  have escapes : (∏ factor ∈ (12 : ℕ).primeFactors, cut factor) ≠ 0 := by
    rw [equality, firstCut, nextCut, fieldDiff6, fieldDiff4, product]; exact nonzero
  exact orbitWitness (prime := 7) (degree := 12) (by decide) (by decide) (by decide) original orbit rfl next returns escapes

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
theorem degree16 : (fun degree : ℕ => ∃ prime : ℕ, prime.Prime ∧ prime ≠ 2 ∧ prime < degree * (degree + 1) ∧
    schroderPoly prime degree ∣ (X ^ (prime ^ degree) - X : (ZMod prime)[X]) ∧
    ∀ factor : ℕ, factor.Prime → factor ∣ degree → IsCoprime (schroderPoly prime degree) (X ^ (prime ^ (degree / factor)) - X)) 16 := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let row := fun values : List (ZMod 13) => ∑ index ∈ Finset.range values.length, C (values[index]?.getD 0) * X ^ index
  have expand : ∀ values, row values = ∑ index ∈ Finset.range values.length, C (values[index]?.getD 0) * X ^ index := fun _ => rfl
  let modulus : List (ZMod 13) := [1,5,6,4,0,2,6,9,12,4,12,4,12,9,6,2,1]
  have original : schroderPoly 13 16 = row modulus := schroderRow row expand 16 modulus rfl (by
    simp only [modulus, schroder, catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose_eq_descFactorial_div_factorial]; decide +kernel)
  let image := fun values => (AdjoinRoot.mk (row modulus)) (row values)
  let root := (AdjoinRoot.mk (row modulus)) X
  let orbit := fun index : ℕ => ((fun value : AdjoinRoot (row modulus) => value ^ 13)^[index]) root
  have next (index : ℕ) : orbit (index + 1) = (orbit index) ^ 13 := Function.iterate_succ_apply' _ _ _
  let row0 : List (ZMod 13) := [0,1]
  have start : image row0 = root := by simp [image, root, row, row0, Finset.sum_range_succ]
  have val0 : image row0 = orbit 0 := start
  have advance (step : ℕ) {before after : List (ZMod 13)} (old : image before = orbit step)
      (checked : (image before) ^ 13 = image after) : image after = orbit (step + 1) := by
    rw [next, ← old, checked]

  let row1 : List (ZMod 13) := [0,0,0,0,0,0,0,0,0,0,0,0,0,1]
  have val1 : image row1 = orbit 1 := advance 0 val0
    (rowFrobenius row expand modulus [] row0 row1 (by dsimp only [modulus, row0, row1]; decide +kernel))
  let row2 : List (ZMod 13) := [0,12,10,7,11,6,11,4,4,5,1,4,4,9,12,8]
  have val2 : image row2 = orbit 2 := advance 1 val1
    (rowFrobenius row expand modulus [0,1,11,10,12,12,10,6,10,12,1,10,3,9,8,12,5,10,4,7,5,10,0,12,3,2,10,10,5,10,7,3,3,11,10,12,3,3,7,2,1,8,5,7,11,10,10,7,2,1,12,5,0,8,5,8,3,6,1,5,1,11,10,3,11,2,10,3,11,3,3,7,11,10,3,0,6,7,5,3,1,3,4,3,5,6,1,1,0,1,1,4,12,11,10,2,4,9,5,6,1,0,4,10,6,6,6,2,10,4,5,8,10,7,2,9,7,6,6,2,2,6,4,9,12,11,9,7,1,8,5,1,2,0,2,1,9,8,7,9,0,11,7,4,1,9,1,9,1,4,7,11,11,1] row1 row2 (by dsimp only [modulus, row1, row2]; decide +kernel))
  let row3 : List (ZMod 13) := [9,9,10,2,6,5,8,12,5,9,10,10,4,0,6,3]
  have val3 : image row3 = orbit 3 := advance 2 val2
    (rowFrobenius row expand modulus [4,10,7,4,9,7,12,0,6,10,5,3,0,9,11,2,10,11,8,4,4,9,9,8,12,3,10,7,5,12,8,12,0,6,9,11,7,5,8,6,3,8,5,2,2,1,8,6,11,2,9,2,7,11,2,8,1,3,0,3,11,9,6,8,1,12,12,12,4,6,0,1,8,11,3,0,4,3,0,12,6,4,1,0,3,7,5,3,8,5,6,3,5,6,1,6,4,9,3,6,4,2,4,4,8,4,11,2,5,12,9,7,6,10,8,3,4,12,9,1,9,0,7,5,5,1,6,0,11,4,12,3,9,5,11,2,11,9,7,3,0,1,7,1,4,4,12,10,1,8,8,11,6,0,10,5,10,7,7,12,7,7,3,5,6,9,12,10,4,6,8,7,8,7,8,6,4,10,10,8] row2 row3 (by dsimp only [modulus, row2, row3]; decide +kernel))
  let row4 : List (ZMod 13) := [8,4,4,5,5,9,12,10,9,8,11,2,9,8,10,12]
  have val4 : image row4 = orbit 4 := advance 3 val3
    (rowFrobenius row expand modulus [1,4,9,0,3,3,6,9,4,2,6,3,4,7,8,11,10,9,3,5,7,9,5,10,5,10,4,11,4,3,7,7,2,3,4,10,5,9,8,4,1,2,12,4,10,1,1,5,6,11,4,7,4,5,4,10,0,12,12,11,5,7,11,9,12,6,2,0,4,9,6,6,4,2,11,2,5,11,5,6,12,6,11,3,10,5,12,0,8,0,3,11,8,4,10,0,11,1,0,4,10,9,11,10,10,8,5,9,2,4,1,12,3,11,12,11,9,4,8,11,0,8,11,3,9,8,9,9,6,9,5,6,1,9,11,1,7,7,10,2,0,7,4,9,11,5,6,4,5,3,6,10,3,8,4,1,0,9,8,6,8,9,12,1,9,2,6,7,8,12,3,1,3,1,3,12,8,7,7,3] row3 row4 (by dsimp only [modulus, row3, row4]; decide +kernel))
  let row5 : List (ZMod 13) := [5,0,12,0,8,11,3,12,10,7,9,1,9,10,1,3]
  have val5 : image row5 = orbit 5 := advance 4 val4
    (rowFrobenius row expand modulus [3,11,6,9,10,11,1,6,7,10,2,0,8,9,0,4,1,12,5,0,4,9,6,4,0,3,2,0,11,10,11,7,9,10,3,7,8,1,11,5,1,2,12,9,11,12,7,6,9,5,12,6,9,0,4,1,3,10,3,7,9,1,9,3,10,6,5,1,11,2,8,3,11,7,2,5,3,4,3,7,3,4,0,10,4,5,2,8,2,10,3,12,6,0,12,2,5,10,4,0,10,1,6,5,9,11,5,12,6,1,8,10,9,12,12,12,7,1,3,10,2,0,1,7,10,7,10,0,11,5,0,6,7,1,4,1,11,5,8,7,12,11,12,11,12,12,6,8,1,9,7,4,0,1,5,10,9,9,10,10,10,9,5,10,12,10,10,2,6,9,12,4,12,4,12,9,6,2,2,12] row4 row5 (by dsimp only [modulus, row4, row5]; decide +kernel))
  let row6 : List (ZMod 13) := [2,4,0,12,10,9,10,3,8,2,1,7,10,4,6,5]
  have val6 : image row6 = orbit 6 := advance 5 val5
    (rowFrobenius row expand modulus [3,7,12,4,0,4,0,10,7,0,3,7,8,2,0,4,0,4,10,12,3,12,3,8,8,12,7,0,7,4,8,4,5,6,3,7,0,0,11,11,6,2,11,9,1,9,11,8,8,7,12,6,5,0,1,6,2,8,7,3,8,10,2,9,9,9,8,2,6,1,4,11,4,12,2,1,11,5,2,2,8,3,4,1,5,9,7,4,1,0,8,2,8,10,7,2,4,6,8,7,3,6,6,9,5,2,6,1,4,8,5,9,2,3,1,0,6,10,8,8,1,12,1,12,1,4,10,8,0,11,6,4,4,4,7,9,7,10,2,11,9,8,8,11,3,7,3,6,10,11,10,7,3,5,1,5,6,4,2,1,2,4,5,5,6,12,1,7,8,12,3,1,3,1,3,12,8,7,7,3] row5 row6 (by dsimp only [modulus, row5, row6]; decide +kernel))
  let row7 : List (ZMod 13) := [0,1,8,8,12,5,12,7,6,3,0,4,7,10,3,6]
  have val7 : image row7 = orbit 7 := advance 6 val6
    (rowFrobenius row expand modulus [2,2,9,5,5,4,6,1,0,9,1,1,3,2,9,11,5,7,2,6,2,10,8,2,7,4,9,4,7,8,9,9,6,3,2,0,8,7,6,6,2,7,4,1,3,4,10,6,5,7,9,12,2,8,5,10,1,5,4,4,6,0,1,8,9,10,2,1,5,2,2,5,11,7,1,6,5,5,6,4,4,8,0,12,4,6,0,4,1,12,12,2,0,3,6,1,3,10,11,0,7,6,4,6,3,10,8,0,12,12,9,2,4,8,1,9,1,2,7,0,12,8,12,8,3,8,3,8,6,12,9,2,10,6,2,6,12,6,7,1,10,4,7,11,1,6,1,0,4,11,6,11,0,0,6,4,10,11,12,6,12,11,4,4,10,7,6,3,9,7,5,6,5,6,5,7,9,3,3,5] row6 row7 (by dsimp only [modulus, row6, row7]; decide +kernel))
  let row8 : List (ZMod 13) := [10,12,6,8,5,2,4,6,11,5,11,8,5,1,4,4]
  have val8 : image row8 = orbit 8 := advance 7 val7
    (rowFrobenius row expand modulus [3,12,7,3,7,2,7,1,2,12,10,8,2,10,5,5,6,1,2,0,12,8,11,3,12,9,3,4,0,10,10,3,9,12,1,8,8,1,0,9,3,2,11,10,5,5,0,7,0,6,7,10,3,12,8,1,6,4,8,2,0,2,12,6,0,3,9,4,4,2,7,1,3,3,10,12,12,12,4,4,2,0,12,11,3,9,7,5,9,0,8,2,11,0,5,2,10,9,12,10,6,6,3,5,8,4,4,4,11,11,11,0,8,9,4,3,8,10,5,11,12,9,9,4,11,9,3,2,8,2,2,6,8,12,5,1,6,5,6,2,1,11,6,0,10,4,9,2,11,4,10,2,9,0,0,4,3,9,0,3,0,9,1,4,10,9,3,1,3,11,6,2,6,2,6,11,3,1,1,6] row7 row8 (by dsimp only [modulus, row7, row8]; decide +kernel))
  let row9 : List (ZMod 13) := [0,6,5,2,12,11,5,2,3,1,2,12,9,8,9]
  have val9 : image row9 = orbit 9 := advance 8 val8
    (rowFrobenius row expand modulus [10,9,7,12,6,8,1,10,6,0,3,6,5,10,9,5,4,7,12,9,2,6,8,3,4,11,3,10,0,1,11,10,5,4,6,7,3,9,4,0,4,9,0,2,12,0,3,10,9,8,6,2,11,0,2,7,6,11,5,1,8,8,0,7,0,8,10,1,1,9,4,7,3,0,4,3,3,12,8,5,7,9,7,8,11,5,3,6,1,0,3,3,2,10,6,0,5,0,7,8,5,6,11,10,0,11,10,10,10,6,1,6,10,6,9,5,4,12,0,9,6,6,10,12,4,3,5,10,4,7,8,2,1,8,7,12,7,6,3,11,2,12,2,9,3,12,9,2,8,11,9,5,5,3,9,8,10,8,5,4,5,8,0,8,7,2,4,5,2,3,4,10,4,10,4,3,2,5,5,4] row8 row9 (by dsimp only [modulus, row8, row9]; decide +kernel))
  let row10 : List (ZMod 13) := [7,11,5,3,12,5,8,0,12,2,10,7,7,2,3,12]
  have val10 : image row10 = orbit 10 := advance 9 val9
    (rowFrobenius row expand modulus [6,11,8,10,2,11,9,5,3,2,9,8,11,11,6,0,6,11,6,3,7,11,1,6,2,9,7,4,4,9,12,4,8,2,9,0,0,0,11,9,3,9,7,5,4,3,5,10,12,0,0,6,2,7,0,4,9,7,10,3,11,7,0,6,0,7,8,1,3,5,1,12,1,10,8,12,2,2,0,11,5,10,4,4,10,3,9,6,2,11,8,9,5,6,7,6,3,6,8,5,9,12,0,2,11,3,12,9,12,1,6,2,1,3,3,2,3,0,6,1,7,4,11,12,12,9,10,8,6,8,0,6,11,1,8,1,7,1,7,5,7,6,11,12,4,12,8,12,4,9,11,8,0,8,8,11,10,9,3,9,3,9,10,11,8,8,9] row9 row10 (by dsimp only [modulus, row9, row10]; decide +kernel))
  let row11 : List (ZMod 13) := [9,2,6,5,0,10,1,8,8,9,12,3,1,7,3,9]
  have val11 : image row11 = orbit 11 := advance 10 val10
    (rowFrobenius row expand modulus [11,8,5,8,2,7,7,10,12,9,3,5,9,4,7,5,9,0,7,8,1,5,5,6,5,2,0,5,8,3,5,11,5,5,5,6,4,10,4,8,3,6,0,6,7,12,9,0,10,7,8,0,6,0,2,8,6,6,2,11,0,4,12,2,10,2,11,3,0,4,5,8,5,11,0,11,8,3,9,7,10,4,10,2,11,0,9,10,8,10,4,7,2,12,9,7,4,1,4,10,5,0,3,9,6,0,6,3,12,10,3,1,0,5,11,9,5,11,6,10,7,0,4,11,5,3,9,1,11,11,11,8,2,11,10,4,3,2,10,11,0,3,5,4,12,9,0,5,1,0,0,6,1,8,6,0,7,2,12,3,12,2,3,0,0,11,3,2,6,9,12,4,12,4,12,9,6,2,2,12] row10 row11 (by dsimp only [modulus, row10, row11]; decide +kernel))
  let row12 : List (ZMod 13) := [12,3,8,4,8,10,1,0,9,3,7,2,12,0,12,4]
  have val12 : image row12 = orbit 12 := advance 11 val11
    (rowFrobenius row expand modulus [10,12,2,4,3,1,6,7,6,7,10,0,0,8,9,4,10,12,11,11,10,10,10,11,8,6,5,6,6,6,7,12,4,7,5,6,3,8,11,4,8,5,7,3,11,11,8,5,0,8,7,10,8,7,12,11,8,5,10,11,6,11,6,6,0,0,11,8,8,1,6,3,7,11,11,4,0,6,4,8,9,5,11,9,11,5,1,11,6,12,5,12,7,3,0,4,10,5,4,10,5,6,8,4,12,9,5,7,11,8,9,11,1,8,7,1,0,9,3,4,9,2,2,11,0,6,5,6,3,5,7,2,5,12,1,4,9,2,1,8,1,5,6,6,12,9,12,6,7,6,12,2,3,5,3,2,5,12,6,3,6,12,2,2,5,10,3,8,11,10,9,3,9,3,9,10,11,8,8,9] row11 row12 (by dsimp only [modulus, row11, row12]; decide +kernel))
  let row13 : List (ZMod 13) := [12,4,7,6,2,3,9,4,7,10,9,6,8,6,0,11]
  have val13 : image row13 = orbit 13 := advance 12 val12
    (rowFrobenius row expand modulus [0,9,0,5,2,9,0,10,11,6,4,5,11,11,11,7,5,11,5,3,7,12,9,7,7,9,12,1,4,11,4,3,2,8,9,2,0,2,0,7,0,9,12,5,2,12,12,8,6,11,12,7,7,10,3,8,3,3,12,1,12,9,3,8,12,12,8,10,10,1,1,0,8,9,12,3,9,8,8,11,2,12,0,0,7,9,10,9,11,8,1,4,1,11,7,12,10,7,1,3,1,2,2,7,9,3,6,7,10,0,9,7,0,11,0,8,0,0,4,2,1,1,0,4,5,3,10,0,9,0,1,4,0,5,12,11,7,0,5,8,0,9,7,6,10,6,8,9,2,1,1,11,1,2,6,12,3,3,12,12,12,3,6,12,4,12,12,5,2,3,4,10,4,10,4,3,2,5,5,4] row12 row13 (by dsimp only [modulus, row12, row13]; decide +kernel))
  let row14 : List (ZMod 13) := [10,11,9,5,8,9,3,5,5,1,10,0,5,0,6,12]
  have val14 : image row14 = orbit 14 := advance 13 val13
    (rowFrobenius row expand modulus [2,5,6,5,2,1,3,10,3,3,2,12,3,11,1,11,2,9,8,0,2,12,9,0,0,9,0,11,9,4,5,0,6,3,10,7,1,9,3,6,1,10,3,12,0,5,2,5,11,3,3,6,12,11,0,7,2,7,1,7,1,11,2,9,7,3,6,5,0,1,1,5,10,6,2,12,4,6,9,10,0,2,10,11,4,0,7,9,10,10,1,7,12,7,11,9,2,8,0,10,2,3,7,5,10,2,0,5,11,0,0,9,1,5,12,9,3,1,0,8,11,11,4,2,12,7,8,9,8,6,11,2,7,4,12,6,11,10,6,11,4,9,2,12,7,11,2,3,11,6,5,5,9,5,11,10,3,11,9,0,9,11,8,10,12,8,0,4,12,5,11,8,11,8,11,5,12,4,4,11] row13 row14 (by dsimp only [modulus, row13, row14]; decide +kernel))
  let row15 : List (ZMod 13) := [5,11,1,11,5,9,4,5,7,0,11,12,1,12,3,2]
  have val15 : image row15 = orbit 15 := advance 14 val14
    (rowFrobenius row expand modulus [5,3,6,12,4,8,4,5,12,3,6,5,9,8,1,7,5,7,7,12,9,12,11,5,4,2,0,7,1,11,12,0,3,3,8,5,11,10,4,8,11,9,8,9,0,0,0,10,6,6,10,3,8,2,0,8,4,7,3,10,2,12,4,0,6,4,8,1,7,10,3,2,9,10,1,0,1,10,0,9,5,3,2,0,10,2,1,10,0,9,12,8,10,10,5,9,7,12,9,10,9,11,12,0,11,5,9,12,11,12,4,11,5,4,6,2,8,5,3,9,2,3,12,1,5,11,8,12,1,2,11,9,12,2,6,12,4,8,7,11,6,10,2,11,0,10,11,6,2,6,10,5,6,6,0,8,6,5,0,6,0,5,2,8,7,5,6,2,6,9,12,4,12,4,12,9,6,2,2,12] row14 row15 (by dsimp only [modulus, row14, row15]; decide +kernel))
  have val16 : image row0 = orbit 16 := advance 15 val15
    (rowFrobenius row expand modulus [5,0,9,0,11,3,6,1,2,6,0,5,2,6,6,3,0,6,1,11,3,8,9,6,1,0,6,11,7,2,1,6,11,8,7,3,4,4,3,6,5,3,7,7,12,6,5,11,9,9,6,9,7,10,4,7,11,10,0,12,11,2,0,7,4,7,7,0,4,9,1,7,9,8,8,7,5,10,2,5,4,5,2,4,6,7,4,5,11,3,3,5,2,11,8,3,9,11,2,2,1,8,10,5,9,0,11,8,3,2,11,9,5,2,3,8,0,8,10,5,10,8,3,3,10,1,12,11,6,1,3,4,12,11,6,7,6,12,5,4,0,10,5,10,1,1,3,9,10,2,2,6,8,0,9,11,9,5,5,3,5,5,4,11,8,12,3,9,1,8,2,5,2,5,2,8,1,9,9,2] row15 row0 (by dsimp only [modulus, row15, row0]; decide +kernel))
  have returns : orbit 16 = root := val16.symm.trans start
  have size : (row modulus).natDegree = 16 := (congrArg natDegree original.symm).trans (schroderDegree 13 16)
  let diff8 : List (ZMod 13) := [10,11,6,8,5,2,4,6,11,5,11,8,5,1,4,4]
  have polyDiff8 : row row8 - X = row diff8 := rowMinusX row expand _ _ (by dsimp only [row8, diff8]; decide +kernel)
  have fieldDiff8 : orbit 8 - root = image diff8 := by
    rw [← val8]; change _ = (AdjoinRoot.mk (row modulus)) (row diff8); rw [← polyDiff8, map_sub]
  have nonzero : image diff8 ≠ 0 := rowNonzero row expand diff8 0 (by rw [size]; decide) (by decide)
  have support : (16 : ℕ).primeFactors = {2} := by decide +kernel
  let cut := fun factor : ℕ => orbit (16 / factor) - root
  have equality : (∏ factor ∈ (16 : ℕ).primeFactors, cut factor) = cut 2 := by rw [support, Finset.prod_singleton]
  have firstCut : cut 2 = orbit 8 - root := congrArg (fun degree : ℕ => orbit degree - root) (by decide : 16 / 2 = 8)
  have escapes : (∏ factor ∈ (16 : ℕ).primeFactors, cut factor) ≠ 0 := by
    rw [equality, firstCut, fieldDiff8]; exact nonzero
  exact orbitWitness (prime := 13) (degree := 16) (by decide) (by decide) (by decide) original orbit rfl next returns escapes

theorem main : H1 → H2 → OMA.R_oeis_a006318_R1.H2 := by
  intro powers mixed degree large composite
  by_cases sixteen : degree = 16
  · subst degree; exact degree16
  by_cases twelve : degree = 12
  · subst degree; exact degree12
  by_cases power : IsPrimePow degree
  · obtain ⟨base, exponent, basePrime, positive, rfl⟩ := (isPrimePow_nat_iff _).mp power
    cases exponent with
    | zero => omega
    | succ exponent =>
      have nonzero : 0 < exponent := by
        by_contra! zero
        exact composite (by simpa only [Nat.eq_zero_of_le_zero zero, Nat.zero_add, pow_one] using basePrime)
      obtain ⟨prime, primeIs, odd, bound, certificate⟩ := powers base exponent basePrime nonzero large sixteen
      let : Fact prime.Prime := ⟨primeIs⟩
      refine ⟨prime, primeIs, odd, bound, (exactDegreeCriterion (by omega) (schroderDegree _ _)).mp ?_⟩
      simpa only [singleSubfield basePrime exponent prime] using certificate
  · obtain ⟨prime, primeIs, odd, bound, certificate⟩ := mixed degree large power twelve
    let : Fact prime.Prime := ⟨primeIs⟩
    exact ⟨prime, primeIs, odd, bound, (exactDegreeCriterion (by omega) (schroderDegree _ _)).mp certificate⟩

end OMA.R_oeis_a006318_R1_H2_R1
