import OMAReductions.R_oeis_a263998_R1

namespace OMA.R_oeis_a263998_R1_H1_R1

open Finset OMA.S_oeis_a263998

def H1 : Prop := ∀ total : ℕ, 40 < total → Even total →
  (¬ ∀ factor ∈ (total-3).primeFactors, factor ≠ 2 → factor % 8 ≠ 1 → factor % 8 ≠ 3 →
    Even ((total-3).factorization factor)) →
  ∃ (prime remainder : ℕ) (sign : ℤ), prime.Prime ∧ (sign = 1 ∨ sign = -1) ∧
    (total : ℤ) = remainder + (prime : ℤ) * (prime + sign) / 2 ∧
    ∀ factor ∈ remainder.primeFactors, factor ≠ 2 → factor % 8 ≠ 1 → factor % 8 ≠ 3 →
      Even (remainder.factorization factor)

def H2 : Prop := ∀ (total prime remainder : ℕ) (sign : ℤ), 40 < total → Even total →
  (¬ ∀ factor ∈ (total-3).primeFactors, factor ≠ 2 → factor % 8 ≠ 1 → factor % 8 ≠ 3 →
    Even ((total-3).factorization factor)) →
  prime.Prime → (sign = 1 ∨ sign = -1) →
  (total : ℤ) = remainder + (prime : ℤ) * (prime + sign) / 2 →
  (∀ factor ∈ remainder.primeFactors, factor ≠ 2 → factor % 8 ≠ 1 → factor % 8 ≠ 3 →
      Even (remainder.factorization factor)) →
  (∀ (other rest : ℕ) (epsilon : ℤ), other.Prime → (epsilon = 1 ∨ epsilon = -1) →
    (total : ℤ) = rest + (other : ℤ) * (other + epsilon) / 2 →
    (∀ factor ∈ rest.primeFactors, factor ≠ 2 → factor % 8 ≠ 1 → factor % 8 ≠ 3 →
      Even (rest.factorization factor)) → (other, epsilon) = (prime, sign)) →
  ∃ left right tail : ℕ, left.Prime ∧ (left % 8 = 1 ∨ left % 8 = 3) ∧
    right.Prime ∧ (right % 8 = 1 ∨ right % 8 = 3) ∧ 0 < tail ∧
    remainder = left * right * tail

theorem split_norm {prime : ℕ} (hp : prime.Prime)
    (residue : prime % 8 = 1 ∨ prime % 8 = 3) :
    ∃ horiz vert : ℕ, prime = horiz ^ 2 + 2 * vert ^ 2 := by
  let : Fact prime.Prime := ⟨hp⟩
  have notTwo : prime ≠ 2 := by omega
  obtain ⟨root, hroot⟩ := (ZMod.exists_sq_eq_neg_two_iff notTwo).2 residue
  have rootSq : root ^ 2 = -2 := by simpa [pow_two] using hroot.symm
  let tag (point : Fin (prime.sqrt + 1) × Fin (prime.sqrt + 1)) : ZMod prime :=
    (point.1.val : ZMod prime) - root * point.2.val
  have cardLt : Fintype.card (ZMod prime) <
      Fintype.card (Fin (prime.sqrt + 1) × Fin (prime.sqrt + 1)) := by
    simpa [pow_two] using Nat.lt_succ_sqrt' prime
  obtain ⟨left, right, distinct, same⟩ := Fintype.exists_ne_map_eq_of_card_lt tag cardLt
  let horiz : ℤ := (left.1.val : ℤ) - right.1.val
  let vert : ℤ := (left.2.val : ℤ) - right.2.val
  have linear : (horiz : ZMod prime) = root * (vert : ZMod prime) := by
    dsimp [horiz, vert, tag] at same ⊢
    push_cast
    linear_combination same
  have divides : (prime : ℤ) ∣ horiz ^ 2 + 2 * vert ^ 2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
    push_cast
    rw [linear, mul_pow, rootSq]
    ring
  have horizBound : horiz.natAbs ≤ prime.sqrt :=
    Int.natAbs_coe_sub_coe_le_of_le (by have := left.1.isLt; omega) (by have := right.1.isLt; omega)
  have vertBound : vert.natAbs ≤ prime.sqrt :=
    Int.natAbs_coe_sub_coe_le_of_le (by have := left.2.isLt; omega) (by have := right.2.isLt; omega)
  have strict : prime.sqrt ^ 2 < prime := lt_of_le_of_ne (Nat.sqrt_le' _) fun equal =>
    Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) (equal.symm ▸ hp)
  have hsq := lt_of_le_of_lt (Nat.pow_le_pow_left horizBound 2) strict
  have vsq := lt_of_le_of_lt (Nat.pow_le_pow_left vertBound 2) strict
  have positive : 0 < horiz.natAbs ^ 2 + 2 * vert.natAbs ^ 2 := by
    by_contra! failure
    have hz : horiz.natAbs = 0 := by nlinarith
    have vz : vert.natAbs = 0 := by nlinarith
    have heq := Int.natAbs_eq_zero.mp hz
    have veq := Int.natAbs_eq_zero.mp vz
    dsimp [horiz, vert] at heq veq
    exact distinct (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  have dividesNat : prime ∣ horiz.natAbs ^ 2 + 2 * vert.natAbs ^ 2 := by
    exact_mod_cast (show (prime : ℤ) ∣ (horiz.natAbs : ℤ)^2 + 2 * (vert.natAbs : ℤ)^2 by
      simpa only [Int.natAbs_pow_two] using divides)
  obtain ⟨multiplier, equation⟩ := dividesNat
  have small : multiplier < 3 := by
    by_contra! large
    have := Nat.mul_le_mul_left prime large
    omega
  have cases : multiplier = 1 ∨ multiplier = 2 := by
    by_cases zero : multiplier = 0
    · rw [zero, Nat.mul_zero] at equation; omega
    · omega
  rcases cases with first | second
  · exact ⟨horiz.natAbs, vert.natAbs, by simpa [first] using equation.symm⟩
  · rw [second] at equation
    have evenSq : 2 ∣ horiz.natAbs ^ 2 := by omega
    obtain ⟨half, halfEq⟩ := Nat.prime_two.dvd_of_dvd_pow evenSq
    exact ⟨vert.natAbs, half, by rw [halfEq] at equation; nlinarith⟩

private theorem product_plus (realA imagA realB imagB : ℕ) :
    (realA^2 + 2*imagA^2) * (realB^2 + 2*imagB^2) =
    (realA*realB + 2*imagA*imagB)^2 +
      2 * ((realA*imagB : ℕ) - (imagA*realB : ℕ) : ℤ).natAbs^2 := by
  zify
  rw [sq_abs]
  ring

private theorem product_minus (realA imagA realB imagB : ℕ) :
    (realA^2 + 2*imagA^2) * (realB^2 + 2*imagB^2) =
    ((realA*realB : ℕ) - (2*imagA*imagB : ℕ) : ℤ).natAbs^2 +
      2 * (realA*imagB + imagA*realB)^2 := by
  zify
  rw [sq_abs]
  ring

private theorem norm_mul {left right : ℕ}
    (hl : ∃ horiz vert : ℕ, left = horiz^2 + 2*vert^2)
    (hr : ∃ horiz vert : ℕ, right = horiz^2 + 2*vert^2) :
    ∃ horiz vert : ℕ, left * right = horiz^2 + 2*vert^2 := by
  obtain ⟨realA, imagA, rfl⟩ := hl
  obtain ⟨realB, imagB, rfl⟩ := hr
  exact ⟨_, _, product_plus realA imagA realB imagB⟩

private theorem norm_pow {base : ℕ} (hb : ∃ horiz vert : ℕ, base = horiz^2 + 2*vert^2)
    (exponent : ℕ) : ∃ horiz vert : ℕ, base^exponent = horiz^2 + 2*vert^2 := by
  induction exponent with
  | zero => exact ⟨1, 0, by simp⟩
  | succ exponent ih => simpa only [pow_succ] using norm_mul ih hb

private theorem norm_product (parts : Finset ℕ) (weight : ℕ → ℕ)
    (each : ∀ factor ∈ parts, ∃ horiz vert : ℕ, weight factor = horiz^2 + 2*vert^2) :
    ∃ horiz vert : ℕ, (∏ factor ∈ parts, weight factor) = horiz^2 + 2*vert^2 := by
  induction parts using Finset.induction_on with
  | empty => exact ⟨1, 0, by simp⟩
  | @insert factor parts fresh ih =>
    rw [Finset.prod_insert fresh]
    exact norm_mul (each factor (mem_insert_self ..)) (ih (fun item mem => each item (mem_insert_of_mem mem)))

private theorem admissible_norm {mass : ℕ}
    (admissible : ∀ factor ∈ mass.primeFactors, factor ≠ 2 → factor % 8 ≠ 1 → factor % 8 ≠ 3 →
      Even (mass.factorization factor)) : ∃ horiz vert : ℕ, mass = horiz^2 + 2*vert^2 := by
  by_cases zero : mass = 0
  · exact ⟨0, 0, by simp [zero]⟩
  have each : ∀ factor ∈ mass.primeFactors, ∃ horiz vert : ℕ,
      factor ^ mass.factorization factor = horiz^2 + 2*vert^2 := by
    intro factor mem
    by_cases two : factor = 2
    · subst factor
      exact norm_pow ⟨0, 1, by decide⟩ _
    by_cases splits : factor % 8 = 1 ∨ factor % 8 = 3
    · exact norm_pow (split_norm (Nat.prime_of_mem_primeFactors mem) splits) _
    obtain ⟨half, doubled⟩ := admissible factor mem two (by tauto) (by tauto)
    exact ⟨factor^half, 0, by simp [doubled, pow_add, pow_two]⟩
  obtain ⟨horiz, vert, result⟩ := norm_product mass.primeFactors (fun factor => factor ^ mass.factorization factor) each
  exact ⟨horiz, vert, (Nat.prod_primeFactors_pow_factorization zero).trans result⟩

private theorem inert_common {factor horiz vert : ℕ} (hp : factor.Prime)
    (notTwo : factor ≠ 2) (notOne : factor % 8 ≠ 1) (notThree : factor % 8 ≠ 3)
    (divides : factor ∣ horiz^2 + 2*vert^2) : factor ∣ horiz ∧ factor ∣ vert := by
  let : Fact factor.Prime := ⟨hp⟩
  have equation : (horiz : ZMod factor)^2 + 2*(vert : ZMod factor)^2 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).2 divides
  by_cases zero : (vert : ZMod factor) = 0
  · rw [zero] at equation
    have horizZero : (horiz : ZMod factor) = 0 := by simpa using equation
    exact ⟨(ZMod.natCast_eq_zero_iff _ _).1 horizZero, (ZMod.natCast_eq_zero_iff _ _).1 zero⟩
  · have root : IsSquare (-2 : ZMod factor) := by
      refine ⟨(horiz : ZMod factor)/vert, ?_⟩
      rw [← pow_two, div_pow]
      apply (eq_div_iff (pow_ne_zero _ zero)).2
      linear_combination -equation
    exact ((ZMod.exists_sq_eq_neg_two_iff notTwo).1 root).elim
      (fun result => (notOne result).elim) (fun result => (notThree result).elim)

private theorem inert_even {factor : ℕ} (hp : factor.Prime) (notTwo : factor ≠ 2)
    (notOne : factor % 8 ≠ 1) (notThree : factor % 8 ≠ 3) (mass : ℕ)
    (rep : ∃ horiz vert : ℕ, mass = horiz^2 + 2*vert^2) : Even (mass.factorization factor) := by
  induction mass using Nat.strong_induction_on with
  | h mass earlier =>
    by_cases zero : mass = 0
    · simp [zero]
    by_cases divides : factor ∣ mass
    · obtain ⟨horiz, vert, original⟩ := rep
      obtain ⟨⟨realSmall, realEq⟩, ⟨imagSmall, imagEq⟩⟩ :=
        inert_common hp notTwo notOne notThree (original ▸ divides)
      let tail := realSmall^2 + 2*imagSmall^2
      have shape : mass = factor^2 * tail := by rw [original, realEq, imagEq]; dsimp [tail]; ring
      have tailPos : 0 < tail := Nat.pos_of_ne_zero fun empty => zero (by simpa [empty] using shape)
      have smaller : tail < mass := by
        rw [shape]
        exact lt_mul_of_one_lt_left tailPos (one_lt_pow₀ hp.one_lt (by decide))
      have par := earlier tail smaller ⟨realSmall, imagSmall, rfl⟩
      rw [shape, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) tailPos.ne', hp.factorization_pow]
      simpa using (show Even (2 + tail.factorization factor) from (by decide : Even (2 : ℕ)).add par)
    · simp [Nat.factorization_eq_zero_of_not_dvd divides]

theorem admissible_iff_norm (mass : ℕ) :
    (∀ factor ∈ mass.primeFactors, factor ≠ 2 → factor % 8 ≠ 1 → factor % 8 ≠ 3 →
      Even (mass.factorization factor)) ↔ ∃ horiz vert : ℕ, mass = horiz^2 + 2*vert^2 := by
  refine ⟨admissible_norm, ?_⟩
  intro rep factor mem notTwo notOne notThree
  exact inert_even (Nat.prime_of_mem_primeFactors mem) notTwo notOne notThree mass rep

private theorem split_positive {prime : ℕ} (hp : prime.Prime)
    (residue : prime % 8 = 1 ∨ prime % 8 = 3) :
    ∃ horiz vert : ℕ, 0 < horiz ∧ 0 < vert ∧ horiz^2 ≠ 2*vert^2 ∧ prime = horiz^2 + 2*vert^2 := by
  obtain ⟨horiz, vert, eq⟩ := split_norm hp residue
  have realPos : 0 < horiz := by
    by_contra! bad
    have : horiz = 0 := by omega
    simp [this] at eq
    omega
  have imagPos : 0 < vert := by
    by_contra! bad
    have : vert = 0 := by omega
    simp [this] at eq
    exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) (eq ▸ hp)
  exact ⟨horiz, vert, realPos, imagPos, by omega, eq⟩

private theorem mixed_norm {prime mass : ℕ} (hp : prime.Prime)
    (residue : prime % 8 = 1 ∨ prime % 8 = 3) (positive : 0 < mass)
    (rep : ∃ horiz vert : ℕ, mass = horiz^2 + 2*vert^2) :
    ∃ horiz vert : ℕ, 0 < horiz ∧ 0 < vert ∧ prime * mass = horiz^2 + 2*vert^2 := by
  obtain ⟨realA, imagA, realPos, imagPos, unequal, rfl⟩ := split_positive hp residue
  obtain ⟨realB, imagB, rfl⟩ := rep
  by_cases cross : realA*imagB = imagA*realB
  · have realBPos : 0 < realB := by
      by_contra! bad
      have zero : realB = 0 := by omega
      simp [zero, realPos.ne'] at cross
      simp [zero, cross] at positive
    have separated : realA*realB ≠ 2*imagA*imagB := by
      intro conflict
      apply unequal
      apply Nat.eq_of_mul_eq_mul_right realBPos
      nlinarith [congrArg (realA * ·) conflict, congrArg (2*imagA * ·) cross]
    refine ⟨_, _, ?_, by have := Nat.mul_pos imagPos realBPos; omega, product_minus ..⟩
    exact Nat.pos_of_ne_zero fun zero => separated (by have := Int.natAbs_eq_zero.mp zero; omega)
  · have either : 0 < realB ∨ 0 < imagB := by
      by_contra! bad
      simp [show realB = 0 by omega, show imagB = 0 by omega] at positive
    refine ⟨_, _, ?_, ?_, product_plus ..⟩
    · rcases either with realBPos | imagBPos
      · have := Nat.mul_pos realPos realBPos; omega
      · have := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) imagPos) imagBPos; omega
    · exact Nat.pos_of_ne_zero fun zero => cross (by have := Int.natAbs_eq_zero.mp zero; omega)

private theorem sum_ne_gap {left right : ℕ} (hl : 0 < left) (hr : 0 < right) :
    left + right ≠ ((left : ℤ) - right).natAbs := by
  by_cases ordered : (right : ℤ) ≤ left
  · have bound := Int.natAbs_of_nonneg (sub_nonneg.mpr ordered)
    omega
  · have bound := Int.ofNat_natAbs_of_nonpos (sub_nonpos.mpr (le_of_not_ge ordered))
    omega

private theorem rich_norm {mass left right tail : ℕ}
    (hl : left.Prime) (rl : left % 8 = 1 ∨ left % 8 = 3)
    (hr : right.Prime) (rr : right % 8 = 1 ∨ right % 8 = 3) (ht : 0 < tail)
    (value : mass = left*right*tail)
    (admissible : ∀ factor ∈ mass.primeFactors, factor ≠ 2 → factor % 8 ≠ 1 → factor % 8 ≠ 3 →
      Even (mass.factorization factor)) :
    ∃ realA imagA realB imagB : ℕ, realA ≠ realB ∧
      mass = realA^2 + 2*imagA^2 ∧ mass = realB^2 + 2*imagB^2 := by
  have cofactor : ∀ factor ∈ tail.primeFactors, factor ≠ 2 → factor % 8 ≠ 1 → factor % 8 ≠ 3 →
      Even (tail.factorization factor) := by
    intro factor mem notTwo notOne notThree
    have notLeft : left ≠ factor := by rintro rfl; tauto
    have notRight : right ≠ factor := by rintro rfl; tauto
    have nonzero := mul_ne_zero (mul_ne_zero hl.ne_zero hr.ne_zero) ht.ne'
    have dividesMass : tail ∣ left * right * tail := dvd_mul_left _ _
    have inMass := Nat.primeFactors_mono dividesMass nonzero mem
    rw [value] at admissible
    have par := admissible factor inMass notTwo notOne notThree
    simpa [Nat.factorization_mul (mul_ne_zero hl.ne_zero hr.ne_zero) ht.ne',
      Nat.factorization_mul hl.ne_zero hr.ne_zero, hl.factorization, hr.factorization,
      Finsupp.single_apply, notLeft, notRight] using par
  obtain ⟨realP, imagP, hp, ip, _, normP⟩ := split_positive hl rl
  obtain ⟨realQ, imagQ, hq, iq, normQ⟩ := mixed_norm hr rr ht (admissible_norm cofactor)
  have shape : mass = (realP^2 + 2*imagP^2)*(realQ^2 + 2*imagQ^2) := by
    rw [value, mul_assoc, normQ, normP]
  exact ⟨_, _, _, _, sum_ne_gap (Nat.mul_pos hp hq) (Nat.mul_pos (Nat.mul_pos (by decide) ip) iq),
    shape.trans (product_plus ..), shape.trans (product_minus ..)⟩

private theorem tuple_mem {total realCoord imagCoord prime : ℕ} {sign : ℤ}
    (hp : prime.Prime) (hs : sign = 1 ∨ sign = -1)
    (eq : (total : ℤ) = (realCoord : ℤ)^2 + 2*(imagCoord : ℤ)^2 +
      (prime : ℤ)*(prime + sign)/2) :
    (realCoord, imagCoord, prime, sign) ∈
      ((Finset.range (total.sqrt + 1) ×ˢ Finset.range (total.sqrt + 1) ×ˢ
        (Finset.range (total + 2)).filter Nat.Prime ×ˢ ({1, -1} : Finset ℤ)).filter
        fun ⟨horiz, vert, root, epsilon⟩ => (horiz : ℤ)^2 + 2*(vert : ℤ)^2 +
          (root : ℤ)*(root + epsilon)/2 = (total : ℤ)) := by
  have primeBound : (2 : ℤ) ≤ prime := by exact_mod_cast hp.two_le
  have triBound : 2*((prime : ℤ)-1) ≤ (prime : ℤ)*(prime + sign) := by
    rcases hs with rfl | rfl <;> nlinarith [sq_nonneg ((prime : ℤ)-2)]
  have offsetBound : (prime : ℤ)-1 ≤ (prime : ℤ)*(prime + sign)/2 := by omega
  have realSq : realCoord^2 ≤ total := by
    exact_mod_cast (show (realCoord : ℤ)^2 ≤ total by nlinarith [sq_nonneg (imagCoord : ℤ)])
  have imagSq : imagCoord^2 ≤ total := by
    exact_mod_cast (show (imagCoord : ℤ)^2 ≤ total by nlinarith [sq_nonneg (realCoord : ℤ), sq_nonneg (imagCoord : ℤ)])
  have primeLt : prime < total + 2 := by
    have : (prime : ℤ)-1 ≤ total := by nlinarith [sq_nonneg (realCoord : ℤ), sq_nonneg (imagCoord : ℤ)]
    omega
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt'.mpr realSq)),
    mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt'.mpr imagSq)),
    mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr primeLt, hp⟩, by simpa using hs⟩⟩⟩, eq.symm⟩

private theorem two_count {total realA imagA primeA realB imagB primeB : ℕ} {signA signB : ℤ}
    (hpA : primeA.Prime) (hsA : signA = 1 ∨ signA = -1)
    (eqA : (total : ℤ) = (realA : ℤ)^2 + 2*(imagA : ℤ)^2 + (primeA : ℤ)*(primeA + signA)/2)
    (hpB : primeB.Prime) (hsB : signB = 1 ∨ signB = -1)
    (eqB : (total : ℤ) = (realB : ℤ)^2 + 2*(imagB : ℤ)^2 + (primeB : ℤ)*(primeB + signB)/2)
    (different : (realA, imagA, primeA, signA) ≠ (realB, imagB, primeB, signB)) :
    2 ≤ a total := by
  unfold a
  exact Finset.one_lt_card.mpr ⟨_, tuple_mem hpA hsA eqA, _, tuple_mem hpB hsB eqB, different⟩

private theorem attach_offset {total prime rest horiz vert : ℕ} {sign : ℤ}
    (offset : (total : ℤ) = rest + (prime : ℤ)*(prime + sign)/2)
    (rep : rest = horiz^2 + 2*vert^2) :
    (total : ℤ) = (horiz : ℤ)^2 + 2*(vert : ℤ)^2 + (prime : ℤ)*(prime + sign)/2 := by
  rw [offset, rep]
  push_cast
  rfl

theorem main : H1 → H2 → OMA.R_oeis_a263998_R1.H1 := by
  intro existence uniqueness total large evenTotal
  let good (mass : ℕ) : Prop := ∀ factor ∈ mass.primeFactors, factor ≠ 2 → factor % 8 ≠ 1 →
    factor % 8 ≠ 3 → Even (mass.factorization factor)
  by_cases automatic : good (total-3)
  · obtain ⟨horiz, vert, rep⟩ := (admissible_iff_norm _).1 automatic
    have offsetTwo : (total : ℤ) = ((total-3 : ℕ) : ℤ) + (2 : ℤ)*(2+1)/2 := by omega
    have offsetThree : (total : ℤ) = ((total-3 : ℕ) : ℤ) + (3 : ℤ)*(3+(-1))/2 := by omega
    exact two_count (primeA := 2) (primeB := 3) (signA := 1) (signB := -1)
      (by decide) (Or.inl rfl) (attach_offset offsetTwo rep)
      (by decide) (Or.inr rfl) (attach_offset offsetThree rep) (by simp)
  obtain ⟨prime, remainder, sign, hp, hs, offset, admissible⟩ := existence total large evenTotal automatic
  let viable (candidate rest : ℕ) (epsilon : ℤ) : Prop := candidate.Prime ∧ (epsilon = 1 ∨ epsilon = -1) ∧
    (total : ℤ) = rest + (candidate : ℤ)*(candidate + epsilon)/2 ∧ good rest
  by_cases only : ∀ (candidate rest : ℕ) (epsilon : ℤ), viable candidate rest epsilon →
      (candidate, epsilon) = (prime, sign)
  · obtain ⟨left, right, tail, hl, rl, hr, rr, ht, value⟩ :=
      uniqueness total prime remainder sign large evenTotal automatic hp hs offset admissible
        (fun other rest epsilon hprime hsign equality localTest => only other rest epsilon ⟨hprime, hsign, equality, localTest⟩)
    obtain ⟨realA, imagA, realB, imagB, diff, normA, normB⟩ := rich_norm hl rl hr rr ht value admissible
    exact two_count hp hs (attach_offset offset normA) hp hs (attach_offset offset normB)
      (fun equality => diff (congrArg Prod.fst equality))
  · push Not at only
    obtain ⟨other, rest, epsilon, ⟨hq, he, offsetOther, goodOther⟩, different⟩ := only
    obtain ⟨realA, imagA, normA⟩ := admissible_norm goodOther
    obtain ⟨realB, imagB, normB⟩ := admissible_norm admissible
    exact two_count hq he (attach_offset offsetOther normA) hp hs (attach_offset offset normB)
      (fun equality => different (congrArg (fun point : ℕ × ℕ × ℕ × ℤ => point.2.2) equality))

end OMA.R_oeis_a263998_R1_H1_R1
