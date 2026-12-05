import OMAStatements.S_oeis_a349459

namespace OMA.R_oeis_a349459_R1

open OMA.S_oeis_a349459

def H1 : Prop := ∀ size prime : ℕ, 1 < size → prime.Prime → size < prime → prime < 2 * size →
  (∀ left right : ℕ, 1 ≤ left → left < right → right ≤ size →
    left ^ 2 + right ^ 2 ≠ prime ^ 2 + 1 ∧ (left + right = prime → ¬ prime ∣ left ^ 2 + right ^ 2 - 1)) →
  ∃ better < prime ^ 2, IsGoodPrime size better

def H2 : Prop := ∀ size prime exponent : ℕ, 1 < size → prime.Prime → 3 ≤ exponent →
  size < prime ^ ((exponent + 1) / 2) → 2 * size < prime ^ exponent →
  prime ^ exponent ≤ 4 * size * (size - 1) → IsAdmissible size (prime ^ exponent) →
  ∃ better < prime ^ exponent, IsGoodPrime size better

def H3 : Prop := ∀ size modulus : ℕ, 1 < size → ¬ modulus.Prime →
  (∀ prime exponent : ℕ, prime.Prime → 2 ≤ exponent → modulus ≠ prime ^ exponent) →
  2 * size < modulus → modulus ≤ 4 * size * (size - 1) → IsAdmissible size modulus →
  (∀ divisor rest : ℕ, 1 < divisor → divisor ∣ 12 → Nat.Coprime divisor rest → modulus ≠ divisor * rest) →
  (∀ gap total : ℕ, 0 < gap → gap + 2 ≤ total → gap % 2 = total % 2 → gap + total ≤ 2 * size → ¬ modulus ∣ gap * total) →
  ∃ better < modulus, IsGoodPrime size better

theorem difference {left right : ℕ} (pos : 1 ≤ left) (lt : left < right) :
    right ^ 2 * (right ^ 2 - 1) = left ^ 2 * (left ^ 2 - 1) +
      (right - left) * (left + right) * (left ^ 2 + right ^ 2 - 1) := by
  have leftSq : 1 ≤ left ^ 2 := Nat.one_le_pow _ _ pos
  have rightSq : 1 ≤ right ^ 2 := Nat.one_le_pow _ _ (by omega)
  have sumSq : 1 ≤ left ^ 2 + right ^ 2 := by omega
  zify [leftSq, rightSq, sumSq, lt.le]
  ring

theorem collision_iff {left right modulus : ℕ} (pos : 1 ≤ left) (lt : left < right) :
    left ^ 2 * (left ^ 2 - 1) ≡ right ^ 2 * (right ^ 2 - 1) [MOD modulus] ↔
      modulus ∣ (right - left) * (left + right) * (left ^ 2 + right ^ 2 - 1) := by
  have shape := difference pos lt
  have le : left ^ 2 * (left ^ 2 - 1) ≤ right ^ 2 * (right ^ 2 - 1) := by rw [shape]; omega
  rw [Nat.modEq_iff_dvd' le, shape, Nat.add_sub_cancel_left]

theorem avoids_zero {size modulus index : ℕ} (admissible : IsAdmissible size modulus)
    (low : 1 < index) (high : index ≤ size) : ¬ modulus ∣ index ^ 2 * (index ^ 2 - 1) := by
  intro divides
  exact admissible.2 1 index (by decide) low high (by simpa using (Nat.modEq_zero_iff_dvd.mpr divides).symm)

theorem linear_lower {size modulus : ℕ} (large : 1 < size) (admissible : IsAdmissible size modulus) :
    2 * size < modulus := by
  by_contra! upper
  by_cases short : modulus ≤ size
  · by_cases unit : modulus = 1
    · subst modulus; exact admissible.2 1 2 (by decide) (by decide) large (by decide)
    · have bigger : 1 < modulus := by have := admissible.1; omega
      exact avoids_zero admissible bigger short (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _)
  · by_cases top : modulus = 2 * size
    · subst modulus
      have even : 2 ∣ size * (size ^ 2 - 1) := by
        by_cases parity : 2 ∣ size
        · exact dvd_mul_of_dvd_left parity _
        · have odd : size % 2 = 1 := by have h := Nat.mod_lt size (by decide : 0 < 2); rw [Nat.dvd_iff_mod_eq_zero] at parity; omega
          have oddSq : size ^ 2 % 2 = 1 := by rw [Nat.pow_mod, odd]
          have positive : 1 ≤ size ^ 2 := Nat.one_le_pow _ _ (by omega)
          exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega : (size ^ 2 - 1) % 2 = 0)) _
      apply avoids_zero admissible large (le_refl size)
      rw [show size ^ 2 * (size ^ 2 - 1) = size * (size * (size ^ 2 - 1)) by ring, Nat.mul_comm 2 size]
      exact Nat.mul_dvd_mul_left _ even
    · have pos : 1 ≤ modulus - size := by omega
      have lt : modulus - size < size := by omega
      apply admissible.2 (modulus - size) size pos lt (le_refl size)
      apply (collision_iff pos lt).mpr
      apply dvd_mul_of_dvd_left
      apply dvd_mul_of_dvd_right
      rw [show modulus - size + size = modulus by omega]

theorem prime_iff {size prime : ℕ} (large : 1 < size) (hp : prime.Prime) :
    IsAdmissible size prime ↔ IsGoodPrime size prime := by
  constructor
  · intro admissible
    refine ⟨hp, linear_lower large admissible, ?_⟩
    intro left right pos lt high divides
    exact admissible.2 left right pos lt high ((collision_iff pos lt).mpr (dvd_mul_of_dvd_right divides _))
  · intro good
    refine ⟨hp.pos, ?_⟩
    intro left right pos lt high clash
    have product := (collision_iff pos lt).mp clash
    have bound := good.2.1
    rcases hp.dvd_mul.mp product with earlier | later
    · rcases hp.dvd_mul.mp earlier with diff | total
      · have := Nat.le_of_dvd (by omega : 0 < right - left) diff; omega
      · have := Nat.le_of_dvd (by omega : 0 < left + right) total; omega
    · exact good.2.2 left right pos lt high later

theorem quartic_multiple (index : ℕ) : 12 ∣ index ^ 2 * (index ^ 2 - 1) := by
  rcases Nat.eq_zero_or_pos index with rfl | pos
  · decide
  have sq : 1 ≤ index ^ 2 := Nat.one_le_pow _ _ pos
  have form : index ^ 2 * (index ^ 2 - 1) + index ^ 2 = index ^ 4 := by
    calc
      _ = index ^ 2 * ((index ^ 2 - 1) + 1) := by ring
      _ = _ := by rw [Nat.sub_add_cancel sq]; ring
  have table : ∀ residue : Fin 12, residue.val ^ 4 ≡ residue.val ^ 2 [MOD 12] := by decide
  have red := Nat.mod_modEq index 12
  have congr := ((red.pow 4).symm.trans (table ⟨index % 12, Nat.mod_lt _ (by decide)⟩)).trans (red.pow 2)
  have dvd := (Nat.modEq_iff_dvd' (by omega : index ^ 2 ≤ index ^ 4)).mp congr.symm
  rw [← form] at dvd
  simpa using dvd

theorem factor_rectangle {size modulus gap total : ℕ} (admissible : IsAdmissible size modulus)
    (pos : 0 < gap) (room : gap + 2 ≤ total) (parity : gap % 2 = total % 2) (inside : gap + total ≤ 2 * size) :
    ¬ modulus ∣ gap * total := by
  intro divides
  let left := (total - gap) / 2
  let right := (total + gap) / 2
  have hleft : 1 ≤ left := by dsimp [left]; omega
  have hlt : left < right := by dsimp [left, right]; omega
  apply admissible.2 left right hleft hlt (by dsimp [right]; omega)
  apply (collision_iff hleft hlt).mpr
  have difference : right - left = gap := by dsimp [left, right]; omega
  have sum : left + right = total := by dsimp [left, right]; omega
  rw [difference, sum]
  exact dvd_mul_of_dvd_left divides _

theorem no_redundant_factor {size modulus : ℕ} (least : IsLeast {candidate : ℕ | IsAdmissible size candidate} modulus)
    {divisor rest : ℕ} (large : 1 < divisor) (common : divisor ∣ 12) (cop : Nat.Coprime divisor rest) : modulus ≠ divisor * rest := by
  intro eq
  subst modulus
  have pos : 0 < rest := by
    have h := least.1.1
    by_contra! zero
    have : rest = 0 := by omega
    simp [this] at h
  have residue (index : ℕ) : index ^ 2 * (index ^ 2 - 1) ≡ 0 [MOD divisor] :=
    Nat.modEq_zero_iff_dvd.mpr (common.trans (quartic_multiple index))
  have smaller : IsAdmissible size rest := by
    refine ⟨pos, ?_⟩
    intro left right start increasing limit clash
    exact least.1.2 left right start increasing limit ((Nat.modEq_and_modEq_iff_modEq_mul cop).mp
      ⟨(residue left).trans (residue right).symm, clash⟩)
  have low := least.2 smaller
  have strict : rest < divisor * rest := by simpa using Nat.mul_lt_mul_of_pos_right large pos
  omega

theorem power_size {size prime exponent : ℕ} (hp : prime.Prime) (two : 2 ≤ exponent)
    (admissible : IsAdmissible size (prime ^ exponent)) : size < prime ^ ((exponent + 1) / 2) := by
  by_contra! cover
  have above := Nat.one_lt_pow (by omega : (exponent + 1) / 2 ≠ 0) hp.one_lt
  have square : prime ^ exponent ∣ (prime ^ ((exponent + 1) / 2)) ^ 2 := by
    rw [← pow_mul]; exact Nat.pow_dvd_pow prime (by omega)
  exact avoids_zero admissible above cover (dvd_mul_of_dvd_left square _)

private theorem first_multiple {modulus value : ℕ} (pos : 0 < value) (short : value < 2 * modulus)
    (divides : modulus ∣ value) : value = modulus := by
  obtain ⟨factor, rfl⟩ := divides
  have upper : factor < 2 := by
    by_contra! ge
    have := Nat.mul_le_mul_left modulus ge
    omega
  have nonzero : factor ≠ 0 := by intro zero; simp [zero] at pos
  have one : factor = 1 := by omega
  simp [one]

theorem square_iff {size prime : ℕ} (hp : prime.Prime) (small : size < prime) :
    IsAdmissible size (prime ^ 2) ↔ ∀ left right : ℕ, 1 ≤ left → left < right → right ≤ size →
      left ^ 2 + right ^ 2 ≠ prime ^ 2 + 1 ∧ (left + right = prime → ¬ prime ∣ left ^ 2 + right ^ 2 - 1) := by
  constructor
  · intro admissible left right start inc limit
    have miss := admissible.2 left right start inc limit
    constructor
    · intro equality
      apply miss; apply (collision_iff start inc).mpr; apply dvd_mul_of_dvd_right
      rw [equality, Nat.add_sub_cancel]
    · intro equality divides
      obtain ⟨cofactor, factored⟩ := divides
      apply miss; apply (collision_iff start inc).mpr
      rw [equality, factored]; exact ⟨(right - left) * cofactor, by ring⟩
  · intro criterion
    refine ⟨Nat.pow_pos hp.pos, ?_⟩
    intro left right start inc limit clash
    have prod := (collision_iff start inc).mp clash
    have conditions := criterion left right start inc limit
    have notGap : ¬ prime ∣ right - left := by
      intro divides; have := Nat.le_of_dvd (by omega : 0 < right - left) divides; omega
    rw [mul_assoc] at prod
    have rest := (((Nat.Prime.coprime_iff_not_dvd hp).mpr notGap).pow_left 2).dvd_of_dvd_mul_left prod
    by_cases onSum : prime ∣ left + right
    · have eq := first_multiple (by omega : 0 < left + right) (by omega : left + right < 2 * prime) onSum
      rw [eq, pow_two] at rest
      exact conditions.2 eq (Nat.dvd_of_mul_dvd_mul_left hp.pos rest)
    · have divides := (((Nat.Prime.coprime_iff_not_dvd hp).mpr onSum).pow_left 2).dvd_of_dvd_mul_left rest
      have lhs := Nat.pow_lt_pow_left (by omega : left < prime) (by decide : 2 ≠ 0)
      have rhs := Nat.pow_lt_pow_left (by omega : right < prime) (by decide : 2 ≠ 0)
      have posLeft := Nat.one_le_pow 2 left start
      have posRight := Nat.one_le_pow 2 right (by omega)
      have eq := first_multiple (by omega : 0 < left ^ 2 + right ^ 2 - 1)
        (by omega : left ^ 2 + right ^ 2 - 1 < 2 * prime ^ 2) divides
      exact conditions.1 (by omega)

theorem quadratic_upper {size modulus : ℕ} (large : 1 < size)
    (least : IsLeast {candidate : ℕ | IsAdmissible size candidate} modulus) : modulus ≤ 4 * size * (size - 1) := by
  have baseline : 2 * size ≤ 2 * size * (size - 1) := by
    calc
      _ = 2 * size * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  obtain ⟨prime, hp, above, bound⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * size * (size - 1)) (by omega)
  have good : IsGoodPrime size prime := by
    refine ⟨hp, baseline.trans_lt above, ?_⟩
    intro left right pos lt high divides
    have leftSq := Nat.pow_le_pow_left (by omega : left ≤ size - 1) 2
    have rightSq := Nat.pow_le_pow_left high 2
    have identity : (size - 1) ^ 2 + size ^ 2 = 2 * size * (size - 1) + 1 := by
      obtain ⟨prev, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : size ≠ 0)
      simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]; ring
    have pleft := Nat.one_le_pow 2 left pos
    have pright := Nat.one_le_pow 2 right (by omega)
    have atLeast := Nat.le_of_dvd (by omega : 0 < left ^ 2 + right ^ 2 - 1) divides
    omega
  exact (least.2 ((prime_iff large hp).mpr good)).trans (bound.trans_eq (by ring))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a349459.main := by
  classical
  intro squares powers mixed size modulus large least
  have admissible : IsAdmissible size modulus := least.1
  have low := linear_lower large admissible
  have upper := quadratic_upper large least
  have hp : modulus.Prime := by
    by_contra composite
    have better : ∃ candidate < modulus, IsGoodPrime size candidate := by
      by_cases pure : ∃ prime exponent : ℕ, prime.Prime ∧ 2 ≤ exponent ∧ modulus = prime ^ exponent
      · obtain ⟨prime, exponent, primeProof, two, rfl⟩ := pure
        by_cases square : exponent = 2
        · subst exponent
          have small : size < prime := by simpa using power_size primeProof (by decide : 2 ≤ 2) admissible
          have cap : prime < 2 * size := by
            by_contra! ge
            have bigger := Nat.pow_le_pow_left ge 2
            have strict := Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (by omega : 0 < size) (by decide : 0 < 1)) (by omega : 0 < 4 * size)
            nlinarith
          exact squares size prime large primeProof small cap ((square_iff primeProof small).mp admissible)
        · exact powers size prime exponent large primeProof (by omega) (power_size primeProof two admissible) low upper admissible
      · exact mixed size modulus large composite (fun prime exponent primeProof two eq => pure ⟨prime, exponent, primeProof, two, eq⟩)
          low upper admissible (fun _ _ greater common cop => no_redundant_factor least greater common cop)
          (fun _ _ pos room parity inside => factor_rectangle admissible pos room parity inside)
    obtain ⟨candidate, smaller, good⟩ := better
    have bound := least.2 ((prime_iff large good.1).mpr good)
    omega
  refine ⟨(prime_iff large hp).mp admissible, ?_⟩
  intro candidate good
  exact least.2 ((prime_iff large good.1).mpr good)

theorem improvement_necessary (target : type_of% @OMA.S_oeis_a349459.main) {size modulus : ℕ} (large : 1 < size)
    (admissible : IsAdmissible size modulus) (composite : ¬ modulus.Prime) : ∃ better < modulus, IsGoodPrime size better := by
  let candidates : Set ℕ := {candidate | IsAdmissible size candidate}
  have least := isLeast_csInf (s := candidates) ⟨modulus, admissible⟩
  have good := (target size (sInf candidates) large least).1
  have ne : sInf candidates ≠ modulus := by intro eq; exact composite (eq ▸ good.1)
  exact ⟨_, lt_of_le_of_ne (least.2 admissible) ne, good⟩

end OMA.R_oeis_a349459_R1
