import OMAReductions.R_OeisA2426_conjecture_R1
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Data.ZMod.Basic

/-! Prime-square descent for the central trinomial coefficient. The coefficient
identification adapts the argument of @marcusbuffett in upstream PR #1620. -/

namespace OMA.R_OeisA2426_conjecture_R1_H2_R2

open Polynomial Finset OeisA2426

def H1 : Prop := ∀ index : ℕ, 3 < index → ¬ index.Prime → Squarefree index →
  ∃ prime count : ℕ, prime.Prime ∧ index = prime * (count + 1) ∧
    ¬ 1 + (count + 1) * a count ≡ a (count + 1) + (count + 1) * a count * a prime [MOD prime ^ 2]

def H2 : Prop := ∀ index : ℕ, 3 < index → ¬ index.Prime → ¬ Squarefree index →
  (∀ power : ℕ, index ≠ 2 ^ power ∧ index ≠ 3 ^ power) →
  (∀ prime count : ℕ, prime.Prime → index = prime * (count + 1) →
    1 + (count + 1) * a count ≡ a (count + 1) + (count + 1) * a count * a prime [MOD prime ^ 2]) →
  ∃ prime power : ℕ, prime.Prime ∧ 2 ≤ power ∧ prime ^ power ∣ index ∧
    ¬ a index ≡ 1 [MOD (prime ^ power) ^ 2]

theorem central_coeff (index : ℕ) :
    ((1 + X + X ^ 2 : ℤ[X]) ^ index).coeff index = (a index : ℤ) := by
  have double (degree : ℕ) : (1 + X ^ 2 : ℤ[X]) ^ degree =
      expand ℤ 2 ((1 + X) ^ degree) := by simp
  rw [show (1 + X + X ^ 2 : ℤ[X]) = (1 + X ^ 2) + X by ring, add_pow, finsetSum_coeff]
  simp only [coeff_mul_natCast, coeff_mul_X_pow', Nat.sub_le, if_true]
  calc
    _ = ∑ degree ∈ (range (index + 1)).filter (fun degree => 2 ∣ degree),
            (degree.choose (degree / 2) : ℤ) * index.choose degree := by
      rw [sum_filter]
      apply sum_congr rfl
      intro degree mem
      rw [Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.mp mem)), double,
        coeff_expand (by decide), coeff_one_add_X_pow]
      split_ifs <;> simp
    _ = _ := by
      unfold a
      push_cast
      refine sum_bij' (fun degree _ => degree / 2) (fun half _ => 2 * half) ?_ ?_ ?_ ?_ ?_
      · intro degree mem
        have bound := mem_range.mp (mem_filter.mp mem).1
        apply mem_range.mpr; omega
      · intro half mem
        refine mem_filter.mpr ⟨mem_range.mpr ?_, dvd_mul_right _ _⟩
        have bound := mem_range.mp mem; omega
      · intro degree mem; exact Nat.mul_div_cancel' (mem_filter.mp mem).2
      · intro half _; omega
      · intro degree mem; rw [Nat.mul_div_cancel' (mem_filter.mp mem).2, mul_comm]

theorem second_order_expansion {Ring : Type*} [CommRing Ring] (base scale lift : Ring)
    (count : ℕ) : ∃ remainder : Ring,
    (base + scale * lift) ^ (count + 1) = base ^ (count + 1) +
      ((count + 1 : ℕ) : Ring) * base ^ count * (scale * lift) + scale ^ 2 * remainder := by
  induction count with
  | zero => exact ⟨0, by simp⟩
  | succ count ih =>
    obtain ⟨remainder, expansion⟩ := ih
    refine ⟨remainder * (base + scale * lift) +
      ((count + 1 : ℕ) : Ring) * base ^ count * lift ^ 2, ?_⟩
    rw [pow_succ (base + scale * lift) (count + 1), expansion]
    push_cast
    ring

theorem frobenius_difference (prime : ℕ) (primality : prime.Prime) :
    C (prime : ℤ) ∣ (1 + X + X ^ 2 : ℤ[X]) ^ prime - expand ℤ prime (1 + X + X ^ 2) := by
  let _ : Fact prime.Prime := ⟨primality⟩
  apply (C_dvd_iff_dvd_coeff _ _).mpr
  intro degree
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ prime).mp
  let hom := Int.castRingHom (ZMod prime)
  have vanishes : (((1 + X + X ^ 2 : ℤ[X]) ^ prime -
      expand ℤ prime (1 + X + X ^ 2)).map hom) = 0 := by
    simp [add_pow_char, ← pow_mul, Nat.mul_comm]
  have component := congrArg (fun poly : (ZMod prime)[X] => poly.coeff degree) vanishes
  simpa only [coeff_map, coeff_zero, hom, Int.coe_castRingHom] using component

theorem sparse_central (left delta : ℤ[X]) (prime count : ℕ) (positive : 0 < prime)
    (atZero : delta.coeff 0 = 0) (above : ∀ degree, 2 * prime ≤ degree → delta.coeff degree = 0) :
    ((expand ℤ prime left) * delta).coeff ((count + 1) * prime) = left.coeff count * delta.coeff prime := by
  rw [coeff_mul]
  calc
    _ = (expand ℤ prime left).coeff (count * prime) * delta.coeff prime := by
      apply sum_eq_single (count * prime, prime)
      · rintro ⟨first, second⟩ inside different
        have total : first + second = (count + 1) * prime := mem_antidiagonal.mp inside
        by_cases divides : prime ∣ first
        · have secondDiv : prime ∣ second := (Nat.dvd_add_iff_right divides).mpr
            (total ▸ Nat.dvd_mul_left _ _)
          obtain ⟨multiplier, rfl⟩ := secondDiv
          rcases multiplier with _ | _ | more
          · simp [atZero]
          · have firstEq : first = count * prime := by rw [Nat.add_mul, Nat.one_mul] at total; omega
            exact (different (by simp [firstEq])).elim
          · have high : 2 * prime ≤ prime * (more + 1 + 1) := by nlinarith
            simp [above _ high]
        · simp [coeff_expand positive, divides]
      · intro missing
        exact (missing (mem_antidiagonal.mpr (by simp [Nat.add_mul]))).elim
    _ = _ := by rw [coeff_expand_mul positive]

theorem outer_coefficients (prime : ℕ) (positive : 0 < prime) :
    let delta := (1 + X + X ^ 2 : ℤ[X]) ^ prime - expand ℤ prime (1 + X + X ^ 2)
    delta.coeff 0 = 0 ∧ ∀ degree, 2 * prime ≤ degree → delta.coeff degree = 0 := by
  let tri : ℤ[X] := 1 + X + X ^ 2
  have deg : tri.natDegree = 2 := by dsimp [tri]; compute_degree; norm_num
  have monic : tri.Monic := by
    rw [Polynomial.Monic, leadingCoeff, deg]
    norm_num [tri, coeff_X_pow, coeff_one, coeff_X]
  have degPow : (tri ^ prime).natDegree = 2 * prime := by rw [natDegree_pow, deg, Nat.mul_comm]
  have top : (tri ^ prime).coeff (2 * prime) = 1 := by
    rw [← degPow]; exact (monic.pow _).coeff_natDegree
  change (tri ^ prime - expand ℤ prime tri).coeff 0 = 0 ∧ _
  constructor
  · simp [coeff_zero_eq_eval_zero, tri, positive.ne']
  · intro degree lower
    change (tri ^ prime - expand ℤ prime tri).coeff degree = 0
    rw [coeff_sub]
    by_cases boundary : degree = 2 * prime
    · subst degree
      rw [top, coeff_expand_mul positive]
      norm_num [tri, coeff_X_pow, coeff_one, coeff_X]
    · have strict : 2 * prime < degree := by omega
      have left := coeff_eq_zero_of_natDegree_lt (p := tri ^ prime) (degPow ▸ strict)
      have degExpand : (expand ℤ prime tri).natDegree = 2 * prime := by rw [natDegree_expand, deg]
      rw [left, coeff_eq_zero_of_natDegree_lt (p := expand ℤ prime tri) (degExpand ▸ strict), sub_zero]

theorem prime_square_descent (prime count : ℕ) (primality : prime.Prime) :
    a (prime * (count + 1)) + (count + 1) * a count ≡
      a (count + 1) + (count + 1) * a count * a prime [MOD prime ^ 2] := by
  let tri : ℤ[X] := 1 + X + X ^ 2
  let base := expand ℤ prime tri
  let delta := tri ^ prime - base
  obtain ⟨lift, liftEq⟩ : C (prime : ℤ) ∣ delta := frobenius_difference prime primality
  have baseEq : tri ^ prime = base + C (prime : ℤ) * lift := by rw [← liftEq]; dsimp [delta]; ring
  obtain ⟨remainder, expansion⟩ := second_order_expansion base (C (prime : ℤ)) lift count
  have identity : tri ^ (prime * (count + 1)) = base ^ (count + 1) +
      C ((count + 1 : ℕ) : ℤ) * (base ^ count * delta) + C ((prime : ℤ) ^ 2) * remainder := by
    rw [pow_mul, baseEq, expansion, liftEq, map_pow]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one]
    ring
  have pure (degree : ℕ) : base ^ degree = expand ℤ prime (tri ^ degree) := (map_pow _ _ _).symm
  have middle : delta.coeff prime = (a prime : ℤ) - 1 := by
    change (tri ^ prime - expand ℤ prime tri).coeff prime = _
    rw [coeff_sub, central_coeff]
    have one := coeff_expand_mul primality.pos tri 1
    simp only [Nat.one_mul] at one
    rw [one]
    norm_num [tri, coeff_X_pow, coeff_X, coeff_one]
  obtain ⟨atZero, above⟩ := outer_coefficients prime primality.pos
  have cross : (base ^ count * delta).coeff ((count + 1) * prime) =
      (a count : ℤ) * ((a prime : ℤ) - 1) := by
    rw [pure, sparse_central _ _ _ _ primality.pos atZero above, middle, central_coeff]
  have principal : (base ^ (count + 1)).coeff ((count + 1) * prime) = (a (count + 1) : ℤ) := by
    rw [pure, coeff_expand_mul primality.pos, central_coeff]
  have original : (tri ^ (prime * (count + 1))).coeff ((count + 1) * prime) =
      (a (prime * (count + 1)) : ℤ) := by rw [Nat.mul_comm (count + 1) prime, central_coeff]
  have value := congrArg (fun poly : ℤ[X] => poly.coeff ((count + 1) * prime)) identity
  rw [original, coeff_add, coeff_add, principal, coeff_C_mul, coeff_C_mul, cross] at value
  apply Int.natCast_modEq_iff.mp
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-remainder.coeff ((count + 1) * prime), ?_⟩
  push_cast at value ⊢
  rw [value]
  ring

theorem prime_term_mod (prime : ℕ) (primality : prime.Prime) : a prime ≡ 1 [MOD prime] := by
  let tri : ℤ[X] := 1 + X + X ^ 2
  obtain ⟨lift, factor⟩ : C (prime : ℤ) ∣ tri ^ prime - expand ℤ prime tri :=
    frobenius_difference prime primality
  have unit : (expand ℤ prime tri).coeff prime = 1 := by
    have equality := coeff_expand_mul primality.pos tri 1
    simp only [Nat.one_mul] at equality
    rw [equality]; norm_num [tri, coeff_X_pow, coeff_X, coeff_one]
  have value := congrArg (fun poly : ℤ[X] => poly.coeff prime) factor
  change (tri ^ prime - expand ℤ prime tri).coeff prime = (C (prime : ℤ) * lift).coeff prime at value
  rw [coeff_sub, central_coeff, unit, coeff_C_mul] at value
  apply Int.natCast_modEq_iff.mp
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-lift.coeff prime, ?_⟩
  push_cast; linear_combination -value

theorem cofactor_mod_prime (prime factor : ℕ) (primality : prime.Prime) :
    a (prime * factor) ≡ a factor [MOD prime] := by
  cases factor with
  | zero => simp only [Nat.mul_zero]; rfl
  | succ count =>
    have descent := (prime_square_descent prime count primality).of_dvd
      (dvd_pow_self prime (by decide : (2 : ℕ) ≠ 0))
    have common : (count + 1) * a count ≡ (count + 1) * a count * a prime [MOD prime] := by
      simpa only [Nat.mul_one] using (prime_term_mod prime primality).symm.mul_left ((count + 1) * a count)
    exact common.add_right_cancel descent

theorem cofactor_prime_power (prime exponent factor : ℕ) (primality : prime.Prime) :
    a (prime ^ exponent * factor) ≡ a factor [MOD prime] := by
  induction exponent with
  | zero => simp only [pow_zero, Nat.one_mul]; rfl
  | succ exponent ih =>
    rw [pow_succ', Nat.mul_assoc]
    exact (cofactor_mod_prime prime _ primality).trans ih

theorem stable_step (prime count : ℕ) (primality : prime.Prime) (same : prime ∣ count + 1) :
    a (prime * (count + 1)) ≡ a (count + 1) [MOD prime ^ 2] := by
  let weight := (count + 1) * a count
  have divides : prime ∣ weight := same.trans (Nat.dvd_mul_right _ _)
  have square : prime ^ 2 ∣ weight * prime := by rw [pow_two]; exact Nat.mul_dvd_mul_right divides prime
  have common : weight ≡ weight * a prime [MOD prime ^ 2] := by
    simpa only [Nat.mul_one] using ((prime_term_mod prime primality).symm.mul_left' weight).of_dvd square
  exact common.add_right_cancel (prime_square_descent prime count primality)

theorem prime_power_residue (prime exponent : ℕ) (primality : prime.Prime) :
    a (prime ^ (exponent + 1)) ≡ a prime [MOD prime ^ 2] := by
  induction exponent with
  | zero => simp only [Nat.zero_add, pow_one]; rfl
  | succ exponent ih =>
    let prior := prime ^ (exponent + 1)
    have pos : 0 < prior := pow_pos primality.pos _
    have predecessor : prior - 1 + 1 = prior := by omega
    have divides : prime ∣ prior - 1 + 1 := by rw [predecessor]; exact dvd_pow_self _ (by omega)
    have step := stable_step prime (prior - 1) primality divides
    rw [predecessor] at step
    rw [pow_succ' prime (exponent + 1)]
    exact step.trans ih

theorem small_prime_powers (prime exponent : ℕ) (small : prime = 2 ∨ prime = 3) :
    ¬ a (prime ^ (exponent + 1)) ≡ 1 [MOD (prime ^ (exponent + 1)) ^ 2] := by
  have primality : prime.Prime := by rcases small with rfl | rfl <;> decide
  have fail : ¬ a prime ≡ 1 [MOD prime ^ 2] := by rcases small with rfl | rfl <;> decide
  intro candidate
  have divisor := pow_dvd_pow_of_dvd (dvd_pow_self prime (by omega : exponent + 1 ≠ 0)) 2
  exact fail ((prime_power_residue prime exponent primality).symm.trans (candidate.of_dvd divisor))

theorem screen (index prime count : ℕ) (primality : prime.Prime) (factors : index = prime * (count + 1))
    (candidate : a index ≡ 1 [MOD index ^ 2]) :
    1 + (count + 1) * a count ≡ a (count + 1) + (count + 1) * a count * a prime [MOD prime ^ 2] := by
  subst index
  have lower := candidate.of_dvd (pow_dvd_pow_of_dvd (Nat.dvd_mul_right prime (count + 1)) 2)
  exact (lower.symm.add_right _).trans (prime_square_descent prime count primality)

theorem main : H1 → H2 → OMA.R_OeisA2426_conjecture_R1.H2 := by
  intro squarefree repeated index large composite candidate
  have localTest := fun prime count hp factor => screen index prime count hp factor candidate
  by_cases distinct : Squarefree index
  · obtain ⟨prime, count, hp, factor, obstruction⟩ := squarefree index large composite distinct
    exact obstruction (localTest prime count hp factor)
  · have exclude (prime : ℕ) (small : prime = 2 ∨ prime = 3) : ∀ power : ℕ, index ≠ prime ^ power := by
      intro power equal
      cases power with
      | zero => simp only [pow_zero] at equal; omega
      | succ power => exact small_prime_powers prime power small (equal ▸ candidate)
    obtain ⟨prime, power, _, _, factor, obstruction⟩ := repeated index large composite distinct
      (fun power => ⟨exclude 2 (Or.inl rfl) power, exclude 3 (Or.inr rfl) power⟩) localTest
    exact obstruction (candidate.of_dvd (pow_dvd_pow_of_dvd factor 2))

end OMA.R_OeisA2426_conjecture_R1_H2_R2
