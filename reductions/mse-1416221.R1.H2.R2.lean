import OMAReductions.R_mse_1416221_R1

namespace OMA.R_mse_1416221_R1_H2_R2

open OMA.S_mse_1416221

theorem seed_coprime {exponent : ℕ} (odd : Odd exponent) : Nat.Coprime 9 (mersenne exponent) := by
  obtain ⟨half, rfl⟩ := odd
  have residue : (2 : ℕ) ^ (2 * half + 1) ≡ 2 [MOD 3] := by
    rw [pow_succ, pow_mul]
    have base : (2 : ℕ) ^ 2 ≡ 1 [MOD 3] := by decide
    simpa using (base.pow half).mul_right 2
  have modThree : mersenne (2 * half + 1) % 3 = 1 := by
    change (2 ^ (2 * half + 1) - 1) % 3 = 1
    change 2 ^ (2 * half + 1) % 3 = 2 % 3 at residue
    generalize 2 ^ (2 * half + 1) = value at residue ⊢
    omega
  have cop : Nat.Coprime 3 (mersenne (2 * half + 1)) := Nat.prime_three.coprime_iff_not_dvd.mpr (fun h => by
    have := Nat.mod_eq_zero_of_dvd h; omega)
  exact cop.pow_left 2

private theorem trace_double {field : Type*} [Field field] (unit : field) (nonzero : unit ≠ 0) :
    (unit + unit⁻¹) ^ 2 - 2 = unit ^ 2 + (unit ^ 2)⁻¹ := by
  rw [← inv_pow]
  linear_combination 2 * (mul_inv_cancel₀ nonzero)

theorem reduce_sequence {exponent prime : ℕ} [Fact prime.Prime] (odd : Odd exponent) (factor : prime ∣ mersenne exponent)
    (index : ℕ) : (ZMod.castHom factor (ZMod prime)) (S exponent index) =
      (9 : ZMod prime) ^ (2 ^ index) + ((9 : ZMod prime) ^ (2 ^ index))⁻¹ := by
  let reduce := ZMod.castHom factor (ZMod prime)
  have fullUnit : IsUnit (9 : ZMod (mersenne exponent)) := by
    simpa using (ZMod.isUnit_iff_coprime 9 (mersenne exponent)).mpr (seed_coprime odd)
  have invFull : (9 : ZMod (mersenne exponent)) * (9 : ZMod (mersenne exponent))⁻¹ = 1 := ZMod.mul_inv_of_unit _ fullUnit
  have reduced := congrArg reduce invFull
  simp only [map_mul, map_ofNat, map_one] at reduced
  have nonzero : (9 : ZMod prime) ≠ 0 := fun zero => by rw [zero, zero_mul] at reduced; exact zero_ne_one reduced
  have inverse : reduce ((9 : ZMod (mersenne exponent))⁻¹) = (9 : ZMod prime)⁻¹ := by
    calc
      reduce ((9 : ZMod (mersenne exponent))⁻¹) = (9 : ZMod prime)⁻¹ * (9 * reduce ((9 : ZMod (mersenne exponent))⁻¹)) := by field_simp
      _ = (9 : ZMod prime)⁻¹ := by rw [reduced, mul_one]
  induction index with
  | zero => simpa only [S, map_add, map_ofNat, pow_zero, pow_one] using congrArg (fun value : ZMod prime => 9 + value) inverse
  | succ index induction =>
    rw [S, map_sub, map_pow, map_ofNat, induction, pow_succ 2, pow_mul]
    exact trace_double _ (pow_ne_zero _ nonzero)

theorem cofactor_test {exponent prime cofactor : ℕ} (hp : prime.Prime) (odd : Odd exponent) (positive : 0 < exponent)
    (decomposition : mersenne exponent = prime * cofactor) (returning : S exponent (exponent - 1) = S exponent 0) :
    (3 : ZMod prime) ^ cofactor = 3 ∨ (3 : ZMod prime) ^ (cofactor + 3) = 1 := by
  letI : Fact prime.Prime := ⟨hp⟩
  have factor : prime ∣ mersenne exponent := ⟨cofactor, decomposition⟩
  have same := congrArg (ZMod.castHom factor (ZMod prime)) returning
  rw [reduce_sequence odd factor (exponent - 1), reduce_sequence odd factor 0] at same
  simp only [pow_zero, pow_one] at same
  have total : 2 ^ exponent = prime * cofactor + 1 := by
    change 2 ^ exponent - 1 = prime * cofactor at decomposition
    have nonzero := Nat.pow_pos (by decide : 0 < 2) (n := exponent)
    omega
  have expand : (9 : ZMod prime) ^ (2 ^ (exponent - 1)) = (3 : ZMod prime) ^ cofactor * 3 := by
    rw [show (9 : ZMod prime) = 3 ^ 2 by norm_num, ← pow_mul,
      show 2 * 2 ^ (exponent - 1) = 2 ^ exponent by rw [← pow_succ', Nat.sub_add_cancel positive],
      total, pow_succ, pow_mul, ZMod.pow_card]
  rw [expand] at same
  have nonzero : (3 : ZMod prime) ≠ 0 := by
    intro zero
    have dvd : prime ∣ 3 := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using zero)
    have eqn := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp dvd
    have nine := seed_coprime odd
    have three : Nat.Coprime 3 (mersenne exponent) := nine.coprime_dvd_left (by decide : 3 ∣ 9)
    exact Nat.prime_three.coprime_iff_not_dvd.mp three (eqn ▸ factor)
  have unit := pow_ne_zero cofactor nonzero
  rw [show (9 : ZMod prime) = 3 ^ 2 by norm_num] at same
  field_simp at same
  have branch : ((3 : ZMod prime)^cofactor - 3) * ((3 : ZMod prime)^(cofactor+3) - 1) = 0 := by
    rw [pow_add]
    linear_combination same
  exact (mul_eq_zero.mp branch).imp sub_eq_zero.mp sub_eq_zero.mp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem finite_converse (exponent : ℕ) (prime : exponent.Prime) (start : 2 < exponent) (limit : exponent ≤ 127)
    (returned : S exponent (exponent - 1) = S exponent 0) : (mersenne exponent).Prime := by
  have menu : ∀ candidate : Fin 128, candidate.val.Prime → 2 < candidate.val →
      candidate.val = 3 ∨ candidate.val = 5 ∨ candidate.val = 7 ∨ candidate.val = 11 ∨ candidate.val = 13 ∨ candidate.val = 17 ∨ candidate.val = 19 ∨ candidate.val = 23 ∨ candidate.val = 29 ∨ candidate.val = 31 ∨ candidate.val = 37 ∨ candidate.val = 41 ∨ candidate.val = 43 ∨ candidate.val = 47 ∨ candidate.val = 53 ∨ candidate.val = 59 ∨ candidate.val = 61 ∨ candidate.val = 67 ∨ candidate.val = 71 ∨ candidate.val = 73 ∨ candidate.val = 79 ∨ candidate.val = 83 ∨ candidate.val = 89 ∨ candidate.val = 97 ∨ candidate.val = 101 ∨ candidate.val = 103 ∨ candidate.val = 107 ∨ candidate.val = 109 ∨ candidate.val = 113 ∨ candidate.val = 127 := by decide +kernel
  have cases := menu ⟨exponent, by omega⟩ prime start
  rcases cases with eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn <;> change exponent = _ at eqn <;> subst exponent
  · exact lucas_lehmer_sufficiency 3 (by decide) (by norm_num)
  · exact lucas_lehmer_sufficiency 5 (by decide) (by norm_num)
  · exact lucas_lehmer_sufficiency 7 (by decide) (by norm_num)
  · exact ((by decide +kernel : S 11 (11 - 1) ≠ S 11 0) returned).elim
  · exact lucas_lehmer_sufficiency 13 (by decide) (by norm_num)
  · exact lucas_lehmer_sufficiency 17 (by decide) (by norm_num)
  · exact lucas_lehmer_sufficiency 19 (by decide) (by norm_num)
  · exact ((by decide +kernel : S 23 (23 - 1) ≠ S 23 0) returned).elim
  · exact ((by decide +kernel : S 29 (29 - 1) ≠ S 29 0) returned).elim
  · exact lucas_lehmer_sufficiency 31 (by decide) (by norm_num)
  · exact ((by decide +kernel : S 37 (37 - 1) ≠ S 37 0) returned).elim
  · exact ((by decide +kernel : S 41 (41 - 1) ≠ S 41 0) returned).elim
  · exact ((by decide +kernel : S 43 (43 - 1) ≠ S 43 0) returned).elim
  · exact ((by decide +kernel : S 47 (47 - 1) ≠ S 47 0) returned).elim
  · exact ((by decide +kernel : S 53 (53 - 1) ≠ S 53 0) returned).elim
  · exact ((by decide +kernel : S 59 (59 - 1) ≠ S 59 0) returned).elim
  · exact lucas_lehmer_sufficiency 61 (by decide) (by norm_num)
  · exact ((by decide +kernel : S 67 (67 - 1) ≠ S 67 0) returned).elim
  · exact ((by decide +kernel : S 71 (71 - 1) ≠ S 71 0) returned).elim
  · exact ((by decide +kernel : S 73 (73 - 1) ≠ S 73 0) returned).elim
  · exact ((by decide +kernel : S 79 (79 - 1) ≠ S 79 0) returned).elim
  · exact ((by decide +kernel : S 83 (83 - 1) ≠ S 83 0) returned).elim
  · exact lucas_lehmer_sufficiency 89 (by decide) (by norm_num)
  · exact ((by decide +kernel : S 97 (97 - 1) ≠ S 97 0) returned).elim
  · exact ((by decide +kernel : S 101 (101 - 1) ≠ S 101 0) returned).elim
  · exact ((by decide +kernel : S 103 (103 - 1) ≠ S 103 0) returned).elim
  · exact lucas_lehmer_sufficiency 107 (by decide) (by norm_num)
  · exact ((by decide +kernel : S 109 (109 - 1) ≠ S 109 0) returned).elim
  · exact ((by decide +kernel : S 113 (113 - 1) ≠ S 113 0) returned).elim
  · exact lucas_lehmer_sufficiency 127 (by decide) (by norm_num)

theorem trace_invariant {exponent : ℕ} (odd : Odd exponent) (index : ℕ) :
    (9 : ZMod (mersenne exponent)) ^ (2 ^ index) * S exponent index = (9 ^ (2 ^ index)) ^ 2 + 1 := by
  induction index with
  | zero =>
    have unit : IsUnit (9 : ZMod (mersenne exponent)) := by simpa using (ZMod.isUnit_iff_coprime 9 _).mpr (seed_coprime odd)
    simp only [S, pow_zero, pow_one, mul_add, ZMod.mul_inv_of_unit _ unit, pow_two]
  | succ index induction =>
    rw [S, pow_succ 2, pow_mul]
    calc
      _ = ((9 : ZMod (mersenne exponent)) ^ 2 ^ index * S exponent index) ^ 2 - 2 * (9 ^ 2 ^ index) ^ 2 := by ring
      _ = _ := by rw [induction]; ring

theorem full_product_iff {exponent : ℕ} (positive : 0 < exponent) (odd : Odd exponent) :
    S exponent (exponent - 1) = S exponent 0 ↔
      let power := (3 : ZMod (mersenne exponent)) ^ (mersenne exponent + 1);
      (power - 9) * (9 * power - 1) = 0 := by
  let power := (9 : ZMod (mersenne exponent)) ^ (2 ^ (exponent - 1))
  have written : (3 : ZMod (mersenne exponent)) ^ (mersenne exponent + 1) = power := by
    dsimp only [power]
    rw [show (9 : ZMod (mersenne exponent)) = 3 ^ 2 by norm_num, ← pow_mul,
      show 2 * 2 ^ (exponent - 1) = 2 ^ exponent by rw [← pow_succ', Nat.sub_add_cancel positive]]
    have exponentEq : mersenne exponent + 1 = 2 ^ exponent := Nat.sub_add_cancel (Nat.pow_pos (by decide) (n := exponent))
    rw [exponentEq]
  change S exponent (exponent - 1) = S exponent 0 ↔ ((3 : ZMod (mersenne exponent)) ^ (mersenne exponent + 1) - 9) * (9 * 3 ^ (mersenne exponent + 1) - 1) = 0
  rw [written]
  have start := trace_invariant odd 0
  simp only [pow_zero, pow_one] at start
  have last := trace_invariant odd (exponent - 1)
  change power * S exponent (exponent - 1) = power ^ 2 + 1 at last
  have identity : (power - 9) * (9 * power - 1) = (9 * power) * (S exponent (exponent - 1) - S exponent 0) := by
    linear_combination -9 * last + power * start
  have nine : IsUnit (9 : ZMod (mersenne exponent)) := by simpa using (ZMod.isUnit_iff_coprime 9 _).mpr (seed_coprime odd)
  have unit : IsUnit (9 * power) := nine.mul (nine.pow _)
  rw [identity, ← mul_zero (9 * power), unit.mul_right_inj, sub_eq_zero]

theorem divisor_test {exponent modulus : ℕ} (positive : 0 < exponent) (odd : Odd exponent) (divides : modulus ∣ mersenne exponent)
    (passing : S exponent (exponent - 1) = S exponent 0) :
    let power := (3 : ZMod modulus) ^ (mersenne exponent + 1); (power - 9) * (9 * power - 1) = 0 := by
  have full := (full_product_iff positive odd).mp passing
  change ((3 : ZMod (mersenne exponent)) ^ (mersenne exponent + 1) - 9) * (9 * 3 ^ (mersenne exponent + 1) - 1) = 0 at full
  have localEq := congrArg (ZMod.castHom divides (ZMod modulus)) full
  simpa only [map_mul, map_sub, map_pow, map_zero, map_one, map_ofNat] using localEq

theorem least_factor_fails_to_detect : mersenne 11 = 23 * 89 ∧ (23 : ℕ).Prime ∧ (89 : ℕ).Prime ∧
    (3 : ZMod 23) ^ 89 = 3 ∧ (3 : ZMod 89) ^ 23 ≠ 3 ∧ (3 : ZMod 89) ^ (23 + 3) ≠ 1 := by decide +kernel

def H1 : Prop := ∀ exponent : ℕ, 127 < exponent → exponent.Prime → Squarefree (mersenne exponent) → ¬ (mersenne exponent).Prime →
  ∃ prime cofactor : ℕ, prime.Prime ∧ 1 < cofactor ∧ mersenne exponent = prime * cofactor ∧
    (3 : ZMod prime) ^ cofactor ≠ 3 ∧ (3 : ZMod prime) ^ (cofactor + 3) ≠ 1

def H2 : Prop := ∀ exponent : ℕ, 127 < exponent → exponent.Prime → ¬ Squarefree (mersenne exponent) →
  ∃ prime height : ℕ, prime.Prime ∧ 0 < height ∧ prime ^ height ∣ mersenne exponent ∧
    let power := (3 : ZMod (prime ^ height)) ^ (mersenne exponent + 1); (power - 9) * (9 * power - 1) ≠ 0

theorem main : H1 → H2 → OMA.R_mse_1416221_R1.H2 := by
  intro squarefree repeated exponent prime lower returning
  by_cases finite : exponent ≤ 127
  · exact finite_converse exponent prime lower finite returning
  have odd := prime.odd_of_ne_two (by omega)
  by_contra composite
  by_cases free : Squarefree (mersenne exponent)
  · obtain ⟨divisor, cofactor, hp, _, decomposition, first, second⟩ := squarefree exponent (by omega) prime free composite
    exact (cofactor_test hp odd (by omega) decomposition returning).elim first second
  · obtain ⟨divisor, height, _, _, divides, failed⟩ := repeated exponent (by omega) prime free
    exact failed (divisor_test (by omega) odd divides returning)

end OMA.R_mse_1416221_R1_H2_R2
