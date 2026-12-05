import OMAStatements.S_oeis_a003679

/-!
# Reduce A003679 to the sharp cutoff outside one residue class

The kernel-checked bit mask represents all sums of three pentagonal numbers up
to 33,066. It verifies that 210 are missing and that 33,066 itself is missing.

For `n ≡ 820 (mod 6561)` the five affine lifts of Glenn Bruda, *On the ternary
pentagonal numbers conjecture*, Theorem 3.2, transform a generalized ternary
representation of `(n − 820) / 6561` into one with positive indices. The
quadratic identities and sign cases are checked below. The exact external
representation theorem is the classical generalized pentagonal theorem
discussed by Guy, *Amer. Math. Monthly* 101 (1994), p. 171.

The remaining sharp upper-bound case is the complement of that residue class.
Bruda's Theorem 1.2 proves eventual coverage, with an ineffective threshold.
Source: https://hexagonmath.org/pdf/2610.00017v1
-/

namespace OMA.R_oeis_a003679_R2

open OMA.S_oeis_a003679

private def shift (x : ℤ) : ℤ := 6 * x - 1

private def shiftedAbs (x : ℤ) : ℤ := |shift x|

private theorem shiftedAbs_cases (x : ℤ) :
    shiftedAbs x = if 0 < x then 6 * x - 1 else 1 - 6 * x := by
  by_cases hx : 0 < x
  · simp [shiftedAbs, shift, hx, abs_of_pos (show 0 < 6 * x - 1 from by omega)]
  · simp [shiftedAbs, shift, hx, abs_of_nonpos (show 6 * x - 1 ≤ 0 from by omega)]

/- The five affine maps in Bruda, Theorem 3.2 (hexagon:2610.00017v1). -/
private def lift (x y z : ℤ) : ℤ × ℤ × ℤ :=
  if 0 < x then
    if 0 < y then (76*x - 16*y - 23*z - 6, 28*x + 41*y + 64*z - 22, x + 68*y - 44*z - 4)
    else (76*x + 16*y + 23*z - 19, 28*x - 41*y - 64*z + 13, x - 68*y + 44*z + 4)
  else if 0 < y then
    (-44*x + 40*y - 55*z + 10, -20*x + 55*y + 56*z - 15, -65*x - 44*y + 20*z + 15)
  else if 0 < z then
    (-17*x - 56*y + 56*z + 3, -56*x + 49*y + 32*z - 4, -56*x - 32*y - 49*z + 23)
  else
    (-44*x - 40*y + 55*z + 5, -20*x - 55*y - 56*z + 22, -65*x + 44*y - 20*z + 7)

private theorem lift_positive (x y z : ℤ) (hxy : shiftedAbs y ≤ shiftedAbs x)
    (hyz : shiftedAbs z ≤ shiftedAbs y) :
    0 < (lift x y z).1 ∧ 0 < (lift x y z).2.1 ∧ 0 < (lift x y z).2.2 := by
  rw [shiftedAbs_cases x, shiftedAbs_cases y] at hxy
  rw [shiftedAbs_cases y, shiftedAbs_cases z] at hyz
  by_cases hx : 0 < x <;> by_cases hy : 0 < y <;> by_cases hz : 0 < z <;>
    simp [lift, hx, hy, hz] at hxy hyz ⊢ <;> omega

private theorem lift_identity (x y z : ℤ) :
    shift (lift x y z).1 ^ 2 + shift (lift x y z).2.1 ^ 2 + shift (lift x y z).2.2 ^ 2 =
      6561 * (shift x ^ 2 + shift y ^ 2 + shift z ^ 2) := by
  by_cases hx : 0 < x <;> by_cases hy : 0 < y <;> by_cases hz : 0 < z <;>
    simp only [lift, shift, hx, hy, hz, if_pos, if_neg, not_false_eq_true] <;> ring

private theorem sort_three (x y z : ℤ) :
    ∃ a b c : ℤ, shiftedAbs c ≤ shiftedAbs b ∧ shiftedAbs b ≤ shiftedAbs a ∧
      shift a ^ 2 + shift b ^ 2 + shift c ^ 2 = shift x ^ 2 + shift y ^ 2 + shift z ^ 2 := by
  by_cases hxy : shiftedAbs y ≤ shiftedAbs x
  · by_cases hyz : shiftedAbs z ≤ shiftedAbs y
    · exact ⟨x, y, z, hyz, hxy, rfl⟩
    by_cases hxz : shiftedAbs z ≤ shiftedAbs x
    · exact ⟨x, z, y, by omega, hxz, by ring⟩
    · exact ⟨z, x, y, hxy, by omega, by ring⟩
  · by_cases hxz : shiftedAbs z ≤ shiftedAbs x
    · exact ⟨y, x, z, hxz, by omega, by ring⟩
    by_cases hyz : shiftedAbs z ≤ shiftedAbs y
    · exact ⟨y, z, x, by omega, hyz, by ring⟩
    · exact ⟨z, y, x, by omega, by omega, by ring⟩

private theorem pent_square (a : ℕ) :
    24 * (pent a : ℤ) + 1 = shift (a : ℤ) ^ 2 := by
  by_cases h : a = 0
  · subst a
    decide
  have hle : 1 ≤ 3 * a := by omega
  have he : 2 ∣ a * (3 * a - 1) := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.mul_mod]
    by_cases hm : a % 2 = 0
    · simp [hm]
    · have hm' : (3 * a - 1) % 2 = 0 := by omega
      simp [hm']
  have hcancel := Nat.div_mul_cancel he
  have hc : (pent a * 2 : ℕ) = a * (3 * a - 1) := hcancel
  have hz := congrArg (fun t : ℕ => (t : ℤ)) hc
  push_cast [Nat.cast_sub hle] at hz
  unfold shift
  linear_combination 12 * hz

/-- The classical generalized ternary pentagonal representation in shifted-square form. -/
private def Generalized : Prop :=
  ∀ m : ℕ, ∃ x y z : ℤ,
    (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24 * (m : ℤ) + 3

private theorem lift_residue (generalized : Generalized) {n : ℕ} (hn : n % 6561 = 820) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ n = pent a + pent b + pent c := by
  let m := n / 6561
  have hnm : n = 6561 * m + 820 := by dsimp [m]; omega
  obtain ⟨x, y, z, hsum⟩ := generalized m
  change shift x ^ 2 + shift y ^ 2 + shift z ^ 2 = 24 * (m : ℤ) + 3 at hsum
  obtain ⟨a, b, c, hbc, hab, hsort⟩ := sort_three x y z
  obtain ⟨ha, hb, hc⟩ := lift_positive a b c hab hbc
  have hq := lift_identity a b c
  rw [hsort, hsum] at hq
  let A := (lift a b c).1.toNat
  let B := (lift a b c).2.1.toNat
  let C := (lift a b c).2.2.toNat
  have hA : (A : ℤ) = (lift a b c).1 := Int.toNat_of_nonneg ha.le
  have hB : (B : ℤ) = (lift a b c).2.1 := Int.toNat_of_nonneg hb.le
  have hC : (C : ℤ) = (lift a b c).2.2 := Int.toNat_of_nonneg hc.le
  have hA' := pent_square A
  have hB' := pent_square B
  have hC' := pent_square C
  rw [hA] at hA'
  rw [hB] at hB'
  rw [hC] at hC'
  have hnm' := congrArg (fun t : ℕ => (t : ℤ)) hnm
  push_cast at hnm'
  have hout : (n : ℤ) = (pent A : ℤ) + (pent B : ℤ) + (pent C : ℤ) := by
    linarith only [hA', hB', hC', hq, hnm']
  exact ⟨A, B, C, by omega, by omega, by omega, by exact_mod_cast hout⟩

private theorem pent_mono : Monotone pent := by
  intro x y h
  unfold pent
  exact Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right (Nat.mul_le_mul_left 3 h) 1))

private def addShifted (offsets : List ℕ) (mask : ℕ) : ℕ :=
  offsets.foldr (fun p acc => (mask <<< p) ||| acc) 0

private theorem testBit_addShifted (offsets : List ℕ) (mask n : ℕ) :
    (addShifted offsets mask).testBit n = true ↔
      ∃ p ∈ offsets, p ≤ n ∧ mask.testBit (n - p) = true := by
  induction offsets with
  | nil => simp [addShifted]
  | cons p ps ih =>
    change ((mask <<< p) ||| addShifted ps mask).testBit n = true ↔ _
    rw [Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true_iff, decide_eq_true_eq, ih]
    simp only [List.mem_cons]
    constructor
    · rintro (hp | ⟨q, hq, hle, hbit⟩)
      · exact ⟨p, Or.inl rfl, hp⟩
      · exact ⟨q, Or.inr hq, hle, hbit⟩
    · rintro ⟨q, rfl | hq, hle, hbit⟩
      · exact Or.inl ⟨hle, hbit⟩
      · exact Or.inr ⟨q, hq, hle, hbit⟩

private def pentagonals : List ℕ := (List.range 149).map pent

private def mask3 : ℕ := addShifted pentagonals (addShifted pentagonals (addShifted pentagonals 1))

private theorem testBit_mask3 {n : ℕ} (hn : n ≤ 33066) :
    mask3.testBit n = true ↔ ∃ a b c : ℕ, n = pent a + pent b + pent c := by
  simp only [mask3, testBit_addShifted, pentagonals, List.mem_map, List.mem_range,
    Nat.testBit_one_eq_true_iff_self_eq_zero]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, h₁, _, ⟨b, hb, rfl⟩, h₂, _, ⟨c, hc, rfl⟩, h₃, h₄⟩
    exact ⟨a, b, c, by omega⟩
  · rintro ⟨a, b, c, habc⟩
    have boundary : pent 149 = 33227 := by decide
    have indexBound {t : ℕ} (ht : pent t ≤ n) : t < 149 := by
      by_contra! hb
      have := pent_mono hb
      omega
    exact ⟨pent a, ⟨a, indexBound (by omega), rfl⟩, by omega,
      pent b, ⟨b, indexBound (by omega), rfl⟩, by omega,
      pent c, ⟨c, indexBound (by omega), rfl⟩, by omega, by omega⟩

private def exceptions : List ℕ := [
  4, 8, 9, 16, 19, 20, 21, 26, 30, 31, 33, 38, 42, 43, 50, 54, 55, 60, 65, 67,
  77, 81, 84, 88, 89, 90, 96, 99, 100, 101, 111, 112, 113, 120, 125, 131, 135,
  138, 142, 154, 159, 160, 166, 170, 171, 183, 195, 204, 205, 207, 217, 224,
  225, 226, 229, 230, 236, 240, 241, 243, 255, 265, 275, 277, 286, 306, 308,
  345, 346, 348, 359, 371, 375, 383, 395, 396, 402, 417, 418, 429, 436, 440,
  441, 450, 453, 486, 491, 520, 523, 525, 536, 551, 558, 561, 573, 597, 615,
  619, 631, 643, 648, 655, 680, 681, 690, 696, 701, 761, 810, 840, 843, 846,
  890, 894, 905, 906, 951, 975, 985, 987, 1056, 1059, 1095, 1110, 1125, 1165,
  1200, 1222, 1251, 1265, 1321, 1381, 1395, 1413, 1416, 1425, 1441, 1463,
  1536, 1551, 1563, 1600, 1621, 1676, 1686, 1698, 1737, 1749, 1771, 1776,
  1836, 1840, 1866, 1911, 1935, 1975, 2025, 2033, 2073, 2126, 2130, 2221,
  2310, 2361, 2398, 2448, 2487, 2505, 2580, 2706, 2736, 2841, 2861, 2910,
  2985, 2991, 3010, 3171, 3201, 3210, 3480, 3618, 3801, 3831, 3861, 3948,
  4061, 4191, 4300, 4380, 4601, 4776, 4876, 5118, 5341, 5346, 5715, 5829,
  6075, 6096, 6225, 6430, 6600, 8055, 8691, 10911, 15216, 18750, 20250, 33066]

private def exceptionMask : ℕ := addShifted exceptions 1

private theorem testBit_exceptionMask (n : ℕ) :
    exceptionMask.testBit n = true ↔ n ∈ exceptions := by
  simp only [exceptionMask, testBit_addShifted, Nat.testBit_one_eq_true_iff_self_eq_zero]
  constructor
  · rintro ⟨p, hp, hle, heq⟩
    exact (show p = n by omega) ▸ hp
  · intro hn
    exact ⟨n, hn, le_rfl, Nat.sub_self n⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem mask_certificate :
    mask3 % 2 ^ 33067 = ((2 ^ 33067 - 1) ^^^ exceptionMask) := by
  decide +kernel

private theorem exceptional_iff {n : ℕ} (hn : n ≤ 33066) : n ∈ NotSum3 ↔ n ∈ exceptions := by
  have hb := congrArg (fun mask => mask.testBit n) mask_certificate
  have hlt : n < 33067 := by omega
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
    hlt, decide_true, Bool.true_and] at hb
  change (¬ ∃ a b c : ℕ, n = pent a + pent b + pent c) ↔ n ∈ exceptions
  rw [← testBit_mask3 hn, ← testBit_exceptionMask n, hb]
  cases exceptionMask.testBit n <;> decide

set_option maxRecDepth 12000 in
private theorem exceptions_bounded : ∀ n ∈ exceptions, n ≤ 33066 := by decide +kernel

private theorem exceptions_as_set :
    {n : ℕ | n ≤ 33066 ∧ n ∈ NotSum3} = (exceptions.toFinset : Set ℕ) := by
  ext n
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset]
  exact ⟨fun ⟨hle, hn⟩ => (exceptional_iff hle).mp hn,
    fun hn => ⟨exceptions_bounded n hn, (exceptional_iff (exceptions_bounded n hn)).mpr hn⟩⟩

set_option maxRecDepth 12000 in
private theorem bounded_count : {n : ℕ | n ≤ 33066 ∧ n ∈ NotSum3}.ncard = 210 := by
  rw [exceptions_as_set, Set.ncard_coe_finset]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem last_witness : 33066 ∈ NotSum3 :=
  (exceptional_iff (by decide : 33066 ≤ 33066)).mpr (by decide +kernel)

/-- The generalized ternary pentagonal theorem in shifted-square form. -/
def H1 : Prop :=
  ∀ m : ℕ, ∃ x y z : ℤ,
    (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24 * (m : ℤ) + 3

/-- The sharp cutoff outside the class that is handled by the affine lift. -/
def H2 : Prop :=
  ∀ n : ℕ, 33066 < n → n % 6561 ≠ 820 → ∃ a b c : ℕ, n = pent a + pent b + pent c

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a003679.main := by
  intro hg hl
  have upper : ∀ n ∈ NotSum3, n ≤ 33066 := by
    intro n hn
    by_contra! hgt
    by_cases hr : n % 6561 = 820
    · obtain ⟨a, b, c, -, -, -, h⟩ := lift_residue hg hr
      exact hn ⟨a, b, c, h⟩
    · exact hn (hl n hgt hr)
  have hset : NotSum3 = {n : ℕ | n ≤ 33066 ∧ n ∈ NotSum3} := by
    ext n
    exact ⟨fun h => ⟨upper n h, h⟩, And.right⟩
  have hfinite : NotSum3.Finite := (Finset.range 33067).finite_toSet.subset (fun n hn =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (upper n hn)))
  exact ⟨hset ▸ bounded_count, hfinite, last_witness, upper⟩

end OMA.R_oeis_a003679_R2
