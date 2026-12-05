import OMAReductions.R_oeis_a217157_R1

/-!
This reduction proves that every multiple of 25 greater than two has a
power of exponent at most 15 with equal adjacent decimal digits. For odd
inputs, the 5-power part of the suffix is zero once the exponent is large
enough, and the 2-power part is checked by lifting binary residues. A
mixed congruence check and a decimal check remove further classes from the first parent step.
The digit witnesses always have enough digits in the actual power.
-/

namespace OMA.R_oeis_a217157_R1_H1_R2

open OMA.S_oeis_a217157

private def equalDigits (x i : ℕ) : Prop :=
  x / 10 ^ i % 10 = x / 10 ^ (i + 1) % 10

private def AdjacentPower (n : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n ^ k)

private theorem decimal_digit_mod {x d i : ℕ} (hi : i < d) :
    x / 10 ^ i % 10 = (x % 10 ^ d) / 10 ^ i % 10 := by
  have split : 10 ^ d = 10 ^ i * 10 ^ (d - i) := by
    rw [← pow_add, Nat.add_sub_of_le hi.le]
  have d10 : 10 ∣ (10 : ℕ) ^ (d - i) := dvd_pow_self _ (by omega)
  rw [split, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ d10]

private theorem digits_of_suffix {x r d i : ℕ} (digits : i + 2 ≤ d)
    (size : 10 ^ (i + 1) ≤ x) (same : x ≡ r [MOD 10 ^ d])
    (hr : r < 10 ^ d) (agree : equalDigits r i) : HasRepeatedDigit x := by
  have length : i + 1 < (Nat.digits 10 x).length := by
    rw [Nat.lt_digits_length_iff (by decide : 1 < 10)]
    exact size
  have same' : x % 10 ^ d = r := (show x % 10 ^ d = r % 10 ^ d from same).trans (Nat.mod_eq_of_lt hr)
  refine ⟨i, length, ?_⟩
  rw [OMA.R_oeis_a217157_R1.digit_eq _ _ (by omega), OMA.R_oeis_a217157_R1.digit_eq _ _ length,
    decimal_digit_mod (by omega : i < d), decimal_digit_mod (by omega : i + 1 < d), same']
  exact agree

private def repeatedSuffix (d x : ℕ) : Bool :=
  (List.range (d - 1)).any (fun i => decide (x / 10 ^ i % 10 = x / 10 ^ (i + 1) % 10))

private theorem repeatedSuffix_witness {d x : ℕ} (h : repeatedSuffix d x = true) :
    ∃ i, i + 2 ≤ d ∧ equalDigits x i := by
  obtain ⟨i, range, eq⟩ := List.any_eq_true.mp h
  refine ⟨i, by have hi := List.mem_range.mp range; omega, ?_⟩
  unfold equalDigits
  exact of_decide_eq_true eq

private def chineseTail (d inv r k : ℕ) : ℕ :=
  (((r ^ k % 2 ^ d) * inv) % 2 ^ d) * 5 ^ d

private def binaryCheck (d inv r : ℕ) : Bool :=
  (List.range 16).any fun k => (decide (1 ≤ k ∧ d ≤ 2 * k)) &&
    repeatedSuffix d (chineseTail d inv r k)

private theorem binaryCheck_sound {n d inv : ℕ} (large : 100 ≤ n) (mult : 25 ∣ n)
    (inverse : inv * 5 ^ d ≡ 1 [MOD 2 ^ d])
    (checked : binaryCheck d inv (n % 2 ^ d) = true) : AdjacentPower n := by
  obtain ⟨k, hk, fit⟩ := List.any_eq_true.mp checked
  have kr := List.mem_range.mp hk
  obtain ⟨bounds, agree⟩ := Bool.and_eq_true_iff.mp fit
  obtain ⟨k1, d2k⟩ := of_decide_eq_true bounds
  let r := n % 2 ^ d
  let tail := chineseTail d inv r k
  obtain ⟨i, id, eq⟩ := repeatedSuffix_witness agree
  have tail2 : tail ≡ r ^ k [MOD 2 ^ d] := by
    unfold tail chineseTail
    calc
      (r ^ k % 2 ^ d * inv) % 2 ^ d * 5 ^ d ≡ (r ^ k % 2 ^ d * inv) * 5 ^ d [MOD 2 ^ d] :=
        (Nat.mod_modEq _ _).mul_right _
      _ = r ^ k % 2 ^ d * (inv * 5 ^ d) := by ring
      _ ≡ r ^ k % 2 ^ d * 1 [MOD 2 ^ d] := inverse.mul_left _
      _ ≡ r ^ k [MOD 2 ^ d] := by simpa only [mul_one] using Nat.mod_modEq (r ^ k) (2 ^ d)
  have same2 := ((Nat.mod_modEq n (2 ^ d)).symm.pow k).trans tail2.symm
  have p5 : 5 ^ d ∣ n ^ k := by
    refine (Nat.pow_dvd_pow 5 d2k).trans ?_
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd mult k
  have t5 : 5 ^ d ∣ tail := dvd_mul_left _ _
  have same5 := (Nat.modEq_zero_iff_dvd.mpr p5).trans (Nat.modEq_zero_iff_dvd.mpr t5).symm
  have coprime : (2 ^ d).Coprime (5 ^ d) := Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 5)
  have same := (Nat.modEq_and_modEq_iff_modEq_mul coprime).mp ⟨same2, same5⟩
  rw [← mul_pow, show 2 * 5 = 10 from rfl] at same
  have tailLt : tail < 10 ^ d := by
    rw [show (10 : ℕ) = 2 * 5 from rfl, mul_pow]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by positivity)) (by positivity)
  have size : 10 ^ (i + 1) ≤ n ^ k := by
    calc
      10 ^ (i + 1) ≤ 10 ^ (2 * k) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 100 ^ k := by rw [pow_mul]; rfl
      _ ≤ n ^ k := Nat.pow_le_pow_left large _
  exact ⟨k, k1, by omega, digits_of_suffix id size same tailLt eq⟩

private def binaryLifts (m : ℕ) (previous : List ℕ) : List ℕ :=
  previous.flatMap fun r => [r, r + m]

private theorem mem_binaryLifts {n m : ℕ} {previous : List ℕ} (positive : 0 < m)
    (known : n % m ∈ previous) : n % (2 * m) ∈ binaryLifts m previous := by
  let r := n % (2 * m)
  have lower : r % m = n % m := Nat.mod_mod_of_dvd _ (dvd_mul_left _ _)
  have rlt : r < 2 * m := Nat.mod_lt _ (by omega)
  have quotient : r / m < 2 := (Nat.div_lt_iff_lt_mul positive).2 rlt
  have eq := Nat.mod_add_div r m
  have shape : r = n % m ∨ r = n % m + m := by
    by_cases zero : r / m = 0
    · left; simpa [zero, lower, eq_comm] using eq
    · right
      have one : r / m = 1 := le_antisymm (Nat.lt_succ_iff.mp quotient) (Nat.pos_of_ne_zero zero)
      simpa [one, lower, eq_comm] using eq
  exact List.mem_flatMap.mpr ⟨n % m, known, by simpa [eq_comm] using shape⟩

private def decimalCheck (d r : ℕ) : Bool :=
  (List.range 16).any fun k => (decide (1 ≤ k)) &&
    (List.range (d - 1)).any fun i => decide (10 ^ (i + 1) ≤ r ^ k) &&
      decide (r ^ k / 10 ^ i % 10 = r ^ k / 10 ^ (i + 1) % 10)

private theorem decimalCheck_sound {n d : ℕ} (checked : decimalCheck d (n % 10 ^ d) = true) :
    AdjacentPower n := by
  obtain ⟨k, hk, fit⟩ := List.any_eq_true.mp checked
  obtain ⟨k1, inside⟩ := Bool.and_eq_true_iff.mp fit
  obtain ⟨i, hi, both⟩ := List.any_eq_true.mp inside
  obtain ⟨large, eq⟩ := Bool.and_eq_true_iff.mp both
  have same := (Nat.mod_modEq n (10 ^ d)).symm.pow k
  have reduced := same.trans (Nat.mod_modEq ((n % 10 ^ d) ^ k) (10 ^ d)).symm
  have rlt := Nat.mod_lt ((n % 10 ^ d) ^ k) (show 0 < 10 ^ d by positivity)
  have di : i + 2 ≤ d := by have h := List.mem_range.mp hi; omega
  have size : 10 ^ (i + 1) ≤ n ^ k :=
    (of_decide_eq_true large).trans (Nat.pow_le_pow_left (Nat.mod_le _ _) _)
  have h := of_decide_eq_true eq
  have agree : equalDigits (((n % 10 ^ d) ^ k) % 10 ^ d) i := by
    unfold equalDigits
    rwa [← decimal_digit_mod (by omega : i < d), ← decimal_digit_mod (by omega : i + 1 < d)]
  exact ⟨k, of_decide_eq_true k1, by have h := List.mem_range.mp hk; omega,
    digits_of_suffix di size reduced rlt agree⟩

private theorem binary_round_4 :
    ∀ r ∈ binaryLifts 8 [1, 3, 5, 7],
      binaryCheck 4 1 r = true ∨ r ∈ ([1, 9, 3, 11, 5, 13, 7, 15] : List ℕ) := by
  decide +kernel

private theorem binary_round_5 :
    ∀ r ∈ binaryLifts 16 [1, 9, 3, 11, 5, 13, 7, 15],
      binaryCheck 5 29 r = true ∨ r ∈ ([1, 17, 9, 25, 3, 19, 11, 27, 5, 21, 13, 29, 7, 23, 15, 31] : List ℕ) := by
  decide +kernel

private theorem binary_round_6 :
    ∀ r ∈ binaryLifts 32 [1, 17, 9, 25, 3, 19, 11, 27, 5, 21, 13, 29, 7, 23, 15, 31],
      binaryCheck 6 57 r = true ∨ r ∈ ([1, 33, 17, 49, 9, 41, 25, 57, 3, 35, 19, 51, 11, 43, 27, 59, 5, 37, 21, 53, 13, 45, 29, 61, 7, 39, 23, 55, 15, 47, 31, 63] : List ℕ) := by
  decide +kernel

private theorem binary_round_7 :
    ∀ r ∈ binaryLifts 64 [1, 33, 17, 49, 9, 41, 25, 57, 3, 35, 19, 51, 11, 43, 27, 59, 5, 37, 21, 53, 13, 45, 29, 61, 7, 39, 23, 55, 15, 47, 31, 63],
      binaryCheck 7 37 r = true ∨ r ∈ ([1, 65, 33, 97, 25, 51, 77, 103, 31, 95, 63, 127] : List ℕ) := by
  decide +kernel

private theorem binary_round_8 :
    ∀ r ∈ binaryLifts 128 [1, 65, 33, 97, 25, 51, 77, 103, 31, 95, 63, 127],
      binaryCheck 8 33 r = true ∨ r ∈ ([1, 129, 65, 193, 51, 205, 63, 191, 127, 255] : List ℕ) := by
  decide +kernel

private theorem binary_round_9 :
    ∀ r ∈ binaryLifts 256 [1, 129, 65, 193, 51, 205, 63, 191, 127, 255],
      binaryCheck 9 109 r = true ∨ r ∈ ([1, 257, 129, 385, 51, 307, 205, 461, 127, 383, 255, 511] : List ℕ) := by
  decide +kernel

private theorem binary_round_10 :
    ∀ r ∈ binaryLifts 512 [1, 257, 129, 385, 51, 307, 205, 461, 127, 383, 255, 511],
      binaryCheck 10 841 r = true ∨ r ∈ ([1, 513, 257, 769, 51, 307, 819, 205, 717, 973, 255, 767, 511, 1023] : List ℕ) := by
  decide +kernel

private theorem binary_round_11 :
    ∀ r ∈ binaryLifts 1024 [1, 513, 257, 769, 51, 307, 819, 205, 717, 973, 255, 767, 511, 1023],
      binaryCheck 11 373 r = true ∨ r ∈ ([1, 1025, 513, 1537, 1075, 973, 511, 1535, 1023, 2047] : List ℕ) := by
  decide +kernel

private theorem binary_round_12 :
    ∀ r ∈ binaryLifts 2048 [1, 1025, 513, 1537, 1075, 973, 511, 1535, 1023, 2047],
      binaryCheck 12 3761 r = true ∨ r ∈ ([1, 2049, 2047, 4095] : List ℕ) := by
  decide +kernel

private theorem binary_round_13 :
    ∀ r ∈ binaryLifts 4096 [1, 2049, 2047, 4095],
      binaryCheck 13 8125 r = true ∨ r ∈ ([] : List ℕ) := by
  decide +kernel

/-- Every sufficiently large odd multiple of 25 has a witness in the last 13 digits. -/
private theorem odd_multiple_twenty_five {n : ℕ} (large : 100 ≤ n) (dvd : 25 ∣ n)
    (odd : Odd n) : AdjacentPower n := by
  by_contra no
  have s3 : n % 8 ∈ [1, 3, 5, 7] := by
    have parity := Nat.odd_iff.mp odd
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have s4 := (binary_round_4 _ (mem_binaryLifts (by decide) s3)).resolve_left
    (fun h => no (binaryCheck_sound (d := 4) (inv := 1) large dvd (by decide +kernel) h))
  have s5 := (binary_round_5 _ (mem_binaryLifts (by decide) s4)).resolve_left
    (fun h => no (binaryCheck_sound (d := 5) (inv := 29) large dvd (by decide +kernel) h))
  have s6 := (binary_round_6 _ (mem_binaryLifts (by decide) s5)).resolve_left
    (fun h => no (binaryCheck_sound (d := 6) (inv := 57) large dvd (by decide +kernel) h))
  have s7 := (binary_round_7 _ (mem_binaryLifts (by decide) s6)).resolve_left
    (fun h => no (binaryCheck_sound (d := 7) (inv := 37) large dvd (by decide +kernel) h))
  have s8 := (binary_round_8 _ (mem_binaryLifts (by decide) s7)).resolve_left
    (fun h => no (binaryCheck_sound (d := 8) (inv := 33) large dvd (by decide +kernel) h))
  have s9 := (binary_round_9 _ (mem_binaryLifts (by decide) s8)).resolve_left
    (fun h => no (binaryCheck_sound (d := 9) (inv := 109) large dvd (by decide +kernel) h))
  have s10 := (binary_round_10 _ (mem_binaryLifts (by decide) s9)).resolve_left
    (fun h => no (binaryCheck_sound (d := 10) (inv := 841) large dvd (by decide +kernel) h))
  have s11 := (binary_round_11 _ (mem_binaryLifts (by decide) s10)).resolve_left
    (fun h => no (binaryCheck_sound (d := 11) (inv := 373) large dvd (by decide +kernel) h))
  have s12 := (binary_round_12 _ (mem_binaryLifts (by decide) s11)).resolve_left
    (fun h => no (binaryCheck_sound (d := 12) (inv := 3761) large dvd (by decide +kernel) h))
  have s13 := (binary_round_13 _ (mem_binaryLifts (by decide) s12)).resolve_left
    (fun h => no (binaryCheck_sound (d := 13) (inv := 8125) large dvd (by decide +kernel) h))
  exact List.not_mem_nil s13

private theorem power_five_precision {n k d : ℕ} (hn : n ≡ 95 [MOD 125]) (hk : d ≤ k + 2) :
    n ^ k ≡ 95 ^ k [MOD 5 ^ d] := by
  have n5 : 5 ∣ n := (Nat.modEq_zero_iff_dvd.mp
    ((hn.of_dvd (by decide : 5 ∣ 125)).trans (by decide : 95 ≡ 0 [MOD 5])))
  obtain ⟨a, rfl⟩ := n5
  have base : a ≡ 19 [MOD 25] := by
    apply Nat.ModEq.mul_left_cancel' (by decide : 5 ≠ 0)
    exact hn
  have lifted := (base.pow k).mul_left' (5 ^ k)
  change 5 ^ k * a ^ k ≡ 5 ^ k * 19 ^ k [MOD 5 ^ k * 5 ^ 2] at lifted
  rw [← mul_pow, ← mul_pow, ← pow_add] at lifted
  exact lifted.of_dvd (Nat.pow_dvd_pow _ hk)

private def mixedTail (d inv r k : ℕ) : ℕ :=
  let m := 2 ^ d
  let c := 5 ^ d
  let b := 95 ^ k % c
  b + (((r ^ k % m + m - b % m) * inv) % m) * c

private def mixedCheck (d inv r : ℕ) : Bool :=
  (List.range 16).any fun k => (decide (1 ≤ k ∧ d ≤ k + 2 ∧ d ≤ 2 * k)) &&
    repeatedSuffix d (mixedTail d inv r k)

private theorem mixedCheck_sound {n d inv : ℕ} (large : 100 ≤ n) (base : n ≡ 95 [MOD 125])
    (inverse : inv * 5 ^ d ≡ 1 [MOD 2 ^ d])
    (checked : mixedCheck d inv (n % 2 ^ d) = true) : AdjacentPower n := by
  obtain ⟨k, hk, fit⟩ := List.any_eq_true.mp checked
  have kr := List.mem_range.mp hk
  obtain ⟨bounds, close⟩ := Bool.and_eq_true_iff.mp fit
  obtain ⟨k1, depth, realDigits⟩ := of_decide_eq_true bounds
  let m := 2 ^ d
  let c := 5 ^ d
  let a := (n % m) ^ k
  let b := 95 ^ k % c
  let delta := a % m + m - b % m
  let u := (delta * inv) % m
  let tail := b + u * c
  obtain ⟨i, id, eq⟩ := repeatedSuffix_witness close
  have mpos : 0 < m := by dsimp [m]; positivity
  have cpos : 0 < c := by dsimp [c]; positivity
  have al : a % m < m := Nat.mod_lt _ mpos
  have bl : b % m < m := Nat.mod_lt _ mpos
  have deq : b % m + delta = a % m + m := by dsimp [delta]; omega
  have second : u * c ≡ delta [MOD m] := by
    calc
      u * c ≡ (delta * inv) * c [MOD m] := (Nat.mod_modEq _ _).mul_right _
      _ = delta * (inv * c) := by ring
      _ ≡ delta * 1 [MOD m] := inverse.mul_left _
      _ = delta := mul_one _
  have binary : tail ≡ a [MOD m] := by
    calc
      tail ≡ b % m + delta [MOD m] := (Nat.mod_modEq b m).symm.add second
      _ = a % m + m := deq
      _ ≡ a % m [MOD m] := Nat.add_modulus_modEq_iff.mpr Nat.ModEq.rfl
      _ ≡ a [MOD m] := Nat.mod_modEq _ _
  have fifth : tail ≡ 95 ^ k [MOD c] := by
    exact Nat.add_mul_modulus_modEq_iff.mpr (Nat.mod_modEq _ _)
  have congruent2 := ((Nat.mod_modEq n m).symm.pow k).trans binary.symm
  have congruent5 := (power_five_precision base depth).trans fifth.symm
  have coprime : m.Coprime c := Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 5)
  have modular := (Nat.modEq_and_modEq_iff_modEq_mul coprime).mp ⟨congruent2, congruent5⟩
  have product : m * c = 10 ^ d := by dsimp [m, c]; rw [← mul_pow]; rfl
  rw [product] at modular
  have short : tail < 10 ^ d := by
    rw [← product]
    have bLt : b < c := Nat.mod_lt _ cpos
    have uLt : u < m := Nat.mod_lt _ mpos
    calc tail < (u + 1) * c := by rw [add_mul, one_mul]; dsimp [tail]; omega
         _ ≤ m * c := Nat.mul_le_mul_right c (by omega)
  have size : 10 ^ (i + 1) ≤ n ^ k := by
    calc
      10 ^ (i + 1) ≤ 10 ^ (2 * k) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 100 ^ k := by rw [pow_mul]; rfl
      _ ≤ n ^ k := Nat.pow_le_pow_left large _
  exact ⟨k, k1, by omega, digits_of_suffix id size modular short eq⟩

private theorem mixed_round_4 :
    ∀ r ∈ binaryLifts 8 [7],
      mixedCheck 4 1 r = true ∨ r ∈ ([7, 15] : List ℕ) := by
  decide +kernel

private theorem mixed_round_5 :
    ∀ r ∈ binaryLifts 16 [7, 15],
      mixedCheck 5 29 r = true ∨ r ∈ ([7, 23, 15, 31] : List ℕ) := by
  decide +kernel

private theorem mixed_round_6 :
    ∀ r ∈ binaryLifts 32 [7, 23, 15, 31],
      mixedCheck 6 57 r = true ∨ r ∈ ([7, 39, 23, 55, 47, 31, 63] : List ℕ) := by
  decide +kernel

private theorem mixed_round_7 :
    ∀ r ∈ binaryLifts 64 [7, 39, 23, 55, 47, 31, 63],
      mixedCheck 7 37 r = true ∨ r ∈ ([103, 55, 31, 95, 63, 127] : List ℕ) := by
  decide +kernel

private theorem mixed_round_8 :
    ∀ r ∈ binaryLifts 128 [103, 55, 31, 95, 63, 127],
      mixedCheck 8 33 r = true ∨ r ∈ ([103, 231, 127, 255] : List ℕ) := by
  decide +kernel

private theorem mixed_round_9 :
    ∀ r ∈ binaryLifts 256 [103, 231, 127, 255],
      mixedCheck 9 109 r = true ∨ r ∈ ([127, 383, 255] : List ℕ) := by
  decide +kernel

private theorem mixed_round_10 :
    ∀ r ∈ binaryLifts 512 [127, 383, 255],
      mixedCheck 10 841 r = true ∨ r ∈ ([383, 255, 767] : List ℕ) := by
  decide +kernel

private theorem mixed_round_11 :
    ∀ r ∈ binaryLifts 1024 [383, 255, 767],
      mixedCheck 11 373 r = true ∨ r ∈ ([1407] : List ℕ) := by
  decide +kernel

private theorem mixed_round_12 :
    ∀ r ∈ binaryLifts 2048 [1407],
      mixedCheck 12 3761 r = true ∨ r ∈ ([1407] : List ℕ) := by
  decide +kernel

private theorem mixed_round_13 :
    ∀ r ∈ binaryLifts 4096 [1407],
      mixedCheck 13 8125 r = true ∨ r ∈ ([] : List ℕ) := by
  decide +kernel

private theorem ninety_five_residue {n : ℕ} (h : n % 1000 = 95) : AdjacentPower n := by
  by_cases large : 100 ≤ n
  · have hn125 : n ≡ 95 [MOD 125] := by
      have e := Nat.mod_mod_of_dvd n (by decide : 125 ∣ 1000)
      rw [h] at e
      exact e.symm
    by_contra no
    have s3 : n % 8 ∈ [7] := by
      have e := Nat.mod_mod_of_dvd n (by decide : 8 ∣ 1000)
      rw [h] at e
      have h7 : n % 8 = 7 := e.symm
      simp [h7]
    have s4 := (mixed_round_4 _ (mem_binaryLifts (by decide) s3)).resolve_left
      (fun h => no (mixedCheck_sound (d := 4) (inv := 1) large hn125 (by decide +kernel) h))
    have s5 := (mixed_round_5 _ (mem_binaryLifts (by decide) s4)).resolve_left
      (fun h => no (mixedCheck_sound (d := 5) (inv := 29) large hn125 (by decide +kernel) h))
    have s6 := (mixed_round_6 _ (mem_binaryLifts (by decide) s5)).resolve_left
      (fun h => no (mixedCheck_sound (d := 6) (inv := 57) large hn125 (by decide +kernel) h))
    have s7 := (mixed_round_7 _ (mem_binaryLifts (by decide) s6)).resolve_left
      (fun h => no (mixedCheck_sound (d := 7) (inv := 37) large hn125 (by decide +kernel) h))
    have s8 := (mixed_round_8 _ (mem_binaryLifts (by decide) s7)).resolve_left
      (fun h => no (mixedCheck_sound (d := 8) (inv := 33) large hn125 (by decide +kernel) h))
    have s9 := (mixed_round_9 _ (mem_binaryLifts (by decide) s8)).resolve_left
      (fun h => no (mixedCheck_sound (d := 9) (inv := 109) large hn125 (by decide +kernel) h))
    have s10 := (mixed_round_10 _ (mem_binaryLifts (by decide) s9)).resolve_left
      (fun h => no (mixedCheck_sound (d := 10) (inv := 841) large hn125 (by decide +kernel) h))
    have s11 := (mixed_round_11 _ (mem_binaryLifts (by decide) s10)).resolve_left
      (fun h => no (mixedCheck_sound (d := 11) (inv := 373) large hn125 (by decide +kernel) h))
    have s12 := (mixed_round_12 _ (mem_binaryLifts (by decide) s11)).resolve_left
      (fun h => no (mixedCheck_sound (d := 12) (inv := 3761) large hn125 (by decide +kernel) h))
    have s13 := (mixed_round_13 _ (mem_binaryLifts (by decide) s12)).resolve_left
      (fun h => no (mixedCheck_sound (d := 13) (inv := 8125) large hn125 (by decide +kernel) h))
    exact List.not_mem_nil s13
  · have hn : n = 95 := by omega
    subst n
    exact ⟨5, by decide, by decide, 8, by decide +kernel, by decide +kernel⟩

private theorem multiples_twenty_five {n : ℕ} (positive : 2 < n) (dvd : 25 ∣ n) :
    AdjacentPower n := by
  by_cases large : 100 ≤ n
  · by_cases even : Even n
    · have ten : 10 ∣ n := (by decide : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd even.two_dvd
        (dvd_trans (by decide : 5 ∣ 25) dvd)
      have hundred : 100 ∣ n ^ 2 := pow_dvd_pow_of_dvd ten 2
      have enough : 10 ≤ n ^ 2 := (by decide : 10 ≤ (100 : ℕ) ^ 2).trans (Nat.pow_le_pow_left large 2)
      exact ⟨2, by decide, by decide, digits_of_suffix (d := 2) (i := 0) (r := 0)
        (by decide) enough (Nat.modEq_zero_iff_dvd.mpr hundred) (by decide) rfl⟩
    · exact odd_multiple_twenty_five large dvd (Nat.not_even_iff_odd.mp even)
  · obtain ⟨j, hj⟩ := dvd
    have cases : n = 25 ∨ n = 50 ∨ n = 75 := by omega
    rcases cases with rfl | rfl | rfl
    · exact ⟨6, by decide, by decide, 6, by decide +kernel, by decide +kernel⟩
    · exact ⟨2, by decide, by decide, 0, by decide +kernel, by decide +kernel⟩
    · exact ⟨6, by decide, by decide, 9, by decide +kernel, by decide +kernel⟩

private theorem low_residue {n : ℕ} (positive : 2 < n) (hr : n % 1000 ∈ [2, 5, 7]) :
    AdjacentPower n := by
  by_cases large : 1000 ≤ n
  · have below : n % 1000 < 10 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    refine ⟨1, by decide, by decide, ?_⟩
    rw [pow_one]
    exact digits_of_suffix (d := 3) (i := 1) (r := n % 1000) (by decide) (by omega)
      (Nat.mod_modEq _ _).symm (by omega) (by unfold equalDigits; norm_num; omega)
  · rw [Nat.mod_eq_of_lt (by omega : n < 1000)] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    have cases : n = 5 ∨ n = 7 := by omega
    rcases cases with rfl | rfl
    · exact ⟨11, by decide, by decide, 5, by decide +kernel, by decide +kernel⟩
    · exact ⟨6, by decide, by decide, 4, by decide +kernel, by decide +kernel⟩

private def decimalRoots : List ℕ := [45, 182, 195, 196, 202, 205, 245]

private theorem decimal_data (r : ℕ) (root : r ∈ decimalRoots) (x : Fin 100) :
    decimalCheck 5 (1000 * x.val + r) = true := by
  simp only [decimalRoots, List.mem_cons, List.not_mem_nil, or_false] at root
  rcases root with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> revert x <;> decide +kernel

private theorem decimal_root_sound {n : ℕ} (root : n % 1000 ∈ decimalRoots) : AdjacentPower n := by
  let r := n % 100000
  have below : r < 100000 := Nat.mod_lt _ (by decide)
  have rmod : r % 1000 = n % 1000 := Nat.mod_mod_of_dvd _ (by decide)
  let x : Fin 100 := ⟨r / 1000, by omega⟩
  have shape : 1000 * x.val + n % 1000 = r := by
    change 1000 * (r / 1000) + n % 1000 = r
    rw [← rmod, add_comm]
    exact Nat.mod_add_div r 1000
  apply decimalCheck_sound (d := 5)
  rw [show n % (10 : ℕ) ^ 5 = r from rfl, ← shape]
  exact decimal_data _ root x

/-- The remaining residues with the final digit relatively prime to ten. -/
def H1 : Prop := ∀ n : ℕ, 2 < n → n % 1000 ∈ ([13, 29, 203, 209] : List ℕ) →
  decimalCheck 5 (n % 100000) = false → AdjacentPower n

/-- The remaining odd multiples of five. -/
def H2 : Prop := ∀ n : ℕ, 2 < n → n % 1000 ∈ ([105, 145] : List ℕ) →
  decimalCheck 5 (n % 100000) = false → AdjacentPower n

/-- The remaining even residues. -/
def H3 : Prop := ∀ n : ℕ, 2 < n → n % 1000 ∈ ([68, 124, 126, 246] : List ℕ) →
  decimalCheck 5 (n % 100000) = false → AdjacentPower n

theorem main : H1 → H2 → H3 → OMA.R_oeis_a217157_R1.H1 := by
  intro units five even n positive root
  change AdjacentPower n
  cases eq : decimalCheck 5 (n % 100000)
  · have split : n % 1000 ∈ [2, 5, 7] ∨ n % 1000 ∈ [25, 75, 125, 175, 275] ∨
        n % 1000 ∈ decimalRoots ∨ n % 1000 = 95 ∨ n % 1000 ∈ [13, 29, 203, 209] ∨
        n % 1000 ∈ [105, 145] ∨ n % 1000 ∈ [68, 124, 126, 246] := by
      simp only [decimalRoots, List.mem_cons, List.not_mem_nil, or_false] at root ⊢
      tauto
    rcases split with low | mul | checked | ninetyFive | unit | f | e
    · exact low_residue positive low
    · have r25 : 25 ∣ n % 1000 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mul
        rcases mul with h | h | h | h | h <;> rw [h] <;> decide
      have d : n % 25 = 0 := by
        rw [← Nat.mod_mod_of_dvd n (by decide : 25 ∣ 1000)]
        exact Nat.mod_eq_zero_of_dvd r25
      exact multiples_twenty_five positive (Nat.dvd_of_mod_eq_zero d)
    · exact decimal_root_sound checked
    · exact ninety_five_residue ninetyFive
    · exact units n positive unit eq
    · exact five n positive f eq
    · exact even n positive e eq
  · exact decimalCheck_sound (n := n) (d := 5) eq

end OMA.R_oeis_a217157_R1_H1_R2
