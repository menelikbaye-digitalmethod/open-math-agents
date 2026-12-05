import OMAStatements.S_oeis_a235399

/-!
# Unbounded digit sums of prime cubes in both admissible classes

For an arbitrary number k of decimal places, choose a prime congruent to
2·10^k - 1 or 9·10^k - 1 modulo 9·10^k. Its cube ends in k nines,
and its digit sum has the prescribed residue 1 or 8 modulo 9.
-/

namespace A235399PrimeCubeDigits
open OMA.S_oeis_a235399

/-- The contribution of a suffix of k nines to the decimal digit sum. -/
theorem trailing_nines (k n : ℕ) (h : 10^k ∣ n+1) : 9*k ≤ digitSum n := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    obtain ⟨m, hm⟩ := h
    rw [pow_succ] at hm
    have e : n+1 = 10*(10^k*m) := by rw [hm]; ring
    have nz : n ≠ 0 := by omega
    have rem : n % 10 = 9 := by omega
    have rest : 10^k ∣ n/10+1 := ⟨m, by omega⟩
    have bound := ih (n/10) rest
    unfold digitSum at bound ⊢
    rw [Nat.digits_eq_cons_digits_div (by decide : 1<10) nz, List.sum_cons, rem]
    omega

/-- Each residue contains arbitrarily large digit sums, witnessed by primes of
arbitrarily large size with an explicitly prescribed cube suffix. -/
theorem witnesses (k cutoff r : ℕ) (hr : r=1 ∨ r=8) :
    ∃ p > cutoff, p.Prime ∧ 10^k ∣ p^3+1 ∧
      9*k ≤ digitSum (p^3) ∧ digitSum (p^3)%9=r := by
  let t := 10^k
  have tpos : 0<t := by dsimp [t]; positivity
  have tm : t%9=1 := by
    simpa [t, Nat.ModEq] using (show 10 ≡ 1 [MOD 9] by decide).pow k
  let c : ℕ := if r=1 then 2 else 9
  let a := c*t-1
  have ct : 1≤c*t := by
    dsimp [c]; split <;> omega
  have asucc : a+1 = c*t := by dsimp [a]; omega
  have ar : a%9=r := by
    rcases hr with h|h <;> simp [a,c,h] <;> omega
  have ca : a.Coprime 9 := by
    change a.gcd 9=1
    rw [Nat.gcd_comm, Nat.gcd_rec, ar]
    rcases hr with rfl|rfl <;> decide
  have ct' : a.Coprime t :=
    (show a.Coprime (a+1) by simp [Nat.Coprime]).of_dvd_right (by rw [asucc]; exact dvd_mul_left _ _)
  obtain ⟨p,cut,prime,eq⟩ := Nat.forall_exists_prime_gt_and_modEq cutoff
    (q:=9*t) (a:=a) (by positivity) (ca.mul_right ct')
  have mod9 := eq.of_dvd (show 9 ∣ 9*t from dvd_mul_right _ _)
  have pm : p%9=r := Eq.trans mod9 ar
  have shift := (eq.of_dvd (show t ∣ 9*t from dvd_mul_left _ _)).add_right 1
  have tail : t ∣ p+1 := Nat.modEq_zero_iff_dvd.mp
    (shift.trans (Nat.modEq_zero_iff_dvd.mpr (by rw [asucc]; exact dvd_mul_left _ _)))
  have tail3 : t ∣ p^3+1 := tail.trans (by
    simpa using (show Odd 3 by decide).nat_add_dvd_pow_add_pow p 1)
  have digit := Nat.modEq_nine_digits_sum (p^3)
  have cube : p^3%9=r := by
    rw [Nat.pow_mod,pm]
    rcases hr with rfl|rfl <;> decide
  exact ⟨p,cut,prime,tail3,trailing_nines k _ tail3,Eq.trans (Eq.symm digit) cube⟩

/-- No upper bound is possible in either admissible residue class. -/
theorem unbounded (r : ℕ) (hr : r=1 ∨ r=8) (B : ℕ) :
    ∃ m > B, good m ∧ m%9=r := by
  obtain ⟨p,_,prime,_,bound,rem⟩ := witnesses (B+1) 0 r hr
  exact ⟨digitSum (p^3),by omega,⟨p,prime,rfl⟩,rem⟩

end A235399PrimeCubeDigits

namespace A235399Finite
open OMA.S_oeis_a235399

private theorem binary_power {M : Type} [Monoid M] (n : ℕ) (a : M) :
    npowBinRec n a = a^n := by
  induction n with
  | zero => simp [npowBinRec_zero]
  | succ n ih => rw [npowBinRec_succ, ih, pow_succ]

/-- Full multiplicative order gives a Lucas certificate at each explicit witness prime. -/
private theorem cert (i j k l h g m : ℕ)
    (verified : let n := 2^i * 3^j * 5^k * 7^l * 11^h
                let a : ZMod (n+1) := g
                (decide (digitSum ((n+1)^3)=m) && decide (npowBinRec n a=1) &&
                 [2,3,5,7,11].all (fun q => n%q != 0 || decide (npowBinRec (n/q) a ≠ 1))) = true) :
    good m := by
  let n := 2^i * 3^j * 5^k * 7^l * 11^h
  let a : ZMod (n+1) := g
  change ((decide (digitSum ((n+1)^3)=m) && decide (npowBinRec n a=1)) &&
    [2,3,5,7,11].all (fun q => n%q != 0 || decide (npowBinRec (n/q) a ≠ 1))) = true at verified
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at verified
  obtain ⟨⟨ds,total⟩,primes⟩ := verified
  refine ⟨n+1,lucas_primality _ a ?_ ?_,ds⟩
  · exact (binary_power n a).symm.trans total
  · intro q pq dq
    change q ∣ n at dq
    have d := dq
    dsimp [n] at d
    simp only [Nat.Prime.dvd_mul pq] at d
    have one (v : ℕ) (pv : v.Prime) (e : ℕ) (de : q ∣ v^e) : q = v :=
      (Nat.prime_dvd_prime_iff_eq pq pv).mp (pq.dvd_of_dvd_pow de)
    have member : q ∈ [2,3,5,7,11] := by
      rcases d with (((h|h)|h)|h)|h
      · simp [one 2 (by decide) _ h]
      · simp [one 3 (by decide) _ h]
      · simp [one 5 (by decide) _ h]
      · simp [one 7 (by decide) _ h]
      · simp [one 11 (by decide) _ h]
    have H := primes q member
    simp [Nat.mod_eq_zero_of_dvd dq,binary_power] at H
    exact H

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem rows_1 (b : ℕ) (low : 1 ≤ b) (high : b ≤ 5) :
    good (9*b+1) ∧ good (9*b+8) := by
  interval_cases b
  · exact ⟨cert 1 1 0 0 0 3 10 (by decide), cert 4 0 0 0 0 3 17 (by decide)⟩
  · exact ⟨cert 2 1 0 0 0 2 19 (by decide), cert 2 0 0 1 0 2 26 (by decide)⟩
  · exact ⟨cert 1 2 0 0 0 2 28 (by decide), cert 3 0 0 0 1 3 35 (by decide)⟩
  · exact ⟨cert 2 2 1 0 0 2 37 (by decide), cert 8 0 0 0 0 3 44 (by decide)⟩
  · exact ⟨cert 1 2 0 0 1 3 46 (by decide), cert 5 0 0 0 1 3 53 (by decide)⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem rows_6 (b : ℕ) (low : 6 ≤ b) (high : b ≤ 10) :
    good (9*b+1) ∧ good (9*b+8) := by
  interval_cases b
  · exact ⟨cert 1 2 0 2 0 2 55 (by decide), cert 1 0 0 0 3 5 62 (by decide)⟩
  · exact ⟨cert 2 1 2 0 1 6 64 (by decide), cert 4 0 0 1 2 3 71 (by decide)⟩
  · exact ⟨cert 1 1 4 1 0 2 73 (by decide), cert 5 0 1 3 0 3 80 (by decide)⟩
  · exact ⟨cert 12 1 0 0 0 11 82 (by decide), cert 4 0 0 5 0 3 89 (by decide)⟩
  · exact ⟨cert 2 2 0 3 1 6 91 (by decide), cert 12 0 3 0 1 3 98 (by decide)⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem rows_11 (b : ℕ) (low : 11 ≤ b) (high : b ≤ 15) :
    good (9*b+1) ∧ good (9*b+8) := by
  interval_cases b
  · exact ⟨cert 2 1 1 4 0 2 100 (by decide), cert 2 0 0 7 0 3 107 (by decide)⟩
  · exact ⟨cert 1 1 0 4 2 3 109 (by decide), cert 2 0 3 2 3 2 116 (by decide)⟩
  · exact ⟨cert 9 2 2 1 1 13 118 (by decide), cert 16 0 1 1 1 6 125 (by decide)⟩
  · exact ⟨cert 1 2 7 0 1 3 127 (by decide), cert 14 0 2 3 0 3 134 (by decide)⟩
  · exact ⟨cert 4 1 0 6 1 5 136 (by decide), cert 26 0 0 1 0 3 143 (by decide)⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem rows_16 (b : ℕ) (low : 16 ≤ b) (high : b ≤ 20) :
    good (9*b+1) ∧ good (9*b+8) := by
  interval_cases b
  · exact ⟨cert 1 1 7 1 2 2 145 (by decide), cert 1 0 5 7 0 7 152 (by decide)⟩
  · exact ⟨cert 5 1 1 6 1 19 154 (by decide), cert 21 0 1 4 0 6 161 (by decide)⟩
  · exact ⟨cert 15 1 0 2 2 5 163 (by decide), cert 7 0 0 9 1 3 170 (by decide)⟩
  · exact ⟨cert 16 2 0 3 2 13 172 (by decide), cert 26 0 1 2 1 3 179 (by decide)⟩
  · exact ⟨cert 1 2 1 7 3 2 181 (by decide), cert 11 0 0 6 3 3 188 (by decide)⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem rows_21 (b : ℕ) (low : 21 ≤ b) (high : b ≤ 25) :
    good (9*b+1) ∧ good (9*b+8) := by
  interval_cases b
  · exact ⟨cert 24 1 2 0 2 13 190 (by decide), cert 19 0 4 1 3 6 197 (by decide)⟩
  · exact ⟨cert 29 2 0 0 2 14 199 (by decide), cert 24 0 0 7 0 3 206 (by decide)⟩
  · exact ⟨cert 4 1 14 2 0 13 208 (by decide), cert 35 0 0 2 1 3 215 (by decide)⟩
  · exact ⟨cert 33 1 0 1 1 5 217 (by decide), cert 12 0 0 9 2 5 224 (by decide)⟩
  · exact ⟨cert 23 1 0 6 2 5 226 (by decide), cert 36 0 2 0 2 12 233 (by decide)⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem rows_26 (b : ℕ) (low : 26 ≤ b) (high : b ≤ 30) :
    good (9*b+1) ∧ good (9*b+8) := by
  interval_cases b
  · exact ⟨cert 1 1 5 8 3 2 235 (by decide), cert 50 0 0 1 0 6 242 (by decide)⟩
  · exact ⟨cert 20 2 2 4 3 29 244 (by decide), cert 22 0 3 5 3 13 251 (by decide)⟩
  · exact ⟨cert 35 1 0 3 1 5 253 (by decide), cert 13 0 1 9 2 3 260 (by decide)⟩
  · exact ⟨cert 20 1 4 7 1 23 262 (by decide), cert 30 0 2 5 2 13 269 (by decide)⟩
  · exact ⟨cert 43 2 0 0 2 10 271 (by decide), cert 28 0 2 9 0 3 278 (by decide)⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem rows_31 (b : ℕ) (low : 31 ≤ b) (high : b ≤ 35) :
    good (9*b+1) ∧ good (9*b+8) := by
  interval_cases b
  · exact ⟨cert 1 1 23 1 0 2 280 (by decide), cert 1 0 21 2 2 6 287 (by decide)⟩
  · exact ⟨cert 48 1 0 0 3 29 289 (by decide), cert 31 0 2 9 1 12 296 (by decide)⟩
  · exact ⟨cert 36 1 3 3 3 17 298 (by decide), cert 2 0 25 1 1 2 305 (by decide)⟩
  · exact ⟨cert 43 1 0 3 3 5 307 (by decide), cert 3 0 24 1 3 3 314 (by decide)⟩
  · exact ⟨cert 37 1 1 6 2 13 316 (by decide), cert 1 0 22 1 3 2 323 (by decide)⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem rows_36 (b : ℕ) (low : 36 ≤ b) (high : b ≤ 40) :
    good (9*b+1) ∧ good (9*b+8) := by
  interval_cases b
  · exact ⟨cert 34 1 1 9 1 17 325 (by decide), cert 34 0 5 6 3 3 332 (by decide)⟩
  · exact ⟨cert 3 1 25 2 1 29 334 (by decide), cert 56 0 1 5 1 3 341 (by decide)⟩
  · exact ⟨cert 65 1 0 1 1 5 343 (by decide), cert 5 0 24 5 1 3 350 (by decide)⟩
  · exact ⟨cert 1 1 16 9 3 13 352 (by decide), cert 52 0 1 6 1 3 359 (by decide)⟩
  · exact ⟨cert 51 1 3 4 2 34 361 (by decide), cert 64 0 1 1 3 3 368 (by decide)⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem rows_41 (b : ℕ) (low : 41 ≤ b) (high : b ≤ 45) :
    good (9*b+1) ∧ good (9*b+8) := by
  interval_cases b
  · exact ⟨cert 55 2 1 5 1 17 370 (by decide), cert 4 0 23 7 1 3 377 (by decide)⟩
  · exact ⟨cert 59 1 1 2 3 38 379 (by decide), cert 58 0 2 7 2 6 386 (by decide)⟩
  · exact ⟨cert 56 1 0 9 0 5 388 (by decide), cert 2 0 27 4 3 2 395 (by decide)⟩
  · exact ⟨cert 45 2 2 9 2 41 397 (by decide), cert 69 0 4 2 3 12 404 (by decide)⟩
  · exact ⟨cert 55 2 3 3 3 13 406 (by decide), cert 5 0 31 6 0 3 413 (by decide)⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem rows_46 (b : ℕ) (low : 46 ≤ b) (high : b ≤ 50) :
    good (9*b+1) ∧ good (9*b+8) := by
  interval_cases b
  · exact ⟨cert 63 2 1 7 0 29 415 (by decide), cert 77 0 0 3 1 3 422 (by decide)⟩
  · exact ⟨cert 72 1 0 4 3 13 424 (by decide), cert 85 0 0 0 3 3 431 (by decide)⟩
  · exact ⟨cert 7 1 25 9 0 17 433 (by decide), cert 64 0 4 8 2 12 440 (by decide)⟩
  · exact ⟨cert 2 2 26 5 3 14 442 (by decide), cert 71 0 0 4 3 3 449 (by decide)⟩
  · exact ⟨cert 75 2 2 1 3 37 451 (by decide), cert 70 0 1 6 3 3 458 (by decide)⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem rows_51 (b : ℕ) (low : 51 ≤ b) (high : b ≤ 55) :
    good (9*b+1) ∧ good (9*b+8) := by
  interval_cases b
  · exact ⟨cert 64 1 5 5 3 26 460 (by decide), cert 96 0 4 1 0 6 467 (by decide)⟩
  · exact ⟨cert 65 1 1 9 2 17 469 (by decide), cert 71 0 2 7 3 6 476 (by decide)⟩
  · exact ⟨cert 64 1 6 9 1 13 478 (by decide), cert 78 0 1 7 3 6 485 (by decide)⟩
  · exact ⟨cert 79 1 0 5 3 23 487 (by decide), cert 70 0 5 7 3 3 494 (by decide)⟩
  · exact ⟨cert 88 1 1 2 3 13 496 (by decide), cert 97 0 0 3 1 3 503 (by decide)⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem rows_56 (b : ℕ) (low : 56 ≤ b) (high : b ≤ 60) :
    good (9*b+1) ∧ good (9*b+8) := by
  interval_cases b
  · exact ⟨cert 69 1 7 7 1 17 505 (by decide), cert 96 0 9 0 1 3 512 (by decide)⟩
  · exact ⟨cert 76 1 3 7 3 31 514 (by decide), cert 88 0 4 6 2 13 521 (by decide)⟩
  · exact ⟨cert 91 2 7 0 1 19 523 (by decide), cert 104 0 1 2 3 3 530 (by decide)⟩
  · exact ⟨cert 74 2 8 5 3 17 532 (by decide), cert 90 0 2 8 0 6 539 (by decide)⟩
  · exact ⟨cert 76 2 4 7 2 47 541 (by decide), cert 102 0 1 5 1 3 548 (by decide)⟩

/-- All 120 values in positive blocks 1 through 60 have explicit prime-cube witnesses. -/
theorem first_sixty (b : ℕ) (pos : 0<b) (small : b≤60) : good (9*b+1) ∧ good (9*b+8) := by
  by_cases h1 : b≤5
  · exact rows_1 b (by omega) h1
  by_cases h6 : b≤10
  · exact rows_6 b (by omega) h6
  by_cases h11 : b≤15
  · exact rows_11 b (by omega) h11
  by_cases h16 : b≤20
  · exact rows_16 b (by omega) h16
  by_cases h21 : b≤25
  · exact rows_21 b (by omega) h21
  by_cases h26 : b≤30
  · exact rows_26 b (by omega) h26
  by_cases h31 : b≤35
  · exact rows_31 b (by omega) h31
  by_cases h36 : b≤40
  · exact rows_36 b (by omega) h36
  by_cases h41 : b≤45
  · exact rows_41 b (by omega) h41
  by_cases h46 : b≤50
  · exact rows_46 b (by omega) h46
  by_cases h51 : b≤55
  · exact rows_51 b (by omega) h51
  exact rows_56 b (by omega) small
end A235399Finite

namespace OMA.R_oeis_a235399_R3
open OMA.S_oeis_a235399

/-- A realized sum in the 1 class can be stepped down by nine above the verified prefix. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 548 < digitSum (p^3) → digitSum (p^3)%9=1 →
  good (digitSum (p^3)-9)

/-- The predecessor assertion for the 8 class. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 548 < digitSum (p^3) → digitSum (p^3)%9=8 →
  good (digitSum (p^3)-9)

theorem fill (r : ℕ) (hr : r=1 ∨ r=8)
    (step : ∀ p : ℕ, p.Prime → 548 < digitSum (p^3) → digitSum (p^3)%9=r →
      good (digitSum (p^3)-9)) (m : ℕ) (large : 548 < m) (rem : m % 9 = r) : good m := by
  obtain ⟨s,above,seed,sr⟩ := A235399PrimeCubeDigits.unbounded r hr m
  have descend (d : ℕ) : good (m+9*d) → good m := by
    induction d with
    | zero => simp
    | succ d ih =>
      rintro ⟨p,hp,e⟩
      have prev := step p hp (by omega) (by omega)
      rw [e] at prev
      apply ih
      simpa only [show m+9*(d+1)-9=m+9*d by omega] using prev
  apply descend ((s-m)/9)
  rwa [show m+9*((s-m)/9)=s by omega]

/- The digit-shape argument and the increasing-enumeration proof are adapted
from @ordinarybob's public Apache-2.0 A235399.R2, commit
8b74ecd069f636a9918d0e72449fd10fbed13c98. The finite certificates,
Dirichlet witnesses, and predecessor descent above are independent. -/
private theorem digit_sum_positive {value : ℕ} (positive : 0 < value) : 0 < digitSum value := by
  have nonempty : Nat.digits 10 value ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr positive.ne'
  have last_positive := Nat.getLast_digit_ne_zero 10 positive.ne'
  have lower := List.le_sum_of_mem (List.getLast_mem nonempty)
  unfold digitSum
  omega

theorem necessary_shape {value : ℕ} (member : good value) :
    value = 9 ∨ (1 < value ∧ (value % 9 = 1 ∨ value % 9 = 8)) := by
  obtain ⟨prime, is_prime, rfl⟩ := member
  by_cases is_three : prime = 3
  · subst prime
    exact Or.inl (by decide)
  by_cases is_two : prime = 2
  · subst prime
    exact Or.inr (by decide)
  have cube_large : 10 ≤ prime ^ 3 := by
    have prime_lower := is_prime.two_le
    exact (by decide : 10 ≤ 3 ^ 3).trans (Nat.pow_le_pow_left (by omega : 3 ≤ prime) 3)
  have units_positive : 0 < prime ^ 3 % 10 := by
    by_contra! zero
    have divides := Nat.dvd_of_mod_eq_zero (by omega : prime ^ 3 % 10 = 0)
    have even_prime := Nat.prime_two.dvd_of_dvd_pow ((by decide : 2 ∣ 10).trans divides)
    rcases (Nat.dvd_prime is_prime).mp even_prime with impossible | equal <;> omega
  have higher_positive := digit_sum_positive (by omega : 0 < prime ^ 3 / 10)
  have sum_large : 1 < digitSum (prime ^ 3) := by
    unfold digitSum at higher_positive ⊢
    rw [Nat.digits_eq_cons_digits_div (by decide) (by omega : prime ^ 3 ≠ 0), List.sum_cons]
    omega
  have remainder : prime % 3 ≠ 0 := by
    intro zero
    rcases (Nat.dvd_prime is_prime).mp (Nat.dvd_of_mod_eq_zero zero) with impossible | equal <;> omega
  have table : ∀ residue : Fin 9, residue.val % 3 ≠ 0 →
      residue.val ^ 3 % 9 = 1 ∨ residue.val ^ 3 % 9 = 8 := by decide
  have in_table := table ⟨prime % 9, Nat.mod_lt _ (by decide)⟩
    (by simpa only [Nat.mod_mod_of_dvd prime (by decide : 3 ∣ 9)] using remainder)
  change (prime % 9) ^ 3 % 9 = 1 ∨ (prime % 9) ^ 3 % 9 = 8 at in_table
  rw [← Nat.pow_mod] at in_table
  have digital : prime ^ 3 % 9 = digitSum (prime ^ 3) % 9 := Nat.modEq_nine_digits_sum _
  exact Or.inr ⟨sum_large, digital ▸ in_table⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a235399.main := by
  intro ones eights
  let enumerate (index : ℕ) :=
    if index < 2 then 8 + index else 9 * (index / 2) + 1 + 7 * (index % 2)
  have increasing : StrictMono enumerate := by
    apply strictMono_nat_of_lt_succ
    intro index
    dsimp [enumerate]
    split <;> split <;> omega
  have realized (index : ℕ) : good (enumerate index) := by
    by_cases small : index < 2
    · interval_cases index
      · exact ⟨2, by decide, by decide⟩
      · exact ⟨3, by decide, by decide⟩
    have pair : good (9 * (index / 2) + 1) ∧ good (9 * (index / 2) + 8) := by
      by_cases early : index / 2 ≤ 60
      · exact A235399Finite.first_sixty _ (by omega) early
      · exact ⟨fill 1 (by decide) ones _ (by omega) (by omega),
          fill 8 (by decide) eights _ (by omega) (by omega)⟩
    simp only [enumerate, if_neg small]
    by_cases even : index % 2 = 0
    · simpa [even] using pair.1
    · have odd_remainder : index % 2 = 1 := by omega
      simpa [odd_remainder, Nat.add_assoc] using pair.2
  have covers (value : ℕ) (member : good value) : value ∈ Set.range enumerate := by
    rcases necessary_shape member with special | ⟨lower, one | eight⟩
    · exact ⟨1, by simp [enumerate, special]⟩
    · refine ⟨2 * (value / 9), ?_⟩
      dsimp [enumerate]
      split <;> omega
    · by_cases first : value = 8
      · exact ⟨0, by simp [enumerate, first]⟩
      refine ⟨2 * (value / 9) + 1, ?_⟩
      dsimp [enumerate]
      split <;> omega
  have infinite : (Set.ofPred good).Infinite :=
    (Set.infinite_range_of_injective increasing.injective).mono
      (Set.range_subset_iff.mpr realized)
  have indexed (index : ℕ) : enumerate index = Nat.nth good index := by
    have same := Nat.nth_comp_of_strictMono (n := index) increasing covers
      (fun finite => (infinite finite).elim)
    rwa [Nat.nth_of_forall (fun other _ => realized other)] at same
  constructor
  · intro index large
    have recurrence : term index = term (index - 2) + 9 := by
      simp only [term, ← indexed]
      dsimp [enumerate]
      split <;> split <;> omega
    exact_mod_cast recurrence
  · intro index large
    rw [term, ← indexed]
    have later : ¬ index - 1 < 2 := by omega
    simp only [enumerate, if_neg later, predicted]
    push_cast
    rcases Nat.even_or_odd index with even | odd
    · rw [even.neg_one_pow]
      have := Nat.even_iff.mp even
      omega
    · rw [odd.neg_one_pow]
      have := Nat.odd_iff.mp odd
      omega

end OMA.R_oeis_a235399_R3
