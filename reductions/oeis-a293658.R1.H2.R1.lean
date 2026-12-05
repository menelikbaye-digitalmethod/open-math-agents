import OMAReductions.R_oeis_a293658_R1
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.List.Rotate
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum

/-! A zero in a multi-digit circular prime yields a nonprime rotation.
The next finite range is also checked. -/
namespace OMA.R_oeis_a293658_R1_H2_R1
open OMA.S_oeis_a293658

private theorem no_zero (n : ℕ) (hn : 5 ≤ n) (hp : IsCircularPrime n) :
    0 ∉ Nat.digits 5 n := by
  intro hzero
  let digits := Nat.digits 5 n
  have hl : 2 ≤ digits.length := by
    have hb := Nat.lt_base_pow_length_digits (m := n) (by decide : 1 < 5)
    change n < 5 ^ digits.length at hb
    by_contra hh
    have hpow : 5 ^ digits.length ≤ 5 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at hpow
    omega
  obtain ⟨i, hi, hij⟩ := List.getElem_of_mem hzero
  have hhead := List.head?_rotate hi
  rw [List.getElem?_eq_getElem hi, hij] at hhead
  change (digits.rotate i).head? = some 0 at hhead
  have hrot : 5 ∣ Nat.ofDigits 5 (digits.rotate i) := by
    cases hr : digits.rotate i with
    | nil => simp [hr] at hhead
    | cons d l =>
      have hd : d = 0 := by simpa only [hr,List.head?_cons,Option.some.injEq] using hhead
      rw [hd,Nat.ofDigits_cons,zero_add]
      exact dvd_mul_right 5 _
  have h5 : Nat.ofDigits 5 (digits.rotate i) = 5 := by
    have hp' := hp i
    change (Nat.ofDigits 5 (digits.rotate i)).Prime at hp'
    rcases hp'.eq_one_or_self_of_dvd 5 hrot with h | h
    · omega
    · exact h.symm
  let padded := [0,1] ++ List.replicate (digits.length-2) 0
  have hall : digits.rotate i = padded := by
    apply Nat.ofDigits_inj_of_len_eq (by decide : 1 < 5)
    · simp [padded]; omega
    · intro x hx
      exact Nat.digits_lt_base (by decide) (List.mem_rotate.mp hx)
    · intro x hx
      have hx0 : x = 0 ∨ x = 1 := by
        rcases List.mem_append.mp hx with h | h
        · simpa using h
        · exact Or.inl (List.eq_of_mem_replicate h)
      omega
    · rw [h5]
      simp only [padded,Nat.ofDigits_append_replicate_zero]
      decide
  have h1 : Nat.ofDigits 5 (digits.rotate (i+1)) = 1 := by
    rw [← List.rotate_rotate, hall]
    simp [padded,List.rotate_cons_succ,Nat.ofDigits_cons,Nat.ofDigits_append,Nat.ofDigits_replicate_zero]
  have hprime := hp (i+1)
  change (Nat.ofDigits 5 (digits.rotate (i+1))).Prime at hprime
  rw [h1] at hprime
  exact Nat.not_prime_one hprime

private theorem batch (start : ℕ) (records : Array (ℕ × ℕ))
    (valid : ∀ j : Fin 64,
      let entry := records[j.val]!
      let v := Nat.ofDigits 5 ((Nat.digits 5 (start + j.val)).rotate entry.1)
      1 < entry.2 ∧ entry.2 < v ∧ v % entry.2 = 0)
    (i : Fin 64) : ¬ IsCircularPrime (start + i.val) := by
  intro h
  obtain ⟨hlo, hhi, hmod⟩ := valid i
  rcases (h records[i.val]!.1).eq_one_or_self_of_dvd records[i.val]!.2
      (Nat.dvd_of_mod_eq_zero hmod) with he | he <;> omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem batch0 (i : Fin 64) :
    ¬ IsCircularPrime (3122 + i.val) :=
  batch 3122
    #[(0, 2), (0, 3), (0, 2), (0, 5), (0, 2), (0, 53), (0, 2), (0, 3),
      (0, 2), (0, 31), (0, 2), (0, 13), (0, 2), (0, 3), (0, 2), (1, 13),
      (0, 2), (0, 43), (0, 2), (0, 3), (0, 2), (0, 7), (0, 2), (0, 5),
      (0, 2), (0, 3), (0, 2), (0, 47), (0, 2), (0, 23), (0, 2), (0, 3),
      (0, 2), (0, 5), (0, 2), (0, 7), (0, 2), (0, 3), (0, 2), (0, 29),
      (0, 2), (2, 37), (0, 2), (0, 3), (0, 2), (2, 13), (0, 2), (1, 23),
      (0, 2), (0, 3), (0, 2), (0, 19), (0, 2), (0, 5), (0, 2), (0, 3),
      (0, 2), (0, 11), (0, 2), (3, 5), (0, 2), (0, 3), (0, 2), (0, 5)]
    (by decide +kernel) i

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem batch1 (i : Fin 64) :
    ¬ IsCircularPrime (3186 + i.val) :=
  batch 3186
    #[(0, 2), (1, 71), (0, 2), (0, 3), (0, 2), (1, 53), (0, 2), (0, 31),
      (0, 2), (0, 3), (0, 2), (0, 23), (0, 2), (0, 7), (0, 2), (0, 3),
      (0, 2), (1, 5), (0, 2), (0, 5), (0, 2), (0, 3), (0, 2), (1, 17),
      (0, 2), (0, 13), (0, 2), (0, 3), (0, 2), (0, 5), (0, 2), (1, 61),
      (0, 2), (0, 3), (0, 2), (2, 29), (0, 2), (0, 11), (0, 2), (0, 3),
      (0, 2), (0, 7), (0, 2), (1, 5), (0, 2), (0, 3), (0, 2), (0, 53),
      (0, 2), (0, 5), (0, 2), (0, 3), (0, 2), (0, 41), (0, 2), (0, 7),
      (0, 2), (0, 3), (0, 2), (0, 5), (0, 2), (0, 17), (0, 2), (0, 3)]
    (by decide +kernel) i

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem batch2 (i : Fin 64) :
    ¬ IsCircularPrime (3250 + i.val) :=
  batch 3250
    #[(0, 2), (1, 5), (0, 2), (1, 5), (0, 2), (0, 3), (0, 2), (1, 67),
      (0, 2), (2, 5), (0, 2), (0, 3), (0, 2), (0, 13), (0, 2), (0, 5),
      (0, 2), (0, 3), (0, 2), (0, 7), (0, 2), (2, 5), (0, 2), (0, 3),
      (0, 2), (0, 5), (0, 2), (0, 29), (0, 2), (0, 3), (0, 2), (0, 17),
      (0, 2), (0, 7), (0, 2), (0, 3), (0, 2), (0, 19), (0, 2), (0, 11),
      (0, 2), (0, 3), (0, 2), (0, 37), (0, 2), (0, 5), (0, 2), (0, 3),
      (0, 2), (4, 5), (0, 2), (1, 5), (0, 2), (0, 3), (0, 2), (0, 5),
      (0, 2), (4, 5), (0, 2), (0, 3), (0, 2), (0, 7), (0, 2), (2, 23)]
    (by decide +kernel) i

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem batch3 (i : Fin 64) :
    ¬ IsCircularPrime (3314 + i.val) :=
  batch 3314
    #[(0, 2), (0, 3), (0, 2), (0, 31), (0, 2), (3, 41), (0, 2), (0, 3),
      (0, 2), (2, 89), (0, 2), (0, 5), (0, 2), (0, 3), (0, 2), (1, 5),
      (0, 2), (1, 17), (0, 2), (0, 3), (0, 2), (0, 5), (0, 2), (0, 47),
      (0, 2), (0, 3), (0, 2), (0, 13), (0, 2), (1, 11), (0, 2), (0, 3),
      (0, 2), (1, 11), (0, 2), (0, 17), (0, 2), (0, 3), (0, 2), (0, 7),
      (0, 2), (0, 5), (0, 2), (0, 3), (0, 2), (2, 13), (0, 2), (2, 43),
      (0, 2), (0, 3), (0, 2), (0, 5), (0, 2), (0, 7), (0, 2), (0, 3),
      (0, 2), (1, 29), (0, 2), (1, 13), (0, 2), (0, 3), (0, 2), (0, 11)]
    (by decide +kernel) i

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem batch4 (i : Fin 64) :
    ¬ IsCircularPrime (3378 + i.val) :=
  batch 3378
    #[(0, 2), (0, 31), (0, 2), (0, 3), (0, 2), (0, 17), (0, 2), (0, 5),
      (0, 2), (0, 3), (0, 2), (2, 5), (0, 2), (2, 5), (0, 2), (0, 3),
      (0, 2), (0, 5), (0, 2), (0, 43), (0, 2), (0, 3), (0, 2), (0, 19),
      (0, 2), (0, 41), (0, 2), (0, 3), (0, 2), (1, 29), (0, 2), (0, 7),
      (0, 2), (0, 3), (0, 2), (1, 89), (0, 2), (0, 5), (0, 2), (0, 3),
      (0, 2), (0, 13), (0, 2), (0, 11), (0, 2), (0, 3), (0, 2), (0, 5),
      (0, 2), (0, 23), (0, 2), (0, 3), (0, 2), (0, 47), (0, 2), (2, 11),
      (0, 2), (0, 3), (0, 2), (0, 7), (0, 2), (0, 19), (0, 2), (0, 3)]
    (by decide +kernel) i

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem batch5 (i : Fin 64) :
    ¬ IsCircularPrime (3442 + i.val) :=
  batch 3442
    #[(0, 2), (0, 11), (0, 2), (0, 5), (0, 2), (0, 3), (0, 2), (1, 11),
      (0, 2), (0, 7), (0, 2), (0, 3), (0, 2), (0, 5), (0, 2), (1, 11),
      (0, 2), (0, 3), (0, 2), (1, 11), (0, 2), (4, 5), (0, 2), (0, 3),
      (0, 2), (1, 53), (0, 2), (1, 79), (0, 2), (0, 3), (0, 2), (0, 23),
      (0, 2), (0, 5), (0, 2), (0, 3), (0, 2), (0, 7), (0, 2), (0, 59),
      (0, 2), (0, 3), (0, 2), (0, 5), (0, 2), (0, 11), (0, 2), (0, 3),
      (0, 2), (3, 73), (0, 2), (0, 7), (0, 2), (0, 3), (0, 2), (0, 13),
      (0, 2), (1, 67), (0, 2), (0, 3), (0, 2), (0, 31), (0, 2), (0, 5)]
    (by decide +kernel) i

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem batch6 (i : Fin 64) :
    ¬ IsCircularPrime (3506 + i.val) :=
  batch 3506
    #[(0, 2), (0, 3), (0, 2), (0, 11), (0, 2), (1, 43), (0, 2), (0, 3),
      (0, 2), (0, 5), (0, 2), (1, 17), (0, 2), (0, 3), (0, 2), (0, 7),
      (0, 2), (0, 13), (0, 2), (0, 3), (0, 2), (1, 5), (0, 2), (1, 5),
      (0, 2), (0, 3), (0, 2), (1, 17), (0, 2), (0, 5), (0, 2), (0, 3),
      (0, 2), (1, 47), (0, 2), (4, 5), (0, 2), (0, 3), (0, 2), (0, 5),
      (0, 2), (2, 29), (0, 2), (0, 3), (0, 2), (0, 53), (0, 2), (0, 11),
      (0, 2), (0, 3), (0, 2), (3, 23), (0, 2), (1, 11), (0, 2), (0, 3),
      (0, 2), (0, 7), (0, 2), (0, 5), (0, 2), (0, 3), (0, 2), (0, 43)]
    (by decide +kernel) i

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem batch7 (i : Fin 64) :
    ¬ IsCircularPrime (3570 + i.val) :=
  batch 3570
    #[(0, 2), (1, 11), (0, 2), (0, 3), (0, 2), (0, 5), (0, 2), (0, 7),
      (0, 2), (0, 3), (0, 2), (1, 23), (0, 2), (2, 37), (0, 2), (0, 3),
      (0, 2), (0, 17), (0, 2), (0, 37), (0, 2), (0, 3), (0, 2), (3, 43),
      (0, 2), (0, 5), (0, 2), (0, 3), (0, 2), (0, 59), (0, 2), (0, 13),
      (0, 2), (0, 3), (0, 2), (0, 5), (0, 2), (3, 13), (0, 2), (0, 3),
      (0, 2), (0, 23), (0, 2), (1, 23), (0, 2), (0, 3), (0, 2), (1, 19),
      (0, 2), (0, 7), (0, 2), (0, 3), (0, 2), (3, 73), (0, 2), (0, 5),
      (0, 2), (0, 3), (0, 2), (0, 19), (0, 2), (2, 5), (0, 2), (0, 3)]
    (by decide +kernel) i

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem batch8 (i : Fin 64) :
    ¬ IsCircularPrime (3634 + i.val) :=
  batch 3634
    #[(0, 2), (0, 5), (0, 2), (2, 5), (0, 2), (0, 3), (0, 2), (0, 11),
      (0, 2), (2, 5), (0, 2), (0, 3), (0, 2), (0, 7), (0, 2), (0, 41),
      (0, 2), (0, 3), (0, 2), (0, 13), (0, 2), (0, 5), (0, 2), (0, 3),
      (0, 2), (1, 101), (0, 2), (0, 7), (0, 2), (0, 3), (0, 2), (0, 5),
      (0, 2), (0, 19), (0, 2), (0, 3), (0, 2), (1, 17), (0, 2), (1, 11),
      (0, 2), (0, 3), (0, 2), (1, 5), (0, 2), (0, 13), (0, 2), (0, 3),
      (0, 2), (0, 29), (0, 2), (0, 5), (0, 2), (0, 3), (0, 2), (0, 7),
      (0, 2), (2, 73), (0, 2), (0, 3), (0, 2), (0, 5), (0, 2), (1, 29)]
    (by decide +kernel) i

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem batch9 (i : Fin 64) :
    ¬ IsCircularPrime (3698 + i.val) :=
  batch 3698
    #[(0, 2), (0, 3), (0, 2), (1, 5), (0, 2), (0, 7), (0, 2), (0, 3),
      (0, 2), (0, 11), (0, 2), (2, 23), (0, 2), (0, 3), (0, 2), (0, 47),
      (0, 2), (0, 5), (0, 2), (0, 3), (0, 2), (1, 17), (0, 2), (0, 61),
      (0, 2), (0, 3), (0, 2), (0, 5), (0, 2), (1, 5), (0, 2), (0, 3),
      (0, 2), (0, 7), (0, 2), (1, 29), (0, 2), (0, 3), (0, 2), (0, 37),
      (0, 2), (1, 13), (0, 2), (0, 3), (0, 2), (0, 19), (0, 2), (0, 5),
      (0, 2), (0, 3), (0, 2), (0, 23), (0, 2), (0, 11), (0, 2), (0, 3),
      (0, 2), (0, 5), (0, 2), (0, 13), (0, 2), (0, 3), (0, 2), (2, 5)]
    (by decide +kernel) i

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem batch10 (i : Fin 64) :
    ¬ IsCircularPrime (3762 + i.val) :=
  batch 3762
    #[(0, 2), (0, 53), (0, 2), (0, 3), (0, 2), (1, 47), (0, 2), (1, 29),
      (0, 2), (0, 3), (0, 2), (0, 7), (0, 2), (0, 5), (0, 2), (0, 3),
      (0, 2), (1, 5), (0, 2), (0, 19), (0, 2), (0, 3), (0, 2), (0, 5),
      (0, 2), (0, 7), (0, 2), (0, 3), (0, 2), (0, 17), (0, 2), (2, 13),
      (0, 2), (0, 3), (0, 2), (1, 43), (0, 2), (0, 29), (0, 2), (0, 3),
      (0, 2), (1, 5), (0, 2), (0, 5), (0, 2), (0, 3), (0, 2), (0, 13),
      (0, 2), (0, 37), (0, 2), (0, 3), (0, 2), (0, 5), (0, 2), (0, 11),
      (0, 2), (0, 3), (0, 2), (2, 11), (0, 2), (2, 73), (0, 2), (0, 3)]
    (by decide +kernel) i

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem batch11 (i : Fin 64) :
    ¬ IsCircularPrime (3826 + i.val) :=
  batch 3826
    #[(0, 2), (0, 43), (0, 2), (0, 7), (0, 2), (0, 3), (0, 2), (3, 5),
      (0, 2), (0, 5), (0, 2), (0, 3), (0, 2), (0, 11), (0, 2), (0, 23),
      (0, 2), (0, 3), (0, 2), (0, 5), (0, 2), (3, 5), (0, 2), (0, 3),
      (0, 2), (1, 5), (0, 2), (1, 5), (0, 2), (0, 3), (0, 2), (0, 7),
      (0, 2), (0, 17), (0, 2), (0, 3), (0, 2), (1, 73), (0, 2), (0, 5),
      (0, 2), (0, 3), (0, 2), (0, 53), (0, 2), (0, 7), (0, 2), (0, 3),
      (0, 2), (0, 5), (0, 2), (1, 5), (0, 2), (0, 3), (0, 2), (1, 47),
      (0, 2), (0, 11), (0, 2), (0, 3), (0, 2), (0, 13), (0, 2), (1, 11)]
    (by decide +kernel) i

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem batch12 (i : Fin 64) :
    ¬ IsCircularPrime (3890 + i.val) :=
  batch 3890
    #[(0, 2), (0, 3), (0, 2), (0, 17), (0, 2), (0, 5), (0, 2), (0, 3),
      (0, 2), (0, 7), (0, 2), (0, 47), (0, 2), (0, 3), (0, 2), (0, 5),
      (0, 2), (1, 79), (0, 2), (0, 3), (0, 2), (2, 79), (0, 2), (0, 7),
      (0, 2), (0, 3), (0, 2), (1, 13), (0, 2), (1, 37), (0, 2), (0, 3),
      (0, 2), (2, 11), (0, 2), (0, 5), (0, 2), (0, 3), (0, 2), (1, 5),
      (0, 2), (3, 79), (0, 2), (0, 3), (0, 2), (0, 5), (0, 2), (0, 31),
      (0, 2), (0, 3), (0, 2), (0, 7), (0, 2), (2, 11), (0, 2), (0, 3),
      (0, 2), (3, 11), (0, 2), (0, 11), (0, 2), (0, 3), (0, 2), (0, 59)]
    (by decide +kernel) i

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem batch13 (i : Fin 64) :
    ¬ IsCircularPrime (3954 + i.val) :=
  batch 3954
    #[(0, 2), (0, 5), (0, 2), (0, 3), (0, 2), (0, 37), (0, 2), (0, 17),
      (0, 2), (0, 3), (0, 2), (0, 5), (0, 2), (2, 41), (0, 2), (0, 3),
      (0, 2), (0, 11), (0, 2), (0, 29), (0, 2), (0, 3), (0, 2), (0, 41),
      (0, 2), (0, 23), (0, 2), (0, 3), (0, 2), (0, 7), (0, 2), (0, 5),
      (0, 2), (0, 3), (0, 2), (2, 59), (0, 2), (0, 13), (0, 2), (0, 3),
      (0, 2), (0, 5), (0, 2), (0, 7), (0, 2), (0, 3), (0, 2), (1, 5),
      (0, 2), (1, 5), (0, 2), (0, 3), (0, 2), (1, 11), (0, 2), (0, 19),
      (0, 2), (0, 3), (0, 2), (2, 5), (0, 2), (0, 5), (0, 2), (0, 3)]
    (by decide +kernel) i

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem batch14 (i : Fin 64) :
    ¬ IsCircularPrime (4018 + i.val) :=
  batch 4018
    #[(0, 2), (1, 53), (0, 2), (2, 5), (0, 2), (0, 3), (0, 2), (0, 5),
      (0, 2), (1, 5), (0, 2), (0, 3), (0, 2), (0, 29), (0, 2), (0, 37),
      (0, 2), (0, 3), (0, 2), (0, 11), (0, 2), (0, 7), (0, 2), (0, 3),
      (0, 2), (0, 13), (0, 2), (0, 5), (0, 2), (0, 3), (0, 2), (3, 47),
      (0, 2), (1, 5), (0, 2), (0, 3), (0, 2), (0, 5), (0, 2), (1, 23),
      (0, 2), (0, 3), (0, 2), (0, 31), (0, 2), (0, 17), (0, 2), (0, 3),
      (0, 2), (0, 7), (0, 2), (0, 13), (0, 2), (0, 3), (0, 2), (1, 23),
      (0, 2), (0, 5), (0, 2), (0, 3), (0, 2), (1, 5), (0, 2), (0, 7)]
    (by decide +kernel) i

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem batch15 (i : Fin 64) :
    ¬ IsCircularPrime (4082 + i.val) :=
  batch 4082
    #[(0, 2), (0, 3), (0, 2), (0, 5), (0, 2), (0, 61), (0, 2), (0, 3),
      (0, 2), (3, 11), (0, 2), (2, 101), (0, 2), (0, 3), (0, 2), (0, 17),
      (0, 2), (1, 19), (0, 2), (0, 3), (0, 2), (0, 11), (0, 2), (0, 5),
      (0, 2), (0, 3), (0, 2), (0, 7), (0, 2), (4, 11), (0, 2), (0, 3),
      (0, 2), (0, 5), (0, 2), (0, 23), (0, 2), (0, 3), (0, 2), (0, 13),
      (0, 2), (0, 7), (0, 2), (0, 3), (0, 2), (1, 5), (0, 2), (1, 5),
      (0, 2), (0, 3), (0, 2), (1, 101), (0, 2), (0, 5), (0, 2), (0, 3),
      (0, 2), (2, 5), (0, 2), (0, 41), (0, 2), (0, 3), (0, 2), (0, 5)]
    (by decide +kernel) i

private theorem checked (n : ℕ) (hlo : 3121 < n) (hhi : n ≤ 4145) :
    ¬ IsCircularPrime n := by
  let q := (n-3122)/64
  let j : Fin 64 := ⟨(n-3122)%64,Nat.mod_lt _ (by decide)⟩
  have hq : q < 16 := by dsimp [q]; omega
  have he : n = 3122+64*q+j.val := by dsimp [q,j]; omega
  revert he
  interval_cases q
  · intro he
    exact he.symm ▸ batch0 j
  · intro he
    exact he.symm ▸ batch1 j
  · intro he
    exact he.symm ▸ batch2 j
  · intro he
    exact he.symm ▸ batch3 j
  · intro he
    exact he.symm ▸ batch4 j
  · intro he
    exact he.symm ▸ batch5 j
  · intro he
    exact he.symm ▸ batch6 j
  · intro he
    exact he.symm ▸ batch7 j
  · intro he
    exact he.symm ▸ batch8 j
  · intro he
    exact he.symm ▸ batch9 j
  · intro he
    exact he.symm ▸ batch10 j
  · intro he
    exact he.symm ▸ batch11 j
  · intro he
    exact he.symm ▸ batch12 j
  · intro he
    exact he.symm ▸ batch13 j
  · intro he
    exact he.symm ▸ batch14 j
  · intro he
    exact he.symm ▸ batch15 j

/-- The remaining zero-free representations with an even digit length. -/
def H1 : Prop := ∀ n : ℕ, 4145 < n → IsCircularPrime n → ¬ HasEqualDigits n →
    0 ∉ Nat.digits 5 n → Even (Nat.digits 5 n).length → n ≤ 3121

/-- The remaining zero-free representations with an odd digit length. -/
def H2 : Prop := ∀ n : ℕ, 4145 < n → IsCircularPrime n → ¬ HasEqualDigits n →
    0 ∉ Nat.digits 5 n → Odd (Nat.digits 5 n).length → n ≤ 3121

theorem main : H1 → H2 → OMA.R_oeis_a293658_R1.H2 := by
  intro he ho n hn
  obtain ⟨hp,hd⟩ := hn
  by_cases hb : n ≤ 3121
  · exact hb
  by_cases h : n ≤ 4145
  · exact False.elim (checked n (by omega) h hp)
  have hz := no_zero n (by omega) hp
  rcases Nat.even_or_odd (Nat.digits 5 n).length with hlen | hlen
  · exact he n (by omega) hp hd hz hlen
  · exact ho n (by omega) hp hd hz hlen

end OMA.R_oeis_a293658_R1_H2_R1


