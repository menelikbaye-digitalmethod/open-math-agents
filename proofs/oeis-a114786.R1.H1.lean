import OMAReductions.R_oeis_a114786_R1
import Mathlib

namespace OMA.A114786Certificate

/-! The bounded range uses witnesses for the number of initial 4s. Large
entries use Lucas certificates with verified prime factors. -/

private def powMod (a m : ℕ) : ℕ → ℕ :=
  Nat.binaryRec (1 % m) fun b _ r =>
    let square := r * r % m
    if b then square * a % m else square

private theorem powMod_eq (a m e : ℕ) : powMod a m e = a ^ e % m := by
  induction e using Nat.binaryRec' with
  | zero => simp [powMod]
  | bit b n hb ih =>
    unfold powMod at ih ⊢
    rw [Nat.binaryRec_eq b n (Or.inr hb), ih]
    cases b
    · simp only [Nat.bit_false, Bool.false_eq_true, if_false]
      rw [Nat.mul_comm 2 n, pow_mul, pow_two]
      exact (Nat.mul_mod _ _ _).symm
    · simp only [Nat.bit_true, if_true]
      rw [Nat.mul_comm 2 n, pow_succ, pow_mul, pow_two]
      rw [← Nat.mul_mod (a ^ n) (a ^ n) m, Nat.mod_mul_mod]

private theorem powMod_eq_one_iff {a m e : ℕ} (hm : 1 < m) :
    powMod a m e = 1 ↔ (a : ZMod m) ^ e = 1 := by
  rw [powMod_eq, ← Nat.cast_pow]
  simpa only [Nat.cast_one, Nat.mod_eq_of_lt hm] using
    (ZMod.natCast_eq_natCast_iff' (a ^ e) 1 m).symm

private structure Certificate where
  prime : ℕ
  generator : ℕ
  factors : List ℕ

private def check (c : Certificate) (verified : List ℕ) : Bool :=
  decide (1 < c.prime) && decide (c.factors.prod = c.prime - 1) &&
    (c.factors.all (fun q => verified.contains q)) &&
    decide (powMod c.generator c.prime (c.prime - 1) = 1) &&
    c.factors.all (fun q => decide (powMod c.generator c.prime ((c.prime - 1) / q) ≠ 1))

private theorem check_sound {verified : List ℕ} (hv : ∀ p ∈ verified, Nat.Prime p)
    {c : Certificate} (h : check c verified = true) : c.prime.Prime := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_eq_mem] at h
  obtain ⟨⟨⟨⟨hp, hprod⟩, hknown⟩, hg⟩, horder⟩ := h
  apply lucas_primality c.prime (c.generator : ZMod c.prime) ((powMod_eq_one_iff hp).mp hg)
  intro q hq hd
  rw [← hprod] at hd
  have hqmem := mem_list_primes_of_dvd_prod hq.prime
    (fun r hr => (hv r (hknown r hr)).prime) hd
  exact fun heq => horder q hqmem ((powMod_eq_one_iff hp).mpr heq)

private theorem prime2 : Nat.Prime 2 := by norm_num
private theorem prime3 : Nat.Prime 3 := by norm_num
private theorem prime5 : Nat.Prime 5 := by norm_num
private theorem prime7 : Nat.Prime 7 := by norm_num
private theorem prime11 : Nat.Prime 11 := by norm_num
private theorem prime13 : Nat.Prime 13 := by norm_num
private theorem prime17 : Nat.Prime 17 := by norm_num
private theorem prime19 : Nat.Prime 19 := by norm_num
private theorem prime23 : Nat.Prime 23 := by norm_num
private theorem prime29 : Nat.Prime 29 := by norm_num
private theorem prime31 : Nat.Prime 31 := by norm_num
private theorem prime37 : Nat.Prime 37 := by norm_num
private theorem prime41 : Nat.Prime 41 := by norm_num
private theorem prime43 : Nat.Prime 43 := by norm_num
private theorem prime47 : Nat.Prime 47 := by norm_num
private theorem prime53 : Nat.Prime 53 := by norm_num
private theorem prime59 : Nat.Prime 59 := by norm_num
private theorem prime61 : Nat.Prime 61 := by norm_num
private theorem prime67 : Nat.Prime 67 := by norm_num
private theorem prime71 : Nat.Prime 71 := by norm_num
private theorem prime73 : Nat.Prime 73 := by norm_num
private theorem prime83 : Nat.Prime 83 := by norm_num
private theorem prime89 : Nat.Prime 89 := by norm_num
private theorem prime97 : Nat.Prime 97 := by norm_num
private theorem prime101 : Nat.Prime 101 := by norm_num
private theorem prime107 : Nat.Prime 107 := by norm_num
private theorem prime127 : Nat.Prime 127 := by norm_num
private theorem prime131 : Nat.Prime 131 := by norm_num
private theorem prime137 : Nat.Prime 137 := by norm_num
private theorem prime139 : Nat.Prime 139 := by norm_num
private theorem prime149 : Nat.Prime 149 := by norm_num
private theorem prime151 : Nat.Prime 151 := by norm_num
private theorem prime157 : Nat.Prime 157 := by norm_num
private theorem prime163 : Nat.Prime 163 := by norm_num
private theorem prime167 : Nat.Prime 167 := by norm_num
private theorem prime173 : Nat.Prime 173 := by norm_num
private theorem prime179 : Nat.Prime 179 := by norm_num
private theorem prime181 : Nat.Prime 181 := by norm_num
private theorem prime193 : Nat.Prime 193 := by norm_num
private theorem prime199 : Nat.Prime 199 := by norm_num
private theorem prime223 : Nat.Prime 223 := by norm_num
private theorem prime229 : Nat.Prime 229 := by norm_num
private theorem prime233 : Nat.Prime 233 := by norm_num
private theorem prime263 : Nat.Prime 263 := by norm_num
private theorem prime281 : Nat.Prime 281 := by norm_num
private theorem prime283 : Nat.Prime 283 := by norm_num
private theorem prime311 : Nat.Prime 311 := by norm_num
private theorem prime313 : Nat.Prime 313 := by norm_num
private theorem prime317 : Nat.Prime 317 := by norm_num
private theorem prime331 : Nat.Prime 331 := by norm_num
private theorem prime337 : Nat.Prime 337 := by norm_num
private theorem prime347 : Nat.Prime 347 := by norm_num
private theorem prime359 : Nat.Prime 359 := by norm_num
private theorem prime379 : Nat.Prime 379 := by norm_num
private theorem prime397 : Nat.Prime 397 := by norm_num
private theorem prime401 : Nat.Prime 401 := by norm_num
private theorem prime431 : Nat.Prime 431 := by norm_num
private theorem prime443 : Nat.Prime 443 := by norm_num
private theorem prime463 : Nat.Prime 463 := by norm_num
private theorem prime467 : Nat.Prime 467 := by norm_num
private theorem prime557 : Nat.Prime 557 := by norm_num
private theorem prime587 : Nat.Prime 587 := by norm_num
private theorem prime601 : Nat.Prime 601 := by norm_num
private theorem prime619 : Nat.Prime 619 := by norm_num
private theorem prime647 : Nat.Prime 647 := by norm_num
private theorem prime659 : Nat.Prime 659 := by norm_num
private theorem prime673 : Nat.Prime 673 := by norm_num
private theorem prime677 : Nat.Prime 677 := by norm_num
private theorem prime683 : Nat.Prime 683 := by norm_num
private theorem prime733 : Nat.Prime 733 := by norm_num
private theorem prime751 : Nat.Prime 751 := by norm_num
private theorem prime787 : Nat.Prime 787 := by norm_num
private theorem prime839 : Nat.Prime 839 := by norm_num
private theorem prime857 : Nat.Prime 857 := by norm_num
private theorem prime907 : Nat.Prime 907 := by norm_num
private theorem prime1049 : Nat.Prime 1049 := by norm_num
private theorem prime1051 : Nat.Prime 1051 := by norm_num
private theorem prime1091 : Nat.Prime 1091 := by norm_num
private theorem prime1181 : Nat.Prime 1181 := by norm_num
private theorem prime1187 : Nat.Prime 1187 := by norm_num
private theorem prime1193 : Nat.Prime 1193 := by norm_num
private theorem prime1361 : Nat.Prime 1361 := by norm_num
private theorem prime1367 : Nat.Prime 1367 := by norm_num
private theorem prime1429 : Nat.Prime 1429 := by norm_num
private theorem prime1481 : Nat.Prime 1481 := by norm_num
private theorem prime1489 : Nat.Prime 1489 := by norm_num
private theorem prime1601 : Nat.Prime 1601 := by norm_num
private theorem prime1867 : Nat.Prime 1867 := by norm_num
private theorem prime1997 : Nat.Prime 1997 := by norm_num
private theorem prime2153 : Nat.Prime 2153 := by norm_num
private theorem prime2393 : Nat.Prime 2393 := by norm_num
private theorem prime2621 : Nat.Prime 2621 := by norm_num
private theorem prime2647 : Nat.Prime 2647 := by norm_num
private theorem prime2677 : Nat.Prime 2677 := by norm_num
private theorem prime2741 : Nat.Prime 2741 := by norm_num
private theorem prime3181 : Nat.Prime 3181 := by norm_num
private theorem prime3259 : Nat.Prime 3259 := by norm_num
private theorem prime3313 : Nat.Prime 3313 := by norm_num
private theorem prime3581 : Nat.Prime 3581 := by norm_num
private theorem prime3631 : Nat.Prime 3631 := by norm_num
private theorem prime3673 : Nat.Prime 3673 := by norm_num
private theorem prime3851 : Nat.Prime 3851 := by norm_num
private theorem prime3889 : Nat.Prime 3889 := by norm_num
private theorem prime4003 : Nat.Prime 4003 := by norm_num
private theorem prime4481 : Nat.Prime 4481 := by norm_num
private theorem prime4493 : Nat.Prime 4493 := by norm_num
private theorem prime5279 : Nat.Prime 5279 := by norm_num
private theorem prime5387 : Nat.Prime 5387 := by norm_num
private theorem prime5503 : Nat.Prime 5503 := by norm_num
private theorem prime5869 : Nat.Prime 5869 := by norm_num
private theorem prime6277 : Nat.Prime 6277 := by norm_num
private theorem prime6659 : Nat.Prime 6659 := by norm_num
private theorem prime6689 : Nat.Prime 6689 := by norm_num
private theorem prime6823 : Nat.Prime 6823 := by norm_num
private theorem prime7937 : Nat.Prime 7937 := by norm_num
private theorem prime8123 : Nat.Prime 8123 := by norm_num
private theorem prime8429 : Nat.Prime 8429 := by norm_num
private theorem prime8867 : Nat.Prime 8867 := by norm_num
private theorem prime9277 : Nat.Prime 9277 := by norm_num
private theorem prime9341 : Nat.Prime 9341 := by norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime10709 : Nat.Prime 10709 := by
  apply check_sound (c := ⟨10709, 2, [2, 2, 2677]⟩) (verified := [2, 2677])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime2677
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime10831 : Nat.Prime 10831 := by
  apply check_sound (c := ⟨10831, 7, [2, 3, 5, 19, 19]⟩) (verified := [2, 3, 5, 19])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime19
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime11197 : Nat.Prime 11197 := by
  apply check_sound (c := ⟨11197, 2, [2, 2, 3, 3, 311]⟩) (verified := [2, 3, 311])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime311
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime12041 : Nat.Prime 12041 := by
  apply check_sound (c := ⟨12041, 3, [2, 2, 2, 5, 7, 43]⟩) (verified := [2, 5, 7, 43])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime7
    · exact prime43
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime12401 : Nat.Prime 12401 := by
  apply check_sound (c := ⟨12401, 3, [2, 2, 2, 2, 5, 5, 31]⟩) (verified := [2, 5, 31])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime31
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime15727 : Nat.Prime 15727 := by
  apply check_sound (c := ⟨15727, 3, [2, 3, 2621]⟩) (verified := [2, 3, 2621])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime2621
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime16103 : Nat.Prime 16103 := by
  apply check_sound (c := ⟨16103, 5, [2, 83, 97]⟩) (verified := [2, 83, 97])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime83
    · exact prime97
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime19087 : Nat.Prime 19087 := by
  apply check_sound (c := ⟨19087, 19, [2, 3, 3181]⟩) (verified := [2, 3, 3181])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime3181
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime21419 : Nat.Prime 21419 := by
  apply check_sound (c := ⟨21419, 2, [2, 10709]⟩) (verified := [2, 10709])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime10709
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime21601 : Nat.Prime 21601 := by
  apply check_sound (c := ⟨21601, 7, [2, 2, 2, 2, 2, 3, 3, 3, 5, 5]⟩) (verified := [2, 3, 5])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime21727 : Nat.Prime 21727 := by
  apply check_sound (c := ⟨21727, 3, [2, 3, 3, 17, 71]⟩) (verified := [2, 3, 17, 71])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime17
    · exact prime71
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime22777 : Nat.Prime 22777 := by
  apply check_sound (c := ⟨22777, 7, [2, 2, 2, 3, 13, 73]⟩) (verified := [2, 3, 13, 73])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime13
    · exact prime73
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime22877 : Nat.Prime 22877 := by
  apply check_sound (c := ⟨22877, 2, [2, 2, 7, 19, 43]⟩) (verified := [2, 7, 19, 43])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime19
    · exact prime43
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime31253 : Nat.Prime 31253 := by
  apply check_sound (c := ⟨31253, 2, [2, 2, 13, 601]⟩) (verified := [2, 13, 601])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime13
    · exact prime601
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime44059 : Nat.Prime 44059 := by
  apply check_sound (c := ⟨44059, 2, [2, 3, 7, 1049]⟩) (verified := [2, 3, 7, 1049])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime1049
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime44839 : Nat.Prime 44839 := by
  apply check_sound (c := ⟨44839, 6, [2, 3, 3, 47, 53]⟩) (verified := [2, 3, 47, 53])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime47
    · exact prime53
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime47501 : Nat.Prime 47501 := by
  apply check_sound (c := ⟨47501, 3, [2, 2, 5, 5, 5, 5, 19]⟩) (verified := [2, 5, 19])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime19
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime58913 : Nat.Prime 58913 := by
  apply check_sound (c := ⟨58913, 3, [2, 2, 2, 2, 2, 7, 263]⟩) (verified := [2, 7, 263])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime263
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime62081 : Nat.Prime 62081 := by
  apply check_sound (c := ⟨62081, 6, [2, 2, 2, 2, 2, 2, 2, 5, 97]⟩) (verified := [2, 5, 97])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime97
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime62507 : Nat.Prime 62507 := by
  apply check_sound (c := ⟨62507, 2, [2, 31253]⟩) (verified := [2, 31253])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime31253
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime62903 : Nat.Prime 62903 := by
  apply check_sound (c := ⟨62903, 5, [2, 7, 4493]⟩) (verified := [2, 7, 4493])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime4493
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime63853 : Nat.Prime 63853 := by
  apply check_sound (c := ⟨63853, 2, [2, 2, 3, 17, 313]⟩) (verified := [2, 3, 17, 313])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime17
    · exact prime313
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime64591 : Nat.Prime 64591 := by
  apply check_sound (c := ⟨64591, 3, [2, 3, 5, 2153]⟩) (verified := [2, 3, 5, 2153])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime2153
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime66137 : Nat.Prime 66137 := by
  apply check_sound (c := ⟨66137, 3, [2, 2, 2, 7, 1181]⟩) (verified := [2, 7, 1181])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime1181
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime70937 : Nat.Prime 70937 := by
  apply check_sound (c := ⟨70937, 3, [2, 2, 2, 8867]⟩) (verified := [2, 8867])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime8867
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime74051 : Nat.Prime 74051 := by
  apply check_sound (c := ⟨74051, 6, [2, 5, 5, 1481]⟩) (verified := [2, 5, 1481])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime1481
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime74821 : Nat.Prime 74821 := by
  apply check_sound (c := ⟨74821, 6, [2, 2, 3, 5, 29, 43]⟩) (verified := [2, 3, 5, 29, 43])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime29
    · exact prime43
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime95003 : Nat.Prime 95003 := by
  apply check_sound (c := ⟨95003, 2, [2, 47501]⟩) (verified := [2, 47501])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime47501
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime111043 : Nat.Prime 111043 := by
  apply check_sound (c := ⟨111043, 2, [2, 3, 3, 31, 199]⟩) (verified := [2, 3, 31, 199])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime31
    · exact prime199
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime116959 : Nat.Prime 116959 := by
  apply check_sound (c := ⟨116959, 3, [2, 3, 101, 193]⟩) (verified := [2, 3, 101, 193])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime101
    · exact prime193
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime134639 : Nat.Prime 134639 := by
  apply check_sound (c := ⟨134639, 13, [2, 7, 59, 163]⟩) (verified := [2, 7, 59, 163])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime59
    · exact prime163
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime166987 : Nat.Prime 166987 := by
  apply check_sound (c := ⟨166987, 3, [2, 3, 3, 9277]⟩) (verified := [2, 3, 9277])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime9277
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime174703 : Nat.Prime 174703 := by
  apply check_sound (c := ⟨174703, 3, [2, 3, 11, 2647]⟩) (verified := [2, 3, 11, 2647])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime11
    · exact prime2647
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime176237 : Nat.Prime 176237 := by
  apply check_sound (c := ⟨176237, 2, [2, 2, 44059]⟩) (verified := [2, 44059])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime44059
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime180907 : Nat.Prime 180907 := by
  apply check_sound (c := ⟨180907, 12, [2, 3, 11, 2741]⟩) (verified := [2, 3, 11, 2741])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime11
    · exact prime2741
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime217681 : Nat.Prime 217681 := by
  apply check_sound (c := ⟨217681, 22, [2, 2, 2, 2, 3, 5, 907]⟩) (verified := [2, 3, 5, 907])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime907
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime224449 : Nat.Prime 224449 := by
  apply check_sound (c := ⟨224449, 19, [2, 2, 2, 2, 2, 2, 3, 7, 167]⟩) (verified := [2, 3, 7, 167])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime167
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime224467 : Nat.Prime 224467 := by
  apply check_sound (c := ⟨224467, 2, [2, 3, 11, 19, 179]⟩) (verified := [2, 3, 11, 19, 179])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime11
    · exact prime19
    · exact prime179
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime232207 : Nat.Prime 232207 := by
  apply check_sound (c := ⟨232207, 3, [2, 3, 13, 13, 229]⟩) (verified := [2, 3, 13, 229])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime13
    · exact prime229
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime248021 : Nat.Prime 248021 := by
  apply check_sound (c := ⟨248021, 2, [2, 2, 5, 12401]⟩) (verified := [2, 5, 12401])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime12401
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime259213 : Nat.Prime 259213 := by
  apply check_sound (c := ⟨259213, 2, [2, 2, 3, 21601]⟩) (verified := [2, 3, 21601])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime21601
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime269351 : Nat.Prime 269351 := by
  apply check_sound (c := ⟨269351, 11, [2, 5, 5, 5387]⟩) (verified := [2, 5, 5387])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime5387
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime277493 : Nat.Prime 277493 := by
  apply check_sound (c := ⟨277493, 2, [2, 2, 173, 401]⟩) (verified := [2, 173, 401])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime173
    · exact prime401
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime311533 : Nat.Prime 311533 := by
  apply check_sound (c := ⟨311533, 23, [2, 2, 3, 13, 1997]⟩) (verified := [2, 3, 13, 1997])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime13
    · exact prime1997
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime375043 : Nat.Prime 375043 := by
  apply check_sound (c := ⟨375043, 3, [2, 3, 62507]⟩) (verified := [2, 3, 62507])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime62507
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime403369 : Nat.Prime 403369 := by
  apply check_sound (c := ⟨403369, 11, [2, 2, 2, 3, 7, 7, 7, 7, 7]⟩) (verified := [2, 3, 7])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime444109 : Nat.Prime 444109 := by
  apply check_sound (c := ⟨444109, 10, [2, 2, 3, 7, 17, 311]⟩) (verified := [2, 3, 7, 17, 311])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime17
    · exact prime311
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime444113 : Nat.Prime 444113 := by
  apply check_sound (c := ⟨444113, 3, [2, 2, 2, 2, 41, 677]⟩) (verified := [2, 41, 677])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime41
    · exact prime677
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime444151 : Nat.Prime 444151 := by
  apply check_sound (c := ⟨444151, 3, [2, 3, 3, 3, 5, 5, 7, 47]⟩) (verified := [2, 3, 5, 7, 47])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime7
    · exact prime47
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime444167 : Nat.Prime 444167 := by
  apply check_sound (c := ⟨444167, 5, [2, 337, 659]⟩) (verified := [2, 337, 659])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime337
    · exact prime659
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime444173 : Nat.Prime 444173 := by
  apply check_sound (c := ⟨444173, 2, [2, 2, 111043]⟩) (verified := [2, 111043])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime111043
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime444181 : Nat.Prime 444181 := by
  apply check_sound (c := ⟨444181, 2, [2, 2, 3, 5, 11, 673]⟩) (verified := [2, 3, 5, 11, 673])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime11
    · exact prime673
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime444307 : Nat.Prime 444307 := by
  apply check_sound (c := ⟨444307, 3, [2, 3, 74051]⟩) (verified := [2, 3, 74051])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime74051
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime444347 : Nat.Prime 444347 := by
  apply check_sound (c := ⟨444347, 2, [2, 7, 17, 1867]⟩) (verified := [2, 7, 17, 1867])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime17
    · exact prime1867
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime444401 : Nat.Prime 444401 := by
  apply check_sound (c := ⟨444401, 3, [2, 2, 2, 2, 5, 5, 11, 101]⟩) (verified := [2, 5, 11, 101])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime11
    · exact prime101
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime444443 : Nat.Prime 444443 := by
  apply check_sound (c := ⟨444443, 2, [2, 359, 619]⟩) (verified := [2, 359, 619])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime359
    · exact prime619
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime444461 : Nat.Prime 444461 := by
  apply check_sound (c := ⟨444461, 2, [2, 2, 5, 71, 313]⟩) (verified := [2, 5, 71, 313])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime71
    · exact prime313
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime444473 : Nat.Prime 444473 := by
  apply check_sound (c := ⟨444473, 3, [2, 2, 2, 7, 7937]⟩) (verified := [2, 7, 7937])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime7937
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime444487 : Nat.Prime 444487 := by
  apply check_sound (c := ⟨444487, 3, [2, 3, 7, 19, 557]⟩) (verified := [2, 3, 7, 19, 557])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime19
    · exact prime557
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime448927 : Nat.Prime 448927 := by
  apply check_sound (c := ⟨448927, 3, [2, 3, 74821]⟩) (verified := [2, 3, 74821])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime74821
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime466033 : Nat.Prime 466033 := by
  apply check_sound (c := ⟨466033, 5, [2, 2, 2, 2, 3, 7, 19, 73]⟩) (verified := [2, 3, 7, 19, 73])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime19
    · exact prime73
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime469823 : Nat.Prime 469823 := by
  apply check_sound (c := ⟨469823, 5, [2, 61, 3851]⟩) (verified := [2, 61, 3851])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime61
    · exact prime3851
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime505051 : Nat.Prime 505051 := by
  apply check_sound (c := ⟨505051, 2, [2, 3, 5, 5, 7, 13, 37]⟩) (verified := [2, 3, 5, 7, 13, 37])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime7
    · exact prime13
    · exact prime37
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime529097 : Nat.Prime 529097 := by
  apply check_sound (c := ⟨529097, 3, [2, 2, 2, 66137]⟩) (verified := [2, 66137])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime66137
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime660067 : Nat.Prime 660067 := by
  apply check_sound (c := ⟨660067, 2, [2, 3, 11, 73, 137]⟩) (verified := [2, 3, 11, 73, 137])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime11
    · exact prime73
    · exact prime137
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime682333 : Nat.Prime 682333 := by
  apply check_sound (c := ⟨682333, 5, [2, 2, 3, 7, 8123]⟩) (verified := [2, 3, 7, 8123])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime8123
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime963173 : Nat.Prime 963173 := by
  apply check_sound (c := ⟨963173, 3, [2, 2, 7, 41, 839]⟩) (verified := [2, 7, 41, 839])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime41
    · exact prime839
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime981199 : Nat.Prime 981199 := by
  apply check_sound (c := ⟨981199, 3, [2, 3, 3, 19, 19, 151]⟩) (verified := [2, 3, 19, 151])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime19
    · exact prime151
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime1169591 : Nat.Prime 1169591 := by
  apply check_sound (c := ⟨1169591, 11, [2, 5, 116959]⟩) (verified := [2, 5, 116959])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime116959
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime1306087 : Nat.Prime 1306087 := by
  apply check_sound (c := ⟨1306087, 3, [2, 3, 217681]⟩) (verified := [2, 3, 217681])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime217681
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime1481477 : Nat.Prime 1481477 := by
  apply check_sound (c := ⟨1481477, 3, [2, 2, 23, 16103]⟩) (verified := [2, 23, 16103])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime23
    · exact prime16103
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime2249141 : Nat.Prime 2249141 := by
  apply check_sound (c := ⟨2249141, 2, [2, 2, 5, 107, 1051]⟩) (verified := [2, 5, 107, 1051])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime107
    · exact prime1051
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime2306587 : Nat.Prime 2306587 := by
  apply check_sound (c := ⟨2306587, 3, [2, 3, 31, 12401]⟩) (verified := [2, 3, 31, 12401])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime31
    · exact prime12401
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime2321159 : Nat.Prime 2321159 := by
  apply check_sound (c := ⟨2321159, 7, [2, 7, 37, 4481]⟩) (verified := [2, 7, 37, 4481])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime37
    · exact prime4481
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime2543621 : Nat.Prime 2543621 := by
  apply check_sound (c := ⟨2543621, 2, [2, 2, 5, 89, 1429]⟩) (verified := [2, 5, 89, 1429])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime89
    · exact prime1429
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime2544343 : Nat.Prime 2544343 := by
  apply check_sound (c := ⟨2544343, 3, [2, 3, 37, 73, 157]⟩) (verified := [2, 3, 37, 73, 157])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime37
    · exact prime73
    · exact prime157
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime4444331 : Nat.Prime 4444331 := by
  apply check_sound (c := ⟨4444331, 2, [2, 5, 11, 11, 3673]⟩) (verified := [2, 5, 11, 3673])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime11
    · exact prime3673
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime4444471 : Nat.Prime 4444471 := by
  apply check_sound (c := ⟨4444471, 6, [2, 3, 3, 3, 3, 3, 5, 31, 59]⟩) (verified := [2, 3, 5, 31, 59])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime31
    · exact prime59
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime4498283 : Nat.Prime 4498283 := by
  apply check_sound (c := ⟨4498283, 2, [2, 2249141]⟩) (verified := [2, 2249141])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime2249141
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime6433103 : Nat.Prime 6433103 := by
  apply check_sound (c := ⟨6433103, 5, [2, 13, 181, 1367]⟩) (verified := [2, 13, 181, 1367])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime13
    · exact prime181
    · exact prime1367
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime7331537 : Nat.Prime 7331537 := by
  apply check_sound (c := ⟨7331537, 3, [2, 2, 2, 2, 73, 6277]⟩) (verified := [2, 73, 6277])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime73
    · exact prime6277
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime8996567 : Nat.Prime 8996567 := by
  apply check_sound (c := ⟨8996567, 5, [2, 4498283]⟩) (verified := [2, 4498283])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime4498283
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime9001033 : Nat.Prime 9001033 := by
  apply check_sound (c := ⟨9001033, 5, [2, 2, 2, 3, 375043]⟩) (verified := [2, 3, 375043])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime375043
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime10492607 : Nat.Prime 10492607 := by
  apply check_sound (c := ⟨10492607, 5, [2, 29, 180907]⟩) (verified := [2, 29, 180907])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime29
    · exact prime180907
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime13637947 : Nat.Prime 13637947 := by
  apply check_sound (c := ⟨13637947, 2, [2, 3, 7, 29, 11197]⟩) (verified := [2, 3, 7, 29, 11197])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime29
    · exact prime11197
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime15873007 : Nat.Prime 15873007 := by
  apply check_sound (c := ⟨15873007, 3, [2, 3, 59, 44839]⟩) (verified := [2, 3, 59, 44839])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime59
    · exact prime44839
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime17202259 : Nat.Prime 17202259 := by
  apply check_sound (c := ⟨17202259, 2, [2, 3, 3, 19, 179, 281]⟩) (verified := [2, 3, 19, 179, 281])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime19
    · exact prime179
    · exact prime281
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime18569273 : Nat.Prime 18569273 := by
  apply check_sound (c := ⟨18569273, 3, [2, 2, 2, 2321159]⟩) (verified := [2, 2321159])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime2321159
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime21783197 : Nat.Prime 21783197 := by
  apply check_sound (c := ⟨21783197, 2, [2, 2, 19, 443, 647]⟩) (verified := [2, 19, 443, 647])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime19
    · exact prime443
    · exact prime647
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime24691339 : Nat.Prime 24691339 := by
  apply check_sound (c := ⟨24691339, 2, [2, 3, 3, 3, 7, 83, 787]⟩) (verified := [2, 3, 7, 83, 787])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime83
    · exact prime787
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime25870109 : Nat.Prime 25870109 := by
  apply check_sound (c := ⟨25870109, 3, [2, 2, 11, 397, 1481]⟩) (verified := [2, 11, 397, 1481])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime11
    · exact prime397
    · exact prime1481
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime31387319 : Nat.Prime 31387319 := by
  apply check_sound (c := ⟨31387319, 13, [2, 23, 682333]⟩) (verified := [2, 23, 682333])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime23
    · exact prime682333
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime35315257 : Nat.Prime 35315257 := by
  apply check_sound (c := ⟨35315257, 7, [2, 2, 2, 3, 17, 101, 857]⟩) (verified := [2, 3, 17, 101, 857])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime17
    · exact prime101
    · exact prime857
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime37388233 : Nat.Prime 37388233 := by
  apply check_sound (c := ⟨37388233, 10, [2, 2, 2, 3, 3, 7, 31, 2393]⟩) (verified := [2, 3, 7, 31, 2393])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime31
    · exact prime2393
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime44444149 : Nat.Prime 44444149 := by
  apply check_sound (c := ⟨44444149, 2, [2, 2, 3, 7, 529097]⟩) (verified := [2, 3, 7, 529097])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime529097
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime44444311 : Nat.Prime 44444311 := by
  apply check_sound (c := ⟨44444311, 3, [2, 3, 5, 1481477]⟩) (verified := [2, 3, 5, 1481477])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime1481477
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime44444317 : Nat.Prime 44444317 := by
  apply check_sound (c := ⟨44444317, 6, [2, 2, 3, 7, 53, 67, 149]⟩) (verified := [2, 3, 7, 53, 67, 149])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime53
    · exact prime67
    · exact prime149
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime44444459 : Nat.Prime 44444459 := by
  apply check_sound (c := ⟨44444459, 2, [2, 19, 1169591]⟩) (verified := [2, 19, 1169591])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime19
    · exact prime1169591
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime44444467 : Nat.Prime 44444467 := by
  apply check_sound (c := ⟨44444467, 3, [2, 3, 3, 11, 224467]⟩) (verified := [2, 3, 11, 224467])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime11
    · exact prime224467
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime44444479 : Nat.Prime 44444479 := by
  apply check_sound (c := ⟨44444479, 15, [2, 3, 13, 61, 9341]⟩) (verified := [2, 3, 13, 61, 9341])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime13
    · exact prime61
    · exact prime9341
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime44444489 : Nat.Prime 44444489 := by
  apply check_sound (c := ⟨44444489, 3, [2, 2, 2, 11, 505051]⟩) (verified := [2, 11, 505051])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime11
    · exact prime505051
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime44444503 : Nat.Prime 44444503 := by
  apply check_sound (c := ⟨44444503, 3, [2, 3, 3, 157, 15727]⟩) (verified := [2, 3, 157, 15727])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime157
    · exact prime15727
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime47586263 : Nat.Prime 47586263 := by
  apply check_sound (c := ⟨47586263, 5, [2, 53, 448927]⟩) (verified := [2, 53, 448927])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime53
    · exact prime448927
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime52081507 : Nat.Prime 52081507 := by
  apply check_sound (c := ⟨52081507, 2, [2, 3, 3, 17, 29, 5869]⟩) (verified := [2, 3, 17, 29, 5869])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime17
    · exact prime29
    · exact prime5869
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime54551789 : Nat.Prime 54551789 := by
  apply check_sound (c := ⟨54551789, 2, [2, 2, 13637947]⟩) (verified := [2, 13637947])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime13637947
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime62774639 : Nat.Prime 62774639 := by
  apply check_sound (c := ⟨62774639, 7, [2, 31387319]⟩) (verified := [2, 31387319])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime31387319
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime111111109 : Nat.Prime 111111109 := by
  apply check_sound (c := ⟨111111109, 2, [2, 2, 3, 53, 174703]⟩) (verified := [2, 3, 53, 174703])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime53
    · exact prime174703
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime127555871 : Nat.Prime 127555871 := by
  apply check_sound (c := ⟨127555871, 7, [2, 5, 13, 981199]⟩) (verified := [2, 5, 13, 981199])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime13
    · exact prime981199
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime199381121 : Nat.Prime 199381121 := by
  apply check_sound (c := ⟨199381121, 3, [2, 2, 2, 2, 2, 2, 2, 5, 311533]⟩) (verified := [2, 5, 311533])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime311533
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime275908007 : Nat.Prime 275908007 := by
  apply check_sound (c := ⟨275908007, 5, [2, 11, 19, 660067]⟩) (verified := [2, 11, 19, 660067])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime11
    · exact prime19
    · exact prime660067
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime312489043 : Nat.Prime 312489043 := by
  apply check_sound (c := ⟨312489043, 3, [2, 3, 52081507]⟩) (verified := [2, 3, 52081507])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime52081507
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime317968613 : Nat.Prime 317968613 := by
  apply check_sound (c := ⟨317968613, 2, [2, 2, 13, 17, 31, 41, 283]⟩) (verified := [2, 13, 17, 31, 41, 283])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime13
    · exact prime17
    · exact prime31
    · exact prime41
    · exact prime283
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime370370369 : Nat.Prime 370370369 := by
  apply check_sound (c := ⟨370370369, 3, [2, 2, 2, 2, 2, 2, 29, 431, 463]⟩) (verified := [2, 29, 431, 463])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime29
    · exact prime431
    · exact prime463
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime444444103 : Nat.Prime 444444103 := by
  apply check_sound (c := ⟨444444103, 3, [2, 3, 3, 24691339]⟩) (verified := [2, 3, 24691339])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime24691339
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime444444197 : Nat.Prime 444444197 := by
  apply check_sound (c := ⟨444444197, 2, [2, 2, 7, 15873007]⟩) (verified := [2, 7, 15873007])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime15873007
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime444444199 : Nat.Prime 444444199 := by
  apply check_sound (c := ⟨444444199, 6, [2, 3, 11, 29, 232207]⟩) (verified := [2, 3, 11, 29, 232207])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime11
    · exact prime29
    · exact prime232207
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime444444239 : Nat.Prime 444444239 := by
  apply check_sound (c := ⟨444444239, 7, [2, 7, 19, 71, 101, 233]⟩) (verified := [2, 7, 19, 71, 101, 233])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime19
    · exact prime71
    · exact prime101
    · exact prime233
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime444444251 : Nat.Prime 444444251 := by
  apply check_sound (c := ⟨444444251, 2, [2, 5, 5, 5, 83, 21419]⟩) (verified := [2, 5, 83, 21419])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime83
    · exact prime21419
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime444444313 : Nat.Prime 444444313 := by
  apply check_sound (c := ⟨444444313, 7, [2, 2, 2, 3, 13, 13, 13, 8429]⟩) (verified := [2, 3, 13, 8429])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime13
    · exact prime8429
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime444444437 : Nat.Prime 444444437 := by
  apply check_sound (c := ⟨444444437, 2, [2, 2, 111111109]⟩) (verified := [2, 111111109])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime111111109
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime490769207 : Nat.Prime 490769207 := by
  apply check_sound (c := ⟨490769207, 5, [2, 47, 83, 62903]⟩) (verified := [2, 47, 83, 62903])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime47
    · exact prime83
    · exact prime62903
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime661375661 : Nat.Prime 661375661 := by
  apply check_sound (c := ⟨661375661, 12, [2, 2, 5, 11, 751, 4003]⟩) (verified := [2, 5, 11, 751, 4003])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime11
    · exact prime751
    · exact prime4003
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime1194235901 : Nat.Prime 1194235901 := by
  apply check_sound (c := ⟨1194235901, 3, [2, 2, 5, 5, 11, 13, 23, 3631]⟩) (verified := [2, 5, 11, 13, 23, 3631])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime11
    · exact prime13
    · exact prime23
    · exact prime3631
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime1364611543 : Nat.Prime 1364611543 := by
  apply check_sound (c := ⟨1364611543, 6, [2, 3, 7, 131, 248021]⟩) (verified := [2, 3, 7, 131, 248021])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime131
    · exact prime248021
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime1729662281 : Nat.Prime 1729662281 := by
  apply check_sound (c := ⟨1729662281, 6, [2, 2, 2, 5, 17, 2543621]⟩) (verified := [2, 5, 17, 2543621])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime17
    · exact prime2543621
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime2176842533 : Nat.Prime 2176842533 := by
  apply check_sound (c := ⟨2176842533, 2, [2, 2, 3259, 166987]⟩) (verified := [2, 3259, 166987])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3259
    · exact prime166987
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime2448989353 : Nat.Prime 2448989353 := by
  apply check_sound (c := ⟨2448989353, 5, [2, 2, 2, 3, 3, 193, 176237]⟩) (verified := [2, 3, 193, 176237])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime193
    · exact prime176237
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime2786096783 : Nat.Prime 2786096783 := by
  apply check_sound (c := ⟨2786096783, 5, [2, 7, 7, 17, 467, 3581]⟩) (verified := [2, 7, 17, 467, 3581])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime17
    · exact prime467
    · exact prime3581
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime3459324563 : Nat.Prime 3459324563 := by
  apply check_sound (c := ⟨3459324563, 2, [2, 1729662281]⟩) (verified := [2, 1729662281])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime1729662281
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime4353685067 : Nat.Prime 4353685067 := by
  apply check_sound (c := ⟨4353685067, 2, [2, 2176842533]⟩) (verified := [2, 2176842533])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime2176842533
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime4444444429 : Nat.Prime 4444444429 := by
  apply check_sound (c := ⟨4444444429, 6, [2, 2, 3, 370370369]⟩) (verified := [2, 3, 370370369])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime370370369
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime8816318281 : Nat.Prime 8816318281 := by
  apply check_sound (c := ⟨8816318281, 38, [2, 2, 2, 3, 3, 5, 7, 11, 47, 67, 101]⟩) (verified := [2, 3, 5, 7, 11, 47, 67, 101])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime7
    · exact prime11
    · exact prime47
    · exact prime67
    · exact prime101
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime14693936119 : Nat.Prime 14693936119 := by
  apply check_sound (c := ⟨14693936119, 6, [2, 3, 2448989353]⟩) (verified := [2, 3, 2448989353])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime2448989353
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime38857146101 : Nat.Prime 38857146101 := by
  apply check_sound (c := ⟨38857146101, 10, [2, 2, 5, 5, 53, 7331537]⟩) (verified := [2, 5, 53, 7331537])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime53
    · exact prime7331537
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime44444444413 : Nat.Prime 44444444413 := by
  apply check_sound (c := ⟨44444444413, 2, [2, 2, 3, 59, 62774639]⟩) (verified := [2, 3, 59, 62774639])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime59
    · exact prime62774639
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime47281323877 : Nat.Prime 47281323877 := by
  apply check_sound (c := ⟨47281323877, 2, [2, 2, 3, 31, 6659, 19087]⟩) (verified := [2, 3, 31, 6659, 19087])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime31
    · exact prime6659
    · exact prime19087
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime60633621343 : Nat.Prime 60633621343 := by
  apply check_sound (c := ⟨60633621343, 3, [2, 3, 3, 7, 1193, 403369]⟩) (verified := [2, 3, 7, 1193, 403369])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime1193
    · exact prime403369
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime156732662413 : Nat.Prime 156732662413 := by
  apply check_sound (c := ⟨156732662413, 2, [2, 2, 3, 3, 4353685067]⟩) (verified := [2, 3, 4353685067])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime4353685067
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime176995895023 : Nat.Prime 176995895023 := by
  apply check_sound (c := ⟨176995895023, 3, [2, 3, 3, 263, 37388233]⟩) (verified := [2, 3, 263, 37388233])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime263
    · exact prime37388233
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime221464703407 : Nat.Prime 221464703407 := by
  apply check_sound (c := ⟨221464703407, 3, [2, 3, 89, 163, 2544343]⟩) (verified := [2, 3, 89, 163, 2544343])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime89
    · exact prime163
    · exact prime2544343
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime444444444193 : Nat.Prime 444444444193 := by
  apply check_sound (c := ⟨444444444193, 5, [2, 2, 2, 2, 2, 3, 7, 661375661]⟩) (verified := [2, 3, 7, 661375661])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime661375661
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime747214105609 : Nat.Prime 747214105609 := by
  apply check_sound (c := ⟨747214105609, 14, [2, 2, 2, 3, 3, 3, 3459324563]⟩) (verified := [2, 3, 3459324563])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime3459324563
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime4444444444277 : Nat.Prime 4444444444277 := by
  apply check_sound (c := ⟨4444444444277, 2, [2, 2, 64591, 17202259]⟩) (verified := [2, 64591, 17202259])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime64591
    · exact prime17202259
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime4444444444439 : Nat.Prime 4444444444439 := by
  apply check_sound (c := ⟨4444444444439, 17, [2, 47, 47281323877]⟩) (verified := [2, 47, 47281323877])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime47
    · exact prime47281323877
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime9561604050301 : Nat.Prime 9561604050301 := by
  apply check_sound (c := ⟨9561604050301, 2, [2, 2, 3, 5, 5, 331, 347, 277493]⟩) (verified := [2, 3, 5, 331, 347, 277493])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime331
    · exact prime347
    · exact prime277493
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime44444444444353 : Nat.Prime 44444444444353 := by
  apply check_sound (c := ⟨44444444444353, 5, [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 43, 199381121]⟩) (verified := [2, 3, 43, 199381121])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime43
    · exact prime199381121
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime85663287402503 : Nat.Prime 85663287402503 := by
  apply check_sound (c := ⟨85663287402503, 5, [2, 2306587, 18569273]⟩) (verified := [2, 2306587, 18569273])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime2306587
    · exact prime18569273
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime444444444444107 : Nat.Prime 444444444444107 := by
  apply check_sound (c := ⟨444444444444107, 2, [2, 127, 5503, 317968613]⟩) (verified := [2, 127, 5503, 317968613])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime127
    · exact prime5503
    · exact prime317968613
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime444444444444191 : Nat.Prime 444444444444191 := by
  apply check_sound (c := ⟨444444444444191, 7, [2, 5, 733, 60633621343]⟩) (verified := [2, 5, 733, 60633621343])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime733
    · exact prime60633621343
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime444444444444359 : Nat.Prime 444444444444359 := by
  apply check_sound (c := ⟨444444444444359, 7, [2, 317, 587, 1194235901]⟩) (verified := [2, 317, 587, 1194235901])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime317
    · exact prime587
    · exact prime1194235901
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime444444444444379 : Nat.Prime 444444444444379 := by
  apply check_sound (c := ⟨444444444444379, 13, [2, 3, 7, 29, 6689, 54551789]⟩) (verified := [2, 3, 7, 29, 6689, 54551789])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime29
    · exact prime6689
    · exact prime54551789
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime444444444444521 : Nat.Prime 444444444444521 := by
  apply check_sound (c := ⟨444444444444521, 3, [2, 2, 2, 5, 13, 95003, 8996567]⟩) (verified := [2, 5, 13, 95003, 8996567])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime13
    · exact prime95003
    · exact prime8996567
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime4357298474945531 : Nat.Prime 4357298474945531 := by
  apply check_sound (c := ⟨4357298474945531, 2, [2, 5, 97, 151, 22777, 1306087]⟩) (verified := [2, 5, 97, 151, 22777, 1306087])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime97
    · exact prime151
    · exact prime22777
    · exact prime1306087
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime44444444444444411 : Nat.Prime 44444444444444411 := by
  apply check_sound (c := ⟨44444444444444411, 2, [2, 5, 6823, 62081, 10492607]⟩) (verified := [2, 5, 6823, 62081, 10492607])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime6823
    · exact prime62081
    · exact prime10492607
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime82304526748971193 : Nat.Prime 82304526748971193 := by
  apply check_sound (c := ⟨82304526748971193, 11, [2, 2, 2, 3, 379, 70937, 127555871]⟩) (verified := [2, 3, 379, 70937, 127555871])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime379
    · exact prime70937
    · exact prime127555871
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime123251371171504283 : Nat.Prime 123251371171504283 := by
  apply check_sound (c := ⟨123251371171504283, 5, [2, 7, 37, 647, 1091, 5279, 63853]⟩) (verified := [2, 7, 37, 647, 1091, 5279, 63853])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime37
    · exact prime647
    · exact prime1091
    · exact prime5279
    · exact prime63853
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime444444444444444163 : Nat.Prime 444444444444444163 := by
  apply check_sound (c := ⟨444444444444444163, 2, [2, 3, 17, 4357298474945531]⟩) (verified := [2, 3, 17, 4357298474945531])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime17
    · exact prime4357298474945531
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime444444444444444419 : Nat.Prime 444444444444444419 := by
  apply check_sound (c := ⟨444444444444444419, 2, [2, 13, 22877, 747214105609]⟩) (verified := [2, 13, 22877, 747214105609])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime13
    · exact prime22877
    · exact prime747214105609
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime837879646709836529 : Nat.Prime 837879646709836529 := by
  apply check_sound (c := ⟨837879646709836529, 3, [2, 2, 2, 2, 7, 223, 12041, 2786096783]⟩) (verified := [2, 7, 223, 12041, 2786096783])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime223
    · exact prime12041
    · exact prime2786096783
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime7407407407407407371 : Nat.Prime 7407407407407407371 := by
  apply check_sound (c := ⟨7407407407407407371, 2, [2, 3, 3, 5, 82304526748971193]⟩) (verified := [2, 3, 5, 82304526748971193])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime82304526748971193
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime12630191664300899411 : Nat.Prime 12630191664300899411 := by
  apply check_sound (c := ⟨12630191664300899411, 2, [2, 5, 53, 134639, 176995895023]⟩) (verified := [2, 5, 53, 134639, 176995895023])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime53
    · exact prime134639
    · exact prime176995895023
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime44444444444444444227 : Nat.Prime 44444444444444444227 := by
  apply check_sound (c := ⟨44444444444444444227, 2, [2, 3, 7407407407407407371]⟩) (verified := [2, 3, 7407407407407407371])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7407407407407407371
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime74074074074074074061 : Nat.Prime 74074074074074074061 := by
  apply check_sound (c := ⟨74074074074074074061, 6, [2, 2, 3, 3, 5, 397, 21783197, 47586263]⟩) (verified := [2, 3, 5, 397, 21783197, 47586263])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime397
    · exact prime21783197
    · exact prime47586263
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime444444444444444444367 : Nat.Prime 444444444444444444367 := by
  apply check_sound (c := ⟨444444444444444444367, 5, [2, 3, 74074074074074074061]⟩) (verified := [2, 3, 74074074074074074061])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime74074074074074074061
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime444444444444444444499 : Nat.Prime 444444444444444444499 := by
  apply check_sound (c := ⟨444444444444444444499, 2, [2, 3, 601, 123251371171504283]⟩) (verified := [2, 3, 601, 123251371171504283])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime601
    · exact prime123251371171504283
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime979028123335527668987 : Nat.Prime 979028123335527668987 := by
  apply check_sound (c := ⟨979028123335527668987, 2, [2, 11, 10831, 466033, 8816318281]⟩) (verified := [2, 11, 10831, 466033, 8816318281])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime11
    · exact prime10831
    · exact prime466033
    · exact prime8816318281
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime2688239016320459193901 : Nat.Prime 2688239016320459193901 := by
  apply check_sound (c := ⟨2688239016320459193901, 14, [2, 2, 3, 3, 5, 5, 7, 7, 11, 61, 1601, 58913, 963173]⟩) (verified := [2, 3, 5, 7, 11, 61, 1601, 58913, 963173])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime7
    · exact prime11
    · exact prime61
    · exact prime1601
    · exact prime58913
    · exact prime963173
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime55555555555555555555529 : Nat.Prime 55555555555555555555529 := by
  apply check_sound (c := ⟨55555555555555555555529, 3, [2, 2, 2, 11, 224449, 9001033, 312489043]⟩) (verified := [2, 11, 224449, 9001033, 312489043])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime11
    · exact prime224449
    · exact prime9001033
    · exact prime312489043
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime444444444444444444444233 : Nat.Prime 444444444444444444444233 := by
  apply check_sound (c := ⟨444444444444444444444233, 3, [2, 2, 2, 55555555555555555555529]⟩) (verified := [2, 55555555555555555555529])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime55555555555555555555529
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime1204331079311565718867649 : Nat.Prime 1204331079311565718867649 := by
  apply check_sound (c := ⟨1204331079311565718867649, 3, [2, 2, 2, 2, 2, 2, 7, 2688239016320459193901]⟩) (verified := [2, 7, 2688239016320459193901])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime2688239016320459193901
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime1157732320042840206797500656731 : Nat.Prime 1157732320042840206797500656731 := by
  apply check_sound (c := ⟨1157732320042840206797500656731, 2, [2, 5, 13, 1489, 259213, 269351, 85663287402503]⟩) (verified := [2, 5, 13, 1489, 259213, 269351, 85663287402503])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime13
    · exact prime1489
    · exact prime259213
    · exact prime269351
    · exact prime85663287402503
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime4059649956478082281296450011533 : Nat.Prime 4059649956478082281296450011533 := by
  apply check_sound (c := ⟨4059649956478082281296450011533, 2, [2, 2, 3, 3, 11, 11, 19, 43, 683, 3313, 3889, 469823, 275908007]⟩) (verified := [2, 3, 11, 19, 43, 683, 3313, 3889, 469823, 275908007])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime11
    · exact prime19
    · exact prime43
    · exact prime683
    · exact prime3313
    · exact prime3889
    · exact prime469823
    · exact prime275908007
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime6946393920257041240785003940387 : Nat.Prime 6946393920257041240785003940387 := by
  apply check_sound (c := ⟨6946393920257041240785003940387, 2, [2, 3, 1157732320042840206797500656731]⟩) (verified := [2, 3, 1157732320042840206797500656731])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime1157732320042840206797500656731
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime8028302206258124902589770822609 : Nat.Prime 8028302206258124902589770822609 := by
  apply check_sound (c := ⟨8028302206258124902589770822609, 19, [2, 2, 2, 2, 3, 3, 3, 13, 1187, 1204331079311565718867649]⟩) (verified := [2, 3, 13, 1187, 1204331079311565718867649])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime13
    · exact prime1187
    · exact prime1204331079311565718867649
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime444444444444444444444444444444444444509 : Nat.Prime 444444444444444444444444444444444444509 := by
  apply check_sound (c := ⟨444444444444444444444444444444444444509, 2, [2, 2, 29, 59, 21727, 490769207, 38857146101, 156732662413]⟩) (verified := [2, 29, 59, 21727, 490769207, 38857146101, 156732662413])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime29
    · exact prime59
    · exact prime21727
    · exact prime490769207
    · exact prime38857146101
    · exact prime156732662413
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime444444444444444444444444444444444444444541 : Nat.Prime 444444444444444444444444444444444444444541 := by
  apply check_sound (c := ⟨444444444444444444444444444444444444444541, 13, [2, 2, 3, 5, 157, 35315257, 1364611543, 979028123335527668987]⟩) (verified := [2, 3, 5, 157, 35315257, 1364611543, 979028123335527668987])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime157
    · exact prime35315257
    · exact prime1364611543
    · exact prime979028123335527668987
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime444444444444444444444444444444444444444444223 : Nat.Prime 444444444444444444444444444444444444444444223 := by
  apply check_sound (c := ⟨444444444444444444444444444444444444444444223, 5, [2, 3, 37, 139, 1361, 837879646709836529, 12630191664300899411]⟩) (verified := [2, 3, 37, 139, 1361, 837879646709836529, 12630191664300899411])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime37
    · exact prime139
    · exact prime1361
    · exact prime837879646709836529
    · exact prime12630191664300899411
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime444444444444444444444444444444444444444444444137 : Nat.Prime 444444444444444444444444444444444444444444444137 := by
  apply check_sound (c := ⟨444444444444444444444444444444444444444444444137, 5, [2, 2, 2, 7, 7, 11, 67, 221464703407, 6946393920257041240785003940387]⟩) (verified := [2, 7, 11, 67, 221464703407, 6946393920257041240785003940387])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime11
    · exact prime67
    · exact prime221464703407
    · exact prime6946393920257041240785003940387
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime9259259259259259259259259259259259259259259259259 : Nat.Prime 9259259259259259259259259259259259259259259259259 := by
  apply check_sound (c := ⟨9259259259259259259259259259259259259259259259259, 2, [2, 3, 25870109, 14693936119, 4059649956478082281296450011533]⟩) (verified := [2, 3, 25870109, 14693936119, 4059649956478082281296450011533])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime25870109
    · exact prime14693936119
    · exact prime4059649956478082281296450011533
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime444444444444444444444444444444444444444444444444433 : Nat.Prime 444444444444444444444444444444444444444444444444433 := by
  apply check_sound (c := ⟨444444444444444444444444444444444444444444444444433, 5, [2, 2, 2, 2, 3, 9259259259259259259259259259259259259259259259259]⟩) (verified := [2, 3, 9259259259259259259259259259259259259259259259259])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime9259259259259259259259259259259259259259259259259
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime44444444444444444444444444444444444444444444444444431 : Nat.Prime 44444444444444444444444444444444444444444444444444431 := by
  apply check_sound (c := ⟨44444444444444444444444444444444444444444444444444431, 6, [2, 3, 3, 5, 6433103, 9561604050301, 8028302206258124902589770822609]⟩) (verified := [2, 3, 5, 6433103, 9561604050301, 8028302206258124902589770822609])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime6433103
    · exact prime9561604050301
    · exact prime8028302206258124902589770822609
  · decide +kernel

private theorem nth_prime {i p : ℕ} (hp : p.Prime) (hi : Nat.count Nat.Prime p = i) :
    Nat.nth Nat.Prime i = p := by
  rw [← hi]
  exact Nat.nth_count hp

private theorem witness (i p k v : ℕ) (hp : p.Prime) (hi : Nat.count Nat.Prime p = i - 1)
    (hk : 1 ≤ k) (heq : S_oeis_a114786.prefixed k p = v) (hv : v.Prime) :
    S_oeis_a114786.HasPrime i := by
  refine ⟨k, hk, ?_⟩
  rw [S_oeis_a114786.prime, nth_prime hp hi, heq]
  exact hv

private theorem count_step {p d i : ℕ} (h : Nat.count Nat.Prime p = i)
    (hd : Nat.count (fun j => (p + j).Prime) d = 1) :
    Nat.count Nat.Prime (p + d) = i + 1 := by
  rw [Nat.count_add, h, hd]

private theorem count4 : Nat.count Nat.Prime 7 = 3 := by decide +kernel
private theorem count5 : Nat.count Nat.Prime 11 = 4 :=
  count_step (p := 7) (d := 4) count4 (by decide +kernel)
private theorem count6 : Nat.count Nat.Prime 13 = 5 :=
  count_step (p := 11) (d := 2) count5 (by decide +kernel)
private theorem count7 : Nat.count Nat.Prime 17 = 6 :=
  count_step (p := 13) (d := 4) count6 (by decide +kernel)
private theorem count8 : Nat.count Nat.Prime 19 = 7 :=
  count_step (p := 17) (d := 2) count7 (by decide +kernel)
private theorem count9 : Nat.count Nat.Prime 23 = 8 :=
  count_step (p := 19) (d := 4) count8 (by decide +kernel)
private theorem count10 : Nat.count Nat.Prime 29 = 9 :=
  count_step (p := 23) (d := 6) count9 (by decide +kernel)
private theorem count11 : Nat.count Nat.Prime 31 = 10 :=
  count_step (p := 29) (d := 2) count10 (by decide +kernel)
private theorem count12 : Nat.count Nat.Prime 37 = 11 :=
  count_step (p := 31) (d := 6) count11 (by decide +kernel)
private theorem count13 : Nat.count Nat.Prime 41 = 12 :=
  count_step (p := 37) (d := 4) count12 (by decide +kernel)
private theorem count14 : Nat.count Nat.Prime 43 = 13 :=
  count_step (p := 41) (d := 2) count13 (by decide +kernel)
private theorem count15 : Nat.count Nat.Prime 47 = 14 :=
  count_step (p := 43) (d := 4) count14 (by decide +kernel)
private theorem count16 : Nat.count Nat.Prime 53 = 15 :=
  count_step (p := 47) (d := 6) count15 (by decide +kernel)
private theorem count17 : Nat.count Nat.Prime 59 = 16 :=
  count_step (p := 53) (d := 6) count16 (by decide +kernel)
private theorem count18 : Nat.count Nat.Prime 61 = 17 :=
  count_step (p := 59) (d := 2) count17 (by decide +kernel)
private theorem count19 : Nat.count Nat.Prime 67 = 18 :=
  count_step (p := 61) (d := 6) count18 (by decide +kernel)
private theorem count20 : Nat.count Nat.Prime 71 = 19 :=
  count_step (p := 67) (d := 4) count19 (by decide +kernel)
private theorem count21 : Nat.count Nat.Prime 73 = 20 :=
  count_step (p := 71) (d := 2) count20 (by decide +kernel)
private theorem count22 : Nat.count Nat.Prime 79 = 21 :=
  count_step (p := 73) (d := 6) count21 (by decide +kernel)
private theorem count23 : Nat.count Nat.Prime 83 = 22 :=
  count_step (p := 79) (d := 4) count22 (by decide +kernel)
private theorem count24 : Nat.count Nat.Prime 89 = 23 :=
  count_step (p := 83) (d := 6) count23 (by decide +kernel)
private theorem count25 : Nat.count Nat.Prime 97 = 24 :=
  count_step (p := 89) (d := 8) count24 (by decide +kernel)
private theorem count26 : Nat.count Nat.Prime 101 = 25 :=
  count_step (p := 97) (d := 4) count25 (by decide +kernel)
private theorem count27 : Nat.count Nat.Prime 103 = 26 :=
  count_step (p := 101) (d := 2) count26 (by decide +kernel)
private theorem count28 : Nat.count Nat.Prime 107 = 27 :=
  count_step (p := 103) (d := 4) count27 (by decide +kernel)
private theorem count29 : Nat.count Nat.Prime 109 = 28 :=
  count_step (p := 107) (d := 2) count28 (by decide +kernel)
private theorem count30 : Nat.count Nat.Prime 113 = 29 :=
  count_step (p := 109) (d := 4) count29 (by decide +kernel)
private theorem count31 : Nat.count Nat.Prime 127 = 30 :=
  count_step (p := 113) (d := 14) count30 (by decide +kernel)
private theorem count32 : Nat.count Nat.Prime 131 = 31 :=
  count_step (p := 127) (d := 4) count31 (by decide +kernel)
private theorem count33 : Nat.count Nat.Prime 137 = 32 :=
  count_step (p := 131) (d := 6) count32 (by decide +kernel)
private theorem count34 : Nat.count Nat.Prime 139 = 33 :=
  count_step (p := 137) (d := 2) count33 (by decide +kernel)
private theorem count35 : Nat.count Nat.Prime 149 = 34 :=
  count_step (p := 139) (d := 10) count34 (by decide +kernel)
private theorem count36 : Nat.count Nat.Prime 151 = 35 :=
  count_step (p := 149) (d := 2) count35 (by decide +kernel)
private theorem count37 : Nat.count Nat.Prime 157 = 36 :=
  count_step (p := 151) (d := 6) count36 (by decide +kernel)
private theorem count38 : Nat.count Nat.Prime 163 = 37 :=
  count_step (p := 157) (d := 6) count37 (by decide +kernel)
private theorem count39 : Nat.count Nat.Prime 167 = 38 :=
  count_step (p := 163) (d := 4) count38 (by decide +kernel)
private theorem count40 : Nat.count Nat.Prime 173 = 39 :=
  count_step (p := 167) (d := 6) count39 (by decide +kernel)
private theorem count41 : Nat.count Nat.Prime 179 = 40 :=
  count_step (p := 173) (d := 6) count40 (by decide +kernel)
private theorem count42 : Nat.count Nat.Prime 181 = 41 :=
  count_step (p := 179) (d := 2) count41 (by decide +kernel)
private theorem count43 : Nat.count Nat.Prime 191 = 42 :=
  count_step (p := 181) (d := 10) count42 (by decide +kernel)
private theorem count44 : Nat.count Nat.Prime 193 = 43 :=
  count_step (p := 191) (d := 2) count43 (by decide +kernel)
private theorem count45 : Nat.count Nat.Prime 197 = 44 :=
  count_step (p := 193) (d := 4) count44 (by decide +kernel)
private theorem count46 : Nat.count Nat.Prime 199 = 45 :=
  count_step (p := 197) (d := 2) count45 (by decide +kernel)
private theorem count47 : Nat.count Nat.Prime 211 = 46 :=
  count_step (p := 199) (d := 12) count46 (by decide +kernel)
private theorem count48 : Nat.count Nat.Prime 223 = 47 :=
  count_step (p := 211) (d := 12) count47 (by decide +kernel)
private theorem count49 : Nat.count Nat.Prime 227 = 48 :=
  count_step (p := 223) (d := 4) count48 (by decide +kernel)
private theorem count50 : Nat.count Nat.Prime 229 = 49 :=
  count_step (p := 227) (d := 2) count49 (by decide +kernel)
private theorem count51 : Nat.count Nat.Prime 233 = 50 :=
  count_step (p := 229) (d := 4) count50 (by decide +kernel)
private theorem count52 : Nat.count Nat.Prime 239 = 51 :=
  count_step (p := 233) (d := 6) count51 (by decide +kernel)
private theorem count53 : Nat.count Nat.Prime 241 = 52 :=
  count_step (p := 239) (d := 2) count52 (by decide +kernel)
private theorem count54 : Nat.count Nat.Prime 251 = 53 :=
  count_step (p := 241) (d := 10) count53 (by decide +kernel)
private theorem count55 : Nat.count Nat.Prime 257 = 54 :=
  count_step (p := 251) (d := 6) count54 (by decide +kernel)
private theorem count56 : Nat.count Nat.Prime 263 = 55 :=
  count_step (p := 257) (d := 6) count55 (by decide +kernel)
private theorem count57 : Nat.count Nat.Prime 269 = 56 :=
  count_step (p := 263) (d := 6) count56 (by decide +kernel)
private theorem count58 : Nat.count Nat.Prime 271 = 57 :=
  count_step (p := 269) (d := 2) count57 (by decide +kernel)
private theorem count59 : Nat.count Nat.Prime 277 = 58 :=
  count_step (p := 271) (d := 6) count58 (by decide +kernel)
private theorem count60 : Nat.count Nat.Prime 281 = 59 :=
  count_step (p := 277) (d := 4) count59 (by decide +kernel)
private theorem count61 : Nat.count Nat.Prime 283 = 60 :=
  count_step (p := 281) (d := 2) count60 (by decide +kernel)
private theorem count62 : Nat.count Nat.Prime 293 = 61 :=
  count_step (p := 283) (d := 10) count61 (by decide +kernel)
private theorem count63 : Nat.count Nat.Prime 307 = 62 :=
  count_step (p := 293) (d := 14) count62 (by decide +kernel)
private theorem count64 : Nat.count Nat.Prime 311 = 63 :=
  count_step (p := 307) (d := 4) count63 (by decide +kernel)
private theorem count65 : Nat.count Nat.Prime 313 = 64 :=
  count_step (p := 311) (d := 2) count64 (by decide +kernel)
private theorem count66 : Nat.count Nat.Prime 317 = 65 :=
  count_step (p := 313) (d := 4) count65 (by decide +kernel)
private theorem count67 : Nat.count Nat.Prime 331 = 66 :=
  count_step (p := 317) (d := 14) count66 (by decide +kernel)
private theorem count68 : Nat.count Nat.Prime 337 = 67 :=
  count_step (p := 331) (d := 6) count67 (by decide +kernel)
private theorem count69 : Nat.count Nat.Prime 347 = 68 :=
  count_step (p := 337) (d := 10) count68 (by decide +kernel)
private theorem count70 : Nat.count Nat.Prime 349 = 69 :=
  count_step (p := 347) (d := 2) count69 (by decide +kernel)
private theorem count71 : Nat.count Nat.Prime 353 = 70 :=
  count_step (p := 349) (d := 4) count70 (by decide +kernel)
private theorem count72 : Nat.count Nat.Prime 359 = 71 :=
  count_step (p := 353) (d := 6) count71 (by decide +kernel)
private theorem count73 : Nat.count Nat.Prime 367 = 72 :=
  count_step (p := 359) (d := 8) count72 (by decide +kernel)
private theorem count74 : Nat.count Nat.Prime 373 = 73 :=
  count_step (p := 367) (d := 6) count73 (by decide +kernel)
private theorem count75 : Nat.count Nat.Prime 379 = 74 :=
  count_step (p := 373) (d := 6) count74 (by decide +kernel)
private theorem count76 : Nat.count Nat.Prime 383 = 75 :=
  count_step (p := 379) (d := 4) count75 (by decide +kernel)
private theorem count77 : Nat.count Nat.Prime 389 = 76 :=
  count_step (p := 383) (d := 6) count76 (by decide +kernel)
private theorem count78 : Nat.count Nat.Prime 397 = 77 :=
  count_step (p := 389) (d := 8) count77 (by decide +kernel)
private theorem count79 : Nat.count Nat.Prime 401 = 78 :=
  count_step (p := 397) (d := 4) count78 (by decide +kernel)
private theorem count80 : Nat.count Nat.Prime 409 = 79 :=
  count_step (p := 401) (d := 8) count79 (by decide +kernel)
private theorem count81 : Nat.count Nat.Prime 419 = 80 :=
  count_step (p := 409) (d := 10) count80 (by decide +kernel)
private theorem count82 : Nat.count Nat.Prime 421 = 81 :=
  count_step (p := 419) (d := 2) count81 (by decide +kernel)
private theorem count83 : Nat.count Nat.Prime 431 = 82 :=
  count_step (p := 421) (d := 10) count82 (by decide +kernel)
private theorem count84 : Nat.count Nat.Prime 433 = 83 :=
  count_step (p := 431) (d := 2) count83 (by decide +kernel)
private theorem count85 : Nat.count Nat.Prime 439 = 84 :=
  count_step (p := 433) (d := 6) count84 (by decide +kernel)
private theorem count86 : Nat.count Nat.Prime 443 = 85 :=
  count_step (p := 439) (d := 4) count85 (by decide +kernel)
private theorem count87 : Nat.count Nat.Prime 449 = 86 :=
  count_step (p := 443) (d := 6) count86 (by decide +kernel)
private theorem count88 : Nat.count Nat.Prime 457 = 87 :=
  count_step (p := 449) (d := 8) count87 (by decide +kernel)
private theorem count89 : Nat.count Nat.Prime 461 = 88 :=
  count_step (p := 457) (d := 4) count88 (by decide +kernel)
private theorem count90 : Nat.count Nat.Prime 463 = 89 :=
  count_step (p := 461) (d := 2) count89 (by decide +kernel)
private theorem count91 : Nat.count Nat.Prime 467 = 90 :=
  count_step (p := 463) (d := 4) count90 (by decide +kernel)
private theorem count92 : Nat.count Nat.Prime 479 = 91 :=
  count_step (p := 467) (d := 12) count91 (by decide +kernel)
private theorem count93 : Nat.count Nat.Prime 487 = 92 :=
  count_step (p := 479) (d := 8) count92 (by decide +kernel)
private theorem count94 : Nat.count Nat.Prime 491 = 93 :=
  count_step (p := 487) (d := 4) count93 (by decide +kernel)
private theorem count95 : Nat.count Nat.Prime 499 = 94 :=
  count_step (p := 491) (d := 8) count94 (by decide +kernel)
private theorem count96 : Nat.count Nat.Prime 503 = 95 :=
  count_step (p := 499) (d := 4) count95 (by decide +kernel)
private theorem count97 : Nat.count Nat.Prime 509 = 96 :=
  count_step (p := 503) (d := 6) count96 (by decide +kernel)
private theorem count98 : Nat.count Nat.Prime 521 = 97 :=
  count_step (p := 509) (d := 12) count97 (by decide +kernel)
private theorem count99 : Nat.count Nat.Prime 523 = 98 :=
  count_step (p := 521) (d := 2) count98 (by decide +kernel)
private theorem count100 : Nat.count Nat.Prime 541 = 99 :=
  count_step (p := 523) (d := 18) count99 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem block4 (n : ℕ) (lo : 4 ≤ n) (hi : n ≤ 13) :
    S_oeis_a114786.HasPrime n := by
  interval_cases n
  · exact witness 4 7 1 47 (by norm_num) count4
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 5 11 15 44444444444444411 (by norm_num) count5
      (by decide) (by decide +kernel) prime44444444444444411
  · exact witness 6 13 9 44444444413 (by norm_num) count6
      (by decide) (by decide +kernel) prime44444444413
  · exact witness 7 17 3 44417 (by norm_num) count7
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 8 19 1 419 (by norm_num) count8
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 9 23 2 4423 (by norm_num) count9
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 10 29 8 4444444429 (by norm_num) count10
      (by decide) (by decide +kernel) prime4444444429
  · exact witness 11 31 1 431 (by norm_num) count11
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 12 37 7 444444437 (by norm_num) count12
      (by decide) (by decide +kernel) prime444444437
  · exact witness 13 41 2 4441 (by norm_num) count13
      (by decide) (by decide +kernel) (by norm_num)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem block14 (n : ℕ) (lo : 14 ≤ n) (hi : n ≤ 23) :
    S_oeis_a114786.HasPrime n := by
  interval_cases n
  · exact witness 14 43 1 443 (by norm_num) count14
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 15 47 2 4447 (by norm_num) count15
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 16 53 3 44453 (by norm_num) count16
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 17 59 6 44444459 (by norm_num) count17
      (by decide) (by decide +kernel) prime44444459
  · exact witness 18 61 1 461 (by norm_num) count18
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 19 67 1 467 (by norm_num) count19
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 20 71 5 4444471 (by norm_num) count20
      (by decide) (by decide +kernel) prime4444471
  · exact witness 21 73 4 444473 (by norm_num) count21
      (by decide) (by decide +kernel) prime444473
  · exact witness 22 79 1 479 (by norm_num) count22
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 23 83 2 4483 (by norm_num) count23
      (by decide) (by decide +kernel) (by norm_num)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem block24 (n : ℕ) (lo : 24 ≤ n) (hi : n ≤ 33) :
    S_oeis_a114786.HasPrime n := by
  interval_cases n
  · exact witness 24 89 6 44444489 (by norm_num) count24
      (by decide) (by decide +kernel) prime44444489
  · exact witness 25 97 3 44497 (by norm_num) count25
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 26 101 2 44101 (by norm_num) count26
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 27 103 6 444444103 (by norm_num) count27
      (by decide) (by decide +kernel) prime444444103
  · exact witness 28 107 12 444444444444107 (by norm_num) count28
      (by decide) (by decide +kernel) prime444444444444107
  · exact witness 29 109 3 444109 (by norm_num) count29
      (by decide) (by decide +kernel) prime444109
  · exact witness 30 113 3 444113 (by norm_num) count30
      (by decide) (by decide +kernel) prime444113
  · exact witness 31 127 1 4127 (by norm_num) count31
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 32 131 2 44131 (by norm_num) count32
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 33 137 45 444444444444444444444444444444444444444444444137 (by norm_num) count33
      (by decide) (by decide +kernel) prime444444444444444444444444444444444444444444444137

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem block34 (n : ℕ) (lo : 34 ≤ n) (hi : n ≤ 43) :
    S_oeis_a114786.HasPrime n := by
  interval_cases n
  · exact witness 34 139 1 4139 (by norm_num) count34
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 35 149 5 44444149 (by norm_num) count35
      (by decide) (by decide +kernel) prime44444149
  · exact witness 36 151 3 444151 (by norm_num) count36
      (by decide) (by decide +kernel) prime444151
  · exact witness 37 157 1 4157 (by norm_num) count37
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 38 163 15 444444444444444163 (by norm_num) count38
      (by decide) (by decide +kernel) prime444444444444444163
  · exact witness 39 167 3 444167 (by norm_num) count39
      (by decide) (by decide +kernel) prime444167
  · exact witness 40 173 3 444173 (by norm_num) count40
      (by decide) (by decide +kernel) prime444173
  · exact witness 41 179 2 44179 (by norm_num) count41
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 42 181 3 444181 (by norm_num) count42
      (by decide) (by decide +kernel) prime444181
  · exact witness 43 191 12 444444444444191 (by norm_num) count43
      (by decide) (by decide +kernel) prime444444444444191

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem block44 (n : ℕ) (lo : 44 ≤ n) (hi : n ≤ 53) :
    S_oeis_a114786.HasPrime n := by
  interval_cases n
  · exact witness 44 193 9 444444444193 (by norm_num) count44
      (by decide) (by decide +kernel) prime444444444193
  · exact witness 45 197 6 444444197 (by norm_num) count45
      (by decide) (by decide +kernel) prime444444197
  · exact witness 46 199 6 444444199 (by norm_num) count46
      (by decide) (by decide +kernel) prime444444199
  · exact witness 47 211 1 4211 (by norm_num) count47
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 48 223 42 444444444444444444444444444444444444444444223 (by norm_num) count48
      (by decide) (by decide +kernel) prime444444444444444444444444444444444444444444223
  · exact witness 49 227 17 44444444444444444227 (by norm_num) count49
      (by decide) (by decide +kernel) prime44444444444444444227
  · exact witness 50 229 1 4229 (by norm_num) count50
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 51 233 21 444444444444444444444233 (by norm_num) count51
      (by decide) (by decide +kernel) prime444444444444444444444233
  · exact witness 52 239 6 444444239 (by norm_num) count52
      (by decide) (by decide +kernel) prime444444239
  · exact witness 53 241 1 4241 (by norm_num) count53
      (by decide) (by decide +kernel) (by norm_num)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem block54 (n : ℕ) (lo : 54 ≤ n) (hi : n ≤ 63) :
    S_oeis_a114786.HasPrime n := by
  interval_cases n
  · exact witness 54 251 6 444444251 (by norm_num) count54
      (by decide) (by decide +kernel) prime444444251
  · exact witness 55 257 2 44257 (by norm_num) count55
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 56 263 2 44263 (by norm_num) count56
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 57 269 2 44269 (by norm_num) count57
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 58 271 1 4271 (by norm_num) count58
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 59 277 10 4444444444277 (by norm_num) count59
      (by decide) (by decide +kernel) prime4444444444277
  · exact witness 60 281 2 44281 (by norm_num) count60
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 61 283 1 4283 (by norm_num) count61
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 62 293 2 44293 (by norm_num) count62
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 63 307 3 444307 (by norm_num) count63
      (by decide) (by decide +kernel) prime444307

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem block64 (n : ℕ) (lo : 64 ≤ n) (hi : n ≤ 73) :
    S_oeis_a114786.HasPrime n := by
  interval_cases n
  · exact witness 64 311 5 44444311 (by norm_num) count64
      (by decide) (by decide +kernel) prime44444311
  · exact witness 65 313 6 444444313 (by norm_num) count65
      (by decide) (by decide +kernel) prime444444313
  · exact witness 66 317 5 44444317 (by norm_num) count66
      (by decide) (by decide +kernel) prime44444317
  · exact witness 67 331 4 4444331 (by norm_num) count67
      (by decide) (by decide +kernel) prime4444331
  · exact witness 68 337 1 4337 (by norm_num) count68
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 69 347 3 444347 (by norm_num) count69
      (by decide) (by decide +kernel) prime444347
  · exact witness 70 349 1 4349 (by norm_num) count70
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 71 353 11 44444444444353 (by norm_num) count71
      (by decide) (by decide +kernel) prime44444444444353
  · exact witness 72 359 12 444444444444359 (by norm_num) count72
      (by decide) (by decide +kernel) prime444444444444359
  · exact witness 73 367 18 444444444444444444367 (by norm_num) count73
      (by decide) (by decide +kernel) prime444444444444444444367

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem block74 (n : ℕ) (lo : 74 ≤ n) (hi : n ≤ 83) :
    S_oeis_a114786.HasPrime n := by
  interval_cases n
  · exact witness 74 373 1 4373 (by norm_num) count74
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 75 379 12 444444444444379 (by norm_num) count75
      (by decide) (by decide +kernel) prime444444444444379
  · exact witness 76 383 2 44383 (by norm_num) count76
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 77 389 2 44389 (by norm_num) count77
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 78 397 1 4397 (by norm_num) count78
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 79 401 3 444401 (by norm_num) count79
      (by decide) (by decide +kernel) prime444401
  · exact witness 80 409 1 4409 (by norm_num) count80
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 81 419 15 444444444444444419 (by norm_num) count81
      (by decide) (by decide +kernel) prime444444444444444419
  · exact witness 82 421 1 4421 (by norm_num) count82
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 83 431 50 44444444444444444444444444444444444444444444444444431 (by norm_num) count83
      (by decide) (by decide +kernel) prime44444444444444444444444444444444444444444444444444431

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem block84 (n : ℕ) (lo : 84 ≤ n) (hi : n ≤ 93) :
    S_oeis_a114786.HasPrime n := by
  interval_cases n
  · exact witness 84 433 48 444444444444444444444444444444444444444444444444433 (by norm_num) count84
      (by decide) (by decide +kernel) prime444444444444444444444444444444444444444444444444433
  · exact witness 85 439 10 4444444444439 (by norm_num) count85
      (by decide) (by decide +kernel) prime4444444444439
  · exact witness 86 443 3 444443 (by norm_num) count86
      (by decide) (by decide +kernel) prime444443
  · exact witness 87 449 2 44449 (by norm_num) count87
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 88 457 1 4457 (by norm_num) count88
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 89 461 3 444461 (by norm_num) count89
      (by decide) (by decide +kernel) prime444461
  · exact witness 90 463 1 4463 (by norm_num) count90
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 91 467 5 44444467 (by norm_num) count91
      (by decide) (by decide +kernel) prime44444467
  · exact witness 92 479 5 44444479 (by norm_num) count92
      (by decide) (by decide +kernel) prime44444479
  · exact witness 93 487 3 444487 (by norm_num) count93
      (by decide) (by decide +kernel) prime444487

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem block94 (n : ℕ) (lo : 94 ≤ n) (hi : n ≤ 100) :
    S_oeis_a114786.HasPrime n := by
  interval_cases n
  · exact witness 94 491 2 44491 (by norm_num) count94
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 95 499 18 444444444444444444499 (by norm_num) count95
      (by decide) (by decide +kernel) prime444444444444444444499
  · exact witness 96 503 5 44444503 (by norm_num) count96
      (by decide) (by decide +kernel) prime44444503
  · exact witness 97 509 36 444444444444444444444444444444444444509 (by norm_num) count97
      (by decide) (by decide +kernel) prime444444444444444444444444444444444444509
  · exact witness 98 521 12 444444444444521 (by norm_num) count98
      (by decide) (by decide +kernel) prime444444444444521
  · exact witness 99 523 1 4523 (by norm_num) count99
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 100 541 39 444444444444444444444444444444444444444541 (by norm_num) count100
      (by decide) (by decide +kernel) prime444444444444444444444444444444444444444541

theorem bounded : R_oeis_a114786_R1.H1 := by
  intro n hn hn'
  obtain h4 | h14 | h24 | h34 | h44 | h54 | h64 | h74 | h84 | h94 :
    (4 ≤ n ∧ n ≤ 13) ∨ (14 ≤ n ∧ n ≤ 23) ∨ (24 ≤ n ∧ n ≤ 33) ∨ (34 ≤ n ∧ n ≤ 43) ∨ (44 ≤ n ∧ n ≤ 53) ∨ (54 ≤ n ∧ n ≤ 63) ∨ (64 ≤ n ∧ n ≤ 73) ∨ (74 ≤ n ∧ n ≤ 83) ∨ (84 ≤ n ∧ n ≤ 93) ∨ (94 ≤ n ∧ n ≤ 100) := by omega
  · exact block4 n h4.1 h4.2
  · exact block14 n h14.1 h14.2
  · exact block24 n h24.1 h24.2
  · exact block34 n h34.1 h34.2
  · exact block44 n h44.1 h44.2
  · exact block54 n h54.1 h54.2
  · exact block64 n h64.1 h64.2
  · exact block74 n h74.1 h74.2
  · exact block84 n h84.1 h84.2
  · exact block94 n h94.1 h94.2

end OMA.A114786Certificate

theorem OMA.solution : OMA.R_oeis_a114786_R1.H1 := OMA.A114786Certificate.bounded
