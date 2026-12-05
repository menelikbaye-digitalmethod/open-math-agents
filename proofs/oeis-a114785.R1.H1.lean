import OMAReductions.R_oeis_a114785_R1
import Mathlib

namespace OMA.A114785Certificate

/-! The bounded range uses witnesses for the number of initial threes. Large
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
private theorem prime71 : Nat.Prime 71 := by norm_num
private theorem prime83 : Nat.Prime 83 := by norm_num
private theorem prime103 : Nat.Prime 103 := by norm_num
private theorem prime113 : Nat.Prime 113 := by norm_num
private theorem prime131 : Nat.Prime 131 := by norm_num
private theorem prime229 : Nat.Prime 229 := by norm_num
private theorem prime241 : Nat.Prime 241 := by norm_num
private theorem prime263 : Nat.Prime 263 := by norm_num
private theorem prime353 : Nat.Prime 353 := by norm_num
private theorem prime467 : Nat.Prime 467 := by norm_num
private theorem prime503 : Nat.Prime 503 := by norm_num
private theorem prime509 : Nat.Prime 509 := by norm_num
private theorem prime571 : Nat.Prime 571 := by norm_num
private theorem prime631 : Nat.Prime 631 := by norm_num
private theorem prime643 : Nat.Prime 643 := by norm_num
private theorem prime653 : Nat.Prime 653 := by norm_num
private theorem prime877 : Nat.Prime 877 := by norm_num
private theorem prime1213 : Nat.Prime 1213 := by norm_num
private theorem prime1609 : Nat.Prime 1609 := by norm_num
private theorem prime1733 : Nat.Prime 1733 := by norm_num
private theorem prime1747 : Nat.Prime 1747 := by norm_num
private theorem prime1811 : Nat.Prime 1811 := by norm_num
private theorem prime2053 : Nat.Prime 2053 := by norm_num
private theorem prime2381 : Nat.Prime 2381 := by norm_num
private theorem prime2819 : Nat.Prime 2819 := by norm_num
private theorem prime3331 : Nat.Prime 3331 := by norm_num
private theorem prime3547 : Nat.Prime 3547 := by norm_num
private theorem prime3847 : Nat.Prime 3847 := by norm_num
private theorem prime4229 : Nat.Prime 4229 := by norm_num
private theorem prime4271 : Nat.Prime 4271 := by norm_num
private theorem prime4759 : Nat.Prime 4759 := by norm_num
private theorem prime5051 : Nat.Prime 5051 := by norm_num
private theorem prime5953 : Nat.Prime 5953 := by norm_num
private theorem prime6337 : Nat.Prime 6337 := by norm_num
private theorem prime6599 : Nat.Prime 6599 := by norm_num
private theorem prime8681 : Nat.Prime 8681 := by norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime10753 : Nat.Prime 10753 := by
  apply check_sound (c := ⟨10753, 11, [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7]⟩) (verified := [2, 3, 7])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime11503 : Nat.Prime 11503 := by
  apply check_sound (c := ⟨11503, 3, [2, 3, 3, 3, 3, 71]⟩) (verified := [2, 3, 71])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime71
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime13883 : Nat.Prime 13883 := by
  apply check_sound (c := ⟨13883, 2, [2, 11, 631]⟩) (verified := [2, 11, 631])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime11
    · exact prime631
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime19891 : Nat.Prime 19891 := by
  apply check_sound (c := ⟨19891, 2, [2, 3, 3, 5, 13, 17]⟩) (verified := [2, 3, 5, 13, 17])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime13
    · exact prime17
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime21013 : Nat.Prime 21013 := by
  apply check_sound (c := ⟨21013, 2, [2, 2, 3, 17, 103]⟩) (verified := [2, 3, 17, 103])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime17
    · exact prime103
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime23813 : Nat.Prime 23813 := by
  apply check_sound (c := ⟨23813, 2, [2, 2, 5953]⟩) (verified := [2, 5953])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime5953
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime27773 : Nat.Prime 27773 := by
  apply check_sound (c := ⟨27773, 2, [2, 2, 53, 131]⟩) (verified := [2, 53, 131])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime53
    · exact prime131
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime40591 : Nat.Prime 40591 := by
  apply check_sound (c := ⟨40591, 13, [2, 3, 3, 5, 11, 41]⟩) (verified := [2, 3, 5, 11, 41])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime11
    · exact prime41
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime55547 : Nat.Prime 55547 := by
  apply check_sound (c := ⟨55547, 2, [2, 27773]⟩) (verified := [2, 27773])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime27773
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime83299 : Nat.Prime 83299 := by
  apply check_sound (c := ⟨83299, 2, [2, 3, 13883]⟩) (verified := [2, 3, 13883])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime13883
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime150151 : Nat.Prime 150151 := by
  apply check_sound (c := ⟨150151, 6, [2, 3, 5, 5, 7, 11, 13]⟩) (verified := [2, 3, 5, 7, 11, 13])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime7
    · exact prime11
    · exact prime13
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime166613 : Nat.Prime 166613 := by
  apply check_sound (c := ⟨166613, 2, [2, 2, 23, 1811]⟩) (verified := [2, 23, 1811])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime23
    · exact prime1811
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime208333 : Nat.Prime 208333 := by
  apply check_sound (c := ⟨208333, 2, [2, 2, 3, 3, 3, 3, 643]⟩) (verified := [2, 3, 643])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime643
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime333101 : Nat.Prime 333101 := by
  apply check_sound (c := ⟨333101, 2, [2, 2, 5, 5, 3331]⟩) (verified := [2, 5, 3331])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime3331
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime333103 : Nat.Prime 333103 := by
  apply check_sound (c := ⟨333103, 3, [2, 3, 7, 7, 11, 103]⟩) (verified := [2, 3, 7, 11, 103])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime11
    · exact prime103
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime333131 : Nat.Prime 333131 := by
  apply check_sound (c := ⟨333131, 2, [2, 5, 7, 4759]⟩) (verified := [2, 5, 7, 4759])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime7
    · exact prime4759
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime333139 : Nat.Prime 333139 := by
  apply check_sound (c := ⟨333139, 3, [2, 3, 13, 4271]⟩) (verified := [2, 3, 13, 4271])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime13
    · exact prime4271
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime333197 : Nat.Prime 333197 := by
  apply check_sound (c := ⟨333197, 2, [2, 2, 83299]⟩) (verified := [2, 83299])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime83299
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime333227 : Nat.Prime 333227 := by
  apply check_sound (c := ⟨333227, 2, [2, 166613]⟩) (verified := [2, 166613])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime166613
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime333233 : Nat.Prime 333233 := by
  apply check_sound (c := ⟨333233, 3, [2, 2, 2, 2, 59, 353]⟩) (verified := [2, 59, 353])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime59
    · exact prime353
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime333269 : Nat.Prime 333269 := by
  apply check_sound (c := ⟨333269, 2, [2, 2, 13, 13, 17, 29]⟩) (verified := [2, 13, 17, 29])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime13
    · exact prime17
    · exact prime29
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime333283 : Nat.Prime 333283 := by
  apply check_sound (c := ⟨333283, 11, [2, 3, 55547]⟩) (verified := [2, 3, 55547])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime55547
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime333337 : Nat.Prime 333337 := by
  apply check_sound (c := ⟨333337, 5, [2, 2, 2, 3, 17, 19, 43]⟩) (verified := [2, 3, 17, 19, 43])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime17
    · exact prime19
    · exact prime43
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime333341 : Nat.Prime 333341 := by
  apply check_sound (c := ⟨333341, 2, [2, 2, 5, 7, 2381]⟩) (verified := [2, 5, 7, 2381])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime7
    · exact prime2381
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime333367 : Nat.Prime 333367 := by
  apply check_sound (c := ⟨333367, 3, [2, 3, 11, 5051]⟩) (verified := [2, 3, 11, 5051])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime11
    · exact prime5051
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime333383 : Nat.Prime 333383 := by
  apply check_sound (c := ⟨333383, 5, [2, 7, 23813]⟩) (verified := [2, 7, 23813])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime23813
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime333397 : Nat.Prime 333397 := by
  apply check_sound (c := ⟨333397, 2, [2, 2, 3, 3, 3, 3, 3, 7, 7, 7]⟩) (verified := [2, 3, 7])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime333419 : Nat.Prime 333419 := by
  apply check_sound (c := ⟨333419, 2, [2, 47, 3547]⟩) (verified := [2, 47, 3547])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime47
    · exact prime3547
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime333439 : Nat.Prime 333439 := by
  apply check_sound (c := ⟨333439, 6, [2, 3, 7, 17, 467]⟩) (verified := [2, 3, 7, 17, 467])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime17
    · exact prime467
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime381301 : Nat.Prime 381301 := by
  apply check_sound (c := ⟨381301, 6, [2, 2, 3, 5, 5, 31, 41]⟩) (verified := [2, 3, 5, 31, 41])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime31
    · exact prime41
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime833377 : Nat.Prime 833377 := by
  apply check_sound (c := ⟨833377, 5, [2, 2, 2, 2, 2, 3, 8681]⟩) (verified := [2, 3, 8681])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime8681
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime923861 : Nat.Prime 923861 := by
  apply check_sound (c := ⟨923861, 2, [2, 2, 5, 7, 6599]⟩) (verified := [2, 5, 7, 6599])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime7
    · exact prime6599
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime3333263 : Nat.Prime 3333263 := by
  apply check_sound (c := ⟨3333263, 5, [2, 263, 6337]⟩) (verified := [2, 263, 6337])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime263
    · exact prime6337
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime3333277 : Nat.Prime 3333277 := by
  apply check_sound (c := ⟨3333277, 2, [2, 2, 3, 3, 53, 1747]⟩) (verified := [2, 3, 53, 1747])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime53
    · exact prime1747
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime3333401 : Nat.Prime 3333401 := by
  apply check_sound (c := ⟨3333401, 6, [2, 2, 2, 5, 5, 7, 2381]⟩) (verified := [2, 5, 7, 2381])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime7
    · exact prime2381
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime3333431 : Nat.Prime 3333431 := by
  apply check_sound (c := ⟨3333431, 17, [2, 5, 31, 10753]⟩) (verified := [2, 5, 31, 10753])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime31
    · exact prime10753
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime3333509 : Nat.Prime 3333509 := by
  apply check_sound (c := ⟨3333509, 2, [2, 2, 833377]⟩) (verified := [2, 833377])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime833377
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime33333193 : Nat.Prime 33333193 := by
  apply check_sound (c := ⟨33333193, 5, [2, 2, 2, 3, 3, 17, 113, 241]⟩) (verified := [2, 3, 17, 113, 241])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime17
    · exact prime113
    · exact prime241
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime33333241 : Nat.Prime 33333241 := by
  apply check_sound (c := ⟨33333241, 11, [2, 2, 2, 3, 5, 229, 1213]⟩) (verified := [2, 3, 5, 229, 1213])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime229
    · exact prime1213
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime33333281 : Nat.Prime 33333281 := by
  apply check_sound (c := ⟨33333281, 3, [2, 2, 2, 2, 2, 5, 208333]⟩) (verified := [2, 5, 208333])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime208333
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime33333523 : Nat.Prime 33333523 := by
  apply check_sound (c := ⟨33333523, 3, [2, 3, 37, 150151]⟩) (verified := [2, 3, 37, 150151])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime37
    · exact prime150151
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime79452047 : Nat.Prime 79452047 := by
  apply check_sound (c := ⟨79452047, 5, [2, 43, 923861]⟩) (verified := [2, 43, 923861])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime43
    · exact prime923861
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime333333293 : Nat.Prime 333333293 := by
  apply check_sound (c := ⟨333333293, 2, [2, 2, 2053, 40591]⟩) (verified := [2, 2053, 40591])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime2053
    · exact prime40591
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime333333379 : Nat.Prime 333333379 := by
  apply check_sound (c := ⟨333333379, 3, [2, 3, 3, 7, 7, 19, 19891]⟩) (verified := [2, 3, 7, 19, 19891])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime19
    · exact prime19891
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime456692107 : Nat.Prime 456692107 := by
  apply check_sound (c := ⟨456692107, 2, [2, 3, 13, 509, 11503]⟩) (verified := [2, 3, 13, 509, 11503])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime13
    · exact prime509
    · exact prime11503
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime555555521 : Nat.Prime 555555521 := by
  apply check_sound (c := ⟨555555521, 3, [2, 2, 2, 2, 2, 2, 5, 13, 83, 1609]⟩) (verified := [2, 5, 13, 83, 1609])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime13
    · exact prime83
    · exact prime1609
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime3333333127 : Nat.Prime 3333333127 := by
  apply check_sound (c := ⟨3333333127, 3, [2, 3, 555555521]⟩) (verified := [2, 3, 555555521])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime555555521
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime3333333173 : Nat.Prime 3333333173 := by
  apply check_sound (c := ⟨3333333173, 2, [2, 2, 13, 19, 877, 3847]⟩) (verified := [2, 13, 19, 877, 3847])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime13
    · exact prime19
    · exact prime877
    · exact prime3847
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime16666666619 : Nat.Prime 16666666619 := by
  apply check_sound (c := ⟨16666666619, 6, [2, 7, 17, 29, 571, 4229]⟩) (verified := [2, 7, 17, 29, 571, 4229])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime17
    · exact prime29
    · exact prime571
    · exact prime4229
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime33333333157 : Nat.Prime 33333333157 := by
  apply check_sound (c := ⟨33333333157, 5, [2, 2, 3, 3, 503, 653, 2819]⟩) (verified := [2, 3, 503, 653, 2819])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime503
    · exact prime653
    · exact prime2819
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime33333333239 : Nat.Prime 33333333239 := by
  apply check_sound (c := ⟨33333333239, 13, [2, 16666666619]⟩) (verified := [2, 16666666619])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime16666666619
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime33333333421 : Nat.Prime 33333333421 := by
  apply check_sound (c := ⟨33333333421, 2, [2, 2, 3, 5, 31, 47, 381301]⟩) (verified := [2, 3, 5, 31, 47, 381301])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime31
    · exact prime47
    · exact prime381301
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime42929058059 : Nat.Prime 42929058059 := by
  apply check_sound (c := ⟨42929058059, 2, [2, 47, 456692107]⟩) (verified := [2, 47, 456692107])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime47
    · exact prime456692107
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime294922628865331 : Nat.Prime 294922628865331 := by
  apply check_sound (c := ⟨294922628865331, 2, [2, 3, 5, 229, 42929058059]⟩) (verified := [2, 3, 5, 229, 42929058059])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime229
    · exact prime42929058059
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime541123261982431 : Nat.Prime 541123261982431 := by
  apply check_sound (c := ⟨541123261982431, 3, [2, 3, 5, 131, 1733, 79452047]⟩) (verified := [2, 3, 5, 131, 1733, 79452047])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime131
    · exact prime1733
    · exact prime79452047
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem prime3333333333333333333333333333333333443 : Nat.Prime 3333333333333333333333333333333333443 := by
  apply check_sound (c := ⟨3333333333333333333333333333333333443, 2, [2, 7, 71, 21013, 294922628865331, 541123261982431]⟩) (verified := [2, 7, 71, 21013, 294922628865331, 541123261982431])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime71
    · exact prime21013
    · exact prime294922628865331
    · exact prime541123261982431
  · decide +kernel

private theorem nth_prime {i p : ℕ} (hp : p.Prime) (hi : Nat.count Nat.Prime p = i) :
    Nat.nth Nat.Prime i = p := by
  rw [← hi]
  exact Nat.nth_count hp

private theorem witness (i p k v : ℕ) (hp : p.Prime) (hi : Nat.count Nat.Prime p = i - 1)
    (hk : 1 ≤ k) (heq : S_oeis_a114785.prefixed k p = v) (hv : v.Prime) :
    S_oeis_a114785.HasPrime i := by
  refine ⟨k, hk, ?_⟩
  rw [S_oeis_a114785.prime, nth_prime hp hi, heq]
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
    S_oeis_a114785.HasPrime n := by
  interval_cases n
  · exact witness 4 7 1 37 (by norm_num) count4
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 5 11 1 311 (by norm_num) count5
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 6 13 1 313 (by norm_num) count6
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 7 17 1 317 (by norm_num) count7
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 8 19 2 3319 (by norm_num) count8
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 9 23 2 3323 (by norm_num) count9
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 10 29 2 3329 (by norm_num) count10
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 11 31 1 331 (by norm_num) count11
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 12 37 1 337 (by norm_num) count12
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 13 41 4 333341 (by norm_num) count13
      (by decide) (by decide +kernel) prime333341

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem block14 (n : ℕ) (lo : 14 ≤ n) (hi : n ≤ 23) :
    S_oeis_a114785.HasPrime n := by
  interval_cases n
  · exact witness 14 43 2 3343 (by norm_num) count14
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 15 47 1 347 (by norm_num) count15
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 16 53 1 353 (by norm_num) count16
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 17 59 1 359 (by norm_num) count17
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 18 61 2 3361 (by norm_num) count18
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 19 67 1 367 (by norm_num) count19
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 20 71 2 3371 (by norm_num) count20
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 21 73 1 373 (by norm_num) count21
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 22 79 1 379 (by norm_num) count22
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 23 83 1 383 (by norm_num) count23
      (by decide) (by decide +kernel) (by norm_num)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem block24 (n : ℕ) (lo : 24 ≤ n) (hi : n ≤ 33) :
    S_oeis_a114785.HasPrime n := by
  interval_cases n
  · exact witness 24 89 1 389 (by norm_num) count24
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 25 97 1 397 (by norm_num) count25
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 26 101 3 333101 (by norm_num) count26
      (by decide) (by decide +kernel) prime333101
  · exact witness 27 103 3 333103 (by norm_num) count27
      (by decide) (by decide +kernel) prime333103
  · exact witness 28 107 2 33107 (by norm_num) count28
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 29 109 1 3109 (by norm_num) count29
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 30 113 2 33113 (by norm_num) count30
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 31 127 7 3333333127 (by norm_num) count31
      (by decide) (by decide +kernel) prime3333333127
  · exact witness 32 131 3 333131 (by norm_num) count32
      (by decide) (by decide +kernel) prime333131
  · exact witness 33 137 1 3137 (by norm_num) count33
      (by decide) (by decide +kernel) (by norm_num)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem block34 (n : ℕ) (lo : 34 ≤ n) (hi : n ≤ 43) :
    S_oeis_a114785.HasPrime n := by
  interval_cases n
  · exact witness 34 139 3 333139 (by norm_num) count34
      (by decide) (by decide +kernel) prime333139
  · exact witness 35 149 2 33149 (by norm_num) count35
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 36 151 2 33151 (by norm_num) count36
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 37 157 8 33333333157 (by norm_num) count37
      (by decide) (by decide +kernel) prime33333333157
  · exact witness 38 163 1 3163 (by norm_num) count38
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 39 167 1 3167 (by norm_num) count39
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 40 173 7 3333333173 (by norm_num) count40
      (by decide) (by decide +kernel) prime3333333173
  · exact witness 41 179 2 33179 (by norm_num) count41
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 42 181 1 3181 (by norm_num) count42
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 43 191 1 3191 (by norm_num) count43
      (by decide) (by decide +kernel) (by norm_num)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem block44 (n : ℕ) (lo : 44 ≤ n) (hi : n ≤ 53) :
    S_oeis_a114785.HasPrime n := by
  interval_cases n
  · exact witness 44 193 5 33333193 (by norm_num) count44
      (by decide) (by decide +kernel) prime33333193
  · exact witness 45 197 3 333197 (by norm_num) count45
      (by decide) (by decide +kernel) prime333197
  · exact witness 46 199 2 33199 (by norm_num) count46
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 47 211 2 33211 (by norm_num) count47
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 48 223 2 33223 (by norm_num) count48
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 49 227 3 333227 (by norm_num) count49
      (by decide) (by decide +kernel) prime333227
  · exact witness 50 229 1 3229 (by norm_num) count50
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 51 233 3 333233 (by norm_num) count51
      (by decide) (by decide +kernel) prime333233
  · exact witness 52 239 8 33333333239 (by norm_num) count52
      (by decide) (by decide +kernel) prime33333333239
  · exact witness 53 241 5 33333241 (by norm_num) count53
      (by decide) (by decide +kernel) prime33333241

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem block54 (n : ℕ) (lo : 54 ≤ n) (hi : n ≤ 63) :
    S_oeis_a114785.HasPrime n := by
  interval_cases n
  · exact witness 54 251 1 3251 (by norm_num) count54
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 55 257 1 3257 (by norm_num) count55
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 56 263 4 3333263 (by norm_num) count56
      (by decide) (by decide +kernel) prime3333263
  · exact witness 57 269 3 333269 (by norm_num) count57
      (by decide) (by decide +kernel) prime333269
  · exact witness 58 271 1 3271 (by norm_num) count58
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 59 277 4 3333277 (by norm_num) count59
      (by decide) (by decide +kernel) prime3333277
  · exact witness 60 281 5 33333281 (by norm_num) count60
      (by decide) (by decide +kernel) prime33333281
  · exact witness 61 283 3 333283 (by norm_num) count61
      (by decide) (by decide +kernel) prime333283
  · exact witness 62 293 6 333333293 (by norm_num) count62
      (by decide) (by decide +kernel) prime333333293
  · exact witness 63 307 1 3307 (by norm_num) count63
      (by decide) (by decide +kernel) (by norm_num)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem block64 (n : ℕ) (lo : 64 ≤ n) (hi : n ≤ 73) :
    S_oeis_a114785.HasPrime n := by
  interval_cases n
  · exact witness 64 311 2 33311 (by norm_num) count64
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 65 313 1 3313 (by norm_num) count65
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 66 317 2 33317 (by norm_num) count66
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 67 331 1 3331 (by norm_num) count67
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 68 337 3 333337 (by norm_num) count68
      (by decide) (by decide +kernel) prime333337
  · exact witness 69 347 1 3347 (by norm_num) count69
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 70 349 2 33349 (by norm_num) count70
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 71 353 2 33353 (by norm_num) count71
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 72 359 1 3359 (by norm_num) count72
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 73 367 3 333367 (by norm_num) count73
      (by decide) (by decide +kernel) prime333367

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem block74 (n : ℕ) (lo : 74 ≤ n) (hi : n ≤ 83) :
    S_oeis_a114785.HasPrime n := by
  interval_cases n
  · exact witness 74 373 1 3373 (by norm_num) count74
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 75 379 6 333333379 (by norm_num) count75
      (by decide) (by decide +kernel) prime333333379
  · exact witness 76 383 3 333383 (by norm_num) count76
      (by decide) (by decide +kernel) prime333383
  · exact witness 77 389 1 3389 (by norm_num) count77
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 78 397 3 333397 (by norm_num) count78
      (by decide) (by decide +kernel) prime333397
  · exact witness 79 401 4 3333401 (by norm_num) count79
      (by decide) (by decide +kernel) prime3333401
  · exact witness 80 409 2 33409 (by norm_num) count80
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 81 419 3 333419 (by norm_num) count81
      (by decide) (by decide +kernel) prime333419
  · exact witness 82 421 8 33333333421 (by norm_num) count82
      (by decide) (by decide +kernel) prime33333333421
  · exact witness 83 431 4 3333431 (by norm_num) count83
      (by decide) (by decide +kernel) prime3333431

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem block84 (n : ℕ) (lo : 84 ≤ n) (hi : n ≤ 93) :
    S_oeis_a114785.HasPrime n := by
  interval_cases n
  · exact witness 84 433 1 3433 (by norm_num) count84
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 85 439 3 333439 (by norm_num) count85
      (by decide) (by decide +kernel) prime333439
  · exact witness 86 443 34 3333333333333333333333333333333333443 (by norm_num) count86
      (by decide) (by decide +kernel) prime3333333333333333333333333333333333443
  · exact witness 87 449 1 3449 (by norm_num) count87
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 88 457 1 3457 (by norm_num) count88
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 89 461 1 3461 (by norm_num) count89
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 90 463 1 3463 (by norm_num) count90
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 91 467 1 3467 (by norm_num) count91
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 92 479 2 33479 (by norm_num) count92
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 93 487 2 33487 (by norm_num) count93
      (by decide) (by decide +kernel) (by norm_num)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem block94 (n : ℕ) (lo : 94 ≤ n) (hi : n ≤ 100) :
    S_oeis_a114785.HasPrime n := by
  interval_cases n
  · exact witness 94 491 1 3491 (by norm_num) count94
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 95 499 1 3499 (by norm_num) count95
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 96 503 2 33503 (by norm_num) count96
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 97 509 4 3333509 (by norm_num) count97
      (by decide) (by decide +kernel) prime3333509
  · exact witness 98 521 2 33521 (by norm_num) count98
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness 99 523 5 33333523 (by norm_num) count99
      (by decide) (by decide +kernel) prime33333523
  · exact witness 100 541 1 3541 (by norm_num) count100
      (by decide) (by decide +kernel) (by norm_num)

theorem bounded : R_oeis_a114785_R1.H1 := by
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

end OMA.A114785Certificate

theorem OMA.solution : OMA.R_oeis_a114785_R1.H1 := OMA.A114785Certificate.bounded
