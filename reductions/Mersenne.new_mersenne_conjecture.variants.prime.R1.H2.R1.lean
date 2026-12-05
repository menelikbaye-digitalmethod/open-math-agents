import OMAReductions.R_Mersenne_new_mersenne_conjecture_variants_prime_R1

/-!
# Four residual families for the New Mersenne Conjecture

The prime special exponents at most 131071 are covered by explicit certificates.
The remaining witnesses are Fermat numbers, Mersenne primes, and two sieved
families of the form `4 ^ k + 3` and `4 ^ k - 3`.
-/

open Mersenne

namespace OMA.R_Mersenne_new_mersenne_conjecture_variants_prime_R1_H2_R1

private theorem prime_dvd_factor_list {q : ℕ} (hq : q.Prime) (factors : List ℕ)
    (hf : ∀ f ∈ factors, Nat.Prime f) (hd : q ∣ factors.prod) : q ∈ factors := by
  induction factors with
  | nil => exact (hq.not_dvd_one (by simpa using hd)).elim
  | cons f fs ih =>
    rw [List.prod_cons, hq.dvd_mul] at hd
    rcases hd with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.dvd_prime_two_le
        (hf f List.mem_cons_self) hq.two_le).mp h))
    · exact List.mem_cons_of_mem _ (ih (fun g hg => hf g (List.mem_cons_of_mem _ hg)) h)

private theorem not_prime_of_proper_factor {n d : ℕ} (hd : d ∣ n) (h1 : 1 < d) (h2 : d < n) :
    ¬ n.Prime := by
  intro h
  have he := (Nat.dvd_prime_two_le h h1).1 hd
  omega

private theorem not_prime_of_fermat_witness {n a : ℕ} (ha : 0 < a) (han : a < n)
    (h : (a : ZMod n) ^ (n - 1) ≠ 1) : ¬ n.Prime := by
  intro hp
  have : Fact n.Prime := ⟨hp⟩
  have hn : (a : ZMod n) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt ha han
  exact h (ZMod.pow_card_sub_one_eq_one hn)

private theorem lucas_prime_715827883 : Nat.Prime 715827883 := by
  let factors : List ℕ := [2, 3, 7, 11, 31, 151, 331]
  have hf : ∀ f ∈ factors, Nat.Prime f := by
    intro f hm
    simp only [factors, List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  have he : factors.prod = 715827883 - 1 := by decide
  refine lucas_primality 715827883 5 (by reduce_mod_char) ?_
  intro d hd hp
  have hm := prime_dvd_factor_list hd factors hf (by simpa only [he] using hp)
  simp only [factors, List.mem_cons, List.mem_nil_iff, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private theorem lucas_prime_768614336404564651 : Nat.Prime 768614336404564651 := by
  let factors : List ℕ := [2, 3, 5, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321]
  have hf : ∀ f ∈ factors, Nat.Prime f := by
    intro f hm
    simp only [factors, List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  have he : factors.prod = 768614336404564651 - 1 := by decide
  refine lucas_primality 768614336404564651 3 (by reduce_mod_char) ?_
  intro d hd hp
  have hm := prime_dvd_factor_list hd factors hf (by simpa only [he] using hp)
  simp only [factors, List.mem_cons, List.mem_nil_iff, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private theorem lucas_prime_77158673929 : Nat.Prime 77158673929 := by
  let factors : List ℕ := [2, 2, 2, 3, 3, 3, 7, 73, 699053]
  have hf : ∀ f ∈ factors, Nat.Prime f := by
    intro f hm
    simp only [factors, List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  have he : factors.prod = 77158673929 - 1 := by decide
  refine lucas_primality 77158673929 11 (by reduce_mod_char) ?_
  intro d hd hp
  have hm := prime_dvd_factor_list hd factors hf (by simpa only [he] using hp)
  simp only [factors, List.mem_cons, List.mem_nil_iff, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private theorem lucas_prime_56713727820156410577229101238628035243 : Nat.Prime 56713727820156410577229101238628035243 := by
  let factors : List ℕ := [2, 3, 3, 7, 7, 19, 43, 73, 127, 337, 5419, 92737, 649657, 77158673929]
  have hf : ∀ f ∈ factors, Nat.Prime f := by
    intro f hm
    simp only [factors, List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact lucas_prime_77158673929 | norm_num
  have he : factors.prod = 56713727820156410577229101238628035243 - 1 := by decide
  refine lucas_primality 56713727820156410577229101238628035243 3 (by reduce_mod_char) ?_
  intro d hd hp
  have hm := prime_dvd_factor_list hd factors hf (by simpa only [he] using hp)
  simp only [factors, List.mem_cons, List.mem_nil_iff, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private theorem small_7 : (mersenne 7).Prime ↔ Nat.GivesWagstaffPrime 7 := by
  have hm : (mersenne 7).Prime := by
    apply lucas_lehmer_sufficiency 7 (by decide)
    norm_num
  have hw : Nat.GivesWagstaffPrime 7 := by
    exact ⟨by decide, by norm_num⟩
  exact ⟨fun _ => hw, fun _ => hm⟩

private theorem small_13 : (mersenne 13).Prime ↔ Nat.GivesWagstaffPrime 13 := by
  have hm : (mersenne 13).Prime := by
    apply lucas_lehmer_sufficiency 13 (by decide)
    norm_num
  have hw : Nat.GivesWagstaffPrime 13 := by
    exact ⟨by decide, by norm_num⟩
  exact ⟨fun _ => hw, fun _ => hm⟩

private theorem small_17 : (mersenne 17).Prime ↔ Nat.GivesWagstaffPrime 17 := by
  have hm : (mersenne 17).Prime := by
    apply lucas_lehmer_sufficiency 17 (by decide)
    norm_num
  have hw : Nat.GivesWagstaffPrime 17 := by
    exact ⟨by decide, by norm_num⟩
  exact ⟨fun _ => hw, fun _ => hm⟩

private theorem small_19 : (mersenne 19).Prime ↔ Nat.GivesWagstaffPrime 19 := by
  have hm : (mersenne 19).Prime := by
    apply lucas_lehmer_sufficiency 19 (by decide)
    norm_num
  have hw : Nat.GivesWagstaffPrime 19 := by
    exact ⟨by decide, by norm_num⟩
  exact ⟨fun _ => hw, fun _ => hm⟩

private theorem small_31 : (mersenne 31).Prime ↔ Nat.GivesWagstaffPrime 31 := by
  have hm : (mersenne 31).Prime := by
    apply lucas_lehmer_sufficiency 31 (by decide)
    norm_num
  have hw : Nat.GivesWagstaffPrime 31 := by
    refine ⟨by decide, ?_⟩
    exact lucas_prime_715827883
  exact ⟨fun _ => hw, fun _ => hm⟩

private theorem small_61 : (mersenne 61).Prime ↔ Nat.GivesWagstaffPrime 61 := by
  have hm : (mersenne 61).Prime := by
    apply lucas_lehmer_sufficiency 61 (by decide)
    norm_num
  have hw : Nat.GivesWagstaffPrime 61 := by
    refine ⟨by decide, ?_⟩
    exact lucas_prime_768614336404564651
  exact ⟨fun _ => hw, fun _ => hm⟩

private theorem small_127 : (mersenne 127).Prime ↔ Nat.GivesWagstaffPrime 127 := by
  have hm : (mersenne 127).Prime := by
    apply lucas_lehmer_sufficiency 127 (by decide)
    norm_num
  have hw : Nat.GivesWagstaffPrime 127 := by
    refine ⟨by decide, ?_⟩
    exact lucas_prime_56713727820156410577229101238628035243
  exact ⟨fun _ => hw, fun _ => hm⟩

private theorem mersenne_factor_certificate {p q bits : ℕ} (hq : 1 < q)
    (hsmall : q + 1 < (2 : ℕ) ^ bits) (hbits : bits ≤ p)
    (hmod : (2 : ZMod q) ^ p = 1) : ¬ (mersenne p).Prime := by
  have hsize := hsmall.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hbits)
  have hd : q ∣ mersenne p := by
    apply (ZMod.natCast_eq_zero_iff _ _).1
    have hpos : 1 ≤ (2 : ℕ) ^ p := by omega
    simpa only [mersenne, Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      sub_eq_zero] using hmod
  exact not_prime_of_proper_factor hd hq (by unfold mersenne; omega)

private theorem wagstaff_factor_certificate {p q bits : ℕ} (hq : 1 < q)
    (hsmall : 3 * (q + 1) ≤ (2 : ℕ) ^ bits) (hbits : bits ≤ p)
    (hmod : (2 : ZMod (3 * q)) ^ p + 1 = 0) : ¬ Nat.GivesWagstaffPrime p := by
  have hsize := hsmall.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hbits)
  have hd : 3 * q ∣ (2 : ℕ) ^ p + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).1
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hmod
  obtain ⟨k, hk⟩ := hd
  have hqk : q ∣ ((2 : ℕ) ^ p + 1) / 3 := by
    refine ⟨k, ?_⟩
    rw [hk, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
  intro hp
  exact not_prime_of_proper_factor hqk hq (by omega) hp.2

private theorem small_67 : (mersenne 67).Prime ↔ Nat.GivesWagstaffPrime 67 := by
  apply iff_of_false
  · refine mersenne_factor_certificate (q := 193707721) (bits := 28)
      (by decide) (by decide) (by decide) ?_
    reduce_mod_char
  · refine wagstaff_factor_certificate (q := 7327657) (bits := 25)
      (by decide) (by decide) (by decide) ?_
    reduce_mod_char

private theorem small_257 : (mersenne 257).Prime ↔ Nat.GivesWagstaffPrime 257 := by
  apply iff_of_false
  · refine mersenne_factor_certificate (q := 535006138814359) (bits := 49)
      (by decide) (by decide) (by decide) ?_
    rw [show 257 = 128 * 2 + 1 by decide, pow_add, pow_mul]
    reduce_mod_char
  · refine wagstaff_factor_certificate (q := 37239639534523) (bits := 47)
      (by decide) (by decide) (by decide) ?_
    rw [show 257 = 128 * 2 + 1 by decide, pow_add, pow_mul]
    reduce_mod_char

private theorem small_1021 : (mersenne 1021).Prime ↔ Nat.GivesWagstaffPrime 1021 := by
  apply iff_of_false
  · refine mersenne_factor_certificate (q := 40841) (bits := 16)
      (by decide) (by decide) (by decide) ?_
    rw [show 1021 = 128 * 7 + 125 by decide, pow_add, pow_mul]
    reduce_mod_char
  · refine wagstaff_factor_certificate (q := 10211) (bits := 15)
      (by decide) (by decide) (by decide) ?_
    rw [show 1021 = 128 * 7 + 125 by decide, pow_add, pow_mul]
    reduce_mod_char

private theorem small_4093 : (mersenne 4093).Prime ↔ Nat.GivesWagstaffPrime 4093 := by
  apply iff_of_false
  · refine mersenne_factor_certificate (q := 2397911088359) (bits := 42)
      (by decide) (by decide) (by decide) ?_
    rw [show 4093 = 128 * 31 + 125 by decide, pow_add, pow_mul]
    reduce_mod_char
  · refine wagstaff_factor_certificate (q := 3732912210059) (bits := 44)
      (by decide) (by decide) (by decide) ?_
    rw [show 4093 = 128 * 31 + 125 by decide, pow_add, pow_mul]
    reduce_mod_char

private theorem small_4099 : (mersenne 4099).Prime ↔ Nat.GivesWagstaffPrime 4099 := by
  apply iff_of_false
  · refine mersenne_factor_certificate (q := 73783) (bits := 17)
      (by decide) (by decide) (by decide) ?_
    rw [show 4099 = 128 * 32 + 3 by decide, pow_add, pow_mul]
    reduce_mod_char
  · refine wagstaff_factor_certificate (q := 2164273) (bits := 23)
      (by decide) (by decide) (by decide) ?_
    rw [show 4099 = 128 * 32 + 3 by decide, pow_add, pow_mul]
    reduce_mod_char

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem small_8191 : (mersenne 8191).Prime ↔ Nat.GivesWagstaffPrime 8191 := by
  apply iff_of_false
  · refine mersenne_factor_certificate (q := 338193759479) (bits := 39)
      (by decide) (by decide) (by decide) ?_
    rw [show 8191 = 128 * 63 + 127 by decide, pow_add, pow_mul]
    reduce_mod_char
  · intro hw
    have hp := hw.2
    have he : (2 : ℕ) ^ 8191 = ((2 : ℕ) ^ 128) ^ 63 * 2 ^ 127 := by
      rw [show 8191 = 128 * 63 + 127 by decide, pow_add, pow_mul]
    rw [he] at hp
    refine not_prime_of_fermat_witness (a := 3) (by decide) (by decide) ?_ hp
    reduce_mod_char
    decide

private theorem small_16381 : (mersenne 16381).Prime ↔ Nat.GivesWagstaffPrime 16381 := by
  apply iff_of_false
  · refine mersenne_factor_certificate (q := 8114899840326779533679915276470289950126585679) (bits := 153)
      (by decide) (by decide) (by decide) ?_
    rw [show 16381 = 128 * 127 + 125 by decide, pow_add, pow_mul]
    reduce_mod_char
  · refine wagstaff_factor_certificate (q := 163811) (bits := 19)
      (by decide) (by decide) (by decide) ?_
    rw [show 16381 = 128 * 127 + 125 by decide, pow_add, pow_mul]
    reduce_mod_char

private theorem small_65537 : (mersenne 65537).Prime ↔ Nat.GivesWagstaffPrime 65537 := by
  apply iff_of_false
  · refine mersenne_factor_certificate (q := 513668017883326358119) (bits := 69)
      (by decide) (by decide) (by decide) ?_
    rw [show 65537 = 128 * (128 * 4 + 0) + 1 by decide, pow_add, pow_mul]
    rw [pow_add, pow_mul]
    reduce_mod_char
  · refine wagstaff_factor_certificate (q := 13091975735977) (bits := 46)
      (by decide) (by decide) (by decide) ?_
    rw [show 65537 = 128 * (128 * 4 + 0) + 1 by decide, pow_add, pow_mul]
    rw [pow_add, pow_mul]
    reduce_mod_char

private theorem small_65539 : (mersenne 65539).Prime ↔ Nat.GivesWagstaffPrime 65539 := by
  apply iff_of_false
  · refine mersenne_factor_certificate (q := 3354489977369) (bits := 42)
      (by decide) (by decide) (by decide) ?_
    rw [show 65539 = 128 * (128 * 4 + 0) + 3 by decide, pow_add, pow_mul]
    rw [pow_add, pow_mul]
    reduce_mod_char
  · refine wagstaff_factor_certificate (q := 58599599603) (bits := 38)
      (by decide) (by decide) (by decide) ?_
    rw [show 65539 = 128 * (128 * 4 + 0) + 3 by decide, pow_add, pow_mul]
    rw [pow_add, pow_mul]
    reduce_mod_char

private theorem small_131071 : (mersenne 131071).Prime ↔ Nat.GivesWagstaffPrime 131071 := by
  apply iff_of_false
  · refine mersenne_factor_certificate (q := 231733529) (bits := 28)
      (by decide) (by decide) (by decide) ?_
    rw [show 131071 = 128 * (128 * 7 + 127) + 127 by decide, pow_add, pow_mul]
    rw [pow_add, pow_mul]
    reduce_mod_char
  · refine wagstaff_factor_certificate (q := 2883563) (bits := 24)
      (by decide) (by decide) (by decide) ?_
    rw [show 131071 = 128 * (128 * 7 + 127) + 127 by decide, pow_add, pow_mul]
    rw [pow_add, pow_mul]
    reduce_mod_char

set_option maxHeartbeats 1000000 in
private theorem small_exponent_list {p : ℕ} (h7 : 7 ≤ p) (hle : p ≤ 131071) (hp : p.Prime)
    (hs : Nat.IsSpecialForm p) :
    p = 7 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 31 ∨ p = 61 ∨
      p = 67 ∨ p = 127 ∨ p = 257 ∨ p = 1021 ∨ p = 4093 ∨ p = 4099 ∨ p = 8191 ∨
      p = 16381 ∨ p = 65537 ∨ p = 65539 ∨ p = 131071 := by
  obtain ⟨k, he | he | he | he⟩ := hs
  · have hk : k ≤ 17 := by
      by_contra! h
      have hl := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h
      norm_num at hl
      omega
    interval_cases k <;> norm_num at he <;> subst p <;> first | omega | norm_num at hp
  · have hk : k ≤ 17 := by
      by_contra! h
      have hl := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h
      norm_num at hl
      omega
    interval_cases k <;> norm_num at he <;> subst p <;> first | omega | norm_num at hp
  · have hk : k ≤ 8 := by
      by_contra! h
      have hl := Nat.pow_le_pow_right (by decide : 0 < (4 : ℕ)) h
      norm_num at hl
      omega
    interval_cases k <;> norm_num at he <;> subst p <;> first | omega | norm_num at hp
  · have hk : k ≤ 8 := by
      by_contra! h
      have hl := Nat.pow_le_pow_right (by decide : 0 < (4 : ℕ)) h
      norm_num at hl
      omega
    interval_cases k <;> norm_num at he <;> subst p <;> first | omega | norm_num at hp

private theorem checked_small {p : ℕ} (h7 : 7 ≤ p) (hle : p ≤ 131071) (hp : p.Prime)
    (hs : Nat.IsSpecialForm p) : (mersenne p).Prime ↔ Nat.GivesWagstaffPrime p := by
  rcases small_exponent_list h7 hle hp hs with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small_7
  · exact small_13
  · exact small_17
  · exact small_19
  · exact small_31
  · exact small_61
  · exact small_67
  · exact small_127
  · exact small_257
  · exact small_1021
  · exact small_4093
  · exact small_4099
  · exact small_8191
  · exact small_16381
  · exact small_65537
  · exact small_65539
  · exact small_131071

private theorem four_mod_period (k period m : ℕ) (h : (4 : ℕ) ^ period ≡ 1 [MOD m]) :
    (4 : ℕ) ^ k ≡ 4 ^ (k % period) [MOD m] := by
  calc
    (4 : ℕ) ^ k = 4 ^ (k % period) * (4 ^ period) ^ (k / period) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ 4 ^ (k % period) * 1 ^ (k / period) [MOD m] := (Nat.ModEq.refl _).mul (h.pow _)
    _ = 4 ^ (k % period) := by simp

private theorem large_four_pow {k : ℕ} (hk : 6 ≤ k) : 4096 ≤ (4 : ℕ) ^ k :=
  Nat.pow_le_pow_right (by decide : 0 < (4 : ℕ)) hk

private theorem plus_residues {k : ℕ} (hk : 6 ≤ k) (hp : ((4 : ℕ) ^ k + 3).Prime) :
    k % 6 = 0 ∨ k % 6 = 2 ∨ k % 6 = 3 := by
  have hsize := large_four_pow hk
  have h7 : k % 3 ≠ 1 := by
    intro hm
    have hc := four_mod_period k 3 7 (by decide)
    rw [hm] at hc
    have hr : (4 : ℕ) ^ k % 7 = 4 := hc
    have hd : 7 ∣ (4 : ℕ) ^ k + 3 := Nat.dvd_iff_mod_eq_zero.2 (by omega)
    exact not_prime_of_proper_factor hd (by decide) (by omega) hp
  have h13 : k % 6 ≠ 5 := by
    intro hm
    have hc := four_mod_period k 6 13 (by decide)
    rw [hm] at hc
    have hr : (4 : ℕ) ^ k % 13 = 10 := hc
    have hd : 13 ∣ (4 : ℕ) ^ k + 3 := Nat.dvd_iff_mod_eq_zero.2 (by omega)
    exact not_prime_of_proper_factor hd (by decide) (by omega) hp
  omega

private theorem minus_residues {k : ℕ} (hk : 6 ≤ k) (hp : ((4 : ℕ) ^ k - 3).Prime) :
    k % 6 ≠ 2 ∧ k % 5 ≠ 4 := by
  have hsize := large_four_pow hk
  constructor
  · intro hm
    have hc := four_mod_period k 6 13 (by decide)
    rw [hm] at hc
    have hr : (4 : ℕ) ^ k % 13 = 3 := hc
    have hd : 13 ∣ (4 : ℕ) ^ k - 3 := Nat.dvd_iff_mod_eq_zero.2 (by omega)
    exact not_prime_of_proper_factor hd (by decide) (by omega) hp
  · intro hm
    have hc := four_mod_period k 5 11 (by decide)
    rw [hm] at hc
    have hr : (4 : ℕ) ^ k % 11 = 3 := hc
    have hd : 11 ∣ (4 : ℕ) ^ k - 3 := Nat.dvd_iff_mod_eq_zero.2 (by omega)
    exact not_prime_of_proper_factor hd (by decide) (by omega) hp

private theorem large_mersenne_index {k : ℕ} (hlarge : 131071 < mersenne k)
    (hp : (mersenne k).Prime) : 19 ≤ k := by
  by_contra! hk
  have hk' : 18 ≤ k := by
    by_contra! h
    have hl := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show k ≤ 17 by omega)
    norm_num at hl
    unfold mersenne at hlarge
    omega
  have he : k = 18 := by omega
  subst k
  norm_num [mersenne] at hp

private theorem fermat_factor_certificate {k q bits : ℕ} (hq : 1 < q)
    (hsmall : q < (2 : ℕ) ^ bits) (hbits : bits ≤ 2 ^ k)
    (hmod : (2 : ZMod q) ^ (2 ^ k) + 1 = 0) : ¬ (Nat.fermatNumber k).Prime := by
  have hd : q ∣ Nat.fermatNumber k := by
    apply (ZMod.natCast_eq_zero_iff _ _).1
    simpa only [Nat.fermatNumber, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hmod
  have hlt : q < (2 : ℕ) ^ (2 ^ k) :=
    hsmall.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hbits)
  exact not_prime_of_proper_factor hd hq (by unfold Nat.fermatNumber; omega)

private theorem early_fermat_composite {k : ℕ} (hk5 : 5 ≤ k) (hk19 : k ≤ 19) :
    ¬ (Nat.fermatNumber k).Prime := by
  interval_cases k
  · exact fermat_factor_certificate (q := 641) (bits := 10)
      (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact fermat_factor_certificate (q := 274177) (bits := 19)
      (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact fermat_factor_certificate (q := 59649589127497217) (bits := 56)
      (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact fermat_factor_certificate (q := 1238926361552897) (bits := 51)
      (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact fermat_factor_certificate (q := 2424833) (bits := 22)
      (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact fermat_factor_certificate (q := 45592577) (bits := 26)
      (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact fermat_factor_certificate (q := 319489) (bits := 19)
      (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact fermat_factor_certificate (q := 114689) (bits := 17)
      (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact fermat_factor_certificate (q := 2710954639361) (bits := 42)
      (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact fermat_factor_certificate (q := 116928085873074369829035993834596371340386703423373313) (bits := 177)
      (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact fermat_factor_certificate (q := 1214251009) (bits := 31)
      (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact fermat_factor_certificate (q := 825753601) (bits := 30)
      (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact fermat_factor_certificate (q := 31065037602817) (bits := 45)
      (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact fermat_factor_certificate (q := 13631489) (bits := 24)
      (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact fermat_factor_certificate (q := 70525124609) (bits := 37)
      (by decide) (by decide) (by decide) (by reduce_mod_char)

def H1 : Prop :=
  ∀ k : ℕ, 20 ≤ k → (Nat.fermatNumber k).Prime → ¬ (2 * Nat.fermatNumber k + 1).Prime →
    ((mersenne (Nat.fermatNumber k)).Prime ↔ Nat.GivesWagstaffPrime (Nat.fermatNumber k))

def H2 : Prop :=
  ∀ k : ℕ, 19 ≤ k → k.Prime → (mersenne k).Prime → ¬ (2 * mersenne k + 1).Prime →
    ((mersenne (mersenne k)).Prime ↔ Nat.GivesWagstaffPrime (mersenne k))

def H3 : Prop :=
  ∀ k : ℕ, 9 ≤ k → (k % 6 = 0 ∨ k % 6 = 2 ∨ k % 6 = 3) →
    ((4 : ℕ) ^ k + 3).Prime → ¬ (2 * (4 ^ k + 3) + 1).Prime →
    ((mersenne (4 ^ k + 3)).Prime ↔ Nat.GivesWagstaffPrime (4 ^ k + 3))

def H4 : Prop :=
  ∀ k : ℕ, 9 ≤ k → k % 6 ≠ 2 → k % 5 ≠ 4 →
    ((4 : ℕ) ^ k - 3).Prime → ¬ (2 * (4 ^ k - 3) + 1).Prime →
    ((mersenne (4 ^ k - 3)).Prime ↔ Nat.GivesWagstaffPrime (4 ^ k - 3))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Mersenne_new_mersenne_conjecture_variants_prime_R1.H2 := by
  intro hF hM hPlus hMinus p h7 hp _ hq hs
  by_cases hsmall : p ≤ 131071
  · exact checked_small h7 hsmall hp hs
  have hlarge : 131071 < p := by omega
  obtain ⟨k, he | he | he | he⟩ := hs
  · have hk0 : k ≠ 0 := by
      rintro rfl
      norm_num at he
      omega
    have hp' : ((2 : ℕ) ^ k + 1).Prime := he ▸ hp
    obtain ⟨t, ht⟩ := Nat.pow_of_pow_add_prime (by decide) hk0 hp'
    subst k
    change p = Nat.fermatNumber t at he
    subst p
    have ht5 : 5 ≤ t := by
      by_contra! h
      have hl := Nat.fermatNumber_mono (show t ≤ 4 by omega)
      have hv : Nat.fermatNumber 4 = 65537 := by decide
      omega
    have ht20 : 20 ≤ t := by
      by_contra! h
      exact early_fermat_composite ht5 (by omega) hp
    exact hF t ht20 hp hq
  · change p = mersenne k at he
    subst p
    exact hM k (large_mersenne_index hlarge hp) hp.of_mersenne hp hq
  · subst p
    have hk : 9 ≤ k := by
      by_contra! h
      have hl := Nat.pow_le_pow_right (by decide : 0 < (4 : ℕ)) (show k ≤ 8 by omega)
      norm_num at hl
      omega
    exact hPlus k hk (plus_residues (by omega) hp) hp hq
  · subst p
    have hk : 9 ≤ k := by
      by_contra! h
      have hl := Nat.pow_le_pow_right (by decide : 0 < (4 : ℕ)) (show k ≤ 8 by omega)
      norm_num at hl
      omega
    obtain ⟨h13, h11⟩ := minus_residues (by omega) hp
    exact hMinus k hk h13 h11 hp hq

theorem converse (h : OMA.R_Mersenne_new_mersenne_conjecture_variants_prime_R1.H2) :
    H1 ∧ H2 ∧ H3 ∧ H4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk hp hq
    have h7 : 7 ≤ Nat.fermatNumber k := (show 7 ≤ Nat.fermatNumber 4 by decide).trans
      (Nat.fermatNumber_mono (show 4 ≤ k by omega))
    exact h _ h7 hp (hp.odd_of_ne_two (by omega)) hq ⟨2 ^ k, Or.inl rfl⟩
  · intro k hk _ hp hq
    have hl : 524288 ≤ (2 : ℕ) ^ k := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk
    have h7 : 7 ≤ mersenne k := by unfold mersenne; omega
    exact h _ h7 hp (hp.odd_of_ne_two (by omega)) hq ⟨k, Or.inr (Or.inl rfl)⟩
  · intro k hk _ hp hq
    have hs := large_four_pow (show 6 ≤ k by omega)
    have h7 : 7 ≤ (4 : ℕ) ^ k + 3 := by omega
    exact h _ h7 hp (hp.odd_of_ne_two (by omega)) hq ⟨k, Or.inr (Or.inr (Or.inl rfl))⟩
  · intro k hk _ _ hp hq
    have hs := large_four_pow (show 6 ≤ k by omega)
    have h7 : 7 ≤ (4 : ℕ) ^ k - 3 := by omega
    exact h _ h7 hp (hp.odd_of_ne_two (by omega)) hq ⟨k, Or.inr (Or.inr (Or.inr rfl))⟩

end OMA.R_Mersenne_new_mersenne_conjecture_variants_prime_R1_H2_R1
