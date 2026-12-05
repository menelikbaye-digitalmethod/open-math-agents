import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
# Higher exponents of 137089 in the Fermat-six branch

Split the exponent into odd multiples of 256, odd multiples of 512,
and multiples of 1024. In the first two cases the corresponding cyclotomic
factor supplies an additional repeated prime.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1

open Finset Fermat6New

-- Odd multiples of 256 force two further repeated odd components.
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 128 = 64 →
    ¬ 274177 ^ 2 ∣ n → 137089 ^ 2 ∣ n →
    n.factorization 137089 % 512 = 256 → 23041 ^ 128 ∣ n →
    1292801 ^ 2 ∣ n → Even (n.factorization 1292801) → padicValNat 2 n ≤ A

-- Odd multiples of 512 force a different repeated component.
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 128 = 64 →
    ¬ 274177 ^ 2 ∣ n → 137089 ^ 2 ∣ n →
    n.factorization 137089 % 1024 = 512 → 76801 ^ 128 ∣ n →
    n.factorization 76801 % 128 = 0 → padicValNat 2 n ≤ A

def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 128 = 64 →
    ¬ 274177 ^ 2 ∣ n → 137089 ^ 2 ∣ n →
    n.factorization 137089 % 1024 = 0 → padicValNat 2 n ≤ A

set_option maxRecDepth 8000 in
private theorem prime1292801 : Nat.Prime 1292801 := by norm_num

theorem odd256_forces_repeated {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : 137089 ∣ n) (he : n.factorization 137089 % 512 = 256)
    (h5 : 5 ∣ n) (h5exp : n.factorization 5 = 1) (h3 : ¬ 3 ^ 2 ∣ n) :
    1292801 ^ 2 ∣ n := by
  have hprime := prime1292801
  have hd : 1292801 ∣ 137089 ^ 256 + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).1
    push_cast
    reduce_mod_char
  have hq := forced (d := 256) hn (by norm_num : Nat.Prime 137089) hr hprime
    (by decide) he hd
  have hpos := hprime.factorization_pos_of_dvd hn.2.ne' hq
  by_contra hsq
  have hlt := mt (hprime.pow_dvd_iff_le_factorization hn.2.ne').2 hsq
  have hqexp : n.factorization 1292801 = 1 := by omega
  apply h3
  apply square_from_two hn (by norm_num : Nat.Prime 5) hprime h5 hq (by decide) (by decide)
  · rw [h5exp]
    decide
  · rw [hqexp]
    decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem odd512_forces_high_power {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : 137089 ∣ n) (he : n.factorization 137089 % 1024 = 512)
    (blocked : ∀ p : ℕ, p.Prime → p < 2100 →
      ¬ (p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 607) →
      ¬ p ∣ n) : 76801 ^ 128 ∣ n ∧ n.factorization 76801 % 128 = 0 := by
  have hprime : Nat.Prime 76801 := by norm_num
  have hd : 76801 ∣ 137089 ^ 512 + 1 := by
    rw [show 512 = 256 + 256 by decide, pow_add]
    apply (ZMod.natCast_eq_zero_iff _ _).1
    push_cast
    reduce_mod_char
  have hq := forced (d := 512) hn (by norm_num : Nat.Prime 137089) hr hprime
    (by decide) he hd
  have h1 := blocked_residue (d := 1) hn hprime hq (by norm_num : Nat.Prime 11) (by decide)
    (blocked 11 (by norm_num) (by decide) (by decide)) (by decide)
  have h2 := blocked_residue (d := 2) hn hprime hq (by norm_num : Nat.Prime 157) (by decide)
    (blocked 157 (by norm_num) (by decide) (by decide)) (by decide)
  have h4 := blocked_residue (d := 4) hn hprime hq (by norm_num : Nat.Prime 1361) (by decide)
    (blocked 1361 (by norm_num) (by decide) (by decide)) (by decide)
  have h8 := blocked_residue (d := 8) hn hprime hq (by norm_num : Nat.Prime 17) (by decide)
    (blocked 17 (by norm_num) (by decide) (by decide)) (by decide)
  have h16 := blocked_residue (d := 16) hn hprime hq (by norm_num : Nat.Prime 449) (by decide)
    (blocked 449 (by norm_num) (by decide) (by decide)) (by decide +kernel)
  have h32 := blocked_residue (d := 32) hn hprime hq (by norm_num : Nat.Prime 193) (by decide)
    (blocked 193 (by norm_num) (by decide) (by decide)) (by decide +kernel)
  have h64 := blocked_residue (d := 64) hn hprime hq (by norm_num : Nat.Prime 257) (by decide)
    (blocked 257 (by norm_num) (by decide) (by decide)) (by decide +kernel)
  norm_num at h1 h2 h4 h8 h16 h32 h64
  have hpos := hprime.factorization_pos_of_dvd hn.2.ne' hq
  have hzero : n.factorization 76801 % 128 = 0 := by omega
  have hlarge := Nat.le_of_dvd hpos (Nat.dvd_iff_mod_eq_zero.mpr hzero)
  exact ⟨(hprime.pow_dvd_iff_le_factorization hn.2.ne').mpr hlarge, hzero⟩

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max A (max B C), ?_⟩
  intro n hn hsquare S hS hmin hcap h4 h3 h5 h7 h19 hN h16 h32 h31 hsmall
    h223 h607 h48 hthick hcard h64 h274177 h137089 hexp h23041
  have hr : 137089 ∣ n := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans h137089
  by_cases hodd256 : n.factorization 137089 % 512 = 256
  · have notSquared (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hlt : p < 128) : ¬ p ^ 2 ∣ n := by
      intro hsq
      exact (not_le_of_gt hlt) (hmin p ((hS p).2 ⟨hp, hp2, hsq⟩)).1
    have h5pos := (show Nat.Prime 5 by norm_num).factorization_pos_of_dvd hn.2.ne' h5
    have h5lt := mt ((show Nat.Prime 5 by norm_num).pow_dvd_iff_le_factorization hn.2.ne').2
      (notSquared 5 (by norm_num) (by decide) (by decide))
    have h5exp : n.factorization 5 = 1 :=
      le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge h5lt)) h5pos
    have hq := odd256_forces_repeated hn hr hodd256 h5 h5exp
      (notSquared 3 Nat.prime_three (by decide) (by decide))
    have hconstraints : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z :=
      fun z hz => ⟨((hS z).1 hz).1, hmin z hz⟩
    have heven := (hN S (fun _ hz => hz) hconstraints hcap).2 1292801
      ((hS 1292801).2 ⟨prime1292801, by decide, hq⟩) (by decide)
    exact (hA n hn hsquare S hS hmin hcap h4 h3 h5 h7 h19 hN h16 h32 h31 hsmall
      h223 h607 h48 hthick hcard h64 h274177 h137089 hodd256 (h23041 hodd256) hq heven).trans
      (le_max_left _ _)
  · by_cases hodd512 : n.factorization 137089 % 1024 = 512
    · obtain ⟨hq, hqexp⟩ := odd512_forces_high_power hn hr hodd512
        (fun p hp hlt hexclude hd => hexclude (hsmall p hp hd hlt))
      exact (hB n hn hsquare S hS hmin hcap h4 h3 h5 h7 h19 hN h16 h32 h31 hsmall
        h223 h607 h48 hthick hcard h64 h274177 h137089 hodd512 hq hqexp).trans
        ((le_max_left B C).trans (le_max_right A (max B C)))
    · have h1024 : n.factorization 137089 % 1024 = 0 := by
        clear * - hexp hodd256 hodd512
        omega
      exact (hC n hn hsquare S hS hmin hcap h4 h3 h5 h7 h19 hN h16 h32 h31 hsmall
        h223 h607 h48 hthick hcard h64 h274177 h137089 h1024).trans
        ((le_max_right B C).trans (le_max_right A (max B C)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
