import OMAReductions.R_oeis_a089654_R1

-- Reduction oeis-a089654.R1.H1.R2 of step oeis-a089654.R1.H1
-- Credit: @q1003107576-commits

/-!
Eliminate all candidate rows n >= 19 with 105 divides 2n+1 and 2n+1 <= 2^36 + 37,
forcing 306110805 divides 2n+1 above 2^36 + 37 (H1), and splitting off 53 divides 2n+1
above 2^52 + 53 giving 16223872665 divides 2n+1 (H2).

Method:
1. Primitive-root divisibility ladder: since 2 is a primitive root modulo each p in
   {11, 13, 19, 29, 37, 53}, any RowAllPrime row with 2^(p-1) + p < 2n + 1 satisfies p divides 2n + 1.
2. Ten small-order prime bitmask sieves {17, 23, 41, 47, 43, 31, 73, 89, 127, 151} reject
   residue classes matching powers of 2 up to their order.
3. Exact verified witness divisors (k, d) with d dividing 2n + 1 - 2^k eliminate the remaining 169 survivors.
-/

namespace OMA.R_oeis_a089654_R1_H1_R2

open OMA.S_oeis_a089654
open OMA.R_oeis_a089654_R1

def H1 : Prop :=
  ∀ n : ℕ, 19 ≤ n → RowAllPrime n → (2 * n + 1) % 306110805 = 0 →
    2 ^ 36 + 37 < 2 * n + 1 → 2 * n + 1 ≤ 2 ^ 52 + 53 → False

def H2 : Prop :=
  ∀ n : ℕ, 19 ≤ n → RowAllPrime n → (2 * n + 1) % 16223872665 = 0 →
    2 ^ 52 + 53 < 2 * n + 1 → False

lemma witness_false {n k d : ℕ} (hrow : RowAllPrime n) (hk1 : 1 ≤ k)
    (h2k : 2 ^ k < 2 * n + 1) (hd1 : 1 < d) (hdlt : d < 2 * n + 1 - 2 ^ k)
    (hdvd : (2 * n + 1 - 2 ^ k) % d = 0) : False :=
  np hdvd hd1 hdlt (hrow k hk1 h2k)

lemma mod_obstruction {n p k : ℕ} (hrow : RowAllPrime n) (hp1 : 1 < p) (hk1 : 1 ≤ k)
    (hbound : 2 ^ k + p < 2 * n + 1) (hmod : (2 * n + 1) % p = 2 ^ k % p) : False := by
  have h2k : 2 ^ k < 2 * n + 1 := by omega
  have hplt : p < 2 * n + 1 - 2 ^ k := by omega
  have hdvd : (2 * n + 1 - 2 ^ k) % p = 0 := by
    have hmul : p * ((2 * n + 1) / p - 2 ^ k / p) = p * ((2 * n + 1) / p) - p * (2 ^ k / p) :=
      Nat.mul_sub p _ _
    have h1 := Nat.div_add_mod (2 * n + 1) p
    have h2 := Nat.div_add_mod (2 ^ k) p
    have heq : 2 * n + 1 - 2 ^ k = p * ((2 * n + 1) / p - 2 ^ k / p) := by omega
    rw [heq, Nat.mul_mod_right]
  exact witness_false hrow hk1 h2k hp1 hplt hdvd

lemma mod_mul_eq_zero {N a p : ℕ} (hcop : Nat.Coprime a p)
    (ha : N % a = 0) (hp : N % p = 0) : N % (a * p) = 0 :=
  Nat.mod_eq_zero_of_dvd (hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mod_eq_zero ha) (Nat.dvd_of_mod_eq_zero hp))

lemma dvd_of_prim_root {n p : ℕ} (hrow : RowAllPrime n) (hp1 : 1 < p)
    (hbound : 2 ^ (p - 1) + p < 2 * n + 1)
    (hcover : ∀ r : ℕ, 1 ≤ r → r < p → ∃ k : ℕ, 1 ≤ k ∧ k ≤ p - 1 ∧ 2 ^ k % p = r) :
    (2 * n + 1) % p = 0 := by
  by_contra hnz
  have h1 : 1 ≤ (2 * n + 1) % p := Nat.pos_of_ne_zero hnz
  have h2 : (2 * n + 1) % p < p := Nat.mod_lt _ (by omega)
  obtain ⟨k, hk1, hkp, hmod⟩ := hcover ((2 * n + 1) % p) h1 h2
  have hpow : 2 ^ k ≤ 2 ^ (p - 1) := Nat.pow_le_pow_right (by omega) hkp
  exact mod_obstruction hrow hp1 hk1 (by omega) hmod.symm

lemma cover_of_dlogs (p : ℕ) (ks : List ℕ)
    (h : ((List.range (p - 1)).all fun i =>
      let k := ks.getD i 0
      decide (1 ≤ k ∧ k ≤ p - 1 ∧ 2 ^ k % p = i + 1)) = true) :
    ∀ r : ℕ, 1 ≤ r → r < p → ∃ k : ℕ, 1 ≤ k ∧ k ≤ p - 1 ∧ 2 ^ k % p = r := by
  intro r hr1 hrp
  have hi : r - 1 ∈ List.range (p - 1) := List.mem_range.mpr (by omega)
  have hall := List.all_eq_true.mp h (r - 1) hi
  simp only [decide_eq_true_eq] at hall
  refine ⟨ks.getD (r - 1) 0, hall.1, hall.2.1, ?_⟩
  simpa [Nat.sub_add_cancel hr1] using hall.2.2

lemma mask_sound (q ord mask : ℕ) (hq1 : 1 < q)
    (hmask : ((List.range q).all fun r =>
      if (mask / 2 ^ r) % 2 == 1 then
        (List.range ord).any fun j => decide (2 ^ (j + 1) % q = r)
      else true) = true) :
    ∀ n : ℕ, RowAllPrime n → 2 ^ ord + q < 2 * n + 1 →
      (mask / 2 ^ ((2 * n + 1) % q)) % 2 = 1 → False := by
  intro n hrow hbound hbit
  set r := (2 * n + 1) % q
  have hrlt : r < q := Nat.mod_lt _ (by omega)
  have hmem : r ∈ List.range q := List.mem_range.mpr hrlt
  have hall := List.all_eq_true.mp hmask r hmem
  have hcond : ((mask / 2 ^ r) % 2 == 1) = true := beq_iff_eq.mpr hbit
  rw [if_pos hcond] at hall
  obtain ⟨j, hjmem, hj⟩ := List.any_eq_true.mp hall
  have hjlt : j < ord := List.mem_range.mp hjmem
  have hmod : (2 * n + 1) % q = 2 ^ (j + 1) % q := (of_decide_eq_true hj).symm
  have hpow : 2 ^ (j + 1) ≤ 2 ^ ord := Nat.pow_le_pow_right (by omega) hjlt
  exact mod_obstruction hrow hq1 (by omega) (by omega) hmod

lemma band_elim {step m0 count : ℕ}
    (sieve : List (ℕ × ℕ × ℕ)) (wits : List (ℕ × ℕ × ℕ))
    (hsieve : ∀ t ∈ sieve,
      1 < t.1 ∧ 2 ^ t.2.1 + t.1 < step * m0 ∧
      ((List.range t.1).all fun r =>
        if (t.2.2 / 2 ^ r) % 2 == 1 then
          (List.range t.2.1).any fun j => decide (2 ^ (j + 1) % t.1 = r)
        else true) = true)
    (hcheck : ((List.range count).all fun idx =>
      let m := m0 + 2 * idx
      let N := step * m
      sieve.any (fun t => decide ((t.2.2 / 2 ^ (N % t.1)) % 2 = 1)) ||
      wits.any (fun w => decide (w.1 = m ∧ 1 ≤ w.2.1 ∧ 2 ^ w.2.1 < N ∧
        1 < w.2.2 ∧ w.2.2 < N - 2 ^ w.2.1 ∧ (N - 2 ^ w.2.1) % w.2.2 = 0))) = true) :
    ∀ n idx : ℕ, idx < count → 2 * n + 1 = step * (m0 + 2 * idx) → RowAllPrime n → False := by
  intro n idx hidx hN hrow
  have hmem : idx ∈ List.range count := List.mem_range.mpr hidx
  have hall := List.all_eq_true.mp hcheck idx hmem
  dsimp only at hall
  rw [← hN] at hall
  simp only [Bool.or_eq_true] at hall
  rcases hall with hs | hw
  · obtain ⟨⟨q, ord, mask⟩, hmem_s, hbit⟩ := List.any_eq_true.mp hs
    obtain ⟨hq1, hbound, hmask⟩ := hsieve (q, ord, mask) hmem_s
    dsimp only at hq1 hbound hmask
    have hge : step * m0 ≤ 2 * n + 1 := by
      rw [hN]
      exact Nat.mul_le_mul_left step (by omega)
    exact mask_sound q ord mask hq1 hmask n hrow (by omega) (of_decide_eq_true hbit)
  · obtain ⟨⟨mw, k, d⟩, _, hw⟩ := List.any_eq_true.mp hw
    obtain ⟨_, hk1, h2k, hd1, hdlt, hdvd⟩ := of_decide_eq_true hw
    exact witness_false hrow hk1 h2k hd1 hdlt hdvd

lemma mul_odd_decomp {N step m m0 : ℕ} (hN : N = step * m) (hm0 : m0 ≤ m)
    (heven : (m - m0) % 2 = 0) : N = step * (m0 + 2 * ((m - m0) / 2)) := by
  have h2 : m0 + 2 * ((m - m0) / 2) = m := by omega
  rw [h2, hN]

lemma advance_band {n step m0 count : ℕ}
    (helim : ∀ idx : ℕ, idx < count → 2 * n + 1 = step * (m0 + 2 * idx) → RowAllPrime n → False)
    (hrow : RowAllPrime n)
    (m : ℕ) (hm : 2 * n + 1 = step * m) (hodd : m % 2 = 1) (hge : m0 ≤ m) (hm0 : m0 % 2 = 1) :
    m0 + 2 * count ≤ m := by
  by_contra hlt
  exact helim ((m - m0) / 2) (by omega) (mul_odd_decomp hm hge (by omega)) hrow

lemma odd_of_mul_odd {n k m : ℕ} (hk : k % 2 = 1) (hm : 2 * n + 1 = k * m) : m % 2 = 1 := by
  have h1 : (k * m) % 2 = 1 := by rw [← hm]; omega
  rw [Nat.mul_mod, hk, one_mul, Nat.mod_mod] at h1
  exact h1

lemma cover_11 : ∀ r : ℕ, 1 ≤ r → r < 11 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 10 ∧ 2 ^ k % 11 = r :=
  cover_of_dlogs 11 [10, 1, 8, 2, 4, 9, 7, 3, 6, 5] (by decide)

lemma cover_13 : ∀ r : ℕ, 1 ≤ r → r < 13 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 12 ∧ 2 ^ k % 13 = r :=
  cover_of_dlogs 13 [12, 1, 4, 2, 9, 5, 11, 3, 8, 10, 7, 6] (by decide)

lemma cover_19 : ∀ r : ℕ, 1 ≤ r → r < 19 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 18 ∧ 2 ^ k % 19 = r :=
  cover_of_dlogs 19 [18, 1, 13, 2, 16, 14, 6, 3, 8, 17, 12, 15, 5, 7, 11, 4, 10, 9] (by decide)

lemma cover_29 : ∀ r : ℕ, 1 ≤ r → r < 29 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 28 ∧ 2 ^ k % 29 = r :=
  cover_of_dlogs 29 [28, 1, 5, 2, 22, 6, 12, 3, 10, 23, 25, 7, 18, 13, 27, 4, 21, 11, 9, 24, 17, 26, 20, 8, 16, 19, 15, 14] (by decide)

lemma cover_37 : ∀ r : ℕ, 1 ≤ r → r < 37 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 36 ∧ 2 ^ k % 37 = r :=
  cover_of_dlogs 37 [36, 1, 26, 2, 23, 27, 32, 3, 16, 24, 30, 28, 11, 33, 13, 4, 7, 17, 35, 25, 22, 31, 15, 29, 10, 12, 6, 34, 21, 14, 9, 5, 20, 8, 19, 18] (by decide)

lemma cover_53 : ∀ r : ℕ, 1 ≤ r → r < 53 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 52 ∧ 2 ^ k % 53 = r :=
  cover_of_dlogs 53 [52, 1, 17, 2, 47, 18, 14, 3, 34, 48, 6, 19, 24, 15, 12, 4, 10, 35, 37, 49, 31, 7, 39, 20, 42, 25, 51, 16, 46, 13, 33, 5, 23, 11, 9, 36, 30, 38, 41, 50, 45, 32, 22, 8, 29, 40, 44, 21, 28, 43, 27, 26] (by decide)

lemma mask_ok_17 :
    ((List.range 17).all fun r =>
      if (107286 / 2 ^ r) % 2 == 1 then
        (List.range 8).any fun j => decide (2 ^ (j + 1) % 17 = r)
      else true) = true := by
  decide

lemma mask_ok_23 :
    ((List.range 23).all fun r =>
      if (340830 / 2 ^ r) % 2 == 1 then
        (List.range 11).any fun j => decide (2 ^ (j + 1) % 23 = r)
      else true) = true := by
  decide

lemma mask_ok_41 :
    ((List.range 41).all fun r =>
      if (1870503675702 / 2 ^ r) % 2 == 1 then
        (List.range 20).any fun j => decide (2 ^ (j + 1) % 41 = r)
      else true) = true := by
  decide

lemma mask_ok_47 :
    ((List.range 47).all fun r =>
      if (4626135339998 / 2 ^ r) % 2 == 1 then
        (List.range 23).any fun j => decide (2 ^ (j + 1) % 47 = r)
      else true) = true := by
  decide

lemma mask_ok_43 :
    ((List.range 43).all fun r =>
      if (7185620863254 / 2 ^ r) % 2 == 1 then
        (List.range 14).any fun j => decide (2 ^ (j + 1) % 43 = r)
      else true) = true := by
  decide

lemma mask_ok_31 :
    ((List.range 31).all fun r =>
      if (65814 / 2 ^ r) % 2 == 1 then
        (List.range 5).any fun j => decide (2 ^ (j + 1) % 31 = r)
      else true) = true := by
  decide

lemma mask_ok_73 :
    ((List.range 73).all fun r =>
      if (18482773012462502166 / 2 ^ r) % 2 == 1 then
        (List.range 9).any fun j => decide (2 ^ (j + 1) % 73 = r)
      else true) = true := by
  decide

lemma mask_ok_89 :
    ((List.range 89).all fun r =>
      if (302397475636059102576918 / 2 ^ r) % 2 == 1 then
        (List.range 11).any fun j => decide (2 ^ (j + 1) % 89 = r)
      else true) = true := by
  decide

lemma mask_ok_127 :
    ((List.range 127).all fun r =>
      if (18446744078004584726 / 2 ^ r) % 2 == 1 then
        (List.range 7).any fun j => decide (2 ^ (j + 1) % 127 = r)
      else true) = true := by
  decide

lemma mask_ok_151 :
    ((List.range 151).all fun r =>
      if (340614714484742660938056006244441325846 / 2 ^ r) % 2 == 1 then
        (List.range 15).any fun j => decide (2 ^ (j + 1) % 151 = r)
      else true) = true := by
  decide

lemma elim_b1 : ∀ n idx : ℕ, idx < 4 →
    2 * n + 1 = 105 * (3 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 105) (m0 := 3) (count := 4) [] [(3, 4, 13), (5, 3, 11), (7, 2, 17), (9, 1, 23)]
    (fun _ h => nomatch h) (by decide)

lemma elim_b2 : ∀ n idx : ℕ, idx < 2 →
    2 * n + 1 = 1155 * (1 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 1155) (m0 := 1) (count := 2) [] [(1, 3, 31), (3, 6, 19)]
    (fun _ h => nomatch h) (by decide)

lemma elim_b3 : ∀ n idx : ℕ, idx < 9 →
    2 * n + 1 = 15015 * (1 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 15015) (m0 := 1) (count := 9) [] [(1, 2, 17), (3, 1, 31), (5, 1, 37), (7, 1, 61), (9, 1, 17), (11, 1, 23), (13, 2, 47), (15, 5, 23), (17, 5, 31)]
    (fun _ h => nomatch h) (by decide)

lemma elim_b4_0 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 285285 * (1 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 285285) (m0 := 1) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(5, 1, 29), (11, 4, 29), (45, 11, 29), (51, 1, 71), (63, 1, 29), (97, 2, 29), (109, 5, 29), (129, 8, 97)]
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b4_1 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 285285 * (161 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 285285) (m0 := 161) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(207, 7, 59), (295, 1, 29), (299, 1, 41), (313, 10, 53)]
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b4_2 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 285285 * (321 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 285285) (m0 := 321) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(343, 1, 37), (345, 3, 61), (379, 5, 47), (385, 1, 47), (391, 5, 59), (419, 1, 59), (431, 3, 53), (465, 2, 67), (471, 9, 47), (479, 1, 47)]
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b4_3 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 285285 * (481 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 285285) (m0 := 481) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(483, 7, 53), (505, 5, 53), (521, 3, 37), (539, 6, 67), (549, 9, 97), (551, 16, 47), (567, 5, 37), (571, 3, 29), (605, 2, 83)]
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b4_4 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 285285 * (641 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 285285) (m0 := 641) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(651, 1, 53), (677, 2, 29), (687, 3, 29), (741, 2, 71), (755, 5, 47), (779, 2, 59), (793, 2, 29)]
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b4_5 : ∀ n idx : ℕ, idx < 70 →
    2 * n + 1 = 285285 * (801 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 285285) (m0 := 801) (count := 70)
  [(17, 8, 107286), (23, 11, 340830), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(839, 5, 67), (861, 1, 37), (879, 1, 79), (881, 4, 29), (907, 7, 53), (925, 1, 61), (935, 1, 37)]
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma step_b4 (n m : ℕ) (hrow : RowAllPrime n) (hm : 2 * n + 1 = 285285 * m) (hodd : m % 2 = 1) (hm0 : 1 ≤ m) :
    941 ≤ m := by
  have h1 : 161 ≤ m := advance_band (elim_b4_0 n) hrow m hm hodd hm0 (by decide)
  have h2 : 321 ≤ m := advance_band (elim_b4_1 n) hrow m hm hodd h1 (by decide)
  have h3 : 481 ≤ m := advance_band (elim_b4_2 n) hrow m hm hodd h2 (by decide)
  have h4 : 641 ≤ m := advance_band (elim_b4_3 n) hrow m hm hodd h3 (by decide)
  have h5 : 801 ≤ m := advance_band (elim_b4_4 n) hrow m hm hodd h4 (by decide)
  have h6 : 941 ≤ m := advance_band (elim_b4_5 n) hrow m hm hodd h5 (by decide)
  exact h6

lemma elim_b5_0 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 8273265 * (33 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 33) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(89, 4, 61), (111, 6, 67), (153, 2, 59)]
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b5_1 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 8273265 * (193 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 193) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(263, 10, 53), (341, 1, 37)]
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b5_2 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 8273265 * (353 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 353) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  []
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b5_3 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 8273265 * (513 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 513) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  []
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b5_4 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 8273265 * (673 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 673) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  []
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b5_5 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 8273265 * (833 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 833) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(835, 9, 61), (917, 11, 71), (943, 4, 61)]
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b5_6 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 8273265 * (993 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 993) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(999, 9, 59), (1003, 11, 53), (1019, 2, 53), (1137, 3, 53)]
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b5_7 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 8273265 * (1153 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 1153) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(1293, 13, 59), (1305, 6, 53)]
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b5_8 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 8273265 * (1313 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 1313) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(1379, 3, 67), (1413, 17, 79), (1447, 3, 83)]
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b5_9 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 8273265 * (1473 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 1473) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(1529, 12, 53), (1555, 5, 83)]
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b5_10 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 8273265 * (1633 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 1633) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  []
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b5_11 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 8273265 * (1793 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 1793) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(1883, 13, 59), (1905, 3, 61)]
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b5_12 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 8273265 * (1953 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 1953) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(2021, 4, 67), (2057, 5, 53)]
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b5_13 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 8273265 * (2113 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 2113) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(2121, 6, 67), (2227, 3, 79)]
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b5_14 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 8273265 * (2273 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 2273) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(2337, 11, 71), (2413, 1, 37)]
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b5_15 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 8273265 * (2433 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 2433) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  []
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b5_16 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 8273265 * (2593 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 2593) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(2597, 4, 71), (2733, 2, 67)]
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b5_17 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 8273265 * (2753 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 2753) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(2857, 1, 37)]
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b5_18 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 8273265 * (2913 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 2913) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(2941, 1, 67)]
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b5_19 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 8273265 * (3073 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 3073) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(3103, 2, 59), (3127, 17, 61)]
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b5_20 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 8273265 * (3233 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 3233) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(3277, 5, 71), (3299, 5, 79)]
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b5_21 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 8273265 * (3393 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 3393) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(3409, 9, 79), (3447, 12, 61), (3455, 13, 71)]
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b5_22 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 8273265 * (3553 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 3553) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(3579, 3, 97), (3621, 3, 37), (3655, 5, 61)]
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b5_23 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 8273265 * (3713 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 3713) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(3731, 7, 37), (3861, 8, 67)]
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b5_24 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 8273265 * (3873 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 3873) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(3901, 2, 37), (3925, 3, 67), (3943, 14, 53), (3999, 1, 61)]
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b5_25 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 8273265 * (4033 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 4033) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(4045, 5, 83), (4059, 1, 59)]
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b5_26 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 8273265 * (4193 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 4193) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(4197, 2, 37), (4237, 4, 61), (4283, 2, 59), (4331, 20, 67)]
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b5_27 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 8273265 * (4353 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 4353) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(4361, 3, 37), (4469, 5, 59)]
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b5_28 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 8273265 * (4513 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 4513) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(4575, 21, 67), (4577, 7, 67), (4657, 1, 83)]
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b5_29 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 8273265 * (4673 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 4673) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(4803, 1, 79)]
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b5_30 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 8273265 * (4833 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 4833) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(4849, 3, 59), (4853, 1, 61), (4939, 6, 79), (4983, 8, 37), (4985, 4, 37)]
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b5_31 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 8273265 * (4993 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 4993) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(5151, 1, 37)]
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b5_32 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 8273265 * (5153 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 5153) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(5221, 6, 59)]
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b5_33 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 8273265 * (5313 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 5313) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(5323, 3, 37), (5347, 6, 71), (5405, 9, 53)]
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b5_34 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 8273265 * (5473 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 5473) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(5507, 4, 53)]
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b5_35 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 8273265 * (5633 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 5633) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(5755, 1, 67)]
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b5_36 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 8273265 * (5793 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 5793) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(5793, 3, 59), (5931, 3, 61)]
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b5_37 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 8273265 * (5953 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 5953) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(5997, 10, 67), (6001, 2, 53)]
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b5_38 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 8273265 * (6113 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 6113) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(6135, 7, 59), (6137, 3, 37), (6163, 12, 59), (6169, 4, 37), (6221, 7, 71)]
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b5_39 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 8273265 * (6273 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 6273) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(6307, 5, 37), (6393, 6, 53), (6413, 14, 71)]
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b5_40 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 8273265 * (6433 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 6433) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(6493, 3, 79), (6507, 3, 37)]
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b5_41 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 8273265 * (6593 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 6593) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(6631, 1, 37), (6639, 2, 37), (6645, 17, 71)]
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b5_42 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 8273265 * (6753 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 6753) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  []
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b5_43 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 8273265 * (6913 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 6913) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(6951, 3, 37), (7037, 8, 79), (7059, 17, 59)]
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b5_44 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 8273265 * (7073 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 7073) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(7105, 1, 101), (7153, 10, 53), (7209, 3, 59)]
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b5_45 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 8273265 * (7233 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 7233) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(7233, 2, 59), (7285, 3, 53), (7291, 18, 61)]
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b5_46 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 8273265 * (7393 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 7393) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(7393, 8, 53), (7421, 20, 37), (7427, 4, 37), (7497, 1, 67)]
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b5_47 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 8273265 * (7553 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 7553) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(7641, 7, 71), (7697, 2, 53)]
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b5_48 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 8273265 * (7713 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 7713) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(7819, 11, 97)]
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b5_49 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 8273265 * (7873 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 7873) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  []
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b5_50 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = 8273265 * (8033 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 8033) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(8071, 1, 59), (8101, 12, 53), (8147, 1, 61)]
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma elim_b5_51 : ∀ n idx : ℕ, idx < 57 →
    2 * n + 1 = 8273265 * (8193 + 2 * idx) → RowAllPrime n → False :=
  band_elim (step := 8273265) (m0 := 8193) (count := 57)
  [(17, 8, 107286), (23, 11, 340830), (41, 20, 1870503675702), (47, 23, 4626135339998), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(8241, 4, 37), (8253, 3, 83)]
  (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, mask_ok_17⟩
    · exact ⟨by decide, by decide, mask_ok_23⟩
    · exact ⟨by decide, by decide, mask_ok_41⟩
    · exact ⟨by decide, by decide, mask_ok_47⟩
    · exact ⟨by decide, by decide, mask_ok_43⟩
    · exact ⟨by decide, by decide, mask_ok_31⟩
    · exact ⟨by decide, by decide, mask_ok_73⟩
    · exact ⟨by decide, by decide, mask_ok_89⟩
    · exact ⟨by decide, by decide, mask_ok_127⟩
    · exact ⟨by decide, by decide, mask_ok_151⟩)
  (by decide)

lemma b5_grp_0 (n m : ℕ) (hrow : RowAllPrime n) (hm : 2 * n + 1 = 8273265 * m) (hodd : m % 2 = 1) (hm0 : 33 ≤ m) :
    1313 ≤ m := by
  have h1 : 193 ≤ m := advance_band (elim_b5_0 n) hrow m hm hodd hm0 (by decide)
  have h2 : 353 ≤ m := advance_band (elim_b5_1 n) hrow m hm hodd h1 (by decide)
  have h3 : 513 ≤ m := advance_band (elim_b5_2 n) hrow m hm hodd h2 (by decide)
  have h4 : 673 ≤ m := advance_band (elim_b5_3 n) hrow m hm hodd h3 (by decide)
  have h5 : 833 ≤ m := advance_band (elim_b5_4 n) hrow m hm hodd h4 (by decide)
  have h6 : 993 ≤ m := advance_band (elim_b5_5 n) hrow m hm hodd h5 (by decide)
  have h7 : 1153 ≤ m := advance_band (elim_b5_6 n) hrow m hm hodd h6 (by decide)
  have h8 : 1313 ≤ m := advance_band (elim_b5_7 n) hrow m hm hodd h7 (by decide)
  exact h8

lemma b5_grp_1 (n m : ℕ) (hrow : RowAllPrime n) (hm : 2 * n + 1 = 8273265 * m) (hodd : m % 2 = 1) (hm0 : 1313 ≤ m) :
    2593 ≤ m := by
  have h1 : 1473 ≤ m := advance_band (elim_b5_8 n) hrow m hm hodd hm0 (by decide)
  have h2 : 1633 ≤ m := advance_band (elim_b5_9 n) hrow m hm hodd h1 (by decide)
  have h3 : 1793 ≤ m := advance_band (elim_b5_10 n) hrow m hm hodd h2 (by decide)
  have h4 : 1953 ≤ m := advance_band (elim_b5_11 n) hrow m hm hodd h3 (by decide)
  have h5 : 2113 ≤ m := advance_band (elim_b5_12 n) hrow m hm hodd h4 (by decide)
  have h6 : 2273 ≤ m := advance_band (elim_b5_13 n) hrow m hm hodd h5 (by decide)
  have h7 : 2433 ≤ m := advance_band (elim_b5_14 n) hrow m hm hodd h6 (by decide)
  have h8 : 2593 ≤ m := advance_band (elim_b5_15 n) hrow m hm hodd h7 (by decide)
  exact h8

lemma b5_grp_2 (n m : ℕ) (hrow : RowAllPrime n) (hm : 2 * n + 1 = 8273265 * m) (hodd : m % 2 = 1) (hm0 : 2593 ≤ m) :
    3873 ≤ m := by
  have h1 : 2753 ≤ m := advance_band (elim_b5_16 n) hrow m hm hodd hm0 (by decide)
  have h2 : 2913 ≤ m := advance_band (elim_b5_17 n) hrow m hm hodd h1 (by decide)
  have h3 : 3073 ≤ m := advance_band (elim_b5_18 n) hrow m hm hodd h2 (by decide)
  have h4 : 3233 ≤ m := advance_band (elim_b5_19 n) hrow m hm hodd h3 (by decide)
  have h5 : 3393 ≤ m := advance_band (elim_b5_20 n) hrow m hm hodd h4 (by decide)
  have h6 : 3553 ≤ m := advance_band (elim_b5_21 n) hrow m hm hodd h5 (by decide)
  have h7 : 3713 ≤ m := advance_band (elim_b5_22 n) hrow m hm hodd h6 (by decide)
  have h8 : 3873 ≤ m := advance_band (elim_b5_23 n) hrow m hm hodd h7 (by decide)
  exact h8

lemma b5_grp_3 (n m : ℕ) (hrow : RowAllPrime n) (hm : 2 * n + 1 = 8273265 * m) (hodd : m % 2 = 1) (hm0 : 3873 ≤ m) :
    5153 ≤ m := by
  have h1 : 4033 ≤ m := advance_band (elim_b5_24 n) hrow m hm hodd hm0 (by decide)
  have h2 : 4193 ≤ m := advance_band (elim_b5_25 n) hrow m hm hodd h1 (by decide)
  have h3 : 4353 ≤ m := advance_band (elim_b5_26 n) hrow m hm hodd h2 (by decide)
  have h4 : 4513 ≤ m := advance_band (elim_b5_27 n) hrow m hm hodd h3 (by decide)
  have h5 : 4673 ≤ m := advance_band (elim_b5_28 n) hrow m hm hodd h4 (by decide)
  have h6 : 4833 ≤ m := advance_band (elim_b5_29 n) hrow m hm hodd h5 (by decide)
  have h7 : 4993 ≤ m := advance_band (elim_b5_30 n) hrow m hm hodd h6 (by decide)
  have h8 : 5153 ≤ m := advance_band (elim_b5_31 n) hrow m hm hodd h7 (by decide)
  exact h8

lemma b5_grp_4 (n m : ℕ) (hrow : RowAllPrime n) (hm : 2 * n + 1 = 8273265 * m) (hodd : m % 2 = 1) (hm0 : 5153 ≤ m) :
    6433 ≤ m := by
  have h1 : 5313 ≤ m := advance_band (elim_b5_32 n) hrow m hm hodd hm0 (by decide)
  have h2 : 5473 ≤ m := advance_band (elim_b5_33 n) hrow m hm hodd h1 (by decide)
  have h3 : 5633 ≤ m := advance_band (elim_b5_34 n) hrow m hm hodd h2 (by decide)
  have h4 : 5793 ≤ m := advance_band (elim_b5_35 n) hrow m hm hodd h3 (by decide)
  have h5 : 5953 ≤ m := advance_band (elim_b5_36 n) hrow m hm hodd h4 (by decide)
  have h6 : 6113 ≤ m := advance_band (elim_b5_37 n) hrow m hm hodd h5 (by decide)
  have h7 : 6273 ≤ m := advance_band (elim_b5_38 n) hrow m hm hodd h6 (by decide)
  have h8 : 6433 ≤ m := advance_band (elim_b5_39 n) hrow m hm hodd h7 (by decide)
  exact h8

lemma b5_grp_5 (n m : ℕ) (hrow : RowAllPrime n) (hm : 2 * n + 1 = 8273265 * m) (hodd : m % 2 = 1) (hm0 : 6433 ≤ m) :
    7713 ≤ m := by
  have h1 : 6593 ≤ m := advance_band (elim_b5_40 n) hrow m hm hodd hm0 (by decide)
  have h2 : 6753 ≤ m := advance_band (elim_b5_41 n) hrow m hm hodd h1 (by decide)
  have h3 : 6913 ≤ m := advance_band (elim_b5_42 n) hrow m hm hodd h2 (by decide)
  have h4 : 7073 ≤ m := advance_band (elim_b5_43 n) hrow m hm hodd h3 (by decide)
  have h5 : 7233 ≤ m := advance_band (elim_b5_44 n) hrow m hm hodd h4 (by decide)
  have h6 : 7393 ≤ m := advance_band (elim_b5_45 n) hrow m hm hodd h5 (by decide)
  have h7 : 7553 ≤ m := advance_band (elim_b5_46 n) hrow m hm hodd h6 (by decide)
  have h8 : 7713 ≤ m := advance_band (elim_b5_47 n) hrow m hm hodd h7 (by decide)
  exact h8

lemma b5_grp_6 (n m : ℕ) (hrow : RowAllPrime n) (hm : 2 * n + 1 = 8273265 * m) (hodd : m % 2 = 1) (hm0 : 7713 ≤ m) :
    8307 ≤ m := by
  have h1 : 7873 ≤ m := advance_band (elim_b5_48 n) hrow m hm hodd hm0 (by decide)
  have h2 : 8033 ≤ m := advance_band (elim_b5_49 n) hrow m hm hodd h1 (by decide)
  have h3 : 8193 ≤ m := advance_band (elim_b5_50 n) hrow m hm hodd h2 (by decide)
  have h4 : 8307 ≤ m := advance_band (elim_b5_51 n) hrow m hm hodd h3 (by decide)
  exact h4

lemma step_b5 (n m : ℕ) (hrow : RowAllPrime n) (hm : 2 * n + 1 = 8273265 * m) (hodd : m % 2 = 1) (hm0 : 33 ≤ m) :
    8307 ≤ m := by
  have g1 := b5_grp_0 n m hrow hm hodd hm0
  have g2 := b5_grp_1 n m hrow hm hodd g1
  have g3 := b5_grp_2 n m hrow hm hodd g2
  have g4 := b5_grp_3 n m hrow hm hodd g3
  have g5 := b5_grp_4 n m hrow hm hodd g4
  have g6 := b5_grp_5 n m hrow hm hodd g5
  have g7 := b5_grp_6 n m hrow hm hodd g6
  exact g7

lemma step1_bound (n : ℕ) (hrow : RowAllPrime n) (hm105 : (2 * n + 1) % 105 = 0) :
    n = 52 ∨ 1035 < 2 * n + 1 := by
  obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hm105
  clear hm105
  have hodd : m % 2 = 1 := odd_of_mul_odd (by decide) hm
  by_cases hone : m = 1
  · left; omega
  · right
    have hge3 : 3 ≤ m := by clear hm; omega
    have hge11 : 11 ≤ m := advance_band (elim_b1 n) hrow m hm hodd hge3 (by decide)
    have hmul : 1155 ≤ 2 * n + 1 := by
      rw [hm]
      exact (by decide : 1155 ≤ 105 * 11).trans (Nat.mul_le_mul_left 105 hge11)
    exact Nat.lt_of_lt_of_le (by decide) hmul

lemma step2_bound (n : ℕ) (hrow : RowAllPrime n) (hm1155 : (2 * n + 1) % 1155 = 0) :
    4109 < 2 * n + 1 := by
  obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hm1155
  clear hm1155
  have hodd : m % 2 = 1 := odd_of_mul_odd (by decide) hm
  have hge1 : 1 ≤ m := by clear hm; omega
  have hge5 : 5 ≤ m := advance_band (elim_b2 n) hrow m hm hodd hge1 (by decide)
  have hmul : 5775 ≤ 2 * n + 1 := by
    rw [hm]
    exact (by decide : 5775 ≤ 1155 * 5).trans (Nat.mul_le_mul_left 1155 hge5)
  exact Nat.lt_of_lt_of_le (by decide) hmul

lemma step3_bound (n : ℕ) (hrow : RowAllPrime n) (hm15015 : (2 * n + 1) % 15015 = 0) :
    262163 < 2 * n + 1 := by
  obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hm15015
  clear hm15015
  have hodd : m % 2 = 1 := odd_of_mul_odd (by decide) hm
  have hge1 : 1 ≤ m := by clear hm; omega
  have hge19 : 19 ≤ m := advance_band (elim_b3 n) hrow m hm hodd hge1 (by decide)
  have hmul : 285285 ≤ 2 * n + 1 := by
    rw [hm]
    exact (by decide : 285285 ≤ 15015 * 19).trans (Nat.mul_le_mul_left 15015 hge19)
  exact Nat.lt_of_lt_of_le (by decide) hmul

lemma step4_bound (n : ℕ) (hrow : RowAllPrime n) (hm285285 : (2 * n + 1) % 285285 = 0) :
    268435485 < 2 * n + 1 := by
  obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hm285285
  clear hm285285
  have hodd : m % 2 = 1 := odd_of_mul_odd (by decide) hm
  have hge1 : 1 ≤ m := by clear hm; omega
  have hge941 : 941 ≤ m := step_b4 n m hrow hm hodd hge1
  have hmul : 268453185 ≤ 2 * n + 1 := by
    rw [hm]
    exact (by decide : 268453185 ≤ 285285 * 941).trans (Nat.mul_le_mul_left 285285 hge941)
  exact Nat.lt_of_lt_of_le (by decide) hmul

lemma step5_bound (n : ℕ) (hrow : RowAllPrime n) (hm8273265 : (2 * n + 1) % 8273265 = 0) (hgt : 268435485 < 2 * n + 1) :
    68719476773 < 2 * n + 1 := by
  obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hm8273265
  clear hm8273265
  have hodd : m % 2 = 1 := odd_of_mul_odd (by decide) hm
  have hge33 : 33 ≤ m := by
    by_contra hlt
    have hle31 : m ≤ 31 := by clear hm; omega
    have hmul : 2 * n + 1 ≤ 256471215 := by
      rw [hm]
      exact (Nat.mul_le_mul_left 8273265 hle31).trans (by decide)
    exact absurd hgt (Nat.not_lt_of_ge (hmul.trans (by decide)))
  have hge8307 : 8307 ≤ m := step_b5 n m hrow hm hodd hge33
  have hmul : 68726012355 ≤ 2 * n + 1 := by
    rw [hm]
    exact (by decide : 68726012355 ≤ 8273265 * 8307).trans (Nat.mul_le_mul_left 8273265 hge8307)
  exact Nat.lt_of_lt_of_le (by decide) hmul

theorem main : H1 → H2 → OMA.R_oeis_a089654_R1.H1 := by
  intro h1 h2 n hn19 hrow hm15 hm7
  have hm105 : (2 * n + 1) % 105 = 0 :=
    mod_mul_eq_zero (by decide : Nat.Coprime 15 7) hm15 hm7
  rcases step1_bound n hrow hm105 with rfl | hgt10
  · rfl
  have hgt10p : 2 ^ 10 + 11 < 2 * n + 1 := by
    rw [show 2 ^ 10 + 11 = 1035 by decide]; exact hgt10
  have hm11 : (2 * n + 1) % 11 = 0 :=
    dvd_of_prim_root hrow (by decide) hgt10p cover_11
  have hm1155 : (2 * n + 1) % 1155 = 0 :=
    mod_mul_eq_zero (by decide : Nat.Coprime 105 11) hm105 hm11
  have hgt12 : 4109 < 2 * n + 1 := step2_bound n hrow hm1155
  have hgt12p : 2 ^ 12 + 13 < 2 * n + 1 := by
    rw [show 2 ^ 12 + 13 = 4109 by decide]; exact hgt12
  have hm13 : (2 * n + 1) % 13 = 0 :=
    dvd_of_prim_root hrow (by decide) hgt12p cover_13
  have hm15015 : (2 * n + 1) % 15015 = 0 :=
    mod_mul_eq_zero (by decide : Nat.Coprime 1155 13) hm1155 hm13
  have hgt18 : 262163 < 2 * n + 1 := step3_bound n hrow hm15015
  have hgt18p : 2 ^ 18 + 19 < 2 * n + 1 := by
    rw [show 2 ^ 18 + 19 = 262163 by decide]; exact hgt18
  have hm19 : (2 * n + 1) % 19 = 0 :=
    dvd_of_prim_root hrow (by decide) hgt18p cover_19
  have hm285285 : (2 * n + 1) % 285285 = 0 :=
    mod_mul_eq_zero (by decide : Nat.Coprime 15015 19) hm15015 hm19
  have hgt28 : 268435485 < 2 * n + 1 := step4_bound n hrow hm285285
  have hgt28p : 2 ^ 28 + 29 < 2 * n + 1 := by
    rw [show 2 ^ 28 + 29 = 268435485 by decide]; exact hgt28
  have hm29 : (2 * n + 1) % 29 = 0 :=
    dvd_of_prim_root hrow (by decide) hgt28p cover_29
  have hm8273265 : (2 * n + 1) % 8273265 = 0 :=
    mod_mul_eq_zero (by decide : Nat.Coprime 285285 29) hm285285 hm29
  have hgt36 : 68719476773 < 2 * n + 1 := step5_bound n hrow hm8273265 hgt28
  have hgt36p : 2 ^ 36 + 37 < 2 * n + 1 := by
    rw [show 2 ^ 36 + 37 = 68719476773 by decide]; exact hgt36
  have hm37 : (2 * n + 1) % 37 = 0 :=
    dvd_of_prim_root hrow (by decide) hgt36p cover_37
  have hm306 : (2 * n + 1) % 306110805 = 0 :=
    mod_mul_eq_zero (by decide : Nat.Coprime 8273265 37) hm8273265 hm37
  by_cases h52 : 2 * n + 1 ≤ 2 ^ 52 + 53
  · exact False.elim (h1 n hn19 hrow hm306 hgt36p h52)
  · have hgt52 : 2 ^ 52 + 53 < 2 * n + 1 := Nat.lt_of_not_ge h52
    have hgt52p : 2 ^ (53 - 1) + 53 < 2 * n + 1 := by simpa using hgt52
    have hm53 : (2 * n + 1) % 53 = 0 :=
      dvd_of_prim_root hrow (by decide) hgt52p cover_53
    have hm16223 : (2 * n + 1) % 16223872665 = 0 :=
      mod_mul_eq_zero (by decide : Nat.Coprime 306110805 53) hm306 hm53
    exact False.elim (h2 n hn19 hrow hm16223 hgt52)

end OMA.R_oeis_a089654_R1_H1_R2
