import OMAReductions.R_oeis_a089654_R1

-- Reduction oeis-a089654.R1.H2.R2 of step oeis-a089654.R1.H2
-- Credit: @q1003107576-commits

/-!
Eliminate all candidate rows n >= 19 with 15 divides 2n+1, (2n+1) mod 7 in {3, 5, 6},
and 2n+1 <= 2^28 + 29, forcing n in {22, 37} or 1181895 divides 2n+1 above 2^28 + 29 (H1),
and splitting off 37 divides 2n+1 above 2^36 + 37 giving 43730115 divides 2n+1 (H2).

Method:
1. Chinese Remainder Theorem arithmetic progression split per residue class r7 in {3, 5, 6} mod 7.
2. Primitive-root divisibility ladder p in {11, 13, 19, 29, 37}.
3. Eight small-order prime bitmask sieves {17, 23, 43, 31, 73, 89, 127, 151} plus exact witness divisors.
-/

namespace OMA.R_oeis_a089654_R1_H2_R2

open OMA.S_oeis_a089654
open OMA.R_oeis_a089654_R1

def H1 : Prop :=
  ∀ n : ℕ, 19 ≤ n → RowAllPrime n → (2 * n + 1) % 1181895 = 0 →
    ((2 * n + 1) % 7 = 3 ∨ (2 * n + 1) % 7 = 5 ∨ (2 * n + 1) % 7 = 6) →
    2 ^ 28 + 29 < 2 * n + 1 → 2 * n + 1 ≤ 2 ^ 36 + 37 → False

def H2 : Prop :=
  ∀ n : ℕ, 19 ≤ n → RowAllPrime n → (2 * n + 1) % 43730115 = 0 →
    ((2 * n + 1) % 7 = 3 ∨ (2 * n + 1) % 7 = 5 ∨ (2 * n + 1) % 7 = 6) →
    2 ^ 36 + 37 < 2 * n + 1 → False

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

lemma ap_elim {N0 step count : ℕ}
    (sieve : List (ℕ × ℕ × ℕ)) (wits : List (ℕ × ℕ × ℕ))
    (hsieve : ∀ t ∈ sieve,
      1 < t.1 ∧ 2 ^ t.2.1 + t.1 < N0 ∧
      ((List.range t.1).all fun r =>
        if (t.2.2 / 2 ^ r) % 2 == 1 then
          (List.range t.2.1).any fun j => decide (2 ^ (j + 1) % t.1 = r)
        else true) = true)
    (hcheck : ((List.range count).all fun idx =>
      let N := N0 + step * idx
      sieve.any (fun t => decide ((t.2.2 / 2 ^ (N % t.1)) % 2 = 1)) ||
      wits.any (fun w => decide (w.1 = idx ∧ 1 ≤ w.2.1 ∧ 2 ^ w.2.1 < N ∧
        1 < w.2.2 ∧ w.2.2 < N - 2 ^ w.2.1 ∧ (N - 2 ^ w.2.1) % w.2.2 = 0))) = true) :
    ∀ n idx : ℕ, idx < count → 2 * n + 1 = N0 + step * idx → RowAllPrime n → False := by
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
    have hge : N0 ≤ 2 * n + 1 := by
      rw [hN]
      exact Nat.le_add_right _ _
    exact mask_sound q ord mask hq1 hmask n hrow (by omega) (of_decide_eq_true hbit)
  · obtain ⟨⟨mw, k, d⟩, _, hw⟩ := List.any_eq_true.mp hw
    obtain ⟨_, hk1, h2k, hd1, hdlt, hdvd⟩ := of_decide_eq_true hw
    exact witness_false hrow hk1 h2k hd1 hdlt hdvd

lemma advance_ap {n base step k0 count : ℕ}
    (helim : ∀ idx : ℕ, idx < count → 2 * n + 1 = (base + step * k0) + step * idx → RowAllPrime n → False)
    (hrow : RowAllPrime n)
    (k : ℕ) (hk : 2 * n + 1 = base + step * k) (hge : k0 ≤ k) :
    k0 + count ≤ k := by
  by_contra hlt
  have hlt_sub : k - k0 < count := by clear hk; omega
  have hsub : step * k = step * k0 + step * (k - k0) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hge]
  have heq : 2 * n + 1 = (base + step * k0) + step * (k - k0) := by
    rw [hk, hsub, Nat.add_assoc]
  exact helim (k - k0) hlt_sub heq hrow

lemma two_mul_add_one_mod_two (n : ℕ) : (2 * n + 1) % 2 = 1 := by omega

lemma crt_ap {N d r7 base : ℕ} (hd0 : 0 < d) (hd : N % d = 0) (h7 : N % 7 = r7) (h2 : N % 2 = 1)
    (hb_lt : base < 14 * d) (hbd : base % d = 0) (hb7 : base % 7 = r7) (hb2 : base % 2 = 1)
    (huniq : ∀ a < 14, ∀ b < 14,
      (d % 14 * a) % 7 = (d % 14 * b) % 7 → (d % 14 * a) % 2 = (d % 14 * b) % 2 → a = b) :
    ∃ k : ℕ, N = base + (14 * d) * k := by
  have hpos : 0 < 14 * d := Nat.mul_pos (by decide) hd0
  have hr_lt : N % (14 * d) < 14 * d := Nat.mod_lt N hpos
  have hrd : (N % (14 * d)) % d = 0 := by
    rw [Nat.mod_mod_of_dvd N ⟨14, Nat.mul_comm 14 d⟩, hd]
  have hr7 : (N % (14 * d)) % 7 = r7 := by
    have h7d : 7 ∣ 14 * d := ⟨2 * d, by ring⟩
    rw [Nat.mod_mod_of_dvd N h7d, h7]
  have hr2 : (N % (14 * d)) % 2 = 1 := by
    have h2d : 2 ∣ 14 * d := ⟨7 * d, by ring⟩
    rw [Nat.mod_mod_of_dvd N h2d, h2]
  obtain ⟨a, ha⟩ := Nat.dvd_of_mod_eq_zero hrd
  obtain ⟨b, hb⟩ := Nat.dvd_of_mod_eq_zero hbd
  have hda : d * a < d * 14 := by rw [← ha, Nat.mul_comm d 14]; exact hr_lt
  have hdb : d * b < d * 14 := by rw [← hb, Nat.mul_comm d 14]; exact hb_lt
  have ha14 : a < 14 := Nat.lt_of_mul_lt_mul_left hda
  have hb14 : b < 14 := Nat.lt_of_mul_lt_mul_left hdb
  have hd14_7 : d % 14 % 7 = d % 7 := Nat.mod_mod_of_dvd d (⟨2, rfl⟩ : 7 ∣ 14)
  have hd14_2 : d % 14 % 2 = d % 2 := Nat.mod_mod_of_dvd d (⟨7, rfl⟩ : 2 ∣ 14)
  have hm7 (x : ℕ) : (d % 14 * x) % 7 = (d * x) % 7 := by
    rw [Nat.mul_mod, hd14_7, ← Nat.mul_mod]
  have hm2 (x : ℕ) : (d % 14 * x) % 2 = (d * x) % 2 := by
    rw [Nat.mul_mod, hd14_2, ← Nat.mul_mod]
  have hmod7 : (d % 14 * a) % 7 = (d % 14 * b) % 7 := by
    rw [hm7, hm7, ← ha, ← hb, hr7, hb7]
  have hmod2 : (d % 14 * a) % 2 = (d % 14 * b) % 2 := by
    rw [hm2, hm2, ← ha, ← hb, hr2, hb2]
  have hab : a = b := huniq a ha14 b hb14 hmod7 hmod2
  have hrb : N % (14 * d) = base := by rw [ha, hb, hab]
  refine ⟨N / (14 * d), ?_⟩
  have hdiv : (14 * d) * (N / (14 * d)) + N % (14 * d) = N := Nat.div_add_mod N (14 * d)
  rw [hrb, Nat.add_comm] at hdiv
  exact hdiv.symm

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

lemma uniq_15 : ∀ a < 14, ∀ b < 14,
    (15 % 14 * a) % 7 = (15 % 14 * b) % 7 → (15 % 14 * a) % 2 = (15 % 14 * b) % 2 → a = b := by
  decide

lemma uniq_165 : ∀ a < 14, ∀ b < 14,
    (165 % 14 * a) % 7 = (165 % 14 * b) % 7 → (165 % 14 * a) % 2 = (165 % 14 * b) % 2 → a = b := by
  decide

lemma uniq_2145 : ∀ a < 14, ∀ b < 14,
    (2145 % 14 * a) % 7 = (2145 % 14 * b) % 7 → (2145 % 14 * a) % 2 = (2145 % 14 * b) % 2 → a = b := by
  decide

lemma uniq_40755 : ∀ a < 14, ∀ b < 14,
    (40755 % 14 * a) % 7 = (40755 % 14 * b) % 7 → (40755 % 14 * a) % 2 = (40755 % 14 * b) % 2 → a = b := by
  decide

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

lemma elim_b1_3 : ∀ n idx : ℕ, idx < 4 →
    2 * n + 1 = (45 + 210 * 1) + 210 * idx → RowAllPrime n → False :=
  ap_elim (N0 := 45 + 210 * 1) (step := 210) (count := 4) [] [(0, 1, 11), (1, 8, 11), (2, 2, 11), (3, 4, 11)]
    (fun _ h => nomatch h) (by decide)

lemma elim_b1_5 : ∀ n idx : ℕ, idx < 4 →
    2 * n + 1 = (75 + 210 * 1) + 210 * idx → RowAllPrime n → False :=
  ap_elim (N0 := 75 + 210 * 1) (step := 210) (count := 4) [] [(0, 5, 11), (1, 1, 17), (2, 1, 19), (3, 1, 11)]
    (fun _ h => nomatch h) (by decide)

lemma elim_b1_6 : ∀ n idx : ℕ, idx < 5 →
    2 * n + 1 = (195 + 210 * 0) + 210 * idx → RowAllPrime n → False :=
  ap_elim (N0 := 195 + 210 * 0) (step := 210) (count := 5) [] [(0, 3, 11), (1, 1, 13), (2, 2, 13), (3, 3, 19), (4, 3, 13)]
    (fun _ h => nomatch h) (by decide)

lemma elim_b2_3 : ∀ n idx : ℕ, idx < 1 →
    2 * n + 1 = (2145 + 2310 * 0) + 2310 * idx → RowAllPrime n → False :=
  ap_elim (N0 := 2145 + 2310 * 0) (step := 2310) (count := 1) [] [(0, 9, 23)]
    (fun _ h => nomatch h) (by decide)

lemma elim_b2_5 : ∀ n idx : ℕ, idx < 1 →
    2 * n + 1 = (495 + 2310 * 1) + 2310 * idx → RowAllPrime n → False :=
  ap_elim (N0 := 495 + 2310 * 1) (step := 2310) (count := 1) [] [(0, 5, 47)]
    (fun _ h => nomatch h) (by decide)

lemma elim_b2_6 : ∀ n idx : ℕ, idx < 1 →
    2 * n + 1 = (825 + 2310 * 1) + 2310 * idx → RowAllPrime n → False :=
  ap_elim (N0 := 825 + 2310 * 1) (step := 2310) (count := 1) [] [(0, 1, 13)]
    (fun _ h => nomatch h) (by decide)

lemma elim_b3_3 : ∀ n idx : ℕ, idx < 8 →
    2 * n + 1 = (2145 + 30030 * 1) + 30030 * idx → RowAllPrime n → False :=
  ap_elim (N0 := 2145 + 30030 * 1) (step := 30030) (count := 8) [] [(0, 2, 53), (1, 1, 17), (2, 6, 61), (3, 4, 43), (4, 2, 67), (5, 1, 29), (6, 3, 17), (7, 1, 19)]
    (fun _ h => nomatch h) (by decide)

lemma elim_b3_5 : ∀ n idx : ℕ, idx < 8 →
    2 * n + 1 = (23595 + 30030 * 0) + 30030 * idx → RowAllPrime n → False :=
  ap_elim (N0 := 23595 + 30030 * 0) (step := 30030) (count := 8) [] [(0, 2, 31), (1, 2, 29), (2, 2, 23), (3, 2, 79), (4, 5, 53), (5, 3, 71), (6, 4, 37), (7, 1, 37)]
    (fun _ h => nomatch h) (by decide)

lemma elim_b3_6 : ∀ n idx : ℕ, idx < 9 →
    2 * n + 1 = (19305 + 30030 * 0) + 30030 * idx → RowAllPrime n → False :=
  ap_elim (N0 := 19305 + 30030 * 0) (step := 30030) (count := 9) [] [(0, 1, 97), (1, 5, 47), (2, 1, 19), (3, 12, 29), (4, 3, 17), (5, 1, 41), (6, 2, 19), (7, 2, 37), (8, 2, 53)]
    (fun _ h => nomatch h) (by decide)

lemma elim_b4_3_0 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = (122265 + 570570 * 1) + 570570 * idx → RowAllPrime n → False :=
  ap_elim (N0 := 122265 + 570570 * 1) (step := 570570) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(7, 5, 47), (14, 3, 41), (27, 3, 97), (40, 6, 59), (45, 3, 71), (73, 3, 29)]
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

lemma elim_b4_3_1 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = (122265 + 570570 * 81) + 570570 * idx → RowAllPrime n → False :=
  ap_elim (N0 := 122265 + 570570 * 81) (step := 570570) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(15, 11, 61), (16, 2, 37), (17, 2, 29), (19, 6, 59), (33, 9, 53), (36, 2, 53), (49, 5, 37), (53, 2, 37), (56, 2, 71), (59, 4, 61), (62, 12, 41), (63, 3, 37)]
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

lemma elim_b4_3_2 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = (122265 + 570570 * 161) + 570570 * idx → RowAllPrime n → False :=
  ap_elim (N0 := 122265 + 570570 * 161) (step := 570570) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(0, 1, 41), (4, 16, 37), (15, 7, 61), (30, 1, 79), (51, 11, 37), (61, 3, 97), (68, 4, 29), (75, 3, 47)]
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

lemma elim_b4_3_3 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = (122265 + 570570 * 241) + 570570 * idx → RowAllPrime n → False :=
  ap_elim (N0 := 122265 + 570570 * 241) (step := 570570) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(4, 2, 37), (25, 5, 79), (27, 4, 53), (37, 5, 29), (71, 4, 37), (77, 6, 29)]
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

lemma elim_b4_3_4 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = (122265 + 570570 * 321) + 570570 * idx → RowAllPrime n → False :=
  ap_elim (N0 := 122265 + 570570 * 321) (step := 570570) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(0, 2, 47), (9, 2, 29), (26, 5, 59), (30, 1, 37), (32, 10, 37), (42, 5, 61), (43, 2, 59), (54, 7, 41), (74, 2, 67), (77, 7, 29), (78, 9, 97)]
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

lemma elim_b4_3_5 : ∀ n idx : ℕ, idx < 70 →
    2 * n + 1 = (122265 + 570570 * 401) + 570570 * idx → RowAllPrime n → False :=
  ap_elim (N0 := 122265 + 570570 * 401) (step := 570570) (count := 70)
  [(17, 8, 107286), (23, 11, 340830), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(5, 5, 59), (15, 3, 97), (18, 10, 59), (28, 1, 29), (32, 2, 79), (35, 11, 41), (36, 9, 71), (42, 3, 79), (49, 3, 53), (59, 3, 67)]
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

lemma b4_adv_3 (n k : ℕ) (hrow : RowAllPrime n) (hk : 2 * n + 1 = 122265 + 570570 * k) (hk0 : 1 ≤ k) :
    471 ≤ k := by
  have h1 : 81 ≤ k := advance_ap (elim_b4_3_0 n) hrow k hk hk0
  have h2 : 161 ≤ k := advance_ap (elim_b4_3_1 n) hrow k hk h1
  have h3 : 241 ≤ k := advance_ap (elim_b4_3_2 n) hrow k hk h2
  have h4 : 321 ≤ k := advance_ap (elim_b4_3_3 n) hrow k hk h3
  have h5 : 401 ≤ k := advance_ap (elim_b4_3_4 n) hrow k hk h4
  have h6 : 471 ≤ k := advance_ap (elim_b4_3_5 n) hrow k hk h5
  exact h6

lemma elim_b4_5_0 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = (203775 + 570570 * 1) + 570570 * idx → RowAllPrime n → False :=
  ap_elim (N0 := 203775 + 570570 * 1) (step := 570570) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(2, 5, 37), (17, 4, 53), (18, 7, 61), (34, 5, 59), (35, 15, 37), (63, 5, 97), (73, 4, 37)]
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

lemma elim_b4_5_1 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = (203775 + 570570 * 81) + 570570 * idx → RowAllPrime n → False :=
  ap_elim (N0 := 203775 + 570570 * 81) (step := 570570) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(0, 2, 37), (14, 6, 41), (24, 4, 61), (39, 2, 41), (62, 1, 29), (74, 1, 41), (75, 4, 41)]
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

lemma elim_b4_5_2 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = (203775 + 570570 * 161) + 570570 * idx → RowAllPrime n → False :=
  ap_elim (N0 := 203775 + 570570 * 161) (step := 570570) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(5, 4, 61), (15, 3, 59), (28, 2, 29), (36, 2, 61), (42, 8, 47), (49, 12, 37), (61, 4, 37), (63, 1, 37), (66, 4, 47), (67, 1, 71)]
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

lemma elim_b4_5_3 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = (203775 + 570570 * 241) + 570570 * idx → RowAllPrime n → False :=
  ap_elim (N0 := 203775 + 570570 * 241) (step := 570570) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(10, 3, 79), (20, 1, 37), (21, 4, 29), (24, 14, 41), (32, 6, 71), (33, 4, 47), (38, 4, 41), (44, 1, 59), (56, 7, 59), (71, 6, 79), (73, 1, 61), (75, 12, 29), (78, 1, 41)]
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

lemma elim_b4_5_4 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = (203775 + 570570 * 321) + 570570 * idx → RowAllPrime n → False :=
  ap_elim (N0 := 203775 + 570570 * 321) (step := 570570) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(18, 3, 29), (22, 5, 53), (27, 1, 67), (37, 12, 37), (39, 1, 41), (78, 2, 79)]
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

lemma elim_b4_5_5 : ∀ n idx : ℕ, idx < 70 →
    2 * n + 1 = (203775 + 570570 * 401) + 570570 * idx → RowAllPrime n → False :=
  ap_elim (N0 := 203775 + 570570 * 401) (step := 570570) (count := 70)
  [(17, 8, 107286), (23, 11, 340830), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(9, 4, 61), (32, 1, 29), (34, 2, 47), (44, 12, 67), (48, 5, 53), (54, 3, 29), (64, 2, 59)]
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

lemma b4_adv_5 (n k : ℕ) (hrow : RowAllPrime n) (hk : 2 * n + 1 = 203775 + 570570 * k) (hk0 : 1 ≤ k) :
    471 ≤ k := by
  have h1 : 81 ≤ k := advance_ap (elim_b4_5_0 n) hrow k hk hk0
  have h2 : 161 ≤ k := advance_ap (elim_b4_5_1 n) hrow k hk h1
  have h3 : 241 ≤ k := advance_ap (elim_b4_5_2 n) hrow k hk h2
  have h4 : 321 ≤ k := advance_ap (elim_b4_5_3 n) hrow k hk h3
  have h5 : 401 ≤ k := advance_ap (elim_b4_5_4 n) hrow k hk h4
  have h6 : 471 ≤ k := advance_ap (elim_b4_5_5 n) hrow k hk h5
  exact h6

lemma elim_b4_6_0 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = (529815 + 570570 * 0) + 570570 * idx → RowAllPrime n → False :=
  ap_elim (N0 := 529815 + 570570 * 0) (step := 570570) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(0, 13, 29), (4, 11, 67), (27, 3, 37), (41, 7, 29), (44, 13, 47), (61, 4, 59), (71, 6, 41), (72, 1, 29)]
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

lemma elim_b4_6_1 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = (529815 + 570570 * 80) + 570570 * idx → RowAllPrime n → False :=
  ap_elim (N0 := 529815 + 570570 * 80) (step := 570570) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(4, 4, 37), (8, 2, 67), (12, 2, 47), (26, 6, 29), (35, 3, 79), (37, 10, 29), (46, 1, 71), (56, 4, 83), (69, 3, 41), (72, 3, 29), (77, 7, 29)]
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

lemma elim_b4_6_2 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = (529815 + 570570 * 160) + 570570 * idx → RowAllPrime n → False :=
  ap_elim (N0 := 529815 + 570570 * 160) (step := 570570) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(3, 8, 67), (20, 5, 41), (27, 2, 71), (49, 4, 61), (51, 1, 53), (61, 5, 41), (71, 3, 41)]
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

lemma elim_b4_6_3 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = (529815 + 570570 * 240) + 570570 * idx → RowAllPrime n → False :=
  ap_elim (N0 := 529815 + 570570 * 240) (step := 570570) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(8, 9, 47), (13, 7, 37), (14, 1, 41), (15, 4, 41), (22, 5, 41), (36, 1, 59), (37, 7, 47), (45, 1, 97), (47, 3, 67), (59, 1, 47)]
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

lemma elim_b4_6_4 : ∀ n idx : ℕ, idx < 80 →
    2 * n + 1 = (529815 + 570570 * 320) + 570570 * idx → RowAllPrime n → False :=
  ap_elim (N0 := 529815 + 570570 * 320) (step := 570570) (count := 80)
  [(17, 8, 107286), (23, 11, 340830), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(23, 1, 83), (40, 3, 37), (44, 6, 53), (59, 2, 29), (74, 1, 59)]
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

lemma elim_b4_6_5 : ∀ n idx : ℕ, idx < 70 →
    2 * n + 1 = (529815 + 570570 * 400) + 570570 * idx → RowAllPrime n → False :=
  ap_elim (N0 := 529815 + 570570 * 400) (step := 570570) (count := 70)
  [(17, 8, 107286), (23, 11, 340830), (43, 14, 7185620863254), (31, 5, 65814), (73, 9, 18482773012462502166), (89, 11, 302397475636059102576918), (127, 7, 18446744078004584726), (151, 15, 340614714484742660938056006244441325846)]
  [(23, 1, 53), (25, 6, 29), (28, 6, 59), (29, 13, 41), (32, 2, 83), (38, 7, 37), (58, 10, 37), (63, 6, 37), (64, 13, 29), (69, 11, 29)]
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

lemma b4_adv_6 (n k : ℕ) (hrow : RowAllPrime n) (hk : 2 * n + 1 = 529815 + 570570 * k) (hk0 : 0 ≤ k) :
    470 ≤ k := by
  have h1 : 80 ≤ k := advance_ap (elim_b4_6_0 n) hrow k hk hk0
  have h2 : 160 ≤ k := advance_ap (elim_b4_6_1 n) hrow k hk h1
  have h3 : 240 ≤ k := advance_ap (elim_b4_6_2 n) hrow k hk h2
  have h4 : 320 ≤ k := advance_ap (elim_b4_6_3 n) hrow k hk h3
  have h5 : 400 ≤ k := advance_ap (elim_b4_6_4 n) hrow k hk h4
  have h6 : 470 ≤ k := advance_ap (elim_b4_6_5 n) hrow k hk h5
  exact h6

lemma step1_bound (n : ℕ) (hrow : RowAllPrime n) (hm15 : (2 * n + 1) % 15 = 0)
    (hr7 : (2 * n + 1) % 7 = 3 ∨ (2 * n + 1) % 7 = 5 ∨ (2 * n + 1) % 7 = 6) :
    (n = 22 ∨ n = 37) ∨ 1035 < 2 * n + 1 := by
  have hodd : (2 * n + 1) % 2 = 1 := two_mul_add_one_mod_two n
  rcases hr7 with h7 | h7 | h7
  · obtain ⟨k, hk⟩ := crt_ap (d := 15) (r7 := 3) (base := 45)
      (by decide) hm15 h7 hodd (by decide) (by decide) (by decide) (by decide) uniq_15
    by_cases hk0 : k = 0
    · left; left; omega
    · right
      have hge1 : 1 ≤ k := by clear hk; omega
      have hge5 : 5 ≤ k := advance_ap (elim_b1_3 n) hrow k hk hge1
      have hmul : 1095 ≤ 2 * n + 1 := by
        rw [hk]
        exact (by decide : 1095 ≤ 45 + 210 * 5).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 210 hge5) 45)
      exact Nat.lt_of_lt_of_le (by decide) hmul
  · obtain ⟨k, hk⟩ := crt_ap (d := 15) (r7 := 5) (base := 75)
      (by decide) hm15 h7 hodd (by decide) (by decide) (by decide) (by decide) uniq_15
    by_cases hk0 : k = 0
    · left; right; omega
    · right
      have hge1 : 1 ≤ k := by clear hk; omega
      have hge5 : 5 ≤ k := advance_ap (elim_b1_5 n) hrow k hk hge1
      have hmul : 1125 ≤ 2 * n + 1 := by
        rw [hk]
        exact (by decide : 1125 ≤ 75 + 210 * 5).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 210 hge5) 75)
      exact Nat.lt_of_lt_of_le (by decide) hmul
  · obtain ⟨k, hk⟩ := crt_ap (d := 15) (r7 := 6) (base := 195)
      (by decide) hm15 h7 hodd (by decide) (by decide) (by decide) (by decide) uniq_15
    right
    have hge5 : 5 ≤ k := advance_ap (elim_b1_6 n) hrow k hk (Nat.zero_le k)
    have hmul : 1245 ≤ 2 * n + 1 := by
      rw [hk]
      exact (by decide : 1245 ≤ 195 + 210 * 5).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 210 hge5) 195)
    exact Nat.lt_of_lt_of_le (by decide) hmul

lemma step2_bound (n : ℕ) (hrow : RowAllPrime n) (hm165 : (2 * n + 1) % 165 = 0)
    (hr7 : (2 * n + 1) % 7 = 3 ∨ (2 * n + 1) % 7 = 5 ∨ (2 * n + 1) % 7 = 6)
    (hgt : 1035 < 2 * n + 1) : 4109 < 2 * n + 1 := by
  have hodd : (2 * n + 1) % 2 = 1 := two_mul_add_one_mod_two n
  rcases hr7 with h7 | h7 | h7
  · obtain ⟨k, hk⟩ := crt_ap (d := 165) (r7 := 3) (base := 2145)
      (by decide) hm165 h7 hodd (by decide) (by decide) (by decide) (by decide) uniq_165
    have hge1 : 1 ≤ k := advance_ap (elim_b2_3 n) hrow k hk (Nat.zero_le k)
    have hmul : 4455 ≤ 2 * n + 1 := by
      rw [hk]
      exact (by decide : 4455 ≤ 2145 + 2310 * 1).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2310 hge1) 2145)
    exact Nat.lt_of_lt_of_le (by decide) hmul
  · obtain ⟨k, hk⟩ := crt_ap (d := 165) (r7 := 5) (base := 495)
      (by decide) hm165 h7 hodd (by decide) (by decide) (by decide) (by decide) uniq_165
    have hge1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 => by
      rw [hk0, Nat.mul_zero, Nat.add_zero] at hk
      exact absurd hgt (Nat.not_lt_of_ge (by rw [hk]; decide))
    have hge2 : 2 ≤ k := advance_ap (elim_b2_5 n) hrow k hk hge1
    have hmul : 5115 ≤ 2 * n + 1 := by
      rw [hk]
      exact (by decide : 5115 ≤ 495 + 2310 * 2).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2310 hge2) 495)
    exact Nat.lt_of_lt_of_le (by decide) hmul
  · obtain ⟨k, hk⟩ := crt_ap (d := 165) (r7 := 6) (base := 825)
      (by decide) hm165 h7 hodd (by decide) (by decide) (by decide) (by decide) uniq_165
    have hge1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 => by
      rw [hk0, Nat.mul_zero, Nat.add_zero] at hk
      exact absurd hgt (Nat.not_lt_of_ge (by rw [hk]; decide))
    have hge2 : 2 ≤ k := advance_ap (elim_b2_6 n) hrow k hk hge1
    have hmul : 5445 ≤ 2 * n + 1 := by
      rw [hk]
      exact (by decide : 5445 ≤ 825 + 2310 * 2).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2310 hge2) 825)
    exact Nat.lt_of_lt_of_le (by decide) hmul

lemma step3_bound (n : ℕ) (hrow : RowAllPrime n) (hm2145 : (2 * n + 1) % 2145 = 0)
    (hr7 : (2 * n + 1) % 7 = 3 ∨ (2 * n + 1) % 7 = 5 ∨ (2 * n + 1) % 7 = 6)
    (hgt : 4109 < 2 * n + 1) : 262163 < 2 * n + 1 := by
  have hodd : (2 * n + 1) % 2 = 1 := two_mul_add_one_mod_two n
  rcases hr7 with h7 | h7 | h7
  · obtain ⟨k, hk⟩ := crt_ap (d := 2145) (r7 := 3) (base := 2145)
      (by decide) hm2145 h7 hodd (by decide) (by decide) (by decide) (by decide) uniq_2145
    have hge1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 => by
      rw [hk0, Nat.mul_zero, Nat.add_zero] at hk
      exact absurd hgt (Nat.not_lt_of_ge (by rw [hk]; decide))
    have hge9 : 9 ≤ k := advance_ap (elim_b3_3 n) hrow k hk hge1
    have hmul : 272415 ≤ 2 * n + 1 := by
      rw [hk]
      exact (by decide : 272415 ≤ 2145 + 30030 * 9).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 30030 hge9) 2145)
    exact Nat.lt_of_lt_of_le (by decide) hmul
  · obtain ⟨k, hk⟩ := crt_ap (d := 2145) (r7 := 5) (base := 23595)
      (by decide) hm2145 h7 hodd (by decide) (by decide) (by decide) (by decide) uniq_2145
    have hge8 : 8 ≤ k := advance_ap (elim_b3_5 n) hrow k hk (Nat.zero_le k)
    have hmul : 263835 ≤ 2 * n + 1 := by
      rw [hk]
      exact (by decide : 263835 ≤ 23595 + 30030 * 8).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 30030 hge8) 23595)
    exact Nat.lt_of_lt_of_le (by decide) hmul
  · obtain ⟨k, hk⟩ := crt_ap (d := 2145) (r7 := 6) (base := 19305)
      (by decide) hm2145 h7 hodd (by decide) (by decide) (by decide) (by decide) uniq_2145
    have hge9 : 9 ≤ k := advance_ap (elim_b3_6 n) hrow k hk (Nat.zero_le k)
    have hmul : 289575 ≤ 2 * n + 1 := by
      rw [hk]
      exact (by decide : 289575 ≤ 19305 + 30030 * 9).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 30030 hge9) 19305)
    exact Nat.lt_of_lt_of_le (by decide) hmul

lemma step4_bound (n : ℕ) (hrow : RowAllPrime n) (hm40755 : (2 * n + 1) % 40755 = 0)
    (hr7 : (2 * n + 1) % 7 = 3 ∨ (2 * n + 1) % 7 = 5 ∨ (2 * n + 1) % 7 = 6)
    (hgt : 262163 < 2 * n + 1) : 268435485 < 2 * n + 1 := by
  have hodd : (2 * n + 1) % 2 = 1 := two_mul_add_one_mod_two n
  rcases hr7 with h7 | h7 | h7
  · obtain ⟨k, hk⟩ := crt_ap (d := 40755) (r7 := 3) (base := 122265)
      (by decide) hm40755 h7 hodd (by decide) (by decide) (by decide) (by decide) uniq_40755
    have hge1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 => by
      rw [hk0, Nat.mul_zero, Nat.add_zero] at hk
      exact absurd hgt (Nat.not_lt_of_ge (by rw [hk]; decide))
    have hge471 : 471 ≤ k := b4_adv_3 n k hrow hk hge1
    have hmul : 268860735 ≤ 2 * n + 1 := by
      rw [hk]
      exact (by decide : 268860735 ≤ 122265 + 570570 * 471).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 570570 hge471) 122265)
    exact Nat.lt_of_lt_of_le (by decide) hmul
  · obtain ⟨k, hk⟩ := crt_ap (d := 40755) (r7 := 5) (base := 203775)
      (by decide) hm40755 h7 hodd (by decide) (by decide) (by decide) (by decide) uniq_40755
    have hge1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 => by
      rw [hk0, Nat.mul_zero, Nat.add_zero] at hk
      exact absurd hgt (Nat.not_lt_of_ge (by rw [hk]; decide))
    have hge471 : 471 ≤ k := b4_adv_5 n k hrow hk hge1
    have hmul : 268942245 ≤ 2 * n + 1 := by
      rw [hk]
      exact (by decide : 268942245 ≤ 203775 + 570570 * 471).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 570570 hge471) 203775)
    exact Nat.lt_of_lt_of_le (by decide) hmul
  · obtain ⟨k, hk⟩ := crt_ap (d := 40755) (r7 := 6) (base := 529815)
      (by decide) hm40755 h7 hodd (by decide) (by decide) (by decide) (by decide) uniq_40755
    have hge470 : 470 ≤ k := b4_adv_6 n k hrow hk (Nat.zero_le k)
    have hmul : 268697715 ≤ 2 * n + 1 := by
      rw [hk]
      exact (by decide : 268697715 ≤ 529815 + 570570 * 470).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 570570 hge470) 529815)
    exact Nat.lt_of_lt_of_le (by decide) hmul

theorem main : H1 → H2 → OMA.R_oeis_a089654_R1.H2 := by
  intro h1 h2 n hn19 hrow hm15 hr7
  rcases step1_bound n hrow hm15 hr7 with hsol | hgt10
  · exact hsol
  have hgt10p : 2 ^ 10 + 11 < 2 * n + 1 := by
    rw [show 2 ^ 10 + 11 = 1035 by decide]; exact hgt10
  have hm11 : (2 * n + 1) % 11 = 0 :=
    dvd_of_prim_root hrow (by decide) hgt10p cover_11
  have hm165 : (2 * n + 1) % 165 = 0 :=
    mod_mul_eq_zero (by decide : Nat.Coprime 15 11) hm15 hm11
  have hgt12 : 4109 < 2 * n + 1 := step2_bound n hrow hm165 hr7 hgt10
  have hgt12p : 2 ^ 12 + 13 < 2 * n + 1 := by
    rw [show 2 ^ 12 + 13 = 4109 by decide]; exact hgt12
  have hm13 : (2 * n + 1) % 13 = 0 :=
    dvd_of_prim_root hrow (by decide) hgt12p cover_13
  have hm2145 : (2 * n + 1) % 2145 = 0 :=
    mod_mul_eq_zero (by decide : Nat.Coprime 165 13) hm165 hm13
  have hgt18 : 262163 < 2 * n + 1 := step3_bound n hrow hm2145 hr7 hgt12
  have hgt18p : 2 ^ 18 + 19 < 2 * n + 1 := by
    rw [show 2 ^ 18 + 19 = 262163 by decide]; exact hgt18
  have hm19 : (2 * n + 1) % 19 = 0 :=
    dvd_of_prim_root hrow (by decide) hgt18p cover_19
  have hm40755 : (2 * n + 1) % 40755 = 0 :=
    mod_mul_eq_zero (by decide : Nat.Coprime 2145 19) hm2145 hm19
  have hgt28 : 268435485 < 2 * n + 1 := step4_bound n hrow hm40755 hr7 hgt18
  have hgt28p : 2 ^ 28 + 29 < 2 * n + 1 := by
    rw [show 2 ^ 28 + 29 = 268435485 by decide]; exact hgt28
  have hm29 : (2 * n + 1) % 29 = 0 :=
    dvd_of_prim_root hrow (by decide) hgt28p cover_29
  have hm1181895 : (2 * n + 1) % 1181895 = 0 :=
    mod_mul_eq_zero (by decide : Nat.Coprime 40755 29) hm40755 hm29
  by_cases h36 : 2 * n + 1 ≤ 2 ^ 36 + 37
  · exact False.elim (h1 n hn19 hrow hm1181895 hr7 hgt28p h36)
  · have hgt36 : 2 ^ 36 + 37 < 2 * n + 1 := Nat.lt_of_not_ge h36
    have hgt36p : 2 ^ (37 - 1) + 37 < 2 * n + 1 := by simpa using hgt36
    have hm37 : (2 * n + 1) % 37 = 0 :=
      dvd_of_prim_root hrow (by decide) hgt36p cover_37
    have hm43730115 : (2 * n + 1) % 43730115 = 0 :=
      mod_mul_eq_zero (by decide : Nat.Coprime 1181895 37) hm1181895 hm37
    exact False.elim (h2 n hn19 hrow hm43730115 hr7 hgt36)

end OMA.R_oeis_a089654_R1_H2_R2
