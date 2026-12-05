import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R2

/-!
Research helper for H2 of the merged #42046 reduction. No uniform bound on the
binary exponent is claimed. This proves the additional necessary condition |S|≤13.
The weight argument, supplier restrictions and smooth-budget machinery are adapted
from @CBaquero's #42046 (source blob e75eb9358275507fd98b517194cdc723a3b37f9e),
which credits notes196428,196332,197542. The parent imports the merged setup7,
facts, S_abund, masterU and Erdos1052C9 factorization helpers.
The new steps are the nine-prime core gap, the stronger19-supplier cutoff, and
using these with the d17 admissibility budget to exclude cardinality14.
-/

namespace Erdos1052Card13Arithmetic

-- The factorization helpers are copied from the merged Erdos1052C9 source.
private theorem odd_prime_factor {m : ℕ} (hmo : Odd m) (hm1 : m ≠ 1) :
    ∃ r k : ℕ, r.Prime ∧ r ≠ 2 ∧ m = r * k ∧ 1 ≤ k := by
  have hm0 : 0 < m := hmo.pos
  refine ⟨m.minFac, m / m.minFac, Nat.minFac_prime hm1, fun h => ?_, ?_, ?_⟩
  · have := Nat.minFac_dvd m
    rw [h] at this
    exact (Nat.not_even_iff_odd.mpr hmo) (even_iff_two_dvd.mpr this)
  · exact (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
  · exact Nat.div_pos (Nat.minFac_le hm0) (Nat.minFac_pos m)

private theorem split_odd {p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : Nat.Coprime 2 c) (hd : c ∣ p + 1) :
    ∃ e m : ℕ, Odd m ∧ p + 1 = 2 * c * (2 ^ e * m) := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  obtain ⟨j, hj⟩ : 2 * c ∣ p + 1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc h2 hd
  have hj0 : j ≠ 0 := by rintro rfl; omega
  obtain ⟨e, m, hmo, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hj0
  exact ⟨e, m, hmo, hj⟩

theorem core_gap {q : ℕ}
    (h : (q + 1) * 386188542298030080 ≤ 2 * (q * 193171615906768485)) :
    2497 ≤ q := by omega

theorem member_floor {s z : ℕ} (h14 : 14 ≤ s) (hsize : s + 3 ≤ z)
    (h : ((z : ℚ) + 1) / ((z : ℚ) - 2 - s) ≤ 2101 / 2097) : 7927 ≤ z := by
  have hzq : (s : ℚ) + 3 ≤ z := by exact_mod_cast hsize
  have hs : (14 : ℚ) ≤ s := by exact_mod_cast h14
  rw [div_le_iff₀ (by linarith : (0 : ℚ) < z - 2 - s)] at h
  exact_mod_cast (show (7927 : ℚ) ≤ z by linarith only [h, hs])

-- Refines @CBaquero's checked19 in #42046 using the nine-prime core gap.
theorem nineteen_supplier {p : ℕ} (hp : p.Prime) (hfloor : 34959 ≤ p)
    (hd : 19 ∣ p + 1) (hsq : ¬19 * 19 ∣ p + 1)
    (allowed : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      r = 19 ∨ r = 1783 ∨ 2497 ≤ r) : 94885 ≤ p := by
  by_contra hlt
  obtain ⟨e, m, hodd, hfac⟩ := split_odd hp (by omega) (by decide : Nat.Coprime 2 19) hd
  by_cases h1 : m = 1
  · subst m
    simp only [mul_one] at hfac
    have he1 : 2 ^ 9 < 2 ^ e := by norm_num; omega
    have he2 : 2 ^ e < 2 ^ 12 := by norm_num; omega
    have h1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp he1
    have h2 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp he2
    have he : e = 10 ∨ e = 11 := by omega
    rcases he with rfl | rfl
    · norm_num at hfac
      obtain rfl : p = 38911 := by omega
      exact (Nat.not_prime_of_dvd_of_lt (by decide : 167 ∣ 38911)
        (by decide) (by decide)) hp
    · norm_num at hfac
      obtain rfl : p = 77823 := by omega
      exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 77823)
        (by decide) (by decide)) hp
  obtain ⟨r, j, hr, hr2, rfl, hj⟩ := odd_prime_factor hodd h1
  have hrd : r ∣ p + 1 := ⟨2 * 19 * 2 ^ e * j, by rw [hfac]; ring⟩
  let b := 2 ^ e * j
  have hb : 0 < b := Nat.mul_pos (Nat.two_pow_pos _) hj
  have hb' : p + 1 = 38 * (r * b) := by dsimp [b]; rw [hfac]; ring
  rcases allowed r hr hr2 hrd with rfl | rfl | hrlo
  · exact hsq ⟨2 * b, by rw [hb']; ring⟩
  · have hb1 : b = 1 := by
      by_contra hn
      have htwo := Nat.mul_le_mul_left 1783 (show 2 ≤ b by omega)
      omega
    rw [hb1, mul_one] at hb'
    obtain rfl : p = 67753 := by omega
    exact (Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 67753)
      (by decide) (by decide)) hp
  · have hrb : r ≤ r * b := Nat.le_mul_of_pos_right r hb
    omega

theorem final_weight :
    (1048577 / 1048576 : ℚ) *
      ((4 / 3 * (6 / 5 * (20 / 19 * (94886 / 94884)))) *
        (8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222)))) *
        (32 / 31 * (992 / 991 * (7928 / 7927 * (1014656 / 1014654)))) * 1) *
      ((8192 / 8191 * (16382 / 16381 * (1048384 / 1048382))) * (32768 / 32767)) *
      ((1 + 1 / (2097 * 2100)) *
        (1 / (1 - (4 / 3 * (6300 / 6296) * (1 / 17 * (4 / 2097)))))) < 2 := by
  norm_num


end Erdos1052Card13Arithmetic

namespace Erdos1052Card13

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R2

set_option maxHeartbeats 2000000 in
theorem node_card14_impossible {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ 4 / 3 * (6300 / 6296) * (1 / 17 * (4 / 2097)))
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h991 : 991 ∈ P) (h1783 : 1783 ∈ P) (h7927 : 7927 ∈ P) (h7927N : 7927 ∉ N)
    (hN7 : ∀ z ∈ N, 7927 ≤ z) (h607 : 607 ∉ P) :
    False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 991 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 991 h991 hd (by norm_num)
  have T223 : ∀ p ∈ P, 223 ∣ p + 1 → p = 1783 := fun p hp hd =>
    S2 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 1783 h1783 hd (by norm_num)
  have T991p : ∀ p ∈ P, 991 ∣ p + 1 → p = 7927 := fun p hp hd =>
    S2 991 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 7927 h7927 hd (by norm_num)
  have hA : ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m3
    · exact m5
    · exact m7
    · exact m19
    · exact m31
    · exact h223
    · exact h991
    · exact h1783
  have gap : ∀ q ∈ P, q ≠ 3 → q ≠ 5 → q ≠ 7 → q ≠ 19 → q ≠ 31 → q ≠ 223 → 920 ≤ q := by
    intro q hq e3 e5 e7 e19 e31 e223
    by_cases e991 : q = 991
    · omega
    by_cases e1783 : q = 1783
    · omega
    have hqA : q ∉ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have h := S_abund hP (K_pos hN hK) hKK1 E (Finset.insert_subset hq hA)
    rw [Finset.prod_insert hqA, Finset.prod_insert hqA] at h
    have e1 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ), (p + 1) = 48711975567360 := by decide
    have e2 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ), p = 24368817447555 := by decide
    rw [e1, e2] at h
    omega
  have hA9 : insert 7927 ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) ⊆ P :=
    Finset.insert_subset h7927 hA
  have gap2497 (q : ℕ) (hq : q ∈ P)
      (hqA : q ∉ insert 7927 ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ)) :
      2497 ≤ q := by
    have h := S_abund hP (K_pos hN hK) hKK1 E (Finset.insert_subset hq hA9)
    rw [Finset.prod_insert hqA, Finset.prod_insert hqA] at h
    have e1 : ∏ p ∈ insert 7927 ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ),
        (p + 1) = 386188542298030080 := by decide
    have e2 : ∏ p ∈ insert 7927 ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ),
        p = 193171615906768485 := by decide
    rw [e1, e2] at h
    exact Erdos1052Card13Arithmetic.core_gap h.le
  -- an odd prime factor r of p + 1 (p ∈ P): either r ∈ N (so r ≥ 2100) or r ∈ P
  have fac : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      2100 ≤ r ∨ (r ∉ N ∧ (r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ 920 ≤ r)) := by
    intro p hp r hr hr2 hrd
    by_cases hrN : r ∈ N
    · exact Or.inl (hNb r hrN)
    · right
      refine ⟨hrN, ?_⟩
      have hrP := S1 r hr hr2 hrN p hp hrd
      by_cases e3 : r = 3
      · exact Or.inl e3
      by_cases e5 : r = 5
      · exact Or.inr (Or.inl e5)
      by_cases e7 : r = 7
      · exact Or.inr (Or.inr (Or.inl e7))
      by_cases e19 : r = 19
      · exact Or.inr (Or.inr (Or.inr (Or.inl e19)))
      by_cases e31 : r = 31
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e31))))
      by_cases e223 : r = 223
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e223)))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (gap r hrP e3 e5 e7 e19 e31 e223))))))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (94886 / 94884))) else
      if p = 5 then 6 / 5 * (20 / 19 * (94886 / 94884)) else
      if p = 19 then 20 / 19 * (94886 / 94884) else
      if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) else
      if p = 223 then 224 / 223 * (1784 / 1783 * (228224 / 228222)) else
      if p = 1783 then 1784 / 1783 * (228224 / 228222) else
      if p = 31 then 32 / 31 * (992 / 991 * (7928 / 7927 * (1014656 / 1014654))) else
      if p = 991 then 992 / 991 * (7928 / 7927 * (1014656 / 1014654)) else
      if p = 7927 then 7928 / 7927 * (1014656 / 1014654) else
      if p = 8191 then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else
      if p = 16381 then 16382 / 16381 * (1048384 / 1048382) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (94886 / 94884))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (94886 / 94884)) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (94886 / 94884) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1784 / 1783 * (228224 / 228222)) := by rw [hβ]; norm_num
  have b1783 : β 1783 = 1784 / 1783 * (228224 / 228222) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (992 / 991 * (7928 / 7927 * (1014656 / 1014654))) := by rw [hβ]; norm_num
  have b991 : β 991 = 992 / 991 * (7928 / 7927 * (1014656 / 1014654)) := by rw [hβ]; norm_num
  have b7927 : β 7927 = 7928 / 7927 * (1014656 / 1014654) := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (1048384 / 1048382) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 223 → c ≠ 1783 → c ≠ 31 → c ≠ 991 → c ≠ 7927 → c ≠ 8191 → c ≠ 16381 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e223, if_neg e1783, if_neg e31, if_neg e991, if_neg e7927, if_neg e8191, if_neg e16381, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num
    by_cases e1783 : p = 1783
    · subst e1783; rw [b1783]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e991 : p = 991
    · subst e991; rw [b991]; norm_num
    by_cases e7927 : p = 7927
    · subst e7927; rw [b7927]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e16381 : p = 16381
    · subst e16381; rw [b16381]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  -- every odd prime factor of p + 1 that is not in N is at least c, and the ones in N are ≥ 2100
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine masterU hP hN hK hKr hNb (4 / 3 * (6300 / 6296) * (1 / 17 * (4 / 2097))) (by norm_num) hD E hm T3 β hB ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      have hge : 34959 ≤ p := T19a (hP p hp).1 hd
        (S4b 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have h19r := hmin r hr hr2 hrN hrd
            rcases h with h | h | h | h | h | h | h
            · omega
            · omega
            · omega
            · exact Or.inl h
            · exfalso
              subst h
              have e991 : p = 991 := T31 p hp hrd
              subst e991
              norm_num at hd
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h))
        (by
          by_contra hlt
          rcases hs p hp (by omega) with rfl | rfl | rfl | rfl | rfl <;> norm_num at hd)
        (fun h => h607 (h ▸ hp))
      have hbetter := Erdos1052Card13Arithmetic.nineteen_supplier (hP p hp).1 hge hd
        (S4b 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp) (by
          intro r hr hr2 hrd
          by_cases hhi : 2497 ≤ r
          · exact Or.inr (Or.inr hhi)
          -- The stronger cardinality-derived floor is essential here:2100 is insufficient.
          have hrN : r ∉ N := fun h => by have hh := hN7 r h; omega
          have hrP := S1 r hr hr2 hrN p hp hrd
          have hcls : r ∈ insert 7927 ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) := by
            by_contra hout
            have hh := gap2497 r hrP hout
            omega
          have n3 : r ≠ 3 := by rintro rfl; have hh := T3 p hp hrd; omega
          have n5 : r ≠ 5 := by rintro rfl; have hh := T5 p hp hrd; omega
          have n7 : r ≠ 7 := by rintro rfl; have hh := T7 p hp hrd; omega
          have n31 : r ≠ 31 := by rintro rfl; have hh := T31 p hp hrd; omega
          have n223 : r ≠ 223 := by rintro rfl; have hh := T223 p hp hrd; omega
          have n991 : r ≠ 991 := by rintro rfl; have hh := T991p p hp hrd; omega
          simp only [Finset.mem_insert, Finset.mem_singleton] at hcls
          omega)
      rw [b19]
      exact step_ge (t := 94885) (by norm_num) hbetter (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 223 := T7 p hp hd
      rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      obtain rfl : p = 1783 := T223 p hp hd
      rw [b223, b1783]; norm_num
    by_cases e1783 : c = 1783
    · subst e1783
      have hge : 228223 ≤ p := T1783w (hP p hp).1 hd
        (S4b 1783 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
      rw [b1783]
      exact step_ge (t := 228223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : p = 991 := T31 p hp hd
      rw [b31, b991]; norm_num
    by_cases e991 : c = 991
    · subst e991
      obtain rfl : p = 7927 := T991p p hp hd
      rw [b991, b7927]; norm_num
    by_cases e7927 : c = 7927
    · subst e7927
      have hge : 1014655 ≤ p := T7927w (hP p hp).1 hd
        (S4b 7927 (by norm_num) (by norm_num) h7927N p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then hN7 r hrN else hmin r hr hr2 hrN hrd)
      rw [b7927]
      exact step_ge (t := 1014655) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      rcases T8191z (hP p hp).1 hd (hmin2100 p hp 8191 (by norm_num) hmin) with rfl | rfl | hge
      · rw [b8191, b16381]; norm_num
      · rw [b8191, bd 262111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      · rw [b8191]
        exact step_ge (t := 524223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e16381 : c = 16381
    · subst e16381
      have hge : 1048383 ≤ p := T16381z (hP p hp).1 hd (hmin2100 p hp 16381 (by norm_num) hmin)
      rw [b16381]
      exact step_ge (t := 1048383) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; norm_num
  · rw [b3, b7, b31, b127, b8191]
    exact Erdos1052Card13Arithmetic.final_weight

theorem min7927_card14 {S : Finset ℕ}
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097)
    (h14 : 14 ≤ S.card) (z : ℕ) (hz : z ∈ S) : 7927 ≤ z := by
  have hzq (w) (hw : w ∈ S) : (S.card:ℚ)+3 ≤ w := by exact_mod_cast (hadm1 w hw).2
  have hn (w) (hw : w ∈ S) : 1 ≤ ((w:ℚ)+1)/((w:ℚ)-2-S.card) := by
    rw [le_div_iff₀ (by linarith only [hzq w hw])]
    have : (0:ℚ) ≤ S.card := by positivity
    linarith only [this]
  have hi := Finset.prod_le_prod_of_subset_of_one_le (f:=fun w : ℕ => ((w:ℚ)+1)/((w:ℚ)-2-S.card))
    (Finset.singleton_subset_iff.mpr hz) (fun w hw => by
      obtain rfl := Finset.mem_singleton.mp hw
      exact zero_le_one.trans (hn _ hz)) (fun w hw _ => hn w hw)
  rw [Finset.prod_singleton] at hi
  have hle := hi.trans hadm2
  exact Erdos1052Card13Arithmetic.member_floor h14 (hadm1 z hz).2 hle

set_option maxHeartbeats 2000000 in
theorem card_le_thirteen {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n)
    (h7927 : 7927 ∣ n) (h7927sq : ¬7927 ^ 2 ∣ n) (hm : 20 ≤ padicValNat 2 n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) :
    S.card ≤ 13 := by
  by_contra! h14
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat ((by decide : 1 ≤ 20).trans hm)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card+3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1,hadm1 z hz⟩
  have hNb := adm_ge_2100 hNS hadm2
  obtain ⟨K,K',P,hP,hK,hKK1,hKr0,E,hmem⟩ := setup7 h hS h2
  have hKr : (K':ℚ)/K ≤ 1+1/(2097*2100) :=
    hKr0.trans (kk_bound subset_rfl hNb (adm_hY hNS hadm2))
  obtain ⟨_,_,S2,_,_,_,_,_⟩ := facts hP hK E
  have mem : ∀ q, q.Prime → q ∣ n → q < 2100 → q ≠ 2 → q ∈ P := fun q hq hqn hl hn =>
    (hmem q).mpr ⟨hq,hn,hqn,big_notMem hNb hl⟩
  have m3 := mem 3 (by norm_num) h3 (by norm_num) (by norm_num)
  have m5 := mem 5 (by norm_num) h5 (by norm_num) (by norm_num)
  have m7 := mem 7 (by norm_num) h7 (by norm_num) (by norm_num)
  have m19 := mem 19 (by norm_num) h19 (by norm_num) (by norm_num)
  have m31 := mem 31 (by norm_num) h31 (by norm_num) (by norm_num)
  have m223 := mem 223 (by norm_num) h223 (by norm_num) (by norm_num)
  have m991 := mem 991 (by norm_num) h991 (by norm_num) (by norm_num)
  have m1783 := mem 1783 (by norm_num) h1783 (by norm_num) (by norm_num)
  have T3 : ∀ p ∈ P, 3 ∣ p+1 → p=5 := fun p hp hd =>
    S2 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 5 m5 hd (by norm_num)
  have T5 : ∀ p ∈ P, 5 ∣ p+1 → p=19 := fun p hp hd =>
    S2 5 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 19 m19 hd (by norm_num)
  have hs : ∀ q ∈ P, q<152 → q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 := by
    intro q hq hl
    obtain ⟨hp,hne,hd,_⟩ := (hmem q).mp hq
    rcases hsmall q hp hd (hl.trans (by decide)) with e | e | e | e | e | e | e | e | e
    · exact (hne e).elim
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr e)))
    all_goals subst q; norm_num at hl
  have h607 : 607 ∉ P := by
    intro hq
    obtain ⟨hp,_,hd,_⟩ := (hmem 607).mp hq
    have hh := hsmall 607 hp hd (by norm_num)
    norm_num at hh
  have m7927 : 7927 ∈ P := (hmem 7927).mpr
    ⟨by norm_num, by norm_num, h7927, fun hz => h7927sq ((hS 7927).mp hz).2.2⟩
  have hN7 := min7927_card14 hadm1 hadm2 h14
  exact node_card14_impossible hP hNS hK hKr hKK1 hNb
    (admissibleBudget hNS hadm2 (d := 17) (by decide) (Nat.add_le_add_right h14 3))
    E hm T3 T5 hs m3 m5 m7 m19 m31 m223 m991 m1783 m7927
    ((hmem 7927).mp m7927).2.2.2 hN7 h607


end Erdos1052Card13

-- Credit: @596050. The two remaining exponent bounds are still open.
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R2_H2_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → 128 ∣ padicValNat 2 n →
    8 ≤ S.card → S.card ≤ 14 → 7927 ∣ n → ¬7927^2 ∣ n → S.card ≤ 10 → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → 128 ∣ padicValNat 2 n →
    8 ≤ S.card → S.card ≤ 14 → 7927 ∣ n → ¬7927^2 ∣ n → 11 ≤ S.card → S.card ≤ 13 → padicValNat 2 n ≤ A

section

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R2.H2 := by
  intro h1 h2
  obtain ⟨A, hA⟩ := h1
  obtain ⟨B, hB⟩ := h2
  refine ⟨max A B, ?_⟩
  intro n hn hns S hS ha1 ha2 h4 h3 h5 h7 h19 hall h16 h64n h31 hgap
    h223 h991 h1783 h48 hY h2s h128 h8 h14 h7927 h7927sq
  have hc13 := Erdos1052Card13.card_le_thirteen hn hS ha1 ha2 h3 h5 h7 h19 h31
    h223 h991 h1783 h7927 h7927sq ((by decide : 20 ≤ 48).trans h48) hgap
  by_cases hc10 : S.card ≤ 10
  · exact (hA n hn hns S hS ha1 ha2 h4 h3 h5 h7 h19 hall h16 h64n h31 hgap
      h223 h991 h1783 h48 hY h2s h128 h8 h14 h7927 h7927sq hc10).trans (le_max_left A B)
  · have h11 : 11 ≤ S.card := Nat.lt_of_not_ge hc10
    exact (hB n hn hns S hS ha1 ha2 h4 h3 h5 h7 h19 hall h16 h64n h31 hgap
      h223 h991 h1783 h48 hY h2s h128 h8 h14 h7927 h7927sq h11 hc13).trans (le_max_right A B)

end

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R2_H2_R1
