import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2

/-!
We bound the binary exponent in the no-13 branch by reducing to the two remaining repeated primes, 11 and 19. The abundance inequalities extend the parent reduction. Explicit binary factors exclude every odd prime index below 131, using the residue obstruction previously proved in the H4.R4 reduction.
-/

namespace ThinKernelCut

theorem binary_two_impossible {z e : ℕ} {P : Finset ℕ} (hz : z.Prime) (hz2 : z ≠ 2)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h7 : 7 ∈ P)
    (E : (2 ^ 2 + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (2 + 1) * z ^ e * ∏ p ∈ P, p) : False := by
  have hx : (8 : ℕ) ∣ ∏ p ∈ P, (p + 1) := Finset.dvd_prod_of_mem (fun p => p+1) h7
  obtain ⟨w, hw⟩ := hx
  rw [hw] at E
  norm_num at E
  have hc : (5 * (1 + z ^ e)) * w = z ^ e * (∏ p ∈ P, p) := by nlinarith only [E]
  have zo := (hz.odd_of_ne_two hz2).pow (n := e)
  have po : Odd (∏ p ∈ P, p) := P.prod_induction _ Odd (fun _ _ => Odd.mul) (by decide)
    fun p hp => (hP p hp).1.odd_of_ne_two (hP p hp).2
  have hr := zo.mul po
  have hl : Even ((5 * (1 + z^e)) * w) := (((by decide : Odd (1 : ℕ)).add_odd zo).mul_left 5).mul_right w
  rw [hc] at hl
  obtain ⟨s, hs⟩ := hr
  obtain ⟨t, ht⟩ := hl
  omega

end ThinKernelCut

/-!
Uses Jiho Lee's (@DPS0340) no-13 branch weights and two-dimensional
telescoping estimates from the imported reduction, PR #44895.
The finite first row and the specialized weights at 31 and 73 handle
the prime bases below that reduction's previous cutoff 211.
-/

namespace ThinKernelCut

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts master_gen B_anti one_add_le_B
  mersenne_bound two_pow_of_no_odd_prime two_pow_mul_pow_of_odd_primes_eq
  prime_dvd_prime_pow kernel_balance_one one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1 (tpd)


set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem finite_bound : ∀ t : Fin 211, 11 ≤ t.val → t.val.Prime →
    t.val ∉ ({11,13,17,19,37} : Finset ℕ) →
    (∏ p ∈ ((Finset.Icc 1 4).image (fun k : ℕ => 2^k*t.val-1)).filter Nat.Prime,
        (((p : ℚ)+1)/((p : ℚ)-1))) *
    ((16*(t.val : ℚ)/(16*(t.val : ℚ)-2))*((t.val : ℚ)^2/((t.val : ℚ)^2-3))) ≤ (if t.val = 31 then 21/20 else 1019/1000) := by
  decide +kernel

private theorem leaf_cut {z : ℕ} (hz : z.Prime) (h11 : 11 ≤ z) (h211 : z < 211)
    (hex : z ∉ ({11,13,17,19,37} : Finset ℕ))
    (S : Finset ℕ) (β : ℕ → ℚ) (hp : ∀ q ∈ S, q.Prime)
    (hβ : ∀ q ∈ S, 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hform : ∀ q ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j) :
    ∏ q ∈ S, β q ≤ (if z=31 then 21/20 else 1019/1000) := by
  let T := ((Finset.Icc 1 4).image (fun k : ℕ => 2^k*z-1)).filter Nat.Prime
  let S' := S.filter (fun q => padicValNat z (q+1) = 1 ∧ padicValNat 2 (q+1) ≤ 4)
  have : Fact z.Prime := ⟨hz⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have sub : S' ⊆ T := by
    intro q hq
    obtain ⟨hqS,hj1,hk4⟩ := Finset.mem_filter.mp hq
    obtain ⟨k,j,hk,hj,hkj⟩ := hform q hqS
    have separate : ¬ z ∣ 2^k := fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow hd)
      omega
    have odd : ¬ 2 ∣ z^j := fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hz).mp (Nat.prime_two.dvd_of_dvd_pow hd)
      omega
    rw [hkj, padicValNat.mul (by positivity) (by positivity), padicValNat.eq_zero_of_not_dvd separate,
      padicValNat.prime_pow, zero_add] at hj1
    rw [hkj, padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd odd, add_zero] at hk4
    rw [hj1, pow_one] at hkj
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk,hk4⟩, by omega⟩,
      hp q hqS⟩
  have hT : ∀ q ∈ T, 1 ≤ ((q : ℚ)+1)/((q : ℚ)-1) := by
    intro q hq
    have h2 := (Finset.mem_filter.mp hq).2.two_le
    have : (2 : ℚ) ≤ q := by exact_mod_cast h2
    rw [le_div_iff₀ (by linarith)]; linarith
  have lo : ∏ q ∈ S', β q ≤ ∏ q ∈ T, ((q : ℚ)+1)/((q : ℚ)-1) :=
    (Finset.prod_le_prod (fun q hq => (hβ q (Finset.mem_filter.mp hq).1).1)
      (fun q hq => (hβ q (Finset.mem_filter.mp hq).1).2)).trans
    (prod_subset_one_le sub (fun q hq => zero_le_one.trans (hT q (sub hq))) hT)
  exact (zleaf_peel_bound hz (by omega) S β _ hβ hform lo (Finset.prod_nonneg fun q hq =>
    zero_le_one.trans (hT q hq))).trans (finite_bound ⟨z,h211⟩ h11 hz hex)

set_option maxRecDepth 6000 in
private theorem leaf37 {S : Finset ℕ} {β : ℕ → ℚ}
    (hp : ∀ q ∈ S, q.Prime)
    (hβ : ∀ q ∈ S, 0 ≤ β q ∧ β q ≤ ((q : ℚ)+1)/((q : ℚ)-1))
    (h73 : 1 ≤ β 73)
    (h73' : β 73 ≤ (74/73)*(1460/1458))
    (hform : ∀ q ∈ S, ∃ k j : ℕ, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 37 ^ j) :
    ∏ q ∈ S, β q ≤ 1019/1000 := by
  classical
  let many := fun q => ∃ k j : ℕ, 1 ≤ k ∧ 2 ≤ j ∧ q+1 = 2^k * 37^j
  let X := S.filter many
  let Y := S.filter (fun q => ¬ many q)
  have hY (q) (hq : q ∈ Y) : ∃ k : ℕ, 1 ≤ k ∧ q+1 = 2^k*37 := by
    have h := Finset.mem_filter.mp hq
    obtain ⟨k,j,hk,hj,hqj⟩ := hform q h.1
    have h1 : j = 1 := by
      by_contra hn
      exact h.2 ⟨k,j,hk,by omega,hqj⟩
    exact ⟨k,hk,by simpa [h1] using hqj⟩
  have x := zleaf_box_bound (z := 37) (k0 := 1) (j0 := 2) (by decide) (by decide)
    (by decide) (by decide) X β (fun q hq => hβ q (Finset.mem_filter.mp hq).1)
    (fun q hq => (Finset.mem_filter.mp hq).2)
  have y := zleaf_fixed_j_bound (z := 37) (k0 := 9) (j := 1) (by decide) (by decide)
    (by decide) (by decide) (Y.filter (fun q => q ≠ 73)) β
    (fun q hq => hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) (fun q hq => by
      obtain ⟨hy,hne⟩ := Finset.mem_filter.mp hq
      obtain ⟨k,hk,heq⟩ := hY q hy
      have hpp := hp q (Finset.mem_filter.mp hy).1
      refine ⟨k, ?_, by simpa using heq⟩
      by_contra hsmall
      have hu : k ≤ 8 := by omega
      have hval : q = 2^k*37 - 1 := by omega
      rw [hval] at hpp hne
      interval_cases k <;> first | omega | exact hne (by decide) | (norm_num at hpp))

  have hS' : Y.filter (fun q => q = 73) ⊆ {73} := fun q hq =>
    Finset.mem_singleton.mpr (Finset.mem_filter.mp hq).2
  have a : ∏ q ∈ Y.filter (fun q => q = 73), β q ≤ (74/73)*(1460/1458) := by
    have h := prod_subset_one_le hS' (f := β)
      (fun q hq => (hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1)
      (fun q hq => Finset.mem_singleton.mp hq ▸ h73)
    simpa using h.trans (by simpa using h73')
  have yn : 0 ≤ ∏ q ∈ Y.filter (fun q => q ≠ 73), β q :=
    Finset.prod_nonneg (fun q hq => (hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1)
  have xn : 0 ≤ ∏ q ∈ X, β q := Finset.prod_nonneg fun q hq => (hβ q (Finset.mem_filter.mp hq).1).1
  have ya := mul_le_mul a y yn (by norm_num)
  rw [Finset.prod_filter_mul_prod_filter_not] at ya
  have fin := mul_le_mul ya x xn (by norm_num)
  have heq : (∏ q ∈ Y, β q) * (∏ q ∈ X, β q) = ∏ q ∈ S, β q := by
    rw [mul_comm]; exact Finset.prod_filter_mul_prod_filter_not S many β
  rw [heq] at fin
  exact fin.trans (by norm_num)

private theorem close_12 {m : ℕ} {KK R : ℚ} (hm : 12 ≤ m)
    (hmain : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * KK * R) (hKK : 0 ≤ KK) (hR : 0 ≤ R)
    (hnum : (1 + 1 / (2 : ℚ) ^ 12) * KK * R < 2) : False := by
  have hpow : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 12 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
  have h1 : (1 + 1 / (2 : ℚ) ^ m) * KK * R ≤ (1 + 1 / (2 : ℚ) ^ 12) * KK * R :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hKK) hR
  linarith

theorem cut {m z e : ℕ} {P : Finset ℕ} (hz : z.Prime) (hz11 : 11 ≤ z) (hz211 : z < 211)
    (hex : z ∉ ({11,13,17,19} : Finset ℕ)) (hzP : z ∉ P)
    (he : 8 ≤ e) (hm : 12 ≤ m) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h13P : 13 ∉ P)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (h3u : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (h5cl : ∀ p ∈ P, ¬ 5 ∣ p + 1)
    (h13cl : ∀ p ∈ P, ¬ 13 ∣ p + 1) (h49cl : ∀ p ∈ P, ¬ 49 ∣ p + 1) : False := by
  have hz7 : 7 ≤ z := by omega
  have hK0 : 0 < z ^ e := pow_pos hz.pos e
  have hKK : (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) ≤ 1 + 1 / (11 : ℚ) ^ 8 := by
    have hz11q : (11 : ℚ) ≤ z := by exact_mod_cast hz11
    have hle1 : (11 : ℚ) ^ 8 ≤ (z : ℚ) ^ 8 := pow_le_pow_left₀ (by norm_num) hz11q _
    have hle2 : (z : ℚ) ^ 8 ≤ (z : ℚ) ^ e := pow_le_pow_right₀ (by linarith) he
    have hdiv : 1 / (z : ℚ) ^ e ≤ 1 / (11 : ℚ) ^ 8 := one_div_le_one_div_of_le (by norm_num) (hle1.trans hle2)
    have hsplit : (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) = 1 + 1 / (z : ℚ) ^ e := by
      push_cast; field_simp; ring
    linarith
  let b7 : ℚ := (8 / 7) * (224 / 222)
  let b61 : ℚ := (62 / 61) * (488 / 486)
  let b31 : ℚ := if z=31 then 1 else (32 / 31) * b61
  let b73 : ℚ := (74/73)*(1460/1458)
  let b127 : ℚ := (128 / 127) * (1778 / 1776)
  let β : ℕ → ℚ := fun x =>
    if x = 3 then 8 / 5
    else if x = 5 then 6 / 5
    else if x = 7 then b7
    else if x = 31 then b31
    else if x = 61 then b61
    else if x = 127 then b127
    else if x = 73 then b73
    else ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3; · subst e3; simp only [β]; norm_num
    by_cases e5 : p = 5; · subst e5; simp only [β]; norm_num
    by_cases e7 : p = 7; · subst e7; simp only [β]; norm_num [b7]
    by_cases e31 : p = 31
    · subst p
      have hn : z ≠ 31 := fun he => hzP (he ▸ hp)
      norm_num [β,b31,b61,hn]
    by_cases e61 : p = 61; · subst e61; simp only [β]; norm_num [b61]
    by_cases e127 : p = 127; · subst e127; simp only [β]; norm_num [b127]
    by_cases e73 : p = 73; · subst p; norm_num [β,b73]
    simp only [β, if_neg e73, if_neg e3, if_neg e5, if_neg e7, if_neg e31, if_neg e61, if_neg e127]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have h4β : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hmin hne
    have hpp := (hP p hp).1; have hwp := (hBd p hp).2; have h5p := h5cl p hp
    have hcases : c = 3 ∨ c = 5 ∨ c = 7 ∨ c = 31 ∨ c = 61 ∨ c = 127 ∨ c = 73 := by
      by_contra hcon; push Not at hcon
      obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hcon
      exact hne (by simp only [β, if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5, if_neg c6, if_neg c7])
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show β 3 = 8 / 5 by simp [β], h3u p hp hd, show β 5 = 6 / 5 by simp [β]]; norm_num
    · exact absurd hd h5p
    · rw [show β 7 = b7 by simp [β]]
      have h3p : ¬ 3 ∣ p + 1 := fun h3d => by
        have := hmin 3 Nat.prime_three (by norm_num) (by simp; omega) h3d; omega
      exact far_step (c := 7) (N := 223) (by norm_num)
        (nx7_no13_cl hpp (fun he => h13P (he ▸ hp)) hd h3p h5p (h13cl p hp) (h49cl p hp)) hwp (by norm_num [b7])
    · have hnot31 : z ≠ 31 := fun he => hzP (he ▸ hc)
      rw [show β 31 = b31 by simp [β]]
      have h3p : ¬ 3 ∣ p + 1 := fun h3d => by
        have := hmin 3 Nat.prime_three (by norm_num) (by simp; omega) h3d; omega
      rcases nx31_no35 hpp hd h3p h5p with rfl | hfar
      · rw [show β 61 = b61 by simp [β]]; norm_num [b31, b61, hnot31]
      · exact far_step (c := 31) (N := 433) (by norm_num) hfar hwp (by norm_num [b31, b61, hnot31])
    · rw [show β 61 = b61 by simp [β]]
      have h3p : ¬ 3 ∣ p + 1 := fun h3d => by
        have := hmin 3 Nat.prime_three (by norm_num) (by simp; omega) h3d; omega
      exact far_step (c := 61) (N := 487) (by norm_num) (nx61_no35 hpp hd h3p h5p) hwp (by norm_num [b61])
    · rw [show β 127 = b127 by simp [β]]
      have h3p : ¬ 3 ∣ p + 1 := fun h3d => by
        have := hmin 3 Nat.prime_three (by norm_num) (by simp; omega) h3d; omega
      exact far_step (c := 127) (N := 1777) (by norm_num) (nx127_no35 hpp hd h3p h5p) hwp (by norm_num [b127])
    · rw [show β 73 = b73 by simp [β]]
      have h3p : ¬3 ∣ p+1 := fun hd3 => by
        have := hmin 3 (by decide) (by decide) (by simp; omega) hd3; omega
      have h7p : ¬7 ∣ p+1 := fun hd7 => by
        have := hmin 7 (by decide) (by decide) (by simp; omega) hd7; omega
      exact far_step (c := 73) (N := 1459) (by decide) (nx73_no37 hpp hd h3p h7p) hwp (by norm_num [b73])
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP (prime_dvd_prime_pow hz) hK0 E β hBd h4β
  have hleafz : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = z := fun q hq c hc h2 hd =>
    Finset.mem_singleton.mp (hLleaf q hq c hc h2 hd)
  have hpos : ∀ x ∈ L, 0 < β x := fun x hx => lt_of_lt_of_le (by positivity) (hBd x (hLP hx)).1
  have hM : ∏ x ∈ L.filter (fun x => ¬ z ∣ x + 1), β x ≤ ((8 / 5) * b7 * b31 * b127) * (2048 / 2047) := by
    have h := mersenne_bound β (L.filter (fun x => ¬ z ∣ x + 1))
      (fun x hx => (hP x (hLP (Finset.mem_filter.mp hx).1)).1)
      (fun x hx => by
        obtain ⟨hxL, hnz⟩ := Finset.mem_filter.mp hx
        exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnz (hleafz x hxL c hc h2 hd ▸ hd)))
      (fun x hx => ⟨hpos x (Finset.mem_filter.mp hx).1, (hBd x (hLP (Finset.mem_filter.mp hx).1)).2⟩)
      (by by_cases h31 : z = 31 <;> norm_num [β, b7, b31, b61, b127, h31])
    rw [show β 3 = 8 / 5 by simp [β], show β 7 = b7 by simp [β],
      show β 31 = b31 by simp [β], show β 127 = b127 by simp [β]] at h
    linarith
  set S := L.filter (fun x => z ∣ x + 1)
  have hSform := zleaf_form hz hz7 hP hLP hleafz
  have hβS : ∀ q ∈ S, 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    ⟨(hpos q (Finset.mem_filter.mp hq).1).le, (hBd q (hLP (Finset.mem_filter.mp hq).1)).2⟩
  let limit : ℚ := if z=31 then 21/20 else 1019/1000
  have hprime : ∀ q ∈ S, q.Prime := fun q hq => (hP q (hLP (Finset.mem_filter.mp hq).1)).1
  have hZ : ∏ q ∈ S, β q ≤ limit := by
    by_cases h37 : z=37
    · subst z
      exact leaf37 hprime hβS (by norm_num [β,b73]) (by norm_num [β,b73]) hSform
    · exact leaf_cut hz hz11 hz211 (by simpa [Finset.mem_insert, Finset.mem_singleton, h37] using hex) S β hprime hβS hSform
  have hX : ∏ x ∈ L, β x ≤ (((8 / 5) * b7 * b31 * b127) * (2048 / 2047)) * limit := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => z ∣ x + 1) β, mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun q hq => (hβS q hq).1) (by by_cases h31 : z = 31 <;> norm_num [b7, b31, b61, b127, h31])
  have hprod_nn : 0 ≤ ∏ x ∈ L, β x := Finset.prod_nonneg fun x hx => (hpos x hx).le
  have hmain1 := hmain.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKK (by positivity)) hprod_nn)
  exact close_12 hm (hmain1.trans (mul_le_mul_of_nonneg_left hX (by positivity)))
    (by norm_num) (by by_cases h31 : z = 31 <;> norm_num [b7, b31, b61, b127, limit, h31]) (by by_cases h31 : z = 31 <;> norm_num [b7, b31, b61, b127, limit, h31])

end ThinKernelCut

/-! # A finite path certificate for the sole repeated odd prime 17 -/

namespace SeventeenCut

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (master_gen B_anti one_add_le_B
  mersenne_bound two_pow_of_no_odd_prime prime_dvd_prime_pow)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem leafBox (S : Finset ℕ) (β : ℕ → ℚ) (C : ℚ) (hC : 0 ≤ C)
    (hβ : ∀ q ∈ S, 0 ≤ β q ∧ β q ≤ ((q : ℚ)+1)/((q : ℚ)-1))
    (hform : ∀ q ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q+1=2^k*17^j)
    (hp : ∀ q ∈ S, q.Prime)
    (hsmall : ∀ T : Finset ℕ, T ⊆ ({577,67,2311,271,78607,1087} : Finset ℕ) → T ⊆ S → ∏ q ∈ T, β q ≤ C) :
    ∏ q ∈ S, β q ≤ C * ((69632/69629 : ℚ)*(83521/83518)) := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have val (q) (hq : q ∈ S) : 1 ≤ padicValNat 2 (q+1) ∧ 1 ≤ padicValNat 17 (q+1) ∧
      q+1=2^(padicValNat 2 (q+1))*17^(padicValNat 17 (q+1)) := by
    obtain ⟨k,j,hk,hj,h⟩ := hform q hq
    have n2 : ¬2∣17^j := fun d => (by norm_num : ¬2 ∣ 17) (Nat.prime_two.dvd_of_dvd_pow d)
    have n17 : ¬17∣2^k := fun d => (by norm_num : ¬17 ∣ 2) ((by norm_num : Nat.Prime 17).dvd_of_dvd_pow d)
    have v2 : padicValNat 2 (q+1) = k := by rw [h,padicValNat.mul (by positivity) (by positivity),
      padicValNat.prime_pow,padicValNat.eq_zero_of_not_dvd n2,add_zero]
    have v17 : padicValNat 17 (q+1) = j := by rw [h,padicValNat.mul (by positivity) (by positivity),
      padicValNat.eq_zero_of_not_dvd n17,padicValNat.prime_pow,zero_add]
    simpa only [v2,v17] using And.intro hk (And.intro hj h)
  let L := S.filter (fun q => padicValNat 2 (q+1) ≤ 12)
  let H := S.filter (fun q => ¬padicValNat 2 (q+1) ≤ 12)
  let T := L.filter (fun q => padicValNat 17 (q+1) ≤ 3)
  let J := L.filter (fun q => ¬padicValNat 17 (q+1) ≤ 3)
  have sl : L ⊆ S := Finset.filter_subset _ _
  have sh : H ⊆ S := Finset.filter_subset _ _
  have st : T ⊆ L := Finset.filter_subset _ _
  have sj : J ⊆ L := Finset.filter_subset _ _
  have finiteBox : ∀ k : Fin 13, ∀ j : Fin 4, 1 ≤ k.val → 1 ≤ j.val →
      (∀ d ∈ ({3,7,13,19,43,71,79,101,157,179,271} : Finset ℕ), 2 ≤ d → d < 2^k.val*17^j.val-1 → ¬ d ∣ 2^k.val*17^j.val-1) → 2^k.val*17^j.val-1 ∈ ({577,67,2311,271,78607,1087} : Finset ℕ) := by decide +kernel
  have f : T ⊆ ({577,67,2311,271,78607,1087} : Finset ℕ) := by
    intro q hq
    obtain ⟨h1,h2,hv⟩ := val q (sl (st hq))
    have h3 := (Finset.mem_filter.mp hq).2
    have h4 := (Finset.mem_filter.mp (st hq)).2
    have eq : 2^(padicValNat 2 (q+1))*17^(padicValNat 17 (q+1))-1 = q := by omega
    simpa only [eq] using finiteBox ⟨padicValNat 2 (q+1), Nat.lt_succ_of_le h4⟩ ⟨padicValNat 17 (q+1), Nat.lt_succ_of_le h3⟩ h1 h2 (fun d _ h2d hlt hd => (Nat.prime_def_lt'.mp (hp q (sl (st hq)))).2 d h2d (eq ▸ hlt) (eq ▸ hd))
  have small := hsmall T f (st.trans sl)
  have ht : ∏ q ∈ H, β q ≤ (69632/69629 : ℚ) := by
    apply (zleaf_box_bound (z:=17) (k0:=13) (j0:=1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) H β (fun q hq => hβ q (sh hq)) ?_).trans
    · norm_num
    · intro q hq
      obtain ⟨_,h2,h⟩ := val q (sh hq)
      have := (Finset.mem_filter.mp hq).2
      exact ⟨_,_,by omega,h2,h⟩
  have jt : ∏ q ∈ J, β q ≤ (83521/83518 : ℚ) := by
    apply (zleaf_box_bound (z:=17) (k0:=1) (j0:=4) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) J β (fun q hq => hβ q (sl (sj hq))) ?_).trans
    · norm_num
    · intro q hq
      obtain ⟨h1,_,h⟩ := val q (sl (sj hq))
      have := (Finset.mem_filter.mp hq).2
      exact ⟨_,_,h1,by omega,h⟩
  have jnn : 0 ≤ ∏ q ∈ J, β q := Finset.prod_nonneg (fun q hq => (hβ q (sl (sj hq))).1)
  have hnn : 0 ≤ ∏ q ∈ H, β q := Finset.prod_nonneg (fun q hq => (hβ q (sh hq)).1)
  have all := mul_le_mul (mul_le_mul small jt jnn hC) ht hnn (mul_nonneg hC (by norm_num))
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun q => padicValNat 2 (q+1) ≤ 12) β,
    ← Finset.prod_filter_mul_prod_filter_not L (fun q => padicValNat 17 (q+1) ≤ 3) β]
  exact all.trans_eq (by ring)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem exclude {m e : ℕ} {P : Finset ℕ} (he : 8 ≤ e) (hm : 17 ≤ m)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h13P : 13 ∉ P)
    (E : (2^m+1)*(1+17^e)*(∏ p ∈ P, (p+1)) = 2^(m+1)*17^e*(∏ p ∈ P,p))
    (h3u : ∀ p ∈ P, 3∣p+1 → p=5) (h5cl : ∀ p ∈ P, ¬5∣p+1)
    (h13cl : ∀ p ∈ P, ¬13∣p+1)
    (h49cl : ∀ p ∈ P, ¬49∣p+1) : False := by
  have h11cl : ∀ p ∈ P, ¬11∣p+1 := by
    intro p hp hd
    have cl := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 17)) E).1
    have h11 := cl 11 (by norm_num) (by norm_num) (by decide) p hp hd
    have := h3u 11 h11 (by decide)
    omega
  let β : ℕ → ℚ := fun x =>
    if x = 3 then (8/5 : ℚ) else
    if x = 5 then (6/5 : ℚ) else
    if x = 7 then (5743181/5000000 : ℚ) else
    if x = 31 then (10514699/10000000 : ℚ) else
    if x = 61 then (5093057/5000000 : ℚ) else
    if x = 67 then (1015413/1000000 : ℚ) else
    if x = 127 then (10079981/10000000 : ℚ) else
    if x = 223 then (5025283/5000000 : ℚ) else
    if x = 271 then (10060103/10000000 : ℚ) else
    if x = 487 then (10021821/10000000 : ℚ) else
    if x = 541 then (10023117/10000000 : ℚ) else
    if x = 577 then (2506539/2500000 : ℚ) else
    if x = 1087 then (78198/78125 : ℚ) else
    if x = 1153 then (10008809/10000000 : ℚ) else
    if x = 1783 then (10005697/10000000 : ℚ) else
    if x = 2143 then (2501201/2500000 : ℚ) else
    if x = 2311 then (1156/1155 : ℚ) else
    if x = 4621 then (2311/2310 : ℚ) else
    ((x : ℚ)+1)/((x : ℚ)-1)
  have standard : ∀ c, c ∉ ({3,5,7,31,61,67,127,223,271,487,541,577,1087,1153,1783,2143,2311,4621} : Finset ℕ) → β c = ((c : ℚ)+1)/((c : ℚ)-1) := by
    intro c h
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    obtain ⟨n3,n5,n7,n31,n61,n67,n127,n223,n271,n487,n541,n577,n1087,n1153,n1783,n2143,n2311,n4621⟩ := h
    simp only [β,if_neg n3, if_neg n5, if_neg n7, if_neg n31, if_neg n61, if_neg n67, if_neg n127, if_neg n223, if_neg n271, if_neg n487, if_neg n541, if_neg n577, if_neg n1087, if_neg n1153, if_neg n1783, if_neg n2143, if_neg n2311, if_neg n4621]
  have hBd : ∀ p ∈ P, 1+1/(p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ)+1)/((p : ℚ)-1) := by
    intro p hp
    by_cases hw : p ∈ ({3,5,7,31,61,67,127,223,271,487,541,577,1087,1153,1783,2143,2311,4621} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · rw [standard p hw]
      exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩
  have finiteStep : ∀ c ∈ ({7,31,61,67,127,223,271,487,541,577,1087,1153,1783,2143,2311,4621} : Finset ℕ), ∀ t : Fin 128, let p := c*t.val-1
      (∀ d ∈ ({2,3,5,7,11,13,17,23,41,263} : Finset ℕ), 2 ≤ d → d < p → ¬d ∣ p) → p ≠ 13 → (p = 5 ∨ ¬3 ∣ c*t.val) → ¬5 ∣ c*t.val → ¬11 ∣ c*t.val →
      ¬13 ∣ c*t.val → ¬49 ∣ c*t.val →
      (∀ d ∈ t.val.primeFactors, d=2 ∨ d=17 ∨ c ≤ d) →
      (1+1/(c : ℚ))*β p ≤ β c := by
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have farStep : ∀ c ∈ ({7,31,61,67,127,223,271,487,541,577,1087,1153,1783,2143,2311,4621} : Finset ℕ),
      (1+1/(c : ℚ))*((((128*c-1 : ℕ) : ℚ)+1)/(((128*c-1 : ℕ) : ℚ)-1)) ≤ β c := by
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have h4β : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({17} : Finset ℕ) → c' ∣ p+1 → c ≤ c') →
      β c ≠ ((c : ℚ)+1)/((c : ℚ)-1) → (1+1/(c : ℚ))*β p ≤ β c := by
    intro p hp c hc hd hmin hne
    have hw : c ∈ ({3,5,7,31,61,67,127,223,271,487,541,577,1087,1153,1783,2143,2311,4621} : Finset ℕ) := by by_contra hn; exact hne (standard c hn)
    simp only [Finset.mem_insert] at hw
    rcases hw with rfl | rfl | rest
    · rw [h3u p hp hd]; decide +kernel
    · exact absurd hd (h5cl p hp)
    have hco : c ∈ ({7,31,61,67,127,223,271,487,541,577,1087,1153,1783,2143,2311,4621} : Finset ℕ) := by simpa only [Finset.mem_insert] using rest
    obtain ⟨t,ht⟩ := hd
    by_cases h128 : 128 ≤ t
    · have h2 := (hP c hc).1.two_le
      apply far_step (N:=128*c-1) (by omega) _ (hBd p hp).2 (farStep c hco)
      have mul := Nat.mul_le_mul_left c h128
      rw [Nat.mul_comm c 128] at mul
      omega
    have eq : c*t-1 = p := by omega
    have hdiv : ∀ d ∈ t.primeFactors, d=2 ∨ d=17 ∨ c ≤ d := by
      intro d hd
      by_cases h2 : d=2
      · exact Or.inl h2
      by_cases h17 : d=17
      · exact Or.inr (Or.inl h17)
      exact Or.inr (Or.inr (hmin d (Nat.prime_of_mem_primeFactors hd) h2 (by simpa only [Finset.mem_singleton] using h17)
        (ht ▸ dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hd) c)))
    have h3 : p=5 ∨ ¬3∣p+1 := or_iff_not_imp_left.mpr (fun hne hd => hne (h3u p hp hd))
    have ar := finiteStep c hco ⟨t,by omega⟩
    dsimp only at ar
    rw [eq, ←ht] at ar
    exact ar (fun d _ => (Nat.prime_def_lt'.mp (hP p hp).1).2 d) (fun h => h13P (h ▸ hp)) h3 (h5cl p hp) (h11cl p hp) (h13cl p hp) (h49cl p hp) hdiv

  obtain ⟨L,hLP,hleafall,main⟩ := master_gen hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 17))
    (by positivity : 0 < 17^e) E β hBd h4β
  have hleaf : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=17 :=
    fun q hq c hc h2 hd => Finset.mem_singleton.mp (hleafall q hq c hc h2 hd)
  have hpos : ∀ q ∈ L, 0 < β q := fun q hq => lt_of_lt_of_le (by positivity) (hBd q (hLP hq)).1
  have M := mersenne_bound β (L.filter (fun q => ¬17 ∣ q+1))
    (fun q hq => (hP q (hLP (Finset.mem_filter.mp hq).1)).1)
    (fun q hq => by
      obtain ⟨hL,hn⟩ := Finset.mem_filter.mp hq
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hn (hleaf q hL c hc h2 hd ▸ hd)))
    (fun q hq => ⟨hpos q (Finset.mem_filter.mp hq).1, (hBd q (hLP (Finset.mem_filter.mp hq).1)).2⟩)
    (by decide +kernel)
  let S := L.filter (fun q => 17 ∣ q+1)
  have hs := zleaf_form (by norm_num : Nat.Prime 17) (by norm_num) hP hLP hleaf
  have small (T : Finset ℕ) (ht : T ⊆ ({577,67,2311,271,78607,1087} : Finset ℕ)) (hl : T ⊆ S) :
      ∏ q ∈ T, β q ≤ (∏ q ∈ ({577,67,2311,271,78607,1087} : Finset ℕ), β q) :=
    prod_subset_one_le ht (fun q hq => (hpos q (Finset.mem_filter.mp (hl hq)).1).le) (by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel)
  have Z := leafBox S β _ (by decide +kernel)
    (fun q hq => ⟨(hpos q (Finset.mem_filter.mp hq).1).le,(hBd q (hLP (Finset.mem_filter.mp hq).1)).2⟩)
    hs (fun q hq => (hP q (hLP (Finset.mem_filter.mp hq).1)).1) small
  have product : ∏ q ∈ L, β q ≤ (19998/10000 : ℚ) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => 17∣q+1) β, mul_comm]
    exact (mul_le_mul M Z (Finset.prod_nonneg fun q hq => (hpos q (Finset.mem_filter.mp hq).1).le)
      (by decide +kernel)).trans (by decide +kernel)
  have kk : (((1 + 17^e : ℕ) : ℚ)/((17^e : ℕ) : ℚ)) ≤ 1+1/(17 : ℚ)^8 := by
    have hle : (17 : ℚ)^8 ≤ (17 : ℚ)^e := pow_le_pow_right₀ (by norm_num) he
    have split : (((1 + 17^e : ℕ) : ℚ)/((17^e : ℕ) : ℚ)) = 1+1/(17 : ℚ)^e := by
      push_cast; field_simp; ring
    rw [split]; linarith [one_div_le_one_div_of_le (by norm_num : (0:ℚ)<17^8) hle]
  have h := main.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left kk (by positivity))
    (Finset.prod_nonneg fun q hq => (hpos q hq).le))
  exact close_17 hm (h.trans (mul_le_mul_of_nonneg_left product (by positivity))) (by norm_num)
    (by norm_num) (by norm_num)

end SeventeenCut

/-! The upper and lower Aurifeuillean factors give a residue obstruction for
odd divisors of the binary exponent. The elementary product and residue formulas
are adapted from Progren's parallel Aurifeuillean calculation. -/
namespace NovemberFiveIndex

private lemma two_pow_mod3 (n : ℕ) : 2 ^ n % 3 = if n % 2 = 0 then 1 else 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    split_ifs at ih ⊢ <;> omega

private lemma two_pow_mod5 (n : ℕ) :
    2 ^ n % 5 = match n % 4 with | 0 => 1 | 1 => 2 | 2 => 4 | _ => 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases h4 with h | h | h | h <;> simp [h, Nat.add_mod]

private lemma aurifeuillean_prod (k : ℕ) :
    (2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)) * (2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)) =
      2 ^ (2 * (2 * k + 1)) + 1 := by
  have hle : 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  zify [show 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) + 1 by omega]
  have hsq : ((2 : ℤ) ^ (k + 1)) ^ 2 = 2 * (2 : ℤ) ^ (2 * k + 1) := by
    rw [← pow_mul, ← pow_succ']
    congr 1
    omega
  have h2d : (2 : ℤ) ^ (2 * (2 * k + 1)) = ((2 : ℤ) ^ (2 * k + 1)) ^ 2 := by
    rw [mul_comm, pow_mul]
  linarith [hsq, h2d]

private theorem mod_of_dvd_two_mod_four {d m : ℕ} (hd : d ∣ m) (hd2 : d % 2 = 1) (hm : m % 4 = 2) :
    m % (2 * (2 * d)) = 2 * d := by
  obtain ⟨k, rfl⟩ := hd
  have hk : k % 4 = 2 := by
    have h1 := Nat.mul_mod d k 4
    have hd4 : d % 4 = 1 ∨ d % 4 = 3 := by omega
    have hk4 : k % 4 < 4 := Nat.mod_lt _ (by norm_num)
    rcases hd4 with h | h <;> interval_cases hkk : k % 4 <;> simp_all
  have hd0 : 0 < d := by omega
  have hk' : k = 4 * (k / 4) + 2 := by omega
  rw [hk', show d * (4 * (k / 4) + 2) = 2 * d + 2 * (2 * d) * (k / 4) by ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]


private theorem aurif_witness {d : ℕ} (h8 : d%8=5 ∨ d%8=7) :
    ∃ p : ℕ, p.Prime ∧ p≠5 ∧ p%3=2 ∧ p ∣ 2^(2*d)+1 := by
  let k := d/2
  have hdk : d=2*k+1 := by dsimp [k]; omega
  let L := 2^(2*k+1)+1-2^(k+1)
  let M := 2^(2*k+1)+1+2^(k+1)
  have hprod : L*M=2^(2*d)+1 := by rw [hdk]; exact aurifeuillean_prod k
  have hle : 2^(k+1) ≤ 2^(2*k+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : 2^(2*k+1)%3=2 := by rw [two_pow_mod3]; simp
  have hex : ∃ A : ℕ, A%3=2 ∧ ¬5∣A ∧ A∣L*M := by
    rcases h8 with hb | hb
    · have ht3 : 2^(k+1)%3=2 := by rw [two_pow_mod3]; split_ifs <;> omega
      have hd5 : 2^(2*k+1)%5=2 := by
        rw [two_pow_mod5,show (2*k+1)%4=1 by omega]; rfl
      have ht5 : 2^(k+1)%5=3 := by
        rw [two_pow_mod5,show (k+1)%4=3 by omega]; rfl
      exact ⟨M,by dsimp [M]; omega,by dsimp [M]; omega,dvd_mul_left M L⟩
    · have ht3 : 2^(k+1)%3=1 := by rw [two_pow_mod3]; split_ifs <;> omega
      have hd5 : 2^(2*k+1)%5=3 := by
        rw [two_pow_mod5,show (2*k+1)%4=3 by omega]; rfl
      have ht5 : 2^(k+1)%5=1 := by
        rw [two_pow_mod5,show (k+1)%4=0 by omega]; rfl
      exact ⟨L,by dsimp [L]; omega,by dsimp [L]; omega,dvd_mul_right L M⟩
  obtain ⟨A,hm,h5,hd⟩ := hex
  obtain ⟨p,hp,hpa,hp3⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 A hm
  exact ⟨p,hp,fun eq => h5 (eq ▸ hpa),hp3,hpa.trans (hprod ▸ hd)⟩

theorem divisor_residue {a d : ℕ} (ha : a%4=2) (hd : d∣a) (ho : Odd d)
    (hseed : ∀ p : ℕ, p.Prime → p≠5 → p∣2^a+1 → p%3=1) :
    d%8=1 ∨ d%8=3 := by
  by_contra h
  have hodd := Nat.odd_iff.mp ho
  have hx : d%8=5 ∨ d%8=7 := by omega
  obtain ⟨p,hp,h5,h3,hpdiv⟩ := aurif_witness hx
  have he := mod_of_dvd_two_mod_four hd hodd ha
  have hk : a=(2*d)*(2*(a/(2*(2*d)))+1) := by
    calc
      a=a%(2*(2*d))+(2*(2*d))*(a/(2*(2*d))) := (Nat.mod_add_div ..).symm
      _=_ := by rw [he]; ring
  have hu : Odd (2*(a/(2*(2*d)))+1) := ⟨a/(2*(2*d)),by ring⟩
  have hb : 2^(2*d)+1 ∣ 2^a+1 := by
    rw [hk,pow_mul 2 (2*d) (2*(a/(2*(2*d)))+1)]
    simpa only [one_pow] using hu.nat_add_dvd_pow_add_pow (2^(2*d)) 1
  have hnew := hseed p hp h5 (hpdiv.trans hb)
  omega


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- For these two repeated primes a square plus one is coprime to the repeated prime. -/
private theorem no_seed_base {z a : ℕ} (hz : z=11 ∨ z=19) (ha : a%4=2) : ¬z∣2^a+1 := by
  intro hd
  have hpow : 2^a=(2^(a/2))^2 := by rw [←pow_mul]; congr 1 <;> omega
  rw [hpow] at hd
  let x := 2^(a/2)
  have hh : ((x%z)^2+1)%z=0 := by
    simpa [x, Nat.add_mod, Nat.pow_mod] using Nat.mod_eq_zero_of_dvd hd
  have h0 : 0<z := by rcases hz with h|h <;> omega
  let u : Fin z := ⟨x%z,Nat.mod_lt _ h0⟩
  have hu : ∀ i : Fin z, ((i:ℕ)^2+1)%z≠0 := by
    rcases hz with rfl|rfl <;> decide
  exact hu u hh

theorem seed_restriction {n z d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : Nat.Prime z) (hbase : z=11 ∨ z=19)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=z)
    (ha : padicValNat 2 n%4=2) (h5n : 5∣n)
    (hd : d∣padicValNat 2 n) (ho : Odd d) : d%8=1 ∨ d%8=3 := by
  apply divisor_residue ha hd ho
  intro p hprime hne hpseed
  have hlarge : 11≤z := by rcases hbase with h|h <;> omega
  obtain ⟨hzn,hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz,hzn,hn.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn hzpf (by omega) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨_,root,uniq,_,_,_,_,_⟩ := facts hP (prime_dvd_prime_pow hz) E
  have h5P : 5 ∈ (n.primeFactors.erase 2).filter (fun r => r ∉ ({z}:Finset ℕ)) := by
    simp only [Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors, Finset.mem_singleton]
    exact ⟨⟨by decide,by decide,h5n,hn.2.ne'⟩,by omega⟩
  have ha2 : 0 < padicValNat 2 n := by omega
  have hd2 := dvd_pow_self 2 ha2.ne'
  have p2 : p≠2 := by rintro rfl; omega
  have pz : p≠z := fun h => no_seed_base hbase ha (h ▸ hpseed)
  have pm := root p hprime p2 (by simpa using pz) hpseed
  have h3s : ¬3∣2^padicValNat 2 n+1 := by
    have hp3 := two_pow_mod3 (padicValNat 2 n)
    rw [if_pos (show padicValNat 2 n%2=0 by omega)] at hp3
    omega
  have p30 : p%3≠0 := fun h => h3s ((Nat.dvd_of_mod_eq_zero h).trans hpseed)
  by_contra hbad
  exact hne (uniq 3 (by decide) (by decide) (by simp; omega) p pm 5 h5P (by omega) (by decide))


/-- Every odd prime divisor of the binary exponent is at least 131. -/
theorem index_prime_lower {n z r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : Nat.Prime z) (hbase : z=11 ∨ z=19)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=z)
    (ha : padicValNat 2 n%4=2) (h5n : 5∣n) (h13n : ¬13∣n)
    (hr : Nat.Prime r) (ho : Odd r) (hd : r∣padicValNat 2 n) : 131≤r := by
  by_contra! hlo
  have cases8 := seed_restriction hn hz hbase hs ha h5n hd ho
  have hdis : r=3 ∨ r=11 ∨ r=17 ∨ r=19 ∨ r=41 ∨ r=43 ∨ r=59 ∨ r=67 ∨ r=73 ∨ r=83 ∨ r=89 ∨ r=97 ∨ r=107 ∨ r=113 := by
    have hfin : ∀ r : Fin 131, Nat.Prime (r:ℕ) → (r:ℕ)%8=1 ∨ (r:ℕ)%8=3 → (r:ℕ)=3 ∨ (r:ℕ)=11 ∨ (r:ℕ)=17 ∨ (r:ℕ)=19 ∨ (r:ℕ)=41 ∨ (r:ℕ)=43 ∨ (r:ℕ)=59 ∨ (r:ℕ)=67 ∨ (r:ℕ)=73 ∨ (r:ℕ)=83 ∨ (r:ℕ)=89 ∨ (r:ℕ)=97 ∨ (r:ℕ)=107 ∨ (r:ℕ)=113 := by decide +kernel
    exact hfin ⟨r,hlo⟩ hr cases8
  have hlarge : 11≤z := by rcases hbase with h|h <;> omega
  obtain ⟨hzn,hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  obtain ⟨hP,E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨hz,hzn,hn.2.ne'⟩) (by omega) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at E
  set P := (n.primeFactors.erase 2).filter (fun q => q ∉ ({z}:Finset ℕ))
  obtain ⟨step,root,uniq,once,_,_,_,_⟩ := facts hP (prime_dvd_prime_pow hz) E
  have h5P : 5∈P := by
    simp only [P,Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors, Finset.mem_singleton]
    exact ⟨⟨by decide,by decide,h5n,hn.2.ne'⟩,by omega⟩
  have h5s : 5 ∣ 2^padicValNat 2 n+1 := by
    exact (by decide : 5∣2^2+1).trans
      (by simpa only [Nat.add_comm 1 _] using OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul (z:=2) (e0:=2) ha)
  have bad3 (q : ℕ) (h : q∈P) (hn5 : q≠5) (hb : 3∣q+1) :=
    hn5 (uniq 3 (by decide) (by decide) (by simp; omega) q h 5 h5P hb (by decide))
  have bad5 (q : ℕ) (h : q∈P) (hb : 5∣q+1) :=
    once 5 (by decide) (by decide) (by simp; omega) h5s q h hb
  have lift : 2^(2*r)+1 ∣ 2^padicValNat 2 n+1 := by
    simpa only [Nat.add_comm 1 _] using OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul
      (z:=2) (e0:=2*r) (mod_of_dvd_two_mod_four hd (Nat.odd_iff.mp ho) ha)
  have seed (q : ℕ) (hp : q.Prime) (h2 : q≠2) (hnz : q≠11 ∧ q≠19) (dvd : q∣2^(2*r)+1) : q∈P :=
    root q hp h2 (by simp only [Finset.mem_singleton]; rcases hbase with h|h <;> omega) (dvd.trans lift)
  rcases hdis with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hq := seed 13 (by norm_num) (by decide) (by decide) (by decide +kernel)
    exact h13n (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp hq).1).2)
  · have hq := seed 397 (by norm_num) (by decide) (by decide) (by decide +kernel)
    have ht := step 199 (by norm_num) (by decide) (by simp only [Finset.mem_singleton]; rcases hbase with h|h <;> omega) 397 hq (by decide)
    exact bad5 199 ht (by decide)
  · have hq := seed 137 (by norm_num) (by decide) (by decide) (by decide +kernel)
    exact bad3 137 hq (by decide) (by decide)
  · have hq := seed 229 (by norm_num) (by decide) (by decide) (by decide +kernel)
    exact bad5 229 hq (by decide)
  · have hq := seed 10169 (by norm_num) (by decide) (by decide) (by decide +kernel)
    exact bad3 10169 hq (by decide) (by decide)
  · have hq := seed 173 (by norm_num) (by decide) (by decide) (by decide +kernel)
    exact bad3 173 hq (by decide) (by decide)
  · have hq := seed 1181 (by norm_num) (by decide) (by decide) (by decide +kernel)
    exact bad3 1181 hq (by decide) (by decide)
  · have hq := seed 269 (by norm_num) (by decide) (by decide) (by decide +kernel)
    exact bad3 269 hq (by decide) (by decide)
  · have hq := seed 293 (by norm_num) (by decide) (by decide) (by decide +kernel)
    exact bad3 293 hq (by decide) (by decide)
  · have hq := seed 997 (by norm_num) (by decide) (by decide) (by decide +kernel)
    have ht := step 499 (by norm_num) (by decide) (by simp only [Finset.mem_singleton]; rcases hbase with h|h <;> omega) 997 hq (by decide)
    exact bad5 499 ht (by decide)
  · have hq := seed 1069 (by norm_num) (by decide) (by decide) (by decide +kernel)
    exact bad5 1069 hq (by decide)
  · have hq := seed 389 (by norm_num) (by decide) (by decide) (by decide +kernel)
    exact bad3 389 hq (by decide) (by decide)
  · have hq := seed 857 (by norm_num) (by decide) (by decide) (by decide +kernel)
    exact bad3 857 hq (by decide) (by decide)
  · have hq := seed 58309 (by norm_num) (by decide) (by decide) (by decide +kernel)
    exact bad5 58309 hq (by decide)

end NovemberFiveIndex

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1

/-- The remaining bound when the sole repeated odd prime is eleven. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    n.factorization 11 % 8 = 0 → padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n →
    (∀ r : ℕ, r.Prime → Odd r → r ∣ padicValNat 2 n → 131 ≤ r) →
    padicValNat 2 n ≤ A

/-- The remaining bound when the sole repeated odd prime is nineteen. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19) →
    n.factorization 19 % 8 = 0 → padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n →
    (∀ r : ℕ, r.Prime → Odd r → r ∣ padicValNat 2 n → 131 ≤ r) →
    padicValNat 2 n ≤ A

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1 (tpd)


/-- Classification of the repeated odd prime in the entire no-13 branch. -/
theorem possible_base {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime)
    (hz11 : 11 ≤ z) (hz211 : z < 211)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (he8 : n.factorization z % 8 = 0) (ha : padicValNat 2 n % 4 = 2)
    (h20 : padicValNat 2 n % 20 ≠ 10) (h5n : 5∣n) (h7n : 7∣n)
    (h13n : ¬13∣n) : z = 11 ∨ z = 19 := by
  by_contra ze
  obtain ⟨hzn,hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  have hn13 : z ≠ 13 := fun heq => h13n (heq ▸ hzn)
  obtain ⟨hP,E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨hz,hzn,hn.2.ne'⟩) (by omega) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at E
  set P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({z} : Finset ℕ))
  have hzP : z ∉ P := by simp [P]
  have hmem (q : ℕ) (hp : q.Prime) (h2 : q ≠ 2) (hzz : q ≠ z) : q ∈ P ↔ q ∣ n := by
    simp only [P, Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors, Finset.mem_singleton]
    exact ⟨fun h => h.1.2.2.1, fun hd => ⟨⟨h2, hp, hd, hn.2.ne'⟩, hzz⟩⟩
  have hmin := (hz.pow_dvd_iff_le_factorization hn.2.ne').mp ((hs z).mpr rfl).2.2
  have he : 8 ≤ n.factorization z := by omega
  obtain ⟨step,root,unique,seed,_,sq,_,_⟩ := facts hP (prime_dvd_prime_pow hz) E
  have h5P := (hmem 5 (by decide) (by decide) (by omega)).mpr h5n
  have h3u : ∀ p ∈ P, 3 ∣ p+1 → p=5 := fun p hp hd =>
    unique 3 (by decide) (by decide) (by simp; omega) p hp 5 h5P hd (by decide)
  have h5seed : 5∣2^padicValNat 2 n+1 := (by decide : 5∣2^2+1).trans (tpd ha)
  have h5cl := seed 5 (by decide) (by decide) (by simp; omega) h5seed
  have h13P : 13∉P := fun h => h13n ((hmem 13 (by decide) (by decide) (by omega)).mp h)
  have h13cl : ∀ p ∈ P, ¬13∣p+1 := fun p hp hd => h13P (step 13 (by decide) (by decide) (by simp; omega) p hp hd)
  have h49cl := sq 7 (by decide) (by decide) (by simp; omega)

  have hm : 17 ≤ padicValNat 2 n := by
    by_contra! hlo
    have sm : padicValNat 2 n = 2 ∨ padicValNat 2 n = 6 ∨ padicValNat 2 n = 14 := by omega
    rcases sm with h2 | h6 | h14
    · rw [h2] at E
      exact ThinKernelCut.binary_two_impossible hz (by omega) hP ((hmem 7 (by decide) (by decide) (by omega)).mpr h7n) E
    · have hd : 13∣2^padicValNat 2 n+1 := by rw [h6]; decide
      exact h13P (root 13 (by decide) (by decide) (by simp; omega) hd)
    · by_cases hz29 : z=29
      · have hd : 113∣2^padicValNat 2 n+1 := by rw [h14]; decide
        have hp := root 113 (by norm_num) (by decide) (by simp; omega) hd
        exact (by decide : (113:ℕ)≠5) (h3u 113 hp (by decide))
      · have hd : 29∣2^padicValNat 2 n+1 := by rw [h14]; decide
        have hp := root 29 (by decide) (by decide) (by simp; omega) hd
        exact (by decide : (29:ℕ)≠5) (h3u 29 hp (by decide))
  by_cases h17 : z = 17
  · subst z
    exact SeventeenCut.exclude he hm hP h13P E h3u h5cl h13cl h49cl
  have hex : z ∉ ({11,13,17,19} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  exact ThinKernelCut.cut hz hz11 hz211 hex hzP he (by omega) hP h13P E h3u h5cl h13cl h49cl

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B,?_⟩
  intro n hn z hz hz11 hz211 hs he8 ha h20 h28 h3n h5n h7n h13n
  have ze := possible_base hn hz hz11 hz211 hs he8 ha h20 h5n h7n h13n
  have hi := fun (r : ℕ) (hp : r.Prime) (ho : Odd r) (hd : r∣padicValNat 2 n) =>
    NovemberFiveIndex.index_prime_lower hn hz ze hs ha h5n h13n hp ho hd
  rcases ze with rfl | rfl
  · exact (hA n hn hs he8 ha h20 (h28 (by decide)) h3n h5n h7n h13n hi).trans (le_max_left _ _)
  · exact (hB n hn hs he8 ha h20 (h28 (by decide)) h3n h5n h7n h13n hi).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1
