import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1
import Mathlib

-- Reduction Arxiv.2107.12475.CollatzLike.R1.H2.R2 of step Arxiv.2107.12475.CollatzLike.R1.H2
-- Credit: @Cameron-Lyons

/-!
# Ternary digits of `2 ^ n`: 8-digit periodicity modulo `4374`, bounded check to `2000`, and 3-adic valuation digits modulo `27`

We reduce the `16` residue classes modulo `162` of `Arxiv.2107.12475.CollatzLike.R1.H2` along three
orthogonal directions simultaneously:

1. **Bounded range (`8 < n ≤ 2000`)**: verified unconditionally via the lowest `22` ternary digits.
2. **Eight-digit periodicity (`2 ^ 4374 ≡ 1 (mod 3 ^ 8)`)**: eliminates `304` of the `432` lifts
   modulo `4374`, leaving `96` classes with `18 ∤ n` (`H1`) and `32` classes with `18 ∣ n`.
3. **Three-adic lifting at positions `v + 1, v + 2, v + 3` for `18 ∣ n` (`v = v_3(n / 2) ≥ 2`)**:
   proving `4 ^ (3 ^ (k + 2)) ≡ 1 + 3 ^ (k + 3) · 16 (mod 3 ^ (k + 6))` shows that the three ternary
   digits starting at `v + 1` equal those of `(16 · w) mod 27` where `w = (n / 2) / 3 ^ v`. This
   settles `14` of the `18` unit classes of `w mod 27` for all valuations `v ≥ 2`, leaving only
   `w % 27 ∈ {4, 7, 16, 22}` (`H2`).
-/

namespace OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R2

def H1 : Prop :=
  ∀ n : ℕ, 2000 < n →
    n % 4374 ∈ ({2, 8, 24, 26, 80, 164, 186, 188, 218, 240, 242, 332, 386, 474, 488, 494, 560, 566, 636, 650, 728, 872, 992, 1028, 1046, 1160, 1190, 1230, 1374, 1392, 1460, 1466, 1478, 1482, 1514, 1644, 1646, 1676, 1698, 1700, 1844, 1856, 1878, 1932, 1946, 1952, 2006, 2018, 2094, 2130, 2184, 2186, 2202, 2288, 2330, 2342, 2346, 2450, 2454, 2456, 2486, 2492, 2504, 2580, 2762, 2774, 2904, 2936, 2942, 2972, 2996, 3080, 3248, 3314, 3336, 3464, 3482, 3566, 3588, 3642, 3660, 3746, 3800, 3804, 3912, 3914, 3950, 4038, 4076, 4106, 4146, 4220, 4232, 4290, 4308, 4362} : Finset ℕ) →
    2 ∈ Nat.digits 3 (2 ^ n)

def H2 : Prop :=
  ∀ n : ℕ, 2000 < n →
    n % 4374 ∈ ({0, 72, 126, 378, 648, 774, 864, 882, 1044, 1134, 1188, 1260, 1458, 1584, 1674, 1854, 1944, 2070, 2322, 2502, 2592, 2718, 2988, 3132, 3294, 3312, 3402, 3528, 3564, 3690, 3798, 4104} : Finset ℕ) →
    (n / 2 / 3 ^ padicValNat 3 (n / 2)) % 27 ∈ ({4, 7, 16, 22} : Finset ℕ) →
    2 ∈ Nat.digits 3 (2 ^ n)

lemma mem_digits {m i : ℕ} (h : m / 3 ^ i % 3 = 2) : 2 ∈ Nat.digits 3 m := by
  have hg := Nat.getD_digits m i (b := 3) (by norm_num)
  rw [h] at hg
  have hlt : i < (Nat.digits 3 m).length := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by omega)] at hg
    omega
  rw [List.getD_eq_getElem _ _ hlt] at hg
  exact hg ▸ List.getElem_mem hlt

lemma digit_mod_pow (m k i : ℕ) (hi : i < k) :
    m / 3 ^ i % 3 = (m % 3 ^ k) / 3 ^ i % 3 := by
  have hd : 3 ^ i * 3 ∣ 3 ^ k := by
    rw [← pow_succ]
    exact Nat.pow_dvd_pow 3 (by omega)
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (m % 3 ^ k),
    Nat.mod_mod_of_dvd _ hd]

lemma pow2_chunk (n B M : ℕ) :
    2 ^ n % M = ((2 ^ B % M) ^ (n / B) * (2 ^ (n % B) % M)) % M := by
  conv_lhs => rw [← Nat.div_add_mod n B, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod]
  conv_rhs => rw [Nat.mul_mod, Nat.mod_mod]

lemma pow2_mod_6561 (n : ℕ) : 2 ^ n % 6561 = 2 ^ (n % 4374) % 6561 := by
  have h1 : 2 ^ 4374 % 6561 = 1 := by
    rw [pow2_chunk 4374 81 6561]
    norm_num
  rw [pow2_chunk n 4374 6561, h1, one_pow, one_mul, Nat.mod_mod]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma small_range_table : ∀ n ∈ Finset.Icc 9 2000,
    ∃ i ∈ Finset.range 22,
      (((2 ^ 50 % 3 ^ 22) ^ (n / 50) * (2 ^ (n % 50) % 3 ^ 22)) % 3 ^ 22) / 3 ^ i % 3 = 2 := by
  decide +kernel

lemma settled_le_2000 (n : ℕ) (h8 : 8 < n) (h2000 : n ≤ 2000) : 2 ∈ Nat.digits 3 (2 ^ n) := by
  obtain ⟨i, hi, hdig⟩ := small_range_table n (Finset.mem_Icc.mpr ⟨by omega, h2000⟩)
  apply mem_digits (i := i)
  rw [digit_mod_pow (2 ^ n) 22 i (Finset.mem_range.mp hi), pow2_chunk n 50 (3 ^ 22)]
  exact hdig

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma mod_4374_table : ∀ q ∈ Finset.range 27,
    ∀ a ∈ ({0, 2, 8, 20, 24, 26, 54, 56, 62, 72, 74, 78, 80, 96, 126, 150} : Finset ℕ),
    162 * q + a ∈ ({2, 8, 24, 26, 80, 164, 186, 188, 218, 240, 242, 332, 386, 474, 488, 494, 560, 566, 636, 650, 728, 872, 992, 1028, 1046, 1160, 1190, 1230, 1374, 1392, 1460, 1466, 1478, 1482, 1514, 1644, 1646, 1676, 1698, 1700, 1844, 1856, 1878, 1932, 1946, 1952, 2006, 2018, 2094, 2130, 2184, 2186, 2202, 2288, 2330, 2342, 2346, 2450, 2454, 2456, 2486, 2492, 2504, 2580, 2762, 2774, 2904, 2936, 2942, 2972, 2996, 3080, 3248, 3314, 3336, 3464, 3482, 3566, 3588, 3642, 3660, 3746, 3800, 3804, 3912, 3914, 3950, 4038, 4076, 4106, 4146, 4220, 4232, 4290, 4308, 4362} : Finset ℕ) ∨
    162 * q + a ∈ ({0, 72, 126, 378, 648, 774, 864, 882, 1044, 1134, 1188, 1260, 1458, 1584, 1674, 1854, 1944, 2070, 2322, 2502, 2592, 2718, 2988, 3132, 3294, 3312, 3402, 3528, 3564, 3690, 3798, 4104} : Finset ℕ) ∨
    ∃ i ∈ Finset.range 8,
      (((2 ^ 81 % 6561) ^ ((162 * q + a) / 81) * (2 ^ ((162 * q + a) % 81) % 6561)) % 6561) / 3 ^ i % 3 = 2 := by
  decide +kernel

lemma div18_of_mem_surv : ∀ r ∈ ({0, 72, 126, 378, 648, 774, 864, 882, 1044, 1134, 1188, 1260, 1458, 1584, 1674, 1854, 1944, 2070, 2322, 2502, 2592, 2718, 2988, 3132, 3294, 3312, 3402, 3528, 3564, 3690, 3798, 4104} : Finset ℕ), 18 ∣ r := by
  decide

lemma one_add_pow (a : ℕ) : ∀ w : ℕ, ∃ c, (1 + a) ^ w = 1 + a * w + a ^ 2 * c
  | 0 => ⟨0, by simp⟩
  | w + 1 => by
    obtain ⟨c, hc⟩ := one_add_pow a w
    exact ⟨w + c + a * c, by rw [pow_succ, hc]; ring⟩

lemma four_pow_three_pow_two :
    ∀ k : ℕ, ∃ u : ℕ, 4 ^ 3 ^ (k + 2) = 1 + 3 ^ (k + 3) * u ∧ u % 27 = 16
  | 0 => ⟨9709, by norm_num, by norm_num⟩
  | k + 1 => by
    obtain ⟨u, hu, hu27⟩ := four_pow_three_pow_two k
    refine ⟨u + 3 ^ (k + 3) * u ^ 2 + 3 ^ (2 * k + 5) * u ^ 3, ?_, ?_⟩
    · have e : 4 ^ 3 ^ (k + 1 + 2) = (4 ^ 3 ^ (k + 2)) ^ 3 := by rw [← pow_mul, ← pow_succ]
      rw [e, hu]
      ring
    · have h1 : 3 ^ (k + 3) * u ^ 2 = 27 * (3 ^ k * u ^ 2) := by ring
      have h2 : 3 ^ (2 * k + 5) * u ^ 3 = 27 * (3 ^ (2 * k + 2) * u ^ 3) := by ring
      rw [h1, h2]
      omega

lemma w27_table : ∀ r ∈ Finset.range 27,
    r % 3 = 0 ∨ r ∈ ({4, 7, 16, 22} : Finset ℕ) ∨
      ∃ d ∈ Finset.range 3, ((16 * r) % 27) / 3 ^ d % 3 = 2 := by
  decide +kernel

lemma settled_div18_valuation (k w : ℕ) (hw3 : w % 3 ≠ 0)
    (hw27 : w % 27 ∉ ({4, 7, 16, 22} : Finset ℕ)) :
    2 ∈ Nat.digits 3 (4 ^ (3 ^ (k + 2) * w)) := by
  have hr_mem : w % 27 ∈ Finset.range 27 := Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num))
  have hr3 : (w % 27) % 3 ≠ 0 := by omega
  rcases w27_table (w % 27) hr_mem with h0 | hbad | ⟨d, hd, hdig⟩
  · exact absurd h0 hr3
  · exact absurd hbad hw27
  · obtain ⟨u, hu, hu27⟩ := four_pow_three_pow_two k
    obtain ⟨c, hc⟩ := one_add_pow (3 ^ (k + 3) * u) w
    let M : ℕ := u * w + 27 * (3 ^ k * (u ^ 2 * c))
    have hN : 4 ^ (3 ^ (k + 2) * w) = 1 + 3 ^ (k + 3) * M := by
      dsimp only [M]
      rw [pow_mul, hu, hc]
      ring
    have hlt : 1 < 3 ^ (k + 3) := Nat.one_lt_pow (by omega) (by norm_num)
    have hdiv1 : 4 ^ (3 ^ (k + 2) * w) / 3 ^ (k + 3) = M := by
      rw [hN, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add]
    have hM27 : M % 27 = (16 * (w % 27)) % 27 := by
      have hm1 : M % 27 = (u * w) % 27 := by
        dsimp only [M]
        rw [Nat.add_mul_mod_self_left]
      rw [hm1, Nat.mul_mod, hu27]
    have hsplit : 3 ^ (k + 3 + d) = 3 ^ (k + 3) * 3 ^ d := pow_add 3 (k + 3) d
    apply mem_digits (i := k + 3 + d)
    rw [hsplit, ← Nat.div_div_eq_div_mul, hdiv1,
      digit_mod_pow M 3 d (Finset.mem_range.mp hd), show (3 : ℕ) ^ 3 = 27 by norm_num, hM27]
    exact hdig

theorem main : H1 → H2 → OMA.R_Arxiv_2107_12475_CollatzLike_R1.H2 := by
  intro h1 h2 n hn8 h162
  by_cases h2000 : n ≤ 2000
  · exact settled_le_2000 n hn8 h2000
  · have hgt : 2000 < n := Nat.lt_of_not_le h2000
    let r : ℕ := n % 4374
    have hr_lt : r < 4374 := Nat.mod_lt _ (by norm_num)
    have hq_mem : r / 162 ∈ Finset.range 27 := Finset.mem_range.mpr (by omega)
    have hr162 : r % 162 = n % 162 := Nat.mod_mod_of_dvd n (by norm_num : 162 ∣ 4374)
    have hr_eq : 162 * (r / 162) + r % 162 = r := Nat.div_add_mod r 162
    have htab := mod_4374_table (r / 162) hq_mem (r % 162) (hr162.symm ▸ h162)
    rw [hr_eq] at htab
    rcases htab with hnon18 | hdiv18 | ⟨i, hi, hdig⟩
    · exact h1 n hgt hnon18
    · by_cases hwbad : (n / 2 / 3 ^ padicValNat 3 (n / 2)) % 27 ∈ ({4, 7, 16, 22} : Finset ℕ)
      · exact h2 n hgt hdiv18 hwbad
      · have hd18 : 18 ∣ n := by
          have hd : 18 ∣ r := div18_of_mem_surv r hdiv18
          have h4374 : 18 ∣ 4374 := by norm_num
          have heq := (Nat.div_add_mod n 4374).symm
          rw [heq]
          exact dvd_add (dvd_mul_of_dvd_left h4374 _) hd
        let j : ℕ := n / 2
        have hn2j : n = 2 * j := by dsimp only [j]; omega
        have hj0 : j ≠ 0 := by dsimp only [j]; omega
        have h9j : 3 ^ 2 ∣ j := by dsimp only [j]; omega
        let : Fact (Nat.Prime 3) := ⟨by norm_num⟩
        have hv2 : 2 ≤ padicValNat 3 j := (padicValNat_dvd_iff_le hj0).mp h9j
        let v : ℕ := padicValNat 3 j
        let w : ℕ := j / 3 ^ v
        have hv_dvd : 3 ^ v ∣ j := pow_padicValNat_dvd
        have hj_vw : j = 3 ^ v * w := (Nat.mul_div_cancel' hv_dvd).symm
        have hw3 : w % 3 ≠ 0 := by
          intro hw0
          have h3w : 3 ∣ w := Nat.dvd_of_mod_eq_zero hw0
          have hsucc : 3 ^ (v + 1) ∣ j := by
            rw [hj_vw, pow_succ]
            exact mul_dvd_mul_left (3 ^ v) h3w
          have hle : v + 1 ≤ v := (padicValNat_dvd_iff_le hj0).mp hsucc
          omega
        obtain ⟨k, hvk⟩ : ∃ k, v = k + 2 := ⟨v - 2, by omega⟩
        have hpow : 2 ^ n = 4 ^ (3 ^ (k + 2) * w) := by
          rw [hn2j, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num, hj_vw, hvk]
        rw [hpow]
        exact settled_div18_valuation k w hw3 hwbad
    · apply mem_digits (i := i)
      rw [digit_mod_pow (2 ^ n) 8 i (Finset.mem_range.mp hi),
        show (3 : ℕ) ^ 8 = 6561 by norm_num, pow2_mod_6561, pow2_chunk r 81 6561]
      exact hdig

end OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R2
