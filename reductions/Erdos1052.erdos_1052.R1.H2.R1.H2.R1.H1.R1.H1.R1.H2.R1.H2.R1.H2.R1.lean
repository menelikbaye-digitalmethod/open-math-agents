import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1

Splits step `H2` of `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1`
(`¬ 19423 ∣ n`, `63463` and `131071` simple, `∃ z ∈ S, z % 3 = 1`, prime exclusion `20699`)
into three strictly stronger subcases `H1`, `H2`, `H3` according to the simplicity of `524287`
and `1048573`.

Using a residue-split leaf sum bound (`sumD_s1_s2`) together with `masterU_48` and the
cardinality-dependent admissibility product `∏ (z + 1) / (z - 2 - |S|) ≤ 2101 / 2097`, we prove
unconditionally in every branch:
1. `64 ∣ padicValNat 2 n` and `64 ≤ padicValNat 2 n` (eliminating the entire `a ≡ 16 (mod 32)`
   branch via `65537 ∈ S` and the residue-2 kernel lower bound `z ≥ 68238`),
2. Cardinality upper bound `S.card ≤ 50` / `53` / `55`,
3. Lower bound on `∏ z ∈ S, (1 + 5 / z)` (`> 5629 / 5628` / `5881 / 5880` / `6123 / 6122`),
4. Lower bound on every residue-2 kernel prime (`z ≥ 112043` / `83543` / `68238`),
5. Explicit upper bound on the minimum residue-1 kernel prime (`∃ z ∈ S, z % 3 = 1 ∧ z ≤ ...`),
6. Boosted all-prime exclusion `21549` (in `H2`) and `22001` (in `H3`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

namespace Erdos1052C20

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.Erdos1052C17
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.Erdos1052C18

theorem prime_524287 : Nat.Prime 524287 := by norm_num

theorem prime_1048573 : Nat.Prime 1048573 := by norm_num

theorem odd_mult {c m : ℕ} (hm : Odd m) : 2 ^ c + 1 ∣ 2 ^ (c * m) + 1 := by
  have h := Odd.nat_add_dvd_pow_add_pow (2 ^ c) 1 hm
  rwa [one_pow, ← pow_mul] at h

-- If a = 16 mod 32 and 11 ∉ P, then 65537 = 2^16 + 1 must lie in the kernel N.
theorem fermat_65537 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hNb : ∀ z ∈ N, 2100 ≤ z) (h11 : 11 ∉ P) (hm : m % 32 = 16) :
    65537 ∈ N := by
  obtain ⟨S1, S5, -, -, -, -, -, -⟩ := facts hP hK E
  by_contra hN
  have hd : 65537 ∣ 2 ^ m + 1 := by
    have e : m = 16 * (2 * (m / 32) + 1) := by omega
    have h := odd_mult (c := 16) (m := 2 * (m / 32) + 1) ⟨m / 32, rfl⟩
    rw [← e] at h
    have e2 : (2 : ℕ) ^ 16 + 1 = 65537 := by norm_num
    rwa [e2] at h
  have hp := S5 65537 (by norm_num) (by norm_num) hN hd
  exact h11 (S1 11 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) 65537 hp
    (by norm_num))

-- Residue-split smooth leaf sum bound separating S1 (z % 3 = 1), S2 (z % 3 ≠ 1), and composites.
theorem sumD_s1_s2 {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 25000 ≤ z)
    (hY5 : ∏ z ∈ N, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000) (U : Finset ℕ)
    (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) :
    ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
      4 / 3 * (75000 / 74996) * (∑ z ∈ N.filter (fun z => z % 3 = 1), (1 / (z : ℚ))) +
      2 / 3 * (75000 / 74998) * (∑ z ∈ N.filter (fun z => ¬ z % 3 = 1), (1 / (z : ℚ))) +
      4 / 3 * (75000 / 74996) * (1 / 300000000) := by
  have hUge : ∀ u ∈ U, 25000 ≤ u := fun u hu' => by
    obtain ⟨h0, h1, hr⟩ := hU u hu'
    have hmem := hr _ (Nat.minFac_prime h1) (Nat.minFac_dvd u)
    have := (hN _ hmem).2
    have := Nat.minFac_le (Nat.pos_of_ne_zero h0)
    omega
  have hprod : ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 1)) ≤ 1 + 1 / 24999 :=
    prod_recip_25000 (fun z hz => (hN z hz).2) hY5
  set Uin := U.filter (fun u => u ∈ N)
  set Uout := U.filter (fun u => u ∉ N)
  have hdisj : Disjoint N Uout := Finset.disjoint_left.mpr fun z hzN hzU =>
    (Finset.mem_filter.mp hzU).2 hzN
  have h1NU : 1 ∉ N ∪ Uout := by
    intro h1
    rcases Finset.mem_union.mp h1 with h1N | h1U
    · have := (hN 1 h1N).2; omega
    · exact (hU 1 (Finset.mem_filter.mp h1U).1).2.1 rfl
  have hsmooth_NU : 1 + ∑ z ∈ N, (1 / (z : ℚ)) + ∑ u ∈ Uout, (1 / (u : ℚ)) ≤
      ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 1)) := by
    have hs := smooth_recip N (fun z hz => (hN z hz).1) (insert 1 (N ∪ Uout)) (fun u hu' => by
      rcases Finset.mem_insert.mp hu' with rfl | hu'
      · exact ⟨one_ne_zero, fun r hr hd => absurd (Nat.le_of_dvd one_pos hd) (by
          have := hr.two_le; omega)⟩
      · rcases Finset.mem_union.mp hu' with huN | huU
        · exact ⟨(hN u huN).1.ne_zero, fun r hr hd => by
            rwa [(Nat.prime_dvd_prime_iff_eq hr (hN u huN).1).mp hd]⟩
        · exact ⟨(hU u (Finset.mem_filter.mp huU).1).1, (hU u (Finset.mem_filter.mp huU).1).2.2⟩)
    rw [Finset.sum_insert h1NU, Finset.sum_union hdisj] at hs
    simp only [Nat.cast_one, div_one] at hs
    linarith
  have hprod_eq : ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 1)) = ∏ z ∈ N, (1 + 1 / ((z : ℚ) - 1)) := by
    refine Finset.prod_congr rfl fun z hz => ?_
    have hz' : (25000 : ℚ) ≤ z := by exact_mod_cast (hN z hz).2
    have hz1 : (z : ℚ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  set s : ℚ := ∑ z ∈ N, (1 / ((z : ℚ) - 1))
  have ha_nn : ∀ z ∈ N, (0 : ℚ) ≤ 1 / ((z : ℚ) - 1) := fun z hz => by
    have hz' : (25000 : ℚ) ≤ z := by exact_mod_cast (hN z hz).2
    exact div_nonneg zero_le_one (by linarith)
  have hs_nn : 0 ≤ s := Finset.sum_nonneg ha_nn
  have hs_le : s ≤ 1 / 24999 := by
    have hlow := one_add_sum_le_prod N (fun z => 1 / ((z : ℚ) - 1)) ha_nn
    rw [← hprod_eq] at hlow
    linarith
  have hprod_up : ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 1)) ≤ 1 / (1 - s) := by
    rw [hprod_eq]
    exact prod_one_add_le_inv_one_sub N (fun z => 1 / ((z : ℚ) - 1)) ha_nn (by linarith)
  have hdiff : s - ∑ z ∈ N, (1 / (z : ℚ)) ≤ s / 25000 := by
    have hsub : s - ∑ z ∈ N, (1 / (z : ℚ)) = ∑ z ∈ N, (1 / ((z : ℚ) - 1) - 1 / (z : ℚ)) := by
      rw [Finset.sum_sub_distrib]
    rw [hsub, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_le_sum fun z hz => ?_
    have hz' : (25000 : ℚ) ≤ z := by exact_mod_cast (hN z hz).2
    have e : 1 / ((z : ℚ) - 1) - 1 / (z : ℚ) = 1 / ((z : ℚ) - 1) * (1 / (z : ℚ)) := by
      have hz1 : (z : ℚ) - 1 ≠ 0 := by linarith
      have hz0 : (z : ℚ) ≠ 0 := by linarith
      field_simp; ring
    rw [e]
    have h1 : 1 / (z : ℚ) ≤ (25000 : ℚ)⁻¹ := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hz'
    exact mul_le_mul_of_nonneg_left h1 (ha_nn z hz)
  have hUout_sum : ∑ u ∈ Uout, (1 / (u : ℚ)) ≤ 1 / 300000000 := by
    have hinv : 1 / (1 - s) - 1 - s = s * s / (1 - s) := by
      have hs1 : (1 : ℚ) - s ≠ 0 := by linarith
      field_simp; ring
    have hss : s * s / (1 - s) ≤ (1 / 24999) * (1 / 24999) / (1 - 1 / 24999) := by
      have hnum : s * s ≤ (1 / 24999) * (1 / 24999) :=
        mul_le_mul hs_le hs_le hs_nn (by norm_num)
      have hden : 1 - (1 : ℚ) / 24999 ≤ 1 - s := by linarith
      exact div_le_div₀ (by positivity) hnum (by norm_num) hden
    have hcomb : ∑ u ∈ Uout, (1 / (u : ℚ)) ≤ s * s / (1 - s) + s / 25000 := by linarith
    linarith
  have hsplit := Finset.sum_filter_add_sum_filter_not U (fun u => u ∈ N)
    (fun u => if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2))
  have hout_part : ∑ u ∈ Uout, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
      4 / 3 * (75000 / 74996) * (1 / 300000000) := by
    have hle : ∑ u ∈ Uout, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
        ∑ u ∈ Uout, 4 / 3 * (75000 / 74996) * (1 / (u : ℚ)) := by
      refine Finset.sum_le_sum fun u hu => ?_
      have h := xw_le (c := 25000) (by norm_num) (hUge u (Finset.mem_filter.mp hu).1)
      norm_num at h ⊢
      exact h
    rw [← Finset.mul_sum] at hle
    have := mul_le_mul_of_nonneg_left hUout_sum (by norm_num : (0 : ℚ) ≤ 4 / 3 * (75000 / 74996))
    linarith
  have hsplit_in := Finset.sum_filter_add_sum_filter_not Uin (fun u => u % 3 = 1)
    (fun u => if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2))
  have hin1_part : ∑ u ∈ Uin.filter (fun u => u % 3 = 1),
        (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
      4 / 3 * (75000 / 74996) * (∑ z ∈ N.filter (fun z => z % 3 = 1), (1 / (z : ℚ))) := by
    have hle : ∑ u ∈ Uin.filter (fun u => u % 3 = 1),
          (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
        ∑ u ∈ Uin.filter (fun u => u % 3 = 1), 4 / 3 * (75000 / 74996) * (1 / (u : ℚ)) := by
      refine Finset.sum_le_sum fun u hu => ?_
      have huU : u ∈ U := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
      have h := xw_le (c := 25000) (by norm_num) (hUge u huU)
      norm_num at h ⊢
      exact h
    rw [← Finset.mul_sum] at hle
    have hsub : Uin.filter (fun u => u % 3 = 1) ⊆ N.filter (fun z => z % 3 = 1) := by
      intro u hu
      obtain ⟨huin, hmod⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp huin).2, hmod⟩
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z : ℕ => 1 / (z : ℚ)) hsub
      (fun z _ _ => by positivity)
    have := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℚ) ≤ 4 / 3 * (75000 / 74996))
    linarith
  have hin2_part : ∑ u ∈ Uin.filter (fun u => ¬ u % 3 = 1),
        (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
      2 / 3 * (75000 / 74998) * (∑ z ∈ N.filter (fun z => ¬ z % 3 = 1), (1 / (z : ℚ))) := by
    have hle : ∑ u ∈ Uin.filter (fun u => ¬ u % 3 = 1),
          (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
        ∑ u ∈ Uin.filter (fun u => ¬ u % 3 = 1), 2 / 3 * (75000 / 74998) * (1 / (u : ℚ)) := by
      refine Finset.sum_le_sum fun u hu => ?_
      obtain ⟨huin, hne1⟩ := Finset.mem_filter.mp hu
      have huU : u ∈ U := (Finset.mem_filter.mp huin).1
      rw [if_neg hne1]
      have huq : (25000 : ℚ) ≤ u := by exact_mod_cast hUge u huU
      have e : 2 / 3 * (75000 / 74998) * (1 / (u : ℚ)) = 50000 / (74998 * (u : ℚ)) := by
        field_simp; ring
      rw [e, div_le_div_iff₀ (by linarith) (by positivity)]
      nlinarith
    rw [← Finset.mul_sum] at hle
    have hsub : Uin.filter (fun u => ¬ u % 3 = 1) ⊆ N.filter (fun z => ¬ z % 3 = 1) := by
      intro u hu
      obtain ⟨huin, hmod⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp huin).2, hmod⟩
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z : ℕ => 1 / (z : ℚ)) hsub
      (fun z _ _ => by positivity)
    have := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℚ) ≤ 2 / 3 * (75000 / 74998))
    linarith
  linarith

-- Total reciprocal sum of N from prod (1 + 5/z) <= B.
theorem sum_inv_le_of_Y {N : Finset ℕ} {B : ℚ} (hY : ∏ z ∈ N, (1 + 5 / (z : ℚ)) ≤ B) :
    ∑ z ∈ N, (1 / (z : ℚ)) ≤ (B - 1) / 5 := by
  have h1 := one_add_sum_le_prod N (fun z => 5 / (z : ℚ)) (fun z _ => by positivity)
  have h2 : ∑ z ∈ N, (5 / (z : ℚ)) = 5 * ∑ z ∈ N, (1 / (z : ℚ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => by ring
  linarith

-- Cardinality-dependent reciprocal sum bound from prod (z+1)/(z-2-|N|) <= 2101/2097.
theorem sum_inv_le_of_adm {N : Finset ℕ}
    (hadm1 : ∀ z ∈ N, 128 ≤ z ∧ N.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097) :
    ((N.card : ℚ) + 3) * ∑ z ∈ N, (1 / (z : ℚ)) ≤ 4 / 2097 := by
  have hle : ∏ z ∈ N, (1 + ((N.card : ℚ) + 3) / (z : ℚ)) ≤
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) := by
    refine Finset.prod_le_prod (fun z _ => by positivity) fun z hz => ?_
    have hz1 : (128 : ℚ) ≤ z := by exact_mod_cast (hadm1 z hz).1
    have hzk : (N.card : ℚ) + 3 ≤ z := by exact_mod_cast (hadm1 z hz).2
    have hk0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
    have hden : (0 : ℚ) < (z : ℚ) - 2 - (N.card : ℚ) := by linarith
    have hzpos : (0 : ℚ) < z := by linarith
    rw [show 1 + ((N.card : ℚ) + 3) / (z : ℚ) = ((z : ℚ) + (N.card : ℚ) + 3) / (z : ℚ) by
      field_simp; ring]
    rw [div_le_div_iff₀ hzpos hden]
    nlinarith
  have h1 := one_add_sum_le_prod N (fun z => ((N.card : ℚ) + 3) / (z : ℚ))
    (fun z _ => by positivity)
  have h2 : ∑ z ∈ N, (((N.card : ℚ) + 3) / (z : ℚ)) =
      ((N.card : ℚ) + 3) * ∑ z ∈ N, (1 / (z : ℚ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => by ring
  linarith

-- Extract an explicit upper bound on the minimum residue-1 prime from |N| <= K and s1 > lb.
theorem exists_small_s1 {N : Finset ℕ} {K M : ℕ} {lb : ℚ}
    (hcard : N.card ≤ K)
    (hz2 : ∃ z ∈ N, z % 3 = 2)
    (hs1 : lb < ∑ z ∈ N.filter (fun z => z % 3 = 1), (1 / (z : ℚ)))
    (hKM : ((K - 1 : ℕ) : ℚ) / ((M + 1 : ℕ) : ℚ) ≤ lb) :
    ∃ z ∈ N, z % 3 = 1 ∧ z ≤ M := by
  by_contra hall
  push Not at hall
  set S1 := N.filter (fun z => z % 3 = 1)
  obtain ⟨z0, hz0N, hz0m⟩ := hz2
  have hz0not : z0 ∉ S1 := fun h => by
    have := (Finset.mem_filter.mp h).2; omega
  have hss : S1 ⊂ N := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.filter_subset _ _, fun heq => hz0not (heq ▸ hz0N)⟩
  have hcard1 : S1.card ≤ K - 1 := by
    have := Finset.card_lt_card hss
    omega
  have hsum : ∑ z ∈ S1, (1 / (z : ℚ)) ≤ ((S1.card : ℕ) : ℚ) / ((M + 1 : ℕ) : ℚ) := by
    have hle : ∑ z ∈ S1, (1 / (z : ℚ)) ≤ ∑ _z ∈ S1, (1 / ((M + 1 : ℕ) : ℚ)) := by
      refine Finset.sum_le_sum fun z hz => ?_
      obtain ⟨hzN, hzm⟩ := Finset.mem_filter.mp hz
      have hgt : M + 1 ≤ z := Nat.succ_le_of_lt (hall z hzN hzm)
      have hq : ((M + 1 : ℕ) : ℚ) ≤ z := by exact_mod_cast hgt
      exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.succ_pos M)) hq
    rw [Finset.sum_const, nsmul_eq_mul] at hle
    linarith [show (S1.card : ℚ) * (1 / ((M + 1 : ℕ) : ℚ)) =
      ((S1.card : ℕ) : ℚ) / ((M + 1 : ℕ) : ℚ) by ring]
  have hcardq : ((S1.card : ℕ) : ℚ) ≤ ((K - 1 : ℕ) : ℚ) := by exact_mod_cast hcard1
  have hdiv : ((S1.card : ℕ) : ℚ) / ((M + 1 : ℕ) : ℚ) ≤ ((K - 1 : ℕ) : ℚ) / ((M + 1 : ℕ) : ℚ) :=
    div_le_div_of_nonneg_right hcardq (by positivity)
  linarith

-- Unified master weight contradiction for H2, parametrized by the weight b524 at 524287 and D.
theorem node_H2_master {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hPN : ∀ p ∈ P, p ∉ N)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (125000 * 5000)) (hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z) (hN25 : ∀ z ∈ N, 25000 ≤ z)
    (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ D)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 48 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h607 : 607 ∈ P) (h3967 : 3967 ∈ P) (h7933 : 7933 ∈ P)
    (h63463 : 63463 ∈ P) (h8191 : 8191 ∉ P) (h19423 : 19423 ∉ P)
    (b524 : ℚ) (hb524_ge1 : 1 ≤ b524)
    (hb524_mem : 524287 ∈ P → 1 + 1 / (524287 : ℚ) ≤ b524 ∧ b524 ≤ (524287 + 1) / (524287 - 1))
    (hb524_step : 524287 ∈ P → ∀ p ∈ P, 524287 ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → 524287 ≤ c') →
      (1 + 1 / ((524287 : ℕ) : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ b524)
    (hfin : 281474976710657 / 281474976710656 *
      ((4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (16931658 / 16931656))))) *
        (8 / 7 * (224 / 223 * (6220362 / 6220360))) *
        (32 / 31 * (3968 / 3967 * (7934 / 7933 * (63464 / 63463 * (1770236922 / 1770236920))))) *
        1) *
      (1 * (131072 / 131071 * (4194272 / 4194270)) * b524 * (536870912 / 536870911)) *
      ((1 + 1 / (125000 * 5000)) * (1 / (1 - D))) < 2) :
    False := by
  obtain ⟨S1, -, S2, -, -, S4b, -, -⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by have := hs 127 h (by norm_num); omega
  have h3967N : 3967 ∉ N := fun h => by have := hN25 3967 h; omega
  have h7933N : 7933 ∉ N := fun h => by have := hN25 7933 h; omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T19 : ∀ p ∈ P, 19 ∣ p + 1 → p = 607 := fun p hp hd =>
    S2 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 607 h607 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 3967 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 3967 h3967 hd (by norm_num)
  have T3967 : ∀ p ∈ P, 3967 ∣ p + 1 → p = 7933 := fun p hp hd =>
    S2 3967 (by norm_num) (by norm_num) h3967N p hp 7933 h7933 hd (by norm_num)
  have T7933 : ∀ p ∈ P, 7933 ∣ p + 1 → p = 63463 := fun p hp hd =>
    S2 7933 (by norm_num) (by norm_num) h7933N p hp 63463 h63463 hd (by norm_num)
  have gap := gap9 hP hN hK hKK1 E m3 m5 m7 m19 m31 h223 h607 h3967 h7933
  have fac : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      25000 ≤ r ∨ (r ∉ N ∧ (r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨
        r = 3967 ∨ r = 7933 ∨ 13947 ≤ r)) := by
    intro p hp r hr hr2 hrd
    by_cases hrN : r ∈ N
    · exact Or.inl (hN25 r hrN)
    · right
      refine ⟨hrN, ?_⟩
      have hrP := S1 r hr hr2 hrN p hp hrd
      by_cases e3 : r = 3; · exact Or.inl e3
      by_cases e5 : r = 5; · exact Or.inr (Or.inl e5)
      by_cases e7 : r = 7; · exact Or.inr (Or.inr (Or.inl e7))
      by_cases e19 : r = 19; · exact Or.inr (Or.inr (Or.inr (Or.inl e19)))
      by_cases e31 : r = 31; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e31))))
      by_cases e223 : r = 223; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e223)))))
      by_cases e607 : r = 607; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e607))))))
      by_cases e3967 : r = 3967; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e3967)))))))
      by_cases e7933 : r = 7933; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e7933))))))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (gap r hrP e3 e5 e7 e19 e31 e223 e607 e3967 e7933)))))))))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (16931658 / 16931656)))) else
      if p = 5 then 6 / 5 * (20 / 19 * (608 / 607 * (16931658 / 16931656))) else
      if p = 19 then 20 / 19 * (608 / 607 * (16931658 / 16931656)) else
      if p = 607 then 608 / 607 * (16931658 / 16931656) else
      if p = 7 then 8 / 7 * (224 / 223 * (6220362 / 6220360)) else
      if p = 223 then 224 / 223 * (6220362 / 6220360) else
      if p = 31 then 32 / 31 * (3968 / 3967 * (7934 / 7933 * (63464 / 63463 * (1770236922 / 1770236920)))) else
      if p = 3967 then 3968 / 3967 * (7934 / 7933 * (63464 / 63463 * (1770236922 / 1770236920))) else
      if p = 7933 then 7934 / 7933 * (63464 / 63463 * (1770236922 / 1770236920)) else
      if p = 63463 then 63464 / 63463 * (1770236922 / 1770236920) else
      if p = 127 then 1 else
      if p = 8191 then 1 else
      if p = 131071 then 131072 / 131071 * (4194272 / 4194270) else
      if p = 524287 then b524 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (16931658 / 16931656)))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (608 / 607 * (16931658 / 16931656))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (608 / 607 * (16931658 / 16931656)) := by rw [hβ]; norm_num
  have b607 : β 607 = 608 / 607 * (16931658 / 16931656) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (6220362 / 6220360)) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (6220362 / 6220360) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (3968 / 3967 * (7934 / 7933 * (63464 / 63463 * (1770236922 / 1770236920)))) := by rw [hβ]; norm_num
  have b3967 : β 3967 = 3968 / 3967 * (7934 / 7933 * (63464 / 63463 * (1770236922 / 1770236920))) := by rw [hβ]; norm_num
  have b7933 : β 7933 = 7934 / 7933 * (63464 / 63463 * (1770236922 / 1770236920)) := by rw [hβ]; norm_num
  have b63463 : β 63463 = 63464 / 63463 * (1770236922 / 1770236920) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have b8191 : β 8191 = 1 := by rw [hβ]; norm_num
  have b131071 : β 131071 = 131072 / 131071 * (4194272 / 4194270) := by rw [hβ]; norm_num
  have b524' : β 524287 = b524 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 607 → c ≠ 7 → c ≠ 223 → c ≠ 31 → c ≠ 3967 →
      c ≠ 7933 → c ≠ 63463 → c ≠ 127 → c ≠ 8191 → c ≠ 131071 → c ≠ 524287 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e607 e7 e223 e31 e3967 e7933 e63463 e127 e8191 e131 e524 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e607, if_neg e7, if_neg e223, if_neg e31,
        if_neg e3967, if_neg e7933, if_neg e63463, if_neg e127, if_neg e8191, if_neg e131,
        if_neg e524]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5; · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19; · subst e19; rw [b19]; norm_num
    by_cases e607 : p = 607; · subst e607; rw [b607]; norm_num
    by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223; · subst e223; rw [b223]; norm_num
    by_cases e31 : p = 31; · subst e31; rw [b31]; norm_num
    by_cases e3967 : p = 3967; · subst e3967; rw [b3967]; norm_num
    by_cases e7933 : p = 7933; · subst e7933; rw [b7933]; norm_num
    by_cases e63463 : p = 63463; · subst e63463; rw [b63463]; norm_num
    by_cases e127 : p = 127; · subst e127; exact absurd hp h127
    by_cases e8191 : p = 8191; · subst e8191; exact absurd hp h8191
    by_cases e131 : p = 131071; · subst e131; rw [b131071]; norm_num
    by_cases e524 : p = 524287
    · subst e524
      rw [b524']
      have h := hb524_mem hp
      norm_num at h ⊢
      exact h
    rw [bd p e3 e5 e19 e607 e7 e223 e31 e3967 e7933 e63463 e127 e8191 e131 e524]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine masterU_48 hP hN hK hKr hNb D hD1 hD E hm T3 β hB ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3; · subst e3; obtain rfl : p = 5 := T3 p hp hd; rw [b3, b5]; norm_num
    by_cases e5 : c = 5; · subst e5; obtain rfl : p = 19 := T5 p hp hd; rw [b5, b19]; norm_num
    by_cases e19 : c = 19; · subst e19; obtain rfl : p = 607 := T19 p hp hd; rw [b19, b607]; norm_num
    by_cases e607 : c = 607
    · subst e607
      have hge : 16931657 ≤ p := T607_13947 (hP p hp).1 hd
        (S4b 607 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd
            by_cases e3967 : r = 3967
            · subst e3967; obtain rfl := T3967 p hp hrd; norm_num at hd
            by_cases e7933 : r = 7933
            · subst e7933; obtain rfl := T7933 p hp hrd; norm_num at hd
            · omega)
        (fun h => by
          have := gap 1213 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num); omega)
        (fun h => h19423 (h ▸ hp))
      rw [b607]
      exact step_ge (t := 16931657) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7; · subst e7; obtain rfl : p = 223 := T7 p hp hd; rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      have hge : 6220361 ≤ p := T223_13947 (hP p hp).1 hd
        (S4b 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd
            by_cases e3967 : r = 3967
            · subst e3967; obtain rfl := T3967 p hp hrd; norm_num at hd
            · omega)
        (fun h => by
          have := gap 1783 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num); omega)
      rw [b223]
      exact step_ge (t := 6220361) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31; · subst e31; obtain rfl : p = 3967 := T31 p hp hd; rw [b31, b3967]; norm_num
    by_cases e3967 : c = 3967; · subst e3967; obtain rfl : p = 7933 := T3967 p hp hd; rw [b3967, b7933]; norm_num
    by_cases e7933 : c = 7933; · subst e7933; obtain rfl : p = 63463 := T7933 p hp hd; rw [b7933, b63463]; norm_num
    by_cases e63463 : c = 63463
    · subst e63463
      have hge : 1770236921 ≤ p := T63463_13947 (hP p hp).1 hd
        (S4b 63463 (hP 63463 hc).1 (by norm_num) (hPN 63463 hc) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd; omega)
      rw [b63463]
      exact step_ge (t := 1770236921) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127; · subst e127; exact absurd hc h127
    by_cases e8191 : c = 8191; · subst e8191; exact absurd hc h8191
    by_cases e131 : c = 131071
    · subst e131
      have hge : 4194271 ≤ p := T131071_13947 (hP p hp).1 hd
        (S4b 131071 (hP 131071 hc).1 (by norm_num) (hPN 131071 hc) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd; omega)
      rw [b131071]
      exact step_ge (t := 4194271) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e524 : c = 524287
    · subst e524
      rw [b524']
      exact (mul_le_mul_of_nonneg_left (hB p hp).2 (by positivity)).trans
        (hb524_step hc p hp hd hmin)
    exact absurd (bd c e3 e5 e19 e607 e7 e223 e31 e3967 e7933 e63463 e127 e8191 e131 e524) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]
  · rw [b131071]; norm_num
  · rw [b524']; exact hb524_ge1
  · rw [b3, b7, b31, b127, b8191, b131071, b524']; exact hfin

-- Boosted prime gap when 524287 is simple: every prime of n < 21549 is in the 10-prime set.
theorem gap_524 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hKK1 : K ≤ K')
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h607 : 607 ∈ P) (h3967 : 3967 ∈ P) (h7933 : 7933 ∈ P)
    (h63463 : 63463 ∈ P) (h131071 : 131071 ∈ P) (h524287 : 524287 ∈ P) :
    ∀ q ∈ P, q < 21549 →
      q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨ q = 7933 := by
  have hA : ({3, 5, 7, 19, 31, 223, 607, 3967, 7933, 63463, 131071, 524287} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m3
    · exact m5
    · exact m7
    · exact m19
    · exact m31
    · exact h223
    · exact h607
    · exact h3967
    · exact h7933
    · exact h63463
    · exact h131071
    · exact h524287
  intro q hq hlt
  by_cases hqA : q ∈ ({3, 5, 7, 19, 31, 223, 607, 3967, 7933, 63463, 131071, 524287} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hqA
    rcases hqA with h | h | h | h | h | h | h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
    · omega
    · omega
    · omega
  · exfalso
    have h := S_abund hP (K_pos hN hK) hKK1 E (Finset.insert_subset hq hA)
    rw [Finset.prod_insert hqA, Finset.prod_insert hqA] at h
    have e1 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607, 3967, 7933, 63463, 131071, 524287} : Finset ℕ), (p + 1) =
        2297756191897786735448031315886080 := by decide
    have e2 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607, 3967, 7933, 63463, 131071, 524287} : Finset ℕ), p =
        1148931411058315376693068404302745 := by decide
    rw [e1, e2] at h
    omega

-- Boosted prime gap when 524287 and 1048573 are simple: every prime of n < 22001 is in the 10-prime set.
theorem gap_524_104 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hKK1 : K ≤ K')
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h607 : 607 ∈ P) (h3967 : 3967 ∈ P) (h7933 : 7933 ∈ P)
    (h63463 : 63463 ∈ P) (h131071 : 131071 ∈ P) (h524287 : 524287 ∈ P) (h1048573 : 1048573 ∈ P) :
    ∀ q ∈ P, q < 22001 →
      q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨ q = 7933 := by
  have hA : ({3, 5, 7, 19, 31, 223, 607, 3967, 7933, 63463, 131071, 524287, 1048573} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m3
    · exact m5
    · exact m7
    · exact m19
    · exact m31
    · exact h223
    · exact h607
    · exact h3967
    · exact h7933
    · exact h63463
    · exact h131071
    · exact h524287
    · exact h1048573
  intro q hq hlt
  by_cases hqA : q ∈ ({3, 5, 7, 19, 31, 223, 607, 3967, 7933, 63463, 131071, 524287, 1048573} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hqA
    rcases hqA with h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
    · omega
    · omega
    · omega
    · omega
  · exfalso
    have h := S_abund hP (K_pos hN hK) hKK1 E (Finset.insert_subset hq hA)
    rw [Finset.prod_insert hqA, Finset.prod_insert hqA] at h
    have e1 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607, 3967, 7933, 63463, 131071, 524287, 1048573} : Finset ℕ), (p + 1) =
        2409367401163029828335683989023930449920 := by decide
    have e2 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607, 3967, 7933, 63463, 131071, 524287, 1048573} : Finset ℕ), p =
        1204738456487650929485180815904942232885 := by decide
    rw [e1, e2] at h
    omega

-- Helper: from a contradiction when the residue-split bound <= D, derive the four kernel consequences.
theorem kernel_bounds_of_D {S : Finset ℕ}
    (hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hthin : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000)
    (hz2ex : ∃ z ∈ S, z % 3 = 2)
    (D : ℚ)
    (hDcontra :
      4 / 3 * (75000 / 74996) * (∑ z ∈ S.filter (fun z => z % 3 = 1), (1 / (z : ℚ))) +
      2 / 3 * (75000 / 74998) * (∑ z ∈ S.filter (fun z => ¬ z % 3 = 1), (1 / (z : ℚ))) +
      4 / 3 * (75000 / 74996) * (1 / 300000000) ≤ D → False)
    (Ylb : ℚ) (K Z2 M : ℕ)
    (hYlb : 4 / 3 * (75000 / 74996) * ((Ylb - 1) / 5) +
      4 / 3 * (75000 / 74996) * (1 / 300000000) ≤ D)
    (hK : 4 / 3 * (75000 / 74996) * (4 / (2097 * (((K + 1 : ℕ) : ℚ) + 3))) +
      4 / 3 * (75000 / 74996) * (1 / 300000000) ≤ D)
    (hZ2 : 4 / 3 * (75000 / 74996) * (1 / 25000) -
      (4 / 3 * (75000 / 74996) - 2 / 3 * (75000 / 74998)) * (1 / ((Z2 - 1 : ℕ) : ℚ)) +
      4 / 3 * (75000 / 74996) * (1 / 300000000) ≤ D)
    (hM : 2 / 3 * (75000 / 74998) * (1 / 25000) +
      (4 / 3 * (75000 / 74996) - 2 / 3 * (75000 / 74998)) * (((K - 1 : ℕ) : ℚ) / ((M + 1 : ℕ) : ℚ)) +
      4 / 3 * (75000 / 74996) * (1 / 300000000) ≤ D) :
    Ylb < ∏ z ∈ S, (1 + 5 / (z : ℚ)) ∧
    S.card ≤ K ∧
    (∀ z ∈ S, z % 3 = 2 → Z2 ≤ z) ∧
    (∃ z ∈ S, z % 3 = 1 ∧ z ≤ M) := by
  set s1 : ℚ := ∑ z ∈ S.filter (fun z => z % 3 = 1), (1 / (z : ℚ))
  set s2 : ℚ := ∑ z ∈ S.filter (fun z => ¬ z % 3 = 1), (1 / (z : ℚ))
  have hsum_eq : s1 + s2 = ∑ z ∈ S, (1 / (z : ℚ)) :=
    Finset.sum_filter_add_sum_filter_not S (fun z => z % 3 = 1) (fun z => 1 / (z : ℚ))
  have hs_le_25 : s1 + s2 ≤ 1 / 25000 := by
    rw [hsum_eq]
    have h := sum_inv_le_of_Y hthin
    linarith
  have hs2_nn : 0 ≤ s2 := Finset.sum_nonneg fun z _ => by positivity
  have hDgt : D < 4 / 3 * (75000 / 74996) * s1 + 2 / 3 * (75000 / 74998) * s2 +
      4 / 3 * (75000 / 74996) * (1 / 300000000) := lt_of_not_ge hDcontra
  have hDgt_tot : D < 4 / 3 * (75000 / 74996) * (s1 + s2) +
      4 / 3 * (75000 / 74996) * (1 / 300000000) := by
    have : 2 / 3 * (75000 / 74998) * s2 ≤ 4 / 3 * (75000 / 74996) * s2 :=
      mul_le_mul_of_nonneg_right (by norm_num) hs2_nn
    linarith
  have hY : Ylb < ∏ z ∈ S, (1 + 5 / (z : ℚ)) := by
    by_contra hle
    push Not at hle
    have hs := sum_inv_le_of_Y hle
    rw [← hsum_eq] at hs
    have hmul := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℚ) ≤ 4 / 3 * (75000 / 74996))
    linarith
  have hcard : S.card ≤ K := by
    by_contra hgt
    have hgeK : K + 1 ≤ S.card := by omega
    have hadm := sum_inv_le_of_adm (fun z hz => (hNS z hz).2) hadm2
    rw [← hsum_eq] at hadm
    have hKle : ((K + 1 : ℕ) : ℚ) + 3 ≤ (S.card : ℚ) + 3 := by
      have : ((K + 1 : ℕ) : ℚ) ≤ S.card := by exact_mod_cast hgeK
      linarith
    have hs_nn : 0 ≤ s1 + s2 := by
      rw [hsum_eq]; exact Finset.sum_nonneg fun z _ => by positivity
    have hmulK : (((K + 1 : ℕ) : ℚ) + 3) * (s1 + s2) ≤ 4 / 2097 :=
      (mul_le_mul_of_nonneg_right hKle hs_nn).trans hadm
    have hsK : s1 + s2 ≤ 4 / (2097 * (((K + 1 : ℕ) : ℚ) + 3)) := by
      rw [le_div_iff₀ (by positivity)]
      have h2097 : (s1 + s2) * (2097 * (((K + 1 : ℕ) : ℚ) + 3)) =
          2097 * ((((K + 1 : ℕ) : ℚ) + 3) * (s1 + s2)) := by ring
      rw [h2097]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsK (by norm_num : (0 : ℚ) ≤ 4 / 3 * (75000 / 74996))
    linarith
  have hZ2_out : ∀ z ∈ S, z % 3 = 2 → Z2 ≤ z := by
    intro z hz hzm
    by_contra hlt
    have hzle : z ≤ Z2 - 1 := by omega
    have hzpos : (0 : ℚ) < z := by exact_mod_cast (hNS z hz).1.pos
    have hzq : (z : ℚ) ≤ ((Z2 - 1 : ℕ) : ℚ) := by exact_mod_cast hzle
    have hinv : 1 / ((Z2 - 1 : ℕ) : ℚ) ≤ 1 / (z : ℚ) := one_div_le_one_div_of_le hzpos hzq
    have hmem2 : z ∈ S.filter (fun w => ¬ w % 3 = 1) := Finset.mem_filter.mpr ⟨hz, by omega⟩
    have hs2_ge : 1 / (z : ℚ) ≤ s2 :=
      Finset.single_le_sum (f := fun w : ℕ => 1 / (w : ℚ)) (fun w _ => by positivity) hmem2
    have hdiff_nn : (0 : ℚ) ≤ 4 / 3 * (75000 / 74996) - 2 / 3 * (75000 / 74998) := by norm_num
    have hmul1 : (4 / 3 * (75000 / 74996) - 2 / 3 * (75000 / 74998)) * (1 / ((Z2 - 1 : ℕ) : ℚ)) ≤
        (4 / 3 * (75000 / 74996) - 2 / 3 * (75000 / 74998)) * s2 :=
      mul_le_mul_of_nonneg_left (hinv.trans hs2_ge) hdiff_nn
    have hmul2 : 4 / 3 * (75000 / 74996) * (s1 + s2) ≤ 4 / 3 * (75000 / 74996) * (1 / 25000) :=
      mul_le_mul_of_nonneg_left hs_le_25 (by norm_num)
    linarith
  have hM_out : ∃ z ∈ S, z % 3 = 1 ∧ z ≤ M := by
    have hs1_gt : ((K - 1 : ℕ) : ℚ) / ((M + 1 : ℕ) : ℚ) < s1 := by
      by_contra hs1_le
      push Not at hs1_le
      have hdiff_nn : (0 : ℚ) ≤ 4 / 3 * (75000 / 74996) - 2 / 3 * (75000 / 74998) := by norm_num
      have hmul1 := mul_le_mul_of_nonneg_left hs1_le hdiff_nn
      have hmul2 : 2 / 3 * (75000 / 74998) * (s1 + s2) ≤ 2 / 3 * (75000 / 74998) * (1 / 25000) :=
        mul_le_mul_of_nonneg_left hs_le_25 (by norm_num)
      linarith
    exact exists_small_s1 hcard hz2ex hs1_gt le_rfl
  exact ⟨hY, hcard, hZ2_out, hM_out⟩

theorem dvd_64_of_16 {a : ℕ} (h16 : 16 ∣ a) (h64ne : a % 64 ≠ 32) (h32 : a % 32 ≠ 16) :
    64 ∣ a := by
  obtain ⟨k, hk⟩ := h16
  exact ⟨k / 4, by omega⟩

theorem le_64_of_dvd {a : ℕ} (h64 : 64 ∣ a) (h48 : 48 ≤ a) : 64 ≤ a := by
  obtain ⟨k, hk⟩ := h64
  omega

-- Master classification theorem for H2.
set_option maxHeartbeats 800000 in
theorem h2_split {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n)
    (hres : ∃ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2)
    (h16 : 16 ∣ padicValNat 2 n) (h64ne : padicValNat 2 n % 64 ≠ 32)
    (h31 : 31 ∣ n) (h223 : 223 ∣ n) (h607 : 607 ∣ n) (h3967 : 3967 ∣ n)
    (h48 : 48 ≤ padicValNat 2 n)
    (hthin : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000) (hge : ∀ z ∈ S, 25000 ≤ z)
    (hn8191 : ¬ 8191 ∣ n) (h7933 : 7933 ∣ n) (hn19423 : ¬ 19423 ∣ n)
    (h63 : 63463 ∣ n) (h63n : ¬ 63463 ^ 2 ∣ n)
    (h131 : 131071 ∣ n) (h131n : ¬ 131071 ^ 2 ∣ n)
    (hgap : ∀ q : ℕ, q.Prime → q ∣ n → q < 20699 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨ q = 7933) :
    64 ∣ padicValNat 2 n ∧ 64 ≤ padicValNat 2 n ∧
    (((524287 ∣ n → 524287 ^ 2 ∣ n) ∧
        S.card ≤ 50 ∧
        5629 / 5628 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) ∧
        (∀ z ∈ S, z % 3 = 2 → 112043 ≤ z) ∧
        (∃ z ∈ S, z % 3 = 1 ∧ z ≤ 1576841)) ∨
      (524287 ∣ n ∧ ¬ 524287 ^ 2 ∣ n ∧ (1048573 ∣ n → 1048573 ^ 2 ∣ n) ∧
        S.card ≤ 53 ∧
        5881 / 5880 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) ∧
        (∀ z ∈ S, z % 3 = 2 → 83543 ≤ z) ∧
        (∃ z ∈ S, z % 3 = 1 ∧ z ≤ 1855153) ∧
        (∀ q : ℕ, q.Prime → q ∣ n → q < 21549 →
          q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
            q = 7933)) ∨
      (524287 ∣ n ∧ ¬ 524287 ^ 2 ∣ n ∧ 1048573 ∣ n ∧ ¬ 1048573 ^ 2 ∣ n ∧
        S.card ≤ 55 ∧
        6123 / 6122 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) ∧
        (∀ z ∈ S, z % 3 = 2 → 68238 ≤ z) ∧
        (∃ z ∈ S, z % 3 = 1 ∧ z ≤ 2130577) ∧
        (∀ q : ℕ, q.Prime → q ∣ n → q < 22001 →
          q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
            q = 7933))) := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by norm_num) h48)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hNb := adm_ge_2100 hNS hadm2
  obtain ⟨K, K', P, hP, hK, hKK1, hKr0, E, hmem⟩ := setup7 h hS h2
  have hPN : ∀ p ∈ P, p ∉ S := fun p hp => ((hmem p).mp hp).2.2.2
  have hKr : (K' : ℚ) / K ≤ 1 + 1 / (125000 * 5000) := hKr0.trans (kk_bound_25000 hge hthin)
  obtain ⟨S1, -, S2, -, -, S4b, -, -⟩ := facts hP hK E
  have mem : ∀ q, q.Prime → q ∣ n → q < 25000 → q ≠ 2 → q ∈ P := fun q hq hqn hlt hq2 =>
    (hmem q).mpr ⟨hq, hq2, hqn, fun hx => absurd (hge q hx) (not_le.mpr hlt)⟩
  have m3 := mem 3 (by norm_num) h3 (by norm_num) (by norm_num)
  have m5 := mem 5 (by norm_num) h5 (by norm_num) (by norm_num)
  have m7 := mem 7 (by norm_num) h7 (by norm_num) (by norm_num)
  have m19 := mem 19 (by norm_num) h19 (by norm_num) (by norm_num)
  have m31 := mem 31 (by norm_num) h31 (by norm_num) (by norm_num)
  have m223 := mem 223 (by norm_num) h223 (by norm_num) (by norm_num)
  have m607 := mem 607 (by norm_num) h607 (by norm_num) (by norm_num)
  have m3967 := mem 3967 (by norm_num) h3967 (by norm_num) (by norm_num)
  have m7933 := mem 7933 (by norm_num) h7933 (by norm_num) (by norm_num)
  have m63463 : 63463 ∈ P := (hmem 63463).mpr ⟨by norm_num, by norm_num, h63, fun hx =>
    h63n ((hS 63463).mp hx).2.2⟩
  have m131071 : 131071 ∈ P := (hmem 131071).mpr ⟨prime_131071, by norm_num, h131, fun hx =>
    h131n ((hS 131071).mp hx).2.2⟩
  have n8191 : 8191 ∉ P := fun hx => hn8191 ((hmem 8191).mp hx).2.2.1
  have n19423 : 19423 ∉ P := fun hx => hn19423 ((hmem 19423).mp hx).2.2.1
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    S2 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 5 m5 hd (by norm_num)
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hd =>
    S2 5 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 19 m19 hd (by norm_num)
  have hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 := fun q hq hlt => by
    obtain ⟨hqp, hq2, hqn, _⟩ := (hmem q).mp hq
    rcases hgap q hqp hqn (lt_trans hlt (by norm_num)) with e | e | e | e | e | e | e | e | e | e
    · exact absurd e hq2
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr e)))
    · exact absurd (e ▸ hlt) (by norm_num)
    · exact absurd (e ▸ hlt) (by norm_num)
    · exact absurd (e ▸ hlt) (by norm_num)
    · exact absurd (e ▸ hlt) (by norm_num)
  have h11P : 11 ∉ P := fun hx => by
    rcases hs 11 hx (by norm_num) with e | e | e | e | e <;> norm_num at e
  have hz2ex : ∃ z ∈ S, z % 3 = 2 := by
    obtain ⟨z, hzS, _, hz3⟩ := hres
    exact ⟨z, hzS, hz3⟩
  have hD_any : ∀ D : ℚ,
      4 / 3 * (75000 / 74996) * (∑ z ∈ S.filter (fun z => z % 3 = 1), (1 / (z : ℚ))) +
      2 / 3 * (75000 / 74998) * (∑ z ∈ S.filter (fun z => ¬ z % 3 = 1), (1 / (z : ℚ))) +
      4 / 3 * (75000 / 74996) * (1 / 300000000) ≤ D →
      ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S) →
        ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ D :=
    fun D hle U hU => (sumD_s1_s2 (fun w hw => ⟨(hNS w hw).1, hge w hw⟩) hthin U hU).trans hle
  -- First establish the universal residue-2 lower bound 68238 <= z to force 64 | a.
  have hcontra3 :
      4 / 3 * (75000 / 74996) * (∑ z ∈ S.filter (fun z => z % 3 = 1), (1 / (z : ℚ))) +
      2 / 3 * (75000 / 74998) * (∑ z ∈ S.filter (fun z => ¬ z % 3 = 1), (1 / (z : ℚ))) +
      4 / 3 * (75000 / 74996) * (1 / 300000000) ≤ 4357 / 100000000 → False := fun hle =>
    node_H2_master hP hPN hNS hK hKr hKK1 hNb hge (4357 / 100000000) (by norm_num)
      (hD_any _ hle) E h48 T3 T5 hs m3 m5 m7 m19 m31 m223 m607 m3967 m7933 m63463 n8191 n19423
      (524288 / 524287 * (1048574 / 1048572)) (by norm_num) (fun _ => by norm_num)
      (fun h524 p hp hd _ => by
        have hgep : 1048573 ≤ p := by
          have hle := two_mul_le (hP 524287 h524).1 (by norm_num) (hP p hp).1 (hP p hp).2 hd
          linarith
        exact step_ge (c := 524287) (t := 1048573) (by norm_num) hgep le_rfl (by norm_num))
      (by norm_num)
  obtain ⟨hY3, hcard3, hZ2_3, hM3⟩ := kernel_bounds_of_D hNS hadm2 hthin hz2ex
    (4357 / 100000000) hcontra3 (6123 / 6122) 55 68238 2130577
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h64d : 64 ∣ padicValNat 2 n :=
    dvd_64_of_16 h16 h64ne (fun h32 =>
      absurd (hZ2_3 65537 (fermat_65537 hP hK E hNb h11P h32) (by norm_num)) (by norm_num))
  have h64ge : 64 ≤ padicValNat 2 n := le_64_of_dvd h64d h48
  refine ⟨h64d, h64ge, ?_⟩
  by_cases m524 : 524287 ∈ P
  · have h524d : 524287 ∣ n := ((hmem 524287).mp m524).2.2.1
    have h524n : ¬ 524287 ^ 2 ∣ n := fun hsq =>
      ((hmem 524287).mp m524).2.2.2 ((hS 524287).mpr ⟨prime_524287, by norm_num, hsq⟩)
    by_cases m104 : 1048573 ∈ P
    · right; right
      have h104d : 1048573 ∣ n := ((hmem 1048573).mp m104).2.2.1
      have h104n : ¬ 1048573 ^ 2 ∣ n := fun hsq =>
        ((hmem 1048573).mp m104).2.2.2 ((hS 1048573).mpr ⟨prime_1048573, by norm_num, hsq⟩)
      refine ⟨h524d, h524n, h104d, h104n, hcard3, hY3, hZ2_3, hM3,
        fun q hqp hqn hlt => ?_⟩
      by_cases hq2 : q = 2
      · exact Or.inl hq2
      · have hqP : q ∈ P := mem q hqp hqn (lt_trans hlt (by norm_num)) hq2
        exact Or.inr (gap_524_104 hP hNS hK hKK1 E m3 m5 m7 m19 m31 m223 m607 m3967 m7933
          m63463 m131071 m524 m104 q hqP hlt)
    · right; left
      have h104imp : 1048573 ∣ n → 1048573 ^ 2 ∣ n := fun hd => by
        by_contra hnsq
        exact m104 ((hmem 1048573).mpr ⟨prime_1048573, by norm_num, hd, fun hx =>
          hnsq ((hS 1048573).mp hx).2.2⟩)
      have gap := gap9 hP hNS hK hKK1 E m3 m5 m7 m19 m31 m223 m607 m3967 m7933
      have hcontra2 :
          4 / 3 * (75000 / 74996) * (∑ z ∈ S.filter (fun z => z % 3 = 1), (1 / (z : ℚ))) +
          2 / 3 * (75000 / 74998) * (∑ z ∈ S.filter (fun z => ¬ z % 3 = 1), (1 / (z : ℚ))) +
          4 / 3 * (75000 / 74996) * (1 / 300000000) ≤ 567 / 12500000 → False := fun hle =>
        node_H2_master hP hPN hNS hK hKr hKK1 hNb hge (567 / 12500000) (by norm_num)
          (hD_any _ hle) E h48 T3 T5 hs m3 m5 m7 m19 m31 m223 m607 m3967 m7933 m63463 n8191 n19423
          (524288 / 524287 * (16777184 / 16777182)) (by norm_num) (fun _ => by norm_num)
          (fun h524 p hp hd hmin => by
            have hgep : 16777183 ≤ p := T524287_no104 (hP p hp).1 hd
              (S4b 524287 (hP 524287 h524).1 (by norm_num) (hPN 524287 h524) p hp)
              (fun r hr hr2 hrd => by
                by_cases hrS : r ∈ S
                · exact Or.inr (le_trans (by norm_num) (hge r hrS))
                · have hrP := S1 r hr hr2 hrS p hp hrd
                  have hle524 := hmin r hr hr2 hrS hrd
                  by_cases e3 : r = 3; · subst e3; exact absurd hle524 (by norm_num)
                  by_cases e5 : r = 5; · subst e5; exact absurd hle524 (by norm_num)
                  by_cases e7 : r = 7; · subst e7; exact absurd hle524 (by norm_num)
                  by_cases e19 : r = 19; · subst e19; exact absurd hle524 (by norm_num)
                  by_cases e31 : r = 31; · subst e31; exact absurd hle524 (by norm_num)
                  by_cases e223 : r = 223; · subst e223; exact absurd hle524 (by norm_num)
                  by_cases e607 : r = 607; · subst e607; exact absurd hle524 (by norm_num)
                  by_cases e3967 : r = 3967; · subst e3967; exact absurd hle524 (by norm_num)
                  by_cases e7933 : r = 7933; · subst e7933; exact absurd hle524 (by norm_num)
                  exact Or.inr (gap r hrP e3 e5 e7 e19 e31 e223 e607 e3967 e7933))
              (fun h => m104 (h ▸ hp))
            exact step_ge (c := 524287) (t := 16777183) (by norm_num) hgep le_rfl (by norm_num))
          (by norm_num)
      obtain ⟨hY2, hcard2, hZ2_2, hM2⟩ := kernel_bounds_of_D hNS hadm2 hthin hz2ex
        (567 / 12500000) hcontra2 (5881 / 5880) 53 83543 1855153
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      refine ⟨h524d, h524n, h104imp, hcard2, hY2, hZ2_2, hM2,
        fun q hqp hqn hlt => ?_⟩
      by_cases hq2 : q = 2
      · exact Or.inl hq2
      · have hqP : q ∈ P := mem q hqp hqn (lt_trans hlt (by norm_num)) hq2
        exact Or.inr (gap_524 hP hNS hK hKK1 E m3 m5 m7 m19 m31 m223 m607 m3967 m7933
          m63463 m131071 m524 q hqP hlt)
  · left
    have h524imp : 524287 ∣ n → 524287 ^ 2 ∣ n := fun hd => by
      by_contra hnsq
      exact m524 ((hmem 524287).mpr ⟨prime_524287, by norm_num, hd, fun hx =>
        hnsq ((hS 524287).mp hx).2.2⟩)
    have hcontra1 :
        4 / 3 * (75000 / 74996) * (∑ z ∈ S.filter (fun z => z % 3 = 1), (1 / (z : ℚ))) +
        2 / 3 * (75000 / 74998) * (∑ z ∈ S.filter (fun z => ¬ z % 3 = 1), (1 / (z : ℚ))) +
        4 / 3 * (75000 / 74996) * (1 / 300000000) ≤ 4739 / 100000000 → False := fun hle =>
      node_H2_master hP hPN hNS hK hKr hKK1 hNb hge (4739 / 100000000) (by norm_num)
        (hD_any _ hle) E h48 T3 T5 hs m3 m5 m7 m19 m31 m223 m607 m3967 m7933 m63463 n8191 n19423
        1 le_rfl (fun h => absurd h m524) (fun h => absurd h m524) (by norm_num)
    obtain ⟨hY1, hcard1, hZ2_1, hM1⟩ := kernel_bounds_of_D hNS hadm2 hthin hz2ex
      (4739 / 100000000) hcontra1 (5629 / 5628) 50 112043 1576841
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨h524imp, hcard1, hY1, hZ2_1, hM1⟩

end Erdos1052C20

-- Case H1: 524287 not simple; 64 | a, a >= 64, |S| <= 50, Y > 5629/5628,
-- every residue-2 kernel prime >= 112043, and some residue-1 kernel prime <= 1576841.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    64 ∣ padicValNat 2 n → 64 ≤ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    5629 / 5628 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 →
    (∀ z ∈ S, 25000 ≤ z) → S.card ≤ 50 →
    (∀ z ∈ S, z % 3 = 2 → 112043 ≤ z) → (∃ z ∈ S, z % 3 = 1 ∧ z ≤ 1576841) →
    ¬ 8191 ∣ n → 7933 ∣ n → ¬ 19423 ∣ n →
    63463 ∣ n → ¬ 63463 ^ 2 ∣ n → 131071 ∣ n → ¬ 131071 ^ 2 ∣ n →
    (524287 ∣ n → 524287 ^ 2 ∣ n) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 20699 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨ q = 7933) →
    padicValNat 2 n ≤ A

-- Case H2: 524287 simple, 1048573 not simple; 64 | a, a >= 64, |S| <= 53, Y > 5881/5880,
-- every residue-2 kernel prime >= 83543, some residue-1 kernel prime <= 1855153, gap 21549.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    64 ∣ padicValNat 2 n → 64 ≤ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    5881 / 5880 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 →
    (∀ z ∈ S, 25000 ≤ z) → S.card ≤ 53 →
    (∀ z ∈ S, z % 3 = 2 → 83543 ≤ z) → (∃ z ∈ S, z % 3 = 1 ∧ z ≤ 1855153) →
    ¬ 8191 ∣ n → 7933 ∣ n → ¬ 19423 ∣ n →
    63463 ∣ n → ¬ 63463 ^ 2 ∣ n → 131071 ∣ n → ¬ 131071 ^ 2 ∣ n →
    524287 ∣ n → ¬ 524287 ^ 2 ∣ n → (1048573 ∣ n → 1048573 ^ 2 ∣ n) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 21549 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨ q = 7933) →
    padicValNat 2 n ≤ A

-- Case H3: 524287 and 1048573 both simple; 64 | a, a >= 64, |S| <= 55, Y > 6123/6122,
-- every residue-2 kernel prime >= 68238, some residue-1 kernel prime <= 2130577, gap 22001.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    64 ∣ padicValNat 2 n → 64 ≤ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    6123 / 6122 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 →
    (∀ z ∈ S, 25000 ≤ z) → S.card ≤ 55 →
    (∀ z ∈ S, z % 3 = 2 → 68238 ≤ z) → (∃ z ∈ S, z % 3 = 1 ∧ z ≤ 2130577) →
    ¬ 8191 ∣ n → 7933 ∣ n → ¬ 19423 ∣ n →
    63463 ∣ n → ¬ 63463 ^ 2 ∣ n → 131071 ∣ n → ¬ 131071 ^ 2 ∣ n →
    524287 ∣ n → ¬ 524287 ^ 2 ∣ n → 1048573 ∣ n → ¬ 1048573 ^ 2 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 22001 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨ q = 7933) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩
  refine ⟨max A1 (max A2 A3), fun n h hsq S hS hadm1 hadm2 _ h3 h5 h7 h19 hres h16 h64ne
    h31 h223 h607 h3967 h48 hthin hge hn8191 h7933 hn19423 h63 h63n h131 h131n _ hgap => ?_⟩
  have hresS : ∃ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2 :=
    (hres S Finset.Subset.rfl (fun z hz => ⟨((hS z).mp hz).1, hadm1 z hz⟩) hadm2).1
  obtain ⟨h64d, h64ge, hcases⟩ := Erdos1052C20.h2_split h hS hadm1 hadm2 h3 h5 h7 h19 hresS
    h16 h64ne h31 h223 h607 h3967 h48 hthin hge hn8191 h7933 hn19423 h63 h63n h131 h131n hgap
  rcases hcases with ⟨h524i, hc1, hY1, hZ1, hM1⟩ |
    ⟨h524d, h524n, h104i, hc2, hY2, hZ2, hM2, hgap2⟩ |
    ⟨h524d, h524n, h104d, h104n, hc3, hY3, hZ3, hM3, hgap3⟩
  · exact (hA1 n h hsq S hS hadm1 hadm2 h64d h64ge h3 h5 h7 h19 h31 h223 h607 h3967 hres
      hY1 hthin hge hc1 hZ1 hM1 hn8191 h7933 hn19423 h63 h63n h131 h131n h524i hgap).trans
      (le_max_left _ _)
  · exact (hA2 n h hsq S hS hadm1 hadm2 h64d h64ge h3 h5 h7 h19 h31 h223 h607 h3967 hres
      hY2 hthin hge hc2 hZ2 hM2 hn8191 h7933 hn19423 h63 h63n h131 h131n h524d h524n h104i
      hgap2).trans (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact (hA3 n h hsq S hS hadm1 hadm2 h64d h64ge h3 h5 h7 h19 h31 h223 h607 h3967 hres
      hY3 hthin hge hc3 hZ3 hM3 hn8191 h7933 hn19423 h63 h63n h131 h131n h524d h524n h104d h104n
      hgap3).trans (le_trans (le_max_right _ _) (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
