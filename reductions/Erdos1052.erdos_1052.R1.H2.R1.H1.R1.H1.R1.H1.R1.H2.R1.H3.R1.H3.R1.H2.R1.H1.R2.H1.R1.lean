import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R2.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R2.H1
-- Credit: @muhuuh

/-!
Splits the case `5, 7, 11, 13 ∈ Q` (two distinct Fermat roots `r, s ∈ Q`, `m = 2^t ≥ 2^512`,
`23, 137, 547 ∉ Q`) by the primes `19, 31, 17, 127`.

`main` does the work: it shows that `19, 31, 17, 127` cannot all be missing from `Q`.
It reuses the `t = 27/26` weighted parent-tree bound `master_gen_t` of the parent reduction on
`Q \ {r, s}`. With `19 ∉ Q` the parent of `5` is `29`, `59` or at least `79`, so `5` gets the
weight `(6/5/t) (30/28/t)`; `7` gets `(8/7) (14/13) (104/102)`, `11` gets
`(12/11/t) (44/43) (602/600)`, `47` gets a weight below one, and the Mersenne leaves other than `7`
are at least `8191` because `31, 127 ∉ Q`, which costs only `2048/2047`. The resulting bound is
about `1.978 < 2`, a contradiction.

H1: `19 ∈ Q`.  H2: `19 ∉ Q`, `31 ∈ Q`.  H3: `19, 31 ∉ Q`, `17 ∈ Q`.
H4: `19, 31, 17 ∉ Q`, `127 ∈ Q`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R2_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts mersenne_bound two_pow_of_no_odd_prime
  prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R2
  (master_gen_t strip_subset hK_strip3 v3_eq one_le_v3_of_dvd far_step_t prod_le_active
  leaf3_lt_53 leaf3_tail_le_one close_64 nx5_no19_e5 nx7_e5 nx11_e5 nx13_e5 nx43_rs nx47_rs)

def H1 : Prop :=
  ∃ B : ℕ, ∀ t : ℕ, ∀ Q : Finset ℕ, 512 ≤ t →
    (∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3) → 23 ∉ Q → 137 ∉ Q → 547 ∉ Q →
    (2 ^ (2 ^ t) + 1) * 256 * (∏ q ∈ Q, (q + 1)) = 2 ^ (2 ^ t + 1) * 243 * (∏ q ∈ Q, q) →
    (∃ r ∈ Q, ∃ s ∈ Q, r ≠ s ∧ r ∣ 2 ^ (2 ^ t) + 1 ∧ s ∣ 2 ^ (2 ^ t) + 1 ∧
      2 ^ (t + 2) ∣ r - 1 ∧ 2 ^ (t + 2) ∣ s - 1 ∧ r % 3 = 2) →
    (∀ p ∈ ({5, 7, 11, 13} : Finset ℕ), p ∈ Q) →
    19 ∈ Q →
    t ≤ B

def H2 : Prop :=
  ∃ B : ℕ, ∀ t : ℕ, ∀ Q : Finset ℕ, 512 ≤ t →
    (∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3) → 23 ∉ Q → 137 ∉ Q → 547 ∉ Q →
    (2 ^ (2 ^ t) + 1) * 256 * (∏ q ∈ Q, (q + 1)) = 2 ^ (2 ^ t + 1) * 243 * (∏ q ∈ Q, q) →
    (∃ r ∈ Q, ∃ s ∈ Q, r ≠ s ∧ r ∣ 2 ^ (2 ^ t) + 1 ∧ s ∣ 2 ^ (2 ^ t) + 1 ∧
      2 ^ (t + 2) ∣ r - 1 ∧ 2 ^ (t + 2) ∣ s - 1 ∧ r % 3 = 2) →
    (∀ p ∈ ({5, 7, 11, 13} : Finset ℕ), p ∈ Q) →
    19 ∉ Q → 31 ∈ Q →
    t ≤ B

def H3 : Prop :=
  ∃ B : ℕ, ∀ t : ℕ, ∀ Q : Finset ℕ, 512 ≤ t →
    (∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3) → 23 ∉ Q → 137 ∉ Q → 547 ∉ Q →
    (2 ^ (2 ^ t) + 1) * 256 * (∏ q ∈ Q, (q + 1)) = 2 ^ (2 ^ t + 1) * 243 * (∏ q ∈ Q, q) →
    (∃ r ∈ Q, ∃ s ∈ Q, r ≠ s ∧ r ∣ 2 ^ (2 ^ t) + 1 ∧ s ∣ 2 ^ (2 ^ t) + 1 ∧
      2 ^ (t + 2) ∣ r - 1 ∧ 2 ^ (t + 2) ∣ s - 1 ∧ r % 3 = 2) →
    (∀ p ∈ ({5, 7, 11, 13} : Finset ℕ), p ∈ Q) →
    19 ∉ Q → 31 ∉ Q → 17 ∈ Q →
    t ≤ B

def H4 : Prop :=
  ∃ B : ℕ, ∀ t : ℕ, ∀ Q : Finset ℕ, 512 ≤ t →
    (∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3) → 23 ∉ Q → 137 ∉ Q → 547 ∉ Q →
    (2 ^ (2 ^ t) + 1) * 256 * (∏ q ∈ Q, (q + 1)) = 2 ^ (2 ^ t + 1) * 243 * (∏ q ∈ Q, q) →
    (∃ r ∈ Q, ∃ s ∈ Q, r ≠ s ∧ r ∣ 2 ^ (2 ^ t) + 1 ∧ s ∣ 2 ^ (2 ^ t) + 1 ∧
      2 ^ (t + 2) ∣ r - 1 ∧ 2 ^ (t + 2) ∣ s - 1 ∧ r % 3 = 2) →
    (∀ p ∈ ({5, 7, 11, 13} : Finset ℕ), p ∈ Q) →
    19 ∉ Q → 31 ∉ Q → 17 ∉ Q → 127 ∈ Q →
    t ≤ B

/-- The `t = 27/26` tree bound on `Q \ F` is below `2` once `19, 31, 17, 127 ∉ Q`. -/
theorem kill {m : ℕ} {Q F : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3) (h23Q : 23 ∉ Q)
    (E : (2 ^ m + 1) * 256 * ∏ q ∈ Q, (q + 1) = 2 ^ (m + 1) * 243 * ∏ q ∈ Q, q)
    (hm64 : 2 ^ 64 ≤ m)
    (hFQ : F ⊆ Q) (h5F : 5 ∉ F)
    (hFcl : ∀ q ∈ Q \ F, ∀ c ∈ F, ¬ c ∣ q + 1)
    (hrem : ∑ p ∈ Q \ F, padicValNat 3 (p + 1) ≤ 4)
    (hKK : (((256 * ∏ p ∈ F, (p + 1) : ℕ) : ℚ) / ((243 * ∏ p ∈ F, p : ℕ) : ℚ)) ≤
      (256 / 243 : ℚ) * ((2 ^ 64 + 2 : ℚ) / (2 ^ 64 + 1)) ^ 2)
    (h19Q : 19 ∉ Q) (h31Q : 31 ∉ Q) (h17Q : 17 ∉ Q) (h127Q : 127 ∉ Q) : False := by
  have E_pow : (2 ^ m + 1) * 256 * ∏ q ∈ Q, (q + 1) = 2 ^ (m + 1) * 3 ^ 5 * ∏ q ∈ Q, q := by
    simpa [show (3 ^ 5 : ℕ) = 243 by norm_num] using E
  have hE' := strip_subset hFQ E_pow
  have hQ' : ∀ p ∈ Q \ F, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨(hQ p (Finset.mem_sdiff.mp hp).1).1, (hQ p (Finset.mem_sdiff.mp hp).1).2.1⟩
  have h3Q : 3 ∉ Q := fun h3 => (hQ 3 h3).2.2 rfl
  have hFp : ∀ p ∈ F, p.Prime := fun p hp => (hQ p (hFQ hp)).1
  have hK0 : 0 < 3 ^ 5 * ∏ p ∈ F, p :=
    mul_pos (by positivity) (Finset.prod_pos fun p hp => (hFp p hp).pos)
  let t : ℚ := 27 / 26
  have hv5 : padicValNat 3 6 = 1 := v3_eq (r := 2) (by decide) (by norm_num)
  have hv7 : padicValNat 3 8 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have hv11 : padicValNat 3 12 = 1 := v3_eq (r := 4) (by decide) (by norm_num)
  have hv13 : padicValNat 3 14 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have hv43 : padicValNat 3 44 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have hv47 : padicValNat 3 48 = 1 := v3_eq (r := 16) (by decide) (by norm_num)
  classical
  let b5 : ℚ := (6 / 5 / t) * (30 / 28 / t)
  let b13 : ℚ := (14 / 13) * (104 / 102)
  let b7 : ℚ := (8 / 7) * b13
  let b43 : ℚ := (44 / 43) * (602 / 600)
  let b11 : ℚ := (12 / 11 / t) * b43
  let b47 : ℚ := (48 / 47 / t) * (752 / 750)
  let β : ℕ → ℚ := fun x =>
    if x = 5 then b5
    else if x = 7 then b7
    else if x = 13 then b13
    else if x = 11 then b11
    else if x = 43 then b43
    else if x = 47 then b47
    else (((x : ℚ) + 1) / ((x : ℚ) - 1)) / t ^ padicValNat 3 (x + 1)
  have hBd : ∀ p ∈ Q \ F, (1 + 1 / (p : ℚ)) / t ^ padicValNat 3 (p + 1) ≤ β p ∧
      β p ≤ (((p : ℚ) + 1) / ((p : ℚ) - 1)) / t ^ padicValNat 3 (p + 1) := by
    intro p hp
    by_cases e5 : p = 5
    · subst e5; simp only [β, if_pos rfl, show 5 + 1 = 6 by norm_num, hv5]; norm_num [b5, t]
    by_cases e7 : p = 7
    · subst e7; simp only [β, if_neg e5, if_pos rfl, show 7 + 1 = 8 by norm_num, hv7]
      norm_num [b7, b13, t]
    by_cases e13 : p = 13
    · subst e13; simp only [β, if_neg e5, if_neg e7, if_pos rfl, show 13 + 1 = 14 by norm_num, hv13]
      norm_num [b13, t]
    by_cases e11 : p = 11
    · subst e11
      simp only [β, if_neg e5, if_neg e7, if_neg e13, if_pos rfl, show 11 + 1 = 12 by norm_num, hv11]
      norm_num [b11, b43, t]
    by_cases e43 : p = 43
    · subst e43
      simp only [β, if_neg e5, if_neg e7, if_neg e13, if_neg e11, if_pos rfl,
        show 43 + 1 = 44 by norm_num, hv43]
      norm_num [b43, t]
    by_cases e47 : p = 47
    · subst e47
      simp only [β, if_neg e5, if_neg e7, if_neg e13, if_neg e11, if_neg e43, if_pos rfl,
        show 47 + 1 = 48 by norm_num, hv47]
      norm_num [b47, t]
    simp only [β, if_neg e5, if_neg e7, if_neg e13, if_neg e11, if_neg e43, if_neg e47]
    refine ⟨div_le_div_of_nonneg_right ?_ (pow_nonneg (by norm_num [t]) _), le_refl _⟩
    have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast (hQ' p hp).1.two_le
    have h0 : (0 : ℚ) < p := by linarith
    have h1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
    rw [one_add_div h0.ne', div_le_div_iff₀ h0 h1]
    nlinarith
  have h4β : ∀ p ∈ Q \ F, ∀ c ∈ Q \ F, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ insert 3 F → c' ∣ p + 1 → c ≤ c') →
      β c ≠ (((c : ℚ) + 1) / ((c : ℚ) - 1)) / t ^ padicValNat 3 (c + 1) →
      ((1 + 1 / (c : ℚ)) / t ^ padicValNat 3 (c + 1)) * β p ≤ β c := by
    intro p hp c hc hd hmin hne
    have hpp := (hQ' p hp).1
    have hwp := (hBd p hp).2
    have hpQ : p ∈ Q := (Finset.mem_sdiff.mp hp).1
    have hcases : c = 5 ∨ c = 7 ∨ c = 13 ∨ c = 11 ∨ c = 43 ∨ c = 47 := by
      by_contra hcon; push Not at hcon
      obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hcon
      exact hne (by simp only [β, if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5, if_neg c6])
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show 5 + 1 = 6 by norm_num, hv5, show β 5 = b5 by simp [β]]
      rcases nx5_no19_e5 hpp (fun he => h19Q (he ▸ hpQ)) hd with rfl | rfl | hfar
      · exact far_step_t (c := 5) (N := 29) (vc := 1) (vp := 1) (by norm_num) (le_refl _)
          (by norm_num [t]) (one_le_v3_of_dvd (by norm_num) (by decide)) hwp (by norm_num [b5, t])
      · exact far_step_t (c := 5) (N := 59) (vc := 1) (vp := 1) (by norm_num) (le_refl _)
          (by norm_num [t]) (one_le_v3_of_dvd (by norm_num) (by decide)) hwp (by norm_num [b5, t])
      · exact far_step_t (c := 5) (N := 79) (vc := 1) (vp := 0) (by norm_num) hfar
          (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b5, t])
    · rw [show 7 + 1 = 8 by norm_num, hv7, show β 7 = b7 by simp [β]]
      rcases nx7_e5 hpp hd with rfl | hfar
      · rw [show β 13 = b13 by simp [β]]; norm_num [b7, b13, t]
      · exact far_step_t (c := 7) (N := 41) (vc := 0) (vp := 0) (by norm_num) hfar
          (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b7, b13, t])
    · rw [show 13 + 1 = 14 by norm_num, hv13, show β 13 = b13 by simp [β]]
      exact far_step_t (c := 13) (N := 103) (vc := 0) (vp := 0) (by norm_num) (nx13_e5 hpp hd)
        (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b13, t])
    · rw [show 11 + 1 = 12 by norm_num, hv11, show β 11 = b11 by simp [β]]
      have h5n' : ¬ 5 ∣ p + 1 := fun h5d => by
        have := hmin 5 Nat.prime_five (by norm_num) (by simp [h5F]) h5d; omega
      rcases nx11_e5 hpp hd h5n' with rfl | hfar
      · rw [show β 43 = b43 by simp [β]]; norm_num [b11, b43, t]
      · exact far_step_t (c := 11) (N := 131) (vc := 1) (vp := 0) (by norm_num) hfar
          (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b11, b43, t])
    · rw [show 43 + 1 = 44 by norm_num, hv43, show β 43 = b43 by simp [β]]
      rcases nx43_rs hpp hd with rfl | hfar
      · exact far_step_t (c := 43) (N := 257) (vc := 0) (vp := 1) (by norm_num) (le_refl _)
          (by norm_num [t]) (one_le_v3_of_dvd (by norm_num) (by decide)) hwp (by norm_num [b43, t])
      · exact far_step_t (c := 43) (N := 601) (vc := 0) (vp := 0) (by norm_num) hfar
          (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b43, t])
    · rw [show 47 + 1 = 48 by norm_num, hv47, show β 47 = b47 by simp [β]]
      have h5n' : ¬ 5 ∣ p + 1 := fun h5d => by
        have := hmin 5 Nat.prime_five (by norm_num) (by simp [h5F]) h5d; omega
      rcases nx47_rs hpp hd h5n' with rfl | rfl | hfar
      · exact far_step_t (c := 47) (N := 281) (vc := 1) (vp := 1) (by norm_num) (le_refl _)
          (by norm_num [t]) (one_le_v3_of_dvd (by norm_num) (by decide)) hwp (by norm_num [b47, t])
      · exact far_step_t (c := 47) (N := 563) (vc := 1) (vp := 1) (by norm_num) (le_refl _)
          (by norm_num [t]) (one_le_v3_of_dvd (by norm_num) (by decide)) hwp (by norm_num [b47, t])
      · exact far_step_t (c := 47) (N := 751) (vc := 1) (vp := 0) (by norm_num) hfar
          (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b47, t])
  obtain ⟨L, hLQ', hLleaf, hmain⟩ := master_gen_t hQ' (hK_strip3 hFp) hK0 hE'
    (t := t) (by norm_num [t]) hrem β hBd h4β
  have hleaf3 : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3 := by
    intro q hq c hc h2 hd
    rcases Finset.mem_insert.mp (hLleaf q hq c hc h2 hd) with rfl | hcF
    · rfl
    · exact absurd hd (hFcl q (hLQ' hq) c hcF)
  have hpos : ∀ x ∈ L, 0 < β x := fun x hx =>
    lt_of_lt_of_le (div_pos (by positivity) (pow_pos (by norm_num [t]) _)) (hBd x (hLQ' hx)).1
  have hb7 : β 7 = b7 := by simp [β]
  have hM : ∏ x ∈ L.filter (fun x => ¬ 3 ∣ x + 1), β x ≤ b7 * (2048 / 2047) := by
    let β' : ℕ → ℚ := fun x =>
      if x = 3 then 1
      else if x = 31 then 1
      else if x = 127 then 1
      else β x
    have hEq : ∏ x ∈ L.filter (fun x => ¬ 3 ∣ x + 1), β x =
        ∏ x ∈ L.filter (fun x => ¬ 3 ∣ x + 1), β' x := by
      refine Finset.prod_congr rfl fun x hx => ?_
      have hxQ : x ∈ Q := (Finset.mem_sdiff.mp (hLQ' (Finset.mem_filter.mp hx).1)).1
      have hx3 : x ≠ 3 := fun he => h3Q (he ▸ hxQ)
      have hx31 : x ≠ 31 := fun he => h31Q (he ▸ hxQ)
      have hx127 : x ≠ 127 := fun he => h127Q (he ▸ hxQ)
      simp only [β', if_neg hx3, if_neg hx31, if_neg hx127]
    rw [hEq]
    have hβ'3 : β' 3 = 1 := by simp [β']
    have hβ'7 : β' 7 = b7 := by simp [β', hb7]
    have hβ'31 : β' 31 = 1 := by simp [β']
    have hβ'127 : β' 127 = 1 := by simp [β']
    have h := mersenne_bound β' (L.filter (fun x => ¬ 3 ∣ x + 1))
      (fun x hx => (hQ' x (hLQ' (Finset.mem_filter.mp hx).1)).1)
      (fun x hx => by
        obtain ⟨hxL, hn3⟩ := Finset.mem_filter.mp hx
        exact two_pow_of_no_odd_prime (fun c hc h2 hd => hn3 (hleaf3 x hxL c hc h2 hd ▸ hd)))
      (fun x hx => by
        obtain ⟨hxL, hn3⟩ := Finset.mem_filter.mp hx
        have hxQ : x ∈ Q := (Finset.mem_sdiff.mp (hLQ' hxL)).1
        have hx3 : x ≠ 3 := fun he => h3Q (he ▸ hxQ)
        have hx31 : x ≠ 31 := fun he => h31Q (he ▸ hxQ)
        have hx127 : x ≠ 127 := fun he => h127Q (he ▸ hxQ)
        have hv0 : padicValNat 3 (x + 1) = 0 := padicValNat.eq_zero_of_not_dvd hn3
        simp only [β', if_neg hx3, if_neg hx31, if_neg hx127]
        exact ⟨hpos x hxL, by simpa [hv0] using (hBd x (hLQ' hxL)).2⟩)
      (by rw [hβ'3, hβ'7, hβ'31, hβ'127]; norm_num [b7, b13])
    rw [hβ'3, hβ'7, hβ'31, hβ'127] at h
    linarith
  have hZ : ∏ x ∈ L.filter (fun x => 3 ∣ x + 1), β x ≤ b5 * b11 := by
    have hleA : ∏ x ∈ L.filter (fun x => 3 ∣ x + 1), β x ≤ ∏ x ∈ ({5, 11} : Finset ℕ), β x := by
      refine prod_le_active ?_ ?_ ?_
      · intro q hq
        exact (hpos q (Finset.mem_filter.mp hq).1).le
      · intro q hq hqA
        obtain ⟨hqL, h3q⟩ := Finset.mem_filter.mp hq
        have hqQ : q ∈ Q := (Finset.mem_sdiff.mp (hLQ' hqL)).1
        have hq5 : q ≠ 5 := fun he => hqA (by simp [he])
        have hq11 : q ≠ 11 := fun he => hqA (by simp [he])
        have hq17 : q ≠ 17 := fun he => h17Q (he ▸ hqQ)
        have hq23 : q ≠ 23 := fun he => h23Q (he ▸ hqQ)
        by_cases hq47 : q = 47
        · subst hq47
          have : β 47 = b47 := by simp [β]
          rw [this]; norm_num [b47, t]
        have hge : 53 ≤ q := by
          by_contra hlt
          have hmem := leaf3_lt_53 (hQ' q (hLQ' hqL)).1 (hQ' q (hLQ' hqL)).2 h3q (hleaf3 q hqL)
            (by omega)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl
          · exact hq5 rfl
          · exact hq11 rfl
          · exact hq17 rfl
          · exact hq23 rfl
          · exact hq47 rfl
        exact (hBd q (hLQ' hqL)).2.trans (by
          simpa [t, show ((26 : ℚ) + 1) / 26 = 27 / 26 by norm_num] using
            leaf3_tail_le_one (d := 26) (by norm_num) hge h3q)
      · intro q hqA
        simp only [Finset.mem_insert, Finset.mem_singleton] at hqA
        rcases hqA with rfl | rfl
        · have : β 5 = b5 := by simp [β]
          rw [this]; norm_num [b5, t]
        · have : β 11 = b11 := by simp [β]
          rw [this]; norm_num [b11, b43, t]
    have hexp : ∏ x ∈ ({5, 11} : Finset ℕ), β x = b5 * b11 := by
      rw [Finset.prod_pair (by decide : (5 : ℕ) ≠ 11)]
      simp [β]
    exact hleA.trans (le_of_eq hexp)
  have hX : ∏ x ∈ L, β x ≤ (b7 * (2048 / 2047)) * (b5 * b11) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 3 ∣ x + 1) β, mul_comm]
    exact mul_le_mul hM hZ
      (Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le)
      (by norm_num [b7, b13])
  have hmain1 : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) *
      ((256 / 243 : ℚ) * ((2 ^ 64 + 2 : ℚ) / (2 ^ 64 + 1)) ^ 2) * t ^ 4 * ∏ q ∈ L, β q := by
    have hprod_nonneg : 0 ≤ t ^ 4 * ∏ q ∈ L, β q :=
      mul_nonneg (by norm_num [t]) (Finset.prod_nonneg fun x hx => (hpos x hx).le)
    have hmul1 : (1 + 1 / (2 : ℚ) ^ m) * (((256 * ∏ p ∈ F, (p + 1) : ℕ) : ℚ) /
        ((243 * ∏ p ∈ F, p : ℕ) : ℚ)) ≤
        (1 + 1 / (2 : ℚ) ^ m) * ((256 / 243 : ℚ) * ((2 ^ 64 + 2 : ℚ) / (2 ^ 64 + 1)) ^ 2) :=
      mul_le_mul_of_nonneg_left hKK (by positivity)
    calc (2 : ℚ)
        ≤ (1 + 1 / (2 : ℚ) ^ m) * (((256 * ∏ p ∈ F, (p + 1) : ℕ) : ℚ) /
            ((243 * ∏ p ∈ F, p : ℕ) : ℚ)) * t ^ 4 * ∏ q ∈ L, β q := by
          simpa [show ((3 ^ 5 * ∏ p ∈ F, p : ℕ) : ℚ) = ((243 * ∏ p ∈ F, p : ℕ) : ℚ) by
            push_cast; ring] using hmain
      _ = ((1 + 1 / (2 : ℚ) ^ m) * (((256 * ∏ p ∈ F, (p + 1) : ℕ) : ℚ) /
            ((243 * ∏ p ∈ F, p : ℕ) : ℚ))) * (t ^ 4 * ∏ q ∈ L, β q) := by ring
      _ ≤ ((1 + 1 / (2 : ℚ) ^ m) * ((256 / 243 : ℚ) * ((2 ^ 64 + 2 : ℚ) / (2 ^ 64 + 1)) ^ 2)) *
            (t ^ 4 * ∏ q ∈ L, β q) := mul_le_mul_of_nonneg_right hmul1 hprod_nonneg
      _ = (1 + 1 / (2 : ℚ) ^ m) * ((256 / 243 : ℚ) * ((2 ^ 64 + 2 : ℚ) / (2 ^ 64 + 1)) ^ 2) *
            t ^ 4 * ∏ q ∈ L, β q := by ring
  have hmain2 : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) *
      ((256 / 243 : ℚ) * ((2 ^ 64 + 2 : ℚ) / (2 ^ 64 + 1)) ^ 2 * t ^ 4) *
      ((b7 * (2048 / 2047)) * (b5 * b11)) := by
    have h1 := hmain1.trans (mul_le_mul_of_nonneg_left hX (by norm_num [t]; positivity))
    exact h1.trans (le_of_eq (by ring))
  exact close_64 hm64 hmain2 (by norm_num [t]) (by norm_num [b7, b13, b5, b11, b43, t])
    (by norm_num [b7, b13, b5, b11, b43, t])

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R2.H1 := by
  rintro ⟨B1, h1⟩ ⟨B2, h2⟩ ⟨B3, h3⟩ ⟨B4, h4⟩
  refine ⟨max (max B1 B2) (max B3 B4),
    fun t Q ht512 hQ h23Q h137Q h547Q E hdata hdiv => ?_⟩
  by_cases h19 : 19 ∈ Q
  · exact (h1 t Q ht512 hQ h23Q h137Q h547Q E hdata hdiv h19).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  by_cases h31 : 31 ∈ Q
  · exact (h2 t Q ht512 hQ h23Q h137Q h547Q E hdata hdiv h19 h31).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  by_cases h17 : 17 ∈ Q
  · exact (h3 t Q ht512 hQ h23Q h137Q h547Q E hdata hdiv h19 h31 h17).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  by_cases h127 : 127 ∈ Q
  · exact (h4 t Q ht512 hQ h23Q h137Q h547Q E hdata hdiv h19 h31 h17 h127).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  exfalso
  obtain ⟨r, hrQ, s, hsQ, hrs, hrF, hsF, hr2, hs2, hr3⟩ := hdata
  set m : ℕ := 2 ^ t
  have hQ' : ∀ p ∈ Q, p.Prime ∧ p ≠ 2 := fun p hp => ⟨(hQ p hp).1, (hQ p hp).2.1⟩
  have hK : ∀ c : ℕ, c.Prime → c ∣ 243 → c ∈ ({3} : Finset ℕ) := by
    have h243 : (243 : ℕ) = 3 ^ 5 := by norm_num
    rw [h243]
    exact prime_dvd_prime_pow (by norm_num)
  obtain ⟨-, -, -, F4, -, -, -, -⟩ := facts hQ' hK E
  have hr3ne : r ≠ 3 := (hQ r hrQ).2.2
  have hs3ne : s ≠ 3 := (hQ s hsQ).2.2
  have hrcl : ∀ p ∈ Q, ¬ r ∣ p + 1 := F4 r (hQ r hrQ).1 (hQ r hrQ).2.1 (by simp [hr3ne]) hrF
  have hscl : ∀ p ∈ Q, ¬ s ∣ p + 1 := F4 s (hQ s hsQ).1 (hQ s hsQ).2.1 (by simp [hs3ne]) hsF
  set Fset : Finset ℕ := {r, s}
  have hFQ : Fset ⊆ Q := by
    intro x hx
    simp only [Fset, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hFcl : ∀ q ∈ Q \ Fset, ∀ c ∈ Fset, ¬ c ∣ q + 1 := by
    intro q hq c hc
    have hqQ := (Finset.mem_sdiff.mp hq).1
    simp only [Fset, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact hrcl q hqQ
    · exact hscl q hqQ
  have ht64 : 64 ≤ t := by omega
  have hm64 : 2 ^ 64 ≤ m := Nat.pow_le_pow_right (by norm_num) ht64
  have h2t2 : 2 ^ 64 ≤ 2 ^ (t + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hrbig : 2 ^ 64 + 1 ≤ r := by
    have hr1 : 0 < r - 1 := by have := (hQ r hrQ).1.two_le; omega
    have hle := Nat.le_of_dvd hr1 hr2
    omega
  have hsbig : 2 ^ 64 + 1 ≤ s := by
    have hs1 : 0 < s - 1 := by have := (hQ s hsQ).1.two_le; omega
    have hle := Nat.le_of_dvd hs1 hs2
    omega
  have h5F : 5 ∉ Fset := by simp [Fset]; omega
  have hn36 : ¬ 3 ^ 6 ∣ ∏ p ∈ Q, (p + 1) := by
    intro h36
    have h1 : 3 ^ 6 ∣ 2 ^ (m + 1) * 3 ^ 5 * ∏ p ∈ Q, p := by
      have h2 : 3 ^ 6 ∣ (2 ^ m + 1) * 256 * ∏ p ∈ Q, (p + 1) := dvd_mul_of_dvd_right h36 _
      rw [E] at h2
      simpa [show (243 : ℕ) = 3 ^ 5 by norm_num] using h2
    have h2 : 3 ^ 5 * 3 ∣ 3 ^ 5 * (2 ^ (m + 1) * ∏ p ∈ Q, p) := by
      simpa [show 3 ^ 5 * 3 = 3 ^ 6 by norm_num, mul_assoc, mul_left_comm, mul_comm] using h1
    have h3 : 3 ∣ 2 ^ (m + 1) * ∏ p ∈ Q, p := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3 with h2d | hQd
    · have h2e := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
        (Nat.prime_three.dvd_of_dvd_pow h2d)
      norm_num at h2e
    · obtain ⟨p, hpQ, hp3⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp hQd
      have hpe := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hQ p hpQ).1).mp hp3
      exact (hQ p hpQ).2.2 hpe.symm
  have hsumQ : ∑ p ∈ Q, padicValNat 3 (p + 1) ≤ 5 := by
    by_contra hgt
    have hle : 6 ≤ ∑ p ∈ Q, padicValNat 3 (p + 1) := by omega
    have hdvd : 3 ^ (∑ p ∈ Q, padicValNat 3 (p + 1)) ∣ ∏ p ∈ Q, (p + 1) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun p _ => pow_padicValNat_dvd
    exact hn36 ((pow_dvd_pow 3 hle).trans hdvd)
  have hrem : ∑ p ∈ Q \ Fset, padicValNat 3 (p + 1) ≤ 4 := by
    have hr3dvd : 3 ∣ r + 1 := Nat.dvd_of_mod_eq_zero (by omega)
    have hr1 : 1 ≤ padicValNat 3 (r + 1) := one_le_v3_of_dvd (by omega) hr3dvd
    have hrFset : r ∈ Fset := by simp [Fset]
    have hr_le : padicValNat 3 (r + 1) ≤ ∑ p ∈ Fset, padicValNat 3 (p + 1) :=
      Finset.single_le_sum (f := fun p => padicValNat 3 (p + 1)) (fun _ _ => Nat.zero_le _) hrFset
    have hsplit : ∑ p ∈ Q \ Fset, padicValNat 3 (p + 1) + ∑ p ∈ Fset, padicValNat 3 (p + 1) =
        ∑ p ∈ Q, padicValNat 3 (p + 1) := Finset.sum_sdiff hFQ
    omega
  have hKK : (((256 * ∏ p ∈ Fset, (p + 1) : ℕ) : ℚ) / ((243 * ∏ p ∈ Fset, p : ℕ) : ℚ)) ≤
      (256 / 243 : ℚ) * ((2 ^ 64 + 2 : ℚ) / (2 ^ 64 + 1)) ^ 2 := by
    have hnum : 256 * ∏ p ∈ Fset, (p + 1) = 256 * (r + 1) * (s + 1) := by
      have hp1 : ∏ p ∈ Fset, (p + 1) = (r + 1) * (s + 1) := by simp [Fset, hrs]
      rw [hp1]; ring
    have hden : 243 * ∏ p ∈ Fset, p = 243 * r * s := by
      have hp2 : ∏ p ∈ Fset, p = r * s := by simp [Fset, hrs]
      rw [hp2]; ring
    rw [hnum, hden]
    have hbound : ∀ x : ℕ, 2 ^ 64 + 1 ≤ x →
        ((x : ℚ) + 1) / (x : ℚ) ≤ (2 ^ 64 + 2 : ℚ) / (2 ^ 64 + 1) := by
      intro x hx
      have hx0 : (0 : ℚ) < x := by exact_mod_cast (by omega : 0 < x)
      have hxle : (2 ^ 64 + 1 : ℚ) ≤ x := by exact_mod_cast hx
      rw [div_le_div_iff₀ hx0 (by norm_num)]
      linarith
    have hr_rat := hbound r hrbig
    have hs_rat := hbound s hsbig
    have hprod_rat : (((r : ℚ) + 1) / (r : ℚ)) * (((s : ℚ) + 1) / (s : ℚ)) ≤
        ((2 ^ 64 + 2 : ℚ) / (2 ^ 64 + 1)) ^ 2 := by
      calc (((r : ℚ) + 1) / (r : ℚ)) * (((s : ℚ) + 1) / (s : ℚ))
          ≤ ((2 ^ 64 + 2 : ℚ) / (2 ^ 64 + 1)) * (((s : ℚ) + 1) / (s : ℚ)) :=
            mul_le_mul_of_nonneg_right hr_rat (by positivity)
        _ ≤ ((2 ^ 64 + 2 : ℚ) / (2 ^ 64 + 1)) * ((2 ^ 64 + 2 : ℚ) / (2 ^ 64 + 1)) :=
            mul_le_mul_of_nonneg_left hs_rat (by positivity)
        _ = ((2 ^ 64 + 2 : ℚ) / (2 ^ 64 + 1)) ^ 2 := by ring
    have hsplit : ((256 * (r + 1) * (s + 1) : ℕ) : ℚ) / ((243 * r * s : ℕ) : ℚ) =
        (256 / 243 : ℚ) * ((((r : ℚ) + 1) / (r : ℚ)) * (((s : ℚ) + 1) / (s : ℚ))) := by
      push_cast; ring
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left hprod_rat (by norm_num)
  exact kill hQ h23Q E hm64 hFQ h5F hFcl hrem hKK h19 h31 h17 h127

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R2_H1_R1
