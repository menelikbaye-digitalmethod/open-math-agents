import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R3.H3.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R3.H3.R1
-- Credit: @heftystepon123-bit

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private lemma frac_anti {p m : ℕ} (hm : 2 ≤ m) (hpm : m ≤ p) :
    ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ ((m : ℚ) + 1) / ((m : ℚ) - 1) := by
  have hm' : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have hpm' : (m : ℚ) ≤ (p : ℚ) := by exact_mod_cast hpm
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma ge_19_of_five_dvd {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3)
    (h5 : 5 ∣ p + 1) : 19 ≤ p := by
  by_contra hlt
  have hlt' : p < 19 := by omega
  interval_cases p <;> first | exact absurd hp (by decide) | exact absurd h5 (by decide) | omega

private lemma ge_17_of_three_dvd {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3)
    (h5 : p ≠ 5) (h7 : p ≠ 7) (h11 : p ≠ 11) (hd : 3 ∣ p + 1) : 17 ≤ p := by
  by_contra hlt
  have hlt' : p < 17 := by omega
  interval_cases p <;> first | exact absurd hp (by decide) | exact absurd hd (by decide) | omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1.H2 := by
  intro a P ha64 _ _ _ hP hsub hcons E h5P h7nP
  have hP2 : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩
  have h3nP : 3 ∉ P := fun h => (hP 3 h).2.2 rfl
  have hK : ∀ c : ℕ, c.Prime → c ∣ 2187 → c ∈ ({3} : Finset ℕ) := by
    intro c hc hd
    have hpow : (2187 : ℕ) = 3 ^ 7 := by decide
    rw [hpow] at hd
    exact Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, huniq, _, _, _, _, _⟩ := facts hP2 hK E
  have h11P : 11 ∈ P := hsub (by decide)
  have h23P : 23 ∈ P := hsub (by decide)
  have h43P : 43 ∈ P := hsub (by decide)
  have h137P : 137 ∈ P := hsub (by decide)
  have h257P : 257 ∈ P := hsub (by decide)
  have h547P : 547 ∈ P := hsub (by decide)
  let β : ℕ → ℚ := fun p =>
    if p = 3 then 1
    else if p = 7 then 1
    else if p = 5 then 4 / 3
    else if p = 257 then 258 / 257
    else if p = 43 then (44 / 43) * (258 / 257)
    else if p = 11 then (12 / 11) * ((44 / 43) * (258 / 257))
    else if p = 547 then 548 / 547
    else if p = 137 then (138 / 137) * (548 / 547)
    else if p = 23 then (24 / 23) * ((138 / 137) * (548 / 547))
    else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    have hp3 : p ≠ 3 := (hP p hp).2.2
    have hp7 : p ≠ 7 := fun h => h7nP (h ▸ hp)
    by_cases h5 : p = 5
    · subst h5; simp only [β]; norm_num
    by_cases h257 : p = 257
    · subst h257; simp only [β]; norm_num
    by_cases h43 : p = 43
    · subst h43; simp only [β]; norm_num
    by_cases h11 : p = 11
    · subst h11; simp only [β]; norm_num
    by_cases h547 : p = 547
    · subst h547; simp only [β]; norm_num
    by_cases h137 : p = 137
    · subst h137; simp only [β]; norm_num
    by_cases h23 : p = 23
    · subst h23; simp only [β]; norm_num
    have hβp : β p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
      simp only [β, hp3, hp7, h5, h257, h43, h11, h547, h137, h23, if_false]
    rw [hβp]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({3} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hcd _ hne
    have hc3 : c ≠ 3 := (hP c hc).2.2
    have hc7 : c ≠ 7 := fun h => h7nP (h ▸ hc)
    by_cases h5 : c = 5
    · subst h5
      have hp19 : 19 ≤ p := ge_19_of_five_dvd (hP p hp).1 (hP p hp).2.1 (hP p hp).2.2 hcd
      have hβp : β p ≤ ((19 : ℕ) + 1) / ((19 : ℕ) - 1) :=
        (hB p hp).2.trans (frac_anti (by norm_num) hp19)
      have hβ5 : β 5 = 4 / 3 := by simp only [β]; norm_num
      rw [hβ5]
      norm_num at hβp ⊢
      linarith
    by_cases h257 : c = 257
    · subst h257; exact absurd hcd (hcons p hp).1
    by_cases h43 : c = 43
    · subst h43
      have hp257 : p = 257 :=
        huniq 43 (by decide) (by decide) (by decide) p hp 257 h257P hcd (by decide)
      subst hp257
      simp only [β]
      norm_num
    by_cases h11 : c = 11
    · subst h11
      have hp43 : p = 43 :=
        huniq 11 (by decide) (by decide) (by decide) p hp 43 h43P hcd (by decide)
      subst hp43
      simp only [β]
      norm_num
    by_cases h547 : c = 547
    · subst h547; exact absurd hcd (hcons p hp).2
    by_cases h137 : c = 137
    · subst h137
      have hp547 : p = 547 :=
        huniq 137 (by norm_num) (by decide) (by decide) p hp 547 h547P hcd (by decide)
      subst hp547
      simp only [β]
      norm_num
    by_cases h23 : c = 23
    · subst h23
      have hp137 : p = 137 :=
        huniq 23 (by decide) (by decide) (by decide) p hp 137 h137P hcd (by decide)
      subst hp137
      simp only [β]
      norm_num
    exfalso
    apply hne
    simp only [β, hc3, hc7, h5, h257, h43, h11, h547, h137, h23, if_false]
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen (N := {3}) hP2 hK (by norm_num) E β hB h4
  have hβpos : ∀ q ∈ L, 0 < β q := fun q hq => by
    have h0 : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
    linarith [(hB q (hLP hq)).1]
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => 3 ∣ q + 1) β
  -- Mersenne leaves (¬ 3 ∣ q + 1)
  have hmers : ∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    refine mersenne_bound β _ (fun q hq => (hP q (hLP (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (Finset.mem_filter.mp hq).1,
        (hB q (hLP (Finset.mem_filter.mp hq).1)).2⟩) ?_
    · obtain ⟨hqL, h3⟩ := Finset.mem_filter.mp hq
      refine two_pow_of_no_odd_prime (fun c hc hc2 hcd => ?_)
      rw [Finset.mem_singleton.mp (hLleaf q hqL c hc hc2 hcd)] at hcd
      exact h3 hcd
    · simp only [β]; norm_num
  -- 3-leaves: split into core {5, 11, 23} and remainder R
  let L3 := L.filter (fun q => 3 ∣ q + 1)
  let L3c := L3.filter (fun q => q ∈ ({5, 11, 23} : Finset ℕ))
  let R := L3.filter (fun q => q ∉ ({5, 11, 23} : Finset ℕ))
  have hL3split : ∏ q ∈ L3, β q = (∏ q ∈ L3c, β q) * (∏ q ∈ R, β q) :=
    (Finset.prod_filter_mul_prod_filter_not L3 (fun q => q ∈ ({5, 11, 23} : Finset ℕ)) β).symm
  have hL3c : ∏ q ∈ L3c, β q ≤ β 5 * β 11 * β 23 := by
    have hsub3 : L3c ⊆ ({5, 11, 23} : Finset ℕ) := fun q hq => (Finset.mem_filter.mp hq).2
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub3
      (fun q hq => (hβpos q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).le)
      (fun q hq _ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl <;> simp only [β] <;> norm_num)
    have e : ∏ q ∈ ({5, 11, 23} : Finset ℕ), β q = β 5 * β 11 * β 23 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rwa [e] at h
  -- Bound R using 3-adic valuation budget: 3^8 does not divide ∏_{p ∈ P} (p + 1)
  have hnot38 : ¬ 3 ^ 8 ∣ ∏ p ∈ P, (p + 1) := by
    intro hd
    have hE : 3 ^ 8 ∣ 2 ^ (a + 1) * 2187 * ∏ p ∈ P, p := by
      rw [← E]
      exact hd.mul_left _
    have hE' : 3 ^ 7 * 3 ∣ 3 ^ 7 * (2 ^ (a + 1) * ∏ p ∈ P, p) := by
      have e1 : (3 : ℕ) ^ 8 = 3 ^ 7 * 3 := by decide
      have e2 : 2 ^ (a + 1) * 2187 * ∏ p ∈ P, p = 3 ^ 7 * (2 ^ (a + 1) * ∏ p ∈ P, p) := by
        have : (2187 : ℕ) = 3 ^ 7 := by decide
        rw [this]; ring
      rwa [e1, e2] at hE
    have h3d : 3 ∣ 2 ^ (a + 1) * ∏ p ∈ P, p :=
      Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3 ^ 7) hE'
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3d with h | h
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
        (Nat.prime_three.dvd_of_dvd_pow h)
      omega
    · obtain ⟨p, hp, h3p⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp h
      rw [(Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp h3p] at h3nP
      exact h3nP hp
  have hnot27R : ¬ 27 ∣ ∏ q ∈ R, (q + 1) := by
    intro h27
    apply hnot38
    let C : Finset ℕ := {5, 11, 23, 137, 257}
    have hCP : C ⊆ P := by
      intro x hx
      simp only [C, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
    have hRP : R ⊆ P := fun q hq => hLP (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    have hdisj : Disjoint C R := by
      rw [Finset.disjoint_left]
      intro q hqC hqR
      have hqL : q ∈ L := (Finset.mem_filter.mp (Finset.mem_filter.mp hqR).1).1
      have hqnot : q ∉ ({5, 11, 23} : Finset ℕ) := (Finset.mem_filter.mp hqR).2
      simp only [C, Finset.mem_insert, Finset.mem_singleton] at hqC
      rcases hqC with rfl | rfl | rfl | rfl | rfl
      · exact hqnot (by decide)
      · exact hqnot (by decide)
      · exact hqnot (by decide)
      · have := Finset.mem_singleton.mp (hLleaf 137 hqL 23 (by decide) (by decide) (by decide))
        omega
      · have := Finset.mem_singleton.mp (hLleaf 257 hqL 43 (by decide) (by decide) (by decide))
        omega
    have hCRsub : C ∪ R ⊆ P := Finset.union_subset hCP hRP
    have hdCR : (∏ q ∈ C, (q + 1)) * (∏ q ∈ R, (q + 1)) ∣ ∏ p ∈ P, (p + 1) := by
      rw [← Finset.prod_union hdisj]
      exact Finset.prod_dvd_prod_of_subset _ _ (fun p => p + 1) hCRsub
    have hC35 : 3 ^ 5 ∣ ∏ q ∈ C, (q + 1) := by decide
    have hmul : 3 ^ 8 ∣ (∏ q ∈ C, (q + 1)) * (∏ q ∈ R, (q + 1)) := by
      have : (3 : ℕ) ^ 8 = 3 ^ 5 * 27 := by decide
      rw [this]
      exact mul_dvd_mul hC35 h27
    exact hmul.trans hdCR
  have hRcard : R.card ≤ 2 := by
    by_contra hgt
    push_neg at hgt
    apply hnot27R
    have hpow : 3 ^ R.card ∣ ∏ q ∈ R, (q + 1) := by
      have h3 : ∏ _q ∈ R, (3 : ℕ) ∣ ∏ q ∈ R, (q + 1) :=
        Finset.prod_dvd_prod_of_dvd _ _ fun q hq =>
          (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
      simpa [Finset.prod_const] using h3
    have h27pow : (27 : ℕ) ∣ 3 ^ R.card := by
      have : (27 : ℕ) = 3 ^ 3 := by decide
      rw [this]
      exact Nat.pow_dvd_pow 3 hgt
    exact h27pow.trans hpow
  have hRbound : ∏ q ∈ R, β q ≤ 9 / 8 := by
    rcases (by omega : R.card = 0 ∨ R.card = 1 ∨ R.card = 2) with h0 | h1 | h2
    · rw [Finset.card_eq_zero.mp h0, Finset.prod_empty]
      norm_num
    · obtain ⟨q, hRq⟩ := Finset.card_eq_one.mp h1
      have hqR : q ∈ R := hRq ▸ Finset.mem_singleton_self q
      have hqL3 := (Finset.mem_filter.mp hqR).1
      have hqL := (Finset.mem_filter.mp hqL3).1
      have hq3d : 3 ∣ q + 1 := (Finset.mem_filter.mp hqL3).2
      have hqnot : q ∉ ({5, 11, 23} : Finset ℕ) := (Finset.mem_filter.mp hqR).2
      have hqP : q ∈ P := hLP hqL
      have hq17 : 17 ≤ q := ge_17_of_three_dvd (hP q hqP).1 (hP q hqP).2.1 (hP q hqP).2.2
        (fun h => hqnot (by rw [h]; decide)) (fun h => h7nP (h ▸ hqP))
        (fun h => hqnot (by rw [h]; decide)) hq3d
      rw [hRq, Finset.prod_singleton]
      have hle := (hB q hqP).2.trans (frac_anti (by norm_num) hq17)
      norm_num at hle ⊢
      exact hle
    · obtain ⟨q1, q2, hne, hRq⟩ := Finset.card_eq_two.mp h2
      have hq1R : q1 ∈ R := hRq ▸ Finset.mem_insert_self q1 {q2}
      have hq2R : q2 ∈ R := hRq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q2)
      have hge47 : ∀ q ∈ R, 47 ≤ q := by
        intro q hqR
        have hqL3 := (Finset.mem_filter.mp hqR).1
        have hqL := (Finset.mem_filter.mp hqL3).1
        have hq3d : 3 ∣ q + 1 := (Finset.mem_filter.mp hqL3).2
        have hqnot : q ∉ ({5, 11, 23} : Finset ℕ) := (Finset.mem_filter.mp hqR).2
        have hqP : q ∈ P := hLP hqL
        have hnot9 : ¬ 9 ∣ q + 1 := by
          intro h9
          apply hnot27R
          rw [hRq, Finset.prod_pair hne]
          have hq1d : 3 ∣ q1 + 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq1R).1).2
          have hq2d : 3 ∣ q2 + 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq2R).1).2
          rw [hRq] at hqR
          rcases Finset.mem_insert.mp hqR with rfl | hqR'
          · exact mul_dvd_mul h9 hq2d
          · rw [Finset.mem_singleton.mp hqR'] at h9
            have : (27 : ℕ) = 3 * 9 := by decide
            rw [this]
            exact mul_dvd_mul hq1d h9
        obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (z := 3) (by omega : q + 1 ≠ 0)
          (fun c hc hc2 hcd => Finset.mem_singleton.mp (hLleaf q hqL c hc hc2 hcd))
        have hj1 : j = 1 := by
          rcases (by omega : j = 0 ∨ j = 1 ∨ 2 ≤ j) with rfl | rfl | hj2
          · exfalso
            rw [pow_zero, mul_one] at hkj
            rw [hkj] at hq3d
            have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
              (Nat.prime_three.dvd_of_dvd_pow hq3d)
            omega
          · rfl
          · exfalso
            apply hnot9
            rw [hkj]
            have : (9 : ℕ) ∣ 3 ^ j := by
              have h93 : (9 : ℕ) = 3 ^ 2 := by decide
              rw [h93]
              exact Nat.pow_dvd_pow 3 hj2
            exact this.mul_left _
        rw [hj1, pow_one] at hkj
        have hk4 : 4 ≤ k := by
          by_contra hklt
          push_neg at hklt
          interval_cases k
          · have : q = 2 := by omega
            exact (hP q hqP).2.1 this
          · have : q = 5 := by omega
            exact hqnot (by rw [this]; decide)
          · have : q = 11 := by omega
            exact hqnot (by rw [this]; decide)
          · have : q = 23 := by omega
            exact hqnot (by rw [this]; decide)
        have h2k : 16 ≤ 2 ^ k := by
          have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hk4
          simpa using this
        omega
      have h1le : β q1 ≤ 24 / 23 := by
        have h := (hB q1 (hLP (Finset.mem_filter.mp (Finset.mem_filter.mp hq1R).1).1)).2.trans
          (frac_anti (by norm_num) (hge47 q1 hq1R))
        norm_num at h ⊢
        exact h
      have h2le : β q2 ≤ 24 / 23 := by
        have h := (hB q2 (hLP (Finset.mem_filter.mp (Finset.mem_filter.mp hq2R).1).1)).2.trans
          (frac_anti (by norm_num) (hge47 q2 hq2R))
        norm_num at h ⊢
        exact h
      have h1pos : 0 ≤ β q1 := (hβpos q1 (Finset.mem_filter.mp (Finset.mem_filter.mp hq1R).1).1).le
      have h2pos : 0 ≤ β q2 := (hβpos q2 (Finset.mem_filter.mp (Finset.mem_filter.mp hq2R).1).1).le
      rw [hRq, Finset.prod_pair hne]
      nlinarith
  have hL3bound : ∏ q ∈ L3, β q ≤ β 5 * β 11 * β 23 * (9 / 8) := by
    rw [hL3split]
    have hRnn : 0 ≤ ∏ q ∈ R, β q :=
      Finset.prod_nonneg fun q hq =>
        (hβpos q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).le
    have hcnn : 0 ≤ β 5 * β 11 * β 23 := by simp only [β]; norm_num
    exact mul_le_mul hL3c hRbound hRnn hcnn
  have hLbound : ∏ q ∈ L, β q ≤
      (β 5 * β 11 * β 23 * (9 / 8)) * ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) := by
    rw [← hsplit]
    have hmnn : 0 ≤ ∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), β q :=
      Finset.prod_nonneg fun q hq => (hβpos q (Finset.mem_filter.mp hq).1).le
    have h3nn : 0 ≤ β 5 * β 11 * β 23 * (9 / 8) := by simp only [β]; norm_num
    exact mul_le_mul hL3bound hmers hmnn h3nn
  have h2a : 1 + 1 / (2 : ℚ) ^ a ≤ 1 + 1 / (2 : ℚ) ^ 10 := by
    have h10 : 10 ≤ a := by omega
    have hpow : (2 : ℚ) ^ 10 ≤ (2 : ℚ) ^ a := pow_le_pow_right₀ (by norm_num) h10
    have := one_div_le_one_div_of_le (by positivity) hpow
    linarith
  have hLnn : 0 ≤ ∏ q ∈ L, β q := Finset.prod_nonneg fun q hq => (hβpos q hq).le
  have hstep1 : (1 + 1 / (2 : ℚ) ^ a) * ((2188 : ℚ) / 2187) * ∏ q ∈ L, β q ≤
      (1 + 1 / (2 : ℚ) ^ 10) * ((2188 : ℚ) / 2187) *
        ((β 5 * β 11 * β 23 * (9 / 8)) * ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) := by
    have hfac : (1 + 1 / (2 : ℚ) ^ a) * ((2188 : ℚ) / 2187) ≤
        (1 + 1 / (2 : ℚ) ^ 10) * ((2188 : ℚ) / 2187) :=
      mul_le_mul_of_nonneg_right h2a (by norm_num)
    exact mul_le_mul hfac hLbound hLnn (by norm_num)
  have hlt2 : (1 + 1 / (2 : ℚ) ^ 10) * ((2188 : ℚ) / 2187) *
      ((β 5 * β 11 * β 23 * (9 / 8)) * ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) < 2 := by
    simp only [β]
    norm_num
  linarith
