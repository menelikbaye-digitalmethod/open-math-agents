import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1

/-! Sharper supplier bounds in the 257 branch with 607 absent. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one master_gen zleaf_bound fiber_bound mersenne_small
   two_pow_of_no_odd_prime two_pow_mul_pow_of_odd_primes_eq one_add_le_B B_anti B_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (balance_q)

open private OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.only_core_prime OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.mersenne_tight OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.min_outside_subset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.uniq_step_self OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.sup_ge from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1

private theorem seed_bound {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 257)
    (β : ℕ → ℚ) (hβ : ∀ x ∈ L, 0 ≤ β x ∧ β x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1))
    (h4111 : 1 ≤ β 4111) (h16447 : 1 ≤ β 16447) :
    ∏ x ∈ L.filter (fun x => 257 ∣ x + 1), β x ≤
      (66049 / 66046 : ℚ) * (β 4111 * β 16447) * (131584 / 131582) := by
  classical
  have hform : ∀ x ∈ L.filter (fun x => 257 ∣ x + 1), ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 257 ^ j := by
    intro x hx
    obtain ⟨hxL, hx257⟩ := Finset.mem_filter.mp hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 257) (by omega)
      (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have h257o : Odd (257 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj
      rw [← hkj] at h257o
      rcases hodd with ⟨u, hu⟩
      rcases h257o with ⟨v, hv⟩
      omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0
      rw [pow_zero, mul_one] at hkj
      rw [hkj] at hx257
      have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 257) Nat.prime_two).mp
        ((by norm_num : Nat.Prime 257).dvd_of_dvd_pow hx257)
      omega
  have hB0 : ∀ x ∈ L, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x hx).1.one_lt.le
  have hA : ∏ x ∈ (L.filter (fun x => 257 ∣ x + 1)).filter (fun x => 257 ^ 2 ∣ x + 1),
      β x ≤ 66049 / 66046 := by
    refine le_trans (Finset.prod_le_prod (g := fun x : ℕ => ((x : ℚ)+1)/((x : ℚ)-1))
      (fun x hx => (hβ x ((Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)).1) (fun x hx => (hβ x ((Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)).2)) ?_
    have h := zleaf_bound (z := 257) (by norm_num) 2 (by norm_num)
      ((L.filter (fun x => 257 ∣ x + 1)).filter (fun x => 257 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, hsq⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hx1
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj2
        have hj1 : j = 1 := by omega
        subst hj1
        rw [hkj, pow_one, pow_two] at hsq
        have h257 : 257 ∣ 2 ^ k := Nat.dvd_of_mul_dvd_mul_right (by norm_num) hsq
        have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 257) Nat.prime_two).mp
          ((by norm_num : Nat.Prime 257).dvd_of_dvd_pow h257)
        omega)
    norm_num at h ⊢
    exact h
  have hj1 : ∀ x ∈ (L.filter (fun x => 257 ∣ x + 1)).filter (fun x => ¬ 257 ^ 2 ∣ x + 1),
      ∃ k, 1 ≤ k ∧ x + 1 = 2 ^ k * 257 := by
    intro x hx
    obtain ⟨hx1, hnsq⟩ := Finset.mem_filter.mp hx
    obtain ⟨k, j, hk, hj, hkj⟩ := hform x hx1
    refine ⟨k, hk, ?_⟩
    have hj1 : j = 1 := by
      by_contra hne
      apply hnsq
      rw [hkj]
      exact Dvd.dvd.mul_left (pow_dvd_pow 257 (by omega)) _
    rw [hkj, hj1, pow_one]
  have hsmall : ∏ x ∈ ((L.filter (fun x => 257 ∣ x + 1)).filter (fun x => ¬ 257 ^ 2 ∣ x + 1)).filter
      (fun x => x < 131584), β x ≤ β 4111 * β 16447 := by
    have hsub : ((L.filter (fun x => 257 ∣ x + 1)).filter (fun x => ¬ 257 ^ 2 ∣ x + 1)).filter
        (fun x => x < 131584) ⊆ ({4111,16447} : Finset ℕ) := by
      intro x hx
      obtain ⟨hx2, hlt⟩ := Finset.mem_filter.mp hx
      obtain ⟨k, hk, hkx⟩ := hj1 x hx2
      have hxL : x ∈ L := (Finset.mem_filter.mp (Finset.mem_filter.mp hx2).1).1
      have hxp := (hLp x hxL).1
      have hk10 : k < 10 := by
        by_contra h
        have : 2^10 ≤ 2^k := Nat.pow_le_pow_right (by decide) (show 10 ≤ k by omega)
        norm_num at this
        omega
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have ks : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
      rcases ks with h | h | h | h | h | h | h | h | h <;> subst k <;> norm_num at hkx
      · have he : x = 513 := by omega
        subst x
        exact absurd hxp (by norm_num)
      · have he : x = 1027 := by omega
        subst x
        exact absurd hxp (by norm_num)
      · have he : x = 2055 := by omega
        subst x
        exact absurd hxp (by norm_num)
      · omega
      · have he : x = 8223 := by omega
        subst x
        exact absurd hxp (by norm_num)
      · omega
      · have he : x = 32895 := by omega
        subst x
        exact absurd hxp (by norm_num)
      · have he : x = 65791 := by omega
        subst x
        exact absurd hxp (by norm_num)
      · have he : x = 131583 := by omega
        subst x
        exact absurd hxp (by norm_num)
    have hw := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun x hx => (hβ x (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1).1)
      (fun x hx _ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption)
    simpa using hw
  have hlarge : ∏ x ∈ ((L.filter (fun x => 257 ∣ x + 1)).filter (fun x => ¬ 257 ^ 2 ∣ x + 1)).filter
      (fun x => ¬ x < 131584), β x ≤ 131584 / 131582 := by
    refine le_trans (Finset.prod_le_prod (g := fun x : ℕ => ((x : ℚ)+1)/((x : ℚ)-1))
      (fun x hx => (hβ x ((Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1)).1) (fun x hx => (hβ x ((Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1)).2)) ?_
    have h := fiber_bound (u := 131584) (by norm_num)
      (((L.filter (fun x => 257 ∣ x + 1)).filter (fun x => ¬ 257 ^ 2 ∣ x + 1)).filter
        (fun x => ¬ x < 131584)) (fun x hx => by
        obtain ⟨hx2, hge⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, hk, hkx⟩ := hj1 x hx2
        have hk10 : 10 ≤ k := by
          by_contra h6
          have : 2 ^ k ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) (by omega)
          norm_num at this
          omega
        refine ⟨k - 9, by omega, ?_⟩
        rw [hkx, show (131584 : ℕ) = 2 ^ 9 * 257 by norm_num, ← mul_assoc, ← pow_add]
        congr 2
        omega)
    norm_num at h ⊢
    exact h
  have hB' : ∏ x ∈ (L.filter (fun x => 257 ∣ x + 1)).filter (fun x => ¬ 257 ^ 2 ∣ x + 1),
      β x ≤ (β 4111 * β 16447) * (131584 / 131582) := by
    rw [← Finset.prod_filter_mul_prod_filter_not
      ((L.filter (fun x => 257 ∣ x + 1)).filter (fun x => ¬ 257 ^ 2 ∣ x + 1)) (fun x => x < 131584)]
    exact mul_le_mul hsmall hlarge
      (Finset.prod_nonneg fun x hx => (hβ x (Finset.mem_filter.mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp hx).1).1).1).1) (mul_nonneg (by linarith) (by linarith))
  rw [← Finset.prod_filter_mul_prod_filter_not (L.filter (fun x => 257 ∣ x + 1))
    (fun x => 257 ^ 2 ∣ x + 1), mul_assoc]
  exact mul_le_mul hA hB'
    (Finset.prod_nonneg fun x hx => (hβ x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1)
    (by norm_num)

private theorem weighted_mersenne (β : ℕ → ℚ) (L : Finset ℕ) (hLp : ∀ q ∈ L, q.Prime)
    (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h8191pos : 1 ≤ β 8191) (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) :
    ∏ q ∈ L, β q ≤ (β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)) := by
  classical
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not L (fun q => q < 8191) β
  have hsmall : ∏ q ∈ L.filter (fun q => q < 8191), β q ≤ β 3 * β 7 * β 31 * β 127 := by
    have hsub : L.filter (fun q => q < 8191) ⊆ ({3, 7, 31, 127} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_small (hLp q hqL) hk hlt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (Finset.mem_filter.mp hi).1).1.le) (fun i hi _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2.1
      · exact h1.2.2.2)
    have e : ∏ q ∈ ({3, 7, 31, 127} : Finset ℕ), β q = β 3 * β 7 * β 31 * β 127 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rwa [e] at h
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not
    (L.filter (fun q => ¬ q < 8191)) (fun q => q = 8191) β
  have h8191 : ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => q = 8191), β q ≤
      β 8191 := by
    by_cases hmem : 8191 ∈ L
    · have hfilt : (L.filter (fun q => ¬ q < 8191)).filter (fun q => q = 8191) = {8191} := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨_, rfl⟩; rfl
        · rintro rfl; exact ⟨⟨hmem, by decide⟩, rfl⟩
      rw [hfilt, Finset.prod_singleton]
    · have hfilt : (L.filter (fun q => ¬ q < 8191)).filter (fun q => q = 8191) = ∅ := by
        ext q
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        rintro ⟨hqL, _⟩ rfl
        exact hmem hqL
      rw [hfilt, Finset.prod_empty]
      exact h8191pos
  have hlarge : ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q = 8191), β q ≤
      32768 / 32767 := by
    have hmem : ∀ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q = 8191), q ∈ L :=
      fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    have hle : ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q = 8191), β q ≤
        ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q = 8191),
          (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q (hmem q hq)).1.le)
        (fun q hq => (hLβ q (hmem q hq)).2)
    have hfb := fiber_bound (u := 65536) (by norm_num)
      ((L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q = 8191)) (fun q hq => by
        obtain ⟨hq1, hne⟩ := Finset.mem_filter.mp hq
        obtain ⟨hqL, hge⟩ := Finset.mem_filter.mp hq1
        obtain ⟨k, hk⟩ := hLm q hqL
        have hqp := hLp q hqL
        have hlt13 : 2 ^ 13 < 2 ^ k := by
          have : 8192 < q + 1 := by omega
          simpa [← hk] using this
        have hk14 : 14 ≤ k := by
          by_contra hk'
          have : 2 ^ k ≤ 2 ^ 13 := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have hk17 : 17 ≤ k := by
          by_contra hk'
          have hklt : k < 17 := by omega
          interval_cases k
          · have : q = 16383 := by omega
            subst this; exact absurd hqp (by norm_num)
          · have : q = 32767 := by omega
            subst this; exact absurd hqp (by norm_num)
          · have : q = 65535 := by omega
            subst this; exact absurd hqp (by norm_num)
        refine ⟨k - 16, by omega, ?_⟩
        rw [hk, show (65536 : ℕ) = 2 ^ 16 by norm_num, ← pow_add]
        congr 2
        omega)
    exact hle.trans (hfb.trans (by norm_num))
  have htail : ∏ q ∈ L.filter (fun q => ¬ q < 8191), β q ≤ β 8191 * (32768 / 32767) := by
    rw [← hsplit2]
    exact mul_le_mul h8191 hlarge
      (Finset.prod_nonneg fun q hq =>
        (hLβ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1.le)
      (by linarith)
  rw [← hsplit1]
  refine mul_le_mul hsmall htail
    (Finset.prod_nonneg fun q hq => (hLβ q (Finset.mem_filter.mp hq).1).1.le) ?_
  obtain ⟨ha, hb, hc, hd⟩ := h1
  have : (0 : ℚ) ≤ β 3 := by linarith
  have : (0 : ℚ) ≤ β 7 := by linarith
  have : (0 : ℚ) ≤ β 31 := by linarith
  have : (0 : ℚ) ≤ β 127 := by linarith
  positivity

private theorem weighted_bound {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (ha : 24 ≤ a) (he : 4 ≤ e)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p)
    (β : ℕ → ℚ)
    (hβ : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hstep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ p + 1 → c ≤ r) →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (hbase : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (h8191pos : 1 ≤ β 8191) (h4111 : 1 ≤ β 4111) (h16447 : 1 ≤ β 16447)
    (hnum : (1 + 1 / (2 : ℚ) ^ 24) * (((1 + (257 : ℕ) ^ 4 : ℕ) : ℚ) / ((257 ^ 4 : ℕ) : ℚ)) *
      ((β 3 * β 7 * β 31 * β 127 * (β 8191 * (32768 / 32767))) *
        ((66049 / 66046 : ℚ) * (β 4111 * β 16447) * (131584 / 131582))) < 2) : False := by
  classical
  obtain ⟨L, hLP, hleaf, hprod⟩ :=
    master_gen hP (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.only_core_prime (e := e)) (by positivity) E β hβ hstep
  have hpos (x : ℕ) (hx : x ∈ L) : 0 < β x :=
    lt_of_lt_of_le (by positivity) (hβ x (hLP hx)).1
  have hmersenne := weighted_mersenne β (L.filter fun x => ¬ 257 ∣ x + 1)
    (fun x hx => (hP x (hLP (Finset.mem_filter.mp hx).1)).1)
    (fun x hx => by
      obtain ⟨hxL, hdiv⟩ := Finset.mem_filter.mp hx
      apply two_pow_of_no_odd_prime
      intro r hr hr2 hrdiv
      have hrz := Finset.mem_singleton.mp (hleaf x hxL r hr hr2 hrdiv)
      exact hdiv (hrz ▸ hrdiv))
    (fun x hx => ⟨hpos x (Finset.mem_filter.mp hx).1,
      (hβ x (hLP (Finset.mem_filter.mp hx).1)).2⟩) h8191pos hbase
  have hother' := seed_bound (fun x hx => hP x (hLP hx))
    (fun x hx c hc hc2 hcd => Finset.mem_singleton.mp (hleaf x hx c hc hc2 hcd)) β
    (fun x hx => ⟨(hpos x hx).le, (hβ x (hLP hx)).2⟩) h4111 h16447
  have hother0 : 0 ≤ ∏ x ∈ L.filter (fun x => 257 ∣ x + 1), β x :=
    Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le
  have hC0 : 0 ≤ (β 3 * β 7 * β 31 * β 127 * (β 8191 * (32768 / 32767))) := by
    obtain ⟨h3, h7, h31, h127⟩ := hbase
    have h3' : 0 ≤ β 3 := by linarith
    have h7' : 0 ≤ β 7 := by linarith
    have h31' : 0 ≤ β 31 := by linarith
    have h127' : 0 ≤ β 127 := by linarith
    positivity
  have hprod' : ∏ x ∈ L, β x ≤
      (β 3 * β 7 * β 31 * β 127 * (β 8191 * (32768 / 32767))) *
        ((66049 / 66046 : ℚ) * (β 4111 * β 16447) * (131584 / 131582)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 257 ∣ x + 1) β, mul_comm]
    exact mul_le_mul hmersenne hother' hother0 hC0
  have h2pow : 1 + 1 / (2 : ℚ) ^ a ≤ 1 + 1 / (2 : ℚ) ^ 24 := by
    have := one_div_le_one_div_of_le (by positivity : (0 : ℚ) < 2 ^ 24)
      (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) ha)
    linarith
  have hzpow : ((1 + (257 : ℕ) ^ e : ℕ) : ℚ) / ((257 ^ e : ℕ) : ℚ) ≤
      ((1 + (257 : ℕ) ^ 4 : ℕ) : ℚ) / ((257 ^ 4 : ℕ) : ℚ) := by
    have hle : (257 : ℕ) ^ 4 ≤ 257 ^ e := Nat.pow_le_pow_right (by norm_num) he
    have hle' : (257 : ℚ) ^ 4 ≤ (257 : ℚ) ^ e := by exact_mod_cast hle
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith
  have hfac : (1 + 1 / (2 : ℚ) ^ a) * (((1 + (257 : ℕ) ^ e : ℕ) : ℚ) / ((257 ^ e : ℕ) : ℚ)) ≤
      (1 + 1 / (2 : ℚ) ^ 24) * (((1 + (257 : ℕ) ^ 4 : ℕ) : ℚ) / ((257 ^ 4 : ℕ) : ℚ)) :=
    mul_le_mul h2pow hzpow (by positivity) (by positivity)
  have hL0 : 0 ≤ ∏ x ∈ L, β x := Finset.prod_nonneg fun x hx => (hpos x hx).le
  have htot : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 24) * (((1 + (257 : ℕ) ^ 4 : ℕ) : ℚ) / ((257 ^ 4 : ℕ) : ℚ)) *
      ((β 3 * β 7 * β 31 * β 127 * (β 8191 * (32768 / 32767))) *
        ((66049 / 66046 : ℚ) * (β 4111 * β 16447) * (131584 / 131582))) :=
    hprod.trans (mul_le_mul hfac hprod' hL0 (by positivity))
  linarith

/-- Certify a finite search among p = 2ck − 1 by a divisor of p or a forbidden divisor of p+1. -/
private theorem locate {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+257^e)*∏ p ∈ P, (p+1) = 2^(a+1)*257^e*∏ p ∈ P, p) (h257 : 257 ∉ P) {c M t : ℕ} (allowed bad comp : List ℕ)
    (ht : t ∉ P) (hn4111 : 4111 ∉ P) (hlo : ∀ p ∈ P, p ∉ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) → 2223 ≤ p)
    (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ≠ 257)
    (hcS : ∀ s ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), ¬ c ∣ s+1)
    (hb : ∀ r ∈ bad, r.Prime ∧ r ≠ 2 ∧ r ≠ 257 ∧
      (r < c ∨ (r < 2223 ∧ r ∉ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) ∨ r = 4111 ∨ r = t))
    (check : ∀ k : Fin (M / (2*c)+1), let p := 2*c*k.val-1
      k.val ≠ 0 → 2223 ≤ p → p < M → p ∉ allowed → p ≠ 257 → ¬ c*c ∣ p+1 →
      (∃ d ∈ comp, 1 < d ∧ d < p ∧ d ∣ p) ∨ (∃ q ∈ bad, q ∣ p+1))
    {p : ℕ} (hp : p ∈ P) (hd : c ∣ p+1)
    (hm : (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ p+1 → c ≤ r)) (hn : p ∉ allowed) : M ≤ p := by
  apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.sup_ge hP h257 E hc hc2 hcz hcS _ check hlo hp hd hm hn
  intro r hr p hp _ hmin hrdiv
  obtain ⟨hrp, hr2, hrz, hb⟩ := hb r hr
  have hrz' : r ∉ ({257} : Finset ℕ) := by simpa using hrz
  have hrP := (facts hP (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.only_core_prime (e := e)) E).1 r hrp hr2 hrz' p hp hrdiv
  rcases hb with h | ⟨h, hs⟩ | h | h
  · exact (not_lt_of_ge (hmin r hrp hr2 hrz' hrdiv)) h
  · exact (not_lt_of_ge (hlo r hrP hs)) h
  · exact hn4111 (h ▸ hrP)
  · exact ht (h ▸ hrP)

private def weight3967 (p : ℕ) : ℚ :=
  if p = 3 then 131072 / 77691 else
  if p = 5 then 32768 / 25897 else
  if p = 7 then 128000256 / 111499777 else
  if p = 19 then 81920 / 77691 else
  if p = 31 then 32768 / 31743 else
  if p = 127 then 1 / 1 else
  if p = 223 then 112000224 / 111499777 else
  if p = 607 then 4096 / 4089 else
  if p = 4111 then 1 / 1 else
  if p = 8191 then 8192016384 / 8190483619 else
  if p = 16381 then 8191016382 / 8190483619 else
  if p = 16447 then 8224016448 / 8223483553 else
  if p = 19423 then 77696 / 77691 else
  if p = 37633 then 607001214 / 606982657 else
  ((p : ℚ)+1)/((p : ℚ)-1)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2400000 in
private theorem excludes3967 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+257^e)*∏ p ∈ P, (p+1) = 2^(a+1)*257^e*∏ p ∈ P, p) (h257 : 257 ∉ P)
    (ha : 24 ≤ a) (he : 4 ≤ e) (hn4111 : 4111 ∉ P) (ht : 3967 ∉ P)
    (hlo : ∀ p ∈ P, p ∉ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) → 2223 ≤ p)
    (h5 : 5 ∈ P) (h19 : 19 ∈ P) (h223 : 223 ∈ P) (h607 : 607 ∈ P) : False := by
  have hn127 : 127 ∉ P := fun h => by have hh := hlo 127 h (by decide); omega
  have hb : ∀ p ∈ P, 1 + 1/(p : ℚ) ≤ weight3967 p ∧ weight3967 p ≤ ((p : ℚ)+1)/((p : ℚ)-1) := by
    intro p hp
    by_cases h3 : p = 3
    · subst p; norm_num [weight3967]
    by_cases h5 : p = 5
    · subst p; norm_num [weight3967]
    by_cases h7 : p = 7
    · subst p; norm_num [weight3967]
    by_cases h19 : p = 19
    · subst p; norm_num [weight3967]
    by_cases h31 : p = 31
    · subst p; norm_num [weight3967]
    by_cases h127 : p = 127
    · subst p; exact (hn127 hp).elim
    by_cases h223 : p = 223
    · subst p; norm_num [weight3967]
    by_cases h607 : p = 607
    · subst p; norm_num [weight3967]
    by_cases h4111 : p = 4111
    · subst p; exact (hn4111 hp).elim
    by_cases h8191 : p = 8191
    · subst p; norm_num [weight3967]
    by_cases h16381 : p = 16381
    · subst p; norm_num [weight3967]
    by_cases h16447 : p = 16447
    · subst p; norm_num [weight3967]
    by_cases h19423 : p = 19423
    · subst p; norm_num [weight3967]
    by_cases h37633 : p = 37633
    · subst p; norm_num [weight3967]
    simp only [weight3967, if_neg h3, if_neg h5, if_neg h7, if_neg h19, if_neg h31, if_neg h127, if_neg h223, if_neg h607, if_neg h4111, if_neg h8191, if_neg h16381, if_neg h16447, if_neg h19423, if_neg h37633]
    exact ⟨one_add_le_B (hP _ hp).1.two_le, le_rfl⟩
  refine weighted_bound hP ha he E weight3967 hb ?_ (by norm_num [weight3967]) (by norm_num [weight3967]) (by norm_num [weight3967]) (by norm_num [weight3967]) (by norm_num [weight3967])
  intro p hp c hc hd hmin hne
  by_cases hc19 : c = 19
  · subst c
    have hpv := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.uniq_step_self hP E (by norm_num : Nat.Prime 19) (by decide) (by decide) h607 (by decide) p hp hd
    subst p
    norm_num [weight3967]
  by_cases hc7 : c = 7
  · subst c
    have hpv := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.uniq_step_self hP E (by norm_num : Nat.Prime 7) (by decide) (by decide) h223 (by decide) p hp hd
    subst p
    norm_num [weight3967]
  by_cases hc5 : c = 5
  · subst c
    have hpv := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.uniq_step_self hP E (by norm_num : Nat.Prime 5) (by decide) (by decide) h19 (by decide) p hp hd
    subst p
    norm_num [weight3967]
  by_cases hc3 : c = 3
  · subst c
    have hpv := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.uniq_step_self hP E (by norm_num : Nat.Prime 3) (by decide) (by decide) h5 (by decide) p hp hd
    subst p
    norm_num [weight3967]
  by_cases hc127 : c = 127
  · exact (hn127 (hc127 ▸ hc)).elim
  by_cases hc4111 : c = 4111
  · exact (hn4111 (hc4111 ▸ hc)).elim
  by_cases hc607 : c = 607
  · subst c
    by_cases hx19423 : p = 19423
    · subst p; norm_num [weight3967]
    have hnot : p ∉ ([19423, 4111, 3967] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hx19423, fun h => hn4111 (h ▸ hp), fun h => ht (h ▸ hp)⟩
    have hcut : 500000 ≤ p := locate hP E h257 [19423, 4111, 3967] [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 43, 53, 79, 89, 97, 179, 191, 241, 283, 367, 373] [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 73, 79, 83, 89, 97, 101, 103, 107, 109, 127, 131, 151, 163, 167, 173, 181, 193, 229, 241, 251, 257, 277, 281, 349, 383, 433, 463, 521, 541, 599] ht hn4111 hlo
      (by norm_num : Nat.Prime 607) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hp hd hmin hnot
    have hB := (hb p hp).2.trans (B_anti (by decide : 2 ≤ 500000) hcut)
    exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℚ) ≤ 1 + 1 / 607)).trans (by norm_num [weight3967])
  by_cases hc19423 : c = 19423
  · subst c
    have hnot : p ∉ ([4111, 3967] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => hn4111 (h ▸ hp), fun h => ht (h ▸ hp)⟩
    have hcut : 155383 ≤ p := locate hP E h257 [4111, 3967] [3] [3, 5] ht hn4111 hlo
      (by norm_num : Nat.Prime 19423) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hp hd hmin hnot
    have hB := (hb p hp).2.trans (B_anti (by decide : 2 ≤ 155383) hcut)
    exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℚ) ≤ 1 + 1 / 19423)).trans (by norm_num [weight3967])
  by_cases hc223 : c = 223
  · subst c
    have hnot : p ∉ ([4111, 3967] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => hn4111 (h ▸ hp), fun h => ht (h ▸ hp)⟩
    have hcut : 500000 ≤ p := locate hP E h257 [4111, 3967] [3, 5, 7, 11, 13, 17, 19, 23, 29, 37, 41, 43, 59, 67, 71, 97, 107, 137, 151, 163, 179, 191, 193, 197, 241, 269, 277, 311, 313, 337, 347, 349, 373, 457, 461, 487, 499, 643, 709, 859, 1093, 1117] [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 227, 229, 233, 239, 241, 251, 263, 269, 271, 277, 281, 293, 311, 313, 317, 331, 337, 347, 349, 359, 367, 373, 383, 401, 409, 419, 439, 449, 461, 463, 479, 547, 601, 613, 619, 641, 653] ht hn4111 hlo
      (by norm_num : Nat.Prime 223) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hp hd hmin hnot
    have hB := (hb p hp).2.trans (B_anti (by decide : 2 ≤ 500000) hcut)
    exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℚ) ≤ 1 + 1 / 223)).trans (by norm_num [weight3967])
  by_cases hc31 : c = 31
  · subst c
    by_cases hx37633 : p = 37633
    · subst p; norm_num [weight3967]
    have hnot : p ∉ ([37633, 4111, 3967] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hx37633, fun h => hn4111 (h ▸ hp), fun h => ht (h ▸ hp)⟩
    have hcut : 63487 ≤ p := locate hP E h257 [37633, 4111, 3967] [3, 5, 7, 11, 13, 17, 19, 23, 37, 43, 47, 53, 67, 71, 107, 109, 113, 127, 137, 139, 151, 157, 163, 167, 181, 229, 251, 263, 281, 331, 379, 383, 409, 461, 499, 571, 619, 691, 739, 757, 991, 997] [3, 5, 7, 11, 13, 17, 19, 23, 29, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 131, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 197, 227, 241] ht hn4111 hlo
      (by norm_num : Nat.Prime 31) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hp hd hmin hnot
    have hB := (hb p hp).2.trans (B_anti (by decide : 2 ≤ 63487) hcut)
    exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℚ) ≤ 1 + 1 / 31)).trans (by norm_num [weight3967])
  by_cases hc37633 : c = 37633
  · subst c
    have hnot : p ∉ ([4111, 3967] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => hn4111 (h ▸ hp), fun h => ht (h ▸ hp)⟩
    have hcut : 500000 ≤ p := locate hP E h257 [4111, 3967] [] [3, 5, 7, 11] ht hn4111 hlo
      (by norm_num : Nat.Prime 37633) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hp hd hmin hnot
    have hB := (hb p hp).2.trans (B_anti (by decide : 2 ≤ 500000) hcut)
    exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℚ) ≤ 1 + 1 / 37633)).trans (by norm_num [weight3967])
  by_cases hc8191 : c = 8191
  · subst c
    by_cases hx16381 : p = 16381
    · subst p; norm_num [weight3967]
    have hnot : p ∉ ([16381, 4111, 3967] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hx16381, fun h => hn4111 (h ▸ hp), fun h => ht (h ▸ hp)⟩
    have hcut : 262111 ≤ p := locate hP E h257 [16381, 4111, 3967] [3, 5] [3, 5, 7, 11, 13, 61, 227] ht hn4111 hlo
      (by norm_num : Nat.Prime 8191) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hp hd hmin hnot
    have hB := (hb p hp).2.trans (B_anti (by decide : 2 ≤ 262111) hcut)
    exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℚ) ≤ 1 + 1 / 8191)).trans (by norm_num [weight3967])
  by_cases hc16381 : c = 16381
  · subst c
    have hnot : p ∉ ([4111, 3967] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => hn4111 (h ▸ hp), fun h => ht (h ▸ hp)⟩
    have hcut : 500000 ≤ p := locate hP E h257 [4111, 3967] [3, 5] [3, 5, 7, 13, 17, 89, 181] ht hn4111 hlo
      (by norm_num : Nat.Prime 16381) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hp hd hmin hnot
    have hB := (hb p hp).2.trans (B_anti (by decide : 2 ≤ 500000) hcut)
    exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℚ) ≤ 1 + 1 / 16381)).trans (by norm_num [weight3967])
  by_cases hc16447 : c = 16447
  · subst c
    have hnot : p ∉ ([4111, 3967] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => hn4111 (h ▸ hp), fun h => ht (h ▸ hp)⟩
    have hcut : 500000 ≤ p := locate hP E h257 [4111, 3967] [3, 7, 13] [3, 5, 7, 11, 13, 23] ht hn4111 hlo
      (by norm_num : Nat.Prime 16447) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hp hd hmin hnot
    have hB := (hb p hp).2.trans (B_anti (by decide : 2 ≤ 500000) hcut)
    exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℚ) ≤ 1 + 1 / 16447)).trans (by norm_num [weight3967])
  exact (hne (by simp only [weight3967, if_neg hc3, if_neg hc5, if_neg hc7, if_neg hc19, if_neg hc31, if_neg hc127, if_neg hc223, if_neg hc607, if_neg hc4111, if_neg hc8191, if_neg hc16381, if_neg hc16447, if_neg hc19423, if_neg hc37633])).elim

set_option maxRecDepth 12000 in
theorem prime_of_cert (p a : ℕ) (L : List ℕ) :
    let power := Nat.binaryRec (motive := fun _ => ℕ) (1 % p)
      (fun b _ t => (if b then a * (t * t) else t * t) % p)
    (decide (1 < p) && (p - 1 == L.prod) && (power (p - 1) == 1) &&
      L.all (fun q => power ((p - 1) / q) != 1)) = true →
    (∀ q ∈ L, q.Prime) → p.Prime := by
  intro power hc hL
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨hp, hprod⟩, hfull⟩, hall⟩ := hc
  have cast_power (n : ℕ) : (power n : ZMod p) = (a : ZMod p) ^ n := by
    induction n using Nat.binaryRec with
    | zero => simp [power, Nat.binaryRec_zero, ZMod.natCast_mod]
    | bit b n ih =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      change (((if b then a * (power n * power n) else power n * power n) % p : ℕ) : ZMod p) =
        (a : ZMod p) ^ (n.bit b)
      rw [ZMod.natCast_mod]
      cases b
      · simp [Nat.bit, two_mul, pow_add, ih]
      · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]
  have power_lt (n : ℕ) : power n < p := by
    induction n using Nat.binaryRec with
    | zero => exact Nat.mod_lt _ (by omega)
    | bit b n _ =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · simpa only [hfull, Nat.cast_one] using (cast_power (p - 1)).symm
  · intro q hq hqd h
    rw [hprod] at hqd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    have hqx' : q = x := (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx
    subst hqx'
    have hcast : (power ((p - 1) / q) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [cast_power, h, Nat.cast_one]
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    exact hall q hx (by simpa only [Nat.mod_eq_of_lt (power_lt _), Nat.mod_eq_of_lt hp] using hmod)

private theorem prime65537 : Nat.Prime 65537 := by
  apply prime_of_cert 65537 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

private theorem prime25601 : Nat.Prime 25601 := by
  apply prime_of_cert 25601 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 5] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

private theorem prime40961 : Nat.Prime 40961 := by
  apply prime_of_cert 40961 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

private theorem prime114689 : Nat.Prime 114689 := by
  apply prime_of_cert 114689 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

private theorem prime319489 : Nat.Prime 319489 := by
  apply prime_of_cert 319489 23 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 13] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

private theorem prime124665857 : Nat.Prime 124665857 := by
  apply prime_of_cert 124665857 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 1087] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

private theorem prime163841 : Nat.Prime 163841 := by
  apply prime_of_cert 163841 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

private theorem prime11272193 : Nat.Prime 11272193 := by
  apply prime_of_cert 11272193 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 43] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

private theorem prime786433 : Nat.Prime 786433 := by
  apply prime_of_cert 786433 10 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

private theorem prime409993217 : Nat.Prime 409993217 := by
  apply prime_of_cert 409993217 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 17, 23] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

private theorem prime26214401 : Nat.Prime 26214401 := by
  apply prime_of_cert 26214401 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 5] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

private theorem prime715128833 : Nat.Prime 715128833 := by
  apply prime_of_cert 715128833 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 11, 31] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

private theorem prime10410262529 : Nat.Prime 10410262529 := by
  apply prime_of_cert 10410262529 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 17, 73] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

private theorem prime2717908993 : Nat.Prime 2717908993 := by
  apply prime_of_cert 2717908993 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

private theorem prime66035122177 : Nat.Prime 66035122177 := by
  apply prime_of_cert 66035122177 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 41] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

private def squareMod (b p : ℕ) : ℕ → ℕ
  | 0 => b % p
  | k+1 => let t := squareMod b p k; t*t % p

private theorem squareMod_correct (b p k : ℕ) : (b^(2^k)) % p = squareMod b p k := by
  induction k with
  | zero => simp [squareMod]
  | succ k ih =>
    rw [pow_succ, pow_mul, pow_two, Nat.mul_mod, ih]
    rfl

private theorem component_factor {p k : ℕ} (cert : (1%p + squareMod 257 p k)%p = 0) :
    p ∣ 1 + 257^(2^k) := by
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, squareMod_correct]
  exact cert

/-- A Fermat component with a forbidden small prime in its supplier chain cannot occur. -/
theorem restrict_exponent {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+257^e)*∏ p ∈ P, (p+1) = 2^(a+1)*257^e*∏ p ∈ P, p) (he : e % 32 = 0)
    (hm5 : 5 ∈ P)
    (hgap : ∀ q ∈ P, q ∉ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) → 2223 ≤ q) :
    e % 1024 = 0 ∧ ∀ k ∈ ({11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 24, 28} : Finset ℕ), e % (2 * 2^k) ≠ 2^k := by
  obtain ⟨reach, _, unique, _, _, _, fromCore, _⟩ := facts hP (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.only_core_prime (e := e)) E
  have get (k p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hpz : p ≠ 257)
      (test : (1%p + squareMod 257 p k)%p = 0) (hm : e % (2 * 2^k) = 2^k) : p ∈ P :=
    fromCore p hp hp2 (by simpa using hpz) ((component_factor test).trans
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul hm))
  have h5 : e % (2*2^5) ≠ 2^5 := by
    intro hm
    have hp := get 5 65537 prime65537 (by decide) (by decide) (by decide +kernel) hm
    have hr := reach 11 (by norm_num) (by decide) (by decide) 65537 hp (by decide)
    exact (by decide : ¬ 2223 ≤ 11) (hgap _ hr (by decide))
  have h6 : e % (2*2^6) ≠ 2^6 := by
    intro hm
    have hp := get 6 769 (by norm_num) (by decide) (by decide) (by decide +kernel) hm
    exact (by decide : ¬ 2223 ≤ 769) (hgap _ hp (by decide))
  have h7 : e % (2*2^7) ≠ 2^7 := by
    intro hm
    have hp := get 7 7681 (by norm_num) (by decide) (by decide) (by decide +kernel) hm
    have hr := reach 23 (by norm_num) (by decide) (by decide) 7681 hp (by decide)
    exact (by decide : ¬ 2223 ≤ 23) (hgap _ hr (by decide))
  have h8 : e % (2*2^8) ≠ 2^8 := by
    intro hm
    have hp := get 8 25601 prime25601 (by decide) (by decide) (by decide +kernel) hm
    have hr := reach 17 (by norm_num) (by decide) (by decide) 25601 hp (by decide)
    exact (by decide : ¬ 2223 ≤ 17) (hgap _ hr (by decide))
  have h9 : e % (2*2^9) ≠ 2^9 := by
    intro hm
    have hp := get 9 40961 prime40961 (by decide) (by decide) (by decide +kernel) hm
    exact (by decide : (40961 : ℕ) ≠ 5) (unique 3 (by norm_num) (by decide) (by decide) 40961 hp 5 hm5 (by decide) (by decide))
  have h11 : e % (2*2^11) ≠ 2^11 := by
    intro hm
    have hp := get 11 114689 prime114689 (by decide) (by decide) (by decide +kernel) hm
    exact (by decide : (114689 : ℕ) ≠ 5) (unique 3 (by norm_num) (by decide) (by decide) 114689 hp 5 hm5 (by decide) (by decide))
  have h12 : e % (2*2^12) ≠ 2^12 := by
    intro hm
    have hp := get 12 319489 prime319489 (by decide) (by decide) (by decide +kernel) hm
    have hr := reach 43 (by norm_num) (by decide) (by decide) 319489 hp (by decide)
    exact (by decide : ¬ 2223 ≤ 43) (hgap _ hr (by decide))
  have h13 : e % (2*2^13) ≠ 2^13 := by
    intro hm
    have hp := get 13 124665857 prime124665857 (by decide) (by decide) (by decide +kernel) hm
    have hr := reach 43 (by norm_num) (by decide) (by decide) 124665857 hp (by decide)
    exact (by decide : ¬ 2223 ≤ 43) (hgap _ hr (by decide))
  have h14 : e % (2*2^14) ≠ 2^14 := by
    intro hm
    have hp := get 14 163841 prime163841 (by decide) (by decide) (by decide +kernel) hm
    have hr := reach 47 (by norm_num) (by decide) (by decide) 163841 hp (by decide)
    exact (by decide : ¬ 2223 ≤ 47) (hgap _ hr (by decide))
  have h15 : e % (2*2^15) ≠ 2^15 := by
    intro hm
    have hp := get 15 11272193 prime11272193 (by decide) (by decide) (by decide +kernel) hm
    have hr := reach 79 (by norm_num) (by decide) (by decide) 11272193 hp (by decide)
    exact (by decide : ¬ 2223 ≤ 79) (hgap _ hr (by decide))
  have h16 : e % (2*2^16) ≠ 2^16 := by
    intro hm
    have hp := get 16 786433 prime786433 (by decide) (by decide) (by decide +kernel) hm
    have hr := reach 11 (by norm_num) (by decide) (by decide) 786433 hp (by decide)
    exact (by decide : ¬ 2223 ≤ 11) (hgap _ hr (by decide))
  have h17 : e % (2*2^17) ≠ 2^17 := by
    intro hm
    have hp := get 17 409993217 prime409993217 (by decide) (by decide) (by decide +kernel) hm
    have hr := reach 43 (by norm_num) (by decide) (by decide) 409993217 hp (by decide)
    exact (by decide : ¬ 2223 ≤ 43) (hgap _ hr (by decide))
  have h18 : e % (2*2^18) ≠ 2^18 := by
    intro hm
    have hp := get 18 26214401 prime26214401 (by decide) (by decide) (by decide +kernel) hm
    have hr := reach 137 (by norm_num) (by decide) (by decide) 26214401 hp (by decide)
    exact (by decide : ¬ 2223 ≤ 137) (hgap _ hr (by decide))
  have h20 : e % (2*2^20) ≠ 2^20 := by
    intro hm
    have hp := get 20 715128833 prime715128833 (by decide) (by decide) (by decide +kernel) hm
    have hr := reach 17 (by norm_num) (by decide) (by decide) 715128833 hp (by decide)
    exact (by decide : ¬ 2223 ≤ 17) (hgap _ hr (by decide))
  have h21 : e % (2*2^21) ≠ 2^21 := by
    intro hm
    have hp := get 21 10410262529 prime10410262529 (by decide) (by decide) (by decide +kernel) hm
    have hr := reach 23 (by norm_num) (by decide) (by decide) 10410262529 hp (by decide)
    exact (by decide : ¬ 2223 ≤ 23) (hgap _ hr (by decide))
  have h24 : e % (2*2^24) ≠ 2^24 := by
    intro hm
    have hp := get 24 2717908993 prime2717908993 (by decide) (by decide) (by decide +kernel) hm
    have hr := reach 281 (by norm_num) (by decide) (by decide) 2717908993 hp (by decide)
    exact (by decide : ¬ 2223 ≤ 281) (hgap _ hr (by decide))
  have h28 : e % (2*2^28) ≠ 2^28 := by
    intro hm
    have hp := get 28 66035122177 prime66035122177 (by decide) (by decide) (by decide +kernel) hm
    have hr := reach 613 (by norm_num) (by decide) (by decide) 66035122177 hp (by decide)
    exact (by decide : ¬ 2223 ≤ 613) (hgap _ hr (by decide))
  constructor
  · clear * - he h5 h6 h7 h8 h9
    norm_num at h5 h6 h7 h8 h9
    omega
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private theorem gap2223 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+257^e)*∏ p ∈ P, (p+1) = 2^(a+1)*257^e*∏ p ∈ P, p) (hs : ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) ⊆ P) :
    ∀ q ∈ P, q ∉ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) → 2223 ≤ q := by
  intro q hq hqS
  exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.min_outside_subset hP E hs
    (R := 8388608/4196191) (by decide +kernel) (by norm_num) (by decide) (by norm_num)
    hq hqS

private theorem gap5057 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+257^e)*∏ p ∈ P, (p+1) = 2^(a+1)*257^e*∏ p ∈ P, p) (hs : ({3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ) ⊆ P) :
    ∀ q ∈ P, q ∉ ({3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ) → 5057 ≤ q := by
  intro q hq hqS
  exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.min_outside_subset hP E hs
    (R := 1073741824/536977087) (by decide +kernel) (by norm_num) (by decide) (by norm_num)
    hq hqS

private theorem gap4841 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+257^e)*∏ p ∈ P, (p+1) = 2^(a+1)*257^e*∏ p ∈ P, p) (hs : ({3, 5, 7, 19, 31, 223, 607, 4111} : Finset ℕ) ⊆ P) :
    ∀ q ∈ P, q ∉ ({3, 5, 7, 19, 31, 223, 607, 4111} : Finset ℕ) → 4841 ≤ q := by
  intro q hq hqS
  exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.min_outside_subset hP E hs
    (R := 34493956096/17250541201) (by decide +kernel) (by norm_num) (by decide) (by norm_num)
    hq hqS

/-- The disjoint case supplied by 3967. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 1024 = 0 →
    (∀ k ∈ ({11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 24, 28} : Finset ℕ), n.factorization 257 % (2 * 2^k) ≠ 2^k) →
    padicValNat 2 n % 16 = 8 → 24 ≤ padicValNat 2 n →
    5 ∣ n → 19 ∣ n → 7 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    3967 ∣ n → ¬ 4111 ∣ n →
    (∀ r : ℕ, r.Prime → r ∣ n → r ∈ ({2, 257, 3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ) ∨ 5057 ≤ r) →
    padicValNat 2 n ≤ A

/-- The disjoint case supplied by 4111. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 1024 = 0 →
    (∀ k ∈ ({11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 24, 28} : Finset ℕ), n.factorization 257 % (2 * 2^k) ≠ 2^k) →
    padicValNat 2 n % 16 = 8 → 24 ≤ padicValNat 2 n →
    5 ∣ n → 19 ∣ n → 7 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    4111 ∣ n → ¬ 3967 ∣ n →
    (∀ r : ℕ, r.Prime → r ∣ n → r ∈ ({2, 257, 3, 5, 7, 19, 31, 223, 607, 4111} : Finset ℕ) ∨ 4841 ≤ r) →
    padicValNat 2 n ≤ A

set_option maxHeartbeats 2800000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max 23 (max A B), ?_⟩
  intro n h hS he32 ha16 dvd5 dvd19 dvd7 dvd31 dvd223 dvd607
  by_cases ha : 24 ≤ padicValNat 2 n
  · have hz : Nat.Prime 257 := by norm_num
    obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
    have hzpf : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
    have he2 : 2 ≤ n.factorization 257 :=
      (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 257).mpr rfl).2.2
    obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
    rw [Nat.factorization_def n Nat.prime_two] at E
    have h257 : 257 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ)) := by
      simp
    have mem_of_dvd {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq257 : q ≠ 257) (hd : q ∣ n) :
        q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ)) :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hq, hd, h.2.ne'⟩⟩,
          by simpa using hq257⟩
    have dvd_of_mem {q : ℕ}
        (hqP : q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ))) : q ∣ n :=
      Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hqP).1)
    have h5P := mem_of_dvd (by norm_num) (by decide) (by decide) dvd5
    have h19P := mem_of_dvd (by norm_num) (by decide) (by decide) dvd19
    have h3P : 3 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ)) :=
      (facts hP (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.only_core_prime (e := n.factorization 257)) E).1
        3 Nat.prime_three (by decide) (by decide) 5 h5P (by decide)
    have h7P := mem_of_dvd (by norm_num) (by decide) (by decide) dvd7
    have h31P := mem_of_dvd (by norm_num) (by decide) (by decide) dvd31
    have h223P := mem_of_dvd (by norm_num) (by decide) (by decide) dvd223
    have h607P := mem_of_dvd (by norm_num) (by decide) (by decide) dvd607
    have lo2223 := gap2223 hP E (by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
    obtain ⟨he1024, heval⟩ := restrict_exponent hP E he32 h5P lo2223
    have he4 : 4 ≤ n.factorization 257 := by clear * - he2 he32; omega
    by_cases hd3967 : 3967 ∣ n
    · have h3967P := mem_of_dvd (by norm_num) (by decide) (by decide) hd3967
      have lo5057 := gap5057 hP E (by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      have hn4111 : ¬ 4111 ∣ n := fun hd => by
        have hp := mem_of_dvd (by norm_num) (by decide) (by decide) hd
        exact (by decide : ¬ 5057 ≤ 4111) (lo5057 _ hp (by decide))
      have hgap : ∀ q : ℕ, q.Prime → q ∣ n → q ∈ ({2, 257, 3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ) ∨ 5057 ≤ q := by
        intro q hq hqn
        by_cases hx : q ∈ ({2, 257, 3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ)
        · exact Or.inl hx
        · right
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
          apply lo5057 q (mem_of_dvd hq hx.1 hx.2.1 hqn)
          simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hx.2.2
      exact (hA n h hS he1024 heval ha16 ha dvd5 dvd19 dvd7 dvd31 dvd223 dvd607
        hd3967 hn4111 hgap).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · have hn3967P : 3967 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ)) := fun hx => hd3967 (dvd_of_mem hx)
      have h4111P : 4111 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ)) := by
        by_contra hn
        exact excludes3967 hP E h257 ha he4 hn hn3967P lo2223 h5P h19P h223P h607P
      have lo4841 := gap4841 hP E (by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      have hgap : ∀ q : ℕ, q.Prime → q ∣ n → q ∈ ({2, 257, 3, 5, 7, 19, 31, 223, 607, 4111} : Finset ℕ) ∨ 4841 ≤ q := by
        intro q hq hqn
        by_cases hx : q ∈ ({2, 257, 3, 5, 7, 19, 31, 223, 607, 4111} : Finset ℕ)
        · exact Or.inl hx
        · right
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
          apply lo4841 q (mem_of_dvd hq hx.1 hx.2.1 hqn)
          simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hx.2.2
      exact (hB n h hS he1024 heval ha16 ha dvd5 dvd19 dvd7 dvd31 dvd223 dvd607
        (dvd_of_mem h4111P) hd3967 hgap).trans
        ((le_max_right _ _).trans (le_max_right _ _))
  · exact (Nat.le_of_lt_succ (Nat.lt_of_not_ge ha)).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
