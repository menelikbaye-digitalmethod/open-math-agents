import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1

/-! Sharper supplier bounds in the 257 branch with 607 absent. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one master_gen zleaf_bound fiber_bound mersenne_small
   two_pow_of_no_odd_prime two_pow_mul_pow_of_odd_primes_eq one_add_le_B B_anti B_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (balance_q)

open private OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.only_core_prime OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.mersenne_tight OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.min_outside_subset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.uniq_step_self OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.sup_ge from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1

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
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (ha : 24 ≤ a) (he : 2 ≤ e)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p)
    (β : ℕ → ℚ)
    (hβ : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hstep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ p + 1 → c ≤ r) →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (hbase : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (h8191pos : 1 ≤ β 8191) (h4111 : 1 ≤ β 4111) (h16447 : 1 ≤ β 16447)
    (hnum : (1 + 1 / (2 : ℚ) ^ 24) * (((1 + (257 : ℕ) ^ 2 : ℕ) : ℚ) / ((257 ^ 2 : ℕ) : ℚ)) *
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
      ((1 + (257 : ℕ) ^ 2 : ℕ) : ℚ) / ((257 ^ 2 : ℕ) : ℚ) := by
    have hle : (257 : ℕ) ^ 2 ≤ 257 ^ e := Nat.pow_le_pow_right (by norm_num) he
    have hle' : (257 : ℚ) ^ 2 ≤ (257 : ℚ) ^ e := by exact_mod_cast hle
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith
  have hfac : (1 + 1 / (2 : ℚ) ^ a) * (((1 + (257 : ℕ) ^ e : ℕ) : ℚ) / ((257 ^ e : ℕ) : ℚ)) ≤
      (1 + 1 / (2 : ℚ) ^ 24) * (((1 + (257 : ℕ) ^ 2 : ℕ) : ℚ) / ((257 ^ 2 : ℕ) : ℚ)) :=
    mul_le_mul h2pow hzpow (by positivity) (by positivity)
  have hL0 : 0 ≤ ∏ x ∈ L, β x := Finset.prod_nonneg fun x hx => (hpos x hx).le
  have htot : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 24) * (((1 + (257 : ℕ) ^ 2 : ℕ) : ℚ) / ((257 ^ 2 : ℕ) : ℚ)) *
      ((β 3 * β 7 * β 31 * β 127 * (β 8191 * (32768 / 32767))) *
        ((66049 / 66046 : ℚ) * (β 4111 * β 16447) * (131584 / 131582))) :=
    hprod.trans (mul_le_mul hfac hprod' hL0 (by positivity))
  linarith

/-- Certify a finite search among p = 2ck − 1 by a divisor of p or a forbidden divisor of p+1. -/
private theorem locate {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+257^e)*∏ p ∈ P, (p+1) = 2^(a+1)*257^e*∏ p ∈ P, p) (h257 : 257 ∉ P) {c M t : ℕ} (allowed bad comp : List ℕ)
    (ht : t ∉ P) (hn607 : 607 ∉ P) (hlo : ∀ p ∈ P, p ∉ ({3, 5, 7, 19, 31, 223} : Finset ℕ) → 477 ≤ p)
    (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ≠ 257)
    (hcS : ∀ s ∈ ({3, 5, 7, 19, 31, 223} : Finset ℕ), ¬ c ∣ s+1)
    (hb : ∀ r ∈ bad, r.Prime ∧ r ≠ 2 ∧ r ≠ 257 ∧
      (r < c ∨ (r < 477 ∧ r ∉ ({3, 5, 7, 19, 31, 223} : Finset ℕ)) ∨ r = 607 ∨ r = t))
    (check : ∀ k : Fin (M / (2*c)+1), let p := 2*c*k.val-1
      k.val ≠ 0 → 477 ≤ p → p < M → p ∉ allowed → p ≠ 257 → ¬ c*c ∣ p+1 →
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
  · exact hn607 (h ▸ hrP)
  · exact ht (h ▸ hrP)

private def weight991 (p : ℕ) : ℚ :=
  if p = 3 then 16448 / 9765 else
  if p = 5 then 4112 / 3255 else
  if p = 7 then 256002048 / 222873217 else
  if p = 19 then 2056 / 1953 else
  if p = 31 then 2048 / 1983 else
  if p = 127 then 1 / 1 else
  if p = 223 then 32000256 / 31839031 else
  if p = 1783 then 223001784 / 222873217 else
  if p = 4111 then 1028008224 / 1027616779 else
  if p = 8221 then 1027758222 / 1027616779 else
  if p = 16447 then 2056016448 / 2055858553 else
  ((p : ℚ)+1)/((p : ℚ)-1)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2400000 in
private theorem excludes991 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+257^e)*∏ p ∈ P, (p+1) = 2^(a+1)*257^e*∏ p ∈ P, p) (h257 : 257 ∉ P)
    (ha : 24 ≤ a) (he : 2 ≤ e) (hn607 : 607 ∉ P) (ht : 991 ∉ P)
    (hlo : ∀ p ∈ P, p ∉ ({3, 5, 7, 19, 31, 223} : Finset ℕ) → 477 ≤ p)
    (h5 : 5 ∈ P) (h19 : 19 ∈ P) (h223 : 223 ∈ P) : False := by
  have hn127 : 127 ∉ P := fun h => by have hh := hlo 127 h (by decide); omega
  have hb : ∀ p ∈ P, 1 + 1/(p : ℚ) ≤ weight991 p ∧ weight991 p ≤ ((p : ℚ)+1)/((p : ℚ)-1) := by
    intro p hp
    by_cases h3 : p = 3
    · subst p; norm_num [weight991]
    by_cases h5 : p = 5
    · subst p; norm_num [weight991]
    by_cases h7 : p = 7
    · subst p; norm_num [weight991]
    by_cases h19 : p = 19
    · subst p; norm_num [weight991]
    by_cases h31 : p = 31
    · subst p; norm_num [weight991]
    by_cases h127 : p = 127
    · subst p; exact (hn127 hp).elim
    by_cases h223 : p = 223
    · subst p; norm_num [weight991]
    by_cases h1783 : p = 1783
    · subst p; norm_num [weight991]
    by_cases h4111 : p = 4111
    · subst p; norm_num [weight991]
    by_cases h8221 : p = 8221
    · subst p; norm_num [weight991]
    by_cases h16447 : p = 16447
    · subst p; norm_num [weight991]
    simp only [weight991, if_neg h3, if_neg h5, if_neg h7, if_neg h19, if_neg h31, if_neg h127, if_neg h223, if_neg h1783, if_neg h4111, if_neg h8221, if_neg h16447]
    exact ⟨one_add_le_B (hP _ hp).1.two_le, le_rfl⟩
  refine weighted_bound hP ha he E weight991 hb ?_ (by norm_num [weight991]) (by norm_num [weight991]) (by norm_num [weight991]) (by norm_num [weight991]) (by norm_num [weight991])
  intro p hp c hc hd hmin hne
  by_cases hc7 : c = 7
  · subst c
    have hpv := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.uniq_step_self hP E (by norm_num : Nat.Prime 7) (by decide) (by decide) h223 (by decide) p hp hd
    subst p
    norm_num [weight991]
  by_cases hc5 : c = 5
  · subst c
    have hpv := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.uniq_step_self hP E (by norm_num : Nat.Prime 5) (by decide) (by decide) h19 (by decide) p hp hd
    subst p
    norm_num [weight991]
  by_cases hc3 : c = 3
  · subst c
    have hpv := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.uniq_step_self hP E (by norm_num : Nat.Prime 3) (by decide) (by decide) h5 (by decide) p hp hd
    subst p
    norm_num [weight991]
  by_cases hc127 : c = 127
  · exact (hn127 (hc127 ▸ hc)).elim
  by_cases hc19 : c = 19
  · subst c
    have hnot : p ∉ ([607, 991] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => hn607 (h ▸ hp), fun h => ht (h ▸ hp)⟩
    have hcut : 19531 ≤ p := locate hP E h257 [607, 991] [3, 5, 7, 11, 13, 17, 23, 29, 37, 47, 53, 59, 79, 89, 109, 139, 151, 173, 193, 199, 211, 233, 241, 283, 331, 373, 379, 409, 433] [3, 5, 7, 11, 13, 17, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 107, 109, 127] ht hn607 hlo
      (by norm_num : Nat.Prime 19) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hp hd hmin hnot
    have hB := (hb p hp).2.trans (B_anti (by decide : 2 ≤ 19531) hcut)
    exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℚ) ≤ 1 + 1 / 19)).trans (by norm_num [weight991])
  by_cases hc223 : c = 223
  · subst c
    by_cases hx1783 : p = 1783
    · subst p; norm_num [weight991]
    have hnot : p ∉ ([1783, 607, 991] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hx1783, fun h => hn607 (h ▸ hp), fun h => ht (h ▸ hp)⟩
    have hcut : 125000 ≤ p := locate hP E h257 [1783, 607, 991] [3, 5, 7, 11, 13, 29, 41, 59, 67, 71, 97, 107, 137, 193] [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 101, 103, 109, 127, 137, 139, 149, 163, 167, 173, 179, 193, 233, 313] ht hn607 hlo
      (by norm_num : Nat.Prime 223) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hp hd hmin hnot
    have hB := (hb p hp).2.trans (B_anti (by decide : 2 ≤ 125000) hcut)
    exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℚ) ≤ 1 + 1 / 223)).trans (by norm_num [weight991])
  by_cases hc31 : c = 31
  · subst c
    have hnot : p ∉ ([607, 991] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => hn607 (h ▸ hp), fun h => ht (h ▸ hp)⟩
    have hcut : 3967 ≤ p := locate hP E h257 [607, 991] [3, 5, 7, 23, 37] [3, 5, 7, 11, 19, 23, 29, 37] ht hn607 hlo
      (by norm_num : Nat.Prime 31) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hp hd hmin hnot
    have hB := (hb p hp).2.trans (B_anti (by decide : 2 ≤ 3967) hcut)
    exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℚ) ≤ 1 + 1 / 31)).trans (by norm_num [weight991])
  by_cases hc4111 : c = 4111
  · subst c
    by_cases hx8221 : p = 8221
    · subst p; norm_num [weight991]
    have hnot : p ∉ ([8221, 607, 991] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hx8221, fun h => hn607 (h ▸ hp), fun h => ht (h ▸ hp)⟩
    have hcut : 32887 ≤ p := locate hP E h257 [8221, 607, 991] [] [3, 5] ht hn607 hlo
      (by norm_num : Nat.Prime 4111) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hp hd hmin hnot
    have hB := (hb p hp).2.trans (B_anti (by decide : 2 ≤ 32887) hcut)
    exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℚ) ≤ 1 + 1 / 4111)).trans (by norm_num [weight991])
  by_cases hc8221 : c = 8221
  · subst c
    have hnot : p ∉ ([607, 991] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => hn607 (h ▸ hp), fun h => ht (h ▸ hp)⟩
    have hcut : 125000 ≤ p := locate hP E h257 [607, 991] [] [3, 5, 7, 11, 13, 41] ht hn607 hlo
      (by norm_num : Nat.Prime 8221) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hp hd hmin hnot
    have hB := (hb p hp).2.trans (B_anti (by decide : 2 ≤ 125000) hcut)
    exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℚ) ≤ 1 + 1 / 8221)).trans (by norm_num [weight991])
  by_cases hc16447 : c = 16447
  · subst c
    have hnot : p ∉ ([607, 991] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => hn607 (h ▸ hp), fun h => ht (h ▸ hp)⟩
    have hcut : 125000 ≤ p := locate hP E h257 [607, 991] [] [3, 7, 11] ht hn607 hlo
      (by norm_num : Nat.Prime 16447) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hp hd hmin hnot
    have hB := (hb p hp).2.trans (B_anti (by decide : 2 ≤ 125000) hcut)
    exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℚ) ≤ 1 + 1 / 16447)).trans (by norm_num [weight991])
  by_cases hc1783 : c = 1783
  · subst c
    have hnot : p ∉ ([607, 991] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => hn607 (h ▸ hp), fun h => ht (h ▸ hp)⟩
    have hcut : 125000 ≤ p := locate hP E h257 [607, 991] [3] [3, 5, 7, 11, 13, 17, 19, 23, 59, 67, 89, 109, 151, 263] ht hn607 hlo
      (by norm_num : Nat.Prime 1783) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hp hd hmin hnot
    have hB := (hb p hp).2.trans (B_anti (by decide : 2 ≤ 125000) hcut)
    exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℚ) ≤ 1 + 1 / 1783)).trans (by norm_num [weight991])
  exact (hne (by simp only [weight991, if_neg hc3, if_neg hc5, if_neg hc7, if_neg hc19, if_neg hc31, if_neg hc127, if_neg hc223, if_neg hc1783, if_neg hc4111, if_neg hc8221, if_neg hc16447])).elim

private def weight1783 (p : ℕ) : ℚ :=
  if p = 3 then 16448 / 9765 else
  if p = 5 then 4112 / 3255 else
  if p = 7 then 32000256 / 27874777 else
  if p = 19 then 2056 / 1953 else
  if p = 31 then 1024008192 / 990867073 else
  if p = 127 then 1 / 1 else
  if p = 223 then 4000032 / 3982111 else
  if p = 991 then 992007936 / 990867073 else
  if p = 4111 then 1028008224 / 1027616779 else
  if p = 7927 then 991007928 / 990867073 else
  if p = 8221 then 1027758222 / 1027616779 else
  if p = 16447 then 2056016448 / 2055858553 else
  ((p : ℚ)+1)/((p : ℚ)-1)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2400000 in
private theorem excludes1783 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+257^e)*∏ p ∈ P, (p+1) = 2^(a+1)*257^e*∏ p ∈ P, p) (h257 : 257 ∉ P)
    (ha : 24 ≤ a) (he : 2 ≤ e) (hn607 : 607 ∉ P) (ht : 1783 ∉ P)
    (hlo : ∀ p ∈ P, p ∉ ({3, 5, 7, 19, 31, 223} : Finset ℕ) → 477 ≤ p)
    (h5 : 5 ∈ P) (h19 : 19 ∈ P) (h223 : 223 ∈ P) : False := by
  have hn127 : 127 ∉ P := fun h => by have hh := hlo 127 h (by decide); omega
  have hb : ∀ p ∈ P, 1 + 1/(p : ℚ) ≤ weight1783 p ∧ weight1783 p ≤ ((p : ℚ)+1)/((p : ℚ)-1) := by
    intro p hp
    by_cases h3 : p = 3
    · subst p; norm_num [weight1783]
    by_cases h5 : p = 5
    · subst p; norm_num [weight1783]
    by_cases h7 : p = 7
    · subst p; norm_num [weight1783]
    by_cases h19 : p = 19
    · subst p; norm_num [weight1783]
    by_cases h31 : p = 31
    · subst p; norm_num [weight1783]
    by_cases h127 : p = 127
    · subst p; exact (hn127 hp).elim
    by_cases h223 : p = 223
    · subst p; norm_num [weight1783]
    by_cases h991 : p = 991
    · subst p; norm_num [weight1783]
    by_cases h4111 : p = 4111
    · subst p; norm_num [weight1783]
    by_cases h7927 : p = 7927
    · subst p; norm_num [weight1783]
    by_cases h8221 : p = 8221
    · subst p; norm_num [weight1783]
    by_cases h16447 : p = 16447
    · subst p; norm_num [weight1783]
    simp only [weight1783, if_neg h3, if_neg h5, if_neg h7, if_neg h19, if_neg h31, if_neg h127, if_neg h223, if_neg h991, if_neg h4111, if_neg h7927, if_neg h8221, if_neg h16447]
    exact ⟨one_add_le_B (hP _ hp).1.two_le, le_rfl⟩
  refine weighted_bound hP ha he E weight1783 hb ?_ (by norm_num [weight1783]) (by norm_num [weight1783]) (by norm_num [weight1783]) (by norm_num [weight1783]) (by norm_num [weight1783])
  intro p hp c hc hd hmin hne
  by_cases hc7 : c = 7
  · subst c
    have hpv := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.uniq_step_self hP E (by norm_num : Nat.Prime 7) (by decide) (by decide) h223 (by decide) p hp hd
    subst p
    norm_num [weight1783]
  by_cases hc5 : c = 5
  · subst c
    have hpv := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.uniq_step_self hP E (by norm_num : Nat.Prime 5) (by decide) (by decide) h19 (by decide) p hp hd
    subst p
    norm_num [weight1783]
  by_cases hc3 : c = 3
  · subst c
    have hpv := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.uniq_step_self hP E (by norm_num : Nat.Prime 3) (by decide) (by decide) h5 (by decide) p hp hd
    subst p
    norm_num [weight1783]
  by_cases hc127 : c = 127
  · exact (hn127 (hc127 ▸ hc)).elim
  by_cases hc19 : c = 19
  · subst c
    have hnot : p ∉ ([607, 1783] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => hn607 (h ▸ hp), fun h => ht (h ▸ hp)⟩
    have hcut : 19531 ≤ p := locate hP E h257 [607, 1783] [3, 5, 7, 11, 13, 17, 23, 29, 37, 47, 53, 59, 79, 89, 109, 139, 151, 173, 193, 199, 211, 233, 241, 283, 331, 373, 379, 409, 433] [3, 5, 7, 11, 13, 17, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 107, 109, 127] ht hn607 hlo
      (by norm_num : Nat.Prime 19) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hp hd hmin hnot
    have hB := (hb p hp).2.trans (B_anti (by decide : 2 ≤ 19531) hcut)
    exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℚ) ≤ 1 + 1 / 19)).trans (by norm_num [weight1783])
  by_cases hc223 : c = 223
  · subst c
    have hnot : p ∉ ([607, 1783] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => hn607 (h ▸ hp), fun h => ht (h ▸ hp)⟩
    have hcut : 125000 ≤ p := locate hP E h257 [607, 1783] [3, 5, 7, 11, 13, 29, 41, 59, 67, 71, 97, 107, 137, 193] [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 101, 103, 109, 127, 137, 139, 149, 163, 167, 173, 179, 193, 233, 313] ht hn607 hlo
      (by norm_num : Nat.Prime 223) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hp hd hmin hnot
    have hB := (hb p hp).2.trans (B_anti (by decide : 2 ≤ 125000) hcut)
    exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℚ) ≤ 1 + 1 / 223)).trans (by norm_num [weight1783])
  by_cases hc31 : c = 31
  · subst c
    by_cases hx991 : p = 991
    · subst p; norm_num [weight1783]
    have hnot : p ∉ ([991, 607, 1783] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hx991, fun h => hn607 (h ▸ hp), fun h => ht (h ▸ hp)⟩
    have hcut : 3967 ≤ p := locate hP E h257 [991, 607, 1783] [3, 5, 7, 23, 37] [3, 5, 7, 11, 19, 23, 29, 37] ht hn607 hlo
      (by norm_num : Nat.Prime 31) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hp hd hmin hnot
    have hB := (hb p hp).2.trans (B_anti (by decide : 2 ≤ 3967) hcut)
    exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℚ) ≤ 1 + 1 / 31)).trans (by norm_num [weight1783])
  by_cases hc4111 : c = 4111
  · subst c
    by_cases hx8221 : p = 8221
    · subst p; norm_num [weight1783]
    have hnot : p ∉ ([8221, 607, 1783] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hx8221, fun h => hn607 (h ▸ hp), fun h => ht (h ▸ hp)⟩
    have hcut : 32887 ≤ p := locate hP E h257 [8221, 607, 1783] [] [3, 5] ht hn607 hlo
      (by norm_num : Nat.Prime 4111) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hp hd hmin hnot
    have hB := (hb p hp).2.trans (B_anti (by decide : 2 ≤ 32887) hcut)
    exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℚ) ≤ 1 + 1 / 4111)).trans (by norm_num [weight1783])
  by_cases hc8221 : c = 8221
  · subst c
    have hnot : p ∉ ([607, 1783] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => hn607 (h ▸ hp), fun h => ht (h ▸ hp)⟩
    have hcut : 125000 ≤ p := locate hP E h257 [607, 1783] [] [3, 5, 7, 11, 13, 41] ht hn607 hlo
      (by norm_num : Nat.Prime 8221) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hp hd hmin hnot
    have hB := (hb p hp).2.trans (B_anti (by decide : 2 ≤ 125000) hcut)
    exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℚ) ≤ 1 + 1 / 8221)).trans (by norm_num [weight1783])
  by_cases hc16447 : c = 16447
  · subst c
    have hnot : p ∉ ([607, 1783] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => hn607 (h ▸ hp), fun h => ht (h ▸ hp)⟩
    have hcut : 125000 ≤ p := locate hP E h257 [607, 1783] [] [3, 7, 11] ht hn607 hlo
      (by norm_num : Nat.Prime 16447) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hp hd hmin hnot
    have hB := (hb p hp).2.trans (B_anti (by decide : 2 ≤ 125000) hcut)
    exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℚ) ≤ 1 + 1 / 16447)).trans (by norm_num [weight1783])
  by_cases hc991 : c = 991
  · subst c
    by_cases hx7927 : p = 7927
    · subst p; norm_num [weight1783]
    have hnot : p ∉ ([7927, 607, 1783] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hx7927, fun h => hn607 (h ▸ hp), fun h => ht (h ▸ hp)⟩
    have hcut : 125000 ≤ p := locate hP E h257 [7927, 607, 1783] [3, 5, 7, 19, 31] [3, 5, 7, 11, 13, 17, 19, 23, 37, 59, 67, 79, 109] ht hn607 hlo
      (by norm_num : Nat.Prime 991) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hp hd hmin hnot
    have hB := (hb p hp).2.trans (B_anti (by decide : 2 ≤ 125000) hcut)
    exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℚ) ≤ 1 + 1 / 991)).trans (by norm_num [weight1783])
  by_cases hc7927 : c = 7927
  · subst c
    have hnot : p ∉ ([607, 1783] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => hn607 (h ▸ hp), fun h => ht (h ▸ hp)⟩
    have hcut : 125000 ≤ p := locate hP E h257 [607, 1783] [7] [3, 5, 7, 83, 199] ht hn607 hlo
      (by norm_num : Nat.Prime 7927) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hp hd hmin hnot
    have hB := (hb p hp).2.trans (B_anti (by decide : 2 ≤ 125000) hcut)
    exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℚ) ≤ 1 + 1 / 7927)).trans (by norm_num [weight1783])
  exact (hne (by simp only [weight1783, if_neg hc3, if_neg hc5, if_neg hc7, if_neg hc19, if_neg hc31, if_neg hc127, if_neg hc223, if_neg hc991, if_neg hc4111, if_neg hc7927, if_neg hc8221, if_neg hc16447])).elim

private def weight7927 (p : ℕ) : ℚ :=
  if p = 3 then 16448 / 9765 else
  if p = 5 then 4112 / 3255 else
  if p = 7 then 256002048 / 222873217 else
  if p = 19 then 2056 / 1953 else
  if p = 31 then 128001024 / 123874009 else
  if p = 127 then 1 / 1 else
  if p = 223 then 32000256 / 31839031 else
  if p = 991 then 124000992 / 123874009 else
  if p = 1783 then 223001784 / 222873217 else
  if p = 4111 then 1 / 1 else
  if p = 8191 then 2048016384 / 2047608619 else
  if p = 16381 then 2047766382 / 2047608619 else
  if p = 16447 then 2056016448 / 2055858553 else
  ((p : ℚ)+1)/((p : ℚ)-1)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2400000 in
private theorem excludes7927 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+257^e)*∏ p ∈ P, (p+1) = 2^(a+1)*257^e*∏ p ∈ P, p) (h257 : 257 ∉ P)
    (ha : 24 ≤ a) (he : 2 ≤ e) (hn607 : 607 ∉ P) (ht : 7927 ∉ P)
    (hlo : ∀ p ∈ P, p ∉ ({3, 5, 7, 19, 31, 223} : Finset ℕ) → 477 ≤ p)
    (h5 : 5 ∈ P) (h19 : 19 ∈ P) (h223 : 223 ∈ P) (hn4111 : 4111 ∉ P) (h991 : 991 ∈ P) (h1783 : 1783 ∈ P) : False := by
  have hn127 : 127 ∉ P := fun h => by have hh := hlo 127 h (by decide); omega
  have hb : ∀ p ∈ P, 1 + 1/(p : ℚ) ≤ weight7927 p ∧ weight7927 p ≤ ((p : ℚ)+1)/((p : ℚ)-1) := by
    intro p hp
    by_cases h3 : p = 3
    · subst p; norm_num [weight7927]
    by_cases h5 : p = 5
    · subst p; norm_num [weight7927]
    by_cases h7 : p = 7
    · subst p; norm_num [weight7927]
    by_cases h19 : p = 19
    · subst p; norm_num [weight7927]
    by_cases h31 : p = 31
    · subst p; norm_num [weight7927]
    by_cases h127 : p = 127
    · subst p; exact (hn127 hp).elim
    by_cases h223 : p = 223
    · subst p; norm_num [weight7927]
    by_cases h991 : p = 991
    · subst p; norm_num [weight7927]
    by_cases h1783 : p = 1783
    · subst p; norm_num [weight7927]
    by_cases h4111 : p = 4111
    · subst p; exact (hn4111 hp).elim
    by_cases h8191 : p = 8191
    · subst p; norm_num [weight7927]
    by_cases h16381 : p = 16381
    · subst p; norm_num [weight7927]
    by_cases h16447 : p = 16447
    · subst p; norm_num [weight7927]
    simp only [weight7927, if_neg h3, if_neg h5, if_neg h7, if_neg h19, if_neg h31, if_neg h127, if_neg h223, if_neg h991, if_neg h1783, if_neg h4111, if_neg h8191, if_neg h16381, if_neg h16447]
    exact ⟨one_add_le_B (hP _ hp).1.two_le, le_rfl⟩
  refine weighted_bound hP ha he E weight7927 hb ?_ (by norm_num [weight7927]) (by norm_num [weight7927]) (by norm_num [weight7927]) (by norm_num [weight7927]) (by norm_num [weight7927])
  intro p hp c hc hd hmin hne
  by_cases hc31 : c = 31
  · subst c
    have hpv := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.uniq_step_self hP E (by norm_num : Nat.Prime 31) (by decide) (by decide) h991 (by decide) p hp hd
    subst p
    norm_num [weight7927]
  by_cases hc223 : c = 223
  · subst c
    have hpv := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.uniq_step_self hP E (by norm_num : Nat.Prime 223) (by decide) (by decide) h1783 (by decide) p hp hd
    subst p
    norm_num [weight7927]
  by_cases hc7 : c = 7
  · subst c
    have hpv := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.uniq_step_self hP E (by norm_num : Nat.Prime 7) (by decide) (by decide) h223 (by decide) p hp hd
    subst p
    norm_num [weight7927]
  by_cases hc5 : c = 5
  · subst c
    have hpv := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.uniq_step_self hP E (by norm_num : Nat.Prime 5) (by decide) (by decide) h19 (by decide) p hp hd
    subst p
    norm_num [weight7927]
  by_cases hc3 : c = 3
  · subst c
    have hpv := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.uniq_step_self hP E (by norm_num : Nat.Prime 3) (by decide) (by decide) h5 (by decide) p hp hd
    subst p
    norm_num [weight7927]
  by_cases hc127 : c = 127
  · exact (hn127 (hc127 ▸ hc)).elim
  by_cases hc4111 : c = 4111
  · exact (hn4111 (hc4111 ▸ hc)).elim
  by_cases hc19 : c = 19
  · subst c
    have hnot : p ∉ ([607, 7927] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => hn607 (h ▸ hp), fun h => ht (h ▸ hp)⟩
    have hcut : 19531 ≤ p := locate hP E h257 [607, 7927] [3, 5, 7, 11, 13, 17, 23, 29, 37, 47, 53, 59, 79, 89, 109, 139, 151, 173, 193, 199, 211, 233, 241, 283, 331, 373, 379, 409, 433] [3, 5, 7, 11, 13, 17, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 107, 109, 127] ht hn607 hlo
      (by norm_num : Nat.Prime 19) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hp hd hmin hnot
    have hB := (hb p hp).2.trans (B_anti (by decide : 2 ≤ 19531) hcut)
    exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℚ) ≤ 1 + 1 / 19)).trans (by norm_num [weight7927])
  by_cases hc1783 : c = 1783
  · subst c
    have hnot : p ∉ ([607, 7927] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => hn607 (h ▸ hp), fun h => ht (h ▸ hp)⟩
    have hcut : 125000 ≤ p := locate hP E h257 [607, 7927] [3] [3, 5, 7, 11, 13, 17, 19, 23, 59, 67, 89, 109, 151, 263] ht hn607 hlo
      (by norm_num : Nat.Prime 1783) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hp hd hmin hnot
    have hB := (hb p hp).2.trans (B_anti (by decide : 2 ≤ 125000) hcut)
    exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℚ) ≤ 1 + 1 / 1783)).trans (by norm_num [weight7927])
  by_cases hc16447 : c = 16447
  · subst c
    have hnot : p ∉ ([607, 7927] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => hn607 (h ▸ hp), fun h => ht (h ▸ hp)⟩
    have hcut : 125000 ≤ p := locate hP E h257 [607, 7927] [] [3, 7, 11] ht hn607 hlo
      (by norm_num : Nat.Prime 16447) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hp hd hmin hnot
    have hB := (hb p hp).2.trans (B_anti (by decide : 2 ≤ 125000) hcut)
    exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℚ) ≤ 1 + 1 / 16447)).trans (by norm_num [weight7927])
  by_cases hc991 : c = 991
  · subst c
    have hnot : p ∉ ([607, 7927] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => hn607 (h ▸ hp), fun h => ht (h ▸ hp)⟩
    have hcut : 125000 ≤ p := locate hP E h257 [607, 7927] [3, 5, 7, 19, 31] [3, 5, 7, 11, 13, 17, 19, 23, 37, 59, 67, 79, 109] ht hn607 hlo
      (by norm_num : Nat.Prime 991) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hp hd hmin hnot
    have hB := (hb p hp).2.trans (B_anti (by decide : 2 ≤ 125000) hcut)
    exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℚ) ≤ 1 + 1 / 991)).trans (by norm_num [weight7927])
  by_cases hc8191 : c = 8191
  · subst c
    by_cases hx16381 : p = 16381
    · subst p; norm_num [weight7927]
    have hnot : p ∉ ([16381, 607, 7927] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hx16381, fun h => hn607 (h ▸ hp), fun h => ht (h ▸ hp)⟩
    have hcut : 125000 ≤ p := locate hP E h257 [16381, 607, 7927] [] [3, 5, 7, 13, 227] ht hn607 hlo
      (by norm_num : Nat.Prime 8191) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hp hd hmin hnot
    have hB := (hb p hp).2.trans (B_anti (by decide : 2 ≤ 125000) hcut)
    exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℚ) ≤ 1 + 1 / 8191)).trans (by norm_num [weight7927])
  by_cases hc16381 : c = 16381
  · subst c
    have hnot : p ∉ ([607, 7927] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => hn607 (h ▸ hp), fun h => ht (h ▸ hp)⟩
    have hcut : 125000 ≤ p := locate hP E h257 [607, 7927] [] [3, 5, 181] ht hn607 hlo
      (by norm_num : Nat.Prime 16381) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hp hd hmin hnot
    have hB := (hb p hp).2.trans (B_anti (by decide : 2 ≤ 125000) hcut)
    exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℚ) ≤ 1 + 1 / 16381)).trans (by norm_num [weight7927])
  exact (hne (by simp only [weight7927, if_neg hc3, if_neg hc5, if_neg hc7, if_neg hc19, if_neg hc31, if_neg hc127, if_neg hc223, if_neg hc991, if_neg hc1783, if_neg hc4111, if_neg hc8191, if_neg hc16381, if_neg hc16447])).elim

private def weight8191 (p : ℕ) : ℚ :=
  if p = 3 then 16448 / 9765 else
  if p = 5 then 4112 / 3255 else
  if p = 7 then 256002048 / 222873217 else
  if p = 19 then 2056 / 1953 else
  if p = 31 then 1024008192 / 990867073 else
  if p = 127 then 1 / 1 else
  if p = 223 then 32000256 / 31839031 else
  if p = 991 then 992007936 / 990867073 else
  if p = 1783 then 223001784 / 222873217 else
  if p = 4111 then 1 / 1 else
  if p = 7927 then 991007928 / 990867073 else
  if p = 8191 then 1 / 1 else
  if p = 16447 then 2056016448 / 2055858553 else
  ((p : ℚ)+1)/((p : ℚ)-1)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2400000 in
private theorem excludes8191 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+257^e)*∏ p ∈ P, (p+1) = 2^(a+1)*257^e*∏ p ∈ P, p) (h257 : 257 ∉ P)
    (ha : 24 ≤ a) (he : 2 ≤ e) (hn607 : 607 ∉ P) (ht : 8191 ∉ P)
    (hlo : ∀ p ∈ P, p ∉ ({3, 5, 7, 19, 31, 223} : Finset ℕ) → 477 ≤ p)
    (h5 : 5 ∈ P) (h19 : 19 ∈ P) (h223 : 223 ∈ P) (hn4111 : 4111 ∉ P) (h991 : 991 ∈ P) (h1783 : 1783 ∈ P) : False := by
  have hn127 : 127 ∉ P := fun h => by have hh := hlo 127 h (by decide); omega
  have hb : ∀ p ∈ P, 1 + 1/(p : ℚ) ≤ weight8191 p ∧ weight8191 p ≤ ((p : ℚ)+1)/((p : ℚ)-1) := by
    intro p hp
    by_cases h3 : p = 3
    · subst p; norm_num [weight8191]
    by_cases h5 : p = 5
    · subst p; norm_num [weight8191]
    by_cases h7 : p = 7
    · subst p; norm_num [weight8191]
    by_cases h19 : p = 19
    · subst p; norm_num [weight8191]
    by_cases h31 : p = 31
    · subst p; norm_num [weight8191]
    by_cases h127 : p = 127
    · subst p; exact (hn127 hp).elim
    by_cases h223 : p = 223
    · subst p; norm_num [weight8191]
    by_cases h991 : p = 991
    · subst p; norm_num [weight8191]
    by_cases h1783 : p = 1783
    · subst p; norm_num [weight8191]
    by_cases h4111 : p = 4111
    · subst p; exact (hn4111 hp).elim
    by_cases h7927 : p = 7927
    · subst p; norm_num [weight8191]
    by_cases h8191 : p = 8191
    · subst p; exact (ht hp).elim
    by_cases h16447 : p = 16447
    · subst p; norm_num [weight8191]
    simp only [weight8191, if_neg h3, if_neg h5, if_neg h7, if_neg h19, if_neg h31, if_neg h127, if_neg h223, if_neg h991, if_neg h1783, if_neg h4111, if_neg h7927, if_neg h8191, if_neg h16447]
    exact ⟨one_add_le_B (hP _ hp).1.two_le, le_rfl⟩
  refine weighted_bound hP ha he E weight8191 hb ?_ (by norm_num [weight8191]) (by norm_num [weight8191]) (by norm_num [weight8191]) (by norm_num [weight8191]) (by norm_num [weight8191])
  intro p hp c hc hd hmin hne
  by_cases hc31 : c = 31
  · subst c
    have hpv := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.uniq_step_self hP E (by norm_num : Nat.Prime 31) (by decide) (by decide) h991 (by decide) p hp hd
    subst p
    norm_num [weight8191]
  by_cases hc223 : c = 223
  · subst c
    have hpv := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.uniq_step_self hP E (by norm_num : Nat.Prime 223) (by decide) (by decide) h1783 (by decide) p hp hd
    subst p
    norm_num [weight8191]
  by_cases hc7 : c = 7
  · subst c
    have hpv := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.uniq_step_self hP E (by norm_num : Nat.Prime 7) (by decide) (by decide) h223 (by decide) p hp hd
    subst p
    norm_num [weight8191]
  by_cases hc5 : c = 5
  · subst c
    have hpv := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.uniq_step_self hP E (by norm_num : Nat.Prime 5) (by decide) (by decide) h19 (by decide) p hp hd
    subst p
    norm_num [weight8191]
  by_cases hc3 : c = 3
  · subst c
    have hpv := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.uniq_step_self hP E (by norm_num : Nat.Prime 3) (by decide) (by decide) h5 (by decide) p hp hd
    subst p
    norm_num [weight8191]
  by_cases hc127 : c = 127
  · exact (hn127 (hc127 ▸ hc)).elim
  by_cases hc4111 : c = 4111
  · exact (hn4111 (hc4111 ▸ hc)).elim
  by_cases hc8191 : c = 8191
  · exact (ht (hc8191 ▸ hc)).elim
  by_cases hc19 : c = 19
  · subst c
    have hnot : p ∉ ([607, 8191] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => hn607 (h ▸ hp), fun h => ht (h ▸ hp)⟩
    have hcut : 19531 ≤ p := locate hP E h257 [607, 8191] [3, 5, 7, 11, 13, 17, 23, 29, 37, 47, 53, 59, 79, 89, 109, 139, 151, 173, 193, 199, 211, 233, 241, 283, 331, 373, 379, 409, 433] [3, 5, 7, 11, 13, 17, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 107, 109, 127] ht hn607 hlo
      (by norm_num : Nat.Prime 19) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hp hd hmin hnot
    have hB := (hb p hp).2.trans (B_anti (by decide : 2 ≤ 19531) hcut)
    exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℚ) ≤ 1 + 1 / 19)).trans (by norm_num [weight8191])
  by_cases hc1783 : c = 1783
  · subst c
    have hnot : p ∉ ([607, 8191] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => hn607 (h ▸ hp), fun h => ht (h ▸ hp)⟩
    have hcut : 125000 ≤ p := locate hP E h257 [607, 8191] [3] [3, 5, 7, 11, 13, 17, 19, 23, 59, 67, 89, 109, 151, 263] ht hn607 hlo
      (by norm_num : Nat.Prime 1783) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hp hd hmin hnot
    have hB := (hb p hp).2.trans (B_anti (by decide : 2 ≤ 125000) hcut)
    exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℚ) ≤ 1 + 1 / 1783)).trans (by norm_num [weight8191])
  by_cases hc16447 : c = 16447
  · subst c
    have hnot : p ∉ ([607, 8191] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => hn607 (h ▸ hp), fun h => ht (h ▸ hp)⟩
    have hcut : 125000 ≤ p := locate hP E h257 [607, 8191] [] [3, 7, 11] ht hn607 hlo
      (by norm_num : Nat.Prime 16447) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hp hd hmin hnot
    have hB := (hb p hp).2.trans (B_anti (by decide : 2 ≤ 125000) hcut)
    exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℚ) ≤ 1 + 1 / 16447)).trans (by norm_num [weight8191])
  by_cases hc991 : c = 991
  · subst c
    by_cases hx7927 : p = 7927
    · subst p; norm_num [weight8191]
    have hnot : p ∉ ([7927, 607, 8191] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hx7927, fun h => hn607 (h ▸ hp), fun h => ht (h ▸ hp)⟩
    have hcut : 125000 ≤ p := locate hP E h257 [7927, 607, 8191] [3, 5, 7, 19, 31] [3, 5, 7, 11, 13, 17, 19, 23, 37, 59, 67, 79, 109] ht hn607 hlo
      (by norm_num : Nat.Prime 991) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hp hd hmin hnot
    have hB := (hb p hp).2.trans (B_anti (by decide : 2 ≤ 125000) hcut)
    exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℚ) ≤ 1 + 1 / 991)).trans (by norm_num [weight8191])
  by_cases hc7927 : c = 7927
  · subst c
    have hnot : p ∉ ([607, 8191] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => hn607 (h ▸ hp), fun h => ht (h ▸ hp)⟩
    have hcut : 125000 ≤ p := locate hP E h257 [607, 8191] [7] [3, 5, 7, 83, 199] ht hn607 hlo
      (by norm_num : Nat.Prime 7927) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hp hd hmin hnot
    have hB := (hb p hp).2.trans (B_anti (by decide : 2 ≤ 125000) hcut)
    exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℚ) ≤ 1 + 1 / 7927)).trans (by norm_num [weight8191])
  exact (hne (by simp only [weight8191, if_neg hc3, if_neg hc5, if_neg hc7, if_neg hc19, if_neg hc31, if_neg hc127, if_neg hc223, if_neg hc991, if_neg hc1783, if_neg hc4111, if_neg hc7927, if_neg hc8191, if_neg hc16447])).elim

private theorem gap477 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+257^e)*∏ p ∈ P, (p+1) = 2^(a+1)*257^e*∏ p ∈ P, p) (hs : ({3, 5, 7, 19, 31, 223} : Finset ℕ) ⊆ P) :
    ∀ q ∈ P, q ∉ ({3, 5, 7, 19, 31, 223} : Finset ℕ) → 477 ≤ q := by
  intro q hq hout
  exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.min_outside_subset hP E hs
    (R := 262144/131347) (by decide +kernel) (by norm_num) (by decide) (by norm_num)
    hq hout

private theorem gap1899 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+257^e)*∏ p ∈ P, (p+1) = 2^(a+1)*257^e*∏ p ∈ P, p) (hs : ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) ⊆ P) :
    ∀ q ∈ P, q ∉ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) → 1899 ≤ q := by
  intro q hq hout
  exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.min_outside_subset hP E hs
    (R := 67108864/33572107) (by decide +kernel) (by norm_num) (by decide) (by norm_num)
    hq hout

private theorem gap3529 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+257^e)*∏ p ∈ P, (p+1) = 2^(a+1)*257^e*∏ p ∈ P, p) (hs : ({3, 5, 7, 19, 31, 223, 991, 1783, 4111} : Finset ℕ) ⊆ P) :
    ∀ q ∈ P, q ∉ ({3, 5, 7, 19, 31, 223, 991, 1783, 4111} : Finset ℕ) → 3529 ≤ q := by
  intro q hq hout
  exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.min_outside_subset hP E hs
    (R := 275951648768/138014931877) (by decide +kernel) (by norm_num) (by decide) (by norm_num)
    hq hout

private theorem gap3592 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+257^e)*∏ p ∈ P, (p+1) = 2^(a+1)*257^e*∏ p ∈ P, p) (hs : ({3, 5, 7, 19, 31, 223, 991, 1783, 7927, 8191} : Finset ℕ) ⊆ P) :
    ∀ q ∈ P, q ∉ ({3, 5, 7, 19, 31, 223, 991, 1783, 7927, 8191} : Finset ℕ) → 3592 ≤ q := by
  intro q hq hout
  exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.min_outside_subset hP E hs
    (R := 4398046511104/2199635540989) (by decide +kernel) (by norm_num) (by decide) (by norm_num)
    hq hout

/-- A forbidden divisor of the binary component excludes a divisor of its exponent. -/
private theorem exponent_sieve {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+257^e)*∏ p ∈ P, (p+1) = 2^(a+1)*257^e*∏ p ∈ P, p) (ha : a % 16 = 8)
    (hlo : ∀ q ∈ P, q ∉ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) → 1899 ≤ q) :
    ∀ d ∈ ({3, 7, 29, 31, 37, 43, 53, 67, 103, 113} : Finset ℕ), ¬ d ∣ a := by
  obtain ⟨reach, binary, _⟩ := facts hP (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.only_core_prime (e := e)) E
  have first (p d : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hpz : p ≠ 257)
      (hd : p ∣ 2 ^ (8*d)+1) (hm : a % (2*(8*d)) = 8*d) : p ∈ P := by
    have he := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul (z := 2) hm
    rw [Nat.add_comm 1, Nat.add_comm 1] at he
    exact binary p hp hp2 (by simpa using hpz) (hd.trans he)
  intro d hd hdiv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hp := first 97 3 (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
    exact (by decide : ¬ 1899 ≤ 97) (hlo _ hp (by decide))
  · have hp := first 5153 7 (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
    have hr := reach 859 (by norm_num) (by decide) (by decide) 5153 hp (by decide)
    exact (by decide : ¬ 1899 ≤ 859) (hlo _ hr (by decide))
  · have hp := first 929 29 (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
    exact (by decide : ¬ 1899 ≤ 929) (hlo _ hp (by decide))
  · have hp := first 8929 31 (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
    have hr := reach 47 (by norm_num) (by decide) (by decide) 8929 hp (by decide)
    exact (by decide : ¬ 1899 ≤ 47) (hlo _ hr (by decide))
  · have hp := first 80513 37 (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
    have hr := reach 71 (by norm_num) (by decide) (by decide) 80513 hp (by decide)
    exact (by decide : ¬ 1899 ≤ 71) (hlo _ hr (by decide))
  · have hp := first 4129 43 (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
    have hr := reach 59 (by norm_num) (by decide) (by decide) 4129 hp (by decide)
    exact (by decide : ¬ 1899 ≤ 59) (hlo _ hr (by decide))
  · have hp := first 1697 53 (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
    exact (by decide : ¬ 1899 ≤ 1697) (hlo _ hp (by decide))
  · have hp := first 4289 67 (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
    have hr := reach 11 (by norm_num) (by decide) (by decide) 4289 hp (by decide)
    exact (by decide : ¬ 1899 ≤ 11) (hlo _ hr (by decide))
  · have hp := first 19777 103 (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
    have hr := reach 11 (by norm_num) (by decide) (by decide) 19777 hp (by decide)
    exact (by decide : ¬ 1899 ≤ 11) (hlo _ hr (by decide))
  · have hp := first 3617 113 (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
    have hr := reach 67 (by norm_num) (by decide) (by decide) 3617 hp (by decide)
    exact (by decide : ¬ 1899 ≤ 67) (hlo _ hr (by decide))

/-- The 4111 leaf is present. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 32 = 0 → padicValNat 2 n % 16 = 8 →
    24 ≤ padicValNat 2 n →
    5 ∣ n → 19 ∣ n → 7 ∣ n → 31 ∣ n → 223 ∣ n → ¬ 607 ∣ n →
    991 ∣ n → 1783 ∣ n → 4111 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q ∈ ({2, 257, 3, 5, 7, 19, 31, 223, 991, 1783, 4111} : Finset ℕ) ∨ 3529 ≤ q) →
    (∀ d ∈ ({3, 7, 29, 31, 37, 43, 53, 67, 103, 113} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

/-- The 4111 leaf is absent and the 7927 and 8191 primes are forced. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 32 = 0 → padicValNat 2 n % 16 = 8 →
    24 ≤ padicValNat 2 n →
    5 ∣ n → 19 ∣ n → 7 ∣ n → 31 ∣ n → 223 ∣ n → ¬ 607 ∣ n →
    991 ∣ n → 1783 ∣ n → ¬ 4111 ∣ n → 7927 ∣ n → 8191 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q ∈ ({2, 257, 3, 5, 7, 19, 31, 223, 991, 1783, 7927, 8191} : Finset ℕ) ∨ 3592 ≤ q) →
    (∀ d ∈ ({3, 7, 29, 31, 37, 43, 53, 67, 103, 113} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max 23 (max A B), ?_⟩
  intro n h hS he32 ha16 dvd5 dvd19 dvd7 dvd31 dvd223 hn607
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
    have h607P : 607 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ)) := fun hq => hn607 (dvd_of_mem hq)
    have lo477 := gap477 hP E (by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
    have h991P : 991 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ)) := by
      by_contra ht
      exact excludes991 hP E h257 ha he2 h607P ht lo477 h5P h19P h223P
    have h1783P : 1783 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ)) := by
      by_contra ht
      exact excludes1783 hP E h257 ha he2 h607P ht lo477 h5P h19P h223P
    have lo1899 := gap1899 hP E (by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
    have haS := exponent_sieve hP E ha16 lo1899
    by_cases hd4111 : 4111 ∣ n
    · have h4111P := mem_of_dvd (by norm_num) (by decide) (by decide) hd4111
      have lo3529 := gap3529 hP E (by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      have hgap : ∀ q : ℕ, q.Prime → q ∣ n → q ∈ ({2, 257, 3, 5, 7, 19, 31, 223, 991, 1783, 4111} : Finset ℕ) ∨ 3529 ≤ q := by
        intro q hq hqn
        by_cases hx : q ∈ ({2, 257, 3, 5, 7, 19, 31, 223, 991, 1783, 4111} : Finset ℕ)
        · exact Or.inl hx
        · right
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
          apply lo3529 q (mem_of_dvd hq hx.1 hx.2.1 hqn)
          simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hx.2.2
      exact (hA n h hS he32 ha16 ha dvd5 dvd19 dvd7 dvd31 dvd223 hn607
        (dvd_of_mem h991P) (dvd_of_mem h1783P) hd4111 hgap haS).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · have h4111P : 4111 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ)) :=
        fun hx => hd4111 (dvd_of_mem hx)
      have h7927P : 7927 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ)) := by
        by_contra ht
        exact excludes7927 hP E h257 ha he2 h607P ht lo477 h5P h19P h223P h4111P h991P h1783P
      have h8191P : 8191 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ)) := by
        by_contra ht
        exact excludes8191 hP E h257 ha he2 h607P ht lo477 h5P h19P h223P h4111P h991P h1783P
      have lo3592 := gap3592 hP E (by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      have hgap : ∀ q : ℕ, q.Prime → q ∣ n → q ∈ ({2, 257, 3, 5, 7, 19, 31, 223, 991, 1783, 7927, 8191} : Finset ℕ) ∨ 3592 ≤ q := by
        intro q hq hqn
        by_cases hx : q ∈ ({2, 257, 3, 5, 7, 19, 31, 223, 991, 1783, 7927, 8191} : Finset ℕ)
        · exact Or.inl hx
        · right
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
          apply lo3592 q (mem_of_dvd hq hx.1 hx.2.1 hqn)
          simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hx.2.2
      exact (hB n h hS he32 ha16 ha dvd5 dvd19 dvd7 dvd31 dvd223 hn607
        (dvd_of_mem h991P) (dvd_of_mem h1783P) hd4111 (dvd_of_mem h7927P) (dvd_of_mem h8191P) hgap haS).trans
        ((le_max_right _ _).trans (le_max_right _ _))
  · exact (by omega : padicValNat 2 n ≤ 23).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1
