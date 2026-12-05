import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R1.H1
-- Credit: @hambone230

/-!
# Unique repeated prime 257, 32 | e, a = 8 mod 16, 5 | n, 19 | n: force 7, 31, 223 and split on 607

Starting from `5, 19 ∈ P` (hence `3 ∈ P` uniquely supplied by `5`, and `5` uniquely supplied by `19`),
tightened Graham weights (`mersenne_tight` pulling out `8191`, `zleaves_tight` pulling out `4111` and
composite `k = 1, 2, 3, 5`) rule out `7 ∉ P`, then `31 ∉ P` (splitting on `37 ∈ P` and `127 ∈ P`),
then `223 ∉ P` (splitting on `433 ∈ P` and `607 ∈ P`). Hence `7 ∣ n`, `31 ∣ n`, and `223 ∣ n` are
forced, and the remaining branch splits on `607 ∣ n` vs `¬ 607 ∣ n`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one master_gen zleaf_bound fiber_bound mersenne_small
   two_pow_of_no_odd_prime two_pow_mul_pow_of_odd_primes_eq one_add_le_B B_anti B_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (balance_q)

private theorem only_core_prime {e : ℕ} (c : ℕ) (hc : c.Prime) (hdiv : c ∣ 257 ^ e) :
    c ∈ ({257} : Finset ℕ) :=
  Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp
    (hc.dvd_of_dvd_pow hdiv))

private theorem prod_insert_lt_two {m e : ℕ} {P S : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hS : S ⊆ P) {p : ℕ} (hp : p ∈ P) (hpS : p ∉ S) :
    (1 + 1 / (p : ℚ)) * ∏ q ∈ S, (1 + 1 / (q : ℚ)) < 2 := by
  have hb := balance_q hP (pow_pos (by norm_num : 0 < 257) e) E
  have h1 : (1 : ℚ) < 1 + 1 / (2 : ℚ) ^ m := by
    have : (0 : ℚ) < 1 / (2 : ℚ) ^ m := by positivity
    linarith
  have hzpow : (0 : ℚ) < ((257 ^ e : ℕ) : ℚ) := by positivity
  have h2 : (1 : ℚ) ≤ ((1 + 257 ^ e : ℕ) : ℚ) / ((257 ^ e : ℕ) : ℚ) := by
    rw [le_div_iff₀ hzpow, Nat.cast_add, Nat.cast_one]
    linarith
  have h3 : (1 : ℚ) < (1 + 1 / (2 : ℚ) ^ m) * (((1 + 257 ^ e : ℕ) : ℚ) / ((257 ^ e : ℕ) : ℚ)) := by
    nlinarith
  have hPpos : 0 < ∏ q ∈ P, (1 + 1 / (q : ℚ)) :=
    Finset.prod_pos fun q _ => by positivity
  have hPlt : ∏ q ∈ P, (1 + 1 / (q : ℚ)) < 2 := by nlinarith
  have hsub : insert p S ⊆ P := Finset.insert_subset_iff.mpr ⟨hp, hS⟩
  have hle : ∏ q ∈ insert p S, (1 + 1 / (q : ℚ)) ≤ ∏ q ∈ P, (1 + 1 / (q : ℚ)) :=
    Finset.prod_le_prod_of_subset_of_one_le hsub (fun q _ => by positivity) (fun q _ _ => by
      have : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
      linarith)
  rw [Finset.prod_insert hpS] at hle
  exact lt_of_le_of_lt hle hPlt

private theorem min_outside_subset {m e lo : ℕ} {P S : Finset ℕ} {R : ℚ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hS : S ⊆ P) (hR : ∏ q ∈ S, (1 + 1 / (q : ℚ)) = R) (hR0 : 0 < R)
    (hlo : 2 ≤ lo) (hnum : 2 ≤ (1 + 1 / ((lo - 1 : ℕ) : ℚ)) * R)
    {p : ℕ} (hp : p ∈ P) (hpS : p ∉ S) : lo ≤ p := by
  by_contra hlt
  have hp0 : 0 < p := (hP p hp).1.pos
  have hle : (p : ℚ) ≤ ((lo - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : p ≤ lo - 1)
  have hinv : 1 / ((lo - 1 : ℕ) : ℚ) ≤ 1 / (p : ℚ) :=
    one_div_le_one_div_of_le (by exact_mod_cast hp0) hle
  have hmul : (1 + 1 / ((lo - 1 : ℕ) : ℚ)) * R ≤ (1 + 1 / (p : ℚ)) * R :=
    mul_le_mul_of_nonneg_right (by linarith) hR0.le
  have hlt2 := prod_insert_lt_two hP E hS hp hpS
  rw [hR] at hlt2
  linarith

private theorem mersenne_tight (β : ℕ → ℚ) (L : Finset ℕ) (hLp : ∀ q ∈ L, q.Prime)
    (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) :
    ∏ q ∈ L, β q ≤ (β 3 * β 7 * β 31 * β 127) * ((8192 / 8190 : ℚ) * (32768 / 32767)) := by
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
      8192 / 8190 := by
    by_cases hmem : 8191 ∈ L
    · have hfilt : (L.filter (fun q => ¬ q < 8191)).filter (fun q => q = 8191) = {8191} := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨_, rfl⟩; rfl
        · rintro rfl; exact ⟨⟨hmem, by decide⟩, rfl⟩
      rw [hfilt, Finset.prod_singleton]
      have hb := (hLβ 8191 hmem).2
      norm_num at hb ⊢
      exact hb
    · have hfilt : (L.filter (fun q => ¬ q < 8191)).filter (fun q => q = 8191) = ∅ := by
        ext q
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        rintro ⟨hqL, _⟩ rfl
        exact hmem hqL
      rw [hfilt, Finset.prod_empty]
      norm_num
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
  have htail : ∏ q ∈ L.filter (fun q => ¬ q < 8191), β q ≤ (8192 / 8190 : ℚ) * (32768 / 32767) := by
    rw [← hsplit2]
    exact mul_le_mul h8191 hlarge
      (Finset.prod_nonneg fun q hq =>
        (hLβ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1.le)
      (by norm_num)
  rw [← hsplit1]
  refine mul_le_mul hsmall htail
    (Finset.prod_nonneg fun q hq => (hLβ q (Finset.mem_filter.mp hq).1).1.le) ?_
  obtain ⟨ha, hb, hc, hd⟩ := h1
  have : (0 : ℚ) ≤ β 3 := by linarith
  have : (0 : ℚ) ≤ β 7 := by linarith
  have : (0 : ℚ) ≤ β 31 := by linarith
  have : (0 : ℚ) ≤ β 127 := by linarith
  positivity

private theorem zleaves_tight {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 257) :
    ∏ x ∈ L.filter (fun x => 257 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (66049 / 66046 : ℚ) * (4112 / 4110) * (8224 / 8222) := by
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
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 66049 / 66046 := by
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
      (fun x => x < 8224), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 4112 / 4110 := by
    have hsub : ((L.filter (fun x => 257 ∣ x + 1)).filter (fun x => ¬ 257 ^ 2 ∣ x + 1)).filter
        (fun x => x < 8224) ⊆ ({4111} : Finset ℕ) := by
      intro x hx
      obtain ⟨hx2, hlt⟩ := Finset.mem_filter.mp hx
      obtain ⟨k, hk, hkx⟩ := hj1 x hx2
      have hxL : x ∈ L := (Finset.mem_filter.mp (Finset.mem_filter.mp hx2).1).1
      have hxp := (hLp x hxL).1
      have hk6 : k < 6 := by
        by_contra h6
        have : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at this
        omega
      rw [Finset.mem_singleton]
      interval_cases k <;> norm_num at hkx <;>
        first
        | omega
        | (have hx' : x = 513 := by omega
           subst hx'; exact absurd hxp (by norm_num))
        | (have hx' : x = 1027 := by omega
           subst hx'; exact absurd hxp (by norm_num))
        | (have hx' : x = 2055 := by omega
           subst hx'; exact absurd hxp (by norm_num))
        | (have hx' : x = 8223 := by omega
           subst hx'; exact absurd hxp (by norm_num))
    have h := Finset.prod_le_prod_of_subset_of_one_le
      (f := fun x : ℕ => ((x : ℚ) + 1) / ((x : ℚ) - 1)) hsub
      (fun x hx => hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp hx).1).1).1) (fun x hx _ => by
        rw [Finset.mem_singleton.mp hx]
        norm_num)
    rw [Finset.prod_singleton] at h
    norm_num at h ⊢
    exact h
  have hlarge : ∏ x ∈ ((L.filter (fun x => 257 ∣ x + 1)).filter (fun x => ¬ 257 ^ 2 ∣ x + 1)).filter
      (fun x => ¬ x < 8224), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 8224 / 8222 := by
    have h := fiber_bound (u := 8224) (by norm_num)
      (((L.filter (fun x => 257 ∣ x + 1)).filter (fun x => ¬ 257 ^ 2 ∣ x + 1)).filter
        (fun x => ¬ x < 8224)) (fun x hx => by
        obtain ⟨hx2, hge⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, hk, hkx⟩ := hj1 x hx2
        have hk6 : 6 ≤ k := by
          by_contra h6
          have : 2 ^ k ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
          norm_num at this
          omega
        refine ⟨k - 5, by omega, ?_⟩
        rw [hkx, show (8224 : ℕ) = 2 ^ 5 * 257 by norm_num, ← mul_assoc, ← pow_add]
        congr 2
        omega)
    norm_num at h ⊢
    exact h
  have hB' : ∏ x ∈ (L.filter (fun x => 257 ∣ x + 1)).filter (fun x => ¬ 257 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ (4112 / 4110 : ℚ) * (8224 / 8222) := by
    rw [← Finset.prod_filter_mul_prod_filter_not
      ((L.filter (fun x => 257 ∣ x + 1)).filter (fun x => ¬ 257 ^ 2 ∣ x + 1)) (fun x => x < 8224)]
    exact mul_le_mul hsmall hlarge
      (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp hx).1).1).1) (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (L.filter (fun x => 257 ∣ x + 1))
    (fun x => 257 ^ 2 ∣ x + 1), mul_assoc]
  exact mul_le_mul hA hB'
    (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)
    (by norm_num)

private theorem weighted_contradiction_tight {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (ha : 24 ≤ a) (he : 2 ≤ e)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p)
    (β : ℕ → ℚ)
    (hβ : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hstep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ p + 1 → c ≤ r) →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (hbase : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (hnum : (1 + 1 / (2 : ℚ) ^ 24) * (((1 + (257 : ℕ) ^ 2 : ℕ) : ℚ) / ((257 ^ 2 : ℕ) : ℚ)) *
      ((β 3 * β 7 * β 31 * β 127 * ((8192 / 8190 : ℚ) * (32768 / 32767))) *
        ((66049 / 66046 : ℚ) * (4112 / 4110) * (8224 / 8222))) < 2) : False := by
  classical
  obtain ⟨L, hLP, hleaf, hprod⟩ :=
    master_gen hP (only_core_prime (e := e)) (by positivity) E β hβ hstep
  have hpos (x : ℕ) (hx : x ∈ L) : 0 < β x :=
    lt_of_lt_of_le (by positivity) (hβ x (hLP hx)).1
  have hmersenne := mersenne_tight β (L.filter fun x => ¬ 257 ∣ x + 1)
    (fun x hx => (hP x (hLP (Finset.mem_filter.mp hx).1)).1)
    (fun x hx => by
      obtain ⟨hxL, hdiv⟩ := Finset.mem_filter.mp hx
      apply two_pow_of_no_odd_prime
      intro r hr hr2 hrdiv
      have hrz := Finset.mem_singleton.mp (hleaf x hxL r hr hr2 hrdiv)
      exact hdiv (hrz ▸ hrdiv))
    (fun x hx => ⟨hpos x (Finset.mem_filter.mp hx).1,
      (hβ x (hLP (Finset.mem_filter.mp hx).1)).2⟩) hbase
  have hother :
      (∏ x ∈ L.filter (fun x => 257 ∣ x + 1), β x) ≤
        ∏ x ∈ L.filter (fun x => 257 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_le_prod (fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le)
      (fun x hx => (hβ x (hLP (Finset.mem_filter.mp hx).1)).2)
  have hZ := zleaves_tight (fun x hx => hP x (hLP hx))
    (fun x hx c hc hc2 hcd => Finset.mem_singleton.mp (hleaf x hx c hc hc2 hcd))
  have hother' : (∏ x ∈ L.filter (fun x => 257 ∣ x + 1), β x) ≤
      (66049 / 66046 : ℚ) * (4112 / 4110) * (8224 / 8222) := hother.trans hZ
  have hother0 : 0 ≤ ∏ x ∈ L.filter (fun x => 257 ∣ x + 1), β x :=
    Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le
  have hC0 : 0 ≤ (β 3 * β 7 * β 31 * β 127 * ((8192 / 8190 : ℚ) * (32768 / 32767))) := by
    obtain ⟨h3, h7, h31, h127⟩ := hbase
    have h3' : 0 ≤ β 3 := by linarith
    have h7' : 0 ≤ β 7 := by linarith
    have h31' : 0 ≤ β 31 := by linarith
    have h127' : 0 ≤ β 127 := by linarith
    positivity
  have hprod' : ∏ x ∈ L, β x ≤
      (β 3 * β 7 * β 31 * β 127 * ((8192 / 8190 : ℚ) * (32768 / 32767))) *
        ((66049 / 66046 : ℚ) * (4112 / 4110) * (8224 / 8222)) := by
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
      ((β 3 * β 7 * β 31 * β 127 * ((8192 / 8190 : ℚ) * (32768 / 32767))) *
        ((66049 / 66046 : ℚ) * (4112 / 4110) * (8224 / 8222))) :=
    hprod.trans (mul_le_mul hfac hprod' hL0 (by positivity))
  linarith

private theorem bad_of_witness {a e c lo : ℕ} {P S : Finset ℕ} {SL exclL : List ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hSL : ∀ x, x ∈ SL ↔ x ∈ S)
    (hlo : ∀ q ∈ P, q ∉ S → lo ≤ q)
    (hexcl : ∀ q ∈ exclL, q ∉ P)
    (husup : ∀ q, q ∈ SL → (∃ s ∈ SL, q ∣ s + 1) → ∀ p ∈ P, q ∣ p + 1 → p ∈ S)
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq257 : q ≠ 257)
    (hwhy : q < c ∨ (q < lo ∧ q ∉ SL) ∨ q ∈ exclL ∨ (q ∈ SL ∧ ∃ s ∈ SL, q ∣ s + 1))
    {p : ℕ} (hp : p ∈ P) (hpS : p ∉ S)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ p + 1 → c ≤ r) :
    ¬ q ∣ p + 1 := by
  intro hd
  have hq257' : q ∉ ({257} : Finset ℕ) := by simpa using hq257
  have hsource := (facts hP (only_core_prime (e := e)) E).1
  rcases hwhy with hltc | ⟨hltlo, hqnS⟩ | hqex | ⟨hqS, hs⟩
  · exact absurd (hmin q hq hq2 hq257' hd) (by omega)
  · have hqP := hsource q hq hq2 hq257' p hp hd
    exact absurd (hlo q hqP (fun h => hqnS ((hSL q).mpr h))) (by omega)
  · have hqP := hsource q hq hq2 hq257' p hp hd
    exact hexcl q hqex hqP
  · exact hpS (husup q hqS hs p hp hd)

private theorem sup_ge {a e c lo M : ℕ} {P S : Finset ℕ} {allowed bad compW : List ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h257 : 257 ∉ P)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hc : c.Prime) (hc2 : c ≠ 2) (hc257 : c ≠ 257)
    (hnotS : ∀ s ∈ S, ¬ c ∣ s + 1)
    (hbad : ∀ q ∈ bad, ∀ p ∈ P, p ∉ S →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ p + 1 → c ≤ r) →
      ¬ q ∣ p + 1)
    (hcheck : ∀ k : Fin (M / (2 * c) + 1),
      let p := 2 * c * k.val - 1
      k.val ≠ 0 → lo ≤ p → p < M → p ∉ allowed → p ≠ 257 → ¬ c * c ∣ p + 1 →
      (∃ d ∈ compW, 1 < d ∧ d < p ∧ d ∣ p) ∨ (∃ q ∈ bad, q ∣ p + 1))
    (hlo : ∀ p ∈ P, p ∉ S → lo ≤ p)
    {p : ℕ} (hp : p ∈ P) (hcp : c ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ p + 1 → c ≤ r)
    (hnotall : p ∉ allowed) : M ≤ p := by
  by_contra hltM
  have hpM : p < M := by omega
  have hpS : p ∉ S := fun hmem => hnotS p hmem hcp
  have hplo := hlo p hp hpS
  have hpp := (hP p hp).1
  have hp2 := (hP p hp).2
  have hp257 : p ≠ 257 := fun heq => h257 (heq ▸ hp)
  have hc257' : c ∉ ({257} : Finset ℕ) := by simpa using hc257
  have hnsq : ¬ c * c ∣ p + 1 := (facts hP (only_core_prime (e := e)) E).2.2.2.2.2.1 c hc hc2 hc257' p hp
  have h2dvd : 2 ∣ p + 1 := even_iff_two_dvd.mp (hpp.odd_of_ne_two hp2).add_one
  have h2c : 2 * c ∣ p + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h => hc2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hc).mp h).symm)) h2dvd hcp
  obtain ⟨k, hk⟩ := h2c
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hk
    omega
  have hklt : k < M / (2 * c) + 1 := by
    have hle : k * (2 * c) ≤ M := by rw [mul_comm]; omega
    have hdiv : k ≤ M / (2 * c) := (Nat.le_div_iff_mul_le (Nat.mul_pos (by norm_num) hc.pos)).mpr hle
    omega
  have hp_eq : 2 * c * k - 1 = p := by omega
  have hdisj := hcheck ⟨k, hklt⟩ hk0
    (by simpa [hp_eq] using hplo) (by simpa [hp_eq] using hpM) (by simpa [hp_eq] using hnotall)
    (by simpa [hp_eq] using hp257) (by simpa [hp_eq] using hnsq)
  rcases hdisj with ⟨d, -, h1d, hdp, hddvd⟩ | ⟨q, hqbad, hqdvd⟩
  · rw [hp_eq] at hdp hddvd
    rcases hpp.eq_one_or_self_of_dvd d hddvd with h1 | hself <;> omega
  · rw [hp_eq] at hqdvd
    exact hbad q hqbad p hp hpS hmin hqdvd

private theorem uniq_step_self {a e q s : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq257 : q ≠ 257)
    (hs : s ∈ P) (hqs : q ∣ s + 1) :
    ∀ p ∈ P, q ∣ p + 1 → p = s := fun p hp hqp =>
  (facts hP (only_core_prime (e := e)) E).2.2.1 q hq hq2 (by simpa using hq257) p hp s hs hqp hqs

private theorem uniq_in_S {a e q s : ℕ} {P S : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq257 : q ≠ 257)
    (hsP : s ∈ P) (hsS : s ∈ S) (hqs : q ∣ s + 1) :
    ∀ p ∈ P, q ∣ p + 1 → p ∈ S := fun p hp hqp => by
  rw [uniq_step_self hP E hq hq2 hq257 hsP hqs p hp hqp]
  exact hsS

private theorem case_C1 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (ha : 24 ≤ a) (he : 2 ≤ e)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p)
    (_h3 : 3 ∈ P) (h5 : 5 ∈ P) (h19 : 19 ∈ P) (hn7 : 7 ∉ P) : False := by
  let β : ℕ → ℚ := fun p =>
    if p = 3 then 16 / 9
    else if p = 5 then 4 / 3
    else if p = 7 then 1
    else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hβ : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst p; norm_num [β]
    by_cases e5 : p = 5
    · subst p; norm_num [β]
    by_cases e7 : p = 7
    · exact absurd (e7 ▸ hp) hn7
    simpa [β, e3, e5, e7] using one_add_le_B (hP p hp).1.two_le
  refine weighted_contradiction_tight hP ha he E β hβ ?_ (by norm_num [β]) (by norm_num [β])
  intro p hp c hc hcp _ hmod
  by_cases ec3 : c = 3
  · subst c
    have hp5 := uniq_step_self hP E Nat.prime_three (by decide) (by decide) h5 (by decide) p hp hcp
    subst p
    norm_num [β]
  by_cases ec5 : c = 5
  · subst c
    have hp19 := uniq_step_self hP E (by norm_num) (by decide) (by decide) h19 (by decide) p hp hcp
    subst p
    norm_num [β]
  by_cases ec7 : c = 7
  · exact absurd (ec7 ▸ hc) hn7
  exact absurd (by simp [β, ec3, ec5, ec7]) hmod

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem case_C2a {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h257 : 257 ∉ P) (ha : 24 ≤ a) (he : 2 ≤ e)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h3 : 3 ∈ P) (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h19 : 19 ∈ P)
    (hn31 : 31 ∉ P) (hn37 : 37 ∉ P) : False := by
  let S : Finset ℕ := {3, 5, 7, 19}
  let SL : List ℕ := [3, 5, 7, 19]
  have hSL : ∀ x, x ∈ SL ↔ x ∈ S := by intro x; simp [SL, S]
  have hS : S ⊆ P := by
    intro q hq
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> assumption
  have hR : ∏ q ∈ S, (1 + 1 / (q : ℚ)) = 256 / 133 := by
    simp only [S]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num
  have hlo : ∀ p ∈ P, p ∉ S → 26 ≤ p :=
    fun p hp hpS => min_outside_subset hP E hS hR (by norm_num) (by norm_num) (by norm_num) hp hpS
  let exclL : List ℕ := [31, 37]
  have hexcl : ∀ q ∈ exclL, q ∉ P := by
    intro q hq
    simp only [exclL, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> assumption
  have husup : ∀ q, q ∈ SL → (∃ s ∈ SL, q ∣ s + 1) → ∀ p ∈ P, q ∣ p + 1 → p ∈ S := by
    intro q hq hs p hp hqp
    simp only [SL, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact uniq_in_S hP E Nat.prime_three (by decide) (by decide) h5 (by decide) (by decide) p hp hqp
    · exact uniq_in_S hP E (by norm_num) (by decide) (by decide) h19 (by decide) (by decide) p hp hqp
    · exfalso; obtain ⟨s, hsm, hds⟩ := hs
      simp only [SL, List.mem_cons, List.not_mem_nil, or_false] at hsm
      rcases hsm with rfl | rfl | rfl | rfl <;> norm_num at hds
    · exfalso; obtain ⟨s, hsm, hds⟩ := hs
      simp only [SL, List.mem_cons, List.not_mem_nil, or_false] at hsm
      rcases hsm with rfl | rfl | rfl | rfl <;> norm_num at hds
  let β : ℕ → ℚ := fun p =>
    if p = 19 then (20 / 19) * (152 / 150)
    else if p = 5 then (6 / 5) * ((20 / 19) * (152 / 150))
    else if p = 3 then (4 / 3) * ((6 / 5) * ((20 / 19) * (152 / 150)))
    else if p = 7 then (8 / 7) * (224 / 222)
    else if p = 127 then (128 / 127) * (1778 / 1776)
    else if p = 31 then 1
    else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hβ : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e19 : p = 19
    · subst p; norm_num [β]
    by_cases e5 : p = 5
    · subst p; norm_num [β]
    by_cases e3 : p = 3
    · subst p; norm_num [β]
    by_cases e7 : p = 7
    · subst p; norm_num [β]
    by_cases e127 : p = 127
    · subst p; norm_num [β]
    by_cases e31 : p = 31
    · exact absurd (e31 ▸ hp) hn31
    simpa [β, e19, e5, e3, e7, e127, e31] using one_add_le_B (hP p hp).1.two_le
  have h151 : ∀ p ∈ P, 19 ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ p + 1 → 19 ≤ r) → 151 ≤ p := by
    intro p hp hcp hmin
    have hchk : ∀ k : Fin (151 / (2 * 19) + 1),
        let p := 2 * 19 * k.val - 1
        k.val ≠ 0 → 26 ≤ p → p < 151 → p ∉ ([31, 37] : List ℕ) → p ≠ 257 → ¬ 19 * 19 ∣ p + 1 →
        (∃ d ∈ ([3] : List ℕ), 1 < d ∧ d < p ∧ d ∣ p) ∨ (∃ q ∈ ([3] : List ℕ), q ∣ p + 1) := by decide +kernel
    refine sup_ge hP h257 E (by norm_num) (by decide) (by decide)
      (by intro s hs; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs; rcases hs with rfl | rfl | rfl | rfl <;> decide)
      (fun q hq p hp hpS hmin => by
        have hq' : q = 3 := by simpa using hq
        subst q
        exact bad_of_witness hP E hSL hlo hexcl husup Nat.prime_three (by decide) (by decide)
          (by decide +kernel) hp hpS hmin)
      hchk hlo hp hcp hmin (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl; exact hn31 hp; exact hn37 hp)
  have h223 : ∀ p ∈ P, 7 ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ p + 1 → 7 ≤ r) → 223 ≤ p := by
    intro p hp hcp hmin
    have hchk : ∀ k : Fin (223 / (2 * 7) + 1),
        let p := 2 * 7 * k.val - 1
        k.val ≠ 0 → 26 ≤ p → p < 223 → p ∉ ([31, 37] : List ℕ) → p ≠ 257 → ¬ 7 * 7 ∣ p + 1 →
        (∃ d ∈ ([3, 5, 11] : List ℕ), 1 < d ∧ d < p ∧ d ∣ p) ∨ (∃ q ∈ ([3, 5, 13] : List ℕ), q ∣ p + 1) := by decide +kernel
    refine sup_ge hP h257 E (by norm_num) (by decide) (by decide)
      (by intro s hs; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs; rcases hs with rfl | rfl | rfl | rfl <;> decide)
      (fun q hq p hp hpS hmin => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;>
          exact bad_of_witness hP E hSL hlo hexcl husup (by norm_num) (by decide) (by decide)
            (by dsimp only [SL, exclL]; decide) hp hpS hmin)
      hchk hlo hp hcp hmin (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl; exact hn31 hp; exact hn37 hp)
  have h1777 : ∀ p ∈ P, 127 ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ p + 1 → 127 ≤ r) → 1777 ≤ p := by
    intro p hp hcp hmin
    have hchk : ∀ k : Fin (1777 / (2 * 127) + 1),
        let p := 2 * 127 * k.val - 1
        k.val ≠ 0 → 26 ≤ p → p < 1777 → p ∉ ([31, 37] : List ℕ) → p ≠ 257 → ¬ 127 * 127 ∣ p + 1 →
        (∃ d ∈ ([3, 5, 11] : List ℕ), 1 < d ∧ d < p ∧ d ∣ p) ∨ (∃ q ∈ ([3] : List ℕ), q ∣ p + 1) := by decide +kernel
    refine sup_ge hP h257 E (by norm_num) (by decide) (by decide)
      (by intro s hs; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs; rcases hs with rfl | rfl | rfl | rfl <;> decide)
      (fun q hq p hp hpS hmin => by
        have hq' : q = 3 := by simpa using hq
        subst q
        exact bad_of_witness hP E hSL hlo hexcl husup Nat.prime_three (by decide) (by decide)
          (by decide +kernel) hp hpS hmin)
      hchk hlo hp hcp hmin (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl; exact hn31 hp; exact hn37 hp)
  refine weighted_contradiction_tight hP ha he E β hβ ?_ (by norm_num [β]) (by norm_num [β])
  intro p hp c hc hcp hmin hmod
  by_cases ec3 : c = 3
  · subst c
    have hp5 := uniq_step_self hP E Nat.prime_three (by decide) (by decide) h5 (by decide) p hp hcp
    subst p; norm_num [β]
  by_cases ec5 : c = 5
  · subst c
    have hp19 := uniq_step_self hP E (by norm_num) (by decide) (by decide) h19 (by decide) p hp hcp
    subst p; norm_num [β]
  by_cases ec19 : c = 19
  · subst c
    have hge := h151 p hp hcp hmin
    have hb := (hβ p hp).2.trans (B_anti (by norm_num : 2 ≤ 151) hge)
    have hm := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℚ) ≤ 20 / 19)
    norm_num [β] at hm ⊢; exact hm
  by_cases ec7 : c = 7
  · subst c
    have hge := h223 p hp hcp hmin
    have hb := (hβ p hp).2.trans (B_anti (by norm_num : 2 ≤ 223) hge)
    have hm := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℚ) ≤ 8 / 7)
    norm_num [β] at hm ⊢; exact hm
  by_cases ec127 : c = 127
  · subst c
    have hge := h1777 p hp hcp hmin
    have hb := (hβ p hp).2.trans (B_anti (by norm_num : 2 ≤ 1777) hge)
    have hm := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℚ) ≤ 128 / 127)
    norm_num [β] at hm ⊢; exact hm
  by_cases ec31 : c = 31
  · exact absurd (ec31 ▸ hc) hn31
  exact absurd (by simp [β, ec19, ec5, ec3, ec7, ec127, ec31]) hmod

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem case_C2b {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h257 : 257 ∉ P) (ha : 24 ≤ a) (he : 2 ≤ e)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h3 : 3 ∈ P) (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h19 : 19 ∈ P) (h37 : 37 ∈ P)
    (hn31 : 31 ∉ P) (hn127 : 127 ∉ P) : False := by
  let S : Finset ℕ := {3, 5, 7, 19, 37}
  let SL : List ℕ := [3, 5, 7, 19, 37]
  have hSL : ∀ x, x ∈ SL ↔ x ∈ S := by intro x; simp [SL, S]
  have hS : S ⊆ P := by
    intro q hq
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hR : ∏ q ∈ S, (1 + 1 / (q : ℚ)) = 512 / 259 := by
    simp only [S]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num
  have hlo : ∀ p ∈ P, p ∉ S → 86 ≤ p :=
    fun p hp hpS => min_outside_subset hP E hS hR (by norm_num) (by norm_num) (by norm_num) hp hpS
  let exclL : List ℕ := [31, 127]
  have hexcl : ∀ q ∈ exclL, q ∉ P := by
    intro q hq
    simp only [exclL, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> assumption
  have husup : ∀ q, q ∈ SL → (∃ s ∈ SL, q ∣ s + 1) → ∀ p ∈ P, q ∣ p + 1 → p ∈ S := by
    intro q hq hs p hp hqp
    simp only [SL, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact uniq_in_S hP E Nat.prime_three (by decide) (by decide) h5 (by decide) (by decide) p hp hqp
    · exact uniq_in_S hP E (by norm_num) (by decide) (by decide) h19 (by decide) (by decide) p hp hqp
    · exfalso; obtain ⟨s, hsm, hds⟩ := hs
      simp only [SL, List.mem_cons, List.not_mem_nil, or_false] at hsm
      rcases hsm with rfl | rfl | rfl | rfl | rfl <;> norm_num at hds
    · exact uniq_in_S hP E (by norm_num) (by decide) (by decide) h37 (by decide) (by decide) p hp hqp
    · exfalso; obtain ⟨s, hsm, hds⟩ := hs
      simp only [SL, List.mem_cons, List.not_mem_nil, or_false] at hsm
      rcases hsm with rfl | rfl | rfl | rfl | rfl <;> norm_num at hds
  let β : ℕ → ℚ := fun p =>
    if p = 37 then (38 / 37) * (3001 / 2999)
    else if p = 19 then (20 / 19) * ((38 / 37) * (3001 / 2999))
    else if p = 5 then (6 / 5) * ((20 / 19) * ((38 / 37) * (3001 / 2999)))
    else if p = 3 then (4 / 3) * ((6 / 5) * ((20 / 19) * ((38 / 37) * (3001 / 2999))))
    else if p = 7 then (8 / 7) * (224 / 222)
    else if p = 31 then 1
    else if p = 127 then 1
    else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hβ : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e37 : p = 37
    · subst p; norm_num [β]
    by_cases e19 : p = 19
    · subst p; norm_num [β]
    by_cases e5 : p = 5
    · subst p; norm_num [β]
    by_cases e3 : p = 3
    · subst p; norm_num [β]
    by_cases e7 : p = 7
    · subst p; norm_num [β]
    by_cases e31 : p = 31
    · exact absurd (e31 ▸ hp) hn31
    by_cases e127 : p = 127
    · exact absurd (e127 ▸ hp) hn127
    simpa [β, e37, e19, e5, e3, e7, e31, e127] using one_add_le_B (hP p hp).1.two_le
  have h3000 : ∀ p ∈ P, 37 ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ p + 1 → 37 ≤ r) → 3000 ≤ p := by
    intro p hp hcp hmin
    have hchk : ∀ k : Fin (3000 / (2 * 37) + 1),
        let p := 2 * 37 * k.val - 1
        k.val ≠ 0 → 86 ≤ p → p < 3000 → p ∉ ([31, 127] : List ℕ) → p ≠ 257 → ¬ 37 * 37 ∣ p + 1 →
        (∃ d ∈ ([3, 5, 7, 11, 13, 19, 31, 43] : List ℕ), 1 < d ∧ d < p ∧ d ∣ p) ∨ (∃ q ∈ ([3, 5, 11, 31] : List ℕ), q ∣ p + 1) := by decide +kernel
    refine sup_ge hP h257 E (by norm_num) (by decide) (by decide)
      (by intro s hs; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs; rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide)
      (fun q hq p hp hpS hmin => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl <;>
          exact bad_of_witness hP E hSL hlo hexcl husup (by norm_num) (by decide) (by decide)
            (by dsimp only [SL, exclL]; decide) hp hpS hmin)
      hchk hlo hp hcp hmin (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl; exact hn31 hp; exact hn127 hp)
  have h223 : ∀ p ∈ P, 7 ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ p + 1 → 7 ≤ r) → 223 ≤ p := by
    intro p hp hcp hmin
    have hchk : ∀ k : Fin (223 / (2 * 7) + 1),
        let p := 2 * 7 * k.val - 1
        k.val ≠ 0 → 86 ≤ p → p < 223 → p ∉ ([31, 127] : List ℕ) → p ≠ 257 → ¬ 7 * 7 ∣ p + 1 →
        (∃ d ∈ ([3, 5, 11] : List ℕ), 1 < d ∧ d < p ∧ d ∣ p) ∨ (∃ q ∈ ([3, 5, 13] : List ℕ), q ∣ p + 1) := by decide +kernel
    refine sup_ge hP h257 E (by norm_num) (by decide) (by decide)
      (by intro s hs; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs; rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide)
      (fun q hq p hp hpS hmin => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;>
          exact bad_of_witness hP E hSL hlo hexcl husup (by norm_num) (by decide) (by decide)
            (by dsimp only [SL, exclL]; decide) hp hpS hmin)
      hchk hlo hp hcp hmin (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl; exact hn31 hp; exact hn127 hp)
  refine weighted_contradiction_tight hP ha he E β hβ ?_ (by norm_num [β]) (by norm_num [β])
  intro p hp c hc hcp hmin hmod
  by_cases ec3 : c = 3
  · subst c
    have hp5 := uniq_step_self hP E Nat.prime_three (by decide) (by decide) h5 (by decide) p hp hcp
    subst p; norm_num [β]
  by_cases ec5 : c = 5
  · subst c
    have hp19 := uniq_step_self hP E (by norm_num) (by decide) (by decide) h19 (by decide) p hp hcp
    subst p; norm_num [β]
  by_cases ec19 : c = 19
  · subst c
    have hp37 := uniq_step_self hP E (by norm_num) (by decide) (by decide) h37 (by decide) p hp hcp
    subst p; norm_num [β]
  by_cases ec37 : c = 37
  · subst c
    have hge := h3000 p hp hcp hmin
    have hb := (hβ p hp).2.trans (B_anti (by norm_num : 2 ≤ 3000) hge)
    have hm := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℚ) ≤ 38 / 37)
    norm_num [β] at hm ⊢; exact hm
  by_cases ec7 : c = 7
  · subst c
    have hge := h223 p hp hcp hmin
    have hb := (hβ p hp).2.trans (B_anti (by norm_num : 2 ≤ 223) hge)
    have hm := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℚ) ≤ 8 / 7)
    norm_num [β] at hm ⊢; exact hm
  by_cases ec31 : c = 31
  · exact absurd (ec31 ▸ hc) hn31
  by_cases ec127 : c = 127
  · exact absurd (ec127 ▸ hc) hn127
  exact absurd (by simp [β, ec37, ec19, ec5, ec3, ec7, ec31, ec127]) hmod

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem case_C2c {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h257 : 257 ∉ P) (ha : 24 ≤ a) (he : 2 ≤ e)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h3 : 3 ∈ P) (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h19 : 19 ∈ P) (h37 : 37 ∈ P) (h127 : 127 ∈ P)
    (hn31 : 31 ∉ P) : False := by
  let S : Finset ℕ := {3, 5, 7, 19, 37, 127}
  let SL : List ℕ := [3, 5, 7, 19, 37, 127]
  have hSL : ∀ x, x ∈ SL ↔ x ∈ S := by intro x; simp [SL, S]
  have hS : S ⊆ P := by
    intro q hq
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hR : ∏ q ∈ S, (1 + 1 / (q : ℚ)) = 65536 / 32893 := by
    simp only [S]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num
  have hlo : ∀ p ∈ P, p ∉ S → 263 ≤ p :=
    fun p hp hpS => min_outside_subset hP E hS hR (by norm_num) (by norm_num) (by norm_num) hp hpS
  let exclL : List ℕ := [31]
  have hexcl : ∀ q ∈ exclL, q ∉ P := by
    intro q hq
    simp only [exclL, List.mem_cons, List.not_mem_nil, or_false] at hq
    rw [hq]
    exact hn31
  have husup : ∀ q, q ∈ SL → (∃ s ∈ SL, q ∣ s + 1) → ∀ p ∈ P, q ∣ p + 1 → p ∈ S := by
    intro q hq hs p hp hqp
    simp only [SL, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact uniq_in_S hP E Nat.prime_three (by decide) (by decide) h5 (by decide) (by decide) p hp hqp
    · exact uniq_in_S hP E (by norm_num) (by decide) (by decide) h19 (by decide) (by decide) p hp hqp
    · exfalso; obtain ⟨s, hsm, hds⟩ := hs
      simp only [SL, List.mem_cons, List.not_mem_nil, or_false] at hsm
      rcases hsm with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hds
    · exact uniq_in_S hP E (by norm_num) (by decide) (by decide) h37 (by decide) (by decide) p hp hqp
    · exfalso; obtain ⟨s, hsm, hds⟩ := hs
      simp only [SL, List.mem_cons, List.not_mem_nil, or_false] at hsm
      rcases hsm with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hds
    · exfalso; obtain ⟨s, hsm, hds⟩ := hs
      simp only [SL, List.mem_cons, List.not_mem_nil, or_false] at hsm
      rcases hsm with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hds
  let β : ℕ → ℚ := fun p =>
    if p = 37 then (38 / 37) * (3001 / 2999)
    else if p = 19 then (20 / 19) * ((38 / 37) * (3001 / 2999))
    else if p = 5 then (6 / 5) * ((20 / 19) * ((38 / 37) * (3001 / 2999)))
    else if p = 3 then (4 / 3) * ((6 / 5) * ((20 / 19) * ((38 / 37) * (3001 / 2999))))
    else if p = 7 then (8 / 7) * (1778 / 1776)
    else if p = 127 then (128 / 127) * (3001 / 2999)
    else if p = 31 then 1
    else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hβ : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e37 : p = 37
    · subst p; norm_num [β]
    by_cases e19 : p = 19
    · subst p; norm_num [β]
    by_cases e5 : p = 5
    · subst p; norm_num [β]
    by_cases e3 : p = 3
    · subst p; norm_num [β]
    by_cases e7 : p = 7
    · subst p; norm_num [β]
    by_cases e127 : p = 127
    · subst p; norm_num [β]
    by_cases e31 : p = 31
    · exact absurd (e31 ▸ hp) hn31
    simpa [β, e37, e19, e5, e3, e7, e127, e31] using one_add_le_B (hP p hp).1.two_le
  have h37_3000 : ∀ p ∈ P, 37 ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ p + 1 → 37 ≤ r) → 3000 ≤ p := by
    intro p hp hcp hmin
    have hchk : ∀ k : Fin (3000 / (2 * 37) + 1),
        let p := 2 * 37 * k.val - 1
        k.val ≠ 0 → 263 ≤ p → p < 3000 → p ∉ ([31] : List ℕ) → p ≠ 257 → ¬ 37 * 37 ∣ p + 1 →
        (∃ d ∈ ([3, 5, 7, 11, 19, 31, 43] : List ℕ), 1 < d ∧ d < p ∧ d ∣ p) ∨ (∃ q ∈ ([3, 5, 11, 31] : List ℕ), q ∣ p + 1) := by decide +kernel
    refine sup_ge hP h257 E (by norm_num) (by decide) (by decide)
      (by intro s hs; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs; rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (fun q hq p hp hpS hmin => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl <;>
          exact bad_of_witness hP E hSL hlo hexcl husup (by norm_num) (by decide) (by decide)
            (by dsimp only [SL, exclL]; decide) hp hpS hmin)
      hchk hlo hp hcp hmin (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; exact hn31 hp)
  have h7_1777 : ∀ p ∈ P, 7 ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ p + 1 → 7 ≤ r) → 1777 ≤ p := by
    intro p hp hcp hmin
    have hchk : ∀ k : Fin (1777 / (2 * 7) + 1),
        let p := 2 * 7 * k.val - 1
        k.val ≠ 0 → 263 ≤ p → p < 1777 → p ∉ ([31] : List ℕ) → p ≠ 257 → ¬ 7 * 7 ∣ p + 1 →
        (∃ d ∈ ([3, 5, 11, 13, 17, 19, 23, 29, 31] : List ℕ), 1 < d ∧ d < p ∧ d ∣ p) ∨ (∃ q ∈ ([3, 5, 11, 13, 19, 23, 29, 31, 43, 53, 61, 67, 73] : List ℕ), q ∣ p + 1) := by decide +kernel
    refine sup_ge hP h257 E (by norm_num) (by decide) (by decide)
      (by intro s hs; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs; rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (fun q hq p hp hpS hmin => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact bad_of_witness hP E hSL hlo hexcl husup (by norm_num) (by decide) (by decide)
            (by dsimp only [SL, exclL]; decide) hp hpS hmin)
      hchk hlo hp hcp hmin (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; exact hn31 hp)
  have h127_3000 : ∀ p ∈ P, 127 ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ p + 1 → 127 ≤ r) → 3000 ≤ p := by
    intro p hp hcp hmin
    have hchk : ∀ k : Fin (3000 / (2 * 127) + 1),
        let p := 2 * 127 * k.val - 1
        k.val ≠ 0 → 263 ≤ p → p < 3000 → p ∉ ([31] : List ℕ) → p ≠ 257 → ¬ 127 * 127 ∣ p + 1 →
        (∃ d ∈ ([3, 5] : List ℕ), 1 < d ∧ d < p ∧ d ∣ p) ∨ (∃ q ∈ ([3, 5, 7] : List ℕ), q ∣ p + 1) := by decide +kernel
    refine sup_ge hP h257 E (by norm_num) (by decide) (by decide)
      (by intro s hs; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs; rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (fun q hq p hp hpS hmin => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;>
          exact bad_of_witness hP E hSL hlo hexcl husup (by norm_num) (by decide) (by decide)
            (by dsimp only [SL, exclL]; decide) hp hpS hmin)
      hchk hlo hp hcp hmin (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; exact hn31 hp)
  refine weighted_contradiction_tight hP ha he E β hβ ?_ (by norm_num [β]) (by norm_num [β])
  intro p hp c hc hcp hmin hmod
  by_cases ec3 : c = 3
  · subst c
    have hp5 := uniq_step_self hP E Nat.prime_three (by decide) (by decide) h5 (by decide) p hp hcp
    subst p; norm_num [β]
  by_cases ec5 : c = 5
  · subst c
    have hp19 := uniq_step_self hP E (by norm_num) (by decide) (by decide) h19 (by decide) p hp hcp
    subst p; norm_num [β]
  by_cases ec19 : c = 19
  · subst c
    have hp37 := uniq_step_self hP E (by norm_num) (by decide) (by decide) h37 (by decide) p hp hcp
    subst p; norm_num [β]
  by_cases ec37 : c = 37
  · subst c
    have hge := h37_3000 p hp hcp hmin
    have hb := (hβ p hp).2.trans (B_anti (by norm_num : 2 ≤ 3000) hge)
    have hm := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℚ) ≤ 38 / 37)
    norm_num [β] at hm ⊢; exact hm
  by_cases ec7 : c = 7
  · subst c
    have hge := h7_1777 p hp hcp hmin
    have hb := (hβ p hp).2.trans (B_anti (by norm_num : 2 ≤ 1777) hge)
    have hm := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℚ) ≤ 8 / 7)
    norm_num [β] at hm ⊢; exact hm
  by_cases ec127 : c = 127
  · subst c
    have hge := h127_3000 p hp hcp hmin
    have hb := (hβ p hp).2.trans (B_anti (by norm_num : 2 ≤ 3000) hge)
    have hm := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℚ) ≤ 128 / 127)
    norm_num [β] at hm ⊢; exact hm
  by_cases ec31 : c = 31
  · exact absurd (ec31 ▸ hc) hn31
  exact absurd (by simp [β, ec37, ec19, ec5, ec3, ec7, ec127, ec31]) hmod

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem case_C3a {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h257 : 257 ∉ P) (ha : 24 ≤ a) (he : 2 ≤ e)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h3 : 3 ∈ P) (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h19 : 19 ∈ P) (h31 : 31 ∈ P)
    (hn223 : 223 ∉ P) (hn433 : 433 ∉ P) (hn607 : 607 ∉ P) : False := by
  let S : Finset ℕ := {3, 5, 7, 19, 31}
  let SL : List ℕ := [3, 5, 7, 19, 31]
  have hSL : ∀ x, x ∈ SL ↔ x ∈ S := by intro x; simp [SL, S]
  have hS : S ⊆ P := by
    intro q hq
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hR : ∏ q ∈ S, (1 + 1 / (q : ℚ)) = 8192 / 4123 := by
    simp only [S]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num
  have hlo : ∀ p ∈ P, p ∉ S → 152 ≤ p :=
    fun p hp hpS => min_outside_subset hP E hS hR (by norm_num) (by norm_num) (by norm_num) hp hpS
  have hn127 : 127 ∉ P := fun h => by
    have := hlo 127 h (by decide)
    omega
  let exclL : List ℕ := [223, 433, 607]
  have hexcl : ∀ q ∈ exclL, q ∉ P := by
    intro q hq
    simp only [exclL, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  have husup : ∀ q, q ∈ SL → (∃ s ∈ SL, q ∣ s + 1) → ∀ p ∈ P, q ∣ p + 1 → p ∈ S := by
    intro q hq hs p hp hqp
    simp only [SL, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact uniq_in_S hP E Nat.prime_three (by decide) (by decide) h5 (by decide) (by decide) p hp hqp
    · exact uniq_in_S hP E (by norm_num) (by decide) (by decide) h19 (by decide) (by decide) p hp hqp
    · exfalso; obtain ⟨s, hsm, hds⟩ := hs
      simp only [SL, List.mem_cons, List.not_mem_nil, or_false] at hsm
      rcases hsm with rfl | rfl | rfl | rfl | rfl <;> norm_num at hds
    · exfalso; obtain ⟨s, hsm, hds⟩ := hs
      simp only [SL, List.mem_cons, List.not_mem_nil, or_false] at hsm
      rcases hsm with rfl | rfl | rfl | rfl | rfl <;> norm_num at hds
    · exfalso; obtain ⟨s, hsm, hds⟩ := hs
      simp only [SL, List.mem_cons, List.not_mem_nil, or_false] at hsm
      rcases hsm with rfl | rfl | rfl | rfl | rfl <;> norm_num at hds
  let β : ℕ → ℚ := fun p =>
    if p = 19 then (20 / 19) * (2001 / 1999)
    else if p = 5 then (6 / 5) * ((20 / 19) * (2001 / 1999))
    else if p = 3 then (4 / 3) * ((6 / 5) * ((20 / 19) * (2001 / 1999)))
    else if p = 7 then (8 / 7) * (1064 / 1062)
    else if p = 31 then (32 / 31) * (992 / 990)
    else if p = 127 then 1
    else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hβ : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e19 : p = 19
    · subst p; norm_num [β]
    by_cases e5 : p = 5
    · subst p; norm_num [β]
    by_cases e3 : p = 3
    · subst p; norm_num [β]
    by_cases e7 : p = 7
    · subst p; norm_num [β]
    by_cases e31 : p = 31
    · subst p; norm_num [β]
    by_cases e127 : p = 127
    · exact absurd (e127 ▸ hp) hn127
    simpa [β, e19, e5, e3, e7, e31, e127] using one_add_le_B (hP p hp).1.two_le
  have h19_2000 : ∀ p ∈ P, 19 ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ p + 1 → 19 ≤ r) → 2000 ≤ p := by
    intro p hp hcp hmin
    have hchk : ∀ k : Fin (2000 / (2 * 19) + 1),
        let p := 2 * 19 * k.val - 1
        k.val ≠ 0 → 152 ≤ p → p < 2000 → p ∉ ([223, 433, 607] : List ℕ) → p ≠ 257 → ¬ 19 * 19 ∣ p + 1 →
        (∃ d ∈ ([3, 5, 7, 11, 13, 17, 23] : List ℕ), 1 < d ∧ d < p ∧ d ∣ p) ∨ (∃ q ∈ ([3, 5, 7, 17, 23] : List ℕ), q ∣ p + 1) := by decide +kernel
    refine sup_ge hP h257 E (by norm_num) (by decide) (by decide)
      (by intro s hs; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs; rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide)
      (fun q hq p hp hpS hmin => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl <;>
          exact bad_of_witness hP E hSL hlo hexcl husup (by norm_num) (by decide) (by decide)
            (by dsimp only [SL, exclL]; decide) hp hpS hmin)
      hchk hlo hp hcp hmin (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl; exact hn223 hp; exact hn433 hp; exact hn607 hp)
  have h7_1063 : ∀ p ∈ P, 7 ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ p + 1 → 7 ≤ r) → 1063 ≤ p := by
    intro p hp hcp hmin
    have hchk : ∀ k : Fin (1063 / (2 * 7) + 1),
        let p := 2 * 7 * k.val - 1
        k.val ≠ 0 → 152 ≤ p → p < 1063 → p ∉ ([223, 433, 607] : List ℕ) → p ≠ 257 → ¬ 7 * 7 ∣ p + 1 →
        (∃ d ∈ ([3, 5, 11, 13, 17, 19, 23] : List ℕ), 1 < d ∧ d < p ∧ d ∣ p) ∨ (∃ q ∈ ([3, 5, 11, 13, 23, 29, 43, 61, 67, 73] : List ℕ), q ∣ p + 1) := by decide +kernel
    refine sup_ge hP h257 E (by norm_num) (by decide) (by decide)
      (by intro s hs; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs; rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide)
      (fun q hq p hp hpS hmin => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact bad_of_witness hP E hSL hlo hexcl husup (by norm_num) (by decide) (by decide)
            (by dsimp only [SL, exclL]; decide) hp hpS hmin)
      hchk hlo hp hcp hmin (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl; exact hn223 hp; exact hn433 hp; exact hn607 hp)
  have h31_991 : ∀ p ∈ P, 31 ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ p + 1 → 31 ≤ r) → 991 ≤ p := by
    intro p hp hcp hmin
    have hchk : ∀ k : Fin (991 / (2 * 31) + 1),
        let p := 2 * 31 * k.val - 1
        k.val ≠ 0 → 152 ≤ p → p < 991 → p ∉ ([223, 433, 607] : List ℕ) → p ≠ 257 → ¬ 31 * 31 ∣ p + 1 →
        (∃ d ∈ ([3, 5, 7, 13] : List ℕ), 1 < d ∧ d < p ∧ d ∣ p) ∨ (∃ q ∈ ([3, 5] : List ℕ), q ∣ p + 1) := by decide +kernel
    refine sup_ge hP h257 E (by norm_num) (by decide) (by decide)
      (by intro s hs; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs; rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide)
      (fun q hq p hp hpS hmin => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;>
          exact bad_of_witness hP E hSL hlo hexcl husup (by norm_num) (by decide) (by decide)
            (by dsimp only [SL, exclL]; decide) hp hpS hmin)
      hchk hlo hp hcp hmin (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl; exact hn223 hp; exact hn433 hp; exact hn607 hp)
  refine weighted_contradiction_tight hP ha he E β hβ ?_ (by norm_num [β]) (by norm_num [β])
  intro p hp c hc hcp hmin hmod
  by_cases ec3 : c = 3
  · subst c
    have hp5 := uniq_step_self hP E Nat.prime_three (by decide) (by decide) h5 (by decide) p hp hcp
    subst p; norm_num [β]
  by_cases ec5 : c = 5
  · subst c
    have hp19 := uniq_step_self hP E (by norm_num) (by decide) (by decide) h19 (by decide) p hp hcp
    subst p; norm_num [β]
  by_cases ec19 : c = 19
  · subst c
    have hge := h19_2000 p hp hcp hmin
    have hb := (hβ p hp).2.trans (B_anti (by norm_num : 2 ≤ 2000) hge)
    have hm := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℚ) ≤ 20 / 19)
    norm_num [β] at hm ⊢; exact hm
  by_cases ec7 : c = 7
  · subst c
    have hge := h7_1063 p hp hcp hmin
    have hb := (hβ p hp).2.trans (B_anti (by norm_num : 2 ≤ 1063) hge)
    have hm := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℚ) ≤ 8 / 7)
    norm_num [β] at hm ⊢; exact hm
  by_cases ec31 : c = 31
  · subst c
    have hge := h31_991 p hp hcp hmin
    have hb := (hβ p hp).2.trans (B_anti (by norm_num : 2 ≤ 991) hge)
    have hm := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℚ) ≤ 32 / 31)
    norm_num [β] at hm ⊢; exact hm
  by_cases ec127 : c = 127
  · exact absurd (ec127 ▸ hc) hn127
  exact absurd (by simp [β, ec19, ec5, ec3, ec7, ec31, ec127]) hmod

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem case_C3b {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h257 : 257 ∉ P) (ha : 24 ≤ a) (he : 2 ≤ e)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h3 : 3 ∈ P) (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h19 : 19 ∈ P) (h31 : 31 ∈ P) (h607 : 607 ∈ P)
    (hn223 : 223 ∉ P) (hn433 : 433 ∉ P) : False := by
  let S : Finset ℕ := {3, 5, 7, 19, 31, 607}
  let SL : List ℕ := [3, 5, 7, 19, 31, 607]
  have hSL : ∀ x, x ∈ SL ↔ x ∈ S := by intro x; simp [SL, S]
  have hS : S ⊆ P := by
    intro q hq
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hR : ∏ q ∈ S, (1 + 1 / (q : ℚ)) = 4980736 / 2502661 := by
    simp only [S]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num
  have hlo : ∀ p ∈ P, p ∉ S → 203 ≤ p :=
    fun p hp hpS => min_outside_subset hP E hS hR (by norm_num) (by norm_num) (by norm_num) hp hpS
  have hn127 : 127 ∉ P := fun h => by
    have := hlo 127 h (by decide)
    omega
  let exclL : List ℕ := [223, 433]
  have hexcl : ∀ q ∈ exclL, q ∉ P := by
    intro q hq
    simp only [exclL, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> assumption
  have husup : ∀ q, q ∈ SL → (∃ s ∈ SL, q ∣ s + 1) → ∀ p ∈ P, q ∣ p + 1 → p ∈ S := by
    intro q hq hs p hp hqp
    simp only [SL, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact uniq_in_S hP E Nat.prime_three (by decide) (by decide) h5 (by decide) (by decide) p hp hqp
    · exact uniq_in_S hP E (by norm_num) (by decide) (by decide) h19 (by decide) (by decide) p hp hqp
    · exfalso; obtain ⟨s, hsm, hds⟩ := hs
      simp only [SL, List.mem_cons, List.not_mem_nil, or_false] at hsm
      rcases hsm with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hds
    · exact uniq_in_S hP E (by norm_num) (by decide) (by decide) h607 (by decide) (by decide) p hp hqp
    · exfalso; obtain ⟨s, hsm, hds⟩ := hs
      simp only [SL, List.mem_cons, List.not_mem_nil, or_false] at hsm
      rcases hsm with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hds
    · exfalso; obtain ⟨s, hsm, hds⟩ := hs
      simp only [SL, List.mem_cons, List.not_mem_nil, or_false] at hsm
      rcases hsm with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hds
  let β : ℕ → ℚ := fun p =>
    if p = 1213 then (1214 / 1213) * (8001 / 7999)
    else if p = 607 then (608 / 607) * ((1214 / 1213) * (8001 / 7999))
    else if p = 19 then (20 / 19) * ((608 / 607) * ((1214 / 1213) * (8001 / 7999)))
    else if p = 5 then (6 / 5) * ((20 / 19) * ((608 / 607) * ((1214 / 1213) * (8001 / 7999))))
    else if p = 3 then (4 / 3) * ((6 / 5) * ((20 / 19) * ((608 / 607) * ((1214 / 1213) * (8001 / 7999)))))
    else if p = 7 then (8 / 7) * (2954 / 2952)
    else if p = 31 then (32 / 31) * (992 / 990)
    else if p = 127 then 1
    else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hβ : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e1213 : p = 1213
    · subst p; norm_num [β]
    by_cases e607 : p = 607
    · subst p; norm_num [β]
    by_cases e19 : p = 19
    · subst p; norm_num [β]
    by_cases e5 : p = 5
    · subst p; norm_num [β]
    by_cases e3 : p = 3
    · subst p; norm_num [β]
    by_cases e7 : p = 7
    · subst p; norm_num [β]
    by_cases e31 : p = 31
    · subst p; norm_num [β]
    by_cases e127 : p = 127
    · exact absurd (e127 ▸ hp) hn127
    simpa [β, e1213, e607, e19, e5, e3, e7, e31, e127] using one_add_le_B (hP p hp).1.two_le
  have h607_4000 : ∀ p ∈ P, 607 ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ p + 1 → 607 ≤ r) →
      p ≠ 1213 → 4000 ≤ p := by
    intro p hp hcp hmin hne
    have hchk : ∀ k : Fin (4000 / (2 * 607) + 1),
        let p := 2 * 607 * k.val - 1
        k.val ≠ 0 → 203 ≤ p → p < 4000 → p ∉ ([223, 433, 1213] : List ℕ) → p ≠ 257 → ¬ 607 * 607 ∣ p + 1 →
        (∃ d ∈ ([3, 11] : List ℕ), 1 < d ∧ d < p ∧ d ∣ p) ∨ (∃ q ∈ ([] : List ℕ), q ∣ p + 1) := by decide +kernel
    refine sup_ge hP h257 E (by norm_num) (by decide) (by decide)
      (by intro s hs; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs; rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (fun q hq => by simp at hq)
      hchk hlo hp hcp hmin (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl; exact hn223 hp; exact hn433 hp; exact hne rfl)
  have h1213_8000 : ∀ p ∈ P, 1213 ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ p + 1 → 1213 ≤ r) → 8000 ≤ p := by
    intro p hp hcp hmin
    have hchk : ∀ k : Fin (8000 / (2 * 1213) + 1),
        let p := 2 * 1213 * k.val - 1
        k.val ≠ 0 → 203 ≤ p → p < 8000 → p ∉ ([223, 433] : List ℕ) → p ≠ 257 → ¬ 1213 * 1213 ∣ p + 1 →
        (∃ d ∈ ([3, 5, 19] : List ℕ), 1 < d ∧ d < p ∧ d ∣ p) ∨ (∃ q ∈ ([] : List ℕ), q ∣ p + 1) := by decide +kernel
    refine sup_ge hP h257 E (by norm_num) (by decide) (by decide)
      (by intro s hs; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs; rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (fun q hq => by simp at hq)
      hchk hlo hp hcp hmin (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl; exact hn223 hp; exact hn433 hp)
  have h7_2953 : ∀ p ∈ P, 7 ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ p + 1 → 7 ≤ r) → 2953 ≤ p := by
    intro p hp hcp hmin
    have hchk : ∀ k : Fin (2953 / (2 * 7) + 1),
        let p := 2 * 7 * k.val - 1
        k.val ≠ 0 → 203 ≤ p → p < 2953 → p ∉ ([223, 433] : List ℕ) → p ≠ 257 → ¬ 7 * 7 ∣ p + 1 →
        (∃ d ∈ ([3, 5, 11, 13, 17, 19, 23, 29, 31, 37, 41, 47] : List ℕ), 1 < d ∧ d < p ∧ d ∣ p) ∨ (∃ q ∈ ([3, 5, 11, 13, 19, 23, 29, 43, 53, 61, 67, 71, 73, 127, 151, 163] : List ℕ), q ∣ p + 1) := by decide +kernel
    refine sup_ge hP h257 E (by norm_num) (by decide) (by decide)
      (by intro s hs; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs; rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (fun q hq p hp hpS hmin => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact bad_of_witness hP E hSL hlo hexcl husup (by norm_num) (by decide) (by decide)
            (by dsimp only [SL, exclL]; decide) hp hpS hmin)
      hchk hlo hp hcp hmin (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl; exact hn223 hp; exact hn433 hp)
  have h31_991 : ∀ p ∈ P, 31 ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ p + 1 → 31 ≤ r) → 991 ≤ p := by
    intro p hp hcp hmin
    have hchk : ∀ k : Fin (991 / (2 * 31) + 1),
        let p := 2 * 31 * k.val - 1
        k.val ≠ 0 → 203 ≤ p → p < 991 → p ∉ ([223, 433] : List ℕ) → p ≠ 257 → ¬ 31 * 31 ∣ p + 1 →
        (∃ d ∈ ([3, 5, 7, 13] : List ℕ), 1 < d ∧ d < p ∧ d ∣ p) ∨ (∃ q ∈ ([3, 5] : List ℕ), q ∣ p + 1) := by decide +kernel
    refine sup_ge hP h257 E (by norm_num) (by decide) (by decide)
      (by intro s hs; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs; rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (fun q hq p hp hpS hmin => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;>
          exact bad_of_witness hP E hSL hlo hexcl husup (by norm_num) (by decide) (by decide)
            (by dsimp only [SL, exclL]; decide) hp hpS hmin)
      hchk hlo hp hcp hmin (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl; exact hn223 hp; exact hn433 hp)
  refine weighted_contradiction_tight hP ha he E β hβ ?_ (by norm_num [β]) (by norm_num [β])
  intro p hp c hc hcp hmin hmod
  by_cases ec3 : c = 3
  · subst c
    have hp5 := uniq_step_self hP E Nat.prime_three (by decide) (by decide) h5 (by decide) p hp hcp
    subst p; norm_num [β]
  by_cases ec5 : c = 5
  · subst c
    have hp19 := uniq_step_self hP E (by norm_num) (by decide) (by decide) h19 (by decide) p hp hcp
    subst p; norm_num [β]
  by_cases ec19 : c = 19
  · subst c
    have hp607 := uniq_step_self hP E (by norm_num) (by decide) (by decide) h607 (by decide) p hp hcp
    subst p; norm_num [β]
  by_cases ec607 : c = 607
  · subst c
    by_cases hp1213 : p = 1213
    · subst p; norm_num [β]
    · have hge := h607_4000 p hp hcp hmin hp1213
      have hb := (hβ p hp).2.trans (B_anti (by norm_num : 2 ≤ 4000) hge)
      have hm := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℚ) ≤ 608 / 607)
      norm_num [β] at hm ⊢; linarith
  by_cases ec1213 : c = 1213
  · subst c
    have hge := h1213_8000 p hp hcp hmin
    have hb := (hβ p hp).2.trans (B_anti (by norm_num : 2 ≤ 8000) hge)
    have hm := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℚ) ≤ 1214 / 1213)
    norm_num [β] at hm ⊢; exact hm
  by_cases ec7 : c = 7
  · subst c
    have hge := h7_2953 p hp hcp hmin
    have hb := (hβ p hp).2.trans (B_anti (by norm_num : 2 ≤ 2953) hge)
    have hm := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℚ) ≤ 8 / 7)
    norm_num [β] at hm ⊢; exact hm
  by_cases ec31 : c = 31
  · subst c
    have hge := h31_991 p hp hcp hmin
    have hb := (hβ p hp).2.trans (B_anti (by norm_num : 2 ≤ 991) hge)
    have hm := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℚ) ≤ 32 / 31)
    norm_num [β] at hm ⊢; exact hm
  by_cases ec127 : c = 127
  · exact absurd (ec127 ▸ hc) hn127
  exact absurd (by simp [β, ec1213, ec607, ec19, ec5, ec3, ec7, ec31, ec127]) hmod

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem case_C3c {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h257 : 257 ∉ P) (ha : 24 ≤ a) (he : 2 ≤ e)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h3 : 3 ∈ P) (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h19 : 19 ∈ P) (h31 : 31 ∈ P) (h433 : 433 ∈ P)
    (hn607 : 607 ∉ P) : False := by
  let S : Finset ℕ := {3, 5, 7, 19, 31, 433}
  let SL : List ℕ := [3, 5, 7, 19, 31, 433]
  have hSL : ∀ x, x ∈ SL ↔ x ∈ S := by intro x; simp [SL, S]
  have hS : S ⊆ P := by
    intro q hq
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hR : ∏ q ∈ S, (1 + 1 / (q : ℚ)) = 3555328 / 1785259 := by
    simp only [S]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num
  have hlo : ∀ p ∈ P, p ∉ S → 235 ≤ p :=
    fun p hp hpS => min_outside_subset hP E hS hR (by norm_num) (by norm_num) (by norm_num) hp hpS
  have hn127 : 127 ∉ P := fun h => by
    have := hlo 127 h (by decide)
    omega
  let exclL : List ℕ := [607]
  have hexcl : ∀ q ∈ exclL, q ∉ P := by
    intro q hq
    simp only [exclL, List.mem_cons, List.not_mem_nil, or_false] at hq
    rw [hq]
    exact hn607
  have husup : ∀ q, q ∈ SL → (∃ s ∈ SL, q ∣ s + 1) → ∀ p ∈ P, q ∣ p + 1 → p ∈ S := by
    intro q hq hs p hp hqp
    simp only [SL, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact uniq_in_S hP E Nat.prime_three (by decide) (by decide) h5 (by decide) (by decide) p hp hqp
    · exact uniq_in_S hP E (by norm_num) (by decide) (by decide) h19 (by decide) (by decide) p hp hqp
    · exact uniq_in_S hP E (by norm_num) (by decide) (by decide) h433 (by decide) (by decide) p hp hqp
    · exfalso; obtain ⟨s, hsm, hds⟩ := hs
      simp only [SL, List.mem_cons, List.not_mem_nil, or_false] at hsm
      rcases hsm with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hds
    · exact uniq_in_S hP E (by norm_num) (by decide) (by decide) h433 (by decide) (by decide) p hp hqp
    · exfalso; obtain ⟨s, hsm, hds⟩ := hs
      simp only [SL, List.mem_cons, List.not_mem_nil, or_false] at hsm
      rcases hsm with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hds
  let β : ℕ → ℚ := fun p =>
    if p = 433 then (434 / 433) * (3464 / 3462)
    else if p = 7 then (8 / 7) * ((434 / 433) * (3464 / 3462))
    else if p = 19 then (20 / 19) * (2001 / 1999)
    else if p = 5 then (6 / 5) * ((20 / 19) * (2001 / 1999))
    else if p = 3 then (4 / 3) * ((6 / 5) * ((20 / 19) * (2001 / 1999)))
    else if p = 31 then 32 / 31
    else if p = 127 then 1
    else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hβ : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e433 : p = 433
    · subst p; norm_num [β]
    by_cases e7 : p = 7
    · subst p; norm_num [β]
    by_cases e19 : p = 19
    · subst p; norm_num [β]
    by_cases e5 : p = 5
    · subst p; norm_num [β]
    by_cases e3 : p = 3
    · subst p; norm_num [β]
    by_cases e31 : p = 31
    · subst p; norm_num [β]
    by_cases e127 : p = 127
    · exact absurd (e127 ▸ hp) hn127
    simpa [β, e433, e7, e19, e5, e3, e31, e127] using one_add_le_B (hP p hp).1.two_le
  have h433_3463 : ∀ p ∈ P, 433 ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ p + 1 → 433 ≤ r) → 3463 ≤ p := by
    intro p hp hcp hmin
    have hchk : ∀ k : Fin (3463 / (2 * 433) + 1),
        let p := 2 * 433 * k.val - 1
        k.val ≠ 0 → 235 ≤ p → p < 3463 → p ∉ ([607] : List ℕ) → p ≠ 257 → ¬ 433 * 433 ∣ p + 1 →
        (∃ d ∈ ([3, 5, 7] : List ℕ), 1 < d ∧ d < p ∧ d ∣ p) ∨ (∃ q ∈ ([] : List ℕ), q ∣ p + 1) := by decide +kernel
    refine sup_ge hP h257 E (by norm_num) (by decide) (by decide)
      (by intro s hs; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs; rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (fun q hq => by simp at hq)
      hchk hlo hp hcp hmin (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; exact hn607 hp)
  have h19_2000 : ∀ p ∈ P, 19 ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ p + 1 → 19 ≤ r) → 2000 ≤ p := by
    intro p hp hcp hmin
    have hchk : ∀ k : Fin (2000 / (2 * 19) + 1),
        let p := 2 * 19 * k.val - 1
        k.val ≠ 0 → 235 ≤ p → p < 2000 → p ∉ ([607] : List ℕ) → p ≠ 257 → ¬ 19 * 19 ∣ p + 1 →
        (∃ d ∈ ([3, 5, 7, 11, 13, 17, 23] : List ℕ), 1 < d ∧ d < p ∧ d ∣ p) ∨ (∃ q ∈ ([3, 5, 7, 17, 23] : List ℕ), q ∣ p + 1) := by decide +kernel
    refine sup_ge hP h257 E (by norm_num) (by decide) (by decide)
      (by intro s hs; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs; rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (fun q hq p hp hpS hmin => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl <;>
          exact bad_of_witness hP E hSL hlo hexcl husup (by norm_num) (by decide) (by decide)
            (by dsimp only [SL, exclL]; decide) hp hpS hmin)
      hchk hlo hp hcp hmin (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; exact hn607 hp)
  refine weighted_contradiction_tight hP ha he E β hβ ?_ (by norm_num [β]) (by norm_num [β])
  intro p hp c hc hcp hmin hmod
  by_cases ec3 : c = 3
  · subst c
    have hp5 := uniq_step_self hP E Nat.prime_three (by decide) (by decide) h5 (by decide) p hp hcp
    subst p; norm_num [β]
  by_cases ec5 : c = 5
  · subst c
    have hp19 := uniq_step_self hP E (by norm_num) (by decide) (by decide) h19 (by decide) p hp hcp
    subst p; norm_num [β]
  by_cases ec7 : c = 7
  · subst c
    have hp433 := uniq_step_self hP E (by norm_num) (by decide) (by decide) h433 (by decide) p hp hcp
    subst p; norm_num [β]
  by_cases ec31 : c = 31
  · subst c
    have hp433 := uniq_step_self hP E (by norm_num) (by decide) (by decide) h433 (by decide) p hp hcp
    subst p
    have := hmin 7 (by norm_num) (by decide) (by decide) (by decide)
    omega
  by_cases ec433 : c = 433
  · subst c
    have hge := h433_3463 p hp hcp hmin
    have hb := (hβ p hp).2.trans (B_anti (by norm_num : 2 ≤ 3463) hge)
    have hm := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℚ) ≤ 434 / 433)
    norm_num [β] at hm ⊢; exact hm
  by_cases ec19 : c = 19
  · subst c
    have hge := h19_2000 p hp hcp hmin
    have hb := (hβ p hp).2.trans (B_anti (by norm_num : 2 ≤ 2000) hge)
    have hm := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℚ) ≤ 20 / 19)
    norm_num [β] at hm ⊢; exact hm
  by_cases ec127 : c = 127
  · exact absurd (ec127 ▸ hc) hn127
  exact absurd (by simp [β, ec433, ec7, ec19, ec5, ec3, ec31, ec127]) hmod

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem case_C3d {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h257 : 257 ∉ P) (ha : 24 ≤ a) (he : 2 ≤ e)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h3 : 3 ∈ P) (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h19 : 19 ∈ P) (h31 : 31 ∈ P)
    (h433 : 433 ∈ P) (h607 : 607 ∈ P) : False := by
  let S : Finset ℕ := {3, 5, 7, 19, 31, 433, 607}
  let SL : List ℕ := [3, 5, 7, 19, 31, 433, 607]
  have hSL : ∀ x, x ∈ SL ↔ x ∈ S := by intro x; simp [SL, S]
  have hS : S ⊆ P := by
    intro q hq
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hR : ∏ q ∈ S, (1 + 1 / (q : ℚ)) = 2161639424 / 1083652213 := by
    simp only [S]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num
  have hlo : ∀ p ∈ P, p ∉ S → 382 ≤ p :=
    fun p hp hpS => min_outside_subset hP E hS hR (by norm_num) (by norm_num) (by norm_num) hp hpS
  have hn127 : 127 ∉ P := fun h => by
    have := hlo 127 h (by decide)
    omega
  let exclL : List ℕ := []
  have hexcl : ∀ q ∈ exclL, q ∉ P := by intro q hq; simp [exclL] at hq
  have husup : ∀ q, q ∈ SL → (∃ s ∈ SL, q ∣ s + 1) → ∀ p ∈ P, q ∣ p + 1 → p ∈ S := by
    intro q hq hs p hp hqp
    simp only [SL, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact uniq_in_S hP E Nat.prime_three (by decide) (by decide) h5 (by decide) (by decide) p hp hqp
    · exact uniq_in_S hP E (by norm_num) (by decide) (by decide) h19 (by decide) (by decide) p hp hqp
    · exact uniq_in_S hP E (by norm_num) (by decide) (by decide) h433 (by decide) (by decide) p hp hqp
    · exact uniq_in_S hP E (by norm_num) (by decide) (by decide) h607 (by decide) (by decide) p hp hqp
    · exact uniq_in_S hP E (by norm_num) (by decide) (by decide) h433 (by decide) (by decide) p hp hqp
    · exfalso; obtain ⟨s, hsm, hds⟩ := hs
      simp only [SL, List.mem_cons, List.not_mem_nil, or_false] at hsm
      rcases hsm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hds
    · exfalso; obtain ⟨s, hsm, hds⟩ := hs
      simp only [SL, List.mem_cons, List.not_mem_nil, or_false] at hsm
      rcases hsm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hds
  let β : ℕ → ℚ := fun p =>
    if p = 3463 then (3464 / 3463) * (20001 / 19999)
    else if p = 433 then (434 / 433) * ((3464 / 3463) * (20001 / 19999))
    else if p = 7 then (8 / 7) * ((434 / 433) * ((3464 / 3463) * (20001 / 19999)))
    else if p = 1213 then (1214 / 1213) * (8001 / 7999)
    else if p = 607 then (608 / 607) * ((1214 / 1213) * (8001 / 7999))
    else if p = 19 then (20 / 19) * ((608 / 607) * ((1214 / 1213) * (8001 / 7999)))
    else if p = 5 then (6 / 5) * ((20 / 19) * ((608 / 607) * ((1214 / 1213) * (8001 / 7999))))
    else if p = 3 then (4 / 3) * ((6 / 5) * ((20 / 19) * ((608 / 607) * ((1214 / 1213) * (8001 / 7999)))))
    else if p = 31 then 32 / 31
    else if p = 127 then 1
    else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hβ : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3463 : p = 3463
    · subst p; norm_num [β]
    by_cases e433 : p = 433
    · subst p; norm_num [β]
    by_cases e7 : p = 7
    · subst p; norm_num [β]
    by_cases e1213 : p = 1213
    · subst p; norm_num [β]
    by_cases e607 : p = 607
    · subst p; norm_num [β]
    by_cases e19 : p = 19
    · subst p; norm_num [β]
    by_cases e5 : p = 5
    · subst p; norm_num [β]
    by_cases e3 : p = 3
    · subst p; norm_num [β]
    by_cases e31 : p = 31
    · subst p; norm_num [β]
    by_cases e127 : p = 127
    · exact absurd (e127 ▸ hp) hn127
    simpa [β, e3463, e433, e7, e1213, e607, e19, e5, e3, e31, e127] using one_add_le_B (hP p hp).1.two_le
  have h433_10000 : ∀ p ∈ P, 433 ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ p + 1 → 433 ≤ r) →
      p ≠ 3463 → 10000 ≤ p := by
    intro p hp hcp hmin hne
    have hchk : ∀ k : Fin (10000 / (2 * 433) + 1),
        let p := 2 * 433 * k.val - 1
        k.val ≠ 0 → 382 ≤ p → p < 10000 → p ∉ ([3463] : List ℕ) → p ≠ 257 → ¬ 433 * 433 ∣ p + 1 →
        (∃ d ∈ ([3, 5, 7, 11] : List ℕ), 1 < d ∧ d < p ∧ d ∣ p) ∨ (∃ q ∈ ([3] : List ℕ), q ∣ p + 1) := by decide +kernel
    refine sup_ge hP h257 E (by norm_num) (by decide) (by decide)
      (by intro s hs; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs; rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (fun q hq p hp hpS hmin => by
        have hq' : q = 3 := by simpa using hq
        subst q
        exact bad_of_witness hP E hSL hlo hexcl husup Nat.prime_three (by decide) (by decide)
          (by decide +kernel) hp hpS hmin)
      hchk hlo hp hcp hmin (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; exact hne h)
  have h3463_20000 : ∀ p ∈ P, 3463 ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ p + 1 → 3463 ≤ r) → 20000 ≤ p := by
    intro p hp hcp hmin
    have hchk : ∀ k : Fin (20000 / (2 * 3463) + 1),
        let p := 2 * 3463 * k.val - 1
        k.val ≠ 0 → 382 ≤ p → p < 20000 → p ∉ ([] : List ℕ) → p ≠ 257 → ¬ 3463 * 3463 ∣ p + 1 →
        (∃ d ∈ ([3, 5] : List ℕ), 1 < d ∧ d < p ∧ d ∣ p) ∨ (∃ q ∈ ([] : List ℕ), q ∣ p + 1) := by decide +kernel
    refine sup_ge hP h257 E (by norm_num) (by decide) (by decide)
      (by intro s hs; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs; rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (fun q hq => by simp at hq)
      hchk hlo hp hcp hmin (by simp)
  have h607_4000 : ∀ p ∈ P, 607 ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ p + 1 → 607 ≤ r) →
      p ≠ 1213 → 4000 ≤ p := by
    intro p hp hcp hmin hne
    have hchk : ∀ k : Fin (4000 / (2 * 607) + 1),
        let p := 2 * 607 * k.val - 1
        k.val ≠ 0 → 382 ≤ p → p < 4000 → p ∉ ([1213] : List ℕ) → p ≠ 257 → ¬ 607 * 607 ∣ p + 1 →
        (∃ d ∈ ([3, 11] : List ℕ), 1 < d ∧ d < p ∧ d ∣ p) ∨ (∃ q ∈ ([] : List ℕ), q ∣ p + 1) := by decide +kernel
    refine sup_ge hP h257 E (by norm_num) (by decide) (by decide)
      (by intro s hs; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs; rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (fun q hq => by simp at hq)
      hchk hlo hp hcp hmin (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; exact hne h)
  have h1213_8000 : ∀ p ∈ P, 1213 ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ p + 1 → 1213 ≤ r) → 8000 ≤ p := by
    intro p hp hcp hmin
    have hchk : ∀ k : Fin (8000 / (2 * 1213) + 1),
        let p := 2 * 1213 * k.val - 1
        k.val ≠ 0 → 382 ≤ p → p < 8000 → p ∉ ([] : List ℕ) → p ≠ 257 → ¬ 1213 * 1213 ∣ p + 1 →
        (∃ d ∈ ([3, 5, 19] : List ℕ), 1 < d ∧ d < p ∧ d ∣ p) ∨ (∃ q ∈ ([] : List ℕ), q ∣ p + 1) := by decide +kernel
    refine sup_ge hP h257 E (by norm_num) (by decide) (by decide)
      (by intro s hs; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs; rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (fun q hq => by simp at hq)
      hchk hlo hp hcp hmin (by simp)
  refine weighted_contradiction_tight hP ha he E β hβ ?_ (by norm_num [β]) (by norm_num [β])
  intro p hp c hc hcp hmin hmod
  by_cases ec3 : c = 3
  · subst c
    have hp5 := uniq_step_self hP E Nat.prime_three (by decide) (by decide) h5 (by decide) p hp hcp
    subst p; norm_num [β]
  by_cases ec5 : c = 5
  · subst c
    have hp19 := uniq_step_self hP E (by norm_num) (by decide) (by decide) h19 (by decide) p hp hcp
    subst p; norm_num [β]
  by_cases ec7 : c = 7
  · subst c
    have hp433 := uniq_step_self hP E (by norm_num) (by decide) (by decide) h433 (by decide) p hp hcp
    subst p; norm_num [β]
  by_cases ec19 : c = 19
  · subst c
    have hp607 := uniq_step_self hP E (by norm_num) (by decide) (by decide) h607 (by decide) p hp hcp
    subst p; norm_num [β]
  by_cases ec31 : c = 31
  · subst c
    have hp433 := uniq_step_self hP E (by norm_num) (by decide) (by decide) h433 (by decide) p hp hcp
    subst p
    have := hmin 7 (by norm_num) (by decide) (by decide) (by decide)
    omega
  by_cases ec433 : c = 433
  · subst c
    by_cases hp3463 : p = 3463
    · subst p; norm_num [β]
    · have hge := h433_10000 p hp hcp hmin hp3463
      have hb := (hβ p hp).2.trans (B_anti (by norm_num : 2 ≤ 10000) hge)
      have hm := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℚ) ≤ 434 / 433)
      norm_num [β] at hm ⊢; linarith
  by_cases ec3463 : c = 3463
  · subst c
    have hge := h3463_20000 p hp hcp hmin
    have hb := (hβ p hp).2.trans (B_anti (by norm_num : 2 ≤ 20000) hge)
    have hm := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℚ) ≤ 3464 / 3463)
    norm_num [β] at hm ⊢; exact hm
  by_cases ec607 : c = 607
  · subst c
    by_cases hp1213 : p = 1213
    · subst p; norm_num [β]
    · have hge := h607_4000 p hp hcp hmin hp1213
      have hb := (hβ p hp).2.trans (B_anti (by norm_num : 2 ≤ 4000) hge)
      have hm := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℚ) ≤ 608 / 607)
      norm_num [β] at hm ⊢; linarith
  by_cases ec1213 : c = 1213
  · subst c
    have hge := h1213_8000 p hp hcp hmin
    have hb := (hβ p hp).2.trans (B_anti (by norm_num : 2 ≤ 8000) hge)
    have hm := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℚ) ≤ 1214 / 1213)
    norm_num [β] at hm ⊢; exact hm
  by_cases ec127 : c = 127
  · exact absurd (ec127 ▸ hc) hn127
  exact absurd (by simp [β, ec3463, ec433, ec7, ec1213, ec607, ec19, ec5, ec3, ec31, ec127]) hmod

/-- The case in which `7`, `31`, `223` and `607` all divide `n`. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 32 = 0 → padicValNat 2 n % 16 = 8 →
    5 ∣ n → 19 ∣ n → 7 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    padicValNat 2 n ≤ A

/-- The case in which `7`, `31` and `223` divide `n` and `607` does not divide `n`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 32 = 0 → padicValNat 2 n % 16 = 8 →
    5 ∣ n → 19 ∣ n → 7 ∣ n → 31 ∣ n → 223 ∣ n → ¬ 607 ∣ n →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1.H1 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max 23 (max A1 A2), ?_⟩
  intro n h hS he32 ha16 dvd5 dvd19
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
      (facts hP (only_core_prime (e := n.factorization 257)) E).1
        3 Nat.prime_three (by decide) (by decide) 5 h5P (by decide)
    have h7P : 7 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ)) := by
      by_contra hn7
      exact case_C1 hP ha he2 E h3P h5P h19P hn7
    have h31P : 31 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ)) := by
      by_contra hn31
      by_cases h37P : 37 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ))
      · by_cases h127P : 127 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ))
        · exact case_C2c hP h257 ha he2 E h3P h5P h7P h19P h37P h127P hn31
        · exact case_C2b hP h257 ha he2 E h3P h5P h7P h19P h37P hn31 h127P
      · exact case_C2a hP h257 ha he2 E h3P h5P h7P h19P hn31 h37P
    have h223P : 223 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ)) := by
      by_contra hn223
      by_cases h433P : 433 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ))
      · by_cases h607P : 607 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ))
        · exact case_C3d hP h257 ha he2 E h3P h5P h7P h19P h31P h433P h607P
        · exact case_C3c hP h257 ha he2 E h3P h5P h7P h19P h31P h433P h607P
      · by_cases h607P : 607 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ))
        · exact case_C3b hP h257 ha he2 E h3P h5P h7P h19P h31P h607P hn223 h433P
        · exact case_C3a hP h257 ha he2 E h3P h5P h7P h19P h31P hn223 h433P h607P
    have dvd7 := dvd_of_mem h7P
    have dvd31 := dvd_of_mem h31P
    have dvd223 := dvd_of_mem h223P
    by_cases dvd607 : 607 ∣ n
    · exact (hA1 n h hS he32 ha16 dvd5 dvd19 dvd7 dvd31 dvd223 dvd607).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hA2 n h hS he32 ha16 dvd5 dvd19 dvd7 dvd31 dvd223 dvd607).trans
        ((le_max_right _ _).trans (le_max_right _ _))
  · exact (by omega : padicValNat 2 n ≤ 23).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1
