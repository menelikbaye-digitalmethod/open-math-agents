import OMAStatements.S_oeis_a261878

-- Reduction oeis-a261878.R1 of A261878: Number of distinct fractional parts of the sums 1/j+...+1/k with 1 <= j <= k <= n, where the fractional part of x is given by x - floor(x)
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a261878_R1

/-- Core of Part (i): distinct-endpoint harmonic intervals `2 ≤ j < s`, `k ≠ t` with equal fractional parts.
    Degenerate cases (`j = 1`, `j = s`, `k = t`), the `H j k = 1 + H s t` identity, and Part (iii) are proved here. -/
def H1 : Prop :=
  ∀ j k s t : ℕ, 2 ≤ j → j ≤ k → 2 ≤ s → s ≤ t → j < s → k ≠ t →
    Int.fract (OMA.S_oeis_a261878.H j k) = Int.fract (OMA.S_oeis_a261878.H s t) →
      ((j, k) = (2, 6) ∧ (s, t) = (4, 5)) ∨ ((j, k) = (2, 4) ∧ (s, t) = (12, 12)) ∨
        ((j, k) = (2, 11) ∧ (s, t) = (5, 12)) ∨ ((j, k) = (3, 20) ∧ (s, t) = (7, 19))

/-- Core of Part (ii) for `m = 1` (`a ≥ 2`, `j ≤ j'`, distinct index pairs). -/
def H2 : Prop :=
  ∀ a b : ℕ, 2 ≤ a → b < a → Nat.gcd a b = 1 →
    ∀ j k j' k' : ℕ, 1 ≤ j → j ≤ k → (1 < k ∧ a - b = 1 → 1 < j) →
      1 ≤ j' → j' ≤ k' → (1 < k' ∧ a - b = 1 → 1 < j') →
      j ≤ j' → (j, k) ≠ (j', k') →
        Int.fract (OMA.S_oeis_a261878.S a b 1 j k) ≠ Int.fract (OMA.S_oeis_a261878.S a b 1 j' k')

/-- Core of Part (ii) for `m ≥ 2`: disjoint intervals have unequal sums (no `Int.fract` or side condition needed). -/
def H3 : Prop :=
  ∀ a b m : ℕ, b < a → 2 ≤ m → Nat.gcd a b = 1 →
    ∀ u v w z : ℕ, 1 ≤ u → u ≤ v → v < w → w ≤ z →
      OMA.S_oeis_a261878.S a b m u v ≠ OMA.S_oeis_a261878.S a b m w z

section

/-! ### Part A: Kürschák's theorem (`H j k` is never an integer for `2 ≤ j ≤ k`) -/

private lemma H_split {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    OMA.S_oeis_a261878.H a c = OMA.S_oeis_a261878.H a b + OMA.S_oeis_a261878.H (b + 1) c := by
  unfold OMA.S_oeis_a261878.H
  have hdisj : Disjoint (Finset.Icc a b) (Finset.Icc (b + 1) c) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2
    omega
  have hunion : Finset.Icc a c = Finset.Icc a b ∪ Finset.Icc (b + 1) c := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  rw [hunion, Finset.sum_union hdisj]

private lemma H_pos {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) : 0 < OMA.S_oeis_a261878.H j k := by
  unfold OMA.S_oeis_a261878.H
  apply Finset.sum_pos
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    have hipos : (0 : ℚ) < (i : ℚ) := by exact_mod_cast (by omega : 0 < i)
    positivity
  · exact Finset.nonempty_Icc.mpr hjk

private lemma odd_div_two_pow_factorization {i : ℕ} (hi : i ≠ 0) :
    Odd (i / 2 ^ (i.factorization 2)) := by
  have hdvd : 2 ^ (i.factorization 2) ∣ i := Nat.ordProj_dvd i 2
  have hndvd : ¬ 2 ^ (i.factorization 2 + 1) ∣ i :=
    Nat.pow_succ_factorization_not_dvd hi Nat.prime_two
  rw [Nat.odd_iff]
  by_contra h
  have heven : 2 ∣ i / 2 ^ (i.factorization 2) := by omega
  rcases heven with ⟨q, hq⟩
  apply hndvd
  refine ⟨q, ?_⟩
  have hmul : 2 ^ (i.factorization 2) * (i / 2 ^ (i.factorization 2)) = i :=
    Nat.mul_div_cancel' hdvd
  calc
    i = 2 ^ (i.factorization 2) * (i / 2 ^ (i.factorization 2)) := hmul.symm
    _ = 2 ^ (i.factorization 2) * (2 * q) := by rw [hq]
    _ = 2 ^ (i.factorization 2 + 1) * q := by ring

private lemma H_not_int {j k : ℕ} (hj : 2 ≤ j) (hjk : j ≤ k) (z : ℤ) :
    OMA.S_oeis_a261878.H j k ≠ z := by
  rcases eq_or_lt_of_le hjk with rfl | hlt
  · intro hz
    have hval : OMA.S_oeis_a261878.H j j = (1 : ℚ) / j := by
      simp [OMA.S_oeis_a261878.H]
    rw [hval] at hz
    have hpos : (0 : ℚ) < (z : ℚ) := by
      rw [← hz]
      positivity
    have hlt1 : (z : ℚ) < 1 := by
      rw [← hz, div_lt_one (by positivity)]
      exact_mod_cast (by omega : 1 < j)
    have hz0 : (0 : ℤ) < z := by exact_mod_cast hpos
    have hz1 : z < 1 := by exact_mod_cast hlt1
    omega
  · intro hz
    have hne : (Finset.Icc j k).Nonempty := Finset.nonempty_Icc.mpr (le_of_lt hlt)
    obtain ⟨i₀, hi₀, hmax⟩ :=
      Finset.exists_max_image (Finset.Icc j k) (fun i => i.factorization 2) hne
    set m : ℕ := i₀.factorization 2
    have hm1 : 1 ≤ m := by
      by_cases hje : 2 ∣ j
      · have hjmem : j ∈ Finset.Icc j k := Finset.mem_Icc.mpr ⟨le_rfl, le_of_lt hlt⟩
        have h1 : 1 ≤ j.factorization 2 := by
          rw [← Nat.pow_one 2] at hje
          exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp hje
        exact le_trans h1 (hmax j hjmem)
      · have hj1e : 2 ∣ j + 1 := by omega
        have hj1mem : j + 1 ∈ Finset.Icc j k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have h1 : 1 ≤ (j + 1).factorization 2 := by
          rw [← Nat.pow_one 2] at hj1e
          exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp hj1e
        exact le_trans h1 (hmax (j + 1) hj1mem)
    have huniq : ∀ i ∈ Finset.Icc j k, i ≠ i₀ → i.factorization 2 < m := by
      intro i hi hne_i
      have hle : i.factorization 2 ≤ m := hmax i hi
      by_contra hge
      have heq : i.factorization 2 = m := by omega
      have hi_pos : i ≠ 0 := by
        simp only [Finset.mem_Icc] at hi; omega
      have hi₀_pos : i₀ ≠ 0 := by
        simp only [Finset.mem_Icc] at hi₀; omega
      set q := i / 2 ^ m
      set q₀ := i₀ / 2 ^ m
      have hq_mul : 2 ^ m * q = i := by
        have : 2 ^ m ∣ i := by rw [← heq]; exact Nat.ordProj_dvd i 2
        exact Nat.mul_div_cancel' this
      have hq₀_mul : 2 ^ m * q₀ = i₀ := by
        have : 2 ^ m ∣ i₀ := Nat.ordProj_dvd i₀ 2
        exact Nat.mul_div_cancel' this
      have hq_odd : Odd q := by
        simpa [q, heq] using odd_div_two_pow_factorization hi_pos
      have hq₀_odd : Odd q₀ := by
        simpa [q₀, m] using odd_div_two_pow_factorization hi₀_pos
      have hq_ne : q ≠ q₀ := by
        intro h; apply hne_i; rw [← hq_mul, ← hq₀_mul, h]
      rcases lt_or_gt_of_ne hq_ne with hqq | hqq
      · set mid := 2 ^ m * (q + 1)
        have hmid_mem : mid ∈ Finset.Icc j k := by
          simp only [Finset.mem_Icc] at hi hi₀ ⊢
          have hpow : 0 < 2 ^ m := Nat.pow_pos (by omega)
          have h1 : i < mid := by
            rw [← hq_mul]; exact Nat.mul_lt_mul_of_pos_left (by omega) hpow
          have h2 : mid < i₀ := by
            rw [← hq₀_mul]
            rcases hq_odd with ⟨a, ha⟩
            rcases hq₀_odd with ⟨b, hb⟩
            exact Nat.mul_lt_mul_of_pos_left (by omega) hpow
          omega
        have hmid_dvd : 2 ^ (m + 1) ∣ mid := by
          rcases hq_odd with ⟨a, ha⟩
          refine ⟨a + 1, ?_⟩
          change 2 ^ m * (q + 1) = 2 ^ (m + 1) * (a + 1)
          rw [ha]; ring
        have hmid_pos : mid ≠ 0 := by
          simp only [Finset.mem_Icc] at hmid_mem; omega
        have hmid_ge : m + 1 ≤ mid.factorization 2 :=
          (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hmid_pos).mp hmid_dvd
        have hmid_le : mid.factorization 2 ≤ m := hmax mid hmid_mem
        omega
      · set mid := 2 ^ m * (q₀ + 1)
        have hmid_mem : mid ∈ Finset.Icc j k := by
          simp only [Finset.mem_Icc] at hi hi₀ ⊢
          have hpow : 0 < 2 ^ m := Nat.pow_pos (by omega)
          have h1 : i₀ < mid := by
            rw [← hq₀_mul]; exact Nat.mul_lt_mul_of_pos_left (by omega) hpow
          have h2 : mid < i := by
            rw [← hq_mul]
            rcases hq_odd with ⟨a, ha⟩
            rcases hq₀_odd with ⟨b, hb⟩
            exact Nat.mul_lt_mul_of_pos_left (by omega) hpow
          omega
        have hmid_dvd : 2 ^ (m + 1) ∣ mid := by
          rcases hq₀_odd with ⟨b, hb⟩
          refine ⟨b + 1, ?_⟩
          change 2 ^ m * (q₀ + 1) = 2 ^ (m + 1) * (b + 1)
          rw [hb]; ring
        have hmid_pos : mid ≠ 0 := by
          simp only [Finset.mem_Icc] at hmid_mem; omega
        have hmid_ge : m + 1 ≤ mid.factorization 2 :=
          (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hmid_pos).mp hmid_dvd
        have hmid_le : mid.factorization 2 ≤ m := hmax mid hmid_mem
        omega
    set O : ℕ := ∏ i ∈ Finset.Icc j k, (i / 2 ^ (i.factorization 2))
    have hO_odd : Odd O := by
      refine Finset.prod_induction (p := Odd) _ ?_ odd_one ?_
      · intro a b ha hb; exact ha.mul hb
      · intro i hi
        simp only [Finset.mem_Icc] at hi
        exact odd_div_two_pow_factorization (by omega)
    have hterm : ∀ i ∈ Finset.Icc j k,
        (2 ^ m * O : ℚ) * ((1 : ℚ) / i) =
          (((2 ^ (m - i.factorization 2) * (O / (i / 2 ^ (i.factorization 2)))) : ℕ) : ℚ) := by
      intro i hi
      have hi_pos : i ≠ 0 := by simp only [Finset.mem_Icc] at hi; omega
      have hle : i.factorization 2 ≤ m := hmax i hi
      have hdvd_pow : 2 ^ (i.factorization 2) ∣ i := Nat.ordProj_dvd i 2
      have hdvd_O : (i / 2 ^ (i.factorization 2)) ∣ O :=
        Finset.dvd_prod_of_mem (fun x => x / 2 ^ (x.factorization 2)) hi
      have hnat : 2 ^ m * O =
          i * (2 ^ (m - i.factorization 2) * (O / (i / 2 ^ (i.factorization 2)))) := by
        have h1 : 2 ^ m = 2 ^ (i.factorization 2) * 2 ^ (m - i.factorization 2) := by
          rw [← pow_add, Nat.add_sub_cancel' hle]
        have h2 : i = 2 ^ (i.factorization 2) * (i / 2 ^ (i.factorization 2)) :=
          (Nat.mul_div_cancel' hdvd_pow).symm
        have h3 : O = (i / 2 ^ (i.factorization 2)) * (O / (i / 2 ^ (i.factorization 2))) :=
          (Nat.mul_div_cancel' hdvd_O).symm
        calc
          2 ^ m * O = (2 ^ (i.factorization 2) * 2 ^ (m - i.factorization 2)) *
              ((i / 2 ^ (i.factorization 2)) * (O / (i / 2 ^ (i.factorization 2)))) := by
            rw [← h1, ← h3]
          _ = (2 ^ (i.factorization 2) * (i / 2 ^ (i.factorization 2))) *
              (2 ^ (m - i.factorization 2) * (O / (i / 2 ^ (i.factorization 2)))) := by ring
          _ = i * (2 ^ (m - i.factorization 2) * (O / (i / 2 ^ (i.factorization 2)))) := by
            rw [← h2]
      have hiq : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hi_pos
      field_simp [hiq]
      exact_mod_cast hnat
    have hsum_eq : (2 ^ m * O : ℚ) * OMA.S_oeis_a261878.H j k =
        ((∑ i ∈ Finset.Icc j k,
          2 ^ (m - i.factorization 2) * (O / (i / 2 ^ (i.factorization 2))) : ℕ) : ℚ) := by
      unfold OMA.S_oeis_a261878.H
      rw [Finset.mul_sum, Nat.cast_sum]
      exact Finset.sum_congr rfl hterm
    have hz_pos : 0 < z := by
      have hHp : (0 : ℚ) < (z : ℚ) := by
        rw [← hz]; exact H_pos (by omega) (le_of_lt hlt)
      exact_mod_cast hHp
    set n : ℕ := z.toNat
    have hzn : (z : ℚ) = (n : ℚ) := by
      have : (n : ℤ) = z := Int.toNat_of_nonneg (le_of_lt hz_pos)
      exact_mod_cast this.symm
    have hnat_eq : 2 ^ m * O * n =
        ∑ i ∈ Finset.Icc j k,
          2 ^ (m - i.factorization 2) * (O / (i / 2 ^ (i.factorization 2))) := by
      apply Nat.cast_injective (R := ℚ)
      rw [← hsum_eq, hz, hzn]
      push_cast
      ring
    have hlhs_even : Even (2 ^ m * O * n) := by
      have h2 : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
      rcases h2 with ⟨t, ht⟩
      refine ⟨t * O * n, ?_⟩
      rw [ht]; ring
    have hrhs_odd : Odd (∑ i ∈ Finset.Icc j k,
        2 ^ (m - i.factorization 2) * (O / (i / 2 ^ (i.factorization 2)))) := by
      rw [← Finset.add_sum_erase _ _ hi₀]
      have h0_odd : Odd (2 ^ (m - i₀.factorization 2) * (O / (i₀ / 2 ^ (i₀.factorization 2)))) := by
        have hsub : m - i₀.factorization 2 = 0 := Nat.sub_self m
        rw [hsub, pow_zero, one_mul]
        have hdvd_O : (i₀ / 2 ^ (i₀.factorization 2)) ∣ O :=
          Finset.dvd_prod_of_mem (fun x => x / 2 ^ (x.factorization 2)) hi₀
        have hmul : (i₀ / 2 ^ (i₀.factorization 2)) * (O / (i₀ / 2 ^ (i₀.factorization 2))) = O :=
          Nat.mul_div_cancel' hdvd_O
        exact (Nat.odd_mul.mp (hmul.symm ▸ hO_odd)).2
      have hrest_even : Even (∑ i ∈ (Finset.Icc j k).erase i₀,
          2 ^ (m - i.factorization 2) * (O / (i / 2 ^ (i.factorization 2)))) := by
        refine Finset.sum_induction (p := Even) _ ?_ ⟨0, rfl⟩ ?_
        · intro a b ha hb; exact ha.add hb
        · intro i hi
          rw [Finset.mem_erase] at hi
          have hlt_i : i.factorization 2 < m := huniq i hi.2 hi.1
          have h2 : 2 ∣ 2 ^ (m - i.factorization 2) := dvd_pow_self 2 (by omega)
          rcases h2 with ⟨t, ht⟩
          refine ⟨t * (O / (i / 2 ^ (i.factorization 2))), ?_⟩
          rw [ht]; ring
      exact h0_odd.add_even hrest_even
    rw [hnat_eq] at hlhs_even
    exact (Nat.not_even_iff_odd.mpr hrhs_odd) hlhs_even

private lemma fract_H_ne_zero {j k : ℕ} (hj : 2 ≤ j) (hjk : j ≤ k) :
    Int.fract (OMA.S_oeis_a261878.H j k) ≠ 0 := by
  intro h
  rw [Int.fract_eq_zero_iff] at h
  rcases h with ⟨z, hz⟩
  exact H_not_int hj hjk z hz.symm

private lemma fract_eq_iff_sub_int (x y : ℚ) :
    Int.fract x = Int.fract y ↔ ∃ z : ℤ, x - y = z := by
  constructor
  · intro h
    refine ⟨⌊x⌋ - ⌊y⌋, ?_⟩
    have hx : Int.fract x = x - ⌊x⌋ := rfl
    have hy : Int.fract y = y - ⌊y⌋ := rfl
    rw [hx, hy] at h
    push_cast
    linarith
  · rintro ⟨z, hz⟩
    have hx : x = y + z := by linarith
    rw [hx, Int.fract_add_intCast]

/-! ### Part B: Explicit collisions and full Part (i) from `H1` -/

private lemma H_2_6_eq : OMA.S_oeis_a261878.H 2 6 = 1 + OMA.S_oeis_a261878.H 4 5 := by
  have h1 := H_split (a := 2) (b := 5) (c := 6) (by omega) (by omega)
  have h2 := H_split (a := 2) (b := 3) (c := 5) (by omega) (by omega)
  have h3 : OMA.S_oeis_a261878.H 2 3 + OMA.S_oeis_a261878.H 6 6 = 1 := by
    unfold OMA.S_oeis_a261878.H
    rw [show Finset.Icc 2 3 = {2, 3} by decide, show Finset.Icc 6 6 = {6} by decide]
    norm_num
  linarith

private lemma H_2_4_eq : OMA.S_oeis_a261878.H 2 4 = 1 + OMA.S_oeis_a261878.H 12 12 := by
  unfold OMA.S_oeis_a261878.H
  rw [show Finset.Icc 2 4 = {2, 3, 4} by decide, show Finset.Icc 12 12 = {12} by decide]
  norm_num

private lemma H_2_11_eq : OMA.S_oeis_a261878.H 2 11 = 1 + OMA.S_oeis_a261878.H 5 12 := by
  have h1 := H_split (a := 2) (b := 4) (c := 11) (by omega) (by omega)
  have h2 := H_split (a := 5) (b := 11) (c := 12) (by omega) (by omega)
  have h3 := H_2_4_eq
  linarith

private lemma H_3_20_eq : OMA.S_oeis_a261878.H 3 20 = 1 + OMA.S_oeis_a261878.H 7 19 := by
  have h1 := H_split (a := 3) (b := 19) (c := 20) (by omega) (by omega)
  have h2 := H_split (a := 3) (b := 6) (c := 19) (by omega) (by omega)
  have h3 : OMA.S_oeis_a261878.H 3 6 + OMA.S_oeis_a261878.H 20 20 = 1 := by
    unfold OMA.S_oeis_a261878.H
    rw [show Finset.Icc 3 6 = {3, 4, 5, 6} by decide, show Finset.Icc 20 20 = {20} by decide]
    norm_num
  linarith

private lemma H_1_eq {k : ℕ} (hk : 2 ≤ k) :
    OMA.S_oeis_a261878.H 1 k = 1 + OMA.S_oeis_a261878.H 2 k := by
  rw [H_split (show 1 ≤ 1 by omega) (by omega)]
  simp [OMA.S_oeis_a261878.H]

private lemma part1_of_H1 (h1 : H1) :
    ∀ j k s t : ℕ, 0 < min 2 k → min 2 k ≤ j → j ≤ k → 0 < min 2 t → min 2 t ≤ s → s ≤ t →
      j ≤ s → (j, k) ≠ (s, t) → Int.fract (OMA.S_oeis_a261878.H j k) = Int.fract (OMA.S_oeis_a261878.H s t) →
        OMA.S_oeis_a261878.H j k = 1 + OMA.S_oeis_a261878.H s t ∧
          (((j, k) = (2, 6) ∧ (s, t) = (4, 5)) ∨ ((j, k) = (2, 4) ∧ (s, t) = (12, 12)) ∨
            ((j, k) = (2, 11) ∧ (s, t) = (5, 12)) ∨ ((j, k) = (3, 20) ∧ (s, t) = (7, 19))) := by
  intro j k s t hk0 hkj hjk ht0 hts hst hjs hne hfr
  have hj2 : 2 ≤ j := by
    by_contra hj_lt
    have hj1 : j = 1 := by omega
    have hk1 : k = 1 := by omega
    subst hj1; subst hk1
    have h11 : Int.fract (OMA.S_oeis_a261878.H 1 1) = 0 := by
      simp [OMA.S_oeis_a261878.H]
    rw [h11] at hfr
    have hs2 : 2 ≤ s := by
      by_contra hs_lt
      have hs1 : s = 1 := by omega
      have ht1 : t = 1 := by omega
      exact hne (by subst hs1; subst ht1; rfl)
    exact fract_H_ne_zero hs2 hst hfr.symm
  have hs2 : 2 ≤ s := by omega
  have hjs_lt : j < s := by
    rcases eq_or_lt_of_le hjs with rfl | hlt
    · exfalso
      have hkt : k ≠ t := fun h => hne (by rw [h])
      rcases lt_or_gt_of_ne hkt with hlt | hgt
      · obtain ⟨z, hz⟩ := (fract_eq_iff_sub_int _ _).mp hfr.symm
        have hdiff : OMA.S_oeis_a261878.H j t - OMA.S_oeis_a261878.H j k =
            OMA.S_oeis_a261878.H (k + 1) t := by
          rw [H_split hjk (le_of_lt hlt)]; ring
        rw [hdiff] at hz
        exact H_not_int (by omega) (by omega) z hz
      · obtain ⟨z, hz⟩ := (fract_eq_iff_sub_int _ _).mp hfr
        have hdiff : OMA.S_oeis_a261878.H j k - OMA.S_oeis_a261878.H j t =
            OMA.S_oeis_a261878.H (t + 1) k := by
          rw [H_split hst (le_of_lt hgt)]; ring
        rw [hdiff] at hz
        exact H_not_int (by omega) (by omega) z hz
    · exact hlt
  have hkt_ne : k ≠ t := by
    intro hkt
    subst hkt
    obtain ⟨z, hz⟩ := (fract_eq_iff_sub_int _ _).mp hfr
    have hdiff : OMA.S_oeis_a261878.H j k - OMA.S_oeis_a261878.H s k =
        OMA.S_oeis_a261878.H j (s - 1) := by
      have hs1 : s - 1 + 1 = s := by omega
      have := H_split (a := j) (b := s - 1) (c := k) (by omega) (by omega)
      rw [hs1] at this
      linarith
    rw [hdiff] at hz
    exact H_not_int hj2 (by omega) z hz
  have hcases := h1 j k s t hj2 hjk hs2 hst hjs_lt hkt_ne hfr
  refine ⟨?_, hcases⟩
  rcases hcases with ⟨hjk', hst'⟩ | ⟨hjk', hst'⟩ | ⟨hjk', hst'⟩ | ⟨hjk', hst'⟩ <;>
    rcases Prod.mk.inj hjk' with ⟨rfl, rfl⟩ <;>
    rcases Prod.mk.inj hst' with ⟨rfl, rfl⟩
  · exact H_2_6_eq
  · exact H_2_4_eq
  · exact H_2_11_eq
  · exact H_3_20_eq

/-! ### Part C: Counting formula `a n = n * (n - 1) / 2 - 3` for `n > 20` from Part (i) -/

private lemma card_base_pairs (n : ℕ) (hn : 1 ≤ n) :
    (((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p => p.1 ≤ p.2)).filter
      (fun p => (p.1 = 1 ∧ p.2 = 1) ∨ 2 ≤ p.1)).card = n * (n - 1) / 2 + 1 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    let B : ℕ → Finset (ℕ × ℕ) := fun r =>
      ((Finset.Icc 1 r ×ˢ Finset.Icc 1 r).filter (fun p => p.1 ≤ p.2)).filter
        (fun p => (p.1 = 1 ∧ p.2 = 1) ∨ 2 ≤ p.1)
    let E : Finset (ℕ × ℕ) := (Finset.Icc 2 (m + 1)).image (fun j => (j, m + 1))
    have hdisj : Disjoint (B m) E := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [B, E, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_image] at hp1 hp2
      rcases hp2 with ⟨j, _, rfl⟩
      omega
    have hunion : B (m + 1) = B m ∪ E := by
      ext ⟨j, k⟩
      simp only [B, E, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · intro ⟨⟨⟨⟨hj1, hjm⟩, ⟨hk1, hkm⟩⟩, hjk⟩, hcond⟩
        by_cases hk : k = m + 1
        · right
          refine ⟨j, ⟨?_, by omega⟩, rfl, hk.symm⟩
          omega
        · left
          exact ⟨⟨⟨⟨hj1, by omega⟩, ⟨hk1, by omega⟩⟩, hjk⟩, hcond⟩
      · rintro (⟨⟨⟨⟨hj1, hjm⟩, ⟨hk1, hkm⟩⟩, hjk⟩, hcond⟩ | ⟨j', ⟨hj'2, hj'm⟩, rfl, rfl⟩)
        · exact ⟨⟨⟨⟨hj1, by omega⟩, ⟨hk1, by omega⟩⟩, hjk⟩, hcond⟩
        · exact ⟨⟨⟨⟨by omega, hj'm⟩, ⟨by omega, le_rfl⟩⟩, hj'm⟩, Or.inr hj'2⟩
    have hEcard : E.card = m := by
      have hinj : Function.Injective (fun j : ℕ => (j, m + 1)) := fun _ _ h => (Prod.mk.inj h).1
      rw [Finset.card_image_of_injective _ hinj, Nat.card_Icc]
      omega
    change (B (m + 1)).card = (m + 1) * (m + 1 - 1) / 2 + 1
    rw [hunion, Finset.card_union_of_disjoint hdisj, ih, hEcard]
    have hstep : (m + 1) * m = m * (m - 1) + 2 * m := by
      cases m with
      | zero => omega
      | succ k => simp only [Nat.add_sub_cancel]; ring
    have hdiv : (m + 1) * m / 2 = m * (m - 1) / 2 + m := by
      rw [hstep, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
    simp only [Nat.add_sub_cancel]
    omega

private lemma part3_of_H1 (h1 : H1) :
    ∀ n : ℕ, 20 < n → OMA.S_oeis_a261878.a n = n * (n - 1) / 2 - 3 := by
  intro n hn
  have hpart1 := part1_of_H1 h1
  let f : ℕ × ℕ → ℚ := fun p => Int.fract (OMA.S_oeis_a261878.H p.1 p.2)
  let P : Finset (ℕ × ℕ) := (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p => p.1 ≤ p.2)
  let B : Finset (ℕ × ℕ) := P.filter (fun p => (p.1 = 1 ∧ p.2 = 1) ∨ 2 ≤ p.1)
  let D : Finset (ℕ × ℕ) := {(2, 6), (2, 4), (2, 11), (3, 20)}
  let C : Finset (ℕ × ℕ) := B \ D
  have hsub_BP : B ⊆ P := Finset.filter_subset _ _
  have hsub_CB : C ⊆ B := Finset.sdiff_subset
  have himg : C.image f = P.image f := by
    apply Finset.Subset.antisymm
    · exact Finset.image_subset_image (Finset.Subset.trans hsub_CB hsub_BP)
    · intro q hq
      rw [Finset.mem_image] at hq ⊢
      rcases hq with ⟨⟨j, k⟩, hjkP, rfl⟩
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hjkP
      rcases hjkP with ⟨⟨⟨hj1, hjn⟩, ⟨hk1, hkn⟩⟩, hjk⟩
      -- First move (1, k) with k ≥ 2 to (2, k) ∈ B
      have hB_rep : ∃ p ∈ B, f p = f (j, k) := by
        by_cases h1k : j = 1 ∧ 2 ≤ k
        · rcases h1k with ⟨rfl, hk2⟩
          refine ⟨(2, k), ?_, ?_⟩
          · simp only [B, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
            exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, hkn⟩⟩, hk2⟩, Or.inr le_rfl⟩
          · dsimp only [f]
            rw [H_1_eq hk2, add_comm]
            exact (Int.fract_add_intCast (OMA.S_oeis_a261878.H 2 k) 1).symm
        · refine ⟨(j, k), ?_, rfl⟩
          simp only [B, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
          refine ⟨⟨⟨⟨hj1, hjn⟩, ⟨hk1, hkn⟩⟩, hjk⟩, ?_⟩
          omega
      rcases hB_rep with ⟨p, hpB, hfp⟩
      rw [← hfp]
      by_cases hpD : p ∈ D
      · simp only [D, Finset.mem_insert, Finset.mem_singleton] at hpD
        rcases hpD with rfl | rfl | rfl | rfl
        · refine ⟨(4, 5), ?_, ?_⟩
          · simp only [C, B, P, D, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_product,
              Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
            omega
          · dsimp only [f]
            rw [H_2_6_eq, add_comm]
            exact (Int.fract_add_intCast (OMA.S_oeis_a261878.H 4 5) 1).symm
        · refine ⟨(12, 12), ?_, ?_⟩
          · simp only [C, B, P, D, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_product,
              Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
            omega
          · dsimp only [f]
            rw [H_2_4_eq, add_comm]
            exact (Int.fract_add_intCast (OMA.S_oeis_a261878.H 12 12) 1).symm
        · refine ⟨(5, 12), ?_, ?_⟩
          · simp only [C, B, P, D, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_product,
              Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
            omega
          · dsimp only [f]
            rw [H_2_11_eq, add_comm]
            exact (Int.fract_add_intCast (OMA.S_oeis_a261878.H 5 12) 1).symm
        · refine ⟨(7, 19), ?_, ?_⟩
          · simp only [C, B, P, D, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_product,
              Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
            omega
          · dsimp only [f]
            rw [H_3_20_eq, add_comm]
            exact (Int.fract_add_intCast (OMA.S_oeis_a261878.H 7 19) 1).symm
      · exact ⟨p, Finset.mem_sdiff.mpr ⟨hpB, hpD⟩, rfl⟩
  have hinj : Set.InjOn f (C : Set (ℕ × ℕ)) := by
    intro ⟨j, k⟩ hjkC ⟨s, t⟩ hstC hfeq
    by_contra hne
    simp only [Finset.mem_coe, C, B, P, D, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_product, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hjkC hstC
    rcases hjkC with ⟨⟨⟨⟨⟨hj1, _⟩, ⟨hk1, _⟩⟩, hjk⟩, hcond1⟩, hnotD1⟩
    rcases hstC with ⟨⟨⟨⟨⟨hs1, _⟩, ⟨ht1, _⟩⟩, hst⟩, hcond2⟩, hnotD2⟩
    rcases le_total j s with hjs | hsj
    · have hc := (hpart1 j k s t (by omega) (by omega) hjk (by omega) (by omega) hst hjs hne hfeq).2
      rcases hc with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h] at hnotD1
    · have hc := (hpart1 s t j k (by omega) (by omega) hst (by omega) (by omega) hjk hsj (Ne.symm hne) hfeq.symm).2
      rcases hc with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h] at hnotD2
  have hDsub : D ⊆ B := by
    intro p hp
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hp
    simp only [B, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    rcases hp with rfl | rfl | rfl | rfl <;> omega
  have hDcard : D.card = 4 := by decide
  have hBcard : B.card = n * (n - 1) / 2 + 1 := card_base_pairs n (by omega)
  change (P.image f).card = n * (n - 1) / 2 - 3
  rw [← himg, Finset.card_image_of_injOn hinj, Finset.card_sdiff, Finset.inter_eq_left.mpr hDsub,
    hBcard, hDcard]
  have hbig : 4 ≤ n * (n - 1) / 2 := by
    have : 21 * 20 ≤ n * (n - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  omega

/-! ### Part D: Reduction of Part (ii) (`m ≥ 2` telescoping `< 1` bound and disjoint intervals) -/

private lemma S_split {a b m u v w : ℕ} (huv : u ≤ v) (hvw : v ≤ w) :
    OMA.S_oeis_a261878.S a b m u w =
      OMA.S_oeis_a261878.S a b m u v + OMA.S_oeis_a261878.S a b m (v + 1) w := by
  unfold OMA.S_oeis_a261878.S
  have hdisj : Disjoint (Finset.Icc u v) (Finset.Icc (v + 1) w) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2
    omega
  have hunion : Finset.Icc u w = Finset.Icc u v ∪ Finset.Icc (v + 1) w := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  rw [hunion, Finset.sum_union hdisj]

private lemma S_term_pos {a b m i : ℕ} (hba : b < a) (hi : 1 ≤ i) :
    (0 : ℚ) < (1 : ℚ) / ((a : ℚ) * i - b) ^ m := by
  have hden : (0 : ℚ) < (a : ℚ) * i - b := by
    have h1 : (b : ℚ) < (a : ℚ) := by exact_mod_cast hba
    have h2 : (1 : ℚ) ≤ (i : ℚ) := by exact_mod_cast hi
    nlinarith
  positivity

private lemma S_pos {a b m u v : ℕ} (hba : b < a) (hu : 1 ≤ u) (huv : u ≤ v) :
    0 < OMA.S_oeis_a261878.S a b m u v := by
  unfold OMA.S_oeis_a261878.S
  apply Finset.sum_pos
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    exact S_term_pos hba (by omega)
  · exact Finset.nonempty_Icc.mpr huv

private lemma S_mono_right {a b m u v w : ℕ} (hba : b < a) (hu : 1 ≤ u) (_huv : u ≤ v) (hvw : v ≤ w) :
    OMA.S_oeis_a261878.S a b m u v ≤ OMA.S_oeis_a261878.S a b m u w := by
  unfold OMA.S_oeis_a261878.S
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hvw)
  intro i hi _
  simp only [Finset.mem_Icc] at hi
  exact le_of_lt (S_term_pos hba (by omega))

private lemma sum_telescope_Icc (g : ℕ → ℚ) {u v : ℕ} (huv : u ≤ v) :
    ∑ i ∈ Finset.Icc u v, (g i - g (i + 1)) = g u - g (v + 1) := by
  induction v, huv using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hdisj : Disjoint (Finset.Icc u k) {k + 1} := by
      rw [Finset.disjoint_singleton_right, Finset.mem_Icc]; omega
    have hunion : Finset.Icc u (k + 1) = Finset.Icc u k ∪ {k + 1} := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
    rw [hunion, Finset.sum_union hdisj, ih, Finset.sum_singleton]
    ring

private lemma S_lt_one {a b m u v : ℕ} (hba : b < a) (hm : 2 ≤ m) (hu : 1 ≤ u) (huv : u ≤ v)
    (hcond : a - b = 1 → 2 ≤ u) :
    OMA.S_oeis_a261878.S a b m u v < 1 := by
  unfold OMA.S_oeis_a261878.S
  by_cases hab1 : a - b = 1
  · have hu2 : 2 ≤ u := hcond hab1
    have hlt : ∑ i ∈ Finset.Icc u v, (1 : ℚ) / ((a : ℚ) * i - b) ^ m <
        ∑ i ∈ Finset.Icc u v, ((1 : ℚ) / (i - 1 : ℕ) - (1 : ℚ) / (i : ℕ)) := by
      apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_Icc.mpr huv)
      intro i hi
      simp only [Finset.mem_Icc] at hi
      have hi2 : 2 ≤ i := by omega
      have hden_ge : (i : ℚ) ≤ (a : ℚ) * i - b := by
        have hnat : i + b ≤ a * i := by
          have ha1 : 1 ≤ a := by omega
          have h1 : i - 1 ≤ a * (i - 1) := Nat.le_mul_of_pos_left _ (by omega)
          have h2 : a * i = a * (i - 1) + a := by
            cases i with
            | zero => omega
            | succ k => simp [Nat.mul_succ]
          omega
        have hq : (i : ℚ) + (b : ℚ) ≤ (a : ℚ) * (i : ℚ) := by exact_mod_cast hnat
        linarith
      have hpow_ge : (i : ℚ) ^ 2 ≤ ((a : ℚ) * i - b) ^ m := by
        have h1 : (i : ℚ) ^ 2 ≤ (i : ℚ) ^ m := by
          exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ i)) hm
        have h2 : (i : ℚ) ^ m ≤ ((a : ℚ) * i - b) ^ m :=
          pow_le_pow_left₀ (by positivity) hden_ge m
        exact le_trans h1 h2
      have hsub : ((1 : ℚ) / (i - 1 : ℕ) - (1 : ℚ) / (i : ℕ)) =
          1 / (((i - 1 : ℕ) : ℚ) * (i : ℚ)) := by
        have hi_ne : (i : ℚ) ≠ 0 := by positivity
        have hi1_ne : ((i - 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : i - 1 ≠ 0)
        have hcast : ((i - 1 : ℕ) : ℚ) = (i : ℚ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one]
        field_simp [hi_ne, hi1_ne]
        rw [hcast]; ring
      rw [hsub]
      have hprod_lt : (((i - 1 : ℕ) : ℚ) * (i : ℚ)) < ((a : ℚ) * i - b) ^ m := by
        have hcast : ((i - 1 : ℕ) : ℚ) = (i : ℚ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one]
        have hipos : (0 : ℚ) < (i : ℚ) := by positivity
        have hsq : ((i : ℚ) - 1) * (i : ℚ) < (i : ℚ) ^ 2 := by nlinarith
        rw [hcast]
        exact lt_of_lt_of_le hsq hpow_ge
      have hprod_pos : (0 : ℚ) < (((i - 1 : ℕ) : ℚ) * (i : ℚ)) := by
        have : (0 : ℚ) < ((i - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < i - 1)
        positivity
      exact one_div_lt_one_div_of_lt hprod_pos hprod_lt
    have htele : ∑ i ∈ Finset.Icc u v, ((1 : ℚ) / (i - 1 : ℕ) - (1 : ℚ) / (i : ℕ)) =
        (1 : ℚ) / (u - 1 : ℕ) - (1 : ℚ) / (v : ℕ) := by
      have hcong : ∑ i ∈ Finset.Icc u v, ((1 : ℚ) / (i - 1 : ℕ) - (1 : ℚ) / (i : ℕ)) =
          ∑ i ∈ Finset.Icc u v, ((fun r => (1 : ℚ) / (r - 1 : ℕ)) i -
            (fun r => (1 : ℚ) / (r - 1 : ℕ)) (i + 1)) := by
        apply Finset.sum_congr rfl
        intro i _; simp
      rw [hcong, sum_telescope_Icc (fun r => (1 : ℚ) / (r - 1 : ℕ)) huv]
      simp
    rw [htele] at hlt
    have hu1 : (1 : ℚ) / (u - 1 : ℕ) ≤ 1 := by
      have : (1 : ℚ) ≤ ((u - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 1 ≤ u - 1)
      exact div_le_one_of_le₀ this (by positivity)
    have hvpos : (0 : ℚ) < (1 : ℚ) / (v : ℕ) := by
      have : (0 : ℚ) < (v : ℚ) := by exact_mod_cast (by omega : 0 < v)
      positivity
    linarith
  · have hab2 : 2 ≤ a - b := by omega
    have hlt : ∑ i ∈ Finset.Icc u v, (1 : ℚ) / ((a : ℚ) * i - b) ^ m <
        ∑ i ∈ Finset.Icc u v, ((1 : ℚ) / (i : ℕ) - (1 : ℚ) / (i + 1 : ℕ)) := by
      apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_Icc.mpr huv)
      intro i hi
      simp only [Finset.mem_Icc] at hi
      have hi1 : 1 ≤ i := by omega
      have hden_ge : ((i + 1 : ℕ) : ℚ) ≤ (a : ℚ) * i - b := by
        have hnat : (i + 1) + b ≤ a * i := by
          have ha2 : 2 ≤ a := by omega
          have h1 : i - 1 ≤ a * (i - 1) := Nat.le_mul_of_pos_left _ (by omega)
          have h2 : a * i = a * (i - 1) + a := by
            cases i with
            | zero => omega
            | succ k => simp [Nat.mul_succ]
          omega
        have hq : ((i + 1 : ℕ) : ℚ) + (b : ℚ) ≤ (a : ℚ) * (i : ℚ) := by exact_mod_cast hnat
        linarith
      have hpow_ge : ((i + 1 : ℕ) : ℚ) ^ 2 ≤ ((a : ℚ) * i - b) ^ m := by
        have h1 : ((i + 1 : ℕ) : ℚ) ^ 2 ≤ ((i + 1 : ℕ) : ℚ) ^ m :=
          pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ i + 1)) hm
        have h2 : ((i + 1 : ℕ) : ℚ) ^ m ≤ ((a : ℚ) * i - b) ^ m :=
          pow_le_pow_left₀ (by positivity) hden_ge m
        exact le_trans h1 h2
      have hsub : ((1 : ℚ) / (i : ℕ) - (1 : ℚ) / (i + 1 : ℕ)) =
          1 / ((i : ℚ) * ((i + 1 : ℕ) : ℚ)) := by
        have hi_ne : (i : ℚ) ≠ 0 := by exact_mod_cast (by omega : i ≠ 0)
        have hi1_ne : ((i + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        field_simp [hi_ne, hi1_ne]
        push_cast; ring
      rw [hsub]
      have hprod_lt : (i : ℚ) * ((i + 1 : ℕ) : ℚ) < ((a : ℚ) * i - b) ^ m := by
        have hsq : (i : ℚ) * ((i + 1 : ℕ) : ℚ) < ((i + 1 : ℕ) : ℚ) ^ 2 := by
          push_cast; nlinarith
        exact lt_of_lt_of_le hsq hpow_ge
      have hprod_pos : (0 : ℚ) < (i : ℚ) * ((i + 1 : ℕ) : ℚ) := by
        have : (0 : ℚ) < (i : ℚ) := by exact_mod_cast (by omega : 0 < i)
        positivity
      exact one_div_lt_one_div_of_lt hprod_pos hprod_lt
    rw [sum_telescope_Icc (fun r => (1 : ℚ) / (r : ℕ)) huv] at hlt
    have hu1 : (1 : ℚ) / (u : ℕ) ≤ 1 := by
      have : (1 : ℚ) ≤ (u : ℚ) := by exact_mod_cast hu
      exact div_le_one_of_le₀ this (by positivity)
    have hvpos : (0 : ℚ) < (1 : ℚ) / (v + 1 : ℕ) := by positivity
    linarith

private lemma S_eq_imp_indices_eq {a b m : ℕ} (hba : b < a) (hm2 : 2 ≤ m) (hgcd : Nat.gcd a b = 1)
    (h3 : H3) {j k j' k' : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) (hj' : 1 ≤ j') (hj'k' : j' ≤ k')
    (hjs : j ≤ j') (heq : OMA.S_oeis_a261878.S a b m j k = OMA.S_oeis_a261878.S a b m j' k') :
    j = j' ∧ k = k' := by
  rcases eq_or_lt_of_le hjs with rfl | hlt_j
  · refine ⟨rfl, ?_⟩
    by_contra hne_k
    rcases lt_or_gt_of_ne hne_k with hlt_k | hgt_k
    · have hsp := S_split (a := a) (b := b) (m := m) hjk (le_of_lt hlt_k)
      have hpos := S_pos (a := a) (b := b) (m := m) hba (by omega) (show k + 1 ≤ k' by omega)
      linarith
    · have hsp := S_split (a := a) (b := b) (m := m) hj'k' (le_of_lt hgt_k)
      have hpos := S_pos (a := a) (b := b) (m := m) hba (by omega) (show k' + 1 ≤ k by omega)
      linarith
  · exfalso
    by_cases hkk' : k' ≤ k
    · have hsp : OMA.S_oeis_a261878.S a b m j k =
          OMA.S_oeis_a261878.S a b m j (j' - 1) + OMA.S_oeis_a261878.S a b m j' k := by
        have hj1 : j' - 1 + 1 = j' := by omega
        have := S_split (a := a) (b := b) (m := m) (u := j) (v := j' - 1) (w := k) (by omega) (by omega)
        rwa [hj1] at this
      have hpos := S_pos (a := a) (b := b) (m := m) hba hj (by omega : j ≤ j' - 1)
      have hmono := S_mono_right (a := a) (b := b) (m := m) hba hj' hj'k' hkk'
      linarith
    · have hlt_k : k < k' := by omega
      by_cases hkj' : k < j'
      · exact h3 a b m hba hm2 hgcd j k j' k' hj hjk hkj' hj'k' heq
      · have hj'k : j' ≤ k := by omega
        have hsp1 : OMA.S_oeis_a261878.S a b m j k =
            OMA.S_oeis_a261878.S a b m j (j' - 1) + OMA.S_oeis_a261878.S a b m j' k := by
          have hj1 : j' - 1 + 1 = j' := by omega
          have := S_split (a := a) (b := b) (m := m) (u := j) (v := j' - 1) (w := k) (by omega) (by omega)
          rwa [hj1] at this
        have hsp2 := S_split (a := a) (b := b) (m := m) hj'k (le_of_lt hlt_k)
        have hdisj_eq : OMA.S_oeis_a261878.S a b m j (j' - 1) =
            OMA.S_oeis_a261878.S a b m (k + 1) k' := by linarith
        exact h3 a b m hba hm2 hgcd j (j' - 1) (k + 1) k' hj (by omega) (by omega) (by omega) hdisj_eq

private lemma part2_of_H2_H3 (h2 : H2) (h3 : H3) :
    ∀ a b m : ℕ, b < a → 0 < m → Nat.gcd a b = 1 → 1 < max a m →
      ∀ j k j' k' : ℕ, 1 ≤ j → j ≤ k → (1 < k ∧ a - b = 1 → 1 < j) →
        1 ≤ j' → j' ≤ k' → (1 < k' ∧ a - b = 1 → 1 < j') →
          Int.fract (OMA.S_oeis_a261878.S a b m j k) = Int.fract (OMA.S_oeis_a261878.S a b m j' k') →
            j = j' ∧ k = k' := by
  intro a b m hba hm hgcd hmax j k j' k' hj hjk hcond hj' hj'k' hcond' hfr
  by_cases hm1 : m = 1
  · subst hm1
    have ha2 : 2 ≤ a := by omega
    by_contra hne
    have hne_pair : (j, k) ≠ (j', k') := fun h => hne (Prod.mk.inj h)
    rcases le_total j j' with hjj' | hj'j
    · exact h2 a b ha2 hba hgcd j k j' k' hj hjk hcond hj' hj'k' hcond' hjj' hne_pair hfr
    · exact h2 a b ha2 hba hgcd j' k' j k hj' hj'k' hcond' hj hjk hcond hj'j hne_pair.symm hfr.symm
  · have hm2 : 2 ≤ m := by omega
    by_cases h1 : a - b = 1 ∧ j = 1
    · rcases h1 with ⟨hab1, rfl⟩
      have hk1 : k = 1 := by
        by_contra h
        have := hcond ⟨by omega, hab1⟩
        omega
      subst hk1
      have hS11 : OMA.S_oeis_a261878.S a b m 1 1 = 1 := by
        have habq : (a : ℚ) - b = 1 := by
          have : a = b + 1 := by omega
          rw [this]; push_cast; ring
        simp [OMA.S_oeis_a261878.S, habq]
      rw [hS11, Int.fract_one] at hfr
      by_cases hj'1 : j' = 1
      · subst hj'1
        have hk'1 : k' = 1 := by
          by_contra h
          have := hcond' ⟨by omega, hab1⟩
          omega
        exact ⟨rfl, hk'1.symm⟩
      · exfalso
        have hpos := S_pos (a := a) (b := b) (m := m) hba hj' hj'k'
        have hlt := S_lt_one hba hm2 hj' hj'k' (fun _ => by omega)
        have hfr' : Int.fract (OMA.S_oeis_a261878.S a b m j' k') = OMA.S_oeis_a261878.S a b m j' k' :=
          Int.fract_eq_self.mpr ⟨le_of_lt hpos, hlt⟩
        linarith
    · by_cases h1' : a - b = 1 ∧ j' = 1
      · rcases h1' with ⟨hab1, rfl⟩
        have hk'1 : k' = 1 := by
          by_contra h
          have := hcond' ⟨by omega, hab1⟩
          omega
        subst hk'1
        have hS11 : OMA.S_oeis_a261878.S a b m 1 1 = 1 := by
          have habq : (a : ℚ) - b = 1 := by
            have : a = b + 1 := by omega
            rw [this]; push_cast; ring
          simp [OMA.S_oeis_a261878.S, habq]
        rw [hS11, Int.fract_one] at hfr
        exfalso
        have hpos := S_pos (a := a) (b := b) (m := m) hba hj hjk
        have hlt := S_lt_one hba hm2 hj hjk (fun hab => by omega)
        have hfr1 : Int.fract (OMA.S_oeis_a261878.S a b m j k) = OMA.S_oeis_a261878.S a b m j k :=
          Int.fract_eq_self.mpr ⟨le_of_lt hpos, hlt⟩
        linarith
      · have hpos1 := S_pos (a := a) (b := b) (m := m) hba hj hjk
        have hlt1 := S_lt_one hba hm2 hj hjk (fun hab => by omega)
        have hpos2 := S_pos (a := a) (b := b) (m := m) hba hj' hj'k'
        have hlt2 := S_lt_one hba hm2 hj' hj'k' (fun hab => by omega)
        rw [Int.fract_eq_self.mpr ⟨le_of_lt hpos1, hlt1⟩,
            Int.fract_eq_self.mpr ⟨le_of_lt hpos2, hlt2⟩] at hfr
        rcases le_total j j' with hjj' | hj'j
        · exact S_eq_imp_indices_eq hba hm2 hgcd h3 hj hjk hj' hj'k' hjj' hfr
        · have ⟨h1, h2⟩ := S_eq_imp_indices_eq hba hm2 hgcd h3 hj' hj'k' hj hjk hj'j hfr.symm
          exact ⟨h1.symm, h2.symm⟩

end

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a261878.main := by
  intro h1 h2 h3
  exact ⟨part1_of_H1 h1, part2_of_H2_H3 h2 h3, part3_of_H1 h1⟩

end OMA.R_oeis_a261878_R1
