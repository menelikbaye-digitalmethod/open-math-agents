import OMAStatements.S_oeis_a264104

namespace OMA.A264104Proof

open OMA.S_oeis_a264104

private lemma exists_two_pow_mul_odd (k : ℕ) (hk : 1 ≤ k) :
    ∃ m q : ℕ, Odd q ∧ k = 2 ^ m * q := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hev : k % 2 = 0
    · rcases ih (k / 2) (by omega) (by omega) with ⟨m, q, hq, hEq⟩
      refine ⟨m + 1, q, hq, ?_⟩
      rw [pow_succ', mul_assoc, ← hEq]
      omega
    · exact ⟨0, k, ⟨k / 2, by omega⟩, by simp⟩

private lemma two_pow_mul_odd_inj {a b q1 q2 : ℕ} (h1 : Odd q1) (h2 : Odd q2)
    (heq : 2 ^ a * q1 = 2 ^ b * q2) : a = b ∧ q1 = q2 := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simpa using heq
    | succ b' =>
      rw [pow_zero, one_mul, pow_succ', mul_assoc] at heq
      rcases h1 with ⟨t, rfl⟩; omega
  | succ a' ih =>
    cases b with
    | zero =>
      rw [pow_zero, one_mul, pow_succ', mul_assoc] at heq
      rcases h2 with ⟨t, rfl⟩; omega
    | succ b' =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc] at heq
      rcases ih (b := b') (by omega) with ⟨hab, hq⟩
      exact ⟨by omega, hq⟩

private lemma srsRowLen_spec {j : ℕ} (hj : 1 ≤ j) :
    1 ≤ srsRowLen j ∧ srsRowLen j * (srsRowLen j + 1) ≤ 2 * j ∧
    2 * j < (srsRowLen j + 1) * (srsRowLen j + 2) := by
  unfold srsRowLen
  set s := Nat.sqrt (8 * j + 1)
  have hs1 : s * s ≤ 8 * j + 1 := Nat.sqrt_le (8 * j + 1)
  have hs2 : 8 * j + 1 < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (8 * j + 1)
  have hs3 : 3 ≤ s := by
    by_contra h
    have : s ≤ 2 := by omega
    nlinarith only [hs2, hj, this]
  set c := (s - 1) / 2
  have hc1 : 1 ≤ c := by omega
  have hsc1 : 2 * c + 1 ≤ s := by omega
  have hsc2 : s ≤ 2 * c + 2 := by omega
  refine ⟨hc1, ?_, ?_⟩
  · nlinarith only [hs1, hsc1]
  · nlinarith only [hs2, hsc2]

private lemma srsRowLen_eq_of {j c : ℕ} (hj : 1 ≤ j)
    (h1 : c * (c + 1) ≤ 2 * j) (h2 : 2 * j < (c + 1) * (c + 2)) :
    srsRowLen j = c := by
  rcases srsRowLen_spec hj with ⟨_, ha, hb⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (srsRowLen j + 1) * (srsRowLen j + 2) ≤ c * (c + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  · have : (c + 1) * (c + 2) ≤ srsRowLen j * (srsRowLen j + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega

private lemma srsLegTail_one {j : ℕ} (hj : 1 ≤ j) : srsLegTail j 1 = j := by
  unfold srsLegTail
  have h : 1 ≤ 1 ∧ 1 * (1 + 1) ≤ 2 * j := by omega
  simp only [h, and_self, ↓reduceIte]
  omega

private lemma srsLegTail_succ_rowLen {j : ℕ} (hj : 1 ≤ j) :
    srsLegTail j (srsRowLen j + 1) = 0 := by
  rcases srsRowLen_spec hj with ⟨_, _, hlt⟩
  unfold srsLegTail
  have hnot : ¬ (1 ≤ srsRowLen j + 1 ∧ (srsRowLen j + 1) * (srsRowLen j + 1 + 1) ≤ 2 * j) := by
    rw [show srsRowLen j + 1 + 1 = srsRowLen j + 2 by omega]
    omega
  rw [if_neg hnot]

private lemma srsLegTail_pos {j k : ℕ} (hj : 1 ≤ j) (hk1 : 1 ≤ k) (hkc : k ≤ srsRowLen j) :
    1 ≤ srsLegTail j k := by
  rcases srsRowLen_spec hj with ⟨_, hle, _⟩
  have hkle : k * (k + 1) ≤ 2 * j :=
    le_trans (Nat.mul_le_mul hkc (by omega)) hle
  unfold srsLegTail
  simp only [hk1, hkle, and_self, ↓reduceIte]
  have hnum : 2 * k ≤ 2 * (j + 1) - k * (k + 1) + 2 * k - 1 := by omega
  exact (Nat.le_div_iff_mul_le (by omega : 0 < 2 * k)).mpr (by omega)

private lemma srsLegTail_strict_anti {j k : ℕ} (hj : 1 ≤ j) (hk1 : 1 ≤ k) (hkc : k < srsRowLen j) :
    srsLegTail j (k + 1) < srsLegTail j k := by
  rcases srsRowLen_spec hj with ⟨_, hle, _⟩
  have hkle1 : k * (k + 1) ≤ 2 * j :=
    le_trans (Nat.mul_le_mul (by omega) (by omega)) hle
  have hkle2 : (k + 1) * (k + 1 + 1) ≤ 2 * j :=
    le_trans (Nat.mul_le_mul (by omega) (by omega)) hle
  unfold srsLegTail
  simp only [hk1, hkle1, show 1 ≤ k + 1 by omega, hkle2, and_self, ↓reduceIte]
  set A := 2 * (j + 1) - k * (k + 1)
  set A' := 2 * (j + 1) - (k + 1) * (k + 1 + 1)
  have hA' : A' + 2 * (k + 1) = A := by
    have hdiff : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
    dsimp only [A, A']
    omega
  have hA2 : 2 ≤ A := by omega
  set q' := (A' + 2 * (k + 1) - 1) / (2 * (k + 1))
  have hq'_mul : q' * (2 * (k + 1)) ≤ A' + 2 * (k + 1) - 1 :=
    Nat.div_mul_le_self _ _
  have hstep : (q' + 1) * (2 * k) ≤ A + 2 * k - 1 := by
    have h1 : q' * (2 * k) * (k + 1) ≤ (A - 1) * k := by
      have : q' * (2 * k) * (k + 1) = q' * (2 * (k + 1)) * k := by ring
      rw [this]
      have h2 : A' + 2 * (k + 1) - 1 = A - 1 := by omega
      rw [h2] at hq'_mul
      exact Nat.mul_le_mul_right k hq'_mul
    have h2 : (A - 1) * k < (A - 1) * (k + 1) := by
      have hA1 : 1 ≤ A - 1 := by omega
      nlinarith only [hA1]
    have h3 : q' * (2 * k) < A - 1 := by nlinarith only [h1, h2]
    have h4 : (q' + 1) * (2 * k) = q' * (2 * k) + 2 * k := by ring
    omega
  have hdiv := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * k)).mpr hstep
  omega

private lemma srsLegTail_sub_pos {j k : ℕ} (hj : 1 ≤ j) (hk1 : 1 ≤ k) (hkc : k ≤ srsRowLen j) :
    1 ≤ srsLegTail j k - srsLegTail j (k + 1) := by
  by_cases hlt : k < srsRowLen j
  · have := srsLegTail_strict_anti hj hk1 hlt; omega
  · have heq : k = srsRowLen j := by omega
    subst heq
    rw [srsLegTail_succ_rowLen hj]
    have := srsLegTail_pos hj hk1 le_rfl
    omega

private lemma srsWidthsHalf_len {j : ℕ} (hj : 1 ≤ j) :
    (srsWidthsHalf j).length = j := by
  unfold srsWidthsHalf
  rw [List.length_flatten, List.map_map]
  have htel : ∀ n, n ≤ srsRowLen j →
      ((List.range n).map fun idx =>
        (List.replicate (srsLegTail j (idx + 1) - srsLegTail j (idx + 1 + 1))
          (srsLegWidth j (idx + 1))).length).sum =
      srsLegTail j 1 - srsLegTail j (n + 1) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih (by omega)]
      simp only [List.map_singleton, List.sum_singleton, List.length_replicate]
      have hmono1 : srsLegTail j (n + 1 + 1) ≤ srsLegTail j (n + 1) := by
        have := srsLegTail_sub_pos hj (by omega) hn
        omega
      have hmono2 : srsLegTail j (n + 1) ≤ srsLegTail j 1 := by
        clear ih hmono1
        induction n with
        | zero => exact le_rfl
        | succ m ihm =>
          have h1 := srsLegTail_strict_anti hj (by omega) (by omega : m + 1 < srsRowLen j)
          exact le_trans (le_of_lt h1) (ihm (by omega))
      omega
  simp only [Function.comp_def]
  rw [htel (srsRowLen j) le_rfl, srsLegTail_one hj, srsLegTail_succ_rowLen hj, Nat.sub_zero]


/-! ### Part 2: Exact formula for `srsLegWidth` and center-meeting equivalence -/

private lemma a237048_odd {j m q i : ℕ} (hq : Odd q) (hj : j = 2 ^ m * q) (hi_odd : i % 2 = 1) :
    a237048 j i = if i ∣ q then 1 else 0 := by
  unfold a237048
  simp only [hi_odd, ↓reduceIte]
  have hiff : i ∣ j ↔ i ∣ q := by
    rw [hj]
    constructor
    · intro hdvd
      have hcop : Nat.Coprime i (2 ^ m) :=
        Nat.Coprime.pow_right m (Nat.coprime_two_right.mpr ⟨i / 2, by omega⟩)
      exact hcop.dvd_of_dvd_mul_left hdvd
    · exact fun hdvd => dvd_mul_of_dvd_right hdvd (2 ^ m)
  by_cases h : i ∣ q
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]

private lemma a237048_even {j m q i : ℕ} (hq : Odd q) (hj : j = 2 ^ m * q)
    (hi1 : 1 ≤ i) (hi_even : i % 2 = 0) (hi_le : i ≤ 2 * j) :
    a237048 j i = if (2 ^ (m + 1) ∣ i ∧ (i / 2 ^ (m + 1)) ∣ q) then 1 else 0 := by
  unfold a237048
  simp only [show ¬ (i % 2 = 1) by omega, ↓reduceIte]
  have hiff : i ∣ (j - i / 2) ↔ 2 ^ (m + 1) ∣ i ∧ (i / 2 ^ (m + 1)) ∣ q := by
    set B := 2 ^ (m + 1)
    have hB_pos : 0 < B := Nat.pos_of_ne_zero (by positivity)
    constructor
    · intro hdvd
      set r := i / 2
      have hir : i = 2 * r := by omega
      have hr1 : 1 ≤ r := by omega
      have hrj : r ≤ j := by omega
      rcases hdvd with ⟨u, hu⟩
      have hjeq : j = r * (2 * u + 1) := by
        have h1 : j - r = 2 * r * u := by change j - r = i * u at hu; rw [hir] at hu; exact hu
        have h2 : r * (2 * u + 1) = 2 * r * u + r := by ring
        omega
      rcases exists_two_pow_mul_odd r hr1 with ⟨a, d, hd_odd, hr_eq⟩
      have hprod_odd : Odd (d * (2 * u + 1)) := Odd.mul hd_odd ⟨u, rfl⟩
      have hcomb : 2 ^ m * q = 2 ^ a * (d * (2 * u + 1)) := by
        rw [← hj, hjeq, hr_eq]; ring
      rcases two_pow_mul_odd_inj hq hprod_odd hcomb with ⟨hma, hqeq⟩
      have hi_eq : i = B * d := by rw [hir, hr_eq, ← hma]; dsimp only [B]; rw [pow_succ']; ring
      refine ⟨⟨d, hi_eq⟩, ?_⟩
      rw [hi_eq, Nat.mul_div_right d hB_pos]
      exact ⟨2 * u + 1, hqeq⟩
    · rintro ⟨⟨d, hi_eq⟩, hdvd⟩
      rw [hi_eq, Nat.mul_div_right d hB_pos] at hdvd
      rcases hdvd with ⟨t, ht⟩
      have ht_odd : Odd t := by
        rcases hq with ⟨s, hs⟩
        refine ⟨t / 2, ?_⟩
        by_contra hne
        have hev : t % 2 = 0 := by omega
        have : (d * t) % 2 = 0 := by rw [Nat.mul_mod, hev, mul_zero, Nat.zero_mod]
        omega
      rcases ht_odd with ⟨u, rfl⟩
      refine ⟨u, ?_⟩
      have hdiv2 : i / 2 = 2 ^ m * d := by
        rw [hi_eq]; dsimp only [B]; rw [pow_succ', mul_assoc]; omega
      rw [hdiv2, hj, ht, hi_eq]
      dsimp only [B]
      have hcalc : 2 ^ m * (d * (2 * u + 1)) = 2 ^ m * d + 2 ^ (m + 1) * d * u := by
        rw [pow_succ']; ring
      omega
  by_cases h : 2 ^ (m + 1) ∣ i ∧ (i / 2 ^ (m + 1)) ∣ q
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]

private lemma srsLegWidth_eq_card_sub {j m q k : ℕ} (hq : Odd q) (hj : j = 2 ^ m * q)
    (hk : k ≤ 2 * j) :
    srsLegWidth j k =
      ((q.divisors.filter (· ≤ k)).card : ℤ) -
      ((q.divisors.filter (fun e => 2 ^ (m + 1) * e ≤ k)).card : ℤ) := by
  have hq0 : q ≠ 0 := by rcases hq with ⟨t, rfl⟩; omega
  set B := 2 ^ (m + 1)
  have hB2 : 2 ≤ B := by
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    dsimp only [B]; rw [pow_succ']; omega
  have hBeven : B % 2 = 0 := by dsimp only [B]; rw [pow_succ']; omega
  unfold srsLegWidth
  -- Split Icc 1 k into odd and even indices
  have hsplit : ∑ i ∈ Finset.Icc 1 k, (if i % 2 = 1 then a237048 j i else -a237048 j i) =
      (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 1), a237048 j i) -
      (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 0), a237048 j i) := by
    have hdisj : Disjoint ((Finset.Icc 1 k).filter (fun i => i % 2 = 1))
        ((Finset.Icc 1 k).filter (fun i => i % 2 = 0)) := by
      rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
    have hunion : (Finset.Icc 1 k).filter (fun i => i % 2 = 1) ∪
        (Finset.Icc 1 k).filter (fun i => i % 2 = 0) = Finset.Icc 1 k := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases h1 : x % 2 = 1
        · exact Or.inl ⟨h, h1⟩
        · exact Or.inr ⟨h, by omega⟩
    calc ∑ i ∈ Finset.Icc 1 k, (if i % 2 = 1 then a237048 j i else -a237048 j i)
        = ∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 1) ∪
            (Finset.Icc 1 k).filter (fun i => i % 2 = 0),
            (if i % 2 = 1 then a237048 j i else -a237048 j i) := by rw [hunion]
      _ = (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 1),
            (if i % 2 = 1 then a237048 j i else -a237048 j i)) +
          (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 0),
            (if i % 2 = 1 then a237048 j i else -a237048 j i)) := Finset.sum_union hdisj
      _ = (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 1), a237048 j i) -
          (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 0), a237048 j i) := by
          rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
          congr 1
          · refine Finset.sum_congr rfl fun i hi => ?_
            rw [Finset.mem_filter] at hi; simp [hi.2]
          · refine Finset.sum_congr rfl fun i hi => ?_
            rw [Finset.mem_filter] at hi; simp [show ¬ (i % 2 = 1) by omega]
  rw [hsplit]
  congr 1
  · -- Odd sum = (q.divisors.filter (· ≤ k)).card
    have h1 : ∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 1), a237048 j i =
        ∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 1), if i ∣ q then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_filter] at hi
      exact a237048_odd hq hj hi.2
    rw [h1, Finset.sum_boole]
    congr 2
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨⟨_, hle⟩, _⟩, hdvd⟩
      exact ⟨⟨hdvd, hq0⟩, hle⟩
    · rintro ⟨⟨hdvd, _⟩, hle⟩
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hdodd : d % 2 = 1 := by
        rcases hdvd with ⟨t, ht⟩
        rcases hq with ⟨u, hu⟩
        by_contra h
        have h2 : d % 2 = 0 := by omega
        have : (d * t) % 2 = 0 := by rw [Nat.mul_mod, h2, zero_mul, Nat.zero_mod]
        omega
      exact ⟨⟨⟨hd1, hle⟩, hdodd⟩, hdvd⟩
  · -- Even sum = (q.divisors.filter (fun e => B * e ≤ k)).card
    have h1 : ∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 0), a237048 j i =
        ∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 0),
          if (B ∣ i ∧ (i / B) ∣ q) then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_filter, Finset.mem_Icc] at hi
      exact a237048_even hq hj hi.1.1 hi.2 (by omega)
    rw [h1, Finset.sum_boole]
    congr 1
    symm
    refine Finset.card_bij (fun e _ => B * e) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at he ⊢
      have he1 : 1 ≤ e := Nat.pos_of_dvd_of_pos he.1.1 (by omega)
      have hBe_even : (B * e) % 2 = 0 := by rw [Nat.mul_mod, hBeven, zero_mul, Nat.zero_mod]
      refine ⟨⟨⟨by nlinarith only [hB2, he1], he.2⟩, hBe_even⟩, ⟨e, rfl⟩, ?_⟩
      rw [Nat.mul_div_right e (by omega)]
      exact he.1.1
    · intro e1 _ e2 _ hEq
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < B) hEq
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors] at hi ⊢
      refine ⟨i / B, ⟨⟨hi.2.2, hq0⟩, ?_⟩, Nat.mul_div_cancel' hi.2.1⟩
      rw [Nat.mul_div_cancel' hi.2.1]
      exact hi.1.1.2

private lemma srsLegWidth_nonneg {j k : ℕ} (hj : 1 ≤ j) (hk : k ≤ 2 * j) :
    0 ≤ srsLegWidth j k := by
  rcases exists_two_pow_mul_odd j hj with ⟨m, q, hq, hjeq⟩
  rw [srsLegWidth_eq_card_sub hq hjeq hk]
  have hsub : q.divisors.filter (fun e => 2 ^ (m + 1) * e ≤ k) ⊆ q.divisors.filter (· ≤ k) := by
    intro e he
    simp only [Finset.mem_filter] at he ⊢
    have hB2 : 2 ≤ 2 ^ (m + 1) := by
      have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
      rw [pow_succ']; omega
    exact ⟨he.1, by nlinarith only [hB2, he.2]⟩
  have hle := Finset.card_le_card hsub
  omega

private lemma srsLegWidth_eq_zero_iff {j m q k : ℕ} (hq : Odd q) (hj : j = 2 ^ m * q)
    (hk : k ≤ 2 * j) :
    srsLegWidth j k = 0 ↔ ∀ d ∈ q.divisors, d ≤ k → 2 ^ (m + 1) * d ≤ k := by
  rw [srsLegWidth_eq_card_sub hq hj hk]
  set S1 := q.divisors.filter (fun e => 2 ^ (m + 1) * e ≤ k)
  set S2 := q.divisors.filter (· ≤ k)
  have hsub : S1 ⊆ S2 := by
    intro e he
    simp only [S1, S2, Finset.mem_filter] at he ⊢
    have hB2 : 2 ≤ 2 ^ (m + 1) := by
      have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
      rw [pow_succ']; omega
    exact ⟨he.1, by nlinarith only [hB2, he.2]⟩
  constructor
  · intro h0 d hd hdk
    have hcard : S1.card = S2.card := by omega
    have heq : S1 = S2 := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    have hmem : d ∈ S1 := by rw [heq]; exact Finset.mem_filter.mpr ⟨hd, hdk⟩
    exact (Finset.mem_filter.mp hmem).2
  · intro hall
    have heq : S1 = S2 := by
      ext d
      simp only [S1, S2, Finset.mem_filter]
      constructor
      · intro h; exact ⟨h.1, (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr h))).2⟩
      · intro h; exact ⟨h.1, hall d h.1 h.2⟩
    rw [heq, sub_self]


/-! ### Part 3: `srsNumParts j = numTwoDenseSublists j` (Andrews-Mercer / Hoft theorem) -/

private lemma countPosRunsAux_append (b : Bool) (l1 l2 : List ℤ) :
    countPosRunsAux b (l1 ++ l2) =
      countPosRunsAux b l1 +
      countPosRunsAux (match l1.getLast? with | none => b | some x => decide (0 < x)) l2 := by
  induction l1 generalizing b with
  | nil => simp [countPosRunsAux]
  | cons x xs ih =>
    simp only [List.cons_append, countPosRunsAux]
    cases xs with
    | nil =>
      by_cases hx : 0 < x <;> simp [countPosRunsAux, hx]
    | cons y ys =>
      have hlast : (x :: y :: ys).getLast? = (y :: ys).getLast? := rfl
      have hsome : (y :: ys).getLast? = some ((y :: ys).getLast (by simp)) :=
        List.getLast?_eq_getLast_of_ne_nil (by simp)
      rw [hlast]
      by_cases hx : 0 < x
      · simp only [hx, ↓reduceIte, ih true, hsome, add_assoc]
      · simp only [hx, ↓reduceIte, ih false, hsome]

private lemma countPosRunsAux_replicate (b : Bool) {n : ℕ} (hn : 1 ≤ n) (x : ℤ) :
    countPosRunsAux b (List.replicate n x) = countPosRunsAux b [x] := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction m generalizing b with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, countPosRunsAux]
    by_cases hx : 0 < x
    · rw [if_pos hx, ih true]; simp [countPosRunsAux, hx]
    · rw [if_neg hx, ih false]; simp [countPosRunsAux, hx]

private lemma countPosRunsAux_flatten_replicate (b : Bool) (L : List (ℕ × ℤ))
    (hpos : ∀ p ∈ L, 1 ≤ p.1) :
    countPosRunsAux b (L.map (fun p => List.replicate p.1 p.2)).flatten =
    countPosRunsAux b (L.map Prod.snd) := by
  induction L generalizing b with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.flatten_cons, countPosRunsAux_append]
    have hp1 : 1 ≤ p.1 := hpos p (by simp)
    rw [countPosRunsAux_replicate b hp1 p.2]
    have hlast : (List.replicate p.1 p.2).getLast? = some p.2 := by
      obtain ⟨m, hm⟩ : ∃ m, p.1 = m + 1 := ⟨p.1 - 1, by omega⟩
      rw [hm, List.replicate_succ', List.getLast?_append_of_ne_nil _ (by simp)]
      rfl
    rw [hlast]
    have hih := ih (decide (0 < p.2)) (fun q hq => hpos q (List.mem_cons_of_mem p hq))
    rw [hih]
    by_cases h : 0 < p.2 <;> simp [countPosRunsAux, h]

private def countPosToZero : List ℤ → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: rest => (if 0 < x ∧ y = 0 then 1 else 0) + countPosToZero (y :: rest)

private def countZeroToPos : List ℤ → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: rest => (if x = 0 ∧ 0 < y then 1 else 0) + countZeroToPos (y :: rest)

private lemma countPosRunsAux_eq_countZeroToPos_of_nonneg (l : List ℤ)
    (hnn : ∀ x ∈ l, 0 ≤ x) :
    ∀ b : Bool,
      countPosRunsAux b l =
        (match l with
         | [] => 0
         | x :: _ => (if !b ∧ 0 < x then 1 else 0) + countZeroToPos l) := by
  induction l with
  | nil => intro b; rfl
  | cons x xs ih =>
    intro b
    cases xs with
    | nil =>
      simp only [countPosRunsAux, countZeroToPos, add_zero]
      cases b <;> by_cases hx : 0 < x <;> simp [hx]
    | cons y ys =>
      have hnn' : ∀ z ∈ y :: ys, 0 ≤ z := fun z hz => hnn z (List.mem_cons_of_mem x hz)
      have hx0 : 0 ≤ x := hnn x (by simp)
      have hy0 : 0 ≤ y := hnn y (by simp)
      rw [countPosRunsAux, countZeroToPos]
      by_cases hx : 0 < x
      · rw [if_pos hx, ih hnn' true]
        cases b <;> by_cases hy : 0 < y <;> simp [hx, hy, show x ≠ 0 by omega]
        all_goals omega
      · have hx_eq0 : x = 0 := by omega
        rw [if_neg hx, ih hnn' false]
        cases b <;> by_cases hy : 0 < y <;> simp [hx, hx_eq0, hy]
        all_goals omega

private lemma countZeroToPos_append (l1 l2 : List ℤ) :
    countZeroToPos (l1 ++ l2) =
      countZeroToPos l1 + countZeroToPos l2 +
      match l1.getLast?, l2.head? with
      | some x, some y => if x = 0 ∧ 0 < y then 1 else 0
      | _, _ => 0 := by
  induction l1 with
  | nil => simp [countZeroToPos]
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases l2 with
      | nil => simp [countZeroToPos]
      | cons y ys => simp [countZeroToPos]; omega
    | cons z zs =>
      simp only [List.cons_append, countZeroToPos] at ih ⊢
      have hlast : (x :: z :: zs).getLast? = (z :: zs).getLast? := rfl
      rw [hlast, ih]
      omega

private lemma countZeroToPos_reverse (l : List ℤ) :
    countZeroToPos l.reverse = countPosToZero l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, countZeroToPos_append, ih]
    cases xs with
    | nil => simp [countPosToZero, countZeroToPos]
    | cons y ys =>
      have hlast : (y :: ys).reverse.getLast? = some y := by
        rw [List.getLast?_reverse]; rfl
      simp only [hlast, List.head?_cons, countZeroToPos, countPosToZero, add_zero]
      by_cases h1 : 0 < x ∧ y = 0
      · simp [h1.1, h1.2]; omega
      · by_cases h2 : y = 0 ∧ 0 < x
        · exact absurd ⟨h2.2, h2.1⟩ h1
        · simp [h1, h2]

private lemma countZeroToPos_palindrome {W : List ℤ} (hW_ne : W ≠ []) :
    countZeroToPos (W ++ W.reverse.tail) = countPosToZero W + countZeroToPos W := by
  obtain ⟨u, l, hW⟩ : ∃ u l, W = l ++ [u] := by
    refine ⟨W.getLast hW_ne, W.dropLast, (List.dropLast_append_getLast hW_ne).symm⟩
  rw [hW]
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.tail_cons]
  rw [countZeroToPos_append, countZeroToPos_reverse]
  cases l with
  | nil => simp [countZeroToPos, countPosToZero]
  | cons a as =>
    have hlast_lu : ((a :: as) ++ [u]).getLast? = some u := by
      rw [List.getLast?_append_of_ne_nil _ (by simp)]; rfl
    have hhead_rev : (a :: as).reverse.head? = some ((a :: as).getLast (by simp)) := by
      rw [List.head?_reverse, List.getLast?_eq_getLast_of_ne_nil (by simp)]
    rw [hlast_lu, hhead_rev]
    have hpos_app : countPosToZero ((a :: as) ++ [u]) =
        countPosToZero (a :: as) +
        if 0 < (a :: as).getLast (by simp) ∧ u = 0 then 1 else 0 := by
      -- Prove via countZeroToPos_reverse!
      rw [← countZeroToPos_reverse, List.reverse_append, List.reverse_singleton,
        List.singleton_append]
      cases hrev : (a :: as).reverse with
      | nil =>
        have := congrArg List.length hrev; simp at this
      | cons v vs =>
        have hv : v = (a :: as).getLast (by simp) := by
          have h := List.head?_reverse (l := a :: as)
          rw [hrev, List.getLast?_eq_getLast_of_ne_nil (by simp)] at h
          exact Option.some.inj h
        simp only [countZeroToPos]
        rw [← hrev, countZeroToPos_reverse, hv]
        by_cases h1 : u = 0 ∧ 0 < (a :: as).getLast (by simp)
        · simp [h1.1, h1.2]; omega
        · by_cases h2 : 0 < (a :: as).getLast (by simp) ∧ u = 0
          · exact absurd ⟨h2.2, h2.1⟩ h1
          · simp [h1, h2]
    rw [hpos_app]
    by_cases h1 : u = 0 ∧ 0 < (a :: as).getLast (by simp)
    · simp [h1.1, h1.2]; omega
    · by_cases h2 : 0 < (a :: as).getLast (by simp) ∧ u = 0
      · exact absurd ⟨h2.2, h2.1⟩ h1
      · simp [h1, h2]; omega

private lemma countPosToZero_eq_card_filter (f : ℕ → ℤ) (c : ℕ) (hc : 1 ≤ c) :
    countPosToZero ((List.range c).map (fun i => f (i + 1))) =
    ((Finset.Icc 2 c).filter (fun k => 0 < f (k - 1) ∧ f k = 0)).card := by
  induction c with
  | zero => omega
  | succ c ih =>
    by_cases hc0 : c = 0
    · subst hc0; simp [countPosToZero]
    · have hc1 : 1 ≤ c := by omega
      rw [List.range_succ, List.map_append, List.map_singleton]
      -- Compute countPosToZero (L ++ [x]) via reverse
      have hstep : countPosToZero (((List.range c).map fun i => f (i + 1)) ++ [f (c + 1)]) =
          countPosToZero ((List.range c).map fun i => f (i + 1)) +
          if 0 < f c ∧ f (c + 1) = 0 then 1 else 0 := by
        rw [← countZeroToPos_reverse, List.reverse_append, List.reverse_singleton,
          List.singleton_append]
        have hne : ((List.range c).map fun i => f (i + 1)).reverse ≠ [] := by
          intro h; have := congrArg List.length h; simp at this; omega
        cases hrev : ((List.range c).map fun i => f (i + 1)).reverse with
        | nil => exact absurd hrev hne
        | cons v vs =>
          have hv : v = f c := by
            have h := List.head?_reverse (l := (List.range c).map fun i => f (i + 1))
            rw [hrev] at h
            have hlast : ((List.range c).map fun i => f (i + 1)).getLast? = some (f c) := by
              rw [show c = (c - 1) + 1 by omega, List.range_succ, List.map_append,
                List.map_singleton, List.getLast?_append_of_ne_nil _ (by simp)]
              simp [show c - 1 + 1 = c by omega]
            rw [hlast] at h
            exact Option.some.inj h
          simp only [countZeroToPos]
          rw [← hrev, countZeroToPos_reverse, hv]
          by_cases h1 : f (c + 1) = 0 ∧ 0 < f c
          · simp [h1.1, h1.2]; omega
          · by_cases h2 : 0 < f c ∧ f (c + 1) = 0
            · exact absurd ⟨h2.2, h2.1⟩ h1
            · simp [h1, h2]
      rw [hstep, ih hc1]
      have hIcc : Finset.Icc 2 (c + 1) = insert (c + 1) (Finset.Icc 2 c) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.filter_insert]
      have hnotmem : c + 1 ∉ (Finset.Icc 2 c).filter (fun k => 0 < f (k - 1) ∧ f k = 0) := by
        simp
      by_cases hcond : 0 < f c ∧ f (c + 1) = 0
      · simp [hcond, Finset.card_insert_of_notMem hnotmem]
      · simp [hcond]

private lemma countZeroToPos_eq_card_filter (f : ℕ → ℤ) (c : ℕ) (hc : 1 ≤ c) :
    countZeroToPos ((List.range c).map (fun i => f (i + 1))) =
    ((Finset.Icc 2 c).filter (fun k => f (k - 1) = 0 ∧ 0 < f k)).card := by
  induction c with
  | zero => omega
  | succ c ih =>
    by_cases hc0 : c = 0
    · subst hc0; simp [countZeroToPos]
    · have hc1 : 1 ≤ c := by omega
      rw [List.range_succ, List.map_append, List.map_singleton, countZeroToPos_append]
      have hlast : ((List.range c).map fun i => f (i + 1)).getLast? = some (f c) := by
        rw [show c = (c - 1) + 1 by omega, List.range_succ, List.map_append,
          List.map_singleton, List.getLast?_append_of_ne_nil _ (by simp)]
        simp [show c - 1 + 1 = c by omega]
      simp only [hlast, List.head?_cons, countZeroToPos, add_zero]
      rw [ih hc1]
      have hIcc : Finset.Icc 2 (c + 1) = insert (c + 1) (Finset.Icc 2 c) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.filter_insert]
      have hnotmem : c + 1 ∉ (Finset.Icc 2 c).filter (fun k => f (k - 1) = 0 ∧ 0 < f k) := by
        simp
      by_cases hcond : f c = 0 ∧ 0 < f (c + 1)
      · simp [hcond, Finset.card_insert_of_notMem hnotmem]
      · simp [hcond]

private lemma countDenseGaps_eq_card (j : ℕ) (hj : 1 ≤ j) :
    countDenseGaps (sortedDivisors j) =
    (j.divisors.filter (fun x => x < j ∧ ∀ y ∈ j.divisors, ¬ (x < y ∧ y ≤ 2 * x))).card := by
  set L := sortedDivisors j
  have hpw : L.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  have hmem : ∀ x, x ∈ L ↔ x ∈ j.divisors := by
    intro x
    simp only [L, sortedDivisors, List.mem_filter, List.mem_range, decide_eq_true_eq,
      Nat.mem_divisors]
    constructor
    · rintro ⟨_, _, hdvd⟩; exact ⟨hdvd, by omega⟩
    · rintro ⟨hdvd, _⟩
      have hx1 : 1 ≤ x := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hxj : x ≤ j := Nat.le_of_dvd (by omega) hdvd
      exact ⟨by omega, hx1, hdvd⟩
  have hlast_eq : L.getLast? = some j := by
    have hj_mem : j ∈ L := (hmem j).mpr (Nat.mem_divisors.mpr ⟨dvd_refl j, by omega⟩)
    have hne : L ≠ [] := List.ne_nil_of_mem hj_mem
    rw [List.getLast?_eq_getLast_of_ne_nil hne]
    congr 1
    have hle : L.getLast hne ≤ j :=
      Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors ((hmem _).mp (List.getLast_mem hne)))
    rcases List.getElem_of_mem hj_mem with ⟨idx, hidx, hval⟩
    rw [List.getLast_eq_getElem] at hle ⊢
    by_cases hlast : idx = L.length - 1
    · rw [← hval]; congr 1; omega
    · have hlt := List.pairwise_iff_getElem.mp hpw idx (L.length - 1) hidx (by omega) (by omega)
      rw [hval] at hlt
      omega
  -- Prove for any strictly sorted list l ending with j:
  -- countDenseGaps l = (l.filter (fun x => x < j ∧ ∀ y ∈ l, ¬ (x < y ∧ y ≤ 2 * x))).length
  have hgen : ∀ l : List ℕ, l.Pairwise (· < ·) → (l = [] ∨ l.getLast? = some j) →
      countDenseGaps l =
      (l.filter (fun x => decide (x < j ∧ ∀ y ∈ l, ¬ (x < y ∧ y ≤ 2 * x)))).length := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons a rest ih =>
      intro hpw_l hlast_l
      cases rest with
      | nil =>
        have haj : a = j := by
          rcases hlast_l with h | h
          · simp at h
          · simp at h; exact h
        subst haj
        simp [countDenseGaps]
      | cons b bs =>
        have hpw_rest : (b :: bs).Pairwise (· < ·) := (List.pairwise_cons.mp hpw_l).2
        have hab : a < b := (List.pairwise_cons.mp hpw_l).1 b (by simp)
        have hlast_rest : (b :: bs).getLast? = some j := by
          rcases hlast_l with h | h
          · simp at h
          · exact h
        have hbj : b ≤ j := by
          have hj_mem : j ∈ b :: bs := List.mem_of_getLast? hlast_rest
          rcases List.mem_cons.mp hj_mem with rfl | hj_bs
          · exact le_rfl
          · exact le_of_lt ((List.pairwise_cons.mp hpw_rest).1 j hj_bs)
        have haj : a < j := lt_of_lt_of_le hab hbj
        -- Note: ∀ y ∈ a :: b :: bs, ¬ (a < y ∧ y ≤ 2 * a) ↔ 2 * a < b!
        have ha_cond : (a < j ∧ ∀ y ∈ a :: b :: bs, ¬ (a < y ∧ y ≤ 2 * a)) ↔ 2 * a < b := by
          constructor
          · intro ⟨_, hall⟩
            have := hall b (by simp)
            omega
          · intro h2ab
            refine ⟨haj, ?_⟩
            intro y hy
            rcases List.mem_cons.mp hy with rfl | hy_rest
            · omega
            · rcases List.mem_cons.mp hy_rest with rfl | hy_bs
              · omega
              · have hby : b < y := (List.pairwise_cons.mp hpw_rest).1 y hy_bs
                omega
        -- For x ∈ b :: bs, `∀ y ∈ a :: b :: bs, ¬(x < y ∧ y ≤ 2*x)` ↔ `∀ y ∈ b :: bs, ¬(x < y ∧ y ≤ 2*x)`
        have hrest_filter :
            ((b :: bs).filter (fun x => decide (x < j ∧ ∀ y ∈ a :: b :: bs, ¬ (x < y ∧ y ≤ 2 * x)))) =
            ((b :: bs).filter (fun x => decide (x < j ∧ ∀ y ∈ b :: bs, ¬ (x < y ∧ y ≤ 2 * x)))) := by
          refine List.filter_congr ?_
          intro x hx
          have hax : a < x := (List.pairwise_cons.mp hpw_l).1 x hx
          simp only [decide_eq_decide]
          constructor
          · intro ⟨h1, h2⟩; exact ⟨h1, fun y hy => h2 y (List.mem_cons_of_mem a hy)⟩
          · intro ⟨h1, h2⟩
            refine ⟨h1, fun y hy => ?_⟩
            rcases List.mem_cons.mp hy with rfl | hy'
            · omega
            · exact h2 y hy'
        rw [countDenseGaps, List.filter_cons, hrest_filter, ih hpw_rest (Or.inr hlast_rest)]
        by_cases h2ab : 2 * a < b
        · have htrue : a < j ∧ ∀ y ∈ a :: b :: bs, ¬ (a < y ∧ y ≤ 2 * a) := ha_cond.mpr h2ab
          rw [if_pos h2ab, if_pos (decide_eq_true htrue), List.length_cons]; omega
        · have hfalse : ¬ (a < j ∧ ∀ y ∈ a :: b :: bs, ¬ (a < y ∧ y ≤ 2 * a)) :=
            mt ha_cond.mp h2ab
          rw [if_neg h2ab, if_neg (by rw [decide_eq_false hfalse]; decide), zero_add]
  rw [hgen L hpw (Or.inr hlast_eq)]
  have hnodup : L.Nodup := hpw.imp (fun h => ne_of_lt h)
  have hfin : (L.filter (fun x => decide (x < j ∧ ∀ y ∈ L, ¬ (x < y ∧ y ≤ 2 * x)))).toFinset =
      j.divisors.filter (fun x => x < j ∧ ∀ y ∈ j.divisors, ¬ (x < y ∧ y ≤ 2 * x)) := by
    ext x
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_filter, hmem]
  rw [← hfin, List.toFinset_card_of_nodup (hnodup.filter _)]

private lemma denseGaps_eq_odd_gaps {j m q : ℕ} (hq : Odd q) (hj : j = 2 ^ m * q) :
    (j.divisors.filter (fun x => x < j ∧ ∀ y ∈ j.divisors, ¬ (x < y ∧ y ≤ 2 * x))).card =
    (q.divisors.filter (fun d => d < q ∧ ∀ d' ∈ q.divisors, ¬ (d < d' ∧ d' ≤ 2 ^ (m + 1) * d))).card := by
  have hq0 : q ≠ 0 := by rcases hq with ⟨t, rfl⟩; omega
  have hj0 : j ≠ 0 := by rw [hj]; positivity
  have h2m_pos : 0 < 2 ^ m := Nat.pos_of_ne_zero (by positivity)
  symm
  refine Finset.card_bij (fun d _ => 2 ^ m * d) ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
    rcases hd with ⟨⟨hd_dvd, _⟩, hdlt, hall⟩
    refine ⟨⟨by rw [hj]; exact mul_dvd_mul_left (2 ^ m) hd_dvd, hj0⟩, ?_, ?_⟩
    · rw [hj]; exact Nat.mul_lt_mul_of_pos_left hdlt h2m_pos
    · intro y hy ⟨hgt, hle⟩
      have hy_dvd : y ∣ j := hy.1
      have hy1 : 1 ≤ y := Nat.pos_of_dvd_of_pos hy_dvd (by omega)
      rcases exists_two_pow_mul_odd y hy1 with ⟨a, d', hd'_odd, rfl⟩
      have hd'_dvd : d' ∣ q := by
        have h1 : d' ∣ 2 ^ m * q := dvd_trans (dvd_mul_left d' (2 ^ a)) (hj ▸ hy_dvd)
        exact (Nat.Coprime.pow_right m (Nat.coprime_two_right.mpr hd'_odd)).dvd_of_dvd_mul_left h1
      have ha_le : a ≤ m := by
        have h1 : 2 ^ a ∣ 2 ^ m * q := dvd_trans (dvd_mul_right (2 ^ a) d') (hj ▸ hy_dvd)
        have h2 : 2 ^ a ∣ 2 ^ m :=
          (Nat.Coprime.pow_left a (Nat.coprime_two_left.mpr hq)).dvd_of_dvd_mul_right h1
        exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp h2
      have h2a_le : 2 ^ a ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) ha_le
      have hd'_gt : d < d' := by
        by_contra hle_d
        push_neg at hle_d
        have := Nat.mul_le_mul h2a_le hle_d
        omega
      have hd'_le : d' ≤ 2 ^ (m + 1) * d := by
        have h2a1 : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by omega)
        have hB : 2 ^ (m + 1) * d = 2 * (2 ^ m * d) := by rw [pow_succ']; ring
        nlinarith only [hle, h2a1, hB]
      exact hall d' ⟨hd'_dvd, hq0⟩ ⟨hd'_gt, hd'_le⟩
  · intro d1 _ d2 _ hEq
    exact Nat.eq_of_mul_eq_mul_left h2m_pos hEq
  · intro x hx
    simp only [Finset.mem_filter, Nat.mem_divisors] at hx ⊢
    rcases hx with ⟨⟨hx_dvd, _⟩, hxlt, hall⟩
    have hx1 : 1 ≤ x := Nat.pos_of_dvd_of_pos hx_dvd (by omega)
    rcases exists_two_pow_mul_odd x hx1 with ⟨a, d, hd_odd, rfl⟩
    have hd_dvd : d ∣ q := by
      have h1 : d ∣ 2 ^ m * q := dvd_trans (dvd_mul_left d (2 ^ a)) (hj ▸ hx_dvd)
      exact (Nat.Coprime.pow_right m (Nat.coprime_two_right.mpr hd_odd)).dvd_of_dvd_mul_left h1
    have ha_le : a ≤ m := by
      have h1 : 2 ^ a ∣ 2 ^ m * q := dvd_trans (dvd_mul_right (2 ^ a) d) (hj ▸ hx_dvd)
      have h2 : 2 ^ a ∣ 2 ^ m :=
        (Nat.Coprime.pow_left a (Nat.coprime_two_left.mpr hq)).dvd_of_dvd_mul_right h1
      exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp h2
    -- Show a = m (otherwise 2^(a+1)*d is a divisor in (x, 2*x]!)
    have ha_eq : a = m := by
      by_contra hne
      have hlt : a + 1 ≤ m := by omega
      have h2x_dvd : (2 ^ (a + 1) * d) ∣ j := by
        rw [hj]; exact mul_dvd_mul (Nat.pow_dvd_pow 2 hlt) hd_dvd
      have h2x_eq : 2 ^ (a + 1) * d = 2 * (2 ^ a * d) := by rw [pow_succ']; ring
      exact hall (2 ^ (a + 1) * d) ⟨h2x_dvd, hj0⟩ ⟨by omega, by omega⟩
    subst a
    refine ⟨d, ⟨⟨hd_dvd, hq0⟩, ?_, ?_⟩, rfl⟩
    · rw [hj] at hxlt; exact Nat.lt_of_mul_lt_mul_left hxlt
    · intro d' hd' ⟨hgt, hle⟩
      have hd'_dvd : d' ∣ q := hd'.1
      -- Multiply d' by smallest power of 2 <= 2^m to land in (2^m * d, 2^(m+1) * d]!
      have h2md' : 2 ^ m * d < 2 ^ m * d' := Nat.mul_lt_mul_of_pos_left hgt h2m_pos
      have hcross : ∀ n, n ≤ m → 2 ^ m * d < 2 ^ n * d' →
          ∃ b ≤ n, 2 ^ m * d < 2 ^ b * d' ∧ 2 ^ b * d' ≤ 2 * (2 ^ m * d) := by
        intro n
        induction n with
        | zero =>
          intro _ hlt
          have hB : 2 ^ (m + 1) * d = 2 * (2 ^ m * d) := by rw [pow_succ']; ring
          exact ⟨0, le_rfl, hlt, by simpa [hB] using hle⟩
        | succ n ih =>
          intro hnm hlt
          by_cases hprev : 2 ^ m * d < 2 ^ n * d'
          · rcases ih (by omega) hprev with ⟨b, hbn, h1, h2⟩
            exact ⟨b, by omega, h1, h2⟩
          · refine ⟨n + 1, le_rfl, hlt, ?_⟩
            rw [pow_succ', mul_assoc]; omega
      rcases hcross m le_rfl h2md' with ⟨b, hbm, h1, h2⟩
      have hy_dvd : (2 ^ b * d') ∣ j := by
        rw [hj]; exact mul_dvd_mul (Nat.pow_dvd_pow 2 hbm) hd'_dvd
      exact hall (2 ^ b * d') ⟨hy_dvd, hj0⟩ ⟨h1, h2⟩

private lemma srsNumParts_eq_numTwoDenseSublists {j : ℕ} (hj : 1 ≤ j) :
    srsNumParts j = numTwoDenseSublists j := by
  rcases exists_two_pow_mul_odd j hj with ⟨m, q, hq, hjeq⟩
  have hq0 : q ≠ 0 := by rcases hq with ⟨t, rfl⟩; omega
  set c := srsRowLen j
  set B := 2 ^ (m + 1)
  rcases srsRowLen_spec hj with ⟨hc1, hcle, hclt⟩
  have hc_le_2j : c ≤ 2 * j := by nlinarith only [hcle, hc1]
  have hB2 : 2 ≤ B := by
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    dsimp only [B]; rw [pow_succ']; omega
  have hBeven : B % 2 = 0 := by dsimp only [B]; rw [pow_succ']; omega
  -- Step 1: Remove stuttering from srsWidthsFull j to W ++ W.reverse.tail
  set W := (List.range c).map (fun i => srsLegWidth j (i + 1))
  have hW_ne : W ≠ [] := by
    intro h; have := congrArg List.length h; simp [W] at this; omega
  have hW_nn : ∀ x ∈ W, 0 ≤ x := by
    intro x hx
    simp only [W, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨i, hi, rfl⟩
    exact srsLegWidth_nonneg hj (by omega)
  have hW_head : W.head hW_ne = 1 := by
    have h0 : W[0]'(by simp [W]; omega) = srsLegWidth j 1 := by simp [W]
    rw [← List.head_eq_getElem_zero hW_ne] at h0
    rw [h0]
    unfold srsLegWidth a237048
    simp
  have hparts_W : srsNumParts j = 1 + countPosToZero W + countZeroToPos W := by
    -- Express srsWidthsFull j as flatten of positive-length replicates matching W ++ W.reverse.tail!
    set Lhalf : List (ℕ × ℤ) := (List.range c).map fun idx =>
      (srsLegTail j (idx + 1) - srsLegTail j (idx + 1 + 1), srsLegWidth j (idx + 1))
    have hLhalf_pos : ∀ p ∈ Lhalf, 1 ≤ p.1 := by
      intro p hp
      simp only [Lhalf, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨idx, hidx, rfl⟩
      exact srsLegTail_sub_pos hj (by omega) (by omega)
    have hhalf_eq : srsWidthsHalf j = (Lhalf.map (fun p => List.replicate p.1 p.2)).flatten := by
      unfold srsWidthsHalf; simp [Lhalf, Function.comp_def]; rfl
    -- Also express (srsWidthsHalf j).reverse.tail via Lhalf.reverse!
    have htail_eq : (srsWidthsHalf j).reverse.tail =
        (((Lhalf.reverse).map (fun p => List.replicate p.1 p.2)).flatten).tail := by
      rw [hhalf_eq]
      congr 1
      -- (L.map (replicate p.1 p.2)).flatten.reverse = (L.reverse.map (replicate p.1 p.2)).flatten
      have hrev : ∀ L : List (ℕ × ℤ),
          ((L.map (fun p => List.replicate p.1 p.2)).flatten).reverse =
          (L.reverse.map (fun p => List.replicate p.1 p.2)).flatten := by
        intro L
        induction L with
        | nil => rfl
        | cons p ps ih =>
          simp [List.reverse_append, List.reverse_cons, List.map_append,
            List.flatten_append, List.reverse_replicate, ih]
      exact hrev Lhalf
    -- Notice: if last block of Lhalf has length >= 2, tail reduces its length by 1 (>= 1);
    -- if last block has length 1, tail drops the last block!
    -- Even simpler: (srsWidthsHalf j) ++ (srsWidthsHalf j).reverse has the SAME countPosRunsAux
    -- as srsWidthsFull j (because duplicating the center element doesn't change countPosRunsAux!)
    have hdup_center : srsNumParts j =
        countPosRunsAux false (srsWidthsHalf j ++ (srsWidthsHalf j).reverse) := by
      unfold srsNumParts srsWidthsFull
      set h := srsWidthsHalf j
      have hh_ne : h ≠ [] := by
        intro hnil; have := srsWidthsHalf_len hj; change h.length = j at this
        rw [hnil] at this; simp at this; omega
      cases hrev : h.reverse with
      | nil =>
        have := congrArg List.length hrev; simp at this
        exact absurd this hh_ne
      | cons z zs =>
        have hlast_h : h.getLast? = some z := by
          rw [← List.head?_reverse, hrev]; rfl
        dsimp only
        rw [hrev, List.tail_cons, countPosRunsAux_append, countPosRunsAux_append, hlast_h]
        congr 1
        by_cases hz : 0 < z <;> simp [countPosRunsAux, hz]
    rw [hdup_center, hhalf_eq]
    have hrev_flat : ((Lhalf.map (fun p => List.replicate p.1 p.2)).flatten).reverse =
        (Lhalf.reverse.map (fun p => List.replicate p.1 p.2)).flatten := by
      have hrev : ∀ L : List (ℕ × ℤ),
          ((L.map (fun p => List.replicate p.1 p.2)).flatten).reverse =
          (L.reverse.map (fun p => List.replicate p.1 p.2)).flatten := by
        intro L
        induction L with
        | nil => rfl
        | cons p ps ih =>
          simp [List.reverse_append, List.reverse_cons, List.map_append,
            List.flatten_append, List.reverse_replicate, ih]
      exact hrev Lhalf
    rw [hrev_flat, ← List.flatten_append, ← List.map_append]
    rw [countPosRunsAux_flatten_replicate false (Lhalf ++ Lhalf.reverse) (by
      intro p hp
      rcases List.mem_append.mp hp with h1 | h2
      · exact hLhalf_pos p h1
      · exact hLhalf_pos p (List.mem_reverse.mp h2))]
    have hmap_eq : (Lhalf ++ Lhalf.reverse).map Prod.snd = W ++ W.reverse := by
      simp [Lhalf, W, List.map_append, List.map_reverse, Function.comp_def]
    rw [hmap_eq]
    -- Similarly countPosRunsAux false (W ++ W.reverse) = countPosRunsAux false (W ++ W.reverse.tail)
    have hdup_W : countPosRunsAux false (W ++ W.reverse) =
        countPosRunsAux false (W ++ W.reverse.tail) := by
      cases hrev : W.reverse with
      | nil =>
        have := congrArg List.length hrev; simp at this
        exact absurd this hW_ne
      | cons z zs =>
        have hlast_W : W.getLast? = some z := by
          rw [← List.head?_reverse, hrev]; rfl
        simp only [List.tail_cons, countPosRunsAux_append, hlast_W]
        congr 1
        by_cases hz : 0 < z <;> simp [countPosRunsAux, hz]
    rw [hdup_W]
    have hpal_nn : ∀ x ∈ W ++ W.reverse.tail, 0 ≤ x := by
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact hW_nn x h1
      · exact hW_nn x (List.mem_reverse.mp (List.mem_of_mem_tail h2))
    have hpal_head : ∃ rest, W ++ W.reverse.tail = 1 :: rest := by
      cases hW_cons : W with
      | nil => exact absurd hW_cons hW_ne
      | cons w0 ws =>
        have hw0 : w0 = 1 := by simpa [hW_cons] using hW_head
        exact ⟨ws ++ (w0 :: ws).reverse.tail, by rw [hw0, List.cons_append]⟩
    rcases hpal_head with ⟨rest, hrest⟩
    have hrest_nn : ∀ x ∈ (1 :: rest : List ℤ), 0 ≤ x := by rwa [← hrest]
    rw [hrest, countPosRunsAux_eq_countZeroToPos_of_nonneg (1 :: rest) hrest_nn false]
    simp only [Bool.not_false, show (0 : ℤ) < 1 by decide, and_self, ↓reduceIte]
    rw [← hrest, countZeroToPos_palindrome hW_ne]
    omega
  -- Step 2: Express countPosToZero W and countZeroToPos W as subsets of odd gaps!
  set Gaps := q.divisors.filter (fun d => d < q ∧ ∀ d' ∈ q.divisors, ¬ (d < d' ∧ d' ≤ B * d))
  have hPZ : countPosToZero W = (Gaps.filter (fun d => B * d ≤ c)).card := by
    rw [countPosToZero_eq_card_filter (srsLegWidth j) c hc1]
    symm
    refine Finset.card_bij (fun d _ => B * d) ?_ ?_ ?_
    · intro d hd
      simp only [Gaps, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at hd ⊢
      rcases hd with ⟨⟨⟨hd_dvd, _⟩, hdlt, hall⟩, hBdle⟩
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
      have hBd2 : 2 ≤ B * d := by nlinarith only [hB2, hd1]
      have hw0 : srsLegWidth j (B * d) = 0 := by
        rw [srsLegWidth_eq_zero_iff hq hjeq (by omega)]
        intro e he hele
        by_contra hgt
        change ¬ B * e ≤ B * d at hgt
        have he_gt : d < e := by nlinarith only [hgt, hB2]
        exact hall e (Nat.mem_divisors.mp he) ⟨he_gt, hele⟩
      have ha1 : a237048 j (B * d) = 1 := by
        rw [a237048_even hq hjeq (by omega)
          (by rw [Nat.mul_mod, hBeven, zero_mul, Nat.zero_mod]) (by omega)]
        rw [Nat.mul_div_right d (by omega)]
        simp [B, hd_dvd]
      have hdiff : srsLegWidth j (B * d) = srsLegWidth j (B * d - 1) - a237048 j (B * d) := by
        unfold srsLegWidth
        have hIcc : Finset.Icc 1 (B * d) = insert (B * d) (Finset.Icc 1 (B * d - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp; omega), add_comm]
        have hev : ¬ ((B * d) % 2 = 1) := by
          rw [Nat.mul_mod, hBeven, zero_mul, Nat.zero_mod]; decide
        simp [hev, sub_eq_add_neg]
      refine ⟨⟨hBd2, hBdle⟩, ?_, hw0⟩
      omega
    · intro d1 _ d2 _ hEq
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < B) hEq
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc, Gaps, Nat.mem_divisors] at hk ⊢
      rcases hk with ⟨⟨hk2, hkc⟩, hw_prev, hw0⟩
      have hdiff : srsLegWidth j k = srsLegWidth j (k - 1) +
          (if k % 2 = 1 then a237048 j k else -a237048 j k) := by
        unfold srsLegWidth
        have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp; omega), add_comm]
      have ha_nn : 0 ≤ a237048 j k := by unfold a237048; split_ifs <;> decide
      have hk_even : k % 2 = 0 := by
        by_contra hodd
        have h1 : k % 2 = 1 := by omega
        simp only [h1, ↓reduceIte] at hdiff; omega
      have ha_eq1 : a237048 j k = 1 := by
        simp only [show ¬ (k % 2 = 1) by omega, ↓reduceIte] at hdiff
        unfold a237048 at hdiff ⊢
        simp only [show ¬ (k % 2 = 1) by omega, ↓reduceIte] at hdiff ⊢
        split_ifs at hdiff ⊢ <;> omega
      rw [a237048_even hq hjeq (by omega) hk_even (by omega)] at ha_eq1
      have hBk : B ∣ k ∧ (k / B) ∣ q := by
        by_contra h
        simp only [show ¬ (2 ^ (m + 1) ∣ k ∧ k / 2 ^ (m + 1) ∣ q) from h, ↓reduceIte] at ha_eq1
        omega
      set d := k / B
      have hk_eq : B * d = k := Nat.mul_div_cancel' hBk.1
      have hdk_le : B * d ≤ c := by omega
      have hd_lt_q : d < q := by
        have h1 : (B * d) * (B * d + 1) ≤ B * q := by
          have h2 : c * (c + 1) ≤ B * q := by
            have : 2 * j = B * q := by rw [hjeq]; dsimp only [B]; rw [pow_succ']; ring
            have hcle' : c * (c + 1) ≤ 2 * j := hcle
            omega
          exact le_trans (Nat.mul_le_mul hdk_le (by omega)) h2
        have h1' : B * (d * (B * d + 1)) ≤ B * q := by simpa [mul_assoc] using h1
        have h1'' : d * (B * d + 1) ≤ q := Nat.le_of_mul_le_mul_left h1' (by omega)
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hBk.2 (by omega)
        have h3 : 3 ≤ B * d + 1 := by nlinarith only [hB2, hd1]
        nlinarith only [h1'', h3, hd1]
      have hall := (srsLegWidth_eq_zero_iff hq hjeq (by omega)).mp hw0
      refine ⟨d, ⟨⟨⟨hBk.2, hq0⟩, hd_lt_q, ?_⟩, hdk_le⟩, hk_eq⟩
      intro d' hd' ⟨hgt, hle⟩
      have h2 : B * d' ≤ k := hall d' (Nat.mem_divisors.mpr hd') (by omega)
      nlinarith only [h2, hk_eq, hgt, hB2]
  -- Step 3: countZeroToPos W = (Gaps.filter (fun d => ¬ (B * d ≤ c))).card via mirror d ↦ q / d!
  have hZP : countZeroToPos W = (Gaps.filter (fun d => ¬ (B * d ≤ c))).card := by
    rw [countZeroToPos_eq_card_filter (srsLegWidth j) c hc1]
    -- First show countZeroToPos W = card of d' ∈ q.divisors with 2 <= d' <= c and ∀ d | q, d < d' → B * d < d'
    -- Then map each such d' to e := q / d' ∈ Gaps with ¬ (B * e ≤ c)!
    refine Finset.card_bij (fun k _ => q / k) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc, Gaps, Nat.mem_divisors] at hk ⊢
      rcases hk with ⟨⟨hk2, hkc⟩, hw_prev0, hw_pos⟩
      have hdiff : srsLegWidth j k = srsLegWidth j (k - 1) +
          (if k % 2 = 1 then a237048 j k else -a237048 j k) := by
        unfold srsLegWidth
        have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp; omega), add_comm]
      have ha_nn : 0 ≤ a237048 j k := by unfold a237048; split_ifs <;> decide
      have hk_odd : k % 2 = 1 := by
        by_contra hev
        simp only [hev, ↓reduceIte] at hdiff; omega
      have ha_eq1 : a237048 j k = 1 := by
        simp only [hk_odd, ↓reduceIte] at hdiff
        unfold a237048 at hdiff ⊢
        simp only [hk_odd, ↓reduceIte] at hdiff ⊢
        split_ifs at hdiff ⊢ <;> omega
      rw [a237048_odd hq hjeq hk_odd] at ha_eq1
      have hk_dvd : k ∣ q := by by_contra h; simp [h] at ha_eq1
      have hkmul : k * (q / k) = q := Nat.mul_div_cancel' hk_dvd
      have hq_div_lt : q / k < q := Nat.div_lt_self (by omega) (by omega)
      have hall_prev := (srsLegWidth_eq_zero_iff hq hjeq (by omega)).mp hw_prev0
      refine ⟨⟨⟨Nat.div_dvd_of_dvd hk_dvd, hq0⟩, hq_div_lt, ?_⟩, ?_⟩
      · intro d' hd' ⟨hgt, hle⟩
        have hd'_dvd : d' ∣ q := hd'.1
        have hd'_mul : d' * (q / d') = q := Nat.mul_div_cancel' hd'_dvd
        have hqd'_lt : q / d' < k := by nlinarith only [hkmul, hd'_mul, hgt, hk2]
        have hBqd' : B * (q / d') ≤ k - 1 :=
          hall_prev (q / d') (Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd'_dvd, hq0⟩) (by omega)
        have hd'_pos : 1 ≤ d' := Nat.pos_of_dvd_of_pos hd'_dvd (by omega)
        have hBqd'_lt : B * (q / d') < k := by omega
        have h1 : B * q < d' * k := by
          calc B * q = B * (d' * (q / d')) := by rw [hd'_mul]
            _ = d' * (B * (q / d')) := by ring
            _ < d' * k := Nat.mul_lt_mul_of_pos_left hBqd'_lt (by omega)
        have h2 : d' * k ≤ B * q := by
          calc d' * k ≤ (B * (q / k)) * k := Nat.mul_le_mul_right k hle
            _ = B * (k * (q / k)) := by ring
            _ = B * q := by rw [hkmul]
        omega
      · -- Show ¬ (B * (q / k) ≤ c): since k <= c, k * (k + 1) <= B * q = B * k * (q / k),
        -- so k + 1 <= B * (q / k), hence (B*(q/k))*(B*(q/k)+1) > k * (B*(q/k)) = B * q = 2 * j!
        intro hBle
        have h1 : k * (k + 1) ≤ B * q := by
          have : 2 * j = B * q := by rw [hjeq]; dsimp only [B]; rw [pow_succ']; ring
          have hcle' : c * (c + 1) ≤ 2 * j := hcle
          exact le_trans (Nat.mul_le_mul hkc (by omega : k + 1 ≤ c + 1)) (by omega)
        have hBq_eq : B * q = k * (B * (q / k)) := by
          calc B * q = B * (k * (q / k)) := by rw [hkmul]
            _ = k * (B * (q / k)) := by ring
        have h2 : k + 1 ≤ B * (q / k) := by
          rw [hBq_eq] at h1
          exact Nat.le_of_mul_le_mul_left h1 (by omega)
        have h3 : (B * (q / k)) * (B * (q / k) + 1) ≤ B * q := by
          have : 2 * j = B * q := by rw [hjeq]; dsimp only [B]; rw [pow_succ']; ring
          have hcle' : c * (c + 1) ≤ 2 * j := hcle
          exact le_trans (Nat.mul_le_mul hBle (by omega : B * (q / k) + 1 ≤ c + 1)) (by omega)
        have hpos_e : 1 ≤ q / k := Nat.div_pos (Nat.le_of_dvd (by omega) hk_dvd) (by omega)
        nlinarith only [h2, h3, hBq_eq, hB2, hpos_e]
    · intro k1 hk1 k2 hk2 hEq
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk1 hk2
      have hdvd_of : ∀ k, 2 ≤ k → k ≤ c → srsLegWidth j (k - 1) = 0 → 0 < srsLegWidth j k → k ∣ q := by
        intro k hk2 hkc hp0 hpos
        have hdiff : srsLegWidth j k = srsLegWidth j (k - 1) +
            (if k % 2 = 1 then a237048 j k else -a237048 j k) := by
          unfold srsLegWidth
          have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp; omega), add_comm]
        have ha_nn : 0 ≤ a237048 j k := by unfold a237048; split_ifs <;> decide
        have hk_odd : k % 2 = 1 := by by_contra hev; simp only [hev, ↓reduceIte] at hdiff; omega
        have ha1 : a237048 j k = 1 := by
          simp only [hk_odd, ↓reduceIte] at hdiff
          unfold a237048 at hdiff ⊢; simp only [hk_odd, ↓reduceIte] at hdiff ⊢
          split_ifs at hdiff ⊢ <;> omega
        rw [a237048_odd hq hjeq hk_odd] at ha1
        by_contra h; simp [h] at ha1
      have hd1 := hdvd_of k1 hk1.1.1 hk1.1.2 hk1.2.1 hk1.2.2
      have hd2 := hdvd_of k2 hk2.1.1 hk2.1.2 hk2.2.1 hk2.2.2
      have hm1 := Nat.mul_div_cancel' hd1
      have hm2 := Nat.mul_div_cancel' hd2
      have hp1 : 0 < q / k1 := Nat.div_pos (Nat.le_of_dvd (by omega) hd1) (by omega)
      rw [hEq] at hm1 hp1
      nlinarith only [hm1, hm2, hp1]
    · intro e he
      simp only [Gaps, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at he ⊢
      rcases he with ⟨⟨⟨he_dvd, _⟩, helt, hall⟩, hBgt⟩
      set k := q / e
      have hk_dvd : k ∣ q := Nat.div_dvd_of_dvd he_dvd
      have hke : e * k = q := Nat.mul_div_cancel' he_dvd
      have hk_ge2 : 2 ≤ k := by
        have he_pos : 1 ≤ e := Nat.pos_of_dvd_of_pos he_dvd (by omega)
        by_contra hlt2
        have hk1 : k = 1 := by
          have : 1 ≤ k := Nat.div_pos (Nat.le_of_dvd (by omega) he_dvd) (by omega)
          omega
        rw [hk1, mul_one] at hke; omega
      -- Show k <= c! Since B * e > c, (B*e)*(B*e+1) >= (c+1)*(c+2) > 2*j = B*q = B*e*k,
      -- so B*e + 1 > k; since B*e even and k odd, k <= B*e - 1, hence k*(k+1) <= k*(B*e) = B*q = 2*j!
      have hk_odd : k % 2 = 1 := by
        rcases hq with ⟨u, hu⟩
        by_contra h
        have h2 : k % 2 = 0 := by omega
        have : (e * k) % 2 = 0 := by rw [Nat.mul_mod, h2, mul_zero, Nat.zero_mod]
        omega
      have hk_lt_Be : k < B * e := by
        have h1 : B * q < (B * e) * (B * e + 1) := by
          have h2 : 2 * j = B * q := by rw [hjeq]; dsimp only [B]; rw [pow_succ']; ring
          have h3 : (c + 1) * (c + 2) ≤ (B * e) * (B * e + 1) :=
            Nat.mul_le_mul (by omega) (by omega)
          have hclt' : 2 * j < (c + 1) * (c + 2) := hclt
          omega
        have h4 : B * q = (B * e) * k := by rw [← hke]; ring
        have hBe_pos : 0 < B * e := by
          have : 1 ≤ e := Nat.pos_of_dvd_of_pos he_dvd (by omega)
          nlinarith only [hB2, this]
        have h5 : k < B * e + 1 := Nat.lt_of_mul_lt_mul_left (h4 ▸ h1)
        have hBe_even : (B * e) % 2 = 0 := by rw [Nat.mul_mod, hBeven, zero_mul, Nat.zero_mod]
        omega
      have hkc : k ≤ c := by
        have h1 : k * (k + 1) ≤ 2 * j := by
          have h2 : 2 * j = B * q := by rw [hjeq]; dsimp only [B]; rw [pow_succ']; ring
          rw [h2, ← hke]
          calc k * (k + 1) ≤ k * (B * e) := Nat.mul_le_mul_left k (by omega)
            _ = B * (e * k) := by ring
        by_contra hgt
        have h3 : (c + 1) * (c + 2) ≤ k * (k + 1) := Nat.mul_le_mul (by omega) (by omega)
        have hclt' : 2 * j < (c + 1) * (c + 2) := hclt
        omega
      have hw_prev0 : srsLegWidth j (k - 1) = 0 := by
        rw [srsLegWidth_eq_zero_iff hq hjeq (by omega)]
        intro d hd hdle
        have hd_dvd : d ∣ q := Nat.dvd_of_mem_divisors hd
        have hdmul : d * (q / d) = q := Nat.mul_div_cancel' hd_dvd
        have hd_lt_k : d < k := by omega
        have hqd_pos : 1 ≤ q / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) (Nat.pos_of_mem_divisors hd)
        have hqd_gt : e < q / d := by nlinarith only [hke, hdmul, hd_lt_k, hqd_pos]
        have hnot := hall (q / d) ⟨Nat.div_dvd_of_dvd hd_dvd, hq0⟩
        have hqd_gt_Be : B * e < q / d := by omega
        have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
        have hlt_k : B * d < k := by nlinarith only [hke, hdmul, hqd_gt_Be, hd_pos]
        change B * d ≤ k - 1
        omega
      have ha1 : a237048 j k = 1 := by
        rw [a237048_odd hq hjeq hk_odd]; simp [hk_dvd]
      have hw_pos : 0 < srsLegWidth j k := by
        have hdiff : srsLegWidth j k = srsLegWidth j (k - 1) +
            (if k % 2 = 1 then a237048 j k else -a237048 j k) := by
          unfold srsLegWidth
          have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp; omega), add_comm]
        simp only [hk_odd, ↓reduceIte] at hdiff
        omega
      exact ⟨k, ⟨⟨hk_ge2, hkc⟩, hw_prev0, hw_pos⟩, Nat.div_div_self he_dvd (by omega)⟩
  -- Combine Step 1, Step 2, Step 3!
  rw [hparts_W, hPZ, hZP]
  unfold numTwoDenseSublists
  rw [if_neg (by omega : j ≠ 0), countDenseGaps_eq_card j hj, denseGaps_eq_odd_gaps hq hjeq]
  have hpart_card : (Gaps.filter (fun d => B * d ≤ c)).card +
      (Gaps.filter (fun d => ¬ (B * d ≤ c))).card = Gaps.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  dsimp only [Gaps, B] at hpart_card ⊢
  omega


/-! ### Part 4: Main Theorem -/


private lemma numOddDivisors_eq_card_odd_part {j m q : ℕ} (hq : Odd q) (hj : j = 2 ^ m * q) :
    numOddDivisors j = q.divisors.card := by
  have hq0 : q ≠ 0 := by rcases hq with ⟨t, rfl⟩; omega
  have hj0 : j ≠ 0 := by rw [hj]; positivity
  unfold numOddDivisors
  congr 1
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hdj, _⟩, hodd⟩
    rw [hj] at hdj
    have hcop : Nat.Coprime d (2 ^ m) :=
      (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hodd)).pow_right m
    exact ⟨hcop.dvd_mul_left.mp hdj, hq0⟩
  · rintro ⟨hdq, _⟩
    have hd_odd : d % 2 = 1 := by
      rcases hdq with ⟨u, hu⟩
      rcases hq with ⟨w, hw⟩
      by_contra h
      have h2 : d % 2 = 0 := by omega
      have : (d * u) % 2 = 0 := by rw [Nat.mul_mod, h2, zero_mul, Nat.zero_mod]
      omega
    exact ⟨⟨by rw [hj]; exact dvd_mul_of_dvd_right hdq (2 ^ m), hj0⟩, hd_odd⟩

private lemma numTwoDenseSublists_eq_odd_iff {j m q : ℕ} (hq : Odd q) (hj : j = 2 ^ m * q) :
    numTwoDenseSublists j = q.divisors.card ↔
      ∀ d ∈ q.divisors, ∀ d' ∈ q.divisors, d < d' → 2 ^ (m + 1) * d < d' := by
  have hq0 : q ≠ 0 := by rcases hq with ⟨t, rfl⟩; omega
  have hj1 : 1 ≤ j := by
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    have : 1 ≤ q := by omega
    rw [hj]; nlinarith
  unfold numTwoDenseSublists
  rw [if_neg (by omega : j ≠ 0), countDenseGaps_eq_card j hj1, denseGaps_eq_odd_gaps hq hj]
  set G := q.divisors.filter (fun d => d < q ∧ ∀ d' ∈ q.divisors, ¬ (d < d' ∧ d' ≤ 2 ^ (m + 1) * d))
  set E := q.divisors.erase q
  have hq_mem : q ∈ q.divisors := Nat.mem_divisors.mpr ⟨dvd_refl q, hq0⟩
  have hE_card : E.card + 1 = q.divisors.card := by
    have := Finset.card_erase_add_one hq_mem
    exact this
  have hG_sub : G ⊆ E := by
    intro d hd
    simp only [G, E, Finset.mem_filter, Finset.mem_erase] at hd ⊢
    exact ⟨by omega, hd.1⟩
  have hcard_iff : 1 + G.card = q.divisors.card ↔ G = E := by
    constructor
    · intro h
      exact Finset.eq_of_subset_of_card_le hG_sub (by omega)
    · intro h
      rw [h]; omega
  rw [hcard_iff]
  constructor
  · intro hGE d hd d' hd' hlt
    have hd_le : d ≤ q := Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1
    have hd'_le : d' ≤ q := Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd').1
    have hd_lt_q : d < q := by omega
    have hd_memE : d ∈ E := Finset.mem_erase.mpr ⟨by omega, hd⟩
    rw [← hGE] at hd_memE
    have hnot := (Finset.mem_filter.mp hd_memE).2.2 d' hd'
    omega
  · intro hall
    ext d
    simp only [G, E, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hd, hlt, _⟩
      exact ⟨by omega, hd⟩
    · rintro ⟨hne, hd⟩
      have hd_le : d ≤ q := Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1
      refine ⟨hd, by omega, ?_⟩
      intro d' hd' ⟨hlt, hle⟩
      have := hall d hd d' hd' hlt
      omega

private lemma srsAllWidthOne_iff_legs {j : ℕ} (hj : 1 ≤ j) :
    srsAllWidthOne j ↔ ∀ k ∈ Finset.Icc 1 (srsRowLen j), srsLegWidth j k ≤ 1 := by
  have hspec := srsRowLen_spec hj
  set c := srsRowLen j
  constructor
  · intro hall k hk
    simp only [Finset.mem_Icc] at hk
    have hpos := srsLegTail_sub_pos hj hk.1 hk.2
    have hmem_half : srsLegWidth j k ∈ srsWidthsHalf j := by
      unfold srsWidthsHalf
      rw [List.mem_flatten]
      refine ⟨List.replicate (srsLegTail j k - srsLegTail j (k + 1)) (srsLegWidth j k), ?_, ?_⟩
      · rw [List.mem_map]
        refine ⟨k - 1, List.mem_range.mpr (by omega), ?_⟩
        simp [show k - 1 + 1 = k by omega]
      · exact List.mem_replicate.mpr ⟨by omega, rfl⟩
    exact hall _ (List.mem_append_left _ hmem_half)
  · intro hlegs w hw
    unfold srsWidthsFull at hw
    have hw_half : w ∈ srsWidthsHalf j := by
      rcases List.mem_append.mp hw with h1 | h2
      · exact h1
      · exact List.mem_reverse.mp (List.mem_of_mem_tail h2)
    unfold srsWidthsHalf at hw_half
    simp only [List.mem_flatten, List.mem_map, List.mem_range] at hw_half
    rcases hw_half with ⟨_, ⟨idx, hidx, rfl⟩, hrep⟩
    rw [(List.mem_replicate.mp hrep).2]
    exact hlegs (idx + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

/-- Core Theorem B: `SRS(j)` has all parts of width `1` iff the number of odd divisors of `j`
equals the number of 2-dense sublists of divisors of `j`. -/
private lemma srsAllWidthOne_iff_odd_eq_twoDense {j : ℕ} (hj : 1 ≤ j) :
    srsAllWidthOne j ↔ numOddDivisors j = numTwoDenseSublists j := by
  rcases exists_two_pow_mul_odd j hj with ⟨m, q, hq, hjeq⟩
  have hq0 : q ≠ 0 := by rcases hq with ⟨t, rfl⟩; omega
  have hspec := srsRowLen_spec hj
  set c := srsRowLen j
  set B := 2 ^ (m + 1)
  have hB2 : 2 ≤ B := by
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    dsimp only [B]; rw [pow_succ']; omega
  have hBeven : B % 2 = 0 := by dsimp only [B]; rw [pow_succ']; omega
  have hc_le : c ≤ 2 * j := by
    by_contra hgt
    have hge : 2 * j + 1 ≤ c := by omega
    nlinarith only [hge, hspec.2.1, hj]
  rw [srsAllWidthOne_iff_legs hj, numOddDivisors_eq_card_odd_part hq hjeq, eq_comm,
    numTwoDenseSublists_eq_odd_iff hq hjeq]
  have hwidth_card : ∀ k, k ≤ 2 * j →
      srsLegWidth j k = ((q.divisors.filter (fun e => e ≤ k ∧ k < B * e)).card : ℤ) := by
    intro k hk
    rw [srsLegWidth_eq_card_sub hq hjeq hk]
    have hsub : q.divisors.filter (fun e => B * e ≤ k) ⊆ q.divisors.filter (· ≤ k) := by
      intro e he; simp only [Finset.mem_filter] at he ⊢; exact ⟨he.1, by nlinarith only [hB2, he.2]⟩
    have hsdiff : (q.divisors.filter (· ≤ k)) \ (q.divisors.filter (fun e => B * e ≤ k)) =
        q.divisors.filter (fun e => e ≤ k ∧ k < B * e) := by
      ext e; simp only [Finset.mem_sdiff, Finset.mem_filter, not_and, not_le]
      exact ⟨fun ⟨⟨hd, h1⟩, h2⟩ => ⟨hd, h1, h2 hd⟩, fun ⟨hd, h1, h2⟩ => ⟨⟨hd, h1⟩, fun _ => h2⟩⟩
    have hcard := Finset.card_sdiff_of_subset hsub
    rw [hsdiff] at hcard
    have hle := Finset.card_le_card hsub
    change ((q.divisors.filter (· ≤ k)).card : ℤ) - ((q.divisors.filter (fun e => B * e ≤ k)).card : ℤ) = _
    omega
  constructor
  · intro hlegs d hd d' hd' hlt
    by_contra hge
    push_neg at hge
    -- Helper: odd divisor x | q with x > c satisfies x^2 >= 2*j
    have hsq_ge : ∀ x ∈ q.divisors, c < x → 2 * j ≤ x * x := by
      intro x hx hcx
      have hx_dvd_q : x ∣ q := (Nat.mem_divisors.mp hx).1
      have hx_dvd_j : x ∣ j := by rw [hjeq]; exact dvd_mul_of_dvd_right hx_dvd_q (2 ^ m)
      rcases hx_dvd_j with ⟨t, ht⟩
      have hge1 : c + 1 ≤ x := by omega
      have hmul : (c + 1) * (c + 2) ≤ x * (x + 1) := Nat.mul_le_mul hge1 (by omega)
      have hlt2 : 2 * j < x * (x + 1) := lt_of_lt_of_le hspec.2.2 hmul
      have hx_pos : 1 ≤ x := Nat.pos_of_dvd_of_pos hx_dvd_q (by omega)
      have h2t_le : 2 * t ≤ x := by nlinarith only [hlt2, ht, hx_pos]
      nlinarith only [h2t_le, ht, hx_pos]
    -- Helper: every x ∈ q.divisors is odd
    have hodd_div : ∀ x ∈ q.divisors, x % 2 = 1 := by
      intro x hx
      rcases (Nat.mem_divisors.mp hx).1 with ⟨u, hu⟩
      rcases hq with ⟨w, hw⟩
      by_contra h
      have h2 : x % 2 = 0 := by omega
      have : (x * u) % 2 = 0 := by rw [Nat.mul_mod, h2, zero_mul, Nat.zero_mod]
      omega
    -- Show we can find a pair (a, b) in q.divisors with a < b <= c and b <= B * a
    have hpair : ∃ a ∈ q.divisors, ∃ b ∈ q.divisors, a < b ∧ b ≤ c ∧ b ≤ B * a := by
      by_cases hd'_le : d' ≤ c
      · exact ⟨d, hd, d', hd', hlt, hd'_le, hge⟩
      · push_neg at hd'_le
        set e1 := q / d'
        set e2 := q / d
        have hd_dvd : d ∣ q := (Nat.mem_divisors.mp hd).1
        have hd'_dvd : d' ∣ q := (Nat.mem_divisors.mp hd').1
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
        have hd'_pos : 0 < d' := Nat.pos_of_dvd_of_pos hd'_dvd (by omega)
        have he1_mul : d' * e1 = q := Nat.mul_div_cancel' hd'_dvd
        have he2_mul : d * e2 = q := Nat.mul_div_cancel' hd_dvd
        have he1_mem : e1 ∈ q.divisors := Nat.mem_divisors.mpr ⟨⟨d', by rw [mul_comm, he1_mul]⟩, hq0⟩
        have he2_mem : e2 ∈ q.divisors := Nat.mem_divisors.mpr ⟨⟨d, by rw [mul_comm, he2_mul]⟩, hq0⟩
        have he1_pos : 0 < e1 := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp he1_mem).1 (by omega)
        have he_lt : e1 < e2 := by nlinarith only [hlt, he1_mul, he2_mul, hd_pos, hd'_pos, he1_pos]
        have he_le : e2 ≤ B * e1 := by
          have : d * e2 ≤ d * (B * e1) := by
            calc d * e2 = q := he2_mul
              _ = d' * e1 := he1_mul.symm
              _ ≤ (B * d) * e1 := Nat.mul_le_mul_right e1 hge
              _ = d * (B * e1) := by ring
          exact Nat.le_of_mul_le_mul_left this hd_pos
        -- Show e2 ≤ c: otherwise d'^2 >= 2j and e2^2 >= 2j, so d' * e2 >= 2j,
        -- contradicting d' * e2 <= B * d * e2 = B * q = 2j with d' * e2 odd!
        have he2_le : e2 ≤ c := by
          by_contra hgt
          push_neg at hgt
          have hsq1 := hsq_ge d' hd' hd'_le
          have hsq2 := hsq_ge e2 he2_mem hgt
          have hprod_le : d' * e2 ≤ 2 * j := by
            calc d' * e2 ≤ (B * d) * e2 := Nat.mul_le_mul_right e2 hge
              _ = B * (d * e2) := by ring
              _ = B * q := by rw [he2_mul]
              _ = 2 * j := by rw [hjeq]; dsimp only [B]; rw [pow_succ']; ring
          have hodd1 := hodd_div d' hd'
          have hodd2 := hodd_div e2 he2_mem
          have hprod_odd : (d' * e2) % 2 = 1 := by rw [Nat.mul_mod, hodd1, hodd2]
          have hprod_lt : d' * e2 < 2 * j := by omega
          have hsq_prod : (d' * e2) * (d' * e2) < (2 * j) * (2 * j) :=
            Nat.mul_lt_mul'' hprod_lt hprod_lt
          have hsq_ge_prod : (2 * j) * (2 * j) ≤ (d' * e2) * (d' * e2) := by
            calc (2 * j) * (2 * j) ≤ (d' * d') * (e2 * e2) := Nat.mul_le_mul hsq1 hsq2
              _ = (d' * e2) * (d' * e2) := by ring
          omega
        exact ⟨e1, he1_mem, e2, he2_mem, he_lt, he2_le, he_le⟩
    rcases hpair with ⟨a, ha, b, hb, hab, hbc, hbBa⟩
    have hb1 : 1 ≤ b := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hb).1 (by omega)
    have hleg_b := hlegs b (Finset.mem_Icc.mpr ⟨hb1, hbc⟩)
    rw [hwidth_card b (le_trans hbc hc_le)] at hleg_b
    have hb_odd := hodd_div b hb
    have hBa_even : (B * a) % 2 = 0 := by rw [Nat.mul_mod, hBeven, zero_mul, Nat.zero_mod]
    have hb_lt_Ba : b < B * a := by omega
    have hb_lt_Bb : b < B * b := by nlinarith only [hB2, hb1]
    set S := q.divisors.filter (fun e => e ≤ b ∧ b < B * e)
    have haS : a ∈ S := Finset.mem_filter.mpr ⟨ha, le_of_lt hab, hb_lt_Ba⟩
    have hbS : b ∈ S := Finset.mem_filter.mpr ⟨hb, le_rfl, hb_lt_Bb⟩
    have hpair_sub : ({a, b} : Finset ℕ) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hcard2 : 2 ≤ S.card := by
      have h1 : ({a, b} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
      have h2 := Finset.card_le_card hpair_sub
      omega
    omega
  · intro hall k hk
    simp only [Finset.mem_Icc] at hk
    rw [hwidth_card k (le_trans hk.2 hc_le)]
    set S := q.divisors.filter (fun e => e ≤ k ∧ k < B * e)
    have hcard1 : S.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [S, Finset.mem_filter] at ha hb
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : B * a < b := hall a ha.1 b hb.1 hlt
        omega
      · have h1 : B * b < a := hall b hb.1 a ha.1 hgt
        omega
    omega

private def srsDiagWidth (j : ℕ) : ℤ := srsLegWidth j (srsRowLen j)

private def numMiddleDivisors (j : ℕ) : ℕ :=
  (j.divisors.filter fun d => j ≤ 2 * d ^ 2 ∧ d ^ 2 < 2 * j).card

/-- Core Theorem A: for every positive integer `j`, the width of `SRS(j)` on the main diagonal
equals the number of middle divisors of `j`. -/
private lemma srsDiagWidth_eq_numMiddleDivisors {j : ℕ} (hj : 1 ≤ j) :
    srsDiagWidth j = (numMiddleDivisors j : ℤ) := by
  rcases exists_two_pow_mul_odd j hj with ⟨m, q, hq, hjeq⟩
  have hq0 : q ≠ 0 := by rcases hq with ⟨t, rfl⟩; omega
  have hq_pos : 1 ≤ q := by omega
  have hspec := srsRowLen_spec hj
  set c := srsRowLen j
  have hc_le : c ≤ 2 * j := by
    by_contra hgt
    have hge : 2 * j + 1 ≤ c := by omega
    nlinarith only [hge, hspec.2.1, hj]
  set B := 2 ^ (m + 1)
  have hB2 : 2 ≤ B := by
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    dsimp only [B]; rw [pow_succ']; omega
  -- Step 1: express srsDiagWidth j as card of odd divisors e | q with e ≤ c < B * e
  have hsub : q.divisors.filter (fun e => B * e ≤ c) ⊆ q.divisors.filter (· ≤ c) := by
    intro e he
    simp only [Finset.mem_filter] at he ⊢
    exact ⟨he.1, by nlinarith only [hB2, he.2]⟩
  have hdiff :
      ((q.divisors.filter (· ≤ c)).card : ℤ) - ((q.divisors.filter (fun e => B * e ≤ c)).card : ℤ) =
        ((q.divisors.filter (fun e => e ≤ c ∧ c < B * e)).card : ℤ) := by
    have hsdiff : (q.divisors.filter (· ≤ c)) \ (q.divisors.filter (fun e => B * e ≤ c)) =
        q.divisors.filter (fun e => e ≤ c ∧ c < B * e) := by
      ext e
      simp only [Finset.mem_sdiff, Finset.mem_filter, not_and, not_le]
      exact ⟨fun ⟨⟨hd, h1⟩, h2⟩ => ⟨hd, h1, h2 hd⟩, fun ⟨hd, h1, h2⟩ => ⟨⟨hd, h1⟩, fun _ => h2⟩⟩
    have hcard := Finset.card_sdiff_of_subset hsub
    rw [hsdiff] at hcard
    have hle := Finset.card_le_card hsub
    omega
  unfold srsDiagWidth
  rw [srsLegWidth_eq_card_sub hq hjeq hc_le, hdiff]
  congr 1
  -- Step 2: bijection between middleDivisors j and {e | q : e ≤ c ∧ c < B * e}
  unfold numMiddleDivisors
  symm
  -- Helper: odd part of any positive integer d
  have hodd_part : ∀ d : ℕ, 1 ≤ d → ∃ a e : ℕ, Odd e ∧ d = 2 ^ a * e := exists_two_pow_mul_odd
  -- Map each middle divisor d to its odd part e = d / 2^(padicValNat 2 d)
  let oddPart : ℕ → ℕ := fun d => d / 2 ^ (padicValNat 2 d)
  have hoddPart_spec : ∀ d : ℕ, 1 ≤ d →
      Odd (oddPart d) ∧ d = 2 ^ (padicValNat 2 d) * oddPart d := by
    intro d hd
    have hne : d ≠ 0 := by omega
    have hdvd : 2 ^ padicValNat 2 d ∣ d := pow_padicValNat_dvd
    have heq : d = 2 ^ padicValNat 2 d * oddPart d := (Nat.mul_div_cancel' hdvd).symm
    have hnot2 : ¬ 2 ∣ oddPart d := by
      intro h2
      have hpow : 2 ^ (padicValNat 2 d + 1) ∣ d := by
        rcases h2 with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        rw [pow_succ, mul_assoc, ← ht, ← heq]
      haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hle := (padicValNat_dvd_iff_le hne).mp hpow
      omega
    exact ⟨Nat.odd_iff.mpr (by omega), heq⟩
  refine Finset.card_bij (fun d _ => oddPart d) ?_ ?_ ?_
  · -- Well-defined: d ∈ middleDivisors j → oddPart d ∈ {e | q : e ≤ c ∧ c < B * e}
    intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
    rcases hd with ⟨⟨hdj, _⟩, hlow, hhi⟩
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdj (by omega)
    rcases hoddPart_spec d hd1 with ⟨he_odd, hdeq⟩
    set a := padicValNat 2 d
    set e := oddPart d
    have he_pos : 1 ≤ e := by rcases he_odd with ⟨t, ht⟩; omega
    -- e ∣ q and a ≤ m
    have he_dvd_q : e ∣ q := by
      have hed : e ∣ j := dvd_trans ⟨2 ^ a, by rw [mul_comm]; exact hdeq⟩ hdj
      rw [hjeq] at hed
      have hcop : Nat.Coprime e (2 ^ m) :=
        (Nat.coprime_two_right.mpr he_odd).pow_right m
      exact hcop.dvd_mul_left.mp hed
    have ha_le_m : a ≤ m := by
      have h2a_dvd : 2 ^ a ∣ 2 ^ m * q := by
        rw [← hjeq]
        exact dvd_trans ⟨e, hdeq⟩ hdj
      have hcop : Nat.Coprime (2 ^ a) q :=
        (Nat.coprime_two_left.mpr hq).pow_left a
      have h2am : 2 ^ a ∣ 2 ^ m := hcop.dvd_of_dvd_mul_right h2a_dvd
      exact (Nat.pow_dvd_pow_iff_le_right (by omega : 1 < 2)).mp h2am
    -- e ≤ c: since e ≤ d, e^2 < 2*j, and e | j
    have he_le_c : e ≤ c := by
      have he_le_d : e ≤ d := by
        have : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by omega)
        nlinarith only [hdeq, this, he_pos]
      have he2 : e ^ 2 < 2 * j := lt_of_le_of_lt (Nat.pow_le_pow_left he_le_d 2) hhi
      have he_dvd_j : e ∣ j := dvd_trans he_dvd_q ⟨2 ^ m, by rw [mul_comm, hjeq]⟩
      rcases he_dvd_j with ⟨t, ht⟩
      have he_lt_2t : e < 2 * t := by nlinarith only [he2, ht, he_pos]
      have hmul : e * (e + 1) ≤ 2 * j := by nlinarith only [he_lt_2t, ht, he_pos]
      by_contra hgt
      have hge : c + 1 ≤ e := by omega
      have : (c + 1) * (c + 2) ≤ e * (e + 1) := Nat.mul_le_mul hge (by omega)
      omega
    -- c < B * e: since d = 2^a * e ≤ 2^m * e, j ≤ 2 * (2^m * e)^2, so q / e ≤ B * e
    have hc_lt_Be : c < B * e := by
      have h2a_le : 2 ^ a ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) ha_le_m
      have hd_le : d ≤ 2 ^ m * e := by rw [hdeq]; exact Nat.mul_le_mul_right e h2a_le
      have hj_le : j ≤ 2 * (2 ^ m * e) ^ 2 :=
        le_trans hlow (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hd_le 2))
      rcases he_dvd_q with ⟨u, hu⟩
      have h2j_eq : 2 * j = (B * e) * u := by
        rw [hjeq, hu]; dsimp only [B]; rw [pow_succ']; ring
      have h2j_le : 2 * j ≤ (B * e) * (B * e) := by
        have h1 : 2 * (2 * (2 ^ m * e) ^ 2) = (B * e) * (B * e) := by
          dsimp only [B]; rw [pow_succ']; ring
        linarith only [hj_le, h1]
      have hBe_pos : 1 ≤ B * e := by nlinarith only [hB2, he_pos]
      have h2j_lt : 2 * j < (B * e) * (B * e + 1) := by nlinarith only [h2j_le, hBe_pos]
      by_contra hle
      have hge : B * e ≤ c := by omega
      have : (B * e) * (B * e + 1) ≤ c * (c + 1) := Nat.mul_le_mul hge (by omega)
      omega
    exact ⟨⟨he_dvd_q, hq0⟩, he_le_c, hc_lt_Be⟩
  · -- Injectivity: two middle divisors with the same odd part must be equal
    intro d1 hd1 d2 hd2 hEq
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd1 hd2
    have h1 : 1 ≤ d1 := Nat.pos_of_dvd_of_pos hd1.1.1 (by omega)
    have h2 : 1 ≤ d2 := Nat.pos_of_dvd_of_pos hd2.1.1 (by omega)
    rcases hoddPart_spec d1 h1 with ⟨_, hd1eq⟩
    rcases hoddPart_spec d2 h2 with ⟨_, hd2eq⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have ha_lt : padicValNat 2 d1 < padicValNat 2 d2 := by
        by_contra hge
        have hpow : 2 ^ padicValNat 2 d2 ≤ 2 ^ padicValNat 2 d1 :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have : d2 ≤ d1 := by
          rw [hd1eq, hd2eq, hEq]; exact Nat.mul_le_mul_right _ hpow
        omega
      have h2d1_le : 2 * d1 ≤ d2 := by
        have hpow : 2 * 2 ^ padicValNat 2 d1 ≤ 2 ^ padicValNat 2 d2 := by
          rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) ha_lt
        rw [hd1eq, hd2eq, hEq, ← mul_assoc]
        exact Nat.mul_le_mul_right _ hpow
      have h4 : 4 * d1 ^ 2 ≤ d2 ^ 2 := by nlinarith only [h2d1_le]
      linarith only [hd1.2.1, hd2.2.2, h4]
    · have ha_lt : padicValNat 2 d2 < padicValNat 2 d1 := by
        by_contra hge
        have hpow : 2 ^ padicValNat 2 d1 ≤ 2 ^ padicValNat 2 d2 :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have : d1 ≤ d2 := by
          rw [hd1eq, hd2eq, hEq]; exact Nat.mul_le_mul_right _ hpow
        omega
      have h2d2_le : 2 * d2 ≤ d1 := by
        have hpow : 2 * 2 ^ padicValNat 2 d2 ≤ 2 ^ padicValNat 2 d1 := by
          rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) ha_lt
        rw [hd1eq, hd2eq, hEq, ← mul_assoc]
        exact Nat.mul_le_mul_right _ hpow
      have h4 : 4 * d2 ^ 2 ≤ d1 ^ 2 := by nlinarith only [h2d2_le]
      linarith only [hd2.2.1, hd1.2.2, h4]
  · -- Surjectivity: given e | q with e ≤ c < B * e, find a ≤ m with d = 2^a * e middle
    intro e he
    simp only [Finset.mem_filter, Nat.mem_divisors] at he
    rcases he with ⟨⟨heq, _⟩, he_le_c, hc_lt_Be⟩
    have he1 : 1 ≤ e := Nat.pos_of_dvd_of_pos heq (by omega)
    have he_odd : Odd e := by
      rcases heq with ⟨u, hu⟩
      rcases hq with ⟨w, hw⟩
      by_contra hne
      rw [Nat.not_odd_iff_even] at hne
      rcases hne with ⟨v, hv⟩
      have : (e * u) % 2 = 0 := by
        rw [hv, show v + v = 2 * v by omega, mul_assoc, Nat.mul_mod_right]
      rw [← hu] at this
      omega
    -- e^2 < 2 * j
    have he2 : e ^ 2 < 2 * j := by
      have h1 : e * (e + 1) ≤ c * (c + 1) := Nat.mul_le_mul he_le_c (by omega)
      nlinarith only [h1, hspec.2.1, he1]
    -- j ≤ 2 * (2^m * e)^2
    have htop : j ≤ 2 * (2 ^ m * e) ^ 2 := by
      have hge : c + 1 ≤ B * e := by omega
      have h2j_lt : 2 * j < (B * e) * (B * e + 1) := by
        have : (c + 1) * (c + 2) ≤ (B * e) * (B * e + 1) := Nat.mul_le_mul hge (by omega)
        omega
      rcases heq with ⟨u, hu⟩
      have h2j_eq : 2 * j = (B * e) * u := by
        rw [hjeq, hu]; dsimp only [B]; rw [pow_succ']; ring
      have hBe_pos : 0 < B * e := by nlinarith only [hB2, he1]
      have hu_le : u ≤ B * e := by
        by_contra hgt
        have : (B * e) * (B * e + 1) ≤ (B * e) * u := Nat.mul_le_mul_left (B * e) (by omega)
        omega
      have h2j_le : 2 * j ≤ (B * e) * (B * e) := by
        rw [h2j_eq]; exact Nat.mul_le_mul_left (B * e) hu_le
      have h1 : (B * e) * (B * e) = 2 * (2 * (2 ^ m * e) ^ 2) := by
        dsimp only [B]; rw [pow_succ']; ring
      omega
    -- Take maximal a ∈ [0, m] such that (2^a * e)^2 < 2 * j
    set S := (Finset.range (m + 1)).filter (fun a => (2 ^ a * e) ^ 2 < 2 * j)
    have h0S : 0 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by simpa using he2⟩
    have hSne : S.Nonempty := ⟨0, h0S⟩
    set a := S.max' hSne
    have haS : a ∈ S := Finset.max'_mem S hSne
    simp only [S, Finset.mem_filter, Finset.mem_range] at haS
    have ha_le : a ≤ m := by omega
    have ha_hi : (2 ^ a * e) ^ 2 < 2 * j := haS.2
    have ha_low : j ≤ 2 * (2 ^ a * e) ^ 2 := by
      by_cases ham : a = m
      · rw [ham]; exact htop
      · have ha1_le : a + 1 ≤ m := by omega
        have hnot : a + 1 ∉ S := by
          intro hmem
          have := Finset.le_max' S (a + 1) hmem
          omega
        simp only [S, Finset.mem_filter, Finset.mem_range, not_and, not_lt] at hnot
        have hge := hnot (by omega)
        have h4 : (2 ^ (a + 1) * e) ^ 2 = 4 * (2 ^ a * e) ^ 2 := by rw [pow_succ']; ring
        omega
    refine ⟨2 ^ a * e, ?_, ?_⟩
    · simp only [Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨?_, by omega⟩, ha_low, ha_hi⟩
      rw [hjeq]
      exact Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 ha_le) heq
    · -- oddPart (2^a * e) = e
      have hd1 : 1 ≤ 2 ^ a * e := by
        have : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by omega)
        nlinarith only [this, he1]
      haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hval : padicValNat 2 (2 ^ a * e) = a := by
        rw [padicValNat.mul (by positivity) (by omega), padicValNat.prime_pow]
        have hve : padicValNat 2 e = 0 := by
          apply padicValNat.eq_zero_of_not_dvd
          rcases he_odd with ⟨t, rfl⟩; omega
        omega
      dsimp only [oddPart]
      rw [hval, Nat.mul_div_right e (by positivity)]




private lemma a033676_spec {j : ℕ} (hj : 1 ≤ j) :
    a033676 j ∣ j ∧ a033676 j * a033676 j ≤ j ∧
      ∀ d : ℕ, d ∣ j → d * d ≤ j → d ≤ a033676 j := by
  have hne : (j.divisors.filter fun d => d * d ≤ j).Nonempty := by
    refine ⟨1, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd j, by omega⟩, by omega⟩⟩
  unfold a033676
  rw [dif_pos hne]
  have hmem := Finset.max'_mem _ hne
  simp only [Finset.mem_filter, Nat.mem_divisors] at hmem
  refine ⟨hmem.1.1, hmem.2, fun d hdj hd2 => ?_⟩
  exact Finset.le_max' _ d (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdj, by omega⟩, hd2⟩)

private lemma a033677_spec {j : ℕ} (hj : 1 ≤ j) :
    a033677 j ∣ j ∧ j ≤ a033677 j * a033677 j ∧
      ∀ d : ℕ, d ∣ j → j ≤ d * d → a033677 j ≤ d := by
  have hne : (j.divisors.filter fun d => j ≤ d * d).Nonempty := by
    refine ⟨j, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl j, by omega⟩, by nlinarith⟩⟩
  unfold a033677
  rw [dif_pos hne]
  have hmem := Finset.min'_mem _ hne
  simp only [Finset.mem_filter, Nat.mem_divisors] at hmem
  refine ⟨hmem.1.1, hmem.2, fun d hdj hd2 => ?_⟩
  exact Finset.min'_le _ d (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdj, by omega⟩, hd2⟩)

private lemma a033676_mul_a033677 {j : ℕ} (hj : 1 ≤ j) :
    a033676 j * a033677 j = j := by
  rcases a033676_spec hj with ⟨hlo_dvd, hlo_sq, hlo_max⟩
  rcases a033677_spec hj with ⟨hhi_dvd, hhi_sq, hhi_min⟩
  set lo := a033676 j
  set hi := a033677 j
  have hlo_pos : 0 < lo := Nat.pos_of_dvd_of_pos hlo_dvd (by omega)
  have hhi_pos : 0 < hi := Nat.pos_of_dvd_of_pos hhi_dvd (by omega)
  -- j / lo is a divisor with (j / lo)^2 >= j, so hi <= j / lo
  have hq1_mul : lo * (j / lo) = j := Nat.mul_div_cancel' hlo_dvd
  have hq1_dvd : (j / lo) ∣ j := ⟨lo, by rw [mul_comm, hq1_mul]⟩
  have hq1_sq : j ≤ (j / lo) * (j / lo) := by nlinarith only [hlo_sq, hq1_mul, hlo_pos]
  have hhi_le : hi ≤ j / lo := hhi_min (j / lo) hq1_dvd hq1_sq
  have hmul_le : lo * hi ≤ j := by
    calc lo * hi ≤ lo * (j / lo) := Nat.mul_le_mul_left lo hhi_le
      _ = j := hq1_mul
  -- j / hi is a divisor with (j / hi)^2 <= j, so j / hi <= lo
  have hq2_mul : hi * (j / hi) = j := Nat.mul_div_cancel' hhi_dvd
  have hq2_dvd : (j / hi) ∣ j := ⟨hi, by rw [mul_comm, hq2_mul]⟩
  have hq2_sq : (j / hi) * (j / hi) ≤ j := by nlinarith only [hhi_sq, hq2_mul, hhi_pos]
  have hq2_le : j / hi ≤ lo := hlo_max (j / hi) hq2_dvd hq2_sq
  have hj_le : j ≤ lo * hi := by
    calc j = hi * (j / hi) := hq2_mul.symm
      _ ≤ hi * lo := Nat.mul_le_mul_left hi hq2_le
      _ = lo * hi := mul_comm hi lo
  omega

private lemma srsWidthsHalf_prefix_last {j : ℕ} (hj : 1 ≤ j) :
    let c := srsRowLen j
    let pref := ((List.range (c - 1)).map fun idx =>
      let k := idx + 1
      List.replicate (srsLegTail j k - srsLegTail j (k + 1)) (srsLegWidth j k)).flatten
    srsWidthsHalf j = pref ++ List.replicate (srsLegTail j c) (srsLegWidth j c) ∧
      pref.length + srsLegTail j c = j := by
  have hspec := srsRowLen_spec hj
  set c := srsRowLen j
  have hc1 : 1 ≤ c := hspec.1
  have htail_zero : srsLegTail j (c + 1) = 0 := srsLegTail_succ_rowLen hj
  have hrange : List.range c = List.range (c - 1) ++ [c - 1] := by
    have : c = (c - 1) + 1 := by omega
    conv_lhs => rw [this]
    exact List.range_succ
  have hflat : srsWidthsHalf j =
      ((List.range (c - 1)).map fun idx =>
        let k := idx + 1
        List.replicate (srsLegTail j k - srsLegTail j (k + 1)) (srsLegWidth j k)).flatten ++
      List.replicate (srsLegTail j c) (srsLegWidth j c) := by
    unfold srsWidthsHalf
    change ((List.range c).map _).flatten = _
    rw [hrange, List.map_append, List.flatten_append]
    simp [show c - 1 + 1 = c by omega, htail_zero]
  have hlen := srsWidthsHalf_len hj
  rw [hflat, List.length_append, List.length_replicate] at hlen
  exact ⟨hflat, hlen⟩

private lemma list_getD_append_right {α : Type*} (l1 l2 : List α) (i : ℕ) (d : α)
    (hi : l1.length ≤ i) :
    (l1 ++ l2).getD i d = l2.getD (i - l1.length) d := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right hi]

private lemma list_getD_append_left {α : Type*} (l1 l2 : List α) (i : ℕ) (d : α)
    (hi : i < l1.length) :
    (l1 ++ l2).getD i d = l1.getD i d := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left hi]

private lemma list_getD_replicate {α : Type*} (n : ℕ) (x d : α) (i : ℕ) (hi : i < n) :
    (List.replicate n x).getD i d = x := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos hi, Option.getD_some]

private lemma srsMeetAtCenter_iff_legs {j : ℕ} (hj : 1 ≤ j) :
    srsMeetAtCenter j ↔
      2 ≤ j ∧ srsLegWidth j (srsRowLen j) = 0 ∧
        srsLegTail j (srsRowLen j) = 1 ∧ 0 < srsLegWidth j (srsRowLen j - 1) := by
  have hspec := srsRowLen_spec hj
  set c := srsRowLen j
  have hc1 : 1 ≤ c := hspec.1
  have htail_pos : 1 ≤ srsLegTail j c := srsLegTail_pos hj hc1 le_rfl
  rcases srsWidthsHalf_prefix_last hj with ⟨hflat, hplen⟩
  set pref := ((List.range (c - 1)).map fun idx =>
    let k := idx + 1
    List.replicate (srsLegTail j k - srsLegTail j (k + 1)) (srsLegWidth j k)).flatten
  change srsWidthsHalf j = pref ++ List.replicate (srsLegTail j c) (srsLegWidth j c) at hflat
  change pref.length + srsLegTail j c = j at hplen
  have hlast_entry : (srsWidthsHalf j).getD (j - 1) 0 = srsLegWidth j c := by
    rw [hflat, list_getD_append_right _ _ _ _ (by omega),
      list_getD_replicate _ _ _ _ (by omega)]
  -- Helper: when srsLegTail j c = 1 and 2 ≤ j, c ≥ 2 and pref.getD (j - 2) 0 = srsLegWidth j (c - 1)
  have hprev_entry : 2 ≤ j → srsLegTail j c = 1 →
      2 ≤ c ∧ (srsWidthsHalf j).getD (j - 2) 0 = srsLegWidth j (c - 1) := by
    intro hj2 htc1
    have hc2 : 2 ≤ c := by
      by_contra hlt
      have hc_eq : c = 1 := by omega
      rw [hc_eq, srsLegTail_one hj] at htc1
      omega
    have hrange2 : List.range (c - 1) = List.range (c - 2) ++ [c - 2] := by
      have : c - 1 = (c - 2) + 1 := by omega
      conv_lhs => rw [this]
      exact List.range_succ
    have hpref_split : pref =
        ((List.range (c - 2)).map fun idx =>
          let k := idx + 1
          List.replicate (srsLegTail j k - srsLegTail j (k + 1)) (srsLegWidth j k)).flatten ++
        List.replicate (srsLegTail j (c - 1) - srsLegTail j c) (srsLegWidth j (c - 1)) := by
      dsimp only [pref]
      rw [hrange2, List.map_append, List.flatten_append]
      simp [show c - 2 + 1 = c - 1 by omega, show c - 1 + 1 = c by omega]
    have hLc1 : 1 ≤ srsLegTail j (c - 1) - srsLegTail j c := by
      have h := srsLegTail_sub_pos (k := c - 1) hj (by omega) (by omega)
      rwa [show c - 1 + 1 = c by omega] at h
    have hplen_eq : pref.length = j - 1 := by omega
    have hprev_eq : pref.getD (j - 2) 0 = srsLegWidth j (c - 1) := by
      have hlen2 : (((List.range (c - 2)).map fun idx =>
            let k := idx + 1
            List.replicate (srsLegTail j k - srsLegTail j (k + 1)) (srsLegWidth j k)).flatten).length +
          (srsLegTail j (c - 1) - srsLegTail j c) = j - 1 := by
        have := congrArg List.length hpref_split
        rw [List.length_append, List.length_replicate, hplen_eq] at this
        omega
      rw [hpref_split, list_getD_append_right _ _ _ _ (by omega),
        list_getD_replicate _ _ _ _ (by omega)]
    refine ⟨hc2, ?_⟩
    rw [hflat, list_getD_append_left _ _ _ _ (by omega), hprev_eq]
  unfold srsMeetAtCenter
  constructor
  · rintro ⟨hj2, hlast0, hprev_pos⟩
    rw [hlast_entry] at hlast0
    have htc1 : srsLegTail j c = 1 := by
      by_contra hne
      have hge2 : 2 ≤ srsLegTail j c := by omega
      have h2 : (srsWidthsHalf j).getD (j - 2) 0 = srsLegWidth j c := by
        rw [hflat, list_getD_append_right _ _ _ _ (by omega),
          list_getD_replicate _ _ _ _ (by omega)]
      rw [h2, hlast0] at hprev_pos
      omega
    rcases hprev_entry hj2 htc1 with ⟨_, hp⟩
    rw [hp] at hprev_pos
    exact ⟨hj2, hlast0, htc1, hprev_pos⟩
  · rintro ⟨hj2, hw0, htc1, hprev_pos⟩
    rcases hprev_entry hj2 htc1 with ⟨_, hp⟩
    exact ⟨hj2, by rw [hlast_entry, hw0], by rw [hp]; exact hprev_pos⟩

/-- Core Theorem C: two parts of `SRS(j)` meet at the center of the Dyck path iff
`2 * a033676 j + 1 = a033677 j`. -/
private lemma srsMeetAtCenter_iff_central_divisors {j : ℕ} (hj : 1 ≤ j) :
    srsMeetAtCenter j ↔ 2 * a033676 j + 1 = a033677 j := by
  have hspec := srsRowLen_spec hj
  set c := srsRowLen j
  have hc1 : 1 ≤ c := hspec.1
  rw [srsMeetAtCenter_iff_legs hj]
  constructor
  · rintro ⟨hj2, hw0, htc1, hprev_pos⟩
    change srsLegWidth j c = 0 at hw0
    change srsLegTail j c = 1 at htc1
    change 0 < srsLegWidth j (c - 1) at hprev_pos
    -- Step 1: c must be even and a237048 j c = 1
    have hstep : srsLegWidth j c = srsLegWidth j (c - 1) +
        (if c % 2 = 1 then a237048 j c else -a237048 j c) := by
      unfold srsLegWidth
      have hIcc : Finset.Icc 1 c = insert c (Finset.Icc 1 (c - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]
    have ha_bounds : 0 ≤ a237048 j c ∧ a237048 j c ≤ 1 := by
      unfold a237048; split_ifs <;> omega
    have hc_even : c % 2 = 0 := by
      by_contra hne
      have hodd : c % 2 = 1 := by omega
      rw [if_pos hodd] at hstep
      omega
    have ha_one : a237048 j c = 1 := by
      rw [if_neg (by omega : ¬ c % 2 = 1)] at hstep
      omega
    unfold a237048 at ha_one
    rw [if_neg (by omega : ¬ c % 2 = 1)] at ha_one
    have hdvd : c ∣ (j - c / 2) := by
      by_contra hnd; rw [if_neg hnd] at ha_one; omega
    -- Step 2: write c = 2 * d and deduce j = d * (2 * d + 1)
    set d := c / 2
    have hc_eq : c = 2 * d := by omega
    have hd1 : 1 ≤ d := by omega
    rcases hdvd with ⟨t, ht⟩
    have hhalf_le : d ≤ j := by
      have : (2 * d) * (2 * d + 1) ≤ 2 * j := by rw [← hc_eq]; exact hspec.2.1
      nlinarith only [this, hd1]
    have hj_eq : j = d * (2 * t + 1) := by
      have h1 : j - d = (2 * d) * t := by rw [← hc_eq]; exact ht
      have h2 : j = (2 * d) * t + d := by omega
      linarith only [h2]
    have h2j_eq : 2 * j = c * (2 * t + 1) := by rw [hj_eq, hc_eq]; ring
    -- Lower bound t >= d from c*(c+1) <= 2*j
    have ht_ge : d ≤ t := by
      have : c * (2 * d + 1) ≤ c * (2 * t + 1) := by
        rw [← h2j_eq, ← hc_eq]; exact hspec.2.1
      have : 2 * d + 1 ≤ 2 * t + 1 := Nat.le_of_mul_le_mul_left this (by omega)
      omega
    -- Upper bound t <= d from srsLegTail j c = 1
    have ht_le : t ≤ d := by
      unfold srsLegTail at htc1
      rw [if_pos ⟨hc1, hspec.2.1⟩] at htc1
      have hnum_lt : 2 * (j + 1) - c * (c + 1) + 2 * c - 1 < 2 * (2 * c) :=
        (Nat.div_lt_iff_lt_mul (show 0 < 2 * c by omega)).mp (by omega)
      have h2j_lt : 2 * j < c * (c + 3) := by
        have h1 : c * (c + 1) ≤ 2 * (j + 1) := by omega
        have hc3 : c * (c + 3) = c * (c + 1) + 2 * c := by ring
        omega
      rw [h2j_eq] at h2j_lt
      have : 2 * t + 1 < c + 3 := Nat.lt_of_mul_lt_mul_left h2j_lt
      omega
    have ht_eq : t = d := by omega
    rw [ht_eq] at hj_eq
    -- Step 3: numMiddleDivisors j = 0 implies no divisor strictly between d and 2*d+1
    have hmid0 : numMiddleDivisors j = 0 := by
      have h := srsDiagWidth_eq_numMiddleDivisors hj
      unfold srsDiagWidth at h
      rw [hw0] at h
      omega
    have hno_between : ∀ e : ℕ, e ∣ j → ¬ (d < e ∧ e < 2 * d + 1) := by
      intro e he ⟨hgt, hlt⟩
      have hmem : e ∈ j.divisors.filter (fun x => j ≤ 2 * x ^ 2 ∧ x ^ 2 < 2 * j) := by
        simp only [Finset.mem_filter, Nat.mem_divisors]
        refine ⟨⟨he, by omega⟩, ?_, ?_⟩
        · have : d + 1 ≤ e := by omega
          nlinarith only [this, hj_eq, hd1]
        · have : e ≤ 2 * d := by omega
          nlinarith only [this, hj_eq, hd1]
      have hpos : 0 < numMiddleDivisors j := Finset.card_pos.mpr ⟨e, hmem⟩
      omega
    -- Step 4: a033676 j = d and a033677 j = 2*d + 1
    rcases a033676_spec hj with ⟨hlo_dvd, hlo_sq, hlo_max⟩
    rcases a033677_spec hj with ⟨hhi_dvd, hhi_sq, hhi_min⟩
    have hd_dvd : d ∣ j := ⟨2 * d + 1, hj_eq⟩
    have h2d1_dvd : (2 * d + 1) ∣ j := ⟨d, by rw [hj_eq, mul_comm]⟩
    have hd_le_lo : d ≤ a033676 j := hlo_max d hd_dvd (by nlinarith only [hj_eq, hd1])
    have hlo_lt_2d1 : a033676 j < 2 * d + 1 := by nlinarith only [hlo_sq, hj_eq, hd1]
    have hlo_eq : a033676 j = d := by
      by_contra hne
      exact hno_between (a033676 j) hlo_dvd ⟨by omega, hlo_lt_2d1⟩
    have hhi_le_2d1 : a033677 j ≤ 2 * d + 1 := hhi_min (2 * d + 1) h2d1_dvd (by nlinarith only [hj_eq, hd1])
    have hd_lt_hi : d < a033677 j := by nlinarith only [hhi_sq, hj_eq, hd1]
    have hhi_eq : a033677 j = 2 * d + 1 := by
      by_contra hne
      exact hno_between (a033677 j) hhi_dvd ⟨hd_lt_hi, by omega⟩
    omega
  · intro hcent
    set d := a033676 j
    rcases a033676_spec hj with ⟨hlo_dvd, hlo_sq, hlo_max⟩
    rcases a033677_spec hj with ⟨hhi_dvd, hhi_sq, hhi_min⟩
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hlo_dvd (by omega)
    have hmul := a033676_mul_a033677 hj
    have hj_eq : j = d * (2 * d + 1) := by rw [← hmul, ← hcent]
    have hj2 : 2 ≤ j := by nlinarith only [hj_eq, hd1]
    -- c = 2 * d
    have hc_eq : c = 2 * d := by
      apply srsRowLen_eq_of hj
      · nlinarith only [hj_eq, hd1]
      · nlinarith only [hj_eq, hd1]
    -- srsLegTail j c = 1
    have htc1 : srsLegTail j c = 1 := by
      unfold srsLegTail
      rw [if_pos ⟨hc1, hspec.2.1⟩, hc_eq, hj_eq]
      have hnum : 2 * (d * (2 * d + 1) + 1) - 2 * d * (2 * d + 1) + 2 * (2 * d) - 1 = 4 * d + 1 := by
        have h1 : 2 * (d * (2 * d + 1) + 1) = 2 * d * (2 * d + 1) + 2 := by ring
        omega
      rw [hnum, show 2 * (2 * d) = 4 * d by ring]
      have h1 : 4 * d + 1 = 1 + (4 * d) * 1 := by ring
      rw [h1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega)]
    -- numMiddleDivisors j = 0 -> srsLegWidth j c = 0
    have hmid0 : numMiddleDivisors j = 0 := by
      unfold numMiddleDivisors
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e he
      have hed : e ∣ j := (Nat.mem_divisors.mp he).1
      rintro ⟨hlow, hhi⟩
      have he_gt_d : d < e := by nlinarith only [hlow, hj_eq, hd1]
      have he_lt_2d1 : e < 2 * d + 1 := by nlinarith only [hhi, hj_eq, hd1]
      by_cases hsq : e * e ≤ j
      · have := hlo_max e hed hsq; omega
      · have := hhi_min e hed (by omega); omega
    have hw0 : srsLegWidth j c = 0 := by
      have h := srsDiagWidth_eq_numMiddleDivisors hj
      unfold srsDiagWidth at h
      rw [hmid0] at h
      exact h
    -- srsLegWidth j (c - 1) = 1 > 0
    have hprev_pos : 0 < srsLegWidth j (c - 1) := by
      have hstep : srsLegWidth j c = srsLegWidth j (c - 1) +
          (if c % 2 = 1 then a237048 j c else -a237048 j c) := by
        unfold srsLegWidth
        have hIcc : Finset.Icc 1 c = insert c (Finset.Icc 1 (c - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]
      have hc_even : ¬ c % 2 = 1 := by omega
      have ha1 : a237048 j c = 1 := by
        unfold a237048
        rw [if_neg hc_even]
        have hdvd : c ∣ (j - c / 2) := by
          refine ⟨d, ?_⟩
          rw [hc_eq, hj_eq]
          have : 2 * d / 2 = d := by omega
          rw [this]
          have : d * (2 * d + 1) = 2 * d * d + d := by ring
          omega
        rw [if_pos hdvd]
      rw [if_neg hc_even, ha1, hw0] at hstep
      omega
    exact ⟨hj2, hw0, htc1, hprev_pos⟩


theorem main_proof :
    ∀ k : ℕ, 1 ≤ k →
      ((srsNumParts k = 4 ∧ srsAllWidthOne k ∧ srsMeetAtCenter k) ↔
        (numTwoDenseSublists k = 4 ∧ numOddDivisors k = 4 ∧ 2 * a033676 k = a033677 k - 1)) := by
  intro k hk
  have hhi_pos : 1 ≤ a033677 k :=
    Nat.pos_of_dvd_of_pos (a033677_spec hk).1 (by omega)
  rw [srsNumParts_eq_numTwoDenseSublists hk, srsAllWidthOne_iff_odd_eq_twoDense hk,
    srsMeetAtCenter_iff_central_divisors hk]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, by omega⟩

end OMA.A264104Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a264104.main :=
  OMA.A264104Proof.main_proof
