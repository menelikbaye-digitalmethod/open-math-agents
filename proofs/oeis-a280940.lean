import OMAStatements.S_oeis_a280940

namespace OMA.A280940Proof

open OMA.S_oeis_a280940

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




/-! ### Part 2: Universal characterization of `splitDense` and 2-dense block lifting -/

private lemma head_eq_of_append_eq {α : Type*} :
    ∀ {l1 l2 : List α} {a : α} {as : List α} (h : l1 ≠ []),
      l1 ++ l2 = a :: as → l1.head h = a
  | [], _, _, _, h, _ => absurd rfl h
  | x :: _, _, _, _, _, heq => by simp at heq; exact heq.1

private lemma pairwise_lt_head_le :
    ∀ {l : List ℕ} (_ : l.Pairwise (· < ·)) (h : l ≠ []), ∀ x ∈ l, l.head h ≤ x
  | [], _, h, _, _ => absurd rfl h
  | a :: as, hpw, _, x, hx => by
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact le_rfl
      · exact le_of_lt ((List.pairwise_cons.mp hpw).1 x hmem)

private lemma pairwise_lt_le_getLast {l : List ℕ} (hpw : l.Pairwise (· < ·)) (h : l ≠ []) :
    ∀ x ∈ l, x ≤ l.getLast h := by
  intro x hx
  obtain ⟨p, u, heq⟩ : ∃ p u, l = p ++ [u] := ⟨l.dropLast, l.getLast h, (List.dropLast_append_getLast h).symm⟩
  have hgl : l.getLast h = u := by simp [heq]
  rw [hgl]; rw [heq] at hx hpw
  rcases List.mem_append.mp hx with hp | hu
  · exact le_of_lt ((List.pairwise_append.mp hpw).2.2 x hp u (by simp))
  · simp at hu; omega

private lemma list_sum_eq_toFinset_sum (L : List ℕ) (hnd : L.Nodup) :
    L.sum = ∑ x ∈ L.toFinset, x := by
  induction L with
  | nil => simp
  | cons a as ih =>
      rcases List.nodup_cons.mp hnd with ⟨ha, has⟩
      simp only [List.sum_cons, List.toFinset_cons]
      rw [Finset.sum_insert (by simp [ha]), ih has]

private def IsBlockDense (B : ℕ) : List ℕ → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => b ≤ B * a ∧ IsBlockDense B (b :: rest)

private def HasBlockGaps (B : ℕ) : List (List ℕ) → Prop
  | [] => True
  | [_] => True
  | l1 :: l2 :: rest =>
      (∀ (h1 : l1 ≠ []) (h2 : l2 ≠ []), B * l1.getLast h1 < l2.head h2) ∧
      HasBlockGaps B (l2 :: rest)

private lemma isBlockDense_append_singleton {B : ℕ} :
    ∀ (l : List ℕ) (x : ℕ), IsBlockDense B l →
      (∀ h : l ≠ [], x ≤ B * l.getLast h) → IsBlockDense B (l ++ [x])
  | [], _, _, _ => trivial
  | [a], x, _, h => ⟨by simpa using h (by simp), trivial⟩
  | a :: b :: rest, x, ⟨h1, h2⟩, hlast => by
      refine ⟨h1, isBlockDense_append_singleton (b :: rest) x h2 ?_⟩
      intro hne
      have := hlast (by simp)
      rwa [List.getLast_cons hne] at this

private lemma isBlockDense_junction {B : ℕ} :
    ∀ (l1 l2 : List ℕ) (h1 : l1 ≠ []) (h2 : l2 ≠ []),
      IsBlockDense B (l1 ++ l2) → l2.head h2 ≤ B * l1.getLast h1
  | [], _, h1, _, _ => absurd rfl h1
  | [a], b :: bs, _, _, ⟨hab, _⟩ => by simpa using hab
  | a :: b :: rest, l2, _, h2, ⟨_, hrest⟩ => by
      have hne : b :: rest ≠ [] := by simp
      have ih := isBlockDense_junction (b :: rest) l2 hne h2 hrest
      simpa [List.getLast_cons hne] using ih

private lemma isBlockDense_of_append_left {B : ℕ} :
    ∀ (l1 l2 : List ℕ), IsBlockDense B (l1 ++ l2) → IsBlockDense B l1
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | a :: b :: rest, l2, ⟨hab, hrest⟩ => ⟨hab, isBlockDense_of_append_left (b :: rest) l2 hrest⟩

private lemma splitDenseAux_spec (B : ℕ) :
    ∀ (rest cur : List ℕ) (last : ℕ) (hcur : cur ≠ []),
      cur.head hcur = last →
      IsBlockDense B cur.reverse →
      let res := splitDenseAux B cur last rest
      (∀ O ∈ res, O ≠ []) ∧
      res.flatten = cur.reverse ++ rest ∧
      (∀ O ∈ res, IsBlockDense B O) ∧
      HasBlockGaps B res
  | [], cur, _, hcur, _, hdense => by
      refine ⟨?_, ?_, ?_, trivial⟩
      · intro O hO; simp only [splitDenseAux, List.mem_singleton] at hO; subst hO; simp [hcur]
      · simp [splitDenseAux]
      · intro O hO; simp only [splitDenseAux, List.mem_singleton] at hO; subst hO; exact hdense
  | d :: ds, cur, last, hcur, hhead, hdense => by
      simp only [splitDenseAux]
      by_cases hgap : B * last < d
      · rw [if_pos hgap]
        rcases splitDenseAux_spec B ds [d] d (by simp) rfl trivial with ⟨hne, hflat, hbd, hbg⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro O hO
          rcases List.mem_cons.mp hO with rfl | hO'
          · simp [hcur]
          · exact hne O hO'
        · simp [List.flatten_cons, hflat]
        · intro O hO
          rcases List.mem_cons.mp hO with rfl | hO'
          · exact hdense
          · exact hbd O hO'
        · cases hres : splitDenseAux B [d] d ds with
          | nil =>
              rw [hres] at hflat
              simp at hflat
          | cons O2 Os =>
              refine ⟨?_, by rw [← hres]; exact hbg⟩
              intro h1 h2
              have hgl : cur.reverse.getLast h1 = last := by
                rw [List.getLast_reverse, hhead]
              have hO2_head : O2.head h2 = d := by
                have hf := hflat
                rw [hres, List.flatten_cons] at hf
                exact head_eq_of_append_eq h2 (by simpa using hf)
              rw [hgl, hO2_head]; exact hgap
      · rw [if_neg hgap]
        have hdense' : IsBlockDense B (d :: cur).reverse := by
          rw [List.reverse_cons]
          apply isBlockDense_append_singleton cur.reverse d hdense
          intro hrev
          rw [List.getLast_reverse, hhead]
          omega
        rcases splitDenseAux_spec B ds (d :: cur) d (by simp) rfl hdense' with ⟨hne, hflat, hbd, hbg⟩
        refine ⟨hne, ?_, hbd, hbg⟩
        rw [hflat, List.reverse_cons, List.append_assoc]
        rfl

private lemma splitDense_spec (B : ℕ) (L : List ℕ) :
    let res := splitDense B L
    (∀ O ∈ res, O ≠ []) ∧
    res.flatten = L ∧
    (∀ O ∈ res, IsBlockDense B O) ∧
    HasBlockGaps B res := by
  cases L with
  | nil => simp [splitDense, HasBlockGaps]
  | cons d ds =>
      simpa [splitDense] using splitDenseAux_spec B ds [d] d (by simp) rfl trivial

private lemma splitDense_unique (B : ℕ) :
    ∀ (Bs1 Bs2 : List (List ℕ)),
      (∀ O ∈ Bs1, O ≠ []) → (∀ O ∈ Bs2, O ≠ []) →
      (∀ O ∈ Bs1, IsBlockDense B O) → (∀ O ∈ Bs2, IsBlockDense B O) →
      HasBlockGaps B Bs1 → HasBlockGaps B Bs2 →
      Bs1.flatten = Bs2.flatten → Bs1 = Bs2
  | [], [], _, _, _, _, _, _, _ => rfl
  | [], O2 :: R2, _, hne2, _, _, _, _, hflat => by
      have hO2 : O2 ≠ [] := hne2 O2 (by simp)
      simp only [List.flatten_nil, List.flatten_cons] at hflat
      have : O2 = [] := (List.append_eq_nil_iff.mp hflat.symm).1
      exact absurd this hO2
  | O1 :: R1, [], hne1, _, _, _, _, _, hflat => by
      have hO1 : O1 ≠ [] := hne1 O1 (by simp)
      simp only [List.flatten_nil, List.flatten_cons] at hflat
      have : O1 = [] := (List.append_eq_nil_iff.mp hflat).1
      exact absurd this hO1
  | O1 :: R1, O2 :: R2, hne1, hne2, hbd1, hbd2, hbg1, hbg2, hflat => by
      have hO1 : O1 ≠ [] := hne1 O1 (by simp)
      have hO2 : O2 ≠ [] := hne2 O2 (by simp)
      simp only [List.flatten_cons] at hflat
      have hOeq : O1 = O2 := by
        rcases List.append_eq_append_iff.mp hflat with ⟨tail, hO2eq, hR1eq⟩ | ⟨tail, hO1eq, hR2eq⟩
        · cases tail with
          | nil => simpa using hO2eq.symm
          | cons x xs =>
              have hle : x ≤ B * O1.getLast hO1 := by
                have h := isBlockDense_junction O1 (x :: xs) hO1 (by simp) (hO2eq ▸ hbd2 O2 (by simp))
                simpa using h
              cases hR1 : R1 with
              | nil => rw [hR1] at hR1eq; simp at hR1eq
              | cons O1' R1' =>
                  have hO1' : O1' ≠ [] := hne1 O1' (by simp [hR1])
                  have hx_eq : x = O1'.head hO1' := by
                    rw [hR1, List.flatten_cons] at hR1eq
                    exact (head_eq_of_append_eq hO1' (by simpa using hR1eq)).symm
                  rw [hR1] at hbg1
                  have hgt := hbg1.1 hO1 hO1'
                  omega
        · cases tail with
          | nil => simpa using hO1eq
          | cons x xs =>
              have hle : x ≤ B * O2.getLast hO2 := by
                have h := isBlockDense_junction O2 (x :: xs) hO2 (by simp) (hO1eq ▸ hbd1 O1 (by simp))
                simpa using h
              cases hR2 : R2 with
              | nil => rw [hR2] at hR2eq; simp at hR2eq
              | cons O2' R2' =>
                  have hO2' : O2' ≠ [] := hne2 O2' (by simp [hR2])
                  have hx_eq : x = O2'.head hO2' := by
                    rw [hR2, List.flatten_cons] at hR2eq
                    exact (head_eq_of_append_eq hO2' (by simpa using hR2eq)).symm
                  rw [hR2] at hbg2
                  have hgt := hbg2.1 hO2 hO2'
                  omega
      subst hOeq
      have hflat' : R1.flatten = R2.flatten := List.append_cancel_left hflat
      have hbg1' : HasBlockGaps B R1 := by cases R1 <;> [trivial; exact hbg1.2]
      have hbg2' : HasBlockGaps B R2 := by cases R2 <;> [trivial; exact hbg2.2]
      congr 1
      exact splitDense_unique B R1 R2
        (fun O hO => hne1 O (List.mem_cons_of_mem _ hO))
        (fun O hO => hne2 O (List.mem_cons_of_mem _ hO))
        (fun O hO => hbd1 O (List.mem_cons_of_mem _ hO))
        (fun O hO => hbd2 O (List.mem_cons_of_mem _ hO))
        hbg1' hbg2' hflat'

private lemma sortedDivisors_pairwise_lt (n : ℕ) : (sortedDivisors n).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

private lemma mem_sortedDivisors {n d : ℕ} (hn : 1 ≤ n) :
    d ∈ sortedDivisors n ↔ d ∈ n.divisors := by
  simp only [sortedDivisors, List.mem_filter, List.mem_range, decide_eq_true_eq, Nat.mem_divisors]
  constructor
  · rintro ⟨_, _, hdn⟩; exact ⟨hdn, by omega⟩
  · rintro ⟨hdn, _⟩
    exact ⟨by have := Nat.le_of_dvd (by omega) hdn; omega,
      Nat.pos_of_dvd_of_pos hdn (by omega), hdn⟩

private lemma sortedDivisors_nodup (n : ℕ) : (sortedDivisors n).Nodup :=
  (List.nodup_range (n := n + 1)).filter _

private lemma list_eq_of_pairwise_lt {l1 l2 : List ℕ}
    (h1 : l1.Pairwise (· < ·)) (h2 : l2.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ l1 ↔ x ∈ l2) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
      cases l2 with
      | nil => rfl
      | cons y ys => exact absurd ((hmem y).mpr (by simp)) (by simp)
  | cons x xs ih =>
      cases l2 with
      | nil => exact absurd ((hmem x).mp (by simp)) (by simp)
      | cons y ys =>
          have h1' := List.pairwise_cons.mp h1
          have h2' := List.pairwise_cons.mp h2
          have hxy : x = y := by
            have hx2 : x ∈ y :: ys := (hmem x).mp (by simp)
            have hy1 : y ∈ x :: xs := (hmem y).mpr (by simp)
            rcases List.mem_cons.mp hx2 with rfl | hx_ys
            · rfl
            · rcases List.mem_cons.mp hy1 with rfl | hy_xs
              · rfl
              · have := h1'.1 y hy_xs
                have := h2'.1 x hx_ys
                omega
          subst hxy
          congr 1
          apply ih h1'.2 h2'.2
          intro z
          constructor
          · intro hz
            have hzx : x < z := h1'.1 z hz
            have hz2 := (hmem z).mp (List.mem_cons_of_mem x hz)
            rcases List.mem_cons.mp hz2 with rfl | h
            · omega
            · exact h
          · intro hz
            have hzx : x < z := h2'.1 z hz
            have hz1 := (hmem z).mpr (List.mem_cons_of_mem x hz)
            rcases List.mem_cons.mp hz1 with rfl | h
            · omega
            · exact h

private lemma sortedDivisors_conj_reverse {q : ℕ} (hq : 1 ≤ q) :
    ((sortedDivisors q).map (fun d => q / d)).reverse = sortedDivisors q := by
  apply list_eq_of_pairwise_lt
  · rw [List.pairwise_reverse, List.pairwise_map]
    refine (sortedDivisors_pairwise_lt q).imp_of_mem ?_
    intro a b ha hb hab
    have had : a ∣ q := (Nat.mem_divisors.mp ((mem_sortedDivisors hq).mp ha)).1
    have hbd : b ∣ q := (Nat.mem_divisors.mp ((mem_sortedDivisors hq).mp hb)).1
    have hm1 := Nat.mul_div_cancel' had
    have hm2 := Nat.mul_div_cancel' hbd
    have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos had (by omega)
    have hb_pos : 0 < b := Nat.pos_of_dvd_of_pos hbd (by omega)
    have hq_pos : 0 < q / b := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hm2; omega
    nlinarith only [hab, hm1, hm2, ha_pos, hb_pos, hq_pos]
  · exact sortedDivisors_pairwise_lt q
  · intro x
    simp only [List.mem_reverse, List.mem_map, mem_sortedDivisors hq, Nat.mem_divisors]
    constructor
    · rintro ⟨d, ⟨hdq, _⟩, rfl⟩
      exact ⟨⟨d, by rw [mul_comm, Nat.mul_div_cancel' hdq]⟩, by omega⟩
    · rintro ⟨hxq, _⟩
      have hmul := Nat.mul_div_cancel' hxq
      refine ⟨q / x, ⟨⟨x, by rw [mul_comm, hmul]⟩, by omega⟩, Nat.div_div_self hxq (by omega)⟩

private lemma isBlockDense_conj_reverse {q B : ℕ} (hq : 1 ≤ q) :
    ∀ (O : List ℕ), (∀ d ∈ O, d ∣ q) → IsBlockDense B O →
      IsBlockDense B (O.map (fun d => q / d)).reverse
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | a :: b :: rest, hdvd, ⟨hab, hrest⟩ => by
      have ih := isBlockDense_conj_reverse hq (b :: rest)
        (fun d hd => hdvd d (List.mem_cons_of_mem a hd)) hrest
      rw [List.map_cons, List.reverse_cons]
      apply isBlockDense_append_singleton _ (q / a) ih
      intro hne
      have hgl : ((b :: rest).map (fun d => q / d)).reverse.getLast hne = q / b := by
        rw [List.getLast_reverse]; rfl
      rw [hgl]
      have ha : a ∣ q := hdvd a (by simp)
      have hb : b ∣ q := hdvd b (by simp)
      have hm1 := Nat.mul_div_cancel' ha
      have hm2 := Nat.mul_div_cancel' hb
      have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos ha (by omega)
      have : a * (q / a) ≤ a * (B * (q / b)) := by
        calc a * (q / a) = q := hm1
          _ = b * (q / b) := hm2.symm
          _ ≤ (B * a) * (q / b) := Nat.mul_le_mul_right _ hab
          _ = a * (B * (q / b)) := by ring
      exact Nat.le_of_mul_le_mul_left this ha_pos

private lemma hasBlockGaps_conj_reverse {q B : ℕ} (hq : 1 ≤ q) :
    ∀ (Bs : List (List ℕ)), (∀ O ∈ Bs, O ≠ [] ∧ ∀ d ∈ O, d ∣ q) → HasBlockGaps B Bs →
      HasBlockGaps B (Bs.map (fun O => (O.map (fun d => q / d)).reverse)).reverse
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | O1 :: O2 :: rest, hspec, ⟨hgap, hrest⟩ => by
      have ih := hasBlockGaps_conj_reverse hq (O2 :: rest)
        (fun O hO => hspec O (List.mem_cons_of_mem O1 hO)) hrest
      have hO1_ne : O1 ≠ [] := (hspec O1 (by simp)).1
      have hO2_ne : O2 ≠ [] := (hspec O2 (by simp)).1
      -- Prove helper: appending a single block with a gap to a HasBlockGaps list preserves HasBlockGaps
      have hstep : ∀ (L : List (List ℕ)) (X : List ℕ), HasBlockGaps B L →
          (∀ (hL : L ≠ []) (h1 : L.getLast hL ≠ []) (h2 : X ≠ []),
            B * (L.getLast hL).getLast h1 < X.head h2) →
          HasBlockGaps B (L ++ [X]) := by
        intro L X hL hcond
        induction L with
        | nil => trivial
        | cons A As ihL =>
            cases As with
            | nil =>
                refine ⟨fun h1 h2 => ?_, trivial⟩
                simpa using hcond (by simp) h1 h2
            | cons A2 As' =>
                refine ⟨hL.1, ihL hL.2 ?_⟩
                intro hne h1 h2
                have := hcond (by simp) (by simpa [List.getLast_cons hne] using h1) h2
                simpa [List.getLast_cons hne] using this
      rw [List.map_cons, List.reverse_cons]
      apply hstep _ _ ih
      intro hL h1 h2
      have hglL : (((O2 :: rest).map (fun (O : List ℕ) => (O.map (fun d => q / d)).reverse)).reverse).getLast hL =
          (O2.map (fun d => q / d)).reverse := by
        rw [List.getLast_reverse]; rfl
      have h_lhs : ((((O2 :: rest).map (fun (O : List ℕ) => (O.map (fun d => q / d)).reverse)).reverse).getLast hL).getLast h1 =
          q / O2.head hO2_ne := by
        have h1' : (O2.map (fun d => q / d)).reverse ≠ [] := by simp [hO2_ne]
        have heq_gl : ∀ {l1 l2 : List ℕ} (hl1 : l1 ≠ []) (hl2 : l2 ≠ []), l1 = l2 → l1.getLast hl1 = l2.getLast hl2 := by
          rintro l1 _ hl1 _ rfl; rfl
        rw [heq_gl h1 h1' hglL, List.getLast_reverse, List.head_map]
      have h_rhs : ((O1.map (fun d => q / d)).reverse).head h2 = q / O1.getLast hO1_ne := by
        rw [List.head_reverse, List.getLast_map]
      rw [h_lhs, h_rhs]
      have ha_dvd : O1.getLast hO1_ne ∣ q := (hspec O1 (by simp)).2 _ (List.getLast_mem hO1_ne)
      have hb_dvd : O2.head hO2_ne ∣ q := (hspec O2 (by simp)).2 _ (List.head_mem hO2_ne)
      have hm1 := Nat.mul_div_cancel' ha_dvd
      have hm2 := Nat.mul_div_cancel' hb_dvd
      have ha_pos : 0 < O1.getLast hO1_ne := Nat.pos_of_dvd_of_pos ha_dvd (by omega)
      have hb_pos : 0 < O2.head hO2_ne := Nat.pos_of_dvd_of_pos hb_dvd (by omega)
      have hq2_pos : 0 < q / O2.head hO2_ne :=
        Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hm2; omega
      have hgt := hgap hO1_ne hO2_ne
      have : O1.getLast hO1_ne * (B * (q / O2.head hO2_ne)) < O1.getLast hO1_ne * (q / O1.getLast hO1_ne) := by
        calc O1.getLast hO1_ne * (B * (q / O2.head hO2_ne))
            = (B * O1.getLast hO1_ne) * (q / O2.head hO2_ne) := by ring
          _ < O2.head hO2_ne * (q / O2.head hO2_ne) := Nat.mul_lt_mul_of_pos_right hgt hq2_pos
          _ = q := hm2
          _ = O1.getLast hO1_ne * (q / O1.getLast hO1_ne) := hm1.symm
      exact Nat.lt_of_mul_lt_mul_left this

/-- Conjugate symmetry of `splitDense B (sortedDivisors q)`. -/
private lemma oddBlocks_conj_reverse {q B : ℕ} (hq : 1 ≤ q) :
    let Bs := splitDense B (sortedDivisors q)
    (Bs.map (fun O => (O.map (fun d => q / d)).reverse)).reverse = Bs := by
  set Bs := splitDense B (sortedDivisors q)
  rcases splitDense_spec B (sortedDivisors q) with ⟨hne, hflat, hbd, hbg⟩
  have hdvd : ∀ O ∈ Bs, ∀ d ∈ O, d ∣ q := by
    intro O hO d hd
    have hmem : d ∈ sortedDivisors q := by
      rw [← hflat, List.mem_flatten]; exact ⟨O, hO, hd⟩
    exact (Nat.mem_divisors.mp ((mem_sortedDivisors hq).mp hmem)).1
  apply splitDense_unique B
  · intro O hO
    simp only [List.mem_reverse, List.mem_map] at hO
    rcases hO with ⟨O', hO', rfl⟩
    simp [hne O' hO']
  · exact hne
  · intro O hO
    simp only [List.mem_reverse, List.mem_map] at hO
    rcases hO with ⟨O', hO', rfl⟩
    exact isBlockDense_conj_reverse hq O' (hdvd O' hO') (hbd O' hO')
  · exact hbd
  · exact hasBlockGaps_conj_reverse hq Bs (fun O hO => ⟨hne O hO, hdvd O hO⟩) hbg
  · exact hbg
  · -- flatten of conjugate-reversed blocks = sortedDivisors q
    have hfl : ∀ L : List (List ℕ),
        ((L.map (fun O => (O.map (fun d => q / d)).reverse)).reverse).flatten =
        ((L.flatten).map (fun d => q / d)).reverse := by
      intro L
      induction L with
      | nil => rfl
      | cons A As ih =>
          rw [List.map_cons, List.reverse_cons, List.flatten_append, List.flatten_singleton,
            List.flatten_cons, List.map_append, List.reverse_append, ih]
    rw [hfl, hflat, sortedDivisors_conj_reverse hq]

/-- Lifting an odd block `O` of `q` to all `2^a * d` (`0 <= a <= m`, `d ∈ O`), sorted. -/
private def liftBlock (j : ℕ) (O : List ℕ) : List ℕ :=
  (sortedDivisors j).filter fun x => x / 2 ^ padicValNat 2 x ∈ O

private lemma oddPart_two_pow_mul {a d : ℕ} (hd : Odd d) :
    (2 ^ a * d) / 2 ^ padicValNat 2 (2 ^ a * d) = d := by
  have hd_pos : 0 < d := by rcases hd with ⟨t, rfl⟩; omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hval : padicValNat 2 (2 ^ a * d) = a := by
    rw [padicValNat.mul (by positivity) (by omega), padicValNat.prime_pow]
    have : padicValNat 2 d = 0 := padicValNat.eq_zero_of_not_dvd (by rcases hd with ⟨t, rfl⟩; omega)
    omega
  rw [hval, Nat.mul_div_right d (by positivity)]

private lemma oddPart_spec {x : ℕ} (hx : 1 ≤ x) :
    Odd (x / 2 ^ padicValNat 2 x) ∧ x = 2 ^ padicValNat 2 x * (x / 2 ^ padicValNat 2 x) := by
  have hdvd : 2 ^ padicValNat 2 x ∣ x := pow_padicValNat_dvd
  have heq : x = 2 ^ padicValNat 2 x * (x / 2 ^ padicValNat 2 x) := (Nat.mul_div_cancel' hdvd).symm
  have hnot2 : ¬ 2 ∣ (x / 2 ^ padicValNat 2 x) := by
    intro h2
    rcases h2 with ⟨t, ht⟩
    have hpow : 2 ^ (padicValNat 2 x + 1) ∣ x := ⟨t, by rw [pow_succ, mul_assoc, ← ht, ← heq]⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have := (padicValNat_dvd_iff_le (by omega : x ≠ 0)).mp hpow
    omega
  exact ⟨Nat.odd_iff.mpr (by omega), heq⟩

private lemma twoDenseSublists_eq_lift {j m q : ℕ} (hq : Odd q) (hj : j = 2 ^ m * q) :
    splitDense 2 (sortedDivisors j) = (splitDense (2 ^ (m + 1)) (sortedDivisors q)).map (liftBlock j) := by
  have hq1 : 1 ≤ q := by rcases hq with ⟨t, rfl⟩; omega
  have hj1 : 1 ≤ j := by
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    rw [hj]; nlinarith only [this, hq1]
  set B := 2 ^ (m + 1)
  set Bs := splitDense B (sortedDivisors q)
  rcases splitDense_spec B (sortedDivisors q) with ⟨hne, hflat, hbd, hbg⟩
  have hBs_pw : ∀ O ∈ Bs, O.Pairwise (· < ·) := by
    have hp := sortedDivisors_pairwise_lt q
    rw [← hflat] at hp
    intro O hO
    have hsub : O.Sublist Bs.flatten := List.sublist_flatten_of_mem hO
    exact hp.sublist hsub
  have hO_odd : ∀ O ∈ Bs, ∀ d ∈ O, Odd d ∧ d ∣ q := by
    intro O hO d hd
    have hmem : d ∈ sortedDivisors q := by rw [← hflat, List.mem_flatten]; exact ⟨O, hO, hd⟩
    have hdq : d ∣ q := (Nat.mem_divisors.mp ((mem_sortedDivisors hq1).mp hmem)).1
    have hd_odd : Odd d := by
      rcases hdq with ⟨u, hu⟩; rcases hq with ⟨w, hw⟩
      by_contra h; rw [Nat.not_odd_iff_even] at h; rcases h with ⟨v, hv⟩
      have : (d * u) % 2 = 0 := by rw [hv, show (v + v) * u = 2 * (v * u) by ring, Nat.mul_mod_right]
      omega
    exact ⟨hd_odd, hdq⟩
  have hlift_mem : ∀ O ∈ Bs, ∀ x, x ∈ liftBlock j O ↔
      ∃ a ≤ m, ∃ d ∈ O, x = 2 ^ a * d := by
    intro O hO x
    simp only [liftBlock, List.mem_filter, decide_eq_true_eq, mem_sortedDivisors hj1, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hxj, _⟩, hop⟩
      have hx1 : 1 ≤ x := Nat.pos_of_dvd_of_pos hxj (by omega)
      rcases oddPart_spec hx1 with ⟨_, hxeq⟩
      have ha_le : padicValNat 2 x ≤ m := by
        have h2a_dvd : 2 ^ padicValNat 2 x ∣ 2 ^ m * q := by
          rw [← hj]; exact dvd_trans ⟨_, hxeq⟩ hxj
        have hcop : Nat.Coprime (2 ^ padicValNat 2 x) q := (Nat.coprime_two_left.mpr hq).pow_left _
        exact (Nat.pow_dvd_pow_iff_le_right (by omega : 1 < 2)).mp (hcop.dvd_of_dvd_mul_right h2a_dvd)
      exact ⟨padicValNat 2 x, ha_le, x / 2 ^ padicValNat 2 x, hop, hxeq⟩
    · rintro ⟨a, ham, d, hdO, rfl⟩
      rcases hO_odd O hO d hdO with ⟨hd_odd, hdq⟩
      refine ⟨⟨by rw [hj]; exact mul_dvd_mul (Nat.pow_dvd_pow 2 ham) hdq, by omega⟩, ?_⟩
      rw [oddPart_two_pow_mul hd_odd]; exact hdO
  -- Helper: head and getLast of liftBlock j O
  have hlift_head_last : ∀ O (hO : O ∈ Bs) (hOne : O ≠ []),
      ∃ hneL : liftBlock j O ≠ [],
        (liftBlock j O).head hneL = O.head hOne ∧
        (liftBlock j O).getLast hneL = 2 ^ m * O.getLast hOne := by
    intro O hO hOne
    have hOhead_mem : O.head hOne ∈ liftBlock j O :=
      (hlift_mem O hO _).mpr ⟨0, Nat.zero_le m, O.head hOne, List.head_mem hOne, by simp⟩
    have hneL : liftBlock j O ≠ [] := List.ne_nil_of_mem hOhead_mem
    have hpwL : (liftBlock j O).Pairwise (· < ·) := (sortedDivisors_pairwise_lt j).filter _
    have hpwO : O.Pairwise (· < ·) := hBs_pw O hO
    have hOmin : ∀ d ∈ O, O.head hOne ≤ d := pairwise_lt_head_le hpwO hOne
    have hOmax : ∀ d ∈ O, d ≤ O.getLast hOne := pairwise_lt_le_getLast hpwO hOne
    have hhead : (liftBlock j O).head hneL = O.head hOne := by
      apply le_antisymm
      · exact pairwise_lt_head_le hpwL hneL _ hOhead_mem
      · rcases (hlift_mem O hO _).mp (List.head_mem hneL) with ⟨a, _, d, hdO, hEq⟩
        have h1 : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by omega)
        have hle := hOmin d hdO
        nlinarith only [hEq, h1, hle]
    have hlast : (liftBlock j O).getLast hneL = 2 ^ m * O.getLast hOne := by
      have htop_mem : 2 ^ m * O.getLast hOne ∈ liftBlock j O :=
        (hlift_mem O hO _).mpr ⟨m, le_rfl, O.getLast hOne, List.getLast_mem hOne, rfl⟩
      apply le_antisymm
      · rcases (hlift_mem O hO _).mp (List.getLast_mem hneL) with ⟨a, ham, d, hdO, hEq⟩
        rw [hEq]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) ham) (hOmax d hdO)
      · exact pairwise_lt_le_getLast hpwL hneL _ htop_mem
    exact ⟨hneL, hhead, hlast⟩
  symm
  apply splitDense_unique 2
  · intro L hL
    rcases List.mem_map.mp hL with ⟨O, hO, rfl⟩
    exact (hlift_head_last O hO (hne O hO)).1
  · exact (splitDense_spec 2 (sortedDivisors j)).1
  · -- Each liftBlock j O is 2-dense!
    intro L hL
    rcases List.mem_map.mp hL with ⟨O, hO, rfl⟩
    have hpwL : (liftBlock j O).Pairwise (· < ·) := (sortedDivisors_pairwise_lt j).filter _
    have hbdO : IsBlockDense B O := hbd O hO
    -- Equivalent characterization: for every x ∈ liftBlock j O that is not the last element,
    -- there exists y ∈ liftBlock j O with x < y ≤ 2 * x!
    have hex_next : ∀ x ∈ liftBlock j O, x < 2 ^ m * O.getLast (hne O hO) →
        ∃ y ∈ liftBlock j O, x < y ∧ y ≤ 2 * x := by
      intro x hx hxlt
      rcases (hlift_mem O hO x).mp hx with ⟨a, ham, d, hdO, rfl⟩
      by_cases ham' : a < m
      · refine ⟨2 ^ (a + 1) * d, (hlift_mem O hO _).mpr ⟨a + 1, by omega, d, hdO, rfl⟩, ?_, ?_⟩
        · have hd_pos : 0 < d := by rcases (hO_odd O hO d hdO).1 with ⟨t, rfl⟩; omega
          have h1 : 2 ^ (a + 1) * d = 2 * (2 ^ a * d) := by rw [pow_succ']; ring
          have h2a : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by omega)
          nlinarith only [h1, h2a, hd_pos]
        · rw [pow_succ']; ring_nf; exact le_rfl
      · have haeq : a = m := by omega
        subst a
        have hd_lt : d < O.getLast (hne O hO) := by
          have h2m_pos : 0 < 2 ^ m := by positivity
          exact Nat.lt_of_mul_lt_mul_left hxlt
        -- Find the immediate successor d' of d in O (with d < d' ≤ B * d)
        have hnext_O : ∀ (L' : List ℕ), L'.Pairwise (· < ·) → IsBlockDense B L' →
            ∀ u ∈ L', (∃ w ∈ L', u < w) → ∃ d' ∈ L', u < d' ∧ d' ≤ B * u := by
          intro L' hpw' hbd'
          induction L' with
          | nil => intro _ h; simp at h
          | cons u1 rest ih =>
              cases rest with
              | nil => intro u hu ⟨w, hw, hlt⟩; simp at hu hw; omega
              | cons u2 rest' =>
                  intro u hu hex
                  rcases List.mem_cons.mp hu with rfl | hu'
                  · exact ⟨u2, by simp, (List.pairwise_cons.mp hpw').1 u2 (by simp), hbd'.1⟩
                  · have hex' : ∃ w ∈ u2 :: rest', u < w := by
                      rcases hex with ⟨w, hw, hlt⟩
                      rcases List.mem_cons.mp hw with rfl | hw'
                      · have := (List.pairwise_cons.mp hpw').1 u hu'; omega
                      · exact ⟨w, hw', hlt⟩
                    rcases ih (List.pairwise_cons.mp hpw').2 hbd'.2 u hu' hex' with ⟨d', hd', h1, h2⟩
                    exact ⟨d', List.mem_cons_of_mem u1 hd', h1, h2⟩
        rcases hnext_O O (hBs_pw O hO) hbdO d hdO ⟨O.getLast (hne O hO), List.getLast_mem (hne O hO), hd_lt⟩ with
          ⟨d', hd'O, hdd', hd'le⟩
        -- Choose smallest b <= m such that 2^m * d < 2^b * d' (same hcross as denseGaps_eq_odd_gaps!)
        have hcross : ∀ n, n ≤ m → 2 ^ m * d < 2 ^ n * d' →
            ∃ b ≤ n, 2 ^ m * d < 2 ^ b * d' ∧ 2 ^ b * d' ≤ 2 * (2 ^ m * d) := by
          intro n
          induction n with
          | zero =>
              intro _ hlt
              have hB : B * d = 2 * (2 ^ m * d) := by dsimp only [B]; rw [pow_succ']; ring
              exact ⟨0, le_rfl, hlt, by simpa [hB] using hd'le⟩
          | succ n ihn =>
              intro hnm hlt
              by_cases hprev : 2 ^ m * d < 2 ^ n * d'
              · rcases ihn (by omega) hprev with ⟨b, hbn, h1, h2⟩
                exact ⟨b, by omega, h1, h2⟩
              · exact ⟨n + 1, le_rfl, hlt, by rw [pow_succ', mul_assoc]; omega⟩
        have h2md' : 2 ^ m * d < 2 ^ m * d' := Nat.mul_lt_mul_of_pos_left hdd' (by positivity)
        rcases hcross m le_rfl h2md' with ⟨b, hbm, h1, h2⟩
        exact ⟨2 ^ b * d', (hlift_mem O hO _).mpr ⟨b, hbm, d', hd'O, rfl⟩, h1, h2⟩
    -- Deduce IsBlockDense 2 (liftBlock j O) from pairwise < and hex_next!
    have hdense_of_next : ∀ (l : List ℕ), l.Pairwise (· < ·) →
        (∀ x ∈ l, (∃ z ∈ l, x < z) → ∃ y ∈ l, x < y ∧ y ≤ 2 * x) → IsBlockDense 2 l := by
      intro l
      induction l with
      | nil => intro _ _; trivial
      | cons a rest ih =>
          cases rest with
          | nil => intro _ _; trivial
          | cons b rest' =>
              intro hpw hnxt
              have hpw' := List.pairwise_cons.mp hpw
              have hab : a < b := hpw'.1 b (by simp)
              rcases hnxt a (by simp) ⟨b, by simp, hab⟩ with ⟨y, hy, hay, hy2a⟩
              have hby : b ≤ y := by
                rcases List.mem_cons.mp hy with rfl | hy'
                · omega
                · rcases List.mem_cons.mp hy' with rfl | hy''
                  · exact le_rfl
                  · exact le_of_lt ((List.pairwise_cons.mp hpw'.2).1 y hy'')
              refine ⟨by omega, ih hpw'.2 ?_⟩
              intro x hx ⟨z, hz, hxz⟩
              rcases hnxt x (List.mem_cons_of_mem a hx) ⟨z, List.mem_cons_of_mem a hz, hxz⟩ with ⟨y', hy', hxy', hy'2x⟩
              rcases List.mem_cons.mp hy' with rfl | hy''
              · have := hpw'.1 x hx; omega
              · exact ⟨y', hy'', hxy', hy'2x⟩
    apply hdense_of_next _ hpwL
    intro x hx ⟨z, hz, hxz⟩
    have hz_le : z ≤ 2 ^ m * O.getLast (hne O hO) := by
      rcases (hlift_mem O hO z).mp hz with ⟨a, ham, d, hdO, rfl⟩
      have hd_le : d ≤ O.getLast (hne O hO) := by
        obtain ⟨l, u, hOc⟩ : ∃ l u, O = l ++ [u] := ⟨O.dropLast, O.getLast (hne O hO), (List.dropLast_append_getLast (hne O hO)).symm⟩
        have hgl : O.getLast (hne O hO) = u := by simp [hOc]
        rw [hgl]
        have hpwO := hBs_pw O hO
        rw [hOc] at hdO hpwO
        rcases List.mem_append.mp hdO with hl | hu
        · exact le_of_lt ((List.pairwise_append.mp hpwO).2.2 d hl u (by simp))
        · simp at hu; omega
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) ham) hd_le
    exact hex_next x hx (lt_of_lt_of_le hxz hz_le)
  · exact (splitDense_spec 2 (sortedDivisors j)).2.2.1
  · -- HasBlockGaps 2 (Bs.map (liftBlock j))
    have hbg_map : ∀ (L : List (List ℕ)), (∀ O ∈ L, O ∈ Bs) → HasBlockGaps B L →
        HasBlockGaps 2 (L.map (liftBlock j)) := by
      intro L
      induction L with
      | nil => intro _ _; trivial
      | cons O1 rest ih =>
          cases rest with
          | nil => intro _ _; trivial
          | cons O2 rest' =>
              intro hmem ⟨hgap, hrest⟩
              refine ⟨?_, ih (fun O hO => hmem O (List.mem_cons_of_mem _ hO)) hrest⟩
              intro h1 h2
              have hO1 : O1 ∈ Bs := hmem O1 (by simp)
              have hO2 : O2 ∈ Bs := hmem O2 (by simp)
              rcases hlift_head_last O1 hO1 (hne O1 hO1) with ⟨_, _, hlast1⟩
              rcases hlift_head_last O2 hO2 (hne O2 hO2) with ⟨_, hhead2, _⟩
              rw [hlast1, hhead2]
              have hgt := hgap (hne O1 hO1) (hne O2 hO2)
              have hB : 2 * (2 ^ m * O1.getLast (hne O1 hO1)) = B * O1.getLast (hne O1 hO1) := by
                dsimp only [B]; rw [pow_succ']; ring
              omega
    exact hbg_map Bs (fun _ h => h) hbg
  · exact (splitDense_spec 2 (sortedDivisors j)).2.2.2
  · -- Flatten equality: (Bs.map (liftBlock j)).flatten = sortedDivisors j
    rw [(splitDense_spec 2 (sortedDivisors j)).2.1]
    apply list_eq_of_pairwise_lt
    · -- Pairwise < on flattened liftBlocks: each block is pairwise < and between blocks max < min!
      have hpw_flat : ∀ (L : List (List ℕ)), (∀ O ∈ L, O ∈ Bs) → HasBlockGaps B L →
          (L.map (liftBlock j)).flatten.Pairwise (· < ·) := by
        intro L
        induction L with
        | nil => intro _ _; simp
        | cons O1 rest ih =>
            intro hmem hbgL
            simp only [List.map_cons, List.flatten_cons, List.pairwise_append]
            refine ⟨(sortedDivisors_pairwise_lt j).filter _, ?_, ?_⟩
            · cases rest with
              | nil => simp
              | cons O2 rest' =>
                  exact ih (fun O hO => hmem O (List.mem_cons_of_mem _ hO)) hbgL.2
            · intro x hx y hy
              have hO1 : O1 ∈ Bs := hmem O1 (by simp)
              rcases hlift_head_last O1 hO1 (hne O1 hO1) with ⟨hne1, _, hlast1⟩
              -- x <= max(liftBlock j O1) = 2^m * O1.getLast
              have hx_le : x ≤ 2 ^ m * O1.getLast (hne O1 hO1) := by
                rcases (hlift_mem O1 hO1 x).mp hx with ⟨a, ham, d, hdO, rfl⟩
                have hd_le : d ≤ O1.getLast (hne O1 hO1) := by
                  obtain ⟨l, u, hOc⟩ : ∃ l u, O1 = l ++ [u] := ⟨O1.dropLast, O1.getLast (hne O1 hO1), (List.dropLast_append_getLast (hne O1 hO1)).symm⟩
                  have hgl : O1.getLast (hne O1 hO1) = u := by simp [hOc]
                  rw [hgl]; have hpwO := hBs_pw O1 hO1; rw [hOc] at hdO hpwO
                  rcases List.mem_append.mp hdO with hl | hu
                  · exact le_of_lt ((List.pairwise_append.mp hpwO).2.2 d hl u (by simp))
                  · simp at hu; omega
                exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) ham) hd_le
              -- y is in liftBlock j O' for some O' in rest; show 2^m * O1.getLast < O'.head <= y
              rw [List.mem_flatten] at hy
              rcases hy with ⟨_, hmem_m, hy_in⟩
              rcases List.mem_map.mp hmem_m with ⟨O', hO'_rest, rfl⟩
              have hO' : O' ∈ Bs := hmem O' (List.mem_cons_of_mem _ hO'_rest)
              have hlt_chain : ∀ (A : List ℕ) (R : List (List ℕ))
                  (hm : ∀ O ∈ A :: R, O ∈ Bs), HasBlockGaps B (A :: R) →
                  ∀ O' (hO'R : O' ∈ R),
                    B * A.getLast (hne A (hm A (by simp))) <
                    O'.head (hne O' (hm O' (List.mem_cons_of_mem _ hO'R))) := by
                intro A R
                induction R generalizing A with
                | nil => intro _ _ _ h; simp at h
                | cons A2 R' ihR =>
                    intro hm hbg' O'' hO''
                    have h1 := hbg'.1 (hne A (hm A (by simp))) (hne A2 (hm A2 (by simp)))
                    rcases List.mem_cons.mp hO'' with rfl | hO''R
                    · exact h1
                    · have h2 := ihR A2 (fun O hO => hm O (List.mem_cons_of_mem _ hO)) hbg'.2 O'' hO''R
                      have hA2_le : A2.head (hne A2 (hm A2 (by simp))) ≤ A2.getLast (hne A2 (hm A2 (by simp))) :=
                        pairwise_lt_le_getLast (hBs_pw A2 (hm A2 (by simp))) _ _ (List.head_mem _)
                      have hB1 : 1 ≤ B := Nat.one_le_pow (m + 1) 2 (by omega)
                      nlinarith only [h1, h2, hA2_le, hB1]
              have hgt := hlt_chain O1 rest hmem hbgL O' hO'_rest
              rcases (hlift_mem O' hO' y).mp hy_in with ⟨b, _, e, heO', rfl⟩
              have he_ge : O'.head (hne O' hO') ≤ e :=
                pairwise_lt_head_le (hBs_pw O' hO') (hne O' hO') e heO'
              have h1 : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by omega)
              have hB : B * O1.getLast (hne O1 hO1) = 2 * (2 ^ m * O1.getLast (hne O1 hO1)) := by
                dsimp only [B]; rw [pow_succ']; ring
              nlinarith only [hx_le, hgt, he_ge, h1, hB]
      exact hpw_flat Bs (fun _ h => h) hbg
    · exact sortedDivisors_pairwise_lt j
    · intro x
      simp only [List.mem_flatten, List.mem_map]
      constructor
      · rintro ⟨_, ⟨O, _, rfl⟩, hx⟩
        exact (List.mem_filter.mp hx).1
      · intro hx
        have hxj : x ∣ j := (Nat.mem_divisors.mp ((mem_sortedDivisors hj1).mp hx)).1
        have hx1 : 1 ≤ x := Nat.pos_of_dvd_of_pos hxj (by omega)
        rcases oddPart_spec hx1 with ⟨hop_odd, hxeq⟩
        have hop_dvd_q : (x / 2 ^ padicValNat 2 x) ∣ q := by
          have h1 : (x / 2 ^ padicValNat 2 x) ∣ 2 ^ m * q := by
            rw [← hj]; exact dvd_trans ⟨2 ^ padicValNat 2 x, by rw [mul_comm]; exact hxeq⟩ hxj
          exact ((Nat.coprime_two_right.mpr hop_odd).pow_right m).dvd_of_dvd_mul_left h1
        have hop_mem : x / 2 ^ padicValNat 2 x ∈ Bs.flatten := by
          rw [hflat, mem_sortedDivisors hq1]; exact Nat.mem_divisors.mpr ⟨hop_dvd_q, by omega⟩
        rcases List.mem_flatten.mp hop_mem with ⟨O, hO, hop_in⟩
        exact ⟨liftBlock j O, ⟨O, hO, rfl⟩, List.mem_filter.mpr ⟨hx, decide_eq_true hop_in⟩⟩


/-- Step difference `W_t - W_{t-1}` for `1 <= t <= 2 * j`. -/
private lemma srsLegWidth_step {j m q t : ℕ} (hq : Odd q) (hj : j = 2 ^ m * q)
    (ht1 : 1 ≤ t) (ht2 : t ≤ 2 * j) :
    srsLegWidth j t - srsLegWidth j (t - 1) =
      (if t ∣ q then (1 : ℤ) else 0) -
      (if (2 ^ (m + 1) ∣ t ∧ (t / 2 ^ (m + 1)) ∣ q) then (1 : ℤ) else 0) := by
  have hstep : srsLegWidth j t - srsLegWidth j (t - 1) =
      if t % 2 = 1 then a237048 j t else -a237048 j t := by
    unfold srsLegWidth
    have hIcc : Finset.Icc 1 t = insert t (Finset.Icc 1 (t - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    ring
  rw [hstep]
  by_cases hodd : t % 2 = 1
  · rw [if_pos hodd, a237048_odd hq hj hodd]
    have hndvd : ¬ (2 ^ (m + 1) ∣ t ∧ (t / 2 ^ (m + 1)) ∣ q) := by
      rintro ⟨hdvd, _⟩
      have h2 : 2 ∣ t := dvd_trans (by rw [pow_succ']; exact dvd_mul_right 2 (2 ^ m)) hdvd
      omega
    rw [if_neg hndvd, sub_zero]
  · rw [if_neg hodd, a237048_even hq hj ht1 (by omega) ht2]
    have hndvd : ¬ t ∣ q := by
      intro hdvd
      rcases hdvd with ⟨u, hu⟩; rcases hq with ⟨w, hw⟩
      have h2 : t % 2 = 0 := by omega
      have : (t * u) % 2 = 0 := by rw [Nat.mul_mod, h2, zero_mul, Nat.zero_mod]
      omega
    rw [if_neg hndvd, zero_sub]


private def legSlice (j u v : ℕ) : List ℤ :=
  ((List.range (v + 1 - u)).map fun idx =>
    let t := idx + u
    List.replicate (srsLegTail j t - srsLegTail j (t + 1)) (srsLegWidth j t)).flatten


private lemma legSlice_append {j u m v : ℕ} (hum : u ≤ m + 1) (hmv : m ≤ v) :
    legSlice j u v = legSlice j u m ++ legSlice j (m + 1) v := by
  unfold legSlice
  have h1 : v + 1 - u = (m + 1 - u) + (v + 1 - (m + 1)) := by omega
  rw [h1, List.range_add, List.map_append, List.flatten_append]
  congr 1
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro idx _
  simp only [Function.comp_apply]
  have h2 : (m + 1 - u) + idx + u = idx + (m + 1) := by omega
  rw [h2]

private lemma legSlice_eq_srsWidthsHalf {j : ℕ} (hj : 1 ≤ j) :
    legSlice j 1 (srsRowLen j) = srsWidthsHalf j := by
  unfold legSlice srsWidthsHalf
  rw [show srsRowLen j + 1 - 1 = srsRowLen j by omega]

private lemma mem_legSlice_iff {j u v : ℕ} (hj : 1 ≤ j) (hu : 1 ≤ u) (hvc : v ≤ srsRowLen j) (x : ℤ) :
    x ∈ legSlice j u v ↔ ∃ t, u ≤ t ∧ t ≤ v ∧ x = srsLegWidth j t := by
  unfold legSlice
  simp only [List.mem_flatten, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨idx, hidx, rfl⟩, hrep⟩
    exact ⟨idx + u, by omega, by omega, (List.mem_replicate.mp hrep).2⟩
  · rintro ⟨t, hut, htv, rfl⟩
    have hpos : 1 ≤ srsLegTail j t - srsLegTail j (t + 1) :=
      srsLegTail_sub_pos hj (by omega) (by omega)
    refine ⟨List.replicate (srsLegTail j t - srsLegTail j (t + 1)) (srsLegWidth j t),
      ⟨t - u, by omega, by simp [show t - u + u = t by omega]⟩,
      List.mem_replicate.mpr ⟨by omega, rfl⟩⟩

private lemma legSlice_ne_nil {j u v : ℕ} (hj : 1 ≤ j) (hu : 1 ≤ u) (huv : u ≤ v)
    (hvc : v ≤ srsRowLen j) : legSlice j u v ≠ [] := by
  have hmem : srsLegWidth j u ∈ legSlice j u v :=
    (mem_legSlice_iff hj hu hvc _).mpr ⟨u, le_rfl, huv, rfl⟩
  exact List.ne_nil_of_mem hmem

private lemma legSlice_head {j u v : ℕ} (hj : 1 ≤ j) (hu : 1 ≤ u) (huv : u ≤ v)
    (hvc : v ≤ srsRowLen j) :
    (legSlice j u v).head (legSlice_ne_nil hj hu huv hvc) = srsLegWidth j u := by
  have hsplit : legSlice j u v =
      List.replicate (srsLegTail j u - srsLegTail j (u + 1)) (srsLegWidth j u) ++
      legSlice j (u + 1) v := by
    by_cases hEq : u = v
    · subst hEq
      unfold legSlice
      simp [show u + 1 - u = 1 by omega, show u + 1 - (u + 1) = 0 by omega]
    · have := legSlice_append (j := j) (u := u) (m := u) (v := v) (by omega) (by omega)
      rw [this]
      congr 1
      unfold legSlice
      simp [show u + 1 - u = 1 by omega]
  have hpos := srsLegTail_sub_pos hj hu (by omega)
  have hrep_ne : List.replicate (srsLegTail j u - srsLegTail j (u + 1)) (srsLegWidth j u) ≠ [] := by
    simp; omega
  have h1 : (legSlice j u v).head? = some (srsLegWidth j u) := by
    rw [hsplit, List.head?_append_of_ne_nil _ hrep_ne]
    cases hm : srsLegTail j u - srsLegTail j (u + 1) with
    | zero => omega
    | succ m => rfl
  rw [List.head?_eq_some_head (legSlice_ne_nil hj hu huv hvc)] at h1
  exact Option.some.inj h1

private lemma legSlice_getLast {j u v : ℕ} (hj : 1 ≤ j) (hu : 1 ≤ u) (huv : u ≤ v)
    (hvc : v ≤ srsRowLen j) :
    (legSlice j u v).getLast (legSlice_ne_nil hj hu huv hvc) = srsLegWidth j v := by
  have hsplit : legSlice j u v =
      legSlice j u (v - 1) ++
      List.replicate (srsLegTail j v - srsLegTail j (v + 1)) (srsLegWidth j v) := by
    by_cases hEq : u = v
    · subst hEq
      unfold legSlice
      simp [show u + 1 - u = 1 by omega, show u - 1 + 1 - u = 0 by omega]
    · have := legSlice_append (j := j) (u := u) (m := v - 1) (v := v) (by omega) (by omega)
      rw [this, show v - 1 + 1 = v by omega]
      congr 1
      unfold legSlice
      simp [show v + 1 - v = 1 by omega]
  have hpos := srsLegTail_sub_pos hj (by omega) hvc
  have hrep_ne : List.replicate (srsLegTail j v - srsLegTail j (v + 1)) (srsLegWidth j v) ≠ [] := by
    simp; omega
  have h1 : (legSlice j u v).getLast? = some (srsLegWidth j v) := by
    rw [hsplit, List.getLast?_append_of_ne_nil _ hrep_ne, List.getLast?_replicate, if_neg (by omega)]
  rw [List.getLast?_eq_some_getLast (legSlice_ne_nil hj hu huv hvc)] at h1
  exact Option.some.inj h1



/-- Filtering odd elements from `liftBlock j O` recovers `O` (and hence its length). -/
private lemma liftBlock_odd_count {j m q : ℕ} (hq : Odd q) (hj : j = 2 ^ m * q)
    (O : List ℕ) (hO_odd : ∀ d ∈ O, Odd d ∧ d ∣ q) (hO_pw : O.Pairwise (· < ·)) :
    ((liftBlock j O).filter (fun d => d % 2 == 1)).length = O.length := by
  have hq1 : 1 ≤ q := by rcases hq with ⟨t, rfl⟩; omega
  have hj1 : 1 ≤ j := by
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    rw [hj]; nlinarith only [this, hq1]
  have heq : (liftBlock j O).filter (fun d => d % 2 == 1) = O := by
    apply list_eq_of_pairwise_lt
    · exact ((sortedDivisors_pairwise_lt j).filter _).filter _
    · exact hO_pw
    · intro x
      simp only [liftBlock, List.mem_filter, mem_sortedDivisors hj1, Nat.mem_divisors,
        decide_eq_true_eq, beq_iff_eq]
      constructor
      · rintro ⟨⟨⟨_, _⟩, hmem⟩, hodd⟩
        have hval : padicValNat 2 x = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
        rw [hval, pow_zero, Nat.div_one] at hmem
        exact hmem
      · intro hxO
        have ⟨hx_odd, hxq⟩ := hO_odd x hxO
        have hval : padicValNat 2 x = 0 :=
          padicValNat.eq_zero_of_not_dvd (by rcases hx_odd with ⟨t, rfl⟩; omega)
        refine ⟨⟨⟨dvd_trans hxq (by rw [hj]; exact dvd_mul_left q (2 ^ m)), by omega⟩, ?_⟩, ?_⟩
        · rw [hval, pow_zero, Nat.div_one]; exact hxO
        · rcases hx_odd with ⟨t, rfl⟩; omega
  rw [heq]

private def edgeUps : List ℤ → ℤ
  | [] => 0
  | [_] => 0
  | a :: b :: xs => max 0 (b - a) + edgeUps (b :: xs)

private def edgeDowns : List ℤ → ℤ
  | [] => 0
  | [_] => 0
  | a :: b :: xs => max 0 (a - b) + edgeDowns (b :: xs)

private def stepUps (prev : ℤ) : List ℤ → ℤ
  | [] => 0
  | x :: xs => max 0 (x - prev) + stepUps x xs

private lemma stepUps_eq_edgeUps (prev : ℤ) (l : List ℤ) :
    stepUps prev l = edgeUps (prev :: l) := by
  induction l generalizing prev with
  | nil => rfl
  | cons x xs ih =>
      simp only [stepUps, edgeUps, ih]

private lemma edgeUps_sub_edgeDowns :
    ∀ (a : ℤ) (l : List ℤ), edgeUps (a :: l) - edgeDowns (a :: l) = (a :: l).getLast (by simp) - a
  | a, [] => by simp [edgeUps, edgeDowns]
  | a, b :: xs => by
      have ih := edgeUps_sub_edgeDowns b xs
      simp only [edgeUps, edgeDowns, List.getLast_cons (show b :: xs ≠ [] by simp)]
      have hdiff : max 0 (b - a) - max 0 (a - b) = b - a := by omega
      linarith only [ih, hdiff]

private lemma edgeUps_append_singleton (a : ℤ) (l : List ℤ) (z : ℤ) :
    edgeUps (a :: l ++ [z]) = edgeUps (a :: l) + max 0 (z - (a :: l).getLast (by simp)) := by
  induction l generalizing a with
  | nil => simp [edgeUps]
  | cons b xs ih =>
      simp only [List.cons_append, edgeUps, List.getLast_cons (show b :: xs ≠ [] by simp)]
      rw [← List.cons_append, ih b]; ring

private lemma edgeDowns_append_singleton (a : ℤ) (l : List ℤ) (z : ℤ) :
    edgeDowns (a :: l ++ [z]) = edgeDowns (a :: l) + max 0 ((a :: l).getLast (by simp) - z) := by
  induction l generalizing a with
  | nil => simp [edgeDowns]
  | cons b xs ih =>
      simp only [List.cons_append, edgeDowns, List.getLast_cons (show b :: xs ≠ [] by simp)]
      rw [← List.cons_append, ih b]; ring

private lemma edgeUps_reverse : ∀ (l : List ℤ), edgeUps l.reverse = edgeDowns l
  | [] => rfl
  | [a] => rfl
  | a :: b :: xs => by
      have ih := edgeUps_reverse (b :: xs)
      have hrev_ne : (b :: xs).reverse ≠ [] := by simp
      rcases List.exists_cons_of_ne_nil hrev_ne with ⟨h0, t0, hrev_eq⟩
      have hlast : (h0 :: t0).getLast (by simp) = b := by
        have := congrArg (fun u => u.getLast?) hrev_eq
        rw [List.getLast?_reverse] at this
        simp only [List.head?_cons, List.getLast?_eq_some_getLast (show h0 :: t0 ≠ [] by simp)] at this
        exact Option.some.inj this.symm
      rw [List.reverse_cons, hrev_eq, edgeUps_append_singleton, hlast, ← hrev_eq, ih]
      simp only [edgeDowns]; ring

private lemma stepUps_nonneg (prev : ℤ) (l : List ℤ) : 0 ≤ stepUps prev l := by
  induction l generalizing prev with
  | nil => simp [stepUps]
  | cons x xs ih =>
      simp only [stepUps]
      have h1 : (0 : ℤ) ≤ max 0 (x - prev) := le_max_left _ _
      have h2 := ih x
      omega

private lemma stepUps_append (prev : ℤ) (l1 l2 : List ℤ) :
    stepUps prev (l1 ++ l2) = stepUps prev l1 + stepUps (l1.getLastD prev) l2 := by
  induction l1 generalizing prev with
  | nil => simp [stepUps]
  | cons x xs ih =>
      simp only [List.cons_append, stepUps, List.getLastD_cons]
      rw [ih x]; ring

private lemma stepUps_replicate_pos (prev w : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    stepUps prev (List.replicate k w) = max 0 (w - prev) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h1 : ∀ t : ℕ, stepUps w (List.replicate t w) = 0 := by
    intro t; induction t with
    | zero => rfl
    | succ t iht => simp [List.replicate_succ, stepUps, iht]
  rw [Nat.add_comm, List.replicate_succ, stepUps, h1 m, add_zero]

private lemma stepUps_reverse_eq (l : List ℤ) (hnn : ∀ x ∈ l, 0 ≤ x) :
    stepUps 0 l.reverse = stepUps 0 l := by
  rw [stepUps_eq_edgeUps, stepUps_eq_edgeUps]
  have hlast_nn : 0 ≤ (0 :: l).getLast (by simp) := by
    have hm := List.getLast_mem (show (0 :: l) ≠ [] by simp)
    rcases List.mem_cons.mp hm with h0 | h1
    · omega
    · exact hnn _ h1
  have hlast_rev_nn : 0 ≤ (0 :: l.reverse).getLast (by simp) := by
    have hm := List.getLast_mem (show (0 :: l.reverse) ≠ [] by simp)
    rcases List.mem_cons.mp hm with h0 | h1
    · omega
    · exact hnn _ (List.mem_reverse.mp h1)
  have h1 : edgeUps (0 :: l ++ [0]) = edgeUps (0 :: l) := by
    rw [edgeUps_append_singleton]; omega
  have h2 : edgeUps (0 :: l.reverse ++ [0]) = edgeUps (0 :: l.reverse) := by
    rw [edgeUps_append_singleton]; omega
  have h3 : edgeUps (0 :: l ++ [0]) = edgeDowns (0 :: l ++ [0]) := by
    have hsub := edgeUps_sub_edgeDowns 0 (l ++ [0])
    have hl : (0 :: (l ++ [0])).getLast (by simp) = 0 := by
      rw [List.getLast_cons (by simp), List.getLast_append_singleton]
    rw [hl] at hsub
    change edgeUps (0 :: (l ++ [0])) = edgeDowns (0 :: (l ++ [0]))
    omega
  have h4 : (0 :: l ++ [0]).reverse = 0 :: l.reverse ++ [0] := by
    simp [List.reverse_append]
  rw [← h2, ← h4, edgeUps_reverse, ← h3, h1]

private lemma getLastD_eq_getLast' {α : Type*} (a : α) :
    ∀ (l : List α) (h : l ≠ []), l.getLastD a = l.getLast h
  | [], h => absurd rfl h
  | [x], _ => rfl
  | x :: y :: xs, _ => by
      rw [List.getLastD_cons, List.getLast_cons (show y :: xs ≠ [] by simp)]
      exact getLastD_eq_getLast' x (y :: xs) (by simp)

private lemma stepUps_palindrome (l : List ℤ) (hne : l ≠ []) (hnn : ∀ x ∈ l, 0 ≤ x) :
    stepUps 0 (l ++ l.reverse.tail) = 2 * stepUps 0 l - l.getLast hne := by
  have hrev_ne : l.reverse ≠ [] := by simp [hne]
  have hrev_eq : l.reverse = l.getLast hne :: l.reverse.tail := by
    cases hr : l.reverse with
    | nil => exact absurd hr hrev_ne
    | cons h t =>
        have hh : h = l.getLast hne := by
          have := congrArg List.head? hr
          rw [List.head?_reverse, List.getLast?_eq_some_getLast hne] at this
          exact Option.some.inj this.symm
        simp [hh]
  have hlast_nn : 0 ≤ l.getLast hne := hnn _ (List.getLast_mem hne)
  have hrev_steps : stepUps 0 l.reverse = l.getLast hne + stepUps (l.getLast hne) l.reverse.tail := by
    conv_lhs => rw [hrev_eq]
    simp only [stepUps]
    omega
  rw [stepUps_append, getLastD_eq_getLast' 0 l hne]
  have hrev_sym := stepUps_reverse_eq l hnn
  linarith only [hrev_steps, hrev_sym]

private lemma posRunStepUpsAux_all_zero :
    ∀ (l : List ℤ), (∀ x ∈ l, x = 0) → posRunStepUpsAux 0 0 l = []
  | [], _ => by simp [posRunStepUpsAux]
  | x :: xs, hall => by
      have hx : x = 0 := hall x (by simp)
      simp only [posRunStepUpsAux, hx, lt_irrefl, ↓reduceIte, List.nil_append]
      exact posRunStepUpsAux_all_zero xs (fun y hy => hall y (List.mem_cons_of_mem x hy))

private lemma posRunStepUpsAux_all_pos :
    ∀ (l : List ℤ) (prev acc : ℤ) (hne : l ≠ []),
      0 ≤ acc → (0 < acc ∨ prev < l.head hne) → (∀ x ∈ l, 0 < x) →
      posRunStepUpsAux prev acc l = [acc + stepUps prev l]
  | [], _, _, hne, _, _, _ => absurd rfl hne
  | [x], prev, acc, _, hacc, hpos_start, hall => by
      have hx : 0 < x := hall x (by simp)
      have hpos : 0 < acc + max 0 (x - prev) := by
        simp only [List.head_cons] at hpos_start
        rcases hpos_start with h | h <;> omega
      simp only [posRunStepUpsAux, if_pos hx, if_pos hpos, stepUps, add_zero]
  | x :: y :: xs, prev, acc, _, hacc, hpos_start, hall => by
      have hx : 0 < x := hall x (by simp)
      have hpos : 0 < acc + max 0 (x - prev) := by
        simp only [List.head_cons] at hpos_start
        rcases hpos_start with h | h <;> omega
      have ih := posRunStepUpsAux_all_pos (y :: xs) x (acc + max 0 (x - prev)) (by simp)
        (by omega) (Or.inl hpos) (fun z hz => hall z (List.mem_cons_of_mem x hz))
      rw [posRunStepUpsAux, if_pos hx, ih]
      simp only [stepUps, List.cons.injEq, and_true]; ring

private lemma posRunStepUpsAux_append_of_head_zero (l1 l2 : List ℤ) (prev acc : ℤ)
    (hl2 : l2 = [] ∨ ∃ l2', l2 = 0 :: l2') :
    posRunStepUpsAux prev acc (l1 ++ l2) = posRunStepUpsAux prev acc l1 ++ posRunStepUpsAux 0 0 l2 := by
  induction l1 generalizing prev acc with
  | nil =>
      rcases hl2 with rfl | ⟨l2', rfl⟩
      · simp [posRunStepUpsAux]
      · simp [posRunStepUpsAux]
  | cons x xs ih =>
      simp only [List.cons_append, posRunStepUpsAux]
      by_cases hx : 0 < x
      · rw [if_pos hx, if_pos hx]; exact ih x (acc + max 0 (x - prev))
      · rw [if_neg hx, if_neg hx, List.append_assoc]; congr 1; exact ih 0 0

private lemma posRunStepUpsAux_append_zero_sep (l1 l2 : List ℤ) (prev acc : ℤ) :
    posRunStepUpsAux prev acc (l1 ++ 0 :: l2) = posRunStepUpsAux prev acc l1 ++ posRunStepUpsAux 0 0 l2 := by
  rw [posRunStepUpsAux_append_of_head_zero l1 (0 :: l2) prev acc (Or.inr ⟨l2, rfl⟩)]
  simp [posRunStepUpsAux]

private lemma posRunStepUpsAux_reverse :
    ∀ (l : List ℤ), (∀ x ∈ l, 0 ≤ x) →
      posRunStepUpsAux 0 0 l.reverse = (posRunStepUpsAux 0 0 l).reverse := by
  intro l
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | h k ih =>
      intro hnn
      cases l with
      | nil => simp [posRunStepUpsAux]
      | cons x xs =>
          by_cases hx : x = 0
          · subst hx
            have hxs_nn : ∀ y ∈ xs, 0 ≤ y := fun y hy => hnn y (List.mem_cons_of_mem 0 hy)
            have hih := ih xs.length (by simp [← hn]) xs rfl hxs_nn
            rw [List.reverse_cons]
            rw [show posRunStepUpsAux 0 0 (0 :: xs) = posRunStepUpsAux 0 0 xs by simp [posRunStepUpsAux]]
            rw [posRunStepUpsAux_append_zero_sep xs.reverse [] 0 0]
            simp [posRunStepUpsAux, hih]
          · have hx_pos : 0 < x := by have := hnn x (by simp); omega
            set p := (x :: xs).takeWhile (fun z => decide (0 < z))
            set r := (x :: xs).dropWhile (fun z => decide (0 < z))
            have hsplit : x :: xs = p ++ r := (List.takeWhile_append_dropWhile (p := fun z => decide (0 < z)) (l := x :: xs)).symm
            have hp_ne : p ≠ [] := by
              dsimp only [p]; rw [List.takeWhile_cons, if_pos (by simpa using hx_pos)]; simp
            have hp_pos : ∀ y ∈ p, 0 < y := fun y hy =>
              decide_eq_true_eq.mp (List.mem_takeWhile_imp (p := fun z => decide (0 < z)) hy)
            have hp_nn : ∀ y ∈ p, 0 ≤ y := fun y hy => le_of_lt (hp_pos y hy)
            have hr_head : r = [] ∨ ∃ r', r = 0 :: r' := by
              cases hr : r with
              | nil => exact Or.inl rfl
              | cons y ys =>
                  right
                  have hy_mem : y ∈ x :: xs := by rw [hsplit, hr]; simp
                  have hy_nn := hnn y hy_mem
                  have hy_not_pos : ¬ 0 < y := by
                    have hdw_head : ∀ (L : List ℤ) (z : ℤ) (zs : List ℤ),
                        L.dropWhile (fun w => decide (0 < w)) = z :: zs → ¬ 0 < z := by
                      intro L
                      induction L with
                      | nil => intro z zs h; simp at h
                      | cons a as iha =>
                          intro z zs h
                          rw [List.dropWhile_cons] at h
                          by_cases ha : decide (0 < a) = true
                          · rw [if_pos ha] at h; exact iha z zs h
                          · rw [if_neg ha] at h
                            have : a = z := (List.cons.inj h).1
                            subst this
                            simpa using ha
                    exact hdw_head (x :: xs) y ys hr
                  have hy0 : y = 0 := by omega
                  exact ⟨ys, by rw [hy0]⟩
            have hp_rev_pos : ∀ y ∈ p.reverse, 0 < y := fun y hy => hp_pos y (List.mem_reverse.mp hy)
            have hp_rev_ne : p.reverse ≠ [] := by simp [hp_ne]
            have hp_runs : posRunStepUpsAux 0 0 p = [stepUps 0 p] := by
              rw [posRunStepUpsAux_all_pos p 0 0 hp_ne le_rfl (Or.inr (hp_pos _ (List.head_mem hp_ne))) hp_pos, zero_add]
            have hp_rev_runs : posRunStepUpsAux 0 0 p.reverse = [stepUps 0 p] := by
              rw [posRunStepUpsAux_all_pos p.reverse 0 0 hp_rev_ne le_rfl
                (Or.inr (hp_rev_pos _ (List.head_mem hp_rev_ne))) hp_rev_pos, zero_add,
                stepUps_reverse_eq p hp_nn]
            rcases hr_head with hr_nil | ⟨r', hr_eq⟩
            · have hpeq : x :: xs = p := by rw [hsplit, hr_nil, List.append_nil]
              rw [hpeq, hp_runs, hp_rev_runs]; rfl
            · have hr'_len : r'.length < k := by
                have hlen := congrArg List.length hsplit
                rw [hn, hr_eq] at hlen
                simp only [List.length_cons, List.length_append] at hlen
                have hp_len : 1 ≤ p.length := List.length_pos_of_ne_nil hp_ne
                omega
              have hr'_nn : ∀ y ∈ r', 0 ≤ y := fun y hy => hnn y (by rw [hsplit, hr_eq]; simp [hy])
              have hih := ih r'.length hr'_len r' rfl hr'_nn
              have hlhs : posRunStepUpsAux 0 0 (x :: xs) = [stepUps 0 p] ++ posRunStepUpsAux 0 0 r' := by
                rw [hsplit, hr_eq, posRunStepUpsAux_append_zero_sep, hp_runs]
              have hrhs : posRunStepUpsAux 0 0 (x :: xs).reverse =
                  posRunStepUpsAux 0 0 r'.reverse ++ [stepUps 0 p] := by
                rw [hsplit, hr_eq, List.reverse_append, List.reverse_cons, List.append_assoc,
                  List.singleton_append, posRunStepUpsAux_append_zero_sep, hp_rev_runs]
              rw [hlhs, hrhs, List.reverse_append, hih]; rfl

/-- Step-ups of `legSlice j u v` when `srsLegWidth j (u - 1) = 0` equals the number of
odd divisors of `q` in `[u, v]`. -/
private lemma stepUps_legSlice {j m q u v : ℕ} (hq : Odd q) (hj : j = 2 ^ m * q)
    (hu : 1 ≤ u) (huv : u ≤ v) (hvc : v ≤ srsRowLen j)
    (hWprev : srsLegWidth j (u - 1) = 0) :
    stepUps 0 (legSlice j u v) = ((q.divisors.filter (fun d => u ≤ d ∧ d ≤ v)).card : ℤ) := by
  have hq1 : 1 ≤ q := by rcases hq with ⟨t, rfl⟩; omega
  have hj1 : 1 ≤ j := by
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    rw [hj]; nlinarith only [this, hq1]
  have hspec := srsRowLen_spec hj1
  have hc_le_2j : srsRowLen j ≤ 2 * j := by
    by_contra hgt; have hge : 2 * j + 1 ≤ srsRowLen j := by omega
    nlinarith only [hge, hspec.2.1, hj1]
  have hstep_max : ∀ t, 1 ≤ t → t ≤ 2 * j →
      max (0 : ℤ) (srsLegWidth j t - srsLegWidth j (t - 1)) = if t ∣ q then 1 else 0 := by
    intro t ht1 ht2
    rw [srsLegWidth_step hq hj ht1 ht2]
    by_cases htq : t ∣ q
    · have hndvd : ¬ (2 ^ (m + 1) ∣ t ∧ (t / 2 ^ (m + 1)) ∣ q) := by
        rintro ⟨hdvd, _⟩
        have h2 : 2 ∣ t := dvd_trans (by rw [pow_succ']; exact dvd_mul_right 2 (2 ^ m)) hdvd
        have h2q : 2 ∣ q := dvd_trans h2 htq
        rcases hq with ⟨w, hw⟩; rcases h2q with ⟨u', hu'⟩; omega
      rw [if_pos htq, if_neg hndvd]; omega
    · rw [if_neg htq]
      by_cases he : 2 ^ (m + 1) ∣ t ∧ (t / 2 ^ (m + 1)) ∣ q
      · rw [if_pos he]; omega
      · rw [if_neg he]; omega
  -- Prove by induction on v >= u that stepUps 0 (legSlice j u v) = ∑ t ∈ Icc u v, max 0 (W_t - W_{t-1})
  have hsum : ∀ w, u ≤ w → w ≤ srsRowLen j →
      stepUps 0 (legSlice j u w) = ∑ t ∈ Finset.Icc u w, max (0 : ℤ) (srsLegWidth j t - srsLegWidth j (t - 1)) := by
    intro w huw hwc
    induction w with
    | zero => omega
    | succ w ih =>
        by_cases hbase : u = w + 1
        · rw [← hbase]
          have hslice : legSlice j u u =
              List.replicate (srsLegTail j u - srsLegTail j (u + 1)) (srsLegWidth j u) := by
            unfold legSlice
            simp [show u + 1 - u = 1 by omega]
          rw [hslice, stepUps_replicate_pos 0 _ (srsLegTail_sub_pos hj1 hu (by omega)), Finset.Icc_self,
            Finset.sum_singleton, hWprev]
        · have huw' : u ≤ w := by omega
          have hwc' : w ≤ srsRowLen j := by omega
          have hsplit := legSlice_append (j := j) (u := u) (m := w) (v := w + 1) (by omega) (by omega)
          have hsingle : legSlice j (w + 1) (w + 1) =
              List.replicate (srsLegTail j (w + 1) - srsLegTail j (w + 2)) (srsLegWidth j (w + 1)) := by
            unfold legSlice
            simp [show w + 1 + 1 - (w + 1) = 1 by omega]
          have hlastD : (legSlice j u w).getLastD 0 = srsLegWidth j w := by
            rw [getLastD_eq_getLast' 0 _ (legSlice_ne_nil hj1 hu huw' hwc')]
            exact legSlice_getLast hj1 hu huw' hwc'
          rw [hsplit, stepUps_append, ih huw' hwc', hlastD, hsingle,
            stepUps_replicate_pos _ _ (srsLegTail_sub_pos hj1 (by omega) hwc)]
          have hIcc : Finset.Icc u (w + 1) = insert (w + 1) (Finset.Icc u w) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
          simp only [Nat.add_sub_cancel]; ring
  rw [hsum v huv hvc]
  have hcard : ∑ t ∈ Finset.Icc u v, max (0 : ℤ) (srsLegWidth j t - srsLegWidth j (t - 1)) =
      ∑ t ∈ Finset.Icc u v, (if t ∣ q then (1 : ℤ) else 0) := by
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_Icc] at ht
    exact hstep_max t (by omega) (by omega)
  rw [hcard, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  have hfeq : (Finset.Icc u v).filter (· ∣ q) = q.divisors.filter (fun d => u ≤ d ∧ d ≤ v) := by
    ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h1, h2⟩, hdq⟩; exact ⟨⟨hdq, by omega⟩, h1, h2⟩
    · rintro ⟨⟨hdq, _⟩, h1, h2⟩; exact ⟨⟨h1, h2⟩, hdq⟩
  rw [hfeq]

theorem main_proof :
    ∀ n : ℕ, 1 ≤ n → srsSubpartCounts n = oddCountsTwoDense n := by
  intro j hj
  rcases exists_two_pow_mul_odd j hj with ⟨m, q, hq, hjeq⟩
  have hq1 : 1 ≤ q := by rcases hq with ⟨t, rfl⟩; omega
  have hq0 : q ≠ 0 := by omega
  set B := 2 ^ (m + 1)
  have hB2 : 2 ≤ B := by
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    dsimp only [B]; rw [pow_succ']; omega
  have hspec := srsRowLen_spec hj
  set c := srsRowLen j
  have hc1 : 1 ≤ c := hspec.1
  have hc_le_2j : c ≤ 2 * j := by
    by_contra hgt
    have hge : 2 * j + 1 ≤ c := by omega
    nlinarith only [hge, hspec.2.1, hj]
  set Bs := splitDense B (sortedDivisors q)
  rcases splitDense_spec B (sortedDivisors q) with ⟨hBs_ne, hBs_flat, hBs_bd, hBs_bg⟩
  have hBs_pw : ∀ O ∈ Bs, O.Pairwise (· < ·) := by
    have hp := sortedDivisors_pairwise_lt q; rw [← hBs_flat] at hp
    intro O hO; exact hp.sublist (List.sublist_flatten_of_mem hO)
  have hBs_nodup : ∀ O ∈ Bs, O.Nodup := fun O hO => (hBs_pw O hO).imp (fun h => ne_of_lt h)
  have hBs_odd : ∀ O ∈ Bs, ∀ d ∈ O, Odd d ∧ d ∣ q := by
    intro O hO d hd
    have hmem : d ∈ sortedDivisors q := by rw [← hBs_flat, List.mem_flatten]; exact ⟨O, hO, hd⟩
    have hdq : d ∣ q := (Nat.mem_divisors.mp ((mem_sortedDivisors hq1).mp hmem)).1
    have hd_odd : Odd d := by
      rcases hdq with ⟨u, hu⟩; rcases hq with ⟨w, hw⟩
      by_contra h; rw [Nat.not_odd_iff_even] at h; rcases h with ⟨v, hv⟩
      have : 2 * (v * u) = 2 * w + 1 := by nlinarith only [hu, hv, hw]
      omega
    exact ⟨hd_odd, hdq⟩
  -- RHS: oddCountsTwoDense j = Bs.map (fun O => (O.length : ℤ))
  have hrhs_eq : oddCountsTwoDense j = Bs.map (fun O => (O.length : ℤ)) := by
    unfold oddCountsTwoDense
    rw [twoDenseSublists_eq_lift hq hjeq, List.map_map]
    apply List.map_congr_left
    intro O hO
    simp only [Function.comp_apply]
    rw [liftBlock_odd_count hq hjeq O (hBs_odd O hO) (hBs_pw O hO)]
  rw [hrhs_eq]
  have hconj : (Bs.map (fun O => (O.map (fun d => q / d)).reverse)).reverse = Bs :=
    oddBlocks_conj_reverse (B := B) hq1
  -- Helper: min and max of any O ∈ Bs
  have hO_bounds : ∀ O (hO : O ∈ Bs) (hOne : O ≠ []),
      ∀ d ∈ O, O.head hOne ≤ d ∧ d ≤ O.getLast hOne := fun O hO hOne d hd =>
    ⟨pairwise_lt_head_le (hBs_pw O hO) hOne d hd, pairwise_lt_le_getLast (hBs_pw O hO) hOne d hd⟩
  have hchain : ∀ (X : List ℕ) (R : List (List ℕ)) (hm : ∀ O ∈ X :: R, O ∈ Bs),
      HasBlockGaps B (X :: R) →
      ∀ Y (hY : Y ∈ R),
        B * X.getLast (hBs_ne X (hm X (by simp))) < Y.head (hBs_ne Y (hm Y (List.mem_cons_of_mem _ hY))) := by
    intro X R
    induction R generalizing X with
    | nil => intro _ _ _ h; simp at h
    | cons X2 R' ihR =>
        intro hm hbg' Y hY
        have h1 := hbg'.1 (hBs_ne X (hm X (by simp))) (hBs_ne X2 (hm X2 (by simp)))
        rcases List.mem_cons.mp hY with rfl | hYR
        · exact h1
        · have h2 := ihR X2 (fun O hO => hm O (List.mem_cons_of_mem _ hO)) hbg'.2 Y hYR
          have hX2ne := hBs_ne X2 (hm X2 (by simp))
          have hX2_le := (hO_bounds X2 (hm X2 (by simp)) hX2ne (X2.head hX2ne) (List.head_mem hX2ne)).2
          nlinarith only [h1, h2, hX2_le, hB2]
  have hBs_gap_order : ∀ (L1 L2 : List (List ℕ)) (O1 O2 : List ℕ)
      (hEq : Bs = L1 ++ [O1] ++ L2) (hO2 : O2 ∈ L2),
      B * O1.getLast (hBs_ne O1 (by change O1 ∈ Bs; rw [hEq]; simp)) <
      O2.head (hBs_ne O2 (by change O2 ∈ Bs; rw [hEq]; simp [hO2])) := by
    have hgen : ∀ (L : List (List ℕ)) (hmem : ∀ O ∈ L, O ∈ Bs), HasBlockGaps B L →
        ∀ L1 O1 L2 (hEq : L = L1 ++ [O1] ++ L2) O2 (hO2 : O2 ∈ L2),
          B * O1.getLast (hBs_ne O1 (hmem O1 (by rw [hEq]; simp))) <
          O2.head (hBs_ne O2 (hmem O2 (by rw [hEq]; simp [hO2]))) := by
      intro L
      induction L with
      | nil => intro _ _ L1 O1 L2 hEq; cases L1 <;> simp at hEq
      | cons A As ih =>
          intro hmem hbg L1 O1 L2 hEq O2 hO2
          cases L1 with
          | nil =>
              simp only [List.nil_append, List.singleton_append, List.cons.injEq] at hEq
              rcases hEq with ⟨rfl, rfl⟩
              exact hchain A As hmem hbg O2 hO2
          | cons A' L1' =>
              simp only [List.cons_append, List.cons.injEq] at hEq
              rcases hEq with ⟨rfl, hAs⟩
              have hbg' : HasBlockGaps B As := by cases As <;> [trivial; exact hbg.2]
              exact ih (fun O hO => hmem O (List.mem_cons_of_mem _ hO)) hbg' L1' O1 L2 hAs O2 hO2
    intro L1 L2 O1 O2 hEq hO2
    exact hgen Bs (fun _ h => h) hBs_bg L1 O1 L2 hEq O2 hO2
  -- Helper: key properties of W_t on any block O ∈ Bs
  -- (a) For any O ∈ Bs with a = O.head, b = O.getLast, and any t with a <= t <= min(c, B*b - 1): W_t > 0!
  have hW_pos_in_block : ∀ O (hO : O ∈ Bs) (hOne : O ≠ []),
      ∀ t, O.head hOne ≤ t → t < B * O.getLast hOne → t ≤ c → 0 < srsLegWidth j t := by
    intro O hO hOne t hlo hhi htc
    have hnn := srsLegWidth_nonneg hj (le_trans htc hc_le_2j)
    suffices hne0 : srsLegWidth j t ≠ 0 by omega
    intro h0
    have hall := (srsLegWidth_eq_zero_iff hq hjeq (le_trans htc hc_le_2j)).mp h0
    -- Take maximal d ∈ O with d <= t; show t < B * d!
    have hex_le : ∃ d ∈ O, d ≤ t := ⟨O.head hOne, List.head_mem hOne, hlo⟩
    have hfind : ∀ (L : List ℕ), L.Pairwise (· < ·) → IsBlockDense B L →
        ∀ (hL : L ≠ []), L.head hL ≤ t → t < B * L.getLast hL →
        ∃ d ∈ L, d ≤ t ∧ t < B * d := by
      intro L
      induction L with
      | nil => intro _ _ hL; exact absurd rfl hL
      | cons a rest ih =>
          intro hpw hbd _ hhead hlast
          cases rest with
          | nil => exact ⟨a, by simp, by simpa using hhead, by simpa using hlast⟩
          | cons b rest' =>
              by_cases hbt : b ≤ t
              · rcases ih (List.pairwise_cons.mp hpw).2 hbd.2 (by simp) (by simpa using hbt)
                  (by simpa [List.getLast_cons (by simp : b :: rest' ≠ [])] using hlast) with ⟨d, hd, h1, h2⟩
                exact ⟨d, List.mem_cons_of_mem a hd, h1, h2⟩
              · refine ⟨a, by simp, by simpa using hhead, ?_⟩
                have hab : b ≤ B * a := hbd.1
                omega
    rcases hfind O (hBs_pw O hO) (hBs_bd O hO) hOne hlo hhi with ⟨d, hdO, hdt, htBd⟩
    have hd_mem : d ∈ q.divisors := Nat.mem_divisors.mpr ⟨(hBs_odd O hO d hdO).2, hq0⟩
    have := hall d hd_mem hdt
    change B * d ≤ t at this
    omega
  -- (b) Between two consecutive blocks O1, O2 (or before O1 if O1 is first, or after O1 if O1 is last):
  -- For any t <= c with ∀ d ∈ q.divisors, d <= t -> B * d <= t, W_t = 0!
  have hW_zero_gap : ∀ t, t ≤ c → (∀ O ∈ Bs, ∀ hOne : O ≠ [],
      O.head hOne ≤ t → B * O.getLast hOne ≤ t) → srsLegWidth j t = 0 := by
    intro t htc hgap
    rw [srsLegWidth_eq_zero_iff hq hjeq (le_trans htc hc_le_2j)]
    intro d hd hdt
    have hd_mem : d ∈ Bs.flatten := by rw [hBs_flat, mem_sortedDivisors hq1]; exact hd
    rcases List.mem_flatten.mp hd_mem with ⟨O, hO, hdO⟩
    have hOne := hBs_ne O hO
    have hb := hO_bounds O hO hOne d hdO
    have hle := hgap O hO hOne (le_trans hb.1 hdt)
    change B * d ≤ t
    have : B * d ≤ B * O.getLast hOne := Nat.mul_le_mul_left B hb.2
    omega
  -- Helper: classify every block O ∈ Bs into Left (B * max O <= c), Mid (min O <= c < B * max O), Right (c < min O)
  have hBlock_trich : ∀ O (hO : O ∈ Bs),
      let a := O.head (hBs_ne O hO)
      let b := O.getLast (hBs_ne O hO)
      B * b ≤ c ∨ (a ≤ c ∧ c < B * b) ∨ c < a := by
    intro O hO
    by_cases h1 : B * O.getLast (hBs_ne O hO) ≤ c
    · exact Or.inl h1
    · by_cases h2 : O.head (hBs_ne O hO) ≤ c
      · exact Or.inr (Or.inl ⟨h2, by omega⟩)
      · exact Or.inr (Or.inr (by omega))
  -- Helper: d ∈ q.divisors satisfies B * d <= c <-> c < q / d!
  have hBd_le_c_iff : ∀ d ∈ q.divisors, B * d ≤ c ↔ c < q / d := by
    intro d hd
    have hdq : d ∣ q := (Nat.mem_divisors.mp hd).1
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdq (by omega)
    have hdmul : d * (q / d) = q := Nat.mul_div_cancel' hdq
    have h2j : 2 * j = (B * d) * (q / d) := by
      calc 2 * j = 2 * (2 ^ m * q) := by rw [hjeq]
        _ = 2 * (2 ^ m * (d * (q / d))) := by rw [hdmul]
        _ = (B * d) * (q / d) := by dsimp only [B]; rw [pow_succ']; ring
    have he_odd : (q / d) % 2 = 1 := by
      rcases hq with ⟨w, hw⟩; by_contra h; have h2 : (q / d) % 2 = 0 := by omega
      have : (d * (q / d)) % 2 = 0 := by rw [Nat.mul_mod, h2, mul_zero, Nat.zero_mod]
      omega
    constructor
    · intro hle
      have hmul : (B * d) * (B * d + 1) ≤ 2 * j :=
        le_trans (Nat.mul_le_mul hle (Nat.add_le_add_right hle 1)) hspec.2.1
      have hlt : B * d < q / d := by
        have : (B * d) * (B * d + 1) ≤ (B * d) * (q / d) := by linarith only [hmul, h2j]
        have := Nat.le_of_mul_le_mul_left this (by nlinarith only [hB2, hd1])
        omega
      have hsq : 2 * j < (q / d) * (q / d) := by rw [h2j]; exact Nat.mul_lt_mul_of_pos_right hlt (by omega)
      by_contra hle'
      have hle_c : q / d ≤ c := by omega
      have hmul_c : (q / d) * (q / d + 1) ≤ 2 * j :=
        le_trans (Nat.mul_le_mul hle_c (Nat.add_le_add_right hle_c 1)) hspec.2.1
      have hsq_le : (q / d) * (q / d) ≤ (q / d) * (q / d + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    · intro hgt
      have hge : c + 1 ≤ q / d := by omega
      have hmul_gt : 2 * j < (q / d) * (q / d + 1) :=
        lt_of_lt_of_le hspec.2.2 (Nat.mul_le_mul hge (by omega))
      have he_pos : 1 ≤ q / d := by omega
      have hBd_lt : B * d < q / d := by
        have hBd_le : B * d ≤ q / d := by nlinarith only [hmul_gt, h2j, he_pos]
        have hBd_even : (B * d) % 2 = 0 := by
          have : B % 2 = 0 := by dsimp only [B]; rw [pow_succ']; omega
          rw [Nat.mul_mod, this, zero_mul, Nat.zero_mod]
        omega
      have hmul_le : (B * d) * (B * d + 1) ≤ 2 * j := by
        rw [h2j]; exact Nat.mul_le_mul_left (B * d) (by omega)
      by_contra hgt'
      have hge' : c + 1 ≤ B * d := by omega
      have : (c + 1) * (c + 2) ≤ (B * d) * (B * d + 1) := Nat.mul_le_mul hge' (by omega)
      omega
  -- Left block step-ups = O.length
  set leftSubparts : List ℕ → ℤ := fun O =>
    if hOne : O ≠ [] then stepUps 0 (legSlice j (O.head hOne) (B * O.getLast hOne - 1)) else 0
  have hLeftSubparts_eq : ∀ O (hO : O ∈ Bs) (hOne : O ≠ []), B * O.getLast hOne ≤ c →
      stepUps 0 (legSlice j (O.head hOne) (B * O.getLast hOne - 1)) = (O.length : ℤ) := by
    intro O hO hOne hBc
    set a := O.head hOne
    set b := O.getLast hOne
    have ha1 : 1 ≤ a := Nat.pos_of_dvd_of_pos (hBs_odd O hO a (List.head_mem hOne)).2 (by omega)
    have hab : a ≤ b := (hO_bounds O hO hOne a (List.head_mem hOne)).2
    have ha_lt_Bb : a < B * b := by nlinarith only [hab, hB2, ha1]
    rcases List.append_of_mem hO with ⟨L1, L2, hBs_eq⟩
    have hWa_prev : srsLegWidth j (a - 1) = 0 := by
      by_cases ha_eq1 : a = 1
      · rw [ha_eq1]; simp [srsLegWidth]
      · apply hW_zero_gap (a - 1) (by omega)
        intro O' hO' hO'ne hhead_le
        have hO'_in : O' ∈ L1 := by
          rw [hBs_eq] at hO'
          rcases List.mem_append.mp hO' with h1 | h2
          · exact h1
          · rcases List.mem_cons.mp h2 with rfl | h2'
            · omega
            · have hgt : B * b < O'.head hO'ne := hBs_gap_order L1 L2 O O' (by simpa [List.append_assoc] using hBs_eq) h2'
              have hle_a : O'.head hO'ne ≤ a := by omega
              nlinarith only [hgt, hle_a, hab, hB2]
        rcases List.append_of_mem hO'_in with ⟨L1a, L1b, hL1eq⟩
        have hgt := hBs_gap_order L1a (L1b ++ O :: L2) O' O (by rw [hBs_eq, hL1eq]; simp [List.append_assoc]) (by simp)
        omega
    rw [stepUps_legSlice hq hjeq ha1 (by omega) (by omega) hWa_prev]
    have hset : q.divisors.filter (fun d => a ≤ d ∧ d ≤ B * b - 1) = O.toFinset := by
      ext d; simp only [Finset.mem_filter, List.mem_toFinset]
      constructor
      · rintro ⟨hdq, hda, hdBb⟩
        have hd_mem : d ∈ Bs.flatten := by rw [hBs_flat, mem_sortedDivisors hq1]; exact hdq
        rcases List.mem_flatten.mp hd_mem with ⟨O', hO', hdO'⟩
        have hO'ne := hBs_ne O' hO'
        have hb' := hO_bounds O' hO' hO'ne d hdO'
        rw [hBs_eq] at hO'
        rcases List.mem_append.mp hO' with h1 | h2
        · rcases List.append_of_mem h1 with ⟨L1a, L1b, hL1eq⟩
          have hgt := hBs_gap_order L1a (L1b ++ O :: L2) O' O (by rw [hBs_eq, hL1eq]; simp [List.append_assoc]) (by simp)
          nlinarith only [hgt, hb'.2, hda, hB2]
        · rcases List.mem_cons.mp h2 with rfl | h2'
          · exact hdO'
          · have hgt : B * b < O'.head hO'ne := hBs_gap_order L1 L2 O O' (by simpa [List.append_assoc] using hBs_eq) h2'
            omega
      · intro hdO
        have hbO := hO_bounds O hO hOne d hdO
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos (hBs_odd O hO d hdO).2 (by omega)
        have hlt : d < B * b := by nlinarith only [hbO.2, hB2, hd1]
        exact ⟨Nat.mem_divisors.mpr ⟨(hBs_odd O hO d hdO).2, hq0⟩, hbO.1, by omega⟩
    rw [hset, List.toFinset_card_of_nodup (hBs_nodup O hO)]
  -- Middle block specification: self-conjugate AND 2 * stepUps 0 (legSlice j a c) - W_c = O.length
  have hMidBlock_spec : ∀ O (hO : O ∈ Bs) (hOne : O ≠ []),
      O.head hOne ≤ c → c < B * O.getLast hOne →
      (O.map (fun d => q / d)).reverse = O ∧
      2 * stepUps 0 (legSlice j (O.head hOne) c) - srsLegWidth j c = (O.length : ℤ) := by
    intro O hO hOne ha_le hc_lt
    set a := O.head hOne
    set b := O.getLast hOne
    have ha1 : 1 ≤ a := Nat.pos_of_dvd_of_pos (hBs_odd O hO a (List.head_mem hOne)).2 (by omega)
    have hab : a ≤ b := (hO_bounds O hO hOne a (List.head_mem hOne)).2
    rcases List.append_of_mem hO with ⟨L1, L2, hBs_eq⟩
    -- 1. Self-conjugacy of O (identical to oeis-a237270)
    have hO_self_conj : (O.map (fun d => q / d)).reverse = O := by
      have hex_mid : ∃ d ∈ O, d ≤ c ∧ c < B * d := by
        have hbd := hBs_bd O hO
        have ha_le' : O.head hOne ≤ c := ha_le
        have hc_lt' : c < B * O.getLast hOne := hc_lt
        clear hO hBs_eq L1 L2 ha1 hab ha_le hc_lt a b
        induction O with
        | nil => exact absurd rfl hOne
        | cons d1 rest ih =>
            cases rest with
            | nil =>
                simp only [List.head_cons, List.getLast_singleton] at ha_le' hc_lt'
                exact ⟨d1, by simp, ha_le', hc_lt'⟩
            | cons d2 ds =>
                simp only [List.head_cons] at ha_le'
                by_cases hlt : c < B * d1
                · exact ⟨d1, by simp, ha_le', hlt⟩
                · have h12 : d2 ≤ B * d1 := hbd.1
                  have hd2_le : d2 ≤ c := by omega
                  have hlt' : c < B * (d2 :: ds).getLast (by simp) := by
                    simpa [List.getLast_cons (show d2 :: ds ≠ [] by simp)] using hc_lt'
                  rcases ih (by simp) hbd.2 hd2_le hlt' with ⟨d, hd, h1, h2⟩
                  exact ⟨d, List.mem_cons_of_mem d1 hd, h1, h2⟩
      rcases hex_mid with ⟨d0, hd0O, hd0_le, hc_lt_Bd0⟩
      have hd0q : d0 ∈ q.divisors := Nat.mem_divisors.mpr ⟨(hBs_odd O hO d0 hd0O).2, hq0⟩
      have he0q : q / d0 ∈ q.divisors := Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (hBs_odd O hO d0 hd0O).2, hq0⟩
      have he0_le_c : q / d0 ≤ c := by
        by_contra hgt; push_neg at hgt
        have := (hBd_le_c_iff d0 hd0q).mpr hgt; omega
      have hc_lt_Be0 : c < B * (q / d0) := by
        by_contra hle; push_neg at hle
        have h1 := (hBd_le_c_iff (q / d0) he0q).mp hle
        rw [Nat.div_div_self (hBs_odd O hO d0 hd0O).2 hq0] at h1; omega
      set O' := (O.map (fun d => q / d)).reverse
      have hO'_in_Bs : O' ∈ Bs := by
        rw [← hconj, List.mem_reverse, List.mem_map]; exact ⟨O, hO, rfl⟩
      have hO'_ne : O' ≠ [] := hBs_ne O' hO'_in_Bs
      have he0_in_O' : q / d0 ∈ O' := by
        dsimp only [O']; rw [List.mem_reverse, List.mem_map]; exact ⟨d0, hd0O, rfl⟩
      rw [hBs_eq] at hO'_in_Bs
      rcases List.mem_append.mp hO'_in_Bs with h1 | h2
      · exfalso
        rcases List.append_of_mem h1 with ⟨L1a, L1b, hL1eq⟩
        have hgt := hBs_gap_order L1a (L1b ++ O :: L2) O' O (by rw [hBs_eq, hL1eq]; simp [List.append_assoc]) (by simp)
        have he0_le_last := (hO_bounds O' (by rw [hBs_eq]; exact List.mem_append_left _ h1) hO'_ne _ he0_in_O').2
        have : B * (q / d0) ≤ B * O'.getLast hO'_ne := Nat.mul_le_mul_left B he0_le_last
        omega
      · rcases List.mem_cons.mp h2 with hEq | h2'
        · exact hEq
        · exfalso
          have hgt : B * b < O'.head hO'_ne := hBs_gap_order L1 L2 O O' (by simpa [List.append_assoc] using hBs_eq) h2'
          have hd0_le_last := (hO_bounds O hO hOne _ hd0O).2
          have he0_ge_head := (hO_bounds O' (by rw [hBs_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ h2')) hO'_ne _ he0_in_O').1
          have : B * d0 ≤ B * b := Nat.mul_le_mul_left B hd0_le_last
          omega
    -- 2. Show W_{a - 1} = 0
    have hWa_prev : srsLegWidth j (a - 1) = 0 := by
      by_cases ha_eq1 : a = 1
      · rw [ha_eq1]; simp [srsLegWidth]
      · apply hW_zero_gap (a - 1) (by omega)
        intro O2 hO2 hO2ne hhead_le
        have hO2_in : O2 ∈ L1 := by
          rw [hBs_eq] at hO2
          rcases List.mem_append.mp hO2 with h1 | h2
          · exact h1
          · rcases List.mem_cons.mp h2 with rfl | h2'
            · omega
            · have hgt : B * b < O2.head hO2ne := hBs_gap_order L1 L2 O O2 (by simpa [List.append_assoc] using hBs_eq) h2'
              have hle_a : O2.head hO2ne ≤ a := by omega
              nlinarith only [hgt, hle_a, hab, hB2]
        rcases List.append_of_mem hO2_in with ⟨L1a, L1b, hL1eq⟩
        have hgt := hBs_gap_order L1a (L1b ++ O :: L2) O2 O (by rw [hBs_eq, hL1eq]; simp [List.append_assoc]) (by simp)
        omega
    -- 3. stepUps 0 (legSlice j a c) = (O.toFinset.filter (· ≤ c)).card
    have hstep_eq : stepUps 0 (legSlice j a c) = ((O.toFinset.filter (· ≤ c)).card : ℤ) := by
      rw [stepUps_legSlice hq hjeq ha1 ha_le le_rfl hWa_prev]
      congr 1; congr 1
      ext d; simp only [Finset.mem_filter, List.mem_toFinset]
      constructor
      · rintro ⟨hdq, hda, hdc⟩
        have hd_mem : d ∈ Bs.flatten := by rw [hBs_flat, mem_sortedDivisors hq1]; exact hdq
        rcases List.mem_flatten.mp hd_mem with ⟨O2, hO2, hdO2⟩
        have hO2ne := hBs_ne O2 hO2
        have hb2 := hO_bounds O2 hO2 hO2ne d hdO2
        rw [hBs_eq] at hO2
        rcases List.mem_append.mp hO2 with h1 | h2
        · rcases List.append_of_mem h1 with ⟨L1a, L1b, hL1eq⟩
          have hgt := hBs_gap_order L1a (L1b ++ O :: L2) O2 O (by rw [hBs_eq, hL1eq]; simp [List.append_assoc]) (by simp)
          nlinarith only [hgt, hb2.2, hda, hB2]
        · rcases List.mem_cons.mp h2 with rfl | h2'
          · exact ⟨hdO2, hdc⟩
          · have hgt : B * b < O2.head hO2ne := hBs_gap_order L1 L2 O O2 (by simpa [List.append_assoc] using hBs_eq) h2'
            omega
      · rintro ⟨hdO, hdc⟩
        exact ⟨Nat.mem_divisors.mpr ⟨(hBs_odd O hO d hdO).2, hq0⟩, (hO_bounds O hO hOne d hdO).1, hdc⟩
    -- 4. W_c = (O.toFinset.filter (fun d => d ≤ c ∧ c < B * d)).card
    have hWc_eq : srsLegWidth j c = ((O.toFinset.filter (fun d => d ≤ c ∧ c < B * d)).card : ℤ) := by
      rw [srsLegWidth_eq_card_sub hq hjeq hc_le_2j]
      have hsub : q.divisors.filter (fun e => B * e ≤ c) ⊆ q.divisors.filter (· ≤ c) := by
        intro e he; simp only [Finset.mem_filter] at he ⊢; exact ⟨he.1, by nlinarith only [hB2, he.2]⟩
      have hsdiff : (q.divisors.filter (· ≤ c)) \ (q.divisors.filter (fun e => B * e ≤ c)) =
          O.toFinset.filter (fun d => d ≤ c ∧ c < B * d) := by
        ext d
        simp only [Finset.mem_sdiff, Finset.mem_filter, List.mem_toFinset, not_and, not_le]
        constructor
        · rintro ⟨⟨hdq, hdc⟩, hgt⟩
          have hcBd : c < B * d := hgt hdq
          have hd_mem : d ∈ Bs.flatten := by rw [hBs_flat, mem_sortedDivisors hq1]; exact hdq
          rcases List.mem_flatten.mp hd_mem with ⟨O2, hO2, hdO2⟩
          have hO2ne := hBs_ne O2 hO2
          have hb2 := hO_bounds O2 hO2 hO2ne d hdO2
          rw [hBs_eq] at hO2
          rcases List.mem_append.mp hO2 with h1 | h2
          · rcases List.append_of_mem h1 with ⟨L1a, L1b, hL1eq⟩
            have hgt' := hBs_gap_order L1a (L1b ++ O :: L2) O2 O (by rw [hBs_eq, hL1eq]; simp [List.append_assoc]) (by simp)
            have : B * d ≤ B * O2.getLast hO2ne := Nat.mul_le_mul_left B hb2.2
            omega
          · rcases List.mem_cons.mp h2 with rfl | h2'
            · exact ⟨hdO2, hdc, hcBd⟩
            · have hgt' : B * b < O2.head hO2ne := hBs_gap_order L1 L2 O O2 (by simpa [List.append_assoc] using hBs_eq) h2'
              omega
        · rintro ⟨hdO, hdc, hcBd⟩
          exact ⟨⟨Nat.mem_divisors.mpr ⟨(hBs_odd O hO d hdO).2, hq0⟩, hdc⟩, fun _ => hcBd⟩
      have hcard := Finset.card_sdiff_of_subset hsub
      rw [hsdiff] at hcard
      have hle := Finset.card_le_card hsub
      change ((q.divisors.filter (· ≤ c)).card : ℤ) - ((q.divisors.filter (fun e => B * e ≤ c)).card : ℤ) = _
      omega
    -- 5. Partition O.toFinset into S_small, S_mid, S_large with |S_small| = |S_large|
    set S_small := O.toFinset.filter (fun d => B * d ≤ c)
    set S_mid := O.toFinset.filter (fun d => d ≤ c ∧ c < B * d)
    set S_large := O.toFinset.filter (fun d => c < d)
    have hle_c_eq : O.toFinset.filter (· ≤ c) = S_small ∪ S_mid := by
      ext d; simp only [S_small, S_mid, Finset.mem_union, Finset.mem_filter, List.mem_toFinset]
      constructor
      · rintro ⟨hdO, hdc⟩
        by_cases hBd : B * d ≤ c
        · exact Or.inl ⟨hdO, hBd⟩
        · exact Or.inr ⟨hdO, hdc, by omega⟩
      · rintro (⟨hdO, hBd⟩ | ⟨hdO, hdc, _⟩)
        · exact ⟨hdO, by nlinarith only [hBd, hB2]⟩
        · exact ⟨hdO, hdc⟩
    have hdisj_sm : Disjoint S_small S_mid := by
      rw [Finset.disjoint_left]; intro d h1 h2
      simp only [S_small, S_mid, Finset.mem_filter] at h1 h2; omega
    have hdisj_sl : Disjoint (S_small ∪ S_mid) S_large := by
      rw [Finset.disjoint_left]; intro d h1 h2
      rw [← hle_c_eq] at h1
      simp only [S_large, Finset.mem_filter] at h1 h2; omega
    have hunion_all : (S_small ∪ S_mid) ∪ S_large = O.toFinset := by
      rw [← hle_c_eq]
      ext d; simp only [S_large, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hdc : d ≤ c; exact Or.inl ⟨h, hdc⟩; exact Or.inr ⟨h, by omega⟩
    have hcard_small_large : S_small.card = S_large.card := by
      apply Finset.card_bij (fun d _ => q / d)
      · intro d hd
        simp only [S_small, S_large, Finset.mem_filter, List.mem_toFinset] at hd ⊢
        have hdq := Nat.mem_divisors.mpr ⟨(hBs_odd O hO d hd.1).2, hq0⟩
        refine ⟨?_, (hBd_le_c_iff d hdq).mp hd.2⟩
        rw [← hO_self_conj, List.mem_reverse, List.mem_map]; exact ⟨d, hd.1, rfl⟩
      · intro d1 hd1 d2 hd2 heq
        simp only [S_small, Finset.mem_filter, List.mem_toFinset] at hd1 hd2
        have h1 := Nat.div_div_self (hBs_odd O hO d1 hd1.1).2 hq0
        have h2 := Nat.div_div_self (hBs_odd O hO d2 hd2.1).2 hq0
        rw [← h1, heq, h2]
      · intro e he
        simp only [S_small, S_large, Finset.mem_filter, List.mem_toFinset] at he ⊢
        have heq := (hBs_odd O hO e he.1).2
        have hdO : q / e ∈ O := by
          rw [← hO_self_conj, List.mem_reverse, List.mem_map]; exact ⟨e, he.1, rfl⟩
        have hdq : q / e ∈ q.divisors := Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd heq, hq0⟩
        refine ⟨q / e, ⟨hdO, ?_⟩, Nat.div_div_self heq hq0⟩
        rw [hBd_le_c_iff (q / e) hdq, Nat.div_div_self heq hq0]
        exact he.2
    have hcard_le : (O.toFinset.filter (· ≤ c)).card = S_small.card + S_mid.card := by
      rw [hle_c_eq, Finset.card_union_of_disjoint hdisj_sm]
    have hcard_O : O.length = S_small.card + S_mid.card + S_large.card := by
      rw [← List.toFinset_card_of_nodup (hBs_nodup O hO), ← hunion_all,
        Finset.card_union_of_disjoint hdisj_sl, Finset.card_union_of_disjoint hdisj_sm]
    refine ⟨hO_self_conj, ?_⟩
    rw [hstep_eq, hWc_eq, hcard_le, hcard_O]
    have : (S_small.card : ℤ) = (S_large.card : ℤ) := by exact_mod_cast hcard_small_large
    push_cast
    linarith only [this]
  -- Runs on a slice [u, v] containing left blocks L
  have hposRuns_left : ∀ (L : List (List ℕ)) (u v : ℕ)
      (hmem : ∀ O ∈ L, O ∈ Bs)
      (hbgL : HasBlockGaps B L)
      (hu1 : 1 ≤ u) (huv : u ≤ v + 1) (hvc : v ≤ c)
      (hL_in : ∀ O (hO : O ∈ L), u ≤ O.head (hBs_ne O (hmem O hO)) ∧ B * O.getLast (hBs_ne O (hmem O hO)) ≤ v)
      (hno_other : ∀ O (hO : O ∈ Bs), O ∉ L →
        B * O.getLast (hBs_ne O hO) < u ∨ v < O.head (hBs_ne O hO)),
      posRunStepUpsAux 0 0 (legSlice j u v) = L.map leftSubparts := by
    intro L
    induction L with
    | nil =>
        intro u v _ _ hu1 huv hvc _ hno_other
        simp only [List.map_nil]
        by_cases hlt : v < u
        · have hempty : legSlice j u v = [] := by unfold legSlice; simp [show v + 1 - u = 0 by omega]
          rw [hempty]; rfl
        · apply posRunStepUpsAux_all_zero
          intro x hx
          rcases (mem_legSlice_iff hj hu1 hvc x).mp hx with ⟨t, htu, htv, rfl⟩
          apply hW_zero_gap t (by omega)
          intro O hO hOne hhead_le
          rcases hno_other O hO (by simp) with h1 | h2
          · omega
          · omega
    | cons O L' ih =>
        intro u v hmem hbgL hu1 huv hvc hL_in hno_other
        have hO : O ∈ Bs := hmem O (by simp)
        have hOne : O ≠ [] := hBs_ne O hO
        set a := O.head hOne
        set b := O.getLast hOne
        have ha1 : 1 ≤ a := Nat.pos_of_dvd_of_pos (hBs_odd O hO a (List.head_mem hOne)).2 (by omega)
        have hab : a ≤ b := (hO_bounds O hO hOne a (List.head_mem hOne)).2
        have hO_bounds_uv := hL_in O (by simp)
        have hua : u ≤ a := hO_bounds_uv.1
        have hBbv : B * b ≤ v := hO_bounds_uv.2
        have ha_lt_Bb : a < B * b := by nlinarith only [hab, hB2, ha1]
        have hsplit1 : legSlice j u v = legSlice j u (a - 1) ++ legSlice j a v := by
          have := legSlice_append (j := j) (u := u) (m := a - 1) (v := v) (by omega) (by omega)
          rwa [show a - 1 + 1 = a by omega] at this
        have hsplit2 : legSlice j a v = legSlice j a (B * b - 1) ++ legSlice j (B * b) v := by
          have := legSlice_append (j := j) (u := a) (m := B * b - 1) (v := v) (by omega) (by omega)
          rwa [show B * b - 1 + 1 = B * b by omega] at this
        have hsplit3 : legSlice j (B * b) v = legSlice j (B * b) (B * b) ++ legSlice j (B * b + 1) v :=
          legSlice_append (j := j) (u := B * b) (m := B * b) (v := v) (by omega) (by omega)
        have hzeros_pre : ∀ x ∈ legSlice j u (a - 1), x = 0 := by
          intro x hx
          by_cases hua_lt : u ≤ a - 1
          · rcases (mem_legSlice_iff hj hu1 (by omega) x).mp hx with ⟨t, htu, hta, rfl⟩
            apply hW_zero_gap t (by omega)
            intro O' hO' hO'ne hhead'
            by_cases hO'L : O' ∈ O :: L'
            · rcases List.mem_cons.mp hO'L with rfl | hO'L'
              · omega
              · have hgt : B * b < O'.head hO'ne := hchain O L' hmem hbgL O' hO'L'
                have ht_lt_a : t < a := by omega
                nlinarith only [hgt, hhead', ht_lt_a, hab, hB2]
            · rcases hno_other O' hO' hO'L with h1 | h2
              · omega
              · omega
          · have hempty : legSlice j u (a - 1) = [] := by
              unfold legSlice; simp [show a - 1 + 1 - u = 0 by omega]
            rw [hempty] at hx; simp at hx
        have hpos_O : ∀ x ∈ legSlice j a (B * b - 1), 0 < x := by
          intro x hx
          rcases (mem_legSlice_iff hj ha1 (by omega) x).mp hx with ⟨t, hta, htb, rfl⟩
          have htb' : t < B * O.getLast hOne := by dsimp only [b] at htb; omega
          exact hW_pos_in_block O hO hOne t hta htb' (by omega)
        have hWBb : srsLegWidth j (B * b) = 0 := by
          apply hW_zero_gap (B * b) (by omega)
          intro O' hO' hO'ne hhead'
          by_cases hO'L : O' ∈ O :: L'
          · rcases List.mem_cons.mp hO'L with rfl | hO'L'
            · exact le_rfl
            · have hgt : B * b < O'.head hO'ne := hchain O L' hmem hbgL O' hO'L'
              omega
          · rcases hno_other O' hO' hO'L with h1 | h2
            · omega
            · omega
        have hBb_head_zero : ∃ l2', legSlice j (B * b) v = 0 :: l2' := by
          have hne := legSlice_ne_nil hj (by omega) hBbv hvc
          have hhd := legSlice_head hj (by omega) hBbv hvc
          rw [hWBb] at hhd
          rcases List.exists_cons_of_ne_nil hne with ⟨h0, t0, heq⟩
          have : h0 = 0 := by
            have h1 := congrArg List.head? heq
            rw [List.head?_eq_some_head hne, hhd] at h1
            exact Option.some.inj h1.symm
          exact ⟨t0, by rw [heq, this]⟩
        have hBb_slice_zero : ∀ x ∈ legSlice j (B * b) (B * b), x = 0 := by
          intro x hx
          rcases (mem_legSlice_iff hj (by omega) (by omega) x).mp hx with ⟨t, ht1, ht2, rfl⟩
          have : t = B * b := by omega
          rw [this]; exact hWBb
        have hpre_zero_step : ∀ (l1 l2 : List ℤ), (∀ x ∈ l1, x = 0) →
            posRunStepUpsAux 0 0 (l1 ++ l2) = posRunStepUpsAux 0 0 l2 := by
          intro l1 l2 hall
          induction l1 with
          | nil => rfl
          | cons y ys ihy =>
              have hy : y = 0 := hall y (by simp)
              simp only [List.cons_append, posRunStepUpsAux, hy, lt_irrefl, ↓reduceIte, List.nil_append]
              exact ihy (fun z hz => hall z (List.mem_cons_of_mem y hz))
        rw [hsplit1, hpre_zero_step _ _ hzeros_pre, hsplit2,
          posRunStepUpsAux_append_of_head_zero _ _ 0 0 (Or.inr hBb_head_zero),
          hsplit3, hpre_zero_step _ _ hBb_slice_zero]
        have hne_O := legSlice_ne_nil hj ha1 (by omega : a ≤ B * b - 1) (by omega)
        rw [posRunStepUpsAux_all_pos _ 0 0 hne_O le_rfl (Or.inr (hpos_O _ (List.head_mem hne_O))) hpos_O, zero_add]
        have hhead_eq : leftSubparts O = stepUps 0 (legSlice j a (B * b - 1)) := by
          dsimp only [leftSubparts]; rw [dif_pos hOne]
        rw [← hhead_eq, List.map_cons, List.singleton_append]
        congr 1
        have hbgL' : HasBlockGaps B L' := by
          cases L' with | nil => trivial | cons _ _ => exact hbgL.2
        apply ih (B * b + 1) v (fun O' hO' => hmem O' (List.mem_cons_of_mem O hO')) hbgL' (by omega) (by omega) hvc
        · intro O' hO'
          have hgt : B * b < O'.head (hBs_ne O' (hmem O' (List.mem_cons_of_mem O hO'))) :=
            hchain O L' hmem hbgL O' hO'
          exact ⟨by omega, (hL_in O' (List.mem_cons_of_mem O hO')).2⟩
        · intro O' hO' hnot
          by_cases hEqO : O' = O
          · subst hEqO; exact Or.inl (by change B * b < B * b + 1; omega)
          · have hnot' : O' ∉ O :: L' := by simp [hEqO, hnot]
            rcases hno_other O' hO' hnot' with h1 | h2
            · exact Or.inl (by omega)
            · exact Or.inr h2
  -- Partition Bs into leftBs ++ midBs ++ rightBs
  set leftBs := Bs.filter (fun O => decide (∀ h : O ≠ [], B * O.getLast h ≤ c))
  set midBs := Bs.filter (fun O => decide (∀ h : O ≠ [], O.head h ≤ c ∧ c < B * O.getLast h))
  set rightBs := Bs.filter (fun O => decide (∀ h : O ≠ [], c < O.head h))
  have hBs_partition : Bs = leftBs ++ midBs ++ rightBs := by
    have hmono : ∀ (L : List (List ℕ)) (p1 p2 p3 : List ℕ → Bool),
        (∀ x ∈ L, (p1 x = true ∧ p2 x = false ∧ p3 x = false) ∨
                  (p1 x = false ∧ p2 x = true ∧ p3 x = false) ∨
                  (p1 x = false ∧ p2 x = false ∧ p3 x = true)) →
        L.Pairwise (fun x y => (p2 x = true → p1 y = false) ∧ (p3 x = true → p1 y = false ∧ p2 y = false)) →
        L = L.filter p1 ++ L.filter p2 ++ L.filter p3 := by
      intro L p1 p2 p3
      induction L with
      | nil => intro _ _; rfl
      | cons x xs ih =>
          intro hpart hpw
          have hpw' := List.pairwise_cons.mp hpw
          have ih_eq := ih (fun y hy => hpart y (List.mem_cons_of_mem x hy)) hpw'.2
          rcases hpart x (by simp) with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · simp only [List.filter_cons, h1, h2, h3, Bool.false_eq_true, ↓reduceIte, List.cons_append]
            rw [← ih_eq]
          · have hf1 : xs.filter p1 = [] := by
              rw [List.filter_eq_nil_iff]
              intro y hy; have := (hpw'.1 y hy).1 h2; simp [this]
            have : xs = xs.filter p2 ++ xs.filter p3 := by simpa [hf1] using ih_eq
            simp [h1, h2, h3, hf1, ← this]
          · have hf1 : xs.filter p1 = [] := by
              rw [List.filter_eq_nil_iff]
              intro y hy; have := ((hpw'.1 y hy).2 h3).1; simp [this]
            have hf2 : xs.filter p2 = [] := by
              rw [List.filter_eq_nil_iff]
              intro y hy; have := ((hpw'.1 y hy).2 h3).2; simp [this]
            have : xs = xs.filter p3 := by simpa [hf1, hf2] using ih_eq
            simp [h1, h2, h3, hf1, hf2, ← this]
    apply hmono Bs
    · intro O hO
      have hOne := hBs_ne O hO
      rcases hBlock_trich O hO with hL | ⟨hM1, hM2⟩ | hR
      · left; refine ⟨by simp [hL], ?_, ?_⟩
        · simp only [decide_eq_false_iff_not, not_forall]; exact ⟨hOne, by omega⟩
        · simp only [decide_eq_false_iff_not, not_forall]; exact ⟨hOne, by have := (hO_bounds O hO hOne _ (List.head_mem hOne)).2; nlinarith only [hL, this, hB2]⟩
      · right; left; refine ⟨?_, by simp [hM1, hM2], ?_⟩
        · simp only [decide_eq_false_iff_not, not_forall]; exact ⟨hOne, by omega⟩
        · simp only [decide_eq_false_iff_not, not_forall]; exact ⟨hOne, by omega⟩
      · right; right; refine ⟨?_, ?_, by simp [hR]⟩
        · simp only [decide_eq_false_iff_not, not_forall]; exact ⟨hOne, by have := (hO_bounds O hO hOne _ (List.head_mem hOne)).2; nlinarith only [hR, this, hB2]⟩
        · simp only [decide_eq_false_iff_not, not_forall]; exact ⟨hOne, by omega⟩
    · have hpw_ord : Bs.Pairwise (fun O1 O2 => ∀ (h1 : O1 ≠ []) (h2 : O2 ≠ []), B * O1.getLast h1 < O2.head h2) := by
        have hgo : ∀ (L : List (List ℕ)), (∀ O ∈ L, O ∈ Bs) → HasBlockGaps B L →
            L.Pairwise (fun O1 O2 => ∀ (h1 : O1 ≠ []) (h2 : O2 ≠ []), B * O1.getLast h1 < O2.head h2) := by
          intro L
          induction L with
          | nil => intro _ _; exact List.Pairwise.nil
          | cons X R ih =>
              intro hm hbg'
              rw [List.pairwise_cons]
              refine ⟨fun Y hY h1 h2 => hchain X R hm hbg' Y hY, ?_⟩
              apply ih (fun O hO => hm O (List.mem_cons_of_mem _ hO))
              cases R with | nil => trivial | cons _ _ => exact hbg'.2
        exact hgo Bs (fun _ h => h) hBs_bg
      refine hpw_ord.imp_of_mem ?_
      intro O1 O2 hO1 hO2 hlt
      have h1ne := hBs_ne O1 hO1
      have h2ne := hBs_ne O2 hO2
      have hgap := hlt h1ne h2ne
      have h2le := (hO_bounds O2 hO2 h2ne _ (List.head_mem h2ne)).2
      constructor
      · intro hM
        have hM' := (decide_eq_true_eq.mp hM) h1ne
        simp only [decide_eq_false_iff_not, not_forall]
        exact ⟨h2ne, by nlinarith only [hM'.2, hgap, h2le, hB2]⟩
      · intro hR
        have hR' := (decide_eq_true_eq.mp hR) h1ne
        have h1le := (hO_bounds O1 hO1 h1ne _ (List.head_mem h1ne)).2
        refine ⟨?_, ?_⟩
        · simp only [decide_eq_false_iff_not, not_forall]
          exact ⟨h2ne, by nlinarith only [hR', h1le, hgap, h2le, hB2]⟩
        · simp only [decide_eq_false_iff_not, not_forall]
          exact ⟨h2ne, fun ⟨h2a, _⟩ => by nlinarith only [hR', h1le, hgap, hB2, h2a]⟩
  have hright_eq : rightBs = (leftBs.map (fun O => (O.map (fun d => q / d)).reverse)).reverse := by
    have hconj_filt : rightBs =
        ((Bs.map (fun O => (O.map (fun d => q / d)).reverse)).reverse).filter
          (fun O => decide (∀ h : O ≠ [], c < O.head h)) := by
      dsimp only [rightBs]; rw [hconj]
    rw [hconj_filt, List.filter_reverse, List.filter_map]
    congr 1
    dsimp only [leftBs]
    congr 1
    -- Show filter predicates agree on every O ∈ Bs!
    rw [List.filter_congr]
    intro O hO
    have hOne := hBs_ne O hO
    have hO'ne : (O.map (fun d => q / d)).reverse ≠ [] := by simp [hOne]
    simp only [Function.comp_apply, decide_eq_decide]
    have hhead_conj : ((O.map (fun d => q / d)).reverse).head hO'ne = q / O.getLast hOne := by
      rw [List.head_reverse, List.getLast_map]
    have hb_mem : O.getLast hOne ∈ q.divisors :=
      Nat.mem_divisors.mpr ⟨(hBs_odd O hO _ (List.getLast_mem hOne)).2, hq0⟩
    constructor
    · intro h _
      have := h hO'ne
      rw [hhead_conj] at this
      exact (hBd_le_c_iff _ hb_mem).mpr this
    · intro h _
      rw [hhead_conj]
      exact (hBd_le_c_iff _ hb_mem).mp (h hOne)
  -- Helper: HasBlockGaps on leftBs (sublist of Bs, wait: leftBs is a prefix of Bs!)
  have hbg_left : HasBlockGaps B leftBs := by
    have hbg_pref : ∀ (L1 L2 : List (List ℕ)), HasBlockGaps B (L1 ++ L2) → HasBlockGaps B L1 := by
      intro L1
      induction L1 with
      | nil => intro _ _; trivial
      | cons A As ih =>
          intro L2 h
          cases As with
          | nil => trivial
          | cons A2 As' => exact ⟨h.1, ih L2 h.2⟩
    have h1 : Bs = leftBs ++ (midBs ++ rightBs) := by rw [hBs_partition, List.append_assoc]
    exact hbg_pref leftBs (midBs ++ rightBs) (h1 ▸ hBs_bg)
  -- Helper: midBs has length at most 1!
  have hmid_len : midBs.length ≤ 1 := by
    by_contra hgt
    have hge2 : 2 ≤ midBs.length := by omega
    cases hm : midBs with
    | nil => rw [hm] at hge2; simp at hge2
    | cons O1 rest =>
        cases hr : rest with
        | nil => rw [hm, hr] at hge2; simp at hge2
        | cons O2 rest' =>
            have hBs_eq' : Bs = leftBs ++ [O1] ++ (O2 :: rest' ++ rightBs) := by
              rw [hBs_partition, hm, hr]; simp [List.append_assoc]
            have hO1_in : O1 ∈ midBs := by rw [hm]; simp
            have hO2_in : O2 ∈ midBs := by rw [hm, hr]; simp
            have hO1B : O1 ∈ Bs := (List.mem_filter.mp hO1_in).1
            have hO2B : O2 ∈ Bs := (List.mem_filter.mp hO2_in).1
            have hO1ne := hBs_ne O1 hO1B
            have hO2ne := hBs_ne O2 hO2B
            have hgt' := hBs_gap_order leftBs (O2 :: rest' ++ rightBs) O1 O2 hBs_eq' (by simp)
            have h1 := (decide_eq_true_eq.mp (List.mem_filter.mp hO1_in).2) hO1ne
            have h2 := (decide_eq_true_eq.mp (List.mem_filter.mp hO2_in).2) hO2ne
            omega
  have hhalf_nn : ∀ x ∈ srsWidthsHalf j, 0 ≤ x := by
    intro x hx
    rw [← legSlice_eq_srsWidthsHalf hj] at hx
    rcases (mem_legSlice_iff hj le_rfl le_rfl x).mp hx with ⟨t, _, htc, rfl⟩
    exact srsLegWidth_nonneg hj (le_trans htc hc_le_2j)
  have hmap_left : leftBs.map leftSubparts = leftBs.map (fun O => (O.length : ℤ)) := by
    apply List.map_congr_left
    intro O hO
    have hOB : O ∈ Bs := (List.mem_filter.mp hO).1
    have hOne := hBs_ne O hOB
    have hBc := (decide_eq_true_eq.mp (List.mem_filter.mp hO).2) hOne
    simp only [leftSubparts, dif_pos hOne]
    exact hLeftSubparts_eq O hOB hOne hBc
  have hmap_right : (leftBs.map leftSubparts).reverse = rightBs.map (fun O => (O.length : ℤ)) := by
    rw [hmap_left, hright_eq, List.map_reverse, List.map_map]
    congr 1
    apply List.map_congr_left
    intro O _
    simp
  -- Split on midBs = [] vs midBs = [O_mid]
  cases hmid : midBs with
  | nil =>
      have hWc0 : srsLegWidth j c = 0 := by
        apply hW_zero_gap c le_rfl
        intro O hO hOne hhead_le
        rcases hBlock_trich O hO with hL | ⟨hM1, hM2⟩ | hR
        · exact hL
        · exfalso
          have hmem : O ∈ midBs := List.mem_filter.mpr ⟨hO, by simp [hM1, hM2]⟩
          rw [hmid] at hmem; simp at hmem
        · omega
      have hhalf_last : (srsWidthsHalf j).getLast (by rw [← legSlice_eq_srsWidthsHalf hj]; exact legSlice_ne_nil hj le_rfl hc1 le_rfl) = 0 := by
        have hgl_eq : ∀ {l1 l2 : List ℤ} (h1 : l1 ≠ []) (h2 : l2 ≠ []), l1 = l2 → l1.getLast h1 = l2.getLast h2 := by
          rintro l1 _ h1 _ rfl; rfl
        rw [hgl_eq _ (legSlice_ne_nil hj le_rfl hc1 le_rfl) (legSlice_eq_srsWidthsHalf hj).symm,
          legSlice_getLast hj le_rfl hc1 le_rfl, hWc0]
      have hhalf_runs : posRunStepUpsAux 0 0 (srsWidthsHalf j) = leftBs.map leftSubparts := by
        rw [← legSlice_eq_srsWidthsHalf hj]
        apply hposRuns_left leftBs 1 c (fun O hO => (List.mem_filter.mp hO).1) hbg_left le_rfl (by omega) le_rfl
        · intro O hO
          have hOB := (List.mem_filter.mp hO).1
          have hOne := hBs_ne O hOB
          exact ⟨Nat.pos_of_dvd_of_pos (hBs_odd O hOB _ (List.head_mem hOne)).2 (by omega),
                 (decide_eq_true_eq.mp (List.mem_filter.mp hO).2) hOne⟩
        · intro O hO hnot
          have hOne := hBs_ne O hO
          rcases hBlock_trich O hO with hL | ⟨hM1, hM2⟩ | hR
          · exfalso; exact hnot (List.mem_filter.mpr ⟨hO, by simp [hL]⟩)
          · exfalso; have hmem : O ∈ midBs := List.mem_filter.mpr ⟨hO, by simp [hM1, hM2]⟩; rw [hmid] at hmem; simp at hmem
          · exact Or.inr hR
      have hfull_runs : srsSubpartCounts j = leftBs.map leftSubparts ++ (leftBs.map leftSubparts).reverse := by
        unfold srsSubpartCounts srsWidthsFull
        have hne_h : srsWidthsHalf j ≠ [] := by
          rw [← legSlice_eq_srsWidthsHalf hj]; exact legSlice_ne_nil hj le_rfl hc1 le_rfl
        have hrev_eq : (srsWidthsHalf j).reverse = 0 :: (srsWidthsHalf j).reverse.tail := by
          cases hr : (srsWidthsHalf j).reverse with
          | nil => exact absurd (List.reverse_eq_nil_iff.mp hr) hne_h
          | cons h0 t0 =>
              have : h0 = 0 := by
                have := congrArg List.head? hr
                rw [List.head?_reverse, List.getLast?_eq_some_getLast hne_h, hhalf_last] at this
                exact Option.some.inj this.symm
              simp [this]
        have hhalf_eq : srsWidthsHalf j = (srsWidthsHalf j).dropLast ++ [0] := by
          have := List.dropLast_append_getLast hne_h
          rw [hhalf_last] at this; exact this.symm
        have hrev_tail : posRunStepUpsAux 0 0 (srsWidthsHalf j).reverse.tail = (leftBs.map leftSubparts).reverse := by
          have h1 : posRunStepUpsAux 0 0 (srsWidthsHalf j).reverse = (leftBs.map leftSubparts).reverse := by
            rw [posRunStepUpsAux_reverse _ hhalf_nn, hhalf_runs]
          rw [hrev_eq] at h1
          simpa [posRunStepUpsAux] using h1
        rw [hhalf_eq, List.append_assoc, List.singleton_append, posRunStepUpsAux_append_zero_sep]
        have hdl_runs : posRunStepUpsAux 0 0 (srsWidthsHalf j).dropLast = leftBs.map leftSubparts := by
          have h2 := hhalf_runs
          conv_lhs at h2 => rw [hhalf_eq]
          rw [posRunStepUpsAux_append_of_head_zero _ [0] 0 0 (Or.inr ⟨[], rfl⟩)] at h2
          simpa [posRunStepUpsAux] using h2
        rw [hdl_runs, ← hhalf_eq, hrev_tail]
      rw [hfull_runs, hmap_right, hmap_left, hBs_partition, hmid, List.append_nil, List.map_append]
  | cons O_mid rest_mid =>
      have hrest_nil : rest_mid = [] := by
        rw [hmid] at hmid_len; cases rest_mid with | nil => rfl | cons _ _ => simp at hmid_len
      subst hrest_nil
      have hOmid_mem : O_mid ∈ midBs := by rw [hmid]; simp
      have hOmid_B : O_mid ∈ Bs := (List.mem_filter.mp hOmid_mem).1
      have hOmid_ne : O_mid ≠ [] := hBs_ne O_mid hOmid_B
      have hOmid_cond := (decide_eq_true_eq.mp (List.mem_filter.mp hOmid_mem).2) hOmid_ne
      have ⟨_, hOmid_steps⟩ := hMidBlock_spec O_mid hOmid_B hOmid_ne hOmid_cond.1 hOmid_cond.2
      set am := O_mid.head hOmid_ne
      have ham1 : 1 ≤ am := Nat.pos_of_dvd_of_pos (hBs_odd O_mid hOmid_B am (List.head_mem hOmid_ne)).2 (by omega)
      have hsplit_half : srsWidthsHalf j = legSlice j 1 (am - 1) ++ legSlice j am c := by
        rw [← legSlice_eq_srsWidthsHalf hj]
        have := legSlice_append (j := j) (u := 1) (m := am - 1) (v := c) (by omega) (by omega)
        rwa [show am - 1 + 1 = am by omega] at this
      set A := legSlice j 1 (am - 1)
      set M := legSlice j am c
      have hM_ne : M ≠ [] := legSlice_ne_nil hj ham1 hOmid_cond.1 le_rfl
      have hM_pos : ∀ x ∈ M, 0 < x := by
        intro x hx
        rcases (mem_legSlice_iff hj ham1 le_rfl x).mp hx with ⟨t, h1, h2, rfl⟩
        exact hW_pos_in_block O_mid hOmid_B hOmid_ne t h1 (by omega) h2
      have hM_nn : ∀ x ∈ M, 0 ≤ x := fun x hx => le_of_lt (hM_pos x hx)
      have hM_last : M.getLast hM_ne = srsLegWidth j c := legSlice_getLast hj ham1 hOmid_cond.1 le_rfl
      have hM_pal_ne : M ++ M.reverse.tail ≠ [] := by simp [hM_ne]
      have hM_pal_pos : ∀ x ∈ M ++ M.reverse.tail, 0 < x := by
        intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact hM_pos x h1
        · exact hM_pos x (List.mem_reverse.mp (List.mem_of_mem_tail h2))
      have hM_pal_steps : stepUps 0 (M ++ M.reverse.tail) = (O_mid.length : ℤ) := by
        rw [stepUps_palindrome M hM_ne hM_nn, hM_last, hOmid_steps]
      have hA_runs : posRunStepUpsAux 0 0 A = leftBs.map leftSubparts := by
        dsimp only [A]
        apply hposRuns_left leftBs 1 (am - 1) (fun O hO => (List.mem_filter.mp hO).1) hbg_left le_rfl (by omega) (by omega)
        · intro O hO
          have hOB := (List.mem_filter.mp hO).1
          have hOne := hBs_ne O hOB
          have hgap : B * O.getLast hOne < am := by
            rcases List.append_of_mem hO with ⟨L1a, L1b, hL1eq⟩
            exact hBs_gap_order L1a (L1b ++ O_mid :: rightBs) O O_mid
              (by rw [hBs_partition, hmid, hL1eq]; simp [List.append_assoc]) (by simp)
          exact ⟨Nat.pos_of_dvd_of_pos (hBs_odd O hOB _ (List.head_mem hOne)).2 (by omega), by omega⟩
        · intro O hO hnot
          have hOne := hBs_ne O hO
          rcases hBlock_trich O hO with hL | ⟨hM1, hM2⟩ | hR
          · exfalso; exact hnot (List.mem_filter.mpr ⟨hO, by simp [hL]⟩)
          · have hmem : O ∈ midBs := List.mem_filter.mpr ⟨hO, by simp [hM1, hM2]⟩
            rw [hmid, List.mem_singleton] at hmem; subst hmem; exact Or.inr (by omega)
          · exact Or.inr (by omega)
      have hA_nn : ∀ x ∈ A, 0 ≤ x := fun x hx => hhalf_nn x (by rw [hsplit_half]; exact List.mem_append_left _ hx)
      have hfull_eq : srsWidthsFull j = A ++ (M ++ M.reverse.tail) ++ A.reverse := by
        unfold srsWidthsFull
        dsimp only
        rw [hsplit_half, List.reverse_append]
        have htail : (M.reverse ++ A.reverse).tail = M.reverse.tail ++ A.reverse := by
          cases hr : M.reverse with
          | nil => exact absurd (List.reverse_eq_nil_iff.mp hr) hM_ne
          | cons _ _ => rfl
        rw [htail]; simp [List.append_assoc]
      have hsubparts_eq : srsSubpartCounts j =
          leftBs.map leftSubparts ++ [(O_mid.length : ℤ)] ++ (leftBs.map leftSubparts).reverse := by
        unfold srsSubpartCounts
        rw [hfull_eq]
        by_cases hA_nil : A = []
        · rw [hA_nil, List.nil_append, List.reverse_nil, List.append_nil]
          have hleft_nil : leftBs.map leftSubparts = [] := by rw [← hA_runs, hA_nil]; rfl
          rw [hleft_nil, List.nil_append, List.reverse_nil, List.append_nil]
          rw [posRunStepUpsAux_all_pos _ 0 0 hM_pal_ne le_rfl
            (Or.inr (hM_pal_pos _ (List.head_mem hM_pal_ne))) hM_pal_pos, zero_add, hM_pal_steps]
        · have hA_last : A.getLast hA_nil = 0 := by
            have ham_gt1 : 2 ≤ am := by
              by_contra hle; have ham1' : am = 1 := by omega
              have : A = [] := by dsimp only [A]; unfold legSlice; rw [ham1']; simp
              exact hA_nil this
            have hlast := legSlice_getLast hj le_rfl (by omega : 1 ≤ am - 1) (by omega)
            rw [hlast]
            apply hW_zero_gap (am - 1) (by omega)
            intro O hO hOne hhead_le
            rcases hBlock_trich O hO with hL | ⟨hM1, hM2⟩ | hR
            · have hOleft : O ∈ leftBs := List.mem_filter.mpr ⟨hO, by simp [hL]⟩
              rcases List.append_of_mem hOleft with ⟨L1a, L1b, hL1eq⟩
              have hgap : B * O.getLast hOne < am :=
                hBs_gap_order L1a (L1b ++ O_mid :: rightBs) O O_mid
                  (by rw [hBs_partition, hmid, hL1eq]; simp [List.append_assoc]) (by simp)
              omega
            · have hmem : O ∈ midBs := List.mem_filter.mpr ⟨hO, by simp [hM1, hM2]⟩
              rw [hmid, List.mem_singleton] at hmem; subst hmem; omega
            · omega
          set A' := A.dropLast
          have hA_eq : A = A' ++ [0] := by
            have := List.dropLast_append_getLast hA_nil; rw [hA_last] at this; exact this.symm
          have hA'_nn : ∀ x ∈ A', 0 ≤ x := fun x hx => hA_nn x (by rw [hA_eq]; exact List.mem_append_left _ hx)
          have hA'_runs : posRunStepUpsAux 0 0 A' = leftBs.map leftSubparts := by
            have h1 := hA_runs; conv_lhs at h1 => rw [hA_eq]
            rw [posRunStepUpsAux_append_of_head_zero _ [0] 0 0 (Or.inr ⟨[], rfl⟩)] at h1
            simpa [posRunStepUpsAux] using h1
          have hA_rev_eq : A.reverse = 0 :: A'.reverse := by
            rw [hA_eq, List.reverse_append]; rfl
          rw [hA_rev_eq, hA_eq]
          rw [show (A' ++ [0]) ++ (M ++ M.reverse.tail) ++ (0 :: A'.reverse) =
              A' ++ 0 :: ((M ++ M.reverse.tail) ++ 0 :: A'.reverse) by simp [List.append_assoc]]
          rw [posRunStepUpsAux_append_zero_sep, posRunStepUpsAux_append_zero_sep,
            posRunStepUpsAux_all_pos _ 0 0 hM_pal_ne le_rfl
              (Or.inr (hM_pal_pos _ (List.head_mem hM_pal_ne))) hM_pal_pos,
            zero_add, hM_pal_steps, posRunStepUpsAux_reverse A' hA'_nn, hA'_runs]
          simp [List.append_assoc]
      rw [hsubparts_eq, hmap_right, hmap_left, hBs_partition, hmid, List.map_append, List.map_append]
      rfl

end OMA.A280940Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a280940.main :=
  OMA.A280940Proof.main_proof
