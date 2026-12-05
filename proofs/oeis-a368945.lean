import OMAStatements.S_oeis_a368945

namespace OMA.A368945Proof

open OMA.S_oeis_a368945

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



private lemma takeWhile_eq_zero_append_nonzero (zs l : List ℤ) (x : ℤ)
    (hz : ∀ y ∈ zs, y = 0) (hx : x ≠ 0) :
    (zs ++ x :: l).takeWhile (· = 0) = zs := by
  induction zs with
  | nil => simp [List.takeWhile, hx]
  | cons y ys ih =>
      have hy : y = 0 := hz y (by simp)
      simp only [List.cons_append, List.takeWhile, hy, decide_true, cond_true]
      rw [ih (fun w hw => hz w (List.mem_cons_of_mem y hw))]

private lemma sum_leg_lengths_tail {j k0 : ℕ} (hj : 1 ≤ j) (hk0 : 1 ≤ k0) (hkc : k0 ≤ srsRowLen j) :
    (((List.range (srsRowLen j - (k0 - 1))).map (fun idx =>
      let t := idx + (k0 - 1) + 1
      List.replicate (srsLegTail j t - srsLegTail j (t + 1)) (srsLegWidth j t))).flatten).length =
      srsLegTail j k0 := by
  set c := srsRowLen j
  have hlen_sum : ∀ m, k0 - 1 + m ≤ c →
      (((List.range m).map (fun idx =>
        let t := idx + (k0 - 1) + 1
        List.replicate (srsLegTail j t - srsLegTail j (t + 1)) (srsLegWidth j t))).flatten).length =
        srsLegTail j k0 - srsLegTail j (k0 + m) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
        intro hm
        rw [List.range_succ, List.map_append, List.flatten_append, List.length_append,
          ih (by omega)]
        simp only [List.map_singleton, List.flatten_singleton, List.length_replicate]
        have h1 : m + (k0 - 1) + 1 = k0 + m := by omega
        rw [h1]
        have hanti1 : srsLegTail j (k0 + m + 1) ≤ srsLegTail j (k0 + m) := by
          by_cases hlt : k0 + m < c
          · exact le_of_lt (srsLegTail_strict_anti hj (by omega) hlt)
          · have heq : k0 + m = c := by omega
            rw [heq, srsLegTail_succ_rowLen hj]; exact Nat.zero_le _
        have hanti2 : ∀ m', k0 - 1 + m' ≤ c → srsLegTail j (k0 + m') ≤ srsLegTail j k0 := by
          intro m'
          induction m' with
          | zero => intro _; simp
          | succ m' ihm =>
              intro hm'
              have hstep : srsLegTail j (k0 + m' + 1) ≤ srsLegTail j (k0 + m') := by
                by_cases hlt : k0 + m' < c
                · exact le_of_lt (srsLegTail_strict_anti hj (by omega) hlt)
                · have heq : k0 + m' = c := by omega
                  rw [heq, srsLegTail_succ_rowLen hj]; exact Nat.zero_le _
              have hprev := ihm (by omega)
              rw [show k0 + (m' + 1) = k0 + m' + 1 by omega]
              exact le_trans hstep hprev
        have hle2 := hanti2 m (by omega)
        rw [show k0 + (m + 1) = k0 + m + 1 by omega]
        omega
  have h := hlen_sum (c - (k0 - 1)) (by omega)
  have h1 : k0 + (c - (k0 - 1)) = c + 1 := by omega
  rw [h1, srsLegTail_succ_rowLen hj, Nat.sub_zero] at h
  exact h

theorem main_proof : ∀ k : ℕ, ∃ n : ℕ, 1 ≤ n ∧ a368945 n = 2 * k := by
  intro k
  set z := k + 1
  -- Pick any prime p >= 2 * z + 1 (by Euclid's infinitude of primes)
  rcases Nat.exists_infinite_primes (2 * z + 1) with ⟨p, hp_ge, hp⟩
  have hp_gt2 : 2 < p := by omega
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  set M := (p - 2 * z + 1) / 2
  have h2M : 2 * M = p - 2 * z + 1 := by
    rcases hp_odd with ⟨u, hu⟩; omega
  have hM1 : 1 ≤ M := by omega
  have h2M_lt_p : 2 * M < p := by omega
  set n := M * p
  have hn1 : 1 ≤ n := by dsimp only [n]; nlinarith only [hM1, hp_gt2]
  -- Write M = 2^a * r with r odd, so n = 2^a * (r * p)
  rcases exists_two_pow_mul_odd M hM1 with ⟨a, r, hr_odd, hM_eq⟩
  have hr1 : 1 ≤ r := by rcases hr_odd with ⟨t, rfl⟩; omega
  set q := r * p
  have hq_odd : Odd q := hr_odd.mul hp_odd
  have hn_eq : n = 2 ^ a * q := by dsimp only [n, q]; rw [hM_eq]; ring
  set B := 2 ^ (a + 1)
  have hBr : B * r = 2 * M := by dsimp only [B]; rw [hM_eq, pow_succ']; ring
  have hspec := srsRowLen_spec hn1
  set c := srsRowLen n
  have hc_le_2n : c ≤ 2 * n := by
    by_contra hgt
    have hge : 2 * n + 1 ≤ c := by omega
    nlinarith only [hge, hspec.2.1, hn1]
  -- Show 2 * M <= c < p
  have h2M_le_c : 2 * M ≤ c := by
    have hmul : (2 * M) * (2 * M + 1) ≤ 2 * n := by
      have : 2 * n = (2 * M) * p := by dsimp only [n]; ring
      rw [this]; exact Nat.mul_le_mul_left (2 * M) (by omega)
    by_contra hgt
    have hge : c + 1 ≤ 2 * M := by omega
    have : (c + 1) * (c + 2) ≤ (2 * M) * (2 * M + 1) := Nat.mul_le_mul hge (by omega)
    omega
  have hc_lt_p : c < p := by
    have h2n_lt : 2 * n < p * (p + 1) := by
      have : 2 * n = (2 * M) * p := by dsimp only [n]; ring
      rw [this]; nlinarith only [h2M_lt_p, hp_gt2]
    by_contra hge
    have hle : p ≤ c := by omega
    have : p * (p + 1) ≤ c * (c + 1) := Nat.mul_le_mul hle (by omega)
    omega
  -- Every divisor d of q with d <= c divides r (since p is prime and p > c)
  have hdvd_r_of_le_c : ∀ d ∈ q.divisors, d ≤ c → d ∣ r := by
    intro d hd hdc
    have hdq : d ∣ r * p := (Nat.mem_divisors.mp hd).1
    have hndvd : ¬ p ∣ d := by
      intro hpd
      have : p ≤ d := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hdq (by nlinarith only [hr1, hp_gt2])) hpd
      omega
    have hcop : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
    exact hcop.dvd_of_dvd_mul_right hdq
  -- Width at 2*M - 1 is > 0 (since r <= 2*M - 1 < 2*M = B * r)
  have hwidth_prev_pos : 0 < srsLegWidth n (2 * M - 1) := by
    have hnn := srsLegWidth_nonneg hn1 (show 2 * M - 1 ≤ 2 * n by omega)
    have hne0 : srsLegWidth n (2 * M - 1) ≠ 0 := by
      intro h0
      have hall := (srsLegWidth_eq_zero_iff hq_odd hn_eq (by omega)).mp h0
      have hr_mem : r ∈ q.divisors := Nat.mem_divisors.mpr ⟨⟨p, rfl⟩, by dsimp only [q]; nlinarith only [hr1, hp_gt2]⟩
      have hr_le : r ≤ 2 * M - 1 := by
        have hB2 : 2 ≤ B := by
          have : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by omega)
          dsimp only [B]; rw [pow_succ']; omega
        have h2r : 2 * r ≤ 2 * M := by nlinarith only [hBr, hB2, hr1]
        omega
      have hBr_le := hall r hr_mem hr_le
      change B * r ≤ 2 * M - 1 at hBr_le
      omega
    omega
  -- Width at every t with 2*M <= t <= c is 0
  have hwidth_zero : ∀ t, 2 * M ≤ t → t ≤ c → srsLegWidth n t = 0 := by
    intro t ht1 ht2
    rw [srsLegWidth_eq_zero_iff hq_odd hn_eq (le_trans ht2 hc_le_2n)]
    intro d hd hdt
    have hdr : d ∣ r := hdvd_r_of_le_c d hd (le_trans hdt ht2)
    have hd_le_r : d ≤ r := Nat.le_of_dvd (by omega) hdr
    change B * d ≤ t
    have : B * d ≤ B * r := Nat.mul_le_mul_left B hd_le_r
    omega
  -- Split srsWidthsHalf n = A ++ Z where A ends with srsLegWidth n (2*M - 1) > 0 and Z is all 0s of length z
  have hsplit : ∃ A Z : List ℤ,
      srsWidthsHalf n = A ++ Z ∧
      (∀ y ∈ Z, y = 0) ∧
      Z.length = srsLegTail n (2 * M) ∧
      ∃ A' : List ℤ, A = A' ++ [srsLegWidth n (2 * M - 1)] := by
    have hrange : List.range c =
        List.range (2 * M - 1) ++ (List.range (c - (2 * M - 1))).map (· + (2 * M - 1)) := by
      have h1 : c = (2 * M - 1) + (c - (2 * M - 1)) := by omega
      conv_lhs => rw [h1, List.range_add]
      congr 1; apply List.map_congr_left; intro x _; omega
    set A := ((List.range (2 * M - 1)).map fun idx =>
      let t := idx + 1
      List.replicate (srsLegTail n t - srsLegTail n (t + 1)) (srsLegWidth n t)).flatten
    set Z := (((List.range (c - (2 * M - 1))).map (· + (2 * M - 1))).map fun idx =>
      let t := idx + 1
      List.replicate (srsLegTail n t - srsLegTail n (t + 1)) (srsLegWidth n t)).flatten
    have hAZ : srsWidthsHalf n = A ++ Z := by
      unfold srsWidthsHalf
      change ((List.range c).map _).flatten = A ++ Z
      rw [hrange, List.map_append, List.flatten_append]
    have hZ0 : ∀ y ∈ Z, y = 0 := by
      intro y hy
      simp only [Z, List.mem_flatten, List.mem_map, List.mem_range] at hy
      rcases hy with ⟨_, ⟨_, ⟨j, hj, rfl⟩, rfl⟩, hrep⟩
      rw [(List.mem_replicate.mp hrep).2]
      exact hwidth_zero (j + (2 * M - 1) + 1) (by omega) (by omega)
    have hZlen : Z.length = srsLegTail n (2 * M) := by
      have hZeq : Z = ((List.range (c - (2 * M - 1))).map fun idx =>
          let t := idx + (2 * M - 1) + 1
          List.replicate (srsLegTail n t - srsLegTail n (t + 1)) (srsLegWidth n t)).flatten := by
        dsimp only [Z]
        rw [List.map_map]; rfl
      rw [hZeq]
      exact sum_leg_lengths_tail hn1 (by omega) h2M_le_c
    have hA_last : ∃ A' : List ℤ, A = A' ++ [srsLegWidth n (2 * M - 1)] := by
      have hr2 : List.range (2 * M - 1) = List.range (2 * M - 2) ++ [2 * M - 2] := by
        have : 2 * M - 1 = (2 * M - 2) + 1 := by omega
        conv_lhs => rw [this]
        exact List.range_succ
      have hLpos : 1 ≤ srsLegTail n (2 * M - 1) - srsLegTail n (2 * M) := by
        have h := srsLegTail_sub_pos (k := 2 * M - 1) hn1 (by omega) (by omega)
        rwa [show 2 * M - 1 + 1 = 2 * M by omega] at h
      have hA_eq : A =
          ((List.range (2 * M - 2)).map fun idx =>
            let t := idx + 1
            List.replicate (srsLegTail n t - srsLegTail n (t + 1)) (srsLegWidth n t)).flatten ++
          List.replicate (srsLegTail n (2 * M - 1) - srsLegTail n (2 * M)) (srsLegWidth n (2 * M - 1)) := by
        dsimp only [A]
        rw [hr2, List.map_append, List.flatten_append]
        simp [show 2 * M - 2 + 1 = 2 * M - 1 by omega, show 2 * M - 1 + 1 = 2 * M by omega]
      set L := srsLegTail n (2 * M - 1) - srsLegTail n (2 * M)
      have hrep_split : List.replicate L (srsLegWidth n (2 * M - 1)) =
          List.replicate (L - 1) (srsLegWidth n (2 * M - 1)) ++ [srsLegWidth n (2 * M - 1)] := by
        have : L = (L - 1) + 1 := by omega
        conv_lhs => rw [this]
        rw [List.replicate_succ']
      refine ⟨((List.range (2 * M - 2)).map fun idx =>
          let t := idx + 1
          List.replicate (srsLegTail n t - srsLegTail n (t + 1)) (srsLegWidth n t)).flatten ++
          List.replicate (L - 1) (srsLegWidth n (2 * M - 1)), ?_⟩
      rw [hA_eq, hrep_split, List.append_assoc]
    exact ⟨A, Z, hAZ, hZ0, hZlen, hA_last⟩
  -- Compute srsLegTail n (2 * M) = z
  have htail_eq : srsLegTail n (2 * M) = z := by
    unfold srsLegTail
    have hmul : (2 * M) * (2 * M + 1) ≤ 2 * n := by
      have : 2 * n = (2 * M) * p := by dsimp only [n]; ring
      rw [this]; exact Nat.mul_le_mul_left (2 * M) (by omega)
    rw [if_pos ⟨by omega, hmul⟩]
    have hnum : 2 * (n + 1) - 2 * M * (2 * M + 1) + 2 * (2 * M) - 1 = 1 + (2 * (2 * M)) * z := by
      have h1 : 2 * (n + 1) = (2 * M) * p + 2 := by dsimp only [n]; ring
      have h2 : (2 * M) * p = (2 * M) * (2 * M + 2 * z - 1) := by congr 1; omega
      have h3 : (2 * M) * (2 * M + 2 * z - 1) = 2 * M * (2 * M + 1) + 4 * M * z - 4 * M := by
        zify [show 1 ≤ 2 * M + 2 * z by omega, show 4 * M ≤ 2 * M * (2 * M + 1) + 4 * M * z by nlinarith only [hM1]]
        ring
      have h4 : 2 * M * (2 * M + 1) ≤ (2 * M) * p := by linarith only [hmul, h1]
      have h5 : 4 * M * z = 2 * (2 * M) * z := by ring
      omega
    rw [hnum, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega)]
    omega
  -- Conclude centralHalfZeros n = z, hence a368945 n = 2 * k
  rcases hsplit with ⟨A, Z, hAZ, hZ0, hZlen, A', hA'⟩
  have hcz : centralHalfZeros n = z := by
    unfold centralHalfZeros
    rw [hAZ, hA', List.append_assoc, List.reverse_append, List.reverse_append,
      List.reverse_singleton, List.append_assoc, List.singleton_append]
    rw [takeWhile_eq_zero_append_nonzero Z.reverse A'.reverse (srsLegWidth n (2 * M - 1))
      (fun y hy => hZ0 y (List.mem_reverse.mp hy)) (by omega)]
    rw [List.length_reverse, hZlen, htail_eq]
  refine ⟨n, hn1, ?_⟩
  unfold a368945
  rw [hcz, if_neg (by omega : z ≠ 0)]
  omega

end OMA.A368945Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a368945.main :=
  OMA.A368945Proof.main_proof
