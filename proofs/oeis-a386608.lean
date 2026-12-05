import OMAStatements.S_oeis_a386608

namespace OMA.A386608Proof

open OMA.S_oeis_a386608

private def sortedDivisors (n : ℕ) : List ℕ :=
  (List.range (n + 1)).filter fun d => 1 ≤ d ∧ d ∣ n

private def splitDenseAux (B : ℕ) (cur : List ℕ) (last : ℕ) : List ℕ → List (List ℕ)
  | [] => [cur.reverse]
  | d :: ds =>
      if B * last < d then
        cur.reverse :: splitDenseAux B [d] d ds
      else
        splitDenseAux B (d :: cur) d ds

private def splitDense (B : ℕ) : List ℕ → List (List ℕ)
  | [] => []
  | d :: ds => splitDenseAux B [d] d ds

private def a384149Row (n : ℕ) : List ℕ :=
  (splitDense 2 (sortedDivisors n)).map List.sum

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

private lemma liftBlock_sum {j m q : ℕ} (hq : Odd q) (hj : j = 2 ^ m * q)
    {O : List ℕ} (hO_nodup : O.Nodup) (hO_dvd : ∀ d ∈ O, Odd d ∧ d ∣ q) :
    (liftBlock j O).sum = (2 ^ (m + 1) - 1) * O.sum := by
  have hq1 : 1 ≤ q := by rcases hq with ⟨t, rfl⟩; omega
  have hj1 : 1 ≤ j := by
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    rw [hj]; nlinarith only [this, hq1]
  have hnodup_L : (liftBlock j O).Nodup := (sortedDivisors_nodup j).filter _
  rw [list_sum_eq_toFinset_sum _ hnodup_L, list_sum_eq_toFinset_sum _ hO_nodup]
  have hfin : (liftBlock j O).toFinset =
      (Finset.range (m + 1) ×ˢ O.toFinset).image (fun p => 2 ^ p.1 * p.2) := by
    ext x
    simp only [List.mem_toFinset, liftBlock, List.mem_filter, decide_eq_true_eq,
      mem_sortedDivisors hj1, Nat.mem_divisors, Finset.mem_image, Finset.mem_product,
      Finset.mem_range, Prod.exists]
    constructor
    · rintro ⟨⟨hxj, _⟩, hop⟩
      have hx1 : 1 ≤ x := Nat.pos_of_dvd_of_pos hxj (by omega)
      rcases oddPart_spec hx1 with ⟨_, hxeq⟩
      have ha_le : padicValNat 2 x ≤ m := by
        have h2a_dvd : 2 ^ padicValNat 2 x ∣ 2 ^ m * q := by
          rw [← hj]; exact dvd_trans ⟨_, hxeq⟩ hxj
        have hcop : Nat.Coprime (2 ^ padicValNat 2 x) q := (Nat.coprime_two_left.mpr hq).pow_left _
        exact (Nat.pow_dvd_pow_iff_le_right (by omega : 1 < 2)).mp (hcop.dvd_of_dvd_mul_right h2a_dvd)
      exact ⟨padicValNat 2 x, x / 2 ^ padicValNat 2 x, ⟨by omega, hop⟩, hxeq.symm⟩
    · rintro ⟨a, d, ⟨ha, hdO⟩, rfl⟩
      rcases hO_dvd d hdO with ⟨hd_odd, hdq⟩
      refine ⟨⟨by rw [hj]; exact mul_dvd_mul (Nat.pow_dvd_pow 2 (by omega)) hdq, by omega⟩, ?_⟩
      rw [oddPart_two_pow_mul hd_odd]; exact hdO
  rw [hfin, Finset.sum_image]
  · rw [Finset.sum_product, ← Finset.sum_mul_sum]
    congr 1
    have hgeom : ∀ k, ∑ a ∈ Finset.range (k + 1), 2 ^ a = 2 ^ (k + 1) - 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          rw [Finset.sum_range_succ, ih, pow_succ (2 : ℕ) (k + 1)]
          have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by omega)
          omega
    exact hgeom m
  · intro p1 hp1 p2 hp2 hEq
    simp only [Finset.mem_coe, Finset.mem_product, List.mem_toFinset] at hp1 hp2
    have h1 := (hO_dvd p1.2 hp1.2).1
    have h2 := (hO_dvd p2.2 hp2.2).1
    rcases two_pow_mul_odd_inj h1 h2 hEq with ⟨ha, hd⟩
    exact Prod.ext ha hd

/-! ### Part 3: Summation by parts for leg areas -/

private lemma srsLegTail_odd_dvd {j m q d : ℕ} (hq : Odd q) (hj : j = 2 ^ m * q)
    (hdq : d ∣ q) (hdc : d ≤ srsRowLen j) :
    srsLegTail j d = 2 ^ m * (q / d) - (d - 1) / 2 := by
  have hq1 : 1 ≤ q := by rcases hq with ⟨t, rfl⟩; omega
  have hj1 : 1 ≤ j := by
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    rw [hj]; nlinarith only [this, hq1]
  have hspec := srsRowLen_spec hj1
  have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdq (by omega)
  have hd_odd : Odd d := by
    rcases hdq with ⟨u, hu⟩; rcases hq with ⟨w, hw⟩
    by_contra h; rw [Nat.not_odd_iff_even] at h; rcases h with ⟨v, hv⟩
    have : (d * u) % 2 = 0 := by rw [hv, show (v + v) * u = 2 * (v * u) by ring, Nat.mul_mod_right]
    omega
  have hmul : d * (d + 1) ≤ 2 * j :=
    le_trans (Nat.mul_le_mul hdc (Nat.add_le_add_right hdc 1)) hspec.2.1
  unfold srsLegTail
  rw [if_pos ⟨hd1, hmul⟩]
  have hdmul : d * (q / d) = q := Nat.mul_div_cancel' hdq
  have h2j : 2 * j = d * (2 ^ (m + 1) * (q / d)) := by
    calc 2 * j = 2 * (2 ^ m * q) := by rw [hj]
      _ = 2 * (2 ^ m * (d * (q / d))) := by rw [hdmul]
      _ = d * (2 ^ (m + 1) * (q / d)) := by rw [pow_succ']; ring
  rcases hd_odd with ⟨u, hu⟩
  have hle : u ≤ 2 ^ m * (q / d) := by
    have : d * (d + 1) ≤ d * (2 ^ (m + 1) * (q / d)) := by linarith only [hmul, h2j]
    have : d + 1 ≤ 2 ^ (m + 1) * (q / d) := Nat.le_of_mul_le_mul_left this (by omega)
    have hpow : 2 ^ (m + 1) * (q / d) = 2 * (2 ^ m * (q / d)) := by rw [pow_succ']; ring
    omega
  have hnum : 2 * (j + 1) - d * (d + 1) + 2 * d - 1 = 1 + (2 * d) * (2 ^ m * (q / d) - u) := by
    have h1 : 2 * (j + 1) = d * (2 ^ (m + 1) * (q / d)) + 2 := by linarith only [h2j]
    have h2 : d * (2 ^ (m + 1) * (q / d)) - d * (d + 1) + 2 * d =
        (2 * d) * (2 ^ m * (q / d) - u) := by
      set e := q / d
      have hd1_le : d * (d + 1) ≤ d * (2 ^ (m + 1) * e) := by linarith only [hmul, h2j]
      have hpow : (2 : ℤ) ^ (m + 1) = 2 * (2 : ℤ) ^ m := by rw [pow_succ']
      have huZ : (d : ℤ) = 2 * (u : ℤ) + 1 := by exact_mod_cast hu
      rw [← Int.ofNat_inj]
      simp only [Nat.cast_add, Nat.cast_sub hd1_le, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [hpow, huZ]
      ring
    have hd1_le : d * (d + 1) ≤ d * (2 ^ (m + 1) * (q / d)) := by linarith only [hmul, h2j]
    omega
  have hu_eq : (d - 1) / 2 = u := by omega
  rw [hnum, hu_eq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega)]
  omega

private lemma srsLegTail_even_drop {j m q d : ℕ} (hq : Odd q) (hj : j = 2 ^ m * q)
    (hdq : d ∣ q) (hBdc : 2 ^ (m + 1) * d ≤ srsRowLen j) :
    srsLegTail j (2 ^ (m + 1) * d) = (q / d - 2 ^ (m + 1) * d + 1) / 2 := by
  have hq1 : 1 ≤ q := by rcases hq with ⟨t, rfl⟩; omega
  have hj1 : 1 ≤ j := by
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    rw [hj]; nlinarith only [this, hq1]
  have hspec := srsRowLen_spec hj1
  set B := 2 ^ (m + 1)
  have hB2 : 2 ≤ B := by
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    dsimp only [B]; rw [pow_succ']; omega
  have hBeven : B % 2 = 0 := by dsimp only [B]; rw [pow_succ']; omega
  have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdq (by omega)
  have hBd1 : 1 ≤ B * d := by nlinarith only [hB2, hd1]
  have hmul : (B * d) * (B * d + 1) ≤ 2 * j :=
    le_trans (Nat.mul_le_mul hBdc (Nat.add_le_add_right hBdc 1)) hspec.2.1
  unfold srsLegTail
  rw [if_pos ⟨hBd1, hmul⟩]
  have hdmul : d * (q / d) = q := Nat.mul_div_cancel' hdq
  have h2j : 2 * j = (B * d) * (q / d) := by
    calc 2 * j = 2 * (2 ^ m * q) := by rw [hj]
      _ = 2 * (2 ^ m * (d * (q / d))) := by rw [hdmul]
      _ = (B * d) * (q / d) := by dsimp only [B]; rw [pow_succ']; ring
  have hle_e : B * d + 1 ≤ q / d := by
    have : (B * d) * (B * d + 1) ≤ (B * d) * (q / d) := by linarith only [hmul, h2j]
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have he_odd : (q / d) % 2 = 1 := by
    rcases hq with ⟨w, hw⟩
    by_contra h; have h2 : (q / d) % 2 = 0 := by omega
    have : (d * (q / d)) % 2 = 0 := by rw [Nat.mul_mod, h2, mul_zero, Nat.zero_mod]
    omega
  have hBd_even : (B * d) % 2 = 0 := by rw [Nat.mul_mod, hBeven, zero_mul, Nat.zero_mod]
  set r := (q / d - B * d + 1) / 2
  have h2r : 2 * r = q / d - B * d + 1 := by omega
  have hnum : 2 * (j + 1) - (B * d) * (B * d + 1) + 2 * (B * d) - 1 = 1 + (2 * (B * d)) * r := by
    have h1 : 2 * (j + 1) = (B * d) * (q / d) + 2 := by linarith only [h2j]
    have h2 : (B * d) * (q / d) - (B * d) * (B * d + 1) + 2 * (B * d) = (2 * (B * d)) * r := by
      set e := q / d
      have hle' : (B * d) * (B * d + 1) ≤ (B * d) * e := by linarith only [hmul, h2j]
      have h2rZ : (2 : ℤ) * (r : ℤ) = (e : ℤ) - (B : ℤ) * (d : ℤ) + 1 := by
        have hsub : B * d ≤ e := by omega
        have := congrArg (Nat.cast (R := ℤ)) h2r
        rw [Nat.cast_add, Nat.cast_sub hsub] at this
        push_cast at this; linarith
      rw [← Int.ofNat_inj]
      rw [Nat.cast_add, Nat.cast_sub hle']
      push_cast
      nlinarith only [h2rZ]
    have hle' : (B * d) * (B * d + 1) ≤ (B * d) * (q / d) := by linarith only [hmul, h2j]
    omega
  rw [hnum, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega)]
  omega

private lemma two_mul_tail_sub {j m q d : ℕ} (hq : Odd q) (hj : j = 2 ^ m * q)
    (hdq : d ∣ q) (hBdc : 2 ^ (m + 1) * d ≤ srsRowLen j) :
    2 * ((srsLegTail j d : ℤ) - (srsLegTail j (2 ^ (m + 1) * d) : ℤ)) =
      ((2 ^ (m + 1) - 1 : ℕ) : ℤ) * ((d : ℤ) + (q / d : ℤ)) := by
  have hq1 : 1 ≤ q := by rcases hq with ⟨t, rfl⟩; omega
  have hj1 : 1 ≤ j := by
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    rw [hj]; nlinarith only [this, hq1]
  have hspec := srsRowLen_spec hj1
  set B := 2 ^ (m + 1)
  have hB2 : 2 ≤ B := by
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    dsimp only [B]; rw [pow_succ']; omega
  have hBeven : B % 2 = 0 := by dsimp only [B]; rw [pow_succ']; omega
  have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdq (by omega)
  have hdc : d ≤ srsRowLen j := by nlinarith only [hBdc, hB2, hd1]
  rw [srsLegTail_odd_dvd hq hj hdq hdc, srsLegTail_even_drop hq hj hdq hBdc]
  have hd_odd : d % 2 = 1 := by
    rcases hdq with ⟨u, hu⟩; rcases hq with ⟨w, hw⟩
    by_contra h; have h2 : d % 2 = 0 := by omega
    have : (d * u) % 2 = 0 := by rw [Nat.mul_mod, h2, zero_mul, Nat.zero_mod]
    omega
  have hdmul : d * (q / d) = q := Nat.mul_div_cancel' hdq
  have he_odd : (q / d) % 2 = 1 := by
    rcases hq with ⟨w, hw⟩
    by_contra h; have h2 : (q / d) % 2 = 0 := by omega
    have : (d * (q / d)) % 2 = 0 := by rw [Nat.mul_mod, h2, mul_zero, Nat.zero_mod]
    omega
  have hBd_even : (B * d) % 2 = 0 := by rw [Nat.mul_mod, hBeven, zero_mul, Nat.zero_mod]
  have h2j : 2 * j = (B * d) * (q / d) := by
    calc 2 * j = 2 * (2 ^ m * q) := by rw [hj]
      _ = 2 * (2 ^ m * (d * (q / d))) := by rw [hdmul]
      _ = (B * d) * (q / d) := by dsimp only [B]; rw [pow_succ']; ring
  have hmul : (B * d) * (B * d + 1) ≤ 2 * j :=
    le_trans (Nat.mul_le_mul hBdc (Nat.add_le_add_right hBdc 1)) hspec.2.1
  have hle_e : B * d + 1 ≤ q / d := by
    have : (B * d) * (B * d + 1) ≤ (B * d) * (q / d) := by linarith only [hmul, h2j]
    exact Nat.le_of_mul_le_mul_left this (by nlinarith only [hB2, hd1])
  have h1 : 2 * ((d - 1) / 2) = d - 1 := by omega
  have h2 : 2 * ((q / d - B * d + 1) / 2) = q / d - B * d + 1 := by omega
  set e := q / d
  have h3 : (d - 1) / 2 ≤ 2 ^ m * e := by
    have h2m1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    have hdl : (d - 1) / 2 ≤ d := by omega
    have hde : d ≤ e := by nlinarith only [hle_e, hB2, hd1]
    nlinarith only [h2m1, hdl, hde]
  have hBpow : B = 2 * 2 ^ m := by dsimp only [B]; rw [pow_succ']
  have h1Z : (2 : ℤ) * (((d - 1) / 2 : ℕ) : ℤ) = (d : ℤ) - 1 := by
    have := congrArg (Nat.cast (R := ℤ)) h1
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hd1, Nat.cast_one] at this; exact this
  have h2Z : (2 : ℤ) * (((e - B * d + 1) / 2 : ℕ) : ℤ) = (e : ℤ) - (B : ℤ) * (d : ℤ) + 1 := by
    have := congrArg (Nat.cast (R := ℤ)) h2
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_sub (show B * d ≤ e by omega),
      Nat.cast_mul, Nat.cast_one] at this
    exact this
  have hBpowZ : (B : ℤ) = 2 * ((2 ^ m : ℕ) : ℤ) := by exact_mod_cast hBpow
  have h2m_cast : ((2 ^ m * e - (d - 1) / 2 : ℕ) : ℤ) =
      ((2 ^ m : ℕ) : ℤ) * (e : ℤ) - (((d - 1) / 2 : ℕ) : ℤ) := by
    rw [Nat.cast_sub h3]; push_cast; rfl
  have hB1Z : ((B - 1 : ℕ) : ℤ) = (B : ℤ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ B)]; rfl
  change 2 * (((2 ^ m * e - (d - 1) / 2 : ℕ) : ℤ) - (((e - B * d + 1) / 2 : ℕ) : ℤ)) =
      ((B - 1 : ℕ) : ℤ) * ((d : ℤ) + (e : ℤ))
  rw [h2m_cast, hB1Z]
  nlinarith only [h1Z, h2Z, hBpowZ]

private lemma two_mul_tail_odd_sub_one {j m q d : ℕ} (hq : Odd q) (hj : j = 2 ^ m * q)
    (hdq : d ∣ q) (hdc : d ≤ srsRowLen j) :
    2 * (srsLegTail j d : ℤ) - 1 = (2 ^ (m + 1) : ℤ) * (q / d : ℤ) - (d : ℤ) := by
  have hq1 : 1 ≤ q := by rcases hq with ⟨t, rfl⟩; omega
  have hj1 : 1 ≤ j := by
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    rw [hj]; nlinarith only [this, hq1]
  have hspec := srsRowLen_spec hj1
  have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdq (by omega)
  have hd_odd : d % 2 = 1 := by
    rcases hdq with ⟨u, hu⟩; rcases hq with ⟨w, hw⟩
    by_contra h; have h2 : d % 2 = 0 := by omega
    have : (d * u) % 2 = 0 := by rw [Nat.mul_mod, h2, zero_mul, Nat.zero_mod]
    omega
  rw [srsLegTail_odd_dvd hq hj hdq hdc]
  have hdmul : d * (q / d) = q := Nat.mul_div_cancel' hdq
  have h2j : 2 * j = d * (2 ^ (m + 1) * (q / d)) := by
    calc 2 * j = 2 * (2 ^ m * q) := by rw [hj]
      _ = 2 * (2 ^ m * (d * (q / d))) := by rw [hdmul]
      _ = d * (2 ^ (m + 1) * (q / d)) := by rw [pow_succ']; ring
  have hmul : d * (d + 1) ≤ 2 * j :=
    le_trans (Nat.mul_le_mul hdc (Nat.add_le_add_right hdc 1)) hspec.2.1
  have hle : d + 1 ≤ 2 ^ (m + 1) * (q / d) :=
    Nat.le_of_mul_le_mul_left (by linarith only [hmul, h2j]) (by omega)
  have hBpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
  have h1 : 2 * ((d - 1) / 2) = d - 1 := by omega
  set e := q / d
  have h2 : (d - 1) / 2 ≤ 2 ^ m * e := by
    have hdl : 2 * ((d - 1) / 2) ≤ d := by omega
    have h2mul : 2 ^ (m + 1) * e = 2 * (2 ^ m * e) := by rw [hBpow]; ring
    omega
  have h1Z : (2 : ℤ) * (((d - 1) / 2 : ℕ) : ℤ) = (d : ℤ) - 1 := by
    have := congrArg (Nat.cast (R := ℤ)) h1
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hd1, Nat.cast_one] at this; exact this
  have hBpowZ : (2 : ℤ) ^ (m + 1) = 2 * (2 : ℤ) ^ m := by rw [pow_succ']
  change 2 * ((2 ^ m * e - (d - 1) / 2 : ℕ) : ℤ) - 1 = (2 ^ (m + 1) : ℤ) * (e : ℤ) - (d : ℤ)
  rw [Nat.cast_sub h2, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  nlinarith only [h1Z, hBpowZ]

/-- Summation by parts on consecutive legs `[u, v]` (`1 <= u <= v <= srsRowLen j`). -/
private lemma sum_by_parts_legs {j u v : ℕ} (hj : 1 ≤ j) (hu : 1 ≤ u) (huv : u ≤ v)
    (hvc : v ≤ srsRowLen j) :
    ∑ t ∈ Finset.Icc u v, ((srsLegTail j t - srsLegTail j (t + 1) : ℕ) : ℤ) * srsLegWidth j t =
      (srsLegTail j u : ℤ) * srsLegWidth j (u - 1) -
      (srsLegTail j (v + 1) : ℤ) * srsLegWidth j v +
      ∑ t ∈ Finset.Icc u v, (srsLegTail j t : ℤ) * (srsLegWidth j t - srsLegWidth j (t - 1)) := by
  have hanti : ∀ t, 1 ≤ t → t ≤ srsRowLen j → srsLegTail j (t + 1) ≤ srsLegTail j t := by
    intro t ht1 htc
    by_cases hlt : t < srsRowLen j
    · exact le_of_lt (srsLegTail_strict_anti hj ht1 hlt)
    · have heq : t = srsRowLen j := by omega
      rw [heq, srsLegTail_succ_rowLen hj]; exact Nat.zero_le _
  induction v with
  | zero => omega
  | succ v ih =>
      by_cases hEq : u = v + 1
      · subst hEq
        simp only [Finset.Icc_self, Finset.sum_singleton]
        have hle := hanti (v + 1) hu hvc
        rw [Nat.cast_sub hle]
        ring
      · have huv' : u ≤ v := by omega
        have hIcc : Finset.Icc u (v + 1) = insert (v + 1) (Finset.Icc u v) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnotmem : v + 1 ∉ Finset.Icc u v := by simp only [Finset.mem_Icc]; omega
        rw [hIcc, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem, ih huv' (by omega)]
        have hle := hanti (v + 1) (by omega) hvc
        rw [Nat.cast_sub hle]
        simp only [Nat.add_sub_cancel]
        ring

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

/-- Summation of `T_t * (W_t - W_{t-1})` over `[u, v]` splits into odd starts minus even drops! -/
private lemma sum_tail_mul_width_step {j m q u v : ℕ} (hq : Odd q) (hj : j = 2 ^ m * q)
    (hu : 1 ≤ u) (hvc : v ≤ srsRowLen j) :
    ∑ t ∈ Finset.Icc u v, (srsLegTail j t : ℤ) * (srsLegWidth j t - srsLegWidth j (t - 1)) =
      (∑ d ∈ q.divisors.filter (fun d => u ≤ d ∧ d ≤ v), (srsLegTail j d : ℤ)) -
      (∑ d ∈ q.divisors.filter (fun d => u ≤ 2 ^ (m + 1) * d ∧ 2 ^ (m + 1) * d ≤ v),
        (srsLegTail j (2 ^ (m + 1) * d) : ℤ)) := by
  have hq1 : 1 ≤ q := by rcases hq with ⟨t, rfl⟩; omega
  have hq0 : q ≠ 0 := by omega
  have hj1 : 1 ≤ j := by
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    rw [hj]; nlinarith only [this, hq1]
  have hspec := srsRowLen_spec hj1
  have hc_le : srsRowLen j ≤ 2 * j := by
    by_contra hgt
    have hge : 2 * j + 1 ≤ srsRowLen j := by omega
    nlinarith only [hge, hspec.2.1, hj1]
  set B := 2 ^ (m + 1)
  have hB_pos : 0 < B := by positivity
  have hrew : ∑ t ∈ Finset.Icc u v, (srsLegTail j t : ℤ) * (srsLegWidth j t - srsLegWidth j (t - 1)) =
      (∑ t ∈ Finset.Icc u v, if t ∣ q then (srsLegTail j t : ℤ) else 0) -
      (∑ t ∈ Finset.Icc u v, if (B ∣ t ∧ (t / B) ∣ q) then (srsLegTail j t : ℤ) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    simp only [Finset.mem_Icc] at ht
    rw [srsLegWidth_step hq hj (by omega) (by omega)]
    split_ifs <;> ring
  rw [hrew]
  congr 1
  · rw [← Finset.sum_filter]
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    exact ⟨fun ⟨⟨h1, h2⟩, hd⟩ => ⟨⟨hd, hq0⟩, h1, h2⟩, fun ⟨⟨hd, _⟩, h1, h2⟩ => ⟨⟨h1, h2⟩, hd⟩⟩
  · rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun d _ => B * d) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at hd ⊢
      exact ⟨hd.2, ⟨d, rfl⟩, by rw [Nat.mul_div_right d hB_pos]; exact hd.1.1⟩
    · intro d1 _ d2 _ hEq
      exact Nat.eq_of_mul_eq_mul_left hB_pos hEq
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors] at ht ⊢
      refine ⟨t / B, ⟨⟨ht.2.2, hq0⟩, ?_⟩, Nat.mul_div_cancel' ht.2.1⟩
      rw [Nat.mul_div_cancel' ht.2.1]; exact ht.1
    · intro _ _; rfl

/-! ### Part 4: `posRunSumsAux` block decomposition and main theorem -/

private lemma posRunSumsAux_all_zero :
    ∀ (l : List ℤ), (∀ x ∈ l, x = 0) → posRunSumsAux 0 l = []
  | [], _ => by simp [posRunSumsAux]
  | x :: xs, hall => by
      have hx : x = 0 := hall x (by simp)
      simp only [posRunSumsAux, hx, lt_irrefl, ↓reduceIte, List.nil_append]
      exact posRunSumsAux_all_zero xs (fun y hy => hall y (List.mem_cons_of_mem x hy))

private lemma posRunSumsAux_all_pos :
    ∀ (l : List ℤ) (acc : ℤ), l ≠ [] → 0 ≤ acc → (∀ x ∈ l, 0 < x) →
      posRunSumsAux acc l = [acc + l.sum]
  | [], _, hne, _, _ => absurd rfl hne
  | [x], acc, _, hacc, hall => by
      have hx : 0 < x := hall x (by simp)
      simp only [posRunSumsAux, if_pos hx, if_pos (show 0 < acc + x by omega), List.sum_singleton]
  | x :: y :: xs, acc, _, hacc, hall => by
      have hx : 0 < x := hall x (by simp)
      have ih := posRunSumsAux_all_pos (y :: xs) (acc + x) (by simp) (by omega)
        (fun z hz => hall z (List.mem_cons_of_mem x hz))
      rw [posRunSumsAux, if_pos hx, ih]
      simp only [List.sum_cons, List.cons.injEq, and_true]; ring

private lemma posRunSumsAux_append_of_head_zero (l1 l2 : List ℤ) (acc : ℤ)
    (hl2 : l2 = [] ∨ ∃ l2', l2 = 0 :: l2') :
    posRunSumsAux acc (l1 ++ l2) = posRunSumsAux acc l1 ++ posRunSumsAux 0 l2 := by
  induction l1 generalizing acc with
  | nil =>
      rcases hl2 with rfl | ⟨l2', rfl⟩
      · simp [posRunSumsAux]
      · simp [posRunSumsAux]
  | cons x xs ih =>
      simp only [List.cons_append, posRunSumsAux]
      by_cases hx : 0 < x
      · rw [if_pos hx, if_pos hx]; exact ih (acc + x)
      · rw [if_neg hx, if_neg hx, ih 0, List.append_assoc]

private lemma posRunSumsAux_append_zero_sep (l1 l2 : List ℤ) (acc : ℤ) :
    posRunSumsAux acc (l1 ++ 0 :: l2) = posRunSumsAux acc l1 ++ posRunSumsAux 0 l2 := by
  rw [posRunSumsAux_append_of_head_zero l1 (0 :: l2) acc (Or.inr ⟨l2, rfl⟩)]
  simp [posRunSumsAux]

private lemma posRunSumsAux_reverse :
    ∀ (l : List ℤ), (∀ x ∈ l, 0 ≤ x) → posRunSumsAux 0 l.reverse = (posRunSumsAux 0 l).reverse := by
  have hgen : ∀ n (l : List ℤ), l.length ≤ n → (∀ x ∈ l, 0 ≤ x) →
      posRunSumsAux 0 l.reverse = (posRunSumsAux 0 l).reverse := by
    intro n
    induction n with
    | zero =>
        intro l hl _
        have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst this; simp [posRunSumsAux]
    | succ n ih =>
        intro l hl hnn
        by_cases hall : ∀ x ∈ l, 0 < x
        · cases l with
          | nil => simp [posRunSumsAux]
          | cons a as =>
              rw [posRunSumsAux_all_pos (a :: as) 0 (by simp) le_rfl hall,
                posRunSumsAux_all_pos (a :: as).reverse 0 (by simp) le_rfl
                  (fun x hx => hall x (List.mem_reverse.mp hx))]
              simp only [List.reverse_singleton, List.sum_reverse]
        · push Not at hall
          rcases hall with ⟨z, hz_mem, hz_le⟩
          have hz0 : z = 0 := by have := hnn z hz_mem; omega
          subst hz0
          rcases List.append_of_mem hz_mem with ⟨l1, l2, rfl⟩
          simp only [List.length_append, List.length_cons] at hl
          have hnn1 : ∀ x ∈ l1, 0 ≤ x := fun x hx => hnn x (by simp [hx])
          have hnn2 : ∀ x ∈ l2, 0 ≤ x := fun x hx => hnn x (by simp [hx])
          have ih1 := ih l1 (by omega) hnn1
          have ih2 := ih l2 (by omega) hnn2
          rw [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append,
            posRunSumsAux_append_zero_sep, posRunSumsAux_append_zero_sep, ih1, ih2, List.reverse_append]
  intro l hnn
  exact hgen l.length l le_rfl hnn

private def legSlice (j u v : ℕ) : List ℤ :=
  ((List.range (v + 1 - u)).map fun idx =>
    let t := idx + u
    List.replicate (srsLegTail j t - srsLegTail j (t + 1)) (srsLegWidth j t)).flatten

private lemma legSlice_sum {j u v : ℕ} (hj : 1 ≤ j) (hu : 1 ≤ u) (hvc : v ≤ srsRowLen j) :
    (legSlice j u v).sum =
      ∑ t ∈ Finset.Icc u v, ((srsLegTail j t - srsLegTail j (t + 1) : ℕ) : ℤ) * srsLegWidth j t := by
  unfold legSlice
  by_cases huv : u ≤ v
  · have hlen : ∀ m, u + m ≤ srsRowLen j + 1 →
        (((List.range m).map (fun idx =>
          let t := idx + u
          List.replicate (srsLegTail j t - srsLegTail j (t + 1)) (srsLegWidth j t))).flatten).sum =
          ∑ t ∈ Finset.Ico u (u + m), ((srsLegTail j t - srsLegTail j (t + 1) : ℕ) : ℤ) * srsLegWidth j t := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ihm =>
          intro hm
          rw [List.range_succ, List.map_append, List.flatten_append, List.sum_append, ihm (by omega)]
          simp only [List.map_singleton, List.flatten_singleton, List.sum_replicate, nsmul_eq_mul]
          have hIco : Finset.Ico u (u + (m + 1)) = insert (u + m) (Finset.Ico u (u + m)) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hIco, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega), add_comm]
          have hcm : m + u = u + m := by omega
          rw [hcm]
    have h := hlen (v + 1 - u) (by omega)
    rw [h]
    congr 1
    ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  · have h0 : v + 1 - u = 0 := by omega
    rw [h0]
    simp only [List.range_zero, List.map_nil, List.flatten_nil, List.sum_nil]
    have hE : Finset.Icc u v = ∅ := by
      ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hE, Finset.sum_empty]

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

theorem main_proof :
    ∀ n : ℕ, 1 ≤ n →
      (srsPartsList n).map (2 * ·) =
        List.zipWith (fun (a b : ℕ) => (a : ℤ) + (b : ℤ)) (a384149Row n) (a384149Row n).reverse := by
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
      have : (d * u) % 2 = 0 := by rw [hv, show (v + v) * u = 2 * (v * u) by ring, Nat.mul_mod_right]
      omega
    exact ⟨hd_odd, hdq⟩
  -- Express a384149Row j and its reverse in terms of Bs!
  have ha384_eq : a384149Row j = Bs.map (fun O => (B - 1) * O.sum) := by
    unfold a384149Row
    rw [twoDenseSublists_eq_lift hq hjeq, List.map_map]
    apply List.map_congr_left
    intro O hO
    exact liftBlock_sum hq hjeq (hBs_nodup O hO) (hBs_odd O hO)
  have hconj := oddBlocks_conj_reverse (B := B) hq1
  change (Bs.map (fun O => (O.map (fun d => q / d)).reverse)).reverse = Bs at hconj
  have ha384_rev : (a384149Row j).reverse = Bs.map (fun O => (B - 1) * (O.map (fun d => q / d)).sum) := by
    rw [ha384_eq]
    conv_lhs => rw [← hconj]
    rw [List.map_reverse, List.reverse_reverse, List.map_map]
    apply List.map_congr_left
    intro O _
    simp only [Function.comp_apply, List.sum_reverse]
  have hzip_rhs :
      List.zipWith (fun (a b : ℕ) => (a : ℤ) + (b : ℤ)) (a384149Row j) (a384149Row j).reverse =
        Bs.map (fun O => ((B - 1 : ℕ) : ℤ) * ((O.sum : ℤ) + ((O.map (fun d => q / d)).sum : ℤ))) := by
    rw [ha384_rev, ha384_eq]
    have hzw : ∀ (L : List (List ℕ)) (f g : List ℕ → ℕ),
        List.zipWith (fun (a b : ℕ) => (a : ℤ) + (b : ℤ)) (L.map f) (L.map g) =
          L.map (fun O => (f O : ℤ) + (g O : ℤ)) := by
      intro L f g; induction L with | nil => rfl | cons A As ih => simp [ih]
    rw [hzw]
    apply List.map_congr_left
    intro O _
    push_cast; ring
  rw [hzip_rhs]
  -- Helper: min and max of any O ∈ Bs
  have hO_bounds : ∀ O (hO : O ∈ Bs) (hOne : O ≠ []),
      ∀ d ∈ O, O.head hOne ≤ d ∧ d ≤ O.getLast hOne := fun O hO hOne d hd =>
    ⟨pairwise_lt_head_le (hBs_pw O hO) hOne d hd, pairwise_lt_le_getLast (hBs_pw O hO) hOne d hd⟩
  -- Helper: B-gap between ANY two distinct blocks in Bs (in order)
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
  -- Define leftArea O for any O ∈ Bs with B * O.getLast <= c
  let leftArea : List ℕ → ℤ := fun O =>
    if hOne : O ≠ [] then
      (legSlice j (O.head hOne) (B * O.getLast hOne - 1)).sum
    else 0
  -- Key Area Formula 1: for any left block O (B * max O <= c),
  -- 2 * leftArea O = (B - 1) * (O.sum + (O.map (q / ·)).sum)!
  have hLeftArea_eq : ∀ O (hO : O ∈ Bs) (hOne : O ≠ []),
      B * O.getLast hOne ≤ c →
      2 * (legSlice j (O.head hOne) (B * O.getLast hOne - 1)).sum =
        ((B - 1 : ℕ) : ℤ) * ((O.sum : ℤ) + ((O.map (fun d => q / d)).sum : ℤ)) := by
    intro O hO hOne hBc
    set a := O.head hOne
    set b := O.getLast hOne
    have ha1 : 1 ≤ a := Nat.pos_of_dvd_of_pos (hBs_odd O hO a (List.head_mem hOne)).2 (by omega)
    have hb1 : 1 ≤ b := Nat.pos_of_dvd_of_pos (hBs_odd O hO b (List.getLast_mem hOne)).2 (by omega)
    have hab : a ≤ b := (hO_bounds O hO hOne a (List.head_mem hOne)).2
    have ha_le_Bb1 : a ≤ B * b - 1 := by
      have : a + 1 ≤ B * b := by nlinarith only [hab, hB2, hb1]
      omega
    -- Show W_{a - 1} = 0 and W_{B * b} = 0!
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
            · have hgt := hBs_gap_order L1 L2 O O' (by simpa [List.append_assoc] using hBs_eq) h2'
              have hle_a : O'.head hO'ne ≤ a := by omega
              nlinarith only [hgt, hle_a, hab, hB2]
        rcases List.append_of_mem hO'_in with ⟨L1a, L1b, hL1eq⟩
        have hgt := hBs_gap_order L1a (L1b ++ O :: L2) O' O (by rw [hBs_eq, hL1eq]; simp [List.append_assoc]) (by simp)
        omega
    have hWBb : srsLegWidth j (B * b) = 0 := by
      apply hW_zero_gap (B * b) hBc
      intro O' hO' hO'ne hhead_le
      rw [hBs_eq] at hO'
      rcases List.mem_append.mp hO' with h1 | h2
      · rcases List.append_of_mem h1 with ⟨L1a, L1b, hL1eq⟩
        have hgt := hBs_gap_order L1a (L1b ++ O :: L2) O' O (by rw [hBs_eq, hL1eq]; simp [List.append_assoc]) (by simp)
        omega
      · rcases List.mem_cons.mp h2 with rfl | h2'
        · exact le_rfl
        · have hgt : B * b < O'.head hO'ne := hBs_gap_order L1 L2 O O' (by simpa [List.append_assoc] using hBs_eq) h2'
          omega
    -- Extend sum from [a, B*b - 1] to [a, B*b] (since W_{B*b} = 0!)
    rw [legSlice_sum hj ha1 (by omega)]
    have hext : ∑ t ∈ Finset.Icc a (B * b - 1), ((srsLegTail j t - srsLegTail j (t + 1) : ℕ) : ℤ) * srsLegWidth j t =
        ∑ t ∈ Finset.Icc a (B * b), ((srsLegTail j t - srsLegTail j (t + 1) : ℕ) : ℤ) * srsLegWidth j t := by
      have hIcc : Finset.Icc a (B * b) = insert (B * b) (Finset.Icc a (B * b - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hWBb, mul_zero, zero_add]
    rw [hext, sum_by_parts_legs hj ha1 (by omega) hBc, hWa_prev, hWBb, mul_zero, mul_zero, sub_zero, zero_add,
      sum_tail_mul_width_step hq hjeq ha1 hBc]
    -- Both filtered divisor sets equal O.toFinset!
    have hset1 : q.divisors.filter (fun d => a ≤ d ∧ d ≤ B * b) = O.toFinset := by
      ext d
      simp only [Finset.mem_filter, List.mem_toFinset]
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
        exact ⟨Nat.mem_divisors.mpr ⟨(hBs_odd O hO d hdO).2, hq0⟩, hbO.1, by nlinarith only [hbO.2, hB2]⟩
    have hset2 : q.divisors.filter (fun d => a ≤ B * d ∧ B * d ≤ B * b) = O.toFinset := by
      ext d
      simp only [Finset.mem_filter, List.mem_toFinset]
      constructor
      · rintro ⟨hdq, haBd, hBdBb⟩
        have hd_le_b : d ≤ b := Nat.le_of_mul_le_mul_left hBdBb (by omega)
        have hd_mem : d ∈ Bs.flatten := by rw [hBs_flat, mem_sortedDivisors hq1]; exact hdq
        rcases List.mem_flatten.mp hd_mem with ⟨O', hO', hdO'⟩
        have hO'ne := hBs_ne O' hO'
        have hb' := hO_bounds O' hO' hO'ne d hdO'
        rw [hBs_eq] at hO'
        rcases List.mem_append.mp hO' with h1 | h2
        · rcases List.append_of_mem h1 with ⟨L1a, L1b, hL1eq⟩
          have hgt := hBs_gap_order L1a (L1b ++ O :: L2) O' O (by rw [hBs_eq, hL1eq]; simp [List.append_assoc]) (by simp)
          have : B * d ≤ B * O'.getLast hO'ne := Nat.mul_le_mul_left B hb'.2
          omega
        · rcases List.mem_cons.mp h2 with rfl | h2'
          · exact hdO'
          · have hgt := hBs_gap_order L1 L2 O O' (by simpa [List.append_assoc] using hBs_eq) h2'
            nlinarith only [hgt, hb'.1, hd_le_b, hB2]
      · intro hdO
        have hbO := hO_bounds O hO hOne d hdO
        exact ⟨Nat.mem_divisors.mpr ⟨(hBs_odd O hO d hdO).2, hq0⟩,
          by nlinarith only [hbO.1, hB2], Nat.mul_le_mul_left B hbO.2⟩
    rw [hset1, hset2, ← Finset.sum_sub_distrib, Finset.mul_sum]
    have hsum_eq : ∑ d ∈ O.toFinset, 2 * ((srsLegTail j d : ℤ) - (srsLegTail j (B * d) : ℤ)) =
        ∑ d ∈ O.toFinset, ((B - 1 : ℕ) : ℤ) * ((d : ℤ) + (q / d : ℤ)) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdO : d ∈ O := List.mem_toFinset.mp hd
      have hbO := hO_bounds O hO hOne d hdO
      have hBdc : B * d ≤ c := le_trans (Nat.mul_le_mul_left B hbO.2) hBc
      exact two_mul_tail_sub hq hjeq (hBs_odd O hO d hdO).2 hBdc
    rw [hsum_eq, ← Finset.mul_sum, Finset.sum_add_distrib]
    congr 1
    have h1 : ∑ d ∈ O.toFinset, (d : ℤ) = (O.sum : ℤ) := by
      rw [list_sum_eq_toFinset_sum O (hBs_nodup O hO)]; push_cast; rfl

    have hsum_map : ∀ (L : List ℕ) (f : ℕ → ℕ), L.Nodup →
        ((L.map f).sum : ℤ) = ∑ d ∈ L.toFinset, (f d : ℤ) := by
      intro L f
      induction L with
      | nil => intro _; simp
      | cons x xs ih =>
          intro hnd
          rcases List.nodup_cons.mp hnd with ⟨hx, hxs⟩
          simp only [List.map_cons, List.sum_cons, List.toFinset_cons, Nat.cast_add]
          rw [Finset.sum_insert (by simp [hx]), ih hxs]
    have h2 : ∑ d ∈ O.toFinset, (q / d : ℤ) = ((O.map (fun d => q / d)).sum : ℤ) :=
      (hsum_map O (fun d => q / d) (hBs_nodup O hO)).symm
    rw [h1, h2]
  -- Helper: self-conjugacy + area formula for any central block O (O.head <= c < B * O.getLast)
  have hMidBlock_spec : ∀ O (hO : O ∈ Bs) (hOne : O ≠ []),
      O.head hOne ≤ c → c < B * O.getLast hOne →
      (O.map (fun d => q / d)).reverse = O ∧
      2 * (legSlice j (O.head hOne) c).sum - srsLegWidth j c =
        ((B - 1 : ℕ) : ℤ) * (O.sum : ℤ) := by
    intro O hO hOne ha_le hc_lt
    set a := O.head hOne
    set b := O.getLast hOne
    have ha1 : 1 ≤ a := Nat.pos_of_dvd_of_pos (hBs_odd O hO a (List.head_mem hOne)).2 (by omega)
    have hb1 : 1 ≤ b := Nat.pos_of_dvd_of_pos (hBs_odd O hO b (List.getLast_mem hOne)).2 (by omega)
    rcases List.append_of_mem hO with ⟨L1, L2, hBs_eq⟩
    -- 1. Self-conjugacy of O: O' = (O.map (q / ·)).reverse equals O!
    set O' := (O.map (fun d => q / d)).reverse
    have hO'_mem : O' ∈ Bs := by
      rw [← hconj]
      exact List.mem_reverse.mpr (List.mem_map.mpr ⟨O, hO, rfl⟩)
    have hO'_ne : O' ≠ [] := hBs_ne O' hO'_mem
    -- Find d ∈ O with d <= c < B * d
    have hfind : ∀ (L : List ℕ), L.Pairwise (· < ·) → IsBlockDense B L →
        ∀ (hL : L ≠ []), L.head hL ≤ c → c < B * L.getLast hL →
        ∃ d ∈ L, d ≤ c ∧ c < B * d := by
      intro L
      induction L with
      | nil => intro _ _ hL; exact absurd rfl hL
      | cons x rest ih =>
          intro hpw hbd _ hhead hlast
          cases rest with
          | nil => exact ⟨x, by simp, by simpa using hhead, by simpa using hlast⟩
          | cons y rest' =>
              by_cases hyc : y ≤ c
              · rcases ih (List.pairwise_cons.mp hpw).2 hbd.2 (by simp) (by simpa using hyc)
                  (by simpa [List.getLast_cons (by simp : y :: rest' ≠ [])] using hlast) with ⟨d, hd, h1, h2⟩
                exact ⟨d, List.mem_cons_of_mem x hd, h1, h2⟩
              · exact ⟨x, by simp, by simpa using hhead, by have := hbd.1; omega⟩
    rcases hfind O (hBs_pw O hO) (hBs_bd O hO) hOne ha_le hc_lt with ⟨d0, hd0O, hd0_le, hc_lt_Bd0⟩
    have hd0_dvd : d0 ∣ q := (hBs_odd O hO d0 hd0O).2
    have he0_mem_q : q / d0 ∈ q.divisors :=
      Nat.mem_divisors.mpr ⟨⟨d0, by rw [mul_comm, Nat.mul_div_cancel' hd0_dvd]⟩, hq0⟩
    have he0_le_c : q / d0 ≤ c := by
      by_contra hgt
      have := (hBd_le_c_iff d0 (Nat.mem_divisors.mpr ⟨hd0_dvd, hq0⟩)).mpr (by omega)
      omega
    have hc_lt_Be0 : c < B * (q / d0) := by
      by_contra hle
      have hgt := (hBd_le_c_iff (q / d0) he0_mem_q).mp (by omega)
      rw [Nat.div_div_self hd0_dvd hq0] at hgt
      omega
    have he0_in_O' : q / d0 ∈ O' := List.mem_reverse.mpr (List.mem_map.mpr ⟨d0, hd0O, rfl⟩)
    have hO'_eq : O' = O := by
      rw [hBs_eq] at hO'_mem
      rcases List.mem_append.mp hO'_mem with h1 | h2
      · exfalso
        rcases List.append_of_mem h1 with ⟨L1a, L1b, hL1eq⟩
        have hgt := hBs_gap_order L1a (L1b ++ O :: L2) O' O (by rw [hBs_eq, hL1eq]; simp [List.append_assoc]) (by simp)
        have he0_le_last := (hO_bounds O' (by rw [hBs_eq]; exact List.mem_append_left _ h1) hO'_ne _ he0_in_O').2
        have hd0_ge_head := (hO_bounds O hO hOne _ hd0O).1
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
            · have hgt := hBs_gap_order L1 L2 O O2 (by simpa [List.append_assoc] using hBs_eq) h2'
              have hab : a ≤ b := (hO_bounds O hO hOne a (List.head_mem hOne)).2
              have hle_a : O2.head hO2ne ≤ a := by omega
              nlinarith only [hgt, hle_a, hab, hB2]
        rcases List.append_of_mem hO2_in with ⟨L1a, L1b, hL1eq⟩
        have hgt := hBs_gap_order L1a (L1b ++ O :: L2) O2 O (by rw [hBs_eq, hL1eq]; simp [List.append_assoc]) (by simp)
        omega
    -- 3. Apply summation by parts on [a, c]
    have hleg_eq : (legSlice j a c).sum =
        (∑ d ∈ O.toFinset.filter (· ≤ c), (srsLegTail j d : ℤ)) -
        (∑ d ∈ O.toFinset.filter (fun d => B * d ≤ c), (srsLegTail j (B * d) : ℤ)) := by
      rw [legSlice_sum hj ha1 le_rfl, sum_by_parts_legs hj ha1 ha_le le_rfl,
        hWa_prev, srsLegTail_succ_rowLen hj, Nat.cast_zero, mul_zero, zero_mul, sub_zero, zero_add,
        sum_tail_mul_width_step hq hjeq ha1 le_rfl]
      have hset1 : q.divisors.filter (fun d => a ≤ d ∧ d ≤ c) = O.toFinset.filter (· ≤ c) := by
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
      have hset2 : q.divisors.filter (fun d => a ≤ B * d ∧ B * d ≤ c) =
          O.toFinset.filter (fun d => B * d ≤ c) := by
        ext d; simp only [Finset.mem_filter, List.mem_toFinset]
        constructor
        · rintro ⟨hdq, haBd, hBdc⟩
          have hd_mem : d ∈ Bs.flatten := by rw [hBs_flat, mem_sortedDivisors hq1]; exact hdq
          rcases List.mem_flatten.mp hd_mem with ⟨O2, hO2, hdO2⟩
          have hO2ne := hBs_ne O2 hO2
          have hb2 := hO_bounds O2 hO2 hO2ne d hdO2
          rw [hBs_eq] at hO2
          rcases List.mem_append.mp hO2 with h1 | h2
          · rcases List.append_of_mem h1 with ⟨L1a, L1b, hL1eq⟩
            have hgt := hBs_gap_order L1a (L1b ++ O :: L2) O2 O (by rw [hBs_eq, hL1eq]; simp [List.append_assoc]) (by simp)
            have : B * d ≤ B * O2.getLast hO2ne := Nat.mul_le_mul_left B hb2.2
            omega
          · rcases List.mem_cons.mp h2 with rfl | h2'
            · exact ⟨hdO2, hBdc⟩
            · have hgt := hBs_gap_order L1 L2 O O2 (by simpa [List.append_assoc] using hBs_eq) h2'
              nlinarith only [hgt, hb2.1, hBdc, hc_lt, hB2]
        · rintro ⟨hdO, hBdc⟩
          exact ⟨Nat.mem_divisors.mpr ⟨(hBs_odd O hO d hdO).2, hq0⟩,
            by have := (hO_bounds O hO hOne d hdO).1; nlinarith only [this, hB2], hBdc⟩
      rw [hset1, hset2]
    -- 4. Express W_c as (O.toFinset.filter (fun d => d ≤ c ∧ c < B * d)).card
    have hWc_eq : srsLegWidth j c =
        ((O.toFinset.filter (fun d => d ≤ c ∧ c < B * d)).card : ℤ) := by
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
    -- 5. Partition O.toFinset into S_small (B*d <= c), S_mid (d <= c < B*d), S_large (c < d)!
    set S_small := O.toFinset.filter (fun d => B * d ≤ c)
    set S_mid := O.toFinset.filter (fun d => d ≤ c ∧ c < B * d)
    set S_large := O.toFinset.filter (fun d => c < d)
    have hdisj_sm : Disjoint S_small S_mid := by
      rw [Finset.disjoint_filter]; intro d _ h1 h2; omega
    have hunion_sm : S_small ∪ S_mid = O.toFinset.filter (· ≤ c) := by
      ext d; simp only [S_small, S_mid, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2, _⟩)
        · exact ⟨h1, by nlinarith only [hB2, h2]⟩
        · exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        by_cases hB : B * d ≤ c
        · exact Or.inl ⟨h1, hB⟩
        · exact Or.inr ⟨h1, h2, by omega⟩
    have hdisj_sml : Disjoint (S_small ∪ S_mid) S_large := by
      rw [hunion_sm, Finset.disjoint_filter]; intro d _ h1 h2; omega
    have hunion_all : (S_small ∪ S_mid) ∪ S_large = O.toFinset := by
      rw [hunion_sm]; ext d; simp only [S_large, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hle : d ≤ c; exact Or.inl ⟨h, hle⟩; exact Or.inr ⟨h, by omega⟩
    -- Self-conjugacy gives d ∈ O -> q / d ∈ O
    have hO_conj_mem : ∀ d ∈ O, q / d ∈ O := by
      intro d hd
      rw [← hO'_eq]
      exact List.mem_reverse.mpr (List.mem_map.mpr ⟨d, hd, rfl⟩)
    -- Evaluate 2 * (legSlice j a c).sum - W_c
    refine ⟨hO'_eq, ?_⟩
    rw [hleg_eq, hWc_eq, ← hunion_sm, Finset.sum_union hdisj_sm]
    have hcard_sum : (S_mid.card : ℤ) = ∑ _ ∈ S_mid, (1 : ℤ) := by simp
    have hsplit :
        2 * ((∑ d ∈ S_small, (srsLegTail j d : ℤ)) + (∑ d ∈ S_mid, (srsLegTail j d : ℤ)) -
          ∑ d ∈ S_small, (srsLegTail j (B * d) : ℤ)) - (S_mid.card : ℤ) =
        (∑ d ∈ S_small, 2 * ((srsLegTail j d : ℤ) - (srsLegTail j (B * d) : ℤ))) +
        (∑ d ∈ S_mid, (2 * (srsLegTail j d : ℤ) - 1)) := by
      rw [hcard_sum]
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    rw [hsplit]
    have hpart_small :
        ∑ d ∈ S_small, 2 * ((srsLegTail j d : ℤ) - (srsLegTail j (B * d) : ℤ)) =
          ((B - 1 : ℕ) : ℤ) * ((∑ d ∈ S_small, (d : ℤ)) + (∑ d ∈ S_large, (d : ℤ))) := by
      have h1 : ∑ d ∈ S_small, 2 * ((srsLegTail j d : ℤ) - (srsLegTail j (B * d) : ℤ)) =
          ∑ d ∈ S_small, ((B - 1 : ℕ) : ℤ) * ((d : ℤ) + (q / d : ℤ)) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd_f := Finset.mem_filter.mp hd
        have hdO := List.mem_toFinset.mp hd_f.1
        exact two_mul_tail_sub hq hjeq (hBs_odd O hO d hdO).2 hd_f.2
      rw [h1, ← Finset.mul_sum, Finset.sum_add_distrib]
      congr 2
      -- Bijection d ↦ q / d from S_small to S_large
      refine Finset.sum_bij (fun d _ => q / d) ?_ ?_ ?_ ?_
      · intro d hd
        have hd_f := Finset.mem_filter.mp hd
        have hdO := List.mem_toFinset.mp hd_f.1
        have hdq := (hBs_odd O hO d hdO).2
        have hgt := (hBd_le_c_iff d (Nat.mem_divisors.mpr ⟨hdq, hq0⟩)).mp hd_f.2
        exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hO_conj_mem d hdO), hgt⟩
      · intro d1 hd1 d2 hd2 hEq
        have h1d := (hBs_odd O hO d1 (List.mem_toFinset.mp (Finset.mem_filter.mp hd1).1)).2
        have h2d := (hBs_odd O hO d2 (List.mem_toFinset.mp (Finset.mem_filter.mp hd2).1)).2
        have hm1 := Nat.mul_div_cancel' h1d
        have hm2 := Nat.mul_div_cancel' h2d
        have hpos : 0 < q / d1 := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hm1; omega
        exact Nat.eq_of_mul_eq_mul_right hpos (by rw [hm1, hEq, hm2])
      · intro e he
        have he_f := Finset.mem_filter.mp he
        have heO := List.mem_toFinset.mp he_f.1
        have heq := (hBs_odd O hO e heO).2
        have hd_mem_O : q / e ∈ O := hO_conj_mem e heO
        have hd_dvd : (q / e) ∣ q := (hBs_odd O hO (q / e) hd_mem_O).2
        have hBd_le : B * (q / e) ≤ c := by
          rw [hBd_le_c_iff (q / e) (Nat.mem_divisors.mpr ⟨hd_dvd, hq0⟩), Nat.div_div_self heq hq0]
          exact he_f.2
        exact ⟨q / e, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hd_mem_O, hBd_le⟩,
          Nat.div_div_self heq hq0⟩
      · intro _ _; rfl
    have hpart_mid :
        ∑ d ∈ S_mid, (2 * (srsLegTail j d : ℤ) - 1) =
          ((B - 1 : ℕ) : ℤ) * (∑ d ∈ S_mid, (d : ℤ)) := by
      have h1 : ∑ d ∈ S_mid, (2 * (srsLegTail j d : ℤ) - 1) =
          (∑ d ∈ S_mid, (B : ℤ) * (q / d : ℤ)) - (∑ d ∈ S_mid, (d : ℤ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd_f := Finset.mem_filter.mp hd
        have hdO := List.mem_toFinset.mp hd_f.1
        exact two_mul_tail_odd_sub_one hq hjeq (hBs_odd O hO d hdO).2 hd_f.2.1
      have hbij_mid : ∑ d ∈ S_mid, (q / d : ℤ) = ∑ d ∈ S_mid, (d : ℤ) := by
        refine Finset.sum_bij (fun d _ => q / d) ?_ ?_ ?_ ?_
        · intro d hd
          have hd_f := Finset.mem_filter.mp hd
          have hdO := List.mem_toFinset.mp hd_f.1
          have hdq := (hBs_odd O hO d hdO).2
          have heO := hO_conj_mem d hdO
          have heq := (hBs_odd O hO (q / d) heO).2
          have he_le : q / d ≤ c := by
            by_contra hgt
            have := (hBd_le_c_iff d (Nat.mem_divisors.mpr ⟨hdq, hq0⟩)).mpr (by omega)
            omega
          have hc_lt_Be : c < B * (q / d) := by
            by_contra hle
            have hgt := (hBd_le_c_iff (q / d) (Nat.mem_divisors.mpr ⟨heq, hq0⟩)).mp (by omega)
            rw [Nat.div_div_self hdq hq0] at hgt
            omega
          exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr heO, he_le, hc_lt_Be⟩
        · intro d1 hd1 d2 hd2 hEq
          have h1d := (hBs_odd O hO d1 (List.mem_toFinset.mp (Finset.mem_filter.mp hd1).1)).2
          have h2d := (hBs_odd O hO d2 (List.mem_toFinset.mp (Finset.mem_filter.mp hd2).1)).2
          have hm1 := Nat.mul_div_cancel' h1d
          have hm2 := Nat.mul_div_cancel' h2d
          have hpos : 0 < q / d1 := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hm1; omega
          exact Nat.eq_of_mul_eq_mul_right hpos (by rw [hm1, hEq, hm2])
        · intro e he
          have he_f := Finset.mem_filter.mp he
          have heO := List.mem_toFinset.mp he_f.1
          have heq := (hBs_odd O hO e heO).2
          have hdO := hO_conj_mem e heO
          have hdq := (hBs_odd O hO (q / e) hdO).2
          have hd_le : q / e ≤ c := by
            by_contra hgt
            have := (hBd_le_c_iff e (Nat.mem_divisors.mpr ⟨heq, hq0⟩)).mpr (by omega)
            omega
          have hc_lt_Bd : c < B * (q / e) := by
            by_contra hle
            have hgt := (hBd_le_c_iff (q / e) (Nat.mem_divisors.mpr ⟨hdq, hq0⟩)).mp (by omega)
            rw [Nat.div_div_self heq hq0] at hgt
            omega
          exact ⟨q / e, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hdO, hd_le, hc_lt_Bd⟩,
            Nat.div_div_self heq hq0⟩
        · intro _ _; rfl
      rw [h1, ← Finset.mul_sum, hbij_mid]
      have hB1 : 1 ≤ B := by omega
      rw [Nat.cast_sub hB1, Nat.cast_one]
      ring
    rw [hpart_small, hpart_mid]
    have hO_sum_fin : (O.sum : ℤ) = ∑ d ∈ O.toFinset, (d : ℤ) := by
      rw [list_sum_eq_toFinset_sum O (hBs_nodup O hO)]; push_cast; rfl
    rw [hO_sum_fin, ← hunion_all, Finset.sum_union hdisj_sml, Finset.sum_union hdisj_sm]
    ring
  -- Now evaluate posRunSumsAux 0 (legSlice j u v) on ANY prefix of left blocks!
  -- General lemma: given L ⊆ Bs (all left blocks) such that blocks in L are ordered with B-gaps
  -- and lie inside [u, v] (with all other blocks of Bs outside [u, v]):
  have hposRuns_left : ∀ (L : List (List ℕ)) (u v : ℕ)
      (hmem : ∀ O ∈ L, O ∈ Bs), HasBlockGaps B L →
      1 ≤ u → u ≤ v + 1 → v ≤ c →
      (∀ O (hO : O ∈ L), u ≤ O.head (hBs_ne O (hmem O hO)) ∧
        B * O.getLast (hBs_ne O (hmem O hO)) ≤ v) →
      (∀ O (hO : O ∈ Bs), O ∉ L →
        B * O.getLast (hBs_ne O hO) < u ∨ v < O.head (hBs_ne O hO)) →
      posRunSumsAux 0 (legSlice j u v) = L.map leftArea := by
    intro L
    induction L with
    | nil =>
        intro u v _ _ hu huv hvc _ hout
        simp only [List.map_nil]
        apply posRunSumsAux_all_zero
        intro x hx
        rcases (mem_legSlice_iff hj hu hvc x).mp hx with ⟨t, hut, htv, rfl⟩
        apply hW_zero_gap t (le_trans htv hvc)
        intro O hO hOne hhead_le
        rcases hout O hO (by simp) with hlt | hgt
        · omega
        · omega
    | cons O rest ih =>
        intro u v hmem hbg hu huv hvc hin hout
        have hO : O ∈ Bs := hmem O (by simp)
        have hOne : O ≠ [] := hBs_ne O hO
        set a := O.head hOne
        set b := O.getLast hOne
        have ha_in : u ≤ a := (hin O (by simp)).1
        have hBb_in : B * b ≤ v := (hin O (by simp)).2
        have ha1 : 1 ≤ a := Nat.pos_of_dvd_of_pos (hBs_odd O hO a (List.head_mem hOne)).2 (by omega)
        have hb1 : 1 ≤ b := Nat.pos_of_dvd_of_pos (hBs_odd O hO b (List.getLast_mem hOne)).2 (by omega)
        have hab : a ≤ b := (hO_bounds O hO hOne a (List.head_mem hOne)).2
        have ha_add1_Bb : a + 1 ≤ B * b := by nlinarith only [hab, hB2, hb1]
        have ha_lt_Bb : a ≤ B * b - 1 := by omega
        have hBb_le_c : B * b ≤ c := le_trans hBb_in hvc
        -- Split legSlice j u v = legSlice j u (a - 1) ++ legSlice j a (B*b - 1) ++ legSlice j (B*b) v!
        have hsplit1 : legSlice j u v = legSlice j u (a - 1) ++ legSlice j a v := by
          have := legSlice_append (j := j) (u := u) (m := a - 1) (v := v) (by omega) (by omega)
          rwa [show a - 1 + 1 = a by omega] at this
        have hsplit2 : legSlice j a v = legSlice j a (B * b - 1) ++ legSlice j (B * b) v := by
          have := legSlice_append (j := j) (u := a) (m := B * b - 1) (v := v) (by omega) (by omega)
          rwa [show B * b - 1 + 1 = B * b by omega] at this
        -- 1. legSlice j u (a - 1) is all zeros
        have hZ1 : ∀ x ∈ legSlice j u (a - 1), x = 0 := by
          intro x hx
          rcases (mem_legSlice_iff hj hu (by omega) x).mp hx with ⟨t, hut, hta, rfl⟩
          apply hW_zero_gap t (by omega)
          intro O' hO' hO'ne hhead_le
          by_cases hO'L : O' ∈ O :: rest
          · rcases List.mem_cons.mp hO'L with rfl | hO'rest
            · omega
            · -- Chain gap from O to O' in rest!
              have hgt : B * b < O'.head hO'ne := hchain O rest hmem hbg O' hO'rest
              have hle_a : O'.head hO'ne ≤ a := by omega
              nlinarith only [hgt, hle_a, hab, hB2]
          · rcases hout O' hO' hO'L with hlt | hgt
            · omega
            · omega
        -- 2. legSlice j a (B*b - 1) is nonempty and all > 0
        have hP_ne : legSlice j a (B * b - 1) ≠ [] := legSlice_ne_nil hj ha1 ha_lt_Bb (by omega)
        have hP_pos : ∀ x ∈ legSlice j a (B * b - 1), 0 < x := by
          intro x hx
          rcases (mem_legSlice_iff hj ha1 (by omega) x).mp hx with ⟨t, hat, htb, rfl⟩
          exact hW_pos_in_block O hO hOne t hat (show t < B * b by omega) (by omega)
        -- 3. legSlice j (B*b) v starts with W_{B*b} = 0!
        have hTail_ne : legSlice j (B * b) v ≠ [] := legSlice_ne_nil hj (by omega) hBb_in hvc
        have hWBb0 : srsLegWidth j (B * b) = 0 := by
          apply hW_zero_gap (B * b) hBb_le_c
          intro O' hO' hO'ne hhead_le
          by_cases hO'L : O' ∈ O :: rest
          · rcases List.mem_cons.mp hO'L with rfl | hO'rest
            · exact le_rfl
            · have hgt : B * b < O'.head hO'ne := hchain O rest hmem hbg O' hO'rest
              omega
          · rcases hout O' hO' hO'L with hlt | hgt
            · omega
            · omega
        have hTail_head0 : ∃ tl, legSlice j (B * b) v = 0 :: tl := by
          obtain ⟨hd, tl, hEq⟩ := List.exists_cons_of_ne_nil hTail_ne
          have hhd : hd = 0 := by
            have := legSlice_head hj (show 1 ≤ B * b by omega) hBb_in hvc
            rw [hWBb0] at this
            simpa [hEq] using this
          exact ⟨tl, by rw [hEq, hhd]⟩
        -- Combine all 3 pieces!
        have hpos_app_zero : ∀ (z l : List ℤ), (∀ x ∈ z, x = 0) →
            posRunSumsAux 0 (z ++ l) = posRunSumsAux 0 l := by
          intro z l hz
          induction z with
          | nil => rfl
          | cons y ys ihz =>
              have hy : y = 0 := hz y (by simp)
              simp only [List.cons_append, posRunSumsAux, hy, lt_irrefl, ↓reduceIte, List.nil_append]
              exact ihz (fun w hw => hz w (List.mem_cons_of_mem y hw))
        rw [hsplit1, hpos_app_zero _ _ hZ1, hsplit2,
          posRunSumsAux_append_of_head_zero _ _ 0 (Or.inr hTail_head0),
          posRunSumsAux_all_pos _ 0 hP_ne le_rfl hP_pos]
        -- Note legSlice j (B*b) v = legSlice j (B*b) (B*b) ++ legSlice j (B*b + 1) v, first piece all 0
        have hsplit3 : legSlice j (B * b) v = legSlice j (B * b) (B * b) ++ legSlice j (B * b + 1) v :=
          legSlice_append (by omega) hBb_in
        have hZ3 : ∀ x ∈ legSlice j (B * b) (B * b), x = 0 := by
          intro x hx
          rcases (mem_legSlice_iff hj (by omega) hBb_le_c x).mp hx with ⟨t, h1, h2, rfl⟩
          have : t = B * b := by omega
          rw [this, hWBb0]
        rw [hsplit3, hpos_app_zero _ _ hZ3]
        -- Apply IH to rest on [B*b + 1, v]
        have hbg_rest : HasBlockGaps B rest := by cases rest <;> [trivial; exact hbg.2]
        have hrest_in : ∀ O' (hO' : O' ∈ rest),
            B * b + 1 ≤ O'.head (hBs_ne O' (hmem O' (List.mem_cons_of_mem O hO'))) ∧
            B * O'.getLast (hBs_ne O' (hmem O' (List.mem_cons_of_mem O hO'))) ≤ v := by
          intro O' hO'
          refine ⟨?_, (hin O' (List.mem_cons_of_mem O hO')).2⟩
          have hgt : B * b < O'.head (hBs_ne O' (hmem O' (List.mem_cons_of_mem O hO'))) :=
            hchain O rest hmem hbg O' hO'
          omega
        have hrest_out : ∀ O' (hO' : O' ∈ Bs), O' ∉ rest →
            B * O'.getLast (hBs_ne O' hO') < B * b + 1 ∨ v < O'.head (hBs_ne O' hO') := by
          intro O' hO' hnot
          by_cases hEqO : O' = O
          · subst hEqO; left; change B * b < B * b + 1; omega
          · have hnot' : O' ∉ O :: rest := by simp [hEqO, hnot]
            rcases hout O' hO' hnot' with hlt | hgt
            · left; omega
            · right; exact hgt
        rw [ih (B * b + 1) v (fun O' hO' => hmem O' (List.mem_cons_of_mem O hO')) hbg_rest
          (by omega) (by omega) hvc hrest_in hrest_out]
        simp only [List.map_cons, List.singleton_append, zero_add]
        congr 1
        dsimp only [leftArea]
        rw [dif_pos hOne]
  -- Now partition Bs into leftBs, midOpt, rightBs!
  set leftBs := Bs.filter (fun O => decide (∀ h : O ≠ [], B * O.getLast h ≤ c))
  set midBs := Bs.filter (fun O => decide (∀ h : O ≠ [], O.head h ≤ c ∧ c < B * O.getLast h))
  set rightBs := Bs.filter (fun O => decide (∀ h : O ≠ [], c < O.head h))
  -- Show Bs = leftBs ++ midBs ++ rightBs (since Bs is ordered by B-gaps!)
  have hBs_partition : Bs = leftBs ++ midBs ++ rightBs := by
    -- Helper: filter preserves order; if P1, P2, P3 partition elements monotonically in a list, L = f1 ++ f2 ++ f3!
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
            simp [List.filter_cons, h1, h2, h3, hf1, ← this]
          · have hf1 : xs.filter p1 = [] := by
              rw [List.filter_eq_nil_iff]
              intro y hy; have := ((hpw'.1 y hy).2 h3).1; simp [this]
            have hf2 : xs.filter p2 = [] := by
              rw [List.filter_eq_nil_iff]
              intro y hy; have := ((hpw'.1 y hy).2 h3).2; simp [this]
            have : xs = xs.filter p3 := by simpa [hf1, hf2] using ih_eq
            simp [List.filter_cons, h1, h2, h3, hf1, hf2, ← this]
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
    · -- Pairwise monotonicity follows from hBs_gap_order!
      have hpw_gen : ∀ (L : List (List ℕ)), (∀ O ∈ L, O ∈ Bs) → HasBlockGaps B L →
          L.Pairwise (fun O1 O2 =>
            (decide (∀ h : O1 ≠ [], O1.head h ≤ c ∧ c < B * O1.getLast h) = true →
              decide (∀ h : O2 ≠ [], B * O2.getLast h ≤ c) = false) ∧
            (decide (∀ h : O1 ≠ [], c < O1.head h) = true →
              decide (∀ h : O2 ≠ [], B * O2.getLast h ≤ c) = false ∧
              decide (∀ h : O2 ≠ [], O2.head h ≤ c ∧ c < B * O2.getLast h) = false)) := by
        intro L
        induction L with
        | nil => intro _ _; simp
        | cons O1 rest ih =>
            intro hm hbgL
            rw [List.pairwise_cons]
            refine ⟨?_, ?_⟩
            · intro O2 hO2
              have hO1 := hm O1 (by simp)
              have hO2B := hm O2 (List.mem_cons_of_mem _ hO2)
              have hO1ne := hBs_ne O1 hO1
              have hO2ne := hBs_ne O2 hO2B
              have hgt := hchain O1 rest hm hbgL O2 hO2
              have h1_le := (hO_bounds O1 hO1 hO1ne _ (List.head_mem hO1ne)).2
              have h2_le := (hO_bounds O2 hO2B hO2ne _ (List.head_mem hO2ne)).2
              constructor
              · intro hM
                simp only [decide_eq_true_eq] at hM
                simp only [decide_eq_false_iff_not, not_forall]
                have := (hM hO1ne).2
                exact ⟨hO2ne, by nlinarith only [this, hgt, h2_le, hB2]⟩
              · intro hR
                simp only [decide_eq_true_eq] at hR
                have := hR hO1ne
                constructor
                · simp only [decide_eq_false_iff_not, not_forall]
                  exact ⟨hO2ne, by nlinarith only [this, h1_le, hgt, h2_le, hB2]⟩
                · simp only [decide_eq_false_iff_not, not_forall]
                  exact ⟨hO2ne, fun ⟨h2a, _⟩ => by nlinarith only [this, h1_le, hgt, hB2, h2a]⟩
            · cases rest with
              | nil => simp
              | cons O2 rest' =>
                  exact ih (fun O hO => hm O (List.mem_cons_of_mem _ hO)) hbgL.2
      exact hpw_gen Bs (fun _ h => h) hBs_bg
  -- Show rightBs = (leftBs.map (fun O => (O.map (q / ·)).reverse)).reverse!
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
  -- Helper: nonnegativity of srsWidthsHalf j
  have hhalf_nn : ∀ x ∈ srsWidthsHalf j, 0 ≤ x := by
    intro x hx
    rw [← legSlice_eq_srsWidthsHalf hj] at hx
    rcases (mem_legSlice_iff hj le_rfl le_rfl x).mp hx with ⟨t, _, htc, rfl⟩
    exact srsLegWidth_nonneg hj (le_trans htc hc_le_2j)
  -- Helper: mapping (2 * ·) over leftBs.map leftArea and its reverse!
  have hmap_left : (leftBs.map leftArea).map (2 * ·) =
      leftBs.map (fun O => ((B - 1 : ℕ) : ℤ) * ((O.sum : ℤ) + ((O.map (fun d => q / d)).sum : ℤ))) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro O hO
    have hOB : O ∈ Bs := (List.mem_filter.mp hO).1
    have hOne := hBs_ne O hOB
    have hBc := (decide_eq_true_eq.mp (List.mem_filter.mp hO).2) hOne
    simp only [Function.comp_apply, leftArea, dif_pos hOne]
    exact hLeftArea_eq O hOB hOne hBc
  have hmap_right : ((leftBs.map leftArea).reverse).map (2 * ·) =
      rightBs.map (fun O => ((B - 1 : ℕ) : ℤ) * ((O.sum : ℤ) + ((O.map (fun d => q / d)).sum : ℤ))) := by
    rw [List.map_reverse, hmap_left, hright_eq, List.map_reverse, List.map_map]
    congr 1
    apply List.map_congr_left
    intro O hO
    have hOB : O ∈ Bs := (List.mem_filter.mp hO).1
    simp only [Function.comp_apply, List.sum_reverse, List.map_reverse]
    have hinv : (O.map (fun d => q / d)).map (fun d => q / d) = O := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id O]
      apply List.map_congr_left
      intro d hd
      exact Nat.div_div_self (hBs_odd O hOB d hd).2 hq0
    rw [hinv]; ring
  -- Now split on midBs = [] vs midBs = [O_mid]!
  cases hmid : midBs with
  | nil =>
      -- Every block in Bs is either in leftBs (B * max <= c) or in rightBs (c < min)!
      have hWc0 : srsLegWidth j c = 0 := by
        apply hW_zero_gap c le_rfl
        intro O hO hOne hhead_le
        have hmem_part : O ∈ leftBs ++ [] ++ rightBs := by rw [← hmid, ← hBs_partition]; exact hO
        simp only [List.append_nil, List.mem_append] at hmem_part
        rcases hmem_part with hL | hR
        · exact (decide_eq_true_eq.mp (List.mem_filter.mp hL).2) hOne
        · have := (decide_eq_true_eq.mp (List.mem_filter.mp hR).2) hOne; omega
      have hhalf_runs : posRunSumsAux 0 (srsWidthsHalf j) = leftBs.map leftArea := by
        rw [← legSlice_eq_srsWidthsHalf hj]
        apply hposRuns_left leftBs 1 c (fun O hO => (List.mem_filter.mp hO).1) hbg_left
          le_rfl (by omega) le_rfl
        · intro O hO
          have hOB := (List.mem_filter.mp hO).1
          have hOne := hBs_ne O hOB
          exact ⟨Nat.pos_of_dvd_of_pos (hBs_odd O hOB _ (List.head_mem hOne)).2 (by omega),
            (decide_eq_true_eq.mp (List.mem_filter.mp hO).2) hOne⟩
        · intro O hO hnot
          have hmem_part : O ∈ leftBs ++ [] ++ rightBs := by rw [← hmid, ← hBs_partition]; exact hO
          simp only [List.append_nil, List.mem_append] at hmem_part
          rcases hmem_part with hL | hR
          · exact absurd hL hnot
          · right; exact (decide_eq_true_eq.mp (List.mem_filter.mp hR).2) (hBs_ne O hO)
      -- Since srsWidthsHalf j ends with W_c = 0, srsWidthsFull j = h ++ h.reverse.tail splits at 0!
      have hne_half : srsWidthsHalf j ≠ [] := by
        rw [← legSlice_eq_srsWidthsHalf hj]; exact legSlice_ne_nil hj le_rfl hc1 le_rfl
      have hlast0 : (srsWidthsHalf j).getLast hne_half = 0 := by
        have hgl_eq : ∀ {l1 l2 : List ℤ} (h1 : l1 ≠ []) (h2 : l2 ≠ []), l1 = l2 → l1.getLast h1 = l2.getLast h2 := by
          rintro l1 _ h1 _ rfl; rfl
        rw [hgl_eq hne_half (legSlice_ne_nil hj le_rfl hc1 le_rfl) (legSlice_eq_srsWidthsHalf hj).symm,
          legSlice_getLast hj le_rfl hc1 le_rfl, hWc0]
      obtain ⟨h', hh'⟩ : ∃ h', srsWidthsHalf j = h' ++ [0] :=
        ⟨(srsWidthsHalf j).dropLast, by rw [← hlast0, List.dropLast_append_getLast hne_half]⟩
      have hparts_eq : srsPartsList j = leftBs.map leftArea ++ (leftBs.map leftArea).reverse := by
        unfold srsPartsList srsWidthsFull
        dsimp only
        have hrev_tail : (srsWidthsHalf j).reverse.tail = h'.reverse := by
          rw [hh', List.reverse_append, List.reverse_singleton, List.singleton_append, List.tail_cons]
        rw [hrev_tail, hh', List.append_assoc, List.singleton_append, posRunSumsAux_append_zero_sep]
        have hh'_runs : posRunSumsAux 0 h' = leftBs.map leftArea := by
          rw [← hhalf_runs, hh', posRunSumsAux_append_zero_sep]
          simp [posRunSumsAux]
        have hh'_nn : ∀ x ∈ h', 0 ≤ x := fun x hx => hhalf_nn x (by rw [hh']; simp [hx])
        rw [posRunSumsAux_reverse h' hh'_nn, hh'_runs]
      rw [hparts_eq, List.map_append, hmap_left, hmap_right]
      rw [hBs_partition, hmid, List.append_nil, List.map_append]
  | cons O_mid midRest =>
      have hmidRest_nil : midRest = [] := by
        cases midRest with
        | nil => rfl
        | cons x xs =>
            rw [hmid] at hmid_len
            simp only [List.length_cons] at hmid_len
            omega
      subst hmidRest_nil
      have hOmid_in : O_mid ∈ midBs := by rw [hmid]; simp
      have hOmidB : O_mid ∈ Bs := (List.mem_filter.mp hOmid_in).1
      have hOmid_ne : O_mid ≠ [] := hBs_ne O_mid hOmidB
      have hOmid_cond := (decide_eq_true_eq.mp (List.mem_filter.mp hOmid_in).2) hOmid_ne
      set a_mid := O_mid.head hOmid_ne
      have ha_mid1 : 1 ≤ a_mid :=
        Nat.pos_of_dvd_of_pos (hBs_odd O_mid hOmidB a_mid (List.head_mem hOmid_ne)).2 (by omega)
      rcases hMidBlock_spec O_mid hOmidB hOmid_ne hOmid_cond.1 hOmid_cond.2 with ⟨hOmid_conj, hOmid_area⟩
      -- Split srsWidthsHalf j = A ++ P where A = legSlice j 1 (a_mid - 1), P = legSlice j a_mid c
      have hhalf_split : srsWidthsHalf j = legSlice j 1 (a_mid - 1) ++ legSlice j a_mid c := by
        rw [← legSlice_eq_srsWidthsHalf hj]
        have := legSlice_append (j := j) (u := 1) (m := a_mid - 1) (v := c) (by omega) (by omega)
        rwa [show a_mid - 1 + 1 = a_mid by omega] at this
      set A := legSlice j 1 (a_mid - 1)
      set P := legSlice j a_mid c
      have hP_ne : P ≠ [] := legSlice_ne_nil hj ha_mid1 hOmid_cond.1 le_rfl
      have hP_pos : ∀ x ∈ P, 0 < x := by
        intro x hx
        rcases (mem_legSlice_iff hj ha_mid1 le_rfl x).mp hx with ⟨t, hat, htc, rfl⟩
        exact hW_pos_in_block O_mid hOmidB hOmid_ne t hat (by omega) htc
      have hP_last : P.getLast hP_ne = srsLegWidth j c := legSlice_getLast hj ha_mid1 hOmid_cond.1 le_rfl
      -- Compute posRunSumsAux 0 A = leftBs.map leftArea!
      have hA_runs : posRunSumsAux 0 A = leftBs.map leftArea := by
        apply hposRuns_left leftBs 1 (a_mid - 1) (fun O hO => (List.mem_filter.mp hO).1) hbg_left
          le_rfl (by omega) (by omega)
        · intro O hO
          have hOB := (List.mem_filter.mp hO).1
          have hOne := hBs_ne O hOB
          refine ⟨Nat.pos_of_dvd_of_pos (hBs_odd O hOB _ (List.head_mem hOne)).2 (by omega), ?_⟩
          rcases List.append_of_mem hO with ⟨L1, L2, hLeq⟩
          have hBs_eq' : Bs = L1 ++ [O] ++ (L2 ++ [O_mid] ++ rightBs) := by
            rw [hBs_partition, hmid, hLeq]; simp [List.append_assoc]
          have hgt := hBs_gap_order L1 (L2 ++ [O_mid] ++ rightBs) O O_mid hBs_eq' (by simp)
          omega
        · intro O hO hnot
          have hmem_part : O ∈ leftBs ++ [O_mid] ++ rightBs := by rw [← hmid, ← hBs_partition]; exact hO
          simp only [List.mem_append, List.mem_singleton] at hmem_part
          rcases hmem_part with (hL | rfl) | hR
          · exact absurd hL hnot
          · right; omega
          · right; have := (decide_eq_true_eq.mp (List.mem_filter.mp hR).2) (hBs_ne O hO); omega
      -- Compute srsWidthsFull j = A ++ (P ++ P.reverse.tail) ++ A.reverse!
      have hfull_split : srsWidthsFull j = A ++ (P ++ P.reverse.tail) ++ A.reverse := by
        unfold srsWidthsFull
        rw [hhalf_split]
        dsimp only
        rw [List.reverse_append, List.tail_append_of_ne_nil (by simp [hP_ne])]
        simp [List.append_assoc]
      have hmid_run_ne : P ++ P.reverse.tail ≠ [] := List.append_ne_nil_of_left_ne_nil hP_ne _
      have hmid_run_pos : ∀ x ∈ P ++ P.reverse.tail, 0 < x := by
        intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact hP_pos x h1
        · exact hP_pos x (List.mem_reverse.mp (List.mem_of_mem_tail h2))
      have hmid_run_sum : (P ++ P.reverse.tail).sum = 2 * P.sum - srsLegWidth j c := by
        obtain ⟨P', hP'⟩ : ∃ P', P = P' ++ [srsLegWidth j c] :=
          ⟨P.dropLast, by rw [← hP_last, List.dropLast_append_getLast hP_ne]⟩
        have htail : P.reverse.tail = P'.reverse := by
          rw [hP', List.reverse_append, List.reverse_singleton, List.singleton_append, List.tail_cons]
        rw [List.sum_append, htail, List.sum_reverse, hP', List.sum_append, List.sum_singleton]
        ring
      have hA_nn : ∀ x ∈ A, 0 ≤ x := fun x hx => hhalf_nn x (by rw [hhalf_split]; simp [hx])
      have hparts_eq : srsPartsList j =
          leftBs.map leftArea ++ [2 * P.sum - srsLegWidth j c] ++ (leftBs.map leftArea).reverse := by
        unfold srsPartsList
        rw [hfull_split]
        by_cases hA_nil : A = []
        · rw [hA_nil, List.reverse_nil, List.nil_append, List.append_nil,
            posRunSumsAux_all_pos _ 0 hmid_run_ne le_rfl hmid_run_pos, zero_add, hmid_run_sum]
          have hLnil : leftBs.map leftArea = [] := by rw [← hA_runs, hA_nil]; rfl
          rw [hLnil]; simp
        · -- A is nonempty, so a_mid >= 2 and A ends with W_{a_mid - 1} = 0!
          have ha_mid2 : 2 ≤ a_mid := by
            by_contra hlt
            have : a_mid = 1 := by omega
            have hA0 : A = [] := by
              dsimp only [A]; unfold legSlice; rw [show a_mid - 1 + 1 - 1 = 0 by omega]; simp
            exact hA_nil hA0
          have hWa0 : srsLegWidth j (a_mid - 1) = 0 := by
            apply hW_zero_gap (a_mid - 1) (by omega)
            intro O hO hOne hhead_le
            have hmem_part : O ∈ leftBs ++ [O_mid] ++ rightBs := by rw [← hmid, ← hBs_partition]; exact hO
            simp only [List.mem_append, List.mem_singleton] at hmem_part
            rcases hmem_part with (hL | rfl) | hR
            · rcases List.append_of_mem hL with ⟨L1, L2, hLeq⟩
              have hBs_eq' : Bs = L1 ++ [O] ++ (L2 ++ [O_mid] ++ rightBs) := by
                rw [hBs_partition, hmid, hLeq]; simp [List.append_assoc]
              have hgt := hBs_gap_order L1 (L2 ++ [O_mid] ++ rightBs) O O_mid hBs_eq' (by simp)
              omega
            · omega
            · have := (decide_eq_true_eq.mp (List.mem_filter.mp hR).2) hOne; omega
          have hA_last0 : A.getLast hA_nil = 0 := by
            dsimp only [A]; rw [legSlice_getLast hj le_rfl (by omega) (by omega), hWa0]
          obtain ⟨A', hA'⟩ : ∃ A', A = A' ++ [0] :=
            ⟨A.dropLast, by rw [← hA_last0, List.dropLast_append_getLast hA_nil]⟩
          have hA'_runs : posRunSumsAux 0 A' = leftBs.map leftArea := by
            rw [← hA_runs, hA', posRunSumsAux_append_zero_sep]; simp [posRunSumsAux]
          have hA'_nn : ∀ x ∈ A', 0 ≤ x := fun x hx => hA_nn x (by rw [hA']; simp [hx])
          rw [hA', List.reverse_append, List.reverse_singleton, List.singleton_append,
            List.append_assoc, List.append_assoc, List.singleton_append,
            posRunSumsAux_append_zero_sep, posRunSumsAux_append_zero_sep,
            posRunSumsAux_all_pos _ 0 hmid_run_ne le_rfl hmid_run_pos, zero_add, hmid_run_sum,
            posRunSumsAux_reverse A' hA'_nn, hA'_runs]
          simp [List.append_assoc]
      rw [hparts_eq, List.map_append, List.map_append, hmap_left, hmap_right]
      rw [hBs_partition, hmid, List.map_append, List.map_append]
      congr 1; congr 1
      simp only [List.map_singleton, List.cons.injEq, and_true]
      have hconj_sum : (O_mid.map (fun d => q / d)).sum = O_mid.sum := by
        rw [← List.sum_reverse, hOmid_conj]
      rw [hOmid_area, hconj_sum]
      ring


/-- Splitting a list where every consecutive pair satisfies `2 * x < y` gives singletons. -/
private lemma splitDenseAux_singletons (B : ℕ) :
    ∀ (d : ℕ) (ds : List ℕ),
      (d :: ds).Pairwise (fun x y => B * x < y) →
      splitDenseAux B [d] d ds = (d :: ds).map (fun x => [x])
  | d, [], _ => rfl
  | d, d2 :: ds, hpw => by
      have hpw' := List.pairwise_cons.mp hpw
      have hgap : B * d < d2 := hpw'.1 d2 (by simp)
      simp only [splitDenseAux, if_pos hgap, List.reverse_singleton, List.map_cons]
      congr 1
      exact splitDenseAux_singletons B d2 ds hpw'.2

private lemma splitDense_singletons (B : ℕ) :
    ∀ (l : List ℕ), l.Pairwise (fun x y => B * x < y) → splitDense B l = l.map (fun x => [x])
  | [], _ => rfl
  | d :: ds, hpw => splitDenseAux_singletons B d ds hpw

/-- Sorted divisors of `p^r` (`p` prime) is `[1, p, ..., p^r]`. -/
private lemma sortedDivisors_prime_pow {p : ℕ} (hp : Nat.Prime p) (r : ℕ) :
    sortedDivisors (p ^ r) = (List.range (r + 1)).map (fun i => p ^ i) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hpr1 : 1 ≤ p ^ r := Nat.one_le_pow r p (by omega)
  apply list_eq_of_pairwise_lt (sortedDivisors_pairwise_lt (p ^ r))
  · rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp fun h => Nat.pow_lt_pow_right (by omega) h
  · intro x
    rw [mem_sortedDivisors hpr1, Nat.mem_divisors]
    simp only [List.mem_map, List.mem_range, ne_eq, Nat.pow_eq_zero, hp.ne_zero, false_and,
      not_false_eq_true, and_true]
    constructor
    · intro hx
      rcases (Nat.dvd_prime_pow hp).mp hx with ⟨i, hir, rfl⟩
      exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hir, rfl⟩
      exact Nat.pow_dvd_pow p (by omega)

/-- Part 1 of OEIS A386608: every part `P` of `SRS(k)` satisfies `k <= P^2` (via AM-GM!). -/
private lemma le_part_sq {k : ℕ} (hk : 1 ≤ k) {P : ℤ} (hP : P ∈ srsPartsList k) :
    (k : ℤ) ≤ P ^ 2 := by
  rcases exists_two_pow_mul_odd k hk with ⟨m, q, hq, hkeq⟩
  have hq1 : 1 ≤ q := by rcases hq with ⟨t, rfl⟩; omega
  have hq0 : q ≠ 0 := by omega
  set B := 2 ^ (m + 1)
  have h2m1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
  have hB_eq : B = 2 * 2 ^ m := by dsimp only [B]; rw [pow_succ']
  set Bs := splitDense B (sortedDivisors q)
  rcases splitDense_spec B (sortedDivisors q) with ⟨hBs_ne, hBs_flat, _, _⟩
  have hBs_nodup : ∀ O ∈ Bs, O.Nodup := by
    have hp := sortedDivisors_pairwise_lt q; rw [← hBs_flat] at hp
    intro O hO; exact (hp.sublist (List.sublist_flatten_of_mem hO)).imp (fun h => ne_of_lt h)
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
  have ha384_eq : a384149Row k = Bs.map (fun O => (B - 1) * O.sum) := by
    unfold a384149Row
    rw [twoDenseSublists_eq_lift hq hkeq, List.map_map]
    apply List.map_congr_left
    intro O hO
    exact liftBlock_sum hq hkeq (hBs_nodup O hO) (hBs_odd O hO)
  have hconj : (Bs.map (fun O => (O.map (fun d => q / d)).reverse)).reverse = Bs :=
    oddBlocks_conj_reverse (B := B) hq1
  have ha384_rev : (a384149Row k).reverse = Bs.map (fun O => (B - 1) * (O.map (fun d => q / d)).sum) := by
    rw [ha384_eq, ← List.map_reverse]
    conv_lhs => rw [← hconj]
    rw [List.reverse_reverse, List.map_map]
    apply List.map_congr_left
    intro O _; simp only [Function.comp_apply, List.sum_reverse]
  have hmaster := main_proof k hk
  have h2P_mem : 2 * P ∈ List.zipWith (fun (a b : ℕ) => (a : ℤ) + (b : ℤ)) (a384149Row k) (a384149Row k).reverse := by
    rw [← hmaster]; exact List.mem_map_of_mem hP
  have hzip_rhs :
      List.zipWith (fun (a b : ℕ) => (a : ℤ) + (b : ℤ)) (a384149Row k) (a384149Row k).reverse =
        Bs.map (fun O => ((B - 1 : ℕ) : ℤ) * ((O.sum : ℤ) + ((O.map (fun d => q / d)).sum : ℤ))) := by
    rw [ha384_rev, ha384_eq]
    have hzw : ∀ (L : List (List ℕ)) (f g : List ℕ → ℕ),
        List.zipWith (fun (a b : ℕ) => (a : ℤ) + (b : ℤ)) (L.map f) (L.map g) =
          L.map (fun O => (f O : ℤ) + (g O : ℤ)) := by
      intro L f g; induction L with | nil => rfl | cons A As ih => simp [ih]
    rw [hzw]
    apply List.map_congr_left
    intro O _; push_cast; ring
  rw [hzip_rhs, List.mem_map] at h2P_mem
  rcases h2P_mem with ⟨O, hOB, h2P_eq⟩
  have hOne : O ≠ [] := hBs_ne O hOB
  set d := O.head hOne
  have hdO : d ∈ O := List.head_mem hOne
  have hdq : d ∣ q := (hBs_odd O hOB d hdO).2
  have hd_le_sum : d ≤ O.sum := List.le_sum_of_mem hdO
  have hqd_le_sum : q / d ≤ (O.map (fun x => q / x)).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hdO)
  have hdmul : d * (q / d) = q := Nat.mul_div_cancel' hdq
  -- AM-GM: 4 * q <= (d + q/d)^2, and (B - 1)^2 >= 2^m!
  have hB1_sq : 2 ^ m ≤ (B - 1) ^ 2 := by
    have h1 : B - 1 = 2 * 2 ^ m - 1 := by omega
    have h2 : (2 * 2 ^ m - 1) ^ 2 + 4 * 2 ^ m = 4 * (2 ^ m) ^ 2 + 1 := by
      zify [show 1 ≤ 2 * 2 ^ m by omega]; ring
    nlinarith only [h1, h2, h2m1]
  have hP_ge : ((B - 1 : ℕ) : ℤ) * ((d : ℤ) + (q / d : ℤ)) ≤ 2 * P := by
    rw [← h2P_eq]
    have hB1nn : (0 : ℤ) ≤ ((B - 1 : ℕ) : ℤ) := by positivity
    have hsum_le : (d : ℤ) + (q / d : ℤ) ≤ (O.sum : ℤ) + ((O.map (fun x => q / x)).sum : ℤ) := by
      exact_mod_cast Nat.add_le_add hd_le_sum hqd_le_sum
    exact mul_le_mul_of_nonneg_left hsum_le hB1nn
  have h4P2 : ((B - 1 : ℕ) : ℤ) ^ 2 * ((d : ℤ) + (q / d : ℤ)) ^ 2 ≤ 4 * P ^ 2 := by
    have hnn : (0 : ℤ) ≤ ((B - 1 : ℕ) : ℤ) * ((d : ℤ) + (q / d : ℤ)) := by positivity
    nlinarith only [hP_ge, hnn]
  have hamgm : 4 * (q : ℤ) ≤ ((d : ℤ) + (q / d : ℤ)) ^ 2 := by
    have hdmulZ : (d : ℤ) * (q / d : ℤ) = (q : ℤ) := by exact_mod_cast hdmul
    nlinarith [sq_nonneg ((d : ℤ) - (q / d : ℤ)), hdmulZ]
  have hB1_sqZ : ((2 ^ m : ℕ) : ℤ) ≤ ((B - 1 : ℕ) : ℤ) ^ 2 := by exact_mod_cast hB1_sq
  have hkZ : (k : ℤ) = ((2 ^ m : ℕ) : ℤ) * (q : ℤ) := by exact_mod_cast hkeq
  have hqnn : (0 : ℤ) ≤ (q : ℤ) := by positivity
  have hB1_sq_nn : (0 : ℤ) ≤ ((B - 1 : ℕ) : ℤ) ^ 2 := by positivity
  nlinarith only [h4P2, hamgm, hB1_sqZ, hkZ, hqnn, hB1_sq_nn]

theorem main_proof_a386608 :
    (∀ n k : ℕ, 1 ≤ n → 1 ≤ k → isMinSRSPart k n → k ≤ n ^ 2) ∧
    (∀ p a : ℕ, Nat.Prime p → Odd p → 1 ≤ a → isMinSRSPart ((p ^ a) ^ 2) (p ^ a)) := by
  constructor
  · intro n k hn hk hmin
    have hle := le_part_sq hk hmin.1
    exact_mod_cast hle
  · intro p a hp hp_odd ha
    have hp3 : 3 ≤ p := by
      have h2 := hp.two_le; rcases hp_odd with ⟨t, rfl⟩; omega
    set r := 2 * a
    have hk_eq : (p ^ a) ^ 2 = p ^ r := by dsimp only [r]; rw [← pow_mul, mul_comm]
    have hpr1 : 1 ≤ p ^ r := Nat.one_le_pow r p (by omega)
    have hpw_gap : ((List.range (r + 1)).map (fun i => p ^ i)).Pairwise (fun x y => 2 * x < y) := by
      rw [List.pairwise_map]
      refine List.pairwise_lt_range.imp ?_
      intro i j hij
      have h1 : p ^ (i + 1) ≤ p ^ j := Nat.pow_le_pow_right (by omega) hij
      have h2 : p ^ (i + 1) = p * p ^ i := by rw [pow_succ']
      have h3 : 1 ≤ p ^ i := Nat.one_le_pow i p (by omega)
      nlinarith only [h1, h2, h3, hp3]
    have ha384 : a384149Row (p ^ r) = (List.range (r + 1)).map (fun i => p ^ i) := by
      unfold a384149Row
      rw [sortedDivisors_prime_pow hp r, splitDense_singletons 2 _ hpw_gap, List.map_map]
      conv_rhs => rw [← List.map_id ((List.range (r + 1)).map (fun i => p ^ i))]
      apply List.map_congr_left
      intro x _; simp
    have hmaster := main_proof (p ^ r) hpr1
    rw [ha384] at hmaster
    have hrev : ((List.range (r + 1)).map (fun i => p ^ i)).reverse =
        (List.range (r + 1)).map (fun i => p ^ (r - i)) := by
      rw [← List.map_reverse]
      have hrr : (List.range (r + 1)).reverse = (List.range (r + 1)).map (fun i => r - i) := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [List.getElem_reverse, List.getElem_range, List.getElem_map, List.length_range] at *
          omega
      rw [hrr, List.map_map]
      rfl
    rw [hrev] at hmaster
    have hzip : List.zipWith (fun (x y : ℕ) => (x : ℤ) + (y : ℤ))
        ((List.range (r + 1)).map (fun i => p ^ i))
        ((List.range (r + 1)).map (fun i => p ^ (r - i))) =
        (List.range (r + 1)).map (fun i => ((p ^ i : ℕ) : ℤ) + ((p ^ (r - i) : ℕ) : ℤ)) := by
      have hzw : ∀ (L : List ℕ) (f g : ℕ → ℕ),
          List.zipWith (fun (x y : ℕ) => (x : ℤ) + (y : ℤ)) (L.map f) (L.map g) =
            L.map (fun i => (f i : ℤ) + (g i : ℤ)) := by
        intro L f g; induction L with | nil => rfl | cons x xs ih => simp [ih]
      exact hzw _ _ _
    rw [hzip] at hmaster
    -- Now prove isMinSRSPart (p^r) (p^a)!
    rw [hk_eq]
    unfold isMinSRSPart
    constructor
    · -- p^a ∈ srsPartsList (p^r) since 2 * p^a = p^a + p^(r - a) ∈ (srsPartsList (p^r)).map (2 * ·)!
      have hmem2 : (2 : ℤ) * ((p ^ a : ℕ) : ℤ) ∈ (srsPartsList (p ^ r)).map (2 * ·) := by
        rw [hmaster, List.mem_map]
        refine ⟨a, List.mem_range.mpr (by omega), ?_⟩
        rw [show r - a = a by omega]; ring
      rcases List.mem_map.mp hmem2 with ⟨x, hx, h2x⟩
      have : x = ((p ^ a : ℕ) : ℤ) := by omega
      rwa [← this]
    · -- Every part P ∈ srsPartsList (p^r) has P >= p^a (since p^i + p^(r - i) >= 2 * p^a)!
      intro P hP
      have h2P : 2 * P ∈ (List.range (r + 1)).map (fun i => ((p ^ i : ℕ) : ℤ) + ((p ^ (r - i) : ℕ) : ℤ)) := by
        rw [← hmaster]; exact List.mem_map_of_mem hP
      rcases List.mem_map.mp h2P with ⟨i, hi, heq⟩
      rw [List.mem_range] at hi
      have hmul : (p ^ i) * (p ^ (r - i)) = (p ^ a) ^ 2 := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega), ← hk_eq]
      have hmulZ : ((p ^ i : ℕ) : ℤ) * ((p ^ (r - i) : ℕ) : ℤ) = ((p ^ a : ℕ) : ℤ) ^ 2 := by
        exact_mod_cast hmul
      have hsq := sq_nonneg (((p ^ i : ℕ) : ℤ) - ((p ^ (r - i) : ℕ) : ℤ))
      have hsum_sq : 4 * ((p ^ a : ℕ) : ℤ) ^ 2 ≤ (((p ^ i : ℕ) : ℤ) + ((p ^ (r - i) : ℕ) : ℤ)) ^ 2 := by
        nlinarith only [hsq, hmulZ]
      have hsum_nn : (0 : ℤ) ≤ ((p ^ i : ℕ) : ℤ) + ((p ^ (r - i) : ℕ) : ℤ) := by positivity
      have hpa_nn : (0 : ℤ) ≤ ((p ^ a : ℕ) : ℤ) := by positivity
      nlinarith only [hsum_sq, heq, hsum_nn, hpa_nn]

end OMA.A386608Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a386608.main :=
  OMA.A386608Proof.main_proof_a386608


