import OMAStatements.S_oeis_a377654

/-!
The diagonal-area calculation uses the registered ceiling and width
formulas. The first conclusion follows from the lower bound on every
positive run and the defining area of the selected central run.

For the second conclusion, a square with even root has a central band
longer than its root. For an odd root m, the central part has width one
and area m exactly when m^2 has no divisor strictly between m/2 and m.
Reducing the ratio of such a divisor to m identifies two divisors of m
at ratio less than two. This yields exactly the root condition A244579.

The interval count and part count come from A240062 (PR #70297)
and the width and area transfers in the audit of A357581 and A386608.
Höft gives the divisor-cluster part-count formula and the associated
area formula in Theorems 3 and 4 of Solutions to conjectures:
https://oeis.org/A237270/a237270_4.pdf

License: Apache-2.0, as in the repository LICENSE and NOTICE.
-/

namespace OMA.S_oeis_a386608

/-- OEIS A003056(`j`): largest `c` with `c * (c + 1) <= 2 * j`. -/
def srsRowLen (j : ℕ) : ℕ :=
  (Nat.sqrt (8 * j + 1) - 1) / 2

/-- OEIS A235791(`j`, `k`) = `ceil((j + 1) / k - (k + 1) / 2)` for `1 <= k <= srsRowLen j`,
and `0` otherwise. -/
def srsLegTail (j k : ℕ) : ℕ :=
  if 1 ≤ k ∧ k * (k + 1) ≤ 2 * j then
    (2 * (j + 1) - k * (k + 1) + 2 * k - 1) / (2 * k)
  else
    0

/-- OEIS A237048(`j`, `i`): `1` if `i` is odd and `i | j`, or `i` is even and `i | (j - i / 2)`;
otherwise `0`. -/
def a237048 (j i : ℕ) : ℤ :=
  if i % 2 = 1 then
    if i ∣ j then 1 else 0
  else
    if i ∣ (j - i / 2) then 1 else 0

/-- OEIS A249223(`j`, `k`): width of the `k`-th leg of `SRS(j)`. -/
def srsLegWidth (j k : ℕ) : ℤ :=
  ∑ i ∈ Finset.Icc 1 k, (if i % 2 = 1 then a237048 j i else -a237048 j i)

/-- The left half (length `j`) of the full width list of `SRS(j)` (OEIS A249351). -/
def srsWidthsHalf (j : ℕ) : List ℤ :=
  ((List.range (srsRowLen j)).map fun idx =>
    let k := idx + 1
    List.replicate (srsLegTail j k - srsLegTail j (k + 1)) (srsLegWidth j k)).flatten

/-- The full palindromic width list (length `2 * j - 1`) of `SRS(j)` (OEIS A249351). -/
def srsWidthsFull (j : ℕ) : List ℤ :=
  let h := srsWidthsHalf j
  h ++ h.reverse.tail

/-- Sums of maximal contiguous strictly-positive runs in a list of integers. -/
def posRunSumsAux (acc : ℤ) : List ℤ → List ℤ
  | [] => if 0 < acc then [acc] else []
  | x :: xs =>
      if 0 < x then
        posRunSumsAux (acc + x) xs
      else
        (if 0 < acc then [acc] else []) ++ posRunSumsAux 0 xs

/-- Row `n` of OEIS A237270: list of parts (sums of maximal positive runs of widths) of
the symmetric representation of `sigma(n)`. -/
def srsPartsList (n : ℕ) : List ℤ :=
  posRunSumsAux 0 (srsWidthsFull n)

/-- Predicate stating that `n` is the smallest part of the symmetric representation of `sigma(k)`:
`n` occurs in `srsPartsList k` and every part in `srsPartsList k` is at least `n`. -/
def isMinSRSPart (k n : ℕ) : Prop :=
  (n : ℤ) ∈ srsPartsList k ∧ ∀ p ∈ srsPartsList k, (n : ℤ) ≤ p

end OMA.S_oeis_a386608


/- Width and leg-length arguments adapted from the accepted A240062 proof,
   PR #70297, and the interval count used in A357581, PR #108577. -/

namespace OMA.A240062Proof

open OMA.S_oeis_a386608

/-! ### Part 1: 2-adic factorization, `srsRowLen`, and positive leg lengths -/

lemma exists_two_pow_mul_odd (k : ℕ) (hk : 1 ≤ k) :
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

lemma srsRowLen_spec {j : ℕ} (hj : 1 ≤ j) :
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

lemma srsRowLen_eq_of {j c : ℕ} (hj : 1 ≤ j)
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

lemma srsLegTail_one {j : ℕ} (hj : 1 ≤ j) : srsLegTail j 1 = j := by
  unfold srsLegTail
  have h : 1 ≤ 1 ∧ 1 * (1 + 1) ≤ 2 * j := by omega
  simp only [h, and_self, ↓reduceIte]
  omega

lemma srsLegTail_succ_rowLen {j : ℕ} (hj : 1 ≤ j) :
    srsLegTail j (srsRowLen j + 1) = 0 := by
  rcases srsRowLen_spec hj with ⟨_, _, hlt⟩
  unfold srsLegTail
  have hnot : ¬ (1 ≤ srsRowLen j + 1 ∧ (srsRowLen j + 1) * (srsRowLen j + 1 + 1) ≤ 2 * j) := by
    rw [show srsRowLen j + 1 + 1 = srsRowLen j + 2 by omega]
    omega
  rw [if_neg hnot]

lemma srsLegTail_pos {j k : ℕ} (hj : 1 ≤ j) (hk1 : 1 ≤ k) (hkc : k ≤ srsRowLen j) :
    1 ≤ srsLegTail j k := by
  rcases srsRowLen_spec hj with ⟨_, hle, _⟩
  have hkle : k * (k + 1) ≤ 2 * j :=
    le_trans (Nat.mul_le_mul hkc (by omega)) hle
  unfold srsLegTail
  simp only [hk1, hkle, and_self, ↓reduceIte]
  have hnum : 2 * k ≤ 2 * (j + 1) - k * (k + 1) + 2 * k - 1 := by omega
  exact (Nat.le_div_iff_mul_le (by omega : 0 < 2 * k)).mpr (by omega)

lemma srsLegTail_strict_anti {j k : ℕ} (hj : 1 ≤ j) (hk1 : 1 ≤ k) (hkc : k < srsRowLen j) :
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

lemma srsLegTail_sub_pos {j k : ℕ} (hj : 1 ≤ j) (hk1 : 1 ≤ k) (hkc : k ≤ srsRowLen j) :
    1 ≤ srsLegTail j k - srsLegTail j (k + 1) := by
  by_cases hlt : k < srsRowLen j
  · have := srsLegTail_strict_anti hj hk1 hlt; omega
  · have heq : k = srsRowLen j := by omega
    subst heq
    rw [srsLegTail_succ_rowLen hj]
    have := srsLegTail_pos hj hk1 le_rfl
    omega

lemma srsWidthsHalf_len {j : ℕ} (hj : 1 ≤ j) :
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

lemma srsLegWidth_eq_card_sub {j m q k : ℕ} (hq : Odd q) (hj : j = 2 ^ m * q)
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

end OMA.A240062Proof

namespace OMA.A357581Transfer
open Finset OMA.S_oeis_a386608 OMA.A240062Proof

theorem width_as_count {j m q k : ℕ} (hq : Odd q) (hj : j = 2^m*q) (hk : k ≤ 2*j) :
    srsLegWidth j k = ((q.divisors.filter fun d => d ≤ k ∧ k < 2^(m+1)*d).card : ℤ) := by
  let B := 2^(m+1)
  let entered := q.divisors.filter (· ≤ k)
  let exited := q.divisors.filter (fun d => B*d ≤ k)
  have Bpos : 0 < B := by dsimp [B]; positivity
  have sub : exited ⊆ entered := by
    intro d hd
    obtain ⟨hmem,hk'⟩ := Finset.mem_filter.mp hd
    have hdle : d ≤ B*d := by nlinarith
    exact Finset.mem_filter.mpr ⟨hmem,hdle.trans hk'⟩
  have eq : entered \ exited = q.divisors.filter (fun d => d ≤ k ∧ k < B*d) := by
    ext d
    simp only [Finset.mem_sdiff, Finset.mem_filter, entered, exited]
    by_cases dv : d ∈ q.divisors <;> simp [dv, not_le]
  rw [srsLegWidth_eq_card_sub hq hj hk, ← eq, Finset.card_sdiff_of_subset sub,
    Nat.cast_sub (Finset.card_le_card sub)]

end OMA.A357581Transfer

namespace OMA.A386608
open OMA.S_oeis_a386608 OMA.A240062Proof OMA.A357581Transfer

def prefixWidths (j n : ℕ) : List ℤ :=
  ((List.range n).map fun i =>
    List.replicate (srsLegTail j (i+1)-srsLegTail j (i+2)) (srsLegWidth j (i+1))).flatten

lemma prefix_succ (j i : ℕ) :
    prefixWidths j (i+1) = prefixWidths j i ++
      List.replicate (srsLegTail j (i+1)-srsLegTail j (i+2)) (srsLegWidth j (i+1)) := by
  simp [prefixWidths,List.range_succ]

def boundary (j k : ℕ) : ℕ := j - srsLegTail j k

lemma tail_le {j : ℕ} (hj : 1 ≤ j) : ∀ {k : ℕ}, k ≤ srsRowLen j + 1 → srsLegTail j k ≤ j := by
  intro k hk
  induction k with
  | zero => simp [srsLegTail]
  | succ k ih =>
    cases k with
    | zero => exact (srsLegTail_one hj).le
    | succ k =>
      by_cases h : k + 1 < srsRowLen j
      · exact (srsLegTail_strict_anti hj (by omega) h).le.trans (ih (by omega))
      · have he : k + 1 + 1 = srsRowLen j + 1 := by omega
        rw [he, srsLegTail_succ_rowLen hj]
        exact Nat.zero_le _

lemma prefix_length {j : ℕ} (hj : 1 ≤ j) : ∀ n ≤ srsRowLen j,
    (prefixWidths j n).length = boundary j (n+1) := by
  intro n hn
  induction n with
  | zero => simp [prefixWidths, boundary, srsLegTail_one hj]
  | succ n ih =>
    rw [prefix_succ, List.length_append, List.length_replicate, ih (by omega)]
    unfold boundary
    have hle : srsLegTail j (n+2) ≤ srsLegTail j (n+1) := by
      by_cases h : n+1 < srsRowLen j
      · exact (srsLegTail_strict_anti hj (by omega) h).le
      · rw [show n+2=srsRowLen j+1 by omega, srsLegTail_succ_rowLen hj]
        exact Nat.zero_le _
    have htail := tail_le hj (k := n+1) (by omega)
    change j - srsLegTail j (n+1) + (srsLegTail j (n+1)-srsLegTail j (n+2)) = j - srsLegTail j (n+2)
    omega

lemma prefix_length_mono (j : ℕ) : Monotone (fun n => (prefixWidths j n).length) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [prefix_succ, List.length_append]
  omega

lemma boundary_mono {j a b : ℕ} (hj : 1 ≤ j) (ha : 1 ≤ a) (hab : a ≤ b)
    (hb : b ≤ srsRowLen j + 1) : boundary j a ≤ boundary j b := by
  have ha' := prefix_length hj (a-1) (by omega)
  have hb' := prefix_length hj (b-1) (by omega)
  rw [show a-1+1=a by omega] at ha'
  rw [show b-1+1=b by omega] at hb'
  rw [← ha', ← hb']
  exact prefix_length_mono j (by omega)

lemma prefix_locate {j : ℕ} (hj : 1 ≤ j) : ∀ n ≤ srsRowLen j,
    ∀ t < (prefixWidths j n).length,
      ∃ i, 1 ≤ i ∧ i ≤ n ∧ boundary j i ≤ t ∧ t < boundary j (i+1) ∧
        (prefixWidths j n)[t]? = some (srsLegWidth j i) := by
  intro n hn
  induction n with
  | zero => simp [prefixWidths]
  | succ n ih =>
    intro t ht
    have len := prefix_length hj n (by omega)
    have len' := prefix_length hj (n+1) hn
    by_cases h : t < (prefixWidths j n).length
    · obtain ⟨i,hi,hic,hl,hu,hw⟩ := ih (by omega) t h
      exact ⟨i,hi,by omega,hl,hu,by rw [prefix_succ, List.getElem?_append_left h, hw]⟩
    · refine ⟨n+1,by omega,by omega,by omega,by omega,?_⟩
      rw [prefix_succ, List.getElem?_append_right (by omega)]
      apply List.getElem?_replicate_of_lt
      rw [prefix_succ, List.length_append, List.length_replicate] at ht
      omega

lemma half_locate {j t : ℕ} (hj : 1 ≤ j) (ht : t < j) :
    ∃ i, 1 ≤ i ∧ i ≤ srsRowLen j ∧ boundary j i ≤ t ∧ t < boundary j (i+1) ∧
      (srsWidthsHalf j)[t]? = some (srsLegWidth j i) := by
  change ∃ i, 1 ≤ i ∧ i ≤ srsRowLen j ∧ boundary j i ≤ t ∧ t < boundary j (i+1) ∧
      (prefixWidths j (srsRowLen j))[t]? = some (srsLegWidth j i)
  exact prefix_locate hj _ le_rfl _ (show t < (srsWidthsHalf j).length by rwa [srsWidthsHalf_len hj])

lemma band_locate {j d e t : ℕ} (hj : 1 ≤ j) (hd : 1 ≤ d) (hde : d ≤ e) (he : e ≤ srsRowLen j + 1)
    (hl : boundary j d ≤ t) (hu : t < boundary j e) :
    ∃ i, d ≤ i ∧ i < e ∧ 1 ≤ i ∧ i ≤ srsRowLen j ∧
      (srsWidthsHalf j)[t]? = some (srsLegWidth j i) := by
  have ht : t < j := hu.trans_le (Nat.sub_le _ _)
  obtain ⟨i,hi,hic,hl',hu',hw⟩ := half_locate hj ht
  refine ⟨i,?_,?_,hi,hic,hw⟩
  · by_contra! h
    exact (not_lt_of_ge ((boundary_mono hj (by omega) (by omega : i+1 ≤ d) (by omega)).trans hl)) hu'
  · by_contra! h
    exact (not_lt_of_ge ((boundary_mono hj (by omega) h (by omega)).trans hl')) hu

lemma full_length {j : ℕ} (hj : 1 ≤ j) : (srsWidthsFull j).length = 2*j-1 := by
  simp [srsWidthsFull, List.length_tail, srsWidthsHalf_len hj]
  omega

lemma full_left {j t : ℕ} (hj : 1 ≤ j) (ht : t < j) :
    (srsWidthsFull j)[t]? = (srsWidthsHalf j)[t]? := by
  rw [srsWidthsFull, List.getElem?_append_left (by simpa only [srsWidthsHalf_len hj] using ht)]

lemma full_right {j t : ℕ} (hj : 1 ≤ j) (ht : j ≤ t) (hu : t < 2*j-1) :
    (srsWidthsFull j)[t]? = (srsWidthsHalf j)[2*j-2-t]? := by
  rw [srsWidthsFull, List.getElem?_append_right (by simpa only [srsWidthsHalf_len hj] using ht),
    srsWidthsHalf_len hj, List.getElem?_tail, List.getElem?_reverse (by simp [srsWidthsHalf_len hj]; omega),
    srsWidthsHalf_len hj]
  congr 1
  omega

lemma full_mirror {j t : ℕ} (hj : 1 ≤ j) (ht : t < 2*j-1) :
    (srsWidthsFull j)[2*j-2-t]? = (srsWidthsFull j)[t]? := by
  by_cases h : t+1 < j
  · rw [full_right hj (by omega) (by omega), full_left hj (by omega)]
    congr 1
    omega
  · by_cases he : t+1 = j
    · rw [show 2*j-2-t = t by omega]
    · rw [full_left hj (by omega), full_right hj (by omega) ht]

end OMA.A386608

namespace OMA.A386608
open OMA.S_oeis_a386608 OMA.A240062Proof OMA.A357581Transfer

lemma row_bound {j k : ℕ} (hj : 1 ≤ j) (hk : k ≤ srsRowLen j) : k * (k + 1) ≤ 2*j :=
  (Nat.mul_le_mul hk (by omega)).trans (srsRowLen_spec hj).2.1

lemma row_le_twice {j : ℕ} (hj : 1 ≤ j) : srsRowLen j ≤ 2*j := by
  have h := (srsRowLen_spec hj).2.1
  exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans h

lemma tail_exact {j k l : ℕ} (hk : 1 ≤ k) (he : 2*j = k*(k+1+2*l)) :
    srsLegTail j k = l+1 := by
  have hkl : k*(k+1) ≤ 2*j := by
    rw [he]
    exact Nat.mul_le_mul_left _ (by omega)
  have he' : 2*(j+1) = k*(k+1) + 2*k*l + 2 := by linarith only [he]
  unfold srsLegTail
  rw [if_pos ⟨hk,hkl⟩, he']
  have hr : k*(k+1) + 2*k*l + 2 - k*(k+1) + 2*k - 1 = (l+1)*(2*k)+1 := by
    rw [show k*(k+1)+2*k*l+2 = k*(k+1)+(2*k*l+2) by ring, Nat.add_sub_cancel_left]
    have e : (l+1)*(2*k) = 2*k*l + 2*k := by ring
    omega
  rw [hr, mul_comm (l+1) (2*k), Nat.mul_add_div (by omega : 0 < 2*k), Nat.div_eq_of_lt (by omega : 1 < 2*k), Nat.add_zero]

lemma tail_start {j d v : ℕ} (hj : 1 ≤ j) (hd : Odd d) (hdc : d ≤ srsRowLen j) (hprod : j = d*v) :
    2*srsLegTail j d+d=2*v+1 := by
  have hrow := row_bound hj hdc
  rw [hprod, show 2*(d*v)=d*(2*v) by ring] at hrow
  have hv := Nat.le_of_mul_le_mul_left hrow hd.pos
  obtain ⟨u,hu⟩ := hd
  have hn : d + 1 + 2*(v-u-1) = 2*v := by omega
  have he : 2*j=d*(d+1+2*(v-u-1)) := by rw [hn,hprod]; ring
  rw [tail_exact (by omega) he]
  omega

lemma tail_end {j e w : ℕ} (hj : 1 ≤ j) (hepos : 1 ≤ e) (hec : e ≤ srsRowLen j) (hee : Even e)
    (hw : Odd w) (hprod : 2*j=e*w) : 2*srsLegTail j e+e=w+1 := by
  have hrow := row_bound hj hec
  rw [hprod] at hrow
  have hwge := Nat.le_of_mul_le_mul_left hrow hepos
  obtain ⟨t,ht⟩ := hee
  obtain ⟨u,hu⟩ := hw
  have hn : e+1+2*(u-t)=w := by omega
  have he : 2*j=e*(e+1+2*(u-t)) := by rw [hn]; exact hprod
  rw [tail_exact hepos he]
  omega

lemma centered_pair {j A d w : ℕ} (hj : 1 ≤ j) (hA : 1 ≤ A) (hd0 : Odd d) (hw0 : Odd w)
    (hprod : j=A*d*w) (hd : d ≤ srsRowLen j) (hdend : srsRowLen j < 2*A*d) :
    w ≤ srsRowLen j ∧ srsRowLen j < 2*A*w := by
  let c := srsRowLen j
  let e := 2*A*d
  have heq : e*w=2*j := by rw [hprod]; ring
  have eeven : e%2 = 0 := by dsimp [e]; rw [mul_assoc, Nat.mul_mod_right]
  have wodd := Nat.odd_iff.mp hw0
  constructor
  · by_contra! h
    have hce : c+1 ≤ e := by exact hdend
    have hcw : c+1 ≤ w := by exact h
    have hsep : e ≠ w := by omega
    have hlarge : (c+1)*(c+2) ≤ e*w := by
      rcases lt_or_gt_of_ne hsep with hlt | hgt
      · exact Nat.mul_le_mul hce (by omega)
      · rw [mul_comm e w]
        exact Nat.mul_le_mul hcw (by omega)
    have hrow : 2*j < (c+1)*(c+2) := (srsRowLen_spec hj).2.2
    omega
  · by_contra! h
    have hcpos : 1 ≤ c := (srsRowLen_spec hj).1
    have hmul : d*(2*A*w) ≤ c*c := Nat.mul_le_mul hd h
    have heq' : d*(2*A*w)=2*j := by rw [hprod]; ring
    have hrow : c*(c+1) ≤ 2*j := (srsRowLen_spec hj).2.1
    nlinarith only [hmul,heq',hrow,hcpos]

lemma internal_band_bound {j A d w : ℕ} (hj : 1 ≤ j) (hA : 1 ≤ A) (hd0 : Odd d) (hw0 : Odd w)
    (hprod : j=A*d*w) (hd : d ≤ srsRowLen j) (he : 2*A*d ≤ srsRowLen j) :
    j ≤ (srsLegTail j d - srsLegTail j (2*A*d))^2 := by
  let L := srsLegTail j d - srsLegTail j (2*A*d)
  have hstart := tail_start hj hd0 hd (v := A*w) (by rw [hprod]; ring)
  have hepos : 1 ≤ 2*A*d := Nat.mul_pos (Nat.mul_pos (by decide) hA) hd0.pos
  have hend := tail_end hj hepos he ⟨A*d,by ring⟩ hw0 (by rw [hprod]; ring)
  rw [← mul_assoc] at hstart
  have h1 : 2*srsLegTail j (2*A*d) ≤ 2*srsLegTail j d := by
    have hA1 : 1 ≤ 2*A := by omega
    have h1 := Nat.mul_le_mul_right d hA1
    have h2 := Nat.mul_le_mul_right w hA1
    simp only [one_mul] at h1 h2
    omega
  have hsum : 2*L=(2*A-1)*(d+w) := by
    have h3 : (2*A-1)*(d+w)+(d+w) = (2*A)*(d+w) := calc
      _ = (2*A-1)*(d+w)+1*(d+w) := by simp
      _ = _ := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 1 ≤ 2*A)]
    have h4 : (2*A)*(d+w)=2*A*d+(2*A)*w := by ring
    dsimp only [L]
    omega
  have hAM : 4*(d*w) ≤ (d+w)^2 := by nlinarith only [sq_nonneg ((d:ℤ)-(w:ℤ))]
  have hscale : 1 ≤ 2*A-1 := by omega
  have hA' : A ≤ 2*A-1 := by omega
  have hscale2 : A ≤ (2*A-1)^2 := by
    rw [pow_two]
    exact (show A*1 ≤ (2*A-1)*(2*A-1) by exact Nat.mul_le_mul hA' hscale).trans' (by simp)
  have hsq : 4*j ≤ (2*L)^2 := calc
    4*j = A*(4*(d*w)) := by rw [hprod]; ring
    _ ≤ (2*A-1)^2*(d+w)^2 := Nat.mul_le_mul hscale2 hAM
    _ = (2*L)^2 := by rw [hsum, mul_pow]
  change j ≤ L^2
  nlinarith only [hsq]

lemma central_band_bound {j d v : ℕ} (hj : 1 ≤ j) (hd0 : Odd d) (hdc : d ≤ srsRowLen j)
    (hprod : j=d*v) (hsmall : d ≤ v) : j ≤ (2*srsLegTail j d-1)^2 := by
  have hstart := tail_start hj hd0 hdc hprod
  let L := 2*srsLegTail j d-1
  have hpos := srsLegTail_pos hj hd0.pos hdc
  have hLv : v ≤ L := by dsimp [L]; omega
  have hLd : d ≤ L := hsmall.trans hLv
  calc
    j = d*v := hprod
    _ ≤ L*L := Nat.mul_le_mul hLd hLv
    _ = _ := by rw [pow_two]

end OMA.A386608

namespace OMA.A386608
open OMA.S_oeis_a386608 OMA.A240062Proof OMA.A357581Transfer

def PositiveSpan (L : List ℤ) (u v : ℕ) : Prop :=
  ∀ t, u ≤ t → t < v → ∃ w : ℤ, L[t]? = some w ∧ 0 < w

lemma active_positive {j m q d i : ℕ} (hq : Odd q) (heq : j=2^m*q) (hj : 1 ≤ j)
    (hd : d ∈ q.divisors) (hi : i ≤ srsRowLen j) (hlo : d ≤ i) (hhi : i < 2^(m+1)*d) :
    0 < srsLegWidth j i := by
  rw [width_as_count hq heq (hi.trans (row_le_twice hj))]
  have hdmem : d ∈ q.divisors.filter (fun e => e ≤ i ∧ i < 2^(m+1)*e) := Finset.mem_filter.mpr ⟨hd,hlo,hhi⟩
  exact_mod_cast (Finset.card_pos.mpr ⟨d,hdmem⟩)

lemma half_positive_band {j m q d e : ℕ} (hq : Odd q) (heq : j=2^m*q) (hj : 1 ≤ j)
    (hd : d ∈ q.divisors) (hde : d ≤ e) (he : e ≤ srsRowLen j+1) (hee : e ≤ 2^(m+1)*d) :
    PositiveSpan (srsWidthsHalf j) (boundary j d) (boundary j e) := by
  have hdp := Nat.pos_of_mem_divisors hd
  intro t ht hu
  obtain ⟨i,hdi,hie,_,hic,hw⟩ := band_locate hj hdp hde he ht hu
  exact ⟨_,hw,active_positive hq heq hj hd hic hdi (hie.trans_le hee)⟩

lemma left_to_full_span {j u v : ℕ} (hj : 1 ≤ j) (hv : v≤j)
    (h : PositiveSpan (srsWidthsHalf j) u v) : PositiveSpan (srsWidthsFull j) u v := by
  intro t hlo hhi
  rw [full_left hj (hhi.trans_le hv)]
  exact h t hlo hhi

lemma mirror_span {j u v : ℕ} (hj : 1 ≤ j) (hv : v≤2*j-1)
    (h : PositiveSpan (srsWidthsFull j) u v) :
    PositiveSpan (srsWidthsFull j) (2*j-1-v) (2*j-1-u) := by
  intro t hlo hhi
  have ht : t < 2*j-1 := by omega
  obtain ⟨w,hw,hpos⟩ := h (2*j-2-t) (by omega) (by omega)
  exact ⟨w, (full_mirror hj ht).symm.trans hw, hpos⟩

lemma center_span {j u : ℕ} (hj : 1 ≤ j) (hu : u<j)
    (h : PositiveSpan (srsWidthsHalf j) u j) : PositiveSpan (srsWidthsFull j) u (2*j-1-u) := by
  have hl := left_to_full_span hj le_rfl h
  have hr := mirror_span hj (v:=j) (by omega) hl
  intro t ht ht'
  by_cases hleft : t<j
  · exact hl t ht hleft
  · exact hr t (by omega) ht'

lemma large_positive_span {j t : ℕ} {z : ℤ} (hj : 1 ≤ j) (ht : t < 2*j-1)
    (hz : (srsWidthsFull j)[t]? = some z) (hpos : 0 < z) :
    ∃ u v : ℕ, u≤t ∧ t<v ∧ v≤2*j-1 ∧ j≤(v-u)^2 ∧ PositiveSpan (srsWidthsFull j) u v := by
  let c := srsRowLen j
  let s := if t<j then t else 2*j-2-t
  have hs : s<j := by dsimp [s]; split <;> omega
  have hzhalf : (srsWidthsHalf j)[s]? = some z := by
    dsimp [s]
    split
    · rw [← full_left hj ‹t<j›]; exact hz
    · rw [← full_right hj (by omega) ht]; exact hz
  obtain ⟨i,hi,hic,hlo,hhi,hw⟩ := half_locate hj hs
  have hzw : srsLegWidth j i = z := by rw [hzhalf] at hw; simpa using hw.symm
  obtain ⟨m,q,hq,heq⟩ := exists_two_pow_mul_odd j hj
  let A := 2^m
  have hA : 1≤A := Nat.pow_pos (by decide)
  let B := 2*A
  have hB : 2^(m+1)=B := by dsimp [B,A]; rw [pow_succ']
  have hc' := width_as_count hq heq (hic.trans (row_le_twice hj))
  rw [hzw,hB] at hc'
  have hcc : 0 < (q.divisors.filter fun d => d ≤ i ∧ i < B*d).card := by
    exact_mod_cast hc' ▸ hpos
  obtain ⟨d,hd⟩ := Finset.card_pos.mp hcc
  obtain ⟨hd, hdi, hie⟩ := Finset.mem_filter.mp hd
  obtain ⟨w,hwprod⟩ := (Nat.mem_divisors.mp hd).1
  have hdodd : Odd d := Odd.of_dvd_nat hq (Nat.mem_divisors.mp hd).1
  have hdpos : 1 ≤ d := hdodd.pos
  have hwdiv : w ∣ q := ⟨d,by rw [hwprod,mul_comm]⟩
  have hwodd : Odd w := Odd.of_dvd_nat hq hwdiv
  have hwmem : w ∈ q.divisors := Nat.mem_divisors.mpr ⟨hwdiv,hq.pos.ne'⟩
  have hprod : j=A*d*w := by rw [heq,hwprod]; dsimp [A]; ring
  have hdc : d ≤ c := hdi.trans hic
  have hds : boundary j d ≤ s := (boundary_mono hj hdpos hdi (by omega)).trans hlo
  by_cases he : B*d ≤ c
  · let u := boundary j d
    let v := boundary j (B*d)
    have hse : s < v := hhi.trans_le (boundary_mono hj (by omega) (by omega : i+1 ≤ B*d) (by omega))
    have hvj : v≤j := Nat.sub_le _ _
    have hx : j≤(v-u)^2 := by
      have hb := internal_band_bound hj hA hdodd hwodd hprod hdc he
      have hdt := tail_le hj (k:=d) (by omega)
      have het := tail_le hj (k:=B*d) (by omega)
      have ve : v-u=srsLegTail j d - srsLegTail j (B*d) := by dsimp [v,u,boundary]; omega
      rw [ve]
      exact hb
    have hband := left_to_full_span hj hvj (half_positive_band hq heq hj hd (e:=B*d) (by dsimp [B]; nlinarith) (by omega) (by rw [hB]))
    by_cases hleft : t<j
    · simp only [s, if_pos hleft] at hds hse
      exact ⟨u,v,hds,hse,by omega,hx,hband⟩
    · simp only [s, if_neg hleft] at hds hse
      have e : (2*j-1-u) - (2*j-1-v)=v-u := by omega
      exact ⟨2*j-1-v,2*j-1-u,by omega,by omega,by omega,by rw [e]; exact hx,
        mirror_span hj (by omega) hband⟩
  · have hce : c < B*d := by omega
    obtain ⟨hwc,hwce⟩ := centered_pair hj hA hdodd hwodd hprod hdc hce
    let d' := min d w
    let w' := max d w
    have hchoose : (d'=d ∧ w'=w) ∨ (d'=w ∧ w'=d) := by
      dsimp [d',w']; rcases le_total d w with le | le
      · exact Or.inl ⟨min_eq_left le,max_eq_right le⟩
      · exact Or.inr ⟨min_eq_right le,max_eq_left le⟩
    have hp : d' ∈ q.divisors ∧ Odd d' ∧ d' ≤ c ∧ c < B*d' ∧ j=d'*(A*w') := by
      rcases hchoose with ⟨e1,e2⟩ | ⟨e1,e2⟩
      · rw [e1,e2]; exact ⟨hd,hdodd,hdc,hce,by rw [hprod]; ring⟩
      · rw [e1,e2]; exact ⟨hwmem,hwodd,hwc,hwce,by rw [hprod]; ring⟩
    obtain ⟨hd'mem,hd'odd,hd'c,hcend,hj'⟩ := hp
    let u := boundary j d'
    let v := 2*j-1-u
    have hud : u≤boundary j d := boundary_mono hj hd'odd.pos (min_le_left _ _) (by omega)
    have hus := hud.trans hds
    have huj : u<j := hus.trans_lt hs
    have hu : u≤t := by dsimp [s] at hus; split at hus <;> omega
    have hvt : t<v := by dsimp [v,s] at *; split at hus <;> omega
    have hpart := half_positive_band hq heq hj hd'mem (e:=c+1) (by omega) (by omega) (by rw [hB]; omega)
    have ec : boundary j (c+1)=j := by simp [boundary,c,srsLegTail_succ_rowLen hj]
    rw [ec] at hpart
    have hle : d'≤A*w' := by
      have hmin : d'≤w' := min_le_max
      exact hmin.trans (by simpa using Nat.mul_le_mul_right w' hA)
    have hbound := central_band_bound hj hd'odd hd'c hj' hle
    have hta := tail_le hj (k:=d') (by omega)
    have ev : v-u=2*srsLegTail j d'-1 := by dsimp [v,u,boundary]; omega
    exact ⟨u,v,hu,hvt,by omega,by rw [ev]; exact hbound,center_span hj huj hpart⟩

end OMA.A386608

namespace OMA.A386608Runs

open OMA.S_oeis_a386608

private theorem sum_nonneg_of_all_pos (l : List ℤ) (h : ∀ x ∈ l, 0 < x) : 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons]
    exact add_nonneg (le_of_lt (h x (by simp))) (ih (fun y hy => h y (by simp [hy])))

private theorem sum_pos_of_all_pos (l : List ℤ) (hne : l ≠ []) (h : ∀ x ∈ l, 0 < x) : 0 < l.sum := by
  cases l with
  | nil => contradiction
  | cons x xs =>
    rw [List.sum_cons]
    exact add_pos_of_pos_of_nonneg (h x (by simp))
      (sum_nonneg_of_all_pos xs (fun y hy => h y (by simp [hy])))

private theorem getLastD_cons_of_ne_nil (x : ℤ) (l : List ℤ) (hne : l ≠ []) :
    (x :: l).getLastD 0 = l.getLastD 0 := by
  rw [List.getLastD_cons]
  simp only [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some]

/-- The run currently being accumulated, ending at the first nonpositive entry or at the list end. -/
private def firstRun (acc s : ℤ) (l : List ℤ) : Prop :=
  ∃ block post, l = block ++ post ∧ (∀ x ∈ block, 0 < x) ∧
    post.headD 0 ≤ 0 ∧ 0 < acc + block.sum ∧ acc + block.sum = s

/-- A complete positive run following a nonempty prefix in the list. -/
private def laterRun (s : ℤ) (l : List ℤ) : Prop :=
  ∃ pre block post, l = pre ++ block ++ post ∧ pre ≠ [] ∧ block ≠ [] ∧
    (∀ x ∈ block, 0 < x) ∧ pre.getLastD 0 ≤ 0 ∧ post.headD 0 ≤ 0 ∧ block.sum = s

private theorem firstRun_pos (acc s x : ℤ) (xs : List ℤ) (hx : 0 < x) :
    firstRun acc s (x :: xs) ↔ firstRun (acc + x) s xs := by
  constructor
  · rintro ⟨block, post, heq, hpos, hpost, hsum, hs⟩
    cases block with
    | nil =>
      have hpost' : post = x :: xs := by simpa using heq.symm
      rw [hpost', List.headD_cons] at hpost
      omega
    | cons y block =>
      obtain ⟨rfl, htail⟩ := List.cons.inj heq
      refine ⟨block, post, htail, fun z hz => hpos z (by simp [hz]), hpost, ?_, ?_⟩
      · simpa [List.sum_cons, add_assoc] using hsum
      · simpa [List.sum_cons, add_assoc] using hs
  · rintro ⟨block, post, heq, hpos, hpost, hsum, hs⟩
    refine ⟨x :: block, post, congrArg (List.cons x) heq, ?_, hpost, ?_, ?_⟩
    · intro z hz
      simp only [List.mem_cons] at hz
      exact hz.elim (fun h => h ▸ hx) (hpos z)
    · simpa [List.sum_cons, add_assoc] using hsum
    · simpa [List.sum_cons, add_assoc] using hs

private theorem laterRun_pos (s x : ℤ) (xs : List ℤ) (hx : 0 < x) :
    laterRun s (x :: xs) ↔ laterRun s xs := by
  constructor
  · rintro ⟨pre, block, post, heq, hpre, hblock, hpos, hlast, hpost, hs⟩
    cases pre with
    | nil => contradiction
    | cons y pre =>
      obtain ⟨rfl, htail⟩ := List.cons.inj heq
      have hpre' : pre ≠ [] := by
        rintro rfl
        simp at hlast
        omega
      rw [getLastD_cons_of_ne_nil _ _ hpre'] at hlast
      exact ⟨pre, block, post, htail, hpre', hblock, hpos, hlast, hpost, hs⟩
  · rintro ⟨pre, block, post, heq, hpre, hblock, hpos, hlast, hpost, hs⟩
    exact ⟨x :: pre, block, post, congrArg (List.cons x) heq, by simp, hblock,
      hpos, (getLastD_cons_of_ne_nil _ _ hpre).symm ▸ hlast, hpost, hs⟩

private theorem firstRun_nonpos (acc s x : ℤ) (xs : List ℤ) (hx : x ≤ 0) :
    firstRun acc s (x :: xs) ↔ 0 < acc ∧ acc = s := by
  constructor
  · rintro ⟨block, post, heq, hpos, _, hsum, hs⟩
    cases block with
    | nil => simpa using And.intro hsum hs
    | cons y block =>
      have hxy := (List.cons.inj heq).1
      subst y
      exact (not_lt_of_ge hx (hpos x (by simp))).elim
  · rintro ⟨hacc, rfl⟩
    exact ⟨[], x :: xs, rfl, by simp, hx, by simpa, by simp⟩

private theorem laterRun_nonpos (s x : ℤ) (xs : List ℤ) (hx : x ≤ 0) :
    laterRun s (x :: xs) ↔ firstRun 0 s xs ∨ laterRun s xs := by
  constructor
  · rintro ⟨pre, block, post, heq, hpre, hblock, hpos, hlast, hpost, hs⟩
    cases pre with
    | nil => contradiction
    | cons y pre =>
      obtain ⟨rfl, htail⟩ := List.cons.inj heq
      by_cases hpre' : pre = []
      · subst pre
        refine Or.inl ⟨block, post, htail, hpos, hpost, ?_, ?_⟩
        · simpa using sum_pos_of_all_pos block hblock hpos
        · simpa using hs
      · rw [getLastD_cons_of_ne_nil _ _ hpre'] at hlast
        exact Or.inr ⟨pre, block, post, htail, hpre', hblock, hpos, hlast, hpost, hs⟩
  · rintro (⟨block, post, heq, hpos, hpost, hsum, hs⟩ |
           ⟨pre, block, post, heq, hpre, hblock, hpos, hlast, hpost, hs⟩)
    · have hblock : block ≠ [] := by
        rintro rfl
        simp at hsum
      exact ⟨[x], block, post, congrArg (List.cons x) heq, by simp, hblock,
        hpos, hx, hpost, by simpa using hs⟩
    · exact ⟨x :: pre, block, post, congrArg (List.cons x) heq, by simp, hblock,
        hpos, (getLastD_cons_of_ne_nil _ _ hpre).symm ▸ hlast, hpost, hs⟩

private theorem mem_posRunSumsAux_acc (acc s : ℤ) (l : List ℤ) :
    s ∈ posRunSumsAux acc l ↔ firstRun acc s l ∨ laterRun s l := by
  induction l generalizing acc with
  | nil =>
    have hfirst : firstRun acc s [] ↔ 0 < acc ∧ acc = s := by
      constructor
      · rintro ⟨block, post, heq, _, _, hsum, hs⟩
        have hblock : block = [] := (List.append_eq_nil_iff.mp heq.symm).1
        subst block
        simpa using And.intro hsum hs
      · rintro ⟨hacc, rfl⟩
        exact ⟨[], [], rfl, by simp, by simp, by simpa, by simp⟩
    have hlater : ¬ laterRun s [] := by
      rintro ⟨pre, block, post, heq, hpre, _, _, _, _, _⟩
      exact hpre ((List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp heq.symm).1).1)
    by_cases hacc : 0 < acc <;> simp [posRunSumsAux, hacc, hfirst, hlater, eq_comm]
  | cons x xs ih =>
    by_cases hx : 0 < x
    · rw [posRunSumsAux, if_pos hx, ih, firstRun_pos _ _ _ _ hx, laterRun_pos _ _ _ hx]
    · rw [posRunSumsAux, if_neg hx, List.mem_append, ih, firstRun_nonpos _ _ _ _ (le_of_not_gt hx),
        laterRun_nonpos _ _ _ (le_of_not_gt hx)]
      by_cases hacc : 0 < acc <;> simp [hacc, eq_comm]

theorem mem_posRunSumsAux_iff (s : ℤ) (l : List ℤ) :
    s ∈ posRunSumsAux 0 l ↔
      ∃ pre block post, l = pre ++ block ++ post ∧ block ≠ [] ∧
        (∀ x ∈ block, 0 < x) ∧ pre.getLastD 0 ≤ 0 ∧ post.headD 0 ≤ 0 ∧ block.sum = s := by
  rw [mem_posRunSumsAux_acc]
  constructor
  · rintro (⟨block, post, heq, hpos, hpost, hsum, hs⟩ |
          ⟨pre, block, post, heq, _, hblock, hpos, hpre, hpost, hs⟩)
    · have hblock : block ≠ [] := by
        rintro rfl
        simp at hsum
      exact ⟨[], block, post, heq, hblock, hpos, by simp, hpost, by simpa using hs⟩
    · exact ⟨pre, block, post, heq, hblock, hpos, hpre, hpost, hs⟩
  · rintro ⟨pre, block, post, heq, hblock, hpos, hpre, hpost, hs⟩
    by_cases hpre' : pre = []
    · subst pre
      refine Or.inl ⟨block, post, heq, hpos, hpost, ?_, ?_⟩
      · simpa using sum_pos_of_all_pos block hblock hpos
      · simpa using hs
    · exact Or.inr ⟨pre, block, post, heq, hpre', hblock, hpos, hpre, hpost, hs⟩

theorem positive_interval_contained (pre block post : List ℤ) (a b : ℕ)
    (hpre : pre.getLastD 0 ≤ 0) (hpost : post.headD 0 ≤ 0)
    (hleft : a < pre.length + block.length) (hright : pre.length < b)
    (hpos : ∀ i, a ≤ i → i < b → 0 < (pre ++ block ++ post).getD i 0) :
    pre.length ≤ a ∧ b ≤ pre.length + block.length := by
  constructor
  · by_contra! h
    have hi : pre.length - 1 < pre.length := by omega
    have hp := hpos (pre.length - 1) (by omega) (by omega)
    rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append _ _ _ _ hi,
      List.getD_eq_getElem?_getD, ← List.getLast?_eq_getElem?, ← List.getLastD_eq_getLast?] at hp
    exact (not_lt_of_ge hpre) hp
  · by_contra! h
    have hp := hpos (pre.length + block.length) (by omega) h
    rw [List.getD_append_right _ _ _ _ (by simp), List.length_append, Nat.sub_self,
      ← List.headD_eq_getD] at hp
    exact (not_lt_of_ge hpost) hp

theorem length_le_sum_of_all_pos (l : List ℤ) (h : ∀ x ∈ l, 0 < x) :
    (l.length : ℤ) ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    simp only [List.length_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
    omega

theorem mem_posRunSumsAux_of_unit_span (l : List ℤ) (u v : ℕ)
    (huv : u < v) (hv : v ≤ l.length)
    (hunit : ∀ i, u ≤ i → i < v → l.getD i 0 = 1)
    (hleft : 0 < u → l.getD (u - 1) 0 ≤ 0)
    (hright : l.getD v 0 ≤ 0) :
    ((v - u : ℕ) : ℤ) ∈ posRunSumsAux 0 l := by
  let pre := l.take u
  let block := (l.drop u).take (v - u)
  let post := l.drop v
  have hpreLen : pre.length = u := List.length_take_of_le (by omega)
  have hlen : block.length = v - u := by
    apply List.length_take_of_le
    rw [List.length_drop]
    omega
  have hsplit : l = pre ++ block ++ post := by
    have hdrop : (l.drop u).drop (v - u) = l.drop v := by
      rw [List.drop_drop, Nat.add_sub_of_le huv.le]
    change l = l.take u ++ (l.drop u).take (v - u) ++ l.drop v
    rw [List.append_assoc, ← hdrop, List.take_append_drop, List.take_append_drop]
  have hentries : ∀ z ∈ block, z = 1 := by
    intro z hz
    obtain ⟨i, hi, hzi⟩ := List.getElem_of_mem hz
    have heq : block[i]? = some z := by
      rw [List.getElem?_eq_getElem hi, hzi]
    change ((l.drop u).take (v - u))[i]? = some z at heq
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop] at heq
    have hval := hunit (u + i) (by omega) (by omega)
    rwa [List.getD_eq_getElem?_getD, heq] at hval
  apply (mem_posRunSumsAux_iff _ _).2
  refine ⟨pre, block, post, hsplit, ?_, ?_, ?_, ?_, ?_⟩
  · intro hempty
    have hzero : block.length = 0 := by rw [hempty]; rfl
    omega
  · intro z hz
    rw [hentries z hz]
    decide
  · by_cases hu : u = 0
    · simp [pre, hu]
    · rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, hpreLen]
      change ((l.take u)[u - 1]?).getD 0 ≤ 0
      rw [List.getElem?_take_of_lt (by omega), ← List.getD_eq_getElem?_getD]
      exact hleft (by omega)
  · rw [List.headD_eq_getD, List.getD_eq_getElem?_getD]
    change ((l.drop v)[0]?).getD 0 ≤ 0
    rw [List.getElem?_drop, Nat.add_zero, ← List.getD_eq_getElem?_getD]
    exact hright
  · have hrep : block = List.replicate (v - u) (1 : ℤ) :=
      List.eq_replicate_iff.mpr ⟨hlen, hentries⟩
    rw [hrep, List.sum_replicate_int, mul_one]

end OMA.A386608Runs


namespace OMA.A386608
open OMA.S_oeis_a386608 OMA.A386608Runs

lemma part_bound {j : ℕ} (hj : 1 ≤ j) {s : ℤ} (hs : s ∈ srsPartsList j) :
    ∃ n : ℕ, j ≤ n^2 ∧ (n:ℤ) ≤ s := by
  unfold srsPartsList at hs
  obtain ⟨pre,block,post,hdecomp,hne,hpositive,hpre,hpost,hsum⟩ :=
    (mem_posRunSumsAux_iff s (srsWidthsFull j)).mp hs
  obtain ⟨z,rest,rfl⟩ : ∃ z rest, block=z::rest := by
    cases block with
    | nil => contradiction
    | cons z rest => exact ⟨z,rest,rfl⟩
  let t := pre.length
  have hlen := full_length hj
  rw [hdecomp] at hlen
  simp only [List.length_append,List.length_cons] at hlen
  have ht : t<2*j-1 := by dsimp [t]; omega
  have hz : (srsWidthsFull j)[t]?=some z := by
    rw [hdecomp,List.getElem?_append_left (by simp [t]),List.getElem?_append_right (by simp [t])]
    simp [t]
  obtain ⟨u,v,hlu,hvt,hv,hsq,hspan⟩ := large_positive_span hj ht hz (hpositive z (by simp))
  have subset := positive_interval_contained pre (z::rest) post u v hpre hpost
    (by simp [t] at hlu ⊢; omega) (by simpa only [t] using hvt) (by
      intro r hrl hru
      obtain ⟨w,hw,hwp⟩ := hspan r hrl hru
      rw [← hdecomp, List.getD_eq_getElem?_getD, hw]
      exact hwp)
  have hlength : v-u ≤ (z::rest).length := by omega
  have hsum' := length_le_sum_of_all_pos (z::rest) hpositive
  refine ⟨v-u,hsq,?_⟩
  rw [← hsum]
  exact (show (↑(v-u):ℤ) ≤ ↑(z::rest).length by exact_mod_cast hlength).trans hsum'

end OMA.A386608

namespace OMA.A377654CountData

/-- OEIS A003056(`j`): largest `c` with `c * (c + 1) <= 2 * j`. -/
def srsRowLen (j : ℕ) : ℕ :=
  (Nat.sqrt (8 * j + 1) - 1) / 2

/-- OEIS A235791(`j`, `k`) = `ceil((j + 1) / k - (k + 1) / 2)` for `1 <= k <= srsRowLen j`,
and `0` otherwise. -/
def srsLegTail (j k : ℕ) : ℕ :=
  if 1 ≤ k ∧ k * (k + 1) ≤ 2 * j then
    (2 * (j + 1) - k * (k + 1) + 2 * k - 1) / (2 * k)
  else
    0

/-- OEIS A237048(`j`, `i`): `1` if `i` is odd and `i | j`, or `i` is even and `i | (j - i / 2)`;
otherwise `0`. -/
def a237048 (j i : ℕ) : ℤ :=
  if i % 2 = 1 then
    if i ∣ j then 1 else 0
  else
    if i ∣ (j - i / 2) then 1 else 0

/-- OEIS A249223(`j`, `k`): width of the `k`-th leg of `SRS(j)`. -/
def srsLegWidth (j k : ℕ) : ℤ :=
  ∑ i ∈ Finset.Icc 1 k, (if i % 2 = 1 then a237048 j i else -a237048 j i)

/-- The left half (length `j`) of the full width list of `SRS(j)` (OEIS A249351),
repeating each leg width `srsLegWidth j k` by its leg length `srsLegTail j k - srsLegTail j (k + 1)`. -/
def srsWidthsHalf (j : ℕ) : List ℤ :=
  ((List.range (srsRowLen j)).map fun idx =>
    let k := idx + 1
    List.replicate (srsLegTail j k - srsLegTail j (k + 1)) (srsLegWidth j k)).flatten

/-- The full palindromic width list (length `2 * j - 1`) of `SRS(j)` (OEIS A249351). -/
def srsWidthsFull (j : ℕ) : List ℤ :=
  let h := srsWidthsHalf j
  h ++ h.reverse.tail

/-- Count the number of maximal contiguous runs of strictly positive entries in a list. -/
def countPosRunsAux (inRun : Bool) : List ℤ → ℕ
  | [] => 0
  | x :: xs =>
      if 0 < x then
        (if inRun then 0 else 1) + countPosRunsAux true xs
      else
        countPosRunsAux false xs

/-- Number of parts in the symmetric representation of `sigma(j)` (OEIS A237271). -/
def srsNumParts (j : ℕ) : ℕ :=
  countPosRunsAux false (srsWidthsFull j)

/-- Sorted list of positive divisors of `j`. -/
def sortedDivisors (j : ℕ) : List ℕ :=
  (List.range (j + 1)).filter fun d => 1 ≤ d ∧ d ∣ j

/-- Number of maximal 2-dense sublists of the sorted divisors of `j` (OEIS A174973):
`1` plus the number of consecutive divisor pairs `(d_i, d_{i+1})` with `d_{i+1} > 2 * d_i`. -/
def countDenseGaps : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (if 2 * a < b then 1 else 0) + countDenseGaps (b :: rest)

/-- Number of 2-dense sublists of positive divisors of `j`. -/
def numTwoDenseSublists (j : ℕ) : ℕ :=
  if j = 0 then 0 else 1 + countDenseGaps (sortedDivisors j)

end OMA.A377654CountData

namespace OMA.A377654CountWidth

open OMA.A377654CountData

/-! ### Part 1: 2-adic factorization, `srsRowLen`, and positive leg lengths -/

lemma exists_two_pow_mul_odd (k : ℕ) (hk : 1 ≤ k) :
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

lemma srsRowLen_spec {j : ℕ} (hj : 1 ≤ j) :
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

lemma srsRowLen_eq_of {j c : ℕ} (hj : 1 ≤ j)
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

lemma srsLegTail_succ_rowLen {j : ℕ} (hj : 1 ≤ j) :
    srsLegTail j (srsRowLen j + 1) = 0 := by
  rcases srsRowLen_spec hj with ⟨_, _, hlt⟩
  unfold srsLegTail
  have hnot : ¬ (1 ≤ srsRowLen j + 1 ∧ (srsRowLen j + 1) * (srsRowLen j + 1 + 1) ≤ 2 * j) := by
    rw [show srsRowLen j + 1 + 1 = srsRowLen j + 2 by omega]
    omega
  rw [if_neg hnot]

lemma srsLegTail_pos {j k : ℕ} (hj : 1 ≤ j) (hk1 : 1 ≤ k) (hkc : k ≤ srsRowLen j) :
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

lemma srsLegTail_sub_pos {j k : ℕ} (hj : 1 ≤ j) (hk1 : 1 ≤ k) (hkc : k ≤ srsRowLen j) :
    1 ≤ srsLegTail j k - srsLegTail j (k + 1) := by
  by_cases hlt : k < srsRowLen j
  · have := srsLegTail_strict_anti hj hk1 hlt; omega
  · have heq : k = srsRowLen j := by omega
    subst heq
    rw [srsLegTail_succ_rowLen hj]
    have := srsLegTail_pos hj hk1 le_rfl
    omega

lemma srsWidthsHalf_len {j : ℕ} (hj : 1 ≤ j) :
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

lemma srsLegWidth_eq_card_sub {j m q k : ℕ} (hq : Odd q) (hj : j = 2 ^ m * q)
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

def countPosToZero : List ℤ → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: rest => (if 0 < x ∧ y = 0 then 1 else 0) + countPosToZero (y :: rest)

def countZeroToPos : List ℤ → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: rest => (if x = 0 ∧ 0 < y then 1 else 0) + countZeroToPos (y :: rest)

lemma countPosRunsAux_eq_countZeroToPos_of_nonneg (l : List ℤ)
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

lemma countZeroToPos_reverse (l : List ℤ) :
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

lemma countDenseGaps_eq_card (j : ℕ) (hj : 1 ≤ j) :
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

lemma denseGaps_eq_odd_gaps {j m q : ℕ} (hq : Odd q) (hj : j = 2 ^ m * q) :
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

lemma srsNumParts_eq_numTwoDenseSublists {j : ℕ} (hj : 1 ≤ j) :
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



end OMA.A377654CountWidth

namespace OMA.A377654CountMain
open Finset OMA.A377654CountData OMA.A377654CountWidth

def Separated (q B : ℕ) : Prop :=
  ∀ d ∈ q.divisors, ∀ e ∈ q.divisors, d < e → B*d < e

theorem oddDivisors {j m q : ℕ} (hq : Odd q) (hj : j = 2^m*q) :
    (j.divisors.filter fun d => d % 2 = 1) = q.divisors := by
  have qpos := hq.pos
  have jpos : 0 < j := by rw [hj]; positivity
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨hd, ho⟩
    rw [hj] at hd
    have co : d.Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr ho)
    exact ⟨(co.pow_right m).dvd_of_dvd_mul_left hd.1,qpos.ne'⟩
  · intro hd
    exact ⟨⟨hj ▸ dvd_mul_of_dvd_right hd.1 _,jpos.ne'⟩, Nat.odd_iff.mp (Odd.of_dvd_nat hq hd.1)⟩

theorem dense_eq_iff {j m q : ℕ} (hq : Odd q) (hj : j = 2^m*q)
    (hjp : 1 ≤ j) :
    numTwoDenseSublists j = q.divisors.card ↔ Separated q (2^(m+1)) := by
  classical
  let B := 2^(m+1)
  let gaps := q.divisors.filter (fun d => d < q ∧ ∀ e ∈ q.divisors, ¬ (d < e ∧ e ≤ B*d))
  have qself : q ∈ q.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl,hq.pos.ne'⟩
  have subset : gaps ⊆ q.divisors.erase q := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hmem,hlt,_⟩
    exact Finset.mem_erase.mpr ⟨hlt.ne,hmem⟩
  have full : (q.divisors.erase q).card + 1 = q.divisors.card := Finset.card_erase_add_one qself
  unfold numTwoDenseSublists
  rw [if_neg (by omega : j ≠ 0), countDenseGaps_eq_card j hjp, denseGaps_eq_odd_gaps hq hj]
  change 1+gaps.card = q.divisors.card ↔ Separated q B
  constructor
  · intro eq d hd e he lt
    have dlt : d < q := lt_of_lt_of_le lt (Nat.le_of_dvd hq.pos (Nat.mem_divisors.mp he).1)
    have eqs := Finset.eq_of_subset_of_card_le subset (by omega)
    have hgap : d ∈ gaps := eqs ▸ (show d ∈ q.divisors.erase q from Finset.mem_erase.mpr ⟨dlt.ne,hd⟩)
    exact lt_of_not_ge (fun h => (Finset.mem_filter.mp hgap).2.2 e he ⟨lt,h⟩)
  · intro sep
    have back : q.divisors.erase q ⊆ gaps := by
      intro d hd
      obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hd
      have hlt := lt_of_le_of_ne (Nat.le_of_dvd hq.pos (Nat.mem_divisors.mp hmem).1) hne
      exact Finset.mem_filter.mpr ⟨hmem,hlt,fun e he ⟨hl,hu⟩ => (sep d hmem e he hl).not_ge hu⟩
    rw [Finset.Subset.antisymm subset back, add_comm, full]

end OMA.A377654CountMain

namespace OMA.A377654CountMain
open OMA.A377654CountData OMA.A377654CountWidth

lemma dense_le_odd {j m q : ℕ} (hq : Odd q) (hj : j=2^m*q) (hjp : 1 ≤ j) :
    numTwoDenseSublists j ≤ q.divisors.card := by
  classical
  let B := 2^(m+1)
  let gaps := q.divisors.filter (fun d => d < q ∧ ∀ e ∈ q.divisors, ¬ (d < e ∧ e ≤ B*d))
  have qself : q ∈ q.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl,hq.pos.ne'⟩
  have subset : gaps ⊆ q.divisors.erase q := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hmem,hlt,_⟩
    exact Finset.mem_erase.mpr ⟨hlt.ne,hmem⟩
  have full : (q.divisors.erase q).card + 1 = q.divisors.card := Finset.card_erase_add_one qself
  unfold numTwoDenseSublists
  rw [if_neg (by omega : j ≠ 0), countDenseGaps_eq_card j hjp, denseGaps_eq_odd_gaps hq hj]
  change 1+gaps.card ≤ q.divisors.card
  have hle := Finset.card_le_card subset
  omega

lemma count_eq_iff {j : ℕ} (hj : 1 ≤ j) :
    srsNumParts j = j.divisors.card ↔ (Odd j ∧ Separated j 2) := by
  rw [srsNumParts_eq_numTwoDenseSublists hj]
  by_cases ho : Odd j
  · have hh : j=2^0*j := by simp
    have hh' := dense_eq_iff ho hh hj
    simpa [ho] using hh'
  · simp only [ho, false_and, iff_false]
    obtain ⟨m,q,hq,hfact⟩ := exists_two_pow_mul_odd j hj
    have hm : m≠0 := by
      intro e; subst m; simp at hfact; exact ho (hfact ▸ hq)
    have hdiv : 2 ∣ j := by
      rw [hfact, show m=(m-1)+1 by omega, pow_succ', mul_assoc]
      exact dvd_mul_right _ _
    have hm2 : 2 ∈ j.divisors := Nat.mem_divisors.mpr ⟨hdiv,by omega⟩
    have hfilter : (j.divisors.filter fun d => d % 2 = 1) ⊂ j.divisors := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,?_⟩
      intro he
      have hmem : 2 ∈ j.divisors.filter fun d => d%2=1 := by rwa [he]
      have := (Finset.mem_filter.mp hmem).2
      norm_num at this
    have hlt := Finset.card_lt_card hfilter
    rw [oddDivisors hq hfact] at hlt
    have hle := dense_le_odd hq hfact hj
    omega

end OMA.A377654CountMain

namespace OMA.A377654
open OMA.S_oeis_a377654
open OMA.S_oeis_a386608 (srsRowLen a237048 srsLegWidth srsLegTail)
open OMA.A240062Proof (srsRowLen_spec srsLegTail_succ_rowLen)
open OMA.A386608 (row_bound)

def stepWidth (j : ℕ) (w : ℤ) (k : ℕ) : ℤ :=
  if ((j : ℤ) - (k * (k + 1) / 2 : ℕ)) % (k : ℤ) = 0 then
    w + if k % 2 = 1 then 1 else -1
  else w

lemma width_step_eq {j k : ℕ} (hj : 1 ≤ j) (hk : 2 ≤ k) (hc : k ≤ row j) :
    stepWidth j (srsLegWidth j (k-1)) k = srsLegWidth j k := by
  have htri : k*(k+1) ≤ 2*j := row_bound hj hc
  have htri' : k*(k+1)/2 ≤ j := by omega
  unfold stepWidth srsLegWidth
  rw [show k=k-1+1 by omega] at hc ⊢
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k-1+1)]
  rw [show k-1+1=k by omega]
  have check : (((j : ℤ) - (k*(k+1)/2:ℕ)) % (k:ℤ) = 0) ↔
      (if k%2=1 then k ∣ j else k ∣ j-k/2) := by
    by_cases ho : k%2=1
    · have he : k*(k+1)/2 = k*((k+1)/2) := by
        have H : k+1=2*((k+1)/2) := by omega
        have HH : 2*(k*((k+1)/2)) = k*(k+1) := calc
          _ = k*(2*((k+1)/2)) := by ring
          _ = _ := congrArg (k*·) H.symm
        omega
      rw [if_pos ho, he, Int.sub_emod]
      simp only [Nat.cast_mul, Int.mul_emod_right, sub_zero, Int.emod_emod]
      exact_mod_cast (Int.dvd_iff_emod_eq_zero (a := (k:ℤ)) (b := (j:ℤ))).symm
    · have he : k*(k+1)/2 = k*(k/2)+k/2 := by
        have h : k=2*(k/2) := by omega
        have hi : k*(k+1)=2*(k*(k/2)+k/2) := by
          calc
            k*(k+1)=k*k+k := by ring
            _ = k*(2*(k/2))+2*(k/2) := congrArg (fun y => k*y+y) h
            _ = _ := by ring
        omega
      have hhalf : k/2≤j := by
        have hlt : k≤2*j := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans htri
        omega
      rw [if_neg ho, he]
      have eq : ((j:ℤ) - ↑(k*(k/2)+k/2)) = ↑(j-k/2) - (k:ℤ) * ↑(k/2) := by
        push_cast [Nat.cast_sub hhalf]
        ring
      rw [eq, Int.sub_emod]
      simp only [Int.mul_emod_right,sub_zero,Int.emod_emod]
      exact_mod_cast (Int.dvd_iff_emod_eq_zero (a := (k:ℤ)) (b := (↑(j-k/2):ℤ))).symm
  by_cases h : ((j : ℤ) - (k*(k+1)/2:ℕ)) % (k:ℤ) = 0
  · rw [if_pos h]
    have hd := check.mp h
    by_cases ho : k%2=1
    · simpa [a237048, ho] using (if_pos ho : (if k%2=1 then k ∣ j else k ∣ j-k/2) = (k ∣ j)) ▸ hd
    · have hd' : k ∣ j-k/2 := by simpa [ho] using hd
      simp [a237048,ho,hd']
  · rw [if_neg h]
    have hd := fun hi => h (check.mpr hi)
    by_cases ho : k%2=1
    · have hd' : ¬ k ∣ j := by simpa [ho] using hd
      simp [a237048,ho,hd']
    · have hd' : ¬ k ∣ j-k/2 := by simpa [ho] using hd
      simp [a237048,ho,hd']

lemma width_one {j : ℕ} (hj : 1 ≤ j) : srsLegWidth j 1 = 1 := by
  simp [srsLegWidth, a237048]

lemma scan_steps {j : ℕ} (hj : 1 ≤ j) : ∀ t k : ℕ, 2 ≤ k → k+t ≤ row j + 1 →
    (List.range' k t).scanl (stepWidth j) (srsLegWidth j (k-1)) =
      (List.range' (k-1) (t+1)).map (srsLegWidth j) := by
  intro t
  induction t with
  | zero => intro k hk h; simp [List.range']
  | succ t ih =>
    intro k hk h
    rw [List.range'_succ, List.scanl_cons, List.range'_succ, List.map_cons]
    have hh := ih (k+1) (by omega) (by omega)
    rw [show k+1-1=k by omega] at hh
    rw [width_step_eq hj hk (by omega), hh]
    simp [show k-1+1=k by omega]

lemma widths_eq {j : ℕ} (hj : 1 ≤ j) : widths j = (List.range' 1 (row j)).map (srsLegWidth j) := by
  have hc : 1 ≤ row j := (srsRowLen_spec hj).1
  have hs := scan_steps hj (row j-1) 2 (by decide) (by omega)
  simp only [show 2-1=1 by decide, width_one hj, show row j-1+1=row j by omega] at hs
  unfold widths
  rw [if_neg (by omega : j≠0)]
  change ((List.range (row j-1)).map (· + 2)).scanl (stepWidth j) 1 = _
  rw [List.range_eq_range', show (fun x : ℕ => x+2) = (2+·) from funext fun x => Nat.add_comm x 2,
    List.map_add_range']
  simpa only [Nat.add_zero] using hs

lemma ceil_tail {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (hc : k ≤ row j+1) :
    Int.ceil (((j : ℚ)+1)/(k:ℚ) - ((k:ℚ)+1)/2) = (srsLegTail j k : ℤ) := by
  have hK : (0:ℚ)<(k:ℚ) := by exact_mod_cast hk
  have he : ((j : ℚ)+1)/(k:ℚ) - ((k:ℚ)+1)/2 = (2*((j:ℚ)+1)-(k:ℚ)*((k:ℚ)+1))/(2*(k:ℚ)) := by
    field_simp
  rw [he]
  by_cases h : k≤row j
  · have htri := row_bound hj h
    let X := 2*(j+1)-k*(k+1)
    let D := 2*k
    have hd : 0<D := by dsimp [D]; omega
    have hX : (X:ℚ)=2*((j:ℚ)+1)-(k:ℚ)*((k:ℚ)+1) := by
      dsimp [X]
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have hD : (D:ℚ)=2*(k:ℚ) := by dsimp [D]; push_cast; ring
    rw [← hX, ← hD]
    unfold srsLegTail
    rw [if_pos ⟨hk,htri⟩]
    change Int.ceil ((X:ℚ)/(D:ℚ)) = (((X+D-1)/D:ℕ):ℤ)
    let z := (X+D-1)/D
    have hd1 : 1≤D := hd
    have hl : z*D ≤ X+D-1 := Nat.div_mul_le_self _ _
    have hu : X+D-1 < (z+1)*D := by
      simpa [z,Nat.mul_comm] using (Nat.lt_mul_div_succ (X+D-1) hd)
    have hl' : z*D < X+D := by omega
    have hu' : X ≤ z*D := by
      rw [Nat.add_mul,one_mul] at hu
      omega
    apply Int.ceil_eq_iff.mpr
    norm_cast
    apply And.intro
    · apply (lt_div_iff₀ (by exact_mod_cast hd : (0:ℚ)<(D:ℚ))).mpr
      have : (z:ℚ)*(D:ℚ)<(X:ℚ)+(D:ℚ) := by exact_mod_cast hl'
      push_cast
      nlinarith
    · apply (div_le_iff₀ (by exact_mod_cast hd : (0:ℚ)<(D:ℚ))).mpr
      exact_mod_cast hu'
  · have hrow := (srsRowLen_spec hj).2
    change row j*(row j+1) ≤ 2*j ∧ 2*j<(row j+1)*(row j+2) at hrow
    have hk' : k=row j+1 := by omega
    have hu : 2*(j+1) ≤ k*(k+1) := by
      have parity : Even (k*(k+1)) := by
        rw [Nat.even_mul, Nat.even_iff, Nat.even_iff]
        omega
      have hstrict : 2*j<k*(k+1) := by simpa [hk'] using hrow.2
      obtain ⟨t,ht⟩ := parity
      omega
    have hl : k*(k+1) < 2*(j+1)+2*k := by
      have he' : k*(k+1) = row j*(row j+1)+2*k := by rw [hk']; ring
      omega
    have ht : srsLegTail j k=0 := hk' ▸ srsLegTail_succ_rowLen hj
    rw [ht,Nat.cast_zero]
    apply Int.ceil_eq_iff.mpr
    push_cast
    have hl' : (k:ℚ)*((k:ℚ)+1)<2*((j:ℚ)+1)+2*(k:ℚ) := by exact_mod_cast hl
    have hu' : 2*((j:ℚ)+1) ≤ (k:ℚ)*((k:ℚ)+1) := by exact_mod_cast hu
    exact ⟨(lt_div_iff₀ (by positivity)).mpr (by nlinarith), (div_le_iff₀ (by positivity)).mpr (by nlinarith)⟩

def legLength (j k : ℕ) : ℕ := srsLegTail j k - srsLegTail j (k+1)

lemma leg_tail_mono_succ {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (hc : k ≤ row j) :
    srsLegTail j (k+1) ≤ srsLegTail j k := by
  by_cases h : k < row j
  · exact (OMA.A240062Proof.srsLegTail_strict_anti hj hk h).le
  · have he : k = row j := by omega
    rw [he, show srsLegTail j (row j+1)=0 from srsLegTail_succ_rowLen hj]
    exact Nat.zero_le _

lemma legs_eq {j : ℕ} (hj : 1 ≤ j) : legs j = (List.range' 1 (row j)).map (fun k => (legLength j k : ℤ)) := by
  unfold legs
  rw [List.range_eq_range', show (1:ℕ)=1+0 by simp, ← List.map_add_range', List.map_map]
  apply List.map_congr_left
  intro i hi
  have hi' : i < row j := by simpa [List.mem_range', Nat.zero_add] using hi
  have hk : 1 ≤ i+1 := by omega
  have hc : i+1 ≤ row j := by omega
  simp only [Function.comp_apply,Nat.add_comm 1 i]
  have ce1 := ceil_tail hj hk (by omega : i+1 ≤ row j+1)
  have ce2 := ceil_tail hj (by omega : 1 ≤ i+1+1) (by omega : i+1+1 ≤ row j+1)
  unfold legLength
  rw [Nat.cast_sub (leg_tail_mono_succ hj hk hc)]
  have result := congrArg₂ (fun x y : ℤ => x-y) ce1 ce2
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, zero_add, add_assoc, show (1:ℚ)+1=2 by norm_num,
    show (1:ℚ)+2=3 by norm_num, show (2:ℚ)+1=3 by norm_num] using result

lemma half_weights_eq {j : ℕ} (hj : 1 ≤ j) :
    (List.zipWith (·*·) (widths j) (legs j)) =
      (List.range' 1 (row j)).map (fun k => srsLegWidth j k * (legLength j k : ℤ)) := by
  rw [widths_eq hj,legs_eq hj,List.zipWith_map,List.zipWith_self]

end OMA.A377654

namespace OMA.A377654WeightedRuns

open OMA.S_oeis_a386608 (posRunSumsAux)
open OMA.S_oeis_a377654 (runsBy prependRun)

private theorem fold_positive_replicate (acc w : ℤ) (hw : 0 < w) (k : ℕ) (rest : List ℤ) :
    posRunSumsAux acc (List.replicate k w ++ rest) =
      posRunSumsAux (acc + (k : ℤ) * w) rest := by
  induction k generalizing acc with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, posRunSumsAux, if_pos hw]
    rw [ih, Nat.cast_succ]
    congr 1
    ring

private theorem fold_nonpos_replicate (w : ℤ) (hw : w ≤ 0) (k : ℕ) (rest : List ℤ) :
    posRunSumsAux 0 (List.replicate k w ++ rest) = posRunSumsAux 0 rest := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simpa only [List.replicate_succ, List.cons_append, posRunSumsAux,
      if_neg (not_lt_of_ge hw), if_neg (lt_irrefl (0 : ℤ)), List.nil_append] using ih

/-- Summing runs of the grouped leg areas is equivalent to summing runs of
unit-length columns. Every geometric leg must have positive length. -/
theorem fold_weighted_legs (legs : List (ℤ × ℕ)) (acc : ℤ)
    (hlen : ∀ p ∈ legs, 0 < p.2) :
    posRunSumsAux acc (legs.flatMap (fun p => List.replicate p.2 p.1)) =
      posRunSumsAux acc (legs.map (fun p => (p.2 : ℤ) * p.1)) := by
  induction legs generalizing acc with
  | nil => rfl
  | cons p legs ih =>
    obtain ⟨w, k⟩ := p
    have hk := hlen (w, k) (by simp)
    have hl : ∀ p ∈ legs, 0 < p.2 := fun p hp => hlen p (by simp [hp])
    have hkZ : 0 < (k : ℤ) := by exact_mod_cast hk
    simp only [List.flatMap_cons, List.map_cons, posRunSumsAux]
    by_cases hw : 0 < w
    · rw [if_pos (mul_pos hkZ hw), fold_positive_replicate _ _ hw, ih _ hl]
    · have hw' := le_of_not_gt hw
      rw [if_neg (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hkZ.le hw'))]
      cases k with
      | zero => simp at hk
      | succ k =>
        simp only [List.replicate_succ, List.cons_append, posRunSumsAux, if_neg hw]
        rw [fold_nonpos_replicate _ hw', ih _ hl]

private def groupedSums (groups : List (List ℤ)) : List ℤ :=
  (groups.filter (fun g => g.headD 0 != 0)).map List.sum

private def withAccumulator (acc : ℤ) : List (List ℤ) → List ℤ
  | [] => if 0 < acc then [acc] else []
  | [] :: rest => (if 0 < acc then [acc] else []) ++ groupedSums rest
  | (x :: xs) :: rest =>
    if 0 < x then (acc + (x :: xs).sum) :: groupedSums rest
    else (if 0 < acc then [acc] else []) ++ groupedSums rest

private theorem runsBy_cons_shape (x : ℤ) (xs : List ℤ) :
    ∃ ys rest, runsBy (fun z => z != 0) (x :: xs) = (x :: ys) :: rest := by
  rw [runsBy]
  cases runsBy (fun z => z != 0) xs with
  | nil => exact ⟨[], [], rfl⟩
  | cons g gs =>
    cases g with
    | nil => exact ⟨[], gs, rfl⟩
    | cons y ys =>
      simp only [prependRun]
      split
      · exact ⟨y :: ys, gs, rfl⟩
      · exact ⟨[], (y :: ys) :: gs, rfl⟩

private theorem groupedSums_cons_pos (x : ℤ) (xs : List ℤ) (rest : List (List ℤ)) (hx : 0 < x) :
    groupedSums ((x :: xs) :: rest) = (x :: xs).sum :: groupedSums rest := by
  unfold groupedSums
  exact congrArg (List.map List.sum)
    (List.filter_cons_of_pos (p := fun g => g.headD 0 != 0) (a := x :: xs) (l := rest)
      (bne_iff_ne.mpr hx.ne'))

private theorem groupedSums_cons_zero (xs : List ℤ) (rest : List (List ℤ)) :
    groupedSums ((0 :: xs) :: rest) = groupedSums rest := by
  simp [groupedSums]

private theorem group_acc_eq (l : List ℤ) (acc : ℤ) (hacc : 0 ≤ acc) (hn : ∀ x ∈ l, 0 ≤ x) :
    posRunSumsAux acc l = withAccumulator acc (runsBy (fun z => z != 0) l) := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    have hx : 0 ≤ x := hn x (by simp)
    have hxs : ∀ y ∈ xs, 0 ≤ y := fun y hy => hn y (by simp [hy])
    cases xs with
    | nil =>
      by_cases hpos : 0 < x
      · simp [posRunSumsAux, runsBy, prependRun, withAccumulator, groupedSums,
          hpos, add_pos_of_nonneg_of_pos hacc hpos]
      · simp [posRunSumsAux, runsBy, prependRun, withAccumulator, groupedSums, hpos]
    | cons y ys =>
      obtain ⟨zs, rest, hr⟩ := runsBy_cons_shape y ys
      have hy : 0 ≤ y := hxs y (by simp)
      rw [posRunSumsAux, runsBy, hr, prependRun]
      by_cases hxp : 0 < x <;> by_cases hyp : 0 < y
      · have hb1 : (x != (0 : ℤ)) = true := bne_iff_ne.mpr hxp.ne'
        have hb2 : (y != (0 : ℤ)) = true := bne_iff_ne.mpr hyp.ne'
        rw [if_pos hxp, ih _ (add_nonneg hacc hx) hxs, hr]
        simp [hb1, hb2, withAccumulator, hxp, hyp, add_assoc]
      · have hy0 : y = 0 := by omega
        subst y
        rw [if_pos hxp, ih _ (add_nonneg hacc hx) hxs, hr]
        simp [hxp.ne', withAccumulator, hxp, groupedSums_cons_zero,
          add_pos_of_nonneg_of_pos hacc hxp]
      · have hx0 : x = 0 := by omega
        subst x
        rw [if_neg (lt_irrefl _), ih _ (le_refl _) hxs, hr]
        simp [hyp.ne', withAccumulator, hyp, groupedSums_cons_pos _ _ _ hyp]
      · have hx0 : x = 0 := by omega
        have hy0 : y = 0 := by omega
        subst x
        subst y
        rw [if_neg (lt_irrefl _), ih _ (le_refl _) hxs, hr]
        simp [withAccumulator]

/-- The registered nonzero-grouping operation agrees with the positive-run
fold when the input values are nonnegative. -/
theorem fold_eq_nonzero_groups (l : List ℤ) (hn : ∀ x ∈ l, 0 ≤ x) :
    posRunSumsAux 0 l =
      ((runsBy (fun x => x != 0) l).filter (fun g => g.headD 0 != 0)).map List.sum := by
  change posRunSumsAux 0 l = groupedSums (runsBy (fun x => x != 0) l)
  rw [group_acc_eq _ _ (le_refl _) hn]
  cases l with
  | nil => rfl
  | cons x xs =>
    obtain ⟨ys, rest, hr⟩ := runsBy_cons_shape x xs
    rw [hr]
    by_cases hx : 0 < x
    · simp [withAccumulator, hx, groupedSums_cons_pos _ _ _ hx]
    · have h0 : x = 0 := le_antisymm (le_of_not_gt hx) (hn x (by simp))
      subst x
      simp [withAccumulator, groupedSums_cons_zero]

end OMA.A377654WeightedRuns


namespace OMA.A377654Correction
open OMA.S_oeis_a386608 (posRunSumsAux)
open OMA.A377654CountData (countPosRunsAux)
open OMA.A377654CountWidth (countPosToZero countZeroToPos countPosRunsAux_eq_countZeroToPos_of_nonneg countZeroToPos_reverse)

abbrev parts := posRunSumsAux 0

lemma fold_length (l : List ℤ) (acc : ℤ) (ha : 0 ≤ acc) :
    (posRunSumsAux acc l).length = countPosRunsAux (decide (0 < acc)) l + if 0 < acc then 1 else 0 := by
  induction l generalizing acc with
  | nil => by_cases hc : 0 < acc <;> simp [posRunSumsAux, countPosRunsAux, hc]
  | cons x xs ih =>
    by_cases hx : 0 < x
    · have hax : 0 < acc+x := by omega
      rw [posRunSumsAux, if_pos hx, ih _ hax.le, countPosRunsAux, if_pos hx]
      by_cases hc : 0 < acc <;> simp [hc,hax] <;> omega
    · rw [posRunSumsAux, if_neg hx, countPosRunsAux, if_neg hx, List.length_append, ih 0 (by simp)]
      by_cases hc : 0 < acc <;> simp [hc] <;> omega

lemma reverse_balance (l : List ℤ) (hn : ∀ x ∈ l, 0 ≤ x) :
    countPosToZero l + (if 0 < l.getLastD 0 then 1 else 0) =
    countZeroToPos l + (if 0 < l.headD 0 then 1 else 0) := by
  induction l with
  | nil => simp [countPosToZero,countZeroToPos]
  | cons x xs ih =>
    cases xs with
    | nil => simp [countPosToZero,countZeroToPos]
    | cons y ys =>
      have hxs := ih (fun z hz => hn z (by simp [hz]))
      have hx0 := hn x (by simp)
      have hy0 := hn y (by simp)
      have hlast : (x::y::ys).getLastD 0 = (y::ys).getLastD 0 := by
        cases ys <;> simp [List.getLastD]
      rw [hlast]
      simp only [List.headD_cons] at hxs ⊢
      change (if 0<x ∧ y=0 then 1 else 0) + countPosToZero (y::ys) + _ =
        (if x=0 ∧ 0<y then 1 else 0) + countZeroToPos (y::ys) + _
      by_cases hx : 0 < x <;> by_cases hy : 0 < y <;>
        simp only [hx,hy,show (x=0) ↔ ¬ 0<x by omega,show (y=0) ↔ ¬ 0<y by omega,
          true_and, false_and, and_true, and_false, not_true, not_false_eq_true, if_true, if_false] at hxs ⊢ <;> omega

lemma fold_as_count (l : List ℤ) (hn : ∀ x ∈ l, 0 ≤ x) :
    (parts l).length = countZeroToPos l + if 0 < l.headD 0 then 1 else 0 := by
  rw [fold_length l 0 (by simp), countPosRunsAux_eq_countZeroToPos_of_nonneg l hn]
  cases l <;> simp [countZeroToPos] <;> omega

lemma fold_length_reverse (l : List ℤ) (hn : ∀ x ∈ l, 0 ≤ x) :
    (parts l.reverse).length = (parts l).length := by
  have hnr : ∀ x ∈ l.reverse, 0 ≤ x := by simpa only [List.mem_reverse] using hn
  rw [fold_as_count _ hnr, fold_as_count _ hn, countZeroToPos_reverse]
  have hl : l.reverse.headD 0 = l.getLastD 0 := by
    rw [List.headD_eq_head?_getD, List.head?_reverse, List.getLastD_eq_getLast?]
  rw [hl]
  exact reverse_balance l hn

lemma fold_append_break (pre rest : List ℤ) (acc x : ℤ) (hx : x≤0) :
    posRunSumsAux acc (pre ++ x::rest) =
      posRunSumsAux acc (pre ++ [x]) ++ parts rest := by
  induction pre generalizing acc with
  | nil =>
    simp [posRunSumsAux,not_lt_of_ge hx]
  | cons y ys ih =>
    simp only [List.cons_append,posRunSumsAux]
    by_cases hy : 0 < y <;> simp only [hy, if_true, if_false, ih, List.append_assoc]

lemma fold_append_last_break (pre : List ℤ) (acc x : ℤ) (hx : x≤0) :
    posRunSumsAux acc (pre ++ [x]) = posRunSumsAux acc pre := by
  induction pre generalizing acc with
  | nil => simp [posRunSumsAux,not_lt_of_ge hx]
  | cons y ys ih =>
    simp only [List.cons_append,posRunSumsAux]
    by_cases hy : 0 < y <;> simp only [hy, if_true, if_false, ih]

lemma fold_before_break (pre suf : List ℤ) (h : suf.headD 0 ≤ 0) :
    parts (pre ++ suf) = parts pre ++ parts suf := by
  cases suf with
  | nil => simp [parts, posRunSumsAux]
  | cons x xs =>
    change x ≤ 0 at h
    unfold parts
    rw [fold_append_break _ _ _ _ h,fold_append_last_break _ _ _ h]
    simp [parts,posRunSumsAux,not_lt_of_ge h]

lemma fold_after_break (pre suf : List ℤ) (h : pre.getLastD 0 ≤ 0) :
    parts (pre ++ suf) = parts pre ++ parts suf := by
  induction pre using List.reverseRecOn with
  | nil => simp [parts,posRunSumsAux]
  | append_singleton pre x ih =>
    have hx : x≤0 := by simpa using h
    unfold parts
    rw [List.append_assoc,List.singleton_append,fold_append_break _ _ _ _ hx]

lemma fold_positive (l rest : List ℤ) (acc : ℤ) (h : ∀ x ∈ l, 0 < x) :
    posRunSumsAux acc (l ++ rest) = posRunSumsAux (acc+l.sum) rest := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs : ∀ y ∈ xs, 0 < y := fun y hy => h y (by simp [hy])
    simp only [List.cons_append,posRunSumsAux,if_pos hx,List.sum_cons]
    rw [ih _ hs,add_assoc]

lemma final_block (pre : List ℤ) : ∃ base endBlock,
    pre = base ++ endBlock ∧ base.getLastD 0 ≤ 0 ∧ ∀ x ∈ endBlock, 0 < x := by
  induction pre using List.reverseRecOn with
  | nil => exact ⟨[],[],by simp,by simp,by simp⟩
  | append_singleton pre x ih =>
    by_cases hx : 0<x
    · obtain ⟨base,p,he,hbase,hp⟩ := ih
      refine ⟨base,p++[x],by rw [he,List.append_assoc],hbase,?_⟩
      intro y hy
      simp only [List.mem_append,List.mem_singleton] at hy
      rcases hy with h | rfl
      · exact hp y h
      · exact hx
    · exact ⟨pre++[x],[],by simp,by simpa using not_lt.mp hx,by simp⟩

lemma fold_center {P B : List ℤ} (x : ℤ) (hx : 0 < x)
    (hP : P.getLastD 0 ≤ 0) (hB : ∀ x ∈ B, 0 < x) :
    parts (P ++ B ++ [x] ++ B.reverse ++ P.reverse) =
      parts P ++ [2*B.sum+x] ++ parts P.reverse := by
  have hr : P.reverse.headD 0 ≤ 0 := by
    rw [List.headD_eq_head?_getD,List.head?_reverse]
    simpa only [List.getLastD_eq_getLast?] using hP
  have hrun : ∀ y ∈ B++[x]++B.reverse, 0<y := by
    intro y hy
    simp only [List.mem_append,List.mem_singleton,List.mem_reverse] at hy
    rcases hy with (h|rfl)|h
    · exact hB y h
    · exact hx
    · exact hB y h
  have hsum : (B++[x]++B.reverse).sum=2*B.sum+x := by simp [List.sum_append]; ring
  have hsum' : 0 < 2*B.sum+x := by
    have hn : 0 ≤ B.sum := List.sum_nonneg (fun y hy => (hB y hy).le)
    omega
  simp only [List.append_assoc]
  rw [fold_after_break _ _ hP]
  conv_lhs => rhs; rw [← List.append_assoc, ← List.append_assoc, fold_before_break _ _ hr]
  have hval : parts (B++[x]++B.reverse) = [2*B.sum+x] := by
    have hh := fold_positive (B++[x]++B.reverse) [] 0 hrun
    rw [List.append_nil,hsum,zero_add,posRunSumsAux,if_pos hsum'] at hh
    exact hh
  rw [hval]

lemma fold_replace_double (pre rest : List ℤ) (acc x : ℤ) (hx : 0<x) :
    posRunSumsAux acc (pre++[x,x]++rest) = posRunSumsAux acc (pre++[2*x]++rest) := by
  have h1 : ∀ y ∈ ([x,x] : List ℤ), 0<y := by simp [hx]
  have h2 : ∀ y ∈ ([2*x] : List ℤ), 0<y := by simp [show 0 < 2*x by omega]
  induction pre generalizing acc with
  | nil =>
    simp only [List.nil_append]
    rw [fold_positive _ _ _ h1, fold_positive _ _ _ h2]
    congr 1
    simp
    ring
  | cons y ys ih =>
    simp only [List.cons_append,posRunSumsAux]
    by_cases hy : 0<y
    · simpa only [if_pos hy,List.append_assoc,List.cons_append] using ih (acc+y)
    · simpa only [if_neg hy,List.append_assoc,List.cons_append] using congrArg (fun r => (if 0<acc then [acc] else [])++r) (ih 0)

lemma modify_at_join (l r : List ℤ) (x : ℤ) (f : ℤ → ℤ) :
    (l++x::r).modify l.length f = l ++ f x :: r := by
  induction l with
  | nil => simp
  | cons y ys ih => simp [ih]

lemma diagonal_correction (half : List ℤ) (hn : ∀ x ∈ half, 0 ≤ x) :
    let areas := parts (half ++ half.reverse)
    parts (half ++ half.reverse.tail) =
      areas.modify ((areas.length-1)/2) (fun s => s-half.getLastD 0) := by
  induction half using List.reverseRecOn with
  | nil => simp [parts,posRunSumsAux]
  | append_singleton pre x ih =>
    simp only [List.reverse_append,List.reverse_singleton,List.singleton_append,List.tail_cons]
    rw [List.getLastD_eq_getLast?, List.getLast?_concat]
    have hx := hn x (by simp)
    by_cases hp : 0 < x
    · obtain ⟨P,B,hpre,hP,hB⟩ := final_block pre
      have hPn : ∀ y ∈ P, 0 ≤ y := by
        intro y hy; apply hn; rw [hpre]; simp [hy]
      have hlen := fold_length_reverse P hPn
      have eqx : parts (pre++[x]++pre.reverse) = parts P ++ [2*B.sum+x] ++ parts P.reverse := by
        rw [hpre,List.reverse_append]
        simpa only [List.append_assoc] using fold_center x hp hP hB
      have eq2 : parts (pre++[x]++x::pre.reverse)=parts P ++ [2*B.sum+2*x] ++ parts P.reverse := by
        have ha : 0<2*x := by omega
        rw [hpre,List.reverse_append]
        have rep : (P++B)++[x]++x::(B.reverse++P.reverse) =
            (P++B)++[x,x]++B.reverse++P.reverse := by simp [List.append_assoc]
        rw [rep]
        have he := fold_replace_double (P++B) (B.reverse++P.reverse) (0:ℤ) x hp
        simp only [List.append_assoc] at he ⊢
        change parts (P++(B++([x,x]++(B.reverse++P.reverse)))) = _
        unfold parts at *
        rw [he]
        simpa only [List.append_assoc] using fold_center (2*x) ha hP hB
      rw [eqx,eq2]
      have mid : ((parts P ++ [2*B.sum+2*x] ++ parts P.reverse).length-1)/2=(parts P).length := by
        simp only [List.length_append,List.length_singleton,hlen]; omega
      rw [mid]
      simp only [List.append_assoc,List.singleton_append,modify_at_join]
      congr 2
      simp
      ring
    · have hzero : x=0 := by omega
      subst x
      have h1 := fold_append_break pre pre.reverse 0 0 (by simp)
      have h2 := fold_append_break pre (0::pre.reverse) 0 0 (by simp)
      have hh : parts (pre++[0]++pre.reverse) = parts (pre++[0]++0::pre.reverse) := by
        simpa [parts, List.append_assoc, posRunSumsAux] using h1.trans h2.symm
      rw [hh]
      simp only [Option.getD_some,sub_zero]
      rw [show (fun s : ℤ => s)=id by rfl, List.modify_id]

end OMA.A377654Correction

namespace OMA.A377654CenterWidth

open OMA.S_oeis_a377654 (runsBy prependRun widths centralWidthOne widthPattern)

private theorem runsBy_cons_shape {β : Type} [BEq β] (key : ℤ → β) (x : ℤ) (xs : List ℤ) :
    ∃ ys rest, runsBy key (x :: xs) = (x :: ys) :: rest := by
  rw [runsBy]
  cases runsBy key xs with
  | nil => exact ⟨[], [], rfl⟩
  | cons g gs =>
    cases g with
    | nil => exact ⟨[], gs, rfl⟩
    | cons y ys =>
      simp only [prependRun]
      split
      · exact ⟨y :: ys, gs, rfl⟩
      · exact ⟨[], (y :: ys) :: gs, rfl⟩

private theorem splitBy_loop_key {β : Type} [BEq β] (key : ℤ → β)
    (l : List ℤ) (a : ℤ) (g : List ℤ) (gs : List (List ℤ)) :
    List.splitBy.loop (fun x y => key x == key y) l a g gs =
      gs.reverse ++
        match runsBy key (a :: l) with
        | [] => []
        | u :: us => (g.reverse ++ u) :: us := by
  induction l generalizing a g gs with
  | nil => simp [List.splitBy.loop, runsBy, prependRun, List.reverse_cons]
  | cons b l ih =>
    obtain ⟨u, us, hu⟩ := runsBy_cons_shape key b l
    rw [List.splitBy.loop, runsBy, hu, prependRun]
    cases h : (key a == key b) <;> simp [ih, hu, List.append_assoc]

theorem runsBy_eq_splitBy {β : Type} [BEq β] (key : ℤ → β) (xs : List ℤ) :
    runsBy key xs = xs.splitBy (fun x y => key x == key y) := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    rw [List.splitBy, splitBy_loop_key]
    obtain ⟨u, us, hu⟩ := runsBy_cons_shape key x xs
    rw [hu]
    rfl

theorem splitBy_reverse_symmetric (rel : ℤ → ℤ → Bool)
    (hsym : ∀ x y, rel x y = rel y x) (xs : List ℤ) :
    xs.reverse.splitBy rel = ((xs.splitBy rel).map List.reverse).reverse := by
  rw [List.splitBy_eq_iff]
  refine ⟨by rw [← List.reverse_flatten, List.flatten_splitBy], ?_, ?_, ?_⟩
  · simp [List.nil_notMem_splitBy]
  · intro m hm
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hm)
    apply List.isChain_reverse.mpr
    apply (List.isChain_of_mem_splitBy hg).imp
    intro a b hab
    simpa only [hsym b a] using hab
  · rw [List.isChain_reverse, List.isChain_map]
    apply (List.isChain_getLast_head_splitBy rel xs).imp
    intro a b h
    obtain ⟨ha, hb, hab⟩ := h
    refine ⟨by simpa, by simpa, ?_⟩
    rw [List.getLast_reverse, List.head_reverse, hsym]
    exact hab

theorem splitBy_append_of_last_head (rel : ℤ → ℤ → Bool) (xs ys : List ℤ)
    (h : rel (xs.getLastD 0) (ys.headD 0) = false) :
    (xs ++ ys).splitBy rel = xs.splitBy rel ++ ys.splitBy rel := by
  apply List.splitBy_append
  intro a ha b hb
  have ha' : xs.getLast? = some a := ha
  have hb' : ys.head? = some b := hb
  simpa only [List.getLastD_eq_getLast?, List.headD_eq_head?_getD, ha', hb', Option.getD_some] using h

/-- Compress each maximal run of equal widths to one value. -/
def compress (xs : List ℤ) : List ℤ :=
  (runsBy id xs).map fun g => g.headD 0

private theorem compress_eq_splitBy (xs : List ℤ) :
    compress xs = (xs.splitBy (· == ·)).map fun g => g.headD 0 := by
  rw [compress, runsBy_eq_splitBy]
  rfl

private theorem compress_head (xs : List ℤ) :
    (compress xs).headD 0 = xs.headD 0 := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    obtain ⟨u, us, hu⟩ := runsBy_cons_shape id a xs
    rw [compress, hu]
    rfl

private theorem split_eq_run_replicate {xs g : List ℤ} (hg : g ∈ xs.splitBy (· == ·)) :
    g = List.replicate g.length (g.headD 0) := by
  have hchain : g.IsChain (· = ·) := (List.isChain_of_mem_splitBy hg).imp (by simp)
  cases g with
  | nil => rfl
  | cons a g =>
    change (a :: g) = List.replicate (a :: g).length a
    simpa only [List.length_cons, List.replicate_succ] using
      congrArg (List.cons a) ((List.isChain_cons_eq_iff_eq_replicate (a := a) (l := g)).mp hchain)

private theorem compress_reverse (xs : List ℤ) : compress xs.reverse = (compress xs).reverse := by
  simp only [compress_eq_splitBy, splitBy_reverse_symmetric (· == ·) (fun _ _ => Bool.beq_comm),
    List.map_reverse, List.map_map]
  congr 1
  apply List.map_congr_left
  intro g hg
  have hrep := split_eq_run_replicate hg
  conv_lhs => change (g.reverse).headD 0; rw [hrep, List.reverse_replicate]
  rw [← hrep]

private theorem compress_last (xs : List ℤ) : (compress xs).getLastD 0 = xs.getLastD 0 := by
  have h := compress_head xs.reverse
  rw [compress_reverse] at h
  simpa only [List.headD_eq_head?_getD, List.head?_reverse, List.getLastD_eq_getLast?] using h

private theorem compress_append (xs ys : List ℤ) (h : xs.getLastD 0 ≠ ys.headD 0) :
    compress (xs ++ ys) = compress xs ++ compress ys := by
  simp only [compress_eq_splitBy, splitBy_append_of_last_head (· == ·) _ _ (by simpa using h),
    List.map_append]

private theorem mem_compress_iff (x : ℤ) (xs : List ℤ) : x ∈ compress xs ↔ x ∈ xs := by
  rw [compress_eq_splitBy, List.mem_map]
  constructor
  · rintro ⟨g, hg, rfl⟩
    rw [← List.flatten_splitBy (· == ·) xs, List.mem_flatten]
    exact ⟨g, hg, by
      cases g with
      | nil => exact False.elim (List.nil_notMem_splitBy _ _ hg)
      | cons a g => simp⟩
  · intro hx
    have hm : x ∈ (xs.splitBy (· == ·)).flatten := by simpa using hx
    obtain ⟨g, hg, hxg⟩ := List.mem_flatten.mp hm
    refine ⟨g, hg, ?_⟩
    rw [split_eq_run_replicate hg] at hxg
    exact (List.eq_of_mem_replicate hxg).symm

private theorem compress_eq_singleton_iff (x : ℤ) (xs : List ℤ) (hne : xs ≠ []) :
    compress xs = [x] ↔ ∀ y ∈ xs, y = x := by
  constructor
  · intro hs y hy
    have hm := (mem_compress_iff y xs).2 hy
    simpa [hs] using hm
  · intro hx
    rw [compress_eq_splitBy]
    have hrep : xs = List.replicate xs.length x := List.eq_replicate_of_mem hx
    have hrel : xs.IsChain (fun a b => (a == b) = true) := by
      rw [hrep]
      exact List.isChain_replicate_of_rel _ (by simp)
    rw [List.splitBy_of_isChain hne hrel, List.map_singleton]
    congr 1
    cases xs with
    | nil => contradiction
    | cons a xs => exact hx _ (by simp)

private theorem headD_append_of_ne_nil (xs ys : List ℤ) (hx : xs ≠ []) :
    (xs ++ ys).headD 0 = xs.headD 0 := by
  rw [List.headD_eq_head?_getD, List.headD_eq_head?_getD, List.head?_append_of_ne_nil _ hx]

private theorem getLastD_append_of_ne_nil (xs ys : List ℤ) (hy : ys ≠ []) :
    (xs ++ ys).getLastD 0 = ys.getLastD 0 := by
  rw [List.getLastD_eq_getLast?, List.getLastD_eq_getLast?, List.getLast?_append_of_ne_nil _ hy]

private theorem headD_reverse (xs : List ℤ) : xs.reverse.headD 0 = xs.getLastD 0 := by
  simp only [List.headD_eq_head?_getD, List.head?_reverse, List.getLastD_eq_getLast?]

private theorem getLastD_reverse (xs : List ℤ) : xs.reverse.getLastD 0 = xs.headD 0 := by
  simp only [List.getLastD_eq_getLast?, List.getLast?_reverse, List.headD_eq_head?_getD]

private theorem headD_pos {xs : List ℤ} (hne : xs ≠ []) (hp : ∀ x ∈ xs, 0 < x) :
    0 < xs.headD 0 := by
  cases xs with
  | nil => contradiction
  | cons a xs => exact hp a (by simp)

theorem middle_of_sides {α : Type} (ls rs : List α) (c d : α) (hlen : ls.length = rs.length) :
    (ls ++ [c] ++ rs).getD (((ls ++ [c] ++ rs).length - 1) / 2) d = c := by
  have hi : ((ls ++ [c] ++ rs).length - 1) / 2 = ls.length := by
    simp only [List.length_append, List.length_singleton]
    omega
  rw [hi, List.append_assoc, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
  rfl

private def nonzeroKey (x : ℤ) : Bool := x != 0

private def nonzeroRelation (x y : ℤ) : Bool := nonzeroKey x == nonzeroKey y

/-- If the half-widths end in a nonempty positive block preceded by zero
or the left edge, the middle group after two stages of compression is
the equal-value compression of that block and its reflection. -/
theorem middle_group_of_decomp (pre block : List ℤ) (hpre : pre.getLastD 0 = 0)
    (hne : block ≠ []) (hp : ∀ x ∈ block, 0 < x) :
    let groups := runsBy (fun x => x != 0) (compress ((pre ++ block) ++ (pre ++ block).reverse))
    groups.getD ((groups.length - 1) / 2) [] = compress (block ++ block.reverse) := by
  let mid := block ++ block.reverse
  have hrev : block.reverse ≠ [] := by simpa using hne
  have hmid : mid ≠ [] := List.append_ne_nil_of_left_ne_nil hne _
  have hhead : mid.headD 0 = block.headD 0 := headD_append_of_ne_nil _ _ hne
  have hlast : mid.getLastD 0 = block.headD 0 := by
    exact (getLastD_append_of_ne_nil _ _ hrev).trans (getLastD_reverse block)
  have hheadPos := headD_pos hne hp
  have hthrough : ∀ x ∈ mid, 0 < x := by
    intro x hx
    exact hp x (by simpa [mid] using hx)
  have hsplit : compress ((pre ++ block) ++ (pre ++ block).reverse) =
      compress pre ++ compress mid ++ (compress pre).reverse := by
    have he : (pre ++ block) ++ (pre ++ block).reverse = (pre ++ mid) ++ pre.reverse := by
      simp [mid, List.append_assoc]
    rw [he, compress_append _ _ ?_, compress_append pre mid ?_, compress_reverse pre]
    · rw [hpre, hhead]
      exact hheadPos.ne
    · rw [getLastD_append_of_ne_nil _ _ hmid, hlast, headD_reverse, hpre]
      exact hheadPos.ne'
  have hpos : ∀ x ∈ compress mid, 0 < x := fun x hx => hthrough x ((mem_compress_iff _ _).1 hx)
  have hmidc : compress mid ≠ [] := by
    intro he
    have hh := compress_head mid
    rw [he, hhead] at hh
    exact hheadPos.ne' (by simpa using hh.symm)
  have hmidChain : (compress mid).IsChain fun a b => nonzeroRelation a b = true := by
    rw [List.isChain_iff_getElem]
    intro i hi
    have h₁ : (compress mid)[i] ≠ 0 := (hpos _ (List.getElem_mem _)).ne'
    have h₂ : (compress mid)[i + 1] ≠ 0 := (hpos _ (List.getElem_mem _)).ne'
    simp [nonzeroRelation, nonzeroKey, show ((compress mid)[i] != (0 : ℤ)) = true from
      bne_iff_ne.mpr h₁, show ((compress mid)[i + 1] != (0 : ℤ)) = true from bne_iff_ne.mpr h₂]
  have hmidSplit : (compress mid).splitBy nonzeroRelation = [compress mid] :=
    List.splitBy_of_isChain hmidc hmidChain
  have hmidHead : (compress mid).headD 0 = block.headD 0 := (compress_head mid).trans hhead
  have hmidLast : (compress mid).getLastD 0 = block.headD 0 := (compress_last mid).trans hlast
  have hpreLast : (compress pre).getLastD 0 = 0 := (compress_last pre).trans hpre
  have hbTrue : (block.headD 0 != (0 : ℤ)) = true := bne_iff_ne.mpr hheadPos.ne'
  have hsplitIn : nonzeroRelation ((compress pre).getLastD 0) ((compress mid).headD 0) = false := by
    rw [hpreLast, hmidHead]
    change (((0 : ℤ) != 0) == (block.headD 0 != 0)) = false
    rw [hbTrue] <;> decide
  have hsplitOut : nonzeroRelation ((compress pre ++ compress mid).getLastD 0)
      ((compress pre).reverse.headD 0) = false := by
    rw [getLastD_append_of_ne_nil _ _ hmidc, hmidLast, headD_reverse, hpreLast]
    change ((block.headD 0 != 0) == ((0 : ℤ) != 0)) = false
    rw [hbTrue] <;> decide
  have hg : runsBy (fun x => x != 0) (compress ((pre ++ block) ++ (pre ++ block).reverse)) =
      (compress pre).splitBy nonzeroRelation ++ [compress mid] ++
        (((compress pre).splitBy nonzeroRelation).map List.reverse).reverse := by
    rw [hsplit, runsBy_eq_splitBy]
    change ((compress pre ++ compress mid) ++ (compress pre).reverse).splitBy nonzeroRelation = _
    rw [splitBy_append_of_last_head _ _ _ hsplitOut, splitBy_append_of_last_head _ _ _ hsplitIn,
      hmidSplit, splitBy_reverse_symmetric nonzeroRelation
        (fun _ _ => by unfold nonzeroRelation; exact Bool.beq_comm) (compress pre)]
  dsimp only
  rw [hg]
  exact middle_of_sides _ _ _ _ (by simp)

/-- The central compressed group equals [1] precisely when each width in
the last positive block is one. The prefix can be empty. -/
theorem middle_group_eq_one_iff (pre block : List ℤ) (hpre : pre.getLastD 0 = 0)
    (hne : block ≠ []) (hp : ∀ x ∈ block, 0 < x) :
    let groups := runsBy (fun x => x != 0) (compress ((pre ++ block) ++ (pre ++ block).reverse))
    groups.getD ((groups.length - 1) / 2) [] = [1] ↔ ∀ x ∈ block, x = 1 := by
  dsimp only
  rw [middle_group_of_decomp pre block hpre hne hp]
  rw [compress_eq_singleton_iff _ _ (List.append_ne_nil_of_left_ne_nil hne _)]
  simp

/-- Apply the generic center block result to the registered width predicate. -/
theorem centralWidthOne_iff_of_decomp (n : ℕ) (pre block : List ℤ) (hw : widths n = pre ++ block)
    (hpre : pre.getLastD 0 = 0) (hne : block ≠ []) (hp : ∀ x ∈ block, 0 < x) :
    centralWidthOne n = true ↔ ∀ x ∈ block, x = 1 := by
  unfold centralWidthOne widthPattern
  rw [hw]
  rw [beq_iff_eq]
  exact middle_group_eq_one_iff pre block hpre hne hp

/-- A nonnegative width list with positive diagonal has a nonempty final
positive block, with an empty prefix or a zero before the block. -/
theorem exists_final_positive_block (w : List ℤ) (hn : ∀ x ∈ w, 0 ≤ x)
    (hlast : 0 < w.getLastD 0) :
    ∃ pre block, w = pre ++ block ∧ pre.getLastD 0 = 0 ∧ block ≠ [] ∧
      ∀ x ∈ block, 0 < x := by
  let p : ℤ → Bool := fun x => decide (0 < x)
  let pre := w.rdropWhile p
  let block := w.rtakeWhile p
  have hw : w ≠ [] := by rintro rfl; simp at hlast
  have hsplit : pre ++ block = w := List.rdropWhile_append_rtakeWhile
  have hblock : block ≠ [] := by
    intro h
    have hn' := List.rtakeWhile_eq_nil_iff.mp h hw
    apply hn'
    have he : w.getLastD 0 = w.getLast hw := by
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hw]
      rfl
    simpa [p, ← he] using hlast
  have hpre : pre.getLastD 0 = 0 := by
    by_cases he : pre = []
    · simp [he]
    · have hnot : ¬ 0 < pre.getLast he := by
        simpa [pre, p] using (List.rdropWhile_last_not (p := p) (l := w) he)
      have hnonneg : 0 ≤ pre.getLast he :=
        hn _ ((List.rdropWhile_prefix (p := p) (l := w)).subset (List.getLast_mem he))
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast he]
      exact le_antisymm (le_of_not_gt hnot) hnonneg
  refine ⟨pre, block, hsplit.symm, hpre, hblock, fun z hz => ?_⟩
  simpa [p] using (List.mem_rtakeWhile_imp hz : p z)

end OMA.A377654CenterWidth



namespace OMA.A377654
open OMA.S_oeis_a377654
open OMA.S_oeis_a386608 (srsRowLen srsLegWidth srsLegTail srsWidthsHalf srsWidthsFull srsPartsList)
open OMA.A240062Proof (srsRowLen_spec srsLegTail_pos srsLegTail_sub_pos srsWidthsHalf_len srsLegTail_succ_rowLen exists_two_pow_mul_odd)
open OMA.A357581Transfer (width_as_count)
open OMA.A386608 (row_le_twice band_locate boundary)
open OMA.A377654Correction
open OMA.A377654WeightedRuns
open OMA.A377654CenterWidth (exists_final_positive_block)

lemma leg_nonneg {j k : ℕ} (hj : 1 ≤ j) (hk : k ≤ row j) : 0 ≤ srsLegWidth j k := by
  obtain ⟨m,q,hq,he⟩ := exists_two_pow_mul_odd j hj
  rw [width_as_count hq he (hk.trans (row_le_twice hj))]
  positivity

def halfLegs (j : ℕ) : List (ℤ × ℕ) :=
  (List.range' 1 (row j)).map (fun k => (srsLegWidth j k,legLength j k))

def expandLegs (l : List (ℤ × ℕ)) : List ℤ := l.flatMap (fun p => List.replicate p.2 p.1)

def sumLegs (l : List (ℤ × ℕ)) : List ℤ := l.map (fun p => (p.2 : ℤ) * p.1)

lemma halfLeg_prop {j : ℕ} (hj : 1 ≤ j) {p : ℤ × ℕ} (hp : p∈halfLegs j) : 0≤p.1 ∧ 0<p.2 := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
  obtain ⟨lo,hi⟩ := List.mem_range'_1.mp hk
  have hhi : k ≤ row j := by omega
  exact ⟨leg_nonneg hj hhi, srsLegTail_sub_pos hj lo hhi⟩

lemma half_expand (j : ℕ) : expandLegs (halfLegs j) = srsWidthsHalf j := by
  unfold expandLegs halfLegs srsWidthsHalf
  rw [List.flatMap_map, show List.range' 1 (row j) = (List.range (row j)).map (1+·) by
    rw [List.range_eq_range',List.map_add_range']]
  rw [List.flatMap_map]
  change ((List.range (row j)).map _).flatten = _
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply,legLength,Nat.add_comm 1 i]

lemma half_sum {j : ℕ} (hj : 1 ≤ j) :
    sumLegs (halfLegs j) = List.zipWith (·*·) (widths j) (legs j) := by
  rw [half_weights_eq hj]
  simp [sumLegs,halfLegs,List.map_map,Function.comp_def,mul_comm]

lemma expand_append (p q : List (ℤ × ℕ)) : expandLegs (p++q)= expandLegs p ++ expandLegs q := by
  simp [expandLegs]

lemma expand_reverse (p : List (ℤ × ℕ)) : expandLegs p.reverse = (expandLegs p).reverse := by
  rw [expandLegs,expandLegs,List.reverse_flatMap]
  simp only [Function.comp_def,List.reverse_replicate]

lemma half_le_nonneg {j : ℕ} (hj : 1 ≤ j) : ∀ y ∈ srsWidthsHalf j, 0 ≤ y := by
  rw [← half_expand j]
  intro y hy
  obtain ⟨p,hp,hy⟩ := List.mem_flatMap.mp hy
  rw [(List.mem_replicate.mp hy).2]
  exact (halfLeg_prop hj hp).1

lemma last_widths {j : ℕ} (hj : 1 ≤ j) : (widths j).getLastD 0 = srsLegWidth j (row j) := by
  have hc : 1 ≤ row j := (srsRowLen_spec hj).1
  rw [widths_eq hj,List.getLastD_eq_getLast?,List.getLast?_map,List.getLast?_range']
  simp [show row j ≠ 0 by omega,show 1+row j-1=row j by omega]

lemma last_half {j : ℕ} (hj : 1 ≤ j) : (srsWidthsHalf j).getLastD 0 = srsLegWidth j (row j) := by
  let c := row j
  have hc : 1 ≤ c := (srsRowLen_spec hj).1
  have pos := srsLegTail_pos hj hc (show c ≤ srsRowLen j from le_rfl)
  have hb : boundary j (c+1)=j := by
    change j - srsLegTail j (srsRowLen j+1)=j
    rw [srsLegTail_succ_rowLen hj,Nat.sub_zero]
  obtain ⟨k,hl,hu,_,_,hw⟩ := band_locate hj (d:=c) (e:=c+1) (t:=j-1) hc (by omega) (by rfl)
    (by unfold boundary;omega) (by rw [hb]; omega)
  have he : k=c := by omega
  rw [he] at hw
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, srsWidthsHalf_len hj,hw]
  rfl

lemma parts_equiv {j : ℕ} (hj : 1 ≤ j) : partsSRS j = srsPartsList j := by
  let h := halfLegs j
  let w := srsWidthsHalf j
  let areas := List.zipWith (·*·) (widths j) (legs j)
  have ha : sumLegs h = areas := half_sum hj
  have hl : ∀ p∈h++h.reverse, 0<p.2 := by
    intro p hp; simp only [List.mem_append,List.mem_reverse,or_self] at hp
    exact (halfLeg_prop hj hp).2
  have hw : ∀ x∈areas++areas.reverse, 0≤x := by
    rw [← ha]
    intro x hx
    simp only [List.mem_append,List.mem_reverse,or_self] at hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact mul_nonneg (by positivity) (halfLeg_prop hj hp).1
  have hfold := fold_weighted_legs (h++h.reverse) 0 hl
  change parts (expandLegs (h++h.reverse)) = parts (sumLegs (h++h.reverse)) at hfold
  rw [expand_append,expand_reverse,show expandLegs h=w from half_expand j] at hfold
  have hs : sumLegs (h++h.reverse)=areas++areas.reverse := by
    simpa [sumLegs,List.map_append,List.map_reverse] using congrArg (fun l : List ℤ => l++l.reverse) ha
  unfold parts at hfold
  rw [hs,fold_eq_nonzero_groups _ hw] at hfold
  have hcorr := diagonal_correction w (half_le_nonneg hj)
  dsimp only at hcorr
  unfold partsSRS srsPartsList srsWidthsFull
  let G := (((runsBy (fun x => x != 0) (areas++areas.reverse)).filter (fun g => g.headD 0 != 0)).map List.sum)
  change G.modify ((G.length-1)/2) (fun s => s-(widths j).getLastD 0) = parts (w++w.reverse.tail)
  have hf : parts (w++w.reverse) = G := hfold
  rw [hcorr,hf,show w.getLastD 0 = (widths j).getLastD 0 from (last_half hj).trans (last_widths hj).symm]

lemma parts_length {j : ℕ} (hj : 1 ≤ j) :
    (partsSRS j).length = OMA.A377654CountData.srsNumParts j := by
  rw [parts_equiv hj]
  change (parts (srsWidthsFull j)).length = OMA.A377654CountData.countPosRunsAux false (srsWidthsFull j)
  simpa using fold_length (srsWidthsFull j) 0 (by simp)

lemma center_run {j : ℕ} (hj : 1 ≤ j) (hw : 0 < srsLegWidth j (row j)) :
    ∃ P B R : List ℤ, srsWidthsFull j = P++B++R ∧ P.length ≤ j-1 ∧ j-1 < P.length+B.length ∧
      (∀ y ∈ B, 0<y) ∧ P.getLastD 0 ≤ 0 ∧ R.headD 0 ≤ 0 ∧ B.sum = centralArea j := by
  let half := srsWidthsHalf j
  have hlast : 0 < half.getLastD 0 := by rw [last_half hj]; exact hw
  obtain ⟨P,B,hdecomp,hP,hnB,hB⟩ := exists_final_positive_block half (half_le_nonneg hj) hlast
  let x := B.getLast hnB
  let init := B.dropLast
  have hB' : init++[x]=B := List.dropLast_append_getLast hnB
  have hx := hB x (List.getLast_mem hnB)
  have hinit : ∀ y ∈ init, 0<y := by intro y hy; exact hB y (List.mem_of_mem_dropLast hy)
  rw [←hB', ← List.append_assoc] at hdecomp
  have hfull : srsWidthsFull j = P++init++[x]++init.reverse++P.reverse := by
    unfold srsWidthsFull
    change half ++ half.reverse.tail = _
    rw [hdecomp,List.reverse_append,List.reverse_append,List.reverse_singleton,List.singleton_append,List.tail_cons]
    simp [List.append_assoc]
  have len := srsWidthsHalf_len hj
  change half.length = j at len
  rw [hdecomp] at len
  simp only [List.length_append,List.length_singleton] at len
  let mid := init++[x]++init.reverse
  have hmid : ∀ y∈mid, 0<y := by
    intro y hy
    simp only [mid,List.mem_append,List.mem_singleton,List.mem_reverse] at hy
    rcases hy with (hy|rfl)|hy <;> first | exact hinit y hy | exact hx
  have hnl : ∀ y ∈ P, 0≤y := by
    intro y hy; apply half_le_nonneg hj; change y∈half; rw [hdecomp]; simp [hy]
  have hcenter : centralArea j=2*init.sum+x := by
    unfold centralArea
    rw [parts_equiv hj]
    change (parts (srsWidthsFull j)).getD (((parts (srsWidthsFull j)).length-1)/2) 0 = _
    rw [hfull,fold_center x hx hP.le hinit]
    have ll := fold_length_reverse P hnl
    have emid : (((parts P ++ [2*init.sum+x] ++ parts P.reverse)).length-1)/2=(parts P).length := by
      simp only [List.length_append,List.length_singleton,ll]; omega
    rw [emid]
    rw [List.append_assoc,List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
    simp
  refine ⟨P, mid, P.reverse, by simpa only [mid,List.append_assoc] using hfull, by omega,
    by simp only [mid,List.length_append,List.length_singleton,List.length_reverse]; omega,
    hmid,hP.le,?_,?_⟩
  · rw [List.headD_eq_head?_getD,List.head?_reverse]
    simpa only [List.getLastD_eq_getLast?] using hP.le
  · rw [hcenter]
    simp [mid,List.sum_append]
    ring

end OMA.A377654

namespace OMA.A377654Audit

/-- A divisor of the square close to its square root exists exactly when two
divisors of the root have ratio less than two. No parity assumption is needed
for the strict form. -/
theorem square_closeDivisor_iff (m : ℕ) (hm : 0 < m) :
    (∃ d : ℕ, d ∣ m ^ 2 ∧ d < m ∧ m < 2 * d) ↔
      ∃ a b : ℕ, a ∣ m ∧ b ∣ m ∧ a < b ∧ b < 2 * a := by
  constructor
  · rintro ⟨d, hd, hdm, hclose⟩
    let g := d.gcd m
    have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hm
    obtain ⟨a, b, hc, ha, hb⟩ := Nat.exists_coprime d m
    change d = a * g at ha
    change m = b * g at hb
    have hab : a < b := by
      rw [ha, hb] at hdm
      exact Nat.lt_of_mul_lt_mul_right hdm
    have hba : b < 2 * a := by
      rw [ha, hb, ← mul_assoc] at hclose
      exact Nat.lt_of_mul_lt_mul_right hclose
    have hdiv : a ∣ g * b ^ 2 := by
      rw [ha, hb, show (b * g) ^ 2 = (g * b ^ 2) * g by ring] at hd
      exact Nat.dvd_of_mul_dvd_mul_right hg hd
    have hag : a ∣ g := (hc.pow_right 2).dvd_of_dvd_mul_right hdiv
    exact ⟨a, b, dvd_trans hag ⟨b, by rw [hb, mul_comm]⟩, ⟨g, hb⟩, hab, hba⟩
  · rintro ⟨a, b, ⟨p, hp⟩, ⟨q, hq⟩, hab, hba⟩
    have hqpos : 0 < q := by
      by_contra! h
      have : q = 0 := by omega
      simp [this] at hq
      omega
    refine ⟨a * q, ⟨p * b, ?_⟩, ?_, ?_⟩
    · calc
        m ^ 2 = m * m := pow_two _
        _ = (a * p) * (b * q) := congrArg₂ (· * ·) hp hq
        _ = a * q * (p * b) := by ring
    · rw [hq]
      exact Nat.mul_lt_mul_of_pos_right hab hqpos
    · rw [hq, ← mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right hba hqpos

/-- The odd part of the root is an odd divisor of the square in the finite
width window at every leg from the square root to a leg strictly below twice it. -/
theorem square_diagonal_oddDivisor (m r : ℕ) (hm : 0 < m) (hmr : m ≤ r) (hr : r < 2 * m) :
    ∃ e q : ℕ, m = 2 ^ e * q ∧ Odd q ∧ q ∣ m ^ 2 ∧ q ≤ r ∧ r < 2 ^ (2 * e + 1) * q := by
  obtain ⟨e, q, hq, hfact⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' 2 (by decide)
  have hdiv : q ∣ m := ⟨2 ^ e, by simpa [mul_comm] using hfact⟩
  have hqodd : Odd q := Nat.not_even_iff_odd.mp (fun he => hq (even_iff_two_dvd.mp he))
  have hbound : 2 * m ≤ 2 ^ (2 * e + 1) * q := by
    calc
      2 * m ≤ 2 ^ (e + 1) * m :=
        Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) 2)
      _ = 2 ^ (e + 1) * (2 ^ e * q) := by rw [← hfact]
      _ = 2 ^ (2 * e + 1) * q := by
        rw [← mul_assoc, ← pow_add, show e + 1 + e = 2 * e + 1 by omega]
  refine ⟨e, q, hfact, hqodd, dvd_trans hdiv ?_, (Nat.le_of_dvd hm hdiv).trans hmr,
    hr.trans_le hbound⟩
  rw [pow_two]
  exact dvd_mul_right _ _

/-- A central run of width one has an odd area because the diagonal entry
is counted once and every other entry is paired with its reflection. -/
theorem odd_of_paired_area (m : ℕ) (halfArea : ℤ) (h : (m : ℤ) = 2 * halfArea - 1) :
    Odd m := by
  rw [Nat.odd_iff]
  omega

end OMA.A377654Audit


namespace OMA.A377654Isolation

open OMA.S_oeis_a386608
open OMA.A386608
open OMA.A240062Proof
open OMA.A377654Audit

theorem square_row_bounds {m : ℕ} (hm : 0 < m) :
    m ≤ srsRowLen (m ^ 2) ∧ srsRowLen (m ^ 2) < 2 * m := by
  let c := srsRowLen (m ^ 2)
  have hj : 1 ≤ m ^ 2 := pow_pos hm 2
  have hcL : c * (c + 1) ≤ 2 * m ^ 2 := (srsRowLen_spec hj).2.1
  have hcU : 2 * m ^ 2 < (c + 1) * (c + 2) := (srsRowLen_spec hj).2.2
  change m ≤ c ∧ c < 2 * m
  constructor
  · by_contra! h
    have hmono : (c + 1) * (c + 2) ≤ m * (m + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hquad : m * (m + 1) ≤ 2 * m ^ 2 := by
      have hl := Nat.mul_le_mul_left m (show m + 1 ≤ 2 * m by omega)
      nlinarith only [hl]
    omega
  · by_contra! h
    have hmono : (2 * m) * (2 * m + 1) ≤ c * (c + 1) := Nat.mul_le_mul h (by omega)
    have hquad : 2 * m ^ 2 < (2 * m) * (2 * m + 1) := by
      have hmp := Nat.mul_pos hm hm
      nlinarith only [hm, hmp]
    omega

private theorem square_factor {m e q : ℕ} (hmq : m = 2 ^ e * q) :
    m ^ 2 = 2 ^ (2 * e) * q ^ 2 := by
  calc
    m ^ 2 = (2 ^ e * q) ^ 2 := congrArg (· ^ (2 : ℕ)) hmq
    _ = _ := by rw [mul_pow, ← pow_mul, Nat.mul_comm e 2]

private theorem self_mem_square_divisors {q : ℕ} (hq : 0 < q) : q ∈ (q ^ 2).divisors :=
  Nat.mem_divisors.mpr ⟨by rw [pow_two]; exact dvd_mul_right _ _, (pow_pos hq 2).ne'⟩

theorem square_central_leg_positive {m : ℕ} (hm : 0 < m) :
    0 < srsLegWidth (m ^ 2) (srsRowLen (m ^ 2)) := by
  obtain ⟨hmr, hr⟩ := square_row_bounds hm
  obtain ⟨e, q, hmq, hq, _, hqr, hw⟩ := square_diagonal_oddDivisor m _ hm hmr hr
  exact active_positive (hq.pow (n := 2)) (square_factor hmq) (pow_pos hm 2)
    (self_mem_square_divisors hq.pos) le_rfl hqr hw

theorem square_central_column_positive {m : ℕ} (hm : 0 < m) :
    ∃ z : ℤ, (srsWidthsFull (m ^ 2))[m ^ 2 - 1]? = some z ∧ 0 < z := by
  let j := m ^ 2
  let c := srsRowLen j
  have hj : 1 ≤ j := pow_pos hm 2
  have hc : 1 ≤ c := (srsRowLen_spec hj).1
  have htail := srsLegTail_pos hj hc (show c ≤ srsRowLen j from le_rfl)
  have hstart : boundary j c ≤ j - 1 := by unfold boundary; omega
  have hend : boundary j (c + 1) = j := by simp [boundary, c, srsLegTail_succ_rowLen hj]
  rw [full_left hj (by omega : j - 1 < j)]
  obtain ⟨i, hlo, hhi, _, _, hz⟩ := band_locate hj (d := c) (e := c + 1)
    hc (by omega) le_rfl hstart (by rw [hend]; omega)
  have hi : i = c := by omega
  subst i
  exact ⟨_, hz, square_central_leg_positive hm⟩

private theorem reflected_length {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hkr : k ≤ srsRowLen j) :
    2 * j - 1 - boundary j k - boundary j k = 2 * srsLegTail j k - 1 := by
  have htail := tail_le hj (k := k) (by omega)
  have hpos := srsLegTail_pos hj hk hkr
  unfold boundary
  omega

/-- If the square root is even, the odd part of the root yields a band
whose reflection across the diagonal is strictly longer than the root. -/
theorem even_square_center_long {m : ℕ} (hm : 0 < m) (heven : Even m) :
    ∃ u v : ℕ, u ≤ m ^ 2 - 1 ∧ m ^ 2 - 1 < v ∧ v ≤ 2 * m ^ 2 - 1 ∧
      m < v - u ∧ PositiveSpan (srsWidthsFull (m ^ 2)) u v := by
  let j := m ^ 2
  let c := srsRowLen j
  have hj : 1 ≤ j := pow_pos hm 2
  obtain ⟨hmr, hr⟩ := square_row_bounds hm
  obtain ⟨e, q, hmq, hq, hqd, hqr, hw⟩ := square_diagonal_oddDivisor m c hm hmr hr
  have he : e ≠ 0 := by
    intro h
    subst e
    simp only [pow_zero, one_mul] at hmq
    exact (Nat.not_even_iff_odd.mpr hq) (hmq ▸ heven)
  have hpow : 2 ≤ 2 ^ e := Nat.le_self_pow (by omega) _
  have hq2 : 2 * q ≤ m := by
    rw [hmq]
    exact Nat.mul_le_mul_right _ hpow
  have hqsmall : q < m := by have := hq.pos; omega
  obtain ⟨w, hwprod⟩ := hqd
  have hmw : m < w := by
    apply Nat.lt_of_mul_lt_mul_left (a := q)
    calc
      q * m < m * m := Nat.mul_lt_mul_of_pos_right hqsmall hm
      _ = q * w := by rw [← pow_two, hwprod]
  let u := boundary j q
  let v := 2 * j - 1 - u
  have htailPos := srsLegTail_pos hj hq.pos hqr
  have hu : u < j := by dsimp [u, boundary]; omega
  have hs : boundary j (c + 1) = j := by simp [boundary, c, srsLegTail_succ_rowLen hj]
  have hband : PositiveSpan (srsWidthsHalf j) u j := by
    have hb := half_positive_band (j := j) (m := 2 * e) (q := q ^ 2) (d := q) (e := c + 1)
      (hq.pow (n := 2)) (square_factor hmq) hj (self_mem_square_divisors hq.pos)
      (hqr.trans (Nat.le_succ c)) le_rfl (Nat.succ_le_of_lt hw)
    simpa only [hs, u] using hb
  have ht := tail_start hj hq hqr hwprod
  have hlen : v - u = 2 * srsLegTail j q - 1 := reflected_length hj hq.pos hqr
  have hlong : m < v - u := by omega
  have hv : v ≤ 2 * j - 1 := Nat.sub_le _ _
  have hcenter : u ≤ j - 1 ∧ j - 1 < v := by dsimp [v]; omega
  exact ⟨u, v, hcenter.1, hcenter.2, hv, hlong, center_span hj hu hband⟩

/-- An odd square with a close divisor below its square root has a longer
central positive span. Join that divisor's band to the root's own band. -/
theorem odd_square_close_center_long {m d : ℕ} (hm : 0 < m) (hodd : Odd m)
    (hd : d ∣ m ^ 2) (hdm : d < m) (hclose : m < 2 * d) :
    ∃ u v : ℕ, u ≤ m ^ 2 - 1 ∧ m ^ 2 - 1 < v ∧ v ≤ 2 * m ^ 2 - 1 ∧
      m < v - u ∧ PositiveSpan (srsWidthsFull (m ^ 2)) u v := by
  let j := m ^ 2
  let c := srsRowLen j
  have hj : 1 ≤ j := pow_pos hm 2
  have hjOdd : Odd j := hodd.pow
  have hfact : j = 2 ^ (0 : ℕ) * j := by simp
  obtain ⟨hmr, hr⟩ := square_row_bounds hm
  have hdpos : 1 ≤ d := by omega
  have hdmem : d ∈ j.divisors := Nat.mem_divisors.mpr ⟨hd, (show 0 < j from hj).ne'⟩
  have hmem : m ∈ j.divisors := self_mem_square_divisors hm
  have hlast : boundary j (c + 1) = j := by simp [boundary, c, srsLegTail_succ_rowLen hj]
  have hmrj : m ≤ srsRowLen j := hmr
  have hmrSucc : m ≤ srsRowLen j + 1 := hmrj.trans (Nat.le_succ _)
  have hfirstBand : PositiveSpan (srsWidthsHalf j) (boundary j d) (boundary j m) :=
    half_positive_band (e := m) hjOdd hfact hj hdmem hdm.le hmrSucc (by norm_num; omega)
  have hlastBand : PositiveSpan (srsWidthsHalf j) (boundary j m) j := by
    have hb := half_positive_band (e := c + 1) hjOdd hfact hj hmem hmrSucc le_rfl (by
      norm_num
      change c + 1 ≤ 2 * m
      exact Nat.succ_le_of_lt hr)
    simpa only [hlast] using hb
  let u := boundary j d
  let v := 2 * j - 1 - u
  have htailPos := srsLegTail_pos hj hdpos (hdm.le.trans hmr)
  have hu : u < j := by dsimp [u, boundary]; omega
  have hband : PositiveSpan (srsWidthsHalf j) u j := by
    intro t htu htj
    by_cases hl : t < boundary j m
    · exact hfirstBand t htu hl
    · exact hlastBand t (by omega) htj
  have hprev : 1 ≤ m - 1 := by omega
  have hmPrevRow : m - 1 < srsRowLen j := (Nat.sub_lt hm (by decide)).trans_le hmrj
  have hmPrevTail := srsLegTail_strict_anti hj hprev hmPrevRow
  rw [show m - 1 + 1 = m by omega] at hmPrevTail
  have hmPrevBound := tail_le hj (k := m - 1) (hmPrevRow.le.trans (Nat.le_succ _))
  have hmTailBound := tail_le hj (k := m) hmrSucc
  have hstrict : boundary j (m - 1) < boundary j m := by unfold boundary; omega
  have hul : u < boundary j m :=
    (boundary_mono hj hdpos (show d ≤ m - 1 by omega) (hmPrevRow.le.trans (Nat.le_succ _))).trans_lt hstrict
  have ht := tail_start hj hodd hmr (show j = m * m by exact pow_two m)
  have hlenM := reflected_length hj hm hmr
  have hLenRoot : 2 * j - 1 - boundary j m - boundary j m = m := by omega
  have hlong : m < v - u := by dsimp [v]; omega
  have hv : v ≤ 2 * j - 1 := Nat.sub_le _ _
  have hcenter : u ≤ j - 1 ∧ j - 1 < v := by dsimp [v]; omega
  exact ⟨u, v, hcenter.1, hcenter.2, hv, hlong, center_span hj hu hband⟩

end OMA.A377654Isolation


namespace OMA.A377654
open OMA.S_oeis_a377654
open OMA.S_oeis_a386608 (srsRowLen srsLegWidth srsLegTail srsWidthsFull srsWidthsHalf)
open OMA.A240062Proof (srsRowLen_spec srsWidthsHalf_len srsLegTail_succ_rowLen srsLegTail_pos srsLegTail_sub_pos)
open OMA.A357581Transfer (width_as_count)
open OMA.A386608
open OMA.A377654CenterWidth (centralWidthOne_iff_of_decomp)

def NoClose (m : ℕ) : Prop := ∀ d ∈ (m^2).divisors, d < m → 2*d ≤ m

lemma square_row {m : ℕ} (hm : 1 ≤ m) : m ≤ row (m^2) ∧ row (m^2) < 2*m := by
  let c := row (m^2)
  have hj : 1 ≤ m^2 := Nat.pow_pos hm
  obtain ⟨_,hl,hu⟩ := srsRowLen_spec hj
  change c*(c+1) ≤ 2*m^2 at hl
  change 2*m^2 < (c+1)*(c+2) at hu
  constructor
  · by_contra! h
    have hmul : (c+1)*(c+2) ≤ m*(m+1) := Nat.mul_le_mul (by omega) (by omega)
    nlinarith only [hu,hmul,hm]
  · by_contra! h
    have hmul : (2*m)*(2*m+1) ≤ c*(c+1) := Nat.mul_le_mul h (by omega)
    nlinarith only [hl,hmul,hm]

lemma odd_square_legs {m : ℕ} (hm : 1 ≤ m) (ho : Odd m) (hn : NoClose m) :
    (∀ k, m ≤ k → k ≤ row (m^2) → srsLegWidth (m^2) k=1) ∧
      (1 < m → srsLegWidth (m^2) (m-1)=0) := by
  let j := m^2
  let c := row j
  change (∀ k, m ≤ k → k ≤ c → srsLegWidth j k=1) ∧ (1 < m → srsLegWidth j (m-1)=0)
  have bounds : m ≤ c ∧ c < 2*m := square_row hm
  obtain ⟨hmlo,hmhi⟩ := bounds
  have hj : 1 ≤ j := Nat.pow_pos hm
  have fact : j=2^0*j := by simp
  have hw (i : ℕ) (hi : i ≤ c) : srsLegWidth j i = ((j.divisors.filter fun d => d ≤ i ∧ i < 2*d).card : ℤ) := by
    simpa using width_as_count (ho.pow : Odd j) fact (hi.trans (row_le_twice hj))
  have hmdiv : m∈j.divisors := Nat.mem_divisors.mpr ⟨by change m ∣ m^2; rw [pow_two]; exact dvd_mul_right _ _,(Nat.pow_pos hm).ne'⟩
  constructor
  · intro k hlo hhi
    rw [hw k hhi]
    have eq : (j.divisors.filter fun d => d ≤ k ∧ k < 2*d) = {m} := by
      ext d
      simp only [Finset.mem_filter,Finset.mem_singleton]
      constructor
      · rintro ⟨hdiv,hdlo,hdhi⟩
        apply le_antisymm
        · by_contra! hgt
          obtain ⟨e,hprod⟩ := (Nat.mem_divisors.mp hdiv).1
          have hediv : e∈j.divisors := Nat.mem_divisors.mpr ⟨⟨d,by rw [hprod,mul_comm]⟩,by omega⟩
          have hprod' : m*m=d*e := by simpa [j,pow_two] using hprod
          have h1 : e < m := by
            by_contra! he
            have hm' := mul_lt_mul_of_pos_left hgt hm
            have hm'' := Nat.mul_le_mul_left d he
            rw [mul_comm m d] at hm'
            omega
          have h2 : 2*e ≤ m := hn e hediv h1
          have hdd : d < 2*m := hdlo.trans_lt (hhi.trans_lt hmhi)
          have hepos := Nat.pos_of_mem_divisors hediv
          have hm' := mul_lt_mul_of_pos_right hdd hepos
          have hm'' := Nat.mul_le_mul_left m h2
          have hswap : 2*m*e = m*(2*e) := by ring
          omega
        · by_contra! hlt
          have hh := hn d hdiv hlt
          omega
      · rintro rfl
        exact ⟨hmdiv,hlo,hhi.trans_lt hmhi⟩
    simp [eq]
  · intro hm'
    rw [hw _ (by omega)]
    have eq : (j.divisors.filter fun d => d ≤ m-1 ∧ m-1 < 2*d) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro d hd
      obtain ⟨hdiv,hlo,hhi⟩ := Finset.mem_filter.mp hd
      have h := hn d hdiv (by omega)
      have ho' := Nat.odd_iff.mp ho
      omega
    simp [eq]

lemma odd_square_width_one {m : ℕ} (hm : 1 ≤ m) (ho : Odd m) (hn : NoClose m) :
    centralWidthOne (m^2)=true := by
  let j := m^2
  let c := row j
  let pre := (List.range' 1 (m-1)).map (srsLegWidth j)
  let block := (List.range' m (c+1-m)).map (srsLegWidth j)
  have hj : 1 ≤ j := Nat.pow_pos hm
  have bounds : m ≤ c ∧ c < 2*m := square_row hm
  have hw : widths j=pre++block := by
    unfold pre block
    rw [widths_eq hj,← List.map_append]
    have he : List.range' 1 (m-1) ++ List.range' m (c+1-m) = List.range' 1 c := by
      have hh := List.range'_append_1 (s:=1) (m:=m-1) (n:=c+1-m)
      rw [show 1+(m-1)=m by omega,show m-1+(c+1-m)=c by omega] at hh
      exact hh
    rw [he]
  have hlegs : (∀ k, m ≤ k → k ≤ c → srsLegWidth j k=1) ∧ (1 < m → srsLegWidth j (m-1)=0) :=
    odd_square_legs hm ho hn
  have hP : pre.getLastD 0 = 0 := by
    by_cases h : 1 < m
    · have he : m-1≠0 := by omega
      unfold pre
      rw [List.getLastD_eq_getLast?, List.getLast?_map,List.getLast?_range']
      simp [he,show 1+(m-1)-1=m-1 by omega,hlegs.2 h]
    · have he : m-1=0 := by omega
      simp [pre,he]
  have hB : block≠[] := by
    have hlen : block.length=c+1-m := by simp [block]
    intro e; rw [e,List.length_nil] at hlen; omega
  have hOne : ∀ x∈block, x=1 := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
    obtain ⟨lo,hi⟩ := List.mem_range'_1.mp hk
    exact hlegs.1 k lo (by omega)
  exact (centralWidthOne_iff_of_decomp j pre block hw hP hB (by intro x hx; rw [hOne x hx]; decide)).mpr hOne

lemma odd_square_unit_span {m : ℕ} (hm : 1 ≤ m) (ho : Odd m) (hn : NoClose m) :
    let j := m^2
    ∃ u v : ℕ, u ≤ j-1 ∧ j-1 < v ∧ v ≤ 2*j-1 ∧ v-u=m ∧
      (∀ i, u ≤ i → i < v → (srsWidthsFull j).getD i 0=1) ∧
      (0 < u → (srsWidthsFull j).getD (u-1) 0 ≤ 0) ∧ (srsWidthsFull j).getD v 0 ≤ 0 := by
  let j := m^2
  let c := row j
  let u := boundary j m
  let v := 2*j-1-u
  change ∃ u v : ℕ, u ≤ j-1 ∧ j-1 < v ∧ v ≤ 2*j-1 ∧ v-u=m ∧
      (∀ i, u ≤ i → i < v → (srsWidthsFull j).getD i 0=1) ∧
      (0 < u → (srsWidthsFull j).getD (u-1) 0 ≤ 0) ∧ (srsWidthsFull j).getD v 0 ≤ 0
  have bounds : m ≤ c ∧ c < 2*m := square_row hm
  obtain ⟨hmc,hc⟩ := bounds
  have hmc' : m ≤ srsRowLen j := hmc
  have hj : 1 ≤ j := Nat.pow_pos hm
  have legs : (∀ k, m ≤ k → k ≤ srsRowLen j → srsLegWidth j k=1) ∧ (1 < m → srsLegWidth j (m-1)=0) :=
    odd_square_legs hm ho hn
  have ht := tail_start hj ho hmc (v:=m) (by simp [j,pow_two])
  have htail := tail_le hj (k:=m) (by omega)
  have hpos := srsLegTail_pos hj hm hmc
  have huj : u < j := by dsimp [boundary,u]; omega
  have hc1 : boundary j (c+1)=j := by
    change j - srsLegTail j (srsRowLen j+1)=j
    rw [srsLegTail_succ_rowLen hj,Nat.sub_zero]
  have hvu : v-u=m := by dsimp [v,u,boundary]; omega
  have hz (hu : 0 < u) : (srsWidthsFull j)[u-1]? = some 0 := by
    have hm' : 1 < m := by
      by_contra! hh
      have he : m=1 := by omega
      have hzero : u=0 := by simp [u,he,boundary,OMA.A240062Proof.srsLegTail_one hj]
      omega
    have hprev := srsLegTail_sub_pos hj (k:=m-1) (by omega) (by omega)
    rw [show m-1+1=m by omega] at hprev
    have hprevle := tail_le hj (k:=m-1) (by omega)
    have hbprev : boundary j (m-1) < u := by dsimp [boundary,u]; omega
    rw [full_left hj (by omega)]
    obtain ⟨i,hil,hiu,_,_,hv⟩ := band_locate hj (d:=m-1) (e:=m) (t:=u-1) (by omega) (by omega)
      (by omega) (by omega) (by change u-1 < u; omega)
    have he : i=m-1 := by omega
    rw [he,legs.2 hm'] at hv
    exact hv
  have left_eq {t} (hlo : u ≤ t) (hhi : t < j) : (srsWidthsFull j)[t]? = some 1 := by
    rw [full_left hj hhi]
    obtain ⟨i,hil,_,_,hic,hw'⟩ := band_locate hj (d:=m) (e:=c+1) (t:=t) hm (by omega) (by rfl) hlo (by rwa [hc1])
    rw [legs.1 i hil hic] at hw'
    exact hw'
  refine ⟨u,v,by omega,by dsimp [v];omega,by dsimp [v];omega,hvu,?_,?_,?_⟩
  · intro t hlo hhi
    rw [List.getD_eq_getElem?_getD]
    by_cases hl : t < j
    · simp [left_eq hlo hl]
    · have htf : t < 2*j-1 := by dsimp [v] at hhi; omega
      have hm : (srsWidthsFull j)[2*j-2-t]? = some 1 := left_eq (by dsimp [v] at hhi; omega) (by omega)
      rw [full_mirror hj htf] at hm
      simp [hm]
  · intro hu
    simp [List.getD_eq_getElem?_getD,hz hu]
  · rw [List.getD_eq_getElem?_getD]
    by_cases hu : 0 < u
    · have hv : v < 2*j-1 := by dsimp [v]; omega
      have hm := full_mirror hj hv
      have he : 2*j-2-v=u-1 := by dsimp [v]; omega
      rw [he,hz hu] at hm
      simp [← hm]
    · have hv : v=(srsWidthsFull j).length := by rw [full_length hj]; dsimp [v]; omega
      rw [List.getElem?_eq_none (by omega)]
      simp

end OMA.A377654

namespace OMA.A377654
open OMA.S_oeis_a377654
open OMA.S_oeis_a386608 (srsWidthsFull srsPartsList)
open OMA.A386608 (PositiveSpan part_bound)
open OMA.A386608Runs (positive_interval_contained length_le_sum_of_all_pos mem_posRunSumsAux_iff)
open OMA.A377654Isolation (square_central_leg_positive even_square_center_long odd_square_close_center_long)
open OMA.A377654Audit (square_closeDivisor_iff)
open OMA.A377654CountMain (Separated count_eq_iff)

lemma contain_in_center {j u v : ℕ} {P B R : List ℤ}
    (heq : srsWidthsFull j = P++B++R) (hc1 : P.length ≤ j-1) (hc2 : j-1 < P.length+B.length)
    (hP : P.getLastD 0 ≤ 0) (hR : R.headD 0 ≤ 0) (hu : u ≤ j-1) (hv : j-1 < v)
    (hpos : PositiveSpan (srsWidthsFull j) u v) : P.length ≤ u ∧ v ≤ P.length+B.length := by
  apply positive_interval_contained P B R u v hP hR (by omega) (by omega)
  intro i h1 h2
  obtain ⟨x,hx,hxp⟩ := hpos i h1 h2
  rw [←heq,List.getD_eq_getElem?_getD,hx]
  exact hxp

lemma central_area_exceeds {m u v : ℕ} (hm : 1 ≤ m) (hu : u ≤ m ^ 2-1) (hv : m ^ 2-1 < v)
    (hwidth : m < v-u) (hpos : PositiveSpan (srsWidthsFull (m ^ 2)) u v) :
    (m : ℤ) < centralArea (m ^ 2) := by
  have hj : 0 < m ^ 2 := pow_pos (show 0 < m from hm) 2
  obtain ⟨P,B,R,hfull,hc1,hc2,hB,hP,hR,hsum⟩ := center_run hj (square_central_leg_positive hm)
  obtain ⟨h1,h2⟩ := contain_in_center hfull hc1 hc2 hP hR hu hv hpos
  have hlen : m < B.length := by omega
  rw [←hsum]
  exact (show (m : ℤ) < (B.length : ℤ) by exact_mod_cast hlen).trans_le (length_le_sum_of_all_pos B hB)

lemma getD_block (P B R : List ℤ) {i : ℕ} (hlo : P.length ≤ i) (hhi : i < P.length+B.length) :
    (P++B++R).getD i 0 = B.getD (i-P.length) 0 := by
  rw [List.getD_append _ _ _ _ (by simpa only [List.length_append] using hhi),
    List.getD_append_right _ _ _ _ hlo]

lemma central_area_from_units {m : ℕ} (hm : 1 ≤ m) (ho : Odd m) (hn : NoClose m) :
    centralArea (m ^ 2) = (m : ℤ) := by
  let j := m ^ 2
  have hj : 0 < j := pow_pos (show 0 < m from hm) 2
  obtain ⟨P,B,R,hfull,hc1,hc2,hB,hP,hR,hsum⟩ := center_run hj (square_central_leg_positive hm)
  obtain ⟨u,v,hu,hv,hvmax,hlen,hunit,hleft,hright⟩ := odd_square_unit_span hm ho hn
  have hunitpos : PositiveSpan (srsWidthsFull j) u v := by
    intro i hi hit
    have hget := hunit i hi hit
    rw [List.getD_eq_getElem?_getD] at hget
    cases he : (srsWidthsFull j)[i]? with
    | none => simp [show (srsWidthsFull (m ^ 2))[i]? = none from he] at hget
    | some x =>
      have e : x = 1 := by simpa [show (srsWidthsFull (m ^ 2))[i]? = some x from he] using hget
      exact ⟨x, rfl, by omega⟩
  have hu' : u ≤ j-1 := hu
  have hv' : j-1 < v := hv
  obtain ⟨hle1,hle2⟩ := contain_in_center hfull hc1 hc2 hP hR hu' hv' hunitpos
  have hit_positive (i : ℕ) (hlo : P.length ≤ i) (hhi : i < P.length+B.length) :
      0 < (srsWidthsFull j).getD i 0 := by
    rw [hfull,getD_block P B R hlo hhi]
    have idx : i-P.length < B.length := by omega
    rw [List.getD_eq_getElem _ _ idx]
    exact hB _ (List.getElem_mem _)
  have he1 : P.length = u := by
    apply le_antisymm hle1
    by_contra! hi
    have hh := hit_positive (u-1) (by omega) (by omega)
    exact not_lt_of_ge (hleft (by omega)) hh
  have he2 : P.length+B.length = v := by
    apply le_antisymm _ hle2
    by_contra! hi
    have hh := hit_positive v (by omega) hi
    exact not_lt_of_ge hright hh
  have hones : ∀ x ∈ B, x = 1 := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
    have hget := hunit (P.length+i) (by omega) (by omega)
    change (srsWidthsFull j).getD (P.length+i) 0 = 1 at hget
    rw [hfull,getD_block P B R (by omega) (by omega),show P.length+i-P.length = i by omega,
      List.getD_eq_getElem _ _ hi] at hget
    exact hget
  have heB : B = List.replicate B.length (1 : ℤ) := List.eq_replicate_iff.mpr ⟨rfl,hones⟩
  have length_eq : B.length = m := by omega
  rw [←hsum, show B = List.replicate m (1 : ℤ) by simpa only [length_eq] using heB]
  simp

lemma separation_equiv {m : ℕ} (hm : 1 ≤ m) (ho : Odd m) : NoClose m ↔ Separated m 2 := by
  constructor
  · intro hn a ha b hb hab
    by_contra! h
    have hob := Nat.odd_iff.mp (Odd.of_dvd_nat ho (Nat.mem_divisors.mp hb).1)
    have hab' : b < 2*a := by omega
    obtain ⟨d,hd,hlo,hhi⟩ := (square_closeDivisor_iff m hm).mpr
      ⟨a,b,(Nat.mem_divisors.mp ha).1,(Nat.mem_divisors.mp hb).1,hab,hab'⟩
    exact (not_lt_of_ge (hn d (Nat.mem_divisors.mpr ⟨hd,(pow_pos (show 0 < m from hm) 2).ne'⟩) hlo)) hhi
  · intro hs d hdiv hdm
    by_contra! hclose
    obtain ⟨a,b,ha,hb,hab,hba⟩ := (square_closeDivisor_iff m hm).mp ⟨d,(Nat.mem_divisors.mp hdiv).1,hdm,hclose⟩
    have hic := hs a (Nat.mem_divisors.mpr ⟨ha,by omega⟩) b (Nat.mem_divisors.mpr ⟨hb,by omega⟩) hab
    omega

lemma root_iff (m : ℕ) : rootQualifies m = true ↔ qualifiesA244579 m = true := by
  by_cases h : 0 < m
  · simp only [rootQualifies,qualifiesA244579, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      h,true_and,parts_length h,count_eq_iff h]
    constructor
    · rintro ⟨_,ha⟩
      have ho : Odd m := by
        by_contra hn
        obtain ⟨u,v,hu,hv,_,hg,hp⟩ := even_square_center_long h (Nat.not_odd_iff_even.mp hn)
        exact (ne_of_gt (central_area_exceeds h hu hv hg hp)) ha
      refine ⟨ho,(separation_equiv h ho).mp ?_⟩
      intro d hd hdm
      by_contra! hclose
      obtain ⟨u,v,hu,hv,_,hg,hp⟩ := odd_square_close_center_long h ho (Nat.mem_divisors.mp hd).1 hdm hclose
      exact (ne_of_gt (central_area_exceeds h hu hv hg hp)) ha
    · rintro ⟨ho,hs⟩
      have hn := (separation_equiv h ho).mpr hs
      exact ⟨odd_square_width_one h ho hn, central_area_from_units h ho hn⟩
  · simp [rootQualifies,qualifiesA244579,h]

lemma infinite_roots : (Set.ofPred (fun m => rootQualifies m = true)).Infinite := by
  have sm : StrictMono (fun a : ℕ => 3 ^ a) := by
    intro a b h
    exact Nat.pow_lt_pow_right (by decide) h
  refine (Set.infinite_range_of_injective sm.injective).mono ?_
  rintro m ⟨a,rfl⟩
  rw [Set.mem_ofPred_eq,root_iff]
  have hp : Nat.Prime 3 := by decide
  have hpos : 0 < 3 ^ a := pow_pos (by decide : 0 < (3 : ℕ)) a
  simp only [qualifiesA244579,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,hpos,true_and,
    parts_length hpos,count_eq_iff hpos]
  refine ⟨(show Odd (3 : ℕ) by decide).pow,?_⟩
  intro d hd e he hlt
  obtain ⟨x,_,rfl⟩ := (Nat.mem_divisors_prime_pow hp a).mp hd
  obtain ⟨y,_,rfl⟩ := (Nat.mem_divisors_prime_pow hp a).mp he
  have hxy := sm.lt_iff_lt.mp hlt
  have hstep := Nat.pow_le_pow_right hp.pos (show x+1 ≤ y by omega)
  rw [pow_succ] at hstep
  have hsmall : 0 < (3 : ℕ) ^ x := pow_pos hp.pos _
  exact (show 2*3 ^ x < 3 ^ x*3 by omega).trans_le hstep

lemma main_proof : type_of% @OMA.S_oeis_a377654.main := by
  constructor
  · intro n _
    let m := Nat.nth (fun m => rootQualifies m = true) (n-1)
    have hroot : rootQualifies m = true := Nat.nth_mem_of_infinite infinite_roots (n-1)
    obtain ⟨⟨hm, _⟩, harea⟩ : (0 < m ∧ centralWidthOne (m ^ 2) = true) ∧ centralArea (m ^ 2) = (m : ℤ) := by
      simpa only [rootQualifies,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] using hroot
    change IsLeast {s : ℤ | s ∈ partsSRS (m ^ 2)} (centralArea (m ^ 2))
    have hj : 0 < m ^ 2 := pow_pos (show 0 < m from hm) 2
    obtain ⟨P,B,R,hfr,hc1,hc2,hpos,hP,hR,hsum⟩ := center_run hj (square_central_leg_positive hm)
    constructor
    · rw [Set.mem_ofPred_eq, parts_equiv hj]
      exact (mem_posRunSumsAux_iff _ _).mpr ⟨P,B,R,hfr,by intro e; simp [e] at hc2; omega,hpos,hP,hR,hsum⟩
    · intro s hs
      rw [harea]
      have hs' : s ∈ srsPartsList (m ^ 2) := by simpa only [Set.mem_ofPred_eq,parts_equiv hj] using hs
      obtain ⟨L,hL,hle⟩ := part_bound hj hs'
      have hml : m ≤ L := by
        by_contra! hh
        exact (not_lt_of_ge hL) (Nat.pow_lt_pow_left hh (by decide : (2 : ℕ)≠0))
      exact (show (m : ℤ) ≤ (L : ℤ) by exact_mod_cast hml).trans hle
  · intro n _
    have he : (fun m => rootQualifies m = true) = (fun m => qualifiesA244579 m = true) :=
      funext (fun m => propext (root_iff m))
    unfold a b
    rw [he]

end OMA.A377654

theorem OMA.solution : type_of% @OMA.S_oeis_a377654.main := OMA.A377654.main_proof

