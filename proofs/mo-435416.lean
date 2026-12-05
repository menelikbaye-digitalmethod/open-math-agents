import OMAStatements.S_mo_435416

namespace OMA.S_mo_435416_Proof

open OMA.S_mo_435416
open Finset
open scoped BigOperators Topology

private noncomputable def stepLog (k i : ℕ) : ℝ :=
  Real.log (((k + i + 1 : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ))

private noncomputable def avgLog (k m : ℕ) : ℝ :=
  Real.log ((k + m + 1).choose (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ)

private noncomputable def weight (n k : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  mass n p (k + 1 + j) * ((j + 1 : ℕ) : ℝ)

private noncomputable def numRed (n k : ℕ) (p : ℝ) : ℝ :=
  ∑ j ∈ range (n - k),
    (n.choose (k + 1 + j) : ℝ) * p ^ j * (1 - p) ^ (n - (k + 1 + j)) *
      ((j + 1 : ℕ) : ℝ) * avgLog k j

private noncomputable def denRed (n k : ℕ) (p : ℝ) : ℝ :=
  ∑ j ∈ range (n - k),
    (n.choose (k + 1 + j) : ℝ) * p ^ j * (1 - p) ^ (n - (k + 1 + j)) *
      ((j + 1 : ℕ) : ℝ)

private lemma succ_mul_choose (n k : ℕ) :
    (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      have h3 : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) :=
        Nat.choose_succ_succ n k
      have h4 : (n + 2).choose (k + 2) = (n + 1).choose (k + 1) + (n + 1).choose (k + 2) :=
        Nat.choose_succ_succ (n + 1) (k + 1)
      rw [h4, h3]
      rw [h3] at h1
      linarith

private lemma log_choose_eq_sum (k m : ℕ) :
    Real.log ((k + m + 1).choose (m + 1) : ℝ) = ∑ i ∈ range (m + 1), stepLog k i := by
  induction m with
  | zero =>
    simp [stepLog]
  | succ m ih =>
    have hnat : (k + m + 2) * (k + m + 1).choose (m + 1) =
        (k + m + 2).choose (m + 2) * (m + 2) := by
      simpa [Nat.add_assoc] using succ_mul_choose (k + m + 1) (m + 1)
    have hreal : (((k + m + 2 : ℕ) : ℝ)) * ((k + m + 1).choose (m + 1) : ℝ) =
        ((k + m + 2).choose (m + 2) : ℝ) * ((m + 2 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hm2_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
    have hch_pos : (0 : ℝ) < ((k + m + 1).choose (m + 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : m + 1 ≤ k + m + 1)
    have hfrac_pos : (0 : ℝ) < ((k + m + 2 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) := by positivity
    have hchoose_eq : ((k + (m + 1) + 1).choose (m + 1 + 1) : ℝ) =
        ((k + m + 1).choose (m + 1) : ℝ) * (((k + m + 2 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) := by
      have h1 : k + (m + 1) + 1 = k + m + 2 := by omega
      rw [h1]
      field_simp [ne_of_gt hm2_pos]
      linarith
    rw [hchoose_eq, Real.log_mul (ne_of_gt hch_pos) (ne_of_gt hfrac_pos), ih,
        Finset.sum_range_succ (f := stepLog k) (m + 1)]
    rfl

private lemma stepLog_anti (k : ℕ) {i j : ℕ} (hij : i ≤ j) :
    stepLog k j ≤ stepLog k i := by
  unfold stepLog
  apply Real.log_le_log (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hijR : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  push_cast
  nlinarith

private lemma stepLog_strictAnti {k : ℕ} (hk : 0 < k) {i j : ℕ} (hij : i < j) :
    stepLog k j < stepLog k i := by
  unfold stepLog
  apply Real.log_lt_log (by positivity)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hijR : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  push_cast
  nlinarith

private lemma avgLog_succ_le (k m : ℕ) : avgLog k (m + 1) ≤ avgLog k m := by
  unfold avgLog
  rw [log_choose_eq_sum, log_choose_eq_sum]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rw [Finset.sum_range_succ]
  have hdiff : 0 ≤ ∑ i ∈ range (m + 1), (stepLog k i - stepLog k (m + 1)) := by
    apply Finset.sum_nonneg
    intro i hi
    have hi' : i ≤ m + 1 := by
      have := Finset.mem_range.mp hi
      omega
    linarith [stepLog_anti k hi']
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hdiff
  push_cast at hdiff ⊢
  nlinarith

private lemma avgLog_succ_lt {k : ℕ} (hk : 0 < k) (m : ℕ) : avgLog k (m + 1) < avgLog k m := by
  unfold avgLog
  rw [log_choose_eq_sum, log_choose_eq_sum]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  rw [Finset.sum_range_succ]
  have hdiff : 0 < ∑ i ∈ range (m + 1), (stepLog k i - stepLog k (m + 1)) := by
    apply Finset.sum_pos
    · intro i hi
      have hi' : i < m + 1 := Finset.mem_range.mp hi
      linarith [stepLog_strictAnti hk hi']
    · exact ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hdiff
  push_cast at hdiff ⊢
  nlinarith

private lemma avgLog_anti (k : ℕ) : Antitone (avgLog k) :=
  antitone_nat_of_succ_le (avgLog_succ_le k)

private lemma avgLog_strictAnti {k : ℕ} (hk : 0 < k) : StrictAnti (avgLog k) :=
  strictAnti_nat_of_succ_lt (avgLog_succ_lt hk)

private lemma avgLog_zero (k : ℕ) : avgLog k 0 = upperBound k := by
  unfold avgLog upperBound
  simp

private lemma avgLog_top {n k : ℕ} (hk : k < n) : avgLog k (n - k - 1) = lowerBound n k := by
  unfold avgLog lowerBound
  have h1 : k + (n - k - 1) + 1 = n := by omega
  have h2 : (n - k - 1) + 1 = n - k := by omega
  rw [h1, h2, Nat.choose_symm (le_of_lt hk)]

private lemma sourceDenominator_eq_sum_weight {n k : ℕ} (hk : k < n) (p : ℝ) :
    sourceDenominator n k p = ∑ j ∈ range (n - k), weight n k p j := by
  unfold sourceDenominator weight
  have hsplit : n + 1 = (k + 1) + (n - k) := by omega
  rw [hsplit, Finset.sum_range_add]
  have hzero : ∑ x ∈ range (k + 1), mass n p x * (x - k : ℕ) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have hx' : x ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
    have hsub : x - k = 0 := Nat.sub_eq_zero_of_le hx'
    simp [hsub]
  rw [hzero, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  have hsub : k + 1 + j - k = j + 1 := by omega
  rw [hsub]

private lemma sourceNumerator_eq_sum_weight {n k : ℕ} (hk : k < n) (p : ℝ) :
    sourceNumerator n k p = ∑ j ∈ range (n - k), weight n k p j * avgLog k j := by
  unfold sourceNumerator weight avgLog
  have hsplit : n + 1 = (k + 1) + (n - k) := by omega
  rw [hsplit, Finset.sum_range_add]
  have hzero : ∑ x ∈ range (k + 1), mass n p x * Real.log (x.choose (x - k) : ℝ) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have hx' : x ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
    have hsub : x - k = 0 := Nat.sub_eq_zero_of_le hx'
    simp [hsub]
  rw [hzero, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  have hsub : k + 1 + j - k = j + 1 := by omega
  have hpos : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hsub]
  have hadd : k + 1 + j = k + j + 1 := by omega
  rw [hadd]
  field_simp [hpos]

private lemma mass_nonneg (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : ℕ) :
    0 ≤ mass n p x := by
  unfold mass
  have h1 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  positivity

private lemma weight_nonneg (n k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : ℕ) :
    0 ≤ weight n k p j := by
  unfold weight
  exact mul_nonneg (mass_nonneg n hp0 hp1 _) (Nat.cast_nonneg _)

private lemma weight_zero (n k : ℕ) (p : ℝ) : weight n k p 0 = mass n p (k + 1) := by
  unfold weight
  simp

private lemma weight_top {n k : ℕ} (hk : k < n) (p : ℝ) :
    weight n k p (n - k - 1) = ((n - k : ℕ) : ℝ) * p ^ n := by
  unfold weight mass
  have h1 : k + 1 + (n - k - 1) = n := by omega
  have h2 : (n - k - 1) + 1 = n - k := by omega
  rw [h1, h2, Nat.choose_self, Nat.sub_self]
  simp [mul_comm]

private lemma sourceDenominator_pos {n k : ℕ} (hk : k < n) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    0 < sourceDenominator n k p := by
  rw [sourceDenominator_eq_sum_weight hk]
  have hmem : n - k - 1 ∈ range (n - k) := Finset.mem_range.mpr (by omega)
  have htop_pos : 0 < weight n k p (n - k - 1) := by
    rw [weight_top hk]
    have hnk : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt hk
    positivity
  exact lt_of_lt_of_le htop_pos
    (Finset.single_le_sum (fun j _ => weight_nonneg n k (le_of_lt hp0) hp1 j) hmem)

private lemma lower_bound_ineq {n k : ℕ} (hk : k < n) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    lowerBound n k + (upperBound k - lowerBound n k) * mass n p (k + 1) /
      sourceDenominator n k p ≤ sourceRatio n k p := by
  have hD : 0 < sourceDenominator n k p := sourceDenominator_pos hk hp0 hp1
  unfold sourceRatio
  have hrewrite : lowerBound n k + (upperBound k - lowerBound n k) * mass n p (k + 1) /
      sourceDenominator n k p =
      (lowerBound n k * sourceDenominator n k p +
        (upperBound k - lowerBound n k) * mass n p (k + 1)) / sourceDenominator n k p := by
    field_simp [ne_of_gt hD]
  rw [hrewrite, div_le_div_iff_of_pos_right hD]
  rw [sourceNumerator_eq_sum_weight hk, sourceDenominator_eq_sum_weight hk]
  have hsub : ∑ j ∈ range (n - k), weight n k p j * avgLog k j -
      lowerBound n k * ∑ j ∈ range (n - k), weight n k p j =
      ∑ j ∈ range (n - k), weight n k p j * (avgLog k j - lowerBound n k) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hmem : 0 ∈ range (n - k) := Finset.mem_range.mpr (by omega)
  have hle : weight n k p 0 * (avgLog k 0 - lowerBound n k) ≤
      ∑ j ∈ range (n - k), weight n k p j * (avgLog k j - lowerBound n k) := by
    apply Finset.single_le_sum (f := fun j => weight n k p j * (avgLog k j - lowerBound n k)) _ hmem
    intro j hj
    have hj' : j ≤ n - k - 1 := by
      have := Finset.mem_range.mp hj
      omega
    have havg : lowerBound n k ≤ avgLog k j := by
      rw [← avgLog_top hk]
      exact avgLog_anti k hj'
    exact mul_nonneg (weight_nonneg n k (le_of_lt hp0) hp1 j) (sub_nonneg.mpr havg)
  rw [weight_zero, avgLog_zero] at hle
  linarith

private lemma upper_bound_ineq {n k : ℕ} (hk : k < n) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    sourceRatio n k p ≤ upperBound k - (upperBound k - lowerBound n k) *
      ((n - k : ℕ) : ℝ) * p ^ n / sourceDenominator n k p := by
  have hD : 0 < sourceDenominator n k p := sourceDenominator_pos hk hp0 hp1
  unfold sourceRatio
  have hrewrite : upperBound k - (upperBound k - lowerBound n k) *
      ((n - k : ℕ) : ℝ) * p ^ n / sourceDenominator n k p =
      (upperBound k * sourceDenominator n k p -
        (upperBound k - lowerBound n k) * ((n - k : ℕ) : ℝ) * p ^ n) /
        sourceDenominator n k p := by
    field_simp [ne_of_gt hD]
  rw [hrewrite, div_le_div_iff_of_pos_right hD]
  rw [sourceNumerator_eq_sum_weight hk, sourceDenominator_eq_sum_weight hk]
  have hsub : upperBound k * ∑ j ∈ range (n - k), weight n k p j -
      ∑ j ∈ range (n - k), weight n k p j * avgLog k j =
      ∑ j ∈ range (n - k), weight n k p j * (upperBound k - avgLog k j) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hmem : n - k - 1 ∈ range (n - k) := Finset.mem_range.mpr (by omega)
  have hle : weight n k p (n - k - 1) * (upperBound k - avgLog k (n - k - 1)) ≤
      ∑ j ∈ range (n - k), weight n k p j * (upperBound k - avgLog k j) := by
    apply Finset.single_le_sum (f := fun j => weight n k p j * (upperBound k - avgLog k j)) _ hmem
    intro j _
    have havg : avgLog k j ≤ upperBound k := by
      rw [← avgLog_zero k]
      exact avgLog_anti k (Nat.zero_le j)
    exact mul_nonneg (weight_nonneg n k (le_of_lt hp0) hp1 j) (sub_nonneg.mpr havg)
  rw [weight_top hk, avgLog_top hk] at hle
  linarith

private lemma weight_det_factor (n k : ℕ) (p q : ℝ) {i j : ℕ}
    (hij : i ≤ j) (hj : k + 1 + j ≤ n) :
    weight n k p i * weight n k q j - weight n k p j * weight n k q i =
      ((n.choose (k + 1 + i) : ℝ) * ((i + 1 : ℕ) : ℝ)) *
      ((n.choose (k + 1 + j) : ℝ) * ((j + 1 : ℕ) : ℝ)) *
      p ^ (k + 1 + i) * q ^ (k + 1 + i) *
      (1 - p) ^ (n - (k + 1 + j)) * (1 - q) ^ (n - (k + 1 + j)) *
      (((1 - p) * q) ^ (j - i) - (p * (1 - q)) ^ (j - i)) := by
  unfold weight mass
  have hpx : p ^ (k + 1 + j) = p ^ (k + 1 + i) * p ^ (j - i) := by
    rw [← pow_add]
    congr 1
    omega
  have hqx : q ^ (k + 1 + j) = q ^ (k + 1 + i) * q ^ (j - i) := by
    rw [← pow_add]
    congr 1
    omega
  have h1p : (1 - p) ^ (n - (k + 1 + i)) = (1 - p) ^ (n - (k + 1 + j)) * (1 - p) ^ (j - i) := by
    rw [← pow_add]
    congr 1
    omega
  have h1q : (1 - q) ^ (n - (k + 1 + i)) = (1 - q) ^ (n - (k + 1 + j)) * (1 - q) ^ (j - i) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpx, hqx, h1p, h1q, mul_pow, mul_pow]
  ring

private lemma strict_mono_ratio {n k : ℕ} (hk0 : 0 < k) (hkn : k + 1 < n)
    {p q : ℝ} (hp0 : 0 < p) (hpq : p < q) (hq1 : q ≤ 1) :
    sourceRatio n k q < sourceRatio n k p := by
  have hk : k < n := by omega
  have hp1 : p ≤ 1 := le_of_lt (lt_of_lt_of_le hpq hq1)
  have hq0 : 0 < q := lt_trans hp0 hpq
  have hDp : 0 < sourceDenominator n k p := sourceDenominator_pos hk hp0 hp1
  have hDq : 0 < sourceDenominator n k q := sourceDenominator_pos hk hq0 hq1
  unfold sourceRatio
  rw [div_lt_div_iff₀ hDq hDp]
  suffices hpos : 0 < 2 * (sourceNumerator n k p * sourceDenominator n k q -
      sourceNumerator n k q * sourceDenominator n k p) by
    linarith
  let T : ℕ → ℕ → ℝ := fun i j =>
    (avgLog k i - avgLog k j) * (weight n k p i * weight n k q j - weight n k p j * weight n k q i)
  have hsum_eq : 2 * (sourceNumerator n k p * sourceDenominator n k q -
      sourceNumerator n k q * sourceDenominator n k p) =
      ∑ i ∈ range (n - k), ∑ j ∈ range (n - k), T i j := by
    rw [sourceNumerator_eq_sum_weight hk, sourceNumerator_eq_sum_weight hk,
        sourceDenominator_eq_sum_weight hk, sourceDenominator_eq_sum_weight hk]
    have h1 : (∑ i ∈ range (n - k), weight n k p i * avgLog k i) *
        (∑ j ∈ range (n - k), weight n k q j) =
        ∑ i ∈ range (n - k), ∑ j ∈ range (n - k), weight n k p i * avgLog k i * weight n k q j := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    have h2 : (∑ i ∈ range (n - k), weight n k q i * avgLog k i) *
        (∑ j ∈ range (n - k), weight n k p j) =
        ∑ i ∈ range (n - k), ∑ j ∈ range (n - k), weight n k q i * avgLog k i * weight n k p j := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    have hswap1 : ∑ i ∈ range (n - k), ∑ j ∈ range (n - k),
        weight n k p i * avgLog k i * weight n k q j =
        ∑ i ∈ range (n - k), ∑ j ∈ range (n - k),
        weight n k p j * avgLog k j * weight n k q i := by
      rw [Finset.sum_comm]
    have hswap2 : ∑ i ∈ range (n - k), ∑ j ∈ range (n - k),
        weight n k q i * avgLog k i * weight n k p j =
        ∑ i ∈ range (n - k), ∑ j ∈ range (n - k),
        weight n k q j * avgLog k j * weight n k p i := by
      rw [Finset.sum_comm]
    have hdouble : 2 * ((∑ i ∈ range (n - k), weight n k p i * avgLog k i) *
        (∑ j ∈ range (n - k), weight n k q j) -
        (∑ i ∈ range (n - k), weight n k q i * avgLog k i) *
        (∑ j ∈ range (n - k), weight n k p j)) =
        ((∑ i ∈ range (n - k), ∑ j ∈ range (n - k), weight n k p i * avgLog k i * weight n k q j) -
         (∑ i ∈ range (n - k), ∑ j ∈ range (n - k), weight n k q i * avgLog k i * weight n k p j)) +
        ((∑ i ∈ range (n - k), ∑ j ∈ range (n - k), weight n k p j * avgLog k j * weight n k q i) -
         (∑ i ∈ range (n - k), ∑ j ∈ range (n - k), weight n k q j * avgLog k j * weight n k p i)) := by
      rw [h1, h2]
      linarith [hswap1, hswap2]
    rw [hdouble]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp [T]
    ring
  rw [hsum_eq]
  have hT_nonneg : ∀ i ∈ range (n - k), ∀ j ∈ range (n - k), 0 ≤ T i j := by
    intro i hi j hj
    have hi' : k + 1 + i ≤ n := by have := Finset.mem_range.mp hi; omega
    have hj' : k + 1 + j ≤ n := by have := Finset.mem_range.mp hj; omega
    have hle_case : ∀ a b, a ≤ b → k + 1 + b ≤ n → 0 ≤ T a b := by
      intro a b hab hb
      dsimp [T]
      rw [weight_det_factor n k p q hab hb]
      have havg : 0 ≤ avgLog k a - avgLog k b := sub_nonneg.mpr (avgLog_anti k hab)
      have hpow : 0 ≤ ((1 - p) * q) ^ (b - a) - (p * (1 - q)) ^ (b - a) := by
        apply sub_nonneg.mpr
        apply pow_le_pow_left₀
        · exact mul_nonneg (le_of_lt hp0) (sub_nonneg.mpr hq1)
        · nlinarith
      have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
      have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
      positivity
    rcases le_total i j with hij | hji
    · exact hle_case i j hij hj'
    · have hsym : T i j = T j i := by dsimp [T]; ring
      rw [hsym]
      exact hle_case j i hji hi'
  have hmem0 : 0 ∈ range (n - k) := Finset.mem_range.mpr (by omega)
  have hmemTop : n - k - 1 ∈ range (n - k) := Finset.mem_range.mpr (by omega)
  have hT_pos : 0 < T 0 (n - k - 1) := by
    dsimp [T]
    have hlt : 0 < n - k - 1 := by omega
    have htop : k + 1 + (n - k - 1) ≤ n := by omega
    rw [weight_det_factor n k p q (le_of_lt hlt) htop]
    have havg : 0 < avgLog k 0 - avgLog k (n - k - 1) :=
      sub_pos.mpr (avgLog_strictAnti hk0 hlt)
    have hpow : 0 < ((1 - p) * q) ^ (n - k - 1 - 0) - (p * (1 - q)) ^ (n - k - 1 - 0) := by
      apply sub_pos.mpr
      apply pow_lt_pow_left₀
      · nlinarith
      · exact mul_nonneg (le_of_lt hp0) (sub_nonneg.mpr hq1)
      · omega
    have hc0 : (0 : ℝ) < (n.choose (k + 1 + 0) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : k + 1 + 0 ≤ n)
    have hcTop : (0 : ℝ) < (n.choose (k + 1 + (n - k - 1)) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : k + 1 + (n - k - 1) ≤ n)
    have hsub0 : n - (k + 1 + (n - k - 1)) = 0 := by omega
    rw [hsub0, pow_zero, pow_zero]
    positivity
  have hinner : 0 < ∑ j ∈ range (n - k), T 0 j :=
    lt_of_lt_of_le hT_pos (Finset.single_le_sum (fun j hj => hT_nonneg 0 hmem0 j hj) hmemTop)
  exact lt_of_lt_of_le hinner
    (Finset.single_le_sum
      (fun i hi => Finset.sum_nonneg (fun j hj => hT_nonneg i hi j hj)) hmem0)

private lemma sourceNumerator_eq_pow_mul_numRed {n k : ℕ} (hk : k < n) (p : ℝ) :
    sourceNumerator n k p = p ^ (k + 1) * numRed n k p := by
  rw [sourceNumerator_eq_sum_weight hk]
  unfold numRed weight mass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_add]
  ring

private lemma sourceDenominator_eq_pow_mul_denRed {n k : ℕ} (hk : k < n) (p : ℝ) :
    sourceDenominator n k p = p ^ (k + 1) * denRed n k p := by
  rw [sourceDenominator_eq_sum_weight hk]
  unfold denRed weight mass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_add]
  ring

private lemma numRed_zero {n k : ℕ} (hk : k < n) :
    numRed n k 0 = (n.choose (k + 1) : ℝ) * upperBound k := by
  unfold numRed
  rw [Finset.sum_eq_single 0]
  · simp [avgLog_zero]
  · intro j _ hj
    simp [zero_pow hj]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

private lemma denRed_zero {n k : ℕ} (hk : k < n) :
    denRed n k 0 = (n.choose (k + 1) : ℝ) := by
  unfold denRed
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [zero_pow hj]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

private lemma tendsto_zero_right {n k : ℕ} (hk : k < n) :
    Filter.Tendsto (sourceRatio n k) (𝓝[>] (0 : ℝ)) (𝓝 (upperBound k)) := by
  have hcont_num : Continuous (numRed n k) := by
    unfold numRed
    fun_prop
  have hcont_den : Continuous (denRed n k) := by
    unfold denRed
    fun_prop
  have hden0 : denRed n k 0 ≠ 0 := by
    rw [denRed_zero hk]
    exact ne_of_gt (by exact_mod_cast Nat.choose_pos (by omega : k + 1 ≤ n))
  have htend : Filter.Tendsto (fun p => numRed n k p / denRed n k p) (𝓝 (0 : ℝ))
      (𝓝 (numRed n k 0 / denRed n k 0)) :=
    (hcont_num.tendsto 0).div (hcont_den.tendsto 0) hden0
  have hval : numRed n k 0 / denRed n k 0 = upperBound k := by
    rw [numRed_zero hk, denRed_zero hk]
    have hch : (n.choose (k + 1) : ℝ) ≠ 0 :=
      ne_of_gt (by exact_mod_cast Nat.choose_pos (by omega : k + 1 ≤ n))
    field_simp [hch]
  rw [hval] at htend
  have htend_within : Filter.Tendsto (fun p => numRed n k p / denRed n k p) (𝓝[>] (0 : ℝ))
      (𝓝 (upperBound k)) := htend.mono_left nhdsWithin_le_nhds
  refine htend_within.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hp0 : p ^ (k + 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hp)
  unfold sourceRatio
  rw [sourceNumerator_eq_pow_mul_numRed hk, sourceDenominator_eq_pow_mul_denRed hk]
  exact (mul_div_mul_left _ _ hp0).symm

private lemma sourceNumerator_one {n k : ℕ} (hk : k < n) :
    sourceNumerator n k 1 = ((n - k : ℕ) : ℝ) * lowerBound n k := by
  rw [sourceNumerator_eq_sum_weight hk]
  rw [Finset.sum_eq_single (n - k - 1)]
  · rw [weight_top hk, avgLog_top hk]
    simp
  · intro j hj hne
    have hj' : j < n - k := Finset.mem_range.mp hj
    have hpos : n - (k + 1 + j) ≠ 0 := by omega
    unfold weight mass
    simp [zero_pow hpos]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

private lemma sourceDenominator_one {n k : ℕ} (hk : k < n) :
    sourceDenominator n k 1 = ((n - k : ℕ) : ℝ) := by
  rw [sourceDenominator_eq_sum_weight hk]
  rw [Finset.sum_eq_single (n - k - 1)]
  · rw [weight_top hk]
    simp
  · intro j hj hne
    have hj' : j < n - k := Finset.mem_range.mp hj
    have hpos : n - (k + 1 + j) ≠ 0 := by omega
    unfold weight mass
    simp [zero_pow hpos]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

private lemma tendsto_one_left {n k : ℕ} (hk : k < n) :
    Filter.Tendsto (sourceRatio n k) (𝓝[<] (1 : ℝ)) (𝓝 (lowerBound n k)) := by
  have hcont_num : Continuous (sourceNumerator n k) := by
    unfold sourceNumerator mass
    fun_prop
  have hcont_den : Continuous (sourceDenominator n k) := by
    unfold sourceDenominator mass
    fun_prop
  have hden1 : sourceDenominator n k 1 ≠ 0 := by
    rw [sourceDenominator_one hk]
    exact ne_of_gt (by exact_mod_cast Nat.sub_pos_of_lt hk)
  have htend : Filter.Tendsto (sourceRatio n k) (𝓝 (1 : ℝ))
      (𝓝 (sourceNumerator n k 1 / sourceDenominator n k 1)) :=
    (hcont_num.tendsto 1).div (hcont_den.tendsto 1) hden1
  have hval : sourceNumerator n k 1 / sourceDenominator n k 1 = lowerBound n k := by
    rw [sourceNumerator_one hk, sourceDenominator_one hk]
    have hnk : ((n - k : ℕ) : ℝ) ≠ 0 :=
      ne_of_gt (by exact_mod_cast Nat.sub_pos_of_lt hk)
    field_simp [hnk]
  rw [hval] at htend
  exact htend.mono_left nhdsWithin_le_nhds

end OMA.S_mo_435416_Proof

theorem OMA.solution : type_of% @OMA.S_mo_435416.main := by
  intro n k hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp0 hp1
    exact ⟨OMA.S_mo_435416_Proof.sourceDenominator_pos hk hp0 hp1,
      OMA.S_mo_435416_Proof.lower_bound_ineq hk hp0 hp1,
      OMA.S_mo_435416_Proof.upper_bound_ineq hk hp0 hp1⟩
  · intro p q hk0 hkn hp0 hpq hq1
    exact OMA.S_mo_435416_Proof.strict_mono_ratio hk0 hkn hp0 hpq hq1
  · exact OMA.S_mo_435416_Proof.tendsto_zero_right hk
  · exact OMA.S_mo_435416_Proof.tendsto_one_left hk
