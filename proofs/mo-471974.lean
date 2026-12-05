import OMAStatements.S_mo_471974

namespace Mo471974Proof

open OMA.S_mo_471974 Filter Topology

/-! ### Basic properties of Poisson and Binomial PMFs -/

private lemma poissonPMF_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) :
    0 ≤ poissonPMF lam k := by
  unfold poissonPMF
  positivity

private lemma poissonPMF_pos {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    0 < poissonPMF lam k := by
  unfold poissonPMF
  positivity

private lemma hasSum_poissonPMF_mul_pow (lam s : ℝ) :
    HasSum (fun k : ℕ => poissonPMF lam k * s ^ k) (Real.exp (-lam * (1 - s))) := by
  have h1 : HasSum (fun k : ℕ => (lam * s) ^ k / (k.factorial : ℝ)) (Real.exp (lam * s)) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (lam * s)
  have h2 := h1.mul_left (Real.exp (-lam))
  have hEq : (fun k : ℕ => Real.exp (-lam) * ((lam * s) ^ k / (k.factorial : ℝ))) =
      (fun k : ℕ => poissonPMF lam k * s ^ k) := by
    ext k
    unfold poissonPMF
    rw [mul_pow]
    ring
  rw [hEq, ← Real.exp_add] at h2
  have hexp : Real.exp (-lam + lam * s) = Real.exp (-lam * (1 - s)) := by
    congr 1; ring
  rwa [hexp] at h2

private lemma hasSum_poissonPMF (lam : ℝ) : HasSum (poissonPMF lam) 1 := by
  simpa using hasSum_poissonPMF_mul_pow lam 1

private lemma hasSum_poissonPMF_expectation (lam : ℝ) :
    HasSum (fun k : ℕ => (k : ℝ) * poissonPMF lam k) lam := by
  have h := (hasSum_poissonPMF lam).mul_left lam
  rw [mul_one] at h
  have hshift : HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * poissonPMF lam (k + 1)) lam := by
    have hEq : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * poissonPMF lam (k + 1)) =
        fun k => lam * poissonPMF lam k := by
      ext k
      unfold poissonPMF
      rw [Nat.factorial_succ, pow_succ]
      push_cast
      have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hk]
    rw [hEq]
    exact h
  rw [← hasSum_nat_add_iff' 1]
  simpa using hshift

private lemma binomPMF_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (m j : ℕ) :
    0 ≤ binomPMF m q j := by
  unfold binomPMF
  split_ifs
  · have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
    positivity
  · exact le_rfl

private lemma binomPMF_eq_zero_of_gt {m j : ℕ} {q : ℝ} (h : m < j) :
    binomPMF m q j = 0 := by
  unfold binomPMF
  rw [if_neg (not_le.mpr h)]

private lemma sum_binomPMF_mul_pow (m : ℕ) (q s : ℝ) :
    ∑ j ∈ Finset.range (m + 1), binomPMF m q j * s ^ j = (1 - q + q * s) ^ m := by
  have h := add_pow (q * s) (1 - q) m
  rw [add_comm (q * s) (1 - q)] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro j hj
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  unfold binomPMF
  rw [if_pos hjm, mul_pow]
  ring

private lemma sum_binomPMF (m : ℕ) (q : ℝ) :
    ∑ j ∈ Finset.range (m + 1), binomPMF m q j = 1 := by
  simpa using sum_binomPMF_mul_pow m q 1

private lemma sum_binomPMF_expectation (m : ℕ) (q : ℝ) :
    ∑ j ∈ Finset.range (m + 1), (j : ℝ) * binomPMF m q j = (m : ℝ) * q := by
  cases m with
  | zero => simp [binomPMF]
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hterm : ∀ j ∈ Finset.range (m + 1),
        ((j + 1 : ℕ) : ℝ) * binomPMF (m + 1) q (j + 1) =
          ((m + 1 : ℕ) : ℝ) * q * binomPMF m q j := by
      intro j hj
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hj1 : j + 1 ≤ m + 1 := Nat.succ_le_succ hjm
      unfold binomPMF
      rw [if_pos hj1, if_pos hjm]
      have hch : (((m + 1) * m.choose j : ℕ) : ℝ) =
          (((m + 1).choose (j + 1) * (j + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_one_mul_choose_eq m j
      push_cast at hch
      have hsub : m + 1 - (j + 1) = m - j := Nat.succ_sub_succ m j
      rw [hsub, pow_succ]
      push_cast
      calc
        ((j : ℝ) + 1) * (((m + 1).choose (j + 1) : ℝ) * (q ^ j * q) * (1 - q) ^ (m - j))
            = (((m + 1).choose (j + 1) : ℝ) * ((j : ℝ) + 1)) * (q ^ j * q * (1 - q) ^ (m - j)) := by
              ring
        _ = (((m : ℝ) + 1) * (m.choose j : ℝ)) * (q ^ j * q * (1 - q) ^ (m - j)) := by
              rw [← hch]
        _ = ((m : ℝ) + 1) * q * ((m.choose j : ℝ) * q ^ j * (1 - q) ^ (m - j)) := by
              ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_binomPMF, mul_one]

private lemma binomPMF_succ (m : ℕ) (q : ℝ) (j : ℕ) :
    binomPMF (m + 1) q j =
      (1 - q) * binomPMF m q j + (if j = 0 then 0 else q * binomPMF m q (j - 1)) := by
  cases j with
  | zero =>
    simp [binomPMF, pow_succ']
  | succ i =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    by_cases him : i ≤ m
    · by_cases hi1 : i + 1 ≤ m
      · unfold binomPMF
        rw [if_pos (Nat.succ_le_succ him), if_pos hi1, if_pos him, Nat.choose_succ_succ]
        have hsub1 : m + 1 - (i + 1) = m - i := Nat.succ_sub_succ m i
        have hsub2 : m - i = (m - (i + 1)) + 1 := by omega
        rw [hsub1, hsub2, pow_succ', pow_succ]
        push_cast
        ring
      · have heq : i = m := by omega
        subst heq
        unfold binomPMF
        rw [if_pos le_rfl, if_neg (by omega), if_pos le_rfl]
        simp [pow_succ']
    · unfold binomPMF
      rw [if_neg (by omega), if_neg (by omega), if_neg him]
      ring

/-! ### Transition kernel properties -/

private lemma kernel_nonneg {δ lam : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hlam : 0 ≤ lam)
    (n k : ℕ) : 0 ≤ kernel δ lam n k := by
  unfold kernel
  apply Finset.sum_nonneg
  intro j _
  exact mul_nonneg (binomPMF_nonneg (sub_nonneg.mpr hδ1) (by linarith) (n - 1) j)
    (poissonPMF_nonneg hlam (k - j))

private lemma kernel_pos_zero {δ lam : ℝ} (hδ0 : 0 < δ) (hlam : 0 < lam) (n : ℕ) :
    0 < kernel δ lam n 0 := by
  unfold kernel binomPMF
  simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, zero_le, ↓reduceIte,
    Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, sub_sub_cancel,
    Nat.sub_zero]
  exact mul_pos (pow_pos hδ0 (n - 1)) (poissonPMF_pos hlam 0)

/-- Rewrite `kernel δ lam n k` as a finite sum over the support `Finset.range (n - 1 + 1)`
of the Binomial distribution. -/
private lemma kernel_eq_sum_support (δ lam : ℝ) (n k : ℕ) :
    kernel δ lam n k =
      ∑ j ∈ Finset.range (n - 1 + 1),
        if j ≤ k then binomPMF (n - 1) (1 - δ) j * poissonPMF lam (k - j) else 0 := by
  unfold kernel
  have h1 : ∑ j ∈ Finset.range (k + 1),
      binomPMF (n - 1) (1 - δ) j * poissonPMF lam (k - j) =
    ∑ j ∈ Finset.range (max k (n - 1) + 1),
      if j ≤ k then binomPMF (n - 1) (1 - δ) j * poissonPMF lam (k - j) else 0 := by
    rw [← Finset.sum_filter]
    apply Finset.sum_congr
    · ext j
      simp only [Finset.mem_range, Finset.mem_filter]
      omega
    · intro j _; rfl
  have h2 : ∑ j ∈ Finset.range (n - 1 + 1),
      (if j ≤ k then binomPMF (n - 1) (1 - δ) j * poissonPMF lam (k - j) else 0) =
    ∑ j ∈ Finset.range (max k (n - 1) + 1),
      (if j ≤ k then binomPMF (n - 1) (1 - δ) j * poissonPMF lam (k - j) else 0) := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j _ hjnot
    have hgt : n - 1 < j := by
      simp only [Finset.mem_range] at hjnot
      omega
    split_ifs
    · rw [binomPMF_eq_zero_of_gt hgt, zero_mul]
    · rfl
  rw [h1, h2]

private lemma hasSum_shift_indicator (j : ℕ) (f : ℕ → ℝ) (a : ℝ)
    (hf : HasSum (fun r : ℕ => f (r + j)) a) :
    HasSum (fun k : ℕ => if j ≤ k then f k else 0) a := by
  rw [← hasSum_nat_add_iff' j]
  have hzero : ∑ i ∈ Finset.range j, (if j ≤ i then f i else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [if_neg (not_le.mpr (Finset.mem_range.mp hi))]
  rw [hzero, sub_zero]
  have hEq : (fun r : ℕ => if j ≤ r + j then f (r + j) else 0) = fun r => f (r + j) := by
    ext r
    rw [if_pos (Nat.le_add_left j r)]
  rw [hEq]
  exact hf

private lemma hasSum_kernel_mul_pow (δ lam s : ℝ) (n : ℕ) :
    HasSum (fun k : ℕ => kernel δ lam n k * s ^ k)
      ((δ + (1 - δ) * s) ^ (n - 1) * Real.exp (-lam * (1 - s))) := by
  have hterm : ∀ j ∈ Finset.range (n - 1 + 1),
      HasSum (fun k : ℕ =>
        (if j ≤ k then binomPMF (n - 1) (1 - δ) j * poissonPMF lam (k - j) else 0) * s ^ k)
        (binomPMF (n - 1) (1 - δ) j * s ^ j * Real.exp (-lam * (1 - s))) := by
    intro j _
    have hs := (hasSum_poissonPMF_mul_pow lam s).mul_left (binomPMF (n - 1) (1 - δ) j * s ^ j)
    have hsh := hasSum_shift_indicator j
      (fun k => binomPMF (n - 1) (1 - δ) j * poissonPMF lam (k - j) * s ^ k)
      (binomPMF (n - 1) (1 - δ) j * s ^ j * Real.exp (-lam * (1 - s)))
      (by
        have hEq : (fun r : ℕ =>
            binomPMF (n - 1) (1 - δ) j * poissonPMF lam (r + j - j) * s ^ (r + j)) =
          fun r => binomPMF (n - 1) (1 - δ) j * s ^ j * (poissonPMF lam r * s ^ r) := by
          ext r
          rw [Nat.add_sub_cancel, pow_add]
          ring
        rw [hEq]
        exact hs)
    have hEq2 : (fun k : ℕ =>
        (if j ≤ k then binomPMF (n - 1) (1 - δ) j * poissonPMF lam (k - j) else 0) * s ^ k) =
      fun k => if j ≤ k then binomPMF (n - 1) (1 - δ) j * poissonPMF lam (k - j) * s ^ k else 0 := by
      ext k
      split_ifs <;> ring
    rw [hEq2]
    exact hsh
  have hsum := hasSum_sum hterm
  have hEq : (fun k : ℕ => kernel δ lam n k * s ^ k) =
      (fun k : ℕ => ∑ j ∈ Finset.range (n - 1 + 1),
        (if j ≤ k then binomPMF (n - 1) (1 - δ) j * poissonPMF lam (k - j) else 0) * s ^ k) := by
    ext k
    rw [kernel_eq_sum_support, Finset.sum_mul]
  have hval : ∑ j ∈ Finset.range (n - 1 + 1),
      binomPMF (n - 1) (1 - δ) j * s ^ j * Real.exp (-lam * (1 - s)) =
      (δ + (1 - δ) * s) ^ (n - 1) * Real.exp (-lam * (1 - s)) := by
    rw [← Finset.sum_mul, sum_binomPMF_mul_pow]
    ring
  rw [hEq, ← hval]
  exact hsum

private lemma hasSum_kernel (δ lam : ℝ) (n : ℕ) :
    HasSum (fun k : ℕ => kernel δ lam n k) 1 := by
  have h := hasSum_kernel_mul_pow δ lam 1 n
  simpa using h

private lemma hasSum_kernel_expectation (δ lam : ℝ) (n : ℕ) :
    HasSum (fun k : ℕ => (k : ℝ) * kernel δ lam n k)
      (((n - 1 : ℕ) : ℝ) * (1 - δ) + lam) := by
  have hterm : ∀ j ∈ Finset.range (n - 1 + 1),
      HasSum (fun k : ℕ =>
        (k : ℝ) * (if j ≤ k then binomPMF (n - 1) (1 - δ) j * poissonPMF lam (k - j) else 0))
        ((j : ℝ) * binomPMF (n - 1) (1 - δ) j + binomPMF (n - 1) (1 - δ) j * lam) := by
    intro j _
    have h1 := (hasSum_poissonPMF lam).mul_left ((j : ℝ) * binomPMF (n - 1) (1 - δ) j)
    rw [mul_one] at h1
    have h2 := (hasSum_poissonPMF_expectation lam).mul_left (binomPMF (n - 1) (1 - δ) j)
    have hadd := h1.add h2
    have hsh := hasSum_shift_indicator j
      (fun k => (k : ℝ) * (binomPMF (n - 1) (1 - δ) j * poissonPMF lam (k - j)))
      ((j : ℝ) * binomPMF (n - 1) (1 - δ) j + binomPMF (n - 1) (1 - δ) j * lam)
      (by
        have hEq : (fun r : ℕ =>
            ((r + j : ℕ) : ℝ) * (binomPMF (n - 1) (1 - δ) j * poissonPMF lam (r + j - j))) =
          (fun r : ℕ => (j : ℝ) * binomPMF (n - 1) (1 - δ) j * poissonPMF lam r +
            binomPMF (n - 1) (1 - δ) j * ((r : ℝ) * poissonPMF lam r)) := by
          ext r
          rw [Nat.add_sub_cancel]
          push_cast
          ring
        rw [hEq]
        exact hadd)
    have hEq2 : (fun k : ℕ =>
        (k : ℝ) * (if j ≤ k then binomPMF (n - 1) (1 - δ) j * poissonPMF lam (k - j) else 0)) =
      fun k => if j ≤ k then (k : ℝ) * (binomPMF (n - 1) (1 - δ) j * poissonPMF lam (k - j)) else 0 := by
      ext k
      split_ifs <;> ring
    rw [hEq2]
    exact hsh
  have hsum := hasSum_sum hterm
  have hEq : (fun k : ℕ => (k : ℝ) * kernel δ lam n k) =
      (fun k : ℕ => ∑ j ∈ Finset.range (n - 1 + 1),
        (k : ℝ) * (if j ≤ k then binomPMF (n - 1) (1 - δ) j * poissonPMF lam (k - j) else 0)) := by
    ext k
    rw [kernel_eq_sum_support, Finset.mul_sum]
  have hval : ∑ j ∈ Finset.range (n - 1 + 1),
      ((j : ℝ) * binomPMF (n - 1) (1 - δ) j + binomPMF (n - 1) (1 - δ) j * lam) =
      ((n - 1 : ℕ) : ℝ) * (1 - δ) + lam := by
    rw [Finset.sum_add_distrib, sum_binomPMF_expectation, ← Finset.sum_mul, sum_binomPMF, one_mul]
  rw [hEq, ← hval]
  exact hsum

private lemma kernel_one_eq_zero (δ lam : ℝ) (k : ℕ) :
    kernel δ lam 1 k = kernel δ lam 0 k := rfl

private lemma kernel_succ_succ (δ lam : ℝ) (n k : ℕ) :
    kernel δ lam (n + 2) k =
      δ * kernel δ lam (n + 1) k +
        (if k = 0 then 0 else (1 - δ) * kernel δ lam (n + 1) (k - 1)) := by
  unfold kernel
  have hsub2 : n + 2 - 1 = n + 1 := by omega
  have hsub1 : n + 1 - 1 = n := by omega
  rw [hsub2, hsub1]
  have hsplit : ∑ j ∈ Finset.range (k + 1),
      binomPMF (n + 1) (1 - δ) j * poissonPMF lam (k - j) =
    ∑ j ∈ Finset.range (k + 1),
      (δ * (binomPMF n (1 - δ) j * poissonPMF lam (k - j)) +
        (if j = 0 then 0 else (1 - δ) * binomPMF n (1 - δ) (j - 1)) * poissonPMF lam (k - j)) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [binomPMF_succ n (1 - δ) j]
    ring
  rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  cases k with
  | zero => simp
  | succ k' =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, zero_mul, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.succ_sub_succ, Nat.sub_zero]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

/-! ### General distribution, tail, and expectation lemmas -/

private lemma probDist_le_one {p : ℕ → ℝ} (hp : IsProbDist p) (n : ℕ) : p n ≤ 1 := by
  have h := le_hasSum hp.2 n (fun i _ => hp.1 i)
  exact h

private lemma dirac0_isProbDist : IsProbDist dirac0 := by
  refine ⟨fun n => by unfold dirac0; split_ifs <;> norm_num, ?_⟩
  unfold dirac0
  simpa [eq_comm] using hasSum_ite_eq (0 : ℕ) (1 : ℝ)

private lemma dirac0_hasFiniteMean : HasFiniteMean dirac0 := by
  have h0 : (fun n : ℕ => (n : ℝ) * dirac0 n) = fun _ => 0 := by
    ext n
    unfold dirac0
    split_ifs with h
    · subst h; simp
    · simp
  rw [HasFiniteMean, h0]
  exact summable_zero

private lemma dirac0_expectation : expectation dirac0 = 0 := by
  have h0 : (fun n : ℕ => (n : ℝ) * dirac0 n) = fun _ => 0 := by
    ext n
    unfold dirac0
    split_ifs with h
    · subst h; simp
    · simp
  rw [expectation, h0, tsum_zero]

private lemma dirac0_tailProb (m : ℕ) : tailProb dirac0 m = 0 := by
  unfold tailProb dirac0
  have h0 : (fun n : ℕ => if n + m + 1 = 0 then (1 : ℝ) else 0) = fun _ => 0 := by
    ext n
    simp
  rw [h0, tsum_zero]

private lemma tailProb_nonneg {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) (m : ℕ) :
    0 ≤ tailProb p m :=
  tsum_nonneg (fun n => hp (n + m + 1))

private lemma summable_shift {p : ℕ → ℝ} (hp : Summable p) (k : ℕ) :
    Summable (fun n : ℕ => p (n + k)) :=
  (summable_nat_add_iff k).mpr hp

private lemma tailProb_le_one {p : ℕ → ℝ} (hp : IsProbDist p) (m : ℕ) :
    tailProb p m ≤ 1 := by
  have hsh : HasSum (fun n : ℕ => p (n + (m + 1))) (1 - ∑ i ∈ Finset.range (m + 1), p i) :=
    (hasSum_nat_add_iff' (m + 1)).mpr hp.2
  have hsum : tailProb p m = 1 - ∑ i ∈ Finset.range (m + 1), p i := by
    unfold tailProb
    have hEq : (fun n : ℕ => p (n + m + 1)) = (fun n : ℕ => p (n + (m + 1))) := by
      ext n; ring_nf
    rw [hEq, hsh.tsum_eq]
  rw [hsum]
  have hnn : 0 ≤ ∑ i ∈ Finset.range (m + 1), p i :=
    Finset.sum_nonneg (fun i _ => hp.1 i)
  linarith

private lemma tailProb_zero {p : ℕ → ℝ} (hp : IsProbDist p) :
    tailProb p 0 = 1 - p 0 := by
  have hsh : HasSum (fun n : ℕ => p (n + 1)) (1 - p 0) := by
    simpa using (hasSum_nat_add_iff' 1).mpr hp.2
  simpa [tailProb] using hsh.tsum_eq

private lemma tailProb_sub_succ {p : ℕ → ℝ} (hp : Summable p) (m : ℕ) :
    tailProb p m - tailProb p (m + 1) = p (m + 1) := by
  have hs : Summable (fun n : ℕ => p (n + m + 1)) := by
    have hEq : (fun n : ℕ => p (n + m + 1)) = fun n => p (n + (m + 1)) := by
      ext n; ring_nf
    rw [hEq]
    exact summable_shift hp (m + 1)
  have h0 := hs.tsum_eq_zero_add
  have hEq : (∑' n : ℕ, p (n + 1 + m + 1)) = tailProb p (m + 1) := by
    unfold tailProb
    congr 1
    ext n; ring_nf
  change (∑' n : ℕ, p (n + m + 1)) - tailProb p (m + 1) = p (m + 1)
  rw [h0, hEq]
  simp

private lemma tailProb_antitone {p : ℕ → ℝ} (hp : IsProbDist p) (m : ℕ) :
    tailProb p (m + 1) ≤ tailProb p m := by
  have h := tailProb_sub_succ hp.2.summable m
  linarith [hp.1 (m + 1)]

private lemma tailProb_kernel_succ_succ (δ lam : ℝ) (n m : ℕ) :
    tailProb (kernel δ lam (n + 2)) m =
      tailProb (kernel δ lam (n + 1)) m + (1 - δ) * kernel δ lam (n + 1) m := by
  have hsum1 : Summable (fun k : ℕ => kernel δ lam (n + 1) k) :=
    (hasSum_kernel δ lam (n + 1)).summable
  have hs_a : Summable (fun r : ℕ => δ * kernel δ lam (n + 1) (r + m + 1)) := by
    have hEq : (fun r : ℕ => δ * kernel δ lam (n + 1) (r + m + 1)) =
        fun r => δ * kernel δ lam (n + 1) (r + (m + 1)) := by
      ext r; ring_nf
    rw [hEq]
    exact (summable_shift hsum1 (m + 1)).mul_left δ
  have hs_b : Summable (fun r : ℕ => (1 - δ) * kernel δ lam (n + 1) (r + m)) :=
    (summable_shift hsum1 m).mul_left (1 - δ)
  have hEq : (fun r : ℕ => kernel δ lam (n + 2) (r + m + 1)) =
      (fun r : ℕ => δ * kernel δ lam (n + 1) (r + m + 1) +
        (1 - δ) * kernel δ lam (n + 1) (r + m)) := by
    ext r
    rw [kernel_succ_succ]
    simp
  unfold tailProb
  rw [hEq, hs_a.tsum_add hs_b, tsum_mul_left, tsum_mul_left]
  have h0 : (∑' r : ℕ, kernel δ lam (n + 1) (r + m)) =
      kernel δ lam (n + 1) m + ∑' r : ℕ, kernel δ lam (n + 1) (r + m + 1) := by
    have hs := summable_shift hsum1 m
    rw [hs.tsum_eq_zero_add]
    simp only [zero_add]
    have hEq' : (fun r : ℕ => kernel δ lam (n + 1) (r + 1 + m)) =
        fun r => kernel δ lam (n + 1) (r + m + 1) := by
      ext r; ring_nf
    rw [hEq']
  rw [h0]
  ring

private lemma tailProb_kernel_telescope (δ lam : ℝ) (n m : ℕ) :
    tailProb (kernel δ lam n) m =
      tailProb (kernel δ lam 0) m +
        ∑ j ∈ Finset.range n, if j = 0 then 0 else (1 - δ) * kernel δ lam j m := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero =>
      simp
      rfl
    | succ k =>
      rw [tailProb_kernel_succ_succ δ lam k m, ih,
        Finset.sum_range_succ (f := fun j => if j = 0 then 0 else (1 - δ) * kernel δ lam j m) (k + 1)]
      simp [add_assoc]

/-! ### Double-sum Fubini for nonnegative series on `ℕ × ℕ` -/

private lemma hasSum_swap_nonneg {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ} {S : ℝ}
    (hf : ∀ n k, 0 ≤ f n k)
    (hrow : ∀ n, HasSum (fun k => f n k) (g n))
    (hcol : HasSum g S) :
    (∀ k, Summable (fun n => f n k)) ∧ HasSum (fun k => ∑' n, f n k) S := by
  have hprod : Summable (Function.uncurry f) := by
    rw [summable_prod_of_nonneg (f := Function.uncurry f) (fun p => hf p.1 p.2)]
    refine ⟨fun n => (hrow n).summable, ?_⟩
    have hEq : (fun n => ∑' k, Function.uncurry f (n, k)) = g := by
      ext n; exact (hrow n).tsum_eq
    rw [hEq]
    exact hcol.summable
  have hprod_swap : Summable (fun p : ℕ × ℕ => f p.2 p.1) := hprod.prod_symm
  have hswap := (summable_prod_of_nonneg (f := fun p : ℕ × ℕ => f p.2 p.1)
    (fun p => hf p.2 p.1)).mp hprod_swap
  refine ⟨hswap.1, ?_⟩
  have htsum : ∑' k, ∑' n, f n k = S := by
    rw [Summable.tsum_comm hprod]
    have hEq : (fun n => ∑' k, f n k) = g := by
      ext n; exact (hrow n).tsum_eq
    rw [hEq, hcol.tsum_eq]
  rw [← htsum]
  exact hswap.2.hasSum

/-! ### Step operator: probability preservation, PGF recursion, and expectation recursion -/

private lemma step_isProbDist {δ lam : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hlam : 0 ≤ lam)
    {p : ℕ → ℝ} (hp : IsProbDist p) : IsProbDist (step δ lam p) := by
  have hsw := hasSum_swap_nonneg
    (f := fun n k => p n * kernel δ lam n k)
    (g := p) (S := 1)
    (fun n k => mul_nonneg (hp.1 n) (kernel_nonneg hδ0 hδ1 hlam n k))
    (fun n => by simpa using (hasSum_kernel δ lam n).mul_left (p n))
    hp.2
  refine ⟨fun k => tsum_nonneg (fun n => mul_nonneg (hp.1 n) (kernel_nonneg hδ0 hδ1 hlam n k)),
    hsw.2⟩

private lemma step_pgf {δ lam s : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hlam : 0 ≤ lam)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {p : ℕ → ℝ} (hp : IsProbDist p) :
    pgf (step δ lam p) s =
      Real.exp (-lam * (1 - s)) *
        (p 0 + (pgf p (δ + (1 - δ) * s) - p 0) / (δ + (1 - δ) * s)) := by
  set u : ℝ := δ + (1 - δ) * s with hu_def
  have hu_pos : 0 < u := by nlinarith
  have hu_le : u ≤ 1 := by nlinarith
  have hterm_summable : Summable (fun n : ℕ => p n * u ^ (n - 1)) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hp.1 n) (pow_nonneg hu_pos.le _))
      (fun n => ?_) hp.2.summable
    have hpow : u ^ (n - 1) ≤ 1 := pow_le_one₀ hu_pos.le hu_le
    nlinarith [hp.1 n]
  have hsw := hasSum_swap_nonneg
    (f := fun n k => p n * (kernel δ lam n k * s ^ k))
    (g := fun n => p n * (u ^ (n - 1) * Real.exp (-lam * (1 - s))))
    (S := (∑' n : ℕ, p n * u ^ (n - 1)) * Real.exp (-lam * (1 - s)))
    (fun n k => mul_nonneg (hp.1 n) (mul_nonneg (kernel_nonneg hδ0.le hδ1 hlam n k)
      (pow_nonneg hs0 k)))
    (fun n => (hasSum_kernel_mul_pow δ lam s n).mul_left (p n))
    (by
      have hEq : (fun n : ℕ => p n * (u ^ (n - 1) * Real.exp (-lam * (1 - s)))) =
          (fun n : ℕ => (p n * u ^ (n - 1)) * Real.exp (-lam * (1 - s))) := by
        ext n; ring
      rw [hEq]
      exact hterm_summable.hasSum.mul_right (Real.exp (-lam * (1 - s))))
  have hpgf_step : pgf (step δ lam p) s =
      (∑' n : ℕ, p n * u ^ (n - 1)) * Real.exp (-lam * (1 - s)) := by
    unfold pgf step
    have hEq : (fun k : ℕ => (∑' n : ℕ, p n * kernel δ lam n k) * s ^ k) =
        (fun k : ℕ => ∑' n : ℕ, p n * (kernel δ lam n k * s ^ k)) := by
      ext k
      rw [← tsum_mul_right]
      congr 1; ext n; ring
    rw [hEq, hsw.2.tsum_eq]
  rw [hpgf_step, mul_comm]
  congr 1
  have hpgf_summable : Summable (fun n : ℕ => p n * u ^ n) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hp.1 n) (pow_nonneg hu_pos.le _))
      (fun n => ?_) hp.2.summable
    have hpow : u ^ n ≤ 1 := pow_le_one₀ hu_pos.le hu_le
    nlinarith [hp.1 n]
  have hsplit1 : ∑' n : ℕ, p n * u ^ (n - 1) = p 0 + ∑' n : ℕ, p (n + 1) * u ^ n := by
    rw [hterm_summable.tsum_eq_zero_add]
    simp
  have hsplit2 : pgf p u = p 0 + u * ∑' n : ℕ, p (n + 1) * u ^ n := by
    unfold pgf
    rw [hpgf_summable.tsum_eq_zero_add]
    simp only [pow_zero, mul_one]
    congr 1
    rw [← tsum_mul_left]
    congr 1
    ext n
    rw [pow_succ']
    ring
  rw [hsplit1, hsplit2]
  have hu_ne : u ≠ 0 := hu_pos.ne'
  field_simp [hu_ne]
  ring

private lemma step_expectation {δ lam : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hlam : 0 ≤ lam)
    {p : ℕ → ℝ} (hp : IsProbDist p) (hm : HasFiniteMean p) :
    HasFiniteMean (step δ lam p) ∧
      expectation (step δ lam p) = (1 - δ) * (expectation p - (1 - p 0)) + lam := by
  have hsub_sum : HasSum (fun n : ℕ => ((n - 1 : ℕ) : ℝ) * p n) (expectation p - (1 - p 0)) := by
    have hdiff : HasSum (fun n : ℕ => ((n : ℝ) * p (n + 1))) (expectation p - (1 - p 0)) := by
      have ha : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * p (n + 1)) (expectation p) := by
        have h := (hasSum_nat_add_iff' 1).mpr hm.hasSum
        simpa [expectation] using h
      have hb : HasSum (fun n : ℕ => p (n + 1)) (1 - p 0) := by
        simpa using (hasSum_nat_add_iff' 1).mpr hp.2
      have hEq : (fun n : ℕ => (n : ℝ) * p (n + 1)) =
          (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * p (n + 1) - p (n + 1)) := by
        ext n
        push_cast
        ring
      rw [hEq]
      exact ha.sub hb
    rw [← hasSum_nat_add_iff' 1]
    simpa using hdiff
  have hg : HasSum (fun n : ℕ => p n * (((n - 1 : ℕ) : ℝ) * (1 - δ) + lam))
      ((1 - δ) * (expectation p - (1 - p 0)) + lam) := by
    have hA := hsub_sum.mul_left (1 - δ)
    have hB := hp.2.mul_right lam
    rw [one_mul] at hB
    have hEq : (fun n : ℕ => p n * (((n - 1 : ℕ) : ℝ) * (1 - δ) + lam)) =
        (fun n : ℕ => (1 - δ) * (((n - 1 : ℕ) : ℝ) * p n) + p n * lam) := by
      ext n; ring
    rw [hEq]
    exact hA.add hB
  have hsw := hasSum_swap_nonneg
    (f := fun n k => p n * ((k : ℝ) * kernel δ lam n k))
    (g := fun n => p n * (((n - 1 : ℕ) : ℝ) * (1 - δ) + lam))
    (S := (1 - δ) * (expectation p - (1 - p 0)) + lam)
    (fun n k => mul_nonneg (hp.1 n) (mul_nonneg (Nat.cast_nonneg k)
      (kernel_nonneg hδ0 hδ1 hlam n k)))
    (fun n => (hasSum_kernel_expectation δ lam n).mul_left (p n))
    hg
  have hEq : (fun k : ℕ => (k : ℝ) * step δ lam p k) =
      (fun k : ℕ => ∑' n : ℕ, p n * ((k : ℝ) * kernel δ lam n k)) := by
    ext k
    unfold step
    rw [← tsum_mul_left]
    congr 1; ext n; ring
  refine ⟨?_, ?_⟩
  · unfold HasFiniteMean
    rw [hEq]
    exact hsw.2.summable
  · unfold expectation
    rw [hEq]
    exact hsw.2.tsum_eq

/-! ### Tail-sum identity and 1-Wasserstein contraction -/

private lemma hasSum_tailProb_iff_hasFiniteMean {p : ℕ → ℝ} (hp : IsProbDist p) :
    (Summable (tailProb p) ↔ HasFiniteMean p) ∧
      (HasFiniteMean p → HasSum (tailProb p) (expectation p)) := by
  let g : ℕ → ℕ → ℝ := fun n m => if m < n then p n else 0
  have hg_nn : ∀ nm : ℕ × ℕ, 0 ≤ Function.uncurry g nm := by
    intro ⟨n, m⟩
    dsimp [g, Function.uncurry]
    split_ifs
    · exact hp.1 n
    · exact le_rfl
  have hrow : ∀ n : ℕ, HasSum (fun m : ℕ => g n m) ((n : ℝ) * p n) := by
    intro n
    have hfin : ∑ m ∈ Finset.range n, g n m = (n : ℝ) * p n := by
      calc
        ∑ m ∈ Finset.range n, g n m
            = ∑ _m ∈ Finset.range n, p n := by
              apply Finset.sum_congr rfl
              intro m hm
              dsimp [g]
              rw [if_pos (Finset.mem_range.mp hm)]
        _ = (n : ℝ) * p n := by simp
    rw [← hfin]
    apply hasSum_sum_of_ne_finset_zero
    intro m hm
    dsimp [g]
    rw [if_neg (by simpa [Finset.mem_range] using hm)]
  have hcol : ∀ m : ℕ, HasSum (fun n : ℕ => g n m) (tailProb p m) := by
    intro m
    have hsh : HasSum (fun r : ℕ => p (r + m + 1)) (tailProb p m) := by
      have hs : Summable (fun r : ℕ => p (r + m + 1)) := by
        have h := summable_shift hp.2.summable (m + 1)
        convert h using 1
        ext r; ring_nf
      exact hs.hasSum
    have h1 := hasSum_shift_indicator (m + 1) p (tailProb p m) (by
      convert hsh using 1
      ext r; ring_nf)
    convert h1 using 1
    ext n
    dsimp [g]
    by_cases h : m < n
    · rw [if_pos h, if_pos (Nat.succ_le_of_lt h)]
    · rw [if_neg h, if_neg (by omega)]
  have hEq1 : tailProb p = fun m => ∑' n, g n m := by
    ext m; exact (hcol m).tsum_eq.symm
  have hEq2 : (fun n : ℕ => (n : ℝ) * p n) = fun n => ∑' m, g n m := by
    ext n; exact (hrow n).tsum_eq.symm
  have hEq2u : (fun n : ℕ => ∑' m : ℕ, Function.uncurry g (n, m)) =
      fun n : ℕ => (n : ℝ) * p n := by
    ext n; exact (hrow n).tsum_eq
  have hiff : Summable (tailProb p) ↔ HasFiniteMean p := by
    constructor
    · intro hT
      have hprod_swap : Summable (fun mn : ℕ × ℕ => g mn.2 mn.1) := by
        rw [summable_prod_of_nonneg (f := fun mn : ℕ × ℕ => g mn.2 mn.1)
          (fun mn => hg_nn (mn.2, mn.1))]
        refine ⟨fun m => (hcol m).summable, ?_⟩
        rw [← hEq1]
        exact hT
      have hprod : Summable (Function.uncurry g) := hprod_swap.prod_symm
      have h2 := (summable_prod_of_nonneg (f := Function.uncurry g) hg_nn).mp hprod
      unfold HasFiniteMean
      rw [← hEq2u]
      exact h2.2
    · intro hm
      have hprod : Summable (Function.uncurry g) := by
        rw [summable_prod_of_nonneg (f := Function.uncurry g) hg_nn]
        refine ⟨fun n => (hrow n).summable, ?_⟩
        rw [hEq2u]
        exact hm
      have hprod_swap : Summable (fun mn : ℕ × ℕ => g mn.2 mn.1) := hprod.prod_symm
      have h2 := (summable_prod_of_nonneg (f := fun mn : ℕ × ℕ => g mn.2 mn.1)
        (fun mn => hg_nn (mn.2, mn.1))).mp hprod_swap
      rw [hEq1]
      exact h2.2
  refine ⟨hiff, fun hm => ?_⟩
  have hprod : Summable (Function.uncurry g) := by
    rw [summable_prod_of_nonneg (f := Function.uncurry g) hg_nn]
    refine ⟨fun n => (hrow n).summable, ?_⟩
    rw [hEq2u]
    exact hm
  have hsumT : Summable (tailProb p) := hiff.mpr hm
  have htsum : ∑' m : ℕ, tailProb p m = expectation p := by
    rw [hEq1, Summable.tsum_comm hprod]
    unfold expectation
    rw [hEq2]
  rw [← htsum]
  exact hsumT.hasSum

private lemma summable_abs_tailProb_sub {p q : ℕ → ℝ}
    (hp : IsProbDist p) (hmp : HasFiniteMean p)
    (hq : IsProbDist q) (hmq : HasFiniteMean q) :
    Summable (fun m : ℕ => |tailProb p m - tailProb q m|) := by
  have hTp : Summable (tailProb p) := (hasSum_tailProb_iff_hasFiniteMean hp).1.mpr hmp
  have hTq : Summable (tailProb q) := (hasSum_tailProb_iff_hasFiniteMean hq).1.mpr hmq
  exact Summable.of_nonneg_of_le (fun m => abs_nonneg _)
    (fun m => by
      have h1 := tailProb_nonneg hp.1 m
      have h2 := tailProb_nonneg hq.1 m
      rw [abs_le]
      constructor <;> linarith)
    (hTp.add hTq)

private lemma w1Dist_nonneg (p q : ℕ → ℝ) : 0 ≤ w1Dist p q :=
  tsum_nonneg (fun _ => abs_nonneg _)

private lemma w1Dist_comm (p q : ℕ → ℝ) : w1Dist p q = w1Dist q p := by
  unfold w1Dist
  congr 1
  ext m
  exact abs_sub_comm _ _

private lemma w1Dist_triangle {p q r : ℕ → ℝ}
    (hp : IsProbDist p) (hmp : HasFiniteMean p)
    (hq : IsProbDist q) (hmq : HasFiniteMean q)
    (hr : IsProbDist r) (hmr : HasFiniteMean r) :
    w1Dist p r ≤ w1Dist p q + w1Dist q r := by
  have h1 := summable_abs_tailProb_sub hp hmp hq hmq
  have h2 := summable_abs_tailProb_sub hq hmq hr hmr
  have h3 := summable_abs_tailProb_sub hp hmp hr hmr
  unfold w1Dist
  rw [← h1.tsum_add h2]
  exact h3.tsum_le_tsum (fun m => abs_sub_le (tailProb p m) (tailProb q m) (tailProb r m))
    (h1.add h2)

private lemma l1_le_two_mul_w1Dist {p q : ℕ → ℝ}
    (hp : IsProbDist p) (hmp : HasFiniteMean p)
    (hq : IsProbDist q) (hmq : HasFiniteMean q) :
    ∑' k : ℕ, |p k - q k| ≤ 2 * w1Dist p q := by
  have hW : Summable (fun m : ℕ => |tailProb p m - tailProb q m|) :=
    summable_abs_tailProb_sub hp hmp hq hmq
  have hW_shift : Summable (fun m : ℕ => |tailProb p (m + 1) - tailProb q (m + 1)|) :=
    (summable_nat_add_iff 1).mpr hW
  have hl1 : Summable (fun k : ℕ => |p k - q k|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
      (fun k => by
        rw [abs_le]
        constructor <;> linarith [hp.1 k, hq.1 k])
      (hp.2.summable.add hq.2.summable)
  rw [hl1.tsum_eq_zero_add]
  have h0 : |p 0 - q 0| = |tailProb p 0 - tailProb q 0| := by
    have hp0 := tailProb_zero hp
    have hq0 := tailProb_zero hq
    have : p 0 - q 0 = -(tailProb p 0 - tailProb q 0) := by linarith
    rw [this, abs_neg]
  have hsucc : ∑' m : ℕ, |p (m + 1) - q (m + 1)| ≤
      (∑' m : ℕ, |tailProb p m - tailProb q m|) +
        ∑' m : ℕ, |tailProb p (m + 1) - tailProb q (m + 1)| := by
    rw [← hW.tsum_add hW_shift]
    exact ((summable_nat_add_iff 1).mpr hl1).tsum_le_tsum
      (fun m => by
        rw [← tailProb_sub_succ hp.2.summable m, ← tailProb_sub_succ hq.2.summable m]
        have hEq : (tailProb p m - tailProb p (m + 1)) - (tailProb q m - tailProb q (m + 1)) =
            (tailProb p m - tailProb q m) - (tailProb p (m + 1) - tailProb q (m + 1)) := by ring
        rw [hEq]
        exact abs_sub _ _)
      (hW.add hW_shift)
  have hW0 := hW.tsum_eq_zero_add
  unfold w1Dist
  linarith

private lemma abs_expectation_sub_le_w1Dist {p q : ℕ → ℝ}
    (hp : IsProbDist p) (hmp : HasFiniteMean p)
    (hq : IsProbDist q) (hmq : HasFiniteMean q) :
    |expectation p - expectation q| ≤ w1Dist p q := by
  have hTp := (hasSum_tailProb_iff_hasFiniteMean hp).2 hmp
  have hTq := (hasSum_tailProb_iff_hasFiniteMean hq).2 hmq
  have hW := summable_abs_tailProb_sub hp hmp hq hmq
  rw [← hTp.tsum_eq, ← hTq.tsum_eq, ← hTp.summable.tsum_sub hTq.summable]
  have hle1 : ∑' m : ℕ, (tailProb p m - tailProb q m) ≤ w1Dist p q :=
    (hTp.summable.sub hTq.summable).tsum_le_tsum (fun m => le_abs_self _) hW
  have hle2 : -(∑' m : ℕ, (tailProb p m - tailProb q m)) ≤ w1Dist p q := by
    rw [← tsum_neg]
    exact (hTp.summable.sub hTq.summable).neg.tsum_le_tsum (fun m => neg_le_abs _) hW
  exact abs_le.mpr ⟨by linarith, hle1⟩

private lemma tailProb_step_formula {δ lam : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hlam : 0 ≤ lam)
    {p : ℕ → ℝ} (hp : IsProbDist p) (m : ℕ) :
    tailProb (step δ lam p) m =
      tailProb (kernel δ lam 0) m +
        (1 - δ) * ∑' j : ℕ, tailProb p (j + 1) * kernel δ lam (j + 1) m := by
  have hstep_tail : tailProb (step δ lam p) m = ∑' n : ℕ, p n * tailProb (kernel δ lam n) m := by
    have hsw := hasSum_swap_nonneg
      (f := fun n r => p n * kernel δ lam n (r + m + 1))
      (g := fun n => p n * tailProb (kernel δ lam n) m)
      (S := ∑' n : ℕ, p n * tailProb (kernel δ lam n) m)
      (fun n r => mul_nonneg (hp.1 n) (kernel_nonneg hδ0 hδ1 hlam n (r + m + 1)))
      (fun n => by
        have hk : Summable (fun r : ℕ => kernel δ lam n (r + m + 1)) := by
          have h := summable_shift (hasSum_kernel δ lam n).summable (m + 1)
          convert h using 1
          ext r; ring_nf
        exact hk.hasSum.mul_left (p n))
      (by
        refine Summable.hasSum (Summable.of_nonneg_of_le
          (fun n => mul_nonneg (hp.1 n) (tailProb_nonneg (kernel_nonneg hδ0 hδ1 hlam n) m))
          (fun n => ?_) hp.2.summable)
        have hle : tailProb (kernel δ lam n) m ≤ 1 :=
          tailProb_le_one ⟨kernel_nonneg hδ0 hδ1 hlam n, hasSum_kernel δ lam n⟩ m
        nlinarith [hp.1 n])
    unfold tailProb step
    exact hsw.2.tsum_eq
  rw [hstep_tail]
  let w : ℕ → ℝ := fun j => if j = 0 then 0 else (1 - δ) * kernel δ lam j m
  have hw_nn : ∀ j : ℕ, 0 ≤ w j := by
    intro j
    dsimp [w]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (sub_nonneg.mpr hδ1) (kernel_nonneg hδ0 hδ1 hlam j m)
  let h : ℕ → ℕ → ℝ := fun n j => if j < n then p n * w j else 0
  have hh_nn : ∀ n j : ℕ, 0 ≤ h n j := by
    intro n j
    dsimp [h]
    split_ifs
    · exact mul_nonneg (hp.1 n) (hw_nn j)
    · exact le_rfl
  have hrow : ∀ n : ℕ,
      HasSum (fun j : ℕ => h n j)
        (p n * (tailProb (kernel δ lam n) m - tailProb (kernel δ lam 0) m)) := by
    intro n
    have hfin : ∑ j ∈ Finset.range n, h n j =
        p n * (tailProb (kernel δ lam n) m - tailProb (kernel δ lam 0) m) := by
      have htel := tailProb_kernel_telescope δ lam n m
      calc
        ∑ j ∈ Finset.range n, h n j
            = ∑ j ∈ Finset.range n, p n * w j := by
              apply Finset.sum_congr rfl
              intro j hj
              dsimp [h]
              rw [if_pos (Finset.mem_range.mp hj)]
        _ = p n * ∑ j ∈ Finset.range n, w j := (Finset.mul_sum _ _ _).symm
        _ = p n * (tailProb (kernel δ lam n) m - tailProb (kernel δ lam 0) m) := by
              congr 1; dsimp [w]; linarith
    rw [← hfin]
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    dsimp [h]
    rw [if_neg (by simpa [Finset.mem_range] using hj)]
  have hdiff_sum : Summable (fun n : ℕ =>
      p n * (tailProb (kernel δ lam n) m - tailProb (kernel δ lam 0) m)) := by
    refine Summable.of_nonneg_of_le
      (fun n => by
        have htel := tailProb_kernel_telescope δ lam n m
        have hnn : 0 ≤ ∑ j ∈ Finset.range n, w j := Finset.sum_nonneg (fun j _ => hw_nn j)
        have hdiff_nn : 0 ≤ tailProb (kernel δ lam n) m - tailProb (kernel δ lam 0) m := by
          dsimp [w] at hnn; linarith
        exact mul_nonneg (hp.1 n) hdiff_nn)
      (fun n => ?_) hp.2.summable
    have hle1 : tailProb (kernel δ lam n) m ≤ 1 :=
      tailProb_le_one ⟨kernel_nonneg hδ0 hδ1 hlam n, hasSum_kernel δ lam n⟩ m
    have hge0 : 0 ≤ tailProb (kernel δ lam 0) m :=
      tailProb_nonneg (kernel_nonneg hδ0 hδ1 hlam 0) m
    nlinarith [hp.1 n]
  have hsw := hasSum_swap_nonneg hh_nn hrow hdiff_sum.hasSum
  have hcol_eq : ∀ j : ℕ, ∑' n : ℕ, h n j = tailProb p j * w j := by
    intro j
    have hsh : HasSum (fun r : ℕ => p (r + j + 1) * w j) (tailProb p j * w j) := by
      have hs : Summable (fun r : ℕ => p (r + j + 1)) := by
        have ht := summable_shift hp.2.summable (j + 1)
        convert ht using 1
        ext r; ring_nf
      exact hs.hasSum.mul_right (w j)
    have h1 := hasSum_shift_indicator (j + 1) (fun n => p n * w j) (tailProb p j * w j) (by
      convert hsh using 1
      ext r; ring_nf)
    have hEq : (fun n : ℕ => h n j) = (fun n : ℕ => if j + 1 ≤ n then p n * w j else 0) := by
      ext n
      dsimp [h]
      by_cases hlt : j < n
      · rw [if_pos hlt, if_pos (Nat.succ_le_of_lt hlt)]
      · rw [if_neg hlt, if_neg (by omega)]
    rw [hEq, h1.tsum_eq]
  have htsum_diff :
      ∑' n : ℕ, p n * (tailProb (kernel δ lam n) m - tailProb (kernel δ lam 0) m) =
        (1 - δ) * ∑' j : ℕ, tailProb p (j + 1) * kernel δ lam (j + 1) m := by
    rw [← hsw.2.tsum_eq]
    have hEq : (fun j : ℕ => ∑' n : ℕ, h n j) = fun j => tailProb p j * w j := by
      ext j; exact hcol_eq j
    rw [hEq]
    have hsum_tw : Summable (fun j : ℕ => tailProb p j * w j) := by
      rw [← hEq]; exact hsw.2.summable
    rw [hsum_tw.tsum_eq_zero_add]
    simp only [w, ↓reduceIte, mul_zero, zero_add, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    rw [← tsum_mul_left]
    congr 1; ext j; ring
  have hsum_k0 : Summable (fun n : ℕ => p n * tailProb (kernel δ lam 0) m) :=
    hp.2.summable.mul_right _
  have hsum_add : (∑' n : ℕ, p n * tailProb (kernel δ lam n) m) =
      (∑' n : ℕ, p n * tailProb (kernel δ lam 0) m) +
        ∑' n : ℕ, p n * (tailProb (kernel δ lam n) m - tailProb (kernel δ lam 0) m) := by
    rw [← hsum_k0.tsum_add hdiff_sum]
    congr 1; ext n; ring
  rw [hsum_add, tsum_mul_right, hp.2.tsum_eq, one_mul, htsum_diff]

private lemma w1Dist_step_contraction {δ lam : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hlam : 0 ≤ lam)
    {p q : ℕ → ℝ} (hp : IsProbDist p) (hmp : HasFiniteMean p)
    (hq : IsProbDist q) (hmq : HasFiniteMean q) :
    w1Dist (step δ lam p) (step δ lam q) ≤ (1 - δ) * w1Dist p q := by
  have hW : Summable (fun j : ℕ => |tailProb p j - tailProb q j|) :=
    summable_abs_tailProb_sub hp hmp hq hmq
  have hW_shift : Summable (fun j : ℕ => |tailProb p (j + 1) - tailProb q (j + 1)|) :=
    (summable_nat_add_iff 1).mpr hW
  have hstep_p := step_isProbDist hδ0 hδ1 hlam hp
  have hstep_q := step_isProbDist hδ0 hδ1 hlam hq
  have hstep_mp := (step_expectation hδ0 hδ1 hlam hp hmp).1
  have hstep_mq := (step_expectation hδ0 hδ1 hlam hq hmq).1
  have hW_step := summable_abs_tailProb_sub hstep_p hstep_mp hstep_q hstep_mq
  have hsw := hasSum_swap_nonneg
    (f := fun j m => |tailProb p (j + 1) - tailProb q (j + 1)| * kernel δ lam (j + 1) m)
    (g := fun j => |tailProb p (j + 1) - tailProb q (j + 1)|)
    (S := ∑' j : ℕ, |tailProb p (j + 1) - tailProb q (j + 1)|)
    (fun j m => mul_nonneg (abs_nonneg _) (kernel_nonneg hδ0 hδ1 hlam (j + 1) m))
    (fun j => by simpa using (hasSum_kernel δ lam (j + 1)).mul_left _)
    hW_shift.hasSum
  have hpt : ∀ m : ℕ,
      |tailProb (step δ lam p) m - tailProb (step δ lam q) m| ≤
        (1 - δ) * ∑' j : ℕ, |tailProb p (j + 1) - tailProb q (j + 1)| * kernel δ lam (j + 1) m := by
    intro m
    rw [tailProb_step_formula hδ0 hδ1 hlam hp m, tailProb_step_formula hδ0 hδ1 hlam hq m]
    have hsub : (tailProb (kernel δ lam 0) m +
        (1 - δ) * ∑' j : ℕ, tailProb p (j + 1) * kernel δ lam (j + 1) m) -
      (tailProb (kernel δ lam 0) m +
        (1 - δ) * ∑' j : ℕ, tailProb q (j + 1) * kernel δ lam (j + 1) m) =
      (1 - δ) * ∑' j : ℕ, (tailProb p (j + 1) - tailProb q (j + 1)) * kernel δ lam (j + 1) m := by
      have hs1 : Summable (fun j : ℕ => tailProb p (j + 1) * kernel δ lam (j + 1) m) :=
        Summable.of_nonneg_of_le
          (fun j => mul_nonneg (tailProb_nonneg hp.1 _) (kernel_nonneg hδ0 hδ1 hlam _ _))
          (fun j => by
            have hk : kernel δ lam (j + 1) m ≤ 1 :=
              probDist_le_one ⟨kernel_nonneg hδ0 hδ1 hlam (j + 1), hasSum_kernel δ lam (j + 1)⟩ m
            nlinarith [tailProb_nonneg hp.1 (j + 1)])
          ((summable_nat_add_iff 1).mpr ((hasSum_tailProb_iff_hasFiniteMean hp).1.mpr hmp))
      have hs2 : Summable (fun j : ℕ => tailProb q (j + 1) * kernel δ lam (j + 1) m) :=
        Summable.of_nonneg_of_le
          (fun j => mul_nonneg (tailProb_nonneg hq.1 _) (kernel_nonneg hδ0 hδ1 hlam _ _))
          (fun j => by
            have hk : kernel δ lam (j + 1) m ≤ 1 :=
              probDist_le_one ⟨kernel_nonneg hδ0 hδ1 hlam (j + 1), hasSum_kernel δ lam (j + 1)⟩ m
            nlinarith [tailProb_nonneg hq.1 (j + 1)])
          ((summable_nat_add_iff 1).mpr ((hasSum_tailProb_iff_hasFiniteMean hq).1.mpr hmq))
      have hts : (∑' j : ℕ, tailProb p (j + 1) * kernel δ lam (j + 1) m) -
          (∑' j : ℕ, tailProb q (j + 1) * kernel δ lam (j + 1) m) =
          ∑' j : ℕ, (tailProb p (j + 1) - tailProb q (j + 1)) * kernel δ lam (j + 1) m := by
        rw [← hs1.tsum_sub hs2]
        congr 1; ext j; ring
      calc
        (tailProb (kernel δ lam 0) m +
            (1 - δ) * ∑' j : ℕ, tailProb p (j + 1) * kernel δ lam (j + 1) m) -
          (tailProb (kernel δ lam 0) m +
            (1 - δ) * ∑' j : ℕ, tailProb q (j + 1) * kernel δ lam (j + 1) m)
            = (1 - δ) * ((∑' j : ℕ, tailProb p (j + 1) * kernel δ lam (j + 1) m) -
                ∑' j : ℕ, tailProb q (j + 1) * kernel δ lam (j + 1) m) := by ring
        _ = (1 - δ) * ∑' j : ℕ,
              (tailProb p (j + 1) - tailProb q (j + 1)) * kernel δ lam (j + 1) m := by
            rw [hts]
    rw [hsub, abs_mul, abs_of_nonneg (sub_nonneg.mpr hδ1)]
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hδ1)
    have hnorm : Summable (fun j : ℕ =>
        ‖(tailProb p (j + 1) - tailProb q (j + 1)) * kernel δ lam (j + 1) m‖) := by
      have hEq : (fun j : ℕ =>
          ‖(tailProb p (j + 1) - tailProb q (j + 1)) * kernel δ lam (j + 1) m‖) =
        (fun j : ℕ => |tailProb p (j + 1) - tailProb q (j + 1)| * kernel δ lam (j + 1) m) := by
        ext j
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kernel_nonneg hδ0 hδ1 hlam (j + 1) m)]
      rw [hEq]
      exact hsw.1 m
    have hle := norm_tsum_le_tsum_norm hnorm
    simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kernel_nonneg hδ0 hδ1 hlam _ _)] using hle
  have hsum_rhs : Summable (fun m : ℕ =>
      (1 - δ) * ∑' j : ℕ, |tailProb p (j + 1) - tailProb q (j + 1)| * kernel δ lam (j + 1) m) :=
    hsw.2.summable.mul_left (1 - δ)
  have hmain : w1Dist (step δ lam p) (step δ lam q) ≤
      (1 - δ) * ∑' j : ℕ, |tailProb p (j + 1) - tailProb q (j + 1)| := by
    unfold w1Dist
    calc
      ∑' m : ℕ, |tailProb (step δ lam p) m - tailProb (step δ lam q) m|
          ≤ ∑' m : ℕ, (1 - δ) *
              ∑' j : ℕ, |tailProb p (j + 1) - tailProb q (j + 1)| * kernel δ lam (j + 1) m :=
            hW_step.tsum_le_tsum hpt hsum_rhs
      _ = (1 - δ) * ∑' m : ℕ,
              ∑' j : ℕ, |tailProb p (j + 1) - tailProb q (j + 1)| * kernel δ lam (j + 1) m :=
            tsum_mul_left
      _ = (1 - δ) * ∑' j : ℕ, |tailProb p (j + 1) - tailProb q (j + 1)| := by
            rw [hsw.2.tsum_eq]
  have hshift_le : ∑' j : ℕ, |tailProb p (j + 1) - tailProb q (j + 1)| ≤ w1Dist p q := by
    unfold w1Dist
    rw [hW.tsum_eq_zero_add]
    linarith [abs_nonneg (tailProb p 0 - tailProb q 0)]
  exact hmain.trans (mul_le_mul_of_nonneg_left hshift_le (sub_nonneg.mpr hδ1))

/-! ### Finite-time bounds, existence, and uniqueness of the stationary distribution -/

private lemma iterate_dirac0_bounds {δ lam : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hlam : 0 ≤ lam)
    (t : ℕ) :
    IsProbDist ((step δ lam)^[t] dirac0) ∧
    HasFiniteMean ((step δ lam)^[t] dirac0) ∧
    expectation ((step δ lam)^[t] dirac0) ≤ (lam / δ) * (1 - (1 - δ) ^ t) := by
  induction t with
  | zero =>
    refine ⟨dirac0_isProbDist, dirac0_hasFiniteMean, ?_⟩
    rw [Function.iterate_zero_apply, dirac0_expectation]
    simp
  | succ t ih =>
    rcases ih with ⟨hp, hm, hE⟩
    rw [Function.iterate_succ_apply']
    have hp' := step_isProbDist hδ0.le hδ1 hlam hp
    have hexp := step_expectation hδ0.le hδ1 hlam hp hm
    refine ⟨hp', hexp.1, ?_⟩
    rw [hexp.2]
    have h1p0 : 0 ≤ 1 - ((step δ lam)^[t] dirac0) 0 := by
      linarith [probDist_le_one hp 0]
    have h1δ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
    have hstep1 : (1 - δ) * (expectation ((step δ lam)^[t] dirac0) -
        (1 - ((step δ lam)^[t] dirac0) 0)) + lam ≤
        (1 - δ) * ((lam / δ) * (1 - (1 - δ) ^ t)) + lam := by
      nlinarith
    have hEq : (1 - δ) * ((lam / δ) * (1 - (1 - δ) ^ t)) + lam =
        (lam / δ) * (1 - (1 - δ) ^ (t + 1)) := by
      have hδ_ne : δ ≠ 0 := hδ0.ne'
      rw [pow_succ']
      field_simp [hδ_ne]
      ring
    linarith

private lemma stationary_unique {δ lam : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hlam : 0 < lam)
    {π₁ π₂ : ℕ → ℝ} (h1 : IsProbDist π₁) (hs1 : step δ lam π₁ = π₁)
    (h2 : IsProbDist π₂) (hs2 : step δ lam π₂ = π₂) : π₁ = π₂ := by
  let d : ℕ → ℝ := fun n => π₁ n - π₂ n
  have hd_sum : HasSum d 0 := by
    have h := h1.2.sub h2.2
    simpa [d] using h
  have hd_abs_sum : Summable (fun n : ℕ => |d n|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
      (fun n => by
        dsimp [d]
        rw [abs_le]
        constructor <;> linarith [h1.1 n, h2.1 n])
      (h1.2.summable.add h2.2.summable)
  have hd_step : ∀ k : ℕ, d k = ∑' n : ℕ, d n * kernel δ lam n k := by
    intro k
    have h1k : π₁ k = ∑' n : ℕ, π₁ n * kernel δ lam n k :=
      (congrFun hs1 k).symm
    have h2k : π₂ k = ∑' n : ℕ, π₂ n * kernel δ lam n k :=
      (congrFun hs2 k).symm
    have hsum1 : Summable (fun n : ℕ => π₁ n * kernel δ lam n k) :=
      Summable.of_nonneg_of_le
        (fun n => mul_nonneg (h1.1 n) (kernel_nonneg hδ0.le hδ1 hlam.le n k))
        (fun n => by
          have hk := probDist_le_one ⟨kernel_nonneg hδ0.le hδ1 hlam.le n, hasSum_kernel δ lam n⟩ k
          nlinarith [h1.1 n])
        h1.2.summable
    have hsum2 : Summable (fun n : ℕ => π₂ n * kernel δ lam n k) :=
      Summable.of_nonneg_of_le
        (fun n => mul_nonneg (h2.1 n) (kernel_nonneg hδ0.le hδ1 hlam.le n k))
        (fun n => by
          have hk := probDist_le_one ⟨kernel_nonneg hδ0.le hδ1 hlam.le n, hasSum_kernel δ lam n⟩ k
          nlinarith [h2.1 n])
        h2.2.summable
    dsimp [d]
    rw [h1k, h2k, ← hsum1.tsum_sub hsum2]
    congr 1; ext n; ring
  have hsw := hasSum_swap_nonneg
    (f := fun n k => |d n| * kernel δ lam n k)
    (g := fun n => |d n|)
    (S := ∑' n : ℕ, |d n|)
    (fun n k => mul_nonneg (abs_nonneg _) (kernel_nonneg hδ0.le hδ1 hlam.le n k))
    (fun n => by simpa using (hasSum_kernel δ lam n).mul_left |d n|)
    hd_abs_sum.hasSum
  have hle_k : ∀ k : ℕ, |d k| ≤ ∑' n : ℕ, |d n| * kernel δ lam n k := by
    intro k
    rw [hd_step k]
    have hnorm : Summable (fun n : ℕ => ‖d n * kernel δ lam n k‖) := by
      have hEq : (fun n : ℕ => ‖d n * kernel δ lam n k‖) =
          (fun n : ℕ => |d n| * kernel δ lam n k) := by
        ext n
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kernel_nonneg hδ0.le hδ1 hlam.le n k)]
      rw [hEq]
      exact hsw.1 k
    have hle := norm_tsum_le_tsum_norm hnorm
    simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kernel_nonneg hδ0.le hδ1 hlam.le _ k)] using hle
  have hgap_sum : HasSum (fun k : ℕ => (∑' n : ℕ, |d n| * kernel δ lam n k) - |d k|) 0 := by
    have h := hsw.2.sub hd_abs_sum.hasSum
    simpa using h
  have hgap0 : (∑' n : ℕ, |d n| * kernel δ lam n 0) - |d 0| = 0 := by
    have hle0 : (∑' n : ℕ, |d n| * kernel δ lam n 0) - |d 0| ≤ 0 :=
      le_hasSum hgap_sum 0 (fun k _ => sub_nonneg.mpr (hle_k k))
    linarith [hle_k 0]
  have heq0 : |∑' n : ℕ, d n * kernel δ lam n 0| = ∑' n : ℕ, |d n| * kernel δ lam n 0 := by
    rw [← hd_step 0]
    linarith
  let dp : ℕ → ℝ := fun n => max (d n) 0
  let dm : ℕ → ℝ := fun n => max (-d n) 0
  have hdp_sum : Summable (fun n : ℕ => dp n * kernel δ lam n 0) :=
    Summable.of_nonneg_of_le
      (fun n => mul_nonneg (le_max_right _ _) (kernel_nonneg hδ0.le hδ1 hlam.le n 0))
      (fun n => mul_le_mul_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _))
        (kernel_nonneg hδ0.le hδ1 hlam.le n 0))
      (hsw.1 0)
  have hdm_sum : Summable (fun n : ℕ => dm n * kernel δ lam n 0) :=
    Summable.of_nonneg_of_le
      (fun n => mul_nonneg (le_max_right _ _) (kernel_nonneg hδ0.le hδ1 hlam.le n 0))
      (fun n => mul_le_mul_of_nonneg_right (max_le (neg_le_abs _) (abs_nonneg _))
        (kernel_nonneg hδ0.le hδ1 hlam.le n 0))
      (hsw.1 0)
  set A : ℝ := ∑' n : ℕ, dp n * kernel δ lam n 0
  set B : ℝ := ∑' n : ℕ, dm n * kernel δ lam n 0
  have hA_nn : 0 ≤ A :=
    tsum_nonneg (fun n => mul_nonneg (le_max_right _ _) (kernel_nonneg hδ0.le hδ1 hlam.le n 0))
  have hB_nn : 0 ≤ B :=
    tsum_nonneg (fun n => mul_nonneg (le_max_right _ _) (kernel_nonneg hδ0.le hδ1 hlam.le n 0))
  have hsubAB : ∑' n : ℕ, d n * kernel δ lam n 0 = A - B := by
    rw [← hdp_sum.tsum_sub hdm_sum]
    congr 1; ext n
    dsimp [dp, dm]
    rcases le_total (d n) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have haddAB : ∑' n : ℕ, |d n| * kernel δ lam n 0 = A + B := by
    rw [← hdp_sum.tsum_add hdm_sum]
    congr 1; ext n
    dsimp [dp, dm]
    rcases le_total (d n) 0 with h | h
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
  rw [hsubAB, haddAB] at heq0
  have hAB0 : A = 0 ∨ B = 0 := by
    rcases le_total A B with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at heq0
      left; linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at heq0
      right; linarith
  have hd_zero : ∀ n : ℕ, d n = 0 := by
    rcases hAB0 with hA0 | hB0
    · have hdp0 : ∀ n : ℕ, dp n = 0 := by
        intro n
        have hle : dp n * kernel δ lam n 0 ≤ 0 := by
          have := le_hasSum hdp_sum.hasSum n
            (fun i _ => mul_nonneg (le_max_right _ _) (kernel_nonneg hδ0.le hδ1 hlam.le i 0))
          simpa [A, hA0] using this
        have hge : 0 ≤ dp n * kernel δ lam n 0 :=
          mul_nonneg (le_max_right _ _) (kernel_nonneg hδ0.le hδ1 hlam.le n 0)
        have hmul0 : dp n * kernel δ lam n 0 = 0 := le_antisymm hle hge
        exact (mul_eq_zero.mp hmul0).resolve_right (kernel_pos_zero hδ0 hlam n).ne'
      have hd_le0 : ∀ n : ℕ, d n ≤ 0 := fun n => by
        have := le_max_left (d n) 0
        dsimp [dp] at hdp0
        linarith [hdp0 n]
      have hneg : HasSum (fun n : ℕ => -d n) 0 := by simpa using hd_sum.neg
      intro n
      have hle : -d n ≤ 0 := le_hasSum hneg n (fun i _ => neg_nonneg.mpr (hd_le0 i))
      linarith [hd_le0 n]
    · have hdm0 : ∀ n : ℕ, dm n = 0 := by
        intro n
        have hle : dm n * kernel δ lam n 0 ≤ 0 := by
          have := le_hasSum hdm_sum.hasSum n
            (fun i _ => mul_nonneg (le_max_right _ _) (kernel_nonneg hδ0.le hδ1 hlam.le i 0))
          simpa [B, hB0] using this
        have hge : 0 ≤ dm n * kernel δ lam n 0 :=
          mul_nonneg (le_max_right _ _) (kernel_nonneg hδ0.le hδ1 hlam.le n 0)
        have hmul0 : dm n * kernel δ lam n 0 = 0 := le_antisymm hle hge
        exact (mul_eq_zero.mp hmul0).resolve_right (kernel_pos_zero hδ0 hlam n).ne'
      have hd_ge0 : ∀ n : ℕ, 0 ≤ d n := fun n => by
        have := le_max_left (-d n) 0
        dsimp [dm] at hdm0
        linarith [hdm0 n]
      intro n
      have hle : d n ≤ 0 := le_hasSum hd_sum n (fun i _ => hd_ge0 i)
      linarith [hd_ge0 n]
  ext n
  have := hd_zero n
  dsimp [d] at this
  linarith

private lemma stationary_exists_and_converges {δ lam : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hlam : 0 < lam) :
    ∃ π : ℕ → ℝ,
      IsProbDist π ∧
      step δ lam π = π ∧
      HasFiniteMean π ∧
      (∀ t : ℕ, w1Dist ((step δ lam)^[t] dirac0) π ≤ (lam / δ) * (1 - δ) ^ t) := by
  let p : ℕ → ℕ → ℝ := fun t => (step δ lam)^[t] dirac0
  have hp_prob : ∀ t, IsProbDist (p t) :=
    fun t => (iterate_dirac0_bounds hδ0 hδ1 hlam.le t).1
  have hp_mean : ∀ t, HasFiniteMean (p t) :=
    fun t => (iterate_dirac0_bounds hδ0 hδ1 hlam.le t).2.1
  have hw1_step0 : w1Dist (p 1) (p 0) = lam := by
    have hp1 : p 1 = step δ lam dirac0 := rfl
    have hE1 : expectation (p 1) = lam := by
      have h := (step_expectation hδ0.le hδ1 hlam.le dirac0_isProbDist dirac0_hasFiniteMean).2
      rw [dirac0_expectation] at h
      simpa [hp1, dirac0] using h
    have hT1 := (hasSum_tailProb_iff_hasFiniteMean (hp_prob 1)).2 (hp_mean 1)
    rw [hE1] at hT1
    unfold w1Dist
    have hEq : (fun m : ℕ => |tailProb (p 1) m - tailProb (p 0) m|) = tailProb (p 1) := by
      ext m
      have h0 : tailProb (p 0) m = 0 := dirac0_tailProb m
      rw [h0, sub_zero, abs_of_nonneg (tailProb_nonneg (hp_prob 1).1 m)]
    rw [hEq, hT1.tsum_eq]
  have hw1_succ : ∀ t : ℕ, w1Dist (p (t + 1)) (p t) ≤ lam * (1 - δ) ^ t := by
    intro t
    induction t with
    | zero => simp [hw1_step0]
    | succ t ih =>
      have hc := w1Dist_step_contraction hδ0.le hδ1 hlam.le
        (hp_prob (t + 1)) (hp_mean (t + 1)) (hp_prob t) (hp_mean t)
      have hp1 : step δ lam (p (t + 1)) = p (t + 2) := (Function.iterate_succ_apply' _ _ _).symm
      have hp2 : step δ lam (p t) = p (t + 1) := (Function.iterate_succ_apply' _ _ _).symm
      rw [hp1, hp2] at hc
      have h1δ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
      calc
        w1Dist (p (t + 2)) (p (t + 1))
            ≤ (1 - δ) * w1Dist (p (t + 1)) (p t) := hc
        _ ≤ (1 - δ) * (lam * (1 - δ) ^ t) := mul_le_mul_of_nonneg_left ih h1δ
        _ = lam * (1 - δ) ^ (t + 1) := by rw [pow_succ']; ring
  have hw1_diff : ∀ t s : ℕ, t ≤ s → w1Dist (p t) (p s) ≤ (lam / δ) * (1 - δ) ^ t := by
    intro t s hts
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hts
    have htri : ∀ d : ℕ, w1Dist (p t) (p (t + d)) ≤
        ∑ k ∈ Finset.range d, lam * (1 - δ) ^ (t + k) := by
      intro d
      induction d with
      | zero =>
        simp only [add_zero, Finset.range_zero, Finset.sum_empty]
        unfold w1Dist
        simp
      | succ d ih =>
        rw [Finset.sum_range_succ, ← add_assoc]
        have htr := w1Dist_triangle (hp_prob t) (hp_mean t)
          (hp_prob (t + d)) (hp_mean (t + d))
          (hp_prob (t + d + 1)) (hp_mean (t + d + 1))
        have hsym : w1Dist (p (t + d)) (p (t + d + 1)) = w1Dist (p (t + d + 1)) (p (t + d)) :=
          w1Dist_comm _ _
        have hstep := hw1_succ (t + d)
        linarith
    calc
      w1Dist (p t) (p (t + d))
          ≤ ∑ k ∈ Finset.range d, lam * (1 - δ) ^ (t + k) := htri d
      _ = lam * (1 - δ) ^ t * ∑ k ∈ Finset.range d, (1 - δ) ^ k := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          rw [pow_add]; ring
      _ ≤ lam * (1 - δ) ^ t * (1 / δ) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hlam.le (pow_nonneg (sub_nonneg.mpr hδ1) t))
          have hgeom : (∑ k ∈ Finset.range d, (1 - δ) ^ k) * δ = 1 - (1 - δ) ^ d := by
            have h := geom_sum_mul (1 - δ) d
            have h1 : (1 - δ) - 1 = -δ := by ring
            rw [h1] at h
            linarith
          have hpow : 0 ≤ (1 - δ) ^ d := pow_nonneg (sub_nonneg.mpr hδ1) d
          have hle : (∑ k ∈ Finset.range d, (1 - δ) ^ k) * δ ≤ 1 := by linarith
          exact (le_div_iff₀ hδ0).mpr hle
      _ = (lam / δ) * (1 - δ) ^ t := by ring
  have hcauchy : ∀ m : ℕ, ∃ L : ℝ, Tendsto (fun t : ℕ => tailProb (p t) m) atTop (nhds L) := by
    intro m
    have hc : CauchySeq (fun t : ℕ => tailProb (p t) m) := by
      refine cauchySeq_of_le_geometric (1 - δ) lam (by linarith) (fun t => ?_)
      rw [Real.dist_eq, abs_sub_comm]
      have hterm : |tailProb (p (t + 1)) m - tailProb (p t) m| ≤ w1Dist (p (t + 1)) (p t) :=
        le_hasSum (summable_abs_tailProb_sub (hp_prob (t + 1)) (hp_mean (t + 1))
          (hp_prob t) (hp_mean t)).hasSum m (fun _ _ => abs_nonneg _)
      exact hterm.trans (hw1_succ t)
    exact cauchySeq_tendsto_of_complete hc
  choose T_inf hT using hcauchy
  have hT_nn : ∀ m : ℕ, 0 ≤ T_inf m := fun m =>
    ge_of_tendsto (hT m) (Eventually.of_forall (fun t => tailProb_nonneg (hp_prob t).1 m))
  have hT_le1 : ∀ m : ℕ, T_inf m ≤ 1 := fun m =>
    le_of_tendsto (hT m) (Eventually.of_forall (fun t => tailProb_le_one (hp_prob t) m))
  have hT_anti : ∀ m : ℕ, T_inf (m + 1) ≤ T_inf m := fun m =>
    le_of_tendsto_of_tendsto (hT (m + 1)) (hT m)
      (Eventually.of_forall (fun t => tailProb_antitone (hp_prob t) m))
  have hT_fin_bound : ∀ t N : ℕ,
      ∑ m ∈ Finset.range N, |tailProb (p t) m - T_inf m| ≤ (lam / δ) * (1 - δ) ^ t := by
    intro t N
    have htend : Tendsto
        (fun s : ℕ => ∑ m ∈ Finset.range N, |tailProb (p t) m - tailProb (p s) m|)
        atTop (nhds (∑ m ∈ Finset.range N, |tailProb (p t) m - T_inf m|)) := by
      refine tendsto_finsetSum _ (fun m _ => ?_)
      exact (tendsto_const_nhds.sub (hT m)).abs
    refine le_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop t] with s hs
    have hsum_le : ∑ m ∈ Finset.range N, |tailProb (p t) m - tailProb (p s) m| ≤
        w1Dist (p t) (p s) :=
      (summable_abs_tailProb_sub (hp_prob t) (hp_mean t) (hp_prob s) (hp_mean s)).sum_le_tsum
        (Finset.range N) (fun _ _ => abs_nonneg _)
    exact hsum_le.trans (hw1_diff t s hs)
  have hT_err_sum : ∀ t : ℕ, Summable (fun m : ℕ => |tailProb (p t) m - T_inf m|) :=
    fun t => summable_of_sum_range_le (fun _ => abs_nonneg _) (hT_fin_bound t)
  have hT_err_le : ∀ t : ℕ, ∑' m : ℕ, |tailProb (p t) m - T_inf m| ≤ (lam / δ) * (1 - δ) ^ t :=
    fun t => Real.tsum_le_of_sum_range_le (fun _ => abs_nonneg _) (hT_fin_bound t)
  have hT_summable : Summable T_inf := by
    have h0 := hT_err_sum 0
    convert h0 using 1
    ext m
    have hd : tailProb (p 0) m = 0 := dirac0_tailProb m
    rw [hd, zero_sub, abs_neg, abs_of_nonneg (hT_nn m)]
  have hT_tend0 : Tendsto T_inf atTop (nhds 0) := hT_summable.tendsto_atTop_zero
  let π : ℕ → ℝ := fun n =>
    match n with
    | 0 => 1 - T_inf 0
    | m + 1 => T_inf m - T_inf (m + 1)
  have hπ_nn : ∀ n : ℕ, 0 ≤ π n := by
    intro n
    cases n with
    | zero => exact sub_nonneg.mpr (hT_le1 0)
    | succ m => exact sub_nonneg.mpr (hT_anti m)
  have hπ_partial : ∀ N : ℕ, ∑ k ∈ Finset.range (N + 1), π k = 1 - T_inf N := by
    intro N
    induction N with
    | zero => simp [π]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      simp [π]
  have hπ_prob : IsProbDist π := by
    refine ⟨hπ_nn, (hasSum_iff_tendsto_nat_of_nonneg hπ_nn 1).mpr ?_⟩
    rw [← tendsto_add_atTop_iff_nat 1]
    have h1 : Tendsto (fun N : ℕ => 1 - T_inf N) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hT_tend0
    simpa [hπ_partial] using h1
  have hπ_tail : ∀ m : ℕ, tailProb π m = T_inf m := by
    intro m
    have hpart : ∀ N : ℕ, ∑ r ∈ Finset.range N, π (r + m + 1) = T_inf m - T_inf (N + m) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        have hEq : N + 1 + m = N + m + 1 := by omega
        rw [hEq]
        simp [π]
    have hhas : HasSum (fun r : ℕ => π (r + m + 1)) (T_inf m) := by
      refine (hasSum_iff_tendsto_nat_of_nonneg (f := fun r : ℕ => π (r + m + 1))
        (fun r => hπ_nn (r + m + 1)) (T_inf m)).mpr ?_
      have h1 : Tendsto (fun N : ℕ => T_inf m - T_inf (N + m)) atTop (nhds (T_inf m - 0)) :=
        tendsto_const_nhds.sub (hT_tend0.comp (tendsto_add_atTop_nat m))
      simpa [hpart] using h1
    exact hhas.tsum_eq
  have hπ_mean : HasFiniteMean π := by
    rw [← (hasSum_tailProb_iff_hasFiniteMean hπ_prob).1]
    have hEq : tailProb π = T_inf := funext hπ_tail
    rw [hEq]
    exact hT_summable
  have hπ_w1 : ∀ t : ℕ, w1Dist (p t) π ≤ (lam / δ) * (1 - δ) ^ t := by
    intro t
    unfold w1Dist
    have hEq : (fun m : ℕ => |tailProb (p t) m - tailProb π m|) =
        (fun m : ℕ => |tailProb (p t) m - T_inf m|) := by
      ext m; rw [hπ_tail m]
    rw [hEq]
    exact hT_err_le t
  have hπ_step : step δ lam π = π := by
    have hstep_prob := step_isProbDist hδ0.le hδ1 hlam.le hπ_prob
    have hstep_mean := (step_expectation hδ0.le hδ1 hlam.le hπ_prob hπ_mean).1
    have hbound : ∀ t : ℕ, w1Dist (step δ lam π) π ≤ 2 * (lam / δ) * (1 - δ) ^ (t + 1) := by
      intro t
      have htr := w1Dist_triangle hstep_prob hstep_mean
        (hp_prob (t + 1)) (hp_mean (t + 1)) hπ_prob hπ_mean
      have hc := w1Dist_step_contraction hδ0.le hδ1 hlam.le hπ_prob hπ_mean (hp_prob t) (hp_mean t)
      have hp_succ : step δ lam (p t) = p (t + 1) := (Function.iterate_succ_apply' _ _ _).symm
      rw [hp_succ] at hc
      have hcomm : w1Dist π (p t) = w1Dist (p t) π := w1Dist_comm _ _
      have h1δ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
      have h1 : (1 - δ) * w1Dist π (p t) ≤ (lam / δ) * (1 - δ) ^ (t + 1) := by
        rw [hcomm, pow_succ']
        have := mul_le_mul_of_nonneg_left (hπ_w1 t) h1δ
        linarith
      linarith [hπ_w1 (t + 1)]
    have hpow_tend : Tendsto (fun t : ℕ => 2 * (lam / δ) * (1 - δ) ^ (t + 1)) atTop (nhds 0) := by
      have h := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hδ1) (by linarith)
      have h1 := (h.comp (tendsto_add_atTop_nat 1)).const_mul (2 * (lam / δ))
      simpa using h1
    have hw0 : w1Dist (step δ lam π) π = 0 :=
      le_antisymm (ge_of_tendsto hpow_tend (Eventually.of_forall hbound)) (w1Dist_nonneg _ _)
    have htail_eq : ∀ m : ℕ, tailProb (step δ lam π) m = tailProb π m := by
      intro m
      have hle : |tailProb (step δ lam π) m - tailProb π m| ≤ 0 := by
        have h := le_hasSum (summable_abs_tailProb_sub hstep_prob hstep_mean hπ_prob hπ_mean).hasSum
          m (fun _ _ => abs_nonneg _)
        rw [← hw0]
        exact h
      have habs0 : |tailProb (step δ lam π) m - tailProb π m| = 0 :=
        le_antisymm hle (abs_nonneg _)
      exact sub_eq_zero.mp (abs_eq_zero.mp habs0)
    ext k
    cases k with
    | zero =>
      have h1 := tailProb_zero hstep_prob
      have h2 := tailProb_zero hπ_prob
      linarith [htail_eq 0]
    | succ m =>
      rw [← tailProb_sub_succ hstep_prob.2.summable m, ← tailProb_sub_succ hπ_prob.2.summable m,
        htail_eq m, htail_eq (m + 1)]
  exact ⟨π, hπ_prob, hπ_step, hπ_mean, hπ_w1⟩

end Mo471974Proof

theorem OMA.solution : type_of% @OMA.S_mo_471974.main := by
  intro δ lam hδ0 hδ1 hlam
  open OMA.S_mo_471974 Mo471974Proof Filter Topology in
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact ⟨step_isProbDist hδ0.le hδ1 hlam.le hp,
      fun s hs0 hs1 => step_pgf hδ0 hδ1 hlam.le hs0 hs1 hp⟩
  · intro p hp hm
    exact step_expectation hδ0.le hδ1 hlam.le hp hm
  · intro p q hp hmp hq hmq
    exact w1Dist_step_contraction hδ0.le hδ1 hlam.le hp hmp hq hmq
  · intro t
    exact iterate_dirac0_bounds hδ0 hδ1 hlam.le t
  · rcases stationary_exists_and_converges hδ0 hδ1 hlam with ⟨π₀, hprob₀, hstep₀, _, _⟩
    exact ⟨π₀, ⟨hprob₀, hstep₀⟩, fun π' ⟨hprob', hstep'⟩ =>
      stationary_unique hδ0 hδ1 hlam hprob' hstep' hprob₀ hstep₀⟩
  · intro π hπ_prob hπ_step
    rcases stationary_exists_and_converges hδ0 hδ1 hlam with ⟨π₀, hprob₀, hstep₀, hmean₀, hw1₀⟩
    have hπ_eq : π = π₀ := stationary_unique hδ0 hδ1 hlam hπ_prob hπ_step hprob₀ hstep₀
    subst hπ_eq
    have hconv_bounds : ∀ t : ℕ,
        w1Dist ((step δ lam)^[t] dirac0) π ≤ (lam / δ) * (1 - δ) ^ t ∧
        ∑' k : ℕ, |((step δ lam)^[t] dirac0) k - π k| ≤ 2 * (lam / δ) * (1 - δ) ^ t ∧
        |expectation ((step δ lam)^[t] dirac0) - expectation π| ≤ (lam / δ) * (1 - δ) ^ t := by
      intro t
      have hbt := iterate_dirac0_bounds hδ0 hδ1 hlam.le t
      have hw := hw1₀ t
      have hl1 := l1_le_two_mul_w1Dist hbt.1 hbt.2.1 hprob₀ hmean₀
      have hE := abs_expectation_sub_le_w1Dist hbt.1 hbt.2.1 hprob₀ hmean₀
      exact ⟨hw, by linarith, hE.trans hw⟩
    have hpow_zero : Tendsto (fun t : ℕ => (lam / δ) * (1 - δ) ^ t) atTop (nhds 0) := by
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hδ1)
        (by linarith)).const_mul (lam / δ)
      simpa using h
    have hpt_tend : ∀ k : ℕ,
        Tendsto (fun t : ℕ => ((step δ lam)^[t] dirac0) k) atTop (nhds (π k)) := by
      intro k
      rw [Metric.tendsto_atTop]
      intro ε hε
      have h2zero : Tendsto (fun t : ℕ => 2 * (lam / δ) * (1 - δ) ^ t) atTop (nhds 0) := by
        have h := hpow_zero.const_mul 2
        simpa [mul_assoc] using h
      rcases (Metric.tendsto_atTop.mp h2zero) ε hε with ⟨N, hN⟩
      refine ⟨N, fun t ht => ?_⟩
      rw [Real.dist_eq]
      have hbt := iterate_dirac0_bounds hδ0 hδ1 hlam.le t
      have hl1_sum : Summable (fun j : ℕ => |((step δ lam)^[t] dirac0) j - π j|) :=
        Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
          (fun j => by
            rw [abs_le]
            constructor <;> linarith [hbt.1.1 j, hprob₀.1 j])
          (hbt.1.2.summable.add hprob₀.2.summable)
      have hterm : |((step δ lam)^[t] dirac0) k - π k| ≤
          ∑' j : ℕ, |((step δ lam)^[t] dirac0) j - π j| :=
        le_hasSum hl1_sum.hasSum k (fun _ _ => abs_nonneg _)
      have hbound := (hconv_bounds t).2.1
      have hlt := hN t ht
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
      linarith
    have hE_tend : Tendsto (fun t : ℕ => expectation ((step δ lam)^[t] dirac0))
        atTop (nhds (expectation π)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      rcases (Metric.tendsto_atTop.mp hpow_zero) ε hε with ⟨N, hN⟩
      refine ⟨N, fun t ht => ?_⟩
      rw [Real.dist_eq]
      have hbound := (hconv_bounds t).2.2
      have hlt := hN t ht
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
      linarith
    have hE_eq : expectation π = (lam - (1 - δ) * (1 - π 0)) / δ := by
      have h := (step_expectation hδ0.le hδ1 hlam.le hprob₀ hmean₀).2
      rw [hstep₀] at h
      have hδ_ne : δ ≠ 0 := hδ0.ne'
      field_simp [hδ_ne]
      linarith
    have hE_lo : (lam - (1 - δ)) / δ ≤ expectation π := by
      rw [hE_eq]
      apply div_le_div_of_nonneg_right _ hδ0.le
      have h0 : 0 ≤ π 0 := hprob₀.1 0
      have h1δ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
      nlinarith
    have hE_hi : expectation π ≤ lam / δ := by
      rw [hE_eq]
      apply div_le_div_of_nonneg_right _ hδ0.le
      have hle1 : π 0 ≤ 1 := probDist_le_one hprob₀ 0
      have h1δ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
      nlinarith
    refine ⟨hmean₀, hconv_bounds, hpt_tend, hE_tend, ?_, hE_eq, hE_lo, hE_hi⟩
    intro s hs0 hs1
    have h := step_pgf hδ0 hδ1 hlam.le hs0 hs1 hprob₀
    rwa [hstep₀] at h
