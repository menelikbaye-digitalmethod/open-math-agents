import OMAStatements.S_oeis_a227135
import Mathlib

open OMA.S_oeis_a227135

namespace OEISA227135Proof

open PowerSeries Classical

/-! ### Part 1: Formal power series building blocks (invPoch, qbin, and S(k, a) = 1) -/

private def inv1mX (j : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => if j ∣ n then 1 else 0

private lemma one_sub_X_pow_mul_inv1mX {j : ℕ} (hj : 1 ≤ j) :
    (1 - (X : PowerSeries ℤ) ^ j) * inv1mX j = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow_mul']
  simp only [inv1mX, PowerSeries.coeff_mk]
  by_cases hjn : j ≤ n
  · rw [if_pos hjn]
    have hdiv : (j ∣ n - j) ↔ (j ∣ n) := by
      constructor
      · rintro ⟨t, ht⟩
        refine ⟨t + 1, ?_⟩
        rw [mul_add, mul_one]; omega
      · rintro ⟨t, ht⟩
        cases t with
        | zero => simp at ht; omega
        | succ t =>
          refine ⟨t, ?_⟩
          rw [mul_add, mul_one] at ht; omega
    have hn0 : n ≠ 0 := by omega
    simp only [hdiv, hn0, ↓reduceIte]
    split_ifs <;> ring
  · rw [if_neg hjn]
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hnd : ¬ j ∣ n := by
        intro hd
        exact hjn (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd)
      simp [hn0, hnd]

private noncomputable def invPoch (m : ℕ) : PowerSeries ℤ :=
  ∏ j ∈ Finset.Icc 1 m, inv1mX j

private lemma invPoch_zero : invPoch 0 = 1 := by
  simp [invPoch]

private lemma invPoch_succ (m : ℕ) :
    invPoch (m + 1) = invPoch m * inv1mX (m + 1) := by
  rw [invPoch, invPoch, Finset.Icc_eq_cons_Ico (by omega : 1 ≤ m + 1)]
  have h : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [← Finset.Icc_eq_cons_Ico (by omega : 1 ≤ m + 1), h,
      Finset.prod_insert (by simp : m + 1 ∉ Finset.Icc 1 m), mul_comm]

private lemma one_sub_X_pow_mul_invPoch_succ (m : ℕ) :
    (1 - (X : PowerSeries ℤ) ^ (m + 1)) * invPoch (m + 1) = invPoch m := by
  rw [invPoch_succ, ← mul_assoc, mul_comm (1 - (X : PowerSeries ℤ) ^ (m + 1)),
      mul_assoc, one_sub_X_pow_mul_inv1mX (Nat.succ_pos m), mul_one]

private lemma prod_one_sub_mul_invPoch {a b : ℕ} (hab : a ≤ b) :
    (∏ j ∈ Finset.Icc (a + 1) b, (1 - (X : PowerSeries ℤ) ^ j)) * invPoch b = invPoch a := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    simp [invPoch]
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hab' : a ≤ b := by omega
      have hIcc : Finset.Icc (a + 1) (b + 1) = insert (b + 1) (Finset.Icc (a + 1) b) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp : b + 1 ∉ Finset.Icc (a + 1) b),
          mul_comm (1 - (X : PowerSeries ℤ) ^ (b + 1)), mul_assoc,
          one_sub_X_pow_mul_invPoch_succ b, ih hab']

private noncomputable def qbin : ℕ → ℕ → PowerSeries ℤ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => (X : PowerSeries ℤ) ^ (k + 1) * qbin n (k + 1) + qbin n k

private lemma qbin_eq_zero_of_lt {n k : ℕ} (h : n < k) : qbin n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [qbin, ih (by omega : n < k + 1), ih (by omega : n < k), mul_zero, add_zero]

private lemma S_eq_one (k : ℕ) : ∀ a : ℕ,
    ∑ s ∈ Finset.range (k + 1),
      (X : PowerSeries ℤ) ^ (s * (a + s)) * qbin k s *
        ∏ j ∈ Finset.Icc (a + s + 1) (a + k), (1 - (X : PowerSeries ℤ) ^ j) = 1 := by
  induction k with
  | zero =>
    intro a
    simp [qbin]
  | succ k ih =>
    intro a
    rw [Finset.sum_range_succ']
    have hsplit : ∀ s ∈ Finset.range (k + 1),
        ∏ j ∈ Finset.Icc (a + s + 1) (a + (k + 1)), (1 - (X : PowerSeries ℤ) ^ j) =
        (1 - (X : PowerSeries ℤ) ^ (a + s + 1)) *
          ∏ j ∈ Finset.Icc ((a + 1) + s + 1) ((a + 1) + k), (1 - (X : PowerSeries ℤ) ^ j) := by
      intro s hs
      have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hIcc : Finset.Icc (a + s + 1) (a + (k + 1)) =
          insert (a + s + 1) (Finset.Icc ((a + 1) + s + 1) ((a + 1) + k)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp)]
    have h0 :
        (X : PowerSeries ℤ) ^ (0 * (a + 0)) * qbin (k + 1) 0 *
          ∏ j ∈ Finset.Icc (a + 0 + 1) (a + (k + 1)), (1 - (X : PowerSeries ℤ) ^ j) =
        (X : PowerSeries ℤ) ^ (0 * ((a + 1) + 0)) * qbin k 0 *
          (1 - (X : PowerSeries ℤ) ^ (a + 0 + 1)) *
          ∏ j ∈ Finset.Icc ((a + 1) + 0 + 1) ((a + 1) + k), (1 - (X : PowerSeries ℤ) ^ j) := by
      rw [hsplit 0 (Finset.mem_range.mpr (Nat.succ_pos k))]
      simp [qbin]
    have hrest :
        ∑ t ∈ Finset.range (k + 1),
          (X : PowerSeries ℤ) ^ ((t + 1) * (a + (t + 1))) * qbin (k + 1) (t + 1) *
            ∏ j ∈ Finset.Icc (a + (t + 1) + 1) (a + (k + 1)), (1 - (X : PowerSeries ℤ) ^ j) =
        (∑ t ∈ Finset.range (k + 1),
          (X : PowerSeries ℤ) ^ ((t + 1) * ((a + 1) + (t + 1))) * qbin k (t + 1) *
            ∏ j ∈ Finset.Icc (a + (t + 1) + 1) (a + (k + 1)), (1 - (X : PowerSeries ℤ) ^ j)) +
        (∑ t ∈ Finset.range (k + 1),
          (X : PowerSeries ℤ) ^ ((t + 1) * (a + t + 1)) * qbin k t *
            ∏ j ∈ Finset.Icc ((a + 1) + t + 1) ((a + 1) + k), (1 - (X : PowerSeries ℤ) ^ j)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [qbin]
      have hIcc : Finset.Icc (a + (t + 1) + 1) (a + (k + 1)) =
          Finset.Icc ((a + 1) + t + 1) ((a + 1) + k) := by
        ext x; simp only [Finset.mem_Icc]; omega
      have hexp1 : (t + 1) * (a + (t + 1)) + (t + 1) = (t + 1) * ((a + 1) + (t + 1)) := by ring
      have hexp2 : (t + 1) * (a + (t + 1)) = (t + 1) * (a + t + 1) := by ring
      calc (X : PowerSeries ℤ) ^ ((t + 1) * (a + (t + 1))) *
              ((X : PowerSeries ℤ) ^ (t + 1) * qbin k (t + 1) + qbin k t) *
              ∏ j ∈ Finset.Icc (a + (t + 1) + 1) (a + (k + 1)), (1 - (X : PowerSeries ℤ) ^ j)
          = (X : PowerSeries ℤ) ^ ((t + 1) * (a + (t + 1)) + (t + 1)) * qbin k (t + 1) *
              ∏ j ∈ Finset.Icc (a + (t + 1) + 1) (a + (k + 1)), (1 - (X : PowerSeries ℤ) ^ j) +
            (X : PowerSeries ℤ) ^ ((t + 1) * (a + (t + 1))) * qbin k t *
              ∏ j ∈ Finset.Icc (a + (t + 1) + 1) (a + (k + 1)), (1 - (X : PowerSeries ℤ) ^ j) := by
              rw [pow_add]; ring
        _ = _ := by rw [hexp1, hexp2, hIcc]
    have hfirst_comb :
        (∑ t ∈ Finset.range (k + 1),
          (X : PowerSeries ℤ) ^ ((t + 1) * ((a + 1) + (t + 1))) * qbin k (t + 1) *
            ∏ j ∈ Finset.Icc (a + (t + 1) + 1) (a + (k + 1)), (1 - (X : PowerSeries ℤ) ^ j)) +
        (X : PowerSeries ℤ) ^ (0 * ((a + 1) + 0)) * qbin k 0 *
          (1 - (X : PowerSeries ℤ) ^ (a + 0 + 1)) *
          ∏ j ∈ Finset.Icc ((a + 1) + 0 + 1) ((a + 1) + k), (1 - (X : PowerSeries ℤ) ^ j) =
        ∑ s ∈ Finset.range (k + 1),
          (X : PowerSeries ℤ) ^ (s * ((a + 1) + s)) * qbin k s *
            (1 - (X : PowerSeries ℤ) ^ (a + s + 1)) *
            ∏ j ∈ Finset.Icc ((a + 1) + s + 1) ((a + 1) + k), (1 - (X : PowerSeries ℤ) ^ j) := by
      have htermk : (X : PowerSeries ℤ) ^ ((k + 1) * ((a + 1) + (k + 1))) * qbin k (k + 1) *
          ∏ j ∈ Finset.Icc (a + (k + 1) + 1) (a + (k + 1)), (1 - (X : PowerSeries ℤ) ^ j) = 0 := by
        rw [qbin_eq_zero_of_lt (Nat.lt_succ_self k)]; ring
      rw [Finset.sum_range_succ, htermk, add_zero]
      have hrewrite :
          ∑ t ∈ Finset.range k,
            (X : PowerSeries ℤ) ^ ((t + 1) * ((a + 1) + (t + 1))) * qbin k (t + 1) *
              ∏ j ∈ Finset.Icc (a + (t + 1) + 1) (a + (k + 1)), (1 - (X : PowerSeries ℤ) ^ j) =
          ∑ t ∈ Finset.range k,
            (X : PowerSeries ℤ) ^ ((t + 1) * ((a + 1) + (t + 1))) * qbin k (t + 1) *
              (1 - (X : PowerSeries ℤ) ^ (a + (t + 1) + 1)) *
              ∏ j ∈ Finset.Icc ((a + 1) + (t + 1) + 1) ((a + 1) + k),
                (1 - (X : PowerSeries ℤ) ^ j) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        have htk : t + 1 ∈ Finset.range (k + 1) :=
          Finset.mem_range.mpr (Nat.succ_lt_succ (Finset.mem_range.mp ht))
        rw [hsplit (t + 1) htk]; ring
      rw [hrewrite, ← Finset.sum_range_succ' (fun s =>
        (X : PowerSeries ℤ) ^ (s * ((a + 1) + s)) * qbin k s *
          (1 - (X : PowerSeries ℤ) ^ (a + s + 1)) *
          ∏ j ∈ Finset.Icc ((a + 1) + s + 1) ((a + 1) + k), (1 - (X : PowerSeries ℤ) ^ j))]
    rw [h0, hrest, add_right_comm, hfirst_comb, ← Finset.sum_add_distrib]
    have hfinal :
        ∑ s ∈ Finset.range (k + 1),
          ((X : PowerSeries ℤ) ^ (s * ((a + 1) + s)) * qbin k s *
              (1 - (X : PowerSeries ℤ) ^ (a + s + 1)) *
              ∏ j ∈ Finset.Icc ((a + 1) + s + 1) ((a + 1) + k), (1 - (X : PowerSeries ℤ) ^ j) +
           (X : PowerSeries ℤ) ^ ((s + 1) * (a + s + 1)) * qbin k s *
              ∏ j ∈ Finset.Icc ((a + 1) + s + 1) ((a + 1) + k), (1 - (X : PowerSeries ℤ) ^ j)) =
        ∑ s ∈ Finset.range (k + 1),
          (X : PowerSeries ℤ) ^ (s * ((a + 1) + s)) * qbin k s *
            ∏ j ∈ Finset.Icc ((a + 1) + s + 1) ((a + 1) + k), (1 - (X : PowerSeries ℤ) ^ j) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      have hexp : s * ((a + 1) + s) + (a + s + 1) = (s + 1) * (a + s + 1) := by ring
      rw [← hexp, pow_add]
      ring
    rw [hfinal]
    exact ih (a + 1)

private lemma sum_qbin_invPoch (k a : ℕ) :
    ∑ s ∈ Finset.range (k + 1),
      (X : PowerSeries ℤ) ^ (s * (a + s)) * qbin k s * invPoch (a + s) =
    invPoch (a + k) := by
  have h := congrArg (· * invPoch (a + k)) (S_eq_one k a)
  rw [one_mul, Finset.sum_mul] at h
  rw [← h]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  rw [mul_assoc ((X : PowerSeries ℤ) ^ (s * (a + s)) * qbin k s),
      prod_one_sub_mul_invPoch (by omega : a + s ≤ a + k)]

/-! ### Part 2: Combinatorial interpretation of coeff n (invPoch m) as WeakInc m n -/

private def WeightedVec (m n : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m => Finset.range (n + 1)).filter
    fun c => ∑ i : Fin m, (i.val + 1) * c i = n

private def WeakInc (m n : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m => Finset.range (n + 1)).filter
    fun w => Monotone w ∧ ∑ i : Fin m, w i = n

private lemma mem_WeightedVec {m n : ℕ} {c : Fin m → ℕ} :
    c ∈ WeightedVec m n ↔ ∑ i : Fin m, (i.val + 1) * c i = n := by
  simp only [WeightedVec, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hsum i
  have hle : (i.val + 1) * c i ≤ ∑ j : Fin m, (j.val + 1) * c j :=
    Finset.single_le_sum (f := fun j : Fin m => (j.val + 1) * c j)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  have h1 : c i ≤ (i.val + 1) * c i := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  omega

private lemma mem_WeakInc {m n : ℕ} {w : Fin m → ℕ} :
    w ∈ WeakInc m n ↔ Monotone w ∧ ∑ i : Fin m, w i = n := by
  simp only [WeakInc, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  rintro ⟨_, hsum⟩ i
  have hle : w i ≤ ∑ j : Fin m, w j :=
    Finset.single_le_sum (f := w) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

private lemma coeff_invPoch_eq_card_WeightedVec (m : ℕ) : ∀ n : ℕ,
    PowerSeries.coeff n (invPoch m) = ((WeightedVec m n).card : ℤ) := by
  induction m with
  | zero =>
    intro n
    rw [invPoch_zero, PowerSeries.coeff_one]
    by_cases hn : n = 0
    · subst hn
      have hcard : (WeightedVec 0 0).card = 1 := by
        have h : WeightedVec 0 0 = {Fin.elim0} := by
          ext c
          simp only [mem_WeightedVec, Finset.mem_singleton, Finset.univ_eq_empty,
            Finset.sum_empty, true_iff]
          funext i; exact i.elim0
        rw [h, Finset.card_singleton]
      simp [hcard]
    · have hcard : (WeightedVec 0 n).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro c hc
        rw [mem_WeightedVec] at hc
        simp only [Finset.univ_eq_empty, Finset.sum_empty] at hc
        exact hn hc.symm
      simp [hn, hcard]
  | succ m ih =>
    intro n
    rw [invPoch_succ, PowerSeries.coeff_mul]
    have hsum_anti :
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          PowerSeries.coeff p.1 (invPoch m) * PowerSeries.coeff p.2 (inv1mX (m + 1)) =
        ∑ t ∈ Finset.range (n / (m + 1) + 1),
          ((WeightedVec m (n - (m + 1) * t)).card : ℤ) := by
      have hfilter :
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
            PowerSeries.coeff p.1 (invPoch m) * PowerSeries.coeff p.2 (inv1mX (m + 1)) =
          ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal n).filter (fun p => (m + 1) ∣ p.2),
            PowerSeries.coeff p.1 (invPoch m) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [inv1mX, PowerSeries.coeff_mk]
        split_ifs <;> ring
      rw [hfilter]
      refine Finset.sum_bij (fun p _ => p.2 / (m + 1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
        rw [Finset.mem_range]
        have hle : p.2 ≤ n := by omega
        have hdiv := Nat.div_le_div_right (c := m + 1) hle
        omega
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp₁ hp₂
        have h2 : p₁.2 = p₂.2 := by
          rw [← Nat.mul_div_cancel' hp₁.2, ← Nat.mul_div_cancel' hp₂.2, heq]
        have h1 : p₁.1 = p₂.1 := by omega
        exact Prod.ext h1 h2
      · intro t ht
        rw [Finset.mem_range] at ht
        have hmul : (m + 1) * t ≤ n := by
          have : t ≤ n / (m + 1) := by omega
          calc (m + 1) * t ≤ (m + 1) * (n / (m + 1)) := Nat.mul_le_mul_left _ this
            _ ≤ n := Nat.mul_div_le n (m + 1)
        refine ⟨(n - (m + 1) * t, (m + 1) * t), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
          exact ⟨by omega, dvd_mul_right (m + 1) t⟩
        · exact Nat.mul_div_cancel_left t (Nat.succ_pos m)
      · intro p hp
        simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
        have h1 : p.1 = n - (m + 1) * (p.2 / (m + 1)) := by
          rw [Nat.mul_div_cancel' hp.2]; omega
        rw [h1, ih]
    rw [hsum_anti]
    have hcard_eq : (WeightedVec (m + 1) n).card =
        ∑ t ∈ Finset.range (n / (m + 1) + 1), (WeightedVec m (n - (m + 1) * t)).card := by
      have hbi : (WeightedVec (m + 1) n).card =
          ((Finset.range (n / (m + 1) + 1)).sigma
            (fun t => WeightedVec m (n - (m + 1) * t))).card := by
        refine Finset.card_bij
          (fun c _ => ⟨c (Fin.last m), fun i => c i.castSucc⟩) ?_ ?_ ?_
        · intro c hc
          rw [mem_WeightedVec, Fin.sum_univ_castSucc] at hc
          simp only [Fin.val_castSucc, Fin.val_last] at hc
          rw [Finset.mem_sigma, Finset.mem_range, mem_WeightedVec]
          dsimp only
          have hmul : (m + 1) * c (Fin.last m) ≤ n := by omega
          have hdiv : c (Fin.last m) ≤ n / (m + 1) :=
            (Nat.le_div_iff_mul_le (Nat.succ_pos m)).mpr (by rw [mul_comm]; exact hmul)
          exact ⟨by omega, by omega⟩
        · intro c₁ _ c₂ _ heq
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
          funext i
          refine Fin.lastCases heq.1 (fun j => ?_) i
          exact congrFun heq.2 j
        · intro x hx
          rw [Finset.mem_sigma, Finset.mem_range, mem_WeightedVec] at hx
          have hmul : (m + 1) * x.1 ≤ n := by
            have : x.1 ≤ n / (m + 1) := by omega
            calc (m + 1) * x.1 ≤ (m + 1) * (n / (m + 1)) := Nat.mul_le_mul_left _ this
              _ ≤ n := Nat.mul_div_le n (m + 1)
          refine ⟨Fin.snoc x.2 x.1, ?_, ?_⟩
          · rw [mem_WeightedVec, Fin.sum_univ_castSucc]
            simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
            omega
          · ext
            · simp
            · simp
      rw [hbi, Finset.card_sigma]
    rw [hcard_eq, Nat.cast_sum]

private lemma card_WeakInc_eq_card_WeightedVec (m n : ℕ) :
    (WeakInc m n).card = (WeightedVec m n).card := by
  let toW : (Fin m → ℕ) → (Fin m → ℕ) := fun w i =>
    if h : i.rev.val = 0 then w i.rev
    else w i.rev - w ⟨i.rev.val - 1, by omega⟩
  let fromW : (Fin m → ℕ) → (Fin m → ℕ) := fun c i =>
    ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≤ i), c j.rev
  have hsum_from : ∀ c : Fin m → ℕ,
      ∑ i : Fin m, fromW c i = ∑ j : Fin m, (j.val + 1) * c j := by
    intro c
    simp only [fromW]
    calc ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≤ i), c j.rev
        = ∑ i : Fin m, ∑ j : Fin m, if j ≤ i then c j.rev else 0 := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_filter _ _
      _ = ∑ j : Fin m, ∑ i : Fin m, if j ≤ i then c j.rev else 0 := Finset.sum_comm
      _ = ∑ j : Fin m, (Finset.univ.filter (fun i : Fin m => j ≤ i)).card * c j.rev := by
            refine Finset.sum_congr rfl fun j _ => by
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      _ = ∑ j : Fin m, (m - j.val) * c j.rev := by
            refine Finset.sum_congr rfl fun j _ => ?_
            congr 1
            have hbi : (Finset.univ.filter (fun i : Fin m => j ≤ i)).card =
                (Finset.Ico j.val m).card := by
              refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
              · intro i hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hi
                exact Finset.mem_Ico.mpr ⟨hi, i.isLt⟩
              · intro i₁ _ i₂ _ h; exact Fin.ext h
              · intro x hx
                rcases Finset.mem_Ico.mp hx with ⟨h1, h2⟩
                exact ⟨⟨x, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
            rw [hbi, Nat.card_Ico]
      _ = ∑ j : Fin m, (j.val + 1) * c j := by
            rw [← Equiv.sum_comp Fin.revPerm (fun j => (j.val + 1) * c j)]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [Fin.revPerm_apply, Fin.val_rev]
            have := j.isLt
            congr 1; omega
  have hfrom_mono : ∀ c : Fin m → ℕ, Monotone (fromW c) := by
    intro c i₁ i₂ hle
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun _ _ _ => Nat.zero_le _)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact le_trans hj hle
  have hleft : ∀ w : Fin m → ℕ, Monotone w → fromW (toW w) = w := by
    intro w hw
    funext i
    rcases i with ⟨k, hk⟩
    induction k with
    | zero =>
      have hf : Finset.univ.filter (fun j : Fin m => j ≤ ⟨0, hk⟩) = {⟨0, hk⟩} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff, Fin.le_def]
        omega
      simp only [fromW, hf, Finset.sum_singleton, toW, Fin.rev_rev, ↓reduceDIte]
    | succ k ih =>
      have hk' : k < m := by omega
      have hf : Finset.univ.filter (fun j : Fin m => j ≤ ⟨k + 1, hk⟩) =
          insert ⟨k + 1, hk⟩ (Finset.univ.filter (fun j : Fin m => j ≤ ⟨k, hk'⟩)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, Fin.le_def]
        omega
      have hnotmem : (⟨k + 1, hk⟩ : Fin m) ∉
          Finset.univ.filter (fun j : Fin m => j ≤ ⟨k, hk'⟩) := by
        simp [Fin.le_def]
      simp only [fromW] at ih ⊢
      rw [hf, Finset.sum_insert hnotmem, ih hk']
      simp only [toW, Fin.rev_rev, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        Nat.add_sub_cancel]
      have hle : w ⟨k, hk'⟩ ≤ w ⟨k + 1, hk⟩ := hw (by simp [Fin.le_def])
      omega
  have hright : ∀ c : Fin m → ℕ, toW (fromW c) = c := by
    intro c
    funext i
    simp only [toW]
    split_ifs with h0
    · have hrev0 : i.rev = ⟨0, by omega⟩ := Fin.ext h0
      have hf : Finset.univ.filter (fun j : Fin m => j ≤ i.rev) = {i.rev} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff, Fin.le_def]
        omega
      simp only [fromW, hf, Finset.sum_singleton, Fin.rev_rev]
    · have hk : i.rev.val - 1 < m := by omega
      have hf : Finset.univ.filter (fun j : Fin m => j ≤ i.rev) =
          insert i.rev (Finset.univ.filter (fun j : Fin m => j ≤ ⟨i.rev.val - 1, hk⟩)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, Fin.le_def]
        omega
      have hnotmem : i.rev ∉
          Finset.univ.filter (fun j : Fin m => j ≤ ⟨i.rev.val - 1, hk⟩) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
        omega
      simp only [fromW]
      rw [hf, Finset.sum_insert hnotmem, Fin.rev_rev]
      omega
  refine Finset.card_bij (fun w _ => toW w) ?_ ?_ ?_
  · intro w hw
    rw [mem_WeakInc] at hw
    rw [mem_WeightedVec, ← hsum_from, hleft w hw.1, hw.2]
  · intro w₁ hw₁ w₂ hw₂ heq
    rw [mem_WeakInc] at hw₁ hw₂
    rw [← hleft w₁ hw₁.1, ← hleft w₂ hw₂.1, heq]
  · intro c hc
    rw [mem_WeightedVec] at hc
    refine ⟨fromW c, ?_, hright c⟩
    rw [mem_WeakInc]
    exact ⟨hfrom_mono c, by rw [hsum_from, hc]⟩

private lemma coeff_X_pow_mul_invPoch (e m n : ℕ) :
    PowerSeries.coeff n ((X : PowerSeries ℤ) ^ e * invPoch m) =
      if e ≤ n then ((WeakInc m (n - e)).card : ℤ) else 0 := by
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs
  · rw [coeff_invPoch_eq_card_WeightedVec, card_WeakInc_eq_card_WeightedVec]
  · rfl

/-! ### Part 3: Link 1 — A227134 n + A227135 n as a power series coefficient -/

private def minPart (r i : ℕ) : ℕ := (i + r) / 2 + 1

private def minSum (r m : ℕ) : ℕ := ∑ i ∈ Finset.range m, minPart r i

private lemma minPart_pos (r i : ℕ) : 1 ≤ minPart r i := by
  simp [minPart]

private lemma minPart_mono (r : ℕ) : Monotone (minPart r) := by
  intro i j hij
  simp only [minPart]
  omega

private lemma minSum_ge_len (r m : ℕ) : m ≤ minSum r m := by
  calc m = ∑ _i ∈ Finset.range m, 1 := by simp
    _ ≤ ∑ i ∈ Finset.range m, minPart r i :=
        Finset.sum_le_sum fun i _ => minPart_pos r i

private lemma minSum_0_even (k : ℕ) : minSum 0 (2 * k) = k ^ 2 + k := by
  induction k with
  | zero => simp [minSum]
  | succ k ih =>
    have h : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [minSum, h, Finset.sum_range_succ, Finset.sum_range_succ]
    change minSum 0 (2 * k) + minPart 0 (2 * k) + minPart 0 (2 * k + 1) = _
    rw [ih]
    simp only [minPart]
    have h1 : (2 * k + 0) / 2 = k := by omega
    have h2 : (2 * k + 1 + 0) / 2 = k := by omega
    rw [h1, h2]; ring

private lemma minSum_0_odd (k : ℕ) : minSum 0 (2 * k + 1) = (k + 1) ^ 2 := by
  rw [minSum, Finset.sum_range_succ]
  change minSum 0 (2 * k) + minPart 0 (2 * k) = _
  rw [minSum_0_even]
  simp only [minPart]
  have h1 : (2 * k + 0) / 2 = k := by omega
  rw [h1]; ring

private lemma minSum_1_even {k : ℕ} (hk : 1 ≤ k) : minSum 1 (2 * k) = k ^ 2 + 2 * k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp [minSum, minPart, Finset.sum_range_succ]
    | succ k =>
      have h : 2 * (k + 1 + 1) = (2 * (k + 1) + 1) + 1 := by omega
      rw [minSum, h, Finset.sum_range_succ, Finset.sum_range_succ]
      change minSum 1 (2 * (k + 1)) + minPart 1 (2 * (k + 1)) +
        minPart 1 (2 * (k + 1) + 1) = _
      rw [ih (Nat.succ_pos k)]
      simp only [minPart]
      have h1 : (2 * (k + 1) + 1) / 2 = k + 1 := by omega
      have h2 : (2 * (k + 1) + 1 + 1) / 2 = k + 2 := by omega
      rw [h1, h2]; ring

private lemma minSum_1_odd (k : ℕ) : minSum 1 (2 * k + 1) = k ^ 2 + 3 * k + 1 := by
  cases k with
  | zero => simp [minSum, minPart]
  | succ k =>
    rw [minSum, Finset.sum_range_succ]
    change minSum 1 (2 * (k + 1)) + minPart 1 (2 * (k + 1)) = _
    rw [minSum_1_even (Nat.succ_pos k)]
    simp only [minPart, Nat.succ_eq_add_one]
    have h1 : (2 * (k + 1) + 1) / 2 = k + 1 := by omega
    rw [h1]; ring

private lemma list_count_eq_card_fin {m : ℕ} (f : Fin m → ℕ) (v : ℕ) :
    (List.ofFn f).count v = (Finset.univ.filter (fun i : Fin m => f i = v)).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.count_cons, ih]
    have hsplit : (Finset.univ.filter (fun i : Fin (m + 1) => f i = v)).card =
        (Finset.univ.filter (fun i : Fin m => f i.succ = v)).card +
        if f 0 = v then 1 else 0 := by
      have hbi : (Finset.univ.filter (fun i : Fin (m + 1) => f i = v)) =
          (if f 0 = v then {(0 : Fin (m + 1))} else ∅) ∪
          (Finset.univ.filter (fun i : Fin m => f i.succ = v)).map
            ⟨Fin.succ, Fin.succ_injective m⟩ := by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · split_ifs with h0 <;> simp [h0]
        · split_ifs <;> simp
      rw [hbi, Finset.card_union_of_disjoint]
      · split_ifs <;> simp [add_comm]
      · split_ifs <;> simp
    rw [hsplit]
    by_cases h0 : f 0 = v <;> simp [h0]

private lemma list_filter_lt_eq_card_fin {m : ℕ} (f : Fin m → ℕ) (v : ℕ) :
    ((List.ofFn f).filter (fun x => decide (x < v))).length =
      (Finset.univ.filter (fun i : Fin m => f i < v)).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.filter_cons]
    have hsplit : (Finset.univ.filter (fun i : Fin (m + 1) => f i < v)).card =
        (Finset.univ.filter (fun i : Fin m => f i.succ < v)).card +
        if f 0 < v then 1 else 0 := by
      have hbi : (Finset.univ.filter (fun i : Fin (m + 1) => f i < v)) =
          (if f 0 < v then {(0 : Fin (m + 1))} else ∅) ∪
          (Finset.univ.filter (fun i : Fin m => f i.succ < v)).map
            ⟨Fin.succ, Fin.succ_injective m⟩ := by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · split_ifs with h0 <;> simp [h0]
        · split_ifs <;> simp
      rw [hbi, Finset.card_union_of_disjoint]
      · split_ifs <;> simp [add_comm]
      · split_ifs <;> simp
    rw [hsplit]
    by_cases h0 : f 0 < v <;> simp [h0, ih, add_comm]

private lemma good_iff_step {r m : ℕ} (hr : r ≤ 1) (f : Fin m → ℕ) (hf : Monotone f) :
    (∀ v ∈ (Multiset.ofList (List.ofFn f)),
      (Multiset.ofList (List.ofFn f)).count v ≤ 2 ∧
      ((Multiset.ofList (List.ofFn f)).count v = 2 →
        ((Multiset.ofList (List.ofFn f)).filter (· < v)).card % 2 = r)) ↔
    (∀ i : Fin m, ∀ h : i.val + 1 < m, (i.val + r) % 2 = 1 →
      f i < f ⟨i.val + 1, h⟩) := by
  have hcount : ∀ v, (Multiset.ofList (List.ofFn f)).count v =
      (Finset.univ.filter (fun i : Fin m => f i = v)).card := fun v => by
    rw [Multiset.coe_count, list_count_eq_card_fin]
  have hfilt : ∀ v, ((Multiset.ofList (List.ofFn f)).filter (· < v)).card =
      (Finset.univ.filter (fun i : Fin m => f i < v)).card := fun v => by
    change (Multiset.filter (· < v) (List.ofFn f : Multiset ℕ)).card = _
    rw [Multiset.filter_coe, Multiset.coe_card, list_filter_lt_eq_card_fin]
  constructor
  · intro hgood i hi hmod
    by_contra hnot
    have heq : f i = f ⟨i.val + 1, hi⟩ :=
      le_antisymm (hf (by simp [Fin.le_def])) (Nat.le_of_not_lt hnot)
    set v := f i
    have hvmem : v ∈ Multiset.ofList (List.ofFn f) := by
      rw [Multiset.mem_coe, List.mem_ofFn]
      exact ⟨i, rfl⟩
    rcases hgood v hvmem with ⟨hle2, hpar⟩
    rw [hcount] at hle2 hpar
    have hsub2 : ({i, ⟨i.val + 1, hi⟩} : Finset (Fin m)) ⊆
        Finset.univ.filter (fun j : Fin m => f j = v) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hj with rfl | rfl
      · rfl
      · exact heq.symm
    have hcard2 : 2 ≤ (Finset.univ.filter (fun j : Fin m => f j = v)).card := by
      calc 2 = ({i, ⟨i.val + 1, hi⟩} : Finset (Fin m)).card := by
              rw [Finset.card_pair]; intro h; simp [Fin.ext_iff] at h
        _ ≤ _ := Finset.card_le_card hsub2
    have hceq2 : (Finset.univ.filter (fun j : Fin m => f j = v)).card = 2 :=
      le_antisymm hle2 hcard2
    have hEqSet : Finset.univ.filter (fun j : Fin m => f j = v) = {i, ⟨i.val + 1, hi⟩} :=
      (Finset.eq_of_subset_of_card_le hsub2 (by rw [hceq2, Finset.card_pair]; intro h; simp [Fin.ext_iff] at h)).symm
    have hltSet : Finset.univ.filter (fun j : Fin m => f j < v) =
        Finset.univ.filter (fun j : Fin m => j.val < i.val) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hjlt
        by_contra hjge
        have : v ≤ f j := hf (show i ≤ j by rw [Fin.le_def]; omega)
        omega
      · intro hjlt
        have hjle : f j ≤ v := hf (show j ≤ i by rw [Fin.le_def]; omega)
        rcases eq_or_lt_of_le hjle with hjeq | hjstrict
        · have hjmem : j ∈ Finset.univ.filter (fun j : Fin m => f j = v) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjeq⟩
          rw [hEqSet] at hjmem
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hjmem
          omega
        · exact hjstrict
    have hltCard : (Finset.univ.filter (fun j : Fin m => j.val < i.val)).card = i.val := by
      have hbi : (Finset.univ.filter (fun j : Fin m => j.val < i.val)).card =
          (Finset.range i.val).card := by
        refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_range.mpr hj
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro x hx
          have hxi := Finset.mem_range.mp hx
          exact ⟨⟨x, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩, rfl⟩
      rw [hbi, Finset.card_range]
    have hp := hpar hceq2
    rw [hfilt, hltSet, hltCard] at hp
    omega
  · intro hstep v hv
    rw [hcount, hfilt]
    have hne : (Finset.univ.filter (fun j : Fin m => f j = v)).Nonempty := by
      rw [Multiset.mem_coe, List.mem_ofFn] at hv
      rcases hv with ⟨i, rfl⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    let S := Finset.univ.filter (fun j : Fin m => f j = v)
    let j0 := S.min' hne
    have hj0_mem : j0 ∈ S := Finset.min'_mem S hne
    have hj0_eq : f j0 = v := (Finset.mem_filter.mp hj0_mem).2
    have hj0_min : ∀ j ∈ S, j0 ≤ j := fun j hj => Finset.min'_le S j hj
    have hle2 : S.card ≤ 2 := by
      by_contra hgt
      have h3 : 3 ≤ S.card := by omega
      have hgt_j0 : j0.val + 2 < m := by
        by_contra hge
        have hsub : S ⊆ Finset.univ.filter (fun j : Fin m => j0.val ≤ j.val) :=
          fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0_min j hj⟩
        have hcard : (Finset.univ.filter (fun j : Fin m => j0.val ≤ j.val)).card = m - j0.val := by
          have hbi : (Finset.univ.filter (fun j : Fin m => j0.val ≤ j.val)).card =
              (Finset.Ico j0.val m).card := by
            refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
            · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              exact Finset.mem_Ico.mpr ⟨hj, j.isLt⟩
            · intro j₁ _ j₂ _ h; exact Fin.ext h
            · intro x hx
              rcases Finset.mem_Ico.mp hx with ⟨h1, h2⟩
              exact ⟨⟨x, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
          rw [hbi, Nat.card_Ico]
        have := Finset.card_le_card hsub
        omega
      have hex2 : ∃ j ∈ S, j0.val + 2 ≤ j.val := by
        by_contra hno
        push Not at hno
        have hsub : S ⊆ {j0, ⟨j0.val + 1, by omega⟩} := by
          intro j hj
          have h1 := hj0_min j hj
          have h2 := hno j hj
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          change j0.val ≤ j.val at h1
          omega
        have := Finset.card_le_card hsub
        have h2 : ({j0, ⟨j0.val + 1, by omega⟩} : Finset (Fin m)).card ≤ 2 :=
          Finset.card_le_two
        omega
      rcases hex2 with ⟨j2, hj2mem, hj2ge⟩
      have hj2eq : f j2 = v := (Finset.mem_filter.mp hj2mem).2
      have hf1 : f ⟨j0.val + 1, by omega⟩ = v := by
        apply le_antisymm
        · calc f ⟨j0.val + 1, by omega⟩ ≤ f j2 := hf (by simp only [Fin.le_def]; omega)
            _ = v := hj2eq
        · calc v = f j0 := hj0_eq.symm
            _ ≤ f ⟨j0.val + 1, by omega⟩ := hf (by simp only [Fin.le_def]; omega)
      have hf2 : f ⟨j0.val + 2, hgt_j0⟩ = v := by
        apply le_antisymm
        · calc f ⟨j0.val + 2, hgt_j0⟩ ≤ f j2 := hf (by simp only [Fin.le_def]; omega)
            _ = v := hj2eq
        · calc v = f j0 := hj0_eq.symm
            _ ≤ f ⟨j0.val + 2, hgt_j0⟩ := hf (by simp only [Fin.le_def]; omega)
      by_cases hmod : (j0.val + r) % 2 = 1
      · have hlt := hstep j0 (by omega) hmod
        rw [hj0_eq, hf1] at hlt; omega
      · have hmod1 : (j0.val + 1 + r) % 2 = 1 := by omega
        have hlt := hstep ⟨j0.val + 1, by omega⟩ hgt_j0 hmod1
        rw [hf1, hf2] at hlt; omega
    refine ⟨hle2, fun hceq2 => ?_⟩
    change S.card = 2 at hceq2
    have hj0_lt : j0.val + 1 < m := by
      by_contra hge
      have hsub : S ⊆ {j0} := by
        intro j hj
        have h1 : j0.val ≤ j.val := hj0_min j hj
        have hjm : j.val < m := j.isLt
        simp only [Finset.mem_singleton, Fin.ext_iff]
        omega
      have := Finset.card_le_card hsub
      simp at this
      omega
    have hex1 : ∃ j ∈ S, j0.val + 1 ≤ j.val := by
      by_contra hno
      push Not at hno
      have hsub : S ⊆ {j0} := by
        intro j hj
        have h1 : j0.val ≤ j.val := hj0_min j hj
        have h2 := hno j hj
        simp only [Finset.mem_singleton, Fin.ext_iff]
        omega
      have := Finset.card_le_card hsub
      simp at this
      omega
    rcases hex1 with ⟨j1, hj1mem, hj1ge⟩
    have hj1eq : f j1 = v := (Finset.mem_filter.mp hj1mem).2
    have hf1 : f ⟨j0.val + 1, hj0_lt⟩ = v := by
      apply le_antisymm
      · calc f ⟨j0.val + 1, hj0_lt⟩ ≤ f j1 := hf (by simp only [Fin.le_def]; omega)
          _ = v := hj1eq
      · calc v = f j0 := hj0_eq.symm
          _ ≤ f ⟨j0.val + 1, hj0_lt⟩ := hf (by simp only [Fin.le_def]; omega)
    have hnotmod : (j0.val + r) % 2 ≠ 1 := by
      intro hmod
      have hlt := hstep j0 hj0_lt hmod
      rw [hj0_eq, hf1] at hlt
      omega
    have hltSet : Finset.univ.filter (fun j : Fin m => f j < v) =
        Finset.univ.filter (fun j : Fin m => j.val < j0.val) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hjlt
        by_contra hjge
        have : v ≤ f j := calc v = f j0 := hj0_eq.symm
          _ ≤ f j := hf (by rw [Fin.le_def]; omega)
        omega
      · intro hjlt
        have hjle : f j ≤ v := calc f j ≤ f j0 := hf (by rw [Fin.le_def]; omega)
          _ = v := hj0_eq
        rcases eq_or_lt_of_le hjle with hjeq | hjstrict
        · have hle : j0.val ≤ j.val := hj0_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjeq⟩)
          omega
        · exact hjstrict
    have hltCard : (Finset.univ.filter (fun j : Fin m => j.val < j0.val)).card = j0.val := by
      have hbi : (Finset.univ.filter (fun j : Fin m => j.val < j0.val)).card =
          (Finset.range j0.val).card := by
        refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_range.mpr hj
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro x hx
          have hxi := Finset.mem_range.mp hx
          exact ⟨⟨x, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩, rfl⟩
      rw [hbi, Finset.card_range]
    rw [hltSet, hltCard]
    omega

private lemma list_ofFn_sort_eq {m : ℕ} {f : Fin m → ℕ} (hf : Monotone f) :
    (Multiset.ofList (List.ofFn f)).sort (· ≤ ·) = List.ofFn f := by
  have hsorted : (List.ofFn f).Pairwise (· ≤ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn]
    exact hf (by simp only [Fin.le_def]; omega)
  exact List.Perm.eq_of_pairwise' (Multiset.pairwise_sort _ _) hsorted
    (Multiset.coe_eq_coe.mp (Multiset.sort_eq _ (· ≤ ·)))

private lemma good_sorted_props {r m n : ℕ} (hr : r ≤ 1) {p : n.Partition}
    (hgood : Good r p) (hcard : p.parts.card = m) :
    let L := p.parts.sort (· ≤ ·)
    have hlen : L.length = m := by simp [L, hcard]
    let f : Fin m → ℕ := fun i => L[i.val]'(by omega)
    (∀ i : Fin m, minPart r i.val ≤ f i) ∧
    Monotone (fun i : Fin m => f i - minPart r i.val) ∧
    minSum r m ≤ n ∧
    ∑ i : Fin m, (f i - minPart r i.val) = n - minSum r m := by
  set L := p.parts.sort (· ≤ ·)
  have hlen : L.length = m := by simp [L, hcard]
  let f : Fin m → ℕ := fun i => L[i.val]'(by omega)
  have hf_eq : List.ofFn f = L := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i _ _; simp [f]
  have hparts_eq : p.parts = Multiset.ofList (List.ofFn f) := by
    rw [hf_eq, Multiset.sort_eq]
  have hf_mono : Monotone f := by
    have hpw : L.Pairwise (· ≤ ·) := Multiset.pairwise_sort p.parts (· ≤ ·)
    rw [List.pairwise_iff_getElem] at hpw
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact hpw i.val j.val (by omega) (by omega) hlt
  have hf_pos : ∀ i : Fin m, 1 ≤ f i := by
    intro i
    have hmem : f i ∈ p.parts := by
      rw [hparts_eq, Multiset.mem_coe, List.mem_ofFn]; exact ⟨i, rfl⟩
    exact p.parts_pos hmem
  have hf_step : ∀ i : Fin m, ∀ h : i.val + 1 < m, (i.val + r) % 2 = 1 →
      f i < f ⟨i.val + 1, h⟩ := by
    rw [← good_iff_step hr f hf_mono, ← hparts_eq]
    exact hgood
  have hf_ge : ∀ i : Fin m, minPart r i.val ≤ f i := by
    intro ⟨k, hk⟩
    induction k with
    | zero =>
      have h0 : minPart r 0 = 1 := by simp only [minPart]; omega
      rw [h0]; exact hf_pos ⟨0, hk⟩
    | succ k ih =>
      have hk' : k < m := by omega
      have hprev := ih hk'
      by_cases hmod : (k + r) % 2 = 1
      · have hlt := hf_step ⟨k, hk'⟩ hk hmod
        dsimp only at hlt
        simp only [minPart] at hprev ⊢; omega
      · have hle' := hf_mono (show (⟨k, hk'⟩ : Fin m) ≤ ⟨k + 1, hk⟩ by simp only [Fin.le_def]; omega)
        simp only [minPart] at hprev ⊢; omega
  have hw_mono : Monotone (fun i : Fin m => f i - minPart r i.val) := by
    intro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ h12
    change k₁ ≤ k₂ at h12
    induction k₂ with
    | zero =>
      have : k₁ = 0 := by omega
      subst this; exact le_rfl
    | succ k₂ ih =>
      rcases eq_or_lt_of_le h12 with rfl | hlt
      · exact le_rfl
      · have hk₂' : k₂ < m := by omega
        refine le_trans (ih hk₂' (by omega)) ?_
        have hge' := hf_ge ⟨k₂, hk₂'⟩
        by_cases hmod : (k₂ + r) % 2 = 1
        · have hlt' := hf_step ⟨k₂, hk₂'⟩ hk₂ hmod
          dsimp only at hlt'
          simp only [minPart] at hge' ⊢; omega
        · have hle' := hf_mono (show (⟨k₂, hk₂'⟩ : Fin m) ≤ ⟨k₂ + 1, hk₂⟩ by simp only [Fin.le_def]; omega)
          simp only [minPart] at hge' ⊢; omega
  have hminSum_fin : ∑ i : Fin m, minPart r i.val = minSum r m := by
    rw [minSum, Fin.sum_univ_eq_sum_range]
  have hsum_f : ∑ i : Fin m, f i = n := by
    calc ∑ i : Fin m, f i = (List.ofFn f).sum := (List.sum_ofFn).symm
      _ = (Multiset.ofList (List.ofFn f)).sum := rfl
      _ = p.parts.sum := by rw [← hparts_eq]
      _ = n := p.parts_sum
  have hadd : (∑ i : Fin m, (f i - minPart r i.val)) + minSum r m = n := by
    rw [← hminSum_fin, ← Finset.sum_add_distrib, ← hsum_f]
    refine Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hf_ge i)
  have hmin_le : minSum r m ≤ n := by omega
  have hsum_sub : ∑ i : Fin m, (f i - minPart r i.val) = n - minSum r m := by omega
  exact ⟨hf_ge, hw_mono, hmin_le, hsum_sub⟩

private lemma card_good_parts_eq {r m n : ℕ} (hr : r ≤ 1) :
    ((Finset.univ.filter fun p : n.Partition => Good r p ∧ p.parts.card = m).card : ℤ) =
      PowerSeries.coeff n ((X : PowerSeries ℤ) ^ (minSum r m) * invPoch m) := by
  rw [coeff_X_pow_mul_invPoch]
  have hminSum_fin : ∑ i : Fin m, minPart r i.val = minSum r m := by
    rw [minSum, Fin.sum_univ_eq_sum_range]
  by_cases hle : minSum r m ≤ n
  · rw [if_pos hle]
    congr 1
    symm
    refine Finset.card_bij
      (fun w hw =>
        let f : Fin m → ℕ := fun i => w i + minPart r i.val
        have hsum_f : (Multiset.ofList (List.ofFn f)).sum = n := by
          change (List.ofFn f).sum = n
          rw [List.sum_ofFn]
          have hw2 := (mem_WeakInc.mp hw).2
          simp only [f, Finset.sum_add_distrib, hw2, hminSum_fin]
          omega
        have hpos_f : ∀ {v}, v ∈ Multiset.ofList (List.ofFn f) → 0 < v := by
          intro v hv
          rw [Multiset.mem_coe, List.mem_ofFn] at hv
          rcases hv with ⟨i, rfl⟩
          have := minPart_pos r i.val
          dsimp only [f]; omega
        ({ parts := Multiset.ofList (List.ofFn f)
           parts_pos := hpos_f
           parts_sum := hsum_f } : n.Partition)) ?_ ?_ ?_
    · intro w hw
      rcases mem_WeakInc.mp hw with ⟨hwm, _⟩
      let f : Fin m → ℕ := fun i => w i + minPart r i.val
      have hf_mono : Monotone f := fun i j hij =>
        Nat.add_le_add (hwm hij) (minPart_mono r hij)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, by simp⟩
      change ∀ v ∈ Multiset.ofList (List.ofFn f), _
      rw [good_iff_step hr f hf_mono]
      intro i hi hmod
      have hwi : w i ≤ w ⟨i.val + 1, hi⟩ := hwm (by simp only [Fin.le_def]; omega)
      simp only [f, minPart]
      omega
    · intro w₁ hw₁ w₂ hw₂ heq
      have hf1 : Monotone (fun i : Fin m => w₁ i + minPart r i.val) :=
        fun i j hij => Nat.add_le_add ((mem_WeakInc.mp hw₁).1 hij) (minPart_mono r hij)
      have hf2 : Monotone (fun i : Fin m => w₂ i + minPart r i.val) :=
        fun i j hij => Nat.add_le_add ((mem_WeakInc.mp hw₂).1 hij) (minPart_mono r hij)
      have hparts : Multiset.ofList (List.ofFn (fun i : Fin m => w₁ i + minPart r i.val)) =
          Multiset.ofList (List.ofFn (fun i : Fin m => w₂ i + minPart r i.val)) :=
        congrArg Nat.Partition.parts heq
      have hsort : List.ofFn (fun i : Fin m => w₁ i + minPart r i.val) =
          List.ofFn (fun i : Fin m => w₂ i + minPart r i.val) := by
        rw [← list_ofFn_sort_eq hf1, ← list_ofFn_sort_eq hf2, hparts]
      funext i
      have hi := congrArg (fun l => l[i.val]?) hsort
      simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq, Fin.eta] at hi
      omega
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨_, hgood, hcard⟩
      obtain ⟨hf_ge, hw_mono, _, hsum_w⟩ := good_sorted_props hr hgood hcard
      set L := p.parts.sort (· ≤ ·)
      have hlen : L.length = m := by simp [L, hcard]
      let w : Fin m → ℕ := fun i => L[i.val]'(by omega) - minPart r i.val
      refine ⟨w, mem_WeakInc.mpr ⟨hw_mono, hsum_w⟩, ?_⟩
      ext
      dsimp only
      have hof : List.ofFn (fun i : Fin m => w i + minPart r i.val) = L := by
        apply List.ext_getElem
        · simp [hlen]
        · intro i h1 h2
          simp only [List.getElem_ofFn, w]
          exact Nat.sub_add_cancel (hf_ge ⟨i, by omega⟩)
      rw [hof, Multiset.sort_eq]
  · rw [if_neg hle]
    have hempty : (Finset.univ.filter fun p : n.Partition => Good r p ∧ p.parts.card = m) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨_, hgood, hcard⟩
      exact hle (good_sorted_props hr hgood hcard).2.2.1
    simp [hempty]

private lemma multiset_card_le_sum {s : Multiset ℕ} (hpos : ∀ x ∈ s, 0 < x) :
    s.card ≤ s.sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    have ha : 0 < a := hpos a (Multiset.mem_cons_self a s)
    have hs := ih (fun x hx => hpos x (Multiset.mem_cons_of_mem hx))
    simp only [Multiset.card_cons, Multiset.sum_cons]
    omega

private lemma good_total_eq_coeff {r n : ℕ} (hr : r ≤ 1) :
    ((Finset.univ.filter fun p : n.Partition => Good r p).card : ℤ) =
      PowerSeries.coeff n
        (∑ m ∈ Finset.range (2 * (n + 1)), (X : PowerSeries ℤ) ^ (minSum r m) * invPoch m) := by
  have hpart : (Finset.univ.filter fun p : n.Partition => Good r p).card =
      ∑ m ∈ Finset.range (2 * (n + 1)),
        (Finset.univ.filter fun p : n.Partition => Good r p ∧ p.parts.card = m).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range]
      constructor
      · intro hg
        refine ⟨p.parts.card, ?_, hg, rfl⟩
        have hle := multiset_card_le_sum (fun x hx => p.parts_pos hx)
        rw [p.parts_sum] at hle
        omega
      · rintro ⟨_, _, hg, _⟩; exact hg
    · intro m₁ _ m₂ _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      exact hne ((Finset.mem_filter.mp hp₁).2.2.symm.trans (Finset.mem_filter.mp hp₂).2.2)
  rw [hpart, Nat.cast_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => card_good_parts_eq hr

private lemma lhs_eq_coeff (n : ℕ) :
    ((A227134 n + A227135 n : ℕ) : ℤ) =
      PowerSeries.coeff n
        (∑ k ∈ Finset.range (n + 1),
          ((X : PowerSeries ℤ) ^ (k ^ 2) * invPoch (2 * k) +
           (X : PowerSeries ℤ) ^ (k ^ 2 + k) * invPoch (2 * k + 1))) := by
  rw [Nat.cast_add, A227134, A227135,
      good_total_eq_coeff (r := 0) (by omega),
      good_total_eq_coeff (r := 1) (by omega),
      ← map_add]
  have hpair : ∀ (f : ℕ → PowerSeries ℤ) (N : ℕ),
      ∑ m ∈ Finset.range (2 * N), f m =
        ∑ k ∈ Finset.range N, (f (2 * k) + f (2 * k + 1)) := by
    intro f N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, ih,
          Finset.sum_range_succ, add_assoc]
  rw [hpair _ (n + 1), hpair _ (n + 1)]
  have h1 : ∀ k : ℕ,
      (X : PowerSeries ℤ) ^ (minSum 0 (2 * k)) * invPoch (2 * k) +
      (X : PowerSeries ℤ) ^ (minSum 1 (2 * k + 1)) * invPoch (2 * k + 1) =
      (X : PowerSeries ℤ) ^ (k ^ 2 + k) * invPoch (2 * k + 1) := by
    intro k
    rw [minSum_0_even, minSum_1_odd, ← one_sub_X_pow_mul_invPoch_succ (2 * k)]
    have hexp : k ^ 2 + k + (2 * k + 1) = k ^ 2 + 3 * k + 1 := by ring
    rw [← hexp, pow_add]
    ring
  have h2 : ∀ k : ℕ,
      (X : PowerSeries ℤ) ^ (minSum 0 (2 * k + 1)) * invPoch (2 * k + 1) +
      (X : PowerSeries ℤ) ^ (minSum 1 (2 * (k + 1))) * invPoch (2 * (k + 1)) =
      (X : PowerSeries ℤ) ^ ((k + 1) ^ 2) * invPoch (2 * (k + 1)) := by
    intro k
    rw [minSum_0_odd, minSum_1_even (Nat.succ_pos k),
        show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
        ← one_sub_X_pow_mul_invPoch_succ (2 * k + 1)]
    have hexp : (k + 1) ^ 2 + (2 * k + 1 + 1) = (k + 1) ^ 2 + (2 * k + 1 + 1) := rfl
    have hexp' : (k + 1) ^ 2 + (2 * k + 1 + 1) = k.succ ^ 2 + (2 * k + 1 + 1) := by
      simp [Nat.succ_eq_add_one]
    rw [← hexp', pow_add]
    ring
  have hsum_eq :
      (∑ k ∈ Finset.range (n + 1),
        ((X : PowerSeries ℤ) ^ (minSum 0 (2 * k)) * invPoch (2 * k) +
         (X : PowerSeries ℤ) ^ (minSum 0 (2 * k + 1)) * invPoch (2 * k + 1))) +
      (∑ k ∈ Finset.range (n + 1),
        ((X : PowerSeries ℤ) ^ (minSum 1 (2 * k)) * invPoch (2 * k) +
         (X : PowerSeries ℤ) ^ (minSum 1 (2 * k + 1)) * invPoch (2 * k + 1))) =
      (∑ k ∈ Finset.range (n + 1),
        ((X : PowerSeries ℤ) ^ (k ^ 2) * invPoch (2 * k) +
         (X : PowerSeries ℤ) ^ (k ^ 2 + k) * invPoch (2 * k + 1))) +
      (X : PowerSeries ℤ) ^ (minSum 0 (2 * n + 1)) * invPoch (2 * n + 1) := by
    simp only [Finset.sum_add_distrib]
    have h1sum :
        (∑ k ∈ Finset.range (n + 1), (X : PowerSeries ℤ) ^ (minSum 0 (2 * k)) * invPoch (2 * k)) +
        (∑ k ∈ Finset.range (n + 1),
          (X : PowerSeries ℤ) ^ (minSum 1 (2 * k + 1)) * invPoch (2 * k + 1)) =
        ∑ k ∈ Finset.range (n + 1), (X : PowerSeries ℤ) ^ (k ^ 2 + k) * invPoch (2 * k + 1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => h1 k
    have h2sum :
        (∑ k ∈ Finset.range (n + 1),
          (X : PowerSeries ℤ) ^ (minSum 0 (2 * k + 1)) * invPoch (2 * k + 1)) +
        (∑ k ∈ Finset.range (n + 1),
          (X : PowerSeries ℤ) ^ (minSum 1 (2 * k)) * invPoch (2 * k)) =
        (∑ k ∈ Finset.range (n + 1), (X : PowerSeries ℤ) ^ (k ^ 2) * invPoch (2 * k)) +
        (X : PowerSeries ℤ) ^ (minSum 0 (2 * n + 1)) * invPoch (2 * n + 1) := by
      rw [Finset.sum_range_succ (fun k =>
            (X : PowerSeries ℤ) ^ (minSum 0 (2 * k + 1)) * invPoch (2 * k + 1)),
          Finset.sum_range_succ' (fun k =>
            (X : PowerSeries ℤ) ^ (minSum 1 (2 * k)) * invPoch (2 * k)),
          Finset.sum_range_succ' (fun k =>
            (X : PowerSeries ℤ) ^ (k ^ 2) * invPoch (2 * k))]
      have h0eq : (X : PowerSeries ℤ) ^ (minSum 1 (2 * 0)) * invPoch (2 * 0) =
          (X : PowerSeries ℤ) ^ (0 ^ 2) * invPoch (2 * 0) := by
        simp [minSum]
      have hmid :
          (∑ k ∈ Finset.range n,
            (X : PowerSeries ℤ) ^ (minSum 0 (2 * k + 1)) * invPoch (2 * k + 1)) +
          (∑ k ∈ Finset.range n,
            (X : PowerSeries ℤ) ^ (minSum 1 (2 * (k + 1))) * invPoch (2 * (k + 1))) =
          ∑ k ∈ Finset.range n,
            (X : PowerSeries ℤ) ^ ((k + 1) ^ 2) * invPoch (2 * (k + 1)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => h2 k
      rw [h0eq]
      calc ((∑ k ∈ Finset.range n,
              (X : PowerSeries ℤ) ^ (minSum 0 (2 * k + 1)) * invPoch (2 * k + 1)) +
            (X : PowerSeries ℤ) ^ (minSum 0 (2 * n + 1)) * invPoch (2 * n + 1)) +
           ((∑ k ∈ Finset.range n,
              (X : PowerSeries ℤ) ^ (minSum 1 (2 * (k + 1))) * invPoch (2 * (k + 1))) +
            (X : PowerSeries ℤ) ^ (0 ^ 2) * invPoch (2 * 0))
          = ((∑ k ∈ Finset.range n,
              (X : PowerSeries ℤ) ^ (minSum 0 (2 * k + 1)) * invPoch (2 * k + 1)) +
             (∑ k ∈ Finset.range n,
              (X : PowerSeries ℤ) ^ (minSum 1 (2 * (k + 1))) * invPoch (2 * (k + 1)))) +
            (X : PowerSeries ℤ) ^ (0 ^ 2) * invPoch (2 * 0) +
            (X : PowerSeries ℤ) ^ (minSum 0 (2 * n + 1)) * invPoch (2 * n + 1) := by ring
        _ = _ := by rw [hmid]
    calc (∑ k ∈ Finset.range (n + 1), (X : PowerSeries ℤ) ^ (minSum 0 (2 * k)) * invPoch (2 * k)) +
         (∑ k ∈ Finset.range (n + 1),
           (X : PowerSeries ℤ) ^ (minSum 0 (2 * k + 1)) * invPoch (2 * k + 1)) +
         ((∑ k ∈ Finset.range (n + 1),
           (X : PowerSeries ℤ) ^ (minSum 1 (2 * k)) * invPoch (2 * k)) +
          (∑ k ∈ Finset.range (n + 1),
           (X : PowerSeries ℤ) ^ (minSum 1 (2 * k + 1)) * invPoch (2 * k + 1)))
        = ((∑ k ∈ Finset.range (n + 1),
            (X : PowerSeries ℤ) ^ (minSum 0 (2 * k)) * invPoch (2 * k)) +
           (∑ k ∈ Finset.range (n + 1),
            (X : PowerSeries ℤ) ^ (minSum 1 (2 * k + 1)) * invPoch (2 * k + 1))) +
          ((∑ k ∈ Finset.range (n + 1),
            (X : PowerSeries ℤ) ^ (minSum 0 (2 * k + 1)) * invPoch (2 * k + 1)) +
           (∑ k ∈ Finset.range (n + 1),
            (X : PowerSeries ℤ) ^ (minSum 1 (2 * k)) * invPoch (2 * k))) := by ring
      _ = _ := by rw [h1sum, h2sum]; ring
  rw [hsum_eq, map_add, PowerSeries.coeff_X_pow_mul']
  have hgt : ¬ minSum 0 (2 * n + 1) ≤ n := by
    rw [minSum_0_odd]; nlinarith
  rw [if_neg hgt, add_zero]

/-! ### Part 4: Link 2 — Run decomposition of finite sets and A182372 n -/

private def ValidFrom : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | lo, (a, b) :: rest => lo ≤ a ∧ a ≤ b ∧ ValidFrom (b + 2) rest

private def toFinset : List (ℕ × ℕ) → Finset ℕ
  | [] => ∅
  | (a, b) :: rest => Finset.Icc a b ∪ toFinset rest

private def runsPerim : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (a, b) :: rest => (if a = b then a else a + b) + runsPerim rest

private lemma mem_toFinset_ge {lo : ℕ} {L : List (ℕ × ℕ)} (hV : ValidFrom lo L) :
    ∀ x ∈ toFinset L, lo ≤ x := by
  induction L generalizing lo with
  | nil => intro x hx; simp [toFinset] at hx
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    rcases hV with ⟨hla, hab, hrest⟩
    intro x hx
    simp only [toFinset, Finset.mem_union, Finset.mem_Icc] at hx
    rcases hx with ⟨hax, _⟩ | hxr
    · omega
    · have := ih hrest x hxr
      omega

private lemma perim_toFinset {lo : ℕ} {L : List (ℕ × ℕ)} (hV : ValidFrom lo L) :
    perim (toFinset L) = runsPerim L := by
  induction L generalizing lo with
  | nil => simp [toFinset, perim, runsPerim]
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    rcases hV with ⟨hla, hab, hrest⟩
    set S := toFinset ((a, b) :: rest)
    set R := toFinset rest
    have hRge : ∀ x ∈ R, b + 2 ≤ x := mem_toFinset_ge hrest
    have hdisj : Disjoint (Finset.Icc a b) R := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_Icc.mp hx1).2
      have h2 := hRge x hx2
      omega
    have hbdry_S :
        S.filter (fun s => s = 0 ∨ s - 1 ∉ S ∨ s + 1 ∉ S) =
        ({a, b} : Finset ℕ) ∪ R.filter (fun s => s = 0 ∨ s - 1 ∉ R ∨ s + 1 ∉ R) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hsS, hcond⟩
        have hs' : s ∈ Finset.Icc a b ∨ s ∈ R := by
          simpa [S, toFinset, Finset.mem_union] using hsS
        rcases hs' with hsI | hsR
        · left
          rcases Finset.mem_Icc.mp hsI with ⟨has, hsb⟩
          by_contra hne
          push Not at hne
          rcases hne with ⟨hsa, hsb'⟩
          have h1 : s ≠ 0 := by omega
          have h2 : s - 1 ∈ S := by
            simp only [S, toFinset, Finset.mem_union, Finset.mem_Icc]; left; omega
          have h3 : s + 1 ∈ S := by
            simp only [S, toFinset, Finset.mem_union, Finset.mem_Icc]; left; omega
          rcases hcond with rfl | h | h
          · exact h1 rfl
          · exact h h2
          · exact h h3
        · right
          refine ⟨hsR, ?_⟩
          have hge := hRge s hsR
          rcases hcond with h0 | hm | hp
          · exact Or.inl h0
          · exact Or.inr (Or.inl fun h => hm (by simp only [S, toFinset, Finset.mem_union]; exact Or.inr h))
          · exact Or.inr (Or.inr fun h => hp (by simp only [S, toFinset, Finset.mem_union]; exact Or.inr h))
      · rintro ((hs | hs) | ⟨hsR, hcond⟩)
        · rw [hs]
          refine ⟨by simp [S, toFinset, hab], ?_⟩
          by_cases ha0 : a = 0
          · exact Or.inl ha0
          · refine Or.inr (Or.inl ?_)
            simp only [S, toFinset, Finset.mem_union, Finset.mem_Icc, not_or]
            refine ⟨by omega, fun h => by have := hRge (a - 1) h; omega⟩
        · rw [hs]
          refine ⟨by simp [S, toFinset, hab], Or.inr (Or.inr ?_)⟩
          simp only [S, toFinset, Finset.mem_union, Finset.mem_Icc, not_or]
          refine ⟨by omega, fun h => by have := hRge (b + 1) h; omega⟩
        · have hge := hRge s hsR
          refine ⟨by simp only [S, toFinset, Finset.mem_union]; exact Or.inr hsR, ?_⟩
          rcases hcond with h0 | hm | hp
          · exact Or.inl h0
          · refine Or.inr (Or.inl ?_)
            simp only [S, toFinset, Finset.mem_union, Finset.mem_Icc, not_or]
            exact ⟨by omega, hm⟩
          · refine Or.inr (Or.inr ?_)
            simp only [S, toFinset, Finset.mem_union, Finset.mem_Icc, not_or]
            exact ⟨by omega, hp⟩
    have hdisj2 : Disjoint ({a, b} : Finset ℕ)
        (R.filter (fun s => s = 0 ∨ s - 1 ∉ R ∨ s + 1 ∉ R)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h2 := hRge x (Finset.mem_filter.mp hx2).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
      rcases hx1 with rfl | rfl <;> omega
    change ∑ s ∈ S.filter (fun s => s = 0 ∨ s - 1 ∉ S ∨ s + 1 ∉ S), s = _
    rw [hbdry_S, Finset.sum_union hdisj2]
    have hpair : ∑ s ∈ ({a, b} : Finset ℕ), s = if a = b then a else a + b := by
      split_ifs with heq
      · subst heq; simp
      · rw [Finset.sum_pair heq]
    rw [hpair, runsPerim]
    congr 1
    exact ih hrest

private lemma toFinset_inj {lo : ℕ} {L₁ L₂ : List (ℕ × ℕ)}
    (h1 : ValidFrom lo L₁) (h2 : ValidFrom lo L₂)
    (heq : toFinset L₁ = toFinset L₂) : L₁ = L₂ := by
  induction L₁ generalizing L₂ lo with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons ab rest =>
      rcases ab with ⟨a, b⟩
      rcases h2 with ⟨_, hab, _⟩
      have hmem : a ∈ toFinset ((a, b) :: rest) := by simp [toFinset, hab]
      rw [← heq] at hmem
      simp [toFinset] at hmem
  | cons ab₁ r₁ ih =>
    rcases ab₁ with ⟨a₁, b₁⟩
    rcases h1 with ⟨_, hab₁, hr₁⟩
    cases L₂ with
    | nil =>
      have hmem : a₁ ∈ toFinset ((a₁, b₁) :: r₁) := by simp [toFinset, hab₁]
      rw [heq] at hmem
      simp [toFinset] at hmem
    | cons ab₂ r₂ =>
      rcases ab₂ with ⟨a₂, b₂⟩
      rcases h2 with ⟨_, hab₂, hr₂⟩
      have ha12 : a₁ ≤ a₂ := by
        have hmem : a₂ ∈ toFinset ((a₁, b₁) :: r₁) := by
          rw [heq]; simp [toFinset, hab₂]
        exact mem_toFinset_ge (lo := a₁) (L := (a₁, b₁) :: r₁) ⟨le_rfl, hab₁, hr₁⟩ a₂ hmem
      have ha21 : a₂ ≤ a₁ := by
        have hmem : a₁ ∈ toFinset ((a₂, b₂) :: r₂) := by
          rw [← heq]; simp [toFinset, hab₁]
        exact mem_toFinset_ge (lo := a₂) (L := (a₂, b₂) :: r₂) ⟨le_rfl, hab₂, hr₂⟩ a₁ hmem
      have ha : a₁ = a₂ := le_antisymm ha12 ha21
      subst ha
      have hb12 : b₁ ≤ b₂ := by
        by_contra hlt
        have hmem : b₂ + 1 ∈ toFinset ((a₁, b₁) :: r₁) := by
          simp only [toFinset, Finset.mem_union, Finset.mem_Icc]; left; omega
        rw [heq] at hmem
        simp only [toFinset, Finset.mem_union, Finset.mem_Icc] at hmem
        rcases hmem with ⟨_, hle⟩ | hmr
        · omega
        · have := mem_toFinset_ge hr₂ (b₂ + 1) hmr; omega
      have hb21 : b₂ ≤ b₁ := by
        by_contra hlt
        have hmem : b₁ + 1 ∈ toFinset ((a₁, b₂) :: r₂) := by
          simp only [toFinset, Finset.mem_union, Finset.mem_Icc]; left; omega
        rw [← heq] at hmem
        simp only [toFinset, Finset.mem_union, Finset.mem_Icc] at hmem
        rcases hmem with ⟨_, hle⟩ | hmr
        · omega
        · have := mem_toFinset_ge hr₁ (b₁ + 1) hmr; omega
      have hb : b₁ = b₂ := le_antisymm hb12 hb21
      subst hb
      have hrEq : toFinset r₁ = toFinset r₂ := by
        ext x
        have hx := Finset.ext_iff.mp heq x
        simp only [toFinset, Finset.mem_union, Finset.mem_Icc] at hx
        constructor
        · intro hxr
          have hge := mem_toFinset_ge hr₁ x hxr
          rcases hx.mp (Or.inr hxr) with ⟨_, hle⟩ | hxr2
          · omega
          · exact hxr2
        · intro hxr
          have hge := mem_toFinset_ge hr₂ x hxr
          rcases hx.mpr (Or.inr hxr) with ⟨_, hle⟩ | hxr1
          · omega
          · exact hxr1
      rw [ih hr₁ hr₂ hrEq]

private lemma exists_runs_of_finset (S : Finset ℕ) :
    ∀ lo : ℕ, (∀ x ∈ S, lo ≤ x) → ∃ L, ValidFrom lo L ∧ toFinset L = S := by
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | _ c ih =>
    intro lo hlo
    by_cases hne : S.Nonempty
    · let a := S.min' hne
      have ha_mem : a ∈ S := Finset.min'_mem S hne
      have hla : lo ≤ a := hlo a ha_mem
      have hex_out : ∃ t : ℕ, a + t ∉ S := by
        refine ⟨S.max' hne + 1, fun hmem => ?_⟩
        have := Finset.le_max' S _ hmem
        omega
      let t := Nat.find hex_out
      have ht_out : a + t ∉ S := Nat.find_spec hex_out
      have ht_pos : 1 ≤ t := by
        by_contra h0
        have : t = 0 := by omega
        rw [this, add_zero] at ht_out
        exact ht_out ha_mem
      let b := a + t - 1
      have hab : a ≤ b := by omega
      have hIcc_sub : Finset.Icc a b ⊆ S := by
        intro x hx
        rcases Finset.mem_Icc.mp hx with ⟨hax, hxb⟩
        have hlt : x - a < t := by omega
        have hnot := Nat.find_min hex_out hlt
        push Not at hnot
        rwa [Nat.add_sub_of_le hax] at hnot
      let S' := S \ Finset.Icc a b
      have hlt_card : S'.card < c := by
        rw [← hcard]
        refine Finset.card_lt_card ⟨Finset.sdiff_subset, ?_⟩
        intro hsub
        have := hsub ha_mem
        simp only [S', Finset.mem_sdiff, Finset.mem_Icc] at this
        exact this.2 ⟨le_rfl, hab⟩
      have hlo' : ∀ x ∈ S', b + 2 ≤ x := by
        intro x hx
        rcases Finset.mem_sdiff.mp hx with ⟨hxS, hxnot⟩
        have hax : a ≤ x := Finset.min'_le S x hxS
        have hxb : b < x := by
          by_contra hle
          exact hxnot (Finset.mem_Icc.mpr ⟨hax, by omega⟩)
        have hneq : x ≠ b + 1 := by
          intro h; subst h
          have : b + 1 = a + t := by omega
          rw [this] at hxS
          exact ht_out hxS
        omega
      obtain ⟨L', hV', hS'⟩ := ih S'.card hlt_card S' rfl (b + 2) hlo'
      refine ⟨(a, b) :: L', ⟨hla, hab, hV'⟩, ?_⟩
      simp only [toFinset, hS', S', Finset.union_sdiff_of_subset hIcc_sub]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨[], trivial, rfl⟩

private lemma perim_bounds_elements {S : Finset ℕ} {n : ℕ} (h : perim S = n) :
    S ∈ (Finset.range (n + 1)).powerset := by
  rw [Finset.mem_powerset]
  intro x hx
  rw [Finset.mem_range]
  have hne : S.Nonempty := ⟨x, hx⟩
  let m := S.max' hne
  have hm_mem : m ∈ S := Finset.max'_mem S hne
  have hm_bdry : m ∈ S.filter (fun s => s = 0 ∨ s - 1 ∉ S ∨ s + 1 ∉ S) := by
    rw [Finset.mem_filter]
    refine ⟨hm_mem, Or.inr (Or.inr fun h1 => ?_)⟩
    have := Finset.le_max' S (m + 1) h1
    omega
  have hm_le : m ≤ perim S :=
    Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hm_bdry
  have hxm : x ≤ m := Finset.le_max' S x hx
  omega

/-! ### Part 5: Pattern decomposition, minRuns, and bijection with WeakInc -/

private def pattern : List (ℕ × ℕ) → List Bool
  | [] => []
  | (a, b) :: rest => decide (a < b) :: pattern rest

private def bdryLen (ε : List Bool) : ℕ := ε.length + ε.count true

private def minRuns : ℕ → List Bool → List (ℕ × ℕ)
  | _, [] => []
  | lo, false :: rest => (lo, lo) :: minRuns (lo + 2) rest
  | lo, true :: rest => (lo, lo + 1) :: minRuns (lo + 3) rest

private lemma minRuns_valid (lo : ℕ) (ε : List Bool) : ValidFrom lo (minRuns lo ε) := by
  induction ε generalizing lo with
  | nil => trivial
  | cons b rest ih =>
    cases b
    · exact ⟨le_rfl, le_rfl, ih (lo + 2)⟩
    · exact ⟨le_rfl, by omega, by simpa [Nat.add_assoc] using ih (lo + 3)⟩

private lemma minRuns_pattern (lo : ℕ) (ε : List Bool) : pattern (minRuns lo ε) = ε := by
  induction ε generalizing lo with
  | nil => rfl
  | cons b rest ih =>
    cases b <;> simp [minRuns, pattern, ih]

private lemma runsPerim_minRuns_shift (lo d : ℕ) (ε : List Bool) :
    runsPerim (minRuns (lo + d) ε) = runsPerim (minRuns lo ε) + d * bdryLen ε := by
  induction ε generalizing lo with
  | nil => simp [minRuns, runsPerim, bdryLen]
  | cons b rest ih =>
    cases b
    · have hcnt : (false :: rest).count true = rest.count true := by simp
      simp only [minRuns, runsPerim, ↓reduceIte, bdryLen, List.length_cons, hcnt]
      have h1 : lo + d + 2 = (lo + 2) + d := by omega
      rw [h1, ih (lo + 2)]
      simp only [bdryLen]
      ring
    · have hne1 : ¬ (lo + d = lo + d + 1) := by omega
      have hne2 : ¬ (lo = lo + 1) := by omega
      simp only [minRuns, runsPerim, hne1, hne2, ↓reduceIte, bdryLen, List.length_cons,
        List.count_cons_self]
      have h1 : lo + d + 3 = (lo + 3) + d := by omega
      rw [h1, ih (lo + 3)]
      simp only [bdryLen]
      ring

private def addDiff : List (ℕ × ℕ) → List ℕ → List (ℕ × ℕ)
  | [], _ => []
  | (a, b) :: rest, ds =>
    if a = b then
      match ds with
      | d :: ds' => (a + d, a + d) :: addDiff rest ds'
      | [] => []
    else
      match ds with
      | d1 :: d2 :: ds' => (a + d1, b + d2) :: addDiff rest ds'
      | _ => []

private def subDiff : List (ℕ × ℕ) → List (ℕ × ℕ) → List ℕ
  | [], _ => []
  | (a, b) :: rest, (a0, b0) :: rest0 =>
    if a = b then (a - a0) :: subDiff rest rest0
    else (a - a0) :: (b - b0) :: subDiff rest rest0
  | _, [] => []

private lemma subDiff_props {lo : ℕ} {L : List (ℕ × ℕ)} {ε : List Bool}
    (hV : ValidFrom lo L) (hpat : pattern L = ε) :
    let ds := subDiff L (minRuns lo ε)
    ds.length = bdryLen ε ∧
    ds.Pairwise (· ≤ ·) ∧
    (∀ d ∈ ds, 0 ≤ d) ∧
    runsPerim L = runsPerim (minRuns lo ε) + ds.sum ∧
    addDiff (minRuns lo ε) ds = L := by
  have hstrong : ∀ (lo : ℕ) (L : List (ℕ × ℕ)) (ε : List Bool) (d0 : ℕ),
      ValidFrom (lo + d0) L → pattern L = ε →
      let ds := subDiff L (minRuns lo ε)
      ds.length = bdryLen ε ∧
      ds.Pairwise (· ≤ ·) ∧
      (∀ d ∈ ds, d0 ≤ d) ∧
      runsPerim L = runsPerim (minRuns lo ε) + ds.sum ∧
      addDiff (minRuns lo ε) ds = L := by
    intro lo L
    induction L generalizing lo with
    | nil =>
      intro ε d0 _ hpat
      have hε : ε = [] := hpat.symm
      subst hε
      simp [subDiff, minRuns, bdryLen, runsPerim, addDiff]
    | cons ab rest ih =>
      intro ε d0 hV hpat
      rcases ab with ⟨a, b⟩
      rcases hV with ⟨hla, hab, hrest⟩
      cases ε with
      | nil => simp [pattern] at hpat
      | cons flag ε' =>
        simp only [pattern, List.cons.injEq] at hpat
        rcases hpat with ⟨hflag, hpat'⟩
        cases flag
        · have heq : a = b := by
            have : ¬ a < b := by simpa using hflag
            omega
          subst heq
          have hrest' : ValidFrom ((lo + 2) + (a - lo)) rest := by
            have : lo + 2 + (a - lo) = a + 2 := by omega
            rwa [this]
          obtain ⟨hlen, hpw, hge, hsum, hadd⟩ := ih (lo + 2) ε' (a - lo) hrest' hpat'
          have hcnt : (false :: ε').count true = ε'.count true := by simp
          simp only [minRuns, subDiff, ↓reduceIte, bdryLen, List.length_cons, hcnt,
            runsPerim, addDiff, List.sum_cons]
          refine ⟨by rw [hlen]; simp only [bdryLen]; omega, ?_, ?_, ?_, ?_⟩
          · exact List.pairwise_cons.mpr ⟨hge, hpw⟩
          · intro d hd
            rcases List.mem_cons.mp hd with rfl | hd'
            · omega
            · exact le_trans (by omega) (hge d hd')
          · rw [hsum]; omega
          · rw [Nat.add_sub_of_le (by omega), hadd]
        · have hlt : a < b := by simpa using hflag
          have hne : a ≠ b := by omega
          have hne0 : ¬ (lo = lo + 1) := by omega
          have hrest' : ValidFrom ((lo + 3) + (b - (lo + 1))) rest := by
            have : lo + 3 + (b - (lo + 1)) = b + 2 := by omega
            rwa [this]
          obtain ⟨hlen, hpw, hge, hsum, hadd⟩ := ih (lo + 3) ε' (b - (lo + 1)) hrest' hpat'
          simp only [minRuns, subDiff, hne, hne0, ↓reduceIte, bdryLen, List.length_cons,
            List.count_cons_self, runsPerim, addDiff, List.sum_cons]
          refine ⟨by rw [hlen]; simp only [bdryLen]; omega, ?_, ?_, ?_, ?_⟩
          · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨hge, hpw⟩⟩
            intro d hd
            rcases List.mem_cons.mp hd with rfl | hd'
            · omega
            · exact le_trans (by omega) (hge d hd')
          · intro d hd
            rcases List.mem_cons.mp hd with rfl | hd'
            · omega
            · rcases List.mem_cons.mp hd' with rfl | hd''
              · omega
              · exact le_trans (by omega) (hge d hd'')
          · rw [hsum]; omega
          · rw [Nat.add_sub_of_le (by omega), Nat.add_sub_of_le (by omega), hadd]
  exact hstrong lo L ε 0 (by simpa using hV) hpat

private lemma addDiff_props {lo : ℕ} {ε : List Bool} {ds : List ℕ}
    (hlen : ds.length = bdryLen ε) (hpw : ds.Pairwise (· ≤ ·)) :
    let L := addDiff (minRuns lo ε) ds
    ValidFrom lo L ∧
    pattern L = ε ∧
    runsPerim L = runsPerim (minRuns lo ε) + ds.sum ∧
    subDiff L (minRuns lo ε) = ds := by
  have hstrong : ∀ (lo : ℕ) (ε : List Bool) (ds : List ℕ) (d0 : ℕ),
      ds.length = bdryLen ε → ds.Pairwise (· ≤ ·) → (∀ d ∈ ds, d0 ≤ d) →
      let L := addDiff (minRuns lo ε) ds
      ValidFrom (lo + d0) L ∧
      pattern L = ε ∧
      runsPerim L = runsPerim (minRuns lo ε) + ds.sum ∧
      subDiff L (minRuns lo ε) = ds := by
    intro lo ε
    induction ε generalizing lo with
    | nil =>
      intro ds d0 hlen _ _
      have hds : ds = [] := List.eq_nil_of_length_eq_zero (by simpa [bdryLen] using hlen)
      subst hds
      simp [minRuns, addDiff, ValidFrom, pattern, runsPerim, subDiff]
    | cons flag ε' ih =>
      intro ds d0 hlen hpw hge
      cases flag
      · have hcnt : (false :: ε').count true = ε'.count true := by simp
        cases ds with
        | nil =>
          simp only [bdryLen, List.length_nil, List.length_cons, hcnt] at hlen
          omega
        | cons d ds' =>
          rcases List.pairwise_cons.mp hpw with ⟨hd_le, hpw'⟩
          have hlen' : ds'.length = bdryLen ε' := by
            simp only [bdryLen, List.length_cons, hcnt] at hlen
            simp only [bdryLen]; omega
          obtain ⟨hV', hpat', hsum', hsub'⟩ := ih (lo + 2) ds' d hlen' hpw' hd_le
          simp only [minRuns, addDiff, ↓reduceIte, ValidFrom, pattern, runsPerim, subDiff,
            List.sum_cons]
          have hd0 : d0 ≤ d := hge d List.mem_cons_self
          have hshift : lo + 2 + d = lo + d + 2 := by omega
          refine ⟨⟨by omega, le_rfl, hshift ▸ hV'⟩, ?_, ?_, ?_⟩
          · simp [hpat']
          · rw [hsum']; omega
          · rw [hsub']; simp
      · cases ds with
        | nil =>
          simp only [bdryLen, List.length_nil, List.length_cons, List.count_cons_self] at hlen
          omega
        | cons d1 ds1 =>
          cases ds1 with
          | nil =>
            simp only [bdryLen, List.length_nil, List.length_cons, List.count_cons_self] at hlen
            omega
          | cons d2 ds' =>
            rcases List.pairwise_cons.mp hpw with ⟨hd1_le, hpw1⟩
            rcases List.pairwise_cons.mp hpw1 with ⟨hd2_le, hpw'⟩
            have hd12 : d1 ≤ d2 := hd1_le d2 List.mem_cons_self
            have hlen' : ds'.length = bdryLen ε' := by
              simp only [bdryLen, List.length_cons, List.count_cons_self] at hlen
              simp only [bdryLen]; omega
            obtain ⟨hV', hpat', hsum', hsub'⟩ := ih (lo + 3) ds' d2 hlen' hpw' hd2_le
            have hne0 : ¬ (lo = lo + 1) := by omega
            have hne1 : ¬ (lo + d1 = lo + 1 + d2) := by omega
            simp only [minRuns, addDiff, hne0, hne1, ↓reduceIte, ValidFrom, pattern,
              runsPerim, subDiff, List.sum_cons]
            have hd0 : d0 ≤ d1 := hge d1 List.mem_cons_self
            have hshift : lo + 3 + d2 = lo + 1 + d2 + 2 := by omega
            refine ⟨⟨by omega, by omega, hshift ▸ hV'⟩, ?_, ?_, ?_⟩
            · have hlt : lo + d1 < lo + 1 + d2 := by omega
              simp [hlt, hpat']
            · rw [hsum']; omega
            · rw [hsub']; simp
  exact hstrong lo ε ds 0 hlen hpw (fun _ _ => Nat.zero_le _)

private lemma ofFn_pairwise_le {m : ℕ} {w : Fin m → ℕ} (hw : Monotone w) :
    (List.ofFn w).Pairwise (· ≤ ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_ofFn]
  exact hw (by simp only [Fin.le_def]; omega)

private lemma card_no0_pattern (ε : List Bool) (n : ℕ) :
    (((Finset.range (n + 1)).powerset.filter fun S =>
        0 ∉ S ∧ perim S = n ∧
        ∃ L, ValidFrom 1 L ∧ toFinset L = S ∧ pattern L = ε).card : ℤ) =
      PowerSeries.coeff n ((X : PowerSeries ℤ) ^ (runsPerim (minRuns 1 ε)) * invPoch (bdryLen ε)) := by
  rw [coeff_X_pow_mul_invPoch]
  set M := bdryLen ε
  set e0 := runsPerim (minRuns 1 ε)
  by_cases hle : e0 ≤ n
  · rw [if_pos hle]
    congr 1
    symm
    refine Finset.card_bij
      (fun w _ => toFinset (addDiff (minRuns 1 ε) (List.ofFn w))) ?_ ?_ ?_
    · intro w hw
      rcases mem_WeakInc.mp hw with ⟨hwm, hws⟩
      obtain ⟨hV, hpat, hsum, _⟩ :=
        addDiff_props (lo := 1) (ε := ε) (ds := List.ofFn w) List.length_ofFn (ofFn_pairwise_le hwm)
      set L := addDiff (minRuns 1 ε) (List.ofFn w)
      have hper : perim (toFinset L) = n := by
        rw [perim_toFinset hV, hsum, List.sum_ofFn, hws]; omega
      have h0 : 0 ∉ toFinset L := fun h => by
        have := mem_toFinset_ge hV 0 h; omega
      exact Finset.mem_filter.mpr ⟨perim_bounds_elements hper, h0, hper, ⟨L, hV, rfl, hpat⟩⟩
    · intro w₁ hw₁ w₂ hw₂ heq
      obtain ⟨hV₁, _, _, hsub₁⟩ :=
        addDiff_props (lo := 1) (ε := ε) (ds := List.ofFn w₁)
          List.length_ofFn (ofFn_pairwise_le (mem_WeakInc.mp hw₁).1)
      obtain ⟨hV₂, _, _, hsub₂⟩ :=
        addDiff_props (lo := 1) (ε := ε) (ds := List.ofFn w₂)
          List.length_ofFn (ofFn_pairwise_le (mem_WeakInc.mp hw₂).1)
      have hL : addDiff (minRuns 1 ε) (List.ofFn w₁) =
          addDiff (minRuns 1 ε) (List.ofFn w₂) := toFinset_inj hV₁ hV₂ heq
      have hds : List.ofFn w₁ = List.ofFn w₂ := by rw [← hsub₁, ← hsub₂, hL]
      funext i
      have hi := congrArg (fun l => l[i.val]?) hds
      simpa using hi
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨_, _, hper, L, hV, rfl, hpat⟩
      obtain ⟨hlen, hpw, _, hsum, hadd⟩ := subDiff_props hV hpat
      let ds := subDiff L (minRuns 1 ε)
      have hlen' : ds.length = M := hlen
      let w : Fin M → ℕ := fun i => ds[i.val]'(by omega)
      have hof : List.ofFn w = ds := by
        apply List.ext_getElem
        · simp [hlen']
        · intro i _ _; simp [w]
      have hwm : Monotone w := by
        intro i j hij
        rw [List.pairwise_iff_getElem] at hpw
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact le_rfl
        · exact hpw i.val j.val (by omega) (by omega) hlt
      have hws : ∑ i : Fin M, w i = n - e0 := by
        have h1 : ∑ i : Fin M, w i = ds.sum := by rw [← hof, List.sum_ofFn]
        rw [perim_toFinset hV] at hper
        dsimp only [e0, ds] at h1 hsum hper ⊢
        omega
      refine ⟨w, mem_WeakInc.mpr ⟨hwm, hws⟩, ?_⟩
      rw [hof, hadd]
  · rw [if_neg hle]
    have hempty : ((Finset.range (n + 1)).powerset.filter fun S =>
        0 ∉ S ∧ perim S = n ∧ ∃ L, ValidFrom 1 L ∧ toFinset L = S ∧ pattern L = ε) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro S hS
      rcases Finset.mem_filter.mp hS with ⟨_, _, hper, L, hV, rfl, hpat⟩
      obtain ⟨_, _, _, hsum, _⟩ := subDiff_props hV hpat
      rw [perim_toFinset hV] at hper
      dsimp only [e0] at hle
      omega
    rw [hempty]; simp

private lemma card_in0_pattern (ε0 : Bool) (ε : List Bool) (n : ℕ) :
    (((Finset.range (n + 1)).powerset.filter fun S =>
        0 ∈ S ∧ perim S = n ∧
        ∃ b0 L', ValidFrom (b0 + 2) L' ∧ toFinset ((0, b0) :: L') = S ∧
          decide (0 < b0) = ε0 ∧ pattern L' = ε).card : ℤ) =
      PowerSeries.coeff n
        ((X : PowerSeries ℤ) ^ (if ε0 then 1 + runsPerim (minRuns 3 ε) else runsPerim (minRuns 2 ε)) *
         invPoch (bdryLen ε + if ε0 then 1 else 0)) := by
  cases ε0
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    rw [coeff_X_pow_mul_invPoch]
    set M := bdryLen ε
    set e0 := runsPerim (minRuns 2 ε)
    by_cases hle : e0 ≤ n
    · rw [if_pos hle]
      congr 1
      symm
      refine Finset.card_bij
        (fun w _ => toFinset ((0, 0) :: addDiff (minRuns 2 ε) (List.ofFn w))) ?_ ?_ ?_
      · intro w hw
        rcases mem_WeakInc.mp hw with ⟨hwm, hws⟩
        obtain ⟨hV', hpat', hsum', _⟩ :=
          addDiff_props (lo := 2) (ε := ε) (ds := List.ofFn w)
            List.length_ofFn (ofFn_pairwise_le hwm)
        set L' := addDiff (minRuns 2 ε) (List.ofFn w)
        have hV0 : ValidFrom 0 ((0, 0) :: L') := ⟨le_rfl, le_rfl, hV'⟩
        have hper : perim (toFinset ((0, 0) :: L')) = n := by
          rw [perim_toFinset hV0]
          simp only [runsPerim, ↓reduceIte, zero_add, hsum', List.sum_ofFn, hws]
          omega
        have h0 : 0 ∈ toFinset ((0, 0) :: L') := by simp [toFinset]
        exact Finset.mem_filter.mpr
          ⟨perim_bounds_elements hper, h0, hper, ⟨0, L', hV', rfl, rfl, hpat'⟩⟩
      · intro w₁ hw₁ w₂ hw₂ heq
        obtain ⟨hV₁, _, _, hsub₁⟩ :=
          addDiff_props (lo := 2) (ε := ε) (ds := List.ofFn w₁)
            List.length_ofFn (ofFn_pairwise_le (mem_WeakInc.mp hw₁).1)
        obtain ⟨hV₂, _, _, hsub₂⟩ :=
          addDiff_props (lo := 2) (ε := ε) (ds := List.ofFn w₂)
            List.length_ofFn (ofFn_pairwise_le (mem_WeakInc.mp hw₂).1)
        have hL0 := toFinset_inj (lo := 0)
          (L₁ := (0, 0) :: addDiff (minRuns 2 ε) (List.ofFn w₁))
          (L₂ := (0, 0) :: addDiff (minRuns 2 ε) (List.ofFn w₂))
          ⟨le_rfl, le_rfl, hV₁⟩ ⟨le_rfl, le_rfl, hV₂⟩ heq
        have hL' : addDiff (minRuns 2 ε) (List.ofFn w₁) =
            addDiff (minRuns 2 ε) (List.ofFn w₂) := (List.cons.inj hL0).2
        have hds : List.ofFn w₁ = List.ofFn w₂ := by rw [← hsub₁, ← hsub₂, hL']
        funext i
        have hi := congrArg (fun l => l[i.val]?) hds
        simpa using hi
      · intro S hS
        rcases Finset.mem_filter.mp hS with ⟨_, _, hper, b0, L', hV', rfl, hb0, hpat⟩
        have hb0z : b0 = 0 := by simpa using hb0
        subst hb0z
        have hV2 : ValidFrom 2 L' := hV'
        obtain ⟨hlen, hpw, _, hsum, hadd⟩ := subDiff_props hV2 hpat
        let ds := subDiff L' (minRuns 2 ε)
        have hlen' : ds.length = M := hlen
        let w : Fin M → ℕ := fun i => ds[i.val]'(by omega)
        have hof : List.ofFn w = ds := by
          apply List.ext_getElem
          · simp [hlen']
          · intro i _ _; simp [w]
        have hwm : Monotone w := by
          intro i j hij
          rw [List.pairwise_iff_getElem] at hpw
          rcases eq_or_lt_of_le hij with rfl | hlt
          · exact le_rfl
          · exact hpw i.val j.val (by omega) (by omega) hlt
        have hws : ∑ i : Fin M, w i = n - e0 := by
          have h1 : ∑ i : Fin M, w i = ds.sum := by rw [← hof, List.sum_ofFn]
          have hV0 : ValidFrom 0 ((0, 0) :: L') := ⟨le_rfl, le_rfl, hV2⟩
          rw [perim_toFinset hV0] at hper
          simp only [runsPerim, ↓reduceIte, zero_add] at hper
          dsimp only [e0, ds] at h1 hsum hper ⊢
          omega
        refine ⟨w, mem_WeakInc.mpr ⟨hwm, hws⟩, ?_⟩
        rw [hof, hadd]
    · rw [if_neg hle]
      have hempty : ((Finset.range (n + 1)).powerset.filter fun S =>
          0 ∈ S ∧ perim S = n ∧ ∃ b0 L', ValidFrom (b0 + 2) L' ∧
            toFinset ((0, b0) :: L') = S ∧ decide (0 < b0) = false ∧ pattern L' = ε) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro S hS
        rcases Finset.mem_filter.mp hS with ⟨_, _, hper, b0, L', hV', rfl, hb0, hpat⟩
        have hb0z : b0 = 0 := by simpa using hb0
        subst hb0z
        have hV2 : ValidFrom 2 L' := hV'
        obtain ⟨_, _, _, hsum, _⟩ := subDiff_props hV2 hpat
        have hV0 : ValidFrom 0 ((0, 0) :: L') := ⟨le_rfl, le_rfl, hV2⟩
        rw [perim_toFinset hV0] at hper
        simp only [runsPerim, ↓reduceIte, zero_add] at hper
        dsimp only [e0] at hle
        omega
      rw [hempty]; simp
  · simp only [↓reduceIte]
    rw [coeff_X_pow_mul_invPoch]
    set M := bdryLen ε
    set e1 := 1 + runsPerim (minRuns 3 ε)
    have he1 : runsPerim (minRuns 1 (false :: ε)) = e1 := by simp [e1, minRuns, runsPerim]
    have hM1 : bdryLen (false :: ε) = M + 1 := by
      have hcnt : (false :: ε).count true = ε.count true := by simp
      simp only [M, bdryLen, List.length_cons, hcnt]; omega
    by_cases hle : e1 ≤ n
    · rw [if_pos hle]
      congr 1
      symm
      refine Finset.card_bij
        (fun w _ =>
          toFinset ((0, 1 + w 0) ::
            addDiff (minRuns 3 ε) (List.ofFn (fun i : Fin M => w i.succ)))) ?_ ?_ ?_
      · intro w hw
        rcases mem_WeakInc.mp hw with ⟨hwm, hws⟩
        have hhead : addDiff (minRuns 1 (false :: ε)) (List.ofFn w) =
            (1 + w 0, 1 + w 0) ::
              addDiff (minRuns 3 ε) (List.ofFn (fun i : Fin M => w i.succ)) := by
          simp [minRuns, addDiff, List.ofFn_succ]
        have hlen_w : (List.ofFn w).length = bdryLen (false :: ε) := by
          rw [List.length_ofFn, hM1]
        obtain ⟨hV1, hpat1, hsum1, _⟩ :=
          addDiff_props (lo := 1) (ε := false :: ε) (ds := List.ofFn w)
            hlen_w (ofFn_pairwise_le hwm)
        rw [hhead] at hV1 hpat1 hsum1
        set L' := addDiff (minRuns 3 ε) (List.ofFn (fun i : Fin M => w i.succ))
        have hV' : ValidFrom ((1 + w 0) + 2) L' := hV1.2.2
        have hpat' : pattern L' = ε := (List.cons.inj hpat1).2
        have hV0 : ValidFrom 0 ((0, 1 + w 0) :: L') := ⟨le_rfl, Nat.zero_le _, hV'⟩
        have hper : perim (toFinset ((0, 1 + w 0) :: L')) = n := by
          rw [perim_toFinset hV0]
          have hne0 : ¬ (0 = 1 + w 0) := by omega
          simp only [runsPerim, hne0, ↓reduceIte, zero_add] at hsum1 ⊢
          rw [he1, List.sum_ofFn, hws] at hsum1
          omega
        have h0 : 0 ∈ toFinset ((0, 1 + w 0) :: L') := by simp [toFinset]
        exact Finset.mem_filter.mpr
          ⟨perim_bounds_elements hper, h0, hper,
            ⟨1 + w 0, L', hV', rfl, by simp, hpat'⟩⟩
      · intro w₁ hw₁ w₂ hw₂ heq
        have hhead : ∀ w : Fin (M + 1) → ℕ,
            addDiff (minRuns 1 (false :: ε)) (List.ofFn w) =
              (1 + w 0, 1 + w 0) ::
                addDiff (minRuns 3 ε) (List.ofFn (fun i : Fin M => w i.succ)) := fun w => by
          simp [minRuns, addDiff, List.ofFn_succ]
        have hlen_w : ∀ w : Fin (M + 1) → ℕ, (List.ofFn w).length = bdryLen (false :: ε) :=
          fun _ => by rw [List.length_ofFn, hM1]
        obtain ⟨hV₁, _, _, hsub₁⟩ :=
          addDiff_props (lo := 1) (ε := false :: ε) (ds := List.ofFn w₁)
            (hlen_w w₁) (ofFn_pairwise_le (mem_WeakInc.mp hw₁).1)
        obtain ⟨hV₂, _, _, hsub₂⟩ :=
          addDiff_props (lo := 1) (ε := false :: ε) (ds := List.ofFn w₂)
            (hlen_w w₂) (ofFn_pairwise_le (mem_WeakInc.mp hw₂).1)
        rw [hhead] at hV₁ hsub₁
        rw [hhead] at hV₂ hsub₂
        have hL0 := toFinset_inj (lo := 0)
          (L₁ := (0, 1 + w₁ 0) :: addDiff (minRuns 3 ε) (List.ofFn (fun i : Fin M => w₁ i.succ)))
          (L₂ := (0, 1 + w₂ 0) :: addDiff (minRuns 3 ε) (List.ofFn (fun i : Fin M => w₂ i.succ)))
          ⟨le_rfl, Nat.zero_le _, hV₁.2.2⟩ ⟨le_rfl, Nat.zero_le _, hV₂.2.2⟩ heq
        rcases List.cons.inj hL0 with ⟨hpair, hL'⟩
        have hb : 1 + w₁ 0 = 1 + w₂ 0 := (Prod.mk.inj hpair).2
        have hL1 : (1 + w₁ 0, 1 + w₁ 0) ::
              addDiff (minRuns 3 ε) (List.ofFn (fun i : Fin M => w₁ i.succ)) =
            (1 + w₂ 0, 1 + w₂ 0) ::
              addDiff (minRuns 3 ε) (List.ofFn (fun i : Fin M => w₂ i.succ)) := by
          rw [hb, hL']
        have hds : List.ofFn w₁ = List.ofFn w₂ := by rw [← hsub₁, ← hsub₂, hL1]
        funext i
        have hi := congrArg (fun l => l[i.val]?) hds
        simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at hi
        exact hi
      · intro S hS
        rcases Finset.mem_filter.mp hS with ⟨_, _, hper, b0, L', hV', rfl, hb0, hpat⟩
        have hb0pos : 1 ≤ b0 := by
          have : 0 < b0 := by simpa using hb0
          omega
        have hV1 : ValidFrom 1 ((b0, b0) :: L') := ⟨hb0pos, le_rfl, hV'⟩
        have hpat1 : pattern ((b0, b0) :: L') = false :: ε := by simp [pattern, hpat]
        obtain ⟨hlen, hpw, _, hsum, hadd⟩ := subDiff_props hV1 hpat1
        let ds := subDiff ((b0, b0) :: L') (minRuns 1 (false :: ε))
        have hlen' : ds.length = M + 1 := by rw [hlen, hM1]
        let w : Fin (M + 1) → ℕ := fun i => ds[i.val]'(by omega)
        have hof : List.ofFn w = ds := by
          apply List.ext_getElem
          · simp [hlen']
          · intro i _ _; simp only [List.getElem_ofFn, w]
        have hwm : Monotone w := by
          intro i j hij
          rw [List.pairwise_iff_getElem] at hpw
          rcases eq_or_lt_of_le hij with rfl | hlt
          · exact le_rfl
          · exact hpw i.val j.val (by omega) (by omega) hlt
        have hws : ∑ i : Fin (M + 1), w i = n - e1 := by
          have h1 : ∑ i : Fin (M + 1), w i = ds.sum := by rw [← hof, List.sum_ofFn]
          have hV0 : ValidFrom 0 ((0, b0) :: L') := ⟨le_rfl, Nat.zero_le _, hV'⟩
          rw [perim_toFinset hV0] at hper
          have hne0 : ¬ (0 = b0) := by omega
          simp only [runsPerim, hne0, ↓reduceIte, zero_add] at hper hsum
          rw [he1] at hsum
          dsimp only [e1, ds] at h1 hsum hper ⊢
          omega
        refine ⟨w, mem_WeakInc.mpr ⟨hwm, hws⟩, ?_⟩
        have hhead : addDiff (minRuns 1 (false :: ε)) (List.ofFn w) =
            (1 + w 0, 1 + w 0) ::
              addDiff (minRuns 3 ε) (List.ofFn (fun i : Fin M => w i.succ)) := by
          simp [minRuns, addDiff, List.ofFn_succ]
        rw [hof, hadd] at hhead
        rcases List.cons.inj hhead with ⟨hpair, htail⟩
        have hb : 1 + w 0 = b0 := (Prod.mk.inj hpair).1.symm
        rw [hb, ← htail]
    · rw [if_neg hle]
      have hempty : ((Finset.range (n + 1)).powerset.filter fun S =>
          0 ∈ S ∧ perim S = n ∧ ∃ b0 L', ValidFrom (b0 + 2) L' ∧
            toFinset ((0, b0) :: L') = S ∧ decide (0 < b0) = true ∧ pattern L' = ε) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro S hS
        rcases Finset.mem_filter.mp hS with ⟨_, _, hper, b0, L', hV', rfl, hb0, hpat⟩
        have hb0pos : 1 ≤ b0 := by
          have : 0 < b0 := by simpa using hb0
          omega
        have hV1 : ValidFrom 1 ((b0, b0) :: L') := ⟨hb0pos, le_rfl, hV'⟩
        have hpat1 : pattern ((b0, b0) :: L') = false :: ε := by simp [pattern, hpat]
        obtain ⟨_, _, _, hsum, _⟩ := subDiff_props hV1 hpat1
        have hV0 : ValidFrom 0 ((0, b0) :: L') := ⟨le_rfl, Nat.zero_le _, hV'⟩
        rw [perim_toFinset hV0] at hper
        have hne0 : ¬ (0 = b0) := by omega
        simp only [runsPerim, hne0, ↓reduceIte, zero_add] at hper hsum
        rw [he1] at hsum
        dsimp only [e1] at hle
        omega
      rw [hempty]; simp

/-! ### Part 6: Summing over patterns via qbin and S(k, a) = 1 -/

private def patFinset (k s : ℕ) : Finset (List Bool) :=
  (Fintype.piFinset fun _ : Fin k => ({false, true} : Finset Bool)).image List.ofFn
    |>.filter fun ε => ε.count true = s

private lemma mem_patFinset {k s : ℕ} {ε : List Bool} :
    ε ∈ patFinset k s ↔ ε.length = k ∧ ε.count true = s := by
  simp only [patFinset, Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨f, _, rfl⟩, hc⟩
    exact ⟨List.length_ofFn, hc⟩
  · rintro ⟨hlen, hc⟩
    refine ⟨⟨fun i => ε[i.val]'(by omega), fun i => by cases ε[i.val]'(by omega) <;> simp, ?_⟩, hc⟩
    apply List.ext_getElem
    · simp [hlen]
    · intro i _ _; simp

private lemma sum_patFinset_minRuns (k : ℕ) : ∀ s : ℕ,
    ∑ ε ∈ patFinset k s, (X : PowerSeries ℤ) ^ (runsPerim (minRuns 1 ε)) =
      (X : PowerSeries ℤ) ^ (k ^ 2 + s * k + s ^ 2) * qbin k s := by
  induction k with
  | zero =>
    intro s
    cases s with
    | zero =>
      have h : patFinset 0 0 = {[]} := by
        ext ε
        simp only [mem_patFinset, Finset.mem_singleton, List.length_eq_zero_iff]
        constructor
        · exact And.left
        · rintro rfl; exact ⟨rfl, rfl⟩
      rw [h, Finset.sum_singleton]
      simp [minRuns, runsPerim, qbin]
    | succ s =>
      have h : patFinset 0 (s + 1) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro ε hε
        rcases mem_patFinset.mp hε with ⟨hl, hc⟩
        have : ε = [] := List.eq_nil_of_length_eq_zero hl
        subst this; simp at hc
      rw [h, Finset.sum_empty, qbin, mul_zero]
  | succ k ih =>
    intro s
    cases s with
    | zero =>
      have hrep : ∀ m : ℕ, (List.replicate m false).count true = 0 := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm => rw [List.replicate_succ]; simpa using ihm
      have h : patFinset (k + 1) 0 = {List.replicate (k + 1) false} := by
        ext ε
        rw [mem_patFinset, Finset.mem_singleton]
        constructor
        · rintro ⟨hl, hc⟩
          rw [List.count_eq_zero] at hc
          apply List.ext_getElem (by simp [hl])
          intro i h1 _
          have hmem : ε[i] ∈ ε := List.getElem_mem h1
          cases h : ε[i]
          · simp
          · rw [← h] at hc; exact absurd hmem hc
        · rintro rfl; exact ⟨List.length_replicate, hrep (k + 1)⟩
      have hfalse : ∀ m : ℕ, runsPerim (minRuns 1 (List.replicate m false)) = m ^ 2 := by
        intro m
        induction m with
        | zero => simp [minRuns, runsPerim]
        | succ m ihm =>
          rw [List.replicate_succ]
          simp only [minRuns, runsPerim, ↓reduceIte]
          have hsh := runsPerim_minRuns_shift 1 2 (List.replicate m false)
          have hbd : bdryLen (List.replicate m false) = m := by
            simp [bdryLen, hrep m]
          rw [hsh, hbd, ihm]; ring
      rw [h, Finset.sum_singleton, hfalse, qbin]
      simp
    | succ s =>
      have hsplit : patFinset (k + 1) (s + 1) =
          (patFinset k (s + 1)).image (false :: ·) ∪
          (patFinset k s).image (true :: ·) := by
        ext ε
        simp only [mem_patFinset, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨hl, hc⟩
          cases ε with
          | nil => simp at hl
          | cons b rest =>
            cases b
            · left; refine ⟨rest, ⟨by simpa using hl, by simpa using hc⟩, rfl⟩
            · right
              refine ⟨rest, ⟨by simpa using hl, ?_⟩, rfl⟩
              simp only [List.count_cons_self] at hc; omega
        · rintro (⟨rest, ⟨hl, hc⟩, rfl⟩ | ⟨rest, ⟨hl, hc⟩, rfl⟩)
          · exact ⟨by simp [hl], by simp [hc]⟩
          · exact ⟨by simp [hl], by simp [hc]⟩
      have hdisj : Disjoint ((patFinset k (s + 1)).image (false :: ·))
          ((patFinset k s).image (true :: ·)) := by
        rw [Finset.disjoint_left]
        intro ε h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
        cases h
      rw [hsplit, Finset.sum_union hdisj,
          Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2),
          Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2)]
      have hf_sum :
          ∑ ε ∈ patFinset k (s + 1), (X : PowerSeries ℤ) ^ (runsPerim (minRuns 1 (false :: ε))) =
          (X : PowerSeries ℤ) ^ (1 + 2 * (k + (s + 1))) *
            ∑ ε ∈ patFinset k (s + 1), (X : PowerSeries ℤ) ^ (runsPerim (minRuns 1 ε)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ε hε => ?_
        rcases mem_patFinset.mp hε with ⟨hl, hc⟩
        have hbd : bdryLen ε = k + (s + 1) := by simp [bdryLen, hl, hc]
        have hsh := runsPerim_minRuns_shift 1 2 ε
        simp only [minRuns, runsPerim, ↓reduceIte]
        rw [hsh, hbd, ← pow_add]
        congr 1; ring
      have ht_sum :
          ∑ ε ∈ patFinset k s, (X : PowerSeries ℤ) ^ (runsPerim (minRuns 1 (true :: ε))) =
          (X : PowerSeries ℤ) ^ (3 + 3 * (k + s)) *
            ∑ ε ∈ patFinset k s, (X : PowerSeries ℤ) ^ (runsPerim (minRuns 1 ε)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ε hε => ?_
        rcases mem_patFinset.mp hε with ⟨hl, hc⟩
        have hbd : bdryLen ε = k + s := by simp [bdryLen, hl, hc]
        have hsh := runsPerim_minRuns_shift 1 3 ε
        have hne : ¬ (1 = 1 + 1) := by omega
        simp only [minRuns, runsPerim, hne, ↓reduceIte]
        rw [hsh, hbd, ← pow_add]
        congr 1; ring
      rw [hf_sum, ht_sum, ih (s + 1), ih s, qbin]
      have hexp1 : 1 + 2 * (k + (s + 1)) + (k ^ 2 + (s + 1) * k + (s + 1) ^ 2) =
          (k + 1) ^ 2 + (s + 1) * (k + 1) + (s + 1) ^ 2 + (s + 1) := by ring
      have hexp2 : 3 + 3 * (k + s) + (k ^ 2 + s * k + s ^ 2) =
          (k + 1) ^ 2 + (s + 1) * (k + 1) + (s + 1) ^ 2 := by ring
      calc (X : PowerSeries ℤ) ^ (1 + 2 * (k + (s + 1))) *
              ((X : PowerSeries ℤ) ^ (k ^ 2 + (s + 1) * k + (s + 1) ^ 2) * qbin k (s + 1)) +
           (X : PowerSeries ℤ) ^ (3 + 3 * (k + s)) *
              ((X : PowerSeries ℤ) ^ (k ^ 2 + s * k + s ^ 2) * qbin k s)
          = (X : PowerSeries ℤ) ^ (1 + 2 * (k + (s + 1)) + (k ^ 2 + (s + 1) * k + (s + 1) ^ 2)) *
              qbin k (s + 1) +
            (X : PowerSeries ℤ) ^ (3 + 3 * (k + s) + (k ^ 2 + s * k + s ^ 2)) * qbin k s := by
              rw [pow_add, pow_add]; ring
        _ = (X : PowerSeries ℤ) ^ ((k + 1) ^ 2 + (s + 1) * (k + 1) + (s + 1) ^ 2) *
              ((X : PowerSeries ℤ) ^ (s + 1) * qbin k (s + 1) + qbin k s) := by
              rw [hexp1, hexp2, pow_add]; ring

private lemma card_no0_runs (k n : ℕ) :
    (((Finset.range (n + 1)).powerset.filter fun S =>
        0 ∉ S ∧ perim S = n ∧
        ∃ L, ValidFrom 1 L ∧ toFinset L = S ∧ L.length = k).card : ℤ) =
      PowerSeries.coeff n ((X : PowerSeries ℤ) ^ (k ^ 2) * invPoch (2 * k)) := by
  have hpart :
      ((Finset.range (n + 1)).powerset.filter fun S =>
        0 ∉ S ∧ perim S = n ∧
        ∃ L, ValidFrom 1 L ∧ toFinset L = S ∧ L.length = k).card =
      ∑ s ∈ Finset.range (k + 1), ∑ ε ∈ patFinset k s,
        ((Finset.range (n + 1)).powerset.filter fun S =>
          0 ∉ S ∧ perim S = n ∧
          ∃ L, ValidFrom 1 L ∧ toFinset L = S ∧ pattern L = ε).card := by
    have hpat_len : ∀ L : List (ℕ × ℕ), (pattern L).length = L.length := by
      intro L; induction L with
      | nil => rfl
      | cons ab r ih => rcases ab with ⟨a, b⟩; simp [pattern, ih]
    have hsum_sig :
        ∑ x ∈ (Finset.range (k + 1)).sigma (patFinset k),
          ((Finset.range (n + 1)).powerset.filter fun S =>
            0 ∉ S ∧ perim S = n ∧
            ∃ L, ValidFrom 1 L ∧ toFinset L = S ∧ pattern L = x.2).card =
        ∑ s ∈ Finset.range (k + 1), ∑ ε ∈ patFinset k s,
          ((Finset.range (n + 1)).powerset.filter fun S =>
            0 ∉ S ∧ perim S = n ∧
            ∃ L, ValidFrom 1 L ∧ toFinset L = S ∧ pattern L = ε).card := by
      rw [Finset.sum_sigma]
    rw [← hsum_sig, ← Finset.card_biUnion]
    · congr 1
      ext S
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_sigma, Finset.mem_range,
        mem_patFinset]
      constructor
      · rintro ⟨hSp, h0, hper, L, hV, hLS, hlen⟩
        refine ⟨⟨(pattern L).count true, pattern L⟩, ⟨?_, hpat_len L ▸ hlen, rfl⟩,
          hSp, h0, hper, L, hV, hLS, rfl⟩
        have hcle : (pattern L).count true ≤ (pattern L).length := List.count_le_length
        rw [hpat_len, hlen] at hcle
        dsimp only; omega
      · rintro ⟨⟨s, ε⟩, ⟨_, hlen, _⟩, hSp, h0, hper, L, hV, hLS, rfl⟩
        exact ⟨hSp, h0, hper, L, hV, hLS, by rw [← hpat_len, hlen]⟩
    · intro x hx y hy hxy
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      rcases (Finset.mem_filter.mp hS1).2.2.2 with ⟨L₁, hV₁, hS₁eq, hp₁⟩
      rcases (Finset.mem_filter.mp hS2).2.2.2 with ⟨L₂, hV₂, hS₂eq, hp₂⟩
      have hL : L₁ = L₂ := toFinset_inj hV₁ hV₂ (hS₁eq.trans hS₂eq.symm)
      have hε : x.2 = y.2 := by rw [← hp₁, hL, hp₂]
      rcases Finset.mem_sigma.mp hx with ⟨_, hx2⟩
      rcases Finset.mem_sigma.mp hy with ⟨_, hy2⟩
      have hs : x.1 = y.1 := by
        rw [← (mem_patFinset.mp hx2).2, ← (mem_patFinset.mp hy2).2, hε]
      exact hxy (Sigma.ext hs (heq_of_eq hε))
  rw [hpart, Nat.cast_sum]
  simp_rw [Nat.cast_sum, card_no0_pattern, ← map_sum]
  congr 1
  calc ∑ s ∈ Finset.range (k + 1), ∑ ε ∈ patFinset k s,
          (X : PowerSeries ℤ) ^ (runsPerim (minRuns 1 ε)) * invPoch (bdryLen ε)
      = ∑ s ∈ Finset.range (k + 1),
          (∑ ε ∈ patFinset k s, (X : PowerSeries ℤ) ^ (runsPerim (minRuns 1 ε))) *
            invPoch (k + s) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ε hε => ?_
        rcases mem_patFinset.mp hε with ⟨hl, hc⟩
        simp [bdryLen, hl, hc]
    _ = (X : PowerSeries ℤ) ^ (k ^ 2) *
        ∑ s ∈ Finset.range (k + 1),
          (X : PowerSeries ℤ) ^ (s * (k + s)) * qbin k s * invPoch (k + s) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [sum_patFinset_minRuns]
        have hexp : k ^ 2 + s * k + s ^ 2 = k ^ 2 + s * (k + s) := by ring
        rw [hexp, pow_add]; ring
    _ = (X : PowerSeries ℤ) ^ (k ^ 2) * invPoch (2 * k) := by
        rw [sum_qbin_invPoch k k, show k + k = 2 * k by omega]

private lemma card_in0_runs (k n : ℕ) :
    (((Finset.range (n + 1)).powerset.filter fun S =>
        0 ∈ S ∧ perim S = n ∧
        ∃ b0 L', ValidFrom (b0 + 2) L' ∧ toFinset ((0, b0) :: L') = S ∧
          L'.length = k).card : ℤ) =
      PowerSeries.coeff n ((X : PowerSeries ℤ) ^ (k ^ 2 + k) * invPoch (2 * k + 1)) := by
  have hpat_len : ∀ L : List (ℕ × ℕ), (pattern L).length = L.length := by
    intro L; induction L with
    | nil => rfl
    | cons ab r ih => rcases ab with ⟨a, b⟩; simp [pattern, ih]
  have hpart :
      ((Finset.range (n + 1)).powerset.filter fun S =>
        0 ∈ S ∧ perim S = n ∧
        ∃ b0 L', ValidFrom (b0 + 2) L' ∧ toFinset ((0, b0) :: L') = S ∧
          L'.length = k).card =
      (∑ s ∈ Finset.range (k + 1), ∑ ε ∈ patFinset k s,
        ((Finset.range (n + 1)).powerset.filter fun S =>
          0 ∈ S ∧ perim S = n ∧
          ∃ b0 L', ValidFrom (b0 + 2) L' ∧ toFinset ((0, b0) :: L') = S ∧
            decide (0 < b0) = false ∧ pattern L' = ε).card) +
      (∑ s ∈ Finset.range (k + 1), ∑ ε ∈ patFinset k s,
        ((Finset.range (n + 1)).powerset.filter fun S =>
          0 ∈ S ∧ perim S = n ∧
          ∃ b0 L', ValidFrom (b0 + 2) L' ∧ toFinset ((0, b0) :: L') = S ∧
            decide (0 < b0) = true ∧ pattern L' = ε).card) := by
    let idxSet := (({false, true} : Finset Bool)).sigma fun _ =>
      (Finset.range (k + 1)).sigma (patFinset k)
    have hsum_idx :
        ∑ x ∈ idxSet,
          ((Finset.range (n + 1)).powerset.filter fun S =>
            0 ∈ S ∧ perim S = n ∧
            ∃ b0 L', ValidFrom (b0 + 2) L' ∧ toFinset ((0, b0) :: L') = S ∧
              decide (0 < b0) = x.1 ∧ pattern L' = x.2.2).card =
        (∑ s ∈ Finset.range (k + 1), ∑ ε ∈ patFinset k s,
          ((Finset.range (n + 1)).powerset.filter fun S =>
            0 ∈ S ∧ perim S = n ∧
            ∃ b0 L', ValidFrom (b0 + 2) L' ∧ toFinset ((0, b0) :: L') = S ∧
              decide (0 < b0) = false ∧ pattern L' = ε).card) +
        (∑ s ∈ Finset.range (k + 1), ∑ ε ∈ patFinset k s,
          ((Finset.range (n + 1)).powerset.filter fun S =>
            0 ∈ S ∧ perim S = n ∧
            ∃ b0 L', ValidFrom (b0 + 2) L' ∧ toFinset ((0, b0) :: L') = S ∧
              decide (0 < b0) = true ∧ pattern L' = ε).card) := by
      simp only [idxSet, Finset.sum_sigma]
      rw [Finset.sum_pair (by decide)]
    rw [← hsum_idx, ← Finset.card_biUnion]
    · congr 1
      ext S
      simp only [Finset.mem_filter, Finset.mem_biUnion, idxSet, Finset.mem_sigma,
        Finset.mem_insert, Finset.mem_singleton, Finset.mem_range, mem_patFinset]
      constructor
      · rintro ⟨hSp, h0, hper, b0, L', hV', hS, hlen⟩
        refine ⟨⟨decide (0 < b0), (pattern L').count true, pattern L'⟩,
          ⟨by cases decide (0 < b0) <;> simp, ?_, hpat_len L' ▸ hlen, rfl⟩,
          hSp, h0, hper, b0, L', hV', hS, rfl, rfl⟩
        have hcle : (pattern L').count true ≤ (pattern L').length := List.count_le_length
        rw [hpat_len, hlen] at hcle
        dsimp only; omega
      · rintro ⟨⟨_, _, _⟩, ⟨_, _, hlen, _⟩, hSp, h0, hper, b0, L', hV', hS, _, rfl⟩
        exact ⟨hSp, h0, hper, b0, L', hV', hS, by rw [← hpat_len, hlen]⟩
    · intro x hx y hy hxy
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      rcases (Finset.mem_filter.mp hS1).2.2.2 with ⟨b1, L1, hV1, hS1e, h1, hp1⟩
      rcases (Finset.mem_filter.mp hS2).2.2.2 with ⟨b2, L2, hV2, hS2e, h2, hp2⟩
      have hL := toFinset_inj (lo := 0) (L₁ := (0, b1) :: L1) (L₂ := (0, b2) :: L2)
        ⟨le_rfl, Nat.zero_le _, hV1⟩ ⟨le_rfl, Nat.zero_le _, hV2⟩ (hS1e.trans hS2e.symm)
      rcases List.cons.inj hL with ⟨hpair, hL'⟩
      have hb : b1 = b2 := (Prod.mk.inj hpair).2
      have hflag : x.1 = y.1 := by rw [← h1, ← h2, hb]
      have hε : x.2.2 = y.2.2 := by rw [← hp1, ← hp2, hL']
      rcases Finset.mem_sigma.mp hx with ⟨_, hx2⟩
      rcases Finset.mem_sigma.mp hy with ⟨_, hy2⟩
      rcases Finset.mem_sigma.mp hx2 with ⟨_, hx3⟩
      rcases Finset.mem_sigma.mp hy2 with ⟨_, hy3⟩
      have hs : x.2.1 = y.2.1 := by
        rw [← (mem_patFinset.mp hx3).2, ← (mem_patFinset.mp hy3).2, hε]
      exact hxy (Sigma.ext hflag (heq_of_eq (Sigma.ext hs (heq_of_eq hε))))
  rw [hpart, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
  simp_rw [Nat.cast_sum, card_in0_pattern, ← map_sum, ← map_add]
  congr 1
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
  have hsumF :
      ∑ s ∈ Finset.range (k + 1), ∑ ε ∈ patFinset k s,
        (X : PowerSeries ℤ) ^ (runsPerim (minRuns 2 ε)) * invPoch (bdryLen ε) =
      ∑ s ∈ Finset.range (k + 1),
        (X : PowerSeries ℤ) ^ (k ^ 2 + k + s * k + s ^ 2) *
          ((X : PowerSeries ℤ) ^ s * qbin k s) * invPoch (k + s) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    have hinner :
        ∑ ε ∈ patFinset k s,
          (X : PowerSeries ℤ) ^ (runsPerim (minRuns 2 ε)) * invPoch (bdryLen ε) =
        (X : PowerSeries ℤ) ^ (k + s) *
          (∑ ε ∈ patFinset k s, (X : PowerSeries ℤ) ^ (runsPerim (minRuns 1 ε))) *
          invPoch (k + s) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ε hε => ?_
      rcases mem_patFinset.mp hε with ⟨hl, hc⟩
      have hbd : bdryLen ε = k + s := by simp [bdryLen, hl, hc]
      have hsh := runsPerim_minRuns_shift 1 1 ε
      rw [hsh, hbd, one_mul, ← pow_add, add_comm (runsPerim (minRuns 1 ε))]
    rw [hinner, sum_patFinset_minRuns]
    have hexp : (k + s) + (k ^ 2 + s * k + s ^ 2) = (k ^ 2 + k + s * k + s ^ 2) + s := by ring
    calc (X : PowerSeries ℤ) ^ (k + s) *
            ((X : PowerSeries ℤ) ^ (k ^ 2 + s * k + s ^ 2) * qbin k s) * invPoch (k + s)
        = (X : PowerSeries ℤ) ^ ((k + s) + (k ^ 2 + s * k + s ^ 2)) * qbin k s *
            invPoch (k + s) := by rw [pow_add]; ring
      _ = _ := by rw [hexp, pow_add]; ring
  have hsumT :
      ∑ s ∈ Finset.range (k + 1), ∑ ε ∈ patFinset k s,
        (X : PowerSeries ℤ) ^ (1 + runsPerim (minRuns 3 ε)) * invPoch (bdryLen ε + 1) =
      ∑ s ∈ Finset.range (k + 1),
        (X : PowerSeries ℤ) ^ (k ^ 2 + k + (s + 1) * k + (s + 1) ^ 2) *
          qbin k s * invPoch (k + (s + 1)) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    have hinner :
        ∑ ε ∈ patFinset k s,
          (X : PowerSeries ℤ) ^ (1 + runsPerim (minRuns 3 ε)) * invPoch (bdryLen ε + 1) =
        (X : PowerSeries ℤ) ^ (1 + 2 * (k + s)) *
          (∑ ε ∈ patFinset k s, (X : PowerSeries ℤ) ^ (runsPerim (minRuns 1 ε))) *
          invPoch (k + (s + 1)) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ε hε => ?_
      rcases mem_patFinset.mp hε with ⟨hl, hc⟩
      have hbd : bdryLen ε = k + s := by simp [bdryLen, hl, hc]
      have hsh := runsPerim_minRuns_shift 1 2 ε
      rw [hsh, hbd, show k + s + 1 = k + (s + 1) by omega, ← pow_add]
      congr 2; ring
    rw [hinner, sum_patFinset_minRuns]
    have hexp : 1 + 2 * (k + s) + (k ^ 2 + s * k + s ^ 2) =
        k ^ 2 + k + (s + 1) * k + (s + 1) ^ 2 := by ring
    calc (X : PowerSeries ℤ) ^ (1 + 2 * (k + s)) *
            ((X : PowerSeries ℤ) ^ (k ^ 2 + s * k + s ^ 2) * qbin k s) * invPoch (k + (s + 1))
        = (X : PowerSeries ℤ) ^ (1 + 2 * (k + s) + (k ^ 2 + s * k + s ^ 2)) *
            qbin k s * invPoch (k + (s + 1)) := by rw [pow_add]; ring
      _ = _ := by rw [hexp]
  rw [hsumF, hsumT]
  have hcomb :
      (∑ s ∈ Finset.range (k + 1),
        (X : PowerSeries ℤ) ^ (k ^ 2 + k + s * k + s ^ 2) *
          ((X : PowerSeries ℤ) ^ s * qbin k s) * invPoch (k + s)) +
      (∑ s ∈ Finset.range (k + 1),
        (X : PowerSeries ℤ) ^ (k ^ 2 + k + (s + 1) * k + (s + 1) ^ 2) *
          qbin k s * invPoch (k + (s + 1))) =
      ∑ s ∈ Finset.range (k + 2),
        (X : PowerSeries ℤ) ^ (k ^ 2 + k + s * k + s ^ 2) *
          qbin (k + 1) s * invPoch (k + s) := by
    rw [Finset.sum_range_succ' (fun s =>
          (X : PowerSeries ℤ) ^ (k ^ 2 + k + s * k + s ^ 2) *
            qbin (k + 1) s * invPoch (k + s)),
        Finset.sum_range_succ' (fun s =>
          (X : PowerSeries ℤ) ^ (k ^ 2 + k + s * k + s ^ 2) *
            ((X : PowerSeries ℤ) ^ s * qbin k s) * invPoch (k + s))]
    have hterm_last :
        (X : PowerSeries ℤ) ^ (k ^ 2 + k + (k + 1) * k + (k + 1) ^ 2) *
          ((X : PowerSeries ℤ) ^ (k + 1) * qbin k (k + 1)) * invPoch (k + (k + 1)) = 0 := by
      rw [qbin_eq_zero_of_lt (Nat.lt_succ_self k)]; ring
    have hF_ext :
        ∑ s ∈ Finset.range k,
          (X : PowerSeries ℤ) ^ (k ^ 2 + k + (s + 1) * k + (s + 1) ^ 2) *
            ((X : PowerSeries ℤ) ^ (s + 1) * qbin k (s + 1)) * invPoch (k + (s + 1)) =
        ∑ s ∈ Finset.range (k + 1),
          (X : PowerSeries ℤ) ^ (k ^ 2 + k + (s + 1) * k + (s + 1) ^ 2) *
            ((X : PowerSeries ℤ) ^ (s + 1) * qbin k (s + 1)) * invPoch (k + (s + 1)) := by
      rw [Finset.sum_range_succ, hterm_last, add_zero]
    rw [hF_ext]
    have h0eq :
        (X : PowerSeries ℤ) ^ (k ^ 2 + k + 0 * k + 0 ^ 2) *
          ((X : PowerSeries ℤ) ^ 0 * qbin k 0) * invPoch (k + 0) =
        (X : PowerSeries ℤ) ^ (k ^ 2 + k + 0 * k + 0 ^ 2) *
          qbin (k + 1) 0 * invPoch (k + 0) := by
      simp [qbin]
    rw [h0eq, add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [qbin]; ring
  rw [hcomb]
  calc ∑ s ∈ Finset.range (k + 2),
          (X : PowerSeries ℤ) ^ (k ^ 2 + k + s * k + s ^ 2) *
            qbin (k + 1) s * invPoch (k + s)
      = (X : PowerSeries ℤ) ^ (k ^ 2 + k) *
        ∑ s ∈ Finset.range (k + 2),
          (X : PowerSeries ℤ) ^ (s * (k + s)) * qbin (k + 1) s * invPoch (k + s) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hexp : k ^ 2 + k + s * k + s ^ 2 = (k ^ 2 + k) + s * (k + s) := by ring
        rw [hexp, pow_add]; ring
    _ = (X : PowerSeries ℤ) ^ (k ^ 2 + k) * invPoch (2 * k + 1) := by
        rw [sum_qbin_invPoch (k + 1) k, show k + (k + 1) = 2 * k + 1 by omega]

private lemma runsPerim_ge_length {lo : ℕ} {L : List (ℕ × ℕ)} (hV : ValidFrom lo L)
    (hlo : 1 ≤ lo) : L.length ≤ runsPerim L := by
  induction L generalizing lo with
  | nil => simp [runsPerim]
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    rcases hV with ⟨hla, hab, hrest⟩
    have hih := ih hrest (by omega)
    simp only [runsPerim, List.length_cons]
    split_ifs <;> omega

private lemma rhs_eq_coeff (n : ℕ) :
    ((A182372 n : ℕ) : ℤ) =
      PowerSeries.coeff n
        (∑ k ∈ Finset.range (n + 1),
          ((X : PowerSeries ℤ) ^ (k ^ 2) * invPoch (2 * k) +
           (X : PowerSeries ℤ) ^ (k ^ 2 + k) * invPoch (2 * k + 1))) := by
  have hsplit :
      A182372 n =
      (∑ k ∈ Finset.range (n + 1),
        ((Finset.range (n + 1)).powerset.filter fun S =>
          0 ∉ S ∧ perim S = n ∧
          ∃ L, ValidFrom 1 L ∧ toFinset L = S ∧ L.length = k).card) +
      (∑ k ∈ Finset.range (n + 1),
        ((Finset.range (n + 1)).powerset.filter fun S =>
          0 ∈ S ∧ perim S = n ∧
          ∃ b0 L', ValidFrom (b0 + 2) L' ∧ toFinset ((0, b0) :: L') = S ∧
            L'.length = k).card) := by
    rw [A182372]
    have h0split :
        ((Finset.range (n + 1)).powerset.filter fun S => perim S = n).card =
        ((Finset.range (n + 1)).powerset.filter fun S => 0 ∉ S ∧ perim S = n).card +
        ((Finset.range (n + 1)).powerset.filter fun S => 0 ∈ S ∧ perim S = n).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext S; simp only [Finset.mem_filter, Finset.mem_union]
        by_cases h0 : 0 ∈ S <;> tauto
      · rw [Finset.disjoint_left]; intro S h1 h2
        exact (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
    rw [h0split]
    congr 1
    · rw [← Finset.card_biUnion]
      · congr 1; ext S
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
        constructor
        · rintro ⟨hSp, h0, hper⟩
          have hge1 : ∀ x ∈ S, 1 ≤ x := fun x hx =>
            Nat.pos_of_ne_zero (fun h => h0 (h ▸ hx))
          obtain ⟨L, hV, hLS⟩ := exists_runs_of_finset S 1 hge1
          have hlen : L.length < n + 1 := by
            have := runsPerim_ge_length hV le_rfl
            rw [← perim_toFinset hV, hLS, hper] at this
            omega
          exact ⟨L.length, hlen, hSp, h0, hper, L, hV, hLS, rfl⟩
        · rintro ⟨_, _, hSp, h0, hper, _⟩; exact ⟨hSp, h0, hper⟩
      · intro k₁ _ k₂ _ hne
        simp only [Function.onFun]
        rw [Finset.disjoint_left]; intro S h1 h2
        rcases (Finset.mem_filter.mp h1).2.2.2 with ⟨L₁, hV₁, hS₁, hl₁⟩
        rcases (Finset.mem_filter.mp h2).2.2.2 with ⟨L₂, hV₂, hS₂, hl₂⟩
        have hL := toFinset_inj hV₁ hV₂ (hS₁.trans hS₂.symm)
        exact hne (by rw [← hl₁, hL, hl₂])
    · rw [← Finset.card_biUnion]
      · congr 1; ext S
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
        constructor
        · rintro ⟨hSp, h0, hper⟩
          obtain ⟨L, hV, hLS⟩ := exists_runs_of_finset S 0 (fun _ _ => Nat.zero_le _)
          cases L with
          | nil => rw [← hLS] at h0; simp [toFinset] at h0
          | cons ab L' =>
            rcases ab with ⟨a, b0⟩
            rcases hV with ⟨_, hab, hV'⟩
            have ha0 : a = 0 := by
              by_contra hne
              have hge := mem_toFinset_ge (lo := a) (L := (a, b0) :: L')
                ⟨le_rfl, hab, hV'⟩ 0 (hLS.symm ▸ h0)
              omega
            subst ha0
            have hlen : L'.length < n + 1 := by
              have hle := runsPerim_ge_length hV' (by omega)
              have hV0 : ValidFrom 0 ((0, b0) :: L') := ⟨le_rfl, Nat.zero_le _, hV'⟩
              have hp := perim_toFinset hV0
              rw [hLS, hper] at hp
              simp only [runsPerim] at hp
              omega
            exact ⟨L'.length, hlen, hSp, h0, hper, b0, L', hV', hLS, rfl⟩
        · rintro ⟨_, _, hSp, h0, hper, _⟩; exact ⟨hSp, h0, hper⟩
      · intro k₁ _ k₂ _ hne
        simp only [Function.onFun]
        rw [Finset.disjoint_left]; intro S h1 h2
        rcases (Finset.mem_filter.mp h1).2.2.2 with ⟨b1, L1, hV1, hS1, hl1⟩
        rcases (Finset.mem_filter.mp h2).2.2.2 with ⟨b2, L2, hV2, hS2, hl2⟩
        have hL := toFinset_inj (lo := 0) (L₁ := (0, b1) :: L1) (L₂ := (0, b2) :: L2)
          ⟨le_rfl, Nat.zero_le _, hV1⟩ ⟨le_rfl, Nat.zero_le _, hV2⟩ (hS1.trans hS2.symm)
        exact hne (by rw [← hl1, (List.cons.inj hL).2, hl2])
  rw [hsplit, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
  simp_rw [card_no0_runs, card_in0_runs, ← map_sum, ← map_add, ← Finset.sum_add_distrib]

end OEISA227135Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a227135.main := by
  intro n
  have h : ((A227134 n + A227135 n : ℕ) : ℤ) = ((A182372 n : ℕ) : ℤ) := by
    rw [OEISA227135Proof.lhs_eq_coeff n, OEISA227135Proof.rhs_eq_coeff n]
  exact_mod_cast h
