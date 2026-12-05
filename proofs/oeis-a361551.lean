import OMAStatements.S_oeis_a361551

open scoped BigOperators

namespace OMA.S_oeis_a361551

/-! ## Module 1: Formal Power Series, Existence of Solutions, and Lagrange Inversion -/

section PowerSeriesLemmas

lemma coeff_mul_range {R : Type*} [Semiring R] (P Q : PowerSeries R) (n : ℕ) :
    (P * Q).coeff n = ∑ i ∈ Finset.range (n + 1), P.coeff i * Q.coeff (n - i) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

lemma coeff_X_pow_mul_self {R : Type*} [CommSemiring R] (P : PowerSeries R) (k j : ℕ) :
    (PowerSeries.X ^ k * P).coeff j = if k ≤ j then P.coeff (j - k) else 0 := by
  rw [PowerSeries.coeff_X_pow_mul']

lemma coeff_X_mul_succ {R : Type*} [CommSemiring R] (P : PowerSeries R) (n : ℕ) :
    (PowerSeries.X * P).coeff (n + 1) = P.coeff n := by
  have h := coeff_X_pow_mul_self P 1 (n + 1)
  simp only [pow_one, show 1 ≤ n + 1 by omega, ↓reduceIte, Nat.add_sub_cancel] at h
  exact h

lemma coeff_derivPS (P : PowerSeries ℚ) (n : ℕ) :
    (derivPS P).coeff n = ((n + 1 : ℕ) : ℚ) * P.coeff (n + 1) := by
  simp [derivPS]

lemma derivPS_add (P Q : PowerSeries ℚ) :
    derivPS (P + Q) = derivPS P + derivPS Q := by
  ext n
  simp [coeff_derivPS, mul_add]

lemma derivPS_sub (P Q : PowerSeries ℚ) :
    derivPS (P - Q) = derivPS P - derivPS Q := by
  ext n
  simp [coeff_derivPS, mul_sub]

lemma derivPS_smul (c : ℚ) (P : PowerSeries ℚ) :
    derivPS (c • P) = c • derivPS P := by
  ext n
  simp [coeff_derivPS]
  ring

lemma derivPS_C (c : ℚ) : derivPS (PowerSeries.C c) = 0 := by
  ext n
  simp [coeff_derivPS]

lemma derivPS_one : derivPS (1 : PowerSeries ℚ) = 0 := by
  ext n
  simp [coeff_derivPS, PowerSeries.coeff_one]

lemma derivPS_X : derivPS (PowerSeries.X : PowerSeries ℚ) = 1 := by
  ext n
  cases n <;> simp [coeff_derivPS, PowerSeries.coeff_X, PowerSeries.coeff_one]

lemma derivPS_mul (P Q : PowerSeries ℚ) :
    derivPS (P * Q) = derivPS P * Q + P * derivPS Q := by
  ext n
  simp only [coeff_derivPS, coeff_mul_range, map_add]
  have hL :
      ((n + 1 : ℕ) : ℚ) * ∑ i ∈ Finset.range (n + 2), P.coeff i * Q.coeff (n + 1 - i) =
        ∑ i ∈ Finset.range (n + 2),
          ((i : ℚ) * P.coeff i * Q.coeff (n + 1 - i) +
            P.coeff i * ((n + 1 - i : ℕ) : ℚ) * Q.coeff (n + 1 - i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hq : ((n + 1 : ℕ) : ℚ) = (i : ℚ) + ((n + 1 - i : ℕ) : ℚ) := by
      exact_mod_cast (Nat.add_sub_of_le hi').symm
    rw [hq]
    ring
  rw [hL, Finset.sum_add_distrib]
  have h1 :
      ∑ i ∈ Finset.range (n + 2), (i : ℚ) * P.coeff i * Q.coeff (n + 1 - i) =
        ∑ i ∈ Finset.range (n + 1), ((i + 1 : ℕ) : ℚ) * P.coeff (i + 1) * Q.coeff (n - i) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Nat.succ_sub_succ]
  have h2 :
      ∑ i ∈ Finset.range (n + 2), P.coeff i * ((n + 1 - i : ℕ) : ℚ) * Q.coeff (n + 1 - i) =
        ∑ i ∈ Finset.range (n + 1), P.coeff i * (((n - i + 1 : ℕ) : ℚ) * Q.coeff (n - i + 1)) := by
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub : n + 1 - i = (n - i) + 1 := by omega
    rw [hsub]
    ring
  rw [h1, h2]

lemma derivPS_pow_succ (P : PowerSeries ℚ) :
    ∀ k : ℕ, derivPS (P ^ (k + 1)) = ((k + 1 : ℕ) : ℚ) • (P ^ k * derivPS P)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, derivPS_mul, derivPS_pow_succ P k]
    have h2 : ((k + 1 + 1 : ℕ) : ℚ) = ((k + 1 : ℕ) : ℚ) + 1 := by push_cast; ring
    have hswap : P ^ k * derivPS P * P = P ^ (k + 1) * derivPS P := by ring
    have hsm :
        (((k + 1 : ℕ) : ℚ) • (P ^ k * derivPS P)) * P =
          ((k + 1 : ℕ) : ℚ) • (P ^ (k + 1) * derivPS P) := by
      rw [smul_mul_assoc, hswap]
    rw [hsm]
    ext n
    simp only [map_add, PowerSeries.coeff_smul, smul_eq_mul]
    rw [h2]
    ring

lemma coeff_pow_eq_zero_of_lt {R : Type*} [Semiring R] {G : PowerSeries R}
    (hG : G.coeff 0 = 0) : ∀ {m n : ℕ}, n < m → (G ^ m).coeff n = 0 := by
  intro m
  induction m with
  | zero => intro n hn; exact (Nat.not_lt_zero _ hn).elim
  | succ m ih =>
    intro n hn
    rw [pow_succ, coeff_mul_range]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rcases eq_or_lt_of_le hi' with rfl | hlt
    · simp only [Nat.sub_self]
      rw [hG, mul_zero]
    · have him : i < m := by omega
      rw [ih him, zero_mul]

lemma coeff_pow_self {R : Type*} [CommSemiring R] {G : PowerSeries R}
    (hG : G.coeff 0 = 0) : ∀ n : ℕ, (G ^ n).coeff n = (G.coeff 1) ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, coeff_mul_range]
    have hsum :
        ∑ i ∈ Finset.range (n + 2), (G ^ n).coeff i * G.coeff (n + 1 - i) =
          ∑ i ∈ Finset.range (n + 2), if i = n then (G ^ n).coeff n * G.coeff 1 else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      split_ifs with h
      · subst h; simp
      · have hi' : i ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rcases lt_or_gt_of_ne h with hlt | hgt
        · rw [coeff_pow_eq_zero_of_lt hG hlt, zero_mul]
        · have hsub : n + 1 - i = 0 := by omega
          rw [hsub, hG, mul_zero]
    rw [hsum, Finset.sum_ite_eq']
    simp [Finset.mem_range, ih]

lemma coeff_pow_congr {R : Type*} [Semiring R] {G₁ G₂ : PowerSeries R} {n : ℕ}
    (h : ∀ k ≤ n, G₁.coeff k = G₂.coeff k) :
    ∀ m : ℕ, (G₁ ^ m).coeff n = (G₂ ^ m).coeff n := by
  intro m
  induction m generalizing n with
  | zero => simp [PowerSeries.coeff_one]
  | succ m ih =>
    simp only [pow_succ, coeff_mul_range]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub : n - i ≤ n := Nat.sub_le n i
    rw [ih (fun k hk => h k (le_trans hk hi')), h (n - i) hsub]

lemma coeff_compPS (F G : PowerSeries ℚ) (n : ℕ) :
    (compPS F G).coeff n = ∑ m ∈ Finset.range (n + 1), F.coeff m * (G ^ m).coeff n := by
  simp [compPS]

lemma coeff_compPS_ge {F G : PowerSeries ℚ} (hG : G.coeff 0 = 0) {n N : ℕ} (hn : n ≤ N) :
    (compPS F G).coeff n = ∑ m ∈ Finset.range (N + 1), F.coeff m * (G ^ m).coeff n := by
  rw [coeff_compPS]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn)) ?_
  intro m _ hm
  have hlt : n < m := by
    have hm' := Finset.mem_range.not.mp hm
    omega
  rw [coeff_pow_eq_zero_of_lt hG hlt, mul_zero]

lemma derivPS_compPS {F G : PowerSeries ℚ} (hG : G.coeff 0 = 0) :
    derivPS (compPS F G) = compPS (derivPS F) G * derivPS G := by
  ext n
  rw [coeff_derivPS, coeff_compPS]
  have hL :
      ((n + 1 : ℕ) : ℚ) * ∑ m ∈ Finset.range (n + 2), F.coeff m * (G ^ m).coeff (n + 1) =
        ∑ m ∈ Finset.range (n + 2), F.coeff m * (derivPS (G ^ m)).coeff n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [coeff_derivPS]
    ring
  rw [hL, Finset.sum_range_succ']
  simp only [pow_zero, derivPS_one, map_zero, mul_zero, add_zero]
  have hshift :
      ∑ k ∈ Finset.range (n + 1), F.coeff (k + 1) * (derivPS (G ^ (k + 1))).coeff n =
        ∑ k ∈ Finset.range (n + 1),
          (derivPS F).coeff k * (G ^ k * derivPS G).coeff n := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [derivPS_pow_succ, PowerSeries.coeff_smul, smul_eq_mul, coeff_derivPS]
    ring
  rw [hshift]
  symm
  rw [coeff_mul_range]
  have hR :
      ∑ i ∈ Finset.range (n + 1),
          (compPS (derivPS F) G).coeff i * (derivPS G).coeff (n - i) =
        ∑ i ∈ Finset.range (n + 1),
          ∑ k ∈ Finset.range (n + 1),
            (derivPS F).coeff k * ((G ^ k).coeff i * (derivPS G).coeff (n - i)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [coeff_compPS_ge hG hi', Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, coeff_mul_range]

end PowerSeriesLemmas

section Existence

noncomputable def bCoeff : ℕ → ℚ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    let B_prev : PowerSeries ℚ :=
      PowerSeries.mk fun k => if k < n + 2 then bCoeff k else 0
    let G_prev : PowerSeries ℚ :=
      PowerSeries.X - PowerSeries.X ^ 5 * derivPS B_prev
    (- ∑ m ∈ (Finset.Ico 1 (n + 2)).attach, bCoeff m.1 * (G_prev ^ m.1).coeff (n + 2))
termination_by n => n
decreasing_by
  · exact Nat.lt_of_le_of_lt (Nat.le_refl _) (by assumption)
  · have hm := Finset.mem_Ico.mp m.2
    omega

lemma bCoeff_zero : bCoeff 0 = 0 := by rw [bCoeff]
lemma bCoeff_one : bCoeff 1 = 1 := by rw [bCoeff]
lemma bCoeff_succ_succ (n : ℕ) :
    bCoeff (n + 2) =
      let B_prev : PowerSeries ℚ := PowerSeries.mk fun k => if k < n + 2 then bCoeff k else 0
      let G_prev : PowerSeries ℚ := PowerSeries.X - PowerSeries.X ^ 5 * derivPS B_prev
      (- ∑ m ∈ Finset.Ico 1 (n + 2), bCoeff m * (G_prev ^ m).coeff (n + 2)) := by
  rw [bCoeff]
  simp only
  congr 1
  exact Finset.sum_attach (Finset.Ico 1 (n + 2)) fun m =>
    bCoeff m *
      ((PowerSeries.X -
        PowerSeries.X ^ 5 * derivPS (PowerSeries.mk fun k => if k < n + 2 then bCoeff k else 0)) ^
          m).coeff (n + 2)

theorem exists_isSol : ∃ A B : PowerSeries ℚ, IsSol A B := by
  let B : PowerSeries ℚ := PowerSeries.mk bCoeff
  let A : PowerSeries ℚ := derivPS B
  let G : PowerSeries ℚ := PowerSeries.X - PowerSeries.X ^ 5 * A
  refine ⟨A, B, ?_, ?_, rfl, ?_⟩
  · simp [B, bCoeff_zero]
  · simp [B, bCoeff_one]
  · have hG0 : G.coeff 0 = 0 := by
      simp [G]
    have hG1 : G.coeff 1 = 1 := by
      simp only [G, map_sub, PowerSeries.coeff_X, coeff_X_pow_mul_self]
      norm_num
    ext k
    rcases k with _ | _ | n
    · simp [compPS, B, bCoeff_zero]
    · simp only [compPS, PowerSeries.coeff_mk, PowerSeries.coeff_X]
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [B, PowerSeries.coeff_mk, bCoeff_zero, pow_zero, zero_mul, bCoeff_one, pow_one,
        one_mul, zero_add, map_sub, PowerSeries.coeff_X]
      rw [coeff_X_pow_mul_self]
      simp
    · have hX : (PowerSeries.X : PowerSeries ℚ).coeff (n + 2) = 0 := by
        simp [PowerSeries.coeff_X]
      rw [hX, coeff_compPS]
      let B_prev : PowerSeries ℚ :=
        PowerSeries.mk fun j => if j < n + 2 then bCoeff j else 0
      let G_prev : PowerSeries ℚ :=
        PowerSeries.X - PowerSeries.X ^ 5 * derivPS B_prev
      have hcongr : ∀ j ≤ n + 2, G.coeff j = G_prev.coeff j := by
        intro j hj
        simp only [G, G_prev, map_sub]
        congr 1
        rw [coeff_X_pow_mul_self, coeff_X_pow_mul_self]
        split_ifs with hj5
        · simp only [A, coeff_derivPS, B, B_prev, PowerSeries.coeff_mk]
          have hlt : j - 5 + 1 < n + 2 := by omega
          simp [hlt]
        · rfl
      rw [Finset.sum_range_succ, coeff_pow_self hG0, hG1, one_pow, mul_one,
        Finset.sum_range_succ']
      simp only [B, PowerSeries.coeff_mk, bCoeff_zero, zero_mul, add_zero]
      have hIco :
          ∑ x ∈ Finset.range (n + 1), bCoeff (x + 1) * (G ^ (x + 1)).coeff (n + 2) =
            ∑ m ∈ Finset.Ico 1 (n + 2), bCoeff m * (G_prev ^ m).coeff (n + 2) := by
        rw [Finset.sum_Ico_eq_sum_range, show n + 2 - 1 = n + 1 by omega]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [add_comm 1 x, coeff_pow_congr hcongr]
      rw [hIco, bCoeff_succ_succ n]
      ring

end Existence

section LagrangeInversion

noncomputable def invHPow (A : PowerSeries ℚ) (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    ∑ j ∈ Finset.range (n + 1),
      (Nat.choose (k - 1 + j) j : ℚ) * ((PowerSeries.X ^ 4 * A) ^ j).coeff n

lemma invHPow_one_mul (A : PowerSeries ℚ) :
    invHPow A 1 * (1 - PowerSeries.X ^ 4 * A) = 1 := by
  let U : PowerSeries ℚ := PowerSeries.X ^ 4 * A
  have hU0 : U.coeff 0 = 0 := by simp [U, coeff_X_pow_mul_self]
  ext n
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_one]
  have h1 : (invHPow A 1).coeff n = ∑ j ∈ Finset.range (n + 1), (U ^ j).coeff n := by
    simp [invHPow, U]
  have h2 :
      (invHPow A 1 * U).coeff n =
        ∑ j ∈ Finset.range (n + 1), (U ^ (j + 1)).coeff n := by
    rw [coeff_mul_range]
    have hL :
        ∑ i ∈ Finset.range (n + 1), (invHPow A 1).coeff i * U.coeff (n - i) =
          ∑ i ∈ Finset.range (n + 1),
            ∑ j ∈ Finset.range (n + 1), (U ^ j).coeff i * U.coeff (n - i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp only [invHPow, PowerSeries.coeff_mk, Nat.sub_self, zero_add, Nat.choose_self,
        Nat.cast_one, one_mul, U]
      rw [Finset.sum_mul]
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hi')) ?_
      intro j _ hj
      have hj' : i < j := by
        have := Finset.mem_range.not.mp hj
        omega
      rw [coeff_pow_eq_zero_of_lt hU0 hj', zero_mul]
    rw [hL, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ, coeff_mul_range]
  rw [h1, h2]
  cases n with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero,
      PowerSeries.coeff_one, ↓reduceIte, sub_eq_self]
    rw [pow_one]
    exact hU0
  | succ n =>
    rw [Finset.sum_range_succ' (fun j => (U ^ j).coeff (n + 1)) (n + 1),
      Finset.sum_range_succ (fun j => (U ^ (j + 1)).coeff (n + 1)) (n + 1)]
    have h0 : ((U ^ (n + 1 + 1)).coeff (n + 1)) = 0 := coeff_pow_eq_zero_of_lt hU0 (by omega)
    rw [h0]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, pow_zero,
      PowerSeries.coeff_one, add_zero]
    ring

lemma invHPow_succ_mul (A : PowerSeries ℚ) (k : ℕ) (hk : 1 ≤ k) :
    invHPow A (k + 1) * (1 - PowerSeries.X ^ 4 * A) = invHPow A k := by
  let U : PowerSeries ℚ := PowerSeries.X ^ 4 * A
  have hU0 : U.coeff 0 = 0 := by simp [U, coeff_X_pow_mul_self]
  ext n
  rw [mul_sub, mul_one, map_sub]
  have h1 :
      (invHPow A (k + 1)).coeff n =
        ∑ j ∈ Finset.range (n + 1), (Nat.choose (k + j) j : ℚ) * (U ^ j).coeff n := by
    simp [invHPow, U]
  have h2 :
      (invHPow A (k + 1) * U).coeff n =
        ∑ j ∈ Finset.range (n + 1), (Nat.choose (k + j) j : ℚ) * (U ^ (j + 1)).coeff n := by
    rw [coeff_mul_range]
    have hL :
        ∑ i ∈ Finset.range (n + 1), (invHPow A (k + 1)).coeff i * U.coeff (n - i) =
          ∑ i ∈ Finset.range (n + 1),
            ∑ j ∈ Finset.range (n + 1),
              (Nat.choose (k + j) j : ℚ) * ((U ^ j).coeff i * U.coeff (n - i)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp only [invHPow, PowerSeries.coeff_mk, Nat.add_sub_cancel, U]
      rw [Finset.sum_mul]
      have hsub :
          ∑ j ∈ Finset.range (i + 1),
              (Nat.choose (k + j) j : ℚ) * (U ^ j).coeff i * U.coeff (n - i) =
            ∑ j ∈ Finset.range (n + 1),
              (Nat.choose (k + j) j : ℚ) * (U ^ j).coeff i * U.coeff (n - i) := by
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hi')) ?_
        intro j _ hj
        have hj' : i < j := by
          have := Finset.mem_range.not.mp hj
          omega
        rw [coeff_pow_eq_zero_of_lt hU0 hj', mul_zero, zero_mul]
      rw [hsub]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hL, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, pow_succ, coeff_mul_range]
  have h3 :
      (invHPow A k).coeff n =
        ∑ j ∈ Finset.range (n + 1), (Nat.choose (k - 1 + j) j : ℚ) * (U ^ j).coeff n := by
    simp [invHPow, U]
  rw [h1, h2, h3]
  cases n with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, pow_one,
      PowerSeries.coeff_one, ↓reduceIte, mul_one, Nat.choose_zero_right, Nat.cast_one]
    rw [hU0]
    ring
  | succ n =>
    rw [Finset.sum_range_succ' (fun j => (Nat.choose (k + j) j : ℚ) * (U ^ j).coeff (n + 1)),
      Finset.sum_range_succ (fun j => (Nat.choose (k + j) j : ℚ) * (U ^ (j + 1)).coeff (n + 1))]
    have h0 : ((U ^ (n + 1 + 1)).coeff (n + 1)) = 0 := coeff_pow_eq_zero_of_lt hU0 (by omega)
    rw [h0, mul_zero, add_zero]
    rw [Finset.sum_range_succ' (fun j => (Nat.choose (k - 1 + j) j : ℚ) * (U ^ j).coeff (n + 1))]
    simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero]
    have hmatch :
        ∑ j ∈ Finset.range (n + 1), (Nat.choose (k + (j + 1)) (j + 1) : ℚ) * (U ^ (j + 1)).coeff (n + 1) -
          ∑ j ∈ Finset.range (n + 1), (Nat.choose (k + j) j : ℚ) * (U ^ (j + 1)).coeff (n + 1) =
        ∑ j ∈ Finset.range (n + 1),
          (Nat.choose (k - 1 + (j + 1)) (j + 1) : ℚ) * (U ^ (j + 1)).coeff (n + 1) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hpas : Nat.choose (k + (j + 1)) (j + 1) =
          Nat.choose (k - 1 + (j + 1)) (j + 1) + Nat.choose (k + j) j := by
        have hk1 : k + (j + 1) = (k - 1 + (j + 1)) + 1 := by omega
        have hj1 : k - 1 + (j + 1) = k + j := by omega
        rw [hk1, Nat.choose_succ_succ, hj1]
        ring
      have hpasq : (Nat.choose (k + (j + 1)) (j + 1) : ℚ) =
          (Nat.choose (k - 1 + (j + 1)) (j + 1) : ℚ) + (Nat.choose (k + j) j : ℚ) := by
        exact_mod_cast hpas
      rw [hpasq]
      ring
    linarith

lemma invHPow_eq_pow (A : PowerSeries ℚ) :
    ∀ k : ℕ, 1 ≤ k → invHPow A k = (invHPow A 1) ^ k
  | 0, hk => by omega
  | 1, _ => by simp
  | k + 2, _ => by
    let H : PowerSeries ℚ := 1 - PowerSeries.X ^ 4 * A
    have hmul : invHPow A (k + 2) * H = (invHPow A 1) ^ (k + 1) := by
      rw [invHPow_succ_mul A (k + 1) (by omega), invHPow_eq_pow A (k + 1) (by omega)]
    have hR : invHPow A 1 * H = 1 := invHPow_one_mul A
    calc
      invHPow A (k + 2) = invHPow A (k + 2) * (invHPow A 1 * H) := by rw [hR, mul_one]
      _ = (invHPow A (k + 2) * H) * invHPow A 1 := by ring
      _ = (invHPow A 1) ^ (k + 1) * invHPow A 1 := by rw [hmul]
      _ = (invHPow A 1) ^ (k + 2) := by rw [← pow_succ]

lemma residue_G_invHPow (A : PowerSeries ℚ) (j : ℕ) :
    let H := 1 - PowerSeries.X ^ 4 * A
    let G := PowerSeries.X * H
    let R := invHPow A 1
    (derivPS G * R ^ (j + 1)).coeff j = if j = 0 then 1 else 0 := by
  intro H G R
  have hHR : H * R = 1 := by rw [mul_comm]; exact invHPow_one_mul A
  have hdR : derivPS R * H + R * derivPS H = 0 := by
    rw [← derivPS_mul, invHPow_one_mul A, derivPS_one]
  have hdG : derivPS G = H + PowerSeries.X * derivPS H := by
    simp only [G]
    rw [derivPS_mul, derivPS_X, one_mul]
  cases j with
  | zero =>
    simp only [zero_add, pow_one, ↓reduceIte]
    rw [hdG, add_mul, map_add, hHR, PowerSeries.coeff_one]
    have hX : (PowerSeries.X * derivPS H * R).coeff 0 = 0 := by
      rw [mul_assoc, ← pow_one (PowerSeries.X : PowerSeries ℚ), coeff_X_pow_mul_self]
      simp
    simp [hX]
  | succ j =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hj : ((j + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    apply mul_left_cancel₀ hj
    rw [mul_zero]
    have hdR2 : derivPS R = - (R ^ 2 * derivPS H) := by
      calc
        derivPS R = derivPS R * (H * R) := by rw [hHR, mul_one]
        _ = (derivPS R * H) * R := by ring
        _ = (- (R * derivPS H)) * R := by rw [eq_neg_of_add_eq_zero_left hdR]
        _ = - (R ^ 2 * derivPS H) := by ring
    have hpow :
        derivPS (R ^ (j + 1)) = - (((j + 1 : ℕ) : ℚ) • (R ^ (j + 2) * derivPS H)) := by
      rw [derivPS_pow_succ, hdR2]
      have hring : R ^ j * -(R ^ 2 * derivPS H) = -(R ^ (j + 2) * derivPS H) := by ring
      rw [hring, smul_neg]
    have hid :
        ((j + 1 : ℕ) : ℚ) • (derivPS G * R ^ (j + 1 + 1)) =
          ((j + 1 : ℕ) : ℚ) • R ^ (j + 1) - PowerSeries.X * derivPS (R ^ (j + 1)) := by
      rw [hdG, add_mul, show H * R ^ (j + 1 + 1) = (H * R) * R ^ (j + 1) by ring, hHR, one_mul]
      rw [hpow, mul_neg, sub_neg_eq_add, smul_add, mul_smul_comm]
      rw [show j + 1 + 1 = j + 2 by omega]
      rw [show PowerSeries.X * derivPS H * R ^ (j + 2) = PowerSeries.X * (R ^ (j + 2) * derivPS H) by ring]
    have hid_coeff := congrArg (fun P : PowerSeries ℚ => P.coeff (j + 1)) hid
    simp only [PowerSeries.coeff_smul, smul_eq_mul, map_sub] at hid_coeff
    rw [coeff_X_mul_succ, coeff_derivPS] at hid_coeff
    linarith

lemma lagrange_coeff_A {A B : PowerSeries ℚ} (hsol : IsSol A B) (m : ℕ) :
    A.coeff m =
      ∑ j ∈ Finset.range (m + 1),
        (Nat.choose (m + j) j : ℚ) * ((PowerSeries.X ^ 4 * A) ^ j).coeff m := by
  rcases hsol with ⟨_, _, rfl, hcomp⟩
  let H : PowerSeries ℚ := 1 - PowerSeries.X ^ 4 * derivPS B
  let G : PowerSeries ℚ := PowerSeries.X * H
  let R : PowerSeries ℚ := invHPow (derivPS B) 1
  have hGeq : PowerSeries.X - PowerSeries.X ^ 5 * derivPS B = G := by
    simp only [G, H]; ring
  rw [hGeq] at hcomp
  have hG0 : G.coeff 0 = 0 := by
    simp [G, ← hGeq]
  have hderiv : compPS (derivPS B) G * derivPS G = 1 := by
    rw [← derivPS_compPS hG0, hcomp, derivPS_X]
  have hmulR : compPS (derivPS B) G * (derivPS G * R ^ (m + 1)) = R ^ (m + 1) := by
    rw [← mul_assoc, hderiv, one_mul]
  have hcoeff := congrArg (fun P : PowerSeries ℚ => P.coeff m) hmulR
  have hR : (R ^ (m + 1)).coeff m =
      ∑ j ∈ Finset.range (m + 1),
        (Nat.choose (m + j) j : ℚ) * ((PowerSeries.X ^ 4 * derivPS B) ^ j).coeff m := by
    rw [← invHPow_eq_pow (derivPS B) (m + 1) (by omega)]
    simp [invHPow]
  rw [hR] at hcoeff
  rw [← hcoeff]
  rw [coeff_mul_range]
  have hL :
      ∑ i ∈ Finset.range (m + 1),
          (compPS (derivPS B) G).coeff i * (derivPS G * R ^ (m + 1)).coeff (m - i) =
        ∑ i ∈ Finset.range (m + 1),
          ∑ k ∈ Finset.range (m + 1),
            (derivPS B).coeff k * ((G ^ k).coeff i * (derivPS G * R ^ (m + 1)).coeff (m - i)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [coeff_compPS_ge hG0 hi', Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hL, Finset.sum_comm]
  have hterm :
      ∑ k ∈ Finset.range (m + 1),
          ∑ i ∈ Finset.range (m + 1),
            (derivPS B).coeff k * ((G ^ k).coeff i * (derivPS G * R ^ (m + 1)).coeff (m - i)) =
        ∑ k ∈ Finset.range (m + 1),
          if k = m then (derivPS B).coeff m else 0 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← Finset.mul_sum, ← coeff_mul_range]
    have hpowG : G ^ k * (derivPS G * R ^ (m + 1)) =
        PowerSeries.X ^ k * (H ^ k * derivPS G * R ^ (m + 1)) := by
      simp only [G, mul_pow]; ring
    rw [hpowG, coeff_X_pow_mul_self, if_pos hk']
    have hHR : H * R = 1 := by rw [mul_comm]; exact invHPow_one_mul (derivPS B)
    have hRpow : R ^ (m + 1) = R ^ k * R ^ (m - k + 1) := by
      rw [← pow_add, show k + (m - k + 1) = m + 1 by omega]
    have hcancel : H ^ k * derivPS G * R ^ (m + 1) = derivPS G * R ^ (m - k + 1) := by
      rw [hRpow]
      calc
        H ^ k * derivPS G * (R ^ k * R ^ (m - k + 1)) =
            (H * R) ^ k * (derivPS G * R ^ (m - k + 1)) := by rw [mul_pow]; ring
        _ = derivPS G * R ^ (m - k + 1) := by rw [hHR, one_pow, one_mul]
    rw [hcancel, residue_G_invHPow (derivPS B) (m - k)]
    split_ifs with hmk hkm
    · subst hkm; simp
    · omega
    · omega
    · simp
  rw [hterm, Finset.sum_ite_eq']
  simp [Finset.mem_range]

lemma coeff_A_eq_zero_of_not_dvd {A B : PowerSeries ℚ} (hsol : IsSol A B) :
    ∀ m : ℕ, ¬ (4 ∣ m) → A.coeff m = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hnd
    rw [lagrange_coeff_A hsol m]
    refine Finset.sum_eq_zero fun j hj => ?_
    rcases eq_or_ne j 0 with rfl | hj0
    · simp only [add_zero, pow_zero, PowerSeries.coeff_one]
      split_ifs with hm0
      · subst hm0; exact (hnd ⟨0, by ring⟩).elim
      · simp
    · have hpow : ((PowerSeries.X ^ 4 * A) ^ j).coeff m =
          if 4 * j ≤ m then (A ^ j).coeff (m - 4 * j) else 0 := by
        rw [mul_pow, ← pow_mul, coeff_X_pow_mul_self]
      rw [hpow]
      split_ifs with h4j
      · have hnd' : ¬ (4 ∣ (m - 4 * j)) := by
          intro hd
          apply hnd
          rcases hd with ⟨q, hq⟩
          exact ⟨j + q, by omega⟩
        have hlt : m - 4 * j < m := by omega
        have hzero : ∀ r < m, ¬ (4 ∣ r) → (A ^ j).coeff r = 0 := by
          clear hlt hnd' h4j hj hj0 hnd hpow
          intro r
          induction j generalizing r with
          | zero =>
            intro _ hr
            rw [pow_zero, PowerSeries.coeff_one]
            split_ifs with hr0
            · subst hr0; exact (hr ⟨0, by ring⟩).elim
            · rfl
          | succ k ihk =>
            intro hr hnd_r
            rw [pow_succ, coeff_mul_range]
            refine Finset.sum_eq_zero fun i hi => ?_
            have hi' : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            by_cases h4i : 4 ∣ i
            · have hnd_ri : ¬ (4 ∣ (r - i)) := by
                intro hd; apply hnd_r
                rcases h4i with ⟨q1, rfl⟩; rcases hd with ⟨q2, hq2⟩
                exact ⟨q1 + q2, by omega⟩
              rw [ih (r - i) (by omega) hnd_ri, mul_zero]
            · rw [ihk i (by omega) h4i, zero_mul]
        rw [hzero (m - 4 * j) hlt hnd', mul_zero]
      · simp

noncomputable def aSeq (A : PowerSeries ℚ) (n : ℕ) : ℝ :=
  ((A.coeff (4 * n) : ℚ) : ℝ)

noncomputable def Fps (A : PowerSeries ℚ) : PowerSeries ℝ :=
  PowerSeries.mk (aSeq A)

lemma coeff_pow_A_eq_Fps {A B : PowerSeries ℚ} (hsol : IsSol A B) :
    ∀ j r : ℕ, ((A ^ j).coeff (4 * r) : ℝ) = ((Fps A ^ j).coeff r) := by
  intro j
  induction j with
  | zero =>
    intro r
    cases r <;> simp [PowerSeries.coeff_one]
  | succ j ih =>
    intro r
    rw [pow_succ, pow_succ, coeff_mul_range, coeff_mul_range]
    push_cast
    have hsplit :
        ∑ i ∈ Finset.range (4 * r + 1), ((A ^ j).coeff i : ℝ) * (A.coeff (4 * r - i) : ℝ) =
          ∑ t ∈ Finset.range (r + 1),
            ((A ^ j).coeff (4 * t) : ℝ) * (A.coeff (4 * (r - t)) : ℝ) := by
      have hinj :
          ∑ t ∈ Finset.range (r + 1),
              ((A ^ j).coeff (4 * t) : ℝ) * (A.coeff (4 * (r - t)) : ℝ) =
            ∑ i ∈ (Finset.range (r + 1)).image (4 * ·),
              ((A ^ j).coeff i : ℝ) * (A.coeff (4 * r - i) : ℝ) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun t _ => ?_
          rw [show 4 * r - 4 * t = 4 * (r - t) by omega]
        · intro x _ y _ hxy; simp only at hxy; omega
      rw [hinj]
      symm
      refine Finset.sum_subset (Finset.image_subset_iff.mpr fun t ht => ?_) ?_
      · simp only [Finset.mem_range] at ht ⊢; omega
      · intro i hi hni
        have hi' : i ≤ 4 * r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hnd : ¬ (4 ∣ i) := by
          intro ⟨t, ht⟩
          apply hni
          exact Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), ht.symm⟩
        have hnd' : ¬ (4 ∣ (4 * r - i)) := by
          intro ⟨q, hq⟩
          apply hnd
          exact ⟨r - q, by omega⟩
        rw [coeff_A_eq_zero_of_not_dvd hsol (4 * r - i) hnd']
        simp
    rw [hsplit]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [ih t]
    simp [Fps, aSeq]

lemma aSeq_zero {A B : PowerSeries ℚ} (hsol : IsSol A B) : aSeq A 0 = 1 := by
  rcases hsol with ⟨_, hB1, rfl, _⟩
  simp [aSeq, coeff_derivPS, hB1]

lemma aSeq_rec {A B : PowerSeries ℚ} (hsol : IsSol A B) {n : ℕ} (hn : 1 ≤ n) :
    aSeq A n =
      ∑ j ∈ Finset.Icc 1 n,
        (Nat.choose (4 * n + j) j : ℝ) * ((Fps A) ^ j).coeff (n - j) := by
  have hlag := lagrange_coeff_A hsol (4 * n)
  have ha : aSeq A n =
      ∑ j ∈ Finset.range (4 * n + 1),
        (Nat.choose (4 * n + j) j : ℝ) * (((PowerSeries.X ^ 4 * A) ^ j).coeff (4 * n) : ℝ) := by
    simp only [aSeq, hlag]
    push_cast
    rfl
  rw [ha]
  have hzero :
      ∑ j ∈ Finset.range (4 * n + 1),
          (Nat.choose (4 * n + j) j : ℝ) * (((PowerSeries.X ^ 4 * A) ^ j).coeff (4 * n) : ℝ) =
        ∑ j ∈ Finset.Icc 1 n,
          (Nat.choose (4 * n + j) j : ℝ) * ((Fps A ^ j).coeff (n - j)) := by
    have hsub : Finset.Icc 1 n ⊆ Finset.range (4 * n + 1) := by
      intro j hj
      simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢
      omega
    symm
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_Icc.mp hj
      rw [mul_pow, ← pow_mul, coeff_X_pow_mul_self, if_pos (by omega),
        show 4 * n - 4 * j = 4 * (n - j) by omega, coeff_pow_A_eq_Fps hsol]
    · intro j hj hnj
      simp only [Finset.mem_range, Finset.mem_Icc, not_and, not_le] at hj hnj
      rcases eq_or_ne j 0 with rfl | hj0
      · simp [PowerSeries.coeff_one, show 4 * n ≠ 0 by omega]
      · have hgt : n < j := hnj (Nat.one_le_iff_ne_zero.mpr hj0)
        rw [mul_pow, ← pow_mul, coeff_X_pow_mul_self, if_neg (by omega)]
        simp
  exact hzero

lemma aSeq_pos {A B : PowerSeries ℚ} (hsol : IsSol A B) : ∀ n : ℕ, 0 < aSeq A n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [aSeq_zero hsol]; norm_num
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      rw [aSeq_rec hsol hn1]
      have hnonneg : ∀ k m : ℕ, m < n → 0 ≤ (Fps A ^ k).coeff m := by
        intro k
        induction k with
        | zero => intro m _; simp [PowerSeries.coeff_one]; split_ifs <;> norm_num
        | succ k ihk =>
          intro m hm
          rw [pow_succ, coeff_mul_range]
          refine Finset.sum_nonneg fun i hi => ?_
          have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have h1 : 0 ≤ (Fps A ^ k).coeff i := ihk i (by omega)
          have h2 : 0 ≤ (Fps A).coeff (m - i) := by
            simp only [Fps, PowerSeries.coeff_mk]
            exact le_of_lt (ih (m - i) (by omega))
          exact mul_nonneg h1 h2
      have hterm1 :
          (Nat.choose (4 * n + 1) 1 : ℝ) * (Fps A ^ 1).coeff (n - 1) ≤
            ∑ j ∈ Finset.Icc 1 n, (Nat.choose (4 * n + j) j : ℝ) * (Fps A ^ j).coeff (n - j) := by
        refine Finset.single_le_sum (f := fun j => (Nat.choose (4 * n + j) j : ℝ) * (Fps A ^ j).coeff (n - j))
          (fun j hj => ?_) (Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩)
        have hj' := Finset.mem_Icc.mp hj
        exact mul_nonneg (Nat.cast_nonneg _) (hnonneg j (n - j) (by omega))
      have hpos1 : 0 < (Nat.choose (4 * n + 1) 1 : ℝ) * (Fps A ^ 1).coeff (n - 1) := by
        rw [pow_one]
        simp only [Fps, PowerSeries.coeff_mk, Nat.choose_one_right]
        exact mul_pos (by positivity) (ih (n - 1) (by omega))
      exact lt_of_lt_of_le hpos1 hterm1

end LagrangeInversion

/-! ## Module 2: Lambert W Bounds, Exponential Moments, and Product Estimates -/

section AnalyticHelpers

lemma abs_exp_sub_taylor_le (x : ℝ) (hx : |x| ≤ 1) (n : ℕ) (hn : 0 < n) :
    |Real.exp x - ∑ m ∈ Finset.range n, x ^ m / (m.factorial : ℝ)| ≤
      |x| ^ n * ((n + 1 : ℝ) / ((n.factorial : ℝ) * (n : ℝ))) := by
  have hb := Real.exp_bound hx hn
  simpa [Nat.cast_succ] using hb

lemma w_pos {w : ℝ} (hw : w * Real.exp w = 1) : 0 < w := by
  by_contra hle
  push Not at hle
  have h1 : w * Real.exp w ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt (Real.exp_pos w))
  linarith

lemma w_bounds {w : ℝ} (hw : w * Real.exp w = 1) :
    (567 : ℝ) / 1000 < w ∧ w < 568 / 1000 := by
  have hw_pos : 0 < w := w_pos hw
  have hlo : (567 : ℝ) / 1000 * Real.exp (567 / 1000) < 1 := by
    have hb := Real.exp_bound (x := (567 : ℝ) / 1000) (by norm_num) (n := 6) (by omega)
    have hexp : Real.exp ((567 : ℝ) / 1000) ≤
        (∑ m ∈ Finset.range 6, ((567 : ℝ) / 1000) ^ m / (m.factorial : ℝ)) +
          |((567 : ℝ) / 1000)| ^ 6 * ((6 + 1 : ℝ) / ((Nat.factorial 6 : ℝ) * 6)) := by
      have h1 := (abs_sub_le_iff.mp hb).1
      norm_num [Nat.factorial] at h1 ⊢
      linarith
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hexp
    norm_num [Nat.factorial] at hexp
    nlinarith
  have hhi : (1 : ℝ) < (568 : ℝ) / 1000 * Real.exp (568 / 1000) := by
    have hb := Real.exp_bound (x := (568 : ℝ) / 1000) (by norm_num) (n := 6) (by omega)
    have hexp :
        (∑ m ∈ Finset.range 6, ((568 : ℝ) / 1000) ^ m / (m.factorial : ℝ)) -
            |((568 : ℝ) / 1000)| ^ 6 * ((6 + 1 : ℝ) / ((Nat.factorial 6 : ℝ) * 6)) ≤
          Real.exp ((568 : ℝ) / 1000) := by
      have h2 := (abs_sub_le_iff.mp hb).2
      norm_num [Nat.factorial] at h2 ⊢
      linarith
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hexp
    norm_num [Nat.factorial] at hexp
    nlinarith
  constructor
  · by_contra h
    push Not at h
    have hexp : Real.exp w ≤ Real.exp (567 / 1000) := Real.exp_le_exp.mpr h
    have hmul : w * Real.exp w ≤ (567 : ℝ) / 1000 * Real.exp (567 / 1000) :=
      mul_le_mul h hexp (le_of_lt (Real.exp_pos w)) (by norm_num)
    linarith
  · by_contra h
    push Not at h
    have hexp : Real.exp (568 / 1000) ≤ Real.exp w := Real.exp_le_exp.mpr h
    have hmul : (568 : ℝ) / 1000 * Real.exp (568 / 1000) ≤ w * Real.exp w :=
      mul_le_mul h hexp (le_of_lt (Real.exp_pos _)) (le_of_lt hw_pos)
    linarith

lemma w_lt_rat {w : ℝ} (hw : w * Real.exp w = 1) : w < 71 / 125 := by
  have := (w_bounds hw).2
  linarith

noncomputable def alphaW (w : ℝ) : ℝ :=
  (3 * w + 1 + 1 / (1 + w)) * 5 / (2 * 4) - 1

lemma alphaW_bounds {w : ℝ} (hw : w * Real.exp w = 1) :
    1 < alphaW w ∧ alphaW w < 6 / 5 := by
  obtain ⟨hw1, hw2⟩ := w_bounds hw
  have h1w : (1567 : ℝ) / 1000 < 1 + w := by linarith
  have h1w' : 1 + w < 1568 / 1000 := by linarith
  have hinv1 : (1000 : ℝ) / 1568 < 1 / (1 + w) := by
    have h := one_div_lt_one_div_of_lt (by linarith) h1w'
    norm_num at h ⊢
    exact h
  have hinv2 : 1 / (1 + w) < 1000 / 1567 := by
    have h := one_div_lt_one_div_of_lt (by linarith) h1w
    norm_num at h ⊢
    exact h
  simp only [alphaW]
  constructor <;> linarith

lemma alphaW_cancel {w : ℝ} (hw : w * Real.exp w = 1) :
    (1 / 8 : ℝ) * (w ^ 2 + 4 * w + 2) + (1 / 2) * (w ^ 2 + 2 * w) -
      alphaW w * (1 + w) + (5 / 4) * w ^ 2 = 0 := by
  have hw1 : (1 : ℝ) + w ≠ 0 := by linarith [w_pos hw]
  simp only [alphaW]
  field_simp
  ring

lemma hasSum_w0 {w : ℝ} (hw : w * Real.exp w = 1) :
    HasSum (fun m : ℕ => w ^ (m + 1) / (m.factorial : ℝ)) 1 := by
  have h0 : HasSum (fun m : ℕ => w ^ m / (m.factorial : ℝ)) (Real.exp w) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp w
  have h := h0.mul_left w
  rw [hw] at h
  refine h.congr_fun fun m => ?_
  rw [pow_succ']
  ring

lemma hasSum_w1 {w : ℝ} (hw : w * Real.exp w = 1) :
    HasSum (fun m : ℕ => (m : ℝ) * w ^ (m + 1) / (m.factorial : ℝ)) w := by
  have h := (hasSum_w0 hw).mul_left w
  rw [mul_one] at h
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, zero_div, sub_zero]
  refine h.congr_fun fun m => ?_
  rw [Nat.factorial_succ]
  push_cast
  have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hf : (m.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

lemma hasSum_w2 {w : ℝ} (hw : w * Real.exp w = 1) :
    HasSum (fun m : ℕ => (m : ℝ) * ((m : ℝ) - 1) * w ^ (m + 1) / (m.factorial : ℝ)) (w ^ 2) := by
  have h := (hasSum_w0 hw).mul_left (w ^ 2)
  rw [mul_one] at h
  rw [← hasSum_nat_add_iff' 2]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.cast_zero, zero_mul, zero_div, Nat.cast_one, sub_self, mul_zero, add_zero, sub_zero]
  refine h.congr_fun fun m => ?_
  rw [Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hm2 : ((m : ℝ) + 2) ≠ 0 := by positivity
  have hf : (m.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

lemma hasSum_r1 {w : ℝ} (hw : w * Real.exp w = 1) :
    HasSum (fun m : ℕ => (5 / 4 : ℝ) * w ^ (m + 3) / (m.factorial : ℝ)) ((5 / 4) * w ^ 2) := by
  have h := (hasSum_w0 hw).mul_left ((5 / 4 : ℝ) * w ^ 2)
  rw [mul_one] at h
  refine h.congr_fun fun m => ?_
  ring

lemma abs_log_one_add_sub_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - x| ≤ x ^ 2 := by
  have hx1 : 0 < 1 + x := by linarith [(abs_le.mp hx).1]
  have hup : Real.log (1 + x) - x ≤ x ^ 2 := by
    have h1 := Real.log_le_sub_one_of_pos hx1
    nlinarith
  have hlo : -(x ^ 2) ≤ Real.log (1 + x) - x := by
    rw [le_sub_iff_add_le, add_comm, ← sub_eq_add_neg]
    rw [← Real.exp_le_exp, Real.exp_log hx1]
    rcases le_or_gt 0 x with hx0 | hx0
    · have hpow : 1 - x + x ^ 2 ≤ Real.exp (-x + x ^ 2) := by
        have h := Real.add_one_le_exp (-x + x ^ 2)
        linarith
      calc
        Real.exp (x - x ^ 2) = (Real.exp (-x + x ^ 2))⁻¹ := by
          rw [← Real.exp_neg]; congr 1; ring
        _ ≤ (1 - x + x ^ 2)⁻¹ := by
          apply inv_anti₀ (by nlinarith) hpow
        _ ≤ 1 + x := by
          rw [inv_le_iff_one_le_mul₀ (by nlinarith)]
          nlinarith [sq_nonneg x]
    · set y := -x
      have hy0 : 0 < y := by linarith
      have hy1 : y ≤ 1 / 2 := by linarith [(abs_le.mp hx).1]
      have h1 : 1 - y = 1 + x := by ring
      rw [← h1]
      have hsum : ∑ m ∈ Finset.range 3, (y + y ^ 2) ^ m / (m.factorial : ℝ) ≤ Real.exp (y + y ^ 2) :=
        Real.sum_le_exp_of_nonneg (by positivity) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hsum
      norm_num [Nat.factorial] at hsum
      have hexp_pos : 0 < Real.exp (y + y ^ 2) := Real.exp_pos _
      calc
        Real.exp (x - x ^ 2) = (Real.exp (y + y ^ 2))⁻¹ := by
          rw [← Real.exp_neg]; congr 1; simp only [y]; ring
        _ ≤ (1 + (y + y ^ 2) + (y + y ^ 2) ^ 2 / 2)⁻¹ := by
          apply inv_anti₀ (by positivity) (by linarith)
        _ ≤ 1 - y := by
          rw [inv_le_iff_one_le_mul₀ (by positivity)]
          nlinarith [sq_nonneg y]
  exact abs_le.mpr ⟨hlo, hup⟩

lemma exp_sub_one_sub_le {u : ℝ} (hu : |u| ≤ 1) :
    |Real.exp u - (1 + u)| ≤ u ^ 2 := by
  have hb := Real.exp_bound hu (n := 2) (by omega)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at hb
  have hsq : |u| ^ 2 = u ^ 2 := sq_abs u
  nlinarith [sq_nonneg u]

lemma exp_le_one_add_mul_exp (x : ℝ) : Real.exp x ≤ 1 + x * Real.exp x := by
  have h := Real.add_one_le_exp (-x)
  have hpos : 0 < Real.exp x := Real.exp_pos x
  have hmul := mul_le_mul_of_nonneg_right h (le_of_lt hpos)
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  linarith

lemma one_sub_ge_exp_neg_two {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h := Real.add_one_le_exp (2 * x)
  have hpos : 0 < Real.exp (2 * x) := Real.exp_pos (2 * x)
  rw [show -2 * x = -(2 * x) by ring, Real.exp_neg]
  rw [inv_le_iff_one_le_mul₀ hpos]
  nlinarith

lemma sum_inv_sq_le {a b : ℕ} (ha : 2 ≤ a) :
    ∑ k ∈ Finset.Icc a b, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((a - 1 : ℕ) : ℝ) := by
  by_cases hab : a ≤ b
  · have hterm : ∀ k ∈ Finset.Icc a b,
        (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) := by
      intro k hk
      have hk' := (Finset.mem_Icc.mp hk).1
      have hk2 : 2 ≤ k := le_trans ha hk'
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        have : 1 ≤ k := by omega
        rw [Nat.cast_sub this, Nat.cast_one]
      rw [hcast]
      have hp1 : (0 : ℝ) < (k : ℝ) - 1 := by
        have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
        linarith
      have hp2 : (0 : ℝ) < k := by positivity
      rw [div_sub_div _ _ (ne_of_gt hp1) (ne_of_gt hp2)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc
      ∑ k ∈ Finset.Icc a b, (1 : ℝ) / (k : ℝ) ^ 2
          ≤ ∑ k ∈ Finset.Icc a b, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) :=
        Finset.sum_le_sum hterm
      _ = 1 / ((a - 1 : ℕ) : ℝ) - 1 / (b : ℝ) := by
        clear hterm
        induction b with
        | zero => omega
        | succ b ih =>
          rcases eq_or_lt_of_le hab with rfl | hlt
          · simp
          · have hab' : a ≤ b := by omega
            rw [Finset.sum_Icc_succ_top (by omega : a ≤ b + 1), ih hab']
            simp only [Nat.add_sub_cancel]
            ring
      _ ≤ 1 / ((a - 1 : ℕ) : ℝ) := by
        have : 0 ≤ (1 : ℝ) / (b : ℝ) := by positivity
        linarith
  · rw [Finset.Icc_eq_empty_of_lt (lt_of_not_ge hab), Finset.sum_empty]
    positivity

lemma finite_sum_le_geom (f : ℕ → ℝ) (J N : ℕ) (r : ℝ)
    (hf0 : ∀ k, J ≤ k → 0 ≤ f k)
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hstep : ∀ k, J ≤ k → f (k + 1) ≤ r * f k) :
    ∑ k ∈ Finset.Icc J N, f k ≤ f J / (1 - r) := by
  have hpow : ∀ t : ℕ, f (J + t) ≤ r ^ t * f J := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [← add_assoc]
      calc
        f (J + t + 1) ≤ r * f (J + t) := hstep (J + t) (by omega)
        _ ≤ r * (r ^ t * f J) := mul_le_mul_of_nonneg_left ih hr0
        _ = r ^ (t + 1) * f J := by rw [pow_succ']; ring
  by_cases hJN : J ≤ N
  · have hsum :
        ∑ k ∈ Finset.Icc J N, f k = ∑ t ∈ Finset.range (N - J + 1), f (J + t) := by
      rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      have hsub : Order.succ N - J = N - J + 1 := by
        rw [Order.succ_eq_add_one]; omega
      rw [hsub]
    rw [hsum]
    calc
      ∑ t ∈ Finset.range (N - J + 1), f (J + t)
          ≤ ∑ t ∈ Finset.range (N - J + 1), r ^ t * f J :=
        Finset.sum_le_sum fun t _ => hpow t
      _ = (∑ t ∈ Finset.range (N - J + 1), r ^ t) * f J := by rw [← Finset.sum_mul]
      _ ≤ (1 / (1 - r)) * f J := by
        refine mul_le_mul_of_nonneg_right ?_ (hf0 J le_rfl)
        rw [geom_sum_eq (ne_of_lt hr1)]
        have h1r : 0 < 1 - r := sub_pos.mpr hr1
        have hpow_nn : 0 ≤ r ^ (N - J + 1) := pow_nonneg hr0 _
        have hrew : (r ^ (N - J + 1) - 1) / (r - 1) = (1 - r ^ (N - J + 1)) / (1 - r) := by
          have : r - 1 = -(1 - r) := by ring
          have : r ^ (N - J + 1) - 1 = -(1 - r ^ (N - J + 1)) := by ring
          rw [‹r ^ (N - J + 1) - 1 = _›, ‹r - 1 = _›, neg_div_neg_eq]
        rw [hrew]
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt h1r)
      _ = f J / (1 - r) := by ring
  · rw [Finset.Icc_eq_empty_of_lt (lt_of_not_ge hJN), Finset.sum_empty]
    exact div_nonneg (hf0 J le_rfl) (sub_nonneg.mpr (le_of_lt hr1))

end AnalyticHelpers

section ProductQ

noncomputable def Q (β : ℝ) (n j : ℕ) : ℝ :=
  (∏ t ∈ Finset.Icc 1 j, (1 + (t : ℝ) / (4 * n))) *
    (∏ t ∈ Finset.range j, (1 - (t : ℝ) / n)⁻¹) *
    (1 - (j : ℝ) / n) ^ β

noncomputable def Llin (β : ℝ) (j : ℕ) : ℝ :=
  (j : ℝ) * ((j : ℝ) + 1) / 8 + (j : ℝ) * ((j : ℝ) - 1) / 2 - β * (j : ℝ)

lemma choose_mul_factorial_eq_prod (n j : ℕ) :
    (Nat.choose (4 * n + j) j : ℝ) * (j.factorial : ℝ) =
      ∏ t ∈ Finset.Icc 1 j, ((4 * n : ℝ) + t) := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1), ← ih]
    have hpas : Nat.choose (4 * n + k + 1) (k + 1) * (k + 1) =
        (4 * n + k + 1) * Nat.choose (4 * n + k) k :=
      (Nat.add_one_mul_choose_eq (4 * n + k) k).symm
    have hpasr : (Nat.choose (4 * n + k + 1) (k + 1) : ℝ) * ((k : ℝ) + 1) =
        ((4 * n : ℝ) + ((k : ℝ) + 1)) * (Nat.choose (4 * n + k) k : ℝ) := by
      exact_mod_cast hpas
    rw [Nat.factorial_succ]
    push_cast
    calc
      (Nat.choose (4 * n + (k + 1)) (k + 1) : ℝ) * (((k : ℝ) + 1) * (k.factorial : ℝ)) =
          ((Nat.choose (4 * n + k + 1) (k + 1) : ℝ) * ((k : ℝ) + 1)) * (k.factorial : ℝ) := by
        ring
      _ = (((4 * n : ℝ) + ((k : ℝ) + 1)) * (Nat.choose (4 * n + k) k : ℝ)) * (k.factorial : ℝ) := by
        rw [hpasr]
      _ = (Nat.choose (4 * n + k) k : ℝ) * (k.factorial : ℝ) * ((4 * n : ℝ) + ((k : ℝ) + 1)) := by
        ring

lemma factorial_div_factorial_eq_prod {n j : ℕ} (hjn : j ≤ n) :
    (n.factorial : ℝ) / ((n - j).factorial : ℝ) =
      ∏ t ∈ Finset.range j, ((n : ℝ) - t) := by
  induction j with
  | zero =>
    simp [Nat.factorial_ne_zero]
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih (by omega)]
    have hfac : ((n - k).factorial : ℝ) = ((n - k : ℕ) : ℝ) * ((n - (k + 1)).factorial : ℝ) := by
      have hk : n - k = (n - (k + 1)) + 1 := by omega
      rw [hk, Nat.factorial_succ]
      push_cast; ring
    have hne1 : ((n - (k + 1)).factorial : ℝ) ≠ 0 := by positivity
    have hne2 : ((n - k : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (by omega : n - k ≠ 0)
    have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := by
      rw [Nat.cast_sub (by omega)]
    have hne3 : (n : ℝ) - k ≠ 0 := by rw [← hcast]; exact hne2
    rw [hfac, hcast]
    field_simp

lemma choose_mul_ratio_eq_Q (w β : ℝ) (hw : 0 < w) {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) :
    (Nat.choose (4 * n + j) j : ℝ) * (j : ℝ) *
        (((n - j).factorial : ℝ) * ((n - j : ℕ) : ℝ) ^ β * (4 / w) ^ (n - j)) /
        ((n.factorial : ℝ) * (n : ℝ) ^ β * (4 / w) ^ n) =
      (w ^ j / ((j - 1).factorial : ℝ)) * Q β n j := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnj : ((n - j : ℕ) : ℝ) = (n : ℝ) * (1 - (j : ℝ) / n) := by
    rw [Nat.cast_sub (le_of_lt hjn)]
    field_simp
  have hpow : (4 / w) ^ (n - j) / (4 / w) ^ n = (w / 4) ^ j := by
    have h4w : (4 / w : ℝ) ≠ 0 := by positivity
    have hn_eq : n = (n - j) + j := (Nat.sub_add_cancel (le_of_lt hjn)).symm
    conv_lhs => rhs; rw [hn_eq, pow_add]
    rw [div_mul_eq_div_div, div_self (pow_ne_zero _ h4w), one_div, ← inv_pow, inv_div]
  have hfac_j : (j.factorial : ℝ) = (j : ℝ) * ((j - 1).factorial : ℝ) := by
    have hj_eq : j = (j - 1) + 1 := by omega
    conv_lhs => rw [hj_eq, Nat.factorial_succ]
    push_cast
    rw [show ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) by exact_mod_cast hj_eq.symm]
  have hprod1 : (∏ t ∈ Finset.Icc 1 j, ((4 * n : ℝ) + t)) =
      (4 * n : ℝ) ^ j * (∏ t ∈ Finset.Icc 1 j, (1 + (t : ℝ) / (4 * n))) := by
    have hcard : (Finset.Icc 1 j).card = j := by simp
    conv_rhs => lhs; rw [← hcard]
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    field_simp
  have hprod2 : (∏ t ∈ Finset.range j, ((n : ℝ) - t)) =
      (n : ℝ) ^ j * (∏ t ∈ Finset.range j, (1 - (t : ℝ) / n)) := by
    conv_rhs => lhs; rw [← Finset.card_range j]
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    field_simp
  have hbeta : ((n - j : ℕ) : ℝ) ^ β / (n : ℝ) ^ β = (1 - (j : ℝ) / n) ^ β := by
    have hle1 : (j : ℝ) / n ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast (le_of_lt hjn)
    rw [hnj, Real.mul_rpow (by positivity) (by linarith)]
    field_simp
  have hchoose_pos : (Nat.choose (4 * n + j) j : ℝ) * (j : ℝ) =
      (∏ t ∈ Finset.Icc 1 j, (1 + (t : ℝ) / (4 * n))) * (4 * n : ℝ) ^ j / ((j - 1).factorial : ℝ) := by
    have hne : ((j - 1).factorial : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff hne, mul_comm (∏ t ∈ Finset.Icc 1 j, _), ← hprod1, ← choose_mul_factorial_eq_prod, hfac_j]
    ring
  have hfac_n : ((n - j).factorial : ℝ) / (n.factorial : ℝ) =
      ((n : ℝ) ^ j)⁻¹ * (∏ t ∈ Finset.range j, (1 - (t : ℝ) / n)⁻¹) := by
    have hne3 : (∏ t ∈ Finset.range j, ((n : ℝ) - t)) ≠ 0 := by
      rw [← factorial_div_factorial_eq_prod (le_of_lt hjn)]
      positivity
    rw [← inv_div, factorial_div_factorial_eq_prod (le_of_lt hjn), hprod2, mul_inv,
      Finset.prod_inv_distrib]
  have hmain :
      (Nat.choose (4 * n + j) j : ℝ) * (j : ℝ) *
          (((n - j).factorial : ℝ) * ((n - j : ℕ) : ℝ) ^ β * (4 / w) ^ (n - j)) /
          ((n.factorial : ℝ) * (n : ℝ) ^ β * (4 / w) ^ n) =
        ((Nat.choose (4 * n + j) j : ℝ) * (j : ℝ)) *
          (((n - j).factorial : ℝ) / (n.factorial : ℝ)) *
          (((n - j : ℕ) : ℝ) ^ β / (n : ℝ) ^ β) *
          ((4 / w) ^ (n - j) / (4 / w) ^ n) := by ring
  rw [hmain, hchoose_pos, hfac_n, hbeta, hpow]
  simp only [Q]
  rw [mul_pow, div_pow]
  have hnj_ne : (n : ℝ) ^ j ≠ 0 := pow_ne_zero j hn0
  field_simp

lemma choose_ratio_eq_Q (w β : ℝ) (hw : 0 < w) {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) :
    (Nat.choose (4 * n + j) j : ℝ) *
        (((n - j).factorial : ℝ) * ((n - j : ℕ) : ℝ) ^ β * (4 / w) ^ (n - j)) /
        ((n.factorial : ℝ) * (n : ℝ) ^ β * (4 / w) ^ n) =
      (w ^ j / (j.factorial : ℝ)) * Q β n j := by
  have hj0 : (j : ℝ) ≠ 0 := by positivity
  have hfac : (j.factorial : ℝ) = (j : ℝ) * ((j - 1).factorial : ℝ) := by
    have hj_eq : j = (j - 1) + 1 := by omega
    conv_lhs => rw [hj_eq, Nat.factorial_succ]
    push_cast
    rw [show ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) by exact_mod_cast hj_eq.symm]
  have h := choose_mul_ratio_eq_Q w β hw hj1 hjn
  have h1 :
      (Nat.choose (4 * n + j) j : ℝ) *
          (((n - j).factorial : ℝ) * ((n - j : ℕ) : ℝ) ^ β * (4 / w) ^ (n - j)) /
          ((n.factorial : ℝ) * (n : ℝ) ^ β * (4 / w) ^ n) =
        ((Nat.choose (4 * n + j) j : ℝ) * (j : ℝ) *
          (((n - j).factorial : ℝ) * ((n - j : ℕ) : ℝ) ^ β * (4 / w) ^ (n - j)) /
          ((n.factorial : ℝ) * (n : ℝ) ^ β * (4 / w) ^ n)) / j := by
    field_simp
  rw [h1, h, hfac]
  field_simp

lemma Q_pos {β : ℝ} {n j : ℕ} (hjn : j < n) : 0 < Q β n j := by
  unfold Q
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  refine mul_pos (mul_pos ?_ ?_) ?_
  · refine Finset.prod_pos fun t _ => by positivity
  · refine Finset.prod_pos fun t ht => ?_
    have ht' := Finset.mem_range.mp ht
    have hlt : (t : ℝ) / n < 1 := by rw [div_lt_one hn0]; exact_mod_cast (by omega : t < n)
    exact inv_pos.mpr (by linarith)
  · refine Real.rpow_pos_of_pos ?_ _
    have hlt : (j : ℝ) / n < 1 := by rw [div_lt_one hn0]; exact_mod_cast hjn
    linarith

private lemma sum_Icc_one_cast (j : ℕ) :
    ∑ t ∈ Finset.Icc 1 j, (t : ℝ) = (j : ℝ) * ((j : ℝ) + 1) / 2 := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih]
    push_cast
    ring

private lemma sum_range_cast (j : ℕ) :
    ∑ t ∈ Finset.range j, (t : ℝ) = (j : ℝ) * ((j : ℝ) - 1) / 2 := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_range_sq_le (j : ℕ) :
    ∑ t ∈ Finset.range j, (t : ℝ) ^ 2 ≤ (j : ℝ) ^ 3 / 3 := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have hdiff : ((k : ℝ) + 1) ^ 3 / 3 - ((k : ℝ) ^ 3 / 3 + (k : ℝ) ^ 2) = (k : ℝ) + 1 / 3 := by
      ring
    have hk0 : (0 : ℝ) ≤ k := by positivity
    linarith

private lemma sum_Icc_sq_le (j : ℕ) :
    ∑ t ∈ Finset.Icc 1 j, (t : ℝ) ^ 2 ≤ (j : ℝ) ^ 3 := by
  have h1 : ∑ t ∈ Finset.Icc 1 j, (t : ℝ) ^ 2 ≤ ∑ _t ∈ Finset.Icc 1 j, (j : ℝ) ^ 2 := by
    refine Finset.sum_le_sum fun t ht => ?_
    have ht' := (Finset.mem_Icc.mp ht).2
    have : (t : ℝ) ≤ j := by exact_mod_cast ht'
    nlinarith [show (0 : ℝ) ≤ t by positivity]
  calc
    ∑ t ∈ Finset.Icc 1 j, (t : ℝ) ^ 2 ≤ (j : ℝ) * (j : ℝ) ^ 2 := by simpa using h1
    _ = (j : ℝ) ^ 3 := by ring

lemma log_Q_eq {β : ℝ} {n j : ℕ} (hjn : j < n) :
    Real.log (Q β n j) =
      (∑ t ∈ Finset.Icc 1 j, Real.log (1 + (t : ℝ) / (4 * n))) -
        (∑ t ∈ Finset.range j, Real.log (1 - (t : ℝ) / n)) +
        β * Real.log (1 - (j : ℝ) / n) := by
  unfold Q
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hp1 : 0 < ∏ t ∈ Finset.Icc 1 j, (1 + (t : ℝ) / (4 * n)) :=
    Finset.prod_pos fun t _ => by positivity
  have hp2 : 0 < ∏ t ∈ Finset.range j, (1 - (t : ℝ) / n)⁻¹ := by
    refine Finset.prod_pos fun t ht => inv_pos.mpr ?_
    have ht' := Finset.mem_range.mp ht
    have hlt : (t : ℝ) / n < 1 := by rw [div_lt_one hn0]; exact_mod_cast (by omega : t < n)
    linarith
  have hp3 : 0 < (1 - (j : ℝ) / n) ^ β := Real.rpow_pos_of_pos (by
    have hlt : (j : ℝ) / n < 1 := by rw [div_lt_one hn0]; exact_mod_cast hjn
    linarith) _
  rw [Real.log_mul (ne_of_gt (mul_pos hp1 hp2)) (ne_of_gt hp3),
    Real.log_mul (ne_of_gt hp1) (ne_of_gt hp2)]
  rw [Real.log_prod (fun t _ => by positivity)]
  rw [Real.log_prod (fun t ht => by
    have ht' := Finset.mem_range.mp ht
    have hlt : (t : ℝ) / n < 1 := by rw [div_lt_one hn0]; exact_mod_cast (by omega : t < n)
    exact ne_of_gt (inv_pos.mpr (by linarith)))]
  rw [Real.log_rpow (by
    have hlt : (j : ℝ) / n < 1 := by rw [div_lt_one hn0]; exact_mod_cast hjn
    linarith)]
  simp only [Real.log_inv, Finset.sum_neg_distrib]
  ring

lemma Q_le_exp_upper {β : ℝ} (hβ : 0 ≤ β) {n j : ℕ} (hn : 2 ≤ n) (hj1 : 1 ≤ j) (hj2 : 2 * j ≤ n) :
    Q β n j ≤ Real.exp (Llin β j / n + (j : ℝ) ^ 3 / (3 * (n : ℝ) ^ 2)) := by
  have hjn : j < n := by omega
  have hQpos : 0 < Q β n j := Q_pos hjn
  rw [← Real.log_le_iff_le_exp hQpos, log_Q_eq hjn]
  have hn0 : (0 : ℝ) < n := by positivity
  have hlog1 :
      ∑ t ∈ Finset.Icc 1 j, Real.log (1 + (t : ℝ) / (4 * n)) ≤
        ∑ t ∈ Finset.Icc 1 j, (t : ℝ) / (4 * n) := by
    refine Finset.sum_le_sum fun t _ => ?_
    have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (t : ℝ) / (4 * n))
    linarith
  have hlog2 :
      - ∑ t ∈ Finset.range j, Real.log (1 - (t : ℝ) / n) ≤
        ∑ t ∈ Finset.range j, ((t : ℝ) / n + ((t : ℝ) / n) ^ 2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun t ht => ?_
    have ht' := Finset.mem_range.mp ht
    have hle : (t : ℝ) / n ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hn0 (by norm_num)]
      exact_mod_cast (by omega : t * 2 ≤ 1 * n)
    have hx : |(-(t : ℝ) / n)| ≤ 1 / 2 := by
      rw [abs_le, neg_div]
      constructor
      · linarith
      · have : 0 ≤ (t : ℝ) / n := by positivity
        linarith
    have hab := abs_log_one_add_sub_le (x := -(t : ℝ) / n) hx
    have h1 : 1 + (-(t : ℝ) / n) = 1 - (t : ℝ) / n := by ring
    rw [h1] at hab
    have hlo := (abs_le.mp hab).1
    have hneg : -(t : ℝ) / n = -((t : ℝ) / n) := neg_div _ _
    have hsq : (-(t : ℝ) / n) ^ 2 = ((t : ℝ) / n) ^ 2 := by ring
    rw [hneg] at hlo
    have hsq2 : (-((t : ℝ) / n)) ^ 2 = ((t : ℝ) / n) ^ 2 := by ring
    rw [hsq2] at hlo
    linarith
  have hlog3 : β * Real.log (1 - (j : ℝ) / n) ≤ -β * ((j : ℝ) / n) := by
    have hpos : 0 < 1 - (j : ℝ) / n := by
      have hlt : (j : ℝ) / n < 1 := by rw [div_lt_one hn0]; exact_mod_cast hjn
      linarith
    have h1 := Real.log_le_sub_one_of_pos hpos
    have h2 : Real.log (1 - (j : ℝ) / n) ≤ -((j : ℝ) / n) := by linarith
    nlinarith
  have hsum1 : ∑ t ∈ Finset.Icc 1 j, (t : ℝ) / (4 * n) = (j : ℝ) * ((j : ℝ) + 1) / (8 * n) := by
    rw [← Finset.sum_div, sum_Icc_one_cast j]
    ring
  have hsum2 : ∑ t ∈ Finset.range j, (t : ℝ) / n = (j : ℝ) * ((j : ℝ) - 1) / (2 * n) := by
    rw [← Finset.sum_div, sum_range_cast j]
    ring
  have hsum_sq : ∑ t ∈ Finset.range j, ((t : ℝ) / n) ^ 2 ≤ (j : ℝ) ^ 3 / (3 * (n : ℝ) ^ 2) := by
    have hrew : ∑ t ∈ Finset.range j, ((t : ℝ) / n) ^ 2 =
        (∑ t ∈ Finset.range j, (t : ℝ) ^ 2) / (n : ℝ) ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq := sum_range_sq_le j
    have hsq3 : (∑ t ∈ Finset.range j, (t : ℝ) ^ 2) * 3 ≤ (j : ℝ) ^ 3 := by linarith
    calc
      (∑ t ∈ Finset.range j, (t : ℝ) ^ 2) * (3 * (n : ℝ) ^ 2)
          = ((∑ t ∈ Finset.range j, (t : ℝ) ^ 2) * 3) * (n : ℝ) ^ 2 := by ring
      _ ≤ (j : ℝ) ^ 3 * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hsq3 (by positivity)
  have hlin :
      (j : ℝ) * ((j : ℝ) + 1) / (8 * n) + (j : ℝ) * ((j : ℝ) - 1) / (2 * n) + (-β * ((j : ℝ) / n)) =
        Llin β j / n := by
    simp only [Llin]; ring
  rw [Finset.sum_add_distrib] at hlog2
  linarith

lemma exp_two_fifths_le : Real.exp (2 / 5 : ℝ) ≤ 3 / 2 := by
  have hb := Real.exp_bound (x := (2 / 5 : ℝ)) (by norm_num) (n := 4) (by omega)
  have hexp := (abs_sub_le_iff.mp hb).1
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hexp
  norm_num [Nat.factorial] at hexp
  linarith

lemma Q_le_pow {β : ℝ} (hβ : 0 ≤ β) {n j : ℕ} (hn : 2 ≤ n) (hj1 : 1 ≤ j) (hj2 : 2 * j ≤ n) :
    Q β n j ≤ (3 / 2 : ℝ) ^ j := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hE : Llin β j / n + (j : ℝ) ^ 3 / (3 * (n : ℝ) ^ 2) ≤ (2 / 5 : ℝ) * j := by
    simp only [Llin]
    have h1 : (j : ℝ) * ((j : ℝ) + 1) / 8 + (j : ℝ) * ((j : ℝ) - 1) / 2 - β * j ≤
        5 / 8 * (j : ℝ) ^ 2 := by
      nlinarith [show (1 : ℝ) ≤ j by exact_mod_cast hj1]
    have h2 : ((j : ℝ) * ((j : ℝ) + 1) / 8 + (j : ℝ) * ((j : ℝ) - 1) / 2 - β * j) / n ≤
        (5 / 8 * (j : ℝ) ^ 2) / n :=
      div_le_div_of_nonneg_right h1 (le_of_lt hn_pos)
    have h3 : (5 / 8 * (j : ℝ) ^ 2) / n + (j : ℝ) ^ 3 / (3 * (n : ℝ) ^ 2) =
        (j : ℝ) * (5 / 8 * ((j : ℝ) / n) + 1 / 3 * ((j : ℝ) / n) ^ 2) := by
      ring
    have hjn_le : (j : ℝ) / n ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hn_pos (by norm_num)]
      exact_mod_cast (by omega : j * 2 ≤ 1 * n)
    have hjn_nn : 0 ≤ (j : ℝ) / n := by positivity
    have h4 : 5 / 8 * ((j : ℝ) / n) + 1 / 3 * ((j : ℝ) / n) ^ 2 ≤ 2 / 5 := by nlinarith
    have h5 : (j : ℝ) * (5 / 8 * ((j : ℝ) / n) + 1 / 3 * ((j : ℝ) / n) ^ 2) ≤ (2 / 5 : ℝ) * j := by
      nlinarith [show (0 : ℝ) ≤ j by positivity]
    linarith
  calc
    Q β n j ≤ Real.exp (Llin β j / n + (j : ℝ) ^ 3 / (3 * (n : ℝ) ^ 2)) :=
      Q_le_exp_upper hβ hn hj1 hj2
    _ ≤ Real.exp ((2 / 5 : ℝ) * j) := Real.exp_le_exp.mpr hE
    _ = (Real.exp (2 / 5 : ℝ)) ^ j := by rw [mul_comm (2 / 5 : ℝ), Real.exp_nat_mul]
    _ ≤ (3 / 2 : ℝ) ^ j := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) exp_two_fifths_le j

lemma Q_le_one_add_pow {β : ℝ} (hβ : 0 ≤ β) {n j : ℕ} (hn : 2 ≤ n) (hj1 : 1 ≤ j) (hj2 : 2 * j ≤ n) :
    Q β n j ≤ 1 + ((j : ℝ) ^ 2 / n) * (3 / 2 : ℝ) ^ j := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hE1 : Llin β j / n + (j : ℝ) ^ 3 / (3 * (n : ℝ) ^ 2) ≤ (j : ℝ) ^ 2 / n := by
    simp only [Llin]
    have h1 : (j : ℝ) * ((j : ℝ) + 1) / 8 + (j : ℝ) * ((j : ℝ) - 1) / 2 - β * j ≤
        5 / 8 * (j : ℝ) ^ 2 := by
      nlinarith [show (1 : ℝ) ≤ j by exact_mod_cast hj1]
    have hjn_le : (j : ℝ) / n ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hn_pos (by norm_num)]
      exact_mod_cast (by omega : j * 2 ≤ 1 * n)
    have h3 : (j : ℝ) ^ 3 / (3 * (n : ℝ) ^ 2) ≤ (1 / 6) * ((j : ℝ) ^ 2 / n) := by
      have hrew : (j : ℝ) ^ 3 / (3 * (n : ℝ) ^ 2) = ((j : ℝ) / n) * ((j : ℝ) ^ 2 / (3 * n)) := by ring
      rw [hrew]
      have hsq : 0 ≤ (j : ℝ) ^ 2 / (3 * n) := by positivity
      have hm : ((j : ℝ) / n) * ((j : ℝ) ^ 2 / (3 * n)) ≤ (1 / 2) * ((j : ℝ) ^ 2 / (3 * n)) :=
        mul_le_mul_of_nonneg_right hjn_le hsq
      linarith [show (1 / 2 : ℝ) * ((j : ℝ) ^ 2 / (3 * n)) = (1 / 6) * ((j : ℝ) ^ 2 / n) by ring]
    have h2 : ((j : ℝ) * ((j : ℝ) + 1) / 8 + (j : ℝ) * ((j : ℝ) - 1) / 2 - β * j) / n ≤
        (5 / 8) * ((j : ℝ) ^ 2 / n) := by
      rw [show (5 / 8) * ((j : ℝ) ^ 2 / n) = (5 / 8 * (j : ℝ) ^ 2) / n by ring]
      exact div_le_div_of_nonneg_right h1 (le_of_lt hn_pos)
    have h58 : (5 / 8 : ℝ) * ((j : ℝ) ^ 2 / n) + (1 / 6) * ((j : ℝ) ^ 2 / n) ≤ (j : ℝ) ^ 2 / n := by
      have : 0 ≤ (j : ℝ) ^ 2 / n := by positivity
      linarith
    linarith
  have hE2 : Llin β j / n + (j : ℝ) ^ 3 / (3 * (n : ℝ) ^ 2) ≤ (2 / 5 : ℝ) * j := by
    simp only [Llin]
    have h1 : (j : ℝ) * ((j : ℝ) + 1) / 8 + (j : ℝ) * ((j : ℝ) - 1) / 2 - β * j ≤
        5 / 8 * (j : ℝ) ^ 2 := by
      nlinarith [show (1 : ℝ) ≤ j by exact_mod_cast hj1]
    have h2 : ((j : ℝ) * ((j : ℝ) + 1) / 8 + (j : ℝ) * ((j : ℝ) - 1) / 2 - β * j) / n ≤
        (5 / 8 * (j : ℝ) ^ 2) / n :=
      div_le_div_of_nonneg_right h1 (le_of_lt hn_pos)
    have h3 : (5 / 8 * (j : ℝ) ^ 2) / n + (j : ℝ) ^ 3 / (3 * (n : ℝ) ^ 2) =
        (j : ℝ) * (5 / 8 * ((j : ℝ) / n) + 1 / 3 * ((j : ℝ) / n) ^ 2) := by
      ring
    have hjn_le : (j : ℝ) / n ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hn_pos (by norm_num)]
      exact_mod_cast (by omega : j * 2 ≤ 1 * n)
    have hjn_nn : 0 ≤ (j : ℝ) / n := by positivity
    have h4 : 5 / 8 * ((j : ℝ) / n) + 1 / 3 * ((j : ℝ) / n) ^ 2 ≤ 2 / 5 := by nlinarith
    have h5 : (j : ℝ) * (5 / 8 * ((j : ℝ) / n) + 1 / 3 * ((j : ℝ) / n) ^ 2) ≤ (2 / 5 : ℝ) * j := by
      nlinarith [show (0 : ℝ) ≤ j by positivity]
    linarith
  calc
    Q β n j ≤ Real.exp (Llin β j / n + (j : ℝ) ^ 3 / (3 * (n : ℝ) ^ 2)) :=
      Q_le_exp_upper hβ hn hj1 hj2
    _ ≤ 1 + (Llin β j / n + (j : ℝ) ^ 3 / (3 * (n : ℝ) ^ 2)) *
          Real.exp (Llin β j / n + (j : ℝ) ^ 3 / (3 * (n : ℝ) ^ 2)) :=
      exp_le_one_add_mul_exp _
    _ ≤ 1 + ((j : ℝ) ^ 2 / n) * (3 / 2 : ℝ) ^ j := by
      have hexp : Real.exp (Llin β j / n + (j : ℝ) ^ 3 / (3 * (n : ℝ) ^ 2)) ≤ (3 / 2 : ℝ) ^ j := by
        calc
          Real.exp (Llin β j / n + (j : ℝ) ^ 3 / (3 * (n : ℝ) ^ 2)) ≤ Real.exp ((2 / 5 : ℝ) * j) :=
            Real.exp_le_exp.mpr hE2
          _ = (Real.exp (2 / 5 : ℝ)) ^ j := by rw [mul_comm (2 / 5 : ℝ), Real.exp_nat_mul]
          _ ≤ (3 / 2 : ℝ) ^ j := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) exp_two_fifths_le j
      have hexp_pos : 0 ≤ Real.exp (Llin β j / n + (j : ℝ) ^ 3 / (3 * (n : ℝ) ^ 2)) :=
        le_of_lt (Real.exp_pos _)
      have hmul : (Llin β j / n + (j : ℝ) ^ 3 / (3 * (n : ℝ) ^ 2)) *
            Real.exp (Llin β j / n + (j : ℝ) ^ 3 / (3 * (n : ℝ) ^ 2)) ≤
          ((j : ℝ) ^ 2 / n) * (3 / 2 : ℝ) ^ j := by
        calc
          (Llin β j / n + (j : ℝ) ^ 3 / (3 * (n : ℝ) ^ 2)) *
              Real.exp (Llin β j / n + (j : ℝ) ^ 3 / (3 * (n : ℝ) ^ 2)) ≤
              ((j : ℝ) ^ 2 / n) * Real.exp (Llin β j / n + (j : ℝ) ^ 3 / (3 * (n : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right hE1 hexp_pos
          _ ≤ ((j : ℝ) ^ 2 / n) * (3 / 2 : ℝ) ^ j :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
      linarith

lemma abs_Llin_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ3 : β ≤ 3) {j : ℕ} (hj1 : 1 ≤ j) :
    |Llin β j| ≤ 4 * (j : ℝ) ^ 2 := by
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  simp only [Llin]
  rw [abs_le]
  constructor <;> nlinarith

lemma Q_approx {β : ℝ} (hβ0 : 0 ≤ β) (hβ3 : β ≤ 3) {n j : ℕ} (hn : 4 ≤ n)
    (hj1 : 1 ≤ j) (hj2 : 2 * j ≤ n) :
    |Q β n j - (1 + Llin β j / n)| ≤ 500 * (j : ℝ) ^ 6 * (3 / 2 : ℝ) ^ j / (n : ℝ) ^ 2 := by
  have hjn : j < n := by omega
  have hn0 : (0 : ℝ) < n := by positivity
  have hjr1 : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hL : |Llin β j| ≤ 4 * (j : ℝ) ^ 2 := abs_Llin_le hβ0 hβ3 hj1
  by_cases h9 : 9 * j ^ 2 ≤ n
  · have h9r : 9 * (j : ℝ) ^ 2 ≤ n := by exact_mod_cast h9
    set u := Real.log (Q β n j)
    have hQeq : Q β n j = Real.exp u := (Real.exp_log (Q_pos hjn)).symm
    have hlog_err : |u - Llin β j / n| ≤ 5 * (j : ℝ) ^ 3 / (n : ℝ) ^ 2 := by
      simp only [u, log_Q_eq hjn]
      have h1 :
          (∑ t ∈ Finset.Icc 1 j, Real.log (1 + (t : ℝ) / (4 * n))) -
            (∑ t ∈ Finset.range j, Real.log (1 - (t : ℝ) / n)) +
            β * Real.log (1 - (j : ℝ) / n) - Llin β j / n =
          (∑ t ∈ Finset.Icc 1 j, (Real.log (1 + (t : ℝ) / (4 * n)) - (t : ℝ) / (4 * n))) -
            (∑ t ∈ Finset.range j, (Real.log (1 - (t : ℝ) / n) - (-(t : ℝ) / n))) +
            β * (Real.log (1 - (j : ℝ) / n) - (-(j : ℝ) / n)) := by
        simp only [Finset.sum_sub_distrib]
        have hs1 : ∑ t ∈ Finset.Icc 1 j, (t : ℝ) / (4 * n) = (j : ℝ) * ((j : ℝ) + 1) / (8 * n) := by
          rw [← Finset.sum_div, sum_Icc_one_cast j]; ring
        have hs2 : ∑ t ∈ Finset.range j, (-(t : ℝ) / n) = -((j : ℝ) * ((j : ℝ) - 1) / (2 * n)) := by
          have hrew : ∑ t ∈ Finset.range j, (-(t : ℝ) / n) = - ∑ t ∈ Finset.range j, (t : ℝ) / n := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun t _ => by ring
          rw [hrew, ← Finset.sum_div, sum_range_cast j]
          ring
        rw [hs1, hs2]
        simp only [Llin]; ring
      rw [h1]
      have ha1 : |∑ t ∈ Finset.Icc 1 j, (Real.log (1 + (t : ℝ) / (4 * n)) - (t : ℝ) / (4 * n))| ≤
          (j : ℝ) ^ 3 / (16 * (n : ℝ) ^ 2) := by
        calc
          |∑ t ∈ Finset.Icc 1 j, (Real.log (1 + (t : ℝ) / (4 * n)) - (t : ℝ) / (4 * n))|
              ≤ ∑ t ∈ Finset.Icc 1 j, |Real.log (1 + (t : ℝ) / (4 * n)) - (t : ℝ) / (4 * n)| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ t ∈ Finset.Icc 1 j, ((t : ℝ) / (4 * n)) ^ 2 := by
            refine Finset.sum_le_sum fun t ht => ?_
            have ht' := (Finset.mem_Icc.mp ht).2
            have hx : |(t : ℝ) / (4 * n)| ≤ 1 / 2 := by
              rw [abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by norm_num)]
              exact_mod_cast (by omega : t * 2 ≤ 1 * (4 * n))
            exact abs_log_one_add_sub_le hx
          _ = (∑ t ∈ Finset.Icc 1 j, (t : ℝ) ^ 2) / (16 * (n : ℝ) ^ 2) := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun t _ => by ring
          _ ≤ (j : ℝ) ^ 3 / (16 * (n : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right (sum_Icc_sq_le j) (by positivity)
      have ha2 : |∑ t ∈ Finset.range j, (Real.log (1 - (t : ℝ) / n) - (-(t : ℝ) / n))| ≤
          (j : ℝ) ^ 3 / (3 * (n : ℝ) ^ 2) := by
        calc
          |∑ t ∈ Finset.range j, (Real.log (1 - (t : ℝ) / n) - (-(t : ℝ) / n))|
              ≤ ∑ t ∈ Finset.range j, |Real.log (1 - (t : ℝ) / n) - (-(t : ℝ) / n)| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ t ∈ Finset.range j, (-(t : ℝ) / n) ^ 2 := by
            refine Finset.sum_le_sum fun t ht => ?_
            have ht' := Finset.mem_range.mp ht
            have hx : |(-(t : ℝ) / n)| ≤ 1 / 2 := by
              rw [abs_le, neg_div]
              constructor
              · rw [neg_le_neg_iff, div_le_div_iff₀ hn0 (by norm_num)]
                exact_mod_cast (by omega : t * 2 ≤ 1 * n)
              · have : 0 ≤ (t : ℝ) / n := by positivity
                linarith
            have hab := abs_log_one_add_sub_le hx
            rwa [show 1 + (-(t : ℝ) / n) = 1 - (t : ℝ) / n by ring] at hab
          _ = (∑ t ∈ Finset.range j, (t : ℝ) ^ 2) / (n : ℝ) ^ 2 := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun t _ => by ring
          _ ≤ (j : ℝ) ^ 3 / (3 * (n : ℝ) ^ 2) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hsq := sum_range_sq_le j
            have hsq3 : (∑ t ∈ Finset.range j, (t : ℝ) ^ 2) * 3 ≤ (j : ℝ) ^ 3 := by linarith
            calc
              (∑ t ∈ Finset.range j, (t : ℝ) ^ 2) * (3 * (n : ℝ) ^ 2)
                  = ((∑ t ∈ Finset.range j, (t : ℝ) ^ 2) * 3) * (n : ℝ) ^ 2 := by ring
              _ ≤ (j : ℝ) ^ 3 * (n : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_right hsq3 (by positivity)
      have ha3 : |β * (Real.log (1 - (j : ℝ) / n) - (-(j : ℝ) / n))| ≤
          3 * (j : ℝ) ^ 3 / (n : ℝ) ^ 2 := by
        rw [abs_mul, abs_of_nonneg hβ0]
        have hx : |(-(j : ℝ) / n)| ≤ 1 / 2 := by
          rw [abs_le, neg_div]
          constructor
          · rw [neg_le_neg_iff, div_le_div_iff₀ hn0 (by norm_num)]
            exact_mod_cast (by omega : j * 2 ≤ 1 * n)
          · have : 0 ≤ (j : ℝ) / n := by positivity
            linarith
        have hab := abs_log_one_add_sub_le hx
        rw [show 1 + (-(j : ℝ) / n) = 1 - (j : ℝ) / n by ring] at hab
        have hsq : β * (-(j : ℝ) / n) ^ 2 ≤ 3 * (j : ℝ) ^ 3 / (n : ℝ) ^ 2 := by
          have hrew : (-(j : ℝ) / n) ^ 2 = (j : ℝ) ^ 2 / (n : ℝ) ^ 2 := by ring
          rw [hrew]
          have h1 : β * ((j : ℝ) ^ 2 / (n : ℝ) ^ 2) ≤ 3 * ((j : ℝ) ^ 2 / (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hβ3 (by positivity)
          have h2 : 3 * ((j : ℝ) ^ 2 / (n : ℝ) ^ 2) ≤ 3 * (j : ℝ) ^ 3 / (n : ℝ) ^ 2 := by
            rw [show 3 * ((j : ℝ) ^ 2 / (n : ℝ) ^ 2) = (3 * (j : ℝ) ^ 2) / (n : ℝ) ^ 2 by ring]
            apply div_le_div_of_nonneg_right _ (by positivity)
            nlinarith [show 0 ≤ (j : ℝ) ^ 2 by positivity]
          linarith
        have hmul := mul_le_mul_of_nonneg_left hab hβ0
        linarith
      calc
        |_| ≤ |∑ t ∈ Finset.Icc 1 j, (Real.log (1 + (t : ℝ) / (4 * n)) - (t : ℝ) / (4 * n))| +
              |∑ t ∈ Finset.range j, (Real.log (1 - (t : ℝ) / n) - (-(t : ℝ) / n))| +
              |β * (Real.log (1 - (j : ℝ) / n) - (-(j : ℝ) / n))| := by
          have h12 := abs_add_le
            ((∑ t ∈ Finset.Icc 1 j, (Real.log (1 + (t : ℝ) / (4 * n)) - (t : ℝ) / (4 * n))) -
              (∑ t ∈ Finset.range j, (Real.log (1 - (t : ℝ) / n) - (-(t : ℝ) / n))))
            (β * (Real.log (1 - (j : ℝ) / n) - (-(j : ℝ) / n)))
          have h12' := abs_sub
            (∑ t ∈ Finset.Icc 1 j, (Real.log (1 + (t : ℝ) / (4 * n)) - (t : ℝ) / (4 * n)))
            (∑ t ∈ Finset.range j, (Real.log (1 - (t : ℝ) / n) - (-(t : ℝ) / n)))
          linarith
        _ ≤ (j : ℝ) ^ 3 / (16 * (n : ℝ) ^ 2) + (j : ℝ) ^ 3 / (3 * (n : ℝ) ^ 2) +
              3 * (j : ℝ) ^ 3 / (n : ℝ) ^ 2 := by linarith
        _ ≤ 5 * (j : ℝ) ^ 3 / (n : ℝ) ^ 2 := by
          have hpos3 : 0 ≤ (j : ℝ) ^ 3 / (n : ℝ) ^ 2 := by positivity
          have hrew1 : (j : ℝ) ^ 3 / (16 * (n : ℝ) ^ 2) = (1 / 16) * ((j : ℝ) ^ 3 / (n : ℝ) ^ 2) := by ring
          have hrew2 : (j : ℝ) ^ 3 / (3 * (n : ℝ) ^ 2) = (1 / 3) * ((j : ℝ) ^ 3 / (n : ℝ) ^ 2) := by ring
          have hrew3 : 3 * (j : ℝ) ^ 3 / (n : ℝ) ^ 2 = 3 * ((j : ℝ) ^ 3 / (n : ℝ) ^ 2) := by ring
          have hrew5 : 5 * (j : ℝ) ^ 3 / (n : ℝ) ^ 2 = 5 * ((j : ℝ) ^ 3 / (n : ℝ) ^ 2) := by ring
          rw [hrew1, hrew2, hrew3, hrew5]
          linarith
    have hu_le : |u| ≤ 5 * (j : ℝ) ^ 2 / n := by
      have h1 : |Llin β j / n| ≤ 4 * (j : ℝ) ^ 2 / n := by
        rw [abs_div, abs_of_pos hn0]
        exact div_le_div_of_nonneg_right hL (le_of_lt hn0)
      have h2 : 5 * (j : ℝ) ^ 3 / (n : ℝ) ^ 2 ≤ (j : ℝ) ^ 2 / n := by
        rw [div_le_div_iff₀ (by positivity) hn0]
        have hj2 : (0 : ℝ) ≤ (j : ℝ) ^ 2 := by positivity
        calc
          5 * (j : ℝ) ^ 3 * n = (j : ℝ) ^ 2 * (5 * j * n) := by ring
          _ ≤ (j : ℝ) ^ 2 * (n * n) := by
            refine mul_le_mul_of_nonneg_left ?_ hj2
            have : 5 * (j : ℝ) ≤ n := by nlinarith
            nlinarith
          _ = (j : ℝ) ^ 2 * (n : ℝ) ^ 2 := by ring
      have htri := abs_add_le (u - Llin β j / n) (Llin β j / n)
      rw [sub_add_cancel] at htri
      have h41 : 4 * (j : ℝ) ^ 2 / n + (j : ℝ) ^ 2 / n = 5 * (j : ℝ) ^ 2 / n := by ring
      linarith
    have hu1 : |u| ≤ 1 := by
      have h59 : 5 * (j : ℝ) ^ 2 / n ≤ 1 := by
        rw [div_le_one hn0]
        linarith
      linarith
    have hexp := exp_sub_one_sub_le hu1
    rw [← hQeq] at hexp
    have hu2 : u ^ 2 ≤ 25 * (j : ℝ) ^ 4 / (n : ℝ) ^ 2 := by
      rw [← sq_abs u]
      have hsq : |u| ^ 2 ≤ (5 * (j : ℝ) ^ 2 / n) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg u) hu_le 2
      have hrew : (5 * (j : ℝ) ^ 2 / (n : ℝ)) ^ 2 = 25 * (j : ℝ) ^ 4 / (n : ℝ) ^ 2 := by ring
      linarith
    have htri : |Q β n j - (1 + Llin β j / n)| ≤
        |Q β n j - (1 + u)| + |u - Llin β j / n| := by
      have h := abs_add_le (Q β n j - (1 + u)) (u - Llin β j / n)
      have heq : (Q β n j - (1 + u)) + (u - Llin β j / n) = Q β n j - (1 + Llin β j / n) := by ring
      rwa [heq] at h
    have hpow34 : (j : ℝ) ^ 3 ≤ (j : ℝ) ^ 4 := by
      have : 0 ≤ (j : ℝ) ^ 3 := by positivity
      nlinarith
    have hpow46 : (j : ℝ) ^ 4 ≤ (j : ℝ) ^ 6 := by
      have : (1 : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
      nlinarith [show 0 ≤ (j : ℝ) ^ 4 by positivity]
    have h32 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have h500 : 30 * (j : ℝ) ^ 4 / (n : ℝ) ^ 2 ≤ 500 * (j : ℝ) ^ 6 * (3 / 2 : ℝ) ^ j / (n : ℝ) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [show 0 ≤ (j : ℝ) ^ 6 by positivity]
    have h5_34 : 5 * (j : ℝ) ^ 3 / (n : ℝ) ^ 2 ≤ 5 * (j : ℝ) ^ 4 / (n : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h25_5 : 25 * (j : ℝ) ^ 4 / (n : ℝ) ^ 2 + 5 * (j : ℝ) ^ 4 / (n : ℝ) ^ 2 =
        30 * (j : ℝ) ^ 4 / (n : ℝ) ^ 2 := by ring
    linarith
  · push Not at h9
    have h9r : (n : ℝ) < 9 * (j : ℝ) ^ 2 := by exact_mod_cast h9
    have h1_le : 1 ≤ 81 * (j : ℝ) ^ 4 / (n : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hQ_le : Q β n j ≤ (3 / 2 : ℝ) ^ j := Q_le_pow hβ0 (by omega) hj1 hj2
    have hQ_pos : 0 ≤ Q β n j := le_of_lt (Q_pos hjn)
    have hL_le : |Llin β j / n| ≤ 4 * (j : ℝ) ^ 2 := by
      rw [abs_div, abs_of_pos hn0]
      have h1 : |Llin β j| / n ≤ |Llin β j| := div_le_self (abs_nonneg _) (by exact_mod_cast (by omega : 1 ≤ n))
      linarith
    have h32 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have htri : |Q β n j - (1 + Llin β j / n)| ≤ 6 * (j : ℝ) ^ 2 * (3 / 2 : ℝ) ^ j := by
      have hL1 : -(4 * (j : ℝ) ^ 2) ≤ Llin β j / n := (abs_le.mp hL_le).1
      have hL2 : Llin β j / n ≤ 4 * (j : ℝ) ^ 2 := (abs_le.mp hL_le).2
      have hj_sq : (1 : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
      have h6_1 : (3 / 2 : ℝ) ^ j + 1 + 4 * (j : ℝ) ^ 2 ≤ 6 * (j : ℝ) ^ 2 * (3 / 2 : ℝ) ^ j := by
        nlinarith [show 0 ≤ (j : ℝ) ^ 2 by positivity]
      rw [abs_le]
      constructor <;> linarith
    have hmul : 6 * (j : ℝ) ^ 2 * (3 / 2 : ℝ) ^ j ≤
        (6 * (j : ℝ) ^ 2 * (3 / 2 : ℝ) ^ j) * (81 * (j : ℝ) ^ 4 / (n : ℝ) ^ 2) := by
      exact le_mul_of_one_le_right (by positivity) h1_le
    have h500 : (6 * (j : ℝ) ^ 2 * (3 / 2 : ℝ) ^ j) * (81 * (j : ℝ) ^ 4 / (n : ℝ) ^ 2) ≤
        500 * (j : ℝ) ^ 6 * (3 / 2 : ℝ) ^ j / (n : ℝ) ^ 2 := by
      have : (6 * (j : ℝ) ^ 2 * (3 / 2 : ℝ) ^ j) * (81 * (j : ℝ) ^ 4 / (n : ℝ) ^ 2) =
          486 * (j : ℝ) ^ 6 * (3 / 2 : ℝ) ^ j / (n : ℝ) ^ 2 := by ring
      rw [this]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have : 0 ≤ (j : ℝ) ^ 6 * (3 / 2 : ℝ) ^ j := by positivity
      linarith
    linarith

end ProductQ

/-! ## Module 3: Stage A — Global Upper Bound `a n ≤ n! * n^3 * (4 / w)^n` -/

section StageA

lemma sum_Icc_split {M : Type*} [AddCommMonoid M] (f : ℕ → M) {a b c : ℕ}
    (hb1 : 1 ≤ b) (hab : a ≤ b) (hbc : b ≤ c + 1) :
    ∑ x ∈ Finset.Icc a c, f x = ∑ x ∈ Finset.Icc a (b - 1), f x + ∑ x ∈ Finset.Icc b c, f x := by
  rw [← Finset.Ico_succ_right_eq_Icc, ← Finset.Ico_succ_right_eq_Icc, ← Finset.Ico_succ_right_eq_Icc]
  have h1 : Order.succ (b - 1) = b := by rw [Order.succ_eq_add_one]; omega
  rw [h1]
  exact (Finset.sum_Ico_consecutive f (by omega) (by rw [Order.succ_eq_add_one]; omega)).symm

noncomputable def B (w : ℝ) (n : ℕ) : ℝ :=
  (n.factorial : ℝ) * (n : ℝ) ^ 3 * (4 / w) ^ n

lemma B_pos {w : ℝ} (hw : 0 < w) {n : ℕ} (hn : 1 ≤ n) : 0 < B w n := by
  unfold B
  have h1 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : (0 : ℝ) < 4 / w := by positivity
  positivity

private def sumRec (lo hi : ℕ) (f : ℕ → ℕ) : ℕ :=
  match hi with
  | 0 => 0
  | k + 1 => if lo ≤ k then sumRec lo k f + f k else 0

private lemma sumRec_eq_sum_Ico (lo hi : ℕ) (f : ℕ → ℕ) :
    sumRec lo hi f = ∑ k ∈ Finset.Ico lo hi, f k := by
  induction hi with
  | zero => simp [sumRec]
  | succ k ih =>
    simp only [sumRec]
    split_ifs with h
    · rw [ih, Finset.sum_Ico_succ_top h]
    · have hle : k + 1 ≤ lo := by omega
      rw [Finset.Ico_eq_empty_of_le hle, Finset.sum_empty]

private def descFacFast (n k : ℕ) : ℕ :=
  match k with
  | 0 => 1
  | k + 1 => (n - k) * descFacFast n k

private lemma descFacFast_eq (n k : ℕ) : descFacFast n k = Nat.descFactorial n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [descFacFast, ih, Nat.descFactorial_succ]

private def chooseFast (n k : ℕ) : ℕ :=
  descFacFast n k / k.factorial

private lemma chooseFast_eq (n k : ℕ) : chooseFast n k = Nat.choose n k := by
  rw [chooseFast, descFacFast_eq, Nat.choose_eq_descFactorial_div_factorial]

private def convNatOk (r : ℕ) : Bool :=
  let lhs := sumRec 1 r fun i =>
    i ^ 3 * (r - i) ^ 3 * i.factorial * (r - i).factorial
  let rhs := r ^ 3 * r.factorial
  decide (5 * lhs ≤ 4 * rhs ∧ r * lhs ≤ 7 * rhs)

private lemma conv_small_ok :
    (List.range 26).all (fun r => if 2 ≤ r then convNatOk r else true) = true := by
  decide

private def sumNatOk (n : ℕ) : Bool :=
  let lhs0 := 16 * 5 ^ n * chooseFast (5 * n) n * 71 ^ n
  let lhs1 := sumRec 1 n fun j =>
    let r := n - j
    let coef := chooseFast (4 * n + j) j * r.factorial * 71 ^ j * 500 ^ r
    let term := 16 * 5 ^ n * j * r ^ 3 +
      if 2 ≤ j ∧ 2 ≤ r then 7 * r ^ 2 * 5 ^ (r + 2) * (9 ^ j - 5 ^ j - 4 * j * 5 ^ (j - 1)) else 0
    coef * term
  let rhs := 16 * 5 ^ n * n.factorial * n ^ 3 * 500 ^ n
  decide (lhs0 + lhs1 ≤ rhs)

private lemma sum_small_ok :
    (List.range 45).all (fun n => if 1 ≤ n then sumNatOk n else true) = true := by
  decide

lemma choose_le_of_between {r k i : ℕ} (hki : k ≤ i) (hik : i ≤ r - k) :
    Nat.choose r k ≤ Nat.choose r i := by
  have hhalf : ∀ a b : ℕ, a ≤ b → 2 * b ≤ r → Nat.choose r a ≤ Nat.choose r b := by
    intro a b hab h2b
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 : Nat.choose r a ≤ Nat.choose r (a + d) := ih (by omega)
      have h2 : Nat.choose r (a + d) ≤ Nat.choose r (a + d + 1) := by
        have hmul := Nat.choose_succ_right_eq r (a + d)
        have hstep : (a + d + 1) ≤ r - (a + d) := by omega
        have hprod : Nat.choose r (a + d) * (a + d + 1) ≤
            Nat.choose r (a + d + 1) * (a + d + 1) := by
          rw [hmul]
          exact Nat.mul_le_mul_left _ hstep
        exact Nat.le_of_mul_le_mul_right hprod (by omega)
      exact le_trans h1 h2
  by_cases hi : 2 * i ≤ r
  · exact hhalf k i hki hi
  · have hir : r - i ≤ i := by omega
    have h2ri : 2 * (r - i) ≤ r := by omega
    have hkri : k ≤ r - i := by omega
    rw [← Nat.choose_symm (by omega : i ≤ r)]
    exact hhalf k (r - i) hkri h2ri

lemma choose_ge_desc_div (r k : ℕ) (_hkr : k ≤ r) :
    (Nat.choose r k : ℝ) = (Nat.descFactorial r k : ℝ) / (k.factorial : ℝ) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose r k
  have hq : (Nat.descFactorial r k : ℝ) = (k.factorial : ℝ) * (Nat.choose r k : ℝ) := by
    exact_mod_cast h
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  linarith

lemma descFactorial_five (r : ℕ) (hr : 5 ≤ r) :
    (Nat.descFactorial r 5 : ℝ) =
      (r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2) * ((r : ℝ) - 3) * ((r : ℝ) - 4) := by
  have h : Nat.descFactorial r 5 = r * (r - 1) * (r - 2) * (r - 3) * (r - 4) := by
    simp [Nat.descFactorial_succ, Nat.descFactorial_zero]
    ring
  rw [h]
  push_cast
  have h1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have h2 : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have h3 : ((r - 3 : ℕ) : ℝ) = (r : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
  have h4 : ((r - 4 : ℕ) : ℝ) = (r : ℝ) - 4 := by rw [Nat.cast_sub (by omega)]; norm_num
  rw [h1, h2, h3, h4]

private lemma B_conv_bound_large {r : ℕ} (hr26 : 26 ≤ r) :
    ∑ i ∈ Finset.Ioo 0 r, ((i * (r - i : ℕ) : ℝ) / r) ^ 3 / (Nat.choose r i : ℝ) ≤
      7 / (r : ℝ) := by
  have hr_pos : (0 : ℝ) < r := by positivity
  have hr26r : (26 : ℝ) ≤ r := by exact_mod_cast hr26
  let f : ℕ → ℝ := fun i => ((i * (r - i : ℕ) : ℝ) / r) ^ 3 / (Nat.choose r i : ℝ)
  change ∑ i ∈ Finset.Ioo 0 r, f i ≤ 7 / (r : ℝ)
  have hsplit :
      ∑ i ∈ Finset.Ioo 0 r, f i =
        (f 1 + f (r - 1)) + (f 2 + f (r - 2)) + (f 3 + f (r - 3)) + (f 4 + f (r - 4)) +
          ∑ i ∈ Finset.Icc 5 (r - 5), f i := by
    have h1 : Finset.Ioo 0 r = Finset.Icc 1 (r - 1) := by
      ext x; simp only [Finset.mem_Ioo, Finset.mem_Icc]; omega
    rw [h1]
    have hpeel : ∀ a b : ℕ, 1 ≤ a → a < b →
        ∑ i ∈ Finset.Icc a b, f i = f a + f b + ∑ i ∈ Finset.Icc (a + 1) (b - 1), f i := by
      intro a b ha1 hab
      rw [sum_Icc_split f (by omega : 1 ≤ a + 1) (by omega : a ≤ a + 1) (by omega : a + 1 ≤ b + 1)]
      simp only [Nat.add_sub_cancel, Finset.Icc_self, Finset.sum_singleton]
      rw [sum_Icc_split f (by omega : 1 ≤ b) (by omega : a + 1 ≤ b) (by omega : b ≤ b + 1),
        Finset.Icc_self, Finset.sum_singleton]
      ring
    rw [hpeel 1 (r - 1) (by omega) (by omega), hpeel 2 (r - 1 - 1) (by omega) (by omega),
      hpeel 3 (r - 1 - 1 - 1) (by omega) (by omega), hpeel 4 (r - 1 - 1 - 1 - 1) (by omega) (by omega)]
    rw [show r - 1 - 1 = r - 2 by omega, show r - 2 - 1 = r - 3 by omega,
      show r - 3 - 1 = r - 4 by omega, show r - 4 - 1 = r - 5 by omega]
    ring
  rw [hsplit]
  have hsymm : ∀ k : ℕ, k ≤ r → f (r - k) = f k := by
    intro k hk
    simp only [f, Nat.choose_symm hk, Nat.sub_sub_self hk]
    congr 2; ring
  have hf1 : f 1 ≤ 1 / (r : ℝ) := by
    simp only [f, Nat.cast_one, one_mul, Nat.choose_one_right]
    have hle : ((r - 1 : ℕ) : ℝ) / r ≤ 1 := by
      rw [div_le_one hr_pos]
      exact_mod_cast (by omega : r - 1 ≤ r)
    have hnn : 0 ≤ ((r - 1 : ℕ) : ℝ) / r := by positivity
    have hpow : (((r - 1 : ℕ) : ℝ) / r) ^ 3 ≤ 1 := pow_le_one₀ hnn hle
    exact div_le_div_of_nonneg_right hpow (le_of_lt hr_pos)
  have hf2 : f 2 ≤ 16 / ((r : ℝ) * ((r : ℝ) - 1)) := by
    simp only [f]
    have h2le : ((2 : ℝ) * ((r - 2 : ℕ) : ℝ) / r) ^ 3 ≤ 8 := by
      have h1 : (2 : ℝ) * ((r - 2 : ℕ) : ℝ) / r ≤ 2 := by
        rw [div_le_iff₀ hr_pos]
        have : ((r - 2 : ℕ) : ℝ) ≤ r := by exact_mod_cast (by omega : r - 2 ≤ r)
        linarith
      have h0 : 0 ≤ (2 : ℝ) * ((r - 2 : ℕ) : ℝ) / r := by positivity
      calc
        ((2 : ℝ) * ((r - 2 : ℕ) : ℝ) / r) ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ h0 h1 3
        _ = 8 := by norm_num
    have hch2 : (Nat.choose r 2 : ℝ) = (r : ℝ) * ((r : ℝ) - 1) / 2 := by
      have h2m : 2 * Nat.choose r 2 = r * (r - 1) := by
        rw [Nat.choose_two_right]
        rcases Nat.even_or_odd r with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · cases m with
          | zero => simp
          | succ m =>
            have : (m + 1 + (m + 1)) * (m + 1 + (m + 1) - 1) =
                2 * ((m + 1) * (2 * m + 1)) := by
              rw [show m + 1 + (m + 1) - 1 = 2 * m + 1 by omega]
              ring
            rw [this, Nat.mul_div_cancel_left _ (by omega)]
        · have : (2 * m + 1) * (2 * m + 1 - 1) = 2 * ((2 * m + 1) * m) := by
            rw [show 2 * m + 1 - 1 = 2 * m by omega]
            ring
          rw [this, Nat.mul_div_cancel_left _ (by omega)]
      have h2mr : 2 * (Nat.choose r 2 : ℝ) = (r : ℝ) * ((r : ℝ) - 1) := by
        have := congrArg (Nat.cast (R := ℝ)) h2m
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at this
        push_cast at this
        linarith
      linarith
    rw [hch2]
    have hpos_ch : 0 < (r : ℝ) * ((r : ℝ) - 1) / 2 := by nlinarith
    calc
      ((2 : ℝ) * ((r - 2 : ℕ) : ℝ) / r) ^ 3 / ((r : ℝ) * ((r : ℝ) - 1) / 2)
          ≤ 8 / ((r : ℝ) * ((r : ℝ) - 1) / 2) :=
        div_le_div_of_nonneg_right h2le (le_of_lt hpos_ch)
      _ = 16 / ((r : ℝ) * ((r : ℝ) - 1)) := by
        have hne : (r : ℝ) * ((r : ℝ) - 1) ≠ 0 := by nlinarith
        field_simp; ring
  have hf3 : f 3 ≤ 162 / ((r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2)) := by
    simp only [f]
    have h3le : ((3 : ℝ) * ((r - 3 : ℕ) : ℝ) / r) ^ 3 ≤ 27 := by
      have h1 : (3 : ℝ) * ((r - 3 : ℕ) : ℝ) / r ≤ 3 := by
        rw [div_le_iff₀ hr_pos]
        have : ((r - 3 : ℕ) : ℝ) ≤ r := by exact_mod_cast (by omega : r - 3 ≤ r)
        linarith
      have h0 : 0 ≤ (3 : ℝ) * ((r - 3 : ℕ) : ℝ) / r := by positivity
      calc
        ((3 : ℝ) * ((r - 3 : ℕ) : ℝ) / r) ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ h0 h1 3
        _ = 27 := by norm_num
    have hch3 : (Nat.choose r 3 : ℝ) = (r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2) / 6 := by
      rw [choose_ge_desc_div r 3 (by omega)]
      have hdesc : Nat.descFactorial r 3 = r * (r - 1) * (r - 2) := by
        simp [Nat.descFactorial_succ, Nat.descFactorial_zero]; ring
      rw [hdesc, show Nat.factorial 3 = 6 by decide]
      push_cast
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_sub (by omega : 2 ≤ r)]
      norm_num
    rw [hch3]
    have hpos_ch : 0 < (r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2) / 6 := by
      have : 0 < ((r : ℝ) - 1) * ((r : ℝ) - 2) := by nlinarith
      nlinarith
    calc
      ((3 : ℝ) * ((r - 3 : ℕ) : ℝ) / r) ^ 3 /
            ((r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2) / 6)
          ≤ 27 / ((r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2) / 6) :=
        div_le_div_of_nonneg_right h3le (le_of_lt hpos_ch)
      _ = 162 / ((r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2)) := by
        have hne : (r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2) ≠ 0 := by linarith
        field_simp; ring
  have hf4 : f 4 ≤ 1536 / ((r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2) * ((r : ℝ) - 3)) := by
    simp only [f]
    have h4le : ((4 : ℝ) * ((r - 4 : ℕ) : ℝ) / r) ^ 3 ≤ 64 := by
      have h1 : (4 : ℝ) * ((r - 4 : ℕ) : ℝ) / r ≤ 4 := by
        rw [div_le_iff₀ hr_pos]
        have : ((r - 4 : ℕ) : ℝ) ≤ r := by exact_mod_cast (by omega : r - 4 ≤ r)
        linarith
      have h0 : 0 ≤ (4 : ℝ) * ((r - 4 : ℕ) : ℝ) / r := by positivity
      calc
        ((4 : ℝ) * ((r - 4 : ℕ) : ℝ) / r) ^ 3 ≤ 4 ^ 3 := pow_le_pow_left₀ h0 h1 3
        _ = 64 := by norm_num
    have hch4 : (Nat.choose r 4 : ℝ) =
        (r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2) * ((r : ℝ) - 3) / 24 := by
      rw [choose_ge_desc_div r 4 (by omega)]
      have hdesc : Nat.descFactorial r 4 = r * (r - 1) * (r - 2) * (r - 3) := by
        simp [Nat.descFactorial_succ, Nat.descFactorial_zero]; ring
      rw [hdesc, show Nat.factorial 4 = 24 by decide]
      push_cast
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_sub (by omega : 2 ≤ r),
        Nat.cast_sub (by omega : 3 ≤ r)]
      norm_num
    rw [hch4]
    have hpos_ch : 0 < (r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2) * ((r : ℝ) - 3) / 24 := by
      have : 0 < ((r : ℝ) - 1) * ((r : ℝ) - 2) := by nlinarith
      have : 0 < ((r : ℝ) - 1) * ((r : ℝ) - 2) * ((r : ℝ) - 3) := by nlinarith
      nlinarith
    calc
      ((4 : ℝ) * ((r - 4 : ℕ) : ℝ) / r) ^ 3 /
            ((r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2) * ((r : ℝ) - 3) / 24)
          ≤ 64 / ((r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2) * ((r : ℝ) - 3) / 24) :=
        div_le_div_of_nonneg_right h4le (le_of_lt hpos_ch)
      _ = 1536 / ((r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2) * ((r : ℝ) - 3)) := by
        have hne : (r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2) * ((r : ℝ) - 3) ≠ 0 := by linarith
        field_simp; ring
  have hmid : ∑ i ∈ Finset.Icc 5 (r - 5), f i ≤
      (15 / 8 : ℝ) * (26 ^ 4 / (25 * 24 * 23 * 22)) / r := by
    have hch5 : (Nat.choose r 5 : ℝ) =
        (r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2) * ((r : ℝ) - 3) * ((r : ℝ) - 4) / 120 := by
      rw [choose_ge_desc_div r 5 (by omega), descFactorial_five r (by omega),
        show Nat.factorial 5 = 120 by decide]
      norm_num
    have hterm : ∀ i ∈ Finset.Icc 5 (r - 5), f i ≤
        ((r : ℝ) ^ 3 / 64) / (Nat.choose r 5 : ℝ) := by
      intro i hi
      have hi' := Finset.mem_Icc.mp hi
      have hch_ge : (Nat.choose r 5 : ℝ) ≤ Nat.choose r i := by
        exact_mod_cast choose_le_of_between hi'.1 hi'.2
      have hch5_pos : (0 : ℝ) < Nat.choose r 5 := by
        exact_mod_cast Nat.choose_pos (by omega : 5 ≤ r)
      have hnum : ((i * (r - i : ℕ) : ℝ) / r) ^ 3 ≤ (r : ℝ) ^ 3 / 64 := by
        have hri : ((r - i : ℕ) : ℝ) = (r : ℝ) - i := by rw [Nat.cast_sub (by omega)]
        have h4i : (i : ℝ) * ((r - i : ℕ) : ℝ) ≤ (r : ℝ) ^ 2 / 4 := by
          rw [hri]
          nlinarith [sq_nonneg (2 * (i : ℝ) - r)]
        have hq : (i : ℝ) * ((r - i : ℕ) : ℝ) / r ≤ (r : ℝ) / 4 := by
          rw [div_le_div_iff₀ hr_pos (by norm_num)]
          linarith
        have h0 : 0 ≤ (i : ℝ) * ((r - i : ℕ) : ℝ) / r := by positivity
        calc
          ((i * (r - i : ℕ) : ℝ) / r) ^ 3 ≤ ((r : ℝ) / 4) ^ 3 := pow_le_pow_left₀ h0 hq 3
          _ = (r : ℝ) ^ 3 / 64 := by ring
      calc
        f i ≤ ((r : ℝ) ^ 3 / 64) / (Nat.choose r i : ℝ) :=
          div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ ((r : ℝ) ^ 3 / 64) / (Nat.choose r 5 : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hch5_pos hch_ge
    have hsum_card : ∑ i ∈ Finset.Icc 5 (r - 5), f i ≤
        (r : ℝ) * (((r : ℝ) ^ 3 / 64) / (Nat.choose r 5 : ℝ)) := by
      have hc1 : ((Finset.Icc 5 (r - 5)).card : ℝ) ≤ r := by
        simp only [Nat.card_Icc]
        exact_mod_cast (by omega : r - 5 + 1 - 5 ≤ r)
      calc
        ∑ i ∈ Finset.Icc 5 (r - 5), f i
            ≤ ∑ _i ∈ Finset.Icc 5 (r - 5), (((r : ℝ) ^ 3 / 64) / (Nat.choose r 5 : ℝ)) :=
          Finset.sum_le_sum hterm
        _ = ((Finset.Icc 5 (r - 5)).card : ℝ) * (((r : ℝ) ^ 3 / 64) / (Nat.choose r 5 : ℝ)) := by
          simp
        _ ≤ (r : ℝ) * (((r : ℝ) ^ 3 / 64) / (Nat.choose r 5 : ℝ)) :=
          mul_le_mul_of_nonneg_right hc1 (by positivity)
    have hden_lb : (25 * 24 * 23 * 22 : ℝ) / 26 ^ 4 * (r : ℝ) ^ 4 ≤
        ((r : ℝ) - 1) * ((r : ℝ) - 2) * ((r : ℝ) - 3) * ((r : ℝ) - 4) := by
      have h1 : 25 / 26 * (r : ℝ) ≤ r - 1 := by linarith
      have h2 : 24 / 26 * (r : ℝ) ≤ r - 2 := by linarith
      have h3 : 23 / 26 * (r : ℝ) ≤ r - 3 := by linarith
      have h4 : 22 / 26 * (r : ℝ) ≤ r - 4 := by linarith
      have hr1_nn : 0 ≤ (r : ℝ) - 1 := by linarith
      have hr2_nn : 0 ≤ (r : ℝ) - 2 := by linarith
      have hr3_nn : 0 ≤ (r : ℝ) - 3 := by linarith
      have hm12 := mul_le_mul h1 h2 (by positivity) hr1_nn
      have hm123 := mul_le_mul hm12 h3 (by positivity) (mul_nonneg hr1_nn hr2_nn)
      have hm := mul_le_mul hm123 h4 (by positivity) (mul_nonneg (mul_nonneg hr1_nn hr2_nn) hr3_nn)
      linarith
    calc
      ∑ i ∈ Finset.Icc 5 (r - 5), f i
          ≤ (r : ℝ) * (((r : ℝ) ^ 3 / 64) / (Nat.choose r 5 : ℝ)) := hsum_card
      _ = (15 / 8 : ℝ) * (r : ℝ) ^ 3 /
            (((r : ℝ) - 1) * ((r : ℝ) - 2) * ((r : ℝ) - 3) * ((r : ℝ) - 4)) := by
          rw [hch5]
          have hne1 : (r : ℝ) - 1 ≠ 0 := by linarith
          have hne2 : (r : ℝ) - 2 ≠ 0 := by linarith
          have hne3 : (r : ℝ) - 3 ≠ 0 := by linarith
          have hne4 : (r : ℝ) - 4 ≠ 0 := by linarith
          field_simp
          ring
      _ ≤ (15 / 8 : ℝ) * (r : ℝ) ^ 3 /
            ((25 * 24 * 23 * 22 : ℝ) / 26 ^ 4 * (r : ℝ) ^ 4) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_lb
      _ = (15 / 8 : ℝ) * (26 ^ 4 / (25 * 24 * 23 * 22)) / r := by
          field_simp
  rw [hsymm 1 (by omega), hsymm 2 (by omega), hsymm 3 (by omega), hsymm 4 (by omega)]
  have hr1_ge : (25 : ℝ) ≤ (r : ℝ) - 1 := by linarith
  have hr2_ge : (24 : ℝ) ≤ (r : ℝ) - 2 := by linarith
  have hr3_ge : (23 : ℝ) ≤ (r : ℝ) - 3 := by linarith
  have h12 : (25 * 24 : ℝ) ≤ (r - 1) * (r - 2) :=
    mul_le_mul hr1_ge hr2_ge (by norm_num) (by linarith)
  have h123 : (25 * 24 * 23 : ℝ) ≤ (r - 1) * (r - 2) * (r - 3) :=
    mul_le_mul h12 hr3_ge (by norm_num) (by positivity)
  have hb2 : 16 / ((r : ℝ) * ((r : ℝ) - 1)) ≤ 16 / (25 * (r : ℝ)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by rw [mul_comm 25]; exact mul_le_mul_of_nonneg_left hr1_ge (by positivity))
  have hb3 : 162 / ((r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2)) ≤ 162 / (25 * 24 * (r : ℝ)) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    calc
      (25 * 24 : ℝ) * (r : ℝ) ≤ ((r : ℝ) - 1) * ((r : ℝ) - 2) * (r : ℝ) :=
        mul_le_mul_of_nonneg_right h12 (by positivity)
      _ = (r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2) := by ring
  have hb4 : 1536 / ((r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2) * ((r : ℝ) - 3)) ≤
      1536 / (25 * 24 * 23 * (r : ℝ)) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    calc
      (25 * 24 * 23 : ℝ) * (r : ℝ) ≤ ((r : ℝ) - 1) * ((r : ℝ) - 2) * ((r : ℝ) - 3) * (r : ℝ) :=
        mul_le_mul_of_nonneg_right h123 (by positivity)
      _ = (r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2) * ((r : ℝ) - 3) := by ring
  have hnum_tot :
      2 * (1 / (r : ℝ)) + 2 * (16 / (25 * (r : ℝ))) + 2 * (162 / (25 * 24 * (r : ℝ))) +
          2 * (1536 / (25 * 24 * 23 * (r : ℝ))) +
          (15 / 8 : ℝ) * (26 ^ 4 / (25 * 24 * 23 * 22)) / r ≤ 7 / (r : ℝ) := by
    have hrew :
        2 * (1 / (r : ℝ)) + 2 * (16 / (25 * (r : ℝ))) + 2 * (162 / (25 * 24 * (r : ℝ))) +
            2 * (1536 / (25 * 24 * 23 * (r : ℝ))) +
            (15 / 8 : ℝ) * (26 ^ 4 / (25 * 24 * 23 * 22)) / r =
          (2 + 32 / 25 + 324 / (25 * 24) + 3072 / (25 * 24 * 23) +
            (15 / 8) * (26 ^ 4 / (25 * 24 * 23 * 22))) / r := by
      ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hr_pos)
  linarith

lemma B_conv_bound {w : ℝ} (hw : 0 < w) {r : ℕ} (hr : 2 ≤ r) :
    ∑ i ∈ Finset.Ioo 0 r, B w i * B w (r - i) ≤ min (4 / 5 : ℝ) (7 / (r : ℝ)) * B w r := by
  have hBr : 0 < B w r := B_pos hw (by omega)
  have hrew :
      ∑ i ∈ Finset.Ioo 0 r, B w i * B w (r - i) =
        (∑ i ∈ Finset.Ioo 0 r, ((i * (r - i : ℕ) : ℝ) / r) ^ 3 / (Nat.choose r i : ℝ)) * B w r := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_Ioo.mp hi
    have hir : i ≤ r := by omega
    have hch : (Nat.choose r i : ℝ) * (i.factorial : ℝ) * ((r - i).factorial : ℝ) =
        (r.factorial : ℝ) := by
      exact_mod_cast (by
        have := Nat.choose_mul_factorial_mul_factorial hir
        linarith)
    have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hc0 : (Nat.choose r i : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (Nat.choose_pos hir)
    have hpow : (4 / w) ^ i * (4 / w) ^ (r - i) = (4 / w) ^ r := by
      rw [← pow_add, Nat.add_sub_of_le hir]
    simp only [B]
    have hsub : ((r - i : ℕ) : ℝ) = (r : ℝ) - i := by rw [Nat.cast_sub hir]
    calc
      (i.factorial : ℝ) * (i : ℝ) ^ 3 * (4 / w) ^ i *
          (((r - i).factorial : ℝ) * ((r - i : ℕ) : ℝ) ^ 3 * (4 / w) ^ (r - i))
          = ((i.factorial : ℝ) * ((r - i).factorial : ℝ)) *
              ((i : ℝ) * ((r - i : ℕ) : ℝ)) ^ 3 * ((4 / w) ^ i * (4 / w) ^ (r - i)) := by ring
      _ = ((r.factorial : ℝ) / (Nat.choose r i : ℝ)) *
            ((i : ℝ) * ((r - i : ℕ) : ℝ)) ^ 3 * (4 / w) ^ r := by
          rw [hpow, ← hch]
          field_simp
      _ = ((i : ℝ) * ((r - i : ℕ) : ℝ) / r) ^ 3 / (Nat.choose r i : ℝ) *
            ((r.factorial : ℝ) * (r : ℝ) ^ 3 * (4 / w) ^ r) := by
          field_simp
  rw [hrew]
  refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hBr)
  by_cases hr26 : r < 26
  · have hok := List.all_eq_true.mp conv_small_ok r (List.mem_range.mpr hr26)
    simp only [hr, ↓reduceIte, convNatOk, decide_eq_true_eq] at hok
    rcases hok with ⟨h5, h7⟩
    have hIco : Finset.Ico 1 r = Finset.Ioo 0 r := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_Ioo]; omega
    have h5r : 5 * (∑ i ∈ Finset.Ioo 0 r,
        ((i ^ 3 * (r - i) ^ 3 * i.factorial * (r - i).factorial : ℕ) : ℝ)) ≤
        4 * ((r : ℝ) ^ 3 * (r.factorial : ℝ)) := by
      have h5' : 5 * (sumRec 1 r fun i =>
          i ^ 3 * (r - i) ^ 3 * i.factorial * (r - i).factorial) ≤ 4 * (r ^ 3 * r.factorial) := h5
      rw [sumRec_eq_sum_Ico, hIco] at h5'
      exact_mod_cast h5'
    have h7r : (r : ℝ) * (∑ i ∈ Finset.Ioo 0 r,
        ((i ^ 3 * (r - i) ^ 3 * i.factorial * (r - i).factorial : ℕ) : ℝ)) ≤
        7 * ((r : ℝ) ^ 3 * (r.factorial : ℝ)) := by
      have h7' : r * (sumRec 1 r fun i =>
          i ^ 3 * (r - i) ^ 3 * i.factorial * (r - i).factorial) ≤ 7 * (r ^ 3 * r.factorial) := h7
      rw [sumRec_eq_sum_Ico, hIco] at h7'
      exact_mod_cast h7'
    have hsum_eq :
        ∑ i ∈ Finset.Ioo 0 r, ((i * (r - i : ℕ) : ℝ) / r) ^ 3 / (Nat.choose r i : ℝ) =
          (∑ i ∈ Finset.Ioo 0 r,
            ((i ^ 3 * (r - i) ^ 3 * i.factorial * (r - i).factorial : ℕ) : ℝ)) /
            ((r : ℝ) ^ 3 * (r.factorial : ℝ)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_Ioo.mp hi
      have hir : i ≤ r := by omega
      have hch : (Nat.choose r i : ℝ) * (i.factorial : ℝ) * ((r - i).factorial : ℝ) =
          (r.factorial : ℝ) := by
        exact_mod_cast (by have := Nat.choose_mul_factorial_mul_factorial hir; linarith)
      have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hc0 : (Nat.choose r i : ℝ) ≠ 0 := by
        exact_mod_cast Nat.ne_of_gt (Nat.choose_pos hir)
      have hf1 : (i.factorial : ℝ) ≠ 0 := by positivity
      have hf2 : ((r - i).factorial : ℝ) ≠ 0 := by positivity
      push_cast
      rw [← hch]
      field_simp
    rw [hsum_eq, le_min_iff]
    have hden : (0 : ℝ) < (r : ℝ) ^ 3 * (r.factorial : ℝ) := by positivity
    have hr0 : (0 : ℝ) < r := by positivity
    constructor
    · rw [div_le_div_iff₀ hden (by norm_num)]
      linarith
    · rw [div_le_div_iff₀ hden hr0]
      linarith
  · push Not at hr26
    have hr_pos : (0 : ℝ) < r := by positivity
    have hr26r : (26 : ℝ) ≤ r := by exact_mod_cast hr26
    have h7 : ∑ i ∈ Finset.Ioo 0 r, ((i * (r - i : ℕ) : ℝ) / r) ^ 3 / (Nat.choose r i : ℝ) ≤
        7 / (r : ℝ) := B_conv_bound_large hr26
    refine le_min ?_ h7
    have : 7 / (r : ℝ) ≤ 4 / 5 := by
      rw [div_le_div_iff₀ hr_pos (by norm_num)]
      linarith
    linarith

lemma coeff_Fps_sub_one_pow_bounds {A B_ps : PowerSeries ℚ} (hsol : IsSol A B_ps)
    {w : ℝ} (hw : 0 < w) {n : ℕ}
    (ih : ∀ k, 1 ≤ k → k < n → aSeq A k ≤ B w k) :
    (∀ s r : ℕ, 1 ≤ s → 1 ≤ r → r < n →
        ((Fps A - 1) ^ s).coeff r ≤ (4 / 5 : ℝ) ^ (s - 1) * B w r) ∧
      (∀ s r : ℕ, 2 ≤ s → 2 ≤ r → r < n →
        ((Fps A - 1) ^ s).coeff r ≤ (7 / (r : ℝ)) * (4 / 5 : ℝ) ^ (s - 2) * B w r) := by
  let G : PowerSeries ℝ := Fps A - 1
  have hG0 : G.coeff 0 = 0 := by
    simp [G, Fps, aSeq_zero hsol]
  have hG_eq : ∀ k : ℕ, 1 ≤ k → G.coeff k = aSeq A k := by
    intro k hk
    have hk0 : k ≠ 0 := by omega
    simp [G, Fps, PowerSeries.coeff_one, hk0]
  have hG_nonneg : ∀ r : ℕ, 0 ≤ G.coeff r := by
    intro r
    rcases eq_or_ne r 0 with rfl | hr0
    · rw [hG0]
    · rw [hG_eq r (Nat.one_le_iff_ne_zero.mpr hr0)]
      exact le_of_lt (aSeq_pos hsol r)
  have hpow_nonneg : ∀ s r : ℕ, 0 ≤ (G ^ s).coeff r := by
    intro s
    induction s with
    | zero => intro r; simp [PowerSeries.coeff_one]; split_ifs <;> norm_num
    | succ s ihs =>
      intro r
      rw [pow_succ, coeff_mul_range]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (ihs i) (hG_nonneg (r - i))
  have h1 : ∀ s r : ℕ, 1 ≤ s → 1 ≤ r → r < n →
      (G ^ s).coeff r ≤ (4 / 5 : ℝ) ^ (s - 1) * B w r := by
    intro s
    induction s with
    | zero => intro r hs; omega
    | succ s ihs =>
      intro r _ hr1 hrn
      rcases eq_or_ne s 0 with rfl | hs0
      · rw [zero_add, pow_one, Nat.sub_self, pow_zero, one_mul, hG_eq r hr1]
        exact ih r hr1 hrn
      · have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr hs0
        rw [pow_succ, coeff_mul_range]
        have hsplit :
            ∑ i ∈ Finset.range (r + 1), (G ^ s).coeff i * G.coeff (r - i) =
              ∑ i ∈ Finset.Ioo 0 r, (G ^ s).coeff i * G.coeff (r - i) := by
          symm
          refine Finset.sum_subset (fun i hi => by
            simp only [Finset.mem_Ioo, Finset.mem_range] at hi ⊢; omega) ?_
          intro i hi hni
          simp only [Finset.mem_range, Finset.mem_Ioo, not_and, not_lt] at hi hni
          rcases eq_or_ne i 0 with rfl | hi0
          · have : (G ^ s).coeff 0 = 0 := coeff_pow_eq_zero_of_lt hG0 hs1
            rw [this, zero_mul]
          · have hir : r ≤ i := hni (Nat.pos_of_ne_zero hi0)
            have : r - i = 0 := by omega
            rw [this, hG0, mul_zero]
        rw [hsplit]
        have hsum_le :
            ∑ i ∈ Finset.Ioo 0 r, (G ^ s).coeff i * G.coeff (r - i) ≤
              (4 / 5 : ℝ) ^ (s - 1) * ∑ i ∈ Finset.Ioo 0 r, B w i * B w (r - i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' := Finset.mem_Ioo.mp hi
          have hg1 : (G ^ s).coeff i ≤ (4 / 5 : ℝ) ^ (s - 1) * B w i :=
            ihs i hs1 hi'.1 (by omega)
          have hg2 : G.coeff (r - i) ≤ B w (r - i) := by
            rw [hG_eq (r - i) (by omega)]
            exact ih (r - i) (by omega) (by omega)
          calc
            (G ^ s).coeff i * G.coeff (r - i)
                ≤ ((4 / 5 : ℝ) ^ (s - 1) * B w i) * B w (r - i) :=
              mul_le_mul hg1 hg2 (hG_nonneg _) (mul_nonneg (by positivity) (le_of_lt (B_pos hw hi'.1)))
            _ = (4 / 5 : ℝ) ^ (s - 1) * (B w i * B w (r - i)) := by ring
        rcases le_or_gt r 1 with hr1' | hr2
        · have : Finset.Ioo 0 r = ∅ := by ext x; simp; omega
          rw [this, Finset.sum_empty] at hsplit ⊢
          have hBr := B_pos hw hr1
          positivity
        · have hconv := le_trans (B_conv_bound hw hr2)
            (mul_le_mul_of_nonneg_right (min_le_left _ _) (le_of_lt (B_pos hw hr1)))
          calc
            ∑ i ∈ Finset.Ioo 0 r, (G ^ s).coeff i * G.coeff (r - i)
                ≤ (4 / 5 : ℝ) ^ (s - 1) * ∑ i ∈ Finset.Ioo 0 r, B w i * B w (r - i) := hsum_le
            _ ≤ (4 / 5 : ℝ) ^ (s - 1) * ((4 / 5 : ℝ) * B w r) :=
              mul_le_mul_of_nonneg_left hconv (by positivity)
            _ = (4 / 5 : ℝ) ^ (s + 1 - 1) * B w r := by
              rw [Nat.add_sub_cancel, show s = (s - 1) + 1 by omega, pow_succ]
              simp only [Nat.sub_add_cancel hs1]
              ring
  refine ⟨h1, ?_⟩
  intro s r hs2 hr2 hrn
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 2 := ⟨s - 2, by omega⟩
  rw [show k + 2 = (k + 1) + 1 by omega, pow_succ, coeff_mul_range]
  have hsplit :
      ∑ i ∈ Finset.range (r + 1), (G ^ (k + 1)).coeff i * G.coeff (r - i) =
        ∑ i ∈ Finset.Ioo 0 r, (G ^ (k + 1)).coeff i * G.coeff (r - i) := by
    symm
    refine Finset.sum_subset (fun i hi => by
      simp only [Finset.mem_Ioo, Finset.mem_range] at hi ⊢; omega) ?_
    intro i hi hni
    simp only [Finset.mem_range, Finset.mem_Ioo, not_and, not_lt] at hi hni
    rcases eq_or_ne i 0 with rfl | hi0
    · have : (G ^ (k + 1)).coeff 0 = 0 := coeff_pow_eq_zero_of_lt hG0 (by omega)
      rw [this, zero_mul]
    · have hir : r ≤ i := hni (Nat.pos_of_ne_zero hi0)
      have : r - i = 0 := by omega
      rw [this, hG0, mul_zero]
  rw [hsplit]
  have hsum_le :
      ∑ i ∈ Finset.Ioo 0 r, (G ^ (k + 1)).coeff i * G.coeff (r - i) ≤
        (4 / 5 : ℝ) ^ k * ∑ i ∈ Finset.Ioo 0 r, B w i * B w (r - i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_Ioo.mp hi
    have hg1 : (G ^ (k + 1)).coeff i ≤ (4 / 5 : ℝ) ^ k * B w i := by
      simpa using h1 (k + 1) i (by omega) hi'.1 (by omega)
    have hg2 : G.coeff (r - i) ≤ B w (r - i) := by
      rw [hG_eq (r - i) (by omega)]
      exact ih (r - i) (by omega) (by omega)
    calc
      (G ^ (k + 1)).coeff i * G.coeff (r - i)
          ≤ ((4 / 5 : ℝ) ^ k * B w i) * B w (r - i) :=
        mul_le_mul hg1 hg2 (hG_nonneg _) (mul_nonneg (by positivity) (le_of_lt (B_pos hw hi'.1)))
      _ = (4 / 5 : ℝ) ^ k * (B w i * B w (r - i)) := by ring
  have hr1 : 1 ≤ r := by omega
  have hconv := le_trans (B_conv_bound hw hr2)
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt (B_pos hw hr1)))
  calc
    ∑ i ∈ Finset.Ioo 0 r, (G ^ (k + 1)).coeff i * G.coeff (r - i)
        ≤ (4 / 5 : ℝ) ^ k * ∑ i ∈ Finset.Ioo 0 r, B w i * B w (r - i) := hsum_le
    _ ≤ (4 / 5 : ℝ) ^ k * ((7 / (r : ℝ)) * B w r) :=
      mul_le_mul_of_nonneg_left hconv (by positivity)
    _ = (7 / (r : ℝ)) * (4 / 5 : ℝ) ^ (k + 1 + 1 - 2) * B w r := by
      rw [show k + 1 + 1 - 2 = k by omega]
      ring

private lemma coeff_mul_natCast (P : PowerSeries ℝ) (c r : ℕ) :
    (P * (c : PowerSeries ℝ)).coeff r = P.coeff r * (c : ℝ) := by
  rw [← map_natCast PowerSeries.C, PowerSeries.coeff_mul_C]

lemma coeff_Fps_pow_le {A B_ps : PowerSeries ℚ} (hsol : IsSol A B_ps)
    {w : ℝ} (hw : 0 < w) {n : ℕ}
    (ih : ∀ k, 1 ≤ k → k < n → aSeq A k ≤ B w k)
    {j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) :
    ((Fps A) ^ j).coeff (n - j) ≤
      ((j : ℝ) + if 2 ≤ j ∧ 2 ≤ n - j then
        (7 / ((n - j : ℕ) : ℝ)) * (((9 / 5 : ℝ) ^ j - 1 - (j : ℝ) * (4 / 5)) / (4 / 5) ^ 2)
      else 0) * B w (n - j) := by
  let G : PowerSeries ℝ := Fps A - 1
  have hF_eq : Fps A = G + 1 := by simp [G]
  have hG0 : G.coeff 0 = 0 := by simp [G, Fps, aSeq_zero hsol]
  obtain ⟨hb1, hb2⟩ := coeff_Fps_sub_one_pow_bounds hsol hw ih
  have hr1 : 1 ≤ n - j := by omega
  have hrn : n - j < n := by omega
  rw [hF_eq, add_pow]
  simp only [one_pow, mul_one, map_sum, coeff_mul_natCast]
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, PowerSeries.coeff_one,
    show n - j ≠ 0 by omega, ↓reduceIte, zero_mul, add_zero]
  rw [show j = (j - 1) + 1 by omega, Finset.sum_range_succ', show j - 1 + 1 = j by omega]
  simp only [zero_add, Nat.choose_one_right, Nat.cast_one, pow_one]
  have hterm1 : G.coeff (n - j) * (j : ℝ) ≤ (j : ℝ) * B w (n - j) := by
    have := hb1 1 (n - j) le_rfl hr1 hrn
    simp only [pow_one, Nat.sub_self, pow_zero, one_mul] at this
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have htail_eq :
      ∑ x ∈ Finset.range (j - 1),
          (G ^ (x + 1 + 1)).coeff (n - j) * (Nat.choose j (x + 1 + 1) : ℝ) =
        ∑ s ∈ Finset.Icc 2 j, (Nat.choose j s : ℝ) * (G ^ s).coeff (n - j) := by
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    have hsub : Order.succ j - 2 = j - 1 := by rw [Order.succ_eq_add_one]; omega
    rw [hsub]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [show 2 + x = x + 1 + 1 by omega, mul_comm]
  rw [htail_eq]
  have hbin : ∑ s ∈ Finset.Icc 2 j, (Nat.choose j s : ℝ) * (4 / 5 : ℝ) ^ (s - 2) =
      ((9 / 5 : ℝ) ^ j - 1 - (j : ℝ) * (4 / 5)) / (4 / 5) ^ 2 := by
    have hpow9 : (9 / 5 : ℝ) ^ j = ((4 / 5 : ℝ) + 1) ^ j := by norm_num
    rw [hpow9, add_pow]
    have hsum_rng : ∑ s ∈ Finset.range (j + 1), (4 / 5 : ℝ) ^ s * (1 : ℝ) ^ (j - s) * (Nat.choose j s : ℝ) =
        1 + (j : ℝ) * (4 / 5) + ∑ s ∈ Finset.Icc 2 j, (Nat.choose j s : ℝ) * (4 / 5 : ℝ) ^ s := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.sub_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
      rw [show j = (j - 1) + 1 by omega, Finset.sum_range_succ', show j - 1 + 1 = j by omega]
      simp only [zero_add, pow_one, Nat.choose_one_right, one_pow, mul_one]
      have hsub2 :
          ∑ x ∈ Finset.range (j - 1),
              (4 / 5 : ℝ) ^ (x + 1 + 1) * (1 : ℝ) ^ (j - (x + 1 + 1)) * (Nat.choose j (x + 1 + 1) : ℝ) =
            ∑ s ∈ Finset.Icc 2 j, (Nat.choose j s : ℝ) * (4 / 5 : ℝ) ^ s := by
        rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
        have hs : Order.succ j - 2 = j - 1 := by rw [Order.succ_eq_add_one]; omega
        rw [hs]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [show 2 + x = x + 1 + 1 by omega, one_pow, mul_one, mul_comm]
      simp only [one_pow, mul_one] at hsub2
      rw [hsub2]
      ring
    rw [hsum_rng]
    have hrew : ∑ s ∈ Finset.Icc 2 j, (Nat.choose j s : ℝ) * (4 / 5 : ℝ) ^ s =
        (4 / 5 : ℝ) ^ 2 * ∑ s ∈ Finset.Icc 2 j, (Nat.choose j s : ℝ) * (4 / 5 : ℝ) ^ (s - 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs2 := (Finset.mem_Icc.mp hs).1
      rw [show (4 / 5 : ℝ) ^ s = (4 / 5 : ℝ) ^ 2 * (4 / 5 : ℝ) ^ (s - 2) by
        rw [← pow_add, Nat.add_sub_of_le hs2]]
      ring
    rw [hrew]
    field_simp
    ring
  split_ifs with hcond
  · have hsum_le :
        ∑ s ∈ Finset.Icc 2 j, (Nat.choose j s : ℝ) * (G ^ s).coeff (n - j) ≤
          (7 / ((n - j : ℕ) : ℝ)) *
            (∑ s ∈ Finset.Icc 2 j, (Nat.choose j s : ℝ) * (4 / 5 : ℝ) ^ (s - 2)) * B w (n - j) := by
      rw [mul_assoc (7 / ((n - j : ℕ) : ℝ)), Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun s hs => ?_
      have hs2 := (Finset.mem_Icc.mp hs).1
      have h2 := hb2 s (n - j) hs2 hcond.2 hrn
      calc
        (Nat.choose j s : ℝ) * (G ^ s).coeff (n - j)
            ≤ (Nat.choose j s : ℝ) * ((7 / ((n - j : ℕ) : ℝ)) * (4 / 5 : ℝ) ^ (s - 2) * B w (n - j)) :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
        _ = 7 / ((n - j : ℕ) : ℝ) * ((Nat.choose j s : ℝ) * (4 / 5 : ℝ) ^ (s - 2) * B w (n - j)) := by
          ring
    rw [hbin] at hsum_le
    linarith
  · have hzero : ∑ s ∈ Finset.Icc 2 j, (Nat.choose j s : ℝ) * (G ^ s).coeff (n - j) = 0 := by
      refine Finset.sum_eq_zero fun s hs => ?_
      have hs2 := (Finset.mem_Icc.mp hs).1
      rcases lt_or_ge j 2 with hj2 | hj2
      · have hs' := (Finset.mem_Icc.mp hs).2; omega
      · have hr_eq1 : n - j = 1 := by omega
        rw [hr_eq1, coeff_pow_eq_zero_of_lt hG0 (by omega : 1 < s), mul_zero]
    rw [hzero, zero_add]
    simpa using hterm1

lemma coeff_Fps_pow_coarse {A B_ps : PowerSeries ℚ} (hsol : IsSol A B_ps)
    {w : ℝ} (hw : 0 < w) {n : ℕ}
    (ih : ∀ k, 1 ≤ k → k < n → aSeq A k ≤ B w k)
    {j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) :
    ((Fps A) ^ j).coeff (n - j) ≤ (5 / 4 : ℝ) * (9 / 5 : ℝ) ^ j * B w (n - j) := by
  let G : PowerSeries ℝ := Fps A - 1
  have hF_eq : Fps A = G + 1 := by simp [G]
  obtain ⟨hb1, _⟩ := coeff_Fps_sub_one_pow_bounds hsol hw ih
  have hr1 : 1 ≤ n - j := by omega
  have hrn : n - j < n := by omega
  rw [hF_eq, add_pow]
  simp only [one_pow, mul_one, map_sum, coeff_mul_natCast]
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, PowerSeries.coeff_one,
    show n - j ≠ 0 by omega, ↓reduceIte, zero_mul, add_zero]
  have hsum_le :
      ∑ x ∈ Finset.range j, (G ^ (x + 1)).coeff (n - j) * (Nat.choose j (x + 1) : ℝ) ≤
        (∑ x ∈ Finset.range j, (Nat.choose j (x + 1) : ℝ) * (4 / 5 : ℝ) ^ x) * B w (n - j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => ?_
    have hx := hb1 (x + 1) (n - j) (by omega) hr1 hrn
    simp only [Nat.add_sub_cancel] at hx
    calc
      (G ^ (x + 1)).coeff (n - j) * (Nat.choose j (x + 1) : ℝ)
          ≤ ((4 / 5 : ℝ) ^ x * B w (n - j)) * (Nat.choose j (x + 1) : ℝ) :=
        mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg _)
      _ = (Nat.choose j (x + 1) : ℝ) * (4 / 5 : ℝ) ^ x * B w (n - j) := by ring
  have hbin : ∑ x ∈ Finset.range j, (Nat.choose j (x + 1) : ℝ) * (4 / 5 : ℝ) ^ x ≤
      (5 / 4 : ℝ) * (9 / 5 : ℝ) ^ j := by
    have hpow9 : (9 / 5 : ℝ) ^ j = (4 / 5 + (1 : ℝ)) ^ j := by norm_num
    rw [hpow9, add_pow, Finset.sum_range_succ']
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
    have hmul :
        (4 / 5 : ℝ) * ∑ x ∈ Finset.range j, (Nat.choose j (x + 1) : ℝ) * (4 / 5 : ℝ) ^ x =
          ∑ x ∈ Finset.range j, (4 / 5 : ℝ) ^ (x + 1) * (1 : ℝ) ^ (j - (x + 1)) * (Nat.choose j (x + 1) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [pow_succ', one_pow, mul_one]
      ring
    simp only [one_pow, mul_one] at hmul
    linarith
  exact le_trans hsum_le (mul_le_mul_of_nonneg_right hbin (le_of_lt (B_pos hw hr1)))

lemma choose_factorial_telescoping (c : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ 3 / 10)
    {n j : ℕ} (hn : 10 ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    (Nat.choose (4 * n + j) j : ℝ) * ((n - j).factorial : ℝ) / (n.factorial : ℝ) * c ^ j ≤
      (9 / 4 : ℝ) * (1 / 2 : ℝ) ^ (min j (n - 5) - 5) := by
  have hrew :
      (Nat.choose (4 * n + j) j : ℝ) * ((n - j).factorial : ℝ) / (n.factorial : ℝ) * c ^ j =
        ∏ t ∈ Finset.Icc 1 j,
          (c * ((4 * n : ℝ) + t) / ((t : ℝ) * ((n - t + 1 : ℕ) : ℝ))) := by
    have hprod_den :
        (∏ t ∈ Finset.Icc 1 j, ((t : ℝ) * ((n - t + 1 : ℕ) : ℝ))) =
          (j.factorial : ℝ) * ((n.factorial : ℝ) / ((n - j).factorial : ℝ)) := by
      rw [Finset.prod_mul_distrib]
      congr 1
      · clear hjn hn hc hc0 c hj1
        induction j with
        | zero => simp
        | succ k ih =>
          rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1), ih, Nat.factorial_succ]
          push_cast; ring
      · rw [factorial_div_factorial_eq_prod hjn]
        have hIcc : Finset.Icc 1 j = (Finset.range j).image (· + 1) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          constructor
          · intro ⟨hx1, hxj⟩; exact ⟨x - 1, by omega, by omega⟩
          · rintro ⟨y, hy, rfl⟩; omega
        rw [hIcc, Finset.prod_image (fun x _ y _ hxy => by omega)]
        refine Finset.prod_congr rfl fun t ht => ?_
        have ht' := Finset.mem_range.mp ht
        have hsub : n - (t + 1) + 1 = n - t := by omega
        rw [hsub, Nat.cast_sub (by omega)]
    have hprod_num :
        ∏ t ∈ Finset.Icc 1 j, (c * ((4 * n : ℝ) + t)) =
          c ^ j * ((Nat.choose (4 * n + j) j : ℝ) * (j.factorial : ℝ)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, show (Finset.Icc 1 j).card = j by simp,
        choose_mul_factorial_eq_prod]
    rw [Finset.prod_div_distrib, hprod_num, hprod_den]
    have hf1 : (j.factorial : ℝ) ≠ 0 := by positivity
    have hf2 : (n.factorial : ℝ) ≠ 0 := by positivity
    have hf3 : ((n - j).factorial : ℝ) ≠ 0 := by positivity
    field_simp
  rw [hrew]
  let g : ℕ → ℝ := fun t => c * ((4 * n : ℝ) + t) / ((t : ℝ) * ((n - t + 1 : ℕ) : ℝ))
  let bd : ℕ → ℝ := fun t =>
    if t = 1 ∨ t = n then 3 / 2 else if 6 ≤ t ∧ t ≤ n - 5 then 1 / 2 else 1
  have hg_nn : ∀ t ∈ Finset.Icc 1 j, 0 ≤ g t := fun t _ => by dsimp [g]; positivity
  have hg_le : ∀ t ∈ Finset.Icc 1 j, g t ≤ bd t := by
    intro t ht
    have ht' := Finset.mem_Icc.mp ht
    have htn : t ≤ n := le_trans ht'.2 hjn
    have h4nt : (4 * n : ℝ) + t ≤ 5 * n := by
      have : (t : ℝ) ≤ n := by exact_mod_cast htn
      linarith
    have hc_num : c * ((4 * n : ℝ) + t) ≤ (3 / 2 : ℝ) * n := by
      have h1 : c * ((4 * n : ℝ) + t) ≤ (3 / 10 : ℝ) * (5 * n) :=
        mul_le_mul hc h4nt (by positivity) (by norm_num)
      linarith
    have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
    have hden_pos : (0 : ℝ) < (t : ℝ) * ((n - t + 1 : ℕ) : ℝ) := by positivity
    have hden_ge_n : (n : ℝ) ≤ (t : ℝ) * ((n - t + 1 : ℕ) : ℝ) := by
      have hnt_sub : ((n - t + 1 : ℕ) : ℝ) = (n : ℝ) - (t : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub htn, Nat.cast_one]
      rw [hnt_sub]
      have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht'.1
      have htnr : (t : ℝ) ≤ n := by exact_mod_cast htn
      nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr htnr)]
    dsimp [g, bd]
    split_ifs with h1n h65
    · rw [div_le_iff₀ hden_pos]
      nlinarith
    · have hden_ge_6 : 6 * ((n : ℝ) - 5) ≤ (t : ℝ) * ((n - t + 1 : ℕ) : ℝ) := by
        have hnt_sub : ((n - t + 1 : ℕ) : ℝ) = (n : ℝ) - (t : ℝ) + 1 := by
          rw [Nat.cast_add, Nat.cast_sub htn, Nat.cast_one]
        rw [hnt_sub]
        have h1 : (6 : ℝ) ≤ t := by exact_mod_cast h65.1
        have h2 : (t : ℝ) ≤ (n : ℝ) - 5 := by
          have : t + 5 ≤ n := by omega
          have : (t : ℝ) + 5 ≤ n := by exact_mod_cast this
          linarith
        nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
      have hn_ge_10 : (10 : ℝ) ≤ n := by exact_mod_cast hn
      have h12 : (3 / 2 : ℝ) * n ≤ (1 / 2 : ℝ) * (6 * ((n : ℝ) - 5)) := by linarith
      rw [div_le_iff₀ hden_pos]
      linarith
    · have ht2 : 2 ≤ t := by omega
      have htn1 : t ≤ n - 1 := by omega
      have hden_ge_2 : 2 * ((n : ℝ) - 1) ≤ (t : ℝ) * ((n - t + 1 : ℕ) : ℝ) := by
        have hnt_sub : ((n - t + 1 : ℕ) : ℝ) = (n : ℝ) - (t : ℝ) + 1 := by
          rw [Nat.cast_add, Nat.cast_sub htn, Nat.cast_one]
        rw [hnt_sub]
        have h1 : (2 : ℝ) ≤ t := by exact_mod_cast ht2
        have h2 : (t : ℝ) ≤ (n : ℝ) - 1 := by
          have : t + 1 ≤ n := by omega
          have : (t : ℝ) + 1 ≤ n := by exact_mod_cast this
          linarith
        nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
      have hn_ge_10 : (10 : ℝ) ≤ n := by exact_mod_cast hn
      have h21 : (3 / 2 : ℝ) * n ≤ 2 * ((n : ℝ) - 1) := by linarith
      rw [div_le_iff₀ hden_pos]
      linarith
  have hprod_le : ∏ t ∈ Finset.Icc 1 j, g t ≤ ∏ t ∈ Finset.Icc 1 j, bd t :=
    Finset.prod_le_prod hg_nn hg_le
  let S1 := (Finset.Icc 1 j).filter (fun t => t = 1 ∨ t = n)
  let S2 := (Finset.Icc 1 j).filter (fun t => ¬ (t = 1 ∨ t = n) ∧ (6 ≤ t ∧ t ≤ n - 5))
  have hprod_bd :
      ∏ t ∈ Finset.Icc 1 j, bd t = (3 / 2 : ℝ) ^ S1.card * (1 / 2 : ℝ) ^ S2.card := by
    have hsplit1 :
        ∏ t ∈ Finset.Icc 1 j, bd t =
          (∏ t ∈ S1, bd t) * ∏ t ∈ (Finset.Icc 1 j).filter (fun t => ¬ (t = 1 ∨ t = n)), bd t := by
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 j) (fun t => t = 1 ∨ t = n) bd]
    have hp1 : ∏ t ∈ S1, bd t = (3 / 2 : ℝ) ^ S1.card := by
      calc
        ∏ t ∈ S1, bd t = ∏ _t ∈ S1, (3 / 2 : ℝ) := by
          refine Finset.prod_congr rfl fun t ht => ?_
          have ht' := (Finset.mem_filter.mp ht).2
          simp [bd, ht']
        _ = (3 / 2 : ℝ) ^ S1.card := Finset.prod_const _
    have hsplit2 :
        ∏ t ∈ (Finset.Icc 1 j).filter (fun t => ¬ (t = 1 ∨ t = n)), bd t =
          (∏ t ∈ S2, bd t) *
            ∏ t ∈ ((Finset.Icc 1 j).filter (fun t => ¬ (t = 1 ∨ t = n))).filter
              (fun t => ¬ (6 ≤ t ∧ t ≤ n - 5)), bd t := by
      rw [← Finset.prod_filter_mul_prod_filter_not _ (fun t => 6 ≤ t ∧ t ≤ n - 5) bd]
      simp only [S2, Finset.filter_filter]
    have hp2 : ∏ t ∈ S2, bd t = (1 / 2 : ℝ) ^ S2.card := by
      calc
        ∏ t ∈ S2, bd t = ∏ _t ∈ S2, (1 / 2 : ℝ) := by
          refine Finset.prod_congr rfl fun t ht => ?_
          have ht' := (Finset.mem_filter.mp ht).2
          simp [bd, ht'.1, ht'.2]
        _ = (1 / 2 : ℝ) ^ S2.card := by simp
    have hp3 :
        ∏ t ∈ ((Finset.Icc 1 j).filter (fun t => ¬ (t = 1 ∨ t = n))).filter
            (fun t => ¬ (6 ≤ t ∧ t ≤ n - 5)), bd t = 1 := by
      refine Finset.prod_eq_one fun t ht => ?_
      have ht' := Finset.mem_filter.mp ht
      have ht'' := (Finset.mem_filter.mp ht'.1).2
      simp [bd, ht'', ht'.2]
    rw [hsplit1, hp1, hsplit2, hp2, hp3, mul_one]
  have hS1_card : S1.card ≤ 2 := by
    have hsub : S1 ⊆ ({1, n} : Finset ℕ) := by
      intro t ht
      simp only [S1, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
      exact ht.2
    exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
  have hS2_card : min j (n - 5) - 5 ≤ S2.card := by
    have hsub : Finset.Icc 6 (min j (n - 5)) ⊆ S2 := by
      intro t ht
      simp only [Finset.mem_Icc, S2, Finset.mem_filter] at ht ⊢
      refine ⟨⟨by omega, by omega⟩, ⟨by omega, ⟨ht.1, le_trans ht.2 (min_le_right _ _)⟩⟩⟩
    have hcard := Finset.card_le_card hsub
    simp only [Nat.card_Icc] at hcard
    omega
  have hp1_le : (3 / 2 : ℝ) ^ S1.card ≤ 9 / 4 := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) hS1_card
    norm_num at h ⊢
    exact h
  have hp2_le : (1 / 2 : ℝ) ^ S2.card ≤ (1 / 2 : ℝ) ^ (min j (n - 5) - 5) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hS2_card
  have hmul : (3 / 2 : ℝ) ^ S1.card * (1 / 2 : ℝ) ^ S2.card ≤
      (9 / 4 : ℝ) * (1 / 2 : ℝ) ^ (min j (n - 5) - 5) :=
    mul_le_mul hp1_le hp2_le (by positivity) (by norm_num)
  linarith

lemma pow_three_mul_23_le_two_pow :
    ∀ k : ℕ, 22 ≤ k → (2 * (k : ℝ) + 1) ^ 3 * 23 ≤ (2 : ℝ) ^ k := by
  intro k hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero => norm_num
  | succ d ih =>
    set x : ℝ := 2 * ((22 + d : ℕ) : ℝ) + 1
    have hx : 45 ≤ x := by dsimp [x]; push_cast; linarith
    have hx_eq : 2 * ((22 + (d + 1) : ℕ) : ℝ) + 1 = x + 2 := by
      dsimp [x]; push_cast; ring
    have hstep : (x + 2) ^ 3 ≤ 2 * x ^ 3 := by
      nlinarith [sq_nonneg x]
    calc
      (2 * ((22 + (d + 1) : ℕ) : ℝ) + 1) ^ 3 * 23
          = (x + 2) ^ 3 * 23 := by rw [hx_eq]
      _ ≤ (2 * x ^ 3) * 23 := by linarith
      _ = 2 * ((2 * ((22 + d : ℕ) : ℝ) + 1) ^ 3 * 23) := by dsimp [x]; ring
      _ ≤ 2 * (2 : ℝ) ^ (22 + d) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (2 : ℝ) ^ (22 + (d + 1)) := by rw [← add_assoc, pow_succ']

private lemma aSeq_le_B_hi {A B_ps : PowerSeries ℚ} (hsol : IsSol A B_ps)
    {w : ℝ} (hw : w * Real.exp w = 1) {n : ℕ} (hn45 : 45 ≤ n)
    (ih : ∀ k, 1 ≤ k → k < n → aSeq A k ≤ B w k) :
    ∑ j ∈ Finset.Icc (n / 2 + 1) n,
        (Nat.choose (4 * n + j) j : ℝ) * ((Fps A) ^ j).coeff (n - j) / B w n ≤
      2 / (n : ℝ) ^ 2 := by
  have hw_pos : 0 < w := w_pos hw
  have hw_bounds := w_bounds hw
  have hn1 : 1 ≤ n := by omega
  have hn10 : 10 ≤ n := by omega
  have hBn_pos : 0 < B w n := B_pos hw_pos hn1
  have hF0 : ((Fps A) ^ n).coeff 0 = 1 := by
    have h0 : (Fps A).coeff 0 = 1 := by simp [Fps, aSeq_zero hsol]
    clear ih hn45 hn10 hn1 hBn_pos
    induction n with
    | zero => simp
    | succ k ihk =>
      rw [pow_succ, coeff_mul_range, Finset.sum_range_one]
      simp [ihk, h0]
  have hterm_hi : ∀ j ∈ Finset.Icc (n / 2 + 1) n,
      (Nat.choose (4 * n + j) j : ℝ) * ((Fps A) ^ j).coeff (n - j) / B w n ≤
        (45 / 16 : ℝ) * (1 / 2 : ℝ) ^ (n / 2 - 4) := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    have hc_le : (9 / 5 : ℝ) * w / 4 ≤ 3 / 10 := by linarith [hw_bounds.2]
    have hpow_le :
        (Nat.choose (4 * n + j) j : ℝ) * ((Fps A) ^ j).coeff (n - j) / B w n ≤
          (5 / 4 : ℝ) *
            ((Nat.choose (4 * n + j) j : ℝ) * ((n - j).factorial : ℝ) / (n.factorial : ℝ) *
              ((9 / 5 : ℝ) * w / 4) ^ j) := by
      rcases eq_or_lt_of_le hj'.2 with hjn_eq | hjn
      · rw [hjn_eq, Nat.sub_self, hF0, mul_one, Nat.factorial_zero, Nat.cast_one, mul_one]
        simp only [B]
        have h4w_eq : ((4 / w : ℝ) ^ n)⁻¹ = (w / 4) ^ n := by
          rw [← inv_pow, inv_div]
        have hdiv : (Nat.choose (4 * n + n) n : ℝ) / ((n.factorial : ℝ) * (n : ℝ) ^ 3 * (4 / w) ^ n) =
            ((Nat.choose (4 * n + n) n : ℝ) / (n.factorial : ℝ) * (w / 4) ^ n) / (n : ℝ) ^ 3 := by
          rw [div_eq_mul_inv, mul_inv, mul_inv, h4w_eq]; ring
        rw [hdiv]
        have hn3_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 3 :=
          one_le_pow₀ (by exact_mod_cast hn1 : (1 : ℝ) ≤ n)
        have hle1 : ((Nat.choose (4 * n + n) n : ℝ) / (n.factorial : ℝ) * (w / 4) ^ n) / (n : ℝ) ^ 3 ≤
            (Nat.choose (4 * n + n) n : ℝ) / (n.factorial : ℝ) * (w / 4) ^ n :=
          div_le_self (by positivity) hn3_ge1
        have h95 : (1 : ℝ) ≤ (5 / 4 : ℝ) * (9 / 5 : ℝ) ^ n := by
          have : (1 : ℝ) ≤ (9 / 5 : ℝ) ^ n := one_le_pow₀ (by norm_num)
          linarith
        have hmul_eq : (5 / 4 : ℝ) * ((Nat.choose (4 * n + n) n : ℝ) / (n.factorial : ℝ) *
              ((9 / 5 : ℝ) * w / 4) ^ n) =
            ((5 / 4 : ℝ) * (9 / 5 : ℝ) ^ n) *
              ((Nat.choose (4 * n + n) n : ℝ) / (n.factorial : ℝ) * (w / 4) ^ n) := by
          rw [show (9 / 5 : ℝ) * w / 4 = (9 / 5) * (w / 4) by ring, mul_pow]
          ring
        rw [hmul_eq]
        exact le_trans hle1 (le_mul_of_one_le_left (by positivity) h95)
      · have hFc := coeff_Fps_pow_coarse hsol hw_pos ih (by omega) hjn
        have hr_le : ((n - j : ℕ) : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := by
          have : ((n - j : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : n - j ≤ n)
          exact pow_le_pow_left₀ (by positivity) this 3
        have hB_le : B w (n - j) / B w n ≤
            ((n - j).factorial : ℝ) / (n.factorial : ℝ) * (w / 4) ^ j := by
          simp only [B]
          have hpow_div : (4 / w) ^ (n - j) / (4 / w) ^ n = (w / 4) ^ j := by
            have h4w : (4 / w : ℝ) ≠ 0 := by positivity
            have hn_eq : n = (n - j) + j := (Nat.sub_add_cancel (le_of_lt hjn)).symm
            conv_lhs => rhs; rw [hn_eq, pow_add]
            rw [div_mul_eq_div_div, div_self (pow_ne_zero _ h4w), one_div, ← inv_pow, inv_div]
          have hdiv_r : ((n - j : ℕ) : ℝ) ^ 3 / (n : ℝ) ^ 3 ≤ 1 := by
            rw [div_le_one (by positivity)]
            exact hr_le
          calc
            ((n - j).factorial : ℝ) * ((n - j : ℕ) : ℝ) ^ 3 * (4 / w) ^ (n - j) /
                ((n.factorial : ℝ) * (n : ℝ) ^ 3 * (4 / w) ^ n)
                = (((n - j).factorial : ℝ) / (n.factorial : ℝ) * ((4 / w) ^ (n - j) / (4 / w) ^ n)) *
                    (((n - j : ℕ) : ℝ) ^ 3 / (n : ℝ) ^ 3) := by ring
            _ ≤ (((n - j).factorial : ℝ) / (n.factorial : ℝ) * (w / 4) ^ j) * 1 := by
              rw [hpow_div]
              exact mul_le_mul_of_nonneg_left hdiv_r (by positivity)
            _ = ((n - j).factorial : ℝ) / (n.factorial : ℝ) * (w / 4) ^ j := by ring
        calc
          (Nat.choose (4 * n + j) j : ℝ) * ((Fps A) ^ j).coeff (n - j) / B w n
              ≤ (Nat.choose (4 * n + j) j : ℝ) * ((5 / 4 : ℝ) * (9 / 5 : ℝ) ^ j * B w (n - j)) /
                  B w n :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hFc (Nat.cast_nonneg _)) (le_of_lt hBn_pos)
          _ = (5 / 4 : ℝ) * ((Nat.choose (4 * n + j) j : ℝ) * (9 / 5 : ℝ) ^ j * (B w (n - j) / B w n)) := by
            ring
          _ ≤ (5 / 4 : ℝ) * ((Nat.choose (4 * n + j) j : ℝ) * (9 / 5 : ℝ) ^ j *
                (((n - j).factorial : ℝ) / (n.factorial : ℝ) * (w / 4) ^ j)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact mul_le_mul_of_nonneg_left hB_le (by positivity)
          _ = (5 / 4 : ℝ) * ((Nat.choose (4 * n + j) j : ℝ) * ((n - j).factorial : ℝ) /
                (n.factorial : ℝ) * ((9 / 5 : ℝ) * w / 4) ^ j) := by
            rw [show (9 / 5 : ℝ) * w / 4 = (9 / 5) * (w / 4) by ring, mul_pow]
            ring
    have htel := choose_factorial_telescoping ((9 / 5 : ℝ) * w / 4) (by positivity) hc_le
      hn10 (by omega) hj'.2
    have hexp_le : (1 / 2 : ℝ) ^ (min j (n - 5) - 5) ≤ (1 / 2 : ℝ) ^ (n / 2 - 4) := by
      apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
      omega
    calc
      (Nat.choose (4 * n + j) j : ℝ) * ((Fps A) ^ j).coeff (n - j) / B w n
          ≤ (5 / 4 : ℝ) * ((9 / 4 : ℝ) * (1 / 2 : ℝ) ^ (min j (n - 5) - 5)) :=
        le_trans hpow_le (mul_le_mul_of_nonneg_left htel (by norm_num))
      _ ≤ (5 / 4 : ℝ) * ((9 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n / 2 - 4)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le (by norm_num))
          (by norm_num)
      _ = (45 / 16 : ℝ) * (1 / 2 : ℝ) ^ (n / 2 - 4) := by ring
  have hcard : ((Finset.Icc (n / 2 + 1) n).card : ℝ) ≤ n := by
    simp only [Nat.card_Icc]
    exact_mod_cast (by omega : n + 1 - (n / 2 + 1) ≤ n)
  have hpow_bnd : (n : ℝ) * ((45 / 16 : ℝ) * (1 / 2 : ℝ) ^ (n / 2 - 4)) ≤ 2 / (n : ℝ) ^ 2 := by
    have hk22 : 22 ≤ n / 2 := by omega
    have h2p := pow_three_mul_23_le_two_pow (n / 2) hk22
    have hn_le : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
    have hn3_le : (n : ℝ) ^ 3 ≤ (2 * ((n / 2 : ℕ) : ℝ) + 1) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hn_le 3
    have h2_eq : (2 : ℝ) ^ (n / 2) = 16 * (2 : ℝ) ^ (n / 2 - 4) := by
      have : n / 2 = (n / 2 - 4) + 4 := by omega
      conv_lhs => rw [this, pow_add]
      ring
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (n / 2 - 4) := by positivity
    have hn3_bnd : (n : ℝ) ^ 3 * (45 / 16 : ℝ) ≤ 2 * (2 : ℝ) ^ (n / 2 - 4) := by
      have h1 : (n : ℝ) ^ 3 * 23 ≤ 16 * (2 : ℝ) ^ (n / 2 - 4) := by linarith
      linarith
    rw [le_div_iff₀ (by positivity)]
    have hinv : (1 / 2 : ℝ) ^ (n / 2 - 4) = ((2 : ℝ) ^ (n / 2 - 4))⁻¹ := by
      rw [one_div, inv_pow]
    rw [hinv]
    have : (n : ℝ) * ((45 / 16 : ℝ) * ((2 : ℝ) ^ (n / 2 - 4))⁻¹) * (n : ℝ) ^ 2 =
        ((n : ℝ) ^ 3 * (45 / 16 : ℝ)) * ((2 : ℝ) ^ (n / 2 - 4))⁻¹ := by ring
    rw [this, mul_inv_le_iff₀ h2_pos]
    exact hn3_bnd
  calc
    ∑ j ∈ Finset.Icc (n / 2 + 1) n,
        (Nat.choose (4 * n + j) j : ℝ) * ((Fps A) ^ j).coeff (n - j) / B w n
        ≤ ∑ _j ∈ Finset.Icc (n / 2 + 1) n, ((45 / 16 : ℝ) * (1 / 2 : ℝ) ^ (n / 2 - 4)) :=
      Finset.sum_le_sum hterm_hi
    _ = ((Finset.Icc (n / 2 + 1) n).card : ℝ) * ((45 / 16 : ℝ) * (1 / 2 : ℝ) ^ (n / 2 - 4)) := by
      simp
    _ ≤ (n : ℝ) * ((45 / 16 : ℝ) * (1 / 2 : ℝ) ^ (n / 2 - 4)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ 2 / (n : ℝ) ^ 2 := hpow_bnd

private lemma aSeq_le_B_s1 {w : ℝ} (hw : w * Real.exp w = 1) {n : ℕ} (hn45 : 45 ≤ n) :
    ∑ j ∈ Finset.Icc 1 (n / 2), (w ^ j / ((j - 1).factorial : ℝ)) * Q 3 n j ≤
      1 - (335 / 100 : ℝ) / n + (28 : ℝ) / (n : ℝ) ^ 2 := by
  have hw_pos : 0 < w := w_pos hw
  have hw_bounds := w_bounds hw
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn45r : (45 : ℝ) ≤ n := by exact_mod_cast hn45
  have hsplit1 :
      ∑ j ∈ Finset.Icc 1 (n / 2), (w ^ j / ((j - 1).factorial : ℝ)) * Q 3 n j =
        (∑ j ∈ Finset.Icc 1 6, (w ^ j / ((j - 1).factorial : ℝ)) * Q 3 n j) +
        ∑ j ∈ Finset.Icc 7 (n / 2), (w ^ j / ((j - 1).factorial : ℝ)) * Q 3 n j := by
    rw [sum_Icc_split _ (by omega : 1 ≤ 7) (by omega : 1 ≤ 7) (by omega : 7 ≤ n / 2 + 1),
      show 7 - 1 = 6 by rfl]
  have hQ3_sm : ∀ j ∈ Finset.Icc 1 6,
      Q 3 n j ≤ 1 + Llin 3 j / n + ((j : ℝ) ^ 3 / 3 + 25) / (n : ℝ) ^ 2 := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    set u := Llin 3 j / n + (j : ℝ) ^ 3 / (3 * (n : ℝ) ^ 2)
    have hQu := Q_le_exp_upper (β := 3) (n := n) (j := j) (by norm_num) (by omega) hj'.1 (by omega)
    have hL_bd : |Llin 3 j| + (j : ℝ) ^ 3 / 135 ≤ 5 := by
      rcases hj' with ⟨hj1, hj6⟩
      interval_cases j <;> (simp [Llin]; norm_num)
    have hj3_div : (j : ℝ) ^ 3 / (3 * (n : ℝ) ^ 2) ≤ ((j : ℝ) ^ 3 / 135) / (n : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hn_pos]
      have hj3_nn : 0 ≤ (j : ℝ) ^ 3 := by positivity
      have hn_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 / 45 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hn_le_sq hj3_nn]
    have h_tri : |u| ≤ |Llin 3 j / n| + |(j : ℝ) ^ 3 / (3 * (n : ℝ) ^ 2)| := abs_add_le _ _
    rw [abs_div, abs_of_pos hn_pos, abs_of_nonneg (by positivity : 0 ≤ (j : ℝ) ^ 3 / (3 * (n : ℝ) ^ 2))] at h_tri
    have hu_le : |u| ≤ 5 / (n : ℝ) := by
      have h1 : (|Llin 3 j| + (j : ℝ) ^ 3 / 135) / (n : ℝ) ≤ 5 / (n : ℝ) :=
        div_le_div_of_nonneg_right hL_bd (le_of_lt hn_pos)
      linarith [show |Llin 3 j| / (n : ℝ) + ((j : ℝ) ^ 3 / 135) / (n : ℝ) =
        (|Llin 3 j| + (j : ℝ) ^ 3 / 135) / (n : ℝ) by ring]
    have hu1 : |u| ≤ 1 := by
      have : 5 / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; linarith
      linarith
    have hexp := (abs_le.mp (exp_sub_one_sub_le hu1)).2
    have hu2 : u ^ 2 ≤ 25 / (n : ℝ) ^ 2 := by
      rw [← sq_abs u]
      have hsq := pow_le_pow_left₀ (abs_nonneg u) hu_le 2
      linarith [show (5 / (n : ℝ)) ^ 2 = 25 / (n : ℝ) ^ 2 by ring]
    have hfin : 1 + u + u ^ 2 ≤ 1 + Llin 3 j / n + ((j : ℝ) ^ 3 / 3 + 25) / (n : ℝ) ^ 2 := by
      simp only [u]
      have : (j : ℝ) ^ 3 / (3 * (n : ℝ) ^ 2) + 25 / (n : ℝ) ^ 2 =
          ((j : ℝ) ^ 3 / 3 + 25) / (n : ℝ) ^ 2 := by ring
      linarith
    linarith
  have hIcc6_le :
      ∑ j ∈ Finset.Icc (1 : ℕ) 6, (w ^ j / ((j - 1).factorial : ℝ)) * Q 3 n j ≤
        (∑ j ∈ Finset.Icc (1 : ℕ) 6, w ^ j / ((j - 1).factorial : ℝ)) +
        (∑ j ∈ Finset.Icc (1 : ℕ) 6, (w ^ j / ((j - 1).factorial : ℝ)) * (Llin 3 j / n)) +
        ∑ j ∈ Finset.Icc (1 : ℕ) 6, (w ^ j / ((j - 1).factorial : ℝ)) * (((j : ℝ) ^ 3 / 3 + 25) / (n : ℝ) ^ 2) := by
    have hsum_le :
        ∑ j ∈ Finset.Icc (1 : ℕ) 6, (w ^ j / ((j - 1).factorial : ℝ)) * Q 3 n j ≤
          ∑ j ∈ Finset.Icc (1 : ℕ) 6, (w ^ j / ((j - 1).factorial : ℝ)) *
            (1 + Llin 3 j / n + ((j : ℝ) ^ 3 / 3 + 25) / (n : ℝ) ^ 2) :=
      Finset.sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left (hQ3_sm j hj) (by positivity)
    simp only [mul_add, Finset.sum_add_distrib, mul_one] at hsum_le
    exact hsum_le
  have hL_sum :
      ∑ j ∈ Finset.Icc (1 : ℕ) 6, (w ^ j / ((j - 1).factorial : ℝ)) * (Llin 3 j / n) ≤
        -(339 / 100 : ℝ) / n := by
    have hrew : ∑ j ∈ Finset.Icc (1 : ℕ) 6, (w ^ j / ((j - 1).factorial : ℝ)) * (Llin 3 j / n) =
        (∑ j ∈ Finset.Icc (1 : ℕ) 6, (w ^ j / ((j - 1).factorial : ℝ)) * Llin 3 j) / n := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrew]
    apply div_le_div_of_nonneg_right _ (le_of_lt hn_pos)
    have h6 : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := by decide
    rw [h6]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      or_self, not_false_eq_true, Finset.sum_singleton, Llin]
    norm_num [Nat.factorial]
    have hw1 : (567 : ℝ) / 1000 < w := hw_bounds.1
    have hw2 : w < 568 / 1000 := hw_bounds.2
    have hp1 : (567 / 1000 : ℝ) ≤ w := le_of_lt hw1
    have hp2 : (567 / 1000 : ℝ) ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ (by norm_num) hp1 2
    have hp3 : (567 / 1000 : ℝ) ^ 3 ≤ w ^ 3 := pow_le_pow_left₀ (by norm_num) hp1 3
    have hp4 : (567 / 1000 : ℝ) ^ 4 ≤ w ^ 4 := pow_le_pow_left₀ (by norm_num) hp1 4
    have hp5 : (567 / 1000 : ℝ) ^ 5 ≤ w ^ 5 := pow_le_pow_left₀ (by norm_num) hp1 5
    have hq6 : w ^ 6 ≤ (568 / 1000 : ℝ) ^ 6 := pow_le_pow_left₀ (le_of_lt hw_pos) (le_of_lt hw2) 6
    linarith
  have hQ_sum :
      ∑ j ∈ Finset.Icc (1 : ℕ) 6, (w ^ j / ((j - 1).factorial : ℝ)) * (((j : ℝ) ^ 3 / 3 + 25) / (n : ℝ) ^ 2) ≤
        (28 : ℝ) / (n : ℝ) ^ 2 := by
    have hrew : ∑ j ∈ Finset.Icc (1 : ℕ) 6, (w ^ j / ((j - 1).factorial : ℝ)) * (((j : ℝ) ^ 3 / 3 + 25) / (n : ℝ) ^ 2) =
        (∑ j ∈ Finset.Icc (1 : ℕ) 6, (w ^ j / ((j - 1).factorial : ℝ)) * ((j : ℝ) ^ 3 / 3 + 25)) / (n : ℝ) ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrew]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h6 : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := by decide
    rw [h6]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      or_self, not_false_eq_true, Finset.sum_singleton]
    norm_num [Nat.factorial]
    have hw2 : w ≤ 568 / 1000 := le_of_lt hw_bounds.2
    have hp2 : w ^ 2 ≤ (568 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ (le_of_lt hw_pos) hw2 2
    have hp3 : w ^ 3 ≤ (568 / 1000 : ℝ) ^ 3 := pow_le_pow_left₀ (le_of_lt hw_pos) hw2 3
    have hp4 : w ^ 4 ≤ (568 / 1000 : ℝ) ^ 4 := pow_le_pow_left₀ (le_of_lt hw_pos) hw2 4
    have hp5 : w ^ 5 ≤ (568 / 1000 : ℝ) ^ 5 := pow_le_pow_left₀ (le_of_lt hw_pos) hw2 5
    have hp6 : w ^ 6 ≤ (568 / 1000 : ℝ) ^ 6 := pow_le_pow_left₀ (le_of_lt hw_pos) hw2 6
    linarith
  have hIcc7_le :
      ∑ j ∈ Finset.Icc 7 (n / 2), (w ^ j / ((j - 1).factorial : ℝ)) * Q 3 n j ≤
        (∑ j ∈ Finset.Icc 7 (n / 2), w ^ j / ((j - 1).factorial : ℝ)) + (3 / 100 : ℝ) / n := by
    have hQ7 : ∀ j ∈ Finset.Icc 7 (n / 2),
        (w ^ j / ((j - 1).factorial : ℝ)) * Q 3 n j ≤
          w ^ j / ((j - 1).factorial : ℝ) +
          ((j : ℝ) ^ 2 * ((3 / 2 : ℝ) * w) ^ j / ((j - 1).factorial : ℝ)) / n := by
      intro j hj
      have hj' := Finset.mem_Icc.mp hj
      have hQ := Q_le_one_add_pow (β := 3) (n := n) (j := j) (by norm_num) (by omega) (by omega) (by omega)
      have h1 := mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ w ^ j / ((j - 1).factorial : ℝ))
      rw [mul_add, mul_one] at h1
      have heq : (w ^ j / ((j - 1).factorial : ℝ)) * (((j : ℝ) ^ 2 / n) * (3 / 2 : ℝ) ^ j) =
          ((j : ℝ) ^ 2 * ((3 / 2 : ℝ) * w) ^ j / ((j - 1).factorial : ℝ)) / n := by
        rw [mul_pow]; ring
      linarith
    have hsum7 := Finset.sum_le_sum hQ7
    rw [Finset.sum_add_distrib, ← Finset.sum_div] at hsum7
    let f7 : ℕ → ℝ := fun j => (j : ℝ) ^ 2 * ((3 / 2 : ℝ) * (568 / 1000)) ^ j / ((j - 1).factorial : ℝ)
    have hf7_le : ∑ j ∈ Finset.Icc 7 (n / 2),
          (j : ℝ) ^ 2 * ((3 / 2 : ℝ) * w) ^ j / ((j - 1).factorial : ℝ) ≤
        ∑ j ∈ Finset.Icc 7 (n / 2), f7 j := by
      refine Finset.sum_le_sum fun j _ => ?_
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_left₀ (by positivity) (by linarith [hw_bounds.2]) j
    have hgeom := finite_sum_le_geom f7 7 (n / 2) (1 / 5 : ℝ)
      (fun k _ => by dsimp [f7]; positivity) (by norm_num) (by norm_num) (fun k hk => by
        dsimp [f7]
        have hk7 : (7 : ℝ) ≤ k := by exact_mod_cast hk
        have hfac : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
          have hk_eq : k = (k - 1) + 1 := by omega
          conv_lhs => rw [hk_eq, Nat.factorial_succ]
          push_cast
          rw [show ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) by exact_mod_cast hk_eq.symm]
        rw [hfac, pow_succ' _ k]
        have hratio : ((k : ℝ) + 1) ^ 2 * ((3 / 2 : ℝ) * (568 / 1000)) ≤
            (1 / 5 : ℝ) * (k : ℝ) ^ 3 := by
          nlinarith
        have hf_pos : (0 : ℝ) < (k - 1).factorial := by positivity
        have hk_pos : (0 : ℝ) < k := by positivity
        have hmul_div : ∀ a b c : ℝ, a * (b / c) = (a * b) / c := fun a b c => by ring
        rw [hmul_div (1 / 5 : ℝ), div_le_div_iff₀ (by positivity) hf_pos]
        calc
          _ = (((k : ℝ) + 1) ^ 2 * ((3 / 2 : ℝ) * (568 / 1000))) *
                  (((3 / 2 : ℝ) * (568 / 1000)) ^ k * ((k - 1).factorial : ℝ)) := by push_cast; ring
          _ ≤ ((1 / 5 : ℝ) * (k : ℝ) ^ 3) *
                  (((3 / 2 : ℝ) * (568 / 1000)) ^ k * ((k - 1).factorial : ℝ)) :=
              mul_le_mul_of_nonneg_right hratio (by positivity)
          _ = (1 / 5 : ℝ) * ((k : ℝ) ^ 2 * ((3 / 2 : ℝ) * (568 / 1000)) ^ k) *
                ((k : ℝ) * ((k - 1).factorial : ℝ)) := by ring)
    have hf7_num : f7 7 / (1 - (1 / 5 : ℝ)) ≤ 3 / 100 := by
      dsimp [f7]
      norm_num [Nat.factorial]
    have htail_div :
        (∑ j ∈ Finset.Icc 7 (n / 2),
          (j : ℝ) ^ 2 * ((3 / 2 : ℝ) * w) ^ j / ((j - 1).factorial : ℝ)) / n ≤
          (3 / 100 : ℝ) / n := by
      exact div_le_div_of_nonneg_right (le_trans hf7_le (le_trans hgeom hf7_num)) (le_of_lt hn_pos)
    linarith
  have hw_sum_le1 :
      (∑ j ∈ Finset.Icc 1 6, w ^ j / ((j - 1).factorial : ℝ)) +
        (∑ j ∈ Finset.Icc 7 (n / 2), w ^ j / ((j - 1).factorial : ℝ)) ≤ 1 := by
    have hmerge :
        (∑ j ∈ Finset.Icc 1 6, w ^ j / ((j - 1).factorial : ℝ)) +
          (∑ j ∈ Finset.Icc 7 (n / 2), w ^ j / ((j - 1).factorial : ℝ)) =
        ∑ m ∈ Finset.range (n / 2), w ^ (m + 1) / (m.factorial : ℝ) := by
      rw [← sum_Icc_split _ (by omega : 1 ≤ 7) (by omega : 1 ≤ 7) (by omega : 7 ≤ n / 2 + 1)]
      rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
        show Order.succ (n / 2) - 1 = n / 2 by rw [Order.succ_eq_add_one]; omega]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [add_comm 1 m]; simp
    rw [hmerge]
    exact sum_le_hasSum (Finset.range (n / 2)) (fun m _ => by positivity) (hasSum_w0 hw)
  have hcomb : -(339 / 100 : ℝ) / n + (3 / 100 : ℝ) / n ≤ -(335 / 100 : ℝ) / n := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hn_pos)
  linarith [hcomb, show 1 - (335 / 100 : ℝ) / n = 1 + (-(335 / 100 : ℝ)) / n by ring]

private lemma aSeq_le_B_s2 {w : ℝ} (hw : w * Real.exp w = 1) {n : ℕ} (hn45 : 45 ≤ n) :
    ∑ j ∈ Finset.Icc 2 (n / 2),
        (7 / (n : ℝ)) * (w ^ j / (j.factorial : ℝ)) * Q 2 n j *
          (((9 / 5 : ℝ) ^ j - 1 - (j : ℝ) * (4 / 5)) / (4 / 5) ^ 2) ≤
      (259 / 100 : ℝ) / n + (2 : ℝ) / (n : ℝ) ^ 2 := by
  have hw_pos : 0 < w := w_pos hw
  have hw_bounds := w_bounds hw
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn45r : (45 : ℝ) ≤ n := by exact_mod_cast hn45
  have hsplit2 :
      ∑ j ∈ Finset.Icc 2 (n / 2),
          (7 / (n : ℝ)) * (w ^ j / (j.factorial : ℝ)) * Q 2 n j *
            (((9 / 5 : ℝ) ^ j - 1 - (j : ℝ) * (4 / 5)) / (4 / 5) ^ 2) =
        (∑ j ∈ Finset.Icc 2 5,
          (7 / (n : ℝ)) * (w ^ j / (j.factorial : ℝ)) * Q 2 n j *
            (((9 / 5 : ℝ) ^ j - 1 - (j : ℝ) * (4 / 5)) / (4 / 5) ^ 2)) +
        ∑ j ∈ Finset.Icc 6 (n / 2),
          (7 / (n : ℝ)) * (w ^ j / (j.factorial : ℝ)) * Q 2 n j *
            (((9 / 5 : ℝ) ^ j - 1 - (j : ℝ) * (4 / 5)) / (4 / 5) ^ 2) := by
    rw [sum_Icc_split _ (by omega : 1 ≤ 6) (by omega : 2 ≤ 6) (by omega : 6 ≤ n / 2 + 1),
      show 6 - 1 = 5 by rfl]
  have hQ2_2 : Q 2 n 2 ≤ 1 := by
    have hQu := Q_le_exp_upper (β := 2) (n := n) (j := 2) (by norm_num) (by omega) (by omega) (by omega)
    have hu0 : Llin 2 2 / n + ((2 : ℕ) : ℝ) ^ 3 / (3 * (n : ℝ) ^ 2) ≤ 0 := by
      have hrew : Llin 2 2 / (n : ℝ) + ((2 : ℕ) : ℝ) ^ 3 / (3 * (n : ℝ) ^ 2) =
          (32 - 27 * (n : ℝ)) / (12 * (n : ℝ) ^ 2) := by
        simp only [Llin]; field_simp; ring
      rw [hrew]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    exact le_trans hQu (Real.exp_le_one_iff.mpr hu0)
  have hQ2_3 : Q 2 n 3 ≤ 1 := by
    have hQu := Q_le_exp_upper (β := 2) (n := n) (j := 3) (by norm_num) (by omega) (by omega) (by omega)
    have hu0 : Llin 2 3 / n + ((3 : ℕ) : ℝ) ^ 3 / (3 * (n : ℝ) ^ 2) ≤ 0 := by
      have hrew : Llin 2 3 / (n : ℝ) + ((3 : ℕ) : ℝ) ^ 3 / (3 * (n : ℝ) ^ 2) =
          (18 - 3 * (n : ℝ)) / (2 * (n : ℝ) ^ 2) := by
        simp only [Llin]; field_simp; ring
      rw [hrew]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    exact le_trans hQu (Real.exp_le_one_iff.mpr hu0)
  have hQ2_4 : Q 2 n 4 ≤ 1 + 2 / (n : ℝ) := by
    have hQu := Q_le_exp_upper (β := 2) (n := n) (j := 4) (by norm_num) (by omega) (by omega) (by omega)
    have hu1 : Llin 2 4 / n + ((4 : ℕ) : ℝ) ^ 3 / (3 * (n : ℝ) ^ 2) ≤ 1 / (n : ℝ) := by
      have hrew : Llin 2 4 / (n : ℝ) + ((4 : ℕ) : ℝ) ^ 3 / (3 * (n : ℝ) ^ 2) - 1 / (n : ℝ) =
          (128 - 3 * (n : ℝ)) / (6 * (n : ℝ) ^ 2) := by
        simp only [Llin]; field_simp; ring
      rw [← sub_nonpos, hrew]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have hn1r : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; linarith
    have hu0 : 0 ≤ (1 / (n : ℝ)) := by positivity
    have hexp := (abs_le.mp (exp_sub_one_sub_le (u := 1 / (n : ℝ)) (by rw [abs_of_nonneg hu0]; exact hn1r))).2
    have hsq : (1 / (n : ℝ)) ^ 2 ≤ 1 / (n : ℝ) := by
      rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) hn_pos]; nlinarith
    exact le_trans hQu (le_trans (Real.exp_le_exp.mpr hu1)
      (by linarith [show 1 / (n : ℝ) + 1 / (n : ℝ) = 2 / (n : ℝ) by ring]))
  have hQ2_5 : Q 2 n 5 ≤ 1 + 6 / (n : ℝ) := by
    have hQu := Q_le_exp_upper (β := 2) (n := n) (j := 5) (by norm_num) (by omega) (by omega) (by omega)
    have hu5 : Llin 2 5 / n + ((5 : ℕ) : ℝ) ^ 3 / (3 * (n : ℝ) ^ 2) ≤ 5 / (n : ℝ) := by
      have hrew : Llin 2 5 / (n : ℝ) + ((5 : ℕ) : ℝ) ^ 3 / (3 * (n : ℝ) ^ 2) - 5 / (n : ℝ) =
          (500 - 15 * (n : ℝ)) / (12 * (n : ℝ) ^ 2) := by
        simp only [Llin]; field_simp; ring
      rw [← sub_nonpos, hrew]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have hu_le1 : 5 / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; linarith
    have hu0 : 0 ≤ (5 / (n : ℝ)) := by positivity
    have hexp := (abs_le.mp (exp_sub_one_sub_le (u := 5 / (n : ℝ)) (by rw [abs_of_nonneg hu0]; exact hu_le1))).2
    have hsq : (5 / (n : ℝ)) ^ 2 ≤ 1 / (n : ℝ) := by
      rw [div_pow, div_le_div_iff₀ (by positivity) hn_pos]; nlinarith
    exact le_trans hQu (le_trans (Real.exp_le_exp.mpr hu5)
      (by linarith [show 5 / (n : ℝ) + 1 / (n : ℝ) = 6 / (n : ℝ) by ring]))
  have hIcc25 :
      ∑ j ∈ Finset.Icc 2 5,
          (7 / (n : ℝ)) * (w ^ j / (j.factorial : ℝ)) * Q 2 n j *
            (((9 / 5 : ℝ) ^ j - 1 - (j : ℝ) * (4 / 5)) / (4 / 5) ^ 2) ≤
        (232 / 100 : ℝ) / n + (2 : ℝ) / (n : ℝ) ^ 2 := by
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega), Finset.Icc_self, Finset.sum_singleton]
    have hc2_nn : 0 ≤ ((9 / 5 : ℝ) ^ 2 - 1 - (2 : ℝ) * (4 / 5)) / (4 / 5) ^ 2 := by norm_num
    have hc3_nn : 0 ≤ ((9 / 5 : ℝ) ^ 3 - 1 - (3 : ℝ) * (4 / 5)) / (4 / 5) ^ 2 := by norm_num
    have hc4_nn : 0 ≤ ((9 / 5 : ℝ) ^ 4 - 1 - (4 : ℝ) * (4 / 5)) / (4 / 5) ^ 2 := by norm_num
    have hc5_nn : 0 ≤ ((9 / 5 : ℝ) ^ 5 - 1 - (5 : ℝ) * (4 / 5)) / (4 / 5) ^ 2 := by norm_num
    have hw2 : w ^ 2 ≤ (568 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ (le_of_lt hw_pos) (le_of_lt hw_bounds.2) 2
    have hw3 : w ^ 3 ≤ (568 / 1000 : ℝ) ^ 3 := pow_le_pow_left₀ (le_of_lt hw_pos) (le_of_lt hw_bounds.2) 3
    have hw4 : w ^ 4 ≤ (568 / 1000 : ℝ) ^ 4 := pow_le_pow_left₀ (le_of_lt hw_pos) (le_of_lt hw_bounds.2) 4
    have hw5 : w ^ 5 ≤ (568 / 1000 : ℝ) ^ 5 := pow_le_pow_left₀ (le_of_lt hw_pos) (le_of_lt hw_bounds.2) 5
    have t2 : (7 / (n : ℝ)) * (w ^ 2 / ((2 : ℕ).factorial : ℝ)) * Q 2 n 2 *
          (((9 / 5 : ℝ) ^ 2 - 1 - ((2 : ℕ) : ℝ) * (4 / 5)) / (4 / 5) ^ 2) ≤
        (7 / (n : ℝ)) * ((568 / 1000 : ℝ) ^ 2 / 2) * 1 * 1 := by
      have hfac2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
      have hc2_eq : (((9 / 5 : ℝ) ^ 2 - 1 - ((2 : ℕ) : ℝ) * (4 / 5)) / (4 / 5) ^ 2) = 1 := by norm_num
      have hq2_nn : 0 ≤ Q 2 n 2 := le_of_lt (Q_pos (by omega))
      have ha : (7 / (n : ℝ)) * (w ^ 2 / ((2 : ℕ).factorial : ℝ)) ≤
          (7 / (n : ℝ)) * ((568 / 1000 : ℝ) ^ 2 / 2) := by
        rw [hfac2]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hw2 (by norm_num)) (by positivity)
      have hb := mul_le_mul ha hQ2_2 hq2_nn (by positivity)
      have hb' := mul_le_mul_of_nonneg_right hb hc2_nn
      push_cast at hc2_eq ⊢
      rw [hc2_eq] at hb' ⊢
      simpa using hb'
    have t3 : (7 / (n : ℝ)) * (w ^ 3 / ((3 : ℕ).factorial : ℝ)) * Q 2 n 3 *
          (((9 / 5 : ℝ) ^ 3 - 1 - ((3 : ℕ) : ℝ) * (4 / 5)) / (4 / 5) ^ 2) ≤
        (7 / (n : ℝ)) * ((568 / 1000 : ℝ) ^ 3 / 6) * 1 * (((9 / 5 : ℝ) ^ 3 - 1 - 3 * (4 / 5)) / (4 / 5) ^ 2) := by
      have hfac3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
      have hq3_nn : 0 ≤ Q 2 n 3 := le_of_lt (Q_pos (by omega))
      have ha : (7 / (n : ℝ)) * (w ^ 3 / ((3 : ℕ).factorial : ℝ)) ≤
          (7 / (n : ℝ)) * ((568 / 1000 : ℝ) ^ 3 / 6) := by
        rw [hfac3]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hw3 (by norm_num)) (by positivity)
      have hb := mul_le_mul ha hQ2_3 hq3_nn (by positivity)
      push_cast
      exact mul_le_mul_of_nonneg_right hb hc3_nn
    have t4 : (7 / (n : ℝ)) * (w ^ 4 / ((4 : ℕ).factorial : ℝ)) * Q 2 n 4 *
          (((9 / 5 : ℝ) ^ 4 - 1 - ((4 : ℕ) : ℝ) * (4 / 5)) / (4 / 5) ^ 2) ≤
        (7 / (n : ℝ)) * ((568 / 1000 : ℝ) ^ 4 / 24) * (1 + 2 / (n : ℝ)) *
          (((9 / 5 : ℝ) ^ 4 - 1 - 4 * (4 / 5)) / (4 / 5) ^ 2) := by
      have ha : (7 / (n : ℝ)) * (w ^ 4 / ((4 : ℕ).factorial : ℝ)) ≤
          (7 / (n : ℝ)) * ((568 / 1000 : ℝ) ^ 4 / 24) := by
        rw [show ((4 : ℕ).factorial : ℝ) = 24 by norm_num [Nat.factorial]]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hw4 (by norm_num)) (by positivity)
      have hb : Q 2 n 4 * (((9 / 5 : ℝ) ^ 4 - 1 - ((4 : ℕ) : ℝ) * (4 / 5)) / (4 / 5) ^ 2) ≤
          (1 + 2 / (n : ℝ)) * (((9 / 5 : ℝ) ^ 4 - 1 - 4 * (4 / 5)) / (4 / 5) ^ 2) := by
        push_cast; exact mul_le_mul_of_nonneg_right hQ2_4 hc4_nn
      have hq4_nn : 0 ≤ Q 2 n 4 := le_of_lt (Q_pos (by omega))
      calc
        _ = ((7 / (n : ℝ)) * (w ^ 4 / ((4 : ℕ).factorial : ℝ))) *
              (Q 2 n 4 * (((9 / 5 : ℝ) ^ 4 - 1 - ((4 : ℕ) : ℝ) * (4 / 5)) / (4 / 5) ^ 2)) := by ring
        _ ≤ ((7 / (n : ℝ)) * ((568 / 1000 : ℝ) ^ 4 / 24)) *
              ((1 + 2 / (n : ℝ)) * (((9 / 5 : ℝ) ^ 4 - 1 - 4 * (4 / 5)) / (4 / 5) ^ 2)) :=
          mul_le_mul ha hb (mul_nonneg hq4_nn (by norm_num)) (by positivity)
        _ = _ := by ring
    have t5 : (7 / (n : ℝ)) * (w ^ 5 / ((5 : ℕ).factorial : ℝ)) * Q 2 n 5 *
          (((9 / 5 : ℝ) ^ 5 - 1 - ((5 : ℕ) : ℝ) * (4 / 5)) / (4 / 5) ^ 2) ≤
        (7 / (n : ℝ)) * ((568 / 1000 : ℝ) ^ 5 / 120) * (1 + 6 / (n : ℝ)) *
          (((9 / 5 : ℝ) ^ 5 - 1 - 5 * (4 / 5)) / (4 / 5) ^ 2) := by
      have ha : (7 / (n : ℝ)) * (w ^ 5 / ((5 : ℕ).factorial : ℝ)) ≤
          (7 / (n : ℝ)) * ((568 / 1000 : ℝ) ^ 5 / 120) := by
        rw [show ((5 : ℕ).factorial : ℝ) = 120 by norm_num [Nat.factorial]]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hw5 (by norm_num)) (by positivity)
      have hb : Q 2 n 5 * (((9 / 5 : ℝ) ^ 5 - 1 - ((5 : ℕ) : ℝ) * (4 / 5)) / (4 / 5) ^ 2) ≤
          (1 + 6 / (n : ℝ)) * (((9 / 5 : ℝ) ^ 5 - 1 - 5 * (4 / 5)) / (4 / 5) ^ 2) := by
        push_cast; exact mul_le_mul_of_nonneg_right hQ2_5 hc5_nn
      have hq5_nn : 0 ≤ Q 2 n 5 := le_of_lt (Q_pos (by omega))
      calc
        _ = ((7 / (n : ℝ)) * (w ^ 5 / ((5 : ℕ).factorial : ℝ))) *
              (Q 2 n 5 * (((9 / 5 : ℝ) ^ 5 - 1 - ((5 : ℕ) : ℝ) * (4 / 5)) / (4 / 5) ^ 2)) := by ring
        _ ≤ ((7 / (n : ℝ)) * ((568 / 1000 : ℝ) ^ 5 / 120)) *
              ((1 + 6 / (n : ℝ)) * (((9 / 5 : ℝ) ^ 5 - 1 - 5 * (4 / 5)) / (4 / 5) ^ 2)) :=
          mul_le_mul ha hb (mul_nonneg hq5_nn (by norm_num)) (by positivity)
        _ = _ := by ring
    have hsum_num :
        (7 / (n : ℝ)) * ((568 / 1000 : ℝ) ^ 2 / 2) * 1 * 1 +
        (7 / (n : ℝ)) * ((568 / 1000 : ℝ) ^ 3 / 6) * 1 * (((9 / 5 : ℝ) ^ 3 - 1 - 3 * (4 / 5)) / (4 / 5) ^ 2) +
        (7 / (n : ℝ)) * ((568 / 1000 : ℝ) ^ 4 / 24) * (1 + 2 / (n : ℝ)) *
          (((9 / 5 : ℝ) ^ 4 - 1 - 4 * (4 / 5)) / (4 / 5) ^ 2) +
        (7 / (n : ℝ)) * ((568 / 1000 : ℝ) ^ 5 / 120) * (1 + 6 / (n : ℝ)) *
          (((9 / 5 : ℝ) ^ 5 - 1 - 5 * (4 / 5)) / (4 / 5) ^ 2) ≤
          (232 / 100 : ℝ) / n + (2 : ℝ) / (n : ℝ) ^ 2 := by
      have hrew :
          (7 / (n : ℝ)) * ((568 / 1000 : ℝ) ^ 2 / 2) * 1 * 1 +
          (7 / (n : ℝ)) * ((568 / 1000 : ℝ) ^ 3 / 6) * 1 * (((9 / 5 : ℝ) ^ 3 - 1 - 3 * (4 / 5)) / (4 / 5) ^ 2) +
          (7 / (n : ℝ)) * ((568 / 1000 : ℝ) ^ 4 / 24) * (1 + 2 / (n : ℝ)) *
            (((9 / 5 : ℝ) ^ 4 - 1 - 4 * (4 / 5)) / (4 / 5) ^ 2) +
          (7 / (n : ℝ)) * ((568 / 1000 : ℝ) ^ 5 / 120) * (1 + 6 / (n : ℝ)) *
            (((9 / 5 : ℝ) ^ 5 - 1 - 5 * (4 / 5)) / (4 / 5) ^ 2) =
            (7 * ((568 / 1000 : ℝ) ^ 2 / 2 +
              ((568 / 1000 : ℝ) ^ 3 / 6) * (((9 / 5 : ℝ) ^ 3 - 1 - 3 * (4 / 5)) / (4 / 5) ^ 2) +
              ((568 / 1000 : ℝ) ^ 4 / 24) * (((9 / 5 : ℝ) ^ 4 - 1 - 4 * (4 / 5)) / (4 / 5) ^ 2) +
              ((568 / 1000 : ℝ) ^ 5 / 120) * (((9 / 5 : ℝ) ^ 5 - 1 - 5 * (4 / 5)) / (4 / 5) ^ 2))) / n +
            (7 * (2 * ((568 / 1000 : ℝ) ^ 4 / 24) * (((9 / 5 : ℝ) ^ 4 - 1 - 4 * (4 / 5)) / (4 / 5) ^ 2) +
              6 * ((568 / 1000 : ℝ) ^ 5 / 120) * (((9 / 5 : ℝ) ^ 5 - 1 - 5 * (4 / 5)) / (4 / 5) ^ 2))) / (n : ℝ) ^ 2 := by
        ring
      rw [hrew]
      have ha1 :
          (7 * ((568 / 1000 : ℝ) ^ 2 / 2 +
            ((568 / 1000 : ℝ) ^ 3 / 6) * (((9 / 5 : ℝ) ^ 3 - 1 - 3 * (4 / 5)) / (4 / 5) ^ 2) +
            ((568 / 1000 : ℝ) ^ 4 / 24) * (((9 / 5 : ℝ) ^ 4 - 1 - 4 * (4 / 5)) / (4 / 5) ^ 2) +
            ((568 / 1000 : ℝ) ^ 5 / 120) * (((9 / 5 : ℝ) ^ 5 - 1 - 5 * (4 / 5)) / (4 / 5) ^ 2))) / n ≤
            (232 / 100 : ℝ) / n :=
        div_le_div_of_nonneg_right (by norm_num) (le_of_lt hn_pos)
      have ha2 :
          (7 * (2 * ((568 / 1000 : ℝ) ^ 4 / 24) * (((9 / 5 : ℝ) ^ 4 - 1 - 4 * (4 / 5)) / (4 / 5) ^ 2) +
            6 * ((568 / 1000 : ℝ) ^ 5 / 120) * (((9 / 5 : ℝ) ^ 5 - 1 - 5 * (4 / 5)) / (4 / 5) ^ 2))) / (n : ℝ) ^ 2 ≤
            (2 : ℝ) / (n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
      linarith
    linarith
  have hIcc6 :
      ∑ j ∈ Finset.Icc 6 (n / 2),
          (7 / (n : ℝ)) * (w ^ j / (j.factorial : ℝ)) * Q 2 n j *
            (((9 / 5 : ℝ) ^ j - 1 - (j : ℝ) * (4 / 5)) / (4 / 5) ^ 2) ≤
        (27 / 100 : ℝ) / n := by
    let g6 : ℕ → ℝ := fun j =>
      (175 / 16 : ℝ) * ((27 / 10 : ℝ) * (568 / 1000)) ^ j / (j.factorial : ℝ)
    have hterm6 : ∀ j ∈ Finset.Icc 6 (n / 2),
        (7 / (n : ℝ)) * (w ^ j / (j.factorial : ℝ)) * Q 2 n j *
          (((9 / 5 : ℝ) ^ j - 1 - (j : ℝ) * (4 / 5)) / (4 / 5) ^ 2) ≤ g6 j / n := by
      intro j hj
      have hj' := Finset.mem_Icc.mp hj
      have hQ := Q_le_pow (β := 2) (n := n) (j := j) (by norm_num) (by omega) (by omega) (by omega)
      have hc2_le : (((9 / 5 : ℝ) ^ j - 1 - (j : ℝ) * (4 / 5)) / (4 / 5) ^ 2) ≤
          (25 / 16 : ℝ) * (9 / 5 : ℝ) ^ j := by
        have h1 : (9 / 5 : ℝ) ^ j - 1 - (j : ℝ) * (4 / 5) ≤ (9 / 5 : ℝ) ^ j := by
          have : (0 : ℝ) ≤ j := by positivity
          linarith
        calc
          (((9 / 5 : ℝ) ^ j - 1 - (j : ℝ) * (4 / 5)) / (4 / 5) ^ 2)
              ≤ (9 / 5 : ℝ) ^ j / (4 / 5) ^ 2 :=
            div_le_div_of_nonneg_right h1 (by norm_num)
          _ = (25 / 16 : ℝ) * (9 / 5 : ℝ) ^ j := by norm_num; ring
      have hw_le : w ^ j ≤ (568 / 1000 : ℝ) ^ j :=
        pow_le_pow_left₀ (le_of_lt hw_pos) (le_of_lt hw_bounds.2) j
      have hc2_nn : 0 ≤ ((9 / 5 : ℝ) ^ j - 1 - (j : ℝ) * (4 / 5)) / (4 / 5) ^ 2 := by
        have hle : 1 + (j : ℝ) * (4 / 5) ≤ (9 / 5 : ℝ) ^ j := by
          have hpow9 : (9 / 5 : ℝ) ^ j = ((4 / 5 : ℝ) + 1) ^ j := by norm_num
          rw [hpow9, add_pow]
          have hsub : Finset.range 2 ⊆ Finset.range (j + 1) := Finset.range_mono (by omega)
          have hsum2 : 1 + (j : ℝ) * (4 / 5) =
              ∑ s ∈ Finset.range 2, (4 / 5 : ℝ) ^ s * (1 : ℝ) ^ (j - s) * (Nat.choose j s : ℝ) := by
            rw [Finset.sum_range_succ, Finset.sum_range_one]
            simp [pow_zero, pow_one, one_pow]
            ring
          rw [hsum2]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ => by positivity)
        exact div_nonneg (by linarith) (by norm_num)
      have hQ_nn : 0 ≤ Q 2 n j := le_of_lt (Q_pos (by omega))
      have h1 : (7 / (n : ℝ)) * (w ^ j / (j.factorial : ℝ)) * Q 2 n j *
            (((9 / 5 : ℝ) ^ j - 1 - (j : ℝ) * (4 / 5)) / (4 / 5) ^ 2) ≤
          (7 / (n : ℝ)) * ((568 / 1000 : ℝ) ^ j / (j.factorial : ℝ)) * (3 / 2 : ℝ) ^ j *
            ((25 / 16 : ℝ) * (9 / 5 : ℝ) ^ j) := by
        have ha1 : (7 / (n : ℝ)) * (w ^ j / (j.factorial : ℝ)) ≤
            (7 / (n : ℝ)) * ((568 / 1000 : ℝ) ^ j / (j.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hw_le (by positivity)) (by positivity)
        have ha : (7 / (n : ℝ)) * (w ^ j / (j.factorial : ℝ)) * Q 2 n j ≤
            (7 / (n : ℝ)) * ((568 / 1000 : ℝ) ^ j / (j.factorial : ℝ)) * (3 / 2 : ℝ) ^ j :=
          mul_le_mul ha1 hQ hQ_nn (by positivity)
        exact mul_le_mul ha hc2_le hc2_nn (by positivity)
      have heq : (7 / (n : ℝ)) * ((568 / 1000 : ℝ) ^ j / (j.factorial : ℝ)) * (3 / 2 : ℝ) ^ j *
            ((25 / 16 : ℝ) * (9 / 5 : ℝ) ^ j) = g6 j / n := by
        dsimp [g6]
        rw [show (27 / 10 : ℝ) * (568 / 1000) = (3 / 2) * (9 / 5) * (568 / 1000) by norm_num]
        rw [mul_pow, mul_pow]
        ring
      linarith
    have hsum6 := Finset.sum_le_sum hterm6
    rw [← Finset.sum_div] at hsum6
    have hgeom := finite_sum_le_geom g6 6 (n / 2) (1 / 4 : ℝ)
      (fun k _ => by dsimp [g6]; positivity) (by norm_num) (by norm_num) (fun k hk => by
        dsimp [g6]
        have hk6 : (6 : ℝ) ≤ k := by exact_mod_cast hk
        rw [Nat.factorial_succ, pow_succ', Nat.cast_mul, Nat.cast_succ]
        have hratio : (27 / 10 : ℝ) * (568 / 1000) ≤ (1 / 4 : ℝ) * ((k : ℝ) + 1) := by linarith
        have hf_pos : (0 : ℝ) < k.factorial := by positivity
        have hmul_div : ∀ a b c : ℝ, a * (b / c) = (a * b) / c := fun a b c => by ring
        rw [hmul_div (1 / 4 : ℝ), div_le_div_iff₀ (by positivity) hf_pos]
        calc
          (175 / 16 : ℝ) * ((27 / 10 : ℝ) * (568 / 1000) * ((27 / 10 : ℝ) * (568 / 1000)) ^ k) *
                (k.factorial : ℝ)
              = ((27 / 10 : ℝ) * (568 / 1000)) *
                  ((175 / 16 : ℝ) * ((27 / 10 : ℝ) * (568 / 1000)) ^ k * (k.factorial : ℝ)) := by ring
          _ ≤ ((1 / 4 : ℝ) * ((k : ℝ) + 1)) *
                  ((175 / 16 : ℝ) * ((27 / 10 : ℝ) * (568 / 1000)) ^ k * (k.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_right hratio (by positivity)
          _ = (1 / 4 : ℝ) * ((175 / 16 : ℝ) * ((27 / 10 : ℝ) * (568 / 1000)) ^ k) *
                (((k : ℝ) + 1) * (k.factorial : ℝ)) := by ring)
    have hg6_num : g6 6 / (1 - (1 / 4 : ℝ)) ≤ 27 / 100 := by
      dsimp [g6]
      norm_num [Nat.factorial]
    have htail6 := div_le_div_of_nonneg_right (le_trans hgeom hg6_num) (le_of_lt hn_pos)
    linarith
  have hcomb : (232 / 100 : ℝ) / n + (27 / 100 : ℝ) / n = (259 / 100 : ℝ) / n := by ring
  linarith [hcomb]

theorem aSeq_le_B {A B_ps : PowerSeries ℚ} (hsol : IsSol A B_ps)
    {w : ℝ} (hw : w * Real.exp w = 1) : ∀ n : ℕ, 1 ≤ n → aSeq A n ≤ B w n := by
  have hw_pos : 0 < w := w_pos hw
  have hw_bounds := w_bounds hw
  have hw_rat : w < 71 / 125 := w_lt_rat hw
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn1
    have hBn_pos : 0 < B w n := B_pos hw_pos hn1
    by_cases hn45 : n < 45
    · -- Base range 1 ≤ n < 45 via pure-Nat sumNatOk
      have hok := List.all_eq_true.mp sum_small_ok n (List.mem_range.mpr hn45)
      simp only [hn1, ↓reduceIte, sumNatOk, decide_eq_true_eq] at hok
      have hrec := aSeq_rec hsol hn1
      have hle_j : ∀ j ∈ Finset.Icc 1 (n - 1),
          ((Fps A) ^ j).coeff (n - j) ≤
            ((j : ℝ) + if 2 ≤ j ∧ 2 ≤ n - j then
              (7 / ((n - j : ℕ) : ℝ)) * (((9 / 5 : ℝ) ^ j - 1 - (j : ℝ) * (4 / 5)) / (4 / 5) ^ 2)
            else 0) * B w (n - j) := by
        intro j hj
        have hj' := Finset.mem_Icc.mp hj
        exact coeff_Fps_pow_le hsol hw_pos (fun k hk1 hkn => ih k hkn hk1) hj'.1 (by omega)
      -- Compare B w r against B_rat r using w < 71 / 125 (i.e. 4 / w > 500 / 71)
      have h4w_gt : (500 : ℝ) / 71 < 4 / w := by
        rw [div_lt_div_iff₀ (by norm_num) hw_pos]
        linarith
      -- Directly bound aSeq A n / B w n using B(n-j)/B(n) ≤ (71/500)^j * ...
      have hBr_ratio : ∀ r : ℕ, r ≤ n →
          B w r / B w n ≤ ((r.factorial : ℝ) * (r : ℝ) ^ 3 / ((n.factorial : ℝ) * (n : ℝ) ^ 3)) *
            (71 / 500 : ℝ) ^ (n - r) := by
        intro r hrn
        simp only [B]
        have hpow_div : (4 / w) ^ r / (4 / w) ^ n = (w / 4) ^ (n - r) := by
          have h4w : (4 / w : ℝ) ≠ 0 := by positivity
          have hn_eq : n = r + (n - r) := (Nat.add_sub_of_le hrn).symm
          conv_lhs => rhs; rw [hn_eq, pow_add]
          rw [div_mul_eq_div_div, div_self (pow_ne_zero _ h4w), one_div, ← inv_pow, inv_div]
        have hrew : ((r.factorial : ℝ) * (r : ℝ) ^ 3 * (4 / w) ^ r) /
              ((n.factorial : ℝ) * (n : ℝ) ^ 3 * (4 / w) ^ n) =
            ((r.factorial : ℝ) * (r : ℝ) ^ 3 / ((n.factorial : ℝ) * (n : ℝ) ^ 3)) *
              ((4 / w) ^ r / (4 / w) ^ n) := by ring
        rw [hrew, hpow_div]
        have hw4 : w / 4 ≤ 71 / 500 := by linarith
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw4 _) (by positivity)
      rw [← div_le_one hBn_pos, hrec, Finset.sum_div]
      rw [sum_Icc_split _ hn1 hn1 (by omega : n ≤ n + 1), Finset.Icc_self, Finset.sum_singleton]
      have hjn_term : (Nat.choose (4 * n + n) n : ℝ) * ((Fps A) ^ n).coeff (n - n) / B w n =
          (Nat.choose (5 * n) n : ℝ) / B w n := by
        rw [Nat.sub_self, show 4 * n + n = 5 * n by omega, show ((Fps A) ^ n).coeff 0 = 1 by
          have : (Fps A).coeff 0 = 1 := by simp [Fps, aSeq_zero hsol]
          clear hok hrec hle_j h4w_gt hBr_ratio ih hn1 hBn_pos hn45
          induction n with
          | zero => simp
          | succ k ihk =>
            rw [pow_succ, coeff_mul_range, Finset.sum_range_one]
            simp only [Nat.sub_zero]
            rw [ihk, this, one_mul]]
        ring
      rw [hjn_term]
      have h0_le : (Nat.choose (5 * n) n : ℝ) / B w n ≤
          (Nat.choose (5 * n) n : ℝ) * (71 / 500 : ℝ) ^ n / ((n.factorial : ℝ) * (n : ℝ) ^ 3) := by
        have hB0 : (n.factorial : ℝ) * (n : ℝ) ^ 3 * (500 / 71 : ℝ) ^ n ≤ B w n := by
          simp only [B]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (le_of_lt h4w_gt) n) (by positivity)
        have h1 : (Nat.choose (5 * n) n : ℝ) / B w n ≤
            (Nat.choose (5 * n) n : ℝ) / ((n.factorial : ℝ) * (n : ℝ) ^ 3 * (500 / 71 : ℝ) ^ n) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hB0
        have heq : (Nat.choose (5 * n) n : ℝ) / ((n.factorial : ℝ) * (n : ℝ) ^ 3 * (500 / 71 : ℝ) ^ n) =
            (Nat.choose (5 * n) n : ℝ) * (71 / 500 : ℝ) ^ n / ((n.factorial : ℝ) * (n : ℝ) ^ 3) := by
          have hpow1 : (500 / 71 : ℝ) ^ n * (71 / 500 : ℝ) ^ n = 1 := by
            rw [← mul_pow]; norm_num
          have hne1 : (n.factorial : ℝ) * (n : ℝ) ^ 3 * (500 / 71 : ℝ) ^ n ≠ 0 := by positivity
          have hne2 : (n.factorial : ℝ) * (n : ℝ) ^ 3 ≠ 0 := by positivity
          rw [div_eq_div_iff hne1 hne2]
          calc
            (Nat.choose (5 * n) n : ℝ) * ((n.factorial : ℝ) * (n : ℝ) ^ 3)
                = (Nat.choose (5 * n) n : ℝ) * ((n.factorial : ℝ) * (n : ℝ) ^ 3) * 1 := by ring
            _ = (Nat.choose (5 * n) n : ℝ) * ((n.factorial : ℝ) * (n : ℝ) ^ 3) *
                  ((500 / 71 : ℝ) ^ n * (71 / 500 : ℝ) ^ n) := by rw [hpow1]
            _ = _ := by ring
        linarith
      have h1_le :
          ∑ j ∈ Finset.Icc 1 (n - 1), (Nat.choose (4 * n + j) j : ℝ) * ((Fps A) ^ j).coeff (n - j) / B w n ≤
            ∑ j ∈ Finset.Icc 1 (n - 1),
              (Nat.choose (4 * n + j) j : ℝ) *
                (((n - j).factorial : ℝ) * ((n - j : ℕ) : ℝ) ^ 3 / ((n.factorial : ℝ) * (n : ℝ) ^ 3)) *
                (71 / 500 : ℝ) ^ j *
                ((j : ℝ) + if 2 ≤ j ∧ 2 ≤ n - j then
                  (7 / ((n - j : ℕ) : ℝ)) * (((9 / 5 : ℝ) ^ j - 1 - (j : ℝ) * (4 / 5)) / (4 / 5) ^ 2)
                else 0) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' := Finset.mem_Icc.mp hj
        have hF := hle_j j hj
        have hBr := hBr_ratio (n - j) (by omega)
        have hrew1 : (Nat.choose (4 * n + j) j : ℝ) * ((Fps A) ^ j).coeff (n - j) / B w n =
            (Nat.choose (4 * n + j) j : ℝ) * (((Fps A) ^ j).coeff (n - j) / B w (n - j)) *
              (B w (n - j) / B w n) := by
          have := B_pos hw_pos (by omega : 1 ≤ n - j)
          field_simp
        rw [hrew1]
        have hFdiv : ((Fps A) ^ j).coeff (n - j) / B w (n - j) ≤
            (j : ℝ) + if 2 ≤ j ∧ 2 ≤ n - j then
              (7 / ((n - j : ℕ) : ℝ)) * (((9 / 5 : ℝ) ^ j - 1 - (j : ℝ) * (4 / 5)) / (4 / 5) ^ 2)
            else 0 := by
          rw [div_le_iff₀ (B_pos hw_pos (by omega : 1 ≤ n - j))]
          exact hF
        have hF_nn : 0 ≤ ((Fps A) ^ j).coeff (n - j) / B w (n - j) := by
          have hpos_coef : 0 ≤ ((Fps A) ^ j).coeff (n - j) := by
            clear hok hrec hle_j h0_le hF hFdiv hBr
            induction j generalizing n with
            | zero => omega
            | succ k ihk =>
              -- Fps A has nonnegative coefficients by aSeq_pos
              have : ∀ m r : ℕ, 0 ≤ ((Fps A) ^ m).coeff r := by
                intro m
                induction m with
                | zero => intro r; simp [PowerSeries.coeff_one]; split_ifs <;> norm_num
                | succ m ihm =>
                  intro r
                  rw [pow_succ, coeff_mul_range]
                  exact Finset.sum_nonneg fun i _ => mul_nonneg (ihm i) (by
                    simp only [Fps, PowerSeries.coeff_mk]
                    exact le_of_lt (aSeq_pos hsol _))
              exact this (k + 1) (n - (k + 1))
          exact div_nonneg hpos_coef (le_of_lt (B_pos hw_pos (by omega : 1 ≤ n - j)))
        have hsub_eq : n - (n - j) = j := by omega
        rw [hsub_eq] at hBr
        have hRHS_nn : 0 ≤ (Nat.choose (4 * n + j) j : ℝ) *
            ((j : ℝ) + if 2 ≤ j ∧ 2 ≤ n - j then
              (7 / ((n - j : ℕ) : ℝ)) * (((9 / 5 : ℝ) ^ j - 1 - (j : ℝ) * (4 / 5)) / (4 / 5) ^ 2)
            else 0) :=
          mul_nonneg (Nat.cast_nonneg _) (le_trans hF_nn hFdiv)
        calc
          (Nat.choose (4 * n + j) j : ℝ) * (((Fps A) ^ j).coeff (n - j) / B w (n - j)) *
              (B w (n - j) / B w n)
              ≤ (Nat.choose (4 * n + j) j : ℝ) *
                  ((j : ℝ) + if 2 ≤ j ∧ 2 ≤ n - j then
                    (7 / ((n - j : ℕ) : ℝ)) * (((9 / 5 : ℝ) ^ j - 1 - (j : ℝ) * (4 / 5)) / (4 / 5) ^ 2)
                  else 0) *
                  (((n - j).factorial : ℝ) * ((n - j : ℕ) : ℝ) ^ 3 / ((n.factorial : ℝ) * (n : ℝ) ^ 3) *
                    (71 / 500 : ℝ) ^ j) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hFdiv (Nat.cast_nonneg _)) hBr
              (div_nonneg (le_of_lt (B_pos hw_pos (by omega : 1 ≤ n - j))) (le_of_lt hBn_pos)) hRHS_nn
          _ = _ := by ring
      -- Connect the rational sum to hok (Nat inequality!)
      have hnat_to_real :
          (Nat.choose (5 * n) n : ℝ) * (71 / 500 : ℝ) ^ n / ((n.factorial : ℝ) * (n : ℝ) ^ 3) +
            ∑ j ∈ Finset.Icc 1 (n - 1),
              (Nat.choose (4 * n + j) j : ℝ) *
                (((n - j).factorial : ℝ) * ((n - j : ℕ) : ℝ) ^ 3 / ((n.factorial : ℝ) * (n : ℝ) ^ 3)) *
                (71 / 500 : ℝ) ^ j *
                ((j : ℝ) + if 2 ≤ j ∧ 2 ≤ n - j then
                  (7 / ((n - j : ℕ) : ℝ)) * (((9 / 5 : ℝ) ^ j - 1 - (j : ℝ) * (4 / 5)) / (4 / 5) ^ 2)
                else 0) ≤ 1 := by
        have hden_pos : (0 : ℝ) < 16 * 5 ^ n * (n.factorial : ℝ) * (n : ℝ) ^ 3 * 500 ^ n := by positivity
        rw [← mul_le_mul_iff_left₀ hden_pos]
        -- Expand LHS * den and match hok cast to ℝ!
        have hok_r :
            ((16 * 5 ^ n * chooseFast (5 * n) n * 71 ^ n +
              sumRec 1 n fun j =>
                let r := n - j
                let coef := chooseFast (4 * n + j) j * r.factorial * 71 ^ j * 500 ^ r
                let term := 16 * 5 ^ n * j * r ^ 3 +
                  if 2 ≤ j ∧ 2 ≤ r then 7 * r ^ 2 * 5 ^ (r + 2) * (9 ^ j - 5 ^ j - 4 * j * 5 ^ (j - 1)) else 0
                coef * term : ℕ) : ℝ) ≤
              (16 * 5 ^ n * n.factorial * n ^ 3 * 500 ^ n : ℕ) := by
          exact_mod_cast hok
        have hsumRec_r :
            ((sumRec 1 n fun j =>
              let r := n - j
              let coef := chooseFast (4 * n + j) j * r.factorial * 71 ^ j * 500 ^ r
              let term := 16 * 5 ^ n * j * r ^ 3 +
                if 2 ≤ j ∧ 2 ≤ r then 7 * r ^ 2 * 5 ^ (r + 2) * (9 ^ j - 5 ^ j - 4 * j * 5 ^ (j - 1)) else 0
              coef * term : ℕ) : ℝ) =
            ∑ j ∈ Finset.Icc 1 (n - 1),
              (16 * 5 ^ n * (n.factorial : ℝ) * (n : ℝ) ^ 3 * 500 ^ n) *
              ((Nat.choose (4 * n + j) j : ℝ) *
                (((n - j).factorial : ℝ) * ((n - j : ℕ) : ℝ) ^ 3 / ((n.factorial : ℝ) * (n : ℝ) ^ 3)) *
                (71 / 500 : ℝ) ^ j *
                ((j : ℝ) + if 2 ≤ j ∧ 2 ≤ n - j then
                  (7 / ((n - j : ℕ) : ℝ)) * (((9 / 5 : ℝ) ^ j - 1 - (j : ℝ) * (4 / 5)) / (4 / 5) ^ 2)
                else 0)) := by
          rw [sumRec_eq_sum_Ico, show Finset.Ico 1 n = Finset.Icc 1 (n - 1) by
            ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega]
          push_cast
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' := Finset.mem_Icc.mp hj
          rw [chooseFast_eq]
          have hn0 : (n : ℝ) ≠ 0 := by positivity
          have hf0 : (n.factorial : ℝ) ≠ 0 := by positivity
          have h500 : (500 : ℝ) ^ n = (500 : ℝ) ^ j * (500 : ℝ) ^ (n - j) := by
            rw [← pow_add, Nat.add_sub_of_le (by omega)]
          split_ifs with hc
          · have hr0 : ((n - j : ℕ) : ℝ) ≠ 0 := by
              exact_mod_cast (by omega : n - j ≠ 0)
            have hge : 4 * j * 5 ^ (j - 1) + 5 ^ j ≤ 9 ^ j := by
              have hj1' : 1 ≤ j := hj'.1
              clear h500 hf0 hn0 hj' hok_r hok hle_j hrec hBr_ratio h0_le h1_le hden_pos h4w_gt hj hc hr0
              obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj1'
              clear hj1'
              induction k with
              | zero => norm_num
              | succ k ihk =>
                rw [show 1 + (k + 1) = (1 + k) + 1 by omega]
                simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left] at ihk ⊢
                have h5 : 5 ^ (1 + k) ≤ 9 ^ (1 + k) := Nat.pow_le_pow_left (by norm_num) _
                have h1 : 4 * (1 + k + 1) * 5 ^ (1 + k) + 5 ^ (1 + k + 1) =
                    5 * (4 * (1 + k) * 5 ^ k + 5 ^ (1 + k)) + 4 * 5 ^ (1 + k) := by
                  cases k <;> simp [pow_succ] <;> ring
                rw [h1, pow_succ 9]
                nlinarith
            have hge1 : 5 ^ j ≤ 9 ^ j := by omega
            have hsub_cast : ((9 ^ j - 5 ^ j - 4 * j * 5 ^ (j - 1) : ℕ) : ℝ) =
                (9 : ℝ) ^ j - (5 : ℝ) ^ j - 4 * (j : ℝ) * (5 : ℝ) ^ (j - 1) := by
              rw [Nat.cast_sub (by omega : 4 * j * 5 ^ (j - 1) ≤ 9 ^ j - 5 ^ j), Nat.cast_sub hge1]
              push_cast; rfl
            rw [hsub_cast]
            have h5n : (5 : ℝ) ^ n = (5 : ℝ) ^ j * (5 : ℝ) ^ (n - j) := by
              rw [← pow_add, Nat.add_sub_of_le (by omega)]
            have h5r2 : (5 : ℝ) ^ (n - j + 2) = 25 * (5 : ℝ) ^ (n - j) := by
              rw [pow_add]; ring
            have h5j : (5 : ℝ) ^ j = 5 * (5 : ℝ) ^ (j - 1) := by
              have : j = (j - 1) + 1 := by omega
              conv_lhs => rw [this, pow_succ']
            push_cast
            rw [h500, h5n, h5r2, div_pow, div_pow]
            field_simp
            rw [h5j]
            ring
          · push_cast
            rw [h500, div_pow]
            field_simp
            ring
        rw [mul_comm _ (16 * 5 ^ n * (n.factorial : ℝ) * (n : ℝ) ^ 3 * 500 ^ n),
          mul_add, Finset.mul_sum, ← hsumRec_r]
        have h0_eq :
            (16 * 5 ^ n * (n.factorial : ℝ) * (n : ℝ) ^ 3 * 500 ^ n) *
                ((Nat.choose (5 * n) n : ℝ) * (71 / 500 : ℝ) ^ n / ((n.factorial : ℝ) * (n : ℝ) ^ 3)) =
              ((16 * 5 ^ n * chooseFast (5 * n) n * 71 ^ n : ℕ) : ℝ) := by
          rw [chooseFast_eq]
          push_cast
          have hn0 : (n : ℝ) ≠ 0 := by positivity
          have hf0 : (n.factorial : ℝ) ≠ 0 := by positivity
          rw [div_pow]
          field_simp
        rw [h0_eq]
        push_cast at hok_r ⊢
        linarith [hok_r]
      linarith
    · -- Analytic case n ≥ 45
      push Not at hn45
      have hrec := aSeq_rec hsol hn1
      rw [← div_le_one hBn_pos, hrec, Finset.sum_div]
      -- Split Icc 1 n into Icc 1 (n / 2) and Icc (n / 2 + 1) n
      have hsplit_half :
          ∑ j ∈ Finset.Icc 1 n, (Nat.choose (4 * n + j) j : ℝ) * ((Fps A) ^ j).coeff (n - j) / B w n =
            (∑ j ∈ Finset.Icc 1 (n / 2),
              (Nat.choose (4 * n + j) j : ℝ) * ((Fps A) ^ j).coeff (n - j) / B w n) +
            ∑ j ∈ Finset.Icc (n / 2 + 1) n,
              (Nat.choose (4 * n + j) j : ℝ) * ((Fps A) ^ j).coeff (n - j) / B w n := by
        rw [sum_Icc_split _ (by omega : 1 ≤ n / 2 + 1) (by omega : 1 ≤ n / 2 + 1) (by omega : n / 2 + 1 ≤ n + 1),
          Nat.add_sub_cancel]
      -- 1) Bound the high tail Icc (n / 2 + 1) n
      have h_hi := aSeq_le_B_hi hsol hw hn45 (fun k hk1 hkn => ih k hkn hk1)
      -- 2) Bound Icc 1 (n / 2) using coeff_Fps_pow_le
      have h_lo_split :
          ∑ j ∈ Finset.Icc 1 (n / 2),
              (Nat.choose (4 * n + j) j : ℝ) * ((Fps A) ^ j).coeff (n - j) / B w n ≤
            (∑ j ∈ Finset.Icc 1 (n / 2), (w ^ j / ((j - 1).factorial : ℝ)) * Q 3 n j) +
            ∑ j ∈ Finset.Icc 2 (n / 2),
              (7 / (n : ℝ)) * (w ^ j / (j.factorial : ℝ)) * Q 2 n j *
                (((9 / 5 : ℝ) ^ j - 1 - (j : ℝ) * (4 / 5)) / (4 / 5) ^ 2) := by
        have hterm_lo : ∀ j ∈ Finset.Icc 1 (n / 2),
            (Nat.choose (4 * n + j) j : ℝ) * ((Fps A) ^ j).coeff (n - j) / B w n ≤
              (w ^ j / ((j - 1).factorial : ℝ)) * Q 3 n j +
              (if 2 ≤ j then (7 / (n : ℝ)) * (w ^ j / (j.factorial : ℝ)) * Q 2 n j *
                (((9 / 5 : ℝ) ^ j - 1 - (j : ℝ) * (4 / 5)) / (4 / 5) ^ 2) else 0) := by
          intro j hj
          have hj' := Finset.mem_Icc.mp hj
          have hjn : j < n := by omega
          have hFc := coeff_Fps_pow_le hsol hw_pos (fun k hk1 hkn => ih k hkn hk1) hj'.1 hjn
          have hr2 : 2 ≤ n - j := by omega
          have hmul_le :
              (Nat.choose (4 * n + j) j : ℝ) * ((Fps A) ^ j).coeff (n - j) / B w n ≤
                (Nat.choose (4 * n + j) j : ℝ) * (j : ℝ) * B w (n - j) / B w n +
                (if 2 ≤ j then
                  (Nat.choose (4 * n + j) j : ℝ) * (7 / ((n - j : ℕ) : ℝ)) * B w (n - j) / B w n *
                    (((9 / 5 : ℝ) ^ j - 1 - (j : ℝ) * (4 / 5)) / (4 / 5) ^ 2)
                else 0) := by
            have h1 := div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hFc (Nat.cast_nonneg (Nat.choose (4 * n + j) j))) (le_of_lt hBn_pos)
            by_cases hj2 : 2 ≤ j
            · rw [if_pos hj2]
              rw [if_pos ⟨hj2, hr2⟩] at h1
              exact le_trans h1 (le_of_eq (by ring))
            · rw [if_neg hj2, add_zero]
              rw [if_neg (fun h => hj2 h.1), add_zero] at h1
              exact le_trans h1 (le_of_eq (by ring))
          have hq3 : (Nat.choose (4 * n + j) j : ℝ) * (j : ℝ) * B w (n - j) / B w n =
              (w ^ j / ((j - 1).factorial : ℝ)) * Q 3 n j := by
            simp only [B]
            simpa [Real.rpow_natCast] using choose_mul_ratio_eq_Q w 3 hw_pos hj'.1 hjn
          rw [hq3] at hmul_le
          split_ifs at hmul_le ⊢ with hj2
          · have hq2 : (Nat.choose (4 * n + j) j : ℝ) * (7 / ((n - j : ℕ) : ℝ)) * B w (n - j) / B w n =
                (7 / (n : ℝ)) * (w ^ j / (j.factorial : ℝ)) * Q 2 n j := by
              have hratio : (Nat.choose (4 * n + j) j : ℝ) *
                    (((n - j).factorial : ℝ) * ((n - j : ℕ) : ℝ) ^ 2 * (4 / w) ^ (n - j)) /
                    ((n.factorial : ℝ) * (n : ℝ) ^ 2 * (4 / w) ^ n) =
                  (w ^ j / (j.factorial : ℝ)) * Q 2 n j := by
                simpa [Real.rpow_natCast] using choose_ratio_eq_Q w 2 hw_pos hj'.1 hjn
              have hr_pos : ((n - j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - j ≠ 0)
              have hn_pos : (n : ℝ) ≠ 0 := by positivity
              simp only [B]
              calc
                (Nat.choose (4 * n + j) j : ℝ) * (7 / ((n - j : ℕ) : ℝ)) *
                    (((n - j).factorial : ℝ) * ((n - j : ℕ) : ℝ) ^ 3 * (4 / w) ^ (n - j)) /
                    ((n.factorial : ℝ) * (n : ℝ) ^ 3 * (4 / w) ^ n)
                    = (7 / (n : ℝ)) *
                        ((Nat.choose (4 * n + j) j : ℝ) *
                          (((n - j).factorial : ℝ) * ((n - j : ℕ) : ℝ) ^ 2 * (4 / w) ^ (n - j)) /
                          ((n.factorial : ℝ) * (n : ℝ) ^ 2 * (4 / w) ^ n)) := by
                  field_simp
                _ = (7 / (n : ℝ)) * (w ^ j / (j.factorial : ℝ)) * Q 2 n j := by
                  rw [hratio]; ring
            rw [hq2] at hmul_le
            exact hmul_le
          · exact hmul_le
        have hsum := Finset.sum_le_sum hterm_lo
        rw [Finset.sum_add_distrib] at hsum
        have hIcc2 :
            ∑ j ∈ Finset.Icc 1 (n / 2),
                (if 2 ≤ j then (7 / (n : ℝ)) * (w ^ j / (j.factorial : ℝ)) * Q 2 n j *
                  (((9 / 5 : ℝ) ^ j - 1 - (j : ℝ) * (4 / 5)) / (4 / 5) ^ 2) else 0) =
              ∑ j ∈ Finset.Icc 2 (n / 2),
                (7 / (n : ℝ)) * (w ^ j / (j.factorial : ℝ)) * Q 2 n j *
                  (((9 / 5 : ℝ) ^ j - 1 - (j : ℝ) * (4 / 5)) / (4 / 5) ^ 2) := by
          rw [sum_Icc_split _ (by omega : 1 ≤ 2) (by omega : 1 ≤ 2) (by omega : 2 ≤ n / 2 + 1),
            show 2 - 1 = 1 by rfl, Finset.Icc_self, Finset.sum_singleton, if_neg (by omega), zero_add]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [if_pos (Finset.mem_Icc.mp hj).1]
        rw [hIcc2] at hsum
        exact hsum
      have hn_pos : (0 : ℝ) < n := by positivity
      have hn45r : (45 : ℝ) ≤ n := by exact_mod_cast hn45
      have hs1_bnd := aSeq_le_B_s1 hw hn45
      have hs2_bnd := aSeq_le_B_s2 hw hn45
      -- 3) Combine hs1_bnd, hs2_bnd, and h_hi: 1 - 0.76 / n + 32 / n^2 ≤ 1 for n ≥ 45
      have hnet : 1 - (335 / 100 : ℝ) / n + (28 : ℝ) / (n : ℝ) ^ 2 +
          ((259 / 100 : ℝ) / n + (2 : ℝ) / (n : ℝ) ^ 2) + 2 / (n : ℝ) ^ 2 ≤ 1 := by
        have hrew : (1 - (335 / 100 : ℝ) / n + (28 : ℝ) / (n : ℝ) ^ 2 +
              ((259 / 100 : ℝ) / n + (2 : ℝ) / (n : ℝ) ^ 2) + 2 / (n : ℝ) ^ 2) - 1 =
            (32 - (76 / 100 : ℝ) * n) / (n : ℝ) ^ 2 := by
          field_simp; ring
        rw [← sub_nonpos, hrew]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      linarith

end StageA

/-! ## Module 4: Stage B — Normalization, Recurrence Decomposition, and Convergence -/

section StageB

noncomputable def M (w : ℝ) (n : ℕ) : ℝ :=
  (n.factorial : ℝ) * (n : ℝ) ^ (alphaW w) * (4 / w) ^ n

noncomputable def dSeq (A : PowerSeries ℚ) (w : ℝ) (n : ℕ) : ℝ :=
  aSeq A n / M w n

lemma M_pos {w : ℝ} (hw : 0 < w) {n : ℕ} (hn : 1 ≤ n) : 0 < M w n := by
  unfold M
  have h1 : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

lemma dSeq_pos {A B_ps : PowerSeries ℚ} (hsol : IsSol A B_ps)
    {w : ℝ} (hw : 0 < w) {n : ℕ} (hn : 1 ≤ n) : 0 < dSeq A w n :=
  div_pos (aSeq_pos hsol n) (M_pos hw hn)

lemma aSeq_one {A B_ps : PowerSeries ℚ} (hsol : IsSol A B_ps) : aSeq A 1 = 5 := by
  rw [aSeq_rec hsol le_rfl, Finset.Icc_self, Finset.sum_singleton]
  simp only [Nat.sub_self, pow_one, mul_one, Fps, PowerSeries.coeff_mk, aSeq_zero hsol]
  norm_num

lemma B_div_M_le {w : ℝ} (hw : w * Real.exp w = 1) {n : ℕ} (hn : 1 ≤ n) :
    B w n / M w n ≤ (n : ℝ) ^ 2 := by
  have hw_pos : 0 < w := w_pos hw
  have hα := alphaW_bounds hw
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : (n : ℝ) ^ (1 : ℝ) ≤ (n : ℝ) ^ (alphaW w) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (le_of_lt hα.1)
  rw [Real.rpow_one] at hpow
  have hM_pos : 0 < M w n := M_pos hw_pos hn
  rw [div_le_iff₀ hM_pos]
  simp only [B, M]
  have hmul : (n.factorial : ℝ) * (n : ℝ) * (n : ℝ) ^ 2 * (4 / w) ^ n ≤
      (n.factorial : ℝ) * (n : ℝ) ^ (alphaW w) * (n : ℝ) ^ 2 * (4 / w) ^ n := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  linarith [show (n.factorial : ℝ) * (n : ℝ) ^ 3 * (4 / w) ^ n =
      (n.factorial : ℝ) * (n : ℝ) * (n : ℝ) ^ 2 * (4 / w) ^ n by ring,
    show (n : ℝ) ^ 2 * ((n.factorial : ℝ) * (n : ℝ) ^ (alphaW w) * (4 / w) ^ n) =
      (n.factorial : ℝ) * (n : ℝ) ^ (alphaW w) * (n : ℝ) ^ 2 * (4 / w) ^ n by ring]

lemma BM_ratio_le {w : ℝ} (hw : w * Real.exp w = 1) {r i : ℕ} (hi1 : 1 ≤ i) (hir : i < r) :
    B w i * M w (r - i) ≤ ((i : ℝ) ^ 3 / (Nat.choose r i : ℝ)) * M w r := by
  have hα0 : 0 ≤ alphaW w := by linarith [(alphaW_bounds hw).1]
  have hir_le : i ≤ r := le_of_lt hir
  have hch : (Nat.choose r i : ℝ) * (i.factorial : ℝ) * ((r - i).factorial : ℝ) =
      (r.factorial : ℝ) := by
    exact_mod_cast (by have := Nat.choose_mul_factorial_mul_factorial hir_le; linarith)
  have hch_pos : (0 : ℝ) < Nat.choose r i := by
    exact_mod_cast Nat.choose_pos hir_le
  have hpow : (4 / w) ^ i * (4 / w) ^ (r - i) = (4 / w) ^ r := by
    rw [← pow_add, Nat.add_sub_of_le hir_le]
  have hrpow : ((r - i : ℕ) : ℝ) ^ (alphaW w) ≤ (r : ℝ) ^ (alphaW w) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : r - i ≤ r)) hα0
  have hw_pos : 0 < w := w_pos hw
  have heq : (i.factorial : ℝ) * ((r - i).factorial : ℝ) =
      (r.factorial : ℝ) / (Nat.choose r i : ℝ) := by
    rw [eq_div_iff (ne_of_gt hch_pos), ← hch]; ring
  simp only [B, M]
  calc
    (i.factorial : ℝ) * (i : ℝ) ^ 3 * (4 / w) ^ i *
        (((r - i).factorial : ℝ) * ((r - i : ℕ) : ℝ) ^ (alphaW w) * (4 / w) ^ (r - i))
        = ((i.factorial : ℝ) * ((r - i).factorial : ℝ)) * (i : ℝ) ^ 3 *
            ((r - i : ℕ) : ℝ) ^ (alphaW w) * ((4 / w) ^ i * (4 / w) ^ (r - i)) := by ring
    _ = ((r.factorial : ℝ) / (Nat.choose r i : ℝ)) * (i : ℝ) ^ 3 *
          ((r - i : ℕ) : ℝ) ^ (alphaW w) * (4 / w) ^ r := by rw [heq, hpow]
    _ ≤ ((r.factorial : ℝ) / (Nat.choose r i : ℝ)) * (i : ℝ) ^ 3 *
          (r : ℝ) ^ (alphaW w) * (4 / w) ^ r := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow (by positivity)) (by positivity)
    _ = ((i : ℝ) ^ 3 / (Nat.choose r i : ℝ)) *
          ((r.factorial : ℝ) * (r : ℝ) ^ (alphaW w) * (4 / w) ^ r) := by ring

private lemma BM_sum_tail_coeff {r : ℕ} (hr12 : 12 ≤ r) :
    ∑ i ∈ Finset.Icc 2 (r / 2), ((i : ℝ) ^ 3 / (Nat.choose r i : ℝ)) ≤ 6875 / (r : ℝ) ^ 2 := by
  have hr_pos : (0 : ℝ) < r := by positivity
  have hr12r : (12 : ℝ) ≤ r := by exact_mod_cast hr12
  let f : ℕ → ℝ := fun i => (i : ℝ) ^ 3 / (Nat.choose r i : ℝ)
  change ∑ i ∈ Finset.Icc 2 (r / 2), f i ≤ 6875 / (r : ℝ) ^ 2
  rw [sum_Icc_split f (by omega : 1 ≤ 6) (by omega : 2 ≤ 6) (by omega : 6 ≤ r / 2 + 1),
    show 6 - 1 = 5 by rfl]
  rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
    Finset.sum_Icc_succ_top (by omega), Finset.Icc_self, Finset.sum_singleton]
  have hr1_ge : (11 / 12 : ℝ) * r ≤ (r : ℝ) - 1 := by linarith
  have hr2_ge : (10 / 12 : ℝ) * r ≤ (r : ℝ) - 2 := by linarith
  have hr3_ge : (9 / 12 : ℝ) * r ≤ (r : ℝ) - 3 := by linarith
  have hr4_ge : (8 / 12 : ℝ) * r ≤ (r : ℝ) - 4 := by linarith
  have hr5_ge : (7 / 12 : ℝ) * r ≤ (r : ℝ) - 5 := by linarith
  have hf2 : f 2 ≤ 18 / (r : ℝ) ^ 2 := by
    have hch2 : (Nat.choose r 2 : ℝ) = (r : ℝ) * ((r : ℝ) - 1) / 2 := by
      rw [choose_ge_desc_div r 2 (by omega)]
      have hdesc : Nat.descFactorial r 2 = r * (r - 1) := by
        simp [Nat.descFactorial_succ, Nat.descFactorial_zero]; ring
      rw [hdesc, show Nat.factorial 2 = 2 by decide]
      push_cast; rw [Nat.cast_sub (by omega : 1 ≤ r)]; norm_num
    dsimp [f]; rw [hch2]
    have hden : (11 / 24 : ℝ) * (r : ℝ) ^ 2 ≤ (r : ℝ) * ((r : ℝ) - 1) / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hr1_ge (le_of_lt hr_pos)
      linarith
    have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ 3) (by positivity) hden
    have h2 : ((2 : ℝ) ^ 3) / ((11 / 24 : ℝ) * (r : ℝ) ^ 2) ≤ 18 / (r : ℝ) ^ 2 := by
      have : ((2 : ℝ) ^ 3) / ((11 / 24 : ℝ) * (r : ℝ) ^ 2) = (192 / 11 : ℝ) / (r : ℝ) ^ 2 := by ring
      rw [this]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    push_cast; exact le_trans h1 h2
  have hf3 : f 3 ≤ 18 / (r : ℝ) ^ 2 := by
    have hch3 : (Nat.choose r 3 : ℝ) = (r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2) / 6 := by
      rw [choose_ge_desc_div r 3 (by omega)]
      have hdesc : Nat.descFactorial r 3 = r * (r - 1) * (r - 2) := by
        simp [Nat.descFactorial_succ, Nat.descFactorial_zero]; ring
      rw [hdesc, show Nat.factorial 3 = 6 by decide]
      push_cast; rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_sub (by omega : 2 ≤ r)]; norm_num
    dsimp [f]; rw [hch3]
    have h12 : (110 / 144 : ℝ) * (r : ℝ) ^ 2 ≤ ((r : ℝ) - 1) * ((r : ℝ) - 2) := by
      have hm := mul_le_mul hr1_ge hr2_ge (by positivity) (by linarith)
      linarith
    have h123 : (110 / 12 : ℝ) * (r : ℝ) ^ 2 ≤ (r : ℝ) * (((r : ℝ) - 1) * ((r : ℝ) - 2)) := by
      have h1 := mul_le_mul_of_nonneg_left h12 (le_of_lt hr_pos)
      have h2 : (110 / 12 : ℝ) * (r : ℝ) ^ 2 ≤ (r : ℝ) * ((110 / 144 : ℝ) * (r : ℝ) ^ 2) := by
        have h3 : 12 * (r : ℝ) ^ 2 ≤ (r : ℝ) ^ 3 := by
          have : (r : ℝ) ^ 3 = (r : ℝ) * (r : ℝ) ^ 2 := by ring
          rw [this]; exact mul_le_mul_of_nonneg_right hr12r (by positivity)
        linarith
      linarith
    have hden : (110 / 72 : ℝ) * (r : ℝ) ^ 2 ≤ (r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2) / 6 := by
      linarith
    have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ (3 : ℝ) ^ 3) (by positivity) hden
    have h2 : ((3 : ℝ) ^ 3) / ((110 / 72 : ℝ) * (r : ℝ) ^ 2) ≤ 18 / (r : ℝ) ^ 2 := by
      have : ((3 : ℝ) ^ 3) / ((110 / 72 : ℝ) * (r : ℝ) ^ 2) = (1944 / 110 : ℝ) / (r : ℝ) ^ 2 := by ring
      rw [this]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    push_cast; exact le_trans h1 h2
  have hf4 : f 4 ≤ 19 / (r : ℝ) ^ 2 := by
    have hch4 : (Nat.choose r 4 : ℝ) =
        (r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2) * ((r : ℝ) - 3) / 24 := by
      rw [choose_ge_desc_div r 4 (by omega)]
      have hdesc : Nat.descFactorial r 4 = r * (r - 1) * (r - 2) * (r - 3) := by
        simp [Nat.descFactorial_succ, Nat.descFactorial_zero]; ring
      rw [hdesc, show Nat.factorial 4 = 24 by decide]
      push_cast
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_sub (by omega : 2 ≤ r),
        Nat.cast_sub (by omega : 3 ≤ r)]
      norm_num
    dsimp [f]; rw [hch4]
    have h12 : (110 / 144 : ℝ) * (r : ℝ) ^ 2 ≤ ((r : ℝ) - 1) * ((r : ℝ) - 2) := by
      have hm := mul_le_mul hr1_ge hr2_ge (by positivity) (by linarith); linarith
    have h123 : (990 / 1728 : ℝ) * (r : ℝ) ^ 3 ≤ ((r : ℝ) - 1) * ((r : ℝ) - 2) * ((r : ℝ) - 3) := by
      have hm := mul_le_mul h12 hr3_ge (by positivity) (by linarith); linarith
    have hden : (990 / 288 : ℝ) * (r : ℝ) ^ 2 ≤
        (r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2) * ((r : ℝ) - 3) / 24 := by
      have h1 := mul_le_mul_of_nonneg_left h123 (le_of_lt hr_pos)
      have hr2_144 : (144 : ℝ) * (r : ℝ) ^ 2 ≤ (r : ℝ) ^ 4 := by
        have : (144 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
        nlinarith [show (0 : ℝ) ≤ (r : ℝ) ^ 2 by positivity]
      linarith
    have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ (4 : ℝ) ^ 3) (by positivity) hden
    have h2 : ((4 : ℝ) ^ 3) / ((990 / 288 : ℝ) * (r : ℝ) ^ 2) ≤ 19 / (r : ℝ) ^ 2 := by
      have : ((4 : ℝ) ^ 3) / ((990 / 288 : ℝ) * (r : ℝ) ^ 2) = (18432 / 990 : ℝ) / (r : ℝ) ^ 2 := by ring
      rw [this]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    push_cast; exact le_trans h1 h2
  have hf5 : f 5 ≤ 23 / (r : ℝ) ^ 2 := by
    have hch5 : (Nat.choose r 5 : ℝ) =
        (r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2) * ((r : ℝ) - 3) * ((r : ℝ) - 4) / 120 := by
      rw [choose_ge_desc_div r 5 (by omega), descFactorial_five r (by omega),
        show Nat.factorial 5 = 120 by decide]
      norm_num
    dsimp [f]; rw [hch5]
    have h12 : (110 / 144 : ℝ) * (r : ℝ) ^ 2 ≤ ((r : ℝ) - 1) * ((r : ℝ) - 2) := by
      have hm := mul_le_mul hr1_ge hr2_ge (by positivity) (by linarith); linarith
    have h123 : (990 / 1728 : ℝ) * (r : ℝ) ^ 3 ≤ ((r : ℝ) - 1) * ((r : ℝ) - 2) * ((r : ℝ) - 3) := by
      have hm := mul_le_mul h12 hr3_ge (by positivity) (by linarith); linarith
    have h1234 : (7920 / 20736 : ℝ) * (r : ℝ) ^ 4 ≤
        ((r : ℝ) - 1) * ((r : ℝ) - 2) * ((r : ℝ) - 3) * ((r : ℝ) - 4) := by
      have hm := mul_le_mul h123 hr4_ge (by positivity) (le_trans (by positivity) h123); linarith
    have hden : (7920 * 1728 / (20736 * 120) : ℝ) * (r : ℝ) ^ 2 ≤
        (r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2) * ((r : ℝ) - 3) * ((r : ℝ) - 4) / 120 := by
      have h1 := mul_le_mul_of_nonneg_left h1234 (le_of_lt hr_pos)
      have hr3_1728 : (1728 : ℝ) * (r : ℝ) ^ 2 ≤ (r : ℝ) ^ 5 := by
        have : (1728 : ℝ) ≤ (r : ℝ) ^ 3 := by
          have : (144 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
          nlinarith
        calc
          (1728 : ℝ) * (r : ℝ) ^ 2 ≤ (r : ℝ) ^ 3 * (r : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right this (by positivity)
          _ = (r : ℝ) ^ 5 := by ring
      linarith
    have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ (5 : ℝ) ^ 3) (by positivity) hden
    have h2 : ((5 : ℝ) ^ 3) / ((7920 * 1728 / (20736 * 120) : ℝ) * (r : ℝ) ^ 2) ≤ 23 / (r : ℝ) ^ 2 := by
      have : ((5 : ℝ) ^ 3) / ((7920 * 1728 / (20736 * 120) : ℝ) * (r : ℝ) ^ 2) =
          (125 * 20736 * 120 / (7920 * 1728) : ℝ) / (r : ℝ) ^ 2 := by ring
      rw [this]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    push_cast; exact le_trans h1 h2
  have hmid : ∑ i ∈ Finset.Icc 6 (r / 2), f i ≤ 405 / (r : ℝ) ^ 2 := by
    have hch6 : (Nat.choose r 6 : ℝ) =
        (r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2) * ((r : ℝ) - 3) * ((r : ℝ) - 4) * ((r : ℝ) - 5) / 720 := by
      rw [choose_ge_desc_div r 6 (by omega)]
      have hdesc : Nat.descFactorial r 6 = r * (r - 1) * (r - 2) * (r - 3) * (r - 4) * (r - 5) := by
        simp [Nat.descFactorial_succ, Nat.descFactorial_zero]; ring
      rw [hdesc, show Nat.factorial 6 = 720 by decide]
      push_cast
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_sub (by omega : 2 ≤ r),
        Nat.cast_sub (by omega : 3 ≤ r), Nat.cast_sub (by omega : 4 ≤ r),
        Nat.cast_sub (by omega : 5 ≤ r)]
      norm_num
    have hterm : ∀ i ∈ Finset.Icc 6 (r / 2), f i ≤ ((r : ℝ) ^ 3 / 8) / (Nat.choose r 6 : ℝ) := by
      intro i hi
      have hi' := Finset.mem_Icc.mp hi
      have hch_ge : (Nat.choose r 6 : ℝ) ≤ Nat.choose r i := by
        exact_mod_cast choose_le_of_between hi'.1 (by omega)
      have hch6_pos : (0 : ℝ) < Nat.choose r 6 := by
        exact_mod_cast Nat.choose_pos (by omega : 6 ≤ r)
      have hi3 : (i : ℝ) ^ 3 ≤ (r : ℝ) ^ 3 / 8 := by
        have hi_le : (i : ℝ) ≤ (r : ℝ) / 2 := by
          have : 2 * (i : ℝ) ≤ r := by exact_mod_cast (by omega : 2 * i ≤ r)
          linarith
        calc
          (i : ℝ) ^ 3 ≤ ((r : ℝ) / 2) ^ 3 := pow_le_pow_left₀ (by positivity) hi_le 3
          _ = (r : ℝ) ^ 3 / 8 := by ring
      dsimp [f]
      exact le_trans (div_le_div_of_nonneg_right hi3 (by positivity))
        (div_le_div_of_nonneg_left (by positivity) hch6_pos hch_ge)
    have hsum_card : ∑ i ∈ Finset.Icc 6 (r / 2), f i ≤
        (r : ℝ) * (((r : ℝ) ^ 3 / 8) / (Nat.choose r 6 : ℝ)) := by
      have hc1 : ((Finset.Icc 6 (r / 2)).card : ℝ) ≤ r := by
        simp only [Nat.card_Icc]
        exact_mod_cast (by omega : r / 2 + 1 - 6 ≤ r)
      calc
        ∑ i ∈ Finset.Icc 6 (r / 2), f i
            ≤ ∑ _i ∈ Finset.Icc 6 (r / 2), (((r : ℝ) ^ 3 / 8) / (Nat.choose r 6 : ℝ)) :=
          Finset.sum_le_sum hterm
        _ = ((Finset.Icc 6 (r / 2)).card : ℝ) * (((r : ℝ) ^ 3 / 8) / (Nat.choose r 6 : ℝ)) := by simp
        _ ≤ (r : ℝ) * (((r : ℝ) ^ 3 / 8) / (Nat.choose r 6 : ℝ)) :=
          mul_le_mul_of_nonneg_right hc1 (by positivity)
    have h12 : (110 / 144 : ℝ) * (r : ℝ) ^ 2 ≤ ((r : ℝ) - 1) * ((r : ℝ) - 2) := by
      have hm := mul_le_mul hr1_ge hr2_ge (by positivity) (by linarith); linarith
    have h123 : (990 / 1728 : ℝ) * (r : ℝ) ^ 3 ≤ ((r : ℝ) - 1) * ((r : ℝ) - 2) * ((r : ℝ) - 3) := by
      have hm := mul_le_mul h12 hr3_ge (by positivity) (by linarith); linarith
    have h1234 : (7920 / 20736 : ℝ) * (r : ℝ) ^ 4 ≤
        ((r : ℝ) - 1) * ((r : ℝ) - 2) * ((r : ℝ) - 3) * ((r : ℝ) - 4) := by
      have hm := mul_le_mul h123 hr4_ge (by positivity) (le_trans (by positivity) h123); linarith
    have hden : (55440 / 248832 : ℝ) * (r : ℝ) ^ 5 ≤
        ((r : ℝ) - 1) * ((r : ℝ) - 2) * ((r : ℝ) - 3) * ((r : ℝ) - 4) * ((r : ℝ) - 5) := by
      have hm := mul_le_mul h1234 hr5_ge (by positivity) (le_trans (by positivity) h1234); linarith
    have hrew_eq : (r : ℝ) * (((r : ℝ) ^ 3 / 8) / (Nat.choose r 6 : ℝ)) =
        90 * (r : ℝ) ^ 3 /
          (((r : ℝ) - 1) * ((r : ℝ) - 2) * ((r : ℝ) - 3) * ((r : ℝ) - 4) * ((r : ℝ) - 5)) := by
      rw [hch6]
      have hne1 : (r : ℝ) - 1 ≠ 0 := by linarith
      have hne2 : (r : ℝ) - 2 ≠ 0 := by linarith
      have hne3 : (r : ℝ) - 3 ≠ 0 := by linarith
      have hne4 : (r : ℝ) - 4 ≠ 0 := by linarith
      have hne5 : (r : ℝ) - 5 ≠ 0 := by linarith
      field_simp; ring
    have hdiv_le : 90 * (r : ℝ) ^ 3 /
          (((r : ℝ) - 1) * ((r : ℝ) - 2) * ((r : ℝ) - 3) * ((r : ℝ) - 4) * ((r : ℝ) - 5)) ≤
        90 * (r : ℝ) ^ 3 / ((55440 / 248832 : ℝ) * (r : ℝ) ^ 5) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    have h405 : 90 * (r : ℝ) ^ 3 / ((55440 / 248832 : ℝ) * (r : ℝ) ^ 5) ≤ 405 / (r : ℝ) ^ 2 := by
      have heq : 90 * (r : ℝ) ^ 3 / ((55440 / 248832 : ℝ) * (r : ℝ) ^ 5) =
          (90 * 248832 / 55440 : ℝ) / (r : ℝ) ^ 2 := by
        field_simp
      rw [heq]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith [hsum_card, hrew_eq, hdiv_le, h405]
  have hsum_num : 18 / (r : ℝ) ^ 2 + 18 / (r : ℝ) ^ 2 + 19 / (r : ℝ) ^ 2 + 23 / (r : ℝ) ^ 2 +
      405 / (r : ℝ) ^ 2 ≤ 6875 / (r : ℝ) ^ 2 := by
    have hrew : 18 / (r : ℝ) ^ 2 + 18 / (r : ℝ) ^ 2 + 19 / (r : ℝ) ^ 2 + 23 / (r : ℝ) ^ 2 +
        405 / (r : ℝ) ^ 2 = (18 + 18 + 19 + 23 + 405 : ℝ) / (r : ℝ) ^ 2 := by ring
    rw [hrew]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  linarith

lemma BM_sum_tail {w : ℝ} (hw : w * Real.exp w = 1) {r : ℕ} (hr : 2 ≤ r) :
    ∑ i ∈ Finset.Icc 2 (r / 2), B w i * M w (r - i) ≤ (6875 / (r : ℝ) ^ 2) * M w r := by
  have hw_pos : 0 < w := w_pos hw
  have hM_nn : 0 ≤ M w r := le_of_lt (M_pos hw_pos (by omega))
  have hterm : ∑ i ∈ Finset.Icc 2 (r / 2), B w i * M w (r - i) ≤
      (∑ i ∈ Finset.Icc 2 (r / 2), ((i : ℝ) ^ 3 / (Nat.choose r i : ℝ))) * M w r := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_Icc.mp hi
    exact BM_ratio_le hw (by omega) (by omega)
  refine le_trans hterm (mul_le_mul_of_nonneg_right ?_ hM_nn)
  by_cases hr12 : r < 12
  · rcases lt_or_ge r 4 with hr4 | hr4
    · have : Finset.Icc 2 (r / 2) = ∅ := by ext x; simp; omega
      rw [this, Finset.sum_empty]; positivity
    · have hr_pos : (0 : ℝ) < r := by positivity
      have hterm_sm : ∀ i ∈ Finset.Icc 2 (r / 2), ((i : ℝ) ^ 3 / (Nat.choose r i : ℝ)) ≤ 125 / (r : ℝ) := by
        intro i hi
        have hi' := Finset.mem_Icc.mp hi
        have hi5 : (i : ℝ) ≤ 5 := by exact_mod_cast (by omega : i ≤ 5)
        have hi3 : (i : ℝ) ^ 3 ≤ 125 := by
          have : (i : ℝ) ^ 3 ≤ (5 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hi5 3
          linarith
        have hch_ge : (r : ℝ) ≤ Nat.choose r i := by
          have h1 : Nat.choose r 1 ≤ Nat.choose r i := choose_le_of_between (by omega) (by omega)
          rw [Nat.choose_one_right] at h1
          exact_mod_cast h1
        calc
          (i : ℝ) ^ 3 / (Nat.choose r i : ℝ) ≤ 125 / (Nat.choose r i : ℝ) :=
            div_le_div_of_nonneg_right hi3 (by positivity)
          _ ≤ 125 / (r : ℝ) := div_le_div_of_nonneg_left (by norm_num) hr_pos hch_ge
      have hcard : ((Finset.Icc 2 (r / 2)).card : ℝ) ≤ 4 := by
        simp only [Nat.card_Icc]
        exact_mod_cast (by omega : r / 2 + 1 - 2 ≤ 4)
      have hsum : ∑ i ∈ Finset.Icc 2 (r / 2), ((i : ℝ) ^ 3 / (Nat.choose r i : ℝ)) ≤
          4 * (125 / (r : ℝ)) := by
        calc
          ∑ i ∈ Finset.Icc 2 (r / 2), ((i : ℝ) ^ 3 / (Nat.choose r i : ℝ))
              ≤ ∑ _i ∈ Finset.Icc 2 (r / 2), (125 / (r : ℝ)) := Finset.sum_le_sum hterm_sm
          _ = ((Finset.Icc 2 (r / 2)).card : ℝ) * (125 / (r : ℝ)) := by simp
          _ ≤ 4 * (125 / (r : ℝ)) := mul_le_mul_of_nonneg_right hcard (by positivity)
      have hle_6875 : 4 * (125 / (r : ℝ)) ≤ 6875 / (r : ℝ) ^ 2 := by
        have hr11 : (r : ℝ) ≤ 11 := by exact_mod_cast (by omega : r ≤ 11)
        rw [show 4 * (125 / (r : ℝ)) = 500 / (r : ℝ) by ring, div_le_div_iff₀ hr_pos (by positivity)]
        nlinarith [show (0 : ℝ) ≤ (r : ℝ) by positivity]
      exact le_trans hsum hle_6875
  · push Not at hr12
    exact BM_sum_tail_coeff hr12

lemma BM_sum_full {w : ℝ} (hw : w * Real.exp w = 1) {r : ℕ} (hr : 2 ≤ r) :
    ∑ i ∈ Finset.Icc 1 (r / 2), B w i * M w (r - i) ≤ (625 / (r : ℝ)) * M w r := by
  have hw_pos : 0 < w := w_pos hw
  have hM_nn : 0 ≤ M w r := le_of_lt (M_pos hw_pos (by omega))
  have hr_pos : (0 : ℝ) < r := by positivity
  by_cases hr12 : r < 12
  · have hterm : ∑ i ∈ Finset.Icc 1 (r / 2), B w i * M w (r - i) ≤
        (∑ i ∈ Finset.Icc 1 (r / 2), ((i : ℝ) ^ 3 / (Nat.choose r i : ℝ))) * M w r := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := Finset.mem_Icc.mp hi
      exact BM_ratio_le hw hi'.1 (by omega)
    have hterm_sm : ∀ i ∈ Finset.Icc 1 (r / 2),
        ((i : ℝ) ^ 3 / (Nat.choose r i : ℝ)) ≤ 125 / (r : ℝ) := by
      intro i hi
      have hi' := Finset.mem_Icc.mp hi
      have hi5 : (i : ℝ) ≤ 5 := by exact_mod_cast (by omega : i ≤ 5)
      have hi3 : (i : ℝ) ^ 3 ≤ 125 := by
        have : (i : ℝ) ^ 3 ≤ (5 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hi5 3
        linarith
      have hch_ge : (r : ℝ) ≤ Nat.choose r i := by
        have h1 : Nat.choose r 1 ≤ Nat.choose r i := choose_le_of_between hi'.1 (by omega)
        rw [Nat.choose_one_right] at h1
        exact_mod_cast h1
      calc
        (i : ℝ) ^ 3 / (Nat.choose r i : ℝ) ≤ 125 / (Nat.choose r i : ℝ) :=
          div_le_div_of_nonneg_right hi3 (by positivity)
        _ ≤ 125 / (r : ℝ) := div_le_div_of_nonneg_left (by norm_num) hr_pos hch_ge
    have hcard : ((Finset.Icc 1 (r / 2)).card : ℝ) ≤ 5 := by
      simp only [Nat.card_Icc]
      exact_mod_cast (by omega : r / 2 + 1 - 1 ≤ 5)
    have hsum : ∑ i ∈ Finset.Icc 1 (r / 2), ((i : ℝ) ^ 3 / (Nat.choose r i : ℝ)) ≤ 625 / (r : ℝ) := by
      calc
        ∑ i ∈ Finset.Icc 1 (r / 2), ((i : ℝ) ^ 3 / (Nat.choose r i : ℝ))
            ≤ ∑ _i ∈ Finset.Icc 1 (r / 2), (125 / (r : ℝ)) := Finset.sum_le_sum hterm_sm
        _ = ((Finset.Icc 1 (r / 2)).card : ℝ) * (125 / (r : ℝ)) := by simp
        _ ≤ 5 * (125 / (r : ℝ)) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 625 / (r : ℝ) := by ring
    exact le_trans hterm (mul_le_mul_of_nonneg_right hsum hM_nn)
  · push Not at hr12
    rw [sum_Icc_split _ (by omega : 1 ≤ 2) (by omega : 1 ≤ 2) (by omega : 2 ≤ r / 2 + 1),
      show 2 - 1 = 1 by rfl, Finset.Icc_self, Finset.sum_singleton]
    have h1 : B w 1 * M w (r - 1) ≤ (1 / (r : ℝ)) * M w r := by
      have hbm := BM_ratio_le hw (r := r) (i := 1) le_rfl (by omega)
      simpa [Nat.choose_one_right] using hbm
    have htail := BM_sum_tail hw hr
    have hr12r : (12 : ℝ) ≤ r := by exact_mod_cast hr12
    have htail_le : (6875 / (r : ℝ) ^ 2) * M w r ≤ (624 / (r : ℝ)) * M w r := by
      refine mul_le_mul_of_nonneg_right ?_ hM_nn
      rw [div_le_div_iff₀ (by positivity) hr_pos]
      nlinarith
    have hcomb : (1 / (r : ℝ)) * M w r + (624 / (r : ℝ)) * M w r = (625 / (r : ℝ)) * M w r := by ring
    linarith

private lemma M_nonneg {w : ℝ} (hw : 0 < w) (n : ℕ) : 0 ≤ M w n := by
  unfold M
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (pow_nonneg (div_nonneg (by norm_num) (le_of_lt hw)) _)

private lemma B_nonneg {w : ℝ} (hw : 0 < w) (n : ℕ) : 0 ≤ B w n := by
  unfold B
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
    (pow_nonneg (div_nonneg (by norm_num) (le_of_lt hw)) _)

private lemma coeff_G_pow_nonneg {A B_ps : PowerSeries ℚ} (hsol : IsSol A B_ps)
    (s r : ℕ) : 0 ≤ ((Fps A - 1) ^ s).coeff r := by
  have hG0 : (Fps A - 1).coeff 0 = 0 := by simp [Fps, aSeq_zero hsol]
  have hG_eq : ∀ k : ℕ, 1 ≤ k → (Fps A - 1).coeff k = aSeq A k := by
    intro k hk
    have hk0 : k ≠ 0 := by omega
    simp [Fps, PowerSeries.coeff_one, hk0]
  have hG_nn : ∀ k : ℕ, 0 ≤ (Fps A - 1).coeff k := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [hG0]
    · rw [hG_eq k (Nat.one_le_iff_ne_zero.mpr hk0)]
      exact le_of_lt (aSeq_pos hsol k)
  induction s generalizing r with
  | zero => simp [PowerSeries.coeff_one]; split_ifs <;> norm_num
  | succ s ihs =>
    rw [pow_succ, coeff_mul_range]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (ihs i) (hG_nn (r - i))

private lemma sum_reflect_le (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) (a r : ℕ) :
    ∑ i ∈ Finset.Icc (r / 2 + 1) (r - a), f (r - i) ≤ ∑ k ∈ Finset.Icc a (r / 2), f k := by
  have hinj : Set.InjOn (fun i : ℕ => r - i) (Finset.Icc (r / 2 + 1) (r - a)) := by
    intro i₁ hi₁ i₂ hi₂ heq
    simp only [Finset.coe_Icc, Set.mem_Icc] at hi₁ hi₂
    dsimp only at heq
    omega
  rw [← Finset.sum_image (f := f) (s := Finset.Icc (r / 2 + 1) (r - a)) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => hf k)
  intro k hk
  rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
  simp only [Finset.mem_Icc] at hi ⊢
  omega

lemma coeff_G_pow_le_B {A B_ps : PowerSeries ℚ} (hsol : IsSol A B_ps)
    {w : ℝ} (hw : w * Real.exp w = 1) {s r : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r) :
    ((Fps A - 1) ^ s).coeff r ≤ (4 / 5 : ℝ) ^ (s - 1) * B w r := by
  have hb := (coeff_Fps_sub_one_pow_bounds hsol (w_pos hw) (n := r + 1)
    (fun k hk _ => aSeq_le_B hsol hw k hk)).1
  exact hb s r hs hr (Nat.lt_succ_self r)

private lemma coeff_G_pow_step_div {A B_ps : PowerSeries ℚ} (hsol : IsSol A B_ps)
    {w : ℝ} (hw : w * Real.exp w = 1) {n : ℕ} {U : ℝ} (hU0 : 0 ≤ U)
    (hU : ∀ k, 1 ≤ k → k < n → dSeq A w k ≤ U)
    {k r : ℕ} (hk1 : 1 ≤ k) (hr2 : 2 ≤ r) (hrn : r < n)
    (ih_k : ∀ i, 1 ≤ i → i < r → ((Fps A - 1) ^ k).coeff i ≤ (625 : ℝ) ^ (k - 1) * U * M w i) :
    ((Fps A - 1) ^ (k + 1)).coeff r ≤ (1250 / (r : ℝ)) * (625 : ℝ) ^ (k - 1) * U * M w r := by
  let G : PowerSeries ℝ := Fps A - 1
  change (G ^ (k + 1)).coeff r ≤ (1250 / (r : ℝ)) * (625 : ℝ) ^ (k - 1) * U * M w r
  have hw_pos : 0 < w := w_pos hw
  have hG0 : G.coeff 0 = 0 := by simp [G, Fps, aSeq_zero hsol]
  have hG_eq : ∀ m : ℕ, 1 ≤ m → G.coeff m = aSeq A m := by
    intro m hm
    simp [G, Fps, PowerSeries.coeff_one, show m ≠ 0 by omega]
  have hG_nn : ∀ m : ℕ, 0 ≤ G.coeff m := by
    intro m
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [hG0]
    · rw [hG_eq m (Nat.one_le_iff_ne_zero.mpr hm0)]; exact le_of_lt (aSeq_pos hsol m)
  rw [pow_succ, coeff_mul_range]
  have hsplit_end :
      ∑ i ∈ Finset.range (r + 1), (G ^ k).coeff i * G.coeff (r - i) =
        ∑ i ∈ Finset.Icc 1 (r - 1), (G ^ k).coeff i * G.coeff (r - i) := by
    symm
    refine Finset.sum_subset (fun i hi => by
      simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢; omega) ?_
    intro i hi hni
    simp only [Finset.mem_range, Finset.mem_Icc, not_and, not_le] at hi hni
    rcases eq_or_ne i 0 with rfl | hi0
    · rw [coeff_pow_eq_zero_of_lt hG0 hk1, zero_mul]
    · have hir : r ≤ i := by omega
      rw [show r - i = 0 by omega, hG0, mul_zero]
  rw [hsplit_end, sum_Icc_split _ (by omega : 1 ≤ r / 2 + 1) (by omega : 1 ≤ r / 2 + 1) (by omega : r / 2 + 1 ≤ r - 1 + 1),
    Nat.add_sub_cancel]
  have hlo :
      ∑ i ∈ Finset.Icc 1 (r / 2), (G ^ k).coeff i * G.coeff (r - i) ≤
        (625 : ℝ) ^ (k - 1) * U * ∑ i ∈ Finset.Icc 1 (r / 2), B w i * M w (r - i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_Icc.mp hi
    have hg1 : (G ^ k).coeff i ≤ (625 : ℝ) ^ (k - 1) * B w i := by
      have h1 := coeff_G_pow_le_B hsol hw hk1 hi'.1
      have h45 : (4 / 5 : ℝ) ^ (k - 1) ≤ (625 : ℝ) ^ (k - 1) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      exact le_trans h1 (mul_le_mul_of_nonneg_right h45 (le_of_lt (B_pos hw_pos hi'.1)))
    have hg2 : G.coeff (r - i) ≤ U * M w (r - i) := by
      rw [hG_eq (r - i) (by omega)]
      have hM_pos : 0 < M w (r - i) := M_pos hw_pos (by omega)
      have hd := hU (r - i) (by omega) (by omega)
      rw [dSeq, div_le_iff₀ hM_pos] at hd
      exact hd
    calc
      (G ^ k).coeff i * G.coeff (r - i)
          ≤ ((625 : ℝ) ^ (k - 1) * B w i) * (U * M w (r - i)) :=
        mul_le_mul hg1 hg2 (hG_nn _) (mul_nonneg (by positivity) (le_of_lt (B_pos hw_pos hi'.1)))
      _ = (625 : ℝ) ^ (k - 1) * U * (B w i * M w (r - i)) := by ring
  have hhi :
      ∑ i ∈ Finset.Icc (r / 2 + 1) (r - 1), (G ^ k).coeff i * G.coeff (r - i) ≤
        (625 : ℝ) ^ (k - 1) * U * ∑ i ∈ Finset.Icc 1 (r / 2), B w i * M w (r - i) := by
    have h1 :
        ∑ i ∈ Finset.Icc (r / 2 + 1) (r - 1), (G ^ k).coeff i * G.coeff (r - i) ≤
          ∑ i ∈ Finset.Icc (r / 2 + 1) (r - 1), (625 : ℝ) ^ (k - 1) * U * (B w (r - i) * M w i) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := Finset.mem_Icc.mp hi
      have hg1 : (G ^ k).coeff i ≤ (625 : ℝ) ^ (k - 1) * U * M w i :=
        ih_k i (by omega) (by omega)
      have hg2 : G.coeff (r - i) ≤ B w (r - i) := by
        rw [hG_eq (r - i) (by omega)]
        exact aSeq_le_B hsol hw (r - i) (by omega)
      calc
        (G ^ k).coeff i * G.coeff (r - i)
            ≤ ((625 : ℝ) ^ (k - 1) * U * M w i) * B w (r - i) :=
          mul_le_mul hg1 hg2 (hG_nn _)
            (mul_nonneg (mul_nonneg (by positivity) hU0) (le_of_lt (M_pos hw_pos (by omega))))
        _ = (625 : ℝ) ^ (k - 1) * U * (B w (r - i) * M w i) := by ring
    rw [← Finset.mul_sum] at h1
    have hrefl := sum_reflect_le (fun j => B w j * M w (r - j))
      (fun j => mul_nonneg (B_nonneg hw_pos j) (M_nonneg hw_pos (r - j))) 1 r
    have hrefl_eq : ∑ i ∈ Finset.Icc (r / 2 + 1) (r - 1), B w (r - i) * M w i =
        ∑ i ∈ Finset.Icc (r / 2 + 1) (r - 1), B w (r - i) * M w (r - (r - i)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_Icc.mp hi
      rw [Nat.sub_sub_self (by omega)]
    rw [hrefl_eq] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_left hrefl (by positivity))
  have hbm := BM_sum_full hw hr2
  have hlo' : ∑ i ∈ Finset.Icc 1 (r / 2), (G ^ k).coeff i * G.coeff (r - i) ≤
      (625 : ℝ) ^ (k - 1) * U * ((625 / (r : ℝ)) * M w r) :=
    le_trans hlo (mul_le_mul_of_nonneg_left hbm (by positivity))
  have hhi' : ∑ i ∈ Finset.Icc (r / 2 + 1) (r - 1), (G ^ k).coeff i * G.coeff (r - i) ≤
      (625 : ℝ) ^ (k - 1) * U * ((625 / (r : ℝ)) * M w r) :=
    le_trans hhi (mul_le_mul_of_nonneg_left hbm (by positivity))
  linarith [show (625 : ℝ) ^ (k - 1) * U * ((625 / (r : ℝ)) * M w r) +
      (625 : ℝ) ^ (k - 1) * U * ((625 / (r : ℝ)) * M w r) =
      (1250 / (r : ℝ)) * (625 : ℝ) ^ (k - 1) * U * M w r by ring]

lemma coeff_G_pow_le_U {A B_ps : PowerSeries ℚ} (hsol : IsSol A B_ps)
    {w : ℝ} (hw : w * Real.exp w = 1) {n : ℕ} {U : ℝ} (hU0 : 0 ≤ U)
    (hU : ∀ k, 1 ≤ k → k < n → dSeq A w k ≤ U) :
    ∀ s r : ℕ, 1 ≤ s → 1 ≤ r → r < n →
      ((Fps A - 1) ^ s).coeff r ≤ (625 : ℝ) ^ (s - 1) * U * M w r := by
  intro s
  induction s with
  | zero => intro r hs; omega
  | succ s ihs =>
    intro r _ hr1 hrn
    rcases eq_or_ne s 0 with rfl | hs0
    · simp only [zero_add, pow_one, Nat.sub_self, pow_zero, one_mul]
      have hG_eq : (Fps A - 1).coeff r = aSeq A r := by
        simp [Fps, PowerSeries.coeff_one, show r ≠ 0 by omega]
      rw [hG_eq]
      have hM_pos : 0 < M w r := M_pos (w_pos hw) hr1
      have hd := hU r hr1 hrn
      rw [dSeq, div_le_iff₀ hM_pos] at hd
      exact hd
    · have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr hs0
      rcases le_or_gt r 1 with hr_le1 | hr2
      · have hr_eq1 : r = 1 := by omega
        have hG0 : (Fps A - 1).coeff 0 = 0 := by simp [Fps, aSeq_zero hsol]
        rw [hr_eq1, coeff_pow_eq_zero_of_lt hG0 (by omega : 1 < s + 1)]
        have hM_pos := le_of_lt (M_pos (w_pos hw) (by omega : 1 ≤ 1))
        positivity
      · have hdiv := coeff_G_pow_step_div hsol hw hU0 hU hs1 hr2 hrn
          (fun i hi1 hir => ihs i hs1 hi1 (by omega))
        have h1250 : (1250 / (r : ℝ)) ≤ 625 := by
          have hr2r : (2 : ℝ) ≤ r := by exact_mod_cast hr2
          rw [div_le_iff₀ (by positivity)]
          linarith
        have hM_nn : 0 ≤ M w r := le_of_lt (M_pos (w_pos hw) hr1)
        calc
          ((Fps A - 1) ^ (s + 1)).coeff r
              ≤ (1250 / (r : ℝ)) * (625 : ℝ) ^ (s - 1) * U * M w r := hdiv
          _ ≤ 625 * (625 : ℝ) ^ (s - 1) * U * M w r := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1250 (by positivity)) hU0) hM_nn
          _ = (625 : ℝ) ^ (s + 1 - 1) * U * M w r := by
            rw [Nat.add_sub_cancel, show s = (s - 1) + 1 by omega, pow_succ]
            simp only [Nat.sub_add_cancel hs1]
            ring

lemma coeff_G_pow_le_U_div {A B_ps : PowerSeries ℚ} (hsol : IsSol A B_ps)
    {w : ℝ} (hw : w * Real.exp w = 1) {n : ℕ} {U : ℝ} (hU0 : 0 ≤ U)
    (hU : ∀ k, 1 ≤ k → k < n → dSeq A w k ≤ U)
    {s r : ℕ} (hs : 2 ≤ s) (hr : 2 ≤ r) (hrn : r < n) :
    ((Fps A - 1) ^ s).coeff r ≤ (1250 / (r : ℝ)) * (625 : ℝ) ^ (s - 2) * U * M w r := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  have hk1 : 1 ≤ k := by omega
  rw [show k + 1 - 2 = k - 1 by omega]
  exact coeff_G_pow_step_div hsol hw hU0 hU hk1 hr hrn
    (fun i hi1 hir => coeff_G_pow_le_U hsol hw hU0 hU k i hk1 hi1 (by omega))

lemma coeff_G_pow_le_U_div_sq {A B_ps : PowerSeries ℚ} (hsol : IsSol A B_ps)
    {w : ℝ} (hw : w * Real.exp w = 1) {n : ℕ} {U : ℝ} (hU0 : 0 ≤ U)
    (hU : ∀ k, 1 ≤ k → k < n → dSeq A w k ≤ U)
    {s r : ℕ} (hs : 3 ≤ s) (hr : 3 ≤ r) (hrn : r < n) :
    ((Fps A - 1) ^ s).coeff r ≤ (4400000 / (r : ℝ) ^ 2) * (625 : ℝ) ^ (s - 3) * U * M w r := by
  let G : PowerSeries ℝ := Fps A - 1
  change (G ^ s).coeff r ≤ (4400000 / (r : ℝ) ^ 2) * (625 : ℝ) ^ (s - 3) * U * M w r
  have hw_pos : 0 < w := w_pos hw
  have hG0 : G.coeff 0 = 0 := by simp [G, Fps, aSeq_zero hsol]
  have hG_eq : ∀ m : ℕ, 1 ≤ m → G.coeff m = aSeq A m := by
    intro m hm
    simp [G, Fps, PowerSeries.coeff_one, show m ≠ 0 by omega]
  have hG_nn : ∀ m : ℕ, 0 ≤ G.coeff m := by
    intro m
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [hG0]
    · rw [hG_eq m (Nat.one_le_iff_ne_zero.mpr hm0)]; exact le_of_lt (aSeq_pos hsol m)
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  have hk2 : 2 ≤ k := by omega
  rw [show k + 1 - 3 = k - 2 by omega]
  rw [pow_succ, coeff_mul_range]
  have hsplit_end :
      ∑ i ∈ Finset.range (r + 1), (G ^ k).coeff i * G.coeff (r - i) =
        ∑ i ∈ Finset.Icc 2 (r - 1), (G ^ k).coeff i * G.coeff (r - i) := by
    symm
    refine Finset.sum_subset (fun i hi => by
      simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢; omega) ?_
    intro i hi hni
    simp only [Finset.mem_range, Finset.mem_Icc, not_and, not_le] at hi hni
    rcases lt_or_ge i 2 with hi2 | hi2
    · rw [coeff_pow_eq_zero_of_lt hG0 (by omega : i < k), zero_mul]
    · have hir : r ≤ i := by omega
      rw [show r - i = 0 by omega, hG0, mul_zero]
  rw [hsplit_end, show r - 1 = (r - 2) + 1 by omega,
    Finset.sum_Icc_succ_top (by omega : 2 ≤ r - 2 + 1), show r - 2 + 1 = r - 1 by omega]
  have htop :
      (G ^ k).coeff (r - 1) * G.coeff (r - (r - 1)) ≤
        (1875 / (r : ℝ) ^ 2) * (625 : ℝ) ^ (k - 2) * U * M w r := by
    rw [show r - (r - 1) = 1 by omega, hG_eq 1 le_rfl]
    have hg1 := coeff_G_pow_le_U_div hsol hw hU0 hU hk2 (by omega : 2 ≤ r - 1) (by omega)
    have hg2 : aSeq A 1 ≤ B w 1 := aSeq_le_B hsol hw 1 le_rfl
    have hbm : B w 1 * M w (r - 1) ≤ (1 / (r : ℝ)) * M w r := by
      have h1 := BM_ratio_le hw (r := r) (i := 1) le_rfl (by omega)
      simpa [Nat.choose_one_right] using h1
    have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
    have hrm1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 1)
    have hrm1_eq : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    have hinv : (1250 : ℝ) / ((r - 1 : ℕ) : ℝ) * (1 / (r : ℝ)) ≤ 1875 / (r : ℝ) ^ 2 := by
      rw [hrm1_eq, div_mul_div_comm, mul_one]
      rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
      nlinarith
    have hM_nn : 0 ≤ M w r := le_of_lt (M_pos hw_pos (by omega))
    have hM_rm1 : 0 ≤ M w (r - 1) := le_of_lt (M_pos hw_pos (by omega))
    calc
      (G ^ k).coeff (r - 1) * aSeq A 1
          ≤ ((1250 / ((r - 1 : ℕ) : ℝ)) * (625 : ℝ) ^ (k - 2) * U * M w (r - 1)) * B w 1 :=
        mul_le_mul hg1 hg2 (le_of_lt (aSeq_pos hsol 1))
          (mul_nonneg (mul_nonneg (by positivity) hU0) hM_rm1)
      _ = (1250 / ((r - 1 : ℕ) : ℝ)) * (625 : ℝ) ^ (k - 2) * U * (B w 1 * M w (r - 1)) := by ring
      _ ≤ (1250 / ((r - 1 : ℕ) : ℝ)) * (625 : ℝ) ^ (k - 2) * U * ((1 / (r : ℝ)) * M w r) :=
        mul_le_mul_of_nonneg_left hbm (mul_nonneg (by positivity) hU0)
      _ = ((1250 : ℝ) / ((r - 1 : ℕ) : ℝ) * (1 / (r : ℝ))) * (625 : ℝ) ^ (k - 2) * U * M w r := by ring
      _ ≤ (1875 / (r : ℝ) ^ 2) * (625 : ℝ) ^ (k - 2) * U * M w r := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinv (by positivity)) hU0) hM_nn
  have hbody :
      ∑ i ∈ Finset.Icc 2 (r - 2), (G ^ k).coeff i * G.coeff (r - i) ≤
        ((6875 + 625 * 6875) / (r : ℝ) ^ 2) * (625 : ℝ) ^ (k - 2) * U * M w r := by
    rcases eq_or_lt_of_le hr with rfl | hr4
    · have : Finset.Icc 2 (3 - 2) = ∅ := by decide
      rw [this, Finset.sum_empty]
      have hM_nn := le_of_lt (M_pos hw_pos (by omega : 1 ≤ 3))
      positivity
    · rw [sum_Icc_split _ (by omega : 1 ≤ r / 2 + 1) (by omega : 2 ≤ r / 2 + 1) (by omega : r / 2 + 1 ≤ r - 2 + 1),
        Nat.add_sub_cancel]
      have hlo :
          ∑ i ∈ Finset.Icc 2 (r / 2), (G ^ k).coeff i * G.coeff (r - i) ≤
            (6875 / (r : ℝ) ^ 2) * (625 : ℝ) ^ (k - 2) * U * M w r := by
        have h1 :
            ∑ i ∈ Finset.Icc 2 (r / 2), (G ^ k).coeff i * G.coeff (r - i) ≤
              (625 : ℝ) ^ (k - 2) * U * ∑ i ∈ Finset.Icc 2 (r / 2), B w i * M w (r - i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' := Finset.mem_Icc.mp hi
          have hg1 : (G ^ k).coeff i ≤ (625 : ℝ) ^ (k - 2) * B w i := by
            have hb := coeff_G_pow_le_B hsol hw (s := k) (r := i) (by omega) (by omega)
            have h45 : (4 / 5 : ℝ) ^ (k - 1) ≤ (625 : ℝ) ^ (k - 2) := by
              calc
                (4 / 5 : ℝ) ^ (k - 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
                _ ≤ (625 : ℝ) ^ (k - 2) := one_le_pow₀ (by norm_num)
            exact le_trans hb (mul_le_mul_of_nonneg_right h45 (le_of_lt (B_pos hw_pos (by omega))))
          have hg2 : G.coeff (r - i) ≤ U * M w (r - i) := by
            rw [hG_eq (r - i) (by omega)]
            have hd := hU (r - i) (by omega) (by omega)
            rw [dSeq, div_le_iff₀ (M_pos hw_pos (by omega))] at hd
            exact hd
          calc
            (G ^ k).coeff i * G.coeff (r - i)
                ≤ ((625 : ℝ) ^ (k - 2) * B w i) * (U * M w (r - i)) :=
              mul_le_mul hg1 hg2 (hG_nn _) (mul_nonneg (by positivity) (le_of_lt (B_pos hw_pos (by omega))))
            _ = (625 : ℝ) ^ (k - 2) * U * (B w i * M w (r - i)) := by ring
        have hbm := BM_sum_tail hw (by omega : 2 ≤ r)
        calc
          ∑ i ∈ Finset.Icc 2 (r / 2), (G ^ k).coeff i * G.coeff (r - i)
              ≤ (625 : ℝ) ^ (k - 2) * U * ((6875 / (r : ℝ) ^ 2) * M w r) :=
            le_trans h1 (mul_le_mul_of_nonneg_left hbm (by positivity))
          _ = (6875 / (r : ℝ) ^ 2) * (625 : ℝ) ^ (k - 2) * U * M w r := by ring
      have hhi :
          ∑ i ∈ Finset.Icc (r / 2 + 1) (r - 2), (G ^ k).coeff i * G.coeff (r - i) ≤
            ((625 * 6875) / (r : ℝ) ^ 2) * (625 : ℝ) ^ (k - 2) * U * M w r := by
        have h1 :
            ∑ i ∈ Finset.Icc (r / 2 + 1) (r - 2), (G ^ k).coeff i * G.coeff (r - i) ≤
              (625 : ℝ) ^ (k - 1) * U * ∑ i ∈ Finset.Icc (r / 2 + 1) (r - 2), B w (r - i) * M w (r - (r - i)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' := Finset.mem_Icc.mp hi
          have hg1 := coeff_G_pow_le_U hsol hw hU0 hU k i (by omega) (by omega) (by omega)
          have hg2 : G.coeff (r - i) ≤ B w (r - i) := by
            rw [hG_eq (r - i) (by omega)]
            exact aSeq_le_B hsol hw (r - i) (by omega)
          rw [Nat.sub_sub_self (by omega : i ≤ r)]
          calc
            (G ^ k).coeff i * G.coeff (r - i)
                ≤ ((625 : ℝ) ^ (k - 1) * U * M w i) * B w (r - i) :=
              mul_le_mul hg1 hg2 (hG_nn _)
                (mul_nonneg (mul_nonneg (by positivity) hU0) (le_of_lt (M_pos hw_pos (by omega))))
            _ = (625 : ℝ) ^ (k - 1) * U * (B w (r - i) * M w i) := by ring
        have hrefl := sum_reflect_le (fun j => B w j * M w (r - j))
          (fun j => mul_nonneg (B_nonneg hw_pos j) (M_nonneg hw_pos (r - j))) 2 r
        have hbm := BM_sum_tail hw (by omega : 2 ≤ r)
        have hpow625 : (625 : ℝ) ^ (k - 1) = 625 * (625 : ℝ) ^ (k - 2) := by
          have : k - 1 = (k - 2) + 1 := by omega
          rw [this, pow_succ']
        calc
          ∑ i ∈ Finset.Icc (r / 2 + 1) (r - 2), (G ^ k).coeff i * G.coeff (r - i)
              ≤ (625 : ℝ) ^ (k - 1) * U * ((6875 / (r : ℝ) ^ 2) * M w r) :=
            le_trans h1 (mul_le_mul_of_nonneg_left (le_trans hrefl hbm) (by positivity))
          _ = ((625 * 6875) / (r : ℝ) ^ 2) * (625 : ℝ) ^ (k - 2) * U * M w r := by
            rw [hpow625]; ring
      linarith [show ((6875 : ℝ) / (r : ℝ) ^ 2) * (625 : ℝ) ^ (k - 2) * U * M w r +
          ((625 * 6875 : ℝ) / (r : ℝ) ^ 2) * (625 : ℝ) ^ (k - 2) * U * M w r =
          ((6875 + 625 * 6875) / (r : ℝ) ^ 2) * (625 : ℝ) ^ (k - 2) * U * M w r by ring]
  have hM_nn : 0 ≤ M w r := le_of_lt (M_pos hw_pos (by omega))
  have hcoef : ((6875 + 625 * 6875 : ℝ) / (r : ℝ) ^ 2 + 1875 / (r : ℝ) ^ 2) ≤ 4400000 / (r : ℝ) ^ 2 := by
    rw [show (6875 + 625 * 6875 : ℝ) / (r : ℝ) ^ 2 + 1875 / (r : ℝ) ^ 2 =
        (6875 + 625 * 6875 + 1875 : ℝ) / (r : ℝ) ^ 2 by ring]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hcomb :
      ((6875 + 625 * 6875 : ℝ) / (r : ℝ) ^ 2) * (625 : ℝ) ^ (k - 2) * U * M w r +
        (1875 / (r : ℝ) ^ 2) * (625 : ℝ) ^ (k - 2) * U * M w r ≤
        (4400000 / (r : ℝ) ^ 2) * (625 : ℝ) ^ (k - 2) * U * M w r := by
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoef (pow_nonneg (by norm_num : (0 : ℝ) ≤ 625) (k - 2))) hU0) hM_nn
    linarith [show ((6875 + 625 * 6875 : ℝ) / (r : ℝ) ^ 2 + 1875 / (r : ℝ) ^ 2) *
        (625 : ℝ) ^ (k - 2) * U * M w r =
        ((6875 + 625 * 6875 : ℝ) / (r : ℝ) ^ 2) * (625 : ℝ) ^ (k - 2) * U * M w r +
        (1875 / (r : ℝ) ^ 2) * (625 : ℝ) ^ (k - 2) * U * M w r by ring]
  linarith

lemma coeff_G_sq_split {A B_ps : PowerSeries ℚ} (hsol : IsSol A B_ps)
    {w : ℝ} (hw : w * Real.exp w = 1) {n : ℕ} {U : ℝ} (hU0 : 0 ≤ U)
    (hU : ∀ k, 1 ≤ k → k < n → dSeq A w k ≤ U)
    {r : ℕ} (hr : 3 ≤ r) (hrn : r < n) :
    0 ≤ ((Fps A - 1) ^ 2).coeff r - 10 * aSeq A (r - 1) ∧
      ((Fps A - 1) ^ 2).coeff r - 10 * aSeq A (r - 1) ≤ (13750 / (r : ℝ) ^ 2) * U * M w r := by
  let G : PowerSeries ℝ := Fps A - 1
  change 0 ≤ (G ^ 2).coeff r - 10 * aSeq A (r - 1) ∧
    (G ^ 2).coeff r - 10 * aSeq A (r - 1) ≤ (13750 / (r : ℝ) ^ 2) * U * M w r
  have hw_pos : 0 < w := w_pos hw
  have hG0 : G.coeff 0 = 0 := by simp [G, Fps, aSeq_zero hsol]
  have hG_eq : ∀ m : ℕ, 1 ≤ m → G.coeff m = aSeq A m := by
    intro m hm
    simp [G, Fps, PowerSeries.coeff_one, show m ≠ 0 by omega]
  have hG_nn : ∀ m : ℕ, 0 ≤ G.coeff m := by
    intro m
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [hG0]
    · rw [hG_eq m (Nat.one_le_iff_ne_zero.mpr hm0)]; exact le_of_lt (aSeq_pos hsol m)
  have hsq_eq :
      (G ^ 2).coeff r - 10 * aSeq A (r - 1) =
        ∑ i ∈ Finset.Icc 2 (r - 2), aSeq A i * aSeq A (r - i) := by
    rw [sq, coeff_mul_range]
    have hsplit_end :
        ∑ i ∈ Finset.range (r + 1), G.coeff i * G.coeff (r - i) =
          ∑ i ∈ Finset.Icc 1 (r - 1), G.coeff i * G.coeff (r - i) := by
      symm
      refine Finset.sum_subset (fun i hi => by
        simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢; omega) ?_
      intro i hi hni
      simp only [Finset.mem_range, Finset.mem_Icc, not_and, not_le] at hi hni
      rcases eq_or_ne i 0 with rfl | hi0
      · rw [hG0, zero_mul]
      · have hir : r ≤ i := by omega
        rw [show r - i = 0 by omega, hG0, mul_zero]
    rw [hsplit_end, sum_Icc_split _ (by omega : 1 ≤ 2) (by omega : 1 ≤ 2) (by omega : 2 ≤ r - 1 + 1),
      show 2 - 1 = 1 by rfl, Finset.Icc_self, Finset.sum_singleton,
      show r - 1 = (r - 2) + 1 by omega, Finset.sum_Icc_succ_top (by omega : 2 ≤ r - 2 + 1),
      show r - 2 + 1 = r - 1 by omega]
    rw [show r - (r - 1) = 1 by omega, hG_eq 1 le_rfl, hG_eq (r - 1) (by omega), aSeq_one hsol]
    have hcong : ∑ i ∈ Finset.Icc 2 (r - 2), G.coeff i * G.coeff (r - i) =
        ∑ i ∈ Finset.Icc 2 (r - 2), aSeq A i * aSeq A (r - i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_Icc.mp hi
      rw [hG_eq i (by omega), hG_eq (r - i) (by omega)]
    rw [hcong]
    ring
  rw [hsq_eq]
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (aSeq_pos hsol i)) (le_of_lt (aSeq_pos hsol _)), ?_⟩
  rcases eq_or_lt_of_le hr with rfl | hr4
  · have : Finset.Icc 2 (3 - 2) = ∅ := by decide
    rw [this, Finset.sum_empty]
    have hM_nn := le_of_lt (M_pos hw_pos (by omega : 1 ≤ 3))
    positivity
  · rw [sum_Icc_split _ (by omega : 1 ≤ r / 2 + 1) (by omega : 2 ≤ r / 2 + 1) (by omega : r / 2 + 1 ≤ r - 2 + 1),
      Nat.add_sub_cancel]
    have hlo :
        ∑ i ∈ Finset.Icc 2 (r / 2), aSeq A i * aSeq A (r - i) ≤
          (6875 / (r : ℝ) ^ 2) * U * M w r := by
      have h1 :
          ∑ i ∈ Finset.Icc 2 (r / 2), aSeq A i * aSeq A (r - i) ≤
            U * ∑ i ∈ Finset.Icc 2 (r / 2), B w i * M w (r - i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' := Finset.mem_Icc.mp hi
        have ha1 := aSeq_le_B hsol hw i (by omega)
        have ha2 : aSeq A (r - i) ≤ U * M w (r - i) := by
          have hd := hU (r - i) (by omega) (by omega)
          rw [dSeq, div_le_iff₀ (M_pos hw_pos (by omega))] at hd
          exact hd
        calc
          aSeq A i * aSeq A (r - i) ≤ B w i * (U * M w (r - i)) :=
            mul_le_mul ha1 ha2 (le_of_lt (aSeq_pos hsol _)) (le_of_lt (B_pos hw_pos (by omega)))
          _ = U * (B w i * M w (r - i)) := by ring
      have hbm := BM_sum_tail hw (by omega : 2 ≤ r)
      calc
        ∑ i ∈ Finset.Icc 2 (r / 2), aSeq A i * aSeq A (r - i)
            ≤ U * ((6875 / (r : ℝ) ^ 2) * M w r) :=
          le_trans h1 (mul_le_mul_of_nonneg_left hbm hU0)
        _ = (6875 / (r : ℝ) ^ 2) * U * M w r := by ring
    have hhi :
        ∑ i ∈ Finset.Icc (r / 2 + 1) (r - 2), aSeq A i * aSeq A (r - i) ≤
          (6875 / (r : ℝ) ^ 2) * U * M w r := by
      have h1 :
          ∑ i ∈ Finset.Icc (r / 2 + 1) (r - 2), aSeq A i * aSeq A (r - i) ≤
            U * ∑ i ∈ Finset.Icc (r / 2 + 1) (r - 2), B w (r - i) * M w (r - (r - i)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' := Finset.mem_Icc.mp hi
        have ha1 : aSeq A i ≤ U * M w i := by
          have hd := hU i (by omega) (by omega)
          rw [dSeq, div_le_iff₀ (M_pos hw_pos (by omega))] at hd
          exact hd
        have ha2 := aSeq_le_B hsol hw (r - i) (by omega)
        rw [Nat.sub_sub_self (by omega : i ≤ r)]
        calc
          aSeq A i * aSeq A (r - i) ≤ (U * M w i) * B w (r - i) :=
            mul_le_mul ha1 ha2 (le_of_lt (aSeq_pos hsol _))
              (mul_nonneg hU0 (le_of_lt (M_pos hw_pos (by omega))))
          _ = U * (B w (r - i) * M w i) := by ring
      have hrefl := sum_reflect_le (fun j => B w j * M w (r - j))
        (fun j => mul_nonneg (B_nonneg hw_pos j) (M_nonneg hw_pos (r - j))) 2 r
      have hbm := BM_sum_tail hw (by omega : 2 ≤ r)
      calc
        ∑ i ∈ Finset.Icc (r / 2 + 1) (r - 2), aSeq A i * aSeq A (r - i)
            ≤ U * ((6875 / (r : ℝ) ^ 2) * M w r) :=
          le_trans h1 (mul_le_mul_of_nonneg_left (le_trans hrefl hbm) hU0)
        _ = (6875 / (r : ℝ) ^ 2) * U * M w r := by ring
    linarith [show (6875 / (r : ℝ) ^ 2) * U * M w r + (6875 / (r : ℝ) ^ 2) * U * M w r =
        (13750 / (r : ℝ) ^ 2) * U * M w r by ring]

noncomputable def pW (w : ℝ) (n j : ℕ) : ℝ :=
  (w ^ j / ((j - 1).factorial : ℝ)) * Q (alphaW w) n j

noncomputable def qW (w : ℝ) (n j : ℕ) : ℝ :=
  (5 / 4 : ℝ) * (w ^ (j + 1) / ((j - 2).factorial : ℝ)) * Q (alphaW w) n j *
    (1 / ((n : ℝ) - j)) * (1 - 1 / ((n : ℝ) - j)) ^ (alphaW w)

noncomputable def mainRec (A : PowerSeries ℚ) (w : ℝ) (n : ℕ) : ℝ :=
  (∑ j ∈ Finset.Icc 1 (n / 2), pW w n j * dSeq A w (n - j)) +
  (∑ j ∈ Finset.Icc 2 (n / 2), qW w n j * dSeq A w (n - j - 1))

noncomputable def C_rec : ℝ := 18000000 * Real.exp 600 + 87480

lemma pW_pos {w : ℝ} (hw : 0 < w) {n j : ℕ} (hjn : j < n) : 0 < pW w n j := by
  unfold pW
  exact mul_pos (div_pos (pow_pos hw j) (by positivity)) (Q_pos hjn)

lemma qW_pos {w : ℝ} (hw : 0 < w) {n j : ℕ} (hjn : j + 1 < n) : 0 < qW w n j := by
  unfold qW
  have hsub : (1 : ℝ) < (n : ℝ) - j := by
    have : (j : ℝ) + 1 < n := by exact_mod_cast hjn
    linarith
  have h1 : 0 < (1 : ℝ) / ((n : ℝ) - j) := div_pos zero_lt_one (by linarith)
  have h2 : 0 < 1 - 1 / ((n : ℝ) - j) := by
    have : 1 / ((n : ℝ) - j) < 1 := by rw [div_lt_one (by linarith)]; exact hsub
    linarith
  exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num)
    (div_pos (pow_pos hw (j + 1)) (by positivity))) (Q_pos (by omega))) h1)
    (Real.rpow_pos_of_pos h2 _)

lemma dSeq_one_gt_half {A B_ps : PowerSeries ℚ} (hsol : IsSol A B_ps)
    {w : ℝ} (hw : w * Real.exp w = 1) : 1 / 2 < dSeq A w 1 := by
  have hw1 := (w_bounds hw).1
  have hw_pos : 0 < w := w_pos hw
  simp only [dSeq, aSeq_one hsol, M, Nat.factorial_one, Nat.cast_one, Real.one_rpow,
    one_mul, pow_one]
  rw [div_div_eq_mul_div, lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
  linarith

private lemma nat_le_two_pow (j : ℕ) : (j : ℝ) ≤ (2 : ℝ) ^ j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    push_cast
    rw [pow_succ']
    linarith

private lemma sum_pow_div_factorial_le_exp {X : ℝ} (hX : 0 ≤ X) (a b : ℕ) :
    ∑ j ∈ Finset.Icc a b, X ^ j / (j.factorial : ℝ) ≤ Real.exp X := by
  calc
    ∑ j ∈ Finset.Icc a b, X ^ j / (j.factorial : ℝ)
        ≤ ∑ j ∈ Finset.range (b + 1), X ^ j / (j.factorial : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj => Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hj).2; omega))
        (fun j _ _ => by positivity)
    _ ≤ Real.exp X := Real.sum_le_exp_of_nonneg hX (b + 1)

private lemma pow_five_le_four_mul_two_pow :
    ∀ m : ℕ, 20 ≤ m → (m : ℝ) ^ 5 ≤ 4 * (2 : ℝ) ^ m := by
  intro m hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction d with
  | zero => norm_num
  | succ d ih =>
    have hstep : ((20 + (d + 1) : ℕ) : ℝ) ^ 5 ≤ 2 * ((20 + d : ℕ) : ℝ) ^ 5 := by
      have hdiff : 2 * ((20 + d : ℕ) : ℝ) ^ 5 - ((20 + (d + 1) : ℕ) : ℝ) ^ 5 =
          (d : ℝ) ^ 5 + 95 * (d : ℝ) ^ 4 + 3590 * (d : ℝ) ^ 3 +
            67390 * (d : ℝ) ^ 2 + 627595 * (d : ℝ) + 2315899 := by
        push_cast; ring
      have hnn : 0 ≤ (d : ℝ) ^ 5 + 95 * (d : ℝ) ^ 4 + 3590 * (d : ℝ) ^ 3 +
          67390 * (d : ℝ) ^ 2 + 627595 * (d : ℝ) + 2315899 := by positivity
      linarith
    calc
      ((20 + (d + 1) : ℕ) : ℝ) ^ 5 ≤ 2 * ((20 + d : ℕ) : ℝ) ^ 5 := hstep
      _ ≤ 2 * (4 * (2 : ℝ) ^ (20 + d)) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = 4 * (2 : ℝ) ^ (20 + (d + 1)) := by rw [← add_assoc, pow_succ']; ring

private lemma coeff_Fps_pow_nonneg {A B_ps : PowerSeries ℚ} (hsol : IsSol A B_ps) :
    ∀ j m : ℕ, 0 ≤ ((Fps A) ^ j).coeff m := by
  intro j
  induction j with
  | zero => intro m; simp [PowerSeries.coeff_one]; split_ifs <;> norm_num
  | succ j ih =>
    intro m
    rw [pow_succ, coeff_mul_range]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (ih i) (by
      simp only [Fps, PowerSeries.coeff_mk]
      exact le_of_lt (aSeq_pos hsol _))

private lemma high_tail_M_le {A B_ps : PowerSeries ℚ} (hsol : IsSol A B_ps)
    {w : ℝ} (hw : w * Real.exp w = 1) {n : ℕ} (hn45 : 45 ≤ n) :
    0 ≤ ∑ j ∈ Finset.Icc (n / 2 + 1) n,
        (Nat.choose (4 * n + j) j : ℝ) * ((Fps A) ^ j).coeff (n - j) / M w n ∧
      ∑ j ∈ Finset.Icc (n / 2 + 1) n,
        (Nat.choose (4 * n + j) j : ℝ) * ((Fps A) ^ j).coeff (n - j) / M w n ≤
        43740 / (n : ℝ) ^ 2 := by
  have hw_pos : 0 < w := w_pos hw
  have hw_bounds := w_bounds hw
  have hn1 : 1 ≤ n := by omega
  have hn10 : 10 ≤ n := by omega
  have hMn_pos : 0 < M w n := M_pos hw_pos hn1
  have hBn_pos : 0 < B w n := B_pos hw_pos hn1
  refine ⟨Finset.sum_nonneg fun j _ => div_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (coeff_Fps_pow_nonneg hsol j (n - j)))
    (le_of_lt hMn_pos), ?_⟩
  have hF0 : ((Fps A) ^ n).coeff 0 = 1 := by
    have h0 : (Fps A).coeff 0 = 1 := by simp [Fps, aSeq_zero hsol]
    clear hn45 hn10 hn1 hMn_pos hBn_pos
    induction n with
    | zero => simp
    | succ k ihk =>
      rw [pow_succ, coeff_mul_range, Finset.sum_range_one]
      simp [ihk, h0]
  have hterm_B : ∀ j ∈ Finset.Icc (n / 2 + 1) n,
      (Nat.choose (4 * n + j) j : ℝ) * ((Fps A) ^ j).coeff (n - j) / B w n ≤
        (45 / 16 : ℝ) * (1 / 2 : ℝ) ^ (n / 2 - 4) := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    have hc_le : (9 / 5 : ℝ) * w / 4 ≤ 3 / 10 := by linarith [hw_bounds.2]
    have hpow_le :
        (Nat.choose (4 * n + j) j : ℝ) * ((Fps A) ^ j).coeff (n - j) / B w n ≤
          (5 / 4 : ℝ) *
            ((Nat.choose (4 * n + j) j : ℝ) * ((n - j).factorial : ℝ) / (n.factorial : ℝ) *
              ((9 / 5 : ℝ) * w / 4) ^ j) := by
      rcases eq_or_lt_of_le hj'.2 with hjn_eq | hjn
      · rw [hjn_eq, Nat.sub_self, hF0, mul_one, Nat.factorial_zero, Nat.cast_one, mul_one]
        simp only [B]
        have h4w_eq : ((4 / w : ℝ) ^ n)⁻¹ = (w / 4) ^ n := by rw [← inv_pow, inv_div]
        have hdiv : (Nat.choose (4 * n + n) n : ℝ) / ((n.factorial : ℝ) * (n : ℝ) ^ 3 * (4 / w) ^ n) =
            ((Nat.choose (4 * n + n) n : ℝ) / (n.factorial : ℝ) * (w / 4) ^ n) / (n : ℝ) ^ 3 := by
          rw [div_eq_mul_inv, mul_inv, mul_inv, h4w_eq]; ring
        rw [hdiv]
        have hn3_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hn1 : (1 : ℝ) ≤ n)
        have hle1 : ((Nat.choose (4 * n + n) n : ℝ) / (n.factorial : ℝ) * (w / 4) ^ n) / (n : ℝ) ^ 3 ≤
            (Nat.choose (4 * n + n) n : ℝ) / (n.factorial : ℝ) * (w / 4) ^ n :=
          div_le_self (by positivity) hn3_ge1
        have h95 : (1 : ℝ) ≤ (5 / 4 : ℝ) * (9 / 5 : ℝ) ^ n := by
          have : (1 : ℝ) ≤ (9 / 5 : ℝ) ^ n := one_le_pow₀ (by norm_num)
          linarith
        have hmul_eq : (5 / 4 : ℝ) * ((Nat.choose (4 * n + n) n : ℝ) / (n.factorial : ℝ) *
              ((9 / 5 : ℝ) * w / 4) ^ n) =
            ((5 / 4 : ℝ) * (9 / 5 : ℝ) ^ n) *
              ((Nat.choose (4 * n + n) n : ℝ) / (n.factorial : ℝ) * (w / 4) ^ n) := by
          rw [show (9 / 5 : ℝ) * w / 4 = (9 / 5) * (w / 4) by ring, mul_pow]; ring
        rw [hmul_eq]
        exact le_trans hle1 (le_mul_of_one_le_left (by positivity) h95)
      · have hFc := coeff_Fps_pow_coarse hsol hw_pos
          (fun k hk _ => aSeq_le_B hsol hw k hk) (by omega) hjn
        have hr_le : ((n - j : ℕ) : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := by
          have : ((n - j : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : n - j ≤ n)
          exact pow_le_pow_left₀ (by positivity) this 3
        have hB_le : B w (n - j) / B w n ≤
            ((n - j).factorial : ℝ) / (n.factorial : ℝ) * (w / 4) ^ j := by
          simp only [B]
          have hpow_div : (4 / w) ^ (n - j) / (4 / w) ^ n = (w / 4) ^ j := by
            have h4w : (4 / w : ℝ) ≠ 0 := by positivity
            have hn_eq : n = (n - j) + j := (Nat.sub_add_cancel (le_of_lt hjn)).symm
            conv_lhs => rhs; rw [hn_eq, pow_add]
            rw [div_mul_eq_div_div, div_self (pow_ne_zero _ h4w), one_div, ← inv_pow, inv_div]
          have hdiv_r : ((n - j : ℕ) : ℝ) ^ 3 / (n : ℝ) ^ 3 ≤ 1 := by
            rw [div_le_one (by positivity)]; exact hr_le
          calc
            ((n - j).factorial : ℝ) * ((n - j : ℕ) : ℝ) ^ 3 * (4 / w) ^ (n - j) /
                ((n.factorial : ℝ) * (n : ℝ) ^ 3 * (4 / w) ^ n)
                = (((n - j).factorial : ℝ) / (n.factorial : ℝ) * ((4 / w) ^ (n - j) / (4 / w) ^ n)) *
                    (((n - j : ℕ) : ℝ) ^ 3 / (n : ℝ) ^ 3) := by ring
            _ ≤ (((n - j).factorial : ℝ) / (n.factorial : ℝ) * (w / 4) ^ j) * 1 := by
              rw [hpow_div]; exact mul_le_mul_of_nonneg_left hdiv_r (by positivity)
            _ = ((n - j).factorial : ℝ) / (n.factorial : ℝ) * (w / 4) ^ j := by ring
        calc
          (Nat.choose (4 * n + j) j : ℝ) * ((Fps A) ^ j).coeff (n - j) / B w n
              ≤ (Nat.choose (4 * n + j) j : ℝ) * ((5 / 4 : ℝ) * (9 / 5 : ℝ) ^ j * B w (n - j)) /
                  B w n :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hFc (Nat.cast_nonneg _)) (le_of_lt hBn_pos)
          _ = (5 / 4 : ℝ) * ((Nat.choose (4 * n + j) j : ℝ) * (9 / 5 : ℝ) ^ j * (B w (n - j) / B w n)) := by
            ring
          _ ≤ (5 / 4 : ℝ) * ((Nat.choose (4 * n + j) j : ℝ) * (9 / 5 : ℝ) ^ j *
                (((n - j).factorial : ℝ) / (n.factorial : ℝ) * (w / 4) ^ j)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact mul_le_mul_of_nonneg_left hB_le (by positivity)
          _ = (5 / 4 : ℝ) * ((Nat.choose (4 * n + j) j : ℝ) * ((n - j).factorial : ℝ) /
                (n.factorial : ℝ) * ((9 / 5 : ℝ) * w / 4) ^ j) := by
            rw [show (9 / 5 : ℝ) * w / 4 = (9 / 5) * (w / 4) by ring, mul_pow]; ring
    have htel := choose_factorial_telescoping ((9 / 5 : ℝ) * w / 4) (by positivity) hc_le
      hn10 (by omega) hj'.2
    have hexp_le : (1 / 2 : ℝ) ^ (min j (n - 5) - 5) ≤ (1 / 2 : ℝ) ^ (n / 2 - 4) := by
      apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
      omega
    calc
      (Nat.choose (4 * n + j) j : ℝ) * ((Fps A) ^ j).coeff (n - j) / B w n
          ≤ (5 / 4 : ℝ) * ((9 / 4 : ℝ) * (1 / 2 : ℝ) ^ (min j (n - 5) - 5)) :=
        le_trans hpow_le (mul_le_mul_of_nonneg_left htel (by norm_num))
      _ ≤ (5 / 4 : ℝ) * ((9 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n / 2 - 4)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le (by norm_num)) (by norm_num)
      _ = (45 / 16 : ℝ) * (1 / 2 : ℝ) ^ (n / 2 - 4) := by ring
  have hsum_B :
      ∑ j ∈ Finset.Icc (n / 2 + 1) n,
          (Nat.choose (4 * n + j) j : ℝ) * ((Fps A) ^ j).coeff (n - j) / B w n ≤
        (n : ℝ) * ((45 / 16 : ℝ) * (1 / 2 : ℝ) ^ (n / 2 - 4)) := by
    have hcard : ((Finset.Icc (n / 2 + 1) n).card : ℝ) ≤ n := by
      simp only [Nat.card_Icc]
      exact_mod_cast (by omega : n + 1 - (n / 2 + 1) ≤ n)
    calc
      ∑ j ∈ Finset.Icc (n / 2 + 1) n,
          (Nat.choose (4 * n + j) j : ℝ) * ((Fps A) ^ j).coeff (n - j) / B w n
          ≤ ∑ _j ∈ Finset.Icc (n / 2 + 1) n, ((45 / 16 : ℝ) * (1 / 2 : ℝ) ^ (n / 2 - 4)) :=
        Finset.sum_le_sum hterm_B
      _ = ((Finset.Icc (n / 2 + 1) n).card : ℝ) * ((45 / 16 : ℝ) * (1 / 2 : ℝ) ^ (n / 2 - 4)) := by simp
      _ ≤ (n : ℝ) * ((45 / 16 : ℝ) * (1 / 2 : ℝ) ^ (n / 2 - 4)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
  have hsum_eq :
      ∑ j ∈ Finset.Icc (n / 2 + 1) n,
          (Nat.choose (4 * n + j) j : ℝ) * ((Fps A) ^ j).coeff (n - j) / M w n =
        (∑ j ∈ Finset.Icc (n / 2 + 1) n,
          (Nat.choose (4 * n + j) j : ℝ) * ((Fps A) ^ j).coeff (n - j) / B w n) *
          (B w n / M w n) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hBn0 : B w n ≠ 0 := ne_of_gt hBn_pos
    have hMn0 : M w n ≠ 0 := ne_of_gt hMn_pos
    field_simp
  have hBM := B_div_M_le hw hn1
  have hpow5 := pow_five_le_four_mul_two_pow (n / 2) (by omega)
  have hn_le : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n ≤ 3 * (n / 2))
  have hn5_le : (n : ℝ) ^ 5 ≤ 243 * ((n / 2 : ℕ) : ℝ) ^ 5 := by
    have h1 := pow_le_pow_left₀ (by positivity) hn_le 5
    linarith [show (3 * ((n / 2 : ℕ) : ℝ)) ^ 5 = 243 * ((n / 2 : ℕ) : ℝ) ^ 5 by ring]
  have h2_eq : (2 : ℝ) ^ (n / 2) = 16 * (2 : ℝ) ^ (n / 2 - 4) := by
    have : n / 2 = (n / 2 - 4) + 4 := by omega
    conv_lhs => rw [this, pow_add]
    ring
  have hn5_bnd : (45 / 16 : ℝ) * (n : ℝ) ^ 5 ≤ 43740 * (2 : ℝ) ^ (n / 2 - 4) := by
    linarith
  have hfinal_bnd : (n : ℝ) * ((45 / 16 : ℝ) * (1 / 2 : ℝ) ^ (n / 2 - 4)) * (n : ℝ) ^ 2 ≤
      43740 / (n : ℝ) ^ 2 := by
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (n / 2 - 4) := by positivity
    rw [le_div_iff₀ (by positivity)]
    have hinv : (1 / 2 : ℝ) ^ (n / 2 - 4) = ((2 : ℝ) ^ (n / 2 - 4))⁻¹ := by rw [one_div, inv_pow]
    rw [hinv, show (n : ℝ) * ((45 / 16 : ℝ) * ((2 : ℝ) ^ (n / 2 - 4))⁻¹) * (n : ℝ) ^ 2 * (n : ℝ) ^ 2 =
        ((45 / 16 : ℝ) * (n : ℝ) ^ 5) * ((2 : ℝ) ^ (n / 2 - 4))⁻¹ by ring,
      mul_inv_le_iff₀ h2_pos]
    exact hn5_bnd
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc (n / 2 + 1) n,
      (Nat.choose (4 * n + j) j : ℝ) * ((Fps A) ^ j).coeff (n - j) / B w n :=
    Finset.sum_nonneg fun j _ => div_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (coeff_Fps_pow_nonneg hsol j (n - j)))
      (le_of_lt hBn_pos)
  rw [hsum_eq]
  exact le_trans (mul_le_mul hsum_B hBM (div_nonneg (le_of_lt hBn_pos) (le_of_lt hMn_pos))
    (mul_nonneg (by positivity) (by positivity))) hfinal_bnd

private lemma factorial_sub_two {j : ℕ} (hj2 : 2 ≤ j) :
    j.factorial = j * (j - 1) * (j - 2).factorial := by
  have h1 : j = (j - 1) + 1 := by omega
  have h2 : j - 1 = (j - 2) + 1 := by omega
  conv_lhs => rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ]
  rw [← h2, ← h1]
  ring

private lemma qW_term_eq {A B_ps : PowerSeries ℚ} (_hsol : IsSol A B_ps)
    {w : ℝ} (hw : w * Real.exp w = 1) {n j : ℕ} (hj2 : 2 ≤ j) (hjn : j + 1 < n) :
    (Nat.choose (4 * n + j) j : ℝ) * (Nat.choose j 2 : ℝ) * (10 * aSeq A (n - j - 1)) / M w n =
      qW w n j * dSeq A w (n - j - 1) := by
  have hw_pos : 0 < w := w_pos hw
  have hq := choose_ratio_eq_Q w (alphaW w) hw_pos (by omega : 1 ≤ j) (by omega : j < n)
  have hM_r_pos : 0 < M w (n - j) := M_pos hw_pos (by omega)
  have hM_rm1_pos : 0 < M w (n - j - 1) := M_pos hw_pos (by omega)
  have hM_n_pos : 0 < M w n := M_pos hw_pos (by omega)
  have ha_eq : aSeq A (n - j - 1) = dSeq A w (n - j - 1) * M w (n - j - 1) := by
    rw [dSeq, div_mul_cancel₀ _ (ne_of_gt hM_rm1_pos)]
  have hM_ratio : M w (n - j - 1) / M w (n - j) =
      (w / 4) * (1 / ((n : ℝ) - j)) * (1 - 1 / ((n : ℝ) - j)) ^ (alphaW w) := by
    simp only [M]
    have hr_eq : n - j = (n - j - 1) + 1 := by omega
    have hfac_r : ((n - j).factorial : ℝ) = ((n - j : ℕ) : ℝ) * ((n - j - 1).factorial : ℝ) := by
      conv_lhs => rw [hr_eq, Nat.factorial_succ]
      push_cast
      rw [show ((n - j - 1 : ℕ) : ℝ) + 1 = ((n - j : ℕ) : ℝ) by exact_mod_cast hr_eq.symm]
    have hr_cast : ((n - j : ℕ) : ℝ) = (n : ℝ) - j := by
      rw [Nat.cast_sub (by omega)]
    have hrm1_cast : ((n - j - 1 : ℕ) : ℝ) = ((n - j : ℕ) : ℝ) * (1 - 1 / ((n : ℝ) - j)) := by
      have hne : (n : ℝ) - j ≠ 0 := by
        have : (j : ℝ) + 1 < n := by exact_mod_cast hjn
        linarith
      rw [Nat.cast_sub (by omega : 1 ≤ n - j), hr_cast]
      push_cast
      field_simp
    have h1r_nn : 0 ≤ 1 - 1 / ((n : ℝ) - j) := by
      have : (1 : ℝ) < (n : ℝ) - j := by
        have : (j : ℝ) + 1 < n := by exact_mod_cast hjn
        linarith
      have : 1 / ((n : ℝ) - j) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    have hrpow : ((n - j - 1 : ℕ) : ℝ) ^ (alphaW w) / ((n - j : ℕ) : ℝ) ^ (alphaW w) =
        (1 - 1 / ((n : ℝ) - j)) ^ (alphaW w) := by
      rw [hrm1_cast, Real.mul_rpow (by positivity) h1r_nn]
      have hne : ((n - j : ℕ) : ℝ) ^ (alphaW w) ≠ 0 :=
        ne_of_gt (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n - j)) _)
      field_simp
    have hpow4w : (4 / w : ℝ) ^ (n - j - 1) / (4 / w : ℝ) ^ (n - j) = w / 4 := by
      have h4w : (4 / w : ℝ) ≠ 0 := by positivity
      conv_lhs => rhs; rw [hr_eq, pow_succ]
      rw [div_mul_eq_div_div, div_self (pow_ne_zero _ h4w), one_div, inv_div]
    calc
      ((n - j - 1).factorial : ℝ) * ((n - j - 1 : ℕ) : ℝ) ^ (alphaW w) * (4 / w) ^ (n - j - 1) /
          (((n - j).factorial : ℝ) * ((n - j : ℕ) : ℝ) ^ (alphaW w) * (4 / w) ^ (n - j))
          = (((n - j - 1).factorial : ℝ) / ((n - j).factorial : ℝ)) *
              (((n - j - 1 : ℕ) : ℝ) ^ (alphaW w) / ((n - j : ℕ) : ℝ) ^ (alphaW w)) *
              ((4 / w) ^ (n - j - 1) / (4 / w) ^ (n - j)) := by ring
      _ = (1 / ((n : ℝ) - j)) * (1 - 1 / ((n : ℝ) - j)) ^ (alphaW w) * (w / 4) := by
          rw [hrpow, hpow4w, hfac_r, hr_cast]
          have hne1 : (n : ℝ) - j ≠ 0 := by
            have : (j : ℝ) + 1 < n := by exact_mod_cast hjn
            linarith
          have hne2 : ((n - j - 1).factorial : ℝ) ≠ 0 := by positivity
          field_simp
      _ = (w / 4) * (1 / ((n : ℝ) - j)) * (1 - 1 / ((n : ℝ) - j)) ^ (alphaW w) := by ring
  have hch2 : (Nat.choose j 2 : ℝ) = (j : ℝ) * ((j : ℝ) - 1) / 2 := by
    have h1 : Nat.choose j 2 * 2 * (j - 2).factorial = j.factorial := by
      simpa [show Nat.factorial 2 = 2 by decide] using Nat.choose_mul_factorial_mul_factorial hj2
    have h3 : Nat.choose j 2 * 2 = j * (j - 1) := by
      rw [factorial_sub_two hj2] at h1
      exact Nat.mul_right_cancel (Nat.factorial_pos _) h1
    have h4 : (Nat.choose j 2 : ℝ) * 2 = (j : ℝ) * ((j : ℝ) - 1) := by
      have := congrArg (Nat.cast (R := ℝ)) h3
      push_cast at this
      rw [Nat.cast_sub (by omega : 1 ≤ j)] at this
      exact_mod_cast this
    linarith
  have hfac_j : (j.factorial : ℝ) = (j : ℝ) * ((j : ℝ) - 1) * ((j - 2).factorial : ℝ) := by
    have := congrArg (Nat.cast (R := ℝ)) (factorial_sub_two hj2)
    push_cast at this
    rw [Nat.cast_sub (by omega : 1 ≤ j)] at this
    exact_mod_cast this
  have hch_M : (Nat.choose (4 * n + j) j : ℝ) * M w (n - j) / M w n =
      (w ^ j / (j.factorial : ℝ)) * Q (alphaW w) n j := by
    simpa [M, Real.rpow_natCast] using hq
  have hj0 : (j : ℝ) ≠ 0 := by positivity
  have hj1_ne : (j : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ j := by exact_mod_cast hj2
    linarith
  have hjm2_ne : ((j - 2).factorial : ℝ) ≠ 0 := by positivity
  have hMn_ne : M w n ≠ 0 := ne_of_gt hM_n_pos
  have hMr_ne : M w (n - j) ≠ 0 := ne_of_gt hM_r_pos
  calc
    (Nat.choose (4 * n + j) j : ℝ) * (Nat.choose j 2 : ℝ) * (10 * aSeq A (n - j - 1)) / M w n
        = ((Nat.choose (4 * n + j) j : ℝ) * M w (n - j) / M w n) * (Nat.choose j 2 : ℝ) *
            10 * (M w (n - j - 1) / M w (n - j)) * dSeq A w (n - j - 1) := by
          rw [ha_eq]; field_simp
    _ = ((w ^ j / (j.factorial : ℝ)) * Q (alphaW w) n j) * ((j : ℝ) * ((j : ℝ) - 1) / 2) *
          10 * ((w / 4) * (1 / ((n : ℝ) - j)) * (1 - 1 / ((n : ℝ) - j)) ^ (alphaW w)) *
          dSeq A w (n - j - 1) := by
          rw [hch_M, hch2, hM_ratio]
    _ = qW w n j * dSeq A w (n - j - 1) := by
          simp only [qW]
          rw [hfac_j, pow_succ' w j]
          field_simp
          ring

lemma dSeq_rec_decomp {A B_ps : PowerSeries ℚ} (hsol : IsSol A B_ps)
    {w : ℝ} (hw : w * Real.exp w = 1) {n : ℕ} (hn45 : 45 ≤ n)
    {U : ℝ} (hU : ∀ k, 1 ≤ k → k < n → dSeq A w k ≤ U) :
    0 ≤ dSeq A w n - mainRec A w n ∧
      dSeq A w n - mainRec A w n ≤ C_rec * U / (n : ℝ) ^ 2 := by
  have hw_pos : 0 < w := w_pos hw
  have hw_lt : w < 568 / 1000 := (w_bounds hw).2
  have hα0 : 0 ≤ alphaW w := by linarith [(alphaW_bounds hw).1]
  have hU_gt : 1 / 2 < U := lt_of_lt_of_le (dSeq_one_gt_half hsol hw) (hU 1 le_rfl (by omega))
  have hU0 : 0 ≤ U := by linarith
  have h1_le_2U : 1 ≤ 2 * U := by linarith
  have hMn_pos : 0 < M w n := M_pos hw_pos (by omega)
  have hrec : dSeq A w n =
      (∑ j ∈ Finset.Icc 1 (n / 2),
        (Nat.choose (4 * n + j) j : ℝ) * ((Fps A) ^ j).coeff (n - j) / M w n) +
      ∑ j ∈ Finset.Icc (n / 2 + 1) n,
        (Nat.choose (4 * n + j) j : ℝ) * ((Fps A) ^ j).coeff (n - j) / M w n := by
    rw [dSeq, aSeq_rec hsol (by omega : 1 ≤ n), Finset.sum_div,
      sum_Icc_split _ (by omega : 1 ≤ n / 2 + 1) (by omega : 1 ≤ n / 2 + 1) (by omega : n / 2 + 1 ≤ n + 1),
      Nat.add_sub_cancel]
  let rem : ℕ → ℝ := fun j =>
    if hj1 : j = 1 then 0
    else
      let r := n - j
      (Nat.choose (4 * n + j) j : ℝ) *
        ((Nat.choose j 2 : ℝ) * (((Fps A - 1) ^ 2).coeff r - 10 * aSeq A (r - 1)) +
          ∑ s ∈ Finset.Icc 3 j, (Nat.choose j s : ℝ) * ((Fps A - 1) ^ s).coeff r) / M w n
  have hterm_eq : ∀ j ∈ Finset.Icc 1 (n / 2),
      (Nat.choose (4 * n + j) j : ℝ) * ((Fps A) ^ j).coeff (n - j) / M w n =
        pW w n j * dSeq A w (n - j) +
        (if 2 ≤ j then qW w n j * dSeq A w (n - j - 1) else 0) + rem j := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    have hr1 : 1 ≤ n - j := by omega
    have hMr_pos : 0 < M w (n - j) := M_pos hw_pos hr1
    have hch1 : (Nat.choose (4 * n + j) j : ℝ) * ((j : ℝ) * aSeq A (n - j)) / M w n =
        pW w n j * dSeq A w (n - j) := by
      have hq := choose_mul_ratio_eq_Q w (alphaW w) hw_pos hj'.1 (by omega : j < n)
      have ha_eq : aSeq A (n - j) = dSeq A w (n - j) * M w (n - j) := by
        rw [dSeq, div_mul_cancel₀ _ (ne_of_gt hMr_pos)]
      have hq' : (Nat.choose (4 * n + j) j : ℝ) * (j : ℝ) * M w (n - j) / M w n = pW w n j := by
        simpa [M, pW, Real.rpow_natCast] using hq
      calc
        (Nat.choose (4 * n + j) j : ℝ) * ((j : ℝ) * aSeq A (n - j)) / M w n
            = ((Nat.choose (4 * n + j) j : ℝ) * (j : ℝ) * M w (n - j) / M w n) * dSeq A w (n - j) := by
              rw [ha_eq]; ring
        _ = pW w n j * dSeq A w (n - j) := by rw [hq']
    rcases eq_or_lt_of_le hj'.1 with rfl | hj2
    · simp only [rem, ↓reduceDIte, pow_one, add_zero, show ¬(2 ≤ 1) by omega, ↓reduceIte]
      simpa [Fps, PowerSeries.coeff_mk] using hch1
    · have hj2' : 2 ≤ j := hj2
      simp only [rem, dif_neg (by omega : j ≠ 1), if_pos hj2']
      let G : PowerSeries ℝ := Fps A - 1
      have hF_eq : Fps A = G + 1 := by simp [G]
      have hG_eq : G.coeff (n - j) = aSeq A (n - j) := by
        simp [G, Fps, PowerSeries.coeff_one, show n - j ≠ 0 by omega]
      have hpow_exp :
          ((Fps A) ^ j).coeff (n - j) =
            (j : ℝ) * aSeq A (n - j) +
            (Nat.choose j 2 : ℝ) * (10 * aSeq A (n - j - 1)) +
            ((Nat.choose j 2 : ℝ) * ((G ^ 2).coeff (n - j) - 10 * aSeq A (n - j - 1)) +
              ∑ s ∈ Finset.Icc 3 j, (Nat.choose j s : ℝ) * (G ^ s).coeff (n - j)) := by
        rw [hF_eq, add_pow]
        simp only [one_pow, mul_one, map_sum, coeff_mul_natCast]
        rw [Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, PowerSeries.coeff_one,
          show n - j ≠ 0 by omega, ↓reduceIte, zero_mul, add_zero]
        rw [show j = (j - 1) + 1 by omega, Finset.sum_range_succ', show j - 1 + 1 = j by omega]
        simp only [zero_add, Nat.choose_one_right, pow_one, hG_eq]
        rw [show j - 1 = (j - 2) + 1 by omega, Finset.sum_range_succ']
        simp only [zero_add, show (2 : ℕ) = 1 + 1 by rfl]
        have htail :
            ∑ x ∈ Finset.range (j - 2),
                (G ^ (x + 1 + 1 + 1)).coeff (n - j) * (Nat.choose j (x + 1 + 1 + 1) : ℝ) =
              ∑ s ∈ Finset.Icc 3 j, (Nat.choose j s : ℝ) * (G ^ s).coeff (n - j) := by
          rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
            show Order.succ j - 3 = j - 2 by rw [Order.succ_eq_add_one]; omega]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [show 3 + x = x + 1 + 1 + 1 by omega, mul_comm]
        rw [htail]
        ring
      have hq_eq := qW_term_eq hsol hw hj2' (by omega : j + 1 < n)
      rw [hpow_exp]
      simp only [mul_add, add_div]
      rw [hch1, ← mul_assoc _ (Nat.choose j 2 : ℝ) _, hq_eq]
  have hlo_sum :
      ∑ j ∈ Finset.Icc 1 (n / 2),
          (Nat.choose (4 * n + j) j : ℝ) * ((Fps A) ^ j).coeff (n - j) / M w n =
        mainRec A w n + ∑ j ∈ Finset.Icc 2 (n / 2), rem j := by
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hif :
        ∑ j ∈ Finset.Icc 1 (n / 2), (if 2 ≤ j then qW w n j * dSeq A w (n - j - 1) else 0) =
          ∑ j ∈ Finset.Icc 2 (n / 2), qW w n j * dSeq A w (n - j - 1) := by
      rw [sum_Icc_split _ (by omega : 1 ≤ 2) (by omega : 1 ≤ 2) (by omega : 2 ≤ n / 2 + 1),
        show 2 - 1 = 1 by rfl, Finset.Icc_self, Finset.sum_singleton, if_neg (by omega), zero_add]
      exact Finset.sum_congr rfl fun j hj => if_pos (Finset.mem_Icc.mp hj).1
    have hrem1 :
        ∑ j ∈ Finset.Icc 1 (n / 2), rem j = ∑ j ∈ Finset.Icc 2 (n / 2), rem j := by
      rw [sum_Icc_split _ (by omega : 1 ≤ 2) (by omega : 1 ≤ 2) (by omega : 2 ≤ n / 2 + 1),
        show 2 - 1 = 1 by rfl, Finset.Icc_self, Finset.sum_singleton]
      have : rem 1 = 0 := by simp [rem]
      rw [this, zero_add]
    rw [hif, hrem1, mainRec]
  have hrem_bnd : ∀ j ∈ Finset.Icc 2 (n / 2),
      0 ≤ rem j ∧ rem j ≤ (18000000 * U / (n : ℝ) ^ 2) * ((600 : ℝ) ^ j / (j.factorial : ℝ)) := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    have hj2 : 2 ≤ j := hj'.1
    have hr3 : 3 ≤ n - j := by omega
    have hrn : n - j < n := by omega
    simp only [rem, dif_neg (by omega : j ≠ 1)]
    have hsq := coeff_G_sq_split hsol hw hU0 hU hr3 hrn
    have hsum3_nn : 0 ≤ ∑ s ∈ Finset.Icc 3 j,
        (Nat.choose j s : ℝ) * ((Fps A - 1) ^ s).coeff (n - j) :=
      Finset.sum_nonneg fun s _ => mul_nonneg (Nat.cast_nonneg _) (coeff_G_pow_nonneg hsol s (n - j))
    refine ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hsq.1) hsum3_nn)) (le_of_lt hMn_pos), ?_⟩
    have hsum3_le :
        ∑ s ∈ Finset.Icc 3 j, (Nat.choose j s : ℝ) * ((Fps A - 1) ^ s).coeff (n - j) ≤
          (4400000 / ((n - j : ℕ) : ℝ) ^ 2) * (626 : ℝ) ^ j * U * M w (n - j) := by
      have hterm3 :
          ∑ s ∈ Finset.Icc 3 j, (Nat.choose j s : ℝ) * ((Fps A - 1) ^ s).coeff (n - j) ≤
            ((4400000 / ((n - j : ℕ) : ℝ) ^ 2) * U * M w (n - j)) *
              ∑ s ∈ Finset.Icc 3 j, (Nat.choose j s : ℝ) * (625 : ℝ) ^ (s - 3) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun s hs => ?_
        have hs3 := (Finset.mem_Icc.mp hs).1
        have hs_bd := coeff_G_pow_le_U_div_sq hsol hw hU0 hU hs3 hr3 hrn
        calc
          (Nat.choose j s : ℝ) * ((Fps A - 1) ^ s).coeff (n - j)
              ≤ (Nat.choose j s : ℝ) * ((4400000 / ((n - j : ℕ) : ℝ) ^ 2) * (625 : ℝ) ^ (s - 3) * U * M w (n - j)) :=
            mul_le_mul_of_nonneg_left hs_bd (Nat.cast_nonneg _)
          _ = (4400000 / ((n - j : ℕ) : ℝ) ^ 2 * U * M w (n - j)) *
                ((Nat.choose j s : ℝ) * (625 : ℝ) ^ (s - 3)) := by ring
      have hbin626 :
          ∑ s ∈ Finset.Icc 3 j, (Nat.choose j s : ℝ) * (625 : ℝ) ^ (s - 3) ≤ (626 : ℝ) ^ j := by
        calc
          ∑ s ∈ Finset.Icc 3 j, (Nat.choose j s : ℝ) * (625 : ℝ) ^ (s - 3)
              ≤ ∑ s ∈ Finset.Icc 3 j, (Nat.choose j s : ℝ) * (625 : ℝ) ^ s := by
            refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ (by norm_num) (Nat.sub_le s 3)) (Nat.cast_nonneg _)
          _ ≤ ∑ s ∈ Finset.range (j + 1), (Nat.choose j s : ℝ) * (625 : ℝ) ^ s :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun s hs => Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hs).2; omega))
              (fun s _ _ => by positivity)
          _ = ∑ s ∈ Finset.range (j + 1), (625 : ℝ) ^ s * (1 : ℝ) ^ (j - s) * (Nat.choose j s : ℝ) :=
            Finset.sum_congr rfl fun s _ => by simp [mul_comm]
          _ = (625 + 1 : ℝ) ^ j := (add_pow 625 1 j).symm
          _ = (626 : ℝ) ^ j := by norm_num
      have hM_nn := le_of_lt (M_pos hw_pos (by omega : 1 ≤ n - j))
      calc
        ∑ s ∈ Finset.Icc 3 j, (Nat.choose j s : ℝ) * ((Fps A - 1) ^ s).coeff (n - j)
            ≤ ((4400000 / ((n - j : ℕ) : ℝ) ^ 2) * U * M w (n - j)) * (626 : ℝ) ^ j :=
          le_trans hterm3 (mul_le_mul_of_nonneg_left hbin626 (by positivity))
        _ = (4400000 / ((n - j : ℕ) : ℝ) ^ 2) * (626 : ℝ) ^ j * U * M w (n - j) := by ring
    have hch2_le : (Nat.choose j 2 : ℝ) ≤ (626 : ℝ) ^ j := by
      have h1 : Nat.choose j 2 ≤ j * j := by
        have h2 : Nat.choose j 2 * 2 ≤ j * j := by
          have := Nat.choose_mul_factorial_mul_factorial hj2
          have hfac_pos : 0 < (j - 2).factorial := Nat.factorial_pos _
          rw [factorial_sub_two hj2, show Nat.factorial 2 = 2 by decide] at this
          have h3 : Nat.choose j 2 * 2 = j * (j - 1) :=
            Nat.mul_right_cancel hfac_pos (by linarith)
          nlinarith [Nat.sub_le j 1]
        omega
      have h2 : (Nat.choose j 2 : ℝ) ≤ (j : ℝ) ^ 2 := by
        have := Nat.cast_le (α := ℝ).mpr h1
        push_cast at this
        linarith [show (j : ℝ) * (j : ℝ) = (j : ℝ) ^ 2 by ring]
      have h3 : (j : ℝ) ^ 2 ≤ (4 : ℝ) ^ j := by
        have hj2p := nat_le_two_pow j
        calc
          (j : ℝ) ^ 2 ≤ ((2 : ℝ) ^ j) ^ 2 := pow_le_pow_left₀ (by positivity) hj2p 2
          _ = (4 : ℝ) ^ j := by rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num
      exact le_trans h2 (le_trans h3 (pow_le_pow_left₀ (by norm_num) (by norm_num) j))
    have hM_nn := le_of_lt (M_pos hw_pos (by omega : 1 ≤ n - j))
    have hr_ge_half : (n : ℝ) ≤ 2 * ((n - j : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n ≤ 2 * (n - j))
    have hr_sq_inv : 1 / ((n - j : ℕ) : ℝ) ^ 2 ≤ 4 / (n : ℝ) ^ 2 := by
      have hsq : (n : ℝ) ^ 2 ≤ 4 * ((n - j : ℕ) : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hr_ge_half 2
        linarith [show (2 * ((n - j : ℕ) : ℝ)) ^ 2 = 4 * ((n - j : ℕ) : ℝ) ^ 2 by ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hinner_le :
        (Nat.choose j 2 : ℝ) * (((Fps A - 1) ^ 2).coeff (n - j) - 10 * aSeq A (n - j - 1)) +
            ∑ s ∈ Finset.Icc 3 j, (Nat.choose j s : ℝ) * ((Fps A - 1) ^ s).coeff (n - j) ≤
          (18000000 / (n : ℝ) ^ 2) * (626 : ℝ) ^ j * U * M w (n - j) := by
      have hterm2_le :
          (Nat.choose j 2 : ℝ) * (((Fps A - 1) ^ 2).coeff (n - j) - 10 * aSeq A (n - j - 1)) ≤
            (13750 / ((n - j : ℕ) : ℝ) ^ 2) * (626 : ℝ) ^ j * U * M w (n - j) := by
        calc
          (Nat.choose j 2 : ℝ) * (((Fps A - 1) ^ 2).coeff (n - j) - 10 * aSeq A (n - j - 1))
              ≤ (626 : ℝ) ^ j * ((13750 / ((n - j : ℕ) : ℝ) ^ 2) * U * M w (n - j)) :=
            mul_le_mul hch2_le hsq.2 hsq.1 (by positivity)
          _ = (13750 / ((n - j : ℕ) : ℝ) ^ 2) * (626 : ℝ) ^ j * U * M w (n - j) := by ring
      have h1_le :
          (13750 / ((n - j : ℕ) : ℝ) ^ 2 + 4400000 / ((n - j : ℕ) : ℝ) ^ 2) ≤
            18000000 / (n : ℝ) ^ 2 := by
        calc
          13750 / ((n - j : ℕ) : ℝ) ^ 2 + 4400000 / ((n - j : ℕ) : ℝ) ^ 2
              = 4413750 * (1 / ((n - j : ℕ) : ℝ) ^ 2) := by ring
          _ ≤ 4413750 * (4 / (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hr_sq_inv (by norm_num)
          _ ≤ 18000000 / (n : ℝ) ^ 2 := by
            rw [show 4413750 * (4 / (n : ℝ) ^ 2) = 17655000 / (n : ℝ) ^ 2 by ring]
            exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      have hcomb := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1_le (pow_nonneg (by norm_num : (0 : ℝ) ≤ 626) j)) hU0) hM_nn
      linarith [show (13750 / ((n - j : ℕ) : ℝ) ^ 2 + 4400000 / ((n - j : ℕ) : ℝ) ^ 2) *
          (626 : ℝ) ^ j * U * M w (n - j) =
          (13750 / ((n - j : ℕ) : ℝ) ^ 2) * (626 : ℝ) ^ j * U * M w (n - j) +
          (4400000 / ((n - j : ℕ) : ℝ) ^ 2) * (626 : ℝ) ^ j * U * M w (n - j) by ring]
    have hq_eq : (Nat.choose (4 * n + j) j : ℝ) * M w (n - j) / M w n =
        (w ^ j / (j.factorial : ℝ)) * Q (alphaW w) n j := by
      simpa [M, Real.rpow_natCast] using
        choose_ratio_eq_Q w (alphaW w) hw_pos (by omega : 1 ≤ j) (by omega : j < n)
    have hQ_le := Q_le_pow hα0 (by omega : 2 ≤ n) (by omega : 1 ≤ j) (by omega : 2 * j ≤ n)
    have hw600 : (3 / 2 : ℝ) * 626 * w ≤ 600 := by linarith
    have hw600_pow : w ^ j * (3 / 2 : ℝ) ^ j * (626 : ℝ) ^ j ≤ (600 : ℝ) ^ j := by
      calc
        w ^ j * (3 / 2 : ℝ) ^ j * (626 : ℝ) ^ j = ((3 / 2 : ℝ) * 626 * w) ^ j := by
          rw [mul_pow, mul_pow]; ring
        _ ≤ (600 : ℝ) ^ j := pow_le_pow_left₀ (by positivity) hw600 j
    calc
      (Nat.choose (4 * n + j) j : ℝ) *
          ((Nat.choose j 2 : ℝ) * (((Fps A - 1) ^ 2).coeff (n - j) - 10 * aSeq A (n - j - 1)) +
            ∑ s ∈ Finset.Icc 3 j, (Nat.choose j s : ℝ) * ((Fps A - 1) ^ s).coeff (n - j)) / M w n
          ≤ (Nat.choose (4 * n + j) j : ℝ) *
              ((18000000 / (n : ℝ) ^ 2) * (626 : ℝ) ^ j * U * M w (n - j)) / M w n :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hinner_le (Nat.cast_nonneg _)) (le_of_lt hMn_pos)
      _ = (18000000 * U / (n : ℝ) ^ 2) *
            ((Nat.choose (4 * n + j) j : ℝ) * M w (n - j) / M w n * (626 : ℝ) ^ j) := by ring
      _ = (18000000 * U / (n : ℝ) ^ 2) *
            ((w ^ j * Q (alphaW w) n j * (626 : ℝ) ^ j) / (j.factorial : ℝ)) := by
          rw [hq_eq]; ring
      _ ≤ (18000000 * U / (n : ℝ) ^ 2) *
            ((w ^ j * (3 / 2 : ℝ) ^ j * (626 : ℝ) ^ j) / (j.factorial : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ_le (by positivity)) (by positivity)
      _ ≤ (18000000 * U / (n : ℝ) ^ 2) * ((600 : ℝ) ^ j / (j.factorial : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact div_le_div_of_nonneg_right hw600_pow (by positivity)
  have hrem_sum_nn : 0 ≤ ∑ j ∈ Finset.Icc 2 (n / 2), rem j :=
    Finset.sum_nonneg fun j hj => (hrem_bnd j hj).1
  have hrem_sum_le : ∑ j ∈ Finset.Icc 2 (n / 2), rem j ≤
      18000000 * Real.exp 600 * U / (n : ℝ) ^ 2 := by
    calc
      ∑ j ∈ Finset.Icc 2 (n / 2), rem j
          ≤ ∑ j ∈ Finset.Icc 2 (n / 2),
              (18000000 * U / (n : ℝ) ^ 2) * ((600 : ℝ) ^ j / (j.factorial : ℝ)) :=
        Finset.sum_le_sum fun j hj => (hrem_bnd j hj).2
      _ = (18000000 * U / (n : ℝ) ^ 2) *
            ∑ j ∈ Finset.Icc 2 (n / 2), (600 : ℝ) ^ j / (j.factorial : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ (18000000 * U / (n : ℝ) ^ 2) * Real.exp 600 :=
        mul_le_mul_of_nonneg_left (sum_pow_div_factorial_le_exp (by norm_num) 2 (n / 2)) (by positivity)
      _ = 18000000 * Real.exp 600 * U / (n : ℝ) ^ 2 := by ring
  have hhi := high_tail_M_le hsol hw hn45
  have hhi_U :
      ∑ j ∈ Finset.Icc (n / 2 + 1) n,
          (Nat.choose (4 * n + j) j : ℝ) * ((Fps A) ^ j).coeff (n - j) / M w n ≤
        87480 * U / (n : ℝ) ^ 2 := by
    have h1 : (43740 : ℝ) / (n : ℝ) ^ 2 ≤ 87480 * U / (n : ℝ) ^ 2 := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      linarith
    exact le_trans hhi.2 h1
  have hdiff_eq : dSeq A w n - mainRec A w n =
      (∑ j ∈ Finset.Icc 2 (n / 2), rem j) +
      ∑ j ∈ Finset.Icc (n / 2 + 1) n,
        (Nat.choose (4 * n + j) j : ℝ) * ((Fps A) ^ j).coeff (n - j) / M w n := by
    rw [hrec, hlo_sum]; ring
  rw [hdiff_eq]
  refine ⟨add_nonneg hrem_sum_nn hhi.1, ?_⟩
  calc
    (∑ j ∈ Finset.Icc 2 (n / 2), rem j) +
        ∑ j ∈ Finset.Icc (n / 2 + 1) n,
          (Nat.choose (4 * n + j) j : ℝ) * ((Fps A) ^ j).coeff (n - j) / M w n
        ≤ 18000000 * Real.exp 600 * U / (n : ℝ) ^ 2 + 87480 * U / (n : ℝ) ^ 2 :=
      add_le_add hrem_sum_le hhi_U
    _ = C_rec * U / (n : ℝ) ^ 2 := by simp only [C_rec]; ring

noncomputable def totW (w : ℝ) (n : ℕ) : ℝ :=
  (∑ j ∈ Finset.Icc 1 (n / 2), pW w n j) + (∑ j ∈ Finset.Icc 2 (n / 2), qW w n j)

noncomputable def C_tot : ℝ := 500 * Real.exp 128 + 1014 * Real.exp 256 + 200

private lemma two_pow_le_factorial {m : ℕ} (hm : 4 ≤ m) : (2 : ℝ) ^ m ≤ (m.factorial : ℝ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction d with
  | zero => norm_num [Nat.factorial]
  | succ d ih =>
    rw [show 4 + (d + 1) = (4 + d) + 1 by omega, pow_succ', Nat.factorial_succ]
    push_cast
    nlinarith [show (0 : ℝ) ≤ (4 + d).factorial by positivity]

private lemma four_pow_le_factorial {m : ℕ} (hm : 9 ≤ m) : (4 : ℝ) ^ m ≤ (m.factorial : ℝ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction d with
  | zero => norm_num [Nat.factorial]
  | succ d ih =>
    rw [show 9 + (d + 1) = (9 + d) + 1 by omega, pow_succ', Nat.factorial_succ]
    push_cast
    nlinarith [show (0 : ℝ) ≤ (9 + d).factorial by positivity]

private lemma sq_le_two_pow {m : ℕ} (hm : 4 ≤ m) : (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction d with
  | zero => norm_num
  | succ d ih =>
    have hstep : ((4 + (d + 1) : ℕ) : ℝ) ^ 2 ≤ 2 * ((4 + d : ℕ) : ℝ) ^ 2 := by
      have hdiff : 2 * ((4 + d : ℕ) : ℝ) ^ 2 - ((4 + (d + 1) : ℕ) : ℝ) ^ 2 =
          (d : ℝ) ^ 2 + 6 * (d : ℝ) + 7 := by
        push_cast; ring
      have hnn : 0 ≤ (d : ℝ) ^ 2 + 6 * (d : ℝ) + 7 := by positivity
      linarith
    calc
      ((4 + (d + 1) : ℕ) : ℝ) ^ 2 ≤ 2 * ((4 + d : ℕ) : ℝ) ^ 2 := hstep
      _ ≤ 2 * (2 : ℝ) ^ (4 + d) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (2 : ℝ) ^ (4 + (d + 1)) := by rw [← add_assoc, pow_succ']

private lemma hasSum_tail_le_half_pow {f : ℕ → ℝ} {S : ℝ} (hf : HasSum f S)
    (hf0 : ∀ m, 0 ≤ f m) {N : ℕ} (hdom : ∀ m, N ≤ m → f m ≤ (1 / 2 : ℝ) ^ m) :
    |S - ∑ m ∈ Finset.range N, f m| ≤ 2 * (1 / 2 : ℝ) ^ N := by
  have hf_tail : HasSum (fun k : ℕ => f (k + N)) (S - ∑ m ∈ Finset.range N, f m) :=
    (hasSum_nat_add_iff' N).mpr hf
  have hgeom0 : HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ k) 2 := by
    have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    rwa [show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num] at h
  have hgeom : HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ k) (2 * (1 / 2 : ℝ) ^ N) := by
    simpa [mul_comm] using hgeom0.mul_left ((1 / 2 : ℝ) ^ N)
  have hnn : 0 ≤ S - ∑ m ∈ Finset.range N, f m :=
    hf_tail.nonneg fun k => hf0 (k + N)
  have hle : S - ∑ m ∈ Finset.range N, f m ≤ 2 * (1 / 2 : ℝ) ^ N := by
    refine hasSum_le (fun k => ?_) hf_tail hgeom
    calc
      f (k + N) ≤ (1 / 2 : ℝ) ^ (k + N) := hdom (k + N) (by omega)
      _ = (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ k := by rw [pow_add, mul_comm]
  rw [abs_of_nonneg hnn]
  exact hle

private lemma half_pow_half_le {n : ℕ} (hn : 45 ≤ n) :
    (1 / 2 : ℝ) ^ (n / 2) ≤ 9 / (n : ℝ) ^ 2 := by
  have hsq := sq_le_two_pow (m := n / 2) (by omega)
  have hn_le : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n ≤ 3 * (n / 2))
  have hn2_le : (n : ℝ) ^ 2 ≤ 9 * (2 : ℝ) ^ (n / 2) := by
    have h1 := pow_le_pow_left₀ (by positivity) hn_le 2
    linarith [show (3 * ((n / 2 : ℕ) : ℝ)) ^ 2 = 9 * ((n / 2 : ℕ) : ℝ) ^ 2 by ring]
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (n / 2) := by positivity
  rw [show (1 / 2 : ℝ) ^ (n / 2) = ((2 : ℝ) ^ (n / 2))⁻¹ by rw [one_div, inv_pow],
    le_div_iff₀ (by positivity), inv_mul_le_iff₀ h2_pos]
  linarith

private lemma totW_partA {w : ℝ} (hw : w * Real.exp w = 1) {n : ℕ} (hn45 : 45 ≤ n) :
    |∑ j ∈ Finset.Icc 1 (n / 2), pW w n j -
        ∑ j ∈ Finset.Icc 1 (n / 2),
          (w ^ j / ((j - 1).factorial : ℝ)) * (1 + Llin (alphaW w) j / n)| ≤
      500 * Real.exp 128 / (n : ℝ) ^ 2 := by
  have hw_pos : 0 < w := w_pos hw
  have hw_bounds := w_bounds hw
  have hα := alphaW_bounds hw
  have hα0 : 0 ≤ alphaW w := by linarith [hα.1]
  have hα3 : alphaW w ≤ 3 := by linarith [hα.2]
  rw [← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have htermA : ∀ j ∈ Finset.Icc 1 (n / 2),
      |pW w n j - (w ^ j / ((j - 1).factorial : ℝ)) * (1 + Llin (alphaW w) j / n)| ≤
        (500 / (n : ℝ) ^ 2) * ((128 : ℝ) ^ j / (j.factorial : ℝ)) := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    have hQa := Q_approx hα0 hα3 (by omega : 4 ≤ n) hj'.1 (by omega : 2 * j ≤ n)
    have hfac_j : (j.factorial : ℝ) = (j : ℝ) * ((j - 1).factorial : ℝ) := by
      have hj_eq : j = (j - 1) + 1 := by omega
      conv_lhs => rw [hj_eq, Nat.factorial_succ]
      push_cast
      rw [show ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) by exact_mod_cast hj_eq.symm]
    have h32w : (3 / 2 : ℝ) * w ≤ 1 := by linarith [hw_bounds.2]
    have h32w_pow : ((3 / 2 : ℝ) * w) ^ j ≤ 1 := pow_le_one₀ (by positivity) h32w
    have hj7 : (j : ℝ) ^ 7 ≤ (128 : ℝ) ^ j := by
      have h1 := nat_le_two_pow j
      calc
        (j : ℝ) ^ 7 ≤ ((2 : ℝ) ^ j) ^ 7 := pow_le_pow_left₀ (by positivity) h1 7
        _ = (128 : ℝ) ^ j := by rw [← pow_mul, mul_comm j 7, pow_mul]; norm_num
    have hrew : pW w n j - (w ^ j / ((j - 1).factorial : ℝ)) * (1 + Llin (alphaW w) j / n) =
        (w ^ j / ((j - 1).factorial : ℝ)) * (Q (alphaW w) n j - (1 + Llin (alphaW w) j / n)) := by
      simp only [pW]; ring
    rw [hrew, abs_mul, abs_of_nonneg (by positivity : 0 ≤ w ^ j / ((j - 1).factorial : ℝ))]
    calc
      (w ^ j / ((j - 1).factorial : ℝ)) * |Q (alphaW w) n j - (1 + Llin (alphaW w) j / n)|
          ≤ (w ^ j / ((j - 1).factorial : ℝ)) *
              (500 * (j : ℝ) ^ 6 * (3 / 2 : ℝ) ^ j / (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hQa (by positivity)
      _ = (500 / (n : ℝ) ^ 2) * (((3 / 2 : ℝ) * w) ^ j * (j : ℝ) ^ 7 / (j.factorial : ℝ)) := by
          rw [hfac_j, mul_pow]
          have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
          have hjm1 : ((j - 1).factorial : ℝ) ≠ 0 := by positivity
          field_simp
      _ ≤ (500 / (n : ℝ) ^ 2) * (1 * (128 : ℝ) ^ j / (j.factorial : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by positivity)) (by positivity)
          exact mul_le_mul h32w_pow hj7 (by positivity) (by norm_num)
      _ = (500 / (n : ℝ) ^ 2) * ((128 : ℝ) ^ j / (j.factorial : ℝ)) := by ring
  calc
    ∑ j ∈ Finset.Icc 1 (n / 2),
        |pW w n j - (w ^ j / ((j - 1).factorial : ℝ)) * (1 + Llin (alphaW w) j / n)|
        ≤ ∑ j ∈ Finset.Icc 1 (n / 2), (500 / (n : ℝ) ^ 2) * ((128 : ℝ) ^ j / (j.factorial : ℝ)) :=
      Finset.sum_le_sum htermA
    _ = (500 / (n : ℝ) ^ 2) * ∑ j ∈ Finset.Icc 1 (n / 2), (128 : ℝ) ^ j / (j.factorial : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ (500 / (n : ℝ) ^ 2) * Real.exp 128 :=
        mul_le_mul_of_nonneg_left (sum_pow_div_factorial_le_exp (by norm_num) 1 (n / 2)) (by positivity)
    _ = 500 * Real.exp 128 / (n : ℝ) ^ 2 := by ring

private lemma totW_partB {w : ℝ} (hw : w * Real.exp w = 1) {n : ℕ} (hn45 : 45 ≤ n) :
    |∑ j ∈ Finset.Icc 2 (n / 2), qW w n j -
        ∑ j ∈ Finset.Icc 2 (n / 2),
          (5 / 4 : ℝ) * (w ^ (j + 1) / ((j - 2).factorial : ℝ)) * (1 / (n : ℝ))| ≤
      1014 * Real.exp 256 / (n : ℝ) ^ 2 := by
  have hw_pos : 0 < w := w_pos hw
  have hw_bounds := w_bounds hw
  have hα := alphaW_bounds hw
  have hα0 : 0 ≤ alphaW w := by linarith [hα.1]
  have hα3 : alphaW w ≤ 3 := by linarith [hα.2]
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn45r : (45 : ℝ) ≤ n := by exact_mod_cast hn45
  rw [← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have htermB : ∀ j ∈ Finset.Icc 2 (n / 2),
      |qW w n j - (5 / 4 : ℝ) * (w ^ (j + 1) / ((j - 2).factorial : ℝ)) * (1 / (n : ℝ))| ≤
        (1014 / (n : ℝ) ^ 2) * ((256 : ℝ) ^ j / (j.factorial : ℝ)) := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    have hj2 : 2 ≤ j := hj'.1
    have hj_le_half : 2 * j ≤ n := by omega
    have hjr1 : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
    have hnj_ge : (n : ℝ) / 2 ≤ (n : ℝ) - j := by
      have : 2 * (j : ℝ) ≤ n := by exact_mod_cast hj_le_half
      linarith
    have hnj_pos : 0 < (n : ℝ) - j := by linarith
    have hnj22 : (22 : ℝ) ≤ (n : ℝ) - j := by linarith
    let A : ℝ := Q (alphaW w) n j
    let B : ℝ := (n : ℝ) / ((n : ℝ) - j)
    let C : ℝ := (1 - 1 / ((n : ℝ) - j)) ^ (alphaW w)
    have hA_err : |A - 1| ≤ 504 * (j : ℝ) ^ 6 * (3 / 2 : ℝ) ^ j / (n : ℝ) := by
      have hQa := Q_approx hα0 hα3 (by omega : 4 ≤ n) (by omega : 1 ≤ j) hj_le_half
      have hL := abs_Llin_le hα0 hα3 (by omega : 1 ≤ j)
      have h32_ge1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have hj4_ge1 : (1 : ℝ) ≤ (j : ℝ) ^ 4 := one_le_pow₀ hjr1
      have hj6_ge : (j : ℝ) ^ 2 ≤ (j : ℝ) ^ 6 * (3 / 2 : ℝ) ^ j := by
        calc
          (j : ℝ) ^ 2 = (j : ℝ) ^ 2 * 1 * 1 := by ring
          _ ≤ (j : ℝ) ^ 2 * (j : ℝ) ^ 4 * (3 / 2 : ℝ) ^ j :=
            mul_le_mul (mul_le_mul_of_nonneg_left hj4_ge1 (by positivity)) h32_ge1 (by norm_num) (by positivity)
          _ = (j : ℝ) ^ 6 * (3 / 2 : ℝ) ^ j := by ring
      have hL_div : |Llin (alphaW w) j / n| ≤ 4 * (j : ℝ) ^ 6 * (3 / 2 : ℝ) ^ j / (n : ℝ) := by
        rw [abs_div, abs_of_pos hn_pos]
        exact div_le_div_of_nonneg_right (le_trans hL (by linarith)) (le_of_lt hn_pos)
      have hQ_div : 500 * (j : ℝ) ^ 6 * (3 / 2 : ℝ) ^ j / (n : ℝ) ^ 2 ≤
          500 * (j : ℝ) ^ 6 * (3 / 2 : ℝ) ^ j / (n : ℝ) := by
        refine div_le_div_of_nonneg_left (by positivity) hn_pos ?_
        nlinarith
      have htri := abs_add_le (A - (1 + Llin (alphaW w) j / n)) (Llin (alphaW w) j / n)
      rw [show A - (1 + Llin (alphaW w) j / n) + Llin (alphaW w) j / n = A - 1 by ring] at htri
      linarith [show 500 * (j : ℝ) ^ 6 * (3 / 2 : ℝ) ^ j / (n : ℝ) +
          4 * (j : ℝ) ^ 6 * (3 / 2 : ℝ) ^ j / (n : ℝ) =
          504 * (j : ℝ) ^ 6 * (3 / 2 : ℝ) ^ j / (n : ℝ) by ring]
    have hB_lo : 1 ≤ B := by
      dsimp [B]
      rw [one_le_div hnj_pos]
      linarith [show (0 : ℝ) ≤ j by positivity]
    have hB_hi : B ≤ 2 := by
      dsimp [B]
      rw [div_le_iff₀ hnj_pos]
      linarith
    have hB_err : |B - 1| ≤ 2 * (j : ℝ) / (n : ℝ) := by
      have hBeq : B - 1 = (j : ℝ) / ((n : ℝ) - j) := by
        dsimp [B]; field_simp; ring
      rw [abs_of_nonneg (by linarith), hBeq]
      exact div_le_div_iff₀ hnj_pos hn_pos |>.mpr (by nlinarith [show (0 : ℝ) ≤ j by positivity])
    have hu_nn : 0 ≤ 1 / ((n : ℝ) - j) := by positivity
    have hu_lt : 1 / ((n : ℝ) - j) < 1 := by rw [div_lt_one hnj_pos]; linarith
    have h1u_pos : 0 < 1 - 1 / ((n : ℝ) - j) := by linarith
    have h1u_le1 : 1 - 1 / ((n : ℝ) - j) ≤ 1 := by linarith
    have hC_lo : 1 - 4 / (n : ℝ) ≤ C := by
      have hpow2 : (1 - 1 / ((n : ℝ) - j)) ^ (2 : ℝ) ≤ C :=
        Real.rpow_le_rpow_of_exponent_ge h1u_pos h1u_le1 (by linarith [hα.2])
      have hsq_eq : (1 - 1 / ((n : ℝ) - j)) ^ (2 : ℝ) =
          1 - 2 / ((n : ℝ) - j) + (1 / ((n : ℝ) - j)) ^ 2 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        ring
      have hu_le : 2 / ((n : ℝ) - j) ≤ 4 / (n : ℝ) := by
        rw [div_le_div_iff₀ hnj_pos hn_pos]
        linarith
      have hsq_nn : 0 ≤ (1 / ((n : ℝ) - j)) ^ 2 := by positivity
      linarith
    have hC_hi : C ≤ 1 := by
      have hpow1 : C ≤ (1 - 1 / ((n : ℝ) - j)) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge h1u_pos h1u_le1 (by linarith [hα.1])
      rw [Real.rpow_one] at hpow1
      linarith
    have hC_nn : 0 ≤ C := by
      have : (0 : ℝ) ≤ 1 - 4 / (n : ℝ) := by
        have : 4 / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; linarith
        linarith
      linarith
    have hC_err : |C - 1| ≤ 4 / (n : ℝ) := by
      rw [abs_le]; constructor <;> linarith
    have hABC_err : |A * B * C - 1| ≤ 1014 * (j : ℝ) ^ 6 * (3 / 2 : ℝ) ^ j / (n : ℝ) := by
      have hdecomp : A * B * C - 1 = (A - 1) * B * C + (B - 1) * C + (C - 1) := by ring
      rw [hdecomp]
      have h1 : |(A - 1) * B * C| ≤ (504 * (j : ℝ) ^ 6 * (3 / 2 : ℝ) ^ j / (n : ℝ)) * 2 * 1 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ B), abs_of_nonneg hC_nn]
        exact mul_le_mul (mul_le_mul hA_err hB_hi (by linarith) (by positivity))
          hC_hi hC_nn (by positivity)
      have h2 : |(B - 1) * C| ≤ (2 * (j : ℝ) / (n : ℝ)) * 1 := by
        rw [abs_mul, abs_of_nonneg hC_nn]
        exact mul_le_mul hB_err hC_hi hC_nn (by positivity)
      have hj6_ge_j : (j : ℝ) ≤ (j : ℝ) ^ 6 * (3 / 2 : ℝ) ^ j := by
        have hj5 : (j : ℝ) ^ 5 ≥ 1 := one_le_pow₀ hjr1
        have h32 : (3 / 2 : ℝ) ^ j ≥ 1 := one_le_pow₀ (by norm_num)
        calc
          (j : ℝ) = (j : ℝ) * 1 * 1 := by ring
          _ ≤ (j : ℝ) * (j : ℝ) ^ 5 * (3 / 2 : ℝ) ^ j :=
            mul_le_mul (mul_le_mul_of_nonneg_left hj5 (by positivity)) h32 (by norm_num) (by positivity)
          _ = (j : ℝ) ^ 6 * (3 / 2 : ℝ) ^ j := by ring
      have hj6_ge_1 : (1 : ℝ) ≤ (j : ℝ) ^ 6 * (3 / 2 : ℝ) ^ j := by linarith
      have h2' : 2 * (j : ℝ) / (n : ℝ) ≤ 2 * (j : ℝ) ^ 6 * (3 / 2 : ℝ) ^ j / (n : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hn_pos)
      have h3' : 4 / (n : ℝ) ≤ 4 * (j : ℝ) ^ 6 * (3 / 2 : ℝ) ^ j / (n : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hn_pos)
      have htri := le_trans (abs_add_le ((A - 1) * B * C + (B - 1) * C) (C - 1))
        (add_le_add (abs_add_le ((A - 1) * B * C) ((B - 1) * C)) le_rfl)
      linarith [show (504 * (j : ℝ) ^ 6 * (3 / 2 : ℝ) ^ j / (n : ℝ)) * 2 * 1 +
          2 * (j : ℝ) ^ 6 * (3 / 2 : ℝ) ^ j / (n : ℝ) +
          4 * (j : ℝ) ^ 6 * (3 / 2 : ℝ) ^ j / (n : ℝ) =
          1014 * (j : ℝ) ^ 6 * (3 / 2 : ℝ) ^ j / (n : ℝ) by ring]
    have hfac_j : (j.factorial : ℝ) = (j : ℝ) * ((j : ℝ) - 1) * ((j - 2).factorial : ℝ) := by
      have := congrArg (Nat.cast (R := ℝ)) (factorial_sub_two hj2)
      push_cast at this
      rw [Nat.cast_sub (by omega : 1 ≤ j)] at this
      exact_mod_cast this
    have hrew_q : qW w n j - (5 / 4 : ℝ) * (w ^ (j + 1) / ((j - 2).factorial : ℝ)) * (1 / (n : ℝ)) =
        ((5 / 4 : ℝ) * (w ^ (j + 1) / ((j - 2).factorial : ℝ))) * ((A * B * C - 1) / (n : ℝ)) := by
      simp only [qW, A, B, C]
      have hne_n : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      have hne_nj : (n : ℝ) - j ≠ 0 := ne_of_gt hnj_pos
      field_simp
    have h54w : (5 / 4 : ℝ) * w ≤ 1 := by linarith [hw_bounds.2]
    have h32w : (3 / 2 : ℝ) * w ≤ 1 := by linarith [hw_bounds.2]
    have h32w_pow : ((3 / 2 : ℝ) * w) ^ j ≤ 1 := pow_le_one₀ (by positivity) h32w
    have hj8 : (j : ℝ) ^ 8 ≤ (256 : ℝ) ^ j := by
      have h1 := nat_le_two_pow j
      calc
        (j : ℝ) ^ 8 ≤ ((2 : ℝ) ^ j) ^ 8 := pow_le_pow_left₀ (by positivity) h1 8
        _ = (256 : ℝ) ^ j := by rw [← pow_mul, mul_comm j 8, pow_mul]; norm_num
    have hjj1 : (j : ℝ) * ((j : ℝ) - 1) * (j : ℝ) ^ 6 ≤ (j : ℝ) ^ 8 := by
      nlinarith [show (0 : ℝ) ≤ (j : ℝ) ^ 7 by positivity]
    rw [hrew_q, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (5 / 4 : ℝ) * (w ^ (j + 1) / ((j - 2).factorial : ℝ))),
      abs_div, abs_of_pos hn_pos]
    calc
      ((5 / 4 : ℝ) * (w ^ (j + 1) / ((j - 2).factorial : ℝ))) * (|A * B * C - 1| / (n : ℝ))
          ≤ ((5 / 4 : ℝ) * (w ^ (j + 1) / ((j - 2).factorial : ℝ))) *
              ((1014 * (j : ℝ) ^ 6 * (3 / 2 : ℝ) ^ j / (n : ℝ)) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hABC_err (le_of_lt hn_pos)) (by positivity)
      _ = (1014 / (n : ℝ) ^ 2) *
            (((5 / 4 : ℝ) * w) * ((3 / 2 : ℝ) * w) ^ j * ((j : ℝ) * ((j : ℝ) - 1) * (j : ℝ) ^ 6) /
              (j.factorial : ℝ)) := by
          rw [hfac_j, pow_succ' w j, mul_pow]
          have hj0 : (j : ℝ) ≠ 0 := by positivity
          have hj1_ne : (j : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ j by exact_mod_cast hj2]
          have hjm2 : ((j - 2).factorial : ℝ) ≠ 0 := by positivity
          field_simp
      _ ≤ (1014 / (n : ℝ) ^ 2) * (1 * 1 * (256 : ℝ) ^ j / (j.factorial : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by positivity)) (by positivity)
          exact mul_le_mul (mul_le_mul h54w h32w_pow (by positivity) (by norm_num))
            (le_trans hjj1 hj8) (by positivity) (by norm_num)
      _ = (1014 / (n : ℝ) ^ 2) * ((256 : ℝ) ^ j / (j.factorial : ℝ)) := by ring
  calc
    ∑ j ∈ Finset.Icc 2 (n / 2),
        |qW w n j - (5 / 4 : ℝ) * (w ^ (j + 1) / ((j - 2).factorial : ℝ)) * (1 / (n : ℝ))|
        ≤ ∑ j ∈ Finset.Icc 2 (n / 2), (1014 / (n : ℝ) ^ 2) * ((256 : ℝ) ^ j / (j.factorial : ℝ)) :=
      Finset.sum_le_sum htermB
    _ = (1014 / (n : ℝ) ^ 2) * ∑ j ∈ Finset.Icc 2 (n / 2), (256 : ℝ) ^ j / (j.factorial : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ (1014 / (n : ℝ) ^ 2) * Real.exp 256 :=
        mul_le_mul_of_nonneg_left (sum_pow_div_factorial_le_exp (by norm_num) 2 (n / 2)) (by positivity)
    _ = 1014 * Real.exp 256 / (n : ℝ) ^ 2 := by ring

private lemma totW_partC {w : ℝ} (hw : w * Real.exp w = 1) {n : ℕ} (hn45 : 45 ≤ n) :
    |(∑ j ∈ Finset.Icc 1 (n / 2),
          (w ^ j / ((j - 1).factorial : ℝ)) * (1 + Llin (alphaW w) j / n)) +
        (∑ j ∈ Finset.Icc 2 (n / 2),
          (5 / 4 : ℝ) * (w ^ (j + 1) / ((j - 2).factorial : ℝ)) * (1 / (n : ℝ))) - 1| ≤
      200 / (n : ℝ) ^ 2 := by
  have hw_pos : 0 < w := w_pos hw
  have hw_bounds := w_bounds hw
  have hα := alphaW_bounds hw
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn45r : (45 : ℝ) ≤ n := by exact_mod_cast hn45
  have h42_le : ∀ m : ℕ, 1 / (4 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ m := by
    intro m
    rw [one_div, one_div, inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) (by norm_num) m)
  have hhalf_sq := half_pow_half_le hn45
  have hS0_tail :
      |(∑ m ∈ Finset.range (n / 2), w ^ (m + 1) / (m.factorial : ℝ)) - 1| ≤ 18 / (n : ℝ) ^ 2 := by
    have ht := hasSum_tail_le_half_pow (hasSum_w0 hw) (fun m => by positivity) (N := n / 2) (fun m hm => by
      have hm9 : 9 ≤ m := by omega
      have hw1 : w ^ (m + 1) ≤ 1 := pow_le_one₀ (le_of_lt hw_pos) (by linarith [hw_bounds.2])
      exact le_trans (div_le_div₀ (by positivity) hw1 (by positivity) (four_pow_le_factorial hm9)) (h42_le m))
    rw [abs_sub_comm] at ht
    linarith [hhalf_sq, show 2 * (9 / (n : ℝ) ^ 2) = 18 / (n : ℝ) ^ 2 by ring]
  have hS1_tail :
      |(∑ m ∈ Finset.range (n / 2), (m : ℝ) * w ^ (m + 1) / (m.factorial : ℝ)) - w| ≤
        18 / (n : ℝ) ^ 2 := by
    have ht := hasSum_tail_le_half_pow (hasSum_w1 hw) (fun m => by positivity) (N := n / 2) (fun m hm => by
      have hm9 : 9 ≤ m := by omega
      have hw1 : w ^ (m + 1) ≤ 1 := pow_le_one₀ (le_of_lt hw_pos) (by linarith [hw_bounds.2])
      have h1 : (m : ℝ) * w ^ (m + 1) ≤ (2 : ℝ) ^ m := by
        simpa using mul_le_mul (nat_le_two_pow m) hw1 (by positivity) (by positivity)
      have hdiv : (m : ℝ) * w ^ (m + 1) / (m.factorial : ℝ) ≤ (2 : ℝ) ^ m / (4 : ℝ) ^ m :=
        div_le_div₀ (by positivity) h1 (by positivity) (four_pow_le_factorial hm9)
      have h24 : (2 : ℝ) ^ m / (4 : ℝ) ^ m = (1 / 2 : ℝ) ^ m := by rw [← div_pow]; norm_num
      linarith)
    rw [abs_sub_comm] at ht
    linarith [hhalf_sq, show 2 * (9 / (n : ℝ) ^ 2) = 18 / (n : ℝ) ^ 2 by ring]
  have hS2_tail :
      |(∑ m ∈ Finset.range (n / 2), (m : ℝ) * ((m : ℝ) - 1) * w ^ (m + 1) / (m.factorial : ℝ)) -
          w ^ 2| ≤
        18 / (n : ℝ) ^ 2 := by
    have hf0 : ∀ m : ℕ, 0 ≤ (m : ℝ) * ((m : ℝ) - 1) * w ^ (m + 1) / (m.factorial : ℝ) := by
      intro m
      rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hm0)
        have : 0 ≤ (m : ℝ) - 1 := by linarith
        positivity
    have ht := hasSum_tail_le_half_pow (hasSum_w2 hw) hf0 (N := n / 2) (fun m hm => by
      have hm9 : 9 ≤ m := by omega
      have hw1 : w ^ (m + 1) ≤ 1 := pow_le_one₀ (le_of_lt hw_pos) (by linarith [hw_bounds.2])
      have hmsq : (m : ℝ) * ((m : ℝ) - 1) ≤ (2 : ℝ) ^ m := by
        have h1 : (m : ℝ) * ((m : ℝ) - 1) ≤ (m : ℝ) ^ 2 := by nlinarith [show (0 : ℝ) ≤ m by positivity]
        exact le_trans h1 (sq_le_two_pow (m := m) (by omega))
      have h1 : (m : ℝ) * ((m : ℝ) - 1) * w ^ (m + 1) ≤ (2 : ℝ) ^ m := by
        simpa using mul_le_mul hmsq hw1 (by positivity) (by positivity)
      have hdiv : (m : ℝ) * ((m : ℝ) - 1) * w ^ (m + 1) / (m.factorial : ℝ) ≤ (2 : ℝ) ^ m / (4 : ℝ) ^ m :=
        div_le_div₀ (by positivity) h1 (by positivity) (four_pow_le_factorial hm9)
      have h24 : (2 : ℝ) ^ m / (4 : ℝ) ^ m = (1 / 2 : ℝ) ^ m := by rw [← div_pow]; norm_num
      linarith)
    rw [abs_sub_comm] at ht
    linarith [hhalf_sq, show 2 * (9 / (n : ℝ) ^ 2) = 18 / (n : ℝ) ^ 2 by ring]
  have hR1_tail :
      |(∑ m ∈ Finset.range (n / 2 - 1), (5 / 4 : ℝ) * w ^ (m + 3) / (m.factorial : ℝ)) -
          (5 / 4 : ℝ) * w ^ 2| ≤
        36 / (n : ℝ) ^ 2 := by
    have ht := hasSum_tail_le_half_pow (hasSum_r1 hw) (fun m => by positivity) (N := n / 2 - 1) (fun m hm => by
      have hm9 : 9 ≤ m := by omega
      have hw3 : (5 / 4 : ℝ) * w ^ 3 ≤ 1 := by
        have h1 : w ≤ 568 / 1000 := le_of_lt hw_bounds.2
        have h3 := pow_le_pow_left₀ (le_of_lt hw_pos) h1 3
        linarith
      have hwm : w ^ m ≤ 1 := pow_le_one₀ (le_of_lt hw_pos) (by linarith [hw_bounds.2])
      have hnum : (5 / 4 : ℝ) * w ^ (m + 3) ≤ 1 := by
        rw [show (5 / 4 : ℝ) * w ^ (m + 3) = ((5 / 4 : ℝ) * w ^ 3) * w ^ m by rw [pow_add]; ring]
        simpa using mul_le_mul hw3 hwm (by positivity) (by norm_num)
      exact le_trans (div_le_div₀ (by positivity) hnum (by positivity) (four_pow_le_factorial hm9)) (h42_le m))
    rw [abs_sub_comm] at ht
    have hpow_half : (1 / 2 : ℝ) ^ (n / 2 - 1) = 2 * (1 / 2 : ℝ) ^ (n / 2) := by
      have : n / 2 = (n / 2 - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ']
      ring
    rw [hpow_half] at ht
    linarith [hhalf_sq, show 2 * (2 * (9 / (n : ℝ) ^ 2)) = 36 / (n : ℝ) ^ 2 by ring]
  have hpLin_eq :
      ∑ j ∈ Finset.Icc 1 (n / 2), (w ^ j / ((j - 1).factorial : ℝ)) * (1 + Llin (alphaW w) j / n) =
        (∑ m ∈ Finset.range (n / 2), w ^ (m + 1) / (m.factorial : ℝ)) +
        (1 / (n : ℝ)) *
          ((5 / 8 : ℝ) * (∑ m ∈ Finset.range (n / 2), (m : ℝ) * ((m : ℝ) - 1) * w ^ (m + 1) / (m.factorial : ℝ)) +
            (3 / 2 - alphaW w) * (∑ m ∈ Finset.range (n / 2), (m : ℝ) * w ^ (m + 1) / (m.factorial : ℝ)) +
            (1 / 4 - alphaW w) * (∑ m ∈ Finset.range (n / 2), w ^ (m + 1) / (m.factorial : ℝ))) := by
    have hidx :
        ∑ j ∈ Finset.Icc 1 (n / 2), (w ^ j / ((j - 1).factorial : ℝ)) * (1 + Llin (alphaW w) j / n) =
          ∑ m ∈ Finset.range (n / 2),
            (w ^ (m + 1) / (m.factorial : ℝ)) * (1 + Llin (alphaW w) (m + 1) / n) := by
      rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
        show Order.succ (n / 2) - 1 = n / 2 by rw [Order.succ_eq_add_one]; omega]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [add_comm 1 m]; simp
    have hLlin_id : ∀ m : ℕ, Llin (alphaW w) (m + 1) =
        (5 / 8 : ℝ) * ((m : ℝ) * ((m : ℝ) - 1)) + (3 / 2 - alphaW w) * (m : ℝ) +
          (1 / 4 - alphaW w) := by
      intro m; simp only [Llin]; push_cast; ring
    rw [hidx]
    have hterm_eq : ∑ m ∈ Finset.range (n / 2),
          (w ^ (m + 1) / (m.factorial : ℝ)) * (1 + Llin (alphaW w) (m + 1) / n) =
        ∑ m ∈ Finset.range (n / 2),
          (w ^ (m + 1) / (m.factorial : ℝ) +
            (1 / (n : ℝ)) * ((5 / 8 : ℝ) * ((m : ℝ) * ((m : ℝ) - 1) * w ^ (m + 1) / (m.factorial : ℝ)) +
              (3 / 2 - alphaW w) * ((m : ℝ) * w ^ (m + 1) / (m.factorial : ℝ)) +
              (1 / 4 - alphaW w) * (w ^ (m + 1) / (m.factorial : ℝ)))) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hLlin_id m]
      ring
    rw [hterm_eq, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have hqLin_eq :
      ∑ j ∈ Finset.Icc 2 (n / 2), (5 / 4 : ℝ) * (w ^ (j + 1) / ((j - 2).factorial : ℝ)) * (1 / (n : ℝ)) =
        (1 / (n : ℝ)) * ∑ m ∈ Finset.range (n / 2 - 1), (5 / 4 : ℝ) * w ^ (m + 3) / (m.factorial : ℝ) := by
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
      show Order.succ (n / 2) - 2 = n / 2 - 1 by rw [Order.succ_eq_add_one]; omega,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [show 2 + m = m + 2 by omega, show m + 2 - 2 = m by omega,
      show m + 2 + 1 = m + 3 by omega]
    ring
  have hcancel : (5 / 8 : ℝ) * w ^ 2 + (3 / 2 - alphaW w) * w + (1 / 4 - alphaW w) + (5 / 4) * w ^ 2 = 0 := by
    linarith [alphaW_cancel hw]
  set S0 := ∑ m ∈ Finset.range (n / 2), w ^ (m + 1) / (m.factorial : ℝ)
  set S1 := ∑ m ∈ Finset.range (n / 2), (m : ℝ) * w ^ (m + 1) / (m.factorial : ℝ)
  set S2 := ∑ m ∈ Finset.range (n / 2), (m : ℝ) * ((m : ℝ) - 1) * w ^ (m + 1) / (m.factorial : ℝ)
  set R1 := ∑ m ∈ Finset.range (n / 2 - 1), (5 / 4 : ℝ) * w ^ (m + 3) / (m.factorial : ℝ)
  have hrew :
      (∑ j ∈ Finset.Icc 1 (n / 2), (w ^ j / ((j - 1).factorial : ℝ)) * (1 + Llin (alphaW w) j / n)) +
        (∑ j ∈ Finset.Icc 2 (n / 2), (5 / 4 : ℝ) * (w ^ (j + 1) / ((j - 2).factorial : ℝ)) * (1 / (n : ℝ))) - 1 =
      (S0 - 1) + (1 / (n : ℝ)) * ((5 / 8 : ℝ) * (S2 - w ^ 2) + (3 / 2 - alphaW w) * (S1 - w) +
        (1 / 4 - alphaW w) * (S0 - 1) + (R1 - (5 / 4) * w ^ 2)) := by
    rw [hpLin_eq, hqLin_eq]
    linear_combination (1 / (n : ℝ)) * hcancel
  rw [hrew]
  have ha1 : |3 / 2 - alphaW w| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hα.1, hα.2]
  have ha2 : |1 / 4 - alphaW w| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hα.1, hα.2]
  have hn_inv : (1 / (n : ℝ)) ≤ 1 / 45 := by rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
  have hsub_bnd :
      |(5 / 8 : ℝ) * (S2 - w ^ 2) + (3 / 2 - alphaW w) * (S1 - w) +
        (1 / 4 - alphaW w) * (S0 - 1) + (R1 - (5 / 4) * w ^ 2)| ≤ 90 / (n : ℝ) ^ 2 := by
    have h1 : |(5 / 8 : ℝ) * (S2 - w ^ 2)| ≤ (5 / 8 : ℝ) * (18 / (n : ℝ) ^ 2) := by
      rw [abs_mul, abs_of_nonneg (by norm_num)]
      exact mul_le_mul_of_nonneg_left hS2_tail (by norm_num)
    have h2 : |(3 / 2 - alphaW w) * (S1 - w)| ≤ 1 * (18 / (n : ℝ) ^ 2) := by
      rw [abs_mul]; exact mul_le_mul ha1 hS1_tail (abs_nonneg _) (by norm_num)
    have h3 : |(1 / 4 - alphaW w) * (S0 - 1)| ≤ 1 * (18 / (n : ℝ) ^ 2) := by
      rw [abs_mul]; exact mul_le_mul ha2 hS0_tail (abs_nonneg _) (by norm_num)
    have htri1 := abs_add_le ((5 / 8 : ℝ) * (S2 - w ^ 2) + (3 / 2 - alphaW w) * (S1 - w) +
      (1 / 4 - alphaW w) * (S0 - 1)) (R1 - (5 / 4) * w ^ 2)
    have htri2 := abs_add_le ((5 / 8 : ℝ) * (S2 - w ^ 2) + (3 / 2 - alphaW w) * (S1 - w))
      ((1 / 4 - alphaW w) * (S0 - 1))
    have htri3 := abs_add_le ((5 / 8 : ℝ) * (S2 - w ^ 2)) ((3 / 2 - alphaW w) * (S1 - w))
    have hnum : (5 / 8 : ℝ) * (18 / (n : ℝ) ^ 2) + 1 * (18 / (n : ℝ) ^ 2) +
        1 * (18 / (n : ℝ) ^ 2) + 36 / (n : ℝ) ^ 2 ≤ 90 / (n : ℝ) ^ 2 := by
      rw [show (5 / 8 : ℝ) * (18 / (n : ℝ) ^ 2) + 1 * (18 / (n : ℝ) ^ 2) +
          1 * (18 / (n : ℝ) ^ 2) + 36 / (n : ℝ) ^ 2 = (666 / 8 : ℝ) / (n : ℝ) ^ 2 by ring]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith
  have hmul_bnd : |(1 / (n : ℝ)) * ((5 / 8 : ℝ) * (S2 - w ^ 2) + (3 / 2 - alphaW w) * (S1 - w) +
      (1 / 4 - alphaW w) * (S0 - 1) + (R1 - (5 / 4) * w ^ 2))| ≤ 2 / (n : ℝ) ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (n : ℝ))]
    calc
      (1 / (n : ℝ)) * |(5 / 8 : ℝ) * (S2 - w ^ 2) + (3 / 2 - alphaW w) * (S1 - w) +
          (1 / 4 - alphaW w) * (S0 - 1) + (R1 - (5 / 4) * w ^ 2)|
          ≤ (1 / 45 : ℝ) * (90 / (n : ℝ) ^ 2) :=
        mul_le_mul hn_inv hsub_bnd (abs_nonneg _) (by norm_num)
      _ = 2 / (n : ℝ) ^ 2 := by ring
  have htri := abs_add_le (S0 - 1)
    ((1 / (n : ℝ)) * ((5 / 8 : ℝ) * (S2 - w ^ 2) + (3 / 2 - alphaW w) * (S1 - w) +
      (1 / 4 - alphaW w) * (S0 - 1) + (R1 - (5 / 4) * w ^ 2)))
  have h18 : 18 / (n : ℝ) ^ 2 + 2 / (n : ℝ) ^ 2 ≤ 200 / (n : ℝ) ^ 2 := by
    rw [show 18 / (n : ℝ) ^ 2 + 2 / (n : ℝ) ^ 2 = (20 : ℝ) / (n : ℝ) ^ 2 by ring]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  linarith

lemma totW_approx {w : ℝ} (hw : w * Real.exp w = 1) {n : ℕ} (hn45 : 45 ≤ n) :
    |totW w n - 1| ≤ C_tot / (n : ℝ) ^ 2 := by
  let pLin : ℝ := ∑ j ∈ Finset.Icc 1 (n / 2),
    (w ^ j / ((j - 1).factorial : ℝ)) * (1 + Llin (alphaW w) j / n)
  let qLin : ℝ := ∑ j ∈ Finset.Icc 2 (n / 2),
    (5 / 4 : ℝ) * (w ^ (j + 1) / ((j - 2).factorial : ℝ)) * (1 / (n : ℝ))
  have hA := totW_partA hw hn45
  have hB := totW_partB hw hn45
  have hC := totW_partC hw hn45
  have htot_rew : totW w n - 1 =
      ((∑ j ∈ Finset.Icc 1 (n / 2), pW w n j - pLin) +
        (∑ j ∈ Finset.Icc 2 (n / 2), qW w n j - qLin)) + (pLin + qLin - 1) := by
    simp only [totW]; ring
  rw [htot_rew]
  have htri1 := abs_add_le ((∑ j ∈ Finset.Icc 1 (n / 2), pW w n j - pLin) +
    (∑ j ∈ Finset.Icc 2 (n / 2), qW w n j - qLin)) (pLin + qLin - 1)
  have htri2 := abs_add_le (∑ j ∈ Finset.Icc 1 (n / 2), pW w n j - pLin)
    (∑ j ∈ Finset.Icc 2 (n / 2), qW w n j - qLin)
  have hCtot : 500 * Real.exp 128 / (n : ℝ) ^ 2 + 1014 * Real.exp 256 / (n : ℝ) ^ 2 +
      200 / (n : ℝ) ^ 2 = C_tot / (n : ℝ) ^ 2 := by
    simp only [C_tot]; ring
  linarith

lemma dSeq_bounded {A B_ps : PowerSeries ℚ} (hsol : IsSol A B_ps)
    {w : ℝ} (hw : w * Real.exp w = 1) :
    ∃ U : ℝ, 0 < U ∧ ∀ n : ℕ, 1 ≤ n → dSeq A w n ≤ U := by
  have hw_pos : 0 < w := w_pos hw
  let K : ℝ := C_tot + C_rec
  have hK_nn : 0 ≤ K := by simp only [K, C_tot, C_rec]; positivity
  let U0 : ℝ := (Finset.Icc 1 44).sup' (by simp) (dSeq A w)
  have hU0_pos : 0 < U0 :=
    lt_of_lt_of_le (dSeq_pos hsol hw_pos le_rfl) (Finset.le_sup' (dSeq A w) (by simp))
  have h_env : ∀ n : ℕ, 1 ≤ n →
      dSeq A w n ≤ U0 * Real.exp (K * ∑ m ∈ Finset.Icc 45 n, (1 : ℝ) / (m : ℝ) ^ 2) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn1
      by_cases hn45 : n < 45
      · have hem : Finset.Icc 45 n = ∅ := by ext x; simp; omega
        rw [hem, Finset.sum_empty, mul_zero, Real.exp_zero, mul_one]
        exact Finset.le_sup' (dSeq A w) (Finset.mem_Icc.mpr ⟨hn1, by omega⟩)
      · push Not at hn45
        let U : ℝ := U0 * Real.exp (K * ∑ m ∈ Finset.Icc 45 (n - 1), (1 : ℝ) / (m : ℝ) ^ 2)
        have hU_nn : 0 ≤ U := mul_nonneg (le_of_lt hU0_pos) (le_of_lt (Real.exp_pos _))
        have hU_le : ∀ k, 1 ≤ k → k < n → dSeq A w k ≤ U := by
          intro k hk1 hkn
          have hsub : ∑ m ∈ Finset.Icc 45 k, (1 : ℝ) / (m : ℝ) ^ 2 ≤
              ∑ m ∈ Finset.Icc 45 (n - 1), (1 : ℝ) / (m : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun m hm => by simp only [Finset.mem_Icc] at hm ⊢; omega)
              (fun m _ _ => by positivity)
          have hexp : Real.exp (K * ∑ m ∈ Finset.Icc 45 k, (1 : ℝ) / (m : ℝ) ^ 2) ≤
              Real.exp (K * ∑ m ∈ Finset.Icc 45 (n - 1), (1 : ℝ) / (m : ℝ) ^ 2) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsub hK_nn)
          exact le_trans (ih k hkn hk1) (mul_le_mul_of_nonneg_left hexp (le_of_lt hU0_pos))
        have hrec := (dSeq_rec_decomp hsol hw hn45 hU_le).2
        have htot := (abs_le.mp (totW_approx hw hn45)).2
        have hmain_le : mainRec A w n ≤ totW w n * U := by
          simp only [mainRec, totW, add_mul, Finset.sum_mul]
          refine add_le_add (Finset.sum_le_sum fun j hj => ?_) (Finset.sum_le_sum fun j hj => ?_)
          · have hj' := Finset.mem_Icc.mp hj
            exact mul_le_mul_of_nonneg_left (hU_le (n - j) (by omega) (by omega))
              (le_of_lt (pW_pos hw_pos (by omega)))
          · have hj' := Finset.mem_Icc.mp hj
            exact mul_le_mul_of_nonneg_left (hU_le (n - j - 1) (by omega) (by omega))
              (le_of_lt (qW_pos hw_pos (by omega)))
        have hstep1 : dSeq A w n ≤ (1 + K / (n : ℝ) ^ 2) * U := by
          have h1 : totW w n * U ≤ (1 + C_tot / (n : ℝ) ^ 2) * U :=
            mul_le_mul_of_nonneg_right (by linarith) hU_nn
          have h2 : (1 + C_tot / (n : ℝ) ^ 2) * U + C_rec * U / (n : ℝ) ^ 2 =
              (1 + K / (n : ℝ) ^ 2) * U := by
            simp only [K]; ring
          linarith
        have hexp_step : (1 + K / (n : ℝ) ^ 2) * U ≤ Real.exp (K / (n : ℝ) ^ 2) * U :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (K / (n : ℝ) ^ 2)]) hU_nn
        have hsum_eq : ∑ m ∈ Finset.Icc 45 n, (1 : ℝ) / (m : ℝ) ^ 2 =
            ∑ m ∈ Finset.Icc 45 (n - 1), (1 : ℝ) / (m : ℝ) ^ 2 + (1 : ℝ) / (n : ℝ) ^ 2 := by
          have hn_eq : n = (n - 1) + 1 := by omega
          conv_lhs => rw [hn_eq, Finset.sum_Icc_succ_top (by omega : 45 ≤ (n - 1) + 1)]
          rw [← hn_eq]
        have hmul_eq : Real.exp (K / (n : ℝ) ^ 2) * U =
            U0 * Real.exp (K * ∑ m ∈ Finset.Icc 45 n, (1 : ℝ) / (m : ℝ) ^ 2) := by
          dsimp [U]
          rw [hsum_eq, mul_add, Real.exp_add]
          ring
        exact le_trans hstep1 (le_trans hexp_step (le_of_eq hmul_eq))
  refine ⟨U0 * Real.exp K, mul_pos hU0_pos (Real.exp_pos K), fun n hn1 => ?_⟩
  have hsum_le1 : ∑ m ∈ Finset.Icc 45 n, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 := by
    have hs := sum_inv_sq_le (a := 45) (b := n) (by omega)
    exact le_trans hs (by norm_num)
  have hexp : Real.exp (K * ∑ m ∈ Finset.Icc 45 n, (1 : ℝ) / (m : ℝ) ^ 2) ≤ Real.exp K :=
    Real.exp_le_exp.mpr (by nlinarith)
  exact le_trans (h_env n hn1) (mul_le_mul_of_nonneg_left hexp (le_of_lt hU0_pos))

lemma dSeq_pos_lower {A B_ps : PowerSeries ℚ} (hsol : IsSol A B_ps)
    {w : ℝ} (hw : w * Real.exp w = 1) :
    ∃ L : ℝ, 0 < L ∧ ∀ n : ℕ, 1 ≤ n → L ≤ dSeq A w n := by
  have hw_pos : 0 < w := w_pos hw
  have hCtot_nn : 0 ≤ C_tot := by simp only [C_tot]; positivity
  obtain ⟨U_max, _, hU_max⟩ := dSeq_bounded hsol hw
  let N1 : ℕ := max 45 (Nat.ceil (2 * C_tot) + 2)
  have hN1_45 : 45 ≤ N1 := le_max_left _ _
  have hN1_bd : ∀ n : ℕ, N1 ≤ n → C_tot / (n : ℝ) ^ 2 ≤ 1 / 2 := by
    intro n hn
    have hceil : Nat.ceil (2 * C_tot) ≤ n := le_trans (by omega : Nat.ceil (2 * C_tot) ≤ Nat.ceil (2 * C_tot) + 2)
      (le_trans (le_max_right _ _) hn)
    have h2C : 2 * C_tot ≤ n := le_trans (Nat.le_ceil (2 * C_tot)) (by exact_mod_cast hceil)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hsq : 2 * C_tot ≤ (n : ℝ) ^ 2 := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  let L0 : ℝ := (Finset.Icc 1 (N1 - 1)).inf' (by simp; omega) (dSeq A w)
  have hL0_pos : 0 < L0 :=
    (Finset.lt_inf'_iff _).mpr fun k hk => dSeq_pos hsol hw_pos (Finset.mem_Icc.mp hk).1
  have h_env : ∀ n : ℕ, 1 ≤ n →
      L0 * Real.exp (-2 * C_tot * ∑ m ∈ Finset.Icc N1 n, (1 : ℝ) / (m : ℝ) ^ 2) ≤ dSeq A w n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn1
      by_cases hnN1 : n < N1
      · have hem : Finset.Icc N1 n = ∅ := by ext x; simp; omega
        rw [hem, Finset.sum_empty, mul_zero, Real.exp_zero, mul_one]
        exact Finset.inf'_le (dSeq A w) (Finset.mem_Icc.mpr ⟨hn1, by omega⟩)
      · push Not at hnN1
        let L : ℝ := L0 * Real.exp (-2 * C_tot * ∑ m ∈ Finset.Icc N1 (n - 1), (1 : ℝ) / (m : ℝ) ^ 2)
        have hL_nn : 0 ≤ L := mul_nonneg (le_of_lt hL0_pos) (le_of_lt (Real.exp_pos _))
        have hL_le : ∀ k, 1 ≤ k → k < n → L ≤ dSeq A w k := by
          intro k hk1 hkn
          have hsub : ∑ m ∈ Finset.Icc N1 k, (1 : ℝ) / (m : ℝ) ^ 2 ≤
              ∑ m ∈ Finset.Icc N1 (n - 1), (1 : ℝ) / (m : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun m hm => by simp only [Finset.mem_Icc] at hm ⊢; omega)
              (fun m _ _ => by positivity)
          have hexp : Real.exp (-2 * C_tot * ∑ m ∈ Finset.Icc N1 (n - 1), (1 : ℝ) / (m : ℝ) ^ 2) ≤
              Real.exp (-2 * C_tot * ∑ m ∈ Finset.Icc N1 k, (1 : ℝ) / (m : ℝ) ^ 2) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hsub (by linarith))
          exact le_trans (mul_le_mul_of_nonneg_left hexp (le_of_lt hL0_pos)) (ih k hkn hk1)
        have hrec := (dSeq_rec_decomp hsol hw (by omega : 45 ≤ n) (fun k hk _ => hU_max k hk)).1
        have htot := (abs_le.mp (totW_approx hw (by omega : 45 ≤ n))).1
        have hmain_ge : totW w n * L ≤ mainRec A w n := by
          simp only [mainRec, totW, add_mul, Finset.sum_mul]
          refine add_le_add (Finset.sum_le_sum fun j hj => ?_) (Finset.sum_le_sum fun j hj => ?_)
          · have hj' := Finset.mem_Icc.mp hj
            exact mul_le_mul_of_nonneg_left (hL_le (n - j) (by omega) (by omega))
              (le_of_lt (pW_pos hw_pos (by omega)))
          · have hj' := Finset.mem_Icc.mp hj
            exact mul_le_mul_of_nonneg_left (hL_le (n - j - 1) (by omega) (by omega))
              (le_of_lt (qW_pos hw_pos (by omega)))
        have hexp_step : Real.exp (-2 * (C_tot / (n : ℝ) ^ 2)) ≤ 1 - C_tot / (n : ℝ) ^ 2 :=
          one_sub_ge_exp_neg_two (by positivity) (hN1_bd n hnN1)
        have hsum_eq : ∑ m ∈ Finset.Icc N1 n, (1 : ℝ) / (m : ℝ) ^ 2 =
            ∑ m ∈ Finset.Icc N1 (n - 1), (1 : ℝ) / (m : ℝ) ^ 2 + (1 : ℝ) / (n : ℝ) ^ 2 := by
          have hn_eq : n = (n - 1) + 1 := by omega
          conv_lhs => rw [hn_eq, Finset.sum_Icc_succ_top (by omega : N1 ≤ (n - 1) + 1)]
          rw [← hn_eq]
        have hmul_eq : L0 * Real.exp (-2 * C_tot * ∑ m ∈ Finset.Icc N1 n, (1 : ℝ) / (m : ℝ) ^ 2) =
            Real.exp (-2 * (C_tot / (n : ℝ) ^ 2)) * L := by
          dsimp [L]
          rw [hsum_eq, mul_add, Real.exp_add]
          ring_nf
        rw [hmul_eq]
        have h1 : Real.exp (-2 * (C_tot / (n : ℝ) ^ 2)) * L ≤ (1 - C_tot / (n : ℝ) ^ 2) * L :=
          mul_le_mul_of_nonneg_right hexp_step hL_nn
        have h2 : (1 - C_tot / (n : ℝ) ^ 2) * L ≤ totW w n * L :=
          mul_le_mul_of_nonneg_right (by linarith) hL_nn
        linarith
  refine ⟨L0 * Real.exp (-2 * C_tot), mul_pos hL0_pos (Real.exp_pos _), fun n hn1 => ?_⟩
  have hsum_le1 : ∑ m ∈ Finset.Icc N1 n, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 := by
    have hs := sum_inv_sq_le (a := N1) (b := n) (by omega)
    have hN1_ge2 : (1 : ℝ) ≤ ((N1 - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N1 - 1)
    exact le_trans hs (div_le_one_of_le₀ hN1_ge2 (by positivity))
  have hexp : Real.exp (-2 * C_tot) ≤
      Real.exp (-2 * C_tot * ∑ m ∈ Finset.Icc N1 n, (1 : ℝ) / (m : ℝ) ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith)
  exact le_trans (mul_le_mul_of_nonneg_left hexp (le_of_lt hL0_pos)) (h_env n hn1)

lemma pW_one_bounds {w : ℝ} (hw : w * Real.exp w = 1) {n : ℕ} (hn45 : 45 ≤ n) :
    1 / 2 ≤ pW w n 1 ∧ pW w n 1 ≤ 1 := by
  have hw_pos : 0 < w := w_pos hw
  have hw_bounds := w_bounds hw
  have hα := alphaW_bounds hw
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn45r : (45 : ℝ) ≤ n := by exact_mod_cast hn45
  have hpW1 : pW w n 1 = w * (1 + 1 / (4 * (n : ℝ))) * (1 - 1 / (n : ℝ)) ^ (alphaW w) := by
    simp [pW, Q]
    ring
  rw [hpW1]
  have h1n_pos : 0 < 1 - 1 / (n : ℝ) := by
    have : 1 / (n : ℝ) ≤ 1 / 45 := by rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
    linarith
  have h1n_le1 : 1 - 1 / (n : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (n : ℝ) := by positivity
    linarith
  constructor
  · have hpow_ge : (1 - 1 / (n : ℝ)) ^ (2 : ℝ) ≤ (1 - 1 / (n : ℝ)) ^ (alphaW w) :=
      Real.rpow_le_rpow_of_exponent_ge h1n_pos h1n_le1 (by linarith [hα.2])
    have hsq_eq : (1 - 1 / (n : ℝ)) ^ (2 : ℝ) = 1 - 2 / (n : ℝ) + (1 / (n : ℝ)) ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    have h2n : 2 / (n : ℝ) ≤ 2 / 45 := by rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
    have hrpow_ge : (43 / 45 : ℝ) ≤ (1 - 1 / (n : ℝ)) ^ (alphaW w) := by
      have : 0 ≤ (1 / (n : ℝ)) ^ 2 := by positivity
      linarith
    have h14_ge : (1 : ℝ) ≤ 1 + 1 / (4 * (n : ℝ)) := by
      have : 0 ≤ 1 / (4 * (n : ℝ)) := by positivity
      linarith
    have hw_mul : (567 / 1000 : ℝ) ≤ w * (1 + 1 / (4 * (n : ℝ))) := by
      simpa using mul_le_mul (le_of_lt hw_bounds.1) h14_ge (by norm_num) (le_of_lt hw_pos)
    calc
      (1 / 2 : ℝ) ≤ (567 / 1000 : ℝ) * (43 / 45 : ℝ) := by norm_num
      _ ≤ (w * (1 + 1 / (4 * (n : ℝ)))) * (1 - 1 / (n : ℝ)) ^ (alphaW w) :=
        mul_le_mul hw_mul hrpow_ge (by norm_num) (by positivity)
  · have hrpow_le : (1 - 1 / (n : ℝ)) ^ (alphaW w) ≤ 1 :=
      Real.rpow_le_one (le_of_lt h1n_pos) h1n_le1 (by linarith [hα.1])
    have h14_le : 1 + 1 / (4 * (n : ℝ)) ≤ 181 / 180 := by
      have : 1 / (4 * (n : ℝ)) ≤ 1 / 180 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hw_mul : w * (1 + 1 / (4 * (n : ℝ))) ≤ (568 / 1000 : ℝ) * (181 / 180 : ℝ) :=
      mul_le_mul (le_of_lt hw_bounds.2) h14_le (by positivity) (by norm_num)
    calc
      w * (1 + 1 / (4 * (n : ℝ))) * (1 - 1 / (n : ℝ)) ^ (alphaW w)
          ≤ (w * (1 + 1 / (4 * (n : ℝ)))) * 1 :=
        mul_le_mul_of_nonneg_left hrpow_le (by positivity)
      _ ≤ (568 / 1000 : ℝ) * (181 / 180 : ℝ) := by linarith
      _ ≤ 1 := by norm_num

lemma dropped_weights_le {w : ℝ} (hw : w * Real.exp w = 1) {n t : ℕ}
    (hn45 : 45 ≤ n) (ht : 7 ≤ t) :
    (∑ j ∈ Finset.Icc (t + 1) (n / 2), pW w n j) +
        (∑ j ∈ Finset.Icc t (n / 2), qW w n j) ≤
      6 * (1 / 2 : ℝ) ^ (t - 1) := by
  have hw_pos : 0 < w := w_pos hw
  have hw_bounds := w_bounds hw
  have hα := alphaW_bounds hw
  have hα0 : 0 ≤ alphaW w := by linarith [hα.1]
  have h32w : (3 / 2 : ℝ) * w ≤ 1 := by linarith [hw_bounds.2]
  have h54w : (5 / 4 : ℝ) * w ≤ 1 := by linarith [hw_bounds.2]
  have hp_sum : ∑ j ∈ Finset.Icc (t + 1) (n / 2), pW w n j ≤ (1 / 2 : ℝ) ^ (t - 1) := by
    let fP : ℕ → ℝ := fun j => (1 / 2 : ℝ) ^ (j - 1)
    have hterm : ∑ j ∈ Finset.Icc (t + 1) (n / 2), pW w n j ≤
        ∑ j ∈ Finset.Icc (t + 1) (n / 2), fP j := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' := Finset.mem_Icc.mp hj
      have hQ := Q_le_pow hα0 (by omega : 2 ≤ n) (by omega : 1 ≤ j) (by omega : 2 * j ≤ n)
      have h32w_pow : ((3 / 2 : ℝ) * w) ^ j ≤ 1 := pow_le_one₀ (by positivity) h32w
      have hfac := two_pow_le_factorial (by omega : 4 ≤ j - 1)
      dsimp [pW, fP]
      calc
        w ^ j / ((j - 1).factorial : ℝ) * Q (alphaW w) n j
            ≤ w ^ j / ((j - 1).factorial : ℝ) * (3 / 2 : ℝ) ^ j :=
          mul_le_mul_of_nonneg_left hQ (by positivity)
        _ = ((3 / 2 : ℝ) * w) ^ j / ((j - 1).factorial : ℝ) := by rw [mul_pow]; ring
        _ ≤ 1 / (2 : ℝ) ^ (j - 1) := div_le_div₀ (by positivity) h32w_pow (by positivity) hfac
        _ = (1 / 2 : ℝ) ^ (j - 1) := by rw [one_div, one_div, inv_pow]
    have hgeom := finite_sum_le_geom fP (t + 1) (n / 2) (1 / 2 : ℝ)
      (fun k _ => by dsimp [fP]; positivity) (by norm_num) (by norm_num) (fun k hk => by
        dsimp [fP]
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ'])
    have hfin : fP (t + 1) / (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) ^ (t - 1) := by
      dsimp [fP]
      conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ']
      ring
    linarith
  have hq_sum : ∑ j ∈ Finset.Icc t (n / 2), qW w n j ≤ 4 * (1 / 2 : ℝ) ^ (t - 1) := by
    let fQ : ℕ → ℝ := fun j => (1 / 2 : ℝ) ^ (j - 2)
    have hterm : ∑ j ∈ Finset.Icc t (n / 2), qW w n j ≤
        ∑ j ∈ Finset.Icc t (n / 2), fQ j := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' := Finset.mem_Icc.mp hj
      have hQ := Q_le_pow hα0 (by omega : 2 ≤ n) (by omega : 1 ≤ j) (by omega : 2 * j ≤ n)
      have h32w_pow : ((3 / 2 : ℝ) * w) ^ j ≤ 1 := pow_le_one₀ (by positivity) h32w
      have hnj_ge : (1 : ℝ) ≤ (n : ℝ) - j := by
        have : (j : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : j + 1 ≤ n)
        linarith
      have hinv_le : 1 / ((n : ℝ) - j) ≤ 1 := by rw [div_le_one (by linarith)]; exact hnj_ge
      have h1u_pos : 0 ≤ 1 - 1 / ((n : ℝ) - j) := by linarith
      have hrpow_le : (1 - 1 / ((n : ℝ) - j)) ^ (alphaW w) ≤ 1 :=
        Real.rpow_le_one h1u_pos (sub_le_self _ (by positivity)) hα0
      have hfac := two_pow_le_factorial (by omega : 4 ≤ j - 2)
      dsimp [qW, fQ]
      calc
        (5 / 4 : ℝ) * (w ^ (j + 1) / ((j - 2).factorial : ℝ)) * Q (alphaW w) n j *
            (1 / ((n : ℝ) - j)) * (1 - 1 / ((n : ℝ) - j)) ^ (alphaW w)
            ≤ (5 / 4 : ℝ) * (w ^ (j + 1) / ((j - 2).factorial : ℝ)) * (3 / 2 : ℝ) ^ j * 1 * 1 := by
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hQ (by positivity)) hinv_le
            (by positivity) (by positivity)) hrpow_le (by positivity) (by positivity)
        _ = ((5 / 4 : ℝ) * w) * ((3 / 2 : ℝ) * w) ^ j / ((j - 2).factorial : ℝ) := by
          rw [pow_succ' w j, mul_pow]; ring
        _ ≤ 1 / (2 : ℝ) ^ (j - 2) :=
          div_le_div₀ (by positivity) (by simpa using mul_le_mul h54w h32w_pow (by positivity) (by norm_num))
            (by positivity) hfac
        _ = (1 / 2 : ℝ) ^ (j - 2) := by rw [one_div, one_div, inv_pow]
    have hgeom := finite_sum_le_geom fQ t (n / 2) (1 / 2 : ℝ)
      (fun k _ => by dsimp [fQ]; positivity) (by norm_num) (by norm_num) (fun k hk => by
        dsimp [fQ]
        conv_lhs => rw [show k + 1 - 2 = (k - 2) + 1 by omega, pow_succ'])
    have hfin : fQ t / (1 - (1 / 2 : ℝ)) = 4 * (1 / 2 : ℝ) ^ (t - 1) := by
      dsimp [fQ]
      rw [show t - 1 = (t - 2) + 1 by omega, pow_succ']
      ring
    linarith
  have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ (t - 1) := by positivity
  linarith

private noncomputable def cCoeff (t : ℕ) : ℝ :=
  if t ≤ 6 then (1 / 2 : ℝ) ^ t
  else (1 / 64 : ℝ) * (1 - ∑ s ∈ Finset.Icc 7 t, 6 * (1 / 2 : ℝ) ^ (s - 1))

private lemma cCoeff_zero : cCoeff 0 = 1 := by simp [cCoeff]

private lemma cCoeff_step {t : ℕ} (ht : 6 ≤ t) :
    cCoeff (t + 1) = cCoeff t - (1 / 64 : ℝ) * (6 * (1 / 2 : ℝ) ^ t) := by
  rcases eq_or_lt_of_le ht with rfl | ht7
  · simp [cCoeff]; norm_num
  · have h1 : ¬ (t ≤ 6) := by omega
    have h2 : ¬ (t + 1 ≤ 6) := by omega
    simp only [cCoeff, if_neg h1, if_neg h2]
    rw [Finset.sum_Icc_succ_top (by omega : 7 ≤ t + 1), Nat.add_sub_cancel]
    ring

private lemma cCoeff_sum_tail_le (t : ℕ) :
    ∑ s ∈ Finset.Icc 7 t, 6 * (1 / 2 : ℝ) ^ (s - 1) ≤ 3 / 16 := by
  have hgeom := finite_sum_le_geom (fun s => 6 * (1 / 2 : ℝ) ^ (s - 1)) 7 t (1 / 2 : ℝ)
    (fun k _ => by positivity) (by norm_num) (by norm_num) (fun k hk => by
      rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ']
      exact le_of_eq (by ring))
  have hval : 6 * (1 / 2 : ℝ) ^ (7 - 1) / (1 - (1 / 2 : ℝ)) = 3 / 16 := by norm_num
  linarith

private lemma cCoeff_bounds (t : ℕ) : 1 / 100 ≤ cCoeff t ∧ cCoeff t ≤ 1 := by
  by_cases ht : t ≤ 6
  · simp only [cCoeff, if_pos ht]
    constructor
    · exact le_trans (by norm_num) (pow_le_pow_of_le_one (by norm_num) (by norm_num) ht)
    · exact pow_le_one₀ (by norm_num) (by norm_num)
  · simp only [cCoeff, if_neg ht]
    have hsum_nn : 0 ≤ ∑ s ∈ Finset.Icc 7 t, 6 * (1 / 2 : ℝ) ^ (s - 1) :=
      Finset.sum_nonneg fun s _ => by positivity
    have hsum_le := cCoeff_sum_tail_le t
    constructor <;> linarith

private lemma cCoeff_antitone : Antitone cCoeff := by
  refine antitone_nat_of_succ_le fun t => ?_
  by_cases ht : 6 ≤ t
  · rw [cCoeff_step ht]
    have : 0 ≤ (1 / 64 : ℝ) * (6 * (1 / 2 : ℝ) ^ t) := by positivity
    linarith
  · have ht5 : t ≤ 5 := by omega
    have ht6 : t + 1 ≤ 6 := by omega
    simp only [cCoeff, if_pos (by omega : t ≤ 6), if_pos ht6, pow_succ']
    have : 0 ≤ (1 / 2 : ℝ) ^ t := by positivity
    linarith

private lemma cCoeff_le_inv64 {t : ℕ} (ht : 6 ≤ t) : cCoeff t ≤ 1 / 64 := by
  have h6 : cCoeff 6 = 1 / 64 := by simp [cCoeff]; norm_num
  exact le_trans (cCoeff_antitone ht) (le_of_eq h6)

private lemma dSeq_upper_prop {A B_ps : PowerSeries ℚ} (hsol : IsSol A B_ps)
    {w : ℝ} (hw : w * Real.exp w = 1)
    {U_max S Δ ε : ℝ} (hΔ : 0 ≤ Δ) (hΔ_le : Δ ≤ U_max) (hS_nn : 0 ≤ S) (hS_le : S ≤ U_max)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hU_bd : ∀ m, 1 ≤ m → dSeq A w m ≤ U_max)
    {N₀ k₀ : ℕ} (hN0 : 45 ≤ N₀) (hk0 : 2 * N₀ + 10 ≤ k₀)
    (h_bd : ∀ m, N₀ ≤ m → dSeq A w m ≤ S + ε)
    (hK_err : (C_tot * (2 * U_max + 2) + C_rec * U_max) / (N₀ : ℝ) ≤ ε)
    (h_base : dSeq A w k₀ ≤ S + ε - Δ) :
    ∀ t : ℕ, dSeq A w (k₀ + t) ≤ S + ε - cCoeff t * Δ +
      (C_tot * (2 * U_max + 2) + C_rec * U_max) *
        ∑ r ∈ Finset.Icc (k₀ + 1) (k₀ + t), (1 : ℝ) / (r : ℝ) ^ 2 := by
  have hw_pos : 0 < w := w_pos hw
  have hCtot_nn : 0 ≤ C_tot := by simp only [C_tot]; positivity
  let K_err : ℝ := C_tot * (2 * U_max + 2) + C_rec * U_max
  have hU_nn : 0 ≤ U_max := le_trans (le_of_lt (dSeq_pos hsol hw_pos le_rfl)) (hU_bd 1 le_rfl)
  have hK_nn : 0 ≤ K_err := by simp only [K_err, C_rec]; positivity
  let errSum : ℕ → ℝ := fun m => K_err * ∑ r ∈ Finset.Icc (k₀ + 1) m, (1 : ℝ) / (r : ℝ) ^ 2
  have herr_mono : Monotone errSum := fun a b hab =>
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (fun r hr => by simp only [Finset.mem_Icc] at hr ⊢; omega)
      (fun r _ _ => by positivity)) hK_nn
  have herr_le1 : ∀ m, errSum m ≤ 1 := fun m => by
    have hs := sum_inv_sq_le (a := k₀ + 1) (b := m) (by omega)
    have hk0_ge : (N₀ : ℝ) ≤ k₀ := by exact_mod_cast (by omega : N₀ ≤ k₀)
    have hN0_pos : (0 : ℝ) < N₀ := by positivity
    have h1 : ∑ r ∈ Finset.Icc (k₀ + 1) m, (1 : ℝ) / (r : ℝ) ^ 2 ≤ 1 / (N₀ : ℝ) := by
      rw [Nat.add_sub_cancel] at hs
      exact le_trans hs (div_le_div_of_nonneg_left (by norm_num) hN0_pos hk0_ge)
    calc
      errSum m ≤ K_err * (1 / (N₀ : ℝ)) := mul_le_mul_of_nonneg_left h1 hK_nn
      _ = K_err / (N₀ : ℝ) := by ring
      _ ≤ ε := hK_err
      _ ≤ 1 := hε1
  have herr_nn : ∀ m, 0 ≤ errSum m := fun m =>
    mul_nonneg hK_nn (Finset.sum_nonneg fun _ _ => by positivity)
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rcases eq_or_ne t 0 with rfl | ht0
    · have hem : Finset.Icc (k₀ + 1) (k₀ + 0) = ∅ := by ext x; simp
      simpa [cCoeff_zero, hem] using h_base
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      set n := k₀ + (s + 1)
      have hn45 : 45 ≤ n := by omega
      have hn_sub_N0 : ∀ j ∈ Finset.Icc 1 (n / 2), N₀ ≤ n - j ∧ N₀ ≤ n - j - 1 := by
        intro j hj; have hj' := Finset.mem_Icc.mp hj; omega
      have hrec := (dSeq_rec_decomp hsol hw hn45 (fun k hk _ => hU_bd k hk)).2
      have htot := abs_le.mp (totW_approx hw hn45)
      have htot_le : totW w n ≤ 1 + C_tot / (n : ℝ) ^ 2 := by linarith [htot.2]
      have hSE_nn : 0 ≤ S + ε := by linarith
      have herr_succ : errSum n = errSum (n - 1) + K_err / (n : ℝ) ^ 2 := by
        dsimp [errSum]
        have hn_eq : n = (n - 1) + 1 := by omega
        conv_lhs => rw [hn_eq, Finset.sum_Icc_succ_top (by omega : k₀ + 1 ≤ (n - 1) + 1)]
        rw [← hn_eq]; ring
      change dSeq A w n ≤ S + ε - cCoeff (s + 1) * Δ + errSum n
      by_cases hs6 : s ≤ 5
      · have hp1 := pW_one_bounds hw hn45
        have hmain_split :
            mainRec A w n ≤ totW w n * (S + ε) + pW w n 1 * (-cCoeff s * Δ + errSum (n - 1)) := by
          have hpsplit :
              ∑ j ∈ Finset.Icc 1 (n / 2), pW w n j * dSeq A w (n - j) =
                pW w n 1 * dSeq A w (n - 1) +
                ∑ j ∈ Finset.Icc 2 (n / 2), pW w n j * dSeq A w (n - j) := by
            rw [sum_Icc_split _ (by omega : 1 ≤ 2) (by omega : 1 ≤ 2) (by omega : 2 ≤ n / 2 + 1),
              show 2 - 1 = 1 by rfl, Finset.Icc_self, Finset.sum_singleton]
          have h_ih1 : dSeq A w (n - 1) ≤ S + ε - cCoeff s * Δ + errSum (n - 1) := by
            simpa [n, errSum, K_err] using ih s (by omega)
          have h_p1 : pW w n 1 * dSeq A w (n - 1) ≤
              pW w n 1 * (S + ε) + pW w n 1 * (-cCoeff s * Δ + errSum (n - 1)) := by
            have := mul_le_mul_of_nonneg_left h_ih1 (le_of_lt (pW_pos hw_pos (by omega : 1 < n)))
            linarith
          have h_prest : ∑ j ∈ Finset.Icc 2 (n / 2), pW w n j * dSeq A w (n - j) ≤
              ∑ j ∈ Finset.Icc 2 (n / 2), pW w n j * (S + ε) :=
            Finset.sum_le_sum fun j hj => by
              have hj' := Finset.mem_Icc.mp hj
              exact mul_le_mul_of_nonneg_left
                (h_bd (n - j) (hn_sub_N0 j (Finset.mem_Icc.mpr ⟨by omega, hj'.2⟩)).1)
                (le_of_lt (pW_pos hw_pos (by omega)))
          have h_qrest : ∑ j ∈ Finset.Icc 2 (n / 2), qW w n j * dSeq A w (n - j - 1) ≤
              ∑ j ∈ Finset.Icc 2 (n / 2), qW w n j * (S + ε) :=
            Finset.sum_le_sum fun j hj => by
              have hj' := Finset.mem_Icc.mp hj
              exact mul_le_mul_of_nonneg_left
                (h_bd (n - j - 1) (hn_sub_N0 j (Finset.mem_Icc.mpr ⟨by omega, hj'.2⟩)).2)
                (le_of_lt (qW_pos hw_pos (by omega)))
          have htot_eq : totW w n * (S + ε) =
              pW w n 1 * (S + ε) +
              (∑ j ∈ Finset.Icc 2 (n / 2), pW w n j * (S + ε)) +
              (∑ j ∈ Finset.Icc 2 (n / 2), qW w n j * (S + ε)) := by
            simp only [totW, add_mul, Finset.sum_mul]
            rw [sum_Icc_split _ (by omega : 1 ≤ 2) (by omega : 1 ≤ 2) (by omega : 2 ≤ n / 2 + 1),
              show 2 - 1 = 1 by rfl, Finset.Icc_self, Finset.sum_singleton]
          dsimp [mainRec]
          linarith
        have htot_bd : totW w n * (S + ε) ≤ S + ε + C_tot * (U_max + 1) / (n : ℝ) ^ 2 := by
          have h1 : totW w n * (S + ε) ≤ (1 + C_tot / (n : ℝ) ^ 2) * (S + ε) :=
            mul_le_mul_of_nonneg_right htot_le hSE_nn
          have h2 : C_tot / (n : ℝ) ^ 2 * (S + ε) ≤ C_tot * (U_max + 1) / (n : ℝ) ^ 2 := by
            rw [show C_tot / (n : ℝ) ^ 2 * (S + ε) = (C_tot / (n : ℝ) ^ 2) * (S + ε) by ring,
              show C_tot * (U_max + 1) / (n : ℝ) ^ 2 = (C_tot / (n : ℝ) ^ 2) * (U_max + 1) by ring]
            exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hCtot_nn (by positivity))
          linarith
        have hp_coeff : pW w n 1 * (-cCoeff s * Δ + errSum (n - 1)) ≤
            -cCoeff (s + 1) * Δ + errSum (n - 1) := by
          have hc_eq : cCoeff (s + 1) = (1 / 2 : ℝ) * cCoeff s := by
            simp only [cCoeff, if_pos (by omega : s ≤ 6), if_pos (by omega : s + 1 ≤ 6), pow_succ']
          have hc_nn : 0 ≤ cCoeff s * Δ := mul_nonneg (by linarith [(cCoeff_bounds s).1]) hΔ
          have h1 : pW w n 1 * (-(cCoeff s * Δ)) ≤ (1 / 2 : ℝ) * (-(cCoeff s * Δ)) := by
            nlinarith [hp1.1]
          have h2 : pW w n 1 * errSum (n - 1) ≤ 1 * errSum (n - 1) :=
            mul_le_mul_of_nonneg_right hp1.2 (herr_nn (n - 1))
          rw [hc_eq]
          linarith [show pW w n 1 * (-cCoeff s * Δ + errSum (n - 1)) =
            pW w n 1 * (-(cCoeff s * Δ)) + pW w n 1 * errSum (n - 1) by ring]
        have hK_le : C_tot * (U_max + 1) / (n : ℝ) ^ 2 + C_rec * U_max / (n : ℝ) ^ 2 ≤
            K_err / (n : ℝ) ^ 2 := by
          rw [← add_div]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          dsimp [K_err]
          nlinarith
        rw [herr_succ]
        linarith
      · push Not at hs6
        have hs6' : 6 ≤ s := hs6
        have ht7 : 7 ≤ s + 1 := by omega
        let pCut := min (s + 1) (n / 2)
        let qCut := min s (n / 2)
        let W_good : ℝ := (∑ j ∈ Finset.Icc 1 pCut, pW w n j) + (∑ j ∈ Finset.Icc 2 qCut, qW w n j)
        let W_bad : ℝ := (∑ j ∈ Finset.Icc (s + 2) (n / 2), pW w n j) +
          (∑ j ∈ Finset.Icc (s + 1) (n / 2), qW w n j)
        have hW_split : W_good + W_bad = totW w n := by
          have hp_sp : ∑ j ∈ Finset.Icc 1 (n / 2), pW w n j =
              (∑ j ∈ Finset.Icc 1 pCut, pW w n j) + ∑ j ∈ Finset.Icc (s + 2) (n / 2), pW w n j := by
            by_cases hle : s + 1 ≤ n / 2
            · have hpC : pCut = s + 1 := min_eq_left hle
              rw [hpC, sum_Icc_split _ (by omega : 1 ≤ s + 2) (by omega : 1 ≤ s + 2) (by omega : s + 2 ≤ n / 2 + 1),
                show s + 2 - 1 = s + 1 by omega]
            · have hpC : pCut = n / 2 := min_eq_right (by omega)
              have hem : Finset.Icc (s + 2) (n / 2) = ∅ := by ext x; simp; omega
              rw [hpC, hem, Finset.sum_empty, add_zero]
          have hq_sp : ∑ j ∈ Finset.Icc 2 (n / 2), qW w n j =
              (∑ j ∈ Finset.Icc 2 qCut, qW w n j) + ∑ j ∈ Finset.Icc (s + 1) (n / 2), qW w n j := by
            by_cases hle : s ≤ n / 2
            · have hqC : qCut = s := min_eq_left hle
              rw [hqC, sum_Icc_split _ (by omega : 1 ≤ s + 1) (by omega : 2 ≤ s + 1) (by omega : s + 1 ≤ n / 2 + 1),
                show s + 1 - 1 = s by omega]
            · have hqC : qCut = n / 2 := min_eq_right (by omega)
              have hem : Finset.Icc (s + 1) (n / 2) = ∅ := by ext x; simp; omega
              rw [hqC, hem, Finset.sum_empty, add_zero]
          dsimp [W_good, W_bad, totW]
          linarith
        have hW_good_nn : 0 ≤ W_good := add_nonneg
          (Finset.sum_nonneg fun j hj => le_of_lt (pW_pos hw_pos (by have := (Finset.mem_Icc.mp hj).2; omega)))
          (Finset.sum_nonneg fun j hj => le_of_lt (qW_pos hw_pos (by have := (Finset.mem_Icc.mp hj).2; omega)))
        have hW_bad_nn : 0 ≤ W_bad := add_nonneg
          (Finset.sum_nonneg fun j hj => le_of_lt (pW_pos hw_pos (by have := (Finset.mem_Icc.mp hj).2; omega)))
          (Finset.sum_nonneg fun j hj => le_of_lt (qW_pos hw_pos (by have := (Finset.mem_Icc.mp hj).2; omega)))
        have hW_bad_le : W_bad ≤ 6 * (1 / 2 : ℝ) ^ s := by
          simpa [W_bad, Nat.add_sub_cancel] using dropped_weights_le hw hn45 (t := s + 1) ht7
        have hmain_split :
            mainRec A w n ≤ totW w n * (S + ε) + W_good * (-cCoeff s * Δ + errSum (n - 1)) := by
          have hp_good : ∑ j ∈ Finset.Icc 1 pCut, pW w n j * dSeq A w (n - j) ≤
              ∑ j ∈ Finset.Icc 1 pCut, pW w n j * (S + ε - cCoeff s * Δ + errSum (n - 1)) := by
            refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_
              (le_of_lt (pW_pos hw_pos (by have := (Finset.mem_Icc.mp hj).2; omega)))
            have hj' := Finset.mem_Icc.mp hj
            have hj_le_s1 : j ≤ s + 1 := le_trans hj'.2 (min_le_left _ _)
            have hnk : n - j = k₀ + (s + 1 - j) := by omega
            have hc_le : cCoeff s ≤ cCoeff (s + 1 - j) := cCoeff_antitone (by omega)
            have he_le : errSum (n - j) ≤ errSum (n - 1) := herr_mono (by omega)
            have hih : dSeq A w (k₀ + (s + 1 - j)) ≤ S + ε - cCoeff (s + 1 - j) * Δ + errSum (k₀ + (s + 1 - j)) :=
              ih (s + 1 - j) (by omega)
            rw [← hnk] at hih
            have hcd : cCoeff s * Δ ≤ cCoeff (s + 1 - j) * Δ := mul_le_mul_of_nonneg_right hc_le hΔ
            linarith
          have hp_bad : ∑ j ∈ Finset.Icc (s + 2) (n / 2), pW w n j * dSeq A w (n - j) ≤
              ∑ j ∈ Finset.Icc (s + 2) (n / 2), pW w n j * (S + ε) :=
            Finset.sum_le_sum fun j hj => by
              have hj' := Finset.mem_Icc.mp hj
              exact mul_le_mul_of_nonneg_left
                (h_bd (n - j) (hn_sub_N0 j (Finset.mem_Icc.mpr ⟨by omega, hj'.2⟩)).1)
                (le_of_lt (pW_pos hw_pos (by omega)))
          have hq_good : ∑ j ∈ Finset.Icc 2 qCut, qW w n j * dSeq A w (n - j - 1) ≤
              ∑ j ∈ Finset.Icc 2 qCut, qW w n j * (S + ε - cCoeff s * Δ + errSum (n - 1)) := by
            refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_
              (le_of_lt (qW_pos hw_pos (by have := (Finset.mem_Icc.mp hj).2; omega)))
            have hj' := Finset.mem_Icc.mp hj
            have hj_le_s : j ≤ s := le_trans hj'.2 (min_le_left _ _)
            have hnk : n - j - 1 = k₀ + (s - j) := by omega
            have hc_le : cCoeff s ≤ cCoeff (s - j) := cCoeff_antitone (by omega)
            have he_le : errSum (n - j - 1) ≤ errSum (n - 1) := herr_mono (by omega)
            have hih : dSeq A w (k₀ + (s - j)) ≤ S + ε - cCoeff (s - j) * Δ + errSum (k₀ + (s - j)) :=
              ih (s - j) (by omega)
            rw [← hnk] at hih
            have hcd : cCoeff s * Δ ≤ cCoeff (s - j) * Δ := mul_le_mul_of_nonneg_right hc_le hΔ
            linarith
          have hq_bad : ∑ j ∈ Finset.Icc (s + 1) (n / 2), qW w n j * dSeq A w (n - j - 1) ≤
              ∑ j ∈ Finset.Icc (s + 1) (n / 2), qW w n j * (S + ε) :=
            Finset.sum_le_sum fun j hj => by
              have hj' := Finset.mem_Icc.mp hj
              exact mul_le_mul_of_nonneg_left
                (h_bd (n - j - 1) (hn_sub_N0 j (Finset.mem_Icc.mpr ⟨by omega, hj'.2⟩)).2)
                (le_of_lt (qW_pos hw_pos (by omega)))
          have hp_sp : ∑ j ∈ Finset.Icc 1 (n / 2), pW w n j * dSeq A w (n - j) =
              (∑ j ∈ Finset.Icc 1 pCut, pW w n j * dSeq A w (n - j)) +
              ∑ j ∈ Finset.Icc (s + 2) (n / 2), pW w n j * dSeq A w (n - j) := by
            by_cases hle : s + 1 ≤ n / 2
            · have hpC : pCut = s + 1 := min_eq_left hle
              rw [hpC, sum_Icc_split _ (by omega : 1 ≤ s + 2) (by omega : 1 ≤ s + 2) (by omega : s + 2 ≤ n / 2 + 1),
                show s + 2 - 1 = s + 1 by omega]
            · have hpC : pCut = n / 2 := min_eq_right (by omega)
              have hem : Finset.Icc (s + 2) (n / 2) = ∅ := by ext x; simp; omega
              rw [hpC, hem, Finset.sum_empty, add_zero]
          have hq_sp : ∑ j ∈ Finset.Icc 2 (n / 2), qW w n j * dSeq A w (n - j - 1) =
              (∑ j ∈ Finset.Icc 2 qCut, qW w n j * dSeq A w (n - j - 1)) +
              ∑ j ∈ Finset.Icc (s + 1) (n / 2), qW w n j * dSeq A w (n - j - 1) := by
            by_cases hle : s ≤ n / 2
            · have hqC : qCut = s := min_eq_left hle
              rw [hqC, sum_Icc_split _ (by omega : 1 ≤ s + 1) (by omega : 2 ≤ s + 1) (by omega : s + 1 ≤ n / 2 + 1),
                show s + 1 - 1 = s by omega]
            · have hqC : qCut = n / 2 := min_eq_right (by omega)
              have hem : Finset.Icc (s + 1) (n / 2) = ∅ := by ext x; simp; omega
              rw [hqC, hem, Finset.sum_empty, add_zero]
          have hcomb_eq : W_good * (S + ε - cCoeff s * Δ + errSum (n - 1)) + W_bad * (S + ε) =
              totW w n * (S + ε) + W_good * (-cCoeff s * Δ + errSum (n - 1)) := by
            rw [← hW_split]; ring
          have hsum_bd :
              (∑ j ∈ Finset.Icc 1 pCut, pW w n j * dSeq A w (n - j)) +
                  ∑ j ∈ Finset.Icc (s + 2) (n / 2), pW w n j * dSeq A w (n - j) +
                  ((∑ j ∈ Finset.Icc 2 qCut, qW w n j * dSeq A w (n - j - 1)) +
                    ∑ j ∈ Finset.Icc (s + 1) (n / 2), qW w n j * dSeq A w (n - j - 1)) ≤
                W_good * (S + ε - cCoeff s * Δ + errSum (n - 1)) + W_bad * (S + ε) := by
            simp only [← Finset.sum_mul] at hp_good hp_bad hq_good hq_bad
            have hrew : W_good * (S + ε - cCoeff s * Δ + errSum (n - 1)) + W_bad * (S + ε) =
                ((∑ j ∈ Finset.Icc 1 pCut, pW w n j) * (S + ε - cCoeff s * Δ + errSum (n - 1)) +
                  (∑ j ∈ Finset.Icc 2 qCut, qW w n j) * (S + ε - cCoeff s * Δ + errSum (n - 1))) +
                ((∑ j ∈ Finset.Icc (s + 2) (n / 2), pW w n j) * (S + ε) +
                  (∑ j ∈ Finset.Icc (s + 1) (n / 2), qW w n j) * (S + ε)) := by
              dsimp [W_good, W_bad]; ring
            rw [hrew]
            linarith
          dsimp [mainRec]
          rw [hp_sp, hq_sp]
          exact le_trans hsum_bd (le_of_eq hcomb_eq)
        have htot_bd : totW w n * (S + ε) ≤ S + ε + C_tot * (U_max + 1) / (n : ℝ) ^ 2 := by
          have h1 : totW w n * (S + ε) ≤ (1 + C_tot / (n : ℝ) ^ 2) * (S + ε) :=
            mul_le_mul_of_nonneg_right htot_le hSE_nn
          have h2 : C_tot / (n : ℝ) ^ 2 * (S + ε) ≤ C_tot * (U_max + 1) / (n : ℝ) ^ 2 := by
            rw [show C_tot / (n : ℝ) ^ 2 * (S + ε) = (C_tot / (n : ℝ) ^ 2) * (S + ε) by ring,
              show C_tot * (U_max + 1) / (n : ℝ) ^ 2 = (C_tot / (n : ℝ) ^ 2) * (U_max + 1) by ring]
            exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hCtot_nn (by positivity))
          linarith
        have hW_good_le : W_good ≤ 1 + C_tot / (n : ℝ) ^ 2 := by linarith
        have hW_good_ge : 1 - C_tot / (n : ℝ) ^ 2 - 6 * (1 / 2 : ℝ) ^ s ≤ W_good := by linarith
        have herr_term : W_good * errSum (n - 1) ≤ errSum (n - 1) + C_tot / (n : ℝ) ^ 2 := by
          have h1 : W_good * errSum (n - 1) ≤ (1 + C_tot / (n : ℝ) ^ 2) * errSum (n - 1) :=
            mul_le_mul_of_nonneg_right hW_good_le (herr_nn (n - 1))
          have h2 : C_tot / (n : ℝ) ^ 2 * errSum (n - 1) ≤ C_tot / (n : ℝ) ^ 2 := by
            simpa using mul_le_mul_of_nonneg_left (herr_le1 (n - 1)) (div_nonneg hCtot_nn (by positivity))
          linarith
        have hdelta_term : W_good * (-cCoeff s * Δ) ≤
            -cCoeff (s + 1) * Δ + C_tot * U_max / (n : ℝ) ^ 2 := by
          have hc_nn : 0 ≤ cCoeff s * Δ := mul_nonneg (by linarith [(cCoeff_bounds s).1]) hΔ
          have h1 : (1 - C_tot / (n : ℝ) ^ 2 - 6 * (1 / 2 : ℝ) ^ s) * (cCoeff s * Δ) ≤
              W_good * (cCoeff s * Δ) :=
            mul_le_mul_of_nonneg_right hW_good_ge hc_nn
          have h2 : (C_tot / (n : ℝ) ^ 2) * (cCoeff s * Δ) ≤ C_tot * U_max / (n : ℝ) ^ 2 := by
            have hcd : cCoeff s * Δ ≤ U_max := by
              calc
                cCoeff s * Δ ≤ 1 * U_max := mul_le_mul (cCoeff_bounds s).2 hΔ_le hΔ (by norm_num)
                _ = U_max := one_mul _
            rw [show C_tot * U_max / (n : ℝ) ^ 2 = (C_tot / (n : ℝ) ^ 2) * U_max by ring]
            exact mul_le_mul_of_nonneg_left hcd (div_nonneg hCtot_nn (by positivity))
          have h3 : (6 * (1 / 2 : ℝ) ^ s) * (cCoeff s * Δ) ≤
              (6 * (1 / 2 : ℝ) ^ s) * ((1 / 64 : ℝ) * Δ) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (cCoeff_le_inv64 hs6') hΔ)
              (by positivity)
          have hexp_mul : (1 - C_tot / (n : ℝ) ^ 2 - 6 * (1 / 2 : ℝ) ^ s) * (cCoeff s * Δ) =
              cCoeff s * Δ - (C_tot / (n : ℝ) ^ 2) * (cCoeff s * Δ) -
                (6 * (1 / 2 : ℝ) ^ s) * (cCoeff s * Δ) := by ring
          have h4 : (6 * (1 / 2 : ℝ) ^ s) * ((1 / 64 : ℝ) * Δ) =
              (1 / 64 : ℝ) * (6 * (1 / 2 : ℝ) ^ s) * Δ := by ring
          have h5 : W_good * (-cCoeff s * Δ) = -(W_good * (cCoeff s * Δ)) := by ring
          rw [cCoeff_step hs6']
          linarith
        have hK_eq : C_tot * (U_max + 1) / (n : ℝ) ^ 2 + C_tot / (n : ℝ) ^ 2 +
            C_tot * U_max / (n : ℝ) ^ 2 + C_rec * U_max / (n : ℝ) ^ 2 = K_err / (n : ℝ) ^ 2 := by
          dsimp [K_err]; ring
        have hmul_sum : W_good * (-cCoeff s * Δ + errSum (n - 1)) =
            W_good * (-cCoeff s * Δ) + W_good * errSum (n - 1) := by ring
        rw [herr_succ]
        linarith

theorem dSeq_tendsto {A B_ps : PowerSeries ℚ} (hsol : IsSol A B_ps)
    {w : ℝ} (hw : w * Real.exp w = 1) :
    ∃ c : ℝ, 0 < c ∧ Filter.Tendsto (dSeq A w) Filter.atTop (nhds c) := by
  obtain ⟨U_max, hU_pos, hU_bd⟩ := dSeq_bounded hsol hw
  obtain ⟨L_lo, hL_pos, hL_bd⟩ := dSeq_pos_lower hsol hw
  let tailSup : ℕ → ℝ := fun N => sSup (dSeq A w '' Set.Ici (N + 1))
  let tailInf : ℕ → ℝ := fun N => sInf (dSeq A w '' Set.Ici (N + 1))
  have hne : ∀ N : ℕ, (dSeq A w '' Set.Ici (N + 1)).Nonempty := fun N =>
    ⟨dSeq A w (N + 1), N + 1, Set.mem_Ici.mpr le_rfl, rfl⟩
  have hbddAbove : ∀ N : ℕ, BddAbove (dSeq A w '' Set.Ici (N + 1)) := fun N =>
    ⟨U_max, fun x ⟨m, hm, hx⟩ => hx ▸ hU_bd m (by have := Set.mem_Ici.mp hm; omega)⟩
  have hbddBelow : ∀ N : ℕ, BddBelow (dSeq A w '' Set.Ici (N + 1)) := fun N =>
    ⟨L_lo, fun x ⟨m, hm, hx⟩ => hx ▸ hL_bd m (by have := Set.mem_Ici.mp hm; omega)⟩
  have hSup_anti : Antitone tailSup := fun a b hab =>
    csSup_le_csSup (hbddAbove a) (hne b)
      (Set.image_mono (Set.Ici_subset_Ici.mpr (by omega)))
  have hInf_mono : Monotone tailInf := fun a b hab =>
    csInf_le_csInf (hbddBelow a) (hne b)
      (Set.image_mono (Set.Ici_subset_Ici.mpr (by omega)))
  have hSup_ge : ∀ N : ℕ, L_lo ≤ tailSup N := fun N =>
    le_csSup (hbddAbove N) ⟨N + 1, Set.mem_Ici.mpr le_rfl, rfl⟩ |>.trans' (hL_bd (N + 1) (by omega))
  have hInf_le : ∀ N : ℕ, tailInf N ≤ U_max := fun N =>
    csInf_le (hbddBelow N) ⟨N + 1, Set.mem_Ici.mpr le_rfl, rfl⟩ |>.trans (hU_bd (N + 1) (by omega))
  let S : ℝ := ⨅ N : ℕ, tailSup N
  let I : ℝ := ⨆ N : ℕ, tailInf N
  have hSup_tend : Filter.Tendsto tailSup Filter.atTop (nhds S) :=
    tendsto_atTop_ciInf hSup_anti ⟨L_lo, fun x ⟨N, hN⟩ => hN ▸ hSup_ge N⟩
  have hInf_tend : Filter.Tendsto tailInf Filter.atTop (nhds I) :=
    tendsto_atTop_ciSup hInf_mono ⟨U_max, fun x ⟨N, hN⟩ => hN ▸ hInf_le N⟩
  have hS_le_U : S ≤ U_max :=
    ciInf_le ⟨L_lo, fun x ⟨N, hN⟩ => hN ▸ hSup_ge N⟩ 0 |>.trans
      (csSup_le (hne 0) fun x ⟨m, hm, hx⟩ => hx ▸ hU_bd m (by have := Set.mem_Ici.mp hm; omega))
  have hL_le_I : L_lo ≤ I :=
    (le_csInf (hne 0) fun x ⟨m, hm, hx⟩ => hx ▸ hL_bd m (by have := Set.mem_Ici.mp hm; omega)).trans
      (le_ciSup ⟨U_max, fun x ⟨N, hN⟩ => hN ▸ hInf_le N⟩ 0)
  have hI_le_S : I ≤ S := by
    refine ciSup_le fun N₁ => le_ciInf fun N₂ => ?_
    let m := max N₁ N₂ + 1
    have h1 : tailInf N₁ ≤ dSeq A w m :=
      csInf_le (hbddBelow N₁) ⟨m, Set.mem_Ici.mpr (by omega), rfl⟩
    have h2 : dSeq A w m ≤ tailSup N₂ :=
      le_csSup (hbddAbove N₂) ⟨m, Set.mem_Ici.mpr (by omega), rfl⟩
    exact le_trans h1 h2
  let Δ : ℝ := S - I
  have hΔ_nn : 0 ≤ Δ := by linarith
  have hΔ_le_U : Δ ≤ U_max := by linarith
  have hΔ_eps : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → Δ ≤ 200 * ε := by
    intro ε hε0 hε1
    have h_ev : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → tailSup N < S + ε := by
      rw [Metric.tendsto_atTop] at hSup_tend
      obtain ⟨N₁, hN₁⟩ := hSup_tend ε hε0
      exact ⟨N₁, fun N hN => by have := (abs_lt.mp (hN₁ N hN)).2; linarith⟩
    obtain ⟨N₁, hN₁⟩ := h_ev
    let K_err : ℝ := C_tot * (2 * U_max + 2) + C_rec * U_max
    have hK_nn : 0 ≤ K_err := by simp only [K_err, C_tot, C_rec]; positivity
    let N₀ : ℕ := max (max 45 (N₁ + 1)) (Nat.ceil (K_err / ε) + 2)
    have hN0_45 : 45 ≤ N₀ := le_trans (le_max_left _ _) (le_max_left _ _)
    have hN0_N1 : N₁ + 1 ≤ N₀ := le_trans (le_max_right _ _) (le_max_left _ _)
    have h_bd : ∀ m, N₀ ≤ m → dSeq A w m ≤ S + ε := by
      intro m hm
      have h1 : dSeq A w m ≤ tailSup N₁ :=
        le_csSup (hbddAbove N₁) ⟨m, Set.mem_Ici.mpr (by omega), rfl⟩
      exact le_trans h1 (le_of_lt (hN₁ N₁ le_rfl))
    have hK_err : K_err / (N₀ : ℝ) ≤ ε := by
      have hceil : Nat.ceil (K_err / ε) ≤ N₀ :=
        le_trans (by omega : Nat.ceil (K_err / ε) ≤ Nat.ceil (K_err / ε) + 2) (le_max_right _ _)
      have h1 : K_err / ε ≤ (N₀ : ℝ) :=
        le_trans (Nat.le_ceil (K_err / ε)) (by exact_mod_cast hceil)
      have hN0_pos : (0 : ℝ) < N₀ := by exact_mod_cast (by omega : 0 < N₀)
      rwa [div_le_iff₀ hN0_pos, ← div_le_iff₀' hε0]
    let M_start : ℕ := 2 * N₀ + 10
    have hInf_lt : tailInf (M_start - 1) < I + ε :=
      lt_of_le_of_lt (le_ciSup ⟨U_max, fun x ⟨N, hN⟩ => hN ▸ hInf_le N⟩ (M_start - 1))
        (by linarith)
    obtain ⟨y, ⟨k₀, hk0_mem, rfl⟩, hy_lt⟩ := (csInf_lt_iff (hbddBelow (M_start - 1)) (hne (M_start - 1))).mp hInf_lt
    have hk0_ge : 2 * N₀ + 10 ≤ k₀ := by
      have := Set.mem_Ici.mp hk0_mem
      omega
    have h_base : dSeq A w k₀ ≤ S + ε - Δ := by
      dsimp [Δ]; linarith
    have hS_nn : 0 ≤ S := le_trans (le_of_lt hL_pos) (le_trans hL_le_I hI_le_S)
    have h_prop := dSeq_upper_prop hsol hw hΔ_nn hΔ_le_U hS_nn hS_le_U hε0 hε1 hU_bd hN0_45 hk0_ge
      h_bd hK_err h_base
    have h_all : ∀ m : ℕ, k₀ ≤ m → dSeq A w m ≤ S - (1 / 100 : ℝ) * Δ + 2 * ε := by
      intro m hm
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
      have hp := h_prop t
      have hc := (cCoeff_bounds t).1
      have hsum_le : K_err * ∑ r ∈ Finset.Icc (k₀ + 1) (k₀ + t), (1 : ℝ) / (r : ℝ) ^ 2 ≤ ε := by
        have hs := sum_inv_sq_le (a := k₀ + 1) (b := k₀ + t) (by omega)
        have hk0_N0 : (N₀ : ℝ) ≤ k₀ := by exact_mod_cast (by omega : N₀ ≤ k₀)
        have hN0_pos : (0 : ℝ) < N₀ := by positivity
        rw [Nat.add_sub_cancel] at hs
        have h1 : ∑ r ∈ Finset.Icc (k₀ + 1) (k₀ + t), (1 : ℝ) / (r : ℝ) ^ 2 ≤ 1 / (N₀ : ℝ) :=
          le_trans hs (div_le_div_of_nonneg_left (by norm_num) hN0_pos hk0_N0)
        calc
          K_err * ∑ r ∈ Finset.Icc (k₀ + 1) (k₀ + t), (1 : ℝ) / (r : ℝ) ^ 2
              ≤ K_err * (1 / (N₀ : ℝ)) := mul_le_mul_of_nonneg_left h1 hK_nn
          _ = K_err / (N₀ : ℝ) := by ring
          _ ≤ ε := hK_err
      nlinarith
    have hSup_le : tailSup (k₀ - 1) ≤ S - (1 / 100 : ℝ) * Δ + 2 * ε :=
      csSup_le (hne (k₀ - 1)) fun x ⟨m, hm, hx⟩ =>
        hx ▸ h_all m (by have := Set.mem_Ici.mp hm; omega)
    have hS_le : S ≤ tailSup (k₀ - 1) :=
      ciInf_le ⟨L_lo, fun x ⟨N, hN⟩ => hN ▸ hSup_ge N⟩ (k₀ - 1)
    linarith
  have hΔ_zero : Δ = 0 := by
    by_contra hne0
    have hΔ_pos : 0 < Δ := lt_of_le_of_ne hΔ_nn (Ne.symm hne0)
    have h1 := hΔ_eps (min (Δ / 400) 1) (lt_min (by linarith) one_pos) (min_le_right _ _)
    have h2 : min (Δ / 400) 1 ≤ Δ / 400 := min_le_left _ _
    linarith
  have hSI : S = I := by dsimp [Δ] at hΔ_zero; linarith
  have h_shift : Filter.Tendsto (fun N : ℕ => dSeq A w (N + 1)) Filter.atTop (nhds I) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hInf_tend (hSI ▸ hSup_tend) ?_ ?_
    · intro N; exact csInf_le (hbddBelow N) ⟨N + 1, Set.mem_Ici.mpr le_rfl, rfl⟩
    · intro N; exact le_csSup (hbddAbove N) ⟨N + 1, Set.mem_Ici.mpr le_rfl, rfl⟩
  exact ⟨I, lt_of_lt_of_le hL_pos hL_le_I, (Filter.tendsto_add_atTop_iff_nat 1).mp h_shift⟩

end StageB

end OMA.S_oeis_a361551

theorem OMA.solution : type_of% @OMA.S_oeis_a361551.main := by
  refine ⟨OMA.S_oeis_a361551.exists_isSol, ?_⟩
  intro A B hsol w hw
  obtain ⟨c, hc_pos, htend⟩ := OMA.S_oeis_a361551.dSeq_tendsto hsol hw
  refine ⟨c, ?_⟩
  have hnz : ∀ᶠ n : ℕ in Filter.atTop,
      c * (n.factorial : ℝ) *
        (n : ℝ) ^ ((3 * w + 1 + 1 / (1 + w)) * 5 / (2 * 4) - 1) * (4 / w) ^ n ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hpos : 0 < c * OMA.S_oeis_a361551.M w n :=
      mul_pos hc_pos (OMA.S_oeis_a361551.M_pos (OMA.S_oeis_a361551.w_pos hw) hn)
    have heq : c * (n.factorial : ℝ) *
        (n : ℝ) ^ ((3 * w + 1 + 1 / (1 + w)) * 5 / (2 * 4) - 1) * (4 / w) ^ n =
        c * OMA.S_oeis_a361551.M w n := by
      simp only [OMA.S_oeis_a361551.M, OMA.S_oeis_a361551.alphaW]; ring
    linarith
  rw [Asymptotics.isEquivalent_iff_tendsto_one hnz]
  have hdiv : Filter.Tendsto (fun n : ℕ => OMA.S_oeis_a361551.dSeq A w n / c) Filter.atTop (nhds 1) := by
    simpa [div_self (ne_of_gt hc_pos)] using htend.div_const c
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n _
  simp only [OMA.S_oeis_a361551.dSeq, OMA.S_oeis_a361551.aSeq, OMA.S_oeis_a361551.M,
    OMA.S_oeis_a361551.alphaW, Pi.div_apply]
  ring
