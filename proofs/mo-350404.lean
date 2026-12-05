import OMAStatements.S_mo_350404
import Mathlib

namespace MO350404Proof

abbrev R (k : Type*) [Field k] := MvPowerSeries (Fin 2) k

abbrev K (k : Type*) [Field k] := FractionRing (R k)

noncomputable def X {k : Type*} [Field k] : R k := MvPowerSeries.X 0

noncomputable def Y {k : Type*} [Field k] : R k := MvPowerSeries.X 1

noncomputable def exp (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

@[simp]
lemma exp_apply_zero (a b : ℕ) : exp a b 0 = a := by
  simp [exp]

@[simp]
lemma exp_apply_one (a b : ℕ) : exp a b 1 = b := by
  simp [exp]

lemma eq_exp (d : Fin 2 →₀ ℕ) : d = exp (d 0) (d 1) := by
  ext i
  fin_cases i <;> simp [exp]

lemma degree_exp (a b : ℕ) : Finsupp.degree (exp a b) = a + b := by
  simp [exp, map_add, Finsupp.degree_single]

lemma exp_le_iff (a₁ b₁ a₂ b₂ : ℕ) :
    exp a₁ b₁ ≤ exp a₂ b₂ ↔ a₁ ≤ a₂ ∧ b₁ ≤ b₂ := by
  simp [Finsupp.le_def, Fin.forall_fin_two]

lemma exp_sub (a₁ b₁ a₂ b₂ : ℕ) :
    exp a₁ b₁ - exp a₂ b₂ = exp (a₁ - a₂) (b₁ - b₂) := by
  ext i
  fin_cases i <;> simp [exp]

lemma X_pow_eq {k : Type*} [Field k] (a : ℕ) :
    (X (k := k)) ^ a = MvPowerSeries.monomial (Finsupp.single 0 a) 1 := by
  induction a with
  | zero =>
    simp [MvPowerSeries.monomial_zero_eq_C]
  | succ n ih =>
    rw [pow_succ, ih, X, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, one_mul,
      ← Finsupp.single_add]

lemma Y_pow_eq {k : Type*} [Field k] (b : ℕ) :
    (Y (k := k)) ^ b = MvPowerSeries.monomial (Finsupp.single 1 b) 1 := by
  induction b with
  | zero =>
    simp [MvPowerSeries.monomial_zero_eq_C]
  | succ n ih =>
    rw [pow_succ, ih, Y, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, one_mul,
      ← Finsupp.single_add]

lemma X_pow_mul_Y_pow_eq {k : Type*} [Field k] (a b : ℕ) :
    (X (k := k)) ^ a * (Y (k := k)) ^ b = MvPowerSeries.monomial (exp a b) 1 := by
  rw [X_pow_eq, Y_pow_eq, MvPowerSeries.monomial_mul_monomial, one_mul]
  rfl

lemma order_X_pow {k : Type*} [Field k] (a : ℕ) :
    ((X (k := k)) ^ a).order = a := by
  rw [X_pow_eq, MvPowerSeries.order_monomial_of_ne_zero one_ne_zero, Finsupp.degree_single]

lemma order_Y_pow {k : Type*} [Field k] (b : ℕ) :
    ((Y (k := k)) ^ b).order = b := by
  rw [Y_pow_eq, MvPowerSeries.order_monomial_of_ne_zero one_ne_zero, Finsupp.degree_single]

lemma X_pow_ne_zero {k : Type*} [Field k] (a : ℕ) : (X (k := k)) ^ a ≠ 0 := by
  intro h
  have hord := order_X_pow (k := k) a
  rw [h, MvPowerSeries.order_zero] at hord
  exact ENat.top_ne_natCast a hord

lemma Y_pow_ne_zero {k : Type*} [Field k] (b : ℕ) : (Y (k := k)) ^ b ≠ 0 := by
  intro h
  have hord := order_Y_pow (k := k) b
  rw [h, MvPowerSeries.order_zero] at hord
  exact ENat.top_ne_natCast b hord

lemma coeff_mul_X_pow_mul_Y_pow {k : Type*} [Field k] (G : R k) (a b c d : ℕ) :
    MvPowerSeries.coeff (exp c d) (G * ((X (k := k)) ^ a * (Y (k := k)) ^ b)) =
      if a ≤ c ∧ b ≤ d then MvPowerSeries.coeff (exp (c - a) (d - b)) G else 0 := by
  classical
  simp [X_pow_mul_Y_pow_eq, MvPowerSeries.coeff_mul_monomial, exp_le_iff, exp_sub]

lemma coeff_Y_pow_mul_eq_zero {k : Type*} [Field k] (F : R k) (b c d : ℕ) (h : d < b) :
    MvPowerSeries.coeff (exp c d) ((Y (k := k)) ^ b * F) = 0 := by
  classical
  rw [Y_pow_eq, MvPowerSeries.coeff_monomial_mul, if_neg]
  intro hle
  have h1 := hle 1
  simp [exp] at h1
  omega

lemma fracVal_mk_zero {k : Type*} [Field k] (G : nonZeroDivisors (R k)) :
    OMA.S_mo_350404.fracVal (Localization.mk 0 G) = ⊤ := by
  classical
  change (if (0 : R k) = 0 then (⊤ : WithTop ℤ)
    else ((((0 : R k).order.toNat : ℤ) - (G.1.order.toNat : ℤ)) : ℤ)) = ⊤
  simp

lemma fracVal_mk_of_ne_zero {k : Type*} [Field k] {F : R k} (hF : F ≠ 0)
    (G : nonZeroDivisors (R k)) :
    OMA.S_mo_350404.fracVal (Localization.mk F G) =
      ((((F.order.toNat : ℤ) - (G.1.order.toNat : ℤ)) : ℤ) : WithTop ℤ) := by
  classical
  change (if F = 0 then (⊤ : WithTop ℤ)
    else (((F.order.toNat : ℤ) - (G.1.order.toNat : ℤ)) : ℤ)) = _
  simp [hF]

lemma div_eq_mk {k : Type*} [Field k] (F G : R k) (hG : G ≠ 0) :
    algebraMap (R k) (K k) F / algebraMap (R k) (K k) G =
      Localization.mk F ⟨G, mem_nonZeroDivisors_of_ne_zero hG⟩ := by
  rw [div_eq_mul_inv]
  symm
  rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one]
  congr 1
  have hG' : algebraMap (R k) (K k) G ≠ 0 := by
    intro h0
    exact hG (IsFractionRing.injective (R k) (K k) (by simpa using h0))
  apply mul_left_cancel₀ hG'
  rw [mul_inv_cancel₀ hG', ← IsLocalization.mk'_eq_mul_mk'_one]
  exact IsLocalization.mk'_self _ _

lemma fracVal_div_of_ne_zero {k : Type*} [Field k] {F G : R k} (hF : F ≠ 0) (hG : G ≠ 0) :
    OMA.S_mo_350404.fracVal (algebraMap (R k) (K k) F / algebraMap (R k) (K k) G) =
      ((((F.order.toNat : ℤ) - (G.order.toNat : ℤ)) : ℤ) : WithTop ℤ) := by
  rw [div_eq_mk F G hG, fracVal_mk_of_ne_zero hF]

lemma fracVal_zero {k : Type*} [Field k] :
    OMA.S_mo_350404.fracVal (0 : K k) = ⊤ := by
  have h0 : (0 : K k) = Localization.mk 0 1 := by
    rw [Localization.mk_zero]
  rw [h0, fracVal_mk_zero]

lemma fracVal_neg {k : Type*} [Field k] (x : K k) :
    OMA.S_mo_350404.fracVal (-x) = OMA.S_mo_350404.fracVal x := by
  refine Localization.induction_on x ?_
  rintro ⟨F, G⟩
  rw [Localization.neg_mk]
  by_cases hF : F = 0
  · subst hF
    rw [neg_zero, fracVal_mk_zero]
  · have hneg : -F ≠ 0 := neg_ne_zero.mpr hF
    rw [fracVal_mk_of_ne_zero hneg, fracVal_mk_of_ne_zero hF, MvPowerSeries.order_neg]

lemma order_toNat_mul {k : Type*} [Field k] {A B : R k} (hA : A ≠ 0) (hB : B ≠ 0) :
    (A * B).order.toNat = A.order.toNat + B.order.toNat := by
  have h1 : (A.order.toNat : ℕ∞) = A.order := MvPowerSeries.ne_zero_iff_order_finite.mp hA
  have h2 : (B.order.toNat : ℕ∞) = B.order := MvPowerSeries.ne_zero_iff_order_finite.mp hB
  have h3 : ((A * B).order.toNat : ℕ∞) = (A * B).order :=
    MvPowerSeries.ne_zero_iff_order_finite.mp (mul_ne_zero hA hB)
  have hmul : (A * B).order = A.order + B.order := MvPowerSeries.order_mul A B
  rw [← h1, ← h2, ← h3, ← Nat.cast_add, Nat.cast_inj] at hmul
  exact hmul

lemma min_le_fracVal_add {k : Type*} [Field k] (x y : K k) :
    min (OMA.S_mo_350404.fracVal x) (OMA.S_mo_350404.fracVal y) ≤
      OMA.S_mo_350404.fracVal (x + y) := by
  refine Localization.induction_on₂ x y ?_
  rintro ⟨F₁, G₁⟩ ⟨F₂, G₂⟩
  dsimp only
  rw [Localization.add_mk]
  have hG₁ : G₁.1 ≠ 0 := nonZeroDivisors.ne_zero G₁.2
  have hG₂ : G₂.1 ≠ 0 := nonZeroDivisors.ne_zero G₂.2
  by_cases hsum : G₁.1 * F₂ + G₂.1 * F₁ = 0
  · rw [hsum, fracVal_mk_zero]
    exact le_top
  · rw [fracVal_mk_of_ne_zero hsum]
    by_cases hF₁ : F₁ = 0
    · by_cases hF₂ : F₂ = 0
      · exfalso; exact hsum (by simp [hF₁, hF₂])
      · rw [hF₁, fracVal_mk_zero, fracVal_mk_of_ne_zero hF₂, min_eq_right le_top,
          WithTop.coe_le_coe]
        have h1 : G₁.1 * F₂ + G₂.1 * 0 = G₁.1 * F₂ := by simp
        rw [h1, Submonoid.coe_mul, order_toNat_mul hG₁ hF₂, order_toNat_mul hG₁ hG₂]
        omega
    · by_cases hF₂ : F₂ = 0
      · rw [hF₂, fracVal_mk_zero, fracVal_mk_of_ne_zero hF₁, min_eq_left le_top,
          WithTop.coe_le_coe]
        have h1 : G₁.1 * 0 + G₂.1 * F₁ = G₂.1 * F₁ := by simp
        rw [h1, Submonoid.coe_mul, order_toNat_mul hG₂ hF₁, order_toNat_mul hG₁ hG₂]
        omega
      · rw [fracVal_mk_of_ne_zero hF₁, fracVal_mk_of_ne_zero hF₂,
          ← WithTop.coe_min, WithTop.coe_le_coe]
        have hmin : min (G₁.1 * F₂).order (G₂.1 * F₁).order ≤ (G₁.1 * F₂ + G₂.1 * F₁).order :=
          MvPowerSeries.min_order_le_add
        have ha : ((G₁.1 * F₂).order.toNat : ℕ∞) = (G₁.1 * F₂).order :=
          MvPowerSeries.ne_zero_iff_order_finite.mp (mul_ne_zero hG₁ hF₂)
        have hb : ((G₂.1 * F₁).order.toNat : ℕ∞) = (G₂.1 * F₁).order :=
          MvPowerSeries.ne_zero_iff_order_finite.mp (mul_ne_zero hG₂ hF₁)
        have hc : ((G₁.1 * F₂ + G₂.1 * F₁).order.toNat : ℕ∞) = (G₁.1 * F₂ + G₂.1 * F₁).order :=
          MvPowerSeries.ne_zero_iff_order_finite.mp hsum
        have hmin_nat :
            min (G₁.1 * F₂).order.toNat (G₂.1 * F₁).order.toNat ≤
              (G₁.1 * F₂ + G₂.1 * F₁).order.toNat := by
          rw [← ha, ← hb, ← hc] at hmin
          rcases le_total (G₁.1 * F₂).order.toNat (G₂.1 * F₁).order.toNat with h | h
          · rw [min_eq_left h]
            rw [min_eq_left (Nat.cast_le.mpr h), Nat.cast_le] at hmin
            exact hmin
          · rw [min_eq_right h]
            rw [min_eq_right (Nat.cast_le.mpr h), Nat.cast_le] at hmin
            exact hmin
        rw [order_toNat_mul hG₁ hF₂, order_toNat_mul hG₂ hF₁] at hmin_nat
        rw [Submonoid.coe_mul, order_toNat_mul hG₁ hG₂]
        omega

lemma le_fracVal_sum {k : Type*} [Field k] {ι : Type*} (s : Finset ι) (f : ι → K k) (M : ℤ)
    (h : ∀ i ∈ s, (M : WithTop ℤ) ≤ OMA.S_mo_350404.fracVal (f i)) :
    (M : WithTop ℤ) ≤ OMA.S_mo_350404.fracVal (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp [fracVal_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine le_trans ?_ (min_le_fracVal_add (f a) (∑ i ∈ s, f i))
    exact le_min (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

noncomputable def term {k : Type*} [Field k] (j : ℕ) : K k :=
  algebraMap (R k) (K k) ((X (k := k)) ^ ((j + 1) ^ 2 + (j + 1))) /
    algebraMap (R k) (K k) ((Y (k := k)) ^ (j + 1))

noncomputable def seq {k : Type*} [Field k] (N : ℕ) : K k :=
  ∑ j ∈ Finset.range N, term (k := k) j

lemma fracVal_term {k : Type*} [Field k] (j : ℕ) :
    OMA.S_mo_350404.fracVal (term (k := k) j) = ((((j + 1) ^ 2 : ℕ) : ℤ) : WithTop ℤ) := by
  rw [term, fracVal_div_of_ne_zero (X_pow_ne_zero _) (Y_pow_ne_zero (j + 1))]
  rw [order_X_pow, order_Y_pow]
  simp only [ENat.toNat_natCast, WithTop.coe_eq_coe]
  omega

lemma isValCauchy_seq {k : Type*} [Field k] :
    OMA.S_mo_350404.IsValCauchy (seq (k := k)) := by
  intro M
  refine ⟨M.toNat, fun m n hm hn => ?_⟩
  have hle_diff : ∀ a b : ℕ, M.toNat ≤ a → a ≤ b →
      (M : WithTop ℤ) ≤ OMA.S_mo_350404.fracVal (seq (k := k) b - seq (k := k) a) := by
    intro a b ha hab
    have hdiff : seq (k := k) b - seq (k := k) a = ∑ j ∈ Finset.Ico a b, term (k := k) j := by
      rw [seq, seq, ← Finset.sum_range_add_sum_Ico (term (k := k)) hab, add_sub_cancel_left]
    rw [hdiff]
    apply le_fracVal_sum
    intro j hj
    rw [fracVal_term, WithTop.coe_le_coe]
    have haj : a ≤ j := (Finset.mem_Ico.mp hj).1
    have hsq : M.toNat ≤ (j + 1) ^ 2 := by nlinarith
    omega
  rcases le_total n m with hnm | hmn
  · exact hle_diff n m hn hnm
  · rw [← fracVal_neg, neg_sub]
    exact hle_diff m n hm hmn

lemma not_valTendsto_seq {k : Type*} [Field k] (L : K k) :
    ¬ OMA.S_mo_350404.ValTendsto (seq (k := k)) L := by
  refine Localization.induction_on L ?_
  rintro ⟨F, G⟩ hLim
  have hG : G.1 ≠ 0 := nonZeroDivisors.ne_zero G.2
  have hL_eq : Localization.mk F G = algebraMap (R k) (K k) F / algebraMap (R k) (K k) G.1 :=
    (div_eq_mk F G.1 hG).symm
  have hex_r : ∃ r : ℕ, ∃ a : ℕ, MvPowerSeries.coeff (exp a r) G.1 ≠ 0 := by
    obtain ⟨d, hd⟩ := (MvPowerSeries.ne_zero_iff_exists_coeff_ne_zero G.1).mp hG
    exact ⟨d 1, d 0, by simpa [← eq_exp d] using hd⟩
  classical
  let r : ℕ := Nat.find hex_r
  have hr_spec : ∃ a : ℕ, MvPowerSeries.coeff (exp a r) G.1 ≠ 0 := Nat.find_spec hex_r
  have hr_min : ∀ j < r, ∀ a : ℕ, MvPowerSeries.coeff (exp a j) G.1 = 0 := by
    intro j hj a
    by_contra hne
    exact Nat.find_min hex_r hj ⟨a, hne⟩
  obtain ⟨dr, hdr⟩ := hr_spec
  let m : ℕ := dr + 1
  let A : ℕ := dr + (m + r) ^ 2 + (m + r)
  obtain ⟨N₀, hN₀⟩ := hLim ((A : ℤ) + 1)
  let N : ℕ := max N₀ (m + r)
  have hN_ge_N0 : N₀ ≤ N := le_max_left _ _
  have hN_ge_mr : m + r ≤ N := le_max_right _ _
  have hVal : (((A : ℤ) + 1 : ℤ) : WithTop ℤ) ≤
      OMA.S_mo_350404.fracVal (seq (k := k) N - Localization.mk F G) :=
    hN₀ N hN_ge_N0
  let P : R k :=
    G.1 * (∑ j ∈ Finset.range N,
      (X (k := k)) ^ ((j + 1) ^ 2 + (j + 1)) * (Y (k := k)) ^ (N - (j + 1))) -
      (Y (k := k)) ^ N * F
  have hGY_ne : G.1 * (Y (k := k)) ^ N ≠ 0 := mul_ne_zero hG (Y_pow_ne_zero N)
  have halg_G : algebraMap (R k) (K k) G.1 ≠ 0 := by
    intro h0
    exact hG (IsFractionRing.injective (R k) (K k) (by simp [h0]))
  have halg_Y : ∀ b : ℕ, algebraMap (R k) (K k) ((Y (k := k)) ^ b) ≠ 0 := by
    intro b h0
    exact Y_pow_ne_zero b (IsFractionRing.injective (R k) (K k) (by simp [h0]))
  have hdiff_eq :
      seq (k := k) N - Localization.mk F G =
        algebraMap (R k) (K k) P / algebraMap (R k) (K k) (G.1 * (Y (k := k)) ^ N) := by
    have hGY_alg : algebraMap (R k) (K k) (G.1 * (Y (k := k)) ^ N) ≠ 0 := by
      rw [map_mul]
      exact mul_ne_zero halg_G (halg_Y N)
    rw [eq_div_iff hGY_alg, hL_eq, sub_mul, seq, Finset.sum_mul]
    have h1 :
        (∑ j ∈ Finset.range N, term (k := k) j) *
            algebraMap (R k) (K k) (G.1 * (Y (k := k)) ^ N) =
          algebraMap (R k) (K k) (G.1 * ∑ j ∈ Finset.range N,
            (X (k := k)) ^ ((j + 1) ^ 2 + (j + 1)) * (Y (k := k)) ^ (N - (j + 1))) := by
      rw [Finset.sum_mul, map_mul, map_mul, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjN : j + 1 ≤ N := Finset.mem_range.mp hj
      have hYsplit : (Y (k := k)) ^ N = (Y (k := k)) ^ (j + 1) * (Y (k := k)) ^ (N - (j + 1)) := by
        rw [← pow_add, Nat.add_sub_of_le hjN]
      rw [term, hYsplit, map_mul, map_mul]
      have hy : algebraMap (R k) (K k) ((Y (k := k)) ^ (j + 1)) ≠ 0 := halg_Y (j + 1)
      field_simp [hy]
    have h2 :
        (algebraMap (R k) (K k) F / algebraMap (R k) (K k) G.1) *
            algebraMap (R k) (K k) (G.1 * (Y (k := k)) ^ N) =
          algebraMap (R k) (K k) ((Y (k := k)) ^ N * F) := by
      rw [map_mul, map_mul]
      field_simp [halg_G]
    rw [← Finset.sum_mul, h1, h2, ← map_sub]
  have hcoeff_P : MvPowerSeries.coeff (exp A (N - m)) P = MvPowerSeries.coeff (exp dr r) G.1 := by
    rw [show P = (∑ j ∈ Finset.range N,
          G.1 * ((X (k := k)) ^ ((j + 1) ^ 2 + (j + 1)) * (Y (k := k)) ^ (N - (j + 1)))) -
          (Y (k := k)) ^ N * F by simp [P, Finset.mul_sum]]
    rw [map_sub, map_sum]
    have hYF : MvPowerSeries.coeff (exp A (N - m)) ((Y (k := k)) ^ N * F) = 0 := by
      apply coeff_Y_pow_mul_eq_zero
      omega
    rw [hYF, sub_zero]
    have hmem : m + r - 1 ∈ Finset.range N := by
      rw [Finset.mem_range]
      omega
    rw [Finset.sum_eq_single (m + r - 1)]
    · rw [coeff_mul_X_pow_mul_Y_pow]
      have hidx : m + r - 1 + 1 = m + r := by omega
      rw [hidx, if_pos (by omega)]
      congr 1
      have hA_sub : A - ((m + r) ^ 2 + (m + r)) = dr := by omega
      have hN_sub : (N - m) - (N - (m + r)) = r := by omega
      rw [hA_sub, hN_sub]
    · intro j hj hne
      rw [coeff_mul_X_pow_mul_Y_pow]
      split_ifs with hcond
      · have hjN : j + 1 ≤ N := Finset.mem_range.mp hj
        rcases lt_or_gt_of_ne (show j + 1 ≠ m + r by omega) with hlt | hgt
        · apply hr_min ((N - m) - (N - (j + 1)))
          omega
        · exfalso
          have hge : m + r + 1 ≤ j + 1 := hgt
          have hsq : (m + r + 1) ^ 2 + (m + r + 1) ≤ (j + 1) ^ 2 + (j + 1) := by nlinarith
          have hbig : A < (m + r + 1) ^ 2 + (m + r + 1) := by
            dsimp only [A, m]
            nlinarith
          omega
      · rfl
    · intro hnot
      exact absurd hmem hnot
  have hP_ne : P ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hcoeff_P
    exact hdr hcoeff_P.symm
  have hP_ord_le : P.order.toNat ≤ A + (N - m) := by
    have hle : P.order ≤ Finsupp.degree (exp A (N - m)) := by
      apply MvPowerSeries.order_le
      rw [hcoeff_P]
      exact hdr
    have hfin : (P.order.toNat : ℕ∞) = P.order := MvPowerSeries.ne_zero_iff_order_finite.mp hP_ne
    rw [← hfin, degree_exp, Nat.cast_le] at hle
    exact hle
  rw [hdiff_eq, fracVal_div_of_ne_zero hP_ne hGY_ne, WithTop.coe_le_coe] at hVal
  rw [order_toNat_mul hG (Y_pow_ne_zero N), order_Y_pow, ENat.toNat_natCast] at hVal
  omega

lemma not_valComplete (k : Type) [Field k] :
    ¬ (∀ s : ℕ → FractionRing (MvPowerSeries (Fin 2) k),
        OMA.S_mo_350404.IsValCauchy s → ∃ L, OMA.S_mo_350404.ValTendsto s L) := by
  intro h
  obtain ⟨L, hL⟩ := h (seq (k := k)) (isValCauchy_seq (k := k))
  exact not_valTendsto_seq L hL

end MO350404Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350404.main) := by
  intro h
  exact MO350404Proof.not_valComplete ℚ (h ℚ)
