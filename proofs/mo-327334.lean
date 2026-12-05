import OMAStatements.S_mo_327334

open Filter
open scoped Topology

private lemma finiteProduct_nonneg (m J : ℕ) : 0 ≤ OMA.S_mo_327334.finiteProduct m J := by
  unfold OMA.S_mo_327334.finiteProduct
  exact Finset.prod_nonneg (fun _ _ => sq_nonneg _)

private lemma finiteProduct_le_one (m J : ℕ) : OMA.S_mo_327334.finiteProduct m J ≤ 1 := by
  unfold OMA.S_mo_327334.finiteProduct
  exact Finset.prod_le_one (fun _ _ => sq_nonneg _) (fun _ _ => Real.cos_sq_le_one _)

private lemma finiteProduct_bddBelow (m : ℕ) :
    BddBelow (Set.range (OMA.S_mo_327334.finiteProduct m)) :=
  ⟨0, by rintro _ ⟨J, rfl⟩; exact finiteProduct_nonneg m J⟩

private lemma finiteProduct_antitone (m : ℕ) : Antitone (OMA.S_mo_327334.finiteProduct m) := by
  refine antitone_nat_of_succ_le (fun J => ?_)
  unfold OMA.S_mo_327334.finiteProduct
  rw [Finset.prod_range_succ]
  exact mul_le_of_le_one_right (Finset.prod_nonneg (fun _ _ => sq_nonneg _))
    (Real.cos_sq_le_one _)

private lemma iInf_finiteProduct_nonneg (m : ℕ) :
    0 ≤ ⨅ J : ℕ, OMA.S_mo_327334.finiteProduct m J :=
  le_ciInf (fun J => finiteProduct_nonneg m J)

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  have h : 2 * Real.pi / 3 = Real.pi / 3 + Real.pi / 3 := by ring
  rw [h, Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  nlinarith

private lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  have h : 2 * Real.pi / 3 = Real.pi / 3 + Real.pi / 3 := by ring
  rw [h, Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
  ring

private lemma cos_four_pi_div_three : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
  have h : 4 * Real.pi / 3 = 2 * Real.pi / 3 + 2 * Real.pi / 3 := by ring
  rw [h, Real.cos_add, cos_two_pi_div_three, sin_two_pi_div_three]
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  nlinarith

private lemma sin_four_pi_div_three : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
  have h : 4 * Real.pi / 3 = 2 * Real.pi / 3 + 2 * Real.pi / 3 := by ring
  rw [h, Real.sin_add, cos_two_pi_div_three, sin_two_pi_div_three]
  ring

private lemma cos_sq_sum_three (θ : ℝ) :
    Real.cos θ ^ 2 + Real.cos (θ + 2 * Real.pi / 3) ^ 2 + Real.cos (θ + 4 * Real.pi / 3) ^ 2 =
      3 / 2 := by
  rw [Real.cos_add, Real.cos_add, cos_two_pi_div_three, sin_two_pi_div_three,
    cos_four_pi_div_three, sin_four_pi_div_three]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  nlinarith

private lemma cos_sq_sum_two_ge (θ : ℝ) :
    (1 / 2 : ℝ) ≤ Real.cos θ ^ 2 + Real.cos (θ + 2 * Real.pi / 3) ^ 2 := by
  have h3 := cos_sq_sum_three θ
  have hle := Real.cos_sq_le_one (θ + 4 * Real.pi / 3)
  linarith

private lemma finiteProduct_shift_three_pow (r q K : ℕ) :
    OMA.S_mo_327334.finiteProduct (r + q * 3 ^ K) K = OMA.S_mo_327334.finiteProduct r K := by
  unfold OMA.S_mo_327334.finiteProduct
  refine Finset.prod_congr rfl (fun j hj => ?_)
  have hjK : j + 1 ≤ K := Finset.mem_range.mp hj
  have hpow : (3 : ℝ) ^ K = (3 : ℝ) ^ (j + 1) * (3 : ℝ) ^ (K - (j + 1)) := by
    rw [← pow_add, Nat.add_sub_of_le hjK]
  have hpow_ne : (3 : ℝ) ^ (j + 1) ≠ 0 := by positivity
  have harg :
      2 * ((r + q * 3 ^ K : ℕ) : ℝ) * Real.pi / (3 : ℝ) ^ (j + 1) =
        2 * (r : ℝ) * Real.pi / (3 : ℝ) ^ (j + 1) +
          ((q * 3 ^ (K - (j + 1)) : ℕ) : ℝ) * (2 * Real.pi) := by
    push_cast
    rw [hpow]
    field_simp [hpow_ne]
  rw [harg, Real.cos_periodic.nat_mul]

private lemma finiteProduct_succ_shift (r q K : ℕ) :
    OMA.S_mo_327334.finiteProduct (r + q * 3 ^ K) (K + 1) =
      OMA.S_mo_327334.finiteProduct r K *
        Real.cos (2 * (r : ℝ) * Real.pi / (3 : ℝ) ^ (K + 1) + (q : ℝ) * (2 * Real.pi / 3)) ^ 2 := by
  unfold OMA.S_mo_327334.finiteProduct
  rw [Finset.prod_range_succ]
  have hprefix :
      ∏ j ∈ Finset.range K,
        Real.cos (2 * ((r + q * 3 ^ K : ℕ) : ℝ) * Real.pi / (3 : ℝ) ^ (j + 1)) ^ 2 =
      OMA.S_mo_327334.finiteProduct r K :=
    finiteProduct_shift_three_pow r q K
  rw [hprefix]
  congr 1
  have hpow_ne : (3 : ℝ) ^ K ≠ 0 := by positivity
  have harg :
      2 * ((r + q * 3 ^ K : ℕ) : ℝ) * Real.pi / (3 : ℝ) ^ (K + 1) =
        2 * (r : ℝ) * Real.pi / (3 : ℝ) ^ (K + 1) + (q : ℝ) * (2 * Real.pi / 3) := by
    push_cast
    rw [pow_succ]
    field_simp [hpow_ne]
  rw [harg]

private lemma sum_finiteProduct_eq (k : ℕ) :
    ∑ m ∈ Finset.range (3 ^ k), OMA.S_mo_327334.finiteProduct m k = (3 / 2 : ℝ) ^ k := by
  induction k with
  | zero =>
      simp [OMA.S_mo_327334.finiteProduct]
  | succ k ih =>
      have h3 : 3 ^ (k + 1) = 3 ^ k + 3 ^ k + 3 ^ k := by ring
      rw [h3, Finset.sum_range_add, Finset.sum_range_add]
      simp_rw [← Finset.sum_add_distrib]
      have hterm : ∀ r ∈ Finset.range (3 ^ k),
          OMA.S_mo_327334.finiteProduct r (k + 1) +
            OMA.S_mo_327334.finiteProduct (3 ^ k + r) (k + 1) +
            OMA.S_mo_327334.finiteProduct (3 ^ k + 3 ^ k + r) (k + 1) =
          OMA.S_mo_327334.finiteProduct r k * (3 / 2) := by
        intro r _
        have hr0 : OMA.S_mo_327334.finiteProduct r (k + 1) =
            OMA.S_mo_327334.finiteProduct r k *
              Real.cos (2 * (r : ℝ) * Real.pi / (3 : ℝ) ^ (k + 1)) ^ 2 := by
          have hz := finiteProduct_succ_shift r 0 k
          simpa using hz
        have hr1 : OMA.S_mo_327334.finiteProduct (3 ^ k + r) (k + 1) =
            OMA.S_mo_327334.finiteProduct r k *
              Real.cos (2 * (r : ℝ) * Real.pi / (3 : ℝ) ^ (k + 1) + 2 * Real.pi / 3) ^ 2 := by
          have ho := finiteProduct_succ_shift r 1 k
          rw [add_comm r (1 * 3 ^ k), one_mul] at ho
          simpa using ho
        have hr2 : OMA.S_mo_327334.finiteProduct (3 ^ k + 3 ^ k + r) (k + 1) =
            OMA.S_mo_327334.finiteProduct r k *
              Real.cos (2 * (r : ℝ) * Real.pi / (3 : ℝ) ^ (k + 1) + 4 * Real.pi / 3) ^ 2 := by
          have ht := finiteProduct_succ_shift r 2 k
          rw [show r + 2 * 3 ^ k = 3 ^ k + 3 ^ k + r by ring] at ht
          rw [ht]
          congr 2
          push_cast
          ring
        have hcos := cos_sq_sum_three (2 * (r : ℝ) * Real.pi / (3 : ℝ) ^ (k + 1))
        rw [hr0, hr1, hr2, ← mul_add, ← mul_add, hcos]
      calc
        ∑ r ∈ Finset.range (3 ^ k),
            (OMA.S_mo_327334.finiteProduct r (k + 1) +
              OMA.S_mo_327334.finiteProduct (3 ^ k + r) (k + 1) +
              OMA.S_mo_327334.finiteProduct (3 ^ k + 3 ^ k + r) (k + 1))
            = ∑ r ∈ Finset.range (3 ^ k), OMA.S_mo_327334.finiteProduct r k * (3 / 2) :=
              Finset.sum_congr rfl hterm
        _ = (∑ r ∈ Finset.range (3 ^ k), OMA.S_mo_327334.finiteProduct r k) * (3 / 2) := by
              rw [← Finset.sum_mul]
        _ = (3 / 2 : ℝ) ^ k * (3 / 2) := by rw [ih]
        _ = (3 / 2 : ℝ) ^ (k + 1) := by rw [← pow_succ]

private lemma energy_le (k : ℕ) : OMA.S_mo_327334.energy k ≤ (3 / 2 : ℝ) ^ k := by
  unfold OMA.S_mo_327334.energy
  calc
    ∑ m ∈ Finset.range (3 ^ k), ⨅ J : ℕ, OMA.S_mo_327334.finiteProduct m J
        ≤ ∑ m ∈ Finset.range (3 ^ k), OMA.S_mo_327334.finiteProduct m k := by
          refine Finset.sum_le_sum (fun m _ => ?_)
          exact ciInf_le (finiteProduct_bddBelow m) k
    _ = (3 / 2 : ℝ) ^ k := sum_finiteProduct_eq k

private lemma one_sub_sum_le_prod (a : ℕ → ℝ) (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1)
    (M : ℕ) : 1 - ∑ i ∈ Finset.range M, a i ≤ ∏ i ∈ Finset.range M, (1 - a i) := by
  induction M with
  | zero => simp
  | succ M ih =>
      rw [Finset.sum_range_succ, Finset.prod_range_succ]
      have hS : 0 ≤ ∑ i ∈ Finset.range M, a i := Finset.sum_nonneg (fun i _ => ha0 i)
      have haM0 : 0 ≤ 1 - a M := sub_nonneg.mpr (ha1 M)
      have haM1 : 0 ≤ a M := ha0 M
      have hmul : (1 - ∑ i ∈ Finset.range M, a i) * (1 - a M) ≤
          (∏ i ∈ Finset.range M, (1 - a i)) * (1 - a M) :=
        mul_le_mul_of_nonneg_right ih haM0
      nlinarith

private lemma sum_ninth_pow_le (M : ℕ) :
    ∑ i ∈ Finset.range M, (1 / 9 : ℝ) ^ i ≤ 9 / 8 := by
  have heq : ∀ N, ∑ i ∈ Finset.range N, (1 / 9 : ℝ) ^ i = 9 / 8 * (1 - (1 / 9 : ℝ) ^ N) := by
    intro N
    induction N with
    | zero => norm_num
    | succ N ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        ring
  rw [heq M]
  have hpow : 0 ≤ (1 / 9 : ℝ) ^ M := by positivity
  linarith

private lemma sin_sq_le_sq_of_nonneg_of_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.sin x ^ 2 ≤ x ^ 2 := by
  have hsb := Real.sin_bound (show |x| ≤ 1 by rwa [abs_of_nonneg hx0])
  rw [abs_of_nonneg hx0] at hsb
  have hsin_le : Real.sin x ≤ x := by
    have h1 := (abs_le.mp hsb).2
    have hx3 : x ^ 3 ≤ x ^ 3 := le_rfl
    have hx5 : x ^ 5 ≤ x ^ 3 := by
      have hsq : x ^ 2 ≤ 1 := by nlinarith
      nlinarith [pow_nonneg hx0 3]
    nlinarith
  have hsin_nn : 0 ≤ Real.sin x :=
    Real.sin_nonneg_of_nonneg_of_le_pi hx0 (hx1.trans (by linarith [Real.two_le_pi]))
  exact pow_le_pow_left₀ hsin_nn hsin_le 2

private noncomputable def tailConst : ℝ := Real.cos (4 * Real.pi / 9) ^ 2 * (49 / 81)

private lemma tailConst_pos : 0 < tailConst := by
  unfold tailConst
  have hmem : 4 * Real.pi / 9 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [Real.pi_pos]
  have hcos : 0 < Real.cos (4 * Real.pi / 9) := Real.cos_pos_of_mem_Ioo hmem
  positivity

private lemma tailConst_le_one : tailConst ≤ 1 := by
  unfold tailConst
  have h1 : Real.cos (4 * Real.pi / 9) ^ 2 ≤ 1 := Real.cos_sq_le_one _
  have h2 : 0 ≤ Real.cos (4 * Real.pi / 9) ^ 2 := sq_nonneg _
  nlinarith

private lemma tail_prod_ge (n K M : ℕ) (hn : n < 2 * 3 ^ K) :
    tailConst ≤
      ∏ r ∈ Finset.range (M + 1),
        Real.cos (2 * (n : ℝ) * Real.pi / (3 : ℝ) ^ ((K + 1 + r) + 1)) ^ 2 := by
  rw [Finset.prod_range_succ']
  have hn_real : (n : ℝ) < 2 * (3 : ℝ) ^ K := by exact_mod_cast hn
  have hfirst :
      Real.cos (4 * Real.pi / 9) ^ 2 ≤
        Real.cos (2 * (n : ℝ) * Real.pi / (3 : ℝ) ^ (K + 1 + 0 + 1)) ^ 2 := by
    have hpow : (3 : ℝ) ^ (K + 1 + 0 + 1) = 9 * (3 : ℝ) ^ K := by
      rw [show K + 1 + 0 + 1 = K + 2 by omega, pow_add]
      norm_num
      ring
    have harg_nonneg : 0 ≤ 2 * (n : ℝ) * Real.pi / (3 : ℝ) ^ (K + 1 + 0 + 1) := by positivity
    have harg_le : 2 * (n : ℝ) * Real.pi / (3 : ℝ) ^ (K + 1 + 0 + 1) ≤ 4 * Real.pi / 9 := by
      rw [hpow]
      have hpow_pos : (0 : ℝ) < (3 : ℝ) ^ K := by positivity
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.pi_pos]
    have h4pi_le : 4 * Real.pi / 9 ≤ Real.pi := by linarith [Real.pi_pos]
    have hcos_le :
        Real.cos (4 * Real.pi / 9) ≤
          Real.cos (2 * (n : ℝ) * Real.pi / (3 : ℝ) ^ (K + 1 + 0 + 1)) :=
      Real.strictAntiOn_cos.antitoneOn ⟨harg_nonneg, harg_le.trans h4pi_le⟩
        ⟨by positivity, h4pi_le⟩ harg_le
    have h4pi_pos : 0 ≤ Real.cos (4 * Real.pi / 9) :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).le
    exact pow_le_pow_left₀ h4pi_pos hcos_le 2
  let a : ℕ → ℝ := fun r => (256 / 729 : ℝ) * (1 / 9 : ℝ) ^ r
  have ha0 : ∀ r, 0 ≤ a r := fun r => by positivity
  have ha1 : ∀ r, a r ≤ 1 := fun r => by
    have hpow : (1 / 9 : ℝ) ^ r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    dsimp [a]
    nlinarith
  have hrest_ge :
      ∏ r ∈ Finset.range M, (1 - a r) ≤
        ∏ r ∈ Finset.range M,
          Real.cos (2 * (n : ℝ) * Real.pi / (3 : ℝ) ^ (K + 1 + (r + 1) + 1)) ^ 2 := by
    refine Finset.prod_le_prod (fun r _ => sub_nonneg.mpr (ha1 r)) (fun r _ => ?_)
    set x := 2 * (n : ℝ) * Real.pi / (3 : ℝ) ^ (K + 1 + (r + 1) + 1)
    have hpow : (3 : ℝ) ^ (K + 1 + (r + 1) + 1) = 27 * (3 : ℝ) ^ K * (3 : ℝ) ^ r := by
      rw [show K + 1 + (r + 1) + 1 = K + r + 3 by omega, pow_add, pow_add]
      norm_num
      ring
    have hx0 : 0 ≤ x := by positivity
    have hx_le : x ≤ 16 / (27 * (3 : ℝ) ^ r) := by
      dsimp [x]
      rw [hpow]
      have hpow_pos : (0 : ℝ) < (3 : ℝ) ^ K := by positivity
      have hr_pos : (0 : ℝ) < (3 : ℝ) ^ r := by positivity
      have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
      have hnum : 2 * (n : ℝ) * Real.pi ≤ 16 * (3 : ℝ) ^ K := by
        have h2n : 2 * (n : ℝ) ≤ 4 * (3 : ℝ) ^ K := by linarith
        nlinarith [Real.pi_pos]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hx1 : x ≤ 1 := by
      have hr1 : (1 : ℝ) ≤ (3 : ℝ) ^ r := one_le_pow₀ (by norm_num)
      have hdiv1 : 16 / (27 * (3 : ℝ) ^ r) ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith only [hr1]
      exact hx_le.trans hdiv1
    have hsin_sq : Real.sin x ^ 2 ≤ x ^ 2 := sin_sq_le_sq_of_nonneg_of_le_one hx0 hx1
    have hx_sq : x ^ 2 ≤ a r := by
      have h1 : x ^ 2 ≤ (16 / (27 * (3 : ℝ) ^ r)) ^ 2 := pow_le_pow_left₀ hx0 hx_le 2
      have h9 : ((3 : ℝ) ^ r) ^ 2 = (9 : ℝ) ^ r := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      have h2 : (16 / (27 * (3 : ℝ) ^ r)) ^ 2 = a r := by
        dsimp [a]
        rw [div_pow, mul_pow, h9, one_div, inv_pow]
        ring
      linarith only [h1, h2]
    have hcos_sq : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by
      linarith only [Real.cos_sq_add_sin_sq x]
    linarith only [hsin_sq, hx_sq, hcos_sq]
  have hsum_le : ∑ r ∈ Finset.range M, a r ≤ 32 / 81 := by
    have hfact : ∑ r ∈ Finset.range M, a r =
        (256 / 729 : ℝ) * ∑ r ∈ Finset.range M, (1 / 9 : ℝ) ^ r := by
      dsimp [a]
      rw [← Finset.mul_sum]
    rw [hfact]
    have hs := sum_ninth_pow_le M
    linarith only [hs]
  have hprod_ge : (49 / 81 : ℝ) ≤
      ∏ r ∈ Finset.range M,
        Real.cos (2 * (n : ℝ) * Real.pi / (3 : ℝ) ^ (K + 1 + (r + 1) + 1)) ^ 2 := by
    have h1 := one_sub_sum_le_prod a ha0 ha1 M
    calc
      (49 / 81 : ℝ) ≤ 1 - ∑ r ∈ Finset.range M, a r := by linarith only [hsum_le]
      _ ≤ ∏ r ∈ Finset.range M, (1 - a r) := h1
      _ ≤ ∏ r ∈ Finset.range M,
            Real.cos (2 * (n : ℝ) * Real.pi / (3 : ℝ) ^ (K + 1 + (r + 1) + 1)) ^ 2 := hrest_ge
  unfold tailConst
  have h0b : 0 ≤ Real.cos (4 * Real.pi / 9) ^ 2 := sq_nonneg _
  rw [mul_comm (Real.cos (4 * Real.pi / 9) ^ 2) (49 / 81)]
  exact mul_le_mul hprod_ge hfirst h0b (Finset.prod_nonneg (fun _ _ => sq_nonneg _))

private lemma finiteProduct_tail_lower (n K J : ℕ) (hn : n < 2 * 3 ^ K) :
    tailConst * OMA.S_mo_327334.finiteProduct n (K + 1) ≤ OMA.S_mo_327334.finiteProduct n J := by
  by_cases hJ : J ≤ K + 1
  · have hant : OMA.S_mo_327334.finiteProduct n (K + 1) ≤ OMA.S_mo_327334.finiteProduct n J :=
      finiteProduct_antitone n hJ
    have hnonneg : 0 ≤ OMA.S_mo_327334.finiteProduct n (K + 1) :=
      finiteProduct_nonneg n (K + 1)
    calc
      tailConst * OMA.S_mo_327334.finiteProduct n (K + 1)
          ≤ 1 * OMA.S_mo_327334.finiteProduct n (K + 1) :=
            mul_le_mul_of_nonneg_right tailConst_le_one hnonneg
      _ = OMA.S_mo_327334.finiteProduct n (K + 1) := one_mul _
      _ ≤ OMA.S_mo_327334.finiteProduct n J := hant
  · push Not at hJ
    obtain ⟨M, rfl⟩ : ∃ M, J = (K + 1) + (M + 1) := ⟨J - (K + 2), by omega⟩
    have hsplit :
        OMA.S_mo_327334.finiteProduct n ((K + 1) + (M + 1)) =
          OMA.S_mo_327334.finiteProduct n (K + 1) *
            ∏ r ∈ Finset.range (M + 1),
              Real.cos (2 * (n : ℝ) * Real.pi / (3 : ℝ) ^ ((K + 1 + r) + 1)) ^ 2 := by
      unfold OMA.S_mo_327334.finiteProduct
      exact Finset.prod_range_add _ (K + 1) (M + 1)
    rw [hsplit, mul_comm tailConst]
    exact mul_le_mul_of_nonneg_left (tail_prod_ge n K M hn) (finiteProduct_nonneg n (K + 1))

private lemma iInf_finiteProduct_tail_lower (n K : ℕ) (hn : n < 2 * 3 ^ K) :
    tailConst * OMA.S_mo_327334.finiteProduct n (K + 1) ≤
      ⨅ J : ℕ, OMA.S_mo_327334.finiteProduct n J :=
  le_ciInf (fun J => finiteProduct_tail_lower n K J hn)

private noncomputable def lowerConst : ℝ := (tailConst / 2) * (2 / 3) ^ 2

private lemma lowerConst_pos : 0 < lowerConst := by
  unfold lowerConst
  have h := tailConst_pos
  positivity

private lemma lower_le_energy (K : ℕ) :
    lowerConst * (3 / 2 : ℝ) ^ (K + 2) ≤ OMA.S_mo_327334.energy (K + 2) := by
  unfold OMA.S_mo_327334.energy
  have hsub : 2 * 3 ^ K ≤ 3 ^ (K + 2) := by
    rw [pow_add]
    omega
  have hle_range :
      ∑ n ∈ Finset.range (2 * 3 ^ K), ⨅ J : ℕ, OMA.S_mo_327334.finiteProduct n J ≤
        ∑ n ∈ Finset.range (3 ^ (K + 2)), ⨅ J : ℕ, OMA.S_mo_327334.finiteProduct n J :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hsub)
      (fun n _ _ => iInf_finiteProduct_nonneg n)
  have hsplit :
      ∑ n ∈ Finset.range (2 * 3 ^ K), ⨅ J : ℕ, OMA.S_mo_327334.finiteProduct n J =
        ∑ m ∈ Finset.range (3 ^ K),
          ((⨅ J : ℕ, OMA.S_mo_327334.finiteProduct m J) +
            (⨅ J : ℕ, OMA.S_mo_327334.finiteProduct (m + 3 ^ K) J)) := by
    rw [two_mul, Finset.sum_range_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [add_comm (3 ^ K) m]
  have hpair : ∀ m ∈ Finset.range (3 ^ K),
      (tailConst / 2) * OMA.S_mo_327334.finiteProduct m K ≤
        (⨅ J : ℕ, OMA.S_mo_327334.finiteProduct m J) +
          (⨅ J : ℕ, OMA.S_mo_327334.finiteProduct (m + 3 ^ K) J) := by
    intro m hm
    have hm_lt : m < 3 ^ K := Finset.mem_range.mp hm
    have h0 : tailConst * OMA.S_mo_327334.finiteProduct m (K + 1) ≤
        ⨅ J : ℕ, OMA.S_mo_327334.finiteProduct m J :=
      iInf_finiteProduct_tail_lower m K (by omega)
    have h1 : tailConst * OMA.S_mo_327334.finiteProduct (m + 3 ^ K) (K + 1) ≤
        ⨅ J : ℕ, OMA.S_mo_327334.finiteProduct (m + 3 ^ K) J :=
      iInf_finiteProduct_tail_lower (m + 3 ^ K) K (by omega)
    have hs0 : OMA.S_mo_327334.finiteProduct m (K + 1) =
        OMA.S_mo_327334.finiteProduct m K *
          Real.cos (2 * (m : ℝ) * Real.pi / (3 : ℝ) ^ (K + 1)) ^ 2 := by
      have hz := finiteProduct_succ_shift m 0 K
      simpa using hz
    have hs1 : OMA.S_mo_327334.finiteProduct (m + 3 ^ K) (K + 1) =
        OMA.S_mo_327334.finiteProduct m K *
          Real.cos (2 * (m : ℝ) * Real.pi / (3 : ℝ) ^ (K + 1) + 2 * Real.pi / 3) ^ 2 := by
      have ho := finiteProduct_succ_shift m 1 K
      simpa using ho
    have hcos := cos_sq_sum_two_ge (2 * (m : ℝ) * Real.pi / (3 : ℝ) ^ (K + 1))
    have hprod_nn : 0 ≤ OMA.S_mo_327334.finiteProduct m K := finiteProduct_nonneg m K
    have hsum_pair :
        (1 / 2 : ℝ) * OMA.S_mo_327334.finiteProduct m K ≤
          OMA.S_mo_327334.finiteProduct m (K + 1) +
            OMA.S_mo_327334.finiteProduct (m + 3 ^ K) (K + 1) := by
      rw [hs0, hs1, ← mul_add]
      have hm := mul_le_mul_of_nonneg_left hcos hprod_nn
      linarith
    have htc_nn : 0 ≤ tailConst := tailConst_pos.le
    have hmul := mul_le_mul_of_nonneg_left hsum_pair htc_nn
    linarith
  have hsum_lower :
      (tailConst / 2) * (3 / 2 : ℝ) ^ K ≤
        ∑ m ∈ Finset.range (3 ^ K),
          ((⨅ J : ℕ, OMA.S_mo_327334.finiteProduct m J) +
            (⨅ J : ℕ, OMA.S_mo_327334.finiteProduct (m + 3 ^ K) J)) := by
    calc
      (tailConst / 2) * (3 / 2 : ℝ) ^ K
          = (tailConst / 2) * ∑ m ∈ Finset.range (3 ^ K), OMA.S_mo_327334.finiteProduct m K := by
            rw [sum_finiteProduct_eq]
      _ = ∑ m ∈ Finset.range (3 ^ K), (tailConst / 2) * OMA.S_mo_327334.finiteProduct m K := by
            rw [Finset.mul_sum]
      _ ≤ ∑ m ∈ Finset.range (3 ^ K),
            ((⨅ J : ℕ, OMA.S_mo_327334.finiteProduct m J) +
              (⨅ J : ℕ, OMA.S_mo_327334.finiteProduct (m + 3 ^ K) J)) :=
            Finset.sum_le_sum hpair
  have hconst : (tailConst / 2) * (3 / 2 : ℝ) ^ K = lowerConst * (3 / 2 : ℝ) ^ (K + 2) := by
    unfold lowerConst
    rw [pow_add]
    ring
  calc
    lowerConst * (3 / 2 : ℝ) ^ (K + 2)
        = (tailConst / 2) * (3 / 2 : ℝ) ^ K := hconst.symm
    _ ≤ ∑ m ∈ Finset.range (3 ^ K),
          ((⨅ J : ℕ, OMA.S_mo_327334.finiteProduct m J) +
            (⨅ J : ℕ, OMA.S_mo_327334.finiteProduct (m + 3 ^ K) J)) := hsum_lower
    _ = ∑ n ∈ Finset.range (2 * 3 ^ K), ⨅ J : ℕ, OMA.S_mo_327334.finiteProduct n J :=
          hsplit.symm
    _ ≤ ∑ n ∈ Finset.range (3 ^ (K + 2)), ⨅ J : ℕ, OMA.S_mo_327334.finiteProduct n J :=
          hle_range

theorem OMA.solution : type_of% @OMA.S_mo_327334.main := by
  have h_upper_tendsto : Tendsto (fun _ : ℕ => Real.log (3 / 2)) atTop (𝓝 (Real.log (3 / 2))) :=
    tendsto_const_nhds
  have h_lower_tendsto :
      Tendsto (fun k : ℕ => Real.log lowerConst / (k : ℝ) + Real.log (3 / 2))
        atTop (𝓝 (Real.log (3 / 2))) := by
    have h0 : Tendsto (fun k : ℕ => Real.log lowerConst / (k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using h0.add_const (Real.log (3 / 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lower_tendsto h_upper_tendsto ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨2, fun k hk => ?_⟩
    obtain ⟨K, rfl⟩ : ∃ K, k = K + 2 := ⟨k - 2, by omega⟩
    have hlow := lower_le_energy K
    have hc_pos : 0 < lowerConst * (3 / 2 : ℝ) ^ (K + 2) := by
      have h1 := lowerConst_pos
      positivity
    have hlog := Real.log_le_log hc_pos hlow
    have hlog_lhs :
        Real.log (lowerConst * (3 / 2 : ℝ) ^ (K + 2)) =
          Real.log lowerConst + ((K + 2 : ℕ) : ℝ) * Real.log (3 / 2) := by
      rw [Real.log_mul lowerConst_pos.ne' (by positivity), Real.log_pow]
    rw [hlog_lhs] at hlog
    have hk_pos : (0 : ℝ) < ((K + 2 : ℕ) : ℝ) := by positivity
    rw [le_div_iff₀ hk_pos]
    calc
      (Real.log lowerConst / ((K + 2 : ℕ) : ℝ) + Real.log (3 / 2)) * ((K + 2 : ℕ) : ℝ)
          = Real.log lowerConst + ((K + 2 : ℕ) : ℝ) * Real.log (3 / 2) := by
            field_simp [hk_pos.ne']
      _ ≤ Real.log (OMA.S_mo_327334.energy (K + 2)) := hlog
  · refine Filter.eventually_atTop.mpr ⟨2, fun k hk => ?_⟩
    obtain ⟨K, rfl⟩ : ∃ K, k = K + 2 := ⟨k - 2, by omega⟩
    have he_pos : 0 < OMA.S_mo_327334.energy (K + 2) := by
      have hlow := lower_le_energy K
      have hc_pos : 0 < lowerConst * (3 / 2 : ℝ) ^ (K + 2) := by
        have h1 := lowerConst_pos
        positivity
      linarith
    have hup := energy_le (K + 2)
    have hlog := Real.log_le_log he_pos hup
    rw [Real.log_pow] at hlog
    have hk_pos : (0 : ℝ) < ((K + 2 : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hk_pos]
    linarith
