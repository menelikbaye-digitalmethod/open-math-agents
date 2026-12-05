import OMAStatements.S_mo_173229
import Mathlib

namespace OMA.FourierBlocks

open Finset NumberField Height Filter

variable {K : Type*} [Field K] [NumberField K]

-- Northcott finiteness rules out height one because the powers of x are distinct.
private lemma one_lt_height {x : K} (hx : x ≠ 0)
    (ht : ∀ m : ℕ, 0 < m → x ^ m ≠ 1) : 1 < mulHeight₁ x := by
  by_contra! h
  have he := le_antisymm h (one_le_mulHeight₁ x)
  let u := Units.mk0 x hx
  have hu : ¬ IsOfFinOrder u := by
    intro h
    obtain ⟨m, hm, heq⟩ := h.exists_pow_eq_one
    exact ht m hm (by simpa [u] using congrArg Units.val heq)
  have hi : Function.Injective (fun m : ℕ ↦ x ^ m) := by
    intro a b hab
    apply (injective_pow_iff_not_isOfFinOrder.mpr hu)
    apply Units.ext
    simpa [u] using hab
  apply (Set.infinite_range_of_injective hi)
  apply (finite_setOfPred_mulHeight₁_le K 1).subset
  rintro _ ⟨m, rfl⟩
  simp [mulHeight₁_pow, he]

private lemma finite_sum_bound (v : FinitePlace K) (s : Finset ℕ)
    (a : ℕ → ℤ) (e : ℕ → ℕ) {q : K} (hq : v q ≤ 1) :
    v (∑ j ∈ s, (a j : K) * q ^ e j) ≤ 1 := by
  have hv : IsNonarchimedean v.val := v.add_le
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  obtain ⟨j, _, hj⟩ := hv.finset_image_add_of_nonempty
    (fun j ↦ (a j : K) * q ^ e j) hs
  apply hj.trans
  rw [map_mul, map_pow]
  exact mul_le_one₀ hv.apply_intCast_le_one (pow_nonneg (v.val.nonneg _) _)
    (pow_le_one₀ (v.val.nonneg _) hq)

omit [NumberField K] in
private lemma arch_bound (v : InfinitePlace K) {x : K} {n N k : ℕ} (hn : 1 ≤ n)
    {a b : ℕ → ℤ} (ha : ∀ j, ‖a j‖ ≤ (j : ℝ) ^ 20)
    (hb : ∀ j, ‖b j‖ ≤ (j : ℝ) ^ 20) {y : K}
    (hl : y = ∑ j ∈ Icc n (n ^ 2), (a j : K) * x⁻¹ ^ (j - k))
    (hr : y = ∑ j ∈ Icc n N, (b j : K) * x ^ (j + k)) :
    v y ≤ (1 + |∑' j : ℕ, (j : ℝ) ^ 20 * v x ^ j|) * (n : ℝ) ^ 42 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn42 : (1 : ℝ) ≤ (n : ℝ) ^ 42 := one_le_pow₀ hn'
  -- Below one, the positive block is bounded by a convergent series. At or
  -- above one, every inverse power in the shorter negative block is bounded by one.
  by_cases h : v x < 1
  · have hs := summable_pow_mul_geometric_of_norm_lt_one 20
      (r := v x) (by rwa [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ v x from v.val.nonneg x)])
    rw [hr]
    apply (v.val.sum_le _ _).trans
    calc
      _ ≤ ∑ j ∈ Icc n N, (j : ℝ) ^ 20 * v x ^ j := by
        apply sum_le_sum
        intro j _
        change v ((b j : K) * x ^ (j + k)) ≤ _
        rw [map_mul, map_pow, v.map_intCast, pow_add]
        exact mul_le_mul (hb j) (mul_le_of_le_one_right (pow_nonneg (v.val.nonneg _) _)
          (pow_le_one₀ (v.val.nonneg _) h.le)) (by positivity) (by positivity)
      _ ≤ ∑' j : ℕ, (j : ℝ) ^ 20 * v x ^ j :=
        hs.sum_le_tsum _ (fun _ _ ↦ by positivity)
      _ ≤ 1 + |∑' j : ℕ, (j : ℝ) ^ 20 * v x ^ j| := by
        linarith [le_abs_self (∑' j : ℕ, (j : ℝ) ^ 20 * v x ^ j)]
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hn42
  · have hi : v x⁻¹ ≤ 1 := by
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ (le_of_not_gt h)
    rw [hl]
    apply (v.val.sum_le _ _).trans
    calc
      _ ≤ ∑ _j ∈ Icc n (n ^ 2), (n : ℝ) ^ 40 := by
        apply sum_le_sum
        intro j hj
        change v ((a j : K) * x⁻¹ ^ (j - k)) ≤ _
        rw [map_mul, map_pow, v.map_intCast]
        apply (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (v.val.nonneg _) hi)).trans
        apply (ha j).trans
        have hj' : (j : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast (mem_Icc.mp hj).2
        calc
          _ ≤ ((n : ℝ) ^ 2) ^ 20 := by gcongr
          _ = _ := by ring
      _ ≤ (n : ℝ) ^ 42 := by
        rw [sum_const, nsmul_eq_mul]
        have hcard : (Icc n (n ^ 2)).card ≤ n ^ 2 := by rw [Nat.card_Icc]; omega
        calc
          _ ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 40 := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast hcard
          _ = _ := by ring
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by linarith [abs_nonneg (∑' j : ℕ, (j : ℝ) ^ 20 * v x ^ j)])

private lemma height_bound (x : K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ d : ℕ, ∀ {n N k : ℕ}, 1 ≤ n →
      ∀ {a b : ℕ → ℤ}, (∀ j, ‖a j‖ ≤ (j : ℝ) ^ 20) →
      (∀ j, ‖b j‖ ≤ (j : ℝ) ^ 20) → ∀ {y : K},
      y = ∑ j ∈ Icc n (n ^ 2), (a j : K) * x⁻¹ ^ (j - k) →
      y = ∑ j ∈ Icc n N, (b j : K) * x ^ (j + k) →
      mulHeight₁ y ≤ C * (n : ℝ) ^ d := by
  classical
  let A (v : InfinitePlace K) := 1 + |∑' j : ℕ, (j : ℝ) ^ 20 * v x ^ j|
  have hA v : 1 ≤ A v := by dsimp [A]; linarith [abs_nonneg (∑' j : ℕ, (j : ℝ) ^ 20 * v x ^ j)]
  refine ⟨∏ v, A v ^ v.mult, Finset.one_le_prod (fun v _ ↦ one_le_pow₀ (hA v)), 42 * ∑ v : InfinitePlace K, v.mult, ?_⟩
  intro n N k hn a b ha hb y hl hr
  have hf (v : FinitePlace K) : v y ≤ 1 := by
    by_cases h : v x ≤ 1
    · rw [hr]
      exact finite_sum_bound v _ _ _ h
    · rw [hl]
      apply finite_sum_bound
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ (le_of_not_ge h)
  rw [NumberField.mulHeight₁_eq, finprod_eq_one_of_forall_eq_one (fun v ↦ max_eq_right (hf v)), mul_one]
  calc
    _ ≤ ∏ v : InfinitePlace K, (A v * (n : ℝ) ^ 42) ^ v.mult := by
      apply Finset.prod_le_prod
      · intro v _; positivity
      intro v _
      apply pow_le_pow_left₀ (by positivity)
      apply max_le (arch_bound v hn ha hb hl hr)
      exact one_le_mul_of_one_le_of_one_le (hA v) (one_le_pow₀ (by exact_mod_cast hn))
    _ = _ := by simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, pow_mul]

end OMA.FourierBlocks

open OMA.FourierBlocks NumberField Height Filter Finset IntermediateField

theorem OMA.solution : type_of% @OMA.S_mo_173229.main := by
  classical
  intro ξ hξ ht
  by_cases hz : ξ = 0
  · refine ⟨1, ?_⟩
    intro n N hn _ c _ β _ hr
    rw [hr, hz]
    apply sum_eq_zero
    intro j hj
    have hj' : j ≠ 0 := by have := (mem_Icc.mp hj).1; omega
    simp [zero_pow hj']
  let K := ℚ⟮ξ⟯
  let : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hξ.isIntegral
  let : NumberField K := {}
  let x : K := AdjoinSimple.gen ℚ ξ
  let f : K →+* ℂ := algebraMap K ℂ
  have hfx : f x = ξ := rfl
  have hfinv : f (x⁻¹) = ξ⁻¹ := rfl
  have hx : x ≠ 0 := fun h ↦ hz (by simpa [h] using hfx.symm)
  have ht' (m : ℕ) (hm : 0 < m) : x ^ m ≠ 1 := by
    intro he
    apply ht m hm
    simpa only [map_pow, map_one, hfx] using congrArg f he
  have H := one_lt_height hx ht'
  obtain ⟨C, hC, d, bound⟩ := height_bound x
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt (d + d) H
  have hsmall := hlim.eventually_lt_const (show (0 : ℝ) < (C * C)⁻¹ by positivity)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hsmall
  refine ⟨max 1 n₀, ?_⟩
  intro n N hn _ c hc β hl hr
  obtain ⟨hn1, hn0⟩ := max_le_iff.mp hn
  let a (j : ℕ) := c (-(j : ℤ))
  let b (j : ℕ) := c (j : ℤ)
  have ha (j : ℕ) : ‖a j‖ ≤ (j : ℝ) ^ 20 := by
    rw [Int.norm_eq_abs]
    exact_mod_cast (by simpa [a, abs_neg] using hc (-(j : ℤ)) : |a j| ≤ (j : ℤ) ^ 20)
  have hb (j : ℕ) : ‖b j‖ ≤ (j : ℝ) ^ 20 := by
    rw [Int.norm_eq_abs]
    exact_mod_cast (by simpa [b] using hc (j : ℤ) : |b j| ≤ (j : ℤ) ^ 20)
  let y : K := ∑ j ∈ Icc n (n ^ 2), (a j : K) * x⁻¹ ^ j
  have hfy : f y = β := by
    simpa only [y, map_sum, map_mul, map_pow, hfinv, map_intCast, a] using hl.symm
  have hright : y = ∑ j ∈ Icc n N, (b j : K) * x ^ j := by
    apply f.injective
    simpa [hfy, hfx, b] using hr
  by_contra hβ
  have hy : y ≠ 0 := fun h ↦ hβ (by simpa [h] using hfy.symm)
  -- Multiplying by x^k leaves the two blocks on opposite sides of exponent zero.
  have hshift (k : ℕ) (hk : k ≤ n) : mulHeight₁ (y * x ^ k) ≤ C * (n : ℝ) ^ d := by
    apply bound (k := k) (N := N) hn1 ha hb
    · simp only [y, sum_mul]
      apply sum_congr rfl
      intro j hj
      rw [inv_pow_sub₀ hx (hk.trans (mem_Icc.mp hj).1), inv_pow, mul_assoc]
    · rw [hright, sum_mul]
      apply sum_congr rfl
      intro j _
      rw [pow_add, mul_assoc]
  have hyH : mulHeight₁ y ≤ C * (n : ℝ) ^ d := by simpa using hshift 0 (Nat.zero_le _)
  have hexp : mulHeight₁ x ^ n ≤ (C * (n : ℝ) ^ d) * (C * (n : ℝ) ^ d) := by
    calc
      _ = mulHeight₁ ((y * x ^ n) * y⁻¹) := by
        rw [mul_right_comm, mul_inv_cancel₀ hy, one_mul, mulHeight₁_pow]
      _ ≤ _ := (mulHeight₁_mul_le _ _).trans (mul_le_mul (hshift n le_rfl)
        (by rwa [mulHeight₁_inv]) (mulHeight₁_pos _).le (by positivity))
  have hlt := hn₀ n hn0
  change (n : ℝ) ^ (d + d) / mulHeight₁ x ^ n < (C * C)⁻¹ at hlt
  rw [div_lt_iff₀ (by positivity), ← div_eq_inv_mul, lt_div_iff₀ (by positivity), pow_add] at hlt
  nlinarith only [hexp, hlt]
