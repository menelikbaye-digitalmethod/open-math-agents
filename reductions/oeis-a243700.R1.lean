import OMAStatements.S_oeis_a243700

/-!
At indices where the prefix sum is divisible by its length, the term divided
by its index differs by an integer from a short difference of prefix means.
The most recent preceding divisible prefix determines one of two families
of residues. The other indices approach the diagonal.

The last hypothesis isolates a necessary bound: examples near the
additional lift `3 + (sqrt 3 / 6 + 1 / 2)` are known at finite indices.
The six-slope claim requires this lift to disappear eventually.
-- Credit: @perturbedmuffin
-/

namespace OMA.R_oeis_a243700_R1

open OMA.S_oeis_a243700 Filter
open scoped Topology

private theorem sum_step (a : ℕ → ℕ) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 (n+1), a k) = (∑ k ∈ Finset.Icc 1 n, a k) + a (n+1) := by
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1)]

private theorem quotient_one (a : ℕ → ℕ) {n : ℕ} (hn : 2 < n)
    (h : n ∣ ∑ k ∈ Finset.Icc 1 n, a k)
    (hprev : n-1 ∣ ∑ k ∈ Finset.Icc 1 (n-1), a k) :
    ∃ z : ℤ, (a n : ℝ)/n =
      ((∑ k ∈ Finset.Icc 1 (n-1), a k : ℕ) : ℝ)/((n-1 : ℕ) : ℝ)/n + z := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := hprev
  have hStep := sum_step a (n-1)
  rw [show n-1+1 = n by omega, hu, hv] at hStep
  have he : (n : ℝ)*u = ((n-1 : ℕ) : ℝ)*v + a n := by exact_mod_cast hStep
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hn1 : ((n-1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n-1 ≠ 0 by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at he
  have hmean : ((∑ k ∈ Finset.Icc 1 (n-1), a k : ℕ) : ℝ)/((n-1 : ℕ) : ℝ) = v := by
    rw [hv, Nat.cast_mul, mul_div_cancel_left₀ _ hn1]
  refine ⟨(u : ℤ)-v, ?_⟩
  rw [hmean]
  push_cast
  field_simp
  linarith

private theorem quotient_two (a : ℕ → ℕ) {n : ℕ} (hn : 2 < n)
    (h : n ∣ ∑ k ∈ Finset.Icc 1 n, a k)
    (hprev : n-2 ∣ ∑ k ∈ Finset.Icc 1 (n-2), a k) :
    ∃ z : ℤ, (a n : ℝ)/n =
      (2*(((∑ k ∈ Finset.Icc 1 (n-2), a k : ℕ) : ℝ)/((n-2 : ℕ) : ℝ)/n)
        - (a (n-1) : ℝ)/n) + z := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := hprev
  have hStep₁ := sum_step a (n-1)
  have hStep₂ := sum_step a (n-2)
  rw [show n-2+1 = n-1 by omega] at hStep₂
  rw [show n-1+1 = n by omega, hStep₂, hu, hv] at hStep₁
  have he : (n : ℝ)*u = (((n-2 : ℕ) : ℝ)*v + a (n-1)) + a n := by
    exact_mod_cast hStep₁
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hn2 : ((n-2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n-2 ≠ 0 by omega)
  rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat] at he
  have hmean : ((∑ k ∈ Finset.Icc 1 (n-2), a k : ℕ) : ℝ)/((n-2 : ℕ) : ℝ) = v := by
    rw [hv, Nat.cast_mul, mul_div_cancel_left₀ _ hn2]
  refine ⟨(u : ℤ)-v, ?_⟩
  rw [hmean]
  push_cast
  field_simp
  linarith

private lemma shiftScale_tendsto (d : ℕ) :
    Tendsto (fun n : ℕ => ((n - d : ℕ) : ℝ) / n) atTop (𝓝 1) := by
  have hsmall : Tendsto (fun n : ℕ => (d : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hscale : Tendsto (fun n : ℕ => 1 - (d : ℝ) / n) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hsmall
  refine hscale.congr' ?_
  filter_upwards [eventually_gt_atTop d] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [Nat.cast_sub hn.le]
  field_simp

theorem shiftedMean {S : ℕ → ℝ} {c : ℝ}
    (h : Tendsto (fun n : ℕ => S n / (n : ℝ)^2) atTop (𝓝 c)) (d : ℕ) :
    Tendsto (fun n : ℕ => S (n - d) / (((n - d : ℕ) : ℝ) * n)) atTop (𝓝 c) := by
  have hshift := h.comp (tendsto_sub_atTop_nat d)
  have hprod : Tendsto
      (fun n : ℕ => (S (n - d) / ((n - d : ℕ) : ℝ)^2) * (((n - d : ℕ) : ℝ) / n))
      atTop (𝓝 c) := by
    simpa only [Function.comp_apply, mul_one] using hshift.mul (shiftScale_tendsto d)
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop d] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hd' : ((n - d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - d ≠ 0)
  field_simp

theorem shiftedExceptionalRatios {a : ℕ → ℕ} {Bad : ℕ → Prop}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      Bad n → |(a n : ℝ) / n - 1| < ε)
    (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Bad (n - d) → |(a (n - d) : ℝ) / n - 1| < ε := by
  have hhalf : 0 < ε / 2 := by positivity
  have hrat := (tendsto_sub_atTop_nat d).eventually (h _ hhalf)
  have hclose : ∀ᶠ n : ℕ in atTop, |((n - d : ℕ) : ℝ) / n - 1| < ε / 2 := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp (shiftScale_tendsto d)) _ hhalf
  filter_upwards [hrat, hclose, eventually_gt_atTop d] with n hn hc hnd hBad
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hd' : ((n - d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - d ≠ 0)
  let scale : ℝ := ((n - d : ℕ) : ℝ) / n
  let ratio : ℝ := (a (n - d) : ℝ) / ((n - d : ℕ) : ℝ)
  have hfactor : (a (n - d) : ℝ) / n = ratio * scale := by
    dsimp [ratio, scale]
    field_simp
  have hscale : |scale| ≤ 1 := by
    have hnonneg : 0 ≤ scale := by dsimp [scale]; positivity
    rw [abs_of_nonneg hnonneg]
    apply div_le_one_of_le₀
    · exact_mod_cast Nat.sub_le n d
    · positivity
  have hrat' : |ratio - 1| < ε / 2 := hn hBad
  have hc' : |scale - 1| < ε / 2 := hc
  rw [hfactor, show ratio * scale - 1 = (ratio - 1) * scale + (scale - 1) by ring]
  calc
    |(ratio - 1) * scale + (scale - 1)| ≤ |ratio - 1| * |scale| + |scale - 1| := by
      rw [← abs_mul]
      exact abs_add_le _ _
    _ ≤ |ratio - 1| + |scale - 1| :=
      add_le_add (mul_le_of_le_one_right (abs_nonneg _) hscale) le_rfl
    _ < ε := by linarith

private theorem sqrt_three_bounds : (17 / 10 : ℝ) < Real.sqrt 3 ∧
    Real.sqrt 3 < (18 / 10 : ℝ) := by
  have square := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  constructor
  · by_contra! h
    have nonneg : 0 ≤ (17 / 10 - Real.sqrt 3) * (17 / 10 + Real.sqrt 3) :=
      mul_nonneg (sub_nonneg.mpr h) (by positivity)
    nlinarith
  · by_contra! h
    have nonneg : 0 ≤ (Real.sqrt 3 - 18 / 10) * (Real.sqrt 3 + 18 / 10) :=
      mul_nonneg (sub_nonneg.mpr h) (by positivity)
    nlinarith

theorem lattice_near_c {eps base x : ℝ} {z : ℤ}
    (close : |base - (Real.sqrt 3 / 6 + 1 / 2)| < min eps (1 / 100)) (eq : x = base + (z : ℝ))
    (lower : 9 / 10 ≤ x) (upper : x ≤ 37 / 10) : z = 1 ∨ z = 2 := by
  have hb := abs_lt.mp (close.trans_le (min_le_right _ _))
  have hs := sqrt_three_bounds
  have pos : (0 : ℝ) < z := by linarith [hs.2, hb.2]
  have bound : (z : ℝ) < 3 := by linarith [hs.1, hb.1]
  have posInt : (0 : ℤ) < z := by exact_mod_cast pos
  have boundInt : z < 3 := by exact_mod_cast bound
  omega

theorem lattice_near_two_c_sub_one {eps base x : ℝ} {z : ℤ}
    (close : |base - (2 * (Real.sqrt 3 / 6 + 1 / 2) - 1)| < min eps (1 / 100)) (eq : x = base + (z : ℝ))
    (lower : 9 / 10 ≤ x) (upper : x ≤ 37 / 10) : z = 1 ∨ z = 2 ∨ z = 3 := by
  have hb := abs_lt.mp (close.trans_le (min_le_right _ _))
  have hs := sqrt_three_bounds
  have pos : (0 : ℝ) < z := by linarith [hs.2, hb.2]
  have bound : (z : ℝ) < 4 := by linarith [hs.1, hb.1]
  have posInt : (0 : ℤ) < z := by exact_mod_cast pos
  have boundInt : z < 4 := by exact_mod_cast bound
  omega

/-- Quadratic growth of the prefix sum. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsA243700 a →
    Tendsto (fun n : ℕ => ((∑ k ∈ Finset.Icc 1 n, a k : ℕ) : ℝ)/(n : ℝ)^2)
      atTop (𝓝 (Real.sqrt 3 / 6 + 1 / 2))

/-- Eventually there are no two successive prefixes with indivisible sums. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsA243700 a → ∀ᶠ n : ℕ in atTop,
    (n-1 ∣ ∑ k ∈ Finset.Icc 1 (n-1), a k) ∨
    (n-2 ∣ ∑ k ∈ Finset.Icc 1 (n-2), a k)

/-- Terms at indivisible prefixes approach the diagonal. -/
def H3 : Prop :=
  ∀ a : ℕ → ℕ, IsA243700 a → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, (¬ n ∣ ∑ k ∈ Finset.Icc 1 n, a k) →
      |(a n : ℝ)/n - 1| < ε

/-- Coarse bounds that restrict the integer lifts of the two residues. -/
def H4 : Prop :=
  ∀ a : ℕ → ℕ, IsA243700 a → ∀ᶠ n : ℕ in atTop,
    9/10 ≤ (a n : ℝ)/n ∧ (a n : ℝ)/n ≤ 37/10

/-- The six-slope asymptotic itself forces the coarse bounds. -/
theorem bounds_of_six_slopes (h : type_of% @OMA.S_oeis_a243700.main) : H4 := by
  intro a ha
  filter_upwards [h a ha (1/20 : ℝ) (by norm_num)] with n hn
  obtain ⟨s, hs, hd⟩ := hn
  have hroot := sqrt_three_bounds
  have hb : 1 ≤ s ∧ s ≤ (18/5 : ℝ) := by
    simp only [sixSlopes, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> linarith [hroot.1, hroot.2]
  rw [abs_lt] at hd
  constructor <;> linarith [hb.1, hb.2, hd.1, hd.2]

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a243700.main := by
  intro hmean hgap hfree hbound a ha ε hε
  let S (n : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 n, a k
  let c : ℝ := Real.sqrt 3 / 6 + 1 / 2
  let δ : ℝ := min ε (1/100)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hsmall : 0 < δ/3 := by positivity
  have e₁ : ∀ᶠ n : ℕ in atTop, |(S (n-1) : ℝ)/((n-1 : ℕ) : ℝ)/n - c| < δ := by
    have ht := shiftedMean (S := fun n => (S n : ℝ)) (c := c) (hmean a ha) 1
    simpa only [Real.dist_eq, div_div] using (Metric.tendsto_nhds.mp ht) δ hδ
  have e₂ : ∀ᶠ n : ℕ in atTop, |(S (n-2) : ℝ)/((n-2 : ℕ) : ℝ)/n - c| < δ/3 := by
    have ht := shiftedMean (S := fun n => (S n : ℝ)) (c := c) (hmean a ha) 2
    simpa only [Real.dist_eq, div_div] using (Metric.tendsto_nhds.mp ht) (δ/3) hsmall
  have ef := shiftedExceptionalRatios (Bad := fun n => ¬ n ∣ S n) (hfree a ha) 1 (δ/3) hsmall
  filter_upwards [hgap a ha, hbound a ha, hfree a ha ε hε, e₁, e₂, ef,
    eventually_gt_atTop (2 : ℕ)] with n hg hb hf hm₁ hm₂ hp hn
  change (n-1 ∣ S (n-1)) ∨ (n-2 ∣ S (n-2)) at hg
  by_cases hd : n ∣ S n
  · by_cases h₁ : n-1 ∣ S (n-1)
    · obtain ⟨z, he⟩ := quotient_one a hn hd h₁
      change (a n : ℝ)/n = (S (n-1) : ℝ)/((n-1 : ℕ) : ℝ)/n + (z : ℝ) at he
      have hz := lattice_near_c hm₁ he hb.1 hb.2
      have hmem : c + (z : ℝ) ∈ sixSlopes := by
        rcases hz with h | h
        · rw [h, show c + ((1 : ℤ) : ℝ) = Real.sqrt 3 / 6 + 3/2 by dsimp [c]; push_cast; ring]
          simp [sixSlopes]
        · rw [h, show c + ((2 : ℤ) : ℝ) = Real.sqrt 3 / 6 + 5/2 by dsimp [c]; push_cast; ring]
          simp [sixSlopes]
      refine ⟨c + (z : ℝ), hmem, ?_⟩
      rw [he, add_sub_add_right_eq_sub]
      exact hm₁.trans_le (min_le_left _ _)
    · obtain ⟨z, he⟩ := quotient_two a hn hd (hg.resolve_left h₁)
      change (a n : ℝ)/n = (2*((S (n-2) : ℝ)/((n-2 : ℕ) : ℝ)/n)
        - (a (n-1) : ℝ)/n) + (z : ℝ) at he
      have hprev := hp h₁
      have hbase : |(2*((S (n-2) : ℝ)/((n-2 : ℕ) : ℝ)/n) - (a (n-1) : ℝ)/n)
          - (2*c-1)| < δ := by
        rw [abs_lt] at hm₂ hprev ⊢
        constructor <;> linarith [hm₂.1, hm₂.2, hprev.1, hprev.2]
      have hz := lattice_near_two_c_sub_one hbase he hb.1 hb.2
      have hmem : (2*c-1) + (z : ℝ) ∈ sixSlopes := by
        rcases hz with h | h | h
        · rw [h, show (2*c-1) + ((1 : ℤ) : ℝ) = Real.sqrt 3 / 3 + 1 by
            dsimp [c]; push_cast; ring]
          simp [sixSlopes]
        · rw [h, show (2*c-1) + ((2 : ℤ) : ℝ) = Real.sqrt 3 / 3 + 2 by
            dsimp [c]; push_cast; ring]
          simp [sixSlopes]
        · rw [h, show (2*c-1) + ((3 : ℤ) : ℝ) = Real.sqrt 3 / 3 + 3 by
            dsimp [c]; push_cast; ring]
          simp [sixSlopes]
      refine ⟨(2*c-1) + (z : ℝ), hmem, ?_⟩
      rw [he, add_sub_add_right_eq_sub]
      exact hbase.trans_le (min_le_left _ _)
  · exact ⟨1, by simp [sixSlopes], hf hd⟩

/-- The three asymptotic inputs reduce the problem to the coarse bounds. -/
theorem six_slopes_iff_bounds (hmean : H1) (hgap : H2) (hfree : H3) :
    (type_of% @OMA.S_oeis_a243700.main) ↔ H4 :=
  ⟨bounds_of_six_slopes, main hmean hgap hfree⟩

end OMA.R_oeis_a243700_R1
