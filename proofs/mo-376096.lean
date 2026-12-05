import OMAStatements.S_mo_376096
import Mathlib

open Filter Topology

/-- zeta(s) - 1 as a real series over m >= 2. -/
theorem OMA.zeta376096_sub_one (s : ℕ) (hs : 2 ≤ s) :
    riemannZeta ((s : ℕ) : ℂ) - 1 = ((∑' m : ℕ, (1 / ((m : ℝ) + 2)) ^ s : ℝ) : ℂ) := by
  rw [zeta_nat_eq_tsum_of_gt_one (by omega)]
  have hR : (∑' n : ℕ, 1 / (n : ℂ) ^ s) = ((∑' n : ℕ, 1 / (n : ℝ) ^ s : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]; push_cast; rfl
  rw [hR]
  have h1 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ s) := Real.summable_one_div_nat_pow.mpr (by omega)
  rw [h1.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr h1).tsum_eq_zero_add]
  have hs0 : s ≠ 0 := by omega
  simp only [Nat.cast_zero, zero_pow hs0, div_zero, zero_add, Nat.cast_add, Nat.cast_one,
    one_pow, div_one]
  push_cast
  rw [add_sub_cancel_left]
  congr 1
  funext m
  rw [one_div_pow]
  ring_nf

theorem OMA.zeta376096_summable (s : ℕ) (hs : 2 ≤ s) :
    Summable (fun m : ℕ => (1 / ((m : ℝ) + 2)) ^ s) := by
  have h1 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ s) := Real.summable_one_div_nat_pow.mpr (by omega)
  have h2 := (summable_nat_add_iff 2).mpr h1
  refine h2.congr (fun m => ?_)
  push_cast
  rw [one_div_pow]

theorem OMA.zeta376096_row (k m : ℕ) :
    HasSum (fun j : ℕ => ((j + k + 1).choose k : ℝ) * (1 / ((m : ℝ) + 2)) ^ (j + k + 2))
      ((1 / ((m : ℝ) + 1)) ^ (k + 1) - (1 / ((m : ℝ) + 2)) ^ (k + 1)) := by
  set r : ℝ := 1 / ((m : ℝ) + 2) with hr
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one (by linarith)]; linarith
  have hnorm : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hr0]; exact hr1
  have H := hasSum_choose_mul_geometric_of_norm_lt_one k hnorm
  have H1 := (hasSum_nat_add_iff' 1).mpr H
  have H2 := H1.mul_left (r ^ (k + 1))
  have e1 : (fun j : ℕ => ((j + k + 1).choose k : ℝ) * r ^ (j + k + 2)) =
      fun i : ℕ => r ^ (k + 1) * (((i + 1 + k).choose k : ℝ) * r ^ (i + 1)) := by
    funext j
    have : j + 1 + k = j + k + 1 := by ring
    rw [this]
    ring
  have e2 : (1 / ((m : ℝ) + 1)) ^ (k + 1) - r ^ (k + 1) =
      r ^ (k + 1) * (1 / (1 - r) ^ (k + 1) - ∑ i ∈ Finset.range 1, ((i + k).choose k : ℝ) * r ^ i) := by
    rw [Finset.sum_range_one]
    simp only [zero_add, Nat.choose_self, Nat.cast_one, pow_zero, mul_one]
    have ha : 1 - r = r * ((m : ℝ) + 1) := by rw [hr]; field_simp; ring
    rw [ha, mul_pow, one_div_pow]
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    field_simp
  rw [e1, e2]
  exact H2

theorem OMA.zeta376096_tel (k : ℕ) :
    HasSum (fun m : ℕ => (1 / ((m : ℝ) + 1)) ^ (k + 1) - (1 / ((m : ℝ) + 2)) ^ (k + 1)) 1 := by
  set g : ℕ → ℝ := fun m => (1 / ((m : ℝ) + 1)) ^ (k + 1) with hg
  have hfun : (fun m : ℕ => (1 / ((m : ℝ) + 1)) ^ (k + 1) - (1 / ((m : ℝ) + 2)) ^ (k + 1)) =
      fun m => g m - g (m + 1) := by
    funext m; simp only [hg]; push_cast; ring_nf
  rw [hfun]
  have hnn : ∀ m, 0 ≤ g m - g (m + 1) := by
    intro m
    simp only [hg]
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [sub_nonneg]
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    apply one_div_le_one_div_of_le (by linarith) (by linarith)
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have hsum : (fun n : ℕ => ∑ i ∈ Finset.range n, (g i - g (i + 1))) = fun n : ℕ => (1 : ℝ) - g n := by
    funext n
    rw [Finset.sum_range_sub']
    simp [hg]
  rw [hsum]
  have hg0 : Tendsto g atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have := h0.pow (k + 1)
    simpa [hg, zero_pow (Nat.succ_ne_zero k)] using this
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hg0

theorem OMA.solution : type_of% @OMA.S_mo_376096.main := by
  intro k
  set F : ℕ × ℕ → ℝ := fun p =>
    ((p.2 + k + 1).choose k : ℝ) * (1 / ((p.1 : ℝ) + 2)) ^ (p.2 + k + 2) with hF
  have hF0 : 0 ≤ F := by
    intro p
    simp only [hF, Pi.zero_apply]
    have : (0 : ℝ) ≤ p.1 := Nat.cast_nonneg _
    positivity
  have hrow : ∀ m, HasSum (fun j => F (m, j))
      ((1 / ((m : ℝ) + 1)) ^ (k + 1) - (1 / ((m : ℝ) + 2)) ^ (k + 1)) :=
    fun m => OMA.zeta376096_row k m
  have hsF : Summable F := by
    rw [summable_prod_of_nonneg hF0]
    refine ⟨fun m => (hrow m).summable, ?_⟩
    have : (fun m : ℕ => ∑' j, F (m, j)) =
        fun m : ℕ => (1 / ((m : ℝ) + 1)) ^ (k + 1) - (1 / ((m : ℝ) + 2)) ^ (k + 1) := by
      funext m; exact (hrow m).tsum_eq
    rw [this]
    exact (OMA.zeta376096_tel k).summable
  have htot : HasSum F 1 := by
    have h := hsF.hasSum
    have h2 := h.prod_fiberwise (fun m => (hrow m))
    have e := (OMA.zeta376096_tel k).unique h2
    rw [← e] at h
    exact h
  have hswap : HasSum (fun p : ℕ × ℕ => F p.swap) 1 :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr htot
  have hcol : ∀ j, HasSum (fun m => F ((j, m) : ℕ × ℕ).swap)
      (((j + k + 1).choose k : ℝ) * ∑' m : ℕ, (1 / ((m : ℝ) + 2)) ^ (j + k + 2)) := by
    intro j
    exact ((OMA.zeta376096_summable (j + k + 2) (by omega)).hasSum).mul_left _
  have hfin := hswap.prod_fiberwise hcol
  have key : ∀ j : ℕ, ((j + k + 1).choose k : ℂ) * (riemannZeta ((j + k + 2 : ℕ) : ℂ) - 1) =
      ((((j + k + 1).choose k : ℝ) * ∑' m : ℕ, (1 / ((m : ℝ) + 2)) ^ (j + k + 2) : ℝ) : ℂ) := by
    intro j
    rw [OMA.zeta376096_sub_one (j + k + 2) (by omega)]
    push_cast
    rfl
  simp_rw [key]
  rw [← Complex.ofReal_tsum, hfin.tsum_eq, Complex.ofReal_one]
