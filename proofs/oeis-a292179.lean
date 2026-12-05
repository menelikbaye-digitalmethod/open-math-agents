import OMAStatements.S_oeis_a292179
import Mathlib

/-!
Proof of Bala's conjecture in A292179. For n >= 1 expand (x - a^n)^n binomially: the k = 0 terms
give Sum x^n/n = -log(1-x), the k >= 1 terms are the double family Tg(-1,x,a)(k, n-k). For n = -m
write (x - a^-m)^-m = (-1)^m a^(m*m) (1 - x a^m)^-m and expand by the negative binomial series:
it is minus the m-th row of the same double family. The family is absolutely summable, so
summing it by antidiagonals and by rows gives the same value, and the two parts cancel.
-/

namespace A292179P

open Finset

/-- The double family. -/
noncomputable def Tg {𝕜 : Type*} [Field 𝕜] (c u v : 𝕜) (p : ℕ × ℕ) : 𝕜 :=
  (p.1 : 𝕜)⁻¹ * ((p.2 + (p.1 - 1)).choose (p.1 - 1) : 𝕜) * c ^ p.1 * u ^ p.2 *
    v ^ (p.1 * (p.1 + p.2))

lemma Tg_zero {𝕜 : Type*} [Field 𝕜] (c u v : 𝕜) (j : ℕ) : Tg c u v (0, j) = 0 := by
  simp [Tg]

lemma fiber {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (c u v : 𝕜) (i : ℕ)
    (h : ‖u * v ^ (i + 1)‖ < 1) :
    HasSum (fun j => Tg c u v (i + 1, j))
      (((i : 𝕜) + 1)⁻¹ * c ^ (i + 1) * v ^ ((i + 1) * (i + 1)) *
        (1 / (1 - u * v ^ (i + 1)) ^ (i + 1))) := by
  have := (hasSum_choose_mul_geometric_of_norm_lt_one i h).mul_left
    (((i : 𝕜) + 1)⁻¹ * c ^ (i + 1) * v ^ ((i + 1) * (i + 1)))
  refine (HasSum.congr_fun this ?_)
  intro j
  simp only [Tg, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  rw [show (i + 1) * (i + 1 + j) = (i + 1) * (i + 1) + (i + 1) * j by ring, pow_add (a := v), pow_mul v (i + 1) j, mul_pow]
  ring

lemma norm_Tg (x a : ℂ) (p : ℕ × ℕ) : ‖Tg (-1) x a p‖ = Tg 1 ‖x‖ ‖a‖ p := by
  simp [Tg]

lemma Tg_nonneg (x a : ℝ) (hx0 : 0 ≤ x) (ha0 : 0 ≤ a) (p : ℕ × ℕ) : 0 ≤ Tg 1 x a p := by
  unfold Tg; positivity

lemma summ_G (x a : ℝ) (hx0 : 0 ≤ x) (hx : x < 1) (ha0 : 0 < a) (ha : a < 1) :
    Summable (Tg 1 x a) := by
  have hfib : ∀ i : ℕ, ‖x * a ^ (i + 1)‖ < 1 := by
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc x * a ^ (i + 1) ≤ x * 1 := by gcongr; exact pow_le_one₀ ha0.le ha.le
      _ < 1 := by linarith
  rw [summable_prod_of_nonneg (fun p => Tg_nonneg x a hx0 ha0.le p)]
  refine ⟨fun m => ?_, ?_⟩
  · rcases m with _ | i
    · simp only [Tg_zero]; exact summable_zero
    · exact (fiber 1 x a i (hfib i)).summable
  refine Summable.of_norm_bounded_eventually_nat (g := fun m : ℕ => (1 / 2 : ℝ) ^ m)
    summable_geometric_two ?_
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one ha0.le ha).eventually
    (gt_mem_nhds (show (0 : ℝ) < (1 - x) / 2 by linarith))
  filter_upwards [hlim, Filter.eventually_ge_atTop 1] with m hm hm1
  obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
  rw [(fiber 1 x a i (hfib i)).tsum_eq]
  have hq : 0 < a ^ (i + 1) := by positivity
  have hq1 : a ^ (i + 1) ≤ 1 := pow_le_one₀ ha0.le ha.le
  have h2 : 1 - x ≤ 1 - x * a ^ (i + 1) := by nlinarith
  have h1x : 0 < 1 - x := by linarith
  have e : ((i : ℝ) + 1)⁻¹ * 1 ^ (i + 1) * a ^ ((i + 1) * (i + 1)) *
      (1 / (1 - x * a ^ (i + 1)) ^ (i + 1)) =
      ((i : ℝ) + 1)⁻¹ * (a ^ (i + 1) / (1 - x * a ^ (i + 1))) ^ (i + 1) := by
    rw [pow_mul, div_pow]; ring
  have hden : 0 < 1 - x * a ^ (i + 1) := by linarith
  rw [e, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
    (pow_nonneg (div_nonneg hq.le hden.le) _))]
  have hb : a ^ (i + 1) / (1 - x * a ^ (i + 1)) ≤ 1 / 2 := by
    calc a ^ (i + 1) / (1 - x * a ^ (i + 1)) ≤ a ^ (i + 1) / (1 - x) :=
          div_le_div_of_nonneg_left hq.le h1x h2
      _ ≤ 1 / 2 := by rw [div_le_iff₀ h1x]; linarith
  have hinv : ((i : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by have := (Nat.cast_nonneg i : (0:ℝ) ≤ i); linarith)
  calc ((i : ℝ) + 1)⁻¹ * (a ^ (i + 1) / (1 - x * a ^ (i + 1))) ^ (i + 1)
      ≤ 1 * (1 / 2) ^ (i + 1) := by
        gcongr
    _ = (1 / 2) ^ (i + 1) := one_mul _

lemma pos_term (x a : ℂ) (n : ℕ) :
    (x - a ^ n) ^ n / n = x ^ n / n + ∑ p ∈ antidiagonal n, Tg (-1) x a p := by
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ', Tg_zero, add_zero,
    sub_eq_neg_add, add_pow, sum_range_succ', add_div, sum_div]
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  rw [add_comm]
  congr 1
  rcases n with _ | n
  · simp
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hc : (((n + 1).choose (k + 1) : ℕ) : ℂ) * ((k : ℂ) + 1) = ((n : ℂ) + 1) * (n.choose k : ℂ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm
  simp only [Tg]
  rw [show n + 1 - (k + 1) = n - k by omega, show k + 1 - 1 = k by omega,
    show n - k + k = n by omega, show k + 1 + (n - k) = n + 1 by omega, neg_pow,
    ← pow_mul, show (n + 1) * (k + 1) = (k + 1) * (n + 1) by ring]
  have hk1 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hc' : (((n + 1).choose (k + 1) : ℕ) : ℂ) = ((n : ℂ) + 1) * (n.choose k : ℂ) / ((k : ℂ) + 1) := by
    rw [eq_div_iff hk1]; exact hc
  rw [hc']
  push_cast
  field_simp

lemma neg_term (x a : ℂ) (ha : a ≠ 0) (i : ℕ) (h1 : 1 - x * a ^ (i + 1) ≠ 0) :
    (x - a ^ (-((i : ℤ) + 1))) ^ (-((i : ℤ) + 1)) / (((-((i : ℤ) + 1)) : ℤ) : ℂ) =
      -(((i : ℂ) + 1)⁻¹ * (-1) ^ (i + 1) * a ^ ((i + 1) * (i + 1)) *
        (1 / (1 - x * a ^ (i + 1)) ^ (i + 1))) := by
  have e : (-((i : ℤ) + 1)) = -(((i + 1 : ℕ)) : ℤ) := by push_cast; ring
  rw [e, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  have hm : a ^ (i + 1) ≠ 0 := pow_ne_zero _ ha
  have key : x - (a ^ (i + 1))⁻¹ = -(1 - x * a ^ (i + 1)) / a ^ (i + 1) := by
    field_simp; ring
  rw [key, div_pow, neg_pow, pow_mul]
  have hk1 : (i : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
  push_cast
  have hs : ((-1 : ℂ) ^ (i + 1)) * (-1) ^ (i + 1) = 1 := by
    rw [← mul_pow]; norm_num
  have hB : (1 - x * a ^ (i + 1)) ^ (i + 1) ≠ 0 := pow_ne_zero _ h1
  have hA : (a ^ (i + 1)) ^ (i + 1) ≠ 0 := pow_ne_zero _ hm
  generalize (-1 : ℂ) ^ (i + 1) = s at *
  generalize (1 - x * a ^ (i + 1)) ^ (i + 1) = B at *
  generalize (a ^ (i + 1)) ^ (i + 1) = A at *
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  field_simp
  linear_combination hs

theorem main_proof : type_of% @OMA.S_oeis_a292179.main := by
  intro x a hx ha0 ha
  have hfib : ∀ i : ℕ, ‖x * a ^ (i + 1)‖ < 1 := by
    intro i
    rw [norm_mul, norm_pow]
    calc ‖x‖ * ‖a‖ ^ (i + 1) ≤ ‖x‖ * 1 := by
          gcongr; exact pow_le_one₀ (norm_nonneg _) ha.le
      _ < 1 := by linarith
  have hsum : Summable (Tg (-1) x a) := by
    refine Summable.of_norm ?_
    have := summ_G ‖x‖ ‖a‖ (norm_nonneg _) hx (norm_pos_iff.mpr ha0) ha
    exact this.congr (fun p => (norm_Tg x a p).symm)
  obtain ⟨S, hT⟩ : ∃ S, HasSum (Tg (-1) x a) S := ⟨_, hsum.hasSum⟩
  -- the positive part
  have hanti : HasSum (fun n : ℕ => ∑ p ∈ antidiagonal n, Tg (-1) x a p) S := by
    have h1 := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff
      (f := Tg (-1) x a)).mpr hT
    have h2 := h1.sigma (fun n => hasSum_fintype _)
    refine h2.congr_fun (fun n => ?_)
    exact (Finset.sum_coe_sort (antidiagonal n) (Tg (-1) x a)).symm
  have hP : HasSum (fun n : ℕ => (x - a ^ ((n : ℕ) : ℤ)) ^ ((n : ℕ) : ℤ) / (((n : ℕ) : ℤ) : ℂ))
      (-Complex.log (1 - x) + S) := by
    refine ((Complex.hasSum_taylorSeries_neg_log hx).add hanti).congr_fun (fun n => ?_)
    simp only [zpow_natCast, Int.cast_natCast]
    exact pos_term x a n
  -- the negative part
  have hF := hT.prod_fiberwise (fun m => (hsum.prod_factor m).hasSum)
  have hF1 := (hasSum_nat_add_iff' 1).mpr hF
  have hN : HasSum (fun n : ℕ => (x - a ^ (-((n : ℤ) + 1))) ^ (-((n : ℤ) + 1)) /
      (((-((n : ℤ) + 1)) : ℤ) : ℂ)) (-S) := by
    have h0 : ∑ i ∈ range 1, ∑' j, Tg (-1) x a (i, j) = 0 := by simp [Tg_zero]
    rw [h0, sub_zero] at hF1
    refine hF1.neg.congr_fun (fun i => ?_)
    have h1 : 1 - x * a ^ (i + 1) ≠ 0 := by
      intro h
      have := hfib i
      rw [show x * a ^ (i + 1) = 1 by linear_combination -h] at this
      simp at this
    rw [neg_term x a ha0 i h1, (fiber (-1) x a i (hfib i)).tsum_eq]
  have hZ := HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => (x - a ^ n) ^ n / (n : ℂ)) hP hN
  rw [add_neg_cancel_right] at hZ
  have hsupp : Function.support (fun n : ℤ => (x - a ^ n) ^ n / (n : ℂ)) ⊆ {n : ℤ | n ≠ 0} := by
    intro n hn
    by_contra h0
    have h00 : n = 0 := by simpa using h0
    apply hn
    simp [h00]
  exact (hasSum_subtype_iff_of_support_subset hsupp).mpr hZ

end A292179P

theorem OMA.solution : type_of% @OMA.S_oeis_a292179.main := A292179P.main_proof
