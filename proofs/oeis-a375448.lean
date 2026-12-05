import OMAStatements.S_oeis_a375448

-- Problem: The conjectured asymptotic constant of OEIS A375448.
-- Credit: @alanaut24 (Alan Hurt), with OpenAI Codex.
-- Uses: @KeyJayY described convolution and inverse-series analysis on the related A375457.
-- The source definition is Paul D. Hanna’s and the conjectured constant is Václav Kotěšovec’s.
-- This argument proves boundedness directly for the different normalization in A375448.

namespace A375448Research

open PowerSeries

private theorem power_split {R : Type*} [CommRing R] (u v : R) (k : ℕ) :
    ∃ w : R, (u + v) ^ (k+1) =
      u^(k+1) + (k+1 : ℕ) * u^k * v + v^2 * w := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨(k+1 : ℕ) * u^k + w*(u+v), ?_⟩
    rw [pow_succ (u+v) (k+1), hw]
    push_cast
    ring

/-- Below degree 2d at most one factor of degree at least d contributes. -/
theorem coeff_large_split (u v : PowerSeries ℝ) (d k t : ℕ)
    (hv : ∀ i, i < d → coeff i v = 0) (ht : t < 2*d) :
    coeff t ((u+v)^(k+1)) = coeff t (u^(k+1) + ((k+1 : ℕ) : PowerSeries ℝ)*u^k*v) := by
  obtain ⟨b,hb⟩ := X_pow_dvd_iff.mpr hv
  obtain ⟨w,hw⟩ := power_split u v k
  have hd : (X : PowerSeries ℝ)^(2*d) ∣ v^2*w := by
    refine ⟨b^2*w, ?_⟩
    rw [hb, mul_pow, Nat.mul_comm 2 d, pow_mul]
    ring
  simpa [hw, X_pow_dvd_iff.mp hd t ht]

/-- Exact split of the defining equation for the registered sequence. -/
theorem defining_split (a : ℕ → ℝ) (ha : OMA.S_oeis_a375448.IsA375448 a) (k : ℕ) :
    let s : PowerSeries ℝ := PowerSeries.mk (fun i => a i / ((k+1 : ℕ) : ℝ)^i)
    let u : PowerSeries ℝ := PowerSeries.mk
      (fun i => if i ≤ (k+1)/2 then a i / ((k+1 : ℕ) : ℝ)^i else 0)
    ∑ t ∈ Finset.range (k+1), coeff t (u^(k+1) + ((k+1 : ℕ) : PowerSeries ℝ)*u^k*(s-u)) =
      ((k+1 : ℕ) : ℝ)^2 := by
  intro s u
  rw [← ha (k+1) (by omega)]
  apply Finset.sum_congr rfl
  intro t ht
  have low : ∀ i, i < (k+1)/2 + 1 → coeff i (s-u) = 0 := by
    intro i hi
    simp [u, s, show i ≤ (k+1)/2 by omega]
  symm
  convert coeff_large_split u (s-u) ((k+1)/2+1) k t low
    (by have := Finset.mem_range.mp ht; omega) using 1 <;> simp [s]

end A375448Research

namespace A375448Research

open PowerSeries Finset

noncomputable def psum (n : ℕ) (f : PowerSeries ℝ) : ℝ := ∑ i ∈ range n, coeff i f

theorem psum_convolution (n : ℕ) (f g : PowerSeries ℝ) :
    psum n (f*g) = ∑ i ∈ range n, coeff i f * psum (n-i) g := by
  induction n with
  | zero => simp [psum]
  | succ n ih =>
    have hadd : ∀ i ∈ range n, coeff i f * psum (n+1-i) g =
        coeff i f * psum (n-i) g + coeff i f * coeff (n-i) g := by
      intro i hi
      have h := mem_range.mp hi
      rw [show n+1-i = (n-i)+1 by omega]
      simp [psum, sum_range_succ, mul_add]
    calc
      psum (n+1) (f*g) = psum n (f*g) + coeff n (f*g) := by simp [psum, sum_range_succ]
      _ = (∑ i ∈ range n, coeff i f * psum (n-i) g) +
          (∑ i ∈ range (n+1), coeff i f * coeff (n-i) g) := by
            rw [ih, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      _ = ∑ i ∈ range (n+1), coeff i f * psum (n+1-i) g := by
            rw [sum_range_succ (fun i => coeff i f * coeff (n-i) g),
              sum_range_succ (fun i => coeff i f * psum (n+1-i) g),
              sum_congr rfl hadd, sum_add_distrib]
            simp [psum, add_assoc]

/-- Prefix equation grouped by the degree of its unique large factor. -/
theorem exact_block_equation (a : ℕ → ℝ) (ha : OMA.S_oeis_a375448.IsA375448 a) (k : ℕ) :
    let n := k+1
    let u : PowerSeries ℝ := mk fun i => if i ≤ n/2 then a i/(n:ℝ)^i else 0
    (n:ℝ)^2 = psum n (u^n) + (n:ℝ) *
      ∑ i ∈ range n, (if n / 2 < i then a i/(n:ℝ)^i else 0) * psum (n-i) (u^k) := by
  intro n u
  let s : PowerSeries ℝ := mk fun i => a i/(n:ℝ)^i
  have hs := (defining_split a ha k).symm
  change (n:ℝ)^2 = psum n (u^n + (n:PowerSeries ℝ)*u^k*(s-u)) at hs
  have hr : (n:PowerSeries ℝ)*u^k*(s-u) = C (n:ℝ)*((s-u)*u^k) := by
    rw [map_natCast]
    ring
  rw [hs, hr]
  simp only [psum, map_add, coeff_C_mul, sum_add_distrib, ← mul_sum]
  congr 2
  change psum n ((s-u)*u^k) = _
  rw [psum_convolution]
  apply sum_congr rfl
  intro i hi
  by_cases h : i ≤ n/2 <;> simp [s, u, h, lt_iff_not_ge, psum]

end A375448Research

namespace A375448Research
open PowerSeries Finset

private noncomputable def eulerD (f : PowerSeries ℝ) := PowerSeries.X * PowerSeries.derivative ℝ f

private theorem eulerD_coeff (f : PowerSeries ℝ) (i : ℕ) :
    coeff i (eulerD f) = i*coeff i f := by
  cases i with
  | zero => simp [eulerD]
  | succ k => simp [eulerD, coeff_succ_X_mul, coeff_derivative, mul_comm]

/-- This weighted convolution is the identity used to reconstruct each integer coefficient. -/
theorem weighted_convolution (a : PowerSeries ℝ) (n i : ℕ) :
    ∑ k ∈ range (i+1), ((((n:ℝ)+2)*k-i) * coeff k a * coeff (i-k) (a^(n+1))) = 0 := by
  have hr : a * eulerD (a^(n+1)) = C ((n:ℝ)+1) * (eulerD a * a^(n+1)) := by
    unfold eulerD
    rw [derivative_pow, Nat.add_sub_cancel, map_add, map_natCast, map_one, pow_succ]
    push_cast
    ring
  have hc := congrArg (coeff i) hr
  rw [coeff_C_mul] at hc
  simp only [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    eulerD_coeff] at hc
  rw [mul_sum] at hc
  calc
    _ = (∑ k ∈ range (i+1), ((n:ℝ)+1) * (k * coeff k a * coeff (i-k) (a^(n+1)))) -
         ∑ k ∈ range (i+1), coeff k a * ((i-k:ℕ) * coeff (i-k) (a^(n+1))) := by
          rw [← sum_sub_distrib]
          apply sum_congr rfl
          intro k hk
          rw [Nat.cast_sub (by have := mem_range.mp hk; omega)]
          ring
    _ = 0 := by rw [hc, sub_self]

theorem canonical_scaled_prefix (a : ℕ → ℝ) (ha : OMA.S_oeis_a375448.IsA375448 a)
    (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ range n, coeff k ((mk a)^n) / (n:ℝ)^k = (n:ℝ)^2 := by
  rw [← ha n hn]
  let s := rescale ((n:ℝ)⁻¹) (mk a)
  have hs : (mk fun i => a i / (n:ℝ)^i) = s := by
    ext k
    simp [s, coeff_rescale, div_eq_mul_inv, mul_comm]
  rw [hs]
  apply sum_congr rfl
  intro k hk
  dsimp [s]
  rw [← map_pow, coeff_rescale]
  simp [div_eq_mul_inv, mul_comm]

end A375448Research

namespace A375448Research
open PowerSeries Finset Filter Topology

noncomputable def lowCoeff (a : ℕ → ℝ) (n l : ℕ) : ℝ :=
  coeff l ((mk (fun k => a k / (n:ℝ)^k))^(n-1))

theorem low_recurrence (a : ℕ → ℝ) (h0 : a 0 = 1) (t l : ℕ) :
    (l+1 : ℕ) * lowCoeff a (t+2) (l+1) =
    ∑ j ∈ range (l+1), ((((t+2:ℕ):ℝ)*(j+1)-(l+1)) / ((t+2:ℕ):ℝ)^(j+1)) *
      a (j+1) * lowCoeff a (t+2) (l-j) := by
  let s : PowerSeries ℝ := mk (fun k => a k / ((t+2:ℕ):ℝ)^k)
  have h := weighted_convolution s t (l+1)
  rw [sum_range_succ'] at h
  simp only [s, coeff_mk, h0, pow_zero, div_one, Nat.cast_zero, mul_zero, zero_sub,
    neg_mul, mul_one, tsub_zero, Nat.add_sub_add_right] at h
  have heq : ∑ j ∈ range (l+1), ((((t+2:ℕ):ℝ)*(j+1)-(l+1)) / ((t+2:ℕ):ℝ)^(j+1)) *
      a (j+1) * lowCoeff a (t+2) (l-j) =
      ∑ j ∈ range (l+1), ((((t:ℝ)+2)*(j+1)-(l+1)) *
        (a (j+1) / ((t+2:ℕ):ℝ)^(j+1))) * coeff (l-j) (s^(t+1)) := by
    apply sum_congr rfl
    intro j hj
    simp [lowCoeff, s, div_eq_mul_inv, mul_left_comm, mul_comm, mul_assoc]
  rw [heq]
  simp only [lowCoeff, Nat.reduceSubDiff, s] at *
  push_cast at *
  linarith

private theorem rational_weight_limit (j l : ℕ) :
    Tendsto (fun t : ℕ => ((((t+2:ℕ):ℝ)*(j+1)-(l+1)) / ((t+2:ℕ):ℝ)^(j+1)))
      atTop (𝓝 (if j=0 then 1 else 0)) := by
  have hh : Tendsto (fun t : ℕ => (1:ℝ)/((t+2:ℕ):ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp (tendsto_add_atTop_nat 2)
  have h := ((tendsto_const_nhds (x := ((j:ℝ)+1))).sub ((tendsto_const_nhds
    (x := ((l:ℝ)+1))).mul hh)).mul (hh.pow j)
  apply (show Tendsto (fun t : ℕ => (((j:ℝ)+1)-((l:ℝ)+1)*(1/((t+2:ℕ):ℝ))) *
       (1/((t+2:ℕ):ℝ))^j) atTop (𝓝 (if j=0 then 1 else 0)) by
    cases j <;> simpa using h).congr'
  filter_upwards with t
  have hn : ((t+2:ℕ):ℝ) ≠ 0 := by positivity
  rw [one_div, inv_pow, pow_succ]
  field_simp [pow_ne_zero j hn]

/-- At a fixed degree only the linear coefficient survives the rescaling. -/
theorem fixed_low_limit (a : ℕ → ℝ) (h0 : a 0 = 1) (l : ℕ) :
    Tendsto (fun t => lowCoeff a (t+2) l) atTop (𝓝 ((a 1)^l/l.factorial)) := by
  induction l using Nat.strong_induction_on with
  | h l ih =>
    cases l with
    | zero =>
        have he : ∀ t : ℕ, lowCoeff a (t+2) 0 = 1 := by
          intro t
          simp [lowCoeff, coeff_zero_eq_constantCoeff_apply, constantCoeff_mk, h0]
        simp [he]
    | succ l =>
        let w := fun (j t : ℕ) => ((((t+2:ℕ):ℝ)*(j+1)-(l+1)) / ((t+2:ℕ):ℝ)^(j+1))
        have ht : ∀ j ∈ range (l+1), Tendsto
            (fun t => w j t * a (j+1) * lowCoeff a (t+2) (l-j)) atTop
            (𝓝 ((if j=0 then 1 else 0) * a (j+1) * ((a 1)^(l-j)/(l-j).factorial))) := by
          intro j hj
          exact ((rational_weight_limit j l).mul_const _).mul (ih (l-j) (by omega))
        have hs := tendsto_finsetSum (range (l+1)) ht
        have he : (∑ j ∈ range (l+1), (if j=0 then (1:ℝ) else 0) * a (j+1) *
            ((a 1)^(l-j)/(l-j).factorial)) = a 1*((a 1)^l/l.factorial) := by
          rw [sum_range_succ']
          simp
        rw [he] at hs
        have hdiv := hs.div_const ((l:ℝ)+1)
        have he' : a 1 * ((a 1)^l/l.factorial)/((l:ℝ)+1) = (a 1)^(l+1)/(l+1).factorial := by
          rw [Nat.factorial_succ, pow_succ, Nat.cast_mul, Nat.cast_add_one]
          rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
          ring
        rw [he'] at hdiv
        apply hdiv.congr'
        filter_upwards with t
        change (∑ j ∈ range (l+1), w j t * a (j+1) * lowCoeff a (t+2) (l-j)) /
          ((l:ℝ)+1) = lowCoeff a (t+2) (l+1)
        rw [show (∑ j ∈ range (l+1), w j t * a (j+1) * lowCoeff a (t+2) (l-j)) =
            ((l:ℝ)+1) * lowCoeff a (t+2) (l+1) by simpa [w] using (low_recurrence a h0 t l).symm]
        apply (div_eq_iff (by positivity)).mpr
        ring

end A375448Research

namespace A375448Research

open Filter Topology

theorem moving_weight_limit (j : ℕ) :
    Tendsto (fun n : ℕ => (1-(j:ℝ)/n)^(n-j+1)) atTop (𝓝 (Real.exp (-(j:ℝ)))) := by
  let u : ℕ → ℝ := fun n => 1-(j:ℝ)/n
  have hu : Tendsto u atTop (𝓝 1) := by
    simpa [u] using (tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat (j:ℝ))
  have he : Tendsto (fun n => u n^n) atTop (𝓝 (Real.exp (-(j:ℝ)))) := by
    simpa [u, sub_eq_add_neg, neg_div] using Real.tendsto_one_add_div_pow_exp (-(j:ℝ))
  have lim := (he.mul hu).div (hu.pow j) (by simp)
  apply (show Tendsto (fun n => u n ^ n * u n / u n ^ j) atTop
    (𝓝 (Real.exp (-(j:ℝ)))) by simpa [Pi.div_def] using lim).congr'
  filter_upwards [eventually_ge_atTop (j+1)] with n hn
  have hj : j ≤ n := by omega
  have hpos : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hne : u n ≠ 0 := by
    apply ne_of_gt
    dsimp [u]
    have : (j:ℝ) < n := by exact_mod_cast (by omega : j < n)
    exact sub_pos.mpr ((div_lt_one hpos).mpr this)
  change u n^n * u n/u n^j = u n^(n-j+1)
  apply (div_eq_iff (pow_ne_zero j hne)).mpr
  rw [← pow_succ, ← pow_add]
  congr 1
  omega

end A375448Research

namespace A375448Research

open PowerSeries

noncomputable def kernel (r : ℝ) : PowerSeries ℝ :=
  C r * rescale r (rescale 3 (exp ℝ) * mk 1)

noncomputable def inverseKernel (r : ℝ) : PowerSeries ℝ :=
  C r⁻¹ * rescale r (rescale (-3) (exp ℝ) * (1-X))

theorem kernel_inverse (r : ℝ) (hr : r ≠ 0) : kernel r * inverseKernel r = 1 := by
  have hexp : rescale 3 (exp ℝ) * rescale (-3) (exp ℝ) = 1 := by
    rw [exp_mul_exp_eq_exp_add]
    norm_num
  have he : (rescale 3 (exp ℝ) * mk 1) * (rescale (-3) (exp ℝ) * (1-X)) = 1 := by
    calc
      _ = (rescale 3 (exp ℝ) * rescale (-3) (exp ℝ)) *
          ((mk 1 : PowerSeries ℝ)*(1-X)) := by ring
      _ = 1 := by rw [hexp, mk_one_mul_one_sub_eq_one]; simp
  unfold kernel inverseKernel
  rw [mul_mul_mul_comm, ← (C (R := ℝ)).map_mul, ← (rescale r).map_mul, he, mul_inv_cancel₀ hr]
  simp

theorem kernel_coeff (r : ℝ) (j : ℕ) :
    coeff j (kernel r) =
      r^(j+1) * ∑ l ∈ Finset.range (j+1), (3:ℝ)^l / l.factorial := by
  unfold kernel
  rw [coeff_C_mul, coeff_rescale]
  simp only [coeff_mul, coeff_rescale,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_mk, Pi.one_apply,
    mul_one, coeff_exp]
  push_cast
  simp [pow_succ, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

theorem undo_kernel (r : ℝ) (hr : r ≠ 0) (b : PowerSeries ℝ) :
    inverseKernel r * (kernel r*b) = b := by
  rw [← mul_assoc, mul_comm (inverseKernel r), kernel_inverse r hr, one_mul]

end A375448Research

namespace A375448Research

open Filter Topology

/-- A summable change of variables recovers the limiting coefficient from its filtered values. -/
theorem invert_limit (g F : ℕ → ℝ) (C : ℝ)
    (hC : ∀ m, |F m| ≤ C) (hg : Summable (fun j => |g j|))
    (hF : Tendsto F atTop (𝓝 1)) :
    Tendsto (fun m : ℕ => ∑' j, if j ≤ m then g j * F (m-j) else 0)
      atTop (𝓝 (∑' j, g j)) := by
  apply tendsto_tsum_of_dominated_convergence (bound := fun j => |g j| * C) (hg.mul_right C)
  · intro j
    have h := (tendsto_const_nhds (x := g j)).mul (hF.comp (tendsto_sub_atTop_nat j))
    apply (show Tendsto (fun m : ℕ => g j * F (m-j)) atTop (𝓝 (g j)) by simpa using h).congr'
    filter_upwards [eventually_ge_atTop j] with m hm
    simp [hm]
  · have h0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
    filter_upwards with m j
    by_cases h : j ≤ m
    · simpa [h, Real.norm_eq_abs, abs_mul] using
        mul_le_mul_of_nonneg_left (hC (m-j)) (abs_nonneg (g j))
    · simp [h, mul_nonneg (abs_nonneg _) h0]

/-- A uniformly summable majorant allows convergence even with moving bounded coefficients. -/
theorem moving_error (w : ℕ → ℕ → ℝ) (b : ℕ → ℝ) (B : ℝ) (major : ℕ → ℝ)
    (hb : ∀ i, |b i| ≤ B) (hw : ∀ j, Tendsto (fun n => w n j) atTop (𝓝 0))
    (hmajor : Summable major) (hbound : ∀ᶠ n in atTop, ∀ j, |w n j| ≤ major j) :
    Tendsto (fun n => ∑' j, b (n-j)*w n j) atTop (𝓝 0) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb 0)
  have ht : Tendsto (fun n => ∑' j, b (n-j)*w n j) atTop (𝓝 (∑' _ : ℕ, (0:ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence (bound := fun j => B*major j) (hmajor.mul_left B)
    · intro j
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply squeeze_zero (fun i => norm_nonneg _) (fun n => ?_) (by
        simpa using tendsto_const_nhds.mul ((hw j).norm) : Tendsto (fun n => B*‖w n j‖) atTop (𝓝 0))
      simp only [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _)
    · filter_upwards [hbound] with n hn j
      simp only [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hb _) (hn _) (abs_nonneg _) hB
  simpa using ht

end A375448Research

namespace A375448Research

open Filter Topology Asymptotics

theorem equivalence_of_limit (a : ℕ → ℝ) (c : ℝ) (hc : c ≠ 0)
    (ha : Tendsto (fun n : ℕ => a n/(n:ℝ)^(n+1)) atTop (𝓝 c)) :
    IsEquivalent atTop a (fun n : ℕ => c*(n:ℝ)^(n+1)) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have h := ha.div_const c
  simpa [Pi.div_def, div_mul_eq_div_div_swap, hc] using h

end A375448Research

namespace A375448Research
open PowerSeries Filter Topology

noncomputable def term (x : ℝ) (n : ℕ) := x^n / n.factorial
def delay (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => f n

theorem term_sum (x : ℝ) : HasSum (term x) (Real.exp x) := by
  unfold term
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

theorem delay_sum {f : ℕ → ℝ} {x : ℝ} (hf : HasSum f x) : HasSum (delay f) x := by
  apply (hasSum_nat_add_iff' (f := delay f) 1).mp
  simpa [delay] using hf

theorem inv_coeff (r : ℝ) (j : ℕ) :
    coeff j (inverseKernel r) =
      r⁻¹ * (term (-3*r) j - r * delay (term (-3*r)) j) := by
  unfold inverseKernel
  rw [coeff_C_mul, coeff_rescale, mul_sub, mul_one, map_sub]
  cases j with
  | zero => simp [term, delay, coeff_rescale, coeff_exp]
  | succ k =>
    rw [coeff_succ_mul_X]
    simp only [coeff_rescale, coeff_exp, term, delay]
    push_cast
    rw [mul_pow, mul_pow]
    ring

theorem inverse_sum (r : ℝ) : HasSum (fun j => coeff j (inverseKernel r))
    (r⁻¹*(1-r)*Real.exp (-3*r)) := by
  simp_rw [inv_coeff]
  have h := ((term_sum (-3*r)).sub ((delay_sum (term_sum (-3*r))).mul_left r)).mul_left r⁻¹
  rw [show r⁻¹ * (1-r) * Real.exp (-3*r) = r⁻¹*(Real.exp (-3*r)-r*Real.exp (-3*r)) by ring]
  exact h

theorem exact_constant_sum :
    HasSum (fun j => coeff j (inverseKernel (Real.exp (-1))))
      ((Real.exp 1-1)/Real.exp (3*Real.exp (-1))) := by
  convert inverse_sum (Real.exp (-1)) using 1
  rw [show -3*Real.exp (-1) = -(3*Real.exp (-1)) by ring, Real.exp_neg (3*_), Real.exp_neg 1]
  field_simp [Real.exp_ne_zero]

end A375448Research

namespace A375448Research
open PowerSeries Filter Topology

/-- The coefficients of the filtered sequence tending to one imply the project asymptotic. -/
theorem close_from_filtered_limit (a : ℕ → ℝ)
    (b : PowerSeries ℝ)
    (hb : ∀ n : ℕ, 0 < n → coeff n b = a n/(n:ℝ)^(n+1))
    (hl : Tendsto (fun n => coeff n (kernel (Real.exp (-1))*b)) atTop (𝓝 1)) :
    Asymptotics.IsEquivalent atTop a
      (fun n : ℕ => ((Real.exp 1-1)/Real.exp (3*Real.exp (-1)))*(n:ℝ)^(n+1)) := by
  let r := Real.exp (-1)
  let F : ℕ → ℝ := fun n => coeff n (kernel r*b)
  let g : ℕ → ℝ := fun j => coeff j (inverseKernel r)
  let c := (Real.exp 1-1)/Real.exp (3*Real.exp (-1))
  have hs : HasSum g c := exact_constant_sum
  have hpos : 0 < c := div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num))) (Real.exp_pos _)
  apply equivalence_of_limit a c hpos.ne'
  obtain ⟨B,hB⟩ := hl.norm.isBoundedUnder_le.bddAbove_range
  have hbound : ∀ n, |F n| ≤ B := fun n => by
    apply hB
    exact ⟨n, by simp [Real.norm_eq_abs, F, r]⟩
  have ht := invert_limit g F B hbound hs.summable.abs hl
  rw [hs.tsum_eq] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [← hb n (by omega)]
  rw [← undo_kernel r (Real.exp_ne_zero _) b, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [tsum_eq_sum (s := Finset.range (n+1)) (fun j hj => by
    simp only [Finset.mem_range] at hj
    simp [show ¬j ≤ n by omega])]
  apply Finset.sum_congr rfl
  intro j hj
  simp [show j ≤ n by have := Finset.mem_range.mp hj; omega, F, g]

end A375448Research

namespace A375448Research
open PowerSeries Finset Filter Topology

theorem seed_values (a : ℕ → ℝ) (ha : OMA.S_oeis_a375448.IsA375448 a) :
    a 0 = 1 ∧ a 1 = 3 ∧ a 2 = 6 := by
  have h0 := ha 1 (by decide)
  norm_num [sum_range_succ] at h0
  have h1 := ha 2 (by decide)
  norm_num [sum_range_succ, pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    coeff_mk, h0] at h1
  have h1' : a 1 = 3 := by linarith
  have h2 := ha 3 (by decide)
  norm_num [sum_range_succ, pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    coeff_mk, h0, h1'] at h2
  exact ⟨h0, h1', by linarith⟩

noncomputable def block (a : ℕ → ℝ) (n : ℕ) : PowerSeries ℝ :=
  mk (fun i => if i ≤ n/2 then a i/(n:ℝ)^i else 0)

theorem truncated_low_eq (a : ℕ → ℝ) (n l : ℕ) (hl : l ≤ n/2) :
    coeff l (block a n ^ (n-1)) = lowCoeff a n l := by
  let s := mk (fun k => a k / (n:ℝ)^k)
  have hd : (X : PowerSeries ℝ)^(n/2+1) ∣ block a n - s := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    simp [block, s, show i ≤ n/2 by omega]
  have he := X_pow_dvd_iff.mp (hd.trans (sub_dvd_pow_sub_pow _ _ (n-1))) l (by omega)
  exact sub_eq_zero.mp (by simpa [lowCoeff, s] using he)

theorem fixed_prefix_limit (a : ℕ → ℝ) (h0 : a 0 = 1) (j : ℕ) :
    Tendsto (fun t => psum j ((block a (t+2))^((t+2)-1))) atTop
      (𝓝 (∑ l ∈ range j, (a 1)^l/l.factorial)) := by
  apply tendsto_finsetSum
  intro l hl
  apply (fixed_low_limit a h0 l).congr'
  filter_upwards [eventually_ge_atTop (2*l)] with t ht
  exact (truncated_low_eq a (t+2) l (by omega)).symm

theorem fixed_actual_weight_limit (a : ℕ → ℝ) (ha : OMA.S_oeis_a375448.IsA375448 a) (j : ℕ) :
    Tendsto (fun t : ℕ =>
      (1-((j+1:ℕ):ℝ)/((t+2:ℕ):ℝ))^((t+2)-(j+1)+1) *
        psum (j+1) ((block a (t+2))^((t+2)-1))) atTop
        (𝓝 (coeff j (kernel (Real.exp (-1))))) := by
  obtain ⟨h0,h1,_⟩ := seed_values a ha
  have hw := (moving_weight_limit (j+1)).comp (tendsto_add_atTop_nat 2)
  have hl := (fixed_prefix_limit a h0 (j+1))
  rw [h1] at hl
  rw [kernel_coeff, ← Real.exp_nat_mul]
  simp only [mul_neg, mul_one]
  exact hw.mul hl

end A375448Research

namespace A375448Research
open Finset Filter Topology PowerSeries

noncomputable def normalized (a : ℕ → ℝ) (m : ℕ) : ℝ :=
  if m=0 then 0 else a m/(m:ℝ)^(m+1)

noncomputable def remainder (a : ℕ → ℝ) (m : ℕ) : ℝ :=
  psum (m+1) (block a (m+1)^(m+1)) / ((m+1:ℕ):ℝ)^2

noncomputable def actualWeight (a : ℕ → ℝ) (m j : ℕ) : ℝ :=
  if (m+1)/2 < m-j then
    (((m-j:ℕ):ℝ) / ((m+1:ℕ):ℝ))^(m-j+1) * psum (j+1) (block a (m+1)^m)
  else 0

theorem exact_convolution (a : ℕ → ℝ) (ha : OMA.S_oeis_a375448.IsA375448 a) (m : ℕ) :
    1 = remainder a m + ∑ j ∈ range (m+1), normalized a (m-j) * actualWeight a m j := by
  let n := m+1
  have hn : (n:ℝ) ≠ 0 := by dsimp [n]; positivity
  have h := exact_block_equation a ha m
  change (n:ℝ)^2 = psum n (block a n ^ n) + (n:ℝ) *
    ∑ i ∈ range n, (if n/2 < i then a i/(n:ℝ)^i else 0) * psum (n-i) (block a n^m) at h
  change 1 = psum n (block a n^n) / (n:ℝ)^2 + _
  let q := fun i => (if n/2 < i then a i / (n:ℝ)^i else 0) * psum (n-i) (block a n ^ m)
  have hh : 1 = psum n (block a n^n)/(n:ℝ)^2 + (∑ i ∈ range n, q i)/(n:ℝ) := by
    field_simp [hn]
    dsimp only [q]
    nlinarith [h]
  rw [hh]
  congr 1
  rw [← sum_range_reflect q n, sum_div]
  apply sum_congr rfl
  intro j hj
  have hjm : j ≤ m := by have h' := mem_range.mp hj; dsimp [n] at h'; omega
  have hs : n-1-j=m-j := rfl
  have hs' : n-(m-j)=j+1 := by dsimp [n]; omega
  rw [hs]
  by_cases hi : n/2 < m-j
  · have hp : ((m-j:ℕ):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [q, hi, if_pos, hs', actualWeight, normalized,
      if_neg (show m-j ≠ 0 by omega), show (m+1)/2 < m-j from hi]
    change _ = (a (m-j) / _)*(((((m-j:ℕ):ℝ)/(n:ℝ))^(m-j+1))*_)
    rw [div_pow, pow_succ (n:ℝ)]
    field_simp [hp, hn]
    rfl
  · simp [q, actualWeight, hi, n] at *

theorem actual_weight_tendsto (a : ℕ → ℝ) (ha : OMA.S_oeis_a375448.IsA375448 a) (j : ℕ) :
    Tendsto (fun m => actualWeight a m j) atTop (𝓝 (coeff j (kernel (Real.exp (-1))))) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply (fixed_actual_weight_limit a ha j).congr'
  filter_upwards [eventually_ge_atTop (2*j+3)] with t ht
  have hi : (t+1+1)/2 < t+1-j := by omega
  have hh : t+2-(j+1)=t+1-j := by omega
  simp only [actualWeight, hi, if_true, hh]
  congr 2
  have hn : ((t+2:ℕ):ℝ) ≠ 0 := by positivity
  rw [Nat.cast_sub (by omega : j ≤ t+1)]
  push_cast
  field_simp
  ring

end A375448Research

namespace A375448Research
open PowerSeries Finset Filter Topology

noncomputable def mass (k : ℕ) (f : PowerSeries ℝ) :=
  ∑ i ∈ range k, |coeff i f|

theorem mass_nonneg (k : ℕ) (f : PowerSeries ℝ) : 0 ≤ mass k f := sum_nonneg (fun _ _ => abs_nonneg _)

theorem abs_psum_le (k : ℕ) (f : PowerSeries ℝ) : |psum k f| ≤ mass k f :=
  abs_sum_le_sum_abs _ _

theorem mass_mono (f : PowerSeries ℝ) {l k : ℕ} (h : l ≤ k) : mass l f ≤ mass k f :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) (by intros; positivity)

theorem mass_mul (k : ℕ) (f g : PowerSeries ℝ) : mass k (f*g) ≤ mass k f * mass k g := by
  let F : PowerSeries ℝ := mk (fun i => |coeff i f|)
  let G : PowerSeries ℝ := mk (fun i => |coeff i g|)
  calc
    _ ≤ psum k (F*G) := by
      apply sum_le_sum
      intro i hi
      rw [coeff_mul, coeff_mul]
      simpa [F,G, abs_mul] using abs_sum_le_sum_abs
        (fun p : ℕ × ℕ => coeff p.1 f * coeff p.2 g) (antidiagonal i)
    _ = ∑ i ∈ range k, |coeff i f| * mass (k-i) g := by
      rw [psum_convolution]
      simp [F,G,mass,psum]
    _ ≤ ∑ i ∈ range k, |coeff i f| * mass k g := by
      apply sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (mass_mono g (by omega)) (abs_nonneg _)
    _ = _ := by rw [← sum_mul]; rfl

theorem mass_pow (k : ℕ) (f : PowerSeries ℝ) (n : ℕ) : mass k (f^n) ≤ (mass k f)^n := by
  induction n with
  | zero =>
    simp only [pow_zero, mass, coeff_one]
    cases k <;> simp [sum_range_succ']
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (mass_mul _ _ _).trans (mul_le_mul_of_nonneg_right ih (mass_nonneg _ _))

theorem cutoff_moment (i n : ℕ) (hi : 0 < i) (hcut : i ≤ n/2) :
    (n:ℝ) * ((i:ℝ)^(i+1)/(n:ℝ)^i) ≤ (i:ℝ)^2 * (1/2:ℝ)^(i-1) := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hratio : (i:ℝ)/(n:ℝ) ≤ 1/2 := by
    apply (div_le_iff₀ hn).mpr
    have h : 2*i ≤ n := by omega
    have hr : (2:ℝ)*i ≤ n := by exact_mod_cast h
    linarith
  calc
    _ = (i:ℝ)^2 * ((i:ℝ)/(n:ℝ))^(i-1) := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
      simp only [Nat.succ_sub_one, div_pow]
      rw [pow_succ (n:ℝ) j, show j.succ+1=j+2 by omega, pow_add]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio _) (by positivity)

end A375448Research

namespace A375448Research
open PowerSeries Finset

private def momentTail (t : ℝ) : ℝ := 1164+752*t+216*t^2+32*t^3+2*t^4
private theorem momentTail_step (t : ℝ) :
    momentTail t = (t+3)^4 + momentTail (t+1)/2 := by unfold momentTail; ring

theorem truncated_moment (k : ℕ) :
    (∑ i ∈ range k, ((i:ℝ)+3)^4 * (1/2:ℝ)^i) ≤ 1164 := by
  have ht : ∀ m : ℕ, (∑ i ∈ range m, ((i:ℝ)+3)^4 * (1/2:ℝ)^i) +
      momentTail m*(1/2:ℝ)^m = 1164 := by
    intro m
    induction m with
    | zero => norm_num [momentTail]
    | succ m ih =>
      rw [sum_range_succ, pow_succ, Nat.cast_succ, ← ih, momentTail_step (m:ℝ)]
      ring
  have h := ht k
  have hpos : 0 ≤ momentTail k * (1/2:ℝ)^k := by unfold momentTail; positivity
  linarith

theorem high_single_bound (i n : ℕ) (hi : 3 ≤ i) (hcut : i ≤ n/2) (x : ℝ)
    (hx : |x| ≤ 2*(i:ℝ)^(i+1)) :
    (n:ℝ) * |x/(n:ℝ)^i| ≤ (2/(n:ℝ)^2) * (i:ℝ)^4 * (1/2:ℝ)^(i-3) := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hh : 2*i ≤ n := by omega
  have hhr : (2:ℝ)*i ≤ n := by exact_mod_cast hh
  have hr : (i:ℝ)/(n:ℝ) ≤ 1/2 := (div_le_iff₀ hn).mpr (by linarith)
  rw [abs_div, abs_of_pos (pow_pos hn _)]
  calc
    _ ≤ (n:ℝ)*(2*(i:ℝ)^(i+1)/(n:ℝ)^i) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hx (by positivity)) hn.le
    _ = (2/(n:ℝ)^2)*(i:ℝ)^4*((i:ℝ)/(n:ℝ))^(i-3) := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [show 3+j+1=4+j by omega, show 3+j-3=j by omega, div_pow, pow_add (n:ℝ),
        pow_add ((3+j:ℕ):ℝ)]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr _) (by positivity)

theorem linear_mass_bound (a : ℕ → ℝ) (n k : ℕ) (hn : 3 ≤ n) (ha : OMA.S_oeis_a375448.IsA375448 a)
    (hb : ∀ i, 3 ≤ i → i ≤ n/2 → |a i| ≤ 2*(i:ℝ)^(i+1)) :
    mass k (block a n) ≤ 1 + (3+6/(n:ℝ)+2328/(n:ℝ)^2)/(n:ℝ) := by
  obtain ⟨h0,h1,h2⟩ := seed_values a ha
  have hnr : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  let M := fun j : ℕ => (2/(n:ℝ)^3)*(((j:ℝ)+3)^4 * (1/2:ℝ)^j)
  have htail : ∀ j : ℕ, |coeff (3+j) (block a n)| ≤ M j := by
    intro j
    by_cases hc : 3+j ≤ n/2
    · have h := high_single_bound (3+j) n (by omega) hc (a (3+j)) (hb _ (by omega) hc)
      simp only [block, coeff_mk, hc, if_pos]
      have he : n * |a (3+j)/(n:ℝ)^(3+j)| ≤ (n:ℝ) * M j := by
        convert h using 1
        simp [M, Nat.cast_add, add_comm]
        field_simp
        <;> ring
      exact (mul_le_mul_iff_right₀ hnr).mp he
    · simp [block, hc, M]
      positivity
  have hm : mass k (block a n) ≤ mass (3+k) (block a n) := mass_mono _ (by omega)
  apply hm.trans
  unfold mass
  rw [sum_range_add]
  have hz : |coeff 0 (block a n)| = 1 := by simp [block,h0]
  have how : ∀ i : ℕ, |coeff i (block a n)| ≤ |a i/(n:ℝ)^i| := by
    intro i
    by_cases h : i ≤ n/2 <;> simp [block, h]
  have hfirst := how 1
  have hsecond := how 2
  simp [h1,abs_of_nonneg (by positivity : (0:ℝ) ≤ 3/n)] at hfirst
  simp [h2,abs_of_nonneg (by positivity : (0:ℝ) ≤ 6/(n:ℝ)^2)] at hsecond
  have hut : (∑ j ∈ range k, |coeff (3+j) (block a n)|) ≤ (2/(n:ℝ)^3)*1164 := by
    apply (sum_le_sum (fun j _ => htail j)).trans
    dsimp only [M]
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (truncated_moment k) (by positivity)
  rw [coeff_zero_eq_constantCoeff_apply] at hz
  norm_num [sum_range_succ, hz]
  calc
    _ ≤ 1+3/(n:ℝ)+6/(n:ℝ)^2 + 2/(n:ℝ)^3*1164 := by linarith
    _ = _ := by field_simp; ring

theorem block_power_bound (a : ℕ → ℝ) (ha : OMA.S_oeis_a375448.IsA375448 a)
    (n k s : ℕ) (hn : 300 ≤ n) (hs : s ≤ n)
    (hb : ∀ i, 3 ≤ i → i ≤ n/2 → |a i| ≤ 2*(i:ℝ)^(i+1)) :
    |psum k (block a n ^ s)| ≤ 22 := by
  let C : ℝ := 3+6/(n:ℝ)+2328/(n:ℝ)^2
  have hn' : (300:ℝ) ≤ n := by exact_mod_cast hn
  have hnr : (0:ℝ) < n := by linarith
  have hC : C ≤ 3+1/20 := by
    have h1 : 6/(n:ℝ) ≤ 6/300 := by gcongr
    have h2 : 2328/(n:ℝ)^2 ≤ 2328/(300:ℝ)^2 := by gcongr
    dsimp [C]
    linarith
  have he : Real.exp (3 + 1/20) ≤ 22 := by
    rw [Real.exp_add, show (3:ℝ) = (3:ℕ)*1 by norm_num, Real.exp_nat_mul]
    have h1 := Real.exp_one_lt_d9.le
    have h2 := Real.exp_bound_div_one_sub_of_interval (x := (1:ℝ)/20) (by norm_num) (by norm_num)
    calc
      _ ≤ (2.7182818286:ℝ)^3*(1/(1-1/20)) := by gcongr
      _ ≤ 22 := by norm_num
  have hpos : 0 ≤ C := by dsimp [C]; positivity
  calc
    _ ≤ mass k (block a n ^ s) := abs_psum_le _ _
    _ ≤ (mass k (block a n))^s := mass_pow _ _ _
    _ ≤ (1 + C/(n:ℝ))^s := pow_le_pow_left₀ (mass_nonneg _ _)
      (linear_mass_bound a n k (by omega) ha hb) _
    _ ≤ (1 + C/(n:ℝ))^n := pow_le_pow_right₀ (by have := div_nonneg hpos hnr.le; linarith) hs
    _ ≤ (Real.exp (C/n))^n := pow_le_pow_left₀ (by positivity)
      (by simpa [add_comm] using Real.add_one_le_exp (C/n)) _
    _ = Real.exp C := by rw [← Real.exp_nat_mul]; congr 1; field_simp
    _ ≤ _ := (Real.exp_le_exp.mpr hC).trans he

end A375448Research

namespace A375448Research
open PowerSeries Finset Filter Topology

private theorem exponent_bound (x j n : ℝ) (hx : 0 ≤ x) (hj : 0 ≤ j) (hn : 0<n)
    (hh : n ≤ 2*(x+1)) : (x+1)*(-(j+1)/n) ≤ j * (-(1/2)) := by
  rw [← mul_div_assoc, div_le_iff₀ hn]
  nlinarith only [mul_le_mul_of_nonneg_left hh hj, hx]

theorem true_weight_norm (a : ℕ → ℝ) (m j : ℕ) (hm : 300 ≤ m+1)
    (ha : OMA.S_oeis_a375448.IsA375448 a)
    (hb : ∀ i, 3 ≤ i → i ≤ (m+1)/2 → |a i| ≤ 2*(i:ℝ)^(i+1)) :
    |actualWeight a m j| ≤ 22*Real.exp (-(1/2:ℝ))^j := by
  unfold actualWeight
  split_ifs with h
  · have hj : j ≤ m := by omega
    have hn : (0:ℝ) < ((m+1:ℕ):ℝ) := by positivity
    let i := m-j
    let n := m+1
    have hratio : ((i:ℝ)/(n:ℝ)) ≤ Real.exp (-((j:ℝ)+1)/(n:ℝ)) := by
      convert Real.one_sub_le_exp_neg (((j:ℝ)+1)/(n:ℝ)) using 1
      · dsimp [i,n]; rw [Nat.cast_sub hj]; push_cast; field_simp; ring
      · rw [neg_div]
    have hi : (n:ℝ) ≤ 2*((i:ℝ)+1) := by
      have hh : n ≤ 2*(i+1) := by dsimp [n,i]; omega
      exact_mod_cast hh
    have hn' : (0:ℝ)<n := hn
    have hex : (((i:ℝ)/(n:ℝ))^(i+1)) ≤ Real.exp (-(1/2:ℝ))^j := by
      calc
        _ ≤ (Real.exp (-((j:ℝ)+1)/(n:ℝ)))^(i+1) :=
          pow_le_pow_left₀ (by positivity) hratio _
        _ ≤ _ := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp]
          push_cast
          exact exponent_bound i j n (by positivity) (by positivity) hn' hi
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (((m-j:ℕ):ℝ)/((m+1:ℕ):ℝ))^(m-j+1))]
    rw [mul_comm (22:ℝ)]
    exact mul_le_mul hex (block_power_bound a ha (m+1) (j+1) m hm (by omega) hb)
      (abs_nonneg _) (by positivity)
  · simp; positivity

theorem model_weight_norm (j : ℕ) :
    |coeff j (kernel (Real.exp (-1)))| ≤ Real.exp 3 * Real.exp (-1)^j := by
  rw [kernel_coeff]
  let r := Real.exp (-1)
  have hr : r ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hs : HasSum (fun l : ℕ => (3:ℝ)^l/l.factorial) (Real.exp 3) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (3:ℝ)
  have hp : 0 ≤ ∑ l ∈ range (j+1), (3:ℝ)^l/l.factorial := by positivity
  rw [abs_of_nonneg (mul_nonneg (by positivity) hp), mul_comm (Real.exp 3)]
  apply mul_le_mul _ (hs.summable.sum_le_tsum _ (by intros; positivity) |>.trans_eq hs.tsum_eq) hp (by positivity)
  rw [pow_succ]
  exact mul_le_of_le_one_right (by positivity) hr

end A375448Research

namespace A375448Research
open PowerSeries Finset Filter Topology

/-- With the quantitative induction available, the project asymptotic follows. -/
theorem asymptotic_of_numeric_bound (a : ℕ → ℝ) (ha : OMA.S_oeis_a375448.IsA375448 a)
    (hb : ∀ i, 2 ≤ i → |a i| ≤ 2*(i:ℝ)^(i+1)) :
    Asymptotics.IsEquivalent atTop a
      (fun n : ℕ => ((Real.exp 1-1)/Real.exp (3*Real.exp (-1)))*(n:ℝ)^(n+1)) := by
  let b := normalized a
  let r := Real.exp (-1)
  let h := fun j => coeff j (kernel r)
  let model := fun m j : ℕ => if j ≤ m then h j else 0
  let w := fun m j => model m j - actualWeight a m j
  let maj := fun j : ℕ => Real.exp 3*r^j + 22*Real.exp (-(1/2:ℝ))^j
  have hbound : ∀ i, |b i| ≤ 3 := by
    intro i
    obtain ⟨_,h1,_⟩ := seed_values a ha
    rcases i with _|i
    · simp [b,normalized]
    rcases i with _|i
    · norm_num [b,normalized,h1]
    have hd : (0:ℝ) < ((i+2:ℕ):ℝ)^(i+2+1) := by positivity
    simp only [b, normalized, show i+2 ≠ 0 by omega, if_false, abs_div, abs_of_pos hd]
    apply (div_le_iff₀ hd).mpr
    have ha' := hb (i+2) (by omega)
    linarith
  have hw : ∀ j, Tendsto (fun m => w m j) atTop (𝓝 0) := by
    intro j
    have hl := (tendsto_const_nhds (x := h j)).sub (actual_weight_tendsto a ha j)
    have hh : Tendsto (fun m => h j-actualWeight a m j) atTop (𝓝 0) := by simpa [h,r] using hl
    apply hh.congr'
    filter_upwards [eventually_ge_atTop j] with m hm
    simp [w,model,hm]
  have hm : Summable maj := by
    apply Summable.add
    · exact (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left _
    · exact (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left _
  have hdom : ∀ᶠ m in atTop, ∀ j, |w m j| ≤ maj j := by
    filter_upwards [eventually_ge_atTop 300] with m hm' j
    have ht := true_weight_norm a m j (by omega) ha (fun i hi _ => hb i (by omega))
    have hh : |model m j| ≤ Real.exp 3*r^j := by
      by_cases hj : j ≤ m
      · simpa [hj,model,r,h] using model_weight_norm j
      · simp [hj,model,r]; positivity
    exact (abs_sub _ _).trans (add_le_add hh ht)
  have herr := moving_error w b 3 maj hbound hw hm hdom
  have hrem : Tendsto (remainder a) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hlim := ((tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp
      (tendsto_add_atTop_nat 1)).pow 2
    have hh : Tendsto (fun m : ℕ => 22/((m+1:ℕ):ℝ)^2) atTop (𝓝 0) := by
      simpa [Function.comp_def, div_pow, div_eq_mul_inv] using
        (tendsto_const_nhds (x := (22:ℝ))).mul hlim
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hh
    filter_upwards [eventually_ge_atTop 300] with m hm'
    rw [Real.norm_eq_abs, remainder, abs_div, abs_of_nonneg (by positivity : 0 ≤ ((m+1:ℕ):ℝ)^2)]
    exact div_le_div_of_nonneg_right
      (block_power_bound a ha (m+1) (m+1) (m+1) (by omega) le_rfl (fun i hi _ => hb i (by omega)))
      (by positivity)
  apply close_from_filtered_limit a (mk b) (fun n hn => by simp [b,normalized,hn.ne'])
  have ht := ((tendsto_const_nhds (x := (1:ℝ))).sub hrem).add herr
  apply (show Tendsto (fun m : ℕ => 1-remainder a m+∑' j, b (m-j)*w m j) atTop (𝓝 1) by
    simpa using ht).congr'
  filter_upwards with m
  have he := exact_convolution a ha m
  rw [tsum_eq_sum (s := range (m+1)) (fun j hj => by
    have hj' : m < j := by have h' := mem_range.not.mp hj; omega
    simp [w,model,show ¬j ≤ m by omega,actualWeight,Nat.sub_eq_zero_of_le hj'.le])]
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hs : (∑ j ∈ range (m+1), b (m-j)*w m j) =
      (∑ j ∈ range (m+1), h j*b (m-j)) -
        ∑ j ∈ range (m+1), normalized a (m-j)*actualWeight a m j := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro j hj
    have hj' : j ≤ m := by have h' := mem_range.mp hj; omega
    simp [b,w,model,hj',mul_sub,mul_comm]
  rw [hs]
  simp only [coeff_mk]
  change _ = ∑ j ∈ range (m+1), h j*b (m-j)
  linarith

end A375448Research

namespace A375448Research
open Finset

/-- One comparison step for the low coefficients, including the singleton error. -/
theorem comparison_step (l : ℕ) (N n f f' e e' v v' tail T : ℝ)
    (hN : 0 < N) (hn : N ≤ n) (hl : (l:ℝ)+1 ≤ n) (he : 0 ≤ e)
    (hT : |tail| ≤ T) (hF : ((l:ℝ)+1)*f' = 3*f+T)
    (hE : ((l:ℝ)+1)*e' = 3*e)
    (hV : ((l:ℝ)+1)*v' = 3*(1-((l:ℝ)+1)/n)*v + tail)
    (hv : |v| ≤ f) (hd : |v-e| ≤ f-e + e*l*(l+1)/(2*N)) :
    |v'| ≤ f' ∧ |v'-e'| ≤ f'-e' + e'*(l+1)*(l+2)/(2*N) := by
  let L := (l:ℝ)+1
  have hL : 0<L := by dsimp [L]; positivity
  have hnr : 0<n := hN.trans_le hn
  have hfrac : 0 ≤ 1-L/n := sub_nonneg.mpr ((div_le_one hnr).mpr hl)
  have hfrac' : 1-L/n ≤ 1 := by have := div_nonneg hL.le hnr.le; linarith
  have hlin : 0 ≤ 3*(1-L/n) := mul_nonneg (by norm_num) hfrac
  have hlin' : 3*(1-L/n) ≤ 3 := by linarith
  have hcoeff : ∀ x : ℝ, |3*(1-L/n)*x| ≤ 3*|x| := by
    intro x
    rw [abs_mul, abs_of_nonneg hlin]
    exact mul_le_mul_of_nonneg_right hlin' (abs_nonneg _)
  change L*f' = _ at hF
  change L*e' = _ at hE
  change L*v' = _ at hV
  constructor
  · apply (le_of_mul_le_mul_left ?_ hL)
    rw [← abs_of_pos hL, ← abs_mul, abs_of_pos hL, hV, hF]
    exact (abs_add_le _ _).trans (add_le_add ((hcoeff v).trans (by linarith)) hT)
  · apply (le_of_mul_le_mul_left ?_ hL)
    have hid : L*(v'-e') = 3*(1-L/n)*(v-e) - (3*(L/n)*e) + tail := by
      rw [mul_sub, hV, hE]; dsimp [L]; ring
    have hcom : 3*(L/n)*e ≤ 3*(L/N)*e := by
      gcongr
    have hu : L * |v'-e'| ≤ 3*|v-e| + 3*(L/N)*e + T := by
      rw [← abs_of_pos hL, ← abs_mul, abs_of_pos hL, hid]
      have hd' := abs_sub (3*(1-L/n)*(v-e)) (3*(L/n)*e)
      have hp : 0 ≤ 3*(L/n)*e := by positivity
      rw [abs_of_nonneg hp] at hd'
      exact (abs_add_le _ _).trans (add_le_add (hd'.trans (add_le_add (hcoeff _) hcom)) hT)
    apply hu.trans
    calc
      _ ≤ 3*(f-e+e*l*(l+1)/(2*N)) + 3*(L/N)*e+T := by linarith
      _ = L*(f'-e'+e'*(l+1)*(l+2)/(2*N)) := by
        have hh : L*((l:ℝ)+2) = (l:ℝ)*((l:ℝ)+1)+2*L := by dsimp [L]; ring
        rw [mul_add L, mul_sub L, hF, hE]
        rw [show L*(e'*((l:ℝ)+1)*((l:ℝ)+2)/(2*N)) =
            (L*e')*(L*((l:ℝ)+2))/(2*N) by dsimp [L]; ring, hE, hh]
        ring

end A375448Research

namespace A375448Research.Table
open Finset

def vals : List ℚ := [
1/1,
3/1,
113/25,
22809/5000,
11713531/3375000,
344082721/162000000,
3064122023/2812500000,
1229667250555207/2551500000000000,
35928609294679649/191362500000000000,
5010581172014990669/76545000000000000000,
7125594823304479103/344452500000000000000,
1361200924383030163471517/227338650000000000000000000,
9099055755013096513019587/5683466250000000000000000000,
105952800742686028424344711889/265986220500000000000000000000000,
404981197722089864139202775831/4363836430078125000000000000000000,
45478655162542125734262387135293/2234284252200000000000000000000000000,
53073600085862311024595582464540973/12567848918625000000000000000000000000000,
213363366695971583226883323245215098271/256384117939950000000000000000000000000000000,
167032537445627365199748171567842898689/1068267158083125000000000000000000000000000000,
12320658409333859213167015254645486861514861/438416841677314500000000000000000000000000000000000,
6374171246482377609734570638487686253090093/1315250525031943500000000000000000000000000000000000,
74032470528335691522939108288428803713458826769/92067536752236045000000000000000000000000000000000000000,
7330849818155668752035402002571682712288203204491/56966788365446052843750000000000000000000000000000000000000,
125213397310434709885402851848038359885582715751773471/6289133435545244233950000000000000000000000000000000000000000000,
469185414872250296538414300118492460788223504323082587/157228335888631105848750000000000000000000000000000000000000000000,
756121149928531948033490209618540240592519566947040147/1741606182150990710940000000000000000000000000000000000000000000000,
16948848983923171674985961419435068953318977448825226726391/275935729484547590764556250000000000000000000000000000000000000000000000,
109919376662810487900807816826369707974891371268186270257393/12985210799272827800685000000000000000000000000000000000000000000000000000,
395727769875962980233863973951369634199411065489153102293434617/347679019150529964363340875000000000000000000000000000000000000000000000000000,
1809397881989064006112486919620307581015744548693062102812864614809/12099229866438442759844262450000000000000000000000000000000000000000000000000000000,
29081252521432062589909673241090283400898118822491862587581076293/1512403733304805344980532806250000000000000000000000000000000000000000000000000000
]

def f (k : ℕ) : ℚ := vals[k]?.getD 0
def e (k : ℕ) : ℚ := (3:ℚ)^k/k.factorial
def v (k : ℕ) : ℚ := if k=1 then 3 else if k=2 then 6/300 else
  2*(k:ℚ)^(k+1)/300^(k-1)
def tail (l : ℕ) : ℚ := ∑ j ∈ range l, ((j+2:ℕ):ℚ)*v (j+2)*f (l-1-j)
def gap (k : ℕ) : ℚ := f k-e k+e k*k*(k+1)/600
def rBound (j : ℕ) : ℚ := (39/100:ℚ)^j
def aBound (j : ℕ) : ℚ := (37/100:ℚ)^j
def dBound (j : ℕ) : ℚ := rBound j * max ((j:ℚ)^2) (2*j)/540
def fsum (j : ℕ) := ∑ l ∈ range j, f l
def gsum (j : ℕ) := ∑ l ∈ range j, gap l

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem rec_data : (List.range 30).all (fun l =>
    decide (((l:ℚ)+1)*f (l+1)=3*f l+tail l)) = true := by decide +kernel

theorem f_rec (l : ℕ) (hl : l < 30) :
    ((l:ℚ)+1)*f (l+1)=3*f l+tail l :=
  of_decide_eq_true (List.all_eq_true.mp rec_data l (List.mem_range.mpr hl))

theorem f_zero : f 0 = 1 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem error_data :
    (∑ k ∈ range 30, dBound (k+1)*fsum (k+1)) < 39602/1000000 ∧
    (∑ k ∈ range 30, aBound (k+1)*gsum (k+1)) < 15305/1000000 ∧
    (∑ k ∈ range 29, rBound (k+2)*fsum (k+2)) +
      22*(61/100:ℚ)^31/(1-61/100) < 2 := by decide +kernel

end A375448Research.Table

namespace A375448Research
open Finset PowerSeries

private theorem nonlin_input (a : ℕ → ℝ) (ha : OMA.S_oeis_a375448.IsA375448 a)
    (n k : ℕ) (hn : 300 ≤ n) (hk : 2 ≤ k) (hk' : k ≤ n/2)
    (hb : ∀ i, 3 ≤ i → i ≤ n/2 → |a i| ≤ 2*(i:ℝ)^(i+1)) :
    |a k|/(n:ℝ)^(k-1) ≤ ((Table.v k:ℚ):ℝ) := by
  have hn' : (300:ℝ) ≤ n := by exact_mod_cast hn
  by_cases h : k=2
  · subst k
    rw [(seed_values a ha).2.2]
    norm_num [Table.v]
    have h := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 6 by norm_num) (show (0:ℝ)<300 by norm_num) hn'
    norm_num at h
    exact h
  · have hi : 3 ≤ k := by omega
    simp [Table.v,h,show k ≠ 1 by omega]
    gcongr
    exact hb k hi hk'

private theorem real_rec (l : ℕ) (hl : l < 30) :
    ((l:ℝ)+1)*(Table.f (l+1):ℝ) = 3*(Table.f l:ℝ)+(Table.tail l:ℝ) := by
  exact_mod_cast Table.f_rec l hl

theorem small_coefficient_error (a : ℕ → ℝ) (ha : OMA.S_oeis_a375448.IsA375448 a)
    (t : ℕ) (hn : 300 ≤ t+2)
    (hb : ∀ i, 3 ≤ i → i ≤ (t+2)/2 → |a i| ≤ 2*(i:ℝ)^(i+1)) (l : ℕ) (hl : l ≤ 30) :
    |lowCoeff a (t+2) l| ≤ (Table.f l:ℝ) ∧
    |lowCoeff a (t+2) l-(Table.e l:ℝ)| ≤ (Table.gap l:ℝ) := by
  let n := t+2
  have hn' : (300:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  obtain ⟨h0,h1,_⟩ := seed_values a ha
  induction l using Nat.strong_induction_on with
  | h l ih =>
    cases l with
    | zero =>
      simp [lowCoeff, coeff_zero_eq_constantCoeff_apply, constantCoeff_mk, h0,
        Table.f_zero,Table.gap,Table.e]
    | succ l =>
      let w := fun j : ℕ => ((((n:ℝ)*(j+1)-(l+1)) / (n:ℝ)^(j+1)) * a (j+1) * lowCoeff a n (l-j))
      let rest := ∑ j ∈ range l, w (j+1)
      have hrest : |rest| ≤ (Table.tail l:ℝ) := by
        have hh := abs_sum_le_sum_abs (fun j => w (j+1)) (range l)
        apply hh.trans
        simp only [Table.tail,Rat.cast_sum,Rat.cast_mul,Rat.cast_natCast]
        apply sum_le_sum
        intro j hj
        let k := j+2
        have hj' := mem_range.mp hj
        have hk : 2 ≤ k := by dsimp [k]; omega
        have hcut : k ≤ n/2 := by dsimp [k,n]; omega
        have ht := nonlin_input a ha n k hn hk hcut hb
        have hW : 0 ≤ (n:ℝ)*k-(l+1) := by
          have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
          have hl' : (l:ℝ)+1 ≤ 30 := by exact_mod_cast hl
          nlinarith only [mul_nonneg hn0.le (sub_nonneg.mpr hk'),hn',hl']
        have hpre : |(((n:ℝ)*k-(l+1))/(n:ℝ)^k) * a k| ≤ (k:ℝ)*(Table.v k:ℝ) := by
          rw [abs_mul,abs_div,abs_of_nonneg hW,abs_of_pos (pow_pos hn0 k)]
          calc
            _ ≤ ((n:ℝ)*k/(n:ℝ)^k)*|a k| := by gcongr; linarith
            _ = (k:ℝ)*(|a k|/(n:ℝ)^(k-1)) := by
              rw [show (n:ℝ)^k=(n:ℝ)^(k-1)*(n:ℝ) by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]]
              field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity)
        have hv := (ih (l-(j+1)) (by omega) (by omega)).1
        have hp : 0 ≤ (k:ℝ)*(Table.v k:ℝ) := (abs_nonneg _).trans hpre
        have he : l-1-j=l-(j+1) := by omega
        have he' := mul_le_mul hpre hv (abs_nonneg _) hp
        rw [he]
        simpa [w,k,abs_mul,Nat.cast_add_one,add_assoc] using he'
      have hV := low_recurrence a h0 t l
      change ((l+1:ℕ):ℝ)*lowCoeff a n (l+1) = ∑ j ∈ range (l+1), w j at hV
      rw [sum_range_succ'] at hV
      have hsingle : w 0 = 3*(1-((l:ℝ)+1)/n)*lowCoeff a n l := by
        simp [w,h1]
        field_simp
        first | ring | simp
        all_goals simp
      rw [hsingle] at hV
      have hE : ((l:ℝ)+1)*(Table.e (l+1):ℝ)=3*(Table.e l:ℝ) := by
        simp [Table.e,Nat.factorial_succ,pow_succ]
        field_simp
      have he0 : (0:ℝ) ≤ (Table.e l:ℝ) := by simp [Table.e]; positivity
      obtain ⟨hprev,hdelta⟩ := ih l (by omega) (by omega)
      push_cast [Table.gap] at hdelta ⊢
      have hl' : (l:ℝ)+1 ≤ 30 := by exact_mod_cast hl
      have hv' : ((l:ℝ)+1)*lowCoeff a n (l+1) =
          3*(1-((l:ℝ)+1)/n)*lowCoeff a n l + rest := by
        simpa only [Nat.cast_add_one, rest, add_comm (∑ j ∈ range l, w (j+1))] using hV
      have hc := comparison_step l 300 n _ _ _ _ _ _ rest (Table.tail l:ℝ)
          (by norm_num) hn' (hl'.trans (by linarith)) he0 hrest (real_rec l (by omega)) hE hv' hprev
          (show _ from by simpa only [show (2:ℝ)*300=600 by norm_num] using hdelta)
      simpa only [show (2:ℝ)*300=600 by norm_num, add_assoc,one_add_one_eq_two] using hc

end A375448Research

namespace A375448Research
open Finset

theorem log_second_order (x : ℝ) (hx : 0 ≤ x) (hx' : x < 1) :
    x+x^2/2 ≤ -Real.log (1-x) ∧ -Real.log (1-x) ≤ x+x^2/(2*(1-x)) := by
  let f := fun n : ℕ => x^(n+1)/((n:ℝ)+1)
  have hs : HasSum f (-Real.log (1-x)) := Real.hasSum_pow_div_log_of_abs_lt_one (by simpa [abs_of_nonneg hx])
  constructor
  · have h := hs.summable.sum_le_tsum (range 2) (fun i _ => by dsimp [f]; positivity)
    rw [hs.tsum_eq] at h
    norm_num [f,sum_range_succ] at h
    linarith
  · have ht := (hasSum_nat_add_iff' (f := f) 1).mpr hs
    have hg := (hasSum_geometric_of_lt_one hx hx').mul_left (x^2/2)
    have hh : ∀ k : ℕ, f (k+1) ≤ x^2/2*x^k := by
      intro k
      dsimp [f]
      rw [show k+1+1=k+2 by omega, pow_add]
      push_cast
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg x) (pow_nonneg hx k)) (Nat.cast_nonneg (α := ℝ) k)]
    have h := ht.summable.tsum_le_tsum hh hg.summable
    rw [ht.tsum_eq, hg.tsum_eq] at h
    simpa [f, div_eq_mul_inv, mul_add, mul_comm, mul_left_comm, mul_assoc, add_comm,
      sub_le_iff_le_add] using h

/-- The logarithmic gain caused by replacing a finite power with its exponential limit. -/
theorem log_gain (x : ℝ) (hx : 0 ≤ x) (hx' : x < 1) :
    0 ≤ (1-x)*Real.log (1-x)+x ∧
      (1-x)*Real.log (1-x)+x ≤ x^2/(2*(1-x)) := by
  have hp : 0<1-x := by linarith
  have hs := log_second_order x hx hx'
  have hlo := Real.one_sub_inv_le_log_of_pos hp
  constructor
  · have h := mul_le_mul_of_nonneg_left hlo hp.le
    have hv : (1-x)*(1-(1-x)⁻¹) = -x := by field_simp; ring
    rw [hv] at h
    linarith
  · apply (le_div_iff₀ (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_left hs.1 (mul_nonneg (show 0 ≤ (2:ℝ) by norm_num) (sq_nonneg (1-x)))
    nlinarith only [h,sq_nonneg (x*x)]

theorem log_weight_band (n j : ℝ) (hj : 0 ≤ j) (hjn : j<n) :
    -(j/(n-j)) ≤ (n-j+1)*Real.log (1-j/n)+j ∧
    (n-j+1)*Real.log (1-j/n)+j ≤ j^2/(2*(n-j)) := by
  have hn : 0<n := lt_of_le_of_lt hj hjn
  have hd : 0<n-j := sub_pos.mpr hjn
  have hx : 0 ≤ j/n := div_nonneg hj hn.le
  have hx' : j/n<1 := (div_lt_one hn).mpr hjn
  have hs := log_gain (j/n) hx hx'
  have he : (n-j+1)*Real.log (1-j/n)+j =
      n*((1-j/n)*Real.log (1-j/n)+j/n)+Real.log (1-j/n) := by field_simp; ring
  have hlo : -(j/(n-j)) ≤ Real.log (1-j/n) := by
    convert Real.one_sub_inv_le_log_of_pos (sub_pos.mpr hx') using 1
    field_simp
    <;> ring
  have hhi : Real.log (1-j/n) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  rw [he]
  constructor
  · linarith [mul_nonneg hn.le hs.1]
  · have h := mul_le_mul_of_nonneg_left hs.2 hn.le
    have h' : n*((j/n)^2/(2*(1-j/n))) = j^2/(2*(n-j)) := by field_simp
    rw [h'] at h
    linarith

private theorem exp_cycle (a b : ℝ) (hab : a ≤ b) :
    Real.exp b-Real.exp a ≤ Real.exp b*(b-a) := by
  have h := Real.add_one_le_exp (a-b)
  have hprod := mul_le_mul_of_nonneg_left h (Real.exp_pos b).le
  rw [← Real.exp_add, show b+(a-b)=a by ring] at hprod
  linarith

theorem exp_diff_bound (a b C : ℝ) (ha : Real.exp a ≤ C) (hb : Real.exp b ≤ C) :
    |Real.exp a-Real.exp b| ≤ C*|a-b| := by
  rcases le_total a b with hab|hba
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hab)), abs_of_nonpos (sub_nonpos.mpr hab)]
    simp only [neg_sub]
    exact (exp_cycle a b hab).trans (mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hab))
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba)), abs_of_nonneg (sub_nonneg.mpr hba)]
    exact (exp_cycle b a hba).trans (mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hba))

private theorem exp_threshold : Real.exp (-(17/18:ℝ)) ≤ 39/100 := by
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  let x : ℝ := 17/18
  have hs : HasSum (fun l : ℕ => x^l/l.factorial) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have xx : 0≤x := by norm_num [x]
  have h := (hs.summable.sum_le_tsum (range 7) (fun l _ => by positivity)).trans_eq hs.tsum_eq
  apply le_trans _ h
  norm_num [x,sum_range_succ,Nat.factorial_succ]

theorem sharp_weight (n j : ℕ) (hn : 300 ≤ n) (hj : 1 ≤ j) (hJ : j ≤ 30) :
    let c := (1-(j:ℝ)/n)^(n-j+1)
    c ≤ (39/100:ℝ)^j ∧ |c-(Real.exp (-1))^j| ≤
        (39/100:ℝ)^j * (max ((j:ℝ)^2) (2*j))/(2*(300-30)) := by
  let a : ℝ := ((n:ℝ)-j+1)*Real.log (1-(j:ℝ)/n)
  have hnj : j < n := by omega
  have hnj' : (j:ℝ)<n := by exact_mod_cast hnj
  have hpos : (0:ℝ)<n := by positivity
  have hgap : (270:ℝ) ≤ (n:ℝ)-j := by
    have hh : j+270 ≤ n := by omega
    have h' : (j:ℝ)+270 ≤ n := by exact_mod_cast hh
    linarith
  have he : (1-(j:ℝ)/n)^(n-j+1) = Real.exp a := by
    have hd : ((n-j+1:ℕ):ℝ)=(n:ℝ)-j+1 := by rw [Nat.cast_add_one, Nat.cast_sub hnj.le]
    change _ = Real.exp (((n:ℝ)-j+1)*Real.log (1-(j:ℝ)/n))
    rw [← hd, Real.exp_nat_mul, Real.exp_log (sub_pos.mpr ((div_lt_one hpos).mpr hnj'))]
  have hb := log_weight_band n j (by positivity) hnj'
  change -((j:ℝ)/(n-j)) ≤ a+j ∧ a+j ≤ (j:ℝ)^2/(2*(n-j)) at hb
  have hhi : a+j ≤ (j:ℝ)^2/(2*270) := hb.2.trans (by gcongr)
  have hlo : -((j:ℝ)/270) ≤ a+j := le_trans (by gcongr) hb.1
  have hJr : (j:ℝ) ≤ 30 := by exact_mod_cast hJ
  have hc : Real.exp a ≤ (39/100:ℝ)^j := by
    apply le_trans _ (pow_le_pow_left₀ (Real.exp_pos _).le exp_threshold j)
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    nlinarith only [hhi, mul_le_mul_of_nonneg_left hJr (by positivity : (0:ℝ) ≤ j)]
  have hr : Real.exp (-(j:ℝ)) ≤ (39/100:ℝ)^j := by
    apply le_trans _ (pow_le_pow_left₀ (Real.exp_pos _).le exp_threshold j)
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    linarith [Nat.cast_nonneg (α := ℝ) j]
  dsimp only
  rw [he, ← Real.exp_nat_mul, mul_neg, mul_one]
  refine ⟨hc,(exp_diff_bound _ _ _ hc hr).trans ?_⟩
  rw [sub_neg_eq_add, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply abs_le.mpr
  constructor
  · apply le_trans _ hlo
    have := le_max_right ((j:ℝ)^2) (2*j)
    linarith
  · have hm : (j:ℝ)^2 ≤ max ((j:ℝ)^2) (2*j) := le_max_left _ _
    have hg : (0:ℝ) ≤ 2*270 := by norm_num
    norm_num only [show (300:ℝ)-30=270 by norm_num]
    exact hhi.trans (by simpa only [show (2:ℝ)*270=540 by norm_num] using div_le_div_of_nonneg_right hm hg)

end A375448Research

namespace A375448Research
open Finset PowerSeries

theorem exp_numeric :
    Real.exp (-1) ≤ 37/100 ∧ Real.exp (-(1/2:ℝ)) ≤ 61/100 ∧
    Real.exp 3 ≤ 21 ∧ Real.exp (3*Real.exp (-1)) ≤ 306/100 ∧
    (Real.exp 1-1)/Real.exp (3*Real.exp (-1)) ≤ 58/100 := by
  have he1 := Real.exp_one_lt_d9.le
  have he2 := Real.exp_one_gt_d9.le
  have hr : Real.exp (-1) ≤ 37/100 := by rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
  have hs : Real.exp (-(1/2:ℝ)) ≤ 61/100 := by
    rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have h := (term_sum (1/2)).summable.sum_le_tsum (range 5) (fun i _ => by simp [term]; positivity)
    rw [(term_sum (1/2)).tsum_eq] at h
    norm_num [term,sum_range_succ,Nat.factorial_succ] at h ⊢
    linarith
  have he3 : Real.exp 3 ≤ 21 := by
    rw [show (3:ℝ) = (3:ℕ)*1 by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le he1 3).trans (by norm_num)
  have he4 : Real.exp (3*Real.exp (-1)) ≤ 306/100 := by
    calc
      _ ≤ Real.exp (1+11/100) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 2.7182818286 * (1/(1-11/100)) := by rw [Real.exp_add]; gcongr; exact Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
      _ ≤ _ := by norm_num
  refine ⟨hr,hs,he3,he4,?_⟩
  have hlo : 11/10 ≤ 3*Real.exp (-1) := by rw [Real.exp_neg]; field_simp; linarith
  have hl' := Real.exp_le_exp.mpr hlo
  have hl := (term_sum (11/10)).summable.sum_le_tsum (range 5) (fun i _ => by simp [term]; positivity)
  rw [(term_sum (11/10)).tsum_eq] at hl
  norm_num [term,sum_range_succ,Nat.factorial_succ] at hl
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  linarith

noncomputable def leadingWeight (n : ℕ) : ℝ := (1-1/(n:ℝ))^n
noncomputable def align (n : ℕ) : ℝ := Real.exp (-1)/leadingWeight n

theorem align_bounds (n : ℕ) (hn : 300 ≤ n) : 1 ≤ align n ∧ align n ≤ 1002/1000 := by
  have hn' : (300:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hx : (1:ℝ)/n < 1 := (div_lt_one hp).mpr (by linarith)
  have hs := log_second_order (1/(n:ℝ)) (by positivity) hx
  have hlog : -1-(n:ℝ)*Real.log (1-1/(n:ℝ)) ≤ 1/(2*((n:ℝ)-1)) := by
    have hh := mul_le_mul_of_nonneg_left hs.2 hp.le
    have hid : (n:ℝ)*(1/(n:ℝ)+(1/(n:ℝ))^2/(2*(1-1/(n:ℝ))))=1+1/(2*((n:ℝ)-1)) := by
      field_simp [show (n:ℝ) - 1 ≠ 0 by linarith]
      <;> ring
    rw [hid] at hh
    linarith
  have hge : 0 ≤ -1-(n:ℝ)*Real.log (1-1/(n:ℝ)) := by
    have hh := Real.log_le_sub_one_of_pos (sub_pos.mpr hx)
    have hid : (n:ℝ)*(1-1/(n:ℝ)-1) = -1 := by field_simp; ring
    linarith [mul_le_mul_of_nonneg_left hh hp.le]
  have he : align n = Real.exp (-1-(n:ℝ)*Real.log (1-1/(n:ℝ))) := by
    unfold align leadingWeight
    rw [Real.exp_sub,Real.exp_nat_mul,Real.exp_log (sub_pos.mpr hx)]
  rw [he]
  refine ⟨Real.one_le_exp_iff.mpr hge,?_⟩
  have hh : 1/(2*((n:ℝ)-1)) ≤ 1/598 := by gcongr; linarith
  calc
    _ ≤ Real.exp (1/598) := Real.exp_le_exp.mpr (hlog.trans hh)
    _ ≤ 1/(1-1/598) := Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
    _ ≤ _ := by norm_num

end A375448Research

namespace A375448Research
open Finset PowerSeries

private theorem short_prefix (a : ℕ → ℝ) (ha : OMA.S_oeis_a375448.IsA375448 a)
    (m j : ℕ) (hm : 300 ≤ m+1) (hj : j ≤ 30)
    (hb : ∀ i, 3 ≤ i → i ≤ (m+1)/2 → |a i| ≤ 2*(i:ℝ)^(i+1)) :
    let P := psum j (block a (m+1)^m)
    let T := ∑ l ∈ range j, (3:ℝ)^l/l.factorial
    |P| ≤ (Table.fsum j:ℝ) ∧ |P-T| ≤ (Table.gsum j:ℝ) := by
  let v := fun l => coeff l (block a (m+1)^m)
  have h : ∀ l ∈ range j, |v l| ≤ (Table.f l:ℝ) ∧
      |v l-(3:ℝ)^l/l.factorial| ≤ (Table.gap l:ℝ) := by
    intro l hl
    have hi := mem_range.mp hl
    have hcut : l ≤ (m+1)/2 := by omega
    have hh := small_coefficient_error a ha (m-1) (by omega)
      (by simpa only [show m-1+2=m+1 by omega] using hb) l (by omega)
    have hv : v l = lowCoeff a (m+1) l := by
      simpa [v] using truncated_low_eq a (m+1) l hcut
    rw [hv]
    simpa [Table.e,show m-1+2=m+1 by omega] using hh
  dsimp only
  constructor
  · apply (abs_sum_le_sum_abs v (range j)).trans
    simp only [Table.fsum,Rat.cast_sum]
    exact sum_le_sum (fun l hl => (h l hl).1)
  · unfold psum
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    simp only [Table.gsum,Rat.cast_sum]
    exact sum_le_sum (fun l hl => (h l hl).2)

theorem short_weight_error (a : ℕ → ℝ) (ha : OMA.S_oeis_a375448.IsA375448 a)
    (m d : ℕ) (hm : 300 ≤ m+1) (hd : d < 30)
    (hb : ∀ i, 3 ≤ i → i ≤ (m+1)/2 → |a i| ≤ 2*(i:ℝ)^(i+1)) :
    let j := d+1
    let h := coeff d (kernel (Real.exp (-1)))
    let w := actualWeight a m d
    |w| ≤ (Table.rBound j * Table.fsum j : ℚ) ∧
    |h-w| ≤ ((Table.dBound j * Table.fsum j + Table.aBound j * Table.gsum j : ℚ):ℝ) := by
  let j := d+1
  let n := m+1
  let c := (1-(j:ℝ)/(n:ℝ))^(n-j+1)
  let r := Real.exp (-1)
  let P := psum j (block a n^m)
  let T := ∑ l ∈ range j, (3:ℝ)^l/l.factorial
  have hw : actualWeight a m d = c*P := by
    have hcut : (m+1)/2 < m-d := by omega
    simp only [actualWeight,hcut,if_true]
    dsimp [c,P,j,n]
    rw [show m+1-(d+1)=m-d by omega]
    congr 2
    rw [Nat.cast_sub (by omega : d ≤ m)]
    push_cast
    field_simp
    ring
  have hpos : 0 ≤ c := by
    dsimp [c]
    apply pow_nonneg
    apply sub_nonneg.mpr
    apply (div_le_one (by dsimp [n]; positivity)).mpr
    exact_mod_cast (show j ≤ n by dsimp [j,n]; omega)
  obtain ⟨hc,hcd⟩ := sharp_weight n j hm (by dsimp [j]; omega) (by dsimp [j]; omega)
  obtain ⟨hP,hD⟩ := short_prefix a ha m j hm (by dsimp [j]; omega) hb
  have hc' : c ≤ (Table.rBound j:ℝ) := by simpa [c,Table.rBound] using hc
  have hd' : |c-r^j| ≤ (Table.dBound j:ℝ) := by norm_num [c,r,Table.dBound,Table.rBound] at hcd ⊢; exact hcd
  have hr' : r^j ≤ (Table.aBound j:ℝ) := by
    simpa [r,Table.aBound] using pow_le_pow_left₀ (Real.exp_pos _).le exp_numeric.1 j
  have hh : coeff d (kernel r) = r^j*T := kernel_coeff _ _
  dsimp only
  rw [hw,show coeff d (kernel (Real.exp (-1))) = r^j*T from hh]
  constructor
  · rw [abs_mul,abs_of_nonneg hpos]
    push_cast
    exact mul_le_mul hc' hP (abs_nonneg _) (hpos.trans hc')
  · have he : r^j*T-c*P = (r^j-c)*P + r^j*(T-P) := by ring
    rw [he]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_sub_comm (r^j) c,abs_sub_comm T P,abs_of_nonneg (pow_nonneg (Real.exp_pos _).le _)]
    push_cast
    exact add_le_add (mul_le_mul hd' hP (abs_nonneg _) ((abs_nonneg _).trans hd'))
      (mul_le_mul hr' hD (abs_nonneg _) ((pow_nonneg (Real.exp_pos _).le _).trans hr'))

end A375448Research

namespace A375448Research
open PowerSeries Finset

noncomputable def filtered (a : ℕ → ℝ) (m : ℕ) : ℝ :=
  coeff m (kernel (Real.exp (-1)) * mk (normalized a))

theorem filtered_sum (a : ℕ → ℝ) (m : ℕ) :
    filtered a m = ∑ d ∈ range (m+1), normalized a (m-d)*coeff d (kernel (Real.exp (-1))) := by
  simp only [filtered, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_mk]
  exact sum_congr rfl (by intro x hx; ring)

theorem normalized_two (a : ℕ → ℝ) (i : ℕ) (hi : 2 ≤ i)
    (h : |a i| ≤ 2*(i:ℝ)^(i+1)) : |normalized a i| ≤ 2 := by
  have hp : (0:ℝ) < (i:ℝ)^(i+1) := pow_pos (Nat.cast_pos.mpr (by omega)) _
  simp only [normalized,if_neg (by omega : i ≠ 0),abs_div,abs_of_pos hp]
  exact (div_le_iff₀ hp).mpr h

theorem normalized_three (a : ℕ → ℝ) (ha : OMA.S_oeis_a375448.IsA375448 a) (i : ℕ)
    (h : 2 ≤ i → |a i| ≤ 2*(i:ℝ)^(i+1)) : |normalized a i| ≤ 3 := by
  rcases i with _|i
  · simp [normalized]
  rcases i with _|i
  · norm_num [normalized,(seed_values a ha).2.1]
  · exact (normalized_two a _ (by omega) (h (by omega))).trans (by norm_num)

theorem alignment_at_zero (a : ℕ → ℝ) (ha : OMA.S_oeis_a375448.IsA375448 a)
    (m : ℕ) (hm : 300 ≤ m+1) :
    align (m+1)*actualWeight a m 0 = coeff 0 (kernel (Real.exp (-1))) := by
  have hi : (m+1)/2 < m := by omega
  have hp : (0:ℝ) < 1-1/((m+1:ℕ):ℝ) := by
    apply sub_pos.mpr
    apply (div_lt_one (by positivity)).mpr
    exact_mod_cast (by omega : 1 < m+1)
  have hh : (m:ℝ)/((m+1:ℕ):ℝ)=1-1/((m+1:ℕ):ℝ) := by push_cast; field_simp; ring
  have hc : constantCoeff (block a (m+1)) = 1 := by simp [block,constantCoeff_mk,(seed_values a ha).1]
  simp [align,leadingWeight,actualWeight,hi,psum,hc,kernel_coeff,hh,show (m:ℝ)/((m:ℝ)+1)=1-1/((m:ℝ)+1) by push_cast at hh; exact hh]
  <;> field_simp [by simpa using hp.ne']
  simp only [add_sub_cancel_right]
  apply div_self
  apply pow_ne_zero
  apply div_ne_zero
  · exact Nat.cast_ne_zero.mpr (by omega)
  · positivity

theorem filtered_rough (a : ℕ → ℝ) (m : ℕ) (hb : ∀ i ≤ m, |normalized a i| ≤ 3) :
    |filtered a m| ≤ 110 := by
  let r := Real.exp (-1)
  have hr : r ≤ 37/100 := exp_numeric.1
  have hpos : 0 ≤ r := (Real.exp_pos _).le
  have hs := hasSum_geometric_of_lt_one hpos (show r<1 by linarith)
  have hsum := (hs.summable.sum_le_tsum (range (m+1)) (fun i _ => pow_nonneg hpos i)).trans_eq hs.tsum_eq
  rw [filtered_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ d ∈ range (m+1), 63*r^d := by
      apply sum_le_sum
      intro d hd
      rw [abs_mul]
      have hh := model_weight_norm d
      calc
        _ ≤ 3*(Real.exp 3*r^d) := mul_le_mul (hb _ (by omega)) hh (abs_nonneg _) (by norm_num)
        _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right exp_numeric.2.2.1 (pow_nonneg hpos d)]
    _ ≤ 63 * (1-r)⁻¹ := by rw [← mul_sum]; linarith
    _ ≤ 110 := by rw [← div_eq_mul_inv]; apply (div_le_iff₀ (by linarith)).mpr; linarith

end A375448Research

namespace A375448Research
open Finset PowerSeries

def smallCap (d : ℕ) : ℚ :=
  if d=0 then 0 else
  let j := d+1
  2*(Table.dBound j *Table.fsum j+Table.aBound j *Table.gsum j+
    (2/1000)*Table.rBound j*Table.fsum j)

def tailCap (d : ℕ) : ℚ :=
  63*(37/100:ℚ)^d + (3*(1002/1000)*22)*(61/100:ℚ)^d

def cap (d : ℕ) : ℚ := if d < 30 then smallCap d else tailCap d

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem cap_constant :
    (∑ d ∈ range 30, smallCap d) + 63*(37/100:ℚ)^30/(1-37/100) +
    (3*(1002/1000)*22)*(61/100:ℚ)^30/(1-61/100) +
    (1002/1000)*22/300^2+2/1000 < 121/1000 := by decide +kernel

private theorem partial_geometric (r : ℝ) (h : 0 ≤ r) (h' : r < 1) (n : ℕ) :
    ∑ j ∈ range n, r^j ≤ 1/(1-r) := by
  have hs := hasSum_geometric_of_lt_one h h'
  simpa using (hs.summable.sum_le_tsum (range n) (fun i _ => pow_nonneg h i)).trans_eq hs.tsum_eq

private theorem cap_sum (m : ℕ) (hm : 30 ≤ m+1) :
    (∑ d ∈ range (m+1), (cap d:ℝ)) + (1002/1000)*22/300^2+2/1000 ≤ 121/1000 := by
  let k := m+1-30
  have hr : (∑ i ∈ range k, (37/100:ℝ)^i) ≤ 1/(1-37/100) := partial_geometric _ (by norm_num) (by norm_num) _
  have hs : (∑ i ∈ range k, (61/100:ℝ)^i) ≤ 1/(1-61/100) := partial_geometric _ (by norm_num) (by norm_num) _
  have he : (∑ d ∈ range (m+1), (cap d:ℝ)) =
      (∑ d ∈ range 30, (smallCap d:ℝ)) +
      63*(37/100:ℝ)^30 * (∑ i ∈ range k, (37/100:ℝ)^i) +
      (3*(1002/1000)*22)*(61/100:ℝ)^30 * (∑ i ∈ range k, (61/100:ℝ)^i) := by
    rw [show m+1=30+k by dsimp [k]; omega,sum_range_add]
    have hh : (∑ x ∈ range 30, (cap x:ℝ)) = ∑ x ∈ range 30, (smallCap x:ℝ) :=
      sum_congr rfl (fun i hi => by simp [cap,mem_range.mp hi])
    rw [hh,add_assoc,mul_sum,mul_sum,← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro i hi
    simp [cap,tailCap,pow_add,mul_assoc,show ¬30+i < 30 by omega]
  rw [he]
  have hu := cap_constant.le
  have hh : (∑ d ∈ range 30, (smallCap d:ℝ)) + 63*(37/100:ℝ)^30/(1-37/100) +
      (3*(1002/1000)*22)*(61/100:ℝ)^30/(1-61/100) + (1002/1000)*22/300^2+2/1000 ≤ 121/1000 := by
    have hhcast := (Rat.cast_le (K := ℝ)).mpr hu
    push_cast at hhcast
    exact hhcast
  apply le_trans _ hh
  gcongr <;> first | simpa [div_eq_mul_inv,mul_assoc] using
    (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 63*(37/100:ℝ)^30)) | simpa [div_eq_mul_inv,mul_assoc] using
    (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (3*(1002/1000)*22)*(61/100:ℝ)^30))

private theorem each_error (a : ℕ → ℝ) (ha : OMA.S_oeis_a375448.IsA375448 a)
    (m : ℕ) (hm : 300 ≤ m+1) (prev : ∀ i, 2 ≤ i → i < m → |a i| ≤ 2*(i:ℝ)^(i+1))
    (d : ℕ) (hd : d ≤ m) :
    |normalized a (m-d)*(coeff d (kernel (Real.exp (-1))) - align (m+1)*actualWeight a m d)| ≤ (cap d:ℝ) := by
  let h := coeff d (kernel (Real.exp (-1)))
  let w := actualWeight a m d
  let L := align (m+1)
  have hprev : ∀ i, 3 ≤ i → i ≤ (m+1)/2 → |a i| ≤ 2*(i:ℝ)^(i+1) :=
    fun i hi hc => prev i (by omega) (by omega)
  obtain ⟨hL,hL'⟩ := align_bounds (m+1) hm
  change 1 ≤ L at hL
  change L ≤ _ at hL'
  by_cases hz : d=0
  · subst d
    rw [alignment_at_zero a ha m hm]
    simp [cap,smallCap]
  have hi : m-d < m := by omega
  rw [abs_mul]
  by_cases hs : d < 30
  · have hb := normalized_two a (m-d) (by omega) (prev _ (by omega) hi)
    obtain ⟨h0,h1⟩ := short_weight_error a ha m d hm hs hprev
    change |w| ≤ _ at h0
    change |h-w| ≤ _ at h1
    have he : h-L*w=(h-w)+(1-L)*w := by ring
    have hlambda : |1-L| ≤ 2/1000 := by rw [abs_of_nonpos (by linarith)]; linarith
    have hdiff : |h-L*w| ≤ (Table.dBound (d+1)*Table.fsum (d+1) + Table.aBound (d+1)*Table.gsum (d+1):ℚ) +
        (2/1000:ℝ)*((Table.rBound (d+1)*Table.fsum (d+1):ℚ):ℝ) := by
      rw [he]
      apply (abs_add_le _ _).trans
      rw [abs_mul]
      exact add_le_add h1 (mul_le_mul hlambda h0 (abs_nonneg _) (by norm_num))
    change |normalized a (m-d)| * |h-L*w| ≤ _
    have H := mul_le_mul hb hdiff (abs_nonneg _) (by norm_num)
    simpa [cap,hs,smallCap,hz,mul_assoc] using H
  · have hb := normalized_three a ha (m-d) (fun h' => prev _ h' hi)
    have hmod : |h| ≤ 21*(37/100:ℝ)^d :=
      (model_weight_norm d).trans (mul_le_mul exp_numeric.2.2.1
        (pow_le_pow_left₀ (Real.exp_pos _).le exp_numeric.1 _) (by positivity) (by norm_num))
    have hact : |w| ≤ 22*(61/100:ℝ)^d :=
      (true_weight_norm a m d hm ha hprev).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le exp_numeric.2.1 _) (by norm_num))
    have he := abs_sub h (L*w)
    rw [abs_mul,abs_of_nonneg (show 0 ≤ L by linarith)] at he
    have hu := he.trans (add_le_add hmod (mul_le_mul hL' hact (abs_nonneg _) (by norm_num)))
    change |normalized a (m-d)| * |h-L*w| ≤ _
    have hh := mul_le_mul hb hu (abs_nonneg _) (by norm_num)
    apply hh.trans_eq
    simp [cap,hs,tailCap]
    ring

theorem filtered_error (a : ℕ → ℝ) (ha : OMA.S_oeis_a375448.IsA375448 a)
    (m : ℕ) (hm : 300 ≤ m+1) (prev : ∀ i, 2 ≤ i → i < m → |a i| ≤ 2*(i:ℝ)^(i+1)) :
    |filtered a m-1| ≤ 121/1000 := by
  let L := align (m+1)
  let b := fun d => normalized a (m-d)
  let h := fun d => coeff d (kernel (Real.exp (-1)))
  let w := actualWeight a m
  let E := remainder a m
  let t := ∑ d ∈ range (m+1), b d*(h d-L*w d)
  have hsplit : t = filtered a m - L * (∑ d ∈ range (m+1), b d*w d) := by
    rw [filtered_sum,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl (by intros; dsimp [b,h,w]; ring)
  have he := exact_convolution a ha m
  change 1 = E + (∑ d ∈ range (m+1), b d*w d) at he
  have hid : filtered a m-1 = t - L*E + (L-1) := by rw [hsplit]; linear_combination -L * he
  obtain ⟨hL,hL'⟩ := align_bounds (m+1) hm
  change 1 ≤ L at hL
  change L ≤ _ at hL'
  have ht : |t| ≤ ∑ d ∈ range (m+1), (cap d:ℝ) := (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (fun d hd => each_error a ha m hm prev d (by have := mem_range.mp hd; omega)))
  have hE : |E| ≤ 22/(300:ℝ)^2 := by
    have hh := block_power_bound a ha (m+1) (m+1) (m+1) hm le_rfl
      (fun i hi hc => prev _ (by omega) (by omega))
    dsimp [E,remainder]
    rw [abs_div,abs_of_nonneg (by positivity : 0 ≤ ((m+1:ℕ):ℝ)^2)]
    calc
      _ ≤ 22/((m+1:ℕ):ℝ)^2 := div_le_div_of_nonneg_right hh (by positivity)
      _ ≤ _ := by gcongr; exact_mod_cast hm
  have hu : |L*E| ≤ (1002/1000:ℝ)*(22/300^2) := by rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ L)]; exact mul_le_mul hL' hE (abs_nonneg _) (by norm_num)
  rw [hid]
  apply (abs_add_le _ _).trans
  have hh := abs_sub t (L*E)
  have hl : |L-1| ≤ 2/1000 := by rw [abs_of_nonneg (by linarith)]; linarith
  linarith [cap_sum m (by omega)]

end A375448Research

namespace A375448Research
open Finset PowerSeries

noncomputable def inverseMajor (j : ℕ) : ℝ :=
  let r := Real.exp (-1)
  let y := 3*r
  Real.exp 1 * (term y j + r * delay (term y) j)

theorem inverse_dominated (j : ℕ) :
    |coeff j (inverseKernel (Real.exp (-1)))| ≤ inverseMajor j := by
  let r := Real.exp (-1)
  have hr : 0 ≤ r := (Real.exp_pos _).le
  have hd : ∀ k : ℕ, |term (-3*r) k| = term (3*r) k := by
    intro k
    simp [term, abs_div, abs_pow, abs_mul, abs_of_nonneg hr]
  have hh : |delay (term (-3*r)) j| = delay (term (3*r)) j := by
    cases j with
    | zero => simp [delay]
    | succ k => exact hd k
  have hu := abs_sub (term (-3*r) j) (r*delay (term (-3*r)) j)
  rw [hd,abs_mul,abs_of_nonneg hr,hh] at hu
  rw [inv_coeff,abs_mul]
  change |r⁻¹| * _ ≤ Real.exp 1 * _
  rw [abs_of_nonneg (inv_nonneg.mpr hr),show r⁻¹=Real.exp 1 by simp [r,Real.exp_neg]]
  exact mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le

theorem sum_abs_inverse :
    ∑' j, |coeff j (inverseKernel (Real.exp (-1)))| ≤ 23/2 := by
  let r := Real.exp (-1)
  have h := ((term_sum (3*r)).add ((delay_sum (term_sum (3*r))).mul_left r)).mul_left (Real.exp 1)
  change HasSum inverseMajor _ at h
  have hu := exact_constant_sum.summable.abs.tsum_le_tsum inverse_dominated h.summable
  rw [h.tsum_eq] at hu
  apply hu.trans
  change Real.exp 1 * (Real.exp (3*r)+r*Real.exp (3*r)) ≤ _
  calc
    _ ≤ (2.7182818286:ℝ) * (306/100+(37/100)*(306/100)) := by
      gcongr <;> first | exact Real.exp_one_lt_d9.le | exact exp_numeric.1 | exact exp_numeric.2.2.2.1
    _ ≤ _ := by norm_num

private theorem term_ratio (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 111/100) (k : ℕ) (hk : 3 ≤ k) :
    term y (k+1) ≤ term y k * (1/2) := by
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hf : (0:ℝ) < k.factorial := by positivity
  have hle : y ≤ ((k:ℝ)+1)/2 := by linarith
  unfold term
  rw [Nat.factorial_succ,pow_succ,Nat.cast_mul,Nat.cast_add_one]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hle (pow_nonneg hy k)]

theorem inverse_tail (i : ℕ) :
    |coeff (i+16) (inverseKernel (Real.exp (-1)))| ≤ (1/10000000:ℝ)*(1/2:ℝ)^i := by
  let r := Real.exp (-1)
  have hr : 0 ≤ r := (Real.exp_pos _).le
  have hy : 0 ≤ 3*r := by positivity
  have hy' : 3*r ≤ 111/100 := by linarith [show r ≤ 37/100 from exp_numeric.1]
  apply (inverse_dominated _).trans
  induction i with
  | zero =>
    change Real.exp 1*(term (3*r) 16+r*term (3*r) 15) ≤ _
    unfold term
    calc
      _ ≤ (2.7182818286:ℝ) * ((111/100:ℝ)^16/((16:ℕ).factorial:ℝ)+(37/100:ℝ)*((111/100:ℝ)^15/((15:ℕ).factorial:ℝ))) := by
        gcongr <;> first | exact Real.exp_one_lt_d9.le | exact exp_numeric.1 | exact hy'
      _ ≤ _ := by norm_num [Nat.factorial]
  | succ k ih =>
    change Real.exp 1*(term (3*r) ((k+16)+1)+r*term (3*r) (k+16)) ≤ _
    have h16 := term_ratio _ hy hy' (k+16) (by omega)
    have h15 := term_ratio _ hy hy' (k+15) (by omega)
    change Real.exp 1*(term (3*r) (k+16)+r*term (3*r) (k+15)) ≤ _ at ih
    calc
      _ ≤ Real.exp 1*(term (3*r) (k+16)*(1/2)+r*(term (3*r) (k+15)*(1/2))) := by gcongr
      _ = (Real.exp 1*(term (3*r) (k+16)+r*term (3*r) (k+15)))*(1/2) := by ring
      _ ≤ _ := by rw [pow_succ]; nlinarith only [ih]

end A375448Research

namespace A375448Research
open PowerSeries Finset

private noncomputable def tailMajor (j : ℕ) : ℝ :=
  if j < 16 then 0 else (1/10000000:ℝ)*(1/2:ℝ)^(j-16)

private theorem tail_sum : HasSum tailMajor (2/10000000) := by
  apply (hasSum_nat_add_iff' (f := tailMajor) 16).mp
  have hz : ∑ j ∈ range 16, tailMajor j = 0 := sum_eq_zero (fun i hi => by simp [tailMajor,mem_range.mp hi])
  rw [hz,sub_zero]
  have hh := (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : (1/2:ℝ)<1)).mul_left (1/10000000:ℝ)
  norm_num at hh
  rw [show (fun i => tailMajor (i+16)) = (fun i : ℕ => (1/10000000:ℝ)*(1/2)^i) by
    funext i; simp [tailMajor,show ¬i+16 < 16 by omega]]
  norm_num
  exact hh

theorem bootstrap (a : ℕ → ℝ) (m : ℕ) (hm : 321 ≤ m)
    (near : ∀ j < 16, |filtered a (m-j)-1| ≤ 121/1000)
    (far : ∀ j, 16 ≤ j → j ≤ m → |filtered a (m-j)| ≤ 110) :
    |normalized a m| ≤ 2 := by
  let g := fun j => coeff j (inverseKernel (Real.exp (-1)))
  let F := fun j => if j ≤ m then filtered a (m-j) else 0
  let c := (Real.exp 1-1)/Real.exp (3*Real.exp (-1))
  have hG : HasSum g c := exact_constant_sum
  have hs : HasSum (fun j => g j * F j) (normalized a m) := by
    have hz : ∀ j ∉ range (m+1), g j*F j=0 := by
      intro j hj
      simp [F,show ¬j ≤ m by have hh := mem_range.not.mp hj; omega]
    have ht : HasSum (fun j => g j*F j) (∑ j ∈ range (m+1), g j * F j) := hasSum_sum_of_ne_finset_zero hz
    have he : (∑ j ∈ range (m+1), g j * F j) =
      coeff m (inverseKernel (Real.exp (-1))*(kernel (Real.exp (-1))*mk (normalized a))) := by
      rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      apply sum_congr rfl
      intro j hj
      simp [F,show j ≤ m by have hh := mem_range.mp hj; omega,g,filtered]
    rw [he, undo_kernel _ (Real.exp_ne_zero _),coeff_mk] at ht
    exact ht
  have hdiff := hs.sub hG
  let D := fun j => g j*F j - g j
  change HasSum D (normalized a m-c) at hdiff
  have he : ∀ j, |D j| ≤ 121/1000*|g j|+120*tailMajor j := by
    intro j
    rw [show D j = g j*(F j-1) by dsimp [D]; ring, abs_mul]
    by_cases hj : j<16
    · simp only [tailMajor,hj,if_true,mul_zero,add_zero]
      rw [mul_comm (121/1000:ℝ)]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      simpa [F,show j ≤ m by omega] using near j hj
    · have hG' : |g j| ≤ tailMajor j := by
        let k := j-16
        have hh := inverse_tail k
        simpa [g,tailMajor,hj,k,show j-16+16=j by omega] using hh
      have hF : |F j-1| ≤ 120 := by
        by_cases hcut : j ≤ m
        · have h := far j (by omega) hcut
          have hh := abs_sub (filtered a (m-j)) 1
          simp [F,hcut]
          norm_num at hh
          linarith
        · norm_num [F,hcut]
      have hh := mul_le_mul hG' hF (abs_nonneg _) ((abs_nonneg _).trans hG')
      nlinarith only [hh, abs_nonneg (g j)]
  have hmajor := ((hG.summable.abs).mul_left (121/1000:ℝ)).add (tail_sum.summable.mul_left 120)
  have hD := hdiff.summable.abs
  have hbound := hD.tsum_le_tsum he hmajor
  rw [Summable.tsum_add ((hG.summable.abs).mul_left _) (tail_sum.summable.mul_left _),
    tsum_mul_left,tsum_mul_left,tail_sum.tsum_eq] at hbound
  have hnorm : |normalized a m-c| ≤ ∑' j, |D j| := by
    simpa [Real.norm_eq_abs,hdiff.tsum_eq] using norm_tsum_le_tsum_norm (f := D)
      (show Summable (fun j => ‖D j‖) by simpa [Real.norm_eq_abs] using hD)
  have hnormg : ∑' j, |g j| ≤ 23/2 := sum_abs_inverse
  have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by norm_num))) (Real.exp_pos _).le
  have hc' : c ≤ 58/100 := exp_numeric.2.2.2.2
  have hfinal := abs_add_le (normalized a m-c) c
  rw [sub_add_cancel,abs_of_nonneg hc] at hfinal
  linarith

end A375448Research

namespace A375448Research.Packed

def rowBits (m : ℕ) := 16*(m+1)
def packed (a : List ℕ) (bits : ℕ) := a.foldr (fun x rest => x + (rest <<< bits)) 0

def cutPow (base mask : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 =>
    let h := cutPow base mask ((k+1)/2)
    let sq := h*h &&& mask
    if (k+1)%2 = 0 then sq else sq*base &&& mask
termination_by n => n
decreasing_by omega

def checkPacked (a : List ℕ) (m : ℕ) : Bool :=
  let n := m+1
  let bits := rowBits m
  let mask := (1 <<< (bits*n))-1
  let av := packed (a.take n) bits
  let u := cutPow av mask n
  let geom := ((n <<< bits)^n-1)/((n <<< bits)-1)
  ((u*geom &&& mask) >>> (bits*m)) == n^(m+2)

def values : List ℕ := [
1,
3,
6,
33,
357,
5283,
96534,
2067312,
50345955,
1367512761,
40875976152,
1331343423234,
46892513148468,
1775323414999818,
71885746640828286,
3100014000785085216,
141857882269044077865,
6866221878372182554395,
350521791594556907681202,
18824690900373744731703396,
1061067559138110080700833106,
62637674965156420727639509692,
3865066637689915387024792132608,
248842857163955660690107171250646,
16688495807227169747599885471741518,
1164025385084775599383818060218315136,
84321308531310744281607979655477459544,
6335202746903818279990970954726743302606,
493047643858436260945512915704785658976660,
39702150216868198394135244413483199062811378,
3304145003332206147999616149014269858137171756,
283906986535761517747263828382109098159155742962,
25161894281463049780627337097478893696581322408099,
2298070839561772290671745494869923833369642404389825,
216103155742610320468723828251909103851272405215986144,
20906517670970931520622905311220455917366457350768529402,
2079166942150035704895389836436808214049833771145377087248,
212405492525120899639303497367125466019304258661410166486842,
22274536354208322103239582286842278349688911732880618235341938,
2396243722674662162366797411209161267335301090499251838166593180,
264277060292210477883269533933553944576653995567914054993631732652,
29863029363169358318132940270023826092275017876087885527498054613954,
3455461110477751379270615809272093843265980303798101806242520989557214,
409203209632076149845952756007099600635099880962510577959884049620808620,
49568592513583314813048157071813329444593006504457481473412839667566246010,
6138923210240647682338420312854905344147911797754987076362690223074298228956,
776942067956087993165580916416043860164461327479071854746911711483261162739762,
100437832239482615891971466381122201980584667606472180518343983572977657463546340,
13256468961150274400701605323172159822687361463713165407360988529303682445083012132,
1785654606470553046340491579051175283679004281701043530824581041655675522465461425562,
245375147330485329943329089942971612387841712705939943003962276985463373539022807155418,
34384162005220069809284596212180236773798195617676588334738327959913169102814321658603856,
4911551740719853309742365544163025645909656814036139334868499225290655392949279553056842830,
714916167575418498790890322815668311353903363680773550759772220075300028649384448399090488720,
106002733232757330783407673329173744457995363322366185877607021457264667235698304465856460397894,
16005137554883055456810661026672366586963678849993154487507101240060769384329294521150248234790680,
2460039879596599571711850679800331358069889678102597539499760404709839757997929425495252529766875158,
384795626160410808034639099021809507222457368081784702567630355506934727848985203110098694192915664100,
61234027205697794569970677455865953010447972501657374343275057942675407545014374583754276542075764757174,
9910694672376267334879635556618224301139711153477960049937193071017304770075754156664099720959412019608676,
1630955010606147581103792652176669905651933605424156993612070058023450328479967123147978904755103995313735610,
272827710562885132108225768198079535137477115741466008862778577330176156745036511369526462835354936773432869824,
46379853180587915991402243319350446203263912785549481387518412902302989267899608172758495852271154856151951245050,
8010396917354510187121423474309236149170923147673871668233175980534619418172439172846979594203762639259203592495684,
1405255502539124674802211131048556279302569174831415446902104407501827740654115286785653892844032475994700809268705177,
250339418260419118338422642389863682370475079899452440876278358494697975711021862101447680830738450428299488888007754347,
45276734016296196849280112254518128948420978033842369758532959318832536689553344635839254712246526648145654302003587640530,
8311799700726514497664245849855330420494024886364515845568451118860506782592915762775498217055527913023970936397712988744036,
1548439510368151594170131247351650774163585209825319145496667213798838777992633990370932820948804258799596680754103046389338746,
292671497587512764822531556665855017758303530593436676501817677374755458715896723870007822436646569524107905655197499746464893588,
56113073576587815635244472096545885926730567801894750233666523623381610871312144549770380304629458895479887074361919176666527445792,
10910837080765899613976686829192611426810439983084502971767500395521566728970669491021439136486745373945323106723987788697952846983670,
2151185290914115163640366392124678376241592137043821425259806693949032764967644421534804110584166436968442397175413217165424972690587474,
429972779552248366118654548685699349762504254628564434845330806543631014632917449130687847149775316608067164384311837608685491518061105636,
87109871619046744140849465653453568367954114525219147239034412795405339377911193729241976998321520359626768332901012643086765803551088628680,
17884592767705205137477719797081480201066108046313062358753896674119919293079188633509310121550587680102844227129768277497486570371101666392710,
3720489258255181987929036638138909514259573569008892149029009263361958175668574133753672840031324626983646537564890229064284407621738156282335820,
784072790982493786425058223885383692913006337621977353843867624652910642856649832150132120626494458526100340452750133478999861514710142970169772854,
167369354778206077795376214045261541514316465952189672153128010270745218503056403591934617486546141086356758839575353460247988221803767474197532950568,
36181656938830713538617496644029788869825593150636423492983563026241979647291504265728922121701637838035408451052515131452702900309026214933621930573950,
7920003674853482692155375699042511609744596928870041011512843308791298586334522189304706219562088690402581338584113452043849266214062557642772717254869430,
1755172857364063728299533009348538758723683580901379946471740556444798205470786737570881403657087115415668821292477058466715046387562591130908365903987970432,
393737488899549587514326175643109220079658863674264754277990291201576178245346392187791758479246931997491196097220993564919827311859263883060449787197528036540,
89396877767924461958828674543303320600148566401930881873437486836510333038698887548944281797027195841547461140442051610224027450205145999586130267848436376663914,
20540192322312300585365273734475361306985680178328062689762642364650755302885970392858931750976685061221975756206284522909519276712790332695230135649862763577397288,
4775210804143538579957867569578000042383213116453709992129995574547869912178972627757729315348019387792214400005856708801005849763491685945431306778250679127699470922,
1123122697953960531160873986191529910433490847838672589242319974215067783333029009622517250137013854789806546996897157703882501930686267224657897198644719805211538728604,
267208676899771614861697840921756921179220674803452604274222110371547574958719727856305846575043584569704748787219291280927814454596552687511263963977238644868324833802010,
64299263986108571331192671790501409132556053004502901295488636004436537575260393769170400404080893859561917448347644777642400548201089945877079554705306375587772237907689332,
15647256596578868005449021251842507221470029487481977085917409110375837406443442054292255350047067887179983224161915632370613225655123617075549330371043453500720172583579809454,
3850286588036021468201682148426383741299278289319347530968831433302227767087272608984071742540692298699128811960347930022445859073524242109326836919447424693512624919357106868168,
957894402236320097154170135894113045945867110651922872380229488558608529864680745928316522191357395252399736223764630062199547672468091847283028746103326819196760795565873902683118,
240912961511301057968185502100404762555388005947154878518764678399549633088453979317255597175861481653145455544438424514352499625671785484228975071137209801498312834314166387450699660,
61244907901229286001981527997680263824594228212559240830395525949746148390135744624191963104740022019412761566137039725048714920439412618145200529388445821272347541647759045636839066358,
15736114450577614379166030967660099105298079094920271535020904425794645009184813281725820070405445691435951802902228219411538903578943038009304582596879837669069911990400366257493665293836,
4085960640834161459576437851860290840087931195140463628338517516240187111038873049972581307123476212979410356450651108064342488596777877159831354387992101985204607762052131525202840639203962,
1072043648821204910358118713434724736935269891550691453387763698340781732562626815077810561795857689049756973630643112207752754963347946258359265985319725357961657511022340458783737280997232630,
284188051566950851005885359211463686055077689596531447667728282001585355753064701629604445086683751419029130273445166346393226489287464484989091024373623272607905687399168390327238241654064399128,
76107701539239908506564499013758864907852724086908459656732893253948925116872723871572778903198900270314001531681133947508219647581566306808218318756681663943218826179632427578647454064481321045888,
20589042620281878616921059590657953727830848885723462434625328426246773958234526197667776455904349244649564974536496081269347980400244312904278355596139308894340925830917149636267258762284082270701774,
5625804728540334653367284112428718913376238725834718536794356207404209688326778144232616102336376930528578335985262080843645426838926278332590506511061698420605239890296449184971200763382304864340819004,
1552498452965925752345961025778029886129744795842573444918805937015067060393210344758036935965116995196564023531813354606908819288833193253562944473265891902821428584960053773513338411657469208283959201790,
432646929856072426182446488164452023121203624204927782807209333375993215501841181849644806121700018433039903470443788583540914963868256980130559615981794258152059146578355916801742773408583913638983909938816,
121744885804926637118358482281998549386050480586314247021627068103975279350517869520165259739955053525794682256399876394477471576010653451183778994231544565743634318452407951552275921100979135315378141336382118,
34589317456388867521337445169437205448089900240221799352002350817855260459580763760793466632148103379809749014744241351822833208484453616527704707547148193069897484906553533879319032003991693711687735581161409064,
9921280027778935214877182665735358259944696111958285025977937175959831687325523528497135795506171024320012717790411962686342891418114706449866474346612852600845991959169375395308193253990775755057346461407653999914,
2872690948291674504933653019536635817126162483228916285914785963299096112542560466220724776531620482077966842385083091975008482327536229150276764443743219041056776829050422994366674520651474962587488623431624215506884,
839590173229358842207942835169595792888145534798244525847574108107278972541906568438410331757768055271878594373575437279135990274141591183505838068374154771018741000588029802944576461276522403280371430256298716390504186,
247665491003771470214450537692727161829338831038560863099635717173155248411041038264688291359384368483165264640454947336276749444383113641207161883799913291826818413831434075604300006539889048851166112501594193039865359528,
73730386821592767458664027648038444666591872263145348005156868060055709950655636259820603992974302445930885138258641728116946008217906839159937086795147138791985766519456651861119674131085271162060896866632351999042856254906,
22150024718883360149546010337750799715428354053001939323538341680562352418931211348212219392132796645141405358060020683716257643002207082627886714583865176869901335066877514046889406224537314747028860061729945173452196114023736,
6714490756594914720858502217020678528837776876318412090190287599690703641992230580193840654230349494420910931531712202408009600198301293537561635900906705216959963979918694263720490878086950009237358243426782842288345423211919230,
2053658445409629326743238512450474844964170760683993190292459504650912332877696352895755968548008476067615012909020376367059978995260730003818539700887894530038519368768751986744596423845099574542984822845403019254856341328498692976,
633702390453400049316036824124856402280389106164657606705898057221060058331570038322060230611044764272726876218594291100615409786950787271835273873255749725268817237535562236104542651537072947177624398108914899188743907191711247933410,
197265344366041276393190330609786849273201388871704803806196413396899935450991335683649970348103323742472391339714545789343755671653832932417879365744687316949038800012462592219814132315472913309177641444772487049126008423795598569169364,
61942891469948690655969481163547815104942456082619553196406177846412052712861838730651078940946888778585849614329765437450267901849957700566362575565396267220565292931399269295272884081627309969937237459785228379456059084274025707177059002,
19618909448991192910990459200617305575532958018974761616455999565594358118996911300192413461888640696333896925107553749157095792573958264742977162687903880953598906689979147943358698240335097405078126355920612199947687678347334250125100145112,
6267134212889968441919915313655438568310581979016939896144163416243614872052918267622300453489769676657725973360766310040670177657919960401979213732903081233763585941201968210181729018875087888142634404376698846438957817550231147261471766553770,
2019028494315236146202249062953665470965674545562929212972039806241603720451798264109440841056931286882507815919434387424064560054213895977527661842965364333503748668860652409126352139830470357488450152443335987771156449511894836349102321749048120,
655940315562850577720133011935372026550563448213826702675618996674690590240576727571980424549100181744634409725250929659781780190353096598418603529069882661813155150418917327210829442651360853914216936490415190369368537325281638102248322802497538030,
214884080336094864239629186625913135957004903650927777444162140831140901608349034631088406477693388783380687064779048688006754739339728854484992602007754241300219525200122697671441107920694022649896900746726681543134767425287761366679204420596530467100,
70979399407387083238265156358388679013690441361169466457810242795613052191896049038933507241986156814506580762196775723136092555361686077981763003654259905562191003952743805609901075995586940302623244944197507650007978220136566112003958506975697472405086,
23638459348277108861863107987447104271773441287958917216071722024409104777144221594360441134367897698950277410743491248392414413041372149105686579089692117504005114145889757075173263070581081067831514583897802443345547196116482542986851880162187915297806532,
7936625177928855562942281188982717805123334880650058642270015148587673434247788732040678605206480917644794375598156911014687507476110219140908008921076441386006572323930908247241416633877194110340765179902263731634001078594328719883030867440602674117237438082,
2686296709930989299539941224052359061152493076930231979427078922737518318022332871147412017095594889408559834973770228568469360831170694421995508332873203011399721701218235584775647937809349420397246503272373433739856465914043957737463876343182033657407364355232,
916527506706999927344365197957895796103513675120846193478596988128440446567240181920073674160025785516230923707805804466778995449016693158436702035755063029805327640797208372273257660384726989082953150538312233663787453230944015372734407540444509091266311534036222,
315197591804797128083291455680870346453411929125472400293696326145290701880049303546652063982318779314219219684512897774493528699785585770197725763532583984932115761008565437322798119183793344817987187433942437791029109719482465558533697662667717816791231182958852164,
109254422454510652389325963883481645021384673694605418990239016718545680644733152532455254148246286868780289455620456778723702774782194438309278395291924873956005896390886535194598540298596827091054808376606383814838324774686660248258423014185464972511146812209180494650,
38166928836046604834134954103444856830167543975995429768195003728055893980060329220664086950926712466127171574531169885763928076589894329673206281227736613442449899879028860508846289911683725632077945236500481353490898950078873216136955933907318436283216971993723049339683,
13436964810720402295281883499628905614284880785654548376274568578140636828316110060972068730196956409216760867666659035352193389375986377533071668291892306672069747038394959403956605691593712798754013679243199179351757897861535323076430097052913761004359900223272695947382177,
4767108580215664253216034014317640708999395319840044734785026942402212009477757959284909408292897817573990527908332906252795921311425583157595975171955484286698278926466476909656193540329894332435495413590080377332279780755757914712197149639012001850170624666483022435100161536,
1704210852278021700254099685688551366983270502851869526461290984412509873817922707176615770081538146212471237134048362720487702635231130717361571026514730003439772551158233440923340033849567202713487134512277908698893835503430448070948673203094629811650391256935574054095544942522,
613876392507610526710691909158803533828609774156119784834331908107417525297235626242912522202822300271737341429131344693622761804721267901380657186394208026397767617859220192669966133476805708507694843779991356759397874188799046226590173498696257308631129681464344289124661918708992,
222793821549138990450081148180580593949257441637790413118272335065270502863464210112606750396796866762322228674377151005743022469327360620742947546665902468625533598072595137823334255992912274863021070918989594173803368813443113577625597358678648528988576827615685872243465225292644522,
81463977128327632636250324555061703507182233543526219785566095608999318345730520886061281169239438951606544553109638547860184640446711409009515028341481078171214422720338836288735853019774047376860477882912440311300383466483410813178682351451164006440531505939345035466674588625850760402,
30008503681102129644157417665902275409128192978059610827733169901826339368772887078846491924243006804064744111626314105658000674711786059090987238816595064074354818875921525309189060972082052684154671183155721722572616657008260561090352284138405138386768143302574367925796211074389868672156,
11135653315893749036208761050138121135160620764745451824212055733900337372975615068098643482231892912980736093774877062994267489230090880747172914189432578640493125552325628064563140759983294434883343452715022277200367666543170524874100446855639964488456948006518574698475502150532631813863172,
4162520638312089979807072016406526657731084987157282447444502902353962891594518504968899786608442252138724350686764663034996608279106920127736823597098606846006866148524134966714902208245264474102688394103822272646494677009179760415689238119005666186514641710209503196687867154183776935187817434,
1567268772020322773535910880770994318036141501918923569019428317024441902421468766537812551866785147555356137544757661260877664721905061499089522084224427645400740142870142744348879947662207875696428260748651473038383916051450438148479544909483369593064406405005178964905264316211823872649465742686,
594366493100478337691896211708361424573941247090169138793672183724608838896588562472993835843230441288338132856042538691916034296540312483028389262150701053772343130457905122328148841948906638822985998229669296619010148296762995571734297172436781249094163120126738188482540084206529414760089430002252,
227021303229417182407260770368268833348823989756048089568174604101478925405102837728667713077055768112943920925176033678360866983943633711719132971267629917710054289024301932437595096214804852677212123171439466944141704680059523848676848088486554327704533298243474423884732937215625145898386834717993914,
87328977764601722583912614451304432038998823802991360752266338054699776225719980409407633486313954946409915723131179470268914038133107612602193324486742644202049476231137380563249674042752023128813439685111718675988168777400633819556559021184829737272266089597505232211231052935677315617461369586201538124,
33830462445114355501232417396194933378122428068893081896586281999383711407661122750021824539734333715346798070418442994612125408930263483538684663795507508477452319102473807581385809145413997329141215473856685545976654621917247814755242756256296528665149776516103890105295424175363282559096141548573876368850,
13197568132444722381186236749462159883418552018305306691739055332672163704928356140845584500346023201145094534014273527630779252272794509895753522539612285880851528912276873797371252925676454354265688287078142171898077830686011637566949693904056903650897313080794845735258493495801540374600633674658355522543620,
5184360997394485560507525656135243088472635798157631835908052391755343505968973414714742178548849939111525848932842191157117470563437132288894765073858069646952022198713668041097149921435675606264665223977109579950576230569537696836443028234454456192873516632833935241102931350291702528015191829377807991795331384,
2050647977851443212849800182225891306480608322167680316757087430482442833139224295898732470470376031105961140164508414538383449111616719231148184020192146202573433385220588799672451921729945203356398511686540231932242447111247286576039872648039020789109315077965100571585207029008796957718243599528334051514919736894,
816697167163743943036250178959424187609429403423342708352975892950868783975399261842910982100969828026917490333713038122322843921648629574305512433633609872276132054942561608299009036003810174137393091078328898510183208418613310666536197039482420969288635041885309924586264915492862082263313994384396505056169168455098,
327480026559783699485085150222896512469353240069838540400404293245861251269856470911606065736559022757310887415080247587554184782692681215239932626989055648917304318342882641889248192239147296439973153753493797530466509611413730379613246062012530827947055054418172589316748845509296088123499634612983931030525838935633152,
132203352216756612574908425612938071131009850810414905037907121697382290093674686309698092743001136167942514908715696552120773315661899190770424526360346404615404197215356145068871330529266433469348109060069110123609824606960373639707636996925461313342226878945435763762631403515706894454726551461401346635555413904283688510,
53729687975666107517419810094459444475358514679441367770765851770832884934846703364194345127573834319327226433908077555340863955692740936662632261328475034141262678369567541869686542901855340536824004323717112249256509099917832373492647974273322160357874954267801278205507191733025023988564392979861651820559741632541735930848,
21982695790125908710238645495285533686686060090106362718988204493105235968898358125102295734856699815073933547399954941710982974887348656271810391168735969199612271201136721784579190925262745448976210715662578576026730758834607725553792555957217477340390995612645278358156063662497348024839692662364429852993662755230372344192462,
9053639522031572351960126338450125004143394943518089948929342810797170746520354110552681165335967076006701365038380725210838961658088274192383851927305437427765847227186358100520559023164082238137964802427859150329851310587302722550707439612138263718728505384991718650220604625006005435296308695762120057054888019912460804152508720,
3753376701558356599659559829541224375833551252080486938682078592980466882512732320392953429488691726579054561848126036564183976488742386637740666561727218057469341077967031179024126436154184390686690929347906184749881214587444940935078704064858249244380006525798001207191152623364886824691458464250397140183853411069473944033580368422,
1566243030019778148658007696100861047243421650667008333961104912957192985620712846903121173867173828164987356421751705292113721217558027248097109629025696423693491921396682511231705298874668080871489417737005775449675204583190249118656922150677802413970997486529801960864108870940087420170986545304716596115880487145442465006385761854964,
657833171825124367945629934031267445197420309926783048361482358073429895937635260038472348788476467999453313927652101955217429795617234736912055152571077504111189178506580326576646110714026088730588054438611770999701799498108756922351691598011006720680131806236003885324221427587682523462870405141720941807684513760101434327912259492751614,
278082605406843559569697473705568553043810709277434141987412042071210302882323830553711091844534583341472746981360889898603237767839629031060645415071367025541157983062562084865761937218495169760960165069796751715225511424800723955181589918327459443757975046841184989798144684316976848738918087014960542881233255675676224775801769188070049924,
118308340681401239068233879118281205678408633126402362756392674349372797771161056010560530034053199056219300709987342562414824149702782382172815487988923212981740489987057269367504378996510800417229710622766611109502744769237866100180557691501941404658535819055930907315377455986194582326439356009840436463683896529047155429224764945661167387066,
50655040293186796227575491148082962932384164438476956158421271473638742933694681455382369005906586720386771446138993473822874291996894502902328484738908192784900757247918975483722736079288623351851932728772329705323230385572344589002303371331506438937001999942011005681831812809908828683364082655179475932651662031999277086607780275296602472010956,
21826205049616950999577770602179885052129442770775467520768619624646854759606733553812802199258334451120355352217589168864891113794963847921468260851507898311751696266820686341970313367048617936795391056439195504865330460796497870182869481930593408204581260159952974174789393017423648353573179820285108728233423763528114482833454479559453684810112326,
9463783185582506233621549309676650949842411148399665876410741916614439847782832614913103828823465173371157262489904493151363756802063875147303304185729431484015328183987338956128329477120466832353160961423898163177407688839082536836547772048117797492757822383237812557105340427744544858909490703277401804628972414856730659997866123481306983098025408896,
4129193698867666105496635669297364791067442416745772187645843595254070581348718360380487127733190322498663854753729083592776635498556373625072852033892992672689301326792962951660791236465698332548083520070447474398174905564226165700658579542212121180666332561402827775441444989318017982813298557699614254264721900883581749853029104910157341627077165744268,
1812853885128488719117045851454636177704760851492149067105925691092816539760057135847542783583595678586999902225160919408999413747156317389522675515130206602924515289399063862025412084481306849542312545018611923918567020272115551658202929611561998928869852328805767889386522490736483854429985207435758806935749071020533043718264619787386673414896906840269002,
800830815687714013534590480977911307009493046109461995068948513358370688504700284227812600803015202669723425577164264602162272846965974217368326983544699162692236785055305794364869035919540545800210797422308523378920608609593567476607666997907231690229776866997898592668609695699538298456104654545934478762937803688163663249751392426414642076789866667858706318,
355944872397044352847483527455541349643493149618325571500535787740474800523561293394068288593330458391167675693055409260332572430115798096718385398806077168991737388832204892590281745613565084018395945134536533569017937174058151682316614335729858068737386339396857322336701861062874822128925775714399136980047070428569952298310424009385471031510756531984390959220,
159174119962522141237641650421228857871484325960685771595707915395578942681879346886419742972650108669602864860352236936847110585888454187099661866294474022984895063176195001086246117550364733339593743700841060231049340130603194119949977264651667644244767084649029759192055537468972666072801707725357232699648756600571213917341068344422195028346508912122187969367986,
71613332462467812871890430160977895887320509090672519081905774609338027702616528988083098310080567691553639429820817129829671760835950441364510855115802671031551365109159634194014811880190572291446495443857828084498046309577404799061967485152108442631590110491757264387676849966265203386066145392006405472567624022010953827672411664942622867646095413287296749217246212,
32413891293263836138154912659055774629863962245800581850869283044174425218791547732955152221915694719504715063015856290070062046478087919644637095449592123813768146107242618305087270624382187156060624752194323147440998560334251207543656686712578777211917251802096267987838665939411321294640220311650743026278128503277509654903089956568933881848779173073188059944470175050,
14759398587348101611732718789727256557750092016709376621885265781854876990123791868200645987912297640569347745491544775388198738354039060280401918050952181760945207045796755890827432568610892463194010365537523329343740672451318995562697740208963315761015430627236175613211553889385919553446837147965113504872873302702386081960983664729811573022840724280462096160038129567988,
6760687799787916012773975207589718297251302664286781807300880631843413439087962903825990206260823873121652853056375476871356903403436053399660487903717974519049217412846283666278586883675563987129041333086466826586683667651315806280942653239349795661801630479637893020242869900150677857032027269484928284514697118457224876652770784957072338944425296045830468038836389900141178,
3115175664042208053398093720023000757091193871979805661886360710382683474971822468020332680259321286190054790793672714886623968193405843519210898991070151042570259722917901275629848345735297911437824506227976735192412717928817454419977976210140743914468257624692513477579395705028823900202882836678250565417556008188480873720456562857115451252739287483514240234993647485649858064,
1443871460579898379316439927049400239478114336097150497401164558027904504888724521077289172335081401634281908329174759148026791474883377274218510450426559550803695979349793580628543301345221846541886291659451913544031585325463199502068711093916246310367656990421401267307714133453501019104581141835480589954485120576343147238388677164494646536556720215348062090969885605089230319442,
673153209074242392483393104556156258779468104938737759690642943991992761257645651119952924964062063113484534936720541451399450083904848092808352194835820106043049412705898519503089818681892948134143613774589732151914368826686324820852097922297095029885443642055529234108363306859229658732461055565691202252100961701926608230529650148264085835041735856668772329290773745118343839293176,
315663194058714804102668672793480061457853226288380461693125719280347873633902550802680397536974340846966369337876529425738805619140681305693288925841378376665998014193895804523787791863892601625379633952277828920271746516405903567370722194148858447769903264171798016530373593295506293045368453113656955287665929373592322377827114604555289581629169850363484699503766824223234519440321966,
148882626450633774673698460145690645349783242429544478469847748554095580696657451876720827345347479128864882494930169302321345794235279505355674423472238142564015936867995775173281338892448295831450023153319912906752510296469257276295103029556687509022325769376091374160156569338054574160454760914011711716353054148314898972213917694883070826911435594500557482095950271130317085547713856552,
70625205421052636763191886967111246817705058932387218047641992128257901687296590372910244874221153067713320246138272335763960635411453831374686099358544802362853663986286253918459758327955961997738018219746266380078323996420739166323760450539306321359650408637088493353787759915561530556305890153385588584637656429739764499793387898856110037314065019012699510677591910553870814451483266156442,
33694327841889511484413865929578335365779945957140717868073672111603943261258609984200561795046096509308516924603119386388535840918208346360737839958810110900404613310102182624841323288202438915721047742050654348833334395812509083832769171058908051476777113552415130869653148996968270621812054431591914558971711315352187187611541468541785796235685085481895435497635029366166447041105943659052780,
16166691327173412737117591331367878524683228378395318639234031308528588723810301292990702062976515625655515393268628988857264021596284848577933845007157294334883941158146188588748751342671258004376970692265745126582246659310170092302847925927929715253100973241288675358312000415666996413758168375733052553124500676586975339437017192888792022768246758517822471435314853993320469045591515409414526538,
7800794477403326532522612059660510545992111263278281305034671447428924328513326404917646983216822973777570698143769874407172127277778223754614249766469273958597838616023810225767192970812441464858113098499074728121040845881288147499642667092857154609876320097805396859737685757640382643552871256154401607479212724316361541024542518698130125150583833345806699297584759164538460953165460718245885178984,
3785263238226123020645022835148633273578978460047113632476954800216276509755541755398455284008208135866089885495762597595170898256126134198278900475405213953231626278382637942025672695597060882810213497656646568735604202589547536089080443009148005565602562090724364836319557824180132122202905186469804153706371711041680236545702957830943210969140813935648219117844251817013713579043534953592736157052634,
1847052646254346402942193626455129172271186327137845242598630282354997935215569152899329936174974746214460209135300023426885149447944367707487586080124757740963975593970311689470402403827506530156660562949418394387259052381485407465852704523180939200954573828183423962716640838265253059663114993148093720604500763895461790440829636838923189344055511083571067567794914009482394841548728244754096306907379224,
906306143457449593205355707961170552348477163039843785826177027108401190646534906007746985823158646670269246039377426362446648935891998408269218345693858870481087305783027836679363449305256892000429274038921748600859673810018260100291085978195810427842642078335671144559067414350273223324475016368413752174824256025763913257922105526097679066953196326656449873004563915254600342309035301887240242567825779926,
447166963857418542582656843561944979978186775493961753537342095090696027522881662669497736520364282089052136590296813325391351093523919384389661707259726972656353530160788163500054203955766601794289730193302027637799953668739895406530079131390809130705507390942316633151481081987718243658175776824859861912036984329269782766479666440237749151843254078402342354365074609177030745658973708325493045310941891422184,
221845414653690025427895831932949133508789617563991468259267408852067389118641614963476562707078042007717366307010926068184840930161643489536282659818587830122340706065486021444009210223555365710525269411614389666577964628803836337537853415311247902714122194918309504049024393095202478386985321656988987999361738990910995094853136328574656100673298218790049399698964808752477315957549576777949604154987575967777730,
110663429857976567559721402144632110533358884071529806367077629241964822189006903398235796235992138522037806496364438617224253158693967935306448293458487419402249251151921022869006193909317181797496843204696578623589104265331374042716340755963538138267420969717991299842757022473480396762524695288594031066387319065332888844614970168099455365239544437633424291587787987365077125706321267527548783284576543318606508684,
55503174996925572552555444944118174184493087902183873815114007505398181771287128008495549745195627197335655385240833467531969041424745403839398421389710150821899960135615560852316868324867199484880313977885978632850821965287900673534959543693060431068487585901913767948285183451113595363199051914959931678468360543679886958304801465710253915648441249436154087567053404782581316898491266141543081727933727614182919601638,
27988447241426616538062881536620339751009154088643143022234697895474156463019495548015760814176461110845848807065144643690288622185224450437926862703998406426464233239324823839289970548096923372912981393828598738283803562562886009710050921247886197376446587281925775542230393992505539796182380795610090590874155638137735231600127237772489394694804765374721880177236779721834903847124521501323411477039410594182406703115484,
14189740185961195169992725667423512274451985251643267364759858386623365081224840211341476500318184676276263620959113609737122926528344349967739596214132055164662984975867614158725788652897772277928715969995425036214620005664578181422950581300389763161250545778894422994685984424308280221197042087524952461189317247803236171731724594928927020541011152037311801156303173235512364666708560489677820960681083139899523340609324002,
7232563592367138650762815752250343749208930314089009928251389917034004680414605711835107499912085633317345806055671480448067100980848554149429534916592869133640379942119768270886325151997909772309225003087149867345748182369760974773302479842269559389025477483266192789868298421439982986515449285473149456010083074323038017473455032165190022610906336062187440512846492361723502515353496766413324383698237596783976418018022855672,
3706123675432379844981247796013981026601236394261687397488419265033877402497513341329297583457895982848830009491100446230771685935820052200489750273991008327812815839206014991035220838660259047409755620074697590394466300405978262754156826881354456404379355568557013654237487407037133297584370137300397965441486214123217401734159050361112672573852554547112817077019134122722208992224883250892292351965734319417219792421211094930414,
1909172482803135716427908213856291608719184571238020893116249665278811885545298252136034106261132809871399360684381202737474954159122919875745091113091005471708398451401875688358998523660336650962974884842250345532805364005206728890816638277683256832547876954510777733715427393527483840111813070594720373863048756520798976367620854872563109582441955870030576013278815892742867300368314420851042344718908927117194967165629640580702880,
988680448573235308426784568931473546883937559337724302692048786686592759535645788685039370553968897064397490569814374395032654755620795045533537634274369952729522350256444699617901824556883798148776086995290939923891345822426409261903603427921747494729460094255587165239622572318010861052453277566377385042340669774298137717729544812008751232524719541682204822491297161150901135743010197395077856398303130493522456324623623309780923226,
514683545302421551624810899847708383934057130007248912495101691805451931364856521775277714075470311584781431294096369031760650436067735117938000685957099595720289509257107457140687376053623574401927449142539785812134560662443280393523995860360662330690531407971192144508415102972573938727534440603760296472394434367612935249237906221411934613004467434923610928516189687788276807446516836185853304683188822138234818926081538530621840229996,
269330998497479384835331224617174398378191993337817326400269494734673689354417975884666958727658562383196867484664065267716310692669007610785352046877906915305369361039887441788916071272114905994657665230858060931149907028010778826234044364703545810196292525053735408625092634296242443318936147925083193392138937800159817532809491194932999364929045742504842995266971999890699289593180508787864314600039548633157980185362495580112687094619524,
141671470507012611074856552058935466521902134445690760567723446487471959955467740434949635674844392500267748404355120205079676022542018369225850957923856206385064922398703684572508735227423210862953050154608688879840834511573017830312724097706873196278841066688284450449917144882547636049043968143465449899267501242740783571033728693651485463732853722637588312788040593586957883290767481618521984194165493759041986454186072695307672097479415370,
74906045545520188280206338074155108667440583230805899334013861056157053753816129347248710325565816512183796090613791909575976094462689433829225098009045557298158899968600627855634778736584855722634747490777373033760232070408453286090966765220847045283319255917407914420950116083860226918200090574568910938834704505378480187587911874581599008526024657461020820885218336531921729096141471561941778724513743266767169023510434714833938458765492567130,
39808725198075415133316536622605477778703566069328495329898118684876935456701005380526337613542009348891967442750020244160865290816905277727687166799019186069771862065052689663454158600547272130884779560910038704354720111851890763573864080591673948353231175740722328923956296664285582378765053443732977972117817252376798697262402063526219097126281072465798615013461008329845850187823797292871342369406111708401610047603384038847041099460313247975904,
21264503276115421329727620598094985948234667507021434232548446874006563366415776632107368467784356029791072519950945251282460127683734425104281889113115461630357589149739893641634773947893795674957696639098011676546804737933503397133433744107328297489133733017613620168374225943191897463269103446453045559284000756042650958635000110413270279077627321543176259166615412323015608930992235910817259306774477683750808111664389105874014550144594911147374750,
11416593617869085689027018280708288874714660170445906188932155493189890758771860959687743684336970734384464691050689300771201174493487706800770832797556497416907769952892594578772269451083311231294303882462190601482530288986277130103415984012032003560588137780203956442768840691426682179515142356813068697637202837935643841254179312377060127120356219222581661723635166590117315939623114209276083433232999802638383585708162436206220011761202827282635171088,
6160430176255989283923554139996997135837491868382304926361614897023279298156998405885466536071422261999409549049257990874283363097214823933748594607401117123523783112650670053998463066417581308456420746986252522634252044104337487414135542271444701077251839247292565656199603479977965305291867014511725452749984567950718081386590428358046127798877527989910849426474936519870625339472699529209900313828332868602476557540716634629562555719352683573774596614790,
3340932608159549892587506158407746296326272638400602052141534124684250985641124099327563516487667479625313640042131226633582119867212479017042514309469790765159165249510674395634561763393182113565629369102567255717593460784484113773569898831245893578150272905139723056022431246768454948793798289999516481029976667508549429734631902391825174686100374795954068568760894508397131008694742324459786713791436001582316966042958065267538830486974535969427250186451688,
1820940104842821868306917965514580414018400566772159690934224107836748350257466260387045046422759578938867863781845197678362321396066680382564503964350063842514393240672665191322125205780701789509112363007341714086943516291836109749220387481719537278916737041903033728858357144009780069730262822729771139032735070154099583613082521272523214784803167994402085550034093565137026357964088990515111770298684804611914524212479756573904699948958499690629953676569362670,
997433789604770565361480446124575206132545807463770951767838988383309767125784902905330414120695484863651210300760595137737597501044768997514269856670027957914661894967410267905308783321573146967112593325771204865119663224576656792658013087900904551004649090925610916757186020190402562235549898983784518167537595483696958543106100103431677184522326484647859839319822623426869876248160871421747488764258224937084189030458902571634254781021751873131690039324071445788,
549063113712895506073494402011765141518063113861278392637686311750362164149712647492027411789065962166077597592157675685736876993474873331027623939794661050306913840797306454294438899858786194779896525360767470771218680757268515024962567290959107868842169904848654093738366568413643737858633624975804388092241972406221041969417508705012249847277006147806862620032342556925158726230063522825490178543841170355095213513121168412159356029338954861068834019998608742654742,
303738363967283255336677871477569301080047407564974462748034637293999704831151545273757445221717647344940504590835446082126507357860054297412819924102025307366937030676832149988411966196307184420201985255279080671993086569030407437008652219289211806956574706153441309113302907433613481515441753728435746390380827699351353853445510313077303535555789883476394939219262985038171529970526793646241983138640227558003620414384888870348523888964703540700616216685226885187948124,
168851815549822666218510531803998033130124350667072813519461960766490761205453327415243669818228371390062927322568987877720969913779976693324934014039965806852686269072760299101259221895992522088188840685522629138976273836992489308145784660321291642583413033008370574023183187873894958091009716087026820373049747542274454431823828331674458958527122477205299684887433500349567536486983414646773820901151577917450083683387296239124546611739664674327209748036489571826778774274,
94325722982535368185201792978103306854500220624264013825489745228624927583441971572721689419351560785591021124700067854818754244806131316694621518078039529815318980288558426652910484877559029027355815730329754827041448477380237811320861950699262420807065816045724893909612954660089981283643402497102886384176606290503782601767890071584523059461696481368943148246242758399357413102046770666989843618618703782779199495603499710217705469178103911275203218681729001339224142054540,
52949588845798260580427612644577663668626671594230820927573465489417629211144294654921628368769487680247273135704744738819782412357745168357399690999479058254776980370877402226507594046671265308088410448528558417393112061819379524408793415392976065384815744255746901021771702581341242481717815710644473931535800608558857372138938319912055874221092913695858160193913406837564095006984798350882428235204809633370685048502045872471137546087767323532755578960280517450682940804542502,
29867089364441016856565101602449586415737653829247253566823358388520319997923211041834269511438013657173738769123304507607408005153820054932706987364349559202360605717086341387974649143073498160669488053238963175408199084972984521841717721065701904468317140603072421987496124564205077387286847775149525293233161553205200777453061180157096255774497233104832773560869327146356119005345899824615121580336363035182537139303150477877711080748598665182952235025510822702580563525458218912,
16928207991013069659674559009802079350478356877303098014387059668776387815193366021691543638264096583886883507532230591694221101654377844250947537184097437020173076262229703352123340973187002709876487208426881093280085143767474065881392116877652796526837779832983815699867524556820121074988771405933809822134548887420402874309589101062920240245668666650753599808092613531909702572000329925134064586572826023270475802835136560585844965577795656867124473029121264920717284453479122742998,
9640662064347348235762089862484761848981096528399931362646934491934788243003041816964236498870886007458711484304382082454336100963935901003377083936509297253895421083479566220823067643070642626895454801715341888713048286812185984983804895333724033238421622741146821034047694028765882706992338292937352552589867112307624259772390164237496801202909544289144294042852625483975090008616062671413904330660733196271996554834757663731696823328560976486512389620726563278856469074290575209706908,
5516588998173260705865705858818534941446810589597613517287025986948047986724942713918471414787439318562740138836202845127794165364885448816484752672934101880642278521191840325872453877422623660713307593584917233857202396971643322923046151668621885852818965778043790927517906096148864696852085191297087653357449863542872358058530496519453821136199306451245744144879386618169213733180123175082662215973813093405499819875509349581120501326130785999526145127248079411213447702290122087948976030,
3171702872101581131073174543089903121196349633313832500006700023511540180713622520535008751102489492312583714403110584342600357510637068620894932404626741430503326980526959879110613933795665296803285730474192548605578793895590490546857977844495367908936000114414665607066864680041259517093177584482967720551223448706498570268335790869949451173492985761458924391000341570530327992070093933121293763293446840743563070039553028647650625896032828745318095089458828227420877237115096578058815237324,
1832157281714764549793061928210862221979196186759934736673331051861942725888866798912508344907604644458726765379260787802288238477067455843687609354454802785517785799982084246421183588037639457238589087282954037554525143417717912926943032949681455883978556095022267724965271084077167456753255967281340745065627460502935177612161825188013262840132913054920503953368776141802170095762775858350490993620796175491621498494952584110194959254377608839088449865002040342155359925640283968749216166179370,
1063339106858748284663990163359502168449328994716718872212468676854876791280927868223127146835625364171082212500735914624429759979802189799727177557123349200723537666404874366542846770995833443278839289413328309244336327489815591321733153728429384479084729723926527419344654012483516807524454436079100094312488738877933804317932944081525250908230233861835170492016549217888038817159898226011363158472927489278923086478339438444597661978004768446670074592511533273501683273134308809872491438080396956,
620026241201544309501792653135874264051145607462173535592892370499556318901276937696438826201527081598538860761918157096535879435056998579600728065866100446226327880841758132659370292835522587957149788291059485269249800831027975241070121848483489347036264550308140310788224074083050833821879178791509192209194382849835351718513299644901519018249472938108585813487391444414761209818887262008293472348486149557406005982191982912938401601623292897510655573493527174827568037490306479854229140540945717694,
363218673758136395694863040121525908249673602756461059596540176200640836555844140520801071448237310662236354713072858738002464454054916516063190811271913015502122008513953025511074771536197708341264771750421995870323735717109082543266925224882472971019936100463280605247293183192933044940955851654150812751023789038423663775216279127549751428458163266144626878631361076876117538439948990309881264995158747826167310361175186297622947874196145025647600690479501263352686900259492202896959446981333730461664,
213765064788307577048928422205488826535746157644440497091155676216972440711000352861211838379252302351714320806252271889046025380249891926024547364057813237807732166134004875096193193400737164535477590637606801629203206725237013437287214596062101657823537274278437234011720056219754017699205492569496873184946674957061401019313321252751508480806621415168650404205129196540413981715634047288679968544432900987571168342277171728890445228396683388989842619775167761738763518373333107524314241125444995250542946,
126388190041816538116363402558576511047509171251166926482458050609358165947440711393914855572870214578275790307619205095091786975833075422312010853186359818504232054198804535389643769147826532353365996031834702485958517264019544573427758695081543497455814554153652165009055120426530982410450189449953302599812711376431481888156165187548551551542792050150322169498996404165582294091529060691062597323428174374536944771858136057020708328899993637662372743943845227188850905255233685847917921800023156185233843696,
75070322457609723151663715685642278645424115552871809976468271159677502269978486859568837526155588937108371713304140829137493636978986514562990152321832807628185042349144611573964655250172933258082096025079954885600592048805723215971498011650032364640811142988172703710506697992374356963623963961849952783334965733338871428608355164539950111568793380439183928291856127059501358500063774115930878526926032127912339874412979825277894772263373745396182797091518125242398464665963259724942259507479564584191467607638,
44793293596651464669596521866804413944681873097310468922482575692789608031883067746214713795689645779330047201990128966251022409649819986521372532648448158351923107241450340173921216620762875583401072935232291582176838500333729717369156908686051643514010543549149700985628221203136485832885327654754285995034460412774610482797175846140596419058587969496245415831454293563887770970650823184559923625734364990504544361735936417192297587206705553020671096198071717114842440296092451241090131081447076457340769354367740,
26849217249708795328980115572635699734142014518880632658158279102929620357563917038196828326325368439189315181138487132216647768465924675358773405218283794903770362985562998568283549578477075037559218468532394699142248640321620242013904089588155629014126502727106797935883512158381463512766606541286405445515001440667344857096430683055929044662524521700651037231370182927797185931378660079554655337177273739158578825223513669582692338560093978628840584813290338182584452166846631366469562474753806464566387060903510562,
16166471751766143069286806355212432838705989377443243544551497910452761709417970194415375437750784425570884075897172736899913622824512007450851419916945246317982033232768634211281571890104995769478298579260445251747785093087849822366227182563495353599692110118139868691660685064334148365298328144868413300342005791001625848417824682284496670132693505314692528161943396196928983769684038195973413592192978193642908202987488117349526235863205656921550368779375820877532220673358373154716959619968532095427742475704964754588,
9778111904177385903001685144409934270392429571089054700132784661255890456881144217293853269350495098383199334186022386630654037287323330742945805349218253223198693569259411484928023465247146755143036927911973402993818828118073276226367017612367679834967227052595367383891150365642462096268150910713311072819296889105112712428291614022668304866939644318576350702171568807714587343258094856469659329454974070815947855521098562627027392591641773334165249618415312219699010059285104923498126756127043550575493329389313709169582,
5940761601597081540507057556705403997163550948157612461273771598099840109547290779300602906633910402364659886749733636219791741603755262069747494445472157233664236030229801916610130308189812207666789413846989298950162952259450159853696113726716652287106570381251540064852219902851704195559770749179187653496927132185900991661570814817261269754611539932077963489473850014062442035281583037179030010846461751933287150194914974409358448752338032930652435557242505707704005826659016996147585981625949477382641879648119008642983880,
3625500091548514012269809330581247313802680505027505914780690552790780466589664799526078815836395701594271130478002437097876448780460773137377015845178762212962993047382278096890349335307261112583363684762227839147479181380692082201980612753653650540210852195769462372258260442770772272336948003180131291810108869547248915988892588172467484484123136630134355796703222144981818164272295683869205898961088333876035200186976204057456603340705582458533517201131989967156632044042037238597940384655674140618527124464793181683970588998,
2222407914833406325939389666024815296747953017005235388591367048763629847760657845515642709454628946358599482069853090210871017558760233688178943865674519818020326902866736012131980879452338709101638006245974324023343734304664778678378782729140975909450067334551895973866376565506761875355865403882097262975952493840906142430309381456036908876156597507326735813249534275409748304584312971262167686564711117125156890827774732535873755152762932936436692067433039264820694878219817646739669893342593992360758436369642208843126712592268,
1368362456512130642474807636456108620025204045180629914693449749599455637866061266330535998756401570970791672402935572770131310112675283010766311396136256624941213005498255505744537732780061454365597706605087166852382471633330016924102051577247583177395225386794902409906233044061687559426063616541245878186643382177037473815593128353940802227044690698408374221888730460780419971802500012280232244173717857923936013312659931365807867132914905291046578612118379798197183048001015085641578842879176395877565126786030310277505749497133446,
846236165386251971191831245438332814197706437767418621136164853904969285307708087961740312413672608583398257402907826148991620316644975527283813601085894581841890713302160088740868104629790522474404121133076230297122542323053537782678541444814164847877483361370755686611377742146022523931309342055521199739394923296107574726601099371118010667330353673530819299987505256261151015372953983532565734829107334612448309922965416985874287108151901491027203262819760460346394288884851891798441593652120233576141314762926413671721468374034017924,
525637911287316238916235878049709640612703452810637914678645744032264248695999328669831847454398601614260917931998457377578582828809105744789425756789607960525574891476809425298133752507973575729343906766527647732425104023521393402816973264798789413210287766791070159191838769421941913462288775967194435731115496884578076654289205649342005361943490929923790890427180279586655369666851819961496255531477696391229077745316337180965498101046936090500359921257177308960873517375083003521115404072020172156748174775544225671990971909316919468114,
327927721469941372433058692039908452669568572221032166532380988738501315077653500641797769134096243097332677044395804527089991763968759547865811464865017535956539410973261257919748274363013619702950949709152962598249762776442956881822969935820784433746654369553341948068902704483586753795837317820039084932504972125007515977671667421943608149984671624247005175157701866632483361033899654799793201945719355103631431822455900006754193848082209307273505331253040708914420997785288524202080695512483793494803032668712437693768735963435801544237748,
205474385180875538086517469160964514059756528291942094675422078792914880113465429297017269878198702580968213773911841462201621046018879058751144880815139699982857384214131789450551037723320813519326159619274650316547024198157550090476895075282541484292403080916576124683565799113726884862883503261075256762356104260511562036348143725737652945205180041012940240486529869903607017877609467804405255574465788732823265009795967359701268555810201483990456128241775870587372359654418351739188346746501537462883473038764176070088312242638470121661767590,
129305555109693173127165884934115647959569128313483118121406202754226350009460374559138674781012689145677674772937446765882445194524238363173269078408873599755225395208194408926779364165026337785790413698341586477770543401300723527762916662314721185961189769838150106961010625731208616260062399057145744310945211136293710590060894243821183070581714319550114632275098547561886195257094899874473918991816124994963488022957202410067545562493684404908899246947204814146431391594047604159801421101186387769634544834198886216511678045518904323720304252360,
81723791993314858924242530791227596149260234660513413918749230698454951854146217025269525632211662471640922499683336779365720536257860057663859989665711889908652165418668136643071334276786072111665719480488999424004734986328183511409950045068657535368424619252654237798807120444033263592611633638980367186576773176259936630074817411836359799013248945752666903073570504268365719513990188719493799437374828963844439481128977717433155322436274547809543186674008601798437045015858932412762464547407717399642229172183186609288500858847486306292379376162346,
51873271342008617957989130972654888094113131169197737172379804191914043832757193106358715619528657493415102125260082492252579346280389857435738180076807747165694093415560545629601231415311362762209983391396696565461478440641208573954300367332792361670924579367623781986976684511588862991499225090742351160708139478315084443667283220468100440206900483064819200781472222372397631253096525058014108029251921339611063842389127352606168976490956136196917190224110201590511743141321143799156941334196437501295925621041292614796576328447717141680695454989920920,
33066985259944869562887712417402913384205832385630539521047061067933809619216290657183730246554002137513406710596392960102966572830788580321990556945619751446032756344118225956735888461545158758553476110408920927137459424427808183546591120744108507083123618640514544274601241421592423915659968291806367371115978577322040747528566085980280305737776307693724427600519423486776849357240726213869316863083021753638971204415827421177556680981895643084474755830068113315031914632610139964722439869560351152798242470791485319419428733605895268948636282418084337358,
21168666811276042109028804020337994221009595245366783222443084182653192904639843616342927574442698275010075195858635005314130931491895032325853896835142415809535150101654096447224108734570070162040764057918744166493436111767630643410427693810382162872419080337041534704393413390605845610544534175090474449438143398713403006036456140419283905886552399636452206810285653732269538873677550396521840075405389633400890977457398985954577457912075341288155240342972867647073176407439774372434126174434382366873808968951482992224925792661724915508840284386639800524644,
13609197748682076879039586107196318851059280356482426208724013215433735112013196965796600901197389197964718672951859678956312240609027623901710435302079231224532183200896772072190324224125557813351079882974757178386405097819727585575335782044171211063928844182592278358331148246231172350917465600730374185642778546956225396121478631625421314363675622085014397294048048848093313096274471737351554142046149851123571348947090832674474168462131383395079843502274383653201332684344481804708669659369262777565382901657298977508049635096314347972306320193829350973693626,
8786256765534688764867809056722491341533204329942676574660176593652390588938592478773691000113539218680031272339122304762087316617354666793289679441970095905616820481450061872689967054211453577787271269509249380128964733749955527649330637869505633820724060460032419762064471962472149743516225314401397537107402464201308745793048496900818385551364589715903521589302589243487704670669097136495546125708305473092652895016012811388886806576044799823459798960857353113107551801834429995993167889084107870597022161645885322564952512877415319280437380972131794221093127220,
5696392522848990921214766621886914464061204443634913183893484489373186403405814220103496748837209771381804967444251096448769529130344783571073519066334558406181507470050466045135854572288637916717137571932718092342846666172758241083724898798713578807328181027794642755945975940378412195005411775630977999060188664842700027691549802772916224064603098974813156112739589363954357464500945972915595328597045547405843024504857636797300321534851630934818481785776173891037988520924985596875492333861491993360929469219852388238504570256837805016229803092209985201047395441574,
3708625175094227387441266045253957347725362163401781203411966105471142758270807537178357143866483925040318791204484173606995663180876239213106043332857972810028776211501890843104223877453784701110328511967642991202886697042860780436164305715069949257617222504158690454117545282220477055353824663570147738775228515628650045710089256786566069957675571714069418264719684453801571476888973669124472357035413811231594702176971148485472139492248222549729133809710870125738137683028452962565470838465266416120747316006080429356195979720497221457603474343833210817024571481341088,
2424573890200356392736423755479445203498586181631120613259013655188464795968708926045689072864700597380346629359531293583198430143052635460867999652690800303632272024354954802386206892832141958140541032698542231348965190963765765212611812674836023124223611466190475514015274276689799099366851749734219731227760060326697653868471280682152125673592117475636127493648093308443826883288139430887037658257264336019555687657660108307739681260364401019008428830480993682659757665818466983845819645393589734804937490953506212357824876767803149186835687886154602754376097851022342554,
1591694979449734643741906715234210838740497158893032406680916352958887490565289418196144240552564170995090467561578263281475306187128731596550342508540180835652944574691971457757105028132177339266333157990348911366182342300673872847572756293453215351053968704018524300901604358350903469021427774305254893166245312624151937090602391581380611387721293829245279454547910333301616895772466314980154362010412883089939117339606420519943291731545433615485295468879633810759624587635109938711084444477699604812898075769476973862367922802528808799180995451907993485083540947345213632144,
1049249483934688219422441909733351673391275235357319645418056930259977735159600239038835614342409563318887442361181387816521167049180483755603886636287205156133467906044978852359885607525157865109270455942936658967183291917670515335824545359216416881279209740684601539474891528599775562742606953283790174249492240718408176623799549221539757695604687763654234493443215724760954663183283377226604831851529488017722419570420551234949527586806588406280176912029445230494126246414561944458911102272731740120348893459669707489006427390026638170964376435075729716191049393727463694493614,
694520059559363019953832986257114534785266985188684488336873840392612540446731964193369566148375427642311629815003871248875847496804990483901210789648162528579021937001484074219278501611970392157833664032302346154166887890106956875907716192534886249147058399837954937897232143502520622458011873568397502901577391082301930148452984292654588941925897780623195889355796973005158104390075512903496437155391915135222489040455295116402291296332637305450211580218114624611902228866891948252955483725125993574986103279737422011982557401174366952328204248132378313871242997637759509119284140,
461605114178477370027271915139122089250478472811191214652800291278899703305344137475471166705330622015098754129490220272207741263348345394337954989492860659806867451313992800593211300947015613103388029812299078822857074864218043775760456747309479689757611340015381110002443797482268778980119196543754588197533001920554773674720968390855913517388562724276809288390390355787925896511321634976371785708115646755164629287617955277579460405374087803563751197339249939251702381930934217630878642494252477231562804644893077512146747841542691688938548330489919564744344376120693981619534253674,
308055491204284800115381673103506662497034613170864017360112360039859888024812147226562873146534576092238070502917121539685080595538553606341221213085266600889142168565944536156638936575111590676096330690076822434225634840767629990361292720083593464203882136763188550118155634185851584214390865719365725873591061488282740939708477157081977657590660026702777162870911892310423733061026959716779775606075414732958403983269347939643468463553722374437226728589177160696415025732866288165847389756197938027561152186042342384254157985785777307576722467220899620038038727503017045814800351178300,
206420401298502347806933711467555933450407489351129029272049669087077616415570691701698601611901420591936404562142142934448681364366041159511707311843454441991472745631501872580243620511993680960147698180011290518483405150444070312609771991665671768370246870598345988481492671256163993604712405960243758200715116974615137880294059531562932741984014057168764579197769681918697133244874908658679785799503719463664866455466452073463565263351934980227021229202732919353695317586503696149922334306657924817425847669100235539115293306743588635229694867046708134496933167301172230019127950528287958,
138878320476672331084922403864504117682249808224021566369485641424955613092763886127372263393976202204058780382296453226871963022513010699180192627474545454239842267639023780932555233442216919011004616669219104067636771350571008574497940060374017629214476216399002813958746041963348427442975840357831251003305028290478965589729380282479505400707691909618596962799785390149149559985001161921395758417384734979665481902625688260302907628678723151297629933190584333772426289575113227471173792981682905435674479511605199840001711928047101886935806922176584250397120987401237573869245891245610210792,
93813940738712997743437836960785091624997199247006934654153059378862214346502847892864513639584977063507992671104551817111390769487763662712454638880486334873192224860143160260132316178753512772994103799344591290620008143675165505781479642567485336020356224496196849759520332063332785868420022740702733038652359732556204738684384034893964217056267470458537272838922139553742751412308728873387429953198873214747526700244606805770760234926957064234439690415821246027560778607375626080374938456152105720125724963542436078151334018796566160179330928867093868335268751202798828079749700409880350772114,
63627426372103379156062209324723475482451307607021025429005300650552852437777101192904256871943843946700296338000557289010522385184742765228190910220958558436065479904104185996112375845033443656543399327666397527732640912215441364351056856585139866013168097392516802109874909022875354758522581833278366443112132038994644474566317255101500647124085197990745881058852678787329732633762906038139268310682922673168656878362360003232916815396665734721697168050394498250194342473491973245334205827970647232336007164220730227667399605262605140942450969975347666259518402147442039314244296325158442430703680,
43326979512193099087829353549408750134629550425046133914996911344897252182806400646024194072611277028997478262971435753544740617191038491286713054248766611624536526541104360300016994841004188949682294997191720333151232604143335120489959125738367487604374705678734044455334861947024109658808381645771666681725994894053799469476994017972931045925441528893016713908056096561537701433230158802880703199438407222853775010579803706361671647136272470363911233985504561269856128175305003189948956427630210427460870336960852658880309438650987807304614557229442987001980135927992807162531543199803238001675894286,
29621198713558143725852346540980405917615721503984957628749762169853958430668820419747279328386091265522285193270503903089529407849833368079230710986978829303334845910287914968120400476752399903953615347028837473235872922428219035917057016465367950897827804280814303228765133949623447065098818955045743298257234705571737833206451747080283605706505366205565804803282167562926305483725716583582608213199817664138875993068517220708279830266523093743791474202637701289360190085184066931082356241622853257167710869164466604711318177130633602665848403708475047777115852049554403114656318081641836116225996866828,
20331533654615908420229845102275532410691361042616678402248223621281485207536012764743304679332493476273641803884631339829423332119094000489175305146335972961702342541254993053710424022502251093060022134554238757373152148795736417688997098910796083112694533705250192887088147941122048249617638462957097645047841697361189700131834980750351370236543299796068790152485388680804499052480304239953622052958938290914214246738848385190735552569507763080464387779435452426545177255441994328784652875283706458211416764142348876222652750472287522904251643739313872112750800256741596145974254868885102612249205888337810,
14010516098160979395568706260828786247624720016377007890524706197703343858820076708705058053520019340315553016349470117249708115781662605435128623416452959685581550117411662013768775937674634583952923699666606977461959841888697556998366141661013982410297780679511767419620364123795173634656580909261456841897506221502602924095199817752031334739480357123307996356857594431388113659907471879404976855091125530994797191934890869645353435393859086434140481148866587394659890863018798782893782689189173705397426413777456136335887378378835077134358583895213953075908719570134245330553181416130282127648356830741467736,
9692768803680168897530648448549360154785932773899088323719580577480370466653457643843989518909971562786356573881931776758516568285347877737581891939264522134355896577420049486062948319897059207931407728320649676230517590822952343434514005254104295073863589233895335607299164983360637793677335907940683180149457531007416480532990203179288579291772891643911415157925519816543221133877050069496734516751966751778156902463642104818587076985642974881510651322537526779531834354549595170550025130891522653695235145893624089841546689350743460080268523349186319667484425488489926660179293887328880545195704437368576220650,
6732007589706148826282477866468465145690649117386127121789994743130245405848314262239318830235831413653184083649222458253303384803731467206294179026054625689310583664836441314730348559974332317821844180117079171928440426098996526501962590358641865073452008074143839646062913735499957358569670043998235159642473437306920823876290963161033454844428225484826251845872313853111615968661356135845327273884679845404991775522985410924904690047986711925159975841735520584537016476276587152613722429483864185338760044694189505814276400674972006037079177746149073600699215541215062349865891521612098263826066110856000605681620,
4693941913467778182931475301700296225038971572168395522162901621430627224118847147947115291609583041551539142580384964229852223573125175567408778689503222708100506905113978536547446450534546019223518216828222847918593063227567175455272637531404605744774287265224824319184983250901678934927800777465198934954404914999949996930103644979818936348653028476835002992570874357239677965752108850481192230086146562715597800335977451451702967375894778436945324926519756131617951375012213586374851927692180758932231635216362030086532900823828584598069826402404999420417146235092302901221414945948213279422052799642235042315514201,
3285644683876990554883672523625747563558661414984771268294740532595552089645340338137255693348168124753704128892502412205702229924491958827993094912035016663423796942422140537780535083133823609038076163326233802742541624306924175562479064883431146324159217373264991495394380551015010058676803163788082648472949645537941728460819257024367923246802560293931412738132054920422046136125811492751664786401395064552988968856724084961176584168153222826230928536561690507297036730830749979541448261956204667017414379201992887789609888002117864158940352233455785612525988234035371954564029807486961752181545315827888033801984381611,
2308802073215179997415541273816062557103624919440213064000004510496493413405112977379836219018754045122210273497358834252552117673603239076620575060265472535397428118953223596944560349797978481284742809103432876480145593601770765682566516702031449238475770797710208963593647789838876163756813149181662380565695240646375018899435737165493295972814446177179062057306027078509083941295533369087834873522408088632075613459499335201661540479086467936065622735002780981839772861225590434827970547738714745787834713517434880984338485574173623470257287415110737247162444205041460386137474909202407715746572695004496486385765624879186,
1628656644690961770199167746810468408134738726081143329406925670715687913622323905481393175832350172946097765055832880422086468325259134390309746167886453426495589918413897938426929527484464696619218887627014725261914036748230407256846086935872662780702455539283568280268658949080208876948460610686002617031281674664036492493987340062424124192999982669918813891543638569545228431138104019898674781976136522887209335736693394911444156173355947126087836635009920304086822277237917548822929620935446275129236358917415679691699422667655905281615619520862800008783934795714966679692571942877641138587240224363436356315835491023099748,
1153300932665678370553752301749804602418768205013430397680597818987084974160839358800848635428459131917534317763540898339346336243241461103624202309323843953099254172168343215754098967420133334295815757885882114272712791180797105398857352332321550265485708448875270134267615327362888440007394200532954661830391461067661212366436231829375222331627646106961588746021759802434736033726247348738746263816162489029785026872853910505716934924451394395988851794848084550987224353372964219262393819121311832728549525655998285404745371630395656291733236909124779666913921902694414001466120654207712599518861483509947259263684979026691056282,
819822112737969180363170665645485162166140815283585525962607654581597672196886686125181466263591219262892473758903869660762537546487066482993537304657971043743584417989570272034937099571738239646369574579905789721409623023176684812701567797578996156041797454814358054709996772251870814967584236818105927827898359926828697039082129210093004705790142366479665677549704062894521200671240219278655284296887234727648934587002045051713272854462398721785374093585352588360122979220230790809524456212019026845505004476870906433912674971176464686241615409842749949053360037319104774025496197953573710453281907904755889032580308411400459898228,
584997675465545742509647309871019080606331105011439048141290531922183933518041239757616817577101244691410613436727162829615726203417462880705699070360787772184926373035324582124543371229744423810115897208109376224419316963650270004856240305143630847790640089284678426491351749904406868929118955843419213514509270871661272691380901197561568254819953750162548887667756459389154552233392003317337642501325593647518622921278995319871053195508823095293141152356939080550233615004341162446522805773772461312237877087942982920051852308113236571562875042244388481005499880393988944697171786779815179870836495944351256336555225806794611228663200,
419024945366444887181520181073138444909407684534445464301313506608377884666872090443375959230477897173567277978761568966139132670914458296196449811657711705063799337692331096500816803252675027306803085827842255087317541108327175557835284195234136923193343248730692878983369588690291873217324179042326135173878804655567948931248679442764235479607798474305398198332849125619212416738919794187832270624041050502204019474959750407009507927270702440798517905394652900187332223511230228383621642659996329044196110756841074008859671159350188036986546881512017228942070539475466109067063467005772669072589177166569629425764325840320875142530328054,
301280197575340639605072973340532286487435976176955552939793461526975832625226382332408466365613688602636436214696130322612958664508095001387235480253647036766080811168214582545829749084896072227464748174567287910370420580138507842221797762689104497563621707032133420552048512284701773648484855133358913419915769392002387946566995444028499553311492501414520392903840907106544911417824218579558623271083698224530744071749898647001690095045225858941834257803775471447799398701311746344952238014907407969009058967139432211546502712470428053436413153353358019890129965564823944375330002927456666893381427541913765705249195774953634794259172811010,
217440311561077144658637209452273563397091153020836934469973022545282979204450999431552273755806380025502012980141735096257644202878524803051334636372004533423284966264058649925406346849056358449980328527594700432019047452268250818113788342559996185627779300846230072878056739887435601567266335472992998221789992617342104590884083674287009781197519912892761694978361098549460902139285039191877075270146037891587144648857286475898931529569669932390566503936106935136500762874059866177536358144363169305504643172268453142304551884745506960466973013623689920307953891995756363372291575721315573823572865829597942579810384082138372947919643199402708,
157522334911794724353144271706459357794042246417144400794781748482480589068745958021816824628001236068953681419083219909920495458417474524703160120201849603954988195220153092690855276649777529683137015380942430060061436485882445822815069484038507295261649129053225577518293450251100713372387138891452956725049673727856225096547860756515516176415461976451901818266991621719507491549917822717049942995584283361834687622982504505373473212437916718838400860029479303568269333762857656816231733046970271921379812402095753892037539588379272288964502670569500223846137720904136497994560384841707340366483472141886160118718133500858648204378128099483019016,
114543568840784022839680678765042213885897204258674761176302970628613492885879166187818530374060265732215045540441840576072643204217983447404982824098518769774857584833261810976098097479256149854601688359586896308882874347613103805719567655445066393529169802702513345114475679387238666898765425438870227174018713401367731775916600736936805252787025085950551802472756090637962715752894748567823841051357740649199701805131722258666242989209507279726059385635562006929417609925571919885976504315833335839105993951384377438369314485605748818699010170908977893763052184586916293187273912233261956021176613506813084622929288943473380420178858792045094189510,
83602584307506391166096460859192942767214842911391800128828511561263259560991229714870874857135587194788060572325603810032375869157145058795506643507250690008067146146475808270945735986873511332149363007176994129330561677705690933739258993459518726187417394441270888364408092664960422428361891433262164210184333924426310765706725822958377083292784632684780123988180784425050582810379206904319630999458503201237412600728300394939531196341137811104731967225921196289477568036174540251638434360917466787004939745014050628125990290439080178280470650085634246438887064436569299316154866150856021559022875577718452781146857044193760211096643031527122980751244,
61246756429834735027002381843893736540517254527002620918075740066822604564688682891627118483762991376366993645359294821529756801409223011696367240826761543256579985958596793544543129381857702078191050800900096360456444350833791735272724912679101135372797497177738896825767046545279569355456553850837529908443790517640017671167927595398884486169019156006400160987804204086436613576140186735910097776521748908807998985249376343171848084597013230087692470869487089792160516946124336672856278412250698722475081129199985656351660712225058418500488592440660419524654790987650565489847506634056376099744104799377124485397087193509453356114789457119131758099015254,
45035491386519782202817333302408921536016341839234061512918233860257080166433110662783016774552495668338257059069600870893297059384258632350012637968327039680108513601135959842875280328716133107142423251714646286783249691442831431967645869073377423078962084624291114838200631891592302500305073792355563242563470441256881829976859560260783738384111362724556712626356833811412397638889275858042236323456545560984707575577922518908267701202109412239412565863219450293588262382358045569402023424337334352011252142835933220311494482093427146531909242707199353980491393866145148968158703950800330499380795925406807436816634889987611583104652735950953567315854507496,
33237565309695752781825845777777108363489515864975024469068517829883199518915239521699546333450661542977114482723622409442952289219437167272377701406675803116826687437320811140416975812949445202165663237438019279430285706695413845651187357643531799000971279242346236882285816245356322560742177234785608543331682338130618468525554269972890535864147219246999280548009722877581713557302356352137488664761182718942619105631468567171421572648419190393468384948187021809025998919802103616113034270767002040074162571420322715633268559475577161247652144276211772424187625291885971783737027426983210307177318758514976208672054732515046581268264774627751791308933751305854,
24620683020199257756688003978925681646206016317152636567706484658794816239997177882850344636383632053905934990407055425939189343776596216335657178309535825130932982537802582291792279608292359028452907813576830447897946756536942577219003887827853324162473225810772506331214275568931746631850842834504078668689133043068438562685587391198704896374750255928377205347013610249144119523191080118831246992769683047285686528262348435843044766624883909481333232804958183914353661088988183683392852995067406785953137615074345187917639043458598598317631060980867683138275033838781872837851600553867783303561880169527722558404590977306596372072386101316631517895357211580830542,
18304662989497750817946332421032162918068298404515265540452104174255124536506614394732670925023491564232342243990548418171625198857021473396924130712908237966918195657185036456515278470150875508341853351646616172712514429455427846789394240279425490103015597385001998617516462050769585632341912848366763289471438407119938580021790561204692356890058305271478961546980772431963737307017229565478211867458131851990376733560274929735448675944343690555026845623969648515092362126441395501634391062647195749392121084587702018614156069696360635938878269437761723996761505873107572185119984166193026936517730275497116305344454113917047941746810829544444648320814057438338292536,
13658667105925811169905704751704076191920385718501543194001040899311309901866395350655260458209580522659477311248342707874270941841426621830503047421807297779789314346669684709224773749253206291100643334839283664377879625393496365682924226254518083710825541450646877832218372441314417960068478956712387087574746174124106495405745635862045285379755544763198150311182021474833009601267187347283780557824230514470988231469218454606460292001389599514863944278091231269911704471468801041312811864528550994533101871191791880818106246810977793812727764493053030354430130087436159952117507951528194387899871316992205529731639150565243862240758501144395002709930525112403795015676,
10229021298018619640386176637971123481660348785548241121322306759676138577883632589629175726011167124002271778365718339194392088953483787484487254759441949692100060365869195853400116676058361445278376688414115980489697366621266722924595745764467571603794121621302293020986146852906717308835571000591555965087411637622373841942896234399874403020164805617786418122232746480817938904493572069808316415816094827659410388783081347950905338562497956438281081190531000413486720638086763645840279512596435828817088066578432209563049326524815328931462640069400051322728679168799742353741198769402253024791191463803180724691889382859654805244860163936892446098591879451749353144345290,
7688352799065710312965277961254866190563235876757847026180083260802561877832491277067647803111316928847026150400380309403393558073205932346805106695824081393877930385255084218354533908323891122108028836750747544096033244900320417691941829453478489343392846615032690228056480719475278827242685215619847252660647759662318726866584514631285649616499792923202912348981726794290608287719549061364914779744716415242626263256969953513437927670636318253825077865301837160048124934867966428798630384989932552881207506277901589205007593406905728692208572532072716229948738018716025261657031714714568941083031519427060769732413986721299740067763354967894804651270290325334372670430989384,
5799630209509449468453384989816382460679603873602962632782750532950219175979730585332754555258639336707131300383852437110025313084367418717083076676467263991301131115916448993537928874555077232699365007315791334316985083887484220216147723913140921071337295671314889561293132749701400173115317966668871841940511888321124817531893228952465199734586856196641588479433713740067897091333280879666800783954475045786078671196452845811396410576015656062829407913183850052283092288062551895941835073586073319682272790782109809454755279777615527978624668675186932229350219191888705150932523162115436540317278752210141393356843393024891217569254062870773811536584940736401186616014263891242,
4390656307593802581196168304019526450366100468457527790655349726585167961223526190546114571264442018911504189303343108302810900028292897855657936876886938280522657027635253391252417658324324109632358542757219427945780122077002712683000626759914193896615524116800610813937666392166711719680744997747512860728372894536528858333078236025866526131918094004220660952989775381580385402696570768636644953192366579184738547791662286496551520855063809009780999105850800323650251510870536461195110849918765124770551624840885097179990770429849083419830368931692525558941745300332162346460230237431388865071595182702235655265848610623528031659677283193846619031493330306832765851312067851496524,
3335916129081653309108954943218329970404381539176423887334630534180220794273615842602197251821099212261919154096323877244422407070252045358338808710424077279559186717206662686595600697533128136134517089050066302294566557157065160486511502568246956880859033460218401124674918946322281595228953438372822267900592483699065654737450383624765431088700493283635906054255280885373928411911670197668686535538488414761305972428721416235831249522848303722895684027598223781618972693260902490648308782496356259981511691815067815847008856466724005747689401260575988154954872147208968304298782038452229997676020656315223682036796761830563161488834402111744080320216102054079730644108673293246768682,
2543617394887738600629948148262718259782023082526763619082055999164059976566941134377338001607865928339687259371158286398057396386505299254002439559474628713806509308354819558691699593582864018560988107442938417633314054620633043231896435057506916946179668772788364388504525788252884929929592734212699311638217920811033633672801446317580289040751797638846791143897568530335662866462363823884329403952577492770478759539370534181787598772559991773130374450434814191733978711568346887143278961047224236511437735336331781004666224059517954512089847819858622208410137559270312406002505428605893412518666911042711532444760075097424927107780606676720334463289469345200291063629706884298185754068,
1946408144277190071980353798992975460022303506916894602172112487797943215651024606314701048911422901913667650432746711847444613435808205474720855822590510204663119958804654973435987616511038628477623035101375772394883373772592090336572158632335050576398449520145395640066339138435657549372215665326555654924283073338323933675233578389602386117501447972491082676572583408791040503080063669276890527371766610061965562163328267009651390373707384348281124357482647052136718402350608248508443656775716409930886985924206791199329704808087481702597033345030426667881704920268005361046565714463645611510114246913034100318446073157844918105972606472842439210639936897201807550031298005304819647187246,
1494706846395192359936937374290838492379909571478672365599503179766374182403398941859299509083129278078452823442874458581818047654004829268104049913244760812835891615651072293600568730220076020313329623880440600451022612179137997821594923630110840936163200856926486476345082517662567024118278713173105292822922820816279077220116788858379999524215232034391729475211593115981805163364780769357926143734500908415037425843901552995643722788244235245730195057536895950039445469100414324970989527845001369123073885073852809871076532868515844143459561957715975378069596678233416266602156133325319381534810452733644918048555865156333647454537029450569735322701507907845105634370248474516974918631362232,
1151894427061213385219311765332726591398593683007571357930795805349832208058529941191220232714446182934923550033345165921064831473039089188641305649382865470016665581539181102195048850935303151643656722415108692972683906088871374436803741037713772894410266660868189353735967645931575270574320773799710033979577208875811411140026288306196494968633656075610194643905390097696959744434320671502786068283035316219890653020494431143406996422904512511880005289814270448766141924370994277682512671073386990349049405600227220633961140539657339074753956549482006533564241609104093814071022754000371910958911621153975092494130731605187002087185549718843060050507744724424752158124341608714128087955673337918,
890837458814896924440743295456121628035028290229643244372698063974494211415962742691977196609960425343443390669832849761660543021441708343823953692559873518553483137548582482226626452616027714535836934468459379909917041245597063555626986900542264560300775539549780724759677514186808842977822646757314292587362947508709725294757223065223706274587397040820730402355928636826744253152739965195512577682946642411155689500196995386938519007996897706617925891369965777590807792003059082754888637755965622437394098041363057409617165264325189024476161845621205954130884345579453438039073062630101242824257456242450202510418420427174769038695781999109277136480502334446820222345784855335908212600157676902876,
691366032852848548948282121333120407585764545518222769681685038810675225653778577048397530467981083431146866703677015753846755181419193483675492065071894156305011581397289638515168679382835497470577010830779909238853990391829718113500265969111719143973746955716170967139789688669447909883076003068932484178174099431236440181581351361184174921053644755560576622830203357805493556051956820499243797497857532693784714295984382401705994008625835824410706222042817130361418697156011658591968580536702268519116494242454643982383790158191602620505459708062995982778396194121880818962542363064141898971510231526205496497903070349831824141141974453644855604859541862672681968610650462196255062092905972614117398,
538438436477002816941523479355910372245979122258804986496560949010073773594991523512036259087814471219815297450891235210629803880927551815365484290199543534959705964011079335220898693213966545175115742989155830120290463865402148854731306617851904056368198700236856413718673181176300274768574138237028953831678652017732650433608512215003287690509819410633139715809145377284450138968240545093653216985819159098492696431810247753835123202197423572918593244033892799890069915648755199680942806237373045614417551542585418336957100540083413506669458530346958032890876385501150936176413956991676491900713283443068112364159511831820608044168976373217684463438155648261011299608953527844052089754199134960755671276,
420801449997210456528900071909423655619539768654382318963769648083756561056312197420968805710458855582979104348939265667941799339297315260305291863079902580099625395471265360249797391314045849540709730611449979725860153629802052860857402636142696294215130223056783448103979117700552300000298214665445003572940552905563781331197467958553329293190801494328397361760807632928554704266248941051636473240114971071411456427269651319520274166331401238372075968801355729680199183090507928780819869673089363465484705309994039570141684953783078514595886124028560672419576175345341492535525245443040450661589838761506342379032263154968144288411422498459452557625888405028020240575591393118527349002421684291579784179066,
330009395498409291659630612069094847024369843019745103135115940153864571210008889574988509205654263399648819473369003978675596887082146315754037997844102029054315575600519910767976775582896103711341674454188693362181557688688561902016755471065006252684329961794120614891217830115037835933439952698949543866206792375015136546564234769183433540500972943817248723763224809156828530402940298836063484946127852373620699645083329189953662435187995641758343364640035116546284489332139133142956622364834145505333495994939103918203094443013874384011937765038124582196543174278314967304429880880003968113945494881786692254958641417740092303344985145406856161711384462582780329895103129219602043633387971075872011626923434,
259703658778440903928588122564815223837917011554549379241023529111675674206624023440820191559970407647683602831642221189455654084134625762901815977160253266529607726332623474721614877447832958641468400999895672673885626181143413418766519480914131405738304997512052169269560605484207297299007532887829846930871560278264196766201171291388036757531619541432194155430403245320643212971489832682879353346903230979097828775808205011516381236099275666514979696071316506976727869417803788269526666605979093999650598303950526354831061100384736195632173435859773377203911721077113556058576015111560387648494200290963762350904438098109800444488472311683957332072972659925441338672425333137111186903545488523124475985083281212,
205081902226345719234542772349043982387102245331004656134281715626178733012386709885310089215422553196831416476880279840245003083330542768995651973626815262675696955919469422407432707592571670999148652791374502095515788424904472721673857890081125729636112356904569735734825655778061643737631136224369492433307896180171542506814652578235390515644172145642743878622896563936324609968161260027363548043657418829770984489583944653483273357315397323744023842851917020965283939433534023999597661449873993223164497411072670673676197644967877011177584404567010151909204010798295263374808831984857312947086932755888696984119136194626721270018228074925663848955165921682918644095989668079517517825754326224429835546316962026752,
162505837325214654085756624615642370681581487146820696471180385683313699821203070947807292067444179321701978373307947741020241306561126915894223735309966697149257626406518189771742276782703239646404920647812159179246695256910304003340262221155562314312082449042336032481558748021325329758905019847355290611845182550026869672633185859126065076464670352372294662456772729514327415681777565868089623471493421388424324150784029082615340308677754746818978338240630737863200146678774407484487833501746322444595561980496297510629741997692913639145401082390949141705604232229925342724460853142803354424585877273009028547440043681182270675607033152097098038423543035490298342617852643530309718831271760033446023770925517112374526,
129210510950875519878261851892545203169834708643248003432335051433352648503535246099963921456730067296979213172134890692356726954928814212753616588360663788065824654944617542515467617927358324024551129280042225858812000152439664980568801082433086634240920516478623261891943667479300053182806678177101566172594274384517581920726885593368966135132969506064016428689211985520532904730106342584263967338143447495165847706976457011973959114833821845901938194850987437643295875230298148787954755717529300468529043522985959378408578570925906304506120678344549700434051232494358701193163558640344951562516278751013704857400082349975656687960670067979956850433966852441884159208210416024434132024302270258739284298246799618599241292,
103088185591967274803105712131174019751150537525523476967917569011618756362328345408074454741061397669793730642245066436255749716643433148330829797185181790952064500017394433056156728809859961118339488852767674753108455564248735073923175440226356847091093735996586418980527023874354923049010106908719196874690406471453156436615724742966969511668850440821899461870319106417661198698627946709713504705139562270220883975111600856001632204093299300860057619918582938502870469837957252000746612280407537211341143512140429094285267531821809283257213905992616175600876002331617730478162526815372793437959286529664074416805679644761120727020941147152470946148704086258181086428215043386471131990287795139907434550129594552596738042286,
82527194355737420232759018344423843752975018540347557247672250244981614943334004211454569018878834285035548895482332081624361495676327598826303136685891037580140374130668745213929559606635592101029668179311732333593580190059169333221826753333881722328737966190403191577195773396922063320688721177088393825105724407314921994958511980107340521966950580974927913160736295968915168128821139318096267199511360240472282569343561878860327845755458430176532311652836365340534024502197654214309990357810329705533001350711032133006622939835600543980445542045389506092667570642432564406288177674901435064327288497394257487015948782114234809109642091734120298118387026135831201542395642188451270974032624657971732801970912938963043668913608,
66291430679111837992441351480715459079472329545775157869269911331470745745704479380394798517193039581138588643298739351519242041693399876488418125564954758857705581808338323555300976396445547541375446497280772705524552962978598603349379425814286203718990985773392883943643307012562844581230031089160903049492408690916858245332688035996624276434813462243252797542275820595053075941270671167835057139400590024318954562384387276494509127196372802273385188764908956747527531830681933256042833642162951588346329015823598695451954923718279584643094130947816600546955041884732803837949539009267903484636707467381260088534917847497899152687395754236465380783112940379532867835089782190634090112606445132637829157002260828498771546651449726,
53429960876199401449689057394523880749471488973925524505418110139139164885025033279952350425021870525436503419065682196777045883663087274393254634276400118450130250012424336042836793996604409028832592768091734903924641627254092542731831859223687517755828360829013848080538392842745292748314801166924625023306257328430526340262751615931403398449313009299288553160403331197903904273067277854898639259663199201332363690858631453859944769451556029996334016889742688489405194581697687561196458953434359303821628757826667023349744761685847712018045778712009581641620114563364361760643519343079687434832395889110341120692489750737614262940560414908841535487927561117238469949346872318477338680843657315677176618434141414433205242158748673688,
43209031708324373479182883194749177968713844859085529332894938774155623757149329046256999638288181033827882589725693334015068931676328639811719644091548240338271329150726849201248458620437543599631574920012720308706177671307031547472132530873638821056420057868725691654206144088927123013910421439806593121444470096492835247208838674590053591363623927905270241029881555775835913587791834557702761040423855556250135723182554612924448264056855167989535998635149618359110545221478797490603121041013855789588151704881881525867516140947288168548415788210632959699816815684193172720906619715610400407936916895528925759698497778523478101724740940164148714600934586972216156193417798528330373271583398406918233539016371819572189903546994272473834,
35060775618719759786059248085953900702828984702180321409066301750188541308358213035639198959926331391820386388744337446920160639632156908650184142184915797458631291977446359061080227135921283115253185766963866096151151753218008034707681346569016006198635089009384398048793203180612363506136470996729792252240158714846807642479683797033622890552635654668131175147651695529025957174276439648570875114093406863444050494525477226647987925237262423423453112698300944377297538414407153718979833166653444835502593298401964765588057666314028466180972888025079645754041233223768816162883550079739930243664249885087340553231942745580867113481521018108874254020980091386859301640170094297195517537596793830436088904491225235147626436297192058504924076,
28544401303613166192622280980044559326519961164251119170379203543439883102532751741212454410088590010218727541829141374122661731432269626265656547977991864956163652231057509157225609004244965377104453169396524613740299326653328611730192079510729607223111434631120831747289018421163959937738908964383266644979022457565383648404065144988070002107387922709209027352685341839716986623547231726869873181416332850566743886941072182224436610683232662852418836051178715152116359689995927442043623301382739238965587020452956001218531282359595498301562650457446717317142653983368713423352835945525974697062250086941567123473106825026168740049238760692418751532613658816497460698639028176936586220319892722714962014299510498415771521376284498308264288450,
23316746457637591911568530403973200776702024080626905334123648802329001357524969238670774567081556405315266234918210569701080531053619818224937175849304812206218737292781537390583690527312845455055172063549793028399736909946102870826028945697942373542677113261391092057392914019909175733720595665764231058213921996536990992292002542373354159900018151972171169935505548279083458708113039659477669542962498394503301834984087895397750092947835230808447418237846833932244548616232025963085999863305167698073898637336252028460583167303803705045333747087007061170395404956667292479825749398360986215068633946163618990360646297802396831654570950812136559266947763579705683649215653714004218557628959859100367722392977234755832939297972564597769561984752,
19109870586861909951407191361868279093787705052074999525440685092292838519117462583871606130000387921778127806256195375294214921018587879817143596938378140154330211355936357348227266378357196241004157039804395750557601376366654188465226924634061363743893631293246540443660307575119353700048677251516564069055378714921550386292353077881304604589934035632923829105010093284075799108853655779418814369391610768248123485692092384608588924961823213974109718186964116365276850760460892182696732021188083901126417511617933737200503198351137964690277911132090034684201183500075477708662477888731437650745430879820040624261503000778427310839654350538350542952965129691101963418844294182427432864867616169955000164218247958908551296444694327935391050234479490,
15713956571247979268836494910322316183717106672917493001619412676626601113736400673464441618364088830331683560902347043006100500985436777580816410258705037265643904270021981740229866628574869609741890077717458783162494928460183056105718924962752655388654976415415334650246019384149000959928453616909838746165848740892632024636515259096896474678236200704423725003228827225933678061178099406493739578381269772944425588349480674417381756944620301466402785465207645394179367761769558747440197413555958652997878624649047810616676405211960580386980958336399499270488071798396011389430402854461308210424421459603818087300483806374814705285526885239713489511098384685781563463314058811632687196146697994924997454233846974791354988104512457293296372583730648864,
12964226570861906290433375851263221719836930205779483569005651208939880329610538596423461211867500017725254502343568718850085960167573306616412801566111513729171353399435453948720252842462135703725400361288058005469409846910034697054500909895935435210740825675981789485052962708020118332021169928084537572721681520049889208396209295421270917139954942934361092046525562711834283953804588835423628244490953668052716483052351259094563902379714674846722729176138318539911922734324206308563745077232342939835011359423139318836087112070687654226166672437503405220063904331024955234921475372488365653435140748200044191383406434564567123320959079673846613944517997271683024830932570617185802112788460843994399272567131433754608010302203889872125867512215884740630,
10730901867684800949852298351831233035843830724440252257211535534330950905728437570559514258576028513730385621881914252505884580226906245729411030350147435323941921729937502391640979561307527384729952095241392581190031718576283044440945650466845573842686528282003475386560592104891278445821107038478759836935280684337213104987818750457336092717330032735941524556192814174804718278495047380328527899711164899388661534416450011620174521707306170206774053318214158185155802196970111898303145540465603133137890050506186257391475732600772468097917950580537795990054456401689307902898768910889046063688165377002476788782057718707045319234469979227119959750489607692786758045744061557953406416105827586129233449617502114616226889358783715481116335330299404122712176,
8911477150747473193860047231139310381338378614031032527332901647800694255414629033944902013288911538045190182847187773529263767196989387274494117620650491665260878899033431600350125305417616827294820030716224830307767509089023245327173809887219007163471236387052159848281088676601450333035828763074533765659640451681842477914718306377770679055411530936025653420540777772471953332063403916186056754201112373045651962767799834512764681870403295382824455584776823945869363827839120663555342071477743853964182458905452494696314107502422175636697047927951710654907332977059321282071682828750688620796686763643729183326169230895835155677566413180033499111622682221507078157532602931947883282616705696147871012912052314947938412466279562742335502257866435416540454386,
7424759373485396455454236975809818404806960641643348901593520746647921953798564530298772236874478336764815298923310820892279686819137566602890245137606583957494543469413511131464895832215950477125229024494114242972509480142602037582142763102708608769502882930817089356323048394664913307554408297733340412979955009937463404370697776629438577860444038998654061734877720704372483650545314544598738298031408251362145583008620536921652450186055749276149154909810178624239609875114114789549041352561611824052229461475769763671503358571612203298115232265934025912169630665767160518368939795298465595372337173328602704139428023732386541399863087234166997758785605607370358116508157063683447694132880521978305219649358041304271475774218725472887070190973800930710264136620,
6206255591732862963111827606985865381749299405011662146142993836268887519028446073541583320182663837115173681392242500376992969276266745877373195130471532382476855317016279048601461438728262650821936260316456919499919141864427909525937950610323063694423386328073990642596408680668381426504805547652793237808315479333167674754675369638876747921330772655575789803473786158487548164210843248421486687787109938586142952397155215354477704208133078522513810006514416585368465976588265431614297048420815884753382520172445687774332429132636838308349138107203726155261405615472051822033863711166834979589786495485137687325848350889085135827176335694104330104258257373352786974303599564739467510961697916099413148964499304072459868609512772874499250682263531949246178096033426,
5204594840831502256471936574246697214742601641587024953690647105189528376165210146691332216271923274784142384145385262237588500062819388025851219661843118721620288791764318546472614484581069716273436047037048054902594018865205872710161909565232599029281509546959514089584094883412957728607933853206407592220357786651012894140166193443711331614663659676163261091013987300978680089737420186744936816473907710782802606818756392640661884221489657766631211708309268620440373227142663024902979150419094207544686053590388234402720427148191596607925323118076272376259479692304031111329210169443108473527785898552777722907933203217183430026092692820748106203126550383231149593784477175024724493341188970565989551120494715717045561162369379868497119482357240580253505514752276272,
4378744752159256835701363443447977756467746286214424602516559244405473289043646893042811605183365936267760359212675152648407976508004188895807811654899450570448791691862643652619315683522097794980032730756681307625749718431052083105589191067874417114776554117087602076559958602111208679696310600655705106888259652837934717592255266056334437580943856480348267363663257617999963295196578096732990067311829038240712702922518984933943862817842223794298862046527561176454637834493946950692121898964494087144216020966585475431385297958498116598559897476546544477901544212102575940949210614762058133488022629857431395852655678717547123458527899820771082578346202788190472737730249366625925740368392509551374996302836944864419627451734433306672162064119879247819495241450643015202,
3695840605549844833450467760771674464649273726070222202816854095207704637656251379205223584175088542670251728412562421250657780985080361532782071855935862002762847207697052244670325160790060495619712290670189269242605948037075530179730572981064155699532766507882378581472628705845581237839125097833275857722421593867341857754396487164277775438397173534012233863912752294794403958407779584210706221287512579285562028725146096347414191811383200494610931816039811966420381030613128624416779845316085566336905223651074986187828816715148244048628561898686956047267330485752764751392152089012732972989038849236744101597244655890331144961344438622876724759561292614658401891775903328372703221323647856131539794560260452401644275765270812421195479229574399915261515324109545822851056,
3129487572346240629872570430218396134698601412424766765999201916234851343357066322003780721620341237262743591920314002876143290927690777653258372601938431497284998727116644024704904360730763009873886165708888339658270567283440458718944307998899349236189387032338319708477753114322935080468491107012404616839695920530893996130410545921617464597055670686195634572262450513769688115784646570699412076963146841431135727324153219869551452670550569067764727633569910419077396983184885423016342340850184361815081415547159490811545728541926931149947429202750954971377302278139782993396321747185307624596309516934401529748797154015406933324169563205075248355052330225577298019078350750035330182823665926525161939257991580132927268744974856662173568298203451546017666458292896163978202934,
2658429516534616282055870883658542418361992289196997251337757935253113342477886968471881011006303051348582780889355100549642899783714664361425860220709577345575560489991170375624971748731487725534099443627503986507646740414157115174301641764939412717072453685746420686289334136246125628868648276123195937673330663650214871809306082728866407856505908490810468154631340186604201731805499135546596092513710392315005542552325658418778488442603323507267943507115974720647268534335192716328027429212814024843329074883025735925564518744416196374993127414526853303235501742734855028870306749788109376121949428772656978256053600642622203250704321540382685853054631135063214125572138335268787910013950059788727942835837058720634238720434734242176284968598867995606456510927917568147198418372,
2265502485814872554859641011441355499350739823639763238426219931696814611417039836484517023550859279199266882617498963963828272942938998897007186466583635675559674677614681896849323593036974982156908361495704037665021924078931111272221266943662951571745125182823647219089830461840901545630913681425655344910561423846765798930887953150376269618363021619137547219852469309519533058534928892653611511295843011433913092213797448631750037757750807223549572767149736523417276248670210664682840461706404252154980641219815943143029540029122271655996228018193717208707493938543347636161101942690677471054856521540945687199593865591465215372747873074981877975391912758035580532314133630686500914281470411771516546963679606289507445415685140575487397917945820652998933592958885727980410245569606,
1936809877095268562439468147966267623343947661890200464365515184349128525629847174232311838710132587172828609960974468264509071157784793868226638326182808396868529246607945965187295610369720999571723244373527059440093232886129409835825442470960958594306629916340853085930484826402332993615819368662718894762574738950311888797850816684042941813927887003150011098862848852989617883470492172202708098748596375608090680006962544177617781084770465330726918249459148330041294308665145964702450286517205617150356561446893856337259372622234945011651118926484808652077429597405752064845940785369241719396939665915714434868390076384778622740687462410192359290516334499405074609011436159748120649956754430440263895738892365759517921164691547445823259862502494280470928904093709453823356767346065708,
1661070649235237247539258629137020844398328078322720462123677206502975516502124288429877570492127410281756237528880375584992171562809597860585265637126829960519337477101394530150841638912480154355610234398169448571827138730018605454429545613346391260787118239598352498028118331389147437443548267313371174682141403958851281684097438791701233081297889680022403378962833243293693023607611075036827052065987678458118212157801803377249200171717435889384366423827891134802109812215715771192881731522744838342376812351492211304938392402157153036961333904052069646143847382186264272492258232546575787920257904635242610512432995676174865762410163088241975565131180618393041984523817720181403245792109187144944997693188322972623810445012985099672352088891603793494020751634984680897795105713556908738,
1429102964550015734737111923885213465725034578102476995624073501858353106853297637156866945554137173758169388012544527269283027771234504286449016010415355226030369871097727985556882873340884449087287368616979452631541763272200634863893099695572362937282836637067543475254888474146587903796313672668718822016208584162736013183212561584107484240740258782441059621152193960656037518358751791313247538607872358309590554354706922163689613625606509417762930594065644884349966195299053273032616806264387604837227726659035634289408386538881264441080080607493466697079399887369235830100144091366928008950742950047221432496906869408547492518169464897590976273074644541824862663147549896812063032653509647061428731697546536979839160443065684965402558703864761042382463841720340659286159270449841358232320,
1233414084409237647932028162886881849197150044954649666210180624915279884645105432220261757085823834841648255652727628887895095618394995906602111513116389561896235707232931692486155686273130411305245717636179923316348422775633164128977425435007678319847406252995183623061833251179278903192503330498433505644184247129221107541893122687182629267396273421147873554836899322065397230358517252854972010370651992702804256899534054790373288167697368748901660903207931630948403326165686502813723439410168270110601685428791388911597211153406968762269735623804261802208828713485717413610334430436875015440579282295599423344514414899061143034569333958328942583794792207074624904123163361672656350697872760145378701895844824063172029026067206181910686076632368990227022856594681818323091660184237651376614154,
1067873836765170708958990881626889446357848707978357953431764269697647257605910269463290151358979481290576807301885582180924455927418923401874985068265351101858922571833689853244721665480714773896647484486263350492750075549050154750729816352740782361774422074940260547009444980533594289837610830845041523246748042976126549790582091447861218855287587135417686344073218010687074798562822489484711573369528041691423579931930758213585927448398457256006709639941119111261195028719173973826737040506795707426219464087231469205778385574129596043188376914093912767214164674177374444273905206447947037970542916814128725252469407387699332092413224506744257057819571285554063539518999031761941547129569502650600124425085624922268100656595342831971006683476107896830008118219698755467818415712062192750600290144,
927453977792475594310881359196854576724148651689456927508286829495603623622309040302862783088057583874358831412262124545343512014814905276088324547591550833503744896623631286644652717197007047858005509669417390494487882705392866748796480389445868674368661529298431191717356380854291987719557395381091777760538023076648574249808169962350445993228497942891092374237687563125820016453350938536226090721320647888397619315142574032150498596897260891601654605011708061390954746237125215594769864622900894562914484972983711300716371435882794322031386915798208642256140853132766269788255035438958631619580358402586370283931579979562522182230866125940102391454752986853553530311639886778970219522058294366230134483009649784837503613575734140389255080042264320635426331706785362937785668847167204994275286160902,
808019636482853341580172111204669146905788986897481827897487564849310642328347647424780415872643565321200347917060875392241238095877041274693058463537284602047720264241072085864815233139873914929885910715845548144588985965210690989075203306314282723989566407026444030383632502940154838916580851793277786353233417870239103732930234928061235545960960635508886246526789127718123670251680679086773986639296055576014829894426628237426669357124051981479108774310136370429422989458850451735289150924564068253299361520460586251756154566034865994674021212397934830915104993277716320056334989242718135059555466441119306797612802242827939341423314967555270935494699607584503795299231267998347376705492387376376957856780816093687771453327772987337779141552546953267775901916369184631606550291654458435562238815895174
]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem row_pass : checkPacked values 320 = true := by decide +kernel

end A375448Research.Packed

namespace A375448Research.Packed

def boundedRow (m : ℕ) : Bool :=
  checkPacked values m && (m==1 || values[m]! ≤ 2*m^(m+1))

def checkBlock (k : ℕ) := (List.range 8).all (fun i => boundedRow (8*k+i+1))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem block0 : checkBlock 0 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem block1 : checkBlock 1 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem block2 : checkBlock 2 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem block3 : checkBlock 3 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem block4 : checkBlock 4 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem block5 : checkBlock 5 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem block6 : checkBlock 6 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem block7 : checkBlock 7 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem block8 : checkBlock 8 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem block9 : checkBlock 9 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem block10 : checkBlock 10 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem block11 : checkBlock 11 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem block12 : checkBlock 12 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem block13 : checkBlock 13 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem block14 : checkBlock 14 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem block15 : checkBlock 15 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem block16 : checkBlock 16 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem block17 : checkBlock 17 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem block18 : checkBlock 18 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem block19 : checkBlock 19 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem block20 : checkBlock 20 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem block21 : checkBlock 21 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem block22 : checkBlock 22 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem block23 : checkBlock 23 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem block24 : checkBlock 24 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem block25 : checkBlock 25 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem block26 : checkBlock 26 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem block27 : checkBlock 27 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem block28 : checkBlock 28 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem block29 : checkBlock 29 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem block30 : checkBlock 30 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem block31 : checkBlock 31 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem block32 : checkBlock 32 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem block33 : checkBlock 33 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem block34 : checkBlock 34 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem block35 : checkBlock 35 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem block36 : checkBlock 36 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem block37 : checkBlock 37 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem block38 : checkBlock 38 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem block39 : checkBlock 39 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem every_block (k : ℕ) (hk : k < 40) : checkBlock k = true := by
  interval_cases k
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15
  · exact block16
  · exact block17
  · exact block18
  · exact block19
  · exact block20
  · exact block21
  · exact block22
  · exact block23
  · exact block24
  · exact block25
  · exact block26
  · exact block27
  · exact block28
  · exact block29
  · exact block30
  · exact block31
  · exact block32
  · exact block33
  · exact block34
  · exact block35
  · exact block36
  · exact block37
  · exact block38
  · exact block39

theorem every_row (m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ 320) : boundedRow m = true := by
  let k := (m-1)/8
  let i := (m-1)%8
  have hk : k < 40 := by dsimp [k]; omega
  have hi : i < 8 := by dsimp [i]; omega
  have he : 8*k+i+1=m := by dsimp [k,i]; omega
  have hb := every_block k hk
  rw [checkBlock, List.all_eq_true] at hb
  simpa [he] using hb i (List.mem_range.mpr hi)

end A375448Research.Packed

namespace A375448Research.Packed
open Finset Polynomial

theorem polynomial_digit (p : Polynomial ℕ) (B m : ℕ) (hB : 1 < B)
    (hd : ∀ i ≤ m, p.coeff i < B) :
    (p.eval B % B^(m+1))/B^m = p.coeff m := by
  let S := fun t => ∑ i ∈ range t, p.coeff i * B^i
  have small : ∀ t ≤ m+1, S t < B^t := by
    intro t
    induction t with
    | zero => simp [S]
    | succ k ih =>
      intro hk
      have hp := ih (by omega)
      have hc := hd k (by omega)
      have hu := Nat.mul_le_mul_right (B^k) (show p.coeff k+1 ≤ B by omega)
      have hn : 0<B^k := by positivity
      change (∑ i ∈ range (k+1), p.coeff i*B^i) < B^(k+1)
      rw [sum_range_succ, pow_succ']
      dsimp only [S] at hp
      nlinarith only [hp,hu]
  have hdvd : B^(m+1) ∣ ∑ j ∈ range (p.natDegree+1), p.coeff (m+1+j) * B^(m+1+j) := by
    apply dvd_sum
    intro j hj
    rw [pow_add]
    exact ⟨p.coeff (m+1+j)*B^j, by ring⟩
  rw [p.eval_eq_sum_range' (n := m+1+(p.natDegree+1)) (by omega) B, sum_range_add]
  simp only [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, add_zero, Nat.mod_mod]
  rw [Nat.mod_eq_of_lt (small (m+1) le_rfl)]
  dsimp only [S]
  rw [sum_range_succ, Nat.add_mul_div_right _ _ (by positivity)]
  rw [Nat.div_eq_of_lt (small m (by omega)), zero_add]

theorem cutPow_mod (base bits n : ℕ) :
    cutPow base (2^bits-1) n ≡ base^n [MOD 2^bits] := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [cutPow,Nat.ModEq]
    | succ k =>
      have h := ih ((k+1)/2) (by omega)
      rw [cutPow]
      simp only [Nat.and_two_pow_sub_one_eq_mod]
      split_ifs with he
      · have hh : k+1 = (k+1)/2+(k+1)/2 := by omega
        conv_rhs => rw [hh,pow_add]
        exact (Nat.mod_modEq _ _).trans (h.mul h)
      · have hh : k+1 = ((k+1)/2+(k+1)/2)+1 := by omega
        conv_rhs => rw [hh,pow_succ,pow_add]
        exact (Nat.mod_modEq _ _).trans (((Nat.mod_modEq _ _).trans (h.mul h)).mul_right base)

end A375448Research.Packed

namespace A375448Research.Packed
open Finset Polynomial

noncomputable def fromDigits : List ℕ → Polynomial ℕ
  | [] => 0
  | x::xs => C x + X * fromDigits xs

theorem fromDigits_coeff (a : List ℕ) (k : ℕ) :
    (fromDigits a).coeff k = a[k]?.getD 0 := by
  induction a generalizing k with
  | nil => simp [fromDigits]
  | cons x xs ih => cases k <;> simp [fromDigits, coeff_X_mul, ih]

theorem fromDigits_eval (a : List ℕ) (bits : ℕ) :
    (fromDigits a).eval (2^bits) = packed a bits := by
  induction a with
  | nil => simp [fromDigits,packed]
  | cons x xs ih => simp [fromDigits,packed] at *; rw [Nat.shiftLeft_eq, mul_comm, ih]

noncomputable def geometricPoly (n : ℕ) : Polynomial ℕ :=
  ∑ k ∈ range n, monomial k (n^k)

theorem geometric_coeff (n k : ℕ) :
    (geometricPoly n).coeff k = if k < n then n^k else 0 := by
  simp [geometricPoly, finsetSum_coeff, coeff_monomial, eq_comm]

theorem double_sum (k : ℕ) : ∑ j ∈ range (k+1), (2:ℕ)^(k-j) ≤ 2^(k+1) := by
  have aux : ∀ t : ℕ, ∑ j ∈ range t, (2:ℕ)^j ≤ 2^t := by
    intro t
    induction t with
    | zero => decide
    | succ t ih =>
      rw [sum_range_succ,pow_succ 2 t]
      omega
  have he := sum_range_reflect (fun i => (2:ℕ)^i) (k+1)
  simp only [Nat.add_sub_cancel] at he
  rw [he]
  exact aux _


theorem digit_product_bound (p q : Polynomial ℕ) (M b : ℕ)
    (hp : ∀ k ≤ M, p.coeff k ≤ 2^(10*k))
    (hq : ∀ k ≤ M, q.coeff k ≤ 2^(b+11*k)) (k : ℕ) (hk : k ≤ M) :
    (p*q).coeff k ≤ 2^(b+1+11*k) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    _ ≤ ∑ j ∈ range (k+1), 2^(b+10*k) * 2^(k-j) := by
      apply sum_le_sum
      intro j hj
      have hj' : j ≤ k := by have := mem_range.mp hj; omega
      calc
        _ ≤ 2^(10*j)*2^(b+11*(k-j)) := Nat.mul_le_mul (hp _ (by omega)) (hq _ (by omega))
        _ = _ := by rw [← pow_add, ← pow_add]; congr 1; omega
    _ ≤ 2^(b+10*k) * 2^(k+1) := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (double_sum k)
    _ = _ := by rw [← pow_add]; congr 1; omega

theorem power_digit_bound (p : Polynomial ℕ) (M : ℕ)
    (hp : ∀ k ≤ M, p.coeff k ≤ 2^(10*k)) (n : ℕ) :
    ∀ k ≤ M, (p^n).coeff k ≤ 2^(n+11*k) := by
  induction n with
  | zero =>
    intro k hk
    cases k <;> simp [Polynomial.coeff_one]
  | succ n ih =>
    intro k hk
    rw [pow_succ']
    exact digit_product_bound p _ M n hp ih k hk

theorem no_carry (p : Polynomial ℕ) (m : ℕ) (hm : m ≤ 320)
    (hp : ∀ k ≤ m, p.coeff k ≤ 2^(10*k)) (k : ℕ) (hk : k ≤ m) :
    (p^(m+1) * geometricPoly (m+1)).coeff k < 2^(rowBits m) := by
  have hg : ∀ l ≤ m, (geometricPoly (m+1)).coeff l ≤ 2^(10*l) := by
    intro l hl
    rw [geometric_coeff, if_pos (by omega), pow_mul]
    exact Nat.pow_le_pow_left (by norm_num; omega) l
  rw [mul_comm]
  apply lt_of_le_of_lt (digit_product_bound _ _ m (m+1) hg (power_digit_bound p m hp (m+1)) k hk)
  apply Nat.pow_lt_pow_right (by decide)
  unfold rowBits
  omega

end A375448Research.Packed

namespace A375448Research.Packed
open Finset Polynomial

noncomputable def rowPoly (m : ℕ) := fromDigits (values.take (m+1))

theorem basic_data_bound :
    (List.range 321).all (fun k => values[k]?.getD 0 ≤ 2^(10*k)) = true := by decide +kernel

theorem scaled_digit_bound (m k : ℕ) (hk : k ≤ m) (hm : m ≤ 320) :
    (rowPoly m).coeff k ≤ 2^(10*k) := by
  have h := List.all_eq_true.mp basic_data_bound k (List.mem_range.mpr (by omega))
  change (fromDigits _).coeff _ ≤ _
  rw [fromDigits_coeff]
  simpa [List.getElem?_take, show k < m+1 by omega] using h

theorem geom_value (n B : ℕ) (hnB : 1 < n*B) :
    (geometricPoly n).eval B = ((n*B)^n-1)/(n*B-1) := by
  rw [geometricPoly, eval_finsetSum]
  simp only [eval_monomial, ← mul_pow]
  rw [← geom_sum_mul_of_one_le hnB.le n, Nat.mul_div_cancel _ (by omega)]

theorem checked_coeff_identity (m : ℕ) (h1 : 1 ≤ m) (hm : m ≤ 320) :
    ((rowPoly m)^(m+1)*geometricPoly (m+1)).coeff m = (m+1)^(m+2) := by
  let n := m+1
  let bits := rowBits m
  let B := 2^bits
  let p := rowPoly m
  let q := p^n * geometricPoly n
  have hb : 1<B := Nat.one_lt_pow (by unfold bits rowBits; omega) (by decide)
  have hg : 1 < n*B := by dsimp [n]; nlinarith only [hb,h1]
  have hc := every_row m h1 hm
  simp only [boundedRow, Bool.and_eq_true] at hc
  have hrow := hc.1
  simp only [checkPacked, beq_iff_eq, one_mul,
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq] at hrow
  change ((cutPow (packed (values.take n) bits) (2^(bits*n)-1) n *
      (((n*B)^n-1)/(n*B-1))) % _)/_ = _ at hrow
  have hp : p.eval B = packed (values.take n) bits := fromDigits_eval _ _
  have hmod := (cutPow_mod (packed (values.take n) bits) (bits*n) n).mul_right
    (((n*B)^n-1)/(n*B-1))
  rw [← hp, ← geom_value _ _ hg] at hmod
  have he : (p.eval B)^n*(geometricPoly n).eval B=q.eval B := by simp [q]
  rw [he] at hmod
  have hq := polynomial_digit q B m hb (fun k hk => no_carry p m hm
    (fun j hj => scaled_digit_bound m j hj hm) k hk)
  change q.coeff m = _
  rw [← hq, show B^(m+1)=2^(bits*n) by rw [pow_mul],
    show B^m=2^(bits*m) by rw [pow_mul]]
  rw [← hmod]
  simpa only [hp, geom_value _ _ hg] using hrow

end A375448Research.Packed

namespace A375448Research
open PowerSeries Finset

theorem power_agrees_below (p q : PowerSeries ℝ) (n m : ℕ)
    (hl : ∀ i < m, coeff i p = coeff i q) :
    ∀ i < m, coeff i (p^n) = coeff i (q^n) := by
  have hd : X^m ∣ p-q := X_pow_dvd_iff.mpr (fun i hi => by simp [hl i hi])
  intro i hi
  have h := X_pow_dvd_iff.mp (hd.trans (sub_dvd_pow_sub_pow _ _ n)) i hi
  simpa [sub_eq_zero] using h

theorem power_first_difference (p q : PowerSeries ℝ) (n m : ℕ) (hm : 0 < m)
    (h0 : coeff 0 q = 1) (hl : ∀ i < m, coeff i p = coeff i q) :
    coeff m (p^(n+1)) - coeff m (q^(n+1)) = (n+1:ℕ)*(coeff m p-coeff m q) := by
  let v := p-q
  have hv : ∀ i < m, coeff i v=0 := fun i hi => by simp [v,hl i hi]
  have hh := coeff_large_split q v m n m hv (by omega)
  have hv' : X^m ∣ v := X_pow_dvd_iff.mpr hv
  obtain ⟨w,hw⟩ := hv'
  rw [show q+v=p by simp [v], map_add] at hh
  have hd : coeff m (((n+1 : ℕ):PowerSeries ℝ) * q^n * v) = (n+1:ℕ)*coeff m v := by
    have he : ((n+1:ℕ):PowerSeries ℝ)*q^n*v =
        C ((n+1:ℕ):ℝ)*((q^n*w)*X^m) := by rw [hw,map_natCast]; ring
    rw [he,coeff_C_mul,hw,mul_comm (X^m) w]
    have hq0 : constantCoeff q = 1 := by simpa [coeff_zero_eq_constantCoeff_apply] using h0
    simp [coeff_mul_X_pow',coeff_zero_eq_constantCoeff_apply,hq0]
  rw [hd] at hh
  simp [v] at hh
  push_cast
  linarith

theorem canonical_integer_weight (a : ℕ → ℝ) (ha : OMA.S_oeis_a375448.IsA375448 a) (m : ℕ) :
    ∑ k ∈ range (m+1), coeff k ((mk a)^(m+1))*((m+1:ℕ):ℝ)^(m-k) = ((m+1:ℕ):ℝ)^(m+2) := by
  let n := m+1
  have h := canonical_scaled_prefix a ha n (by dsimp [n]; omega)
  have hpos : (n:ℝ) ≠ 0 := by dsimp [n]; positivity
  have h' := congrArg (fun x : ℝ => x*(n:ℝ)^m) h
  change (∑ k ∈ range n, coeff k ((mk a)^n)/(n:ℝ)^k)*(n:ℝ)^m = _ at h'
  rw [sum_mul] at h'
  change ∑ k ∈ range n, coeff k ((mk a)^n)*(n:ℝ)^(m-k) = _
  convert h' using 1
  · apply sum_congr rfl
    intro k hk
    have hk' : k ≤ m := by have := mem_range.mp hk; dsimp [n] at this; omega
    have he : (n:ℝ)^m=(n:ℝ)^(m-k)*(n:ℝ)^k := by rw [← pow_add,Nat.sub_add_cancel hk']
    rw [he]
    field_simp
  · change (n:ℝ)^(m+2) = _
    rw [pow_add]
    ring

end A375448Research

namespace A375448Research.Packed
open PowerSeries Finset

def val (k : ℕ) := values[k]?.getD 0
private theorem val_zero : val 0 = 1 := by decide +kernel

private noncomputable def realSeries (m : ℕ) : PowerSeries ℝ :=
  (((rowPoly m).map (Nat.castRingHom ℝ) : Polynomial ℝ) : PowerSeries ℝ)

private theorem real_coeff (m k : ℕ) (hk : k ≤ m) : coeff k (realSeries m) = val k := by
  simp [realSeries,Polynomial.coeff_coe,Polynomial.coeff_map,rowPoly,fromDigits_coeff,
    List.getElem?_take,show k < m+1 by omega,val]

private theorem real_weight_eq (m : ℕ) (h1 : 1 ≤ m) (hm : m ≤ 320) :
    ∑ j ∈ range (m+1), coeff j ((realSeries m)^(m+1))*((m+1:ℕ):ℝ)^(m-j) = ((m+1:ℕ):ℝ)^(m+2) := by
  have hh := checked_coeff_identity m h1 hm
  rw [Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hh
  simp_rw [geometric_coeff] at hh
  have he : ∑ j ∈ range (m+1), ((rowPoly m)^(m+1)).coeff j * (m+1)^(m-j) = (m+1)^(m+2) := by
    convert hh using 2 with j hj
    simp [show m-j < m+1 by omega]
  have hd : ∀ k : ℕ, coeff k ((realSeries m)^(m+1)) = (((rowPoly m)^(m+1)).coeff k:ℝ) := by
    intro k
    unfold realSeries
    rw [← Polynomial.coe_pow, ← Polynomial.map_pow, Polynomial.coeff_coe,Polynomial.coeff_map]
    rfl
  simp_rw [hd]
  exact_mod_cast he

theorem seed_matches (a : ℕ → ℝ) (ha : OMA.S_oeis_a375448.IsA375448 a) (m : ℕ) (hm : m ≤ 320) :
    a m = (val m:ℝ) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hzero : m=0
    · subst m
      rw [val_zero, (seed_values a ha).1]
      norm_num
    have h1 : 1 ≤ m := by omega
    let p : PowerSeries ℝ := mk a
    let q := realSeries m
    have hl : ∀ i < m, coeff i p = coeff i q := by
      intro i hi
      simp [p,q,real_coeff _ _ hi.le,ih i hi (by omega)]
    have h0 : coeff 0 q=1 := by simp [q,real_coeff _ _ (Nat.zero_le m),val_zero]
    have hd := power_agrees_below p q (m+1) m hl
    have hdiff := power_first_difference p q m m h1 h0 hl
    have hpa := canonical_integer_weight a ha m
    have hqa := real_weight_eq m h1 hm
    rw [sum_range_succ] at hpa hqa
    change (∑ k ∈ range m, coeff k (p^(m+1))*((m+1:ℕ):ℝ)^(m-k)) + _ = _ at hpa
    have hpre : (∑ k ∈ range m, coeff k (p^(m+1))*((m+1:ℕ):ℝ)^(m-k)) =
      ∑ k ∈ range m, coeff k (q^(m+1))*((m+1:ℕ):ℝ)^(m-k) := by
      apply sum_congr rfl
      intro k hk
      rw [hd k (mem_range.mp hk)]
    rw [hpre] at hpa
    simp only [Nat.sub_self, pow_zero, mul_one] at hpa hqa
    have hpq : coeff m (p^(m+1)) = coeff m (q^(m+1)) := by
      change _ + coeff m (p^(m+1)) = _ at hpa
      change (∑ k ∈ range m, coeff k (q^(m+1))*((m+1:ℕ):ℝ)^(m-k)) + coeff m (q^(m+1)) = _ at hqa
      linarith
    rw [hpq,sub_self] at hdiff
    have hne : ((m+1:ℕ):ℝ) ≠ 0 := by positivity
    have hh := (mul_eq_zero.mp hdiff.symm).resolve_left hne
    simpa [p,q,real_coeff _ _ le_rfl,sub_eq_zero] using hh

theorem source_seed_bound (a : ℕ → ℝ) (ha : OMA.S_oeis_a375448.IsA375448 a) (m : ℕ)
    (h1 : 2 ≤ m) (hm : m ≤ 320) : |a m| ≤ 2*(m:ℝ)^(m+1) := by
  rw [seed_matches a ha m hm,abs_of_nonneg (by positivity)]
  have h := every_row m (by omega) hm
  have he : (m==1)=false := by simp [show m ≠ 1 by omega]
  simp only [boundedRow,Bool.and_eq_true,he,Bool.false_or,decide_eq_true_eq,List.getElem!_eq_getElem?_getD] at h
  exact_mod_cast h.2

end A375448Research.Packed

namespace A375448Research

theorem uniform_source_bound (a : ℕ → ℝ) (ha : OMA.S_oeis_a375448.IsA375448 a) :
    ∀ m, 2 ≤ m → |a m| ≤ 2*(m:ℝ)^(m+1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro h2
    by_cases hs : m ≤ 320
    · exact Packed.source_seed_bound a ha m h2 hs
    have hnear : ∀ j < 16, |filtered a (m-j)-1| ≤ 121/1000 := by
      intro j hj
      apply filtered_error a ha (m-j) (by omega)
      intro i hi hi'
      exact ih i (by omega) hi
    have hfar : ∀ j, 16 ≤ j → j ≤ m → |filtered a (m-j)| ≤ 110 := by
      intro j hj hjm
      apply filtered_rough
      intro i hi
      exact normalized_three a ha i (ih i (by omega))
    have h := bootstrap a m (by omega) hnear hfar
    have hp : (0:ℝ)<(m:ℝ)^(m+1) := pow_pos (Nat.cast_pos.mpr (by omega)) _
    simp only [normalized,if_neg (by omega : m ≠ 0),abs_div,abs_of_pos hp] at h
    exact (div_le_iff₀ hp).mp h

end A375448Research

theorem OMA.solution : type_of% @OMA.S_oeis_a375448.main := by
  intro a ha
  exact A375448Research.asymptotic_of_numeric_bound a ha (A375448Research.uniform_source_bound a ha)
