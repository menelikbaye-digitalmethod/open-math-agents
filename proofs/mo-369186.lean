import OMAStatements.S_mo_369186
import Mathlib

namespace OMA.P_mo_369186

open Filter Topology Finset

section core
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

lemma nadd (a b : K) : ‖a + b‖ ≤ max ‖a‖ ‖b‖ := IsUltrametricDist.norm_add_le_max a b

lemma nsub (a b : K) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  have := nadd a (-b)
  rwa [norm_neg, ← sub_eq_add_neg] at this

lemma nsum {ι : Type*} (s : Finset ι) (f : ι → K) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC h

lemma npow_le_one (x : K) (hx : ‖x‖ ≤ 1) (n : ℕ) : ‖x ^ n‖ ≤ 1 := by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) hx

lemma geo_le (x y : K) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) :
    ‖∑ i ∈ range n, x ^ i * y ^ (n - 1 - i)‖ ≤ 1 := by
  apply nsum _ _ _ zero_le_one
  intro i _
  rw [norm_mul]
  exact mul_le_one₀ (npow_le_one x hx _) (norm_nonneg _) (npow_le_one y hy _)

lemma pow_sub_le (x y : K) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) :
    ‖x ^ n - y ^ n‖ ≤ ‖x - y‖ := by
  rw [← geom_sum₂_mul, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (geo_le x y hx hy n)

lemma head_le (x y z0 : K) (ρ : ℝ) (hρ : 0 ≤ ρ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h0 : ‖z0‖ ≤ 1)
    (hxz : ‖x - z0‖ ≤ ρ) (hyz : ‖y - z0‖ ≤ ρ) (n : ℕ) :
    ‖(x ^ n - y ^ n) - n * z0 ^ (n - 1) * (x - y)‖ ≤ ρ * ‖x - y‖ := by
  have e : (x ^ n - y ^ n) - n * z0 ^ (n - 1) * (x - y)
      = (∑ i ∈ range n, (x ^ i * y ^ (n - 1 - i) - z0 ^ (n - 1))) * (x - y) := by
    rw [sum_sub_distrib, sub_mul, geom_sum₂_mul]
    simp
  rw [e, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply nsum _ _ _ hρ
  intro i hi
  have hi' := mem_range.1 hi
  have e2 : z0 ^ (n - 1) = z0 ^ i * z0 ^ (n - 1 - i) := by
    rw [← pow_add]
    congr 1
    omega
  have e3 : x ^ i * y ^ (n - 1 - i) - z0 ^ (n - 1)
      = (x ^ i - z0 ^ i) * y ^ (n - 1 - i) + z0 ^ i * (y ^ (n - 1 - i) - z0 ^ (n - 1 - i)) := by
    rw [e2]
    ring
  rw [e3]
  refine le_trans (nadd _ _) (max_le ?_ ?_)
  · rw [norm_mul]
    calc _ ≤ ρ * 1 := mul_le_mul (le_trans (pow_sub_le x z0 hx h0 i) hxz)
          (npow_le_one y hy _) (norm_nonneg _) hρ
      _ = ρ := mul_one _
  · rw [norm_mul]
    calc _ ≤ 1 * ρ := mul_le_mul (npow_le_one z0 h0 _)
          (le_trans (pow_sub_le y z0 hy h0 _) hyz) (norm_nonneg _) zero_le_one
      _ = ρ := one_mul _

variable [CompleteSpace K]

lemma summ (c : ℕ → K) (hc0 : Tendsto (fun n => ‖c n‖) atTop (𝓝 0)) (z : K) (hz : ‖z‖ ≤ 1) :
    Summable (fun n => c n * z ^ n) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop]
  refine squeeze_zero_norm (fun n => ?_) hc0
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (npow_le_one z hz n)

theorem core (c : ℕ → K) (hc1 : ∀ n, ‖c n‖ ≤ 1) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (p : ℕ)
    (hcρ : ∀ n, p ≤ n → ‖c n‖ ≤ ρ) (hc0 : Tendsto (fun n => ‖c n‖) atTop (𝓝 0))
    (z0 : K) (hz0 : ‖z0‖ ≤ 1) (hf0 : ‖∑ n ∈ range p, c n * z0 ^ n‖ ≤ ρ)
    (D : K) (hD : D = ∑ n ∈ range p, c n * (n * z0 ^ (n - 1))) (hD1 : ‖D‖ = 1) :
    ∃ z : K, ‖z‖ ≤ 1 ∧ HasSum (fun n => c n * z ^ n) 0 := by
  have hDne : D ≠ 0 := by
    intro h
    rw [h, norm_zero] at hD1
    exact zero_ne_one hD1
  set Fn : K → K := fun z => ∑' n, c n * z ^ n with hFn
  set T : K → K := fun z => z - Fn z / D with hT
  set s : Set K := Metric.closedBall z0 ρ with hs
  have hball : ∀ z ∈ s, ‖z - z0‖ ≤ ρ := fun z hz => by
    rw [hs, Metric.mem_closedBall, dist_eq_norm] at hz
    exact hz
  have hone : ∀ z ∈ s, ‖z‖ ≤ 1 := fun z hz => by
    have e : z = (z - z0) + z0 := by ring
    rw [e]
    exact le_trans (nadd _ _) (max_le (le_trans (hball z hz) hρ1.le) hz0)
  have hz0s : z0 ∈ s := by
    rw [hs]
    exact Metric.mem_closedBall_self hρ0
  have hlip : ∀ z ∈ s, ∀ w ∈ s, ‖Fn z - Fn w - D * (z - w)‖ ≤ ρ * ‖z - w‖ := by
    intro z hz w hw
    have sz := summ c hc0 z (hone z hz)
    have sw := summ c hc0 w (hone w hw)
    have hd : Summable (fun n => c n * z ^ n - c n * w ^ n) := sz.sub sw
    have e1 : Fn z - Fn w = ∑ n ∈ range p, (c n * z ^ n - c n * w ^ n)
        + ∑' n, (c (n + p) * z ^ (n + p) - c (n + p) * w ^ (n + p)) := by
      rw [hFn]
      simp only
      rw [← sz.tsum_sub sw]
      exact (hd.sum_add_tsum_nat_add p).symm
    rw [e1, hD, sum_mul, add_sub_right_comm, ← sum_sub_distrib]
    have hnn : 0 ≤ ρ * ‖z - w‖ := mul_nonneg hρ0 (norm_nonneg _)
    refine le_trans (nadd _ _) (max_le ?_ ?_)
    · apply nsum _ _ _ hnn
      intro n _
      have e2 : c n * z ^ n - c n * w ^ n - c n * (n * z0 ^ (n - 1)) * (z - w)
          = c n * ((z ^ n - w ^ n) - n * z0 ^ (n - 1) * (z - w)) := by ring
      rw [e2, norm_mul]
      have := head_le z w z0 ρ hρ0 (hone z hz) (hone w hw) hz0 (hball z hz) (hball w hw) n
      calc _ ≤ 1 * (ρ * ‖z - w‖) := mul_le_mul (hc1 n) this (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    · apply IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hnn
      intro n
      rw [← mul_sub, norm_mul]
      exact mul_le_mul (hcρ _ (Nat.le_add_left _ _))
        (pow_sub_le z w (hone z hz) (hone w hw) _) (norm_nonneg _) hρ0
  have hTT : ∀ z ∈ s, ∀ w ∈ s, ‖T z - T w‖ ≤ ρ * ‖z - w‖ := by
    intro z hz w hw
    have e : T z - T w = -(Fn z - Fn w - D * (z - w)) / D := by
      rw [hT]
      field_simp
      ring
    rw [e, norm_div, norm_neg, hD1, div_one]
    exact hlip z hz w hw
  have hF0 : ‖Fn z0‖ ≤ ρ := by
    have sz := summ c hc0 z0 hz0
    have e1 : Fn z0 = ∑ n ∈ range p, c n * z0 ^ n + ∑' n, c (n + p) * z0 ^ (n + p) :=
      (sz.sum_add_tsum_nat_add p).symm
    rw [e1]
    refine le_trans (nadd _ _) (max_le hf0 ?_)
    apply IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hρ0
    intro n
    rw [norm_mul]
    calc _ ≤ ρ * 1 := mul_le_mul (hcρ _ (Nat.le_add_left _ _)) (npow_le_one z0 hz0 _)
          (norm_nonneg _) hρ0
      _ = ρ := mul_one _
  have hmaps : Set.MapsTo T s s := by
    intro z hz
    rw [hs, Metric.mem_closedBall, dist_eq_norm]
    have e : T z - z0 = (T z - T z0) - Fn z0 / D := by
      rw [hT]
      ring
    rw [e]
    refine le_trans (nsub _ _) (max_le ?_ ?_)
    · refine le_trans (hTT z hz z0 hz0s) ?_
      calc ρ * ‖z - z0‖ ≤ ρ * 1 :=
            mul_le_mul_of_nonneg_left (le_trans (hball z hz) hρ1.le) hρ0
        _ = ρ := mul_one _
    · rw [norm_div, hD1, div_one]
      exact hF0
  have hcontr : ContractingWith (⟨ρ, hρ0⟩ : NNReal) (hmaps.restrict T s s) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul ?_⟩
    · exact_mod_cast hρ1
    · intro x y
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      exact hTT x.1 x.2 y.1 y.2
  have hcomp : IsComplete s := (Metric.isClosed_closedBall).isComplete
  obtain ⟨y, hys, hfix, -⟩ :=
    hcontr.exists_fixedPoint' hcomp hmaps hz0s (edist_ne_top _ _)
  refine ⟨y, hone y hys, ?_⟩
  have h1 : y - Fn y / D = y := hfix
  have h2 : Fn y / D = 0 := by
    have := sub_eq_self.1 h1
    exact this
  have h3 : Fn y = 0 := by
    rcases div_eq_zero_iff.1 h2 with h | h
    · exact h
    · exact absurd h hDne
  have := (summ c hc0 y (hone y hys)).hasSum
  rw [show (∑' n, c n * y ^ n) = Fn y from rfl, h3] at this
  exact this

end core

lemma aux_term {K : Type*} [Field K] (z : K) (n : ℕ) :
    z ^ 2 * ((n : K) * z ^ (n - 1)) = n * z ^ (n + 1) := by
  cases n with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel]
    ring

lemma ode {K : Type*} [Field K] (z : K) (N : ℕ) :
    z ^ 2 * ∑ n ∈ range N, (n.factorial : K) * (n * z ^ (n - 1))
      = (1 - z) * ∑ n ∈ range N, (n.factorial : K) * z ^ n - 1 + N.factorial * z ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ, mul_add, ih, Nat.factorial_succ]
    push_cast
    linear_combination (N.factorial : K) * aux_term z N

lemma pow_dvd_fact (p : ℕ) (hp : 0 < p) (k : ℕ) : p ^ k ∣ (p * k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : p * (k + 1) = (p * k + (p - 1)) + 1 := by
      rw [mul_add]
      omega
    rw [e, Nat.factorial_succ, ← e, pow_succ, mul_comm (p ^ k) p, mul_assoc]
    apply Nat.mul_dvd_mul (dvd_refl p)
    apply Dvd.dvd.mul_left
    exact dvd_trans ih (Nat.factorial_dvd_factorial (Nat.le_add_right _ _))

end OMA.P_mo_369186

open OMA.P_mo_369186 Filter Topology Finset in
theorem OMA.solution : type_of% @OMA.S_mo_369186.main := by
  intro p hp
  have hpp : p.Prime := hp.out
  have hp2 := hpp.two_le
  set ρ : ℝ := ‖(p : PadicComplex p)‖ with hρ
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  have hρ1 : ρ < 1 := by
    have e : ((p : ℚ_[p]) : PadicComplex p) = (p : PadicComplex p) := by
      rw [PadicComplex.coe_eq]
      simp
    rw [hρ, ← e, PadicComplex.norm_extends']
    exact Padic.norm_p_lt_one
  have hc1 : ∀ n : ℕ, ‖((n.factorial : ℕ) : PadicComplex p)‖ ≤ 1 := fun n =>
    IsUltrametricDist.norm_natCast_le_one _ _
  have hpow : ∀ n k : ℕ, p * k ≤ n → ‖((n.factorial : ℕ) : PadicComplex p)‖ ≤ ρ ^ k := by
    intro n k h
    obtain ⟨m, hm⟩ := dvd_trans (pow_dvd_fact p hpp.pos k) (Nat.factorial_dvd_factorial h)
    rw [hm]
    push_cast
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_natCast_le_one _ _)
  have hcρ : ∀ n, p ≤ n → ‖((n.factorial : ℕ) : PadicComplex p)‖ ≤ ρ := by
    intro n h
    have := hpow n 1 (by omega)
    rwa [pow_one] at this
  have hc0 : Tendsto (fun n : ℕ => ‖((n.factorial : ℕ) : PadicComplex p)‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hρ1
    refine ⟨p * k, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact lt_of_le_of_lt (hpow n k hn) hk
  -- the starting point: a root of the truncation
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  let G : Polynomial (PadicComplex (q + 2)) :=
    ∑ n ∈ range (q + 2), Polynomial.C ((n.factorial : ℕ) : PadicComplex (q + 2)) * Polynomial.X ^ n
  have hGdeg : G.degree ≠ 0 := by
    intro h
    have h1 := Polynomial.eq_C_of_degree_eq_zero h
    have h2 : G.coeff (q + 1) = 0 := by
      rw [h1, Polynomial.coeff_C]
      simp
    have h3 : G.coeff (q + 1) = (((q + 1).factorial : ℕ) : PadicComplex (q + 2)) := by
      simp only [G, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single (q + 1)]
      · simp
      · intro b _ hb
        rw [if_neg (Ne.symm hb)]
      · intro hb
        exact absurd (mem_range.2 (by omega)) hb
    rw [h3] at h2
    exact (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) h2
  obtain ⟨z0, hz0root⟩ := IsAlgClosed.exists_root G hGdeg
  have hG0 : ∑ n ∈ range (q + 2), ((n.factorial : ℕ) : PadicComplex (q + 2)) * z0 ^ n = 0 := by
    have := hz0root
    simp only [G, Polynomial.IsRoot, Polynomial.eval_finset_sum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at this
    exact this
  -- the factorial of q+1 is a unit
  have hunit : 1 ≤ ‖(((q + 1).factorial : ℕ) : PadicComplex (q + 2))‖ := by
    have hcop : Nat.Coprime (q + 1).factorial (q + 2) := by
      rw [Nat.coprime_comm]
      exact (Nat.Prime.coprime_iff_not_dvd hpp).2
        (fun h => by have := (Nat.Prime.dvd_factorial hpp).1 h; omega)
    obtain ⟨a, b, hab⟩ := Nat.Coprime.isCoprime hcop
    have e : (a : PadicComplex (q + 2)) * (((q + 1).factorial : ℕ) : PadicComplex (q + 2))
        + (b : PadicComplex (q + 2)) * ((q + 2 : ℕ) : PadicComplex (q + 2)) = 1 := by
      exact_mod_cast congrArg (fun t : ℤ => (t : PadicComplex (q + 2))) hab
    have h1 := nadd ((a : PadicComplex (q + 2)) * (((q + 1).factorial : ℕ) : PadicComplex (q + 2)))
      ((b : PadicComplex (q + 2)) * ((q + 2 : ℕ) : PadicComplex (q + 2)))
    rw [e] at h1
    rw [norm_one, norm_mul, norm_mul] at h1
    rcases le_max_iff.1 h1 with h | h
    · exact le_trans h (mul_le_of_le_one_left (norm_nonneg _)
        (IsUltrametricDist.norm_intCast_le_one _ _))
    · have : ‖(b : PadicComplex (q + 2))‖ * ‖((q + 2 : ℕ) : PadicComplex (q + 2))‖ ≤ 1 * ρ :=
        mul_le_mul (IsUltrametricDist.norm_intCast_le_one _ _) le_rfl (norm_nonneg _) zero_le_one
      linarith
  have hz0 : ‖z0‖ ≤ 1 := by
    by_contra hcon
    push_neg at hcon
    rw [sum_range_succ] at hG0
    have e : (((q + 1).factorial : ℕ) : PadicComplex (q + 2)) * z0 ^ (q + 1)
        = -∑ n ∈ range (q + 1), ((n.factorial : ℕ) : PadicComplex (q + 2)) * z0 ^ n := by
      linear_combination hG0
    have h1 : ‖(((q + 1).factorial : ℕ) : PadicComplex (q + 2)) * z0 ^ (q + 1)‖ ≤ ‖z0‖ ^ q := by
      rw [e, norm_neg]
      apply nsum _ _ _ (by positivity)
      intro n hn
      rw [norm_mul, norm_pow]
      calc _ ≤ 1 * ‖z0‖ ^ q := mul_le_mul (hc1 n)
            (pow_le_pow_right₀ hcon.le (by have := mem_range.1 hn; omega)) (by positivity)
            zero_le_one
        _ = _ := one_mul _
    rw [norm_mul, norm_pow, pow_succ] at h1
    have h2 : 0 < ‖z0‖ ^ q := by positivity
    have h3 : ‖z0‖ ^ q * ‖z0‖ ≤ ‖(((q + 1).factorial : ℕ) : PadicComplex (q + 2))‖
        * (‖z0‖ ^ q * ‖z0‖) := le_mul_of_one_le_left (by positivity) hunit
    nlinarith
  set D : PadicComplex (q + 2) :=
    ∑ n ∈ range (q + 2), ((n.factorial : ℕ) : PadicComplex (q + 2)) * (n * z0 ^ (n - 1)) with hD
  have hDle : ‖D‖ ≤ 1 := by
    apply nsum _ _ _ zero_le_one
    intro n _
    rw [norm_mul, norm_mul]
    exact mul_le_one₀ (hc1 n) (by positivity)
      (mul_le_one₀ (IsUltrametricDist.norm_natCast_le_one _ _) (norm_nonneg _)
        (npow_le_one z0 hz0 _))
  have hDge : 1 ≤ ‖D‖ := by
    have hode := ode z0 (q + 2)
    rw [hG0, mul_zero, zero_sub] at hode
    have e : (1 : PadicComplex (q + 2))
        = (((q + 2).factorial : ℕ) : PadicComplex (q + 2)) * z0 ^ (q + 2) - z0 ^ 2 * D := by
      rw [hD]
      linear_combination hode
    have h1 := nsub ((((q + 2).factorial : ℕ) : PadicComplex (q + 2)) * z0 ^ (q + 2)) (z0 ^ 2 * D)
    rw [← e] at h1
    rw [norm_one] at h1
    rcases le_max_iff.1 h1 with h | h
    · rw [norm_mul] at h
      have : ‖(((q + 2).factorial : ℕ) : PadicComplex (q + 2))‖ * ‖z0 ^ (q + 2)‖ ≤ ρ * 1 :=
        mul_le_mul (hcρ _ le_rfl) (npow_le_one z0 hz0 _) (norm_nonneg _) hρ0
      linarith
    · rw [norm_mul] at h
      exact le_trans h (mul_le_of_le_one_left (norm_nonneg _) (npow_le_one z0 hz0 2))
  obtain ⟨z, hz1, hzsum⟩ := core (fun n => ((n.factorial : ℕ) : PadicComplex (q + 2))) hc1 ρ hρ0
    hρ1 (q + 2) hcρ hc0 z0 hz0 (by rw [hG0, norm_zero]; exact hρ0) D hD (le_antisymm hDle hDge)
  refine ⟨z, ?_, hzsum.tendsto_sum_nat⟩
  have h1 : ‖z‖ ^ (q + 2 - 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hz1
  have h2 : (1 : ℝ) < ((q + 2 : ℕ) : ℝ) := by
    push_cast
    have : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    linarith
  linarith
