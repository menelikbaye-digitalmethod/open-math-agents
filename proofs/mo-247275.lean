import OMAStatements.S_mo_247275
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
Proof of `OMA.S_mo_247275.main` (MathOverflow 247275 — Weighted ergodic averages for a rotation).

1. From condition (⋆) (`lim_{N → ∞} ∑_{{kγ} ≤ b} a_{N,k} = b` for all `b ∈ (0, 1)`), partition
   `[0, 1)` into `M` equal bins with `M > max(|m|, 4π|m|/ε)` for any nonzero integer `m ≠ 0`.
   Approximating `t ↦ exp(2πi m t)` by its left-endpoint step function on each bin gives error
   `< ε/2`, while the bin weights converge to `1/M`, whose weighted sum is the exact root-of-unity
   geometric sum `(1/M) ∑_{j=0}^{M-1} exp(2πi m j / M) = 0`. Thus
     `∑_{k=0}^∞ a_{N,k} exp(2πi m k γ) → 0` for all `m ≠ 0`.
2. On the Fourier basis elements `e_m = fourierLp 2 m`, rotation by `kγ` multiplies `e_m` by
   `exp(2πi m k γ)`, so `S_N(e_m) = (∑_k a_{N,k} exp(2πi m k γ)) • e_m → (∫ e_m) • e_0`.
3. By linearity, `S_N(g) → (∫ g) • e_0` for all trigonometric polynomials `g` in
   `Submodule.span ℂ (Set.range (fourierLp 2))`.
4. Since `‖S_N(h)‖ ≤ ‖h‖` and `‖(∫ h) • e_0‖ = ‖⟪e_0, h⟫‖ ≤ ‖h‖` uniformly in `N`, density of
   trigonometric polynomials in `L²(ℝ / ℤ)` (`span_fourierLp_closure_eq_top`) yields
   `S_N(f) → (∫ f) • e_0` in `L²` for every `f ∈ L²(ℝ / ℤ)`.
-/

namespace OMA.P_mo_247275

open OMA.S_mo_247275 MeasureTheory Filter
open scoped Topology ComplexConjugate

private lemma norm_cexp_I_sub_le (x y : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)‖ ≤ |x - y| := by
  have hd : ∀ s : ℝ, HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
      (Complex.exp ((s : ℂ) * Complex.I) * Complex.I) s := by
    intro s
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const Complex.I
    exact h1.cexp
  have hbound : ∀ s ∈ (Set.univ : Set ℝ),
      ‖deriv (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) s‖ ≤ 1 := by
    intro s _
    rw [(hd s).deriv, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one]
  have hlip := convex_univ.norm_image_sub_le_of_norm_deriv_le (fun s _ => (hd s).differentiableAt)
    hbound (Set.mem_univ y) (Set.mem_univ x)
  simpa [Real.norm_eq_abs] using hlip

private lemma norm_fourier_phase_sub_le (m : ℤ) (x y : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)) -
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (y : ℂ))‖ ≤
      2 * Real.pi * |(m : ℝ)| * |x - y| := by
  have h1 : 2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ) =
      (((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  have h2 : 2 * Real.pi * Complex.I * (m : ℂ) * (y : ℂ) =
      (((2 * Real.pi * (m : ℝ) * y : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [h1, h2]
  calc
    ‖Complex.exp (((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((2 * Real.pi * (m : ℝ) * y : ℝ) : ℂ) * Complex.I)‖
        ≤ |2 * Real.pi * (m : ℝ) * x - 2 * Real.pi * (m : ℝ) * y| :=
          norm_cexp_I_sub_le _ _
    _ = |2 * Real.pi * (m : ℝ) * (x - y)| := by ring_nf
    _ = 2 * Real.pi * |(m : ℝ)| * |x - y| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
            abs_of_pos Real.pi_pos]

private lemma cexp_fract_eq (m : ℤ) (x : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((Int.fract x : ℝ) : ℂ)) := by
  have hx : (x : ℂ) = ((Int.fract x : ℝ) : ℂ) + (⌊x⌋ : ℂ) := by
    have : x = Int.fract x + ⌊x⌋ := (Int.fract_add_floor x).symm
    exact_mod_cast this
  rw [hx, mul_add, Complex.exp_add]
  have hint : Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (⌊x⌋ : ℂ)) = 1 := by
    have heq : 2 * Real.pi * Complex.I * (m : ℂ) * (⌊x⌋ : ℂ) =
        ((m * ⌊x⌋ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [heq]
    exact Complex.exp_int_mul_two_pi_mul_I (m * ⌊x⌋)
  rw [hint, mul_one]

private lemma geom_sum_root_of_unity {m : ℤ} (hm : m ≠ 0) {M : ℕ} (hM : m.natAbs < M) :
    ∑ j ∈ Finset.range M,
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (((j : ℝ) / (M : ℝ) : ℝ) : ℂ)) = 0 := by
  have hM_pos : 0 < M := lt_of_le_of_lt (Nat.zero_le _) hM
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (M : ℂ))
  have hpow : ∀ j : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (((j : ℝ) / (M : ℝ) : ℝ) : ℂ)) = ζ ^ j := by
    intro j
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hpow]
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨n, hn⟩
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM_pos.ne'
    have hmul : (m : ℂ) = (n : ℂ) * (M : ℂ) := by
      have h' : (2 * Real.pi * Complex.I) * ((m : ℂ) / (M : ℂ)) =
          (2 * Real.pi * Complex.I) * (n : ℂ) := by
        linear_combination hn
      have hdiv := mul_left_cancel₀ h2piI h'
      exact (div_eq_iff hM_ne).1 hdiv
    have hint : m = n * (M : ℤ) := by exact_mod_cast hmul
    have habs : m.natAbs = n.natAbs * M := by
      rw [hint, Int.natAbs_mul, Int.natAbs_natCast]
    have hn0 : n.natAbs = 0 := by
      by_contra hne
      have h1le : 1 ≤ n.natAbs := Nat.pos_of_ne_zero hne
      have : M ≤ n.natAbs * M := Nat.le_mul_of_pos_left M h1le
      omega
    have : m.natAbs = 0 := by rw [habs, hn0, zero_mul]
    exact hm (Int.natAbs_eq_zero.1 this)
  rw [geom_sum_eq hζ_ne]
  have hζM : ζ ^ M = 1 := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM_pos.ne'
    have heq : (M : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / (M : ℂ)) =
        (m : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp [hM_ne]
    rw [heq]
    exact Complex.exp_int_mul_two_pi_mul_I m
  rw [hζM, sub_self, zero_div]

private lemma summable_a_if {a : ℕ → ℝ} (ha_nn : ∀ k, 0 ≤ a k) (ha_sum : HasSum a 1)
    (P : ℕ → Prop) [DecidablePred P] :
    Summable (fun k => if P k then a k else 0) := by
  refine Summable.of_nonneg_of_le (fun k => by split_ifs <;> [exact ha_nn k; exact le_rfl])
    (fun k => by split_ifs <;> [exact le_rfl; exact ha_nn k]) ha_sum.summable

private lemma fourier_weights_tendsto_zero {γ : ℝ} {a : ℕ → ℕ → ℝ}
    (ha_nn : ∀ N k : ℕ, 0 ≤ a N k)
    (ha_sum : ∀ N : ℕ, HasSum (a N) 1)
    (hstar : ∀ b ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun N => ∑' k : ℕ, if Int.fract ((k : ℝ) * γ) ≤ b then a N k else 0)
        atTop (𝓝 b))
    {m : ℤ} (hm : m ≠ 0) :
    Tendsto (fun N => ∑' k : ℕ,
      (a N k : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (((k : ℝ) * γ : ℝ) : ℂ)))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M0, hM0⟩ := exists_nat_gt (4 * Real.pi * |(m : ℝ)| / ε)
  let M : ℕ := max (max M0 (m.natAbs + 1)) 2
  have hM_gt_abs : m.natAbs < M := lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hM2 : 2 ≤ M := le_max_right _ _
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM_err : 2 * Real.pi * |(m : ℝ)| / (M : ℝ) < ε / 2 := by
    have hM0_le : (M0 : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast le_trans (le_max_left _ _) (le_max_left _ _)
    have h1 : 4 * Real.pi * |(m : ℝ)| < (M0 : ℝ) * ε := (div_lt_iff₀ hε).1 hM0
    have h2 : 4 * Real.pi * |(m : ℝ)| < (M : ℝ) * ε :=
      lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right hM0_le (le_of_lt hε))
    rw [div_lt_iff₀ hM_pos]
    linarith
  let F : ℕ → ℝ → ℝ := fun N b => ∑' k : ℕ, if Int.fract ((k : ℝ) * γ) ≤ b then a N k else 0
  have hF_one : ∀ N, F N 1 = 1 := by
    intro N
    have hcongr : (fun k : ℕ => if Int.fract ((k : ℝ) * γ) ≤ (1 : ℝ) then a N k else 0) = a N := by
      ext k
      rw [if_pos (le_of_lt (Int.fract_lt_one _))]
    dsimp only [F]
    rw [hcongr, (ha_sum N).tsum_eq]
  have hF_tend : ∀ j : ℕ, 1 ≤ j → j ≤ M →
      Tendsto (fun N => F N ((j : ℝ) / (M : ℝ))) atTop (𝓝 ((j : ℝ) / (M : ℝ))) := by
    intro j hj1 hjM
    by_cases hjeq : j = M
    · subst hjeq
      rw [div_self (ne_of_gt hM_pos)]
      simp_rw [hF_one]
      exact tendsto_const_nhds
    · have hjlt : j < M := lt_of_le_of_ne hjM hjeq
      apply hstar
      refine ⟨div_pos (by exact_mod_cast (by omega : 0 < j)) hM_pos, ?_⟩
      rw [div_lt_one hM_pos]
      exact_mod_cast hjlt
  let inBin : ℕ → ℝ → Prop := fun j t =>
    if j = 0 then t ≤ 1 / (M : ℝ)
    else (j : ℝ) / (M : ℝ) < t ∧ t ≤ ((j + 1 : ℕ) : ℝ) / (M : ℝ)
  classical
  have hbin_part : ∀ t : ℝ, 0 ≤ t → t < 1 →
      ∃ j ∈ Finset.range M, inBin j t ∧ ∀ j' ∈ Finset.range M, inBin j' t → j' = j := by
    intro t ht0 ht1
    by_cases h0 : t ≤ 1 / (M : ℝ)
    · refine ⟨0, Finset.mem_range.2 (by omega), by simpa [inBin] using h0, ?_⟩
      intro j' _ hj'
      by_contra hne
      simp only [inBin, if_neg hne] at hj'
      have h1j : (1 : ℝ) / (M : ℝ) ≤ (j' : ℝ) / (M : ℝ) := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hM_pos)
        exact_mod_cast Nat.pos_of_ne_zero hne
      linarith
    · push Not at h0
      let c := Nat.ceil (t * (M : ℝ))
      have hc_gt1 : 1 < c := by
        have h1 : (1 : ℝ) < t * (M : ℝ) := (div_lt_iff₀ hM_pos).1 h0
        have : (1 : ℝ) < (c : ℝ) := lt_of_lt_of_le h1 (Nat.le_ceil _)
        exact_mod_cast this
      have hc_leM : c ≤ M := Nat.ceil_le.2 (by nlinarith)
      let j := c - 1
      have hj_pos : 1 ≤ j := by omega
      have hj_ltM : j < M := by omega
      have hj_add : j + 1 = c := by omega
      have hj_lt : (j : ℝ) < t * (M : ℝ) := by
        by_contra hle
        push Not at hle
        have : c ≤ j := Nat.ceil_le.2 hle
        omega
      have hj_le : t * (M : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
        rw [hj_add]
        exact Nat.le_ceil _
      have hinj : inBin j t := by
        simp only [inBin, if_neg (by omega : j ≠ 0)]
        exact ⟨(div_lt_iff₀ hM_pos).2 hj_lt, (le_div_iff₀ hM_pos).2 hj_le⟩
      refine ⟨j, Finset.mem_range.2 hj_ltM, hinj, ?_⟩
      intro j' _ hj'
      by_cases hj'0 : j' = 0
      · simp only [inBin, if_pos hj'0] at hj'
        linarith
      · simp only [inBin, if_neg hj'0] at hj'
        have hlt1 : (j' : ℝ) < ((j + 1 : ℕ) : ℝ) := by
          have : (j' : ℝ) / (M : ℝ) < ((j + 1 : ℕ) : ℝ) / (M : ℝ) :=
            lt_of_lt_of_le hj'.1 ((le_div_iff₀ hM_pos).2 hj_le)
          exact (div_lt_div_iff_of_pos_right hM_pos).1 this
        have hlt2 : (j : ℝ) < ((j' + 1 : ℕ) : ℝ) := by
          have : (j : ℝ) / (M : ℝ) < ((j' + 1 : ℕ) : ℝ) / (M : ℝ) :=
            lt_of_lt_of_le ((div_lt_iff₀ hM_pos).2 hj_lt) hj'.2
          exact (div_lt_div_iff_of_pos_right hM_pos).1 this
        have h1 : j' < j + 1 := by exact_mod_cast hlt1
        have h2 : j < j' + 1 := by exact_mod_cast hlt2
        omega
  let cVal : ℕ → ℂ := fun j =>
    Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (((j : ℝ) / (M : ℝ) : ℝ) : ℂ))
  let hVal : ℝ → ℂ := fun t => ∑ j ∈ Finset.range M, if inBin j t then cVal j else 0
  have happrox : ∀ k : ℕ,
      ‖Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (((k : ℝ) * γ : ℝ) : ℂ)) -
        hVal (Int.fract ((k : ℝ) * γ))‖ ≤ 2 * Real.pi * |(m : ℝ)| / (M : ℝ) := by
    intro k
    set t := Int.fract ((k : ℝ) * γ)
    rw [cexp_fract_eq]
    obtain ⟨j, hjM, hjt, hjuniq⟩ := hbin_part t (Int.fract_nonneg _) (Int.fract_lt_one _)
    have hh : hVal t = cVal j := by
      dsimp only [hVal]
      rw [Finset.sum_eq_single j]
      · exact if_pos hjt
      · intro j' hj'M hne
        exact if_neg (fun h => hne (hjuniq j' hj'M h))
      · intro h; exact absurd hjM h
    rw [hh]
    have hdist : |t - (j : ℝ) / (M : ℝ)| ≤ 1 / (M : ℝ) := by
      by_cases hj0 : j = 0
      · subst hj0
        simp only [inBin, ite_true] at hjt
        have ht_nn : 0 ≤ t := Int.fract_nonneg ((k : ℝ) * γ)
        simp only [Nat.cast_zero, zero_div, sub_zero]
        rw [abs_of_nonneg ht_nn]
        exact hjt
      · simp only [inBin, if_neg hj0] at hjt
        rw [abs_of_pos (sub_pos.2 hjt.1)]
        have hadd : ((j + 1 : ℕ) : ℝ) / (M : ℝ) - (j : ℝ) / (M : ℝ) = 1 / (M : ℝ) := by
          push_cast; ring
        linarith
    calc
      ‖Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) - cVal j‖
          ≤ 2 * Real.pi * |(m : ℝ)| * |t - (j : ℝ) / (M : ℝ)| :=
            norm_fourier_phase_sub_le m t ((j : ℝ) / (M : ℝ))
      _ ≤ 2 * Real.pi * |(m : ℝ)| * (1 / (M : ℝ)) :=
            mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = 2 * Real.pi * |(m : ℝ)| / (M : ℝ) := by ring
  let W : ℕ → ℕ → ℝ := fun N j =>
    ∑' k : ℕ, if inBin j (Int.fract ((k : ℝ) * γ)) then a N k else 0
  have hW_tend : ∀ j ∈ Finset.range M, Tendsto (fun N => W N j) atTop (𝓝 (1 / (M : ℝ))) := by
    intro j hjM
    have hjlt : j < M := Finset.mem_range.1 hjM
    by_cases hj0 : j = 0
    · subst hj0
      have heq : (fun N => W N 0) = fun N => F N ((1 : ℕ) / (M : ℝ)) := by
        ext N; simp [W, F, inBin]
      rw [heq]
      simpa using hF_tend 1 (by omega) (by omega)
    · have hW_eq : ∀ N, W N j = F N (((j + 1 : ℕ) : ℝ) / (M : ℝ)) - F N ((j : ℝ) / (M : ℝ)) := by
        intro N
        have hs1 := summable_a_if (ha_nn N) (ha_sum N)
          (fun k => Int.fract ((k : ℝ) * γ) ≤ ((j + 1 : ℕ) : ℝ) / (M : ℝ))
        have hs2 := summable_a_if (ha_nn N) (ha_sum N)
          (fun k => Int.fract ((k : ℝ) * γ) ≤ (j : ℝ) / (M : ℝ))
        dsimp only [W, F]
        rw [← hs1.tsum_sub hs2]
        congr 1
        ext k
        simp only [inBin, if_neg hj0]
        have hlt : (j : ℝ) / (M : ℝ) < ((j + 1 : ℕ) : ℝ) / (M : ℝ) := by
          apply div_lt_div_of_pos_right _ hM_pos
          exact_mod_cast Nat.lt_succ_self j
        by_cases h1 : Int.fract ((k : ℝ) * γ) ≤ (j : ℝ) / (M : ℝ)
        · have h2 : Int.fract ((k : ℝ) * γ) ≤ ((j + 1 : ℕ) : ℝ) / (M : ℝ) := le_of_lt (lt_of_le_of_lt h1 hlt)
          rw [if_pos h2, if_pos h1, if_neg (fun hc => not_lt.2 h1 hc.1), sub_self]
        · push Not at h1
          by_cases h2 : Int.fract ((k : ℝ) * γ) ≤ ((j + 1 : ℕ) : ℝ) / (M : ℝ)
          · rw [if_pos h2, if_neg (not_le.2 h1), if_pos ⟨h1, h2⟩, sub_zero]
          · rw [if_neg h2, if_neg (not_le.2 h1), if_neg (fun hc => h2 hc.2), sub_self]
      simp_rw [hW_eq]
      have ht1 := hF_tend (j + 1) (by omega) (by omega)
      have ht2 := hF_tend j (by omega) (by omega)
      have hsub := ht1.sub ht2
      have hdiff : ((j + 1 : ℕ) : ℝ) / (M : ℝ) - (j : ℝ) / (M : ℝ) = 1 / (M : ℝ) := by
        push_cast; ring
      rwa [hdiff] at hsub
  have hsum_h_eq : ∀ N : ℕ,
      (∑' k : ℕ, (a N k : ℂ) * hVal (Int.fract ((k : ℝ) * γ))) =
        ∑ j ∈ Finset.range M, ((W N j : ℝ) : ℂ) * cVal j := by
    intro N
    have hterm : ∀ j ∈ Finset.range M,
        Summable (fun k : ℕ => (a N k : ℂ) * (if inBin j (Int.fract ((k : ℝ) * γ)) then cVal j else 0)) := by
      intro j _
      refine Summable.of_norm_bounded (ha_sum N).summable (fun k => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha_nn N k)]
      by_cases h : inBin j (Int.fract ((k : ℝ) * γ))
      · rw [if_pos h]
        have hc1 : ‖cVal j‖ = 1 := by
          dsimp only [cVal]
          have : 2 * Real.pi * Complex.I * (m : ℂ) * (((j : ℝ) / (M : ℝ) : ℝ) : ℂ) =
              (((2 * Real.pi * (m : ℝ) * ((j : ℝ) / (M : ℝ)) : ℝ) : ℂ) * Complex.I) := by
            push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [hc1, mul_one]
      · rw [if_neg h, norm_zero, mul_zero]
        exact ha_nn N k
    have hdistrib : (fun k : ℕ => (a N k : ℂ) * hVal (Int.fract ((k : ℝ) * γ))) =
        fun k : ℕ => ∑ j ∈ Finset.range M,
          (a N k : ℂ) * (if inBin j (Int.fract ((k : ℝ) * γ)) then cVal j else 0) := by
      ext k
      simp only [hVal, Finset.mul_sum]
    rw [hdistrib, Summable.tsum_finsetSum hterm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hfactor : (fun k : ℕ => (a N k : ℂ) * (if inBin j (Int.fract ((k : ℝ) * γ)) then cVal j else 0)) =
        fun k : ℕ => ((if inBin j (Int.fract ((k : ℝ) * γ)) then a N k else 0 : ℝ) : ℂ) * cVal j := by
      ext k
      split_ifs <;> simp
    rw [hfactor, tsum_mul_right, ← Complex.ofReal_tsum]
  have hstep_tend : Tendsto (fun N => ∑' k : ℕ, (a N k : ℂ) * hVal (Int.fract ((k : ℝ) * γ)))
      atTop (𝓝 0) := by
    simp_rw [hsum_h_eq]
    have hlim : Tendsto (fun N => ∑ j ∈ Finset.range M, ((W N j : ℝ) : ℂ) * cVal j)
        atTop (𝓝 (∑ j ∈ Finset.range M, (((1 / (M : ℝ) : ℝ) : ℂ) * cVal j))) :=
      tendsto_finsetSum _ fun j hj =>
        ((Complex.continuous_ofReal.tendsto _).comp (hW_tend j hj)).mul tendsto_const_nhds
    have hzero : (∑ j ∈ Finset.range M, (((1 / (M : ℝ) : ℝ) : ℂ) * cVal j)) = 0 := by
      rw [← Finset.mul_sum, geom_sum_root_of_unity hm hM_gt_abs, mul_zero]
    rwa [hzero] at hlim
  rw [Metric.tendsto_atTop] at hstep_tend
  obtain ⟨N₀, hN₀⟩ := hstep_tend (ε / 2) (half_pos hε)
  refine ⟨N₀, fun N hN => ?_⟩
  rw [dist_zero_right]
  have hs_main : Summable (fun k : ℕ =>
      (a N k : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (((k : ℝ) * γ : ℝ) : ℂ))) := by
    refine Summable.of_norm_bounded (ha_sum N).summable (fun k => ?_)
    have heq : 2 * Real.pi * Complex.I * (m : ℂ) * (((k : ℝ) * γ : ℝ) : ℂ) =
        (((2 * Real.pi * (m : ℝ) * ((k : ℝ) * γ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [norm_mul, heq, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (ha_nn N k)]
  have hs_h : Summable (fun k : ℕ => (a N k : ℂ) * hVal (Int.fract ((k : ℝ) * γ))) := by
    have hdistrib : (fun k : ℕ => (a N k : ℂ) * hVal (Int.fract ((k : ℝ) * γ))) =
        fun k : ℕ => ∑ j ∈ Finset.range M,
          (a N k : ℂ) * (if inBin j (Int.fract ((k : ℝ) * γ)) then cVal j else 0) := by
      ext k; simp only [hVal, Finset.mul_sum]
    rw [hdistrib]
    refine summable_sum fun j _ => Summable.of_norm_bounded (ha_sum N).summable (fun k => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha_nn N k)]
    split_ifs
    · have : ‖cVal j‖ = 1 := by
        dsimp only [cVal]
        have heq : 2 * Real.pi * Complex.I * (m : ℂ) * (((j : ℝ) / (M : ℝ) : ℝ) : ℂ) =
            (((2 * Real.pi * (m : ℝ) * ((j : ℝ) / (M : ℝ)) : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [heq, Complex.norm_exp_ofReal_mul_I]
      rw [this, mul_one]
    · simp [ha_nn N k]
  have hdiff_bound :
      ‖(∑' k : ℕ, (a N k : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (((k : ℝ) * γ : ℝ) : ℂ))) -
        (∑' k : ℕ, (a N k : ℂ) * hVal (Int.fract ((k : ℝ) * γ)))‖ ≤
        2 * Real.pi * |(m : ℝ)| / (M : ℝ) := by
    rw [← hs_main.tsum_sub hs_h]
    have hsmul : (fun k : ℕ =>
        (a N k : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (((k : ℝ) * γ : ℝ) : ℂ)) -
        (a N k : ℂ) * hVal (Int.fract ((k : ℝ) * γ))) =
        fun k : ℕ => (a N k : ℂ) *
          (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (((k : ℝ) * γ : ℝ) : ℂ)) -
            hVal (Int.fract ((k : ℝ) * γ))) := by
      ext k; ring
    rw [hsmul]
    have hnorm_sum : Summable (fun k : ℕ => a N k * (2 * Real.pi * |(m : ℝ)| / (M : ℝ))) :=
      (ha_sum N).summable.mul_right _
    have hle : ∀ k : ℕ,
        ‖(a N k : ℂ) *
          (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (((k : ℝ) * γ : ℝ) : ℂ)) -
            hVal (Int.fract ((k : ℝ) * γ)))‖ ≤
          a N k * (2 * Real.pi * |(m : ℝ)| / (M : ℝ)) := by
      intro k
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha_nn N k)]
      exact mul_le_mul_of_nonneg_left (happrox k) (ha_nn N k)
    calc
      ‖∑' k : ℕ, (a N k : ℂ) *
          (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (((k : ℝ) * γ : ℝ) : ℂ)) -
            hVal (Int.fract ((k : ℝ) * γ)))‖
          ≤ ∑' k : ℕ, ‖(a N k : ℂ) *
              (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (((k : ℝ) * γ : ℝ) : ℂ)) -
                hVal (Int.fract ((k : ℝ) * γ)))‖ :=
            norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hnorm_sum)
      _ ≤ ∑' k : ℕ, a N k * (2 * Real.pi * |(m : ℝ)| / (M : ℝ)) :=
            Summable.tsum_le_tsum hle
              (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hnorm_sum) hnorm_sum
      _ = (∑' k : ℕ, a N k) * (2 * Real.pi * |(m : ℝ)| / (M : ℝ)) := tsum_mul_right
      _ = 2 * Real.pi * |(m : ℝ)| / (M : ℝ) := by rw [(ha_sum N).tsum_eq, one_mul]
  have hstep := hN₀ N hN
  rw [dist_zero_right] at hstep
  calc
    ‖∑' k : ℕ, (a N k : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (((k : ℝ) * γ : ℝ) : ℂ))‖
        ≤ ‖(∑' k : ℕ, (a N k : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (((k : ℝ) * γ : ℝ) : ℂ))) -
            (∑' k : ℕ, (a N k : ℂ) * hVal (Int.fract ((k : ℝ) * γ)))‖ +
          ‖∑' k : ℕ, (a N k : ℂ) * hVal (Int.fract ((k : ℝ) * γ))‖ := norm_le_norm_sub_add _ _
    _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt hdiff_bound hM_err) hstep
    _ = ε := add_halves ε

private lemma summable_weightedAvg_terms {γ : ℝ} {a : ℕ → ℕ → ℝ}
    (ha_nn : ∀ N k : ℕ, 0 ≤ a N k) (ha_sum : ∀ N : ℕ, HasSum (a N) 1)
    (N : ℕ) (f : Lp ℂ 2 circleHaar) :
    Summable (fun k : ℕ => (a N k : ℂ) •
      Lp.compMeasurePreserving (rotPow γ k)
        (MeasureTheory.measurePreserving_add_right circleHaar (((k : ℝ) * γ : ℝ) : AddCircle (1 : ℝ))) f) := by
  refine Summable.of_norm_bounded ((ha_sum N).summable.mul_right ‖f‖) (fun k => ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha_nn N k)]
  change a N k * ‖Lp.compMeasurePreserving (fun x => x + (((k : ℝ) * γ : ℝ) : AddCircle (1 : ℝ)))
    (MeasureTheory.measurePreserving_add_right circleHaar _) f‖ ≤ a N k * ‖f‖
  rw [Lp.norm_compMeasurePreserving]

private lemma norm_weightedAvg_le {γ : ℝ} {a : ℕ → ℕ → ℝ}
    (ha_nn : ∀ N k : ℕ, 0 ≤ a N k) (ha_sum : ∀ N : ℕ, HasSum (a N) 1)
    (N : ℕ) (f : Lp ℂ 2 circleHaar) :
    ‖weightedAvg γ a N f‖ ≤ ‖f‖ := by
  unfold weightedAvg
  have hnorm : ∀ k : ℕ,
      ‖(a N k : ℂ) • Lp.compMeasurePreserving (rotPow γ k)
        (MeasureTheory.measurePreserving_add_right circleHaar (((k : ℝ) * γ : ℝ) : AddCircle (1 : ℝ))) f‖ =
        a N k * ‖f‖ := by
    intro k
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha_nn N k)]
    change a N k * ‖Lp.compMeasurePreserving (fun x => x + (((k : ℝ) * γ : ℝ) : AddCircle (1 : ℝ)))
      (MeasureTheory.measurePreserving_add_right circleHaar _) f‖ = a N k * ‖f‖
    rw [Lp.norm_compMeasurePreserving]
  have hs_norm : Summable (fun k : ℕ =>
      ‖(a N k : ℂ) • Lp.compMeasurePreserving (rotPow γ k)
        (MeasureTheory.measurePreserving_add_right circleHaar (((k : ℝ) * γ : ℝ) : AddCircle (1 : ℝ))) f‖) := by
    simp_rw [hnorm]
    exact (ha_sum N).summable.mul_right ‖f‖
  calc
    ‖∑' k : ℕ, (a N k : ℂ) • Lp.compMeasurePreserving (rotPow γ k)
        (MeasureTheory.measurePreserving_add_right circleHaar (((k : ℝ) * γ : ℝ) : AddCircle (1 : ℝ))) f‖
        ≤ ∑' k : ℕ, ‖(a N k : ℂ) • Lp.compMeasurePreserving (rotPow γ k)
            (MeasureTheory.measurePreserving_add_right circleHaar (((k : ℝ) * γ : ℝ) : AddCircle (1 : ℝ))) f‖ :=
          norm_tsum_le_tsum_norm hs_norm
    _ = ∑' k : ℕ, a N k * ‖f‖ := by simp_rw [hnorm]
    _ = (∑' k : ℕ, a N k) * ‖f‖ := tsum_mul_right
    _ = ‖f‖ := by rw [(ha_sum N).tsum_eq, one_mul]

private lemma weightedAvg_add {γ : ℝ} {a : ℕ → ℕ → ℝ}
    (ha_nn : ∀ N k : ℕ, 0 ≤ a N k) (ha_sum : ∀ N : ℕ, HasSum (a N) 1)
    (N : ℕ) (f g : Lp ℂ 2 circleHaar) :
    weightedAvg γ a N (f + g) = weightedAvg γ a N f + weightedAvg γ a N g := by
  unfold weightedAvg
  have h1 := summable_weightedAvg_terms (γ := γ) ha_nn ha_sum N f
  have h2 := summable_weightedAvg_terms (γ := γ) ha_nn ha_sum N g
  rw [← h1.tsum_add h2]
  congr 1
  ext k
  have hlin : Lp.compMeasurePreserving (rotPow γ k)
      (MeasureTheory.measurePreserving_add_right circleHaar (((k : ℝ) * γ : ℝ) : AddCircle (1 : ℝ))) (f + g) =
      Lp.compMeasurePreserving (rotPow γ k)
        (MeasureTheory.measurePreserving_add_right circleHaar (((k : ℝ) * γ : ℝ) : AddCircle (1 : ℝ))) f +
      Lp.compMeasurePreserving (rotPow γ k)
        (MeasureTheory.measurePreserving_add_right circleHaar (((k : ℝ) * γ : ℝ) : AddCircle (1 : ℝ))) g :=
    map_add (Lp.compMeasurePreservingₗ ℂ (rotPow γ k) _) f g
  rw [hlin, smul_add]

private lemma weightedAvg_smul {γ : ℝ} {a : ℕ → ℕ → ℝ}
    (ha_nn : ∀ N k : ℕ, 0 ≤ a N k) (ha_sum : ∀ N : ℕ, HasSum (a N) 1)
    (N : ℕ) (c : ℂ) (f : Lp ℂ 2 circleHaar) :
    weightedAvg γ a N (c • f) = c • weightedAvg γ a N f := by
  unfold weightedAvg
  have h1 := summable_weightedAvg_terms (γ := γ) ha_nn ha_sum N f
  have hsmul : (fun k : ℕ => (a N k : ℂ) • Lp.compMeasurePreserving (rotPow γ k)
      (MeasureTheory.measurePreserving_add_right circleHaar (((k : ℝ) * γ : ℝ) : AddCircle (1 : ℝ))) (c • f)) =
      fun k : ℕ => c • ((a N k : ℂ) • Lp.compMeasurePreserving (rotPow γ k)
        (MeasureTheory.measurePreserving_add_right circleHaar (((k : ℝ) * γ : ℝ) : AddCircle (1 : ℝ))) f) := by
    ext k
    have hlin : Lp.compMeasurePreserving (rotPow γ k)
        (MeasureTheory.measurePreserving_add_right circleHaar (((k : ℝ) * γ : ℝ) : AddCircle (1 : ℝ))) (c • f) =
        c • Lp.compMeasurePreserving (rotPow γ k)
          (MeasureTheory.measurePreserving_add_right circleHaar (((k : ℝ) * γ : ℝ) : AddCircle (1 : ℝ))) f :=
      map_smul (Lp.compMeasurePreservingₗ ℂ (rotPow γ k) _) c f
    rw [hlin, smul_comm]
  rw [hsmul]
  exact (h1.hasSum.const_smul c).tsum_eq

private lemma rotPow_fourierLp (γ : ℝ) (k : ℕ) (m : ℤ) :
    Lp.compMeasurePreserving (rotPow γ k)
      (MeasureTheory.measurePreserving_add_right circleHaar (((k : ℝ) * γ : ℝ) : AddCircle (1 : ℝ)))
      (fourierLp (T := (1 : ℝ)) 2 m) =
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (((k : ℝ) * γ : ℝ) : ℂ)) •
        (fourierLp (T := (1 : ℝ)) 2 m) := by
  apply Lp.ext
  have h1 := Lp.coeFn_compMeasurePreserving (fourierLp (T := (1 : ℝ)) 2 m)
    (MeasureTheory.measurePreserving_add_right circleHaar (((k : ℝ) * γ : ℝ) : AddCircle (1 : ℝ)))
  have h2 := Lp.coeFn_smul
    (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (((k : ℝ) * γ : ℝ) : ℂ)))
    (fourierLp (T := (1 : ℝ)) 2 m)
  have h3 := coeFn_fourierLp (T := (1 : ℝ)) 2 m
  have h4 : ∀ᵐ x ∂circleHaar,
      (fourierLp (T := (1 : ℝ)) 2 m) (rotPow γ k x) = fourier (T := (1 : ℝ)) m (rotPow γ k x) :=
    (MeasureTheory.measurePreserving_add_right circleHaar _).quasiMeasurePreserving.ae_eq_comp h3
  filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
  change (Lp.compMeasurePreserving (fun x => x + (((k : ℝ) * γ : ℝ) : AddCircle (1 : ℝ)))
    (MeasureTheory.measurePreserving_add_right circleHaar _) (fourierLp (T := (1 : ℝ)) 2 m)) x = _
  rw [hx1, hx2, Pi.smul_apply, hx3, Function.comp_apply]
  change (fourierLp (T := (1 : ℝ)) 2 m) (rotPow γ k x) = _
  rw [hx4]
  unfold rotPow
  induction x using QuotientAddGroup.induction_on with
  | H r =>
    have hadd : (r : AddCircle (1 : ℝ)) + (((k : ℝ) * γ : ℝ) : AddCircle (1 : ℝ)) =
        ((r + (k : ℝ) * γ : ℝ) : AddCircle (1 : ℝ)) := rfl
    rw [hadd, fourier_coe_apply, fourier_coe_apply, smul_eq_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring

private lemma integral_eq_inner_fourier0 (f : Lp ℂ 2 circleHaar) :
    (∫ x, f x ∂circleHaar) = @inner ℂ _ _ (fourierLp (T := (1 : ℝ)) 2 0) f := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_fourierLp (T := (1 : ℝ)) 2 0] with x hx
  rw [hx, fourier_zero]
  simp

private lemma norm_integral_smul_le (f : Lp ℂ 2 circleHaar) :
    ‖(∫ x, f x ∂circleHaar) • (fourierLp (T := (1 : ℝ)) 2 0)‖ ≤ ‖f‖ := by
  have hnorm0 : ‖fourierLp (T := (1 : ℝ)) 2 0‖ = 1 :=
    (orthonormal_fourier (T := (1 : ℝ))).1 0
  rw [norm_smul, hnorm0, mul_one, integral_eq_inner_fourier0]
  calc
    ‖@inner ℂ _ _ (fourierLp (T := (1 : ℝ)) 2 0) f‖
        ≤ ‖fourierLp (T := (1 : ℝ)) 2 0‖ * ‖f‖ := norm_inner_le_norm _ _
    _ = ‖f‖ := by rw [hnorm0, one_mul]

private lemma integral_fourierLp (m : ℤ) :
    (∫ x, (fourierLp (T := (1 : ℝ)) 2 m) x ∂circleHaar) = if m = 0 then 1 else 0 := by
  rw [integral_eq_inner_fourier0]
  have horth := orthonormal_iff_ite.1 (orthonormal_fourier (T := (1 : ℝ))) 0 m
  simpa [eq_comm] using horth

end OMA.P_mo_247275

open MeasureTheory Filter in
open scoped Topology in
theorem OMA.solution : type_of% @OMA.S_mo_247275.main := by
  open OMA.S_mo_247275 OMA.P_mo_247275 in
  intro γ _ a ha_nn ha_sum hstar
  let e0 : Lp ℂ 2 circleHaar := fourierLp (T := (1 : ℝ)) 2 0
  let P : Lp ℂ 2 circleHaar → Lp ℂ 2 circleHaar := fun f => (∫ x, f x ∂circleHaar) • e0
  have hP_add : ∀ f g, P (f + g) = P f + P g := by
    intro f g
    dsimp only [P]
    rw [integral_eq_inner_fourier0, integral_eq_inner_fourier0, integral_eq_inner_fourier0,
      inner_add_right, add_smul]
  have hP_smul : ∀ (c : ℂ) f, P (c • f) = c • P f := by
    intro c f
    dsimp only [P]
    rw [integral_eq_inner_fourier0, integral_eq_inner_fourier0, inner_smul_right, mul_smul]
  have hfourier : ∀ m : ℤ, Tendsto (fun N => weightedAvg γ a N (fourierLp (T := (1 : ℝ)) 2 m))
      atTop (𝓝 (P (fourierLp (T := (1 : ℝ)) 2 m))) := by
    intro m
    have havg_eq : ∀ N : ℕ,
        weightedAvg γ a N (fourierLp (T := (1 : ℝ)) 2 m) =
          (∑' k : ℕ, (a N k : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (((k : ℝ) * γ : ℝ) : ℂ))) •
            (fourierLp (T := (1 : ℝ)) 2 m) := by
      intro N
      unfold weightedAvg
      simp_rw [rotPow_fourierLp, smul_smul]
      have hs : Summable (fun k : ℕ => (a N k : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (((k : ℝ) * γ : ℝ) : ℂ))) := by
        refine Summable.of_norm_bounded (ha_sum N).summable (fun k => ?_)
        have heq : 2 * Real.pi * Complex.I * (m : ℂ) * (((k : ℝ) * γ : ℝ) : ℂ) =
            (((2 * Real.pi * (m : ℝ) * ((k : ℝ) * γ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
        rw [norm_mul, heq, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (ha_nn N k)]
      exact (hs.hasSum.smul_const _).tsum_eq
    simp_rw [havg_eq]
    by_cases hm : m = 0
    · subst hm
      have h1 : ∀ N : ℕ,
          (∑' k : ℕ, (a N k : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((0 : ℤ) : ℂ) * (((k : ℝ) * γ : ℝ) : ℂ))) = 1 := by
        intro N
        simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
        rw [← Complex.ofReal_tsum, (ha_sum N).tsum_eq, Complex.ofReal_one]
      simp_rw [h1]
      have hP0 : P (fourierLp (T := (1 : ℝ)) 2 0) = (1 : ℂ) • fourierLp (T := (1 : ℝ)) 2 0 := by
        dsimp only [P, e0]
        rw [integral_fourierLp, if_pos rfl]
      rw [hP0]
      exact tendsto_const_nhds
    · have hPm : P (fourierLp (T := (1 : ℝ)) 2 m) = (0 : ℂ) • fourierLp (T := (1 : ℝ)) 2 m := by
        dsimp only [P]
        rw [integral_fourierLp, if_neg hm, zero_smul, zero_smul]
      rw [hPm]
      exact (fourier_weights_tendsto_zero ha_nn ha_sum hstar hm).smul_const _
  have hspan : ∀ g ∈ Submodule.span ℂ (Set.range (fourierLp (T := (1 : ℝ)) 2)),
      Tendsto (fun N => weightedAvg γ a N g) atTop (𝓝 (P g)) := by
    intro g hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨m, rfl⟩
      exact hfourier m
    · have h0 : ∀ N, weightedAvg γ a N 0 = 0 := fun N => by
        have := weightedAvg_smul (γ := γ) ha_nn ha_sum N 0 0
        simpa using this
      have hP0 : P 0 = 0 := by
        have := hP_smul 0 0
        simpa using this
      simp_rw [h0, hP0]
      exact tendsto_const_nhds
    · intro x y _ _ hx hy
      simp_rw [weightedAvg_add ha_nn ha_sum, hP_add]
      exact hx.add hy
    · intro c x _ hx
      simp_rw [weightedAvg_smul ha_nn ha_sum, hP_smul]
      exact tendsto_const_nhds.smul hx
  intro f
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hdense : f ∈ closure (Submodule.span ℂ (Set.range (fourierLp (T := (1 : ℝ)) 2)) : Set (Lp ℂ 2 circleHaar)) := by
    change f ∈ (Submodule.span ℂ (Set.range (fourierLp (T := (1 : ℝ)) 2))).topologicalClosure
    rw [span_fourierLp_closure_eq_top (T := (1 : ℝ)) (p := 2) (by norm_num)]
    trivial
  rw [Metric.mem_closure_iff] at hdense
  obtain ⟨g, hg_span, hfg⟩ := hdense (ε / 3) (by positivity)
  have hg_tend := hspan g hg_span
  rw [Metric.tendsto_atTop] at hg_tend
  obtain ⟨N₀, hN₀⟩ := hg_tend (ε / 3) (by positivity)
  refine ⟨N₀, fun N hN => ?_⟩
  have hsub_avg : weightedAvg γ a N f - weightedAvg γ a N g = weightedAvg γ a N (f - g) := by
    have h := weightedAvg_add (γ := γ) ha_nn ha_sum N (f - g) g
    rw [sub_add_cancel] at h
    exact (eq_sub_of_add_eq h.symm).symm
  have hsub_P : P f - P g = P (f - g) := by
    have h := hP_add (f - g) g
    rw [sub_add_cancel] at h
    exact (eq_sub_of_add_eq h.symm).symm
  have h1 : ‖weightedAvg γ a N (f - g)‖ < ε / 3 :=
    lt_of_le_of_lt (norm_weightedAvg_le ha_nn ha_sum N (f - g)) (by simpa [dist_eq_norm] using hfg)
  have h2 : ‖weightedAvg γ a N g - P g‖ < ε / 3 := by
    simpa [dist_eq_norm] using hN₀ N hN
  have h3 : ‖P (f - g)‖ < ε / 3 :=
    lt_of_le_of_lt (norm_integral_smul_le (f - g)) (by simpa [dist_eq_norm] using hfg)
  rw [dist_eq_norm]
  have hdecomp : weightedAvg γ a N f - P f =
      weightedAvg γ a N (f - g) + (weightedAvg γ a N g - P g) - P (f - g) := by
    rw [← hsub_avg, ← hsub_P]
    abel
  rw [hdecomp]
  calc
    ‖weightedAvg γ a N (f - g) + (weightedAvg γ a N g - P g) - P (f - g)‖
        ≤ ‖weightedAvg γ a N (f - g) + (weightedAvg γ a N g - P g)‖ + ‖P (f - g)‖ :=
          norm_sub_le _ _
    _ ≤ ‖weightedAvg γ a N (f - g)‖ + ‖weightedAvg γ a N g - P g‖ + ‖P (f - g)‖ := by
          gcongr
          exact norm_add_le _ _
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add h1 h2) h3
    _ = ε := by ring
