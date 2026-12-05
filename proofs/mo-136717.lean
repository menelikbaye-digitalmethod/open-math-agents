import OMAStatements.S_mo_136717
import Mathlib

namespace OMA.Aux136717

open scoped Real

theorem normsq_sum (s : Finset ℤ) (a : ℤ → ℝ) :
    ‖∑ k ∈ s, Complex.exp ((a k : ℂ) * Complex.I)‖ ^ 2
      = ∑ k ∈ s, ∑ l ∈ s, Real.cos (a k - a l) := by
  have hre : (∑ k ∈ s, Complex.exp ((a k : ℂ) * Complex.I)).re = ∑ k ∈ s, Real.cos (a k) := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun k _ => Complex.exp_ofReal_mul_I_re _
  have him : (∑ k ∈ s, Complex.exp ((a k : ℂ) * Complex.I)).im = ∑ k ∈ s, Real.sin (a k) := by
    rw [Complex.im_sum]
    exact Finset.sum_congr rfl fun k _ => Complex.exp_ofReal_mul_I_im _
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him, Finset.sum_mul_sum, Finset.sum_mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Real.cos_sub]

theorem int_cos (Ω L : ℝ) (j : ℕ) (hL : 2 * L * Ω = j) (hLne : L ≠ 0) (m : ℤ) :
    ∫ f in (-Ω)..Ω, Real.cos (2 * π * ((m : ℝ) * L) * f) = if m = 0 then 2 * Ω else 0 := by
  split_ifs with h
  · subst h
    simp
    ring
  · have hm : (m : ℝ) ≠ 0 := by exact_mod_cast h
    have hc : 2 * π * ((m : ℝ) * L) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (mul_ne_zero hm hLne)
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hc, integral_cos]
    have h0 : Real.sin (2 * π * ((m : ℝ) * L) * Ω) = 0 := by
      have : 2 * π * ((m : ℝ) * L) * Ω = ((m * (j : ℤ) : ℤ) : ℝ) * π := by
        push_cast
        rw [← hL]
        ring
      rw [this]
      exact Real.sin_int_mul_pi _
    rw [mul_neg, Real.sin_neg, h0]
    simp

theorem core (Ω L : ℝ) (hΩ : 0 < Ω) (j : ℕ) (hjL : 2 * L * Ω = j) (hL : 0 < L)
    (M : ℕ) (hM : 0 < M) :
    ∫ f in (-Ω)..Ω, ‖∑ k ∈ Finset.Ico (0 : ℤ) ((M ^ 2 : ℕ) : ℤ),
      Complex.exp (((2 * π * ((k : ℝ) * L) * f : ℝ) : ℂ) * Complex.I)‖ ≤ 2 * Ω * M := by
  set s := Finset.Ico (0 : ℤ) ((M ^ 2 : ℕ) : ℤ) with hs
  set g : ℝ → ℝ := fun f => ‖∑ k ∈ s,
      Complex.exp (((2 * π * ((k : ℝ) * L) * f : ℝ) : ℂ) * Complex.I)‖ with hg
  have hcont : Continuous g := by
    rw [hg]
    fun_prop
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hsq : ∀ f, g f ^ 2 = ∑ k ∈ s, ∑ l ∈ s,
      Real.cos (2 * π * ((((k - l : ℤ) : ℤ) : ℝ) * L) * f) := by
    intro f
    rw [hg]
    simp only
    rw [normsq_sum s (fun k => 2 * π * ((k : ℝ) * L) * f)]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    congr 1
    push_cast
    ring
  have hint : ∫ f in (-Ω)..Ω, g f ^ 2 = 2 * Ω * (M : ℝ) ^ 2 := by
    simp_rw [hsq]
    rw [intervalIntegral.integral_finsetSum]
    · have hk : ∀ k ∈ s, ∫ f in (-Ω)..Ω, ∑ l ∈ s,
          Real.cos (2 * π * ((((k - l : ℤ) : ℤ) : ℝ) * L) * f) = 2 * Ω := by
        intro k hk
        rw [intervalIntegral.integral_finsetSum]
        · simp_rw [int_cos Ω L j hjL hL.ne']
          rw [Finset.sum_eq_single k]
          · simp
          · intro l _ hl
            have : k - l ≠ 0 := sub_ne_zero.2 (Ne.symm hl)
            simp [this]
          · intro h
            exact absurd hk h
        · intro l _
          exact (Continuous.intervalIntegrable (by fun_prop) _ _)
      have hcard : s.card = M ^ 2 := by
        rw [hs, Int.card_Ico, sub_zero, Int.toNat_natCast]
      rw [Finset.sum_congr rfl hk, Finset.sum_const, hcard]
      simp
      ring
    · intro k _
      exact (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hpt : ∀ f, g f ≤ (g f ^ 2 + (M : ℝ) ^ 2) / (2 * M) := by
    intro f
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (g f - M)]
  have h1 : ∫ f in (-Ω)..Ω, g f ≤ ∫ f in (-Ω)..Ω, (g f ^ 2 + (M : ℝ) ^ 2) / (2 * M) :=
    intervalIntegral.integral_mono_on (by linarith) (hcont.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) (fun f _ => hpt f)
  have h2 : ∫ f in (-Ω)..Ω, (g f ^ 2 + (M : ℝ) ^ 2) / (2 * M) = 2 * Ω * M := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), hint]
    simp
    field_simp
    ring
  linarith

end OMA.Aux136717

open OMA.S_mo_136717 OMA.Aux136717 in
open scoped Real in
theorem OMA.solution : type_of% @OMA.S_mo_136717.main := by
  intro Ω hΩ δ hδ
  refine ⟨?_, ?_⟩
  · intro t _ c _
    rw [zero_mul]
    exact intervalIntegral.integral_nonneg (by linarith) fun _ _ => norm_nonneg _
  · intro A hA
    by_contra hAp
    have hA0 : 0 < A := not_le.1 hAp
    obtain ⟨j, L, hjL, hLδ, hLpos⟩ : ∃ (j : ℕ) (L : ℝ), 2 * L * Ω = j ∧ δ ≤ L ∧ 0 < L := by
      refine ⟨⌈2 * Ω * δ⌉₊ + 1, ((⌈2 * Ω * δ⌉₊ + 1 : ℕ) : ℝ) / (2 * Ω), ?_, ?_, ?_⟩
      · field_simp
      · rw [le_div_iff₀ (by positivity)]
        have := Nat.le_ceil (2 * Ω * δ)
        push_cast
        linarith
      · positivity
    obtain ⟨M, hM, hM0⟩ : ∃ M : ℕ, 2 * Ω < A * M ∧ 0 < M := by
      refine ⟨⌈2 * Ω / A⌉₊ + 1, ?_, Nat.succ_pos _⟩
      have := Nat.le_ceil (2 * Ω / A)
      have h2 : 2 * Ω / A < ((⌈2 * Ω / A⌉₊ + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      rw [div_lt_iff₀ hA0] at h2
      linarith
    set s := Finset.Ico (0 : ℤ) ((M ^ 2 : ℕ) : ℤ) with hs
    have hsep : Separated δ (fun k : ℤ => (k : ℝ) * L) := by
      intro k l hkl
      have h1 : (1 : ℝ) ≤ |((k - l : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hkl)
      have h2 : (k : ℝ) * L - (l : ℝ) * L = ((k - l : ℤ) : ℝ) * L := by
        push_cast
        ring
      rw [h2, abs_mul, abs_of_pos hLpos]
      nlinarith
    have hmain := hA (fun k : ℤ => (k : ℝ) * L) hsep (fun k => if k ∈ s then 1 else 0)
      (summable_of_ne_finset_zero (s := s) fun k hk => by simp [hk])
    have hts : ∑' k : ℤ, ‖(if k ∈ s then (1 : ℂ) else 0)‖ = (M : ℝ) ^ 2 := by
      rw [tsum_eq_sum (s := s) fun k hk => by simp [hk]]
      have e1 : ∑ k ∈ s, ‖(if k ∈ s then (1 : ℂ) else 0)‖ = ∑ k ∈ s, (1 : ℝ) :=
        Finset.sum_congr rfl fun k hk => by simp [hk]
      have hcard : s.card = M ^ 2 := by
        rw [hs, Int.card_Ico, sub_zero, Int.toNat_natCast]
      rw [e1, Finset.sum_const, hcard]
      simp
    have hint : ∫ f in (-Ω)..Ω, ‖∑' k : ℤ, (if k ∈ s then (1 : ℂ) else 0) *
        Complex.exp (2 * π * Complex.I * ((k : ℝ) * L : ℝ) * f)‖
        = ∫ f in (-Ω)..Ω, ‖∑ k ∈ s,
          Complex.exp (((2 * π * ((k : ℝ) * L) * f : ℝ) : ℂ) * Complex.I)‖ := by
      refine intervalIntegral.integral_congr fun f _ => ?_
      show ‖_‖ = ‖_‖
      rw [tsum_eq_sum (s := s) fun k hk => by simp [hk]]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [if_pos hk, one_mul]
      congr 1
      push_cast
      ring
    rw [hts, hint] at hmain
    have hc := core Ω L hΩ j hjL hLpos M hM0
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM0
    nlinarith
