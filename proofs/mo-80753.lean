import OMAStatements.S_mo_80753
import Mathlib

namespace OMA.P80753

variable {p : ℕ} [hp : Fact p.Prime]

theorem p_gt_one : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt

theorem sq_of_int (z : ℤ_[p]) : ∃ y : ℤ_[p], y ^ 2 = 1 + (p : ℤ_[p]) ^ 3 * z ^ 4 := by
  set c : ℤ_[p] := 1 + (p : ℤ_[p]) ^ 3 * z ^ 4 with hc
  have e1 : Polynomial.aeval (1 : ℤ_[p]) (Polynomial.X ^ 2 - Polynomial.C c) =
      -((p : ℤ_[p]) ^ 3 * z ^ 4) := by
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, one_pow,
      Algebra.algebraMap_self_apply, hc]
    ring
  have e2 : Polynomial.aeval (1 : ℤ_[p]) (Polynomial.derivative (Polynomial.X ^ 2 - Polynomial.C c)) =
      2 := by
    simp
    norm_num
  have hz := PadicInt.norm_le_one z
  have hz4 : ‖z‖ ^ 4 ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
  have hnorm : ‖Polynomial.aeval (1 : ℤ_[p]) (Polynomial.X ^ 2 - Polynomial.C c)‖ <
      ‖Polynomial.aeval (1 : ℤ_[p]) (Polynomial.derivative (Polynomial.X ^ 2 - Polynomial.C c))‖ ^ 2 := by
    rw [e1, e2, norm_neg, norm_mul, norm_pow, norm_pow, PadicInt.norm_p]
    have hp1 := p_gt_one (p := p)
    have hpi : (0 : ℝ) < (p : ℝ)⁻¹ := by positivity
    have hpi1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    rcases hp.out.eq_two_or_odd' with h2 | hodd
    · subst h2
      have : (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) := by norm_num
      rw [this, PadicInt.norm_p]
      have h3 : ((2 : ℕ) : ℝ)⁻¹ ^ 3 * ‖z‖ ^ 4 ≤ ((2 : ℕ) : ℝ)⁻¹ ^ 3 := by
        have : (0 : ℝ) ≤ ((2 : ℕ) : ℝ)⁻¹ ^ 3 := by positivity
        nlinarith
      have h4 : ((2 : ℕ) : ℝ)⁻¹ ^ 3 < ((2 : ℕ) : ℝ)⁻¹ ^ 2 := by norm_num
      linarith
    · have hnd : ¬ (p : ℤ) ∣ 2 := by
        intro h
        have h' : p ∣ 2 := by exact_mod_cast h
        have := Nat.le_of_dvd (by norm_num) h'
        have := hp.out.two_le
        have : p = 2 := by omega
        rw [this] at hodd
        norm_num at hodd
      have hlt := (PadicInt.norm_int_lt_one_iff_dvd (p := p) 2).not.mpr hnd
      have hle := PadicInt.norm_le_one ((2 : ℤ) : ℤ_[p])
      have h2n : ‖((2 : ℤ) : ℤ_[p])‖ = 1 := le_antisymm hle (not_lt.mp hlt)
      have : ((2 : ℤ) : ℤ_[p]) = 2 := by norm_num
      rw [this] at h2n
      rw [h2n]
      have h3 : (p : ℝ)⁻¹ ^ 3 * ‖z‖ ^ 4 ≤ (p : ℝ)⁻¹ ^ 3 := by
        have : (0 : ℝ) ≤ (p : ℝ)⁻¹ ^ 3 := by positivity
        nlinarith
      have h4 : (p : ℝ)⁻¹ ^ 3 < 1 := pow_lt_one₀ hpi.le hpi1 (by norm_num)
      nlinarith
  obtain ⟨y, hy, -⟩ := hensels_lemma hnorm
  refine ⟨y, ?_⟩
  simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_self_apply] at hy
  linear_combination hy

theorem ball_iff (x : ℚ_[p]) : ‖x‖ ≤ 1 ↔ ∃ y : ℚ_[p], y ^ 2 = 1 + (p : ℚ_[p]) ^ 3 * x ^ 4 := by
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := sq_of_int (⟨x, hx⟩ : ℤ_[p])
    refine ⟨(y : ℚ_[p]), ?_⟩
    have := congrArg (fun t : ℤ_[p] => (t : ℚ_[p])) hy
    simp only [PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_one,
      PadicInt.coe_natCast] at this
    exact this
  · rintro ⟨y, hy⟩
    by_contra hx
    have hx' : 1 < ‖x‖ := not_le.mp hx
    have hx0 : x ≠ 0 := by
      intro h
      rw [h, norm_zero] at hx'
      linarith
    have hp1 := p_gt_one (p := p)
    have hp0 : (p : ℝ) ≠ 0 := by positivity
    set k := -x.valuation with hkdef
    have hxk : ‖x‖ = (p : ℝ) ^ k := Padic.norm_eq_zpow_neg_valuation hx0
    have hk : 1 ≤ k := by
      by_contra hk
      have hk' : k ≤ 0 := by omega
      have : (p : ℝ) ^ k ≤ 1 := zpow_le_one_of_nonpos₀ hp1.le hk'
      linarith
    have hn1 : ‖(p : ℚ_[p]) ^ 3 * x ^ 4‖ = (p : ℝ) ^ (4 * k - 3) := by
      rw [norm_mul, norm_pow, norm_pow, Padic.norm_p, hxk, zpow_sub₀ hp0, mul_comm (4 : ℤ) k,
        zpow_mul]
      norm_num
      ring
    have hgt : (1 : ℝ) < (p : ℝ) ^ (4 * k - 3) := one_lt_zpow₀ hp1 (by omega)
    have hsum : ‖1 + (p : ℚ_[p]) ^ 3 * x ^ 4‖ = (p : ℝ) ^ (4 * k - 3) := by
      rw [Padic.add_eq_max_of_ne (by rw [norm_one, hn1]; exact ne_of_lt hgt), norm_one, hn1]
      exact max_eq_right hgt.le
    have hy0 : y ≠ 0 := by
      intro h
      rw [h] at hy
      have := congrArg norm hy
      rw [hsum] at this
      simp at this
      have : (0 : ℝ) < (p : ℝ) ^ (4 * k - 3) := by positivity
      linarith
    set j := -y.valuation with hjdef
    have hyj : ‖y‖ = (p : ℝ) ^ j := Padic.norm_eq_zpow_neg_valuation hy0
    have heq : (p : ℝ) ^ (j * 2) = (p : ℝ) ^ (4 * k - 3) := by
      rw [← hsum, ← hy, norm_pow, hyj, zpow_mul]
      norm_num
    have := zpow_right_injective₀ (by positivity) (ne_of_gt hp1) heq
    omega

theorem ball_map (σ : ℚ_[p] ≃+* ℚ_[p]) (x : ℚ_[p]) (hx : ‖x‖ ≤ 1) : ‖σ x‖ ≤ 1 := by
  obtain ⟨y, hy⟩ := (ball_iff x).mp hx
  apply (ball_iff (σ x)).mpr
  refine ⟨σ y, ?_⟩
  have := congrArg σ hy
  simpa [map_add, map_mul, map_pow, map_natCast] using this

theorem norm_map_le (σ : ℚ_[p] ≃+* ℚ_[p]) (z : ℚ_[p]) : ‖σ z‖ ≤ ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz]
  have hp1 := p_gt_one (p := p)
  set v := z.valuation with hvdef
  have hzn : ‖z‖ = (p : ℝ) ^ (-v) := Padic.norm_eq_zpow_neg_valuation hz
  have hpv : ‖(p : ℚ_[p]) ^ v‖ = (p : ℝ) ^ (-v) := Padic.norm_p_zpow v
  have hpq : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hp0 : (p : ℚ_[p]) ^ v ≠ 0 := zpow_ne_zero _ hpq
  have hu : ‖z / (p : ℚ_[p]) ^ v‖ ≤ 1 := by
    rw [norm_div, hzn, hpv, div_self (by positivity)]
  have hzu : z = z / (p : ℚ_[p]) ^ v * (p : ℚ_[p]) ^ v := by
    rw [div_mul_cancel₀ _ hp0]
  have hσp : σ ((p : ℚ_[p]) ^ v) = (p : ℚ_[p]) ^ v := by
    rw [map_zpow₀, map_natCast]
  conv_lhs => rw [hzu]
  rw [map_mul, hσp, norm_mul, hpv, hzn]
  exact mul_le_of_le_one_left (by positivity) (ball_map σ _ hu)

theorem fix (σ : ℚ_[p] ≃+* ℚ_[p]) (x : ℚ_[p]) : σ x = x := by
  have key : ∀ ε > 0, ‖σ x - x‖ < 2 * ε := by
    intro ε hε
    obtain ⟨r, hr⟩ := Padic.rat_dense (p := p) x hε
    have hσr : σ (r : ℚ_[p]) = r := map_ratCast σ r
    calc ‖σ x - x‖ = ‖σ (x - r) + (r - x)‖ := by
          rw [map_sub, hσr]
          congr 1
          ring
      _ ≤ ‖σ (x - r)‖ + ‖(r : ℚ_[p]) - x‖ := norm_add_le _ _
      _ ≤ ‖x - r‖ + ‖x - r‖ := add_le_add (norm_map_le σ _) (le_of_eq (norm_sub_rev _ _))
      _ < 2 * ε := by linarith
  have h0 : ‖σ x - x‖ = 0 := by
    by_contra h
    have hpos : 0 < ‖σ x - x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
    have := key (‖σ x - x‖ / 2) (by positivity)
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

end OMA.P80753

theorem OMA.solution : type_of% @OMA.S_mo_80753.main := by
  refine ⟨fun σ x => ?_, fun p _ σ x => OMA.P80753.fix σ x⟩
  have h : σ.toRingHom = RingHom.id ℝ := Subsingleton.elim _ _
  exact RingHom.congr_fun h x
