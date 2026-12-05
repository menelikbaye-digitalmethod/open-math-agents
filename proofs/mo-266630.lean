import OMAStatements.S_mo_266630
import Mathlib

/-!
Proof of mo-266630. (1) For admissible `p ≠ q` put `r = p - q`, `u = r₁ - √d r₂`, `v = r₁ + √d r₂`.
Since `d` is not a square, `uv = r₁² - d r₂²` is a nonzero integer, so `|u||v| ≥ 1`, while
`|u| < 2√B/T` and `|v| ≤ (1 + √d) max(|r₁|, |r₂|)`. (2) The Pell solutions
`(a, b) ↦ (3a + 4b, 2a + 3b)` from `(3, 2)` have `a² - 2b² = 1`, `a - √2 b = (3 - 2√2)^(n+1) → 0`
and `a + √2 b ≥ 17 > 6` from the second one on, so two consecutive ones are admissible for
`(d, B, T) = (2, 4, 3)` with arbitrarily close values of `a - √2 b`.
-/

open OMA.S_mo_266630

namespace OMA.P_mo_266630

def pell : ℕ → ℤ × ℤ
  | 0 => (3, 2)
  | n + 1 => (3 * (pell n).1 + 4 * (pell n).2, 2 * (pell n).1 + 3 * (pell n).2)

theorem pell_pos (n : ℕ) : 3 ≤ (pell n).1 ∧ 2 ≤ (pell n).2 := by
  induction n with
  | zero => simp [pell]
  | succ n ih => simp only [pell]; omega

theorem pell_norm (n : ℕ) : (pell n).1 ^ 2 - 2 * (pell n).2 ^ 2 = 1 := by
  induction n with
  | zero => simp [pell]
  | succ n ih => simp only [pell]; linear_combination ih

theorem pell_minus (n : ℕ) : minusForm 2 (pell n) = (3 - 2 * Real.sqrt 2) ^ (n + 1) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  induction n with
  | zero => simp [minusForm, pell]; ring
  | succ n ih =>
    simp only [minusForm, pell] at ih ⊢
    push_cast at ih ⊢
    rw [pow_succ, ← ih]
    linear_combination (-(2 * ((pell n).2 : ℝ))) * h2

end OMA.P_mo_266630

open OMA.P_mo_266630 in
theorem OMA.solution : type_of% @OMA.S_mo_266630.main := by
  refine ⟨?_, ?_⟩
  · intro d B T p q hd hB hT hp hq hpq
    have hsd : Real.sqrt (d : ℝ) ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg _)
    have hsd0 : 0 ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
    have hsB : 0 < Real.sqrt B := Real.sqrt_pos.2 (by linarith)
    set r1 : ℝ := (p.1 : ℝ) - q.1 with hr1
    set r2 : ℝ := (p.2 : ℝ) - q.2 with hr2
    set u : ℝ := r1 - Real.sqrt d * r2 with hu
    set v : ℝ := r1 + Real.sqrt d * r2 with hv
    have huv : u * v = r1 ^ 2 - d * r2 ^ 2 := by
      have e : u * v = r1 ^ 2 - Real.sqrt d ^ 2 * r2 ^ 2 := by rw [hu, hv]; ring
      rw [e, hsd]
    -- the norm of r is a nonzero integer
    have hN : 1 ≤ |r1 ^ 2 - d * r2 ^ 2| := by
      have hint : r1 ^ 2 - d * r2 ^ 2 =
          (((p.1 - q.1) ^ 2 - d * (p.2 - q.2) ^ 2 : ℤ) : ℝ) := by
        rw [hr1, hr2]; push_cast; ring
      rw [hint]
      have hne : ((p.1 - q.1) ^ 2 - d * (p.2 - q.2) ^ 2 : ℤ) ≠ 0 := by
        intro h0
        by_cases h2 : p.2 = q.2
        · have : (p.1 - q.1) ^ 2 = 0 := by rw [h2, sub_self] at h0; simpa using h0
          have h1 : p.1 = q.1 := by nlinarith [sq_nonneg (p.1 - q.1), pow_eq_zero_iff (n := 2) (a := p.1 - q.1) (by norm_num) |>.1 this]
          exact hpq (Prod.ext h1 h2)
        · have hirr : Irrational (Real.sqrt d) := irrational_sqrt_natCast_iff.2 hd
          have hr2ne : ((p.2 - q.2 : ℤ) : ℝ) ≠ 0 := by
            exact_mod_cast sub_ne_zero.2 h2
          have hreal : (((p.1 - q.1 : ℤ) : ℝ)) ^ 2 = d * (((p.2 - q.2 : ℤ) : ℝ)) ^ 2 := by
            have := congrArg (fun z : ℤ => (z : ℝ)) h0
            push_cast at this ⊢
            linarith
          have hsq : Real.sqrt d = |((p.1 - q.1 : ℤ) : ℝ)| / |((p.2 - q.2 : ℤ) : ℝ)| := by
            rw [eq_div_iff (abs_ne_zero.2 hr2ne)]
            rw [← Real.sqrt_sq (abs_nonneg ((p.2 - q.2 : ℤ) : ℝ)), ← Real.sqrt_mul (Nat.cast_nonneg _),
              ← Real.sqrt_sq (abs_nonneg ((p.1 - q.1 : ℤ) : ℝ)), sq_abs, sq_abs, hreal]
          apply hirr
          refine ⟨(|p.1 - q.1| : ℤ) / (|p.2 - q.2| : ℤ), ?_⟩
          rw [hsq]; push_cast; rfl
      have : (1 : ℝ) ≤ |(((p.1 - q.1) ^ 2 - d * (p.2 - q.2) ^ 2 : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hne
      exact this
    have hup : |u| < 2 * Real.sqrt B / T := by
      have h1 := hp.2.1
      have h2 := hq.2.1
      have : u = minusForm d p - minusForm d q := by
        simp only [minusForm, hu, hr1, hr2]; ring
      rw [this]
      calc |minusForm d p - minusForm d q| ≤ |minusForm d p| + |minusForm d q| := abs_sub _ _
        _ < Real.sqrt B / T + Real.sqrt B / T := add_lt_add h1 h2
        _ = 2 * Real.sqrt B / T := by ring
    set M := max |r1| |r2| with hM
    have hvM : |v| ≤ (1 + Real.sqrt d) * M := by
      calc |v| ≤ |r1| + |Real.sqrt d * r2| := abs_add_le _ _
        _ = |r1| + Real.sqrt d * |r2| := by rw [abs_mul, abs_of_nonneg hsd0]
        _ ≤ M + Real.sqrt d * M := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
        _ = (1 + Real.sqrt d) * M := by ring
    have h1 : 1 ≤ |u| * |v| := by rw [← abs_mul, huv]; exact hN
    have hT0 : 0 < T := by linarith
    have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
    have hstep : |u| * |v| ≤ |u| * ((1 + Real.sqrt d) * M) :=
      mul_le_mul_of_nonneg_left hvM (abs_nonneg _)
    have hpos : 0 < (1 + Real.sqrt d) * M := by
      by_contra hle
      push Not at hle
      have := mul_nonpos_of_nonneg_of_nonpos (abs_nonneg u) hle
      linarith
    have hkey : 1 < 2 * Real.sqrt B / T * ((1 + Real.sqrt d) * M) := by
      calc (1 : ℝ) ≤ |u| * |v| := h1
        _ ≤ |u| * ((1 + Real.sqrt d) * M) := hstep
        _ < 2 * Real.sqrt B / T * ((1 + Real.sqrt d) * M) := mul_lt_mul_of_pos_right hup hpos
    rw [div_lt_iff₀ (by positivity)]
    rw [div_mul_eq_mul_div, lt_div_iff₀ hT0] at hkey
    calc T = 1 * T := by ring
      _ < 2 * Real.sqrt B * ((1 + Real.sqrt d) * M) := hkey
      _ = M * (2 * Real.sqrt B * (1 + Real.sqrt d)) := by ring
  · intro ε hε
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs1 : 1 < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hs2 : Real.sqrt 2 < 3 / 2 := by nlinarith [Real.sqrt_nonneg 2]
    have hs3 : 7 / 6 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
    set x : ℝ := 3 - 2 * Real.sqrt 2 with hx
    have hx0 : 0 < x := by rw [hx]; linarith
    have hx1 : x < 1 := by rw [hx]; linarith
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 2 by linarith) hx1
    have hadm : ∀ k : ℕ, admissible 2 4 3 (pell (k + 1)) := by
      intro k
      have hpos := pell_pos k
      refine ⟨?_, ?_, ?_⟩
      · have := pell_norm (k + 1)
        have hc : ((pell (k + 1)).1 : ℝ) ^ 2 - (2 : ℕ) * ((pell (k + 1)).2 : ℝ) ^ 2 = 1 := by
          exact_mod_cast this
        rw [hc]; norm_num
      · rw [pell_minus, show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        push_cast
        rw [abs_of_pos (pow_pos hx0 _)]
        calc x ^ (k + 1 + 1) ≤ x := pow_le_of_le_one hx0.le hx1.le (by omega)
          _ < 2 / 3 := by rw [hx]; linarith
      · rw [show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        simp only [plusForm, pell]
        have ha : (17 : ℝ) ≤ ((3 * (pell k).1 + 4 * (pell k).2 : ℤ) : ℝ) := by
          exact_mod_cast (by omega : (17 : ℤ) ≤ 3 * (pell k).1 + 4 * (pell k).2)
        have hb : (0 : ℝ) ≤ ((2 * (pell k).1 + 3 * (pell k).2 : ℤ) : ℝ) := by
          exact_mod_cast (by omega : (0 : ℤ) ≤ 2 * (pell k).1 + 3 * (pell k).2)
        push_cast at ha hb ⊢
        rw [abs_of_pos (by nlinarith [Real.sqrt_nonneg ((2 : ℕ) : ℝ)])]
        nlinarith [Real.sqrt_nonneg ((2 : ℕ) : ℝ)]
    refine ⟨pell (n + 1), pell (n + 2), ?_, hadm n, hadm (n + 1), ?_⟩
    · intro h
      have := congrArg Prod.fst h
      have hp := pell_pos (n + 1)
      have e : (pell (n + 2)).1 = 3 * (pell (n + 1)).1 + 4 * (pell (n + 1)).2 := rfl
      omega
    · rw [pell_minus, pell_minus]
      push_cast
      calc |x ^ (n + 1 + 1) - x ^ (n + 2 + 1)| ≤ |x ^ (n + 1 + 1)| + |x ^ (n + 2 + 1)| := abs_sub _ _
        _ = x ^ (n + 1 + 1) + x ^ (n + 2 + 1) := by
          rw [abs_of_pos (pow_pos hx0 _), abs_of_pos (pow_pos hx0 _)]
        _ ≤ x ^ n + x ^ n := add_le_add
            (pow_le_pow_of_le_one hx0.le hx1.le (show n ≤ n + 1 + 1 by omega))
            (pow_le_pow_of_le_one hx0.le hx1.le (show n ≤ n + 2 + 1 by omega))
        _ < ε := by linarith
