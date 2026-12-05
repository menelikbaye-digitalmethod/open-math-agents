import OMAStatements.S_oeis_a229484
import Mathlib

/-!
# OEIS A229484: infinitely many binomial coefficients in `(2^m/(m+1), 2^m/m]` with `k < m/2`

Zhi-Hong Sun, *Inequalities for binomial coefficients*, arXiv:1310.0353v2, Conjecture 2.1.

Proof (Astra/GPT, with Opus/Claude's discrete variant; Lean formalization by Opus/Claude). Put
`m = 2n`, `k = n - d`, `D_n = (2n+1/2) C(2n,n)/4^n`, `l_n = log D_n`, `P(z) = z/2 - z^2/6` and
`W(n) = n l_n + P(l_n)`. A third-order Taylor expansion of `log (C(2n,n-d)/C(2n,n))` shows that
`|d^2 - W(n)| <= 1/6` (with `n` large and `d^2 ~ n l_n`) already forces the exact binomial window.
Near a base point `N`, the literal quadratic `beta(y) = V y + K y^2/2` (`s = sqrt W(N)`,
`A = l_N + 1/2`, `V = 2s/A`, `K = (2 - V^2/(2N))/A`) satisfies `W(N + beta(y)) ~ (s + y)^2`. A discrete
intermediate-value argument tunes `N` so that `2qK - 2p` lies in `[1/(2q^2), 1/q^2]` (`q = 2^r`, `p = 128`);
a drift argument then makes the linear coefficient nearly odd over `q`, and the bijection
`v -> b v + 2 p v^2` modulo `2^r` (for odd `b`) puts `beta` within `2/q` of an integer.
No Stirling formula, inverse function or derivative is used.
-/

namespace A229
open Real Finset

/-- `D n = (2n+1/2) C(2n,n) / 4^n`. -/
noncomputable def D (n : ℕ) : ℝ := (2 * n + 1 / 2) * (Nat.centralBinom n : ℝ) / 4 ^ n
noncomputable def l (n : ℕ) : ℝ := Real.log (D n)
noncomputable def P (z : ℝ) : ℝ := z / 2 - z ^ 2 / 6
noncomputable def W (n : ℕ) : ℝ := n * l n + P (l n)
noncomputable def xr (n : ℕ) : ℝ := (4 * n + 3) / ((4 * n + 1) * (2 * n + 2))

theorem D_pos (n : ℕ) : 0 < D n := by
  unfold D
  have := Nat.centralBinom_pos n
  positivity

theorem D_succ (n : ℕ) : D (n + 1) = D n * (1 + xr n) := by
  have h := Nat.succ_mul_centralBinom_succ n
  have h' : ((n : ℝ) + 1) * (Nat.centralBinom (n + 1) : ℝ) = 2 * (2 * n + 1) * Nat.centralBinom n := by
    exact_mod_cast h
  have hc : (Nat.centralBinom (n + 1) : ℝ) = 2 * (2 * n + 1) * Nat.centralBinom n / (n + 1) := by
    field_simp; linarith
  unfold D xr
  rw [hc]
  push_cast
  field_simp
  ring

theorem xr_pos (n : ℕ) : 0 < xr n := by unfold xr; positivity

theorem xr_le (n : ℕ) (hn : 1 ≤ n) : xr n ≤ 1 / (2 * n) := by
  unfold xr
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem xr_ge (n : ℕ) : 1 / (2 * n + 2) ≤ xr n := by
  unfold xr
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : (0 : ℝ) ≤ n := by positivity
  nlinarith

theorem l_succ (n : ℕ) : l (n + 1) = l n + Real.log (1 + xr n) := by
  unfold l
  rw [D_succ, Real.log_mul (D_pos n).ne' (by have := xr_pos n; linarith)]

theorem l_mono (n : ℕ) : l n ≤ l (n + 1) := by
  rw [l_succ]
  have : 0 ≤ Real.log (1 + xr n) := Real.log_nonneg (by have := xr_pos n; linarith)
  linarith

theorem l_monotone : Monotone l := monotone_nat_of_le_succ l_mono

theorem l_succ_le (n : ℕ) (hn : 1 ≤ n) : l (n + 1) ≤ l n + 1 / (2 * n) := by
  rw [l_succ]
  have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 + xr n by have := xr_pos n; linarith)
  have := xr_le n hn
  linarith

theorem D_one : D 1 = 5 / 4 := by
  unfold D; norm_num [Nat.centralBinom, Nat.choose]

/-- `D_N^2 ≥ (25/32)(N+1)`. -/
theorem D_sq_ge (N : ℕ) (hN : 1 ≤ N) : (25 / 32 : ℝ) * (N + 1) ≤ D N ^ 2 := by
  induction N with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [D_one]; norm_num
    · have ih := ih hn
      rw [D_succ, mul_pow]
      have hx := xr_ge n
      have hx0 := xr_pos n
      have h2 : ((n : ℝ) + 1 + 1) / (n + 1) ≤ (1 + xr n) ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have : 1 / (2 * (n : ℝ) + 2) * (n + 1) = 1 / 2 := by field_simp
        nlinarith [mul_le_mul_of_nonneg_right hx (by positivity : (0 : ℝ) ≤ n + 1)]
      have hD : 0 ≤ D n ^ 2 := sq_nonneg _
      push_cast
      calc (25 / 32 : ℝ) * (n + 1 + 1) = (25 / 32 * (n + 1)) * ((n + 1 + 1) / (n + 1)) := by
            field_simp
        _ ≤ D n ^ 2 * (1 + xr n) ^ 2 := by
            apply mul_le_mul ih h2 (by positivity) hD

/-- `D_N^2 ≤ (25/16)(2N-1)`. -/
theorem D_sq_le (N : ℕ) (hN : 1 ≤ N) : D N ^ 2 ≤ (25 / 16 : ℝ) * (2 * N - 1) := by
  induction N with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [D_one]; norm_num
    · have ih := ih hn
      rw [D_succ, mul_pow]
      have hx := xr_le n hn
      have hx0 := xr_pos n
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h2 : (1 + xr n) ^ 2 ≤ (2 * (n : ℝ) + 1) / (2 * n - 1) := by
        rw [le_div_iff₀ (by linarith)]
        have hxx : xr n * (2 * n) ≤ 1 := by
          rw [le_div_iff₀ (by positivity)] at hx; linarith
        nlinarith
      have h3 : 0 ≤ (1 + xr n) ^ 2 := sq_nonneg _
      push_cast
      calc D n ^ 2 * (1 + xr n) ^ 2 ≤ (25 / 16 * (2 * n - 1)) * ((2 * n + 1) / (2 * n - 1)) :=
            mul_le_mul ih h2 h3 (by nlinarith)
        _ = 25 / 16 * (2 * (n + 1) - 1) := by
            have : (2 * (n : ℝ) - 1) ≠ 0 := by linarith
            field_simp
            ring

theorem l_one : l 1 = Real.log (5 / 4) := by unfold l; rw [D_one]

theorem l_pos (n : ℕ) (hn : 1 ≤ n) : 0 < l n := by
  have h1 : l 1 ≤ l n := l_monotone hn
  rw [l_one] at h1
  have : 0 < Real.log (5 / 4 : ℝ) := Real.log_pos (by norm_num)
  linarith

/-- `2 l_N ≤ log (25/16 (2N-1))`. -/
theorem two_l_le (N : ℕ) (hN : 1 ≤ N) : 2 * l N ≤ Real.log ((25 / 16 : ℝ) * (2 * N - 1)) := by
  have h := D_sq_le N hN
  have : 2 * l N = Real.log (D N ^ 2) := by
    unfold l; rw [Real.log_pow]; push_cast; ring
  rw [this]
  exact Real.log_le_log (by have := D_pos N; positivity) h

theorem two_l_ge (N : ℕ) (hN : 1 ≤ N) : Real.log ((25 / 32 : ℝ) * (N + 1)) ≤ 2 * l N := by
  have h := D_sq_ge N hN
  have : 2 * l N = Real.log (D N ^ 2) := by
    unfold l; rw [Real.log_pow]; push_cast; ring
  rw [this]
  exact Real.log_le_log (by positivity) h

end A229

namespace A229
open Real Finset

/-- Exact product formula for `C(2n, n-d)`. -/
theorem choose_prod (n d : ℕ) (hd : d ≤ n) :
    (Nat.choose (2 * n) (n - d) : ℝ) =
      Nat.centralBinom n * ∏ j ∈ range d, (((n : ℝ) - j) / (n + j + 1)) := by
  induction d with
  | zero => simp [Nat.centralBinom]
  | succ d ih =>
    have ih := ih (by omega)
    rw [prod_range_succ, ← mul_assoc, ← ih]
    have h := Nat.choose_succ_right_eq (2 * n) (n - d - 1)
    have e1 : n - d - 1 + 1 = n - d := by omega
    have e2 : 2 * n - (n - d - 1) = n + d + 1 := by omega
    rw [e1, e2] at h
    have e3 : n - (d + 1) = n - d - 1 := by omega
    rw [e3]
    have h' : (Nat.choose (2 * n) (n - d) : ℝ) * ((n - d : ℕ) : ℝ) =
        (Nat.choose (2 * n) (n - d - 1) : ℝ) * ((n + d + 1 : ℕ) : ℝ) := by exact_mod_cast h
    have e4 : ((n - d : ℕ) : ℝ) = n - d := by
      push_cast [Nat.cast_sub (show d ≤ n by omega)]; ring
    rw [e4] at h'
    push_cast at h'
    field_simp
    linarith

/-- Third-order Taylor bound for `log (1+x)`. -/
theorem log_taylor (x : ℝ) (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - (x - x ^ 2 / 2 + x ^ 3 / 3)| ≤ 2 * x ^ 4 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg]; linarith) 3
  rw [abs_neg] at h
  rw [show Real.log (1 + x) - (x - x ^ 2 / 2 + x ^ 3 / 3) =
      (∑ i ∈ range 3, (-x) ^ (i + 1) / ((i : ℝ) + 1)) + Real.log (1 - -x) by
    simp only [sum_range_succ, sum_range_zero]; push_cast; ring_nf]
  have hx4 : |x| ^ (3 + 1) = x ^ 4 := by
    rw [show (3 : ℕ) + 1 = 4 from rfl, pow_abs, abs_of_nonneg (by positivity)]
  rw [hx4] at h
  have hpos : 0 < 1 - |x| := by linarith
  calc _ ≤ x ^ 4 / (1 - |x|) := h
    _ ≤ x ^ 4 / (1 / 2) := by
        apply div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    _ = 2 * x ^ 4 := by ring

/-- The log-sum of the ratios, closed form plus error. -/
theorem sum_log_bound (n d : ℕ) (hn : 1 ≤ n) (hd : 2 * d ≤ n) :
    |∑ j ∈ range d, Real.log (((n : ℝ) - j) / (n + j + 1)) -
      (-(d : ℝ) ^ 2 / n + (d : ℝ) ^ 2 / (2 * n ^ 2) - (d : ℝ) ^ 2 * ((d : ℝ) ^ 2 + 1) / (6 * n ^ 3))|
      ≤ 4 * (d : ℝ) ^ 5 / n ^ 4 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  induction d with
  | zero => simp
  | succ d ih =>
    have ih := ih (by omega)
    rw [sum_range_succ]
    set a : ℝ := d / n with ha
    set b : ℝ := (d + 1) / n with hb
    have hdn : (2 : ℝ) * (d + 1) ≤ n := by exact_mod_cast hd
    have ha0 : 0 ≤ a := by positivity
    have hb1 : b ≤ 1 / 2 := by rw [hb, div_le_iff₀ hn0]; linarith
    have hab : a ≤ b := by rw [ha, hb]; gcongr; linarith
    have hlt : a < 1 := by rw [ha, div_lt_one hn0]; linarith
    have hpos1 : 0 < 1 + -a := by linarith
    have hterm : Real.log (((n : ℝ) - d) / (n + d + 1)) = Real.log (1 + -a) - Real.log (1 + b) := by
      rw [← Real.log_div hpos1.ne' (by positivity)]
      congr 1
      rw [ha, hb]; field_simp; ring
    rw [hterm]
    have t1 := log_taylor (-a) (by rw [abs_neg, abs_of_nonneg ha0]; linarith)
    have t2 := log_taylor b (by rw [abs_of_nonneg (by positivity)]; linarith)
    have key : (-(((d + 1 : ℕ) : ℝ)) ^ 2 / n + ((d + 1 : ℕ) : ℝ) ^ 2 / (2 * n ^ 2) -
        ((d + 1 : ℕ) : ℝ) ^ 2 * (((d + 1 : ℕ) : ℝ) ^ 2 + 1) / (6 * n ^ 3)) =
        (-(d : ℝ) ^ 2 / n + (d : ℝ) ^ 2 / (2 * n ^ 2) - (d : ℝ) ^ 2 * ((d : ℝ) ^ 2 + 1) / (6 * n ^ 3)) +
        (((-a) - (-a) ^ 2 / 2 + (-a) ^ 3 / 3) - (b - b ^ 2 / 2 + b ^ 3 / 3)) := by
      rw [ha, hb]; push_cast; field_simp; ring
    rw [key]
    have e4 : 2 * (-a) ^ 4 + 2 * b ^ 4 ≤ 4 * (((d + 1 : ℕ) : ℝ) ^ 5 - (d : ℝ) ^ 5) / n ^ 4 := by
      have : 2 * (-a) ^ 4 + 2 * b ^ 4 = (2 * (d : ℝ) ^ 4 + 2 * ((d : ℝ) + 1) ^ 4) / n ^ 4 := by
        rw [ha, hb]; field_simp
      rw [this]
      apply div_le_div_of_nonneg_right _ (by positivity)
      push_cast
      have hd0 : (0 : ℝ) ≤ d := by positivity
      nlinarith [pow_nonneg hd0 2, pow_nonneg hd0 3, pow_nonneg hd0 4]
    have : 4 * ((d + 1 : ℕ) : ℝ) ^ 5 / n ^ 4 =
        4 * (d : ℝ) ^ 5 / n ^ 4 + 4 * (((d + 1 : ℕ) : ℝ) ^ 5 - (d : ℝ) ^ 5) / n ^ 4 := by ring
    rw [this]
    calc _ = |(∑ j ∈ range d, Real.log (((n : ℝ) - j) / (n + j + 1)) -
          (-(d : ℝ) ^ 2 / n + (d : ℝ) ^ 2 / (2 * n ^ 2) - (d : ℝ) ^ 2 * ((d : ℝ) ^ 2 + 1) / (6 * n ^ 3))) +
          ((Real.log (1 + -a) - ((-a) - (-a) ^ 2 / 2 + (-a) ^ 3 / 3)) -
            (Real.log (1 + b) - (b - b ^ 2 / 2 + b ^ 3 / 3)))| := by ring_nf
      _ ≤ _ := by
        refine (abs_add_le _ _).trans (add_le_add ih ?_)
        exact (abs_sub _ _).trans (by linarith)

end A229

namespace A229
open Real Finset

def Good (p : ℕ × ℕ) : Prop :=
  2 * p.2 < p.1 ∧ 2 ^ p.1 < (p.1 + 1) * Nat.choose p.1 p.2 ∧ p.1 * Nat.choose p.1 p.2 ≤ 2 ^ p.1

/-- From a log-window to the exact binomial inequalities. -/
theorem good_of_E (n d : ℕ) (hn : 3 ≤ n) (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (hE : |Real.log ((2 * n + 1 / 2) * (Nat.choose (2 * n) (n - d) : ℝ) / 4 ^ n)| ≤ 1 / (5 * n)) :
    Good (2 * n, n - d) := by
  have hn0 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : 0 < Nat.choose (2 * n) (n - d) := Nat.choose_pos (by omega)
  have hcR : (0 : ℝ) < Nat.choose (2 * n) (n - d) := by exact_mod_cast hc
  set c : ℝ := (Nat.choose (2 * n) (n - d) : ℝ) with hcdef
  set X : ℝ := (2 * n + 1 / 2) * c / 4 ^ n with hX
  have hX0 : 0 < X := by positivity
  have h4 : (0 : ℝ) < 4 ^ n := by positivity
  rcases abs_le.mp hE with ⟨hlo, hhi⟩
  -- upper
  have hup : X ≤ 1 + 1 / (4 * n) := by
    have h1 : 1 / (5 * (n : ℝ)) ≤ Real.log (1 + 1 / (4 * n)) := by
      have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 + 1 / (4 * n) by positivity)
      refine le_trans ?_ this
      rw [show (1 : ℝ) - (1 + 1 / (4 * (n : ℝ)))⁻¹ = 1 / (4 * (n : ℝ) + 1) by field_simp; ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have := hhi.trans h1
    exact (Real.log_le_log_iff hX0 (by positivity)).mp this
  have hlow : 1 - 1 / (4 * n + 2) < X := by
    have h1 : Real.log (1 - 1 / (4 * n + 2)) < -(1 / (5 * (n : ℝ))) := by
      have hp : (0 : ℝ) < 1 - 1 / (4 * n + 2) := by
        rw [sub_pos, div_lt_one (by positivity)]; linarith
      have := Real.log_le_sub_one_of_pos hp
      have h2 : -(1 / (4 * (n : ℝ) + 2)) < -(1 / (5 * n)) := by
        rw [neg_lt_neg_iff, div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
      linarith
    have hp : (0 : ℝ) < 1 - 1 / (4 * n + 2) := by
      rw [sub_pos, div_lt_one (by positivity)]; linarith
    exact (Real.log_lt_log_iff hp hX0).mp (lt_of_lt_of_le h1 hlo)
  have e4 : ((2 : ℕ) ^ (2 * n) : ℝ) = 4 ^ n := by rw [pow_mul]; norm_num
  refine ⟨by omega, ?_, ?_⟩
  · -- 4^n < (2n+1) c
    have : (4 : ℝ) ^ n < (2 * n + 1) * c := by
      rw [hX, lt_div_iff₀ h4] at hlow
      have e : (1 - 1 / (4 * (n : ℝ) + 2)) * 4 ^ n = (4 * n + 1) / (4 * n + 2) * 4 ^ n := by
        field_simp; ring
      rw [e] at hlow
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at hlow
      nlinarith
    have : ((2 ^ (2 * n) : ℕ) : ℝ) < (((2 * n + 1) * Nat.choose (2 * n) (n - d) : ℕ) : ℝ) := by
      push_cast; rw [pow_mul]; norm_num; linarith
    exact_mod_cast this
  · have : 2 * n * c ≤ (4 : ℝ) ^ n := by
      rw [hX, div_le_iff₀ h4] at hup
      have e : (1 + 1 / (4 * (n : ℝ))) * 4 ^ n = (4 * n + 1) / (4 * n) * 4 ^ n := by
        field_simp
      rw [e, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hup
      nlinarith
    have : (((2 * n) * Nat.choose (2 * n) (n - d) : ℕ) : ℝ) ≤ ((2 ^ (2 * n) : ℕ) : ℝ) := by
      push_cast; rw [pow_mul]; norm_num; linarith
    exact_mod_cast this

/-- `log ((2n+1/2) C(2n,n-d)/4^n) = l n + Σ log ratios`. -/
theorem E_eq (n d : ℕ) (hd : d < n) :
    Real.log ((2 * n + 1 / 2) * (Nat.choose (2 * n) (n - d) : ℝ) / 4 ^ n) =
      l n + ∑ j ∈ range d, Real.log (((n : ℝ) - j) / (n + j + 1)) := by
  rw [choose_prod n d hd.le]
  have hpos : ∀ j ∈ range d, (0 : ℝ) < ((n : ℝ) - j) / (n + j + 1) := by
    intro j hj
    have : j < n := lt_trans (mem_range.mp hj) hd
    have : (j : ℝ) < n := by exact_mod_cast this
    apply div_pos (by linarith) (by positivity)
  rw [← Real.log_prod (fun j hj => (hpos j hj).ne')]
  unfold l D
  rw [← Real.log_mul (by have := Nat.centralBinom_pos n; positivity)
    (prod_pos hpos).ne']
  congr 1
  ring

theorem key_alg (n L S d2 : ℝ) (hn : 0 < n) :
    n * (L + S) = -(d2 - (n * L + P L)) + (P (d2 / n) - P L) - d2 / (6 * n ^ 2) +
      n * (S - (-d2 / n + d2 / (2 * n ^ 2) - d2 * (d2 + 1) / (6 * n ^ 3))) := by
  unfold P; field_simp; ring

theorem ul_alg (n L d2 : ℝ) (hn : 0 < n) : d2 / n - L = (P L + (d2 - (n * L + P L))) / n := by
  field_simp; ring

theorem final_bound (n Λ d δ a b c : ℝ) (hnp : 0 < n) (hΛ0 : 0 ≤ Λ) (hd0 : 1 ≤ d)
    (hs1 : 1000 * (Λ + 1) ^ 3 ≤ n) (hs2 : 1000 * (Λ + 1) ^ 2 * d ≤ n) (hδ : |δ| ≤ 1 / 6)
    (ha : |a| ≤ (Λ + 1) ^ 3 / n) (hc : |c| ≤ 4 * (Λ + 1) ^ 2 * d / n) (hb : b ≤ (Λ + 1) / (6 * n))
    (hb0 : 0 ≤ b) : |-δ + a - b + c| ≤ 1 / 5 := by
  have hb1 : (Λ + 1) ^ 3 / n ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ hnp (by norm_num)]; linarith only [hs1]
  have hb2 : 4 * (Λ + 1) ^ 2 * d / n ≤ 4 / 1000 := by
    rw [div_le_div_iff₀ hnp (by norm_num)]; linarith only [hs2]
  have h3 : (Λ + 1) ≤ (Λ + 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hb3 : (Λ + 1) / (6 * n) ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hs1, h3, hnp]
  have e1 := abs_add_le (-δ + a - b) c
  have e2 := abs_sub (-δ + a) b
  have e3 := abs_add_le (-δ) a
  have e4 : |-δ| ≤ 1 / 6 := by rwa [abs_neg]
  have e5 : |b| = b := abs_of_nonneg hb0
  linarith

/-- Transfer: `|d² - W n| ≤ 1/6` (plus size conditions) gives a good pair. -/
theorem good_of_delta (n d : ℕ) (Λ : ℝ) (hn : 3 ≤ n) (hd1 : 1 ≤ d) (hdn : 2 * d ≤ n)
    (hl0 : 0 ≤ l n) (hlΛ : l n ≤ Λ) (hu : (d : ℝ) ^ 2 ≤ n * (Λ + 1))
    (hs1 : 1000 * (Λ + 1) ^ 3 ≤ n) (hs2 : 1000 * (Λ + 1) ^ 2 * d ≤ n)
    (hδ : |(d : ℝ) ^ 2 - W n| ≤ 1 / 6) : Good (2 * n, n - d) := by
  apply good_of_E n d hn hd1 (by omega)
  rw [E_eq n d (by omega)]
  have hS := sum_log_bound n d (by omega) hdn
  set S := ∑ j ∈ range d, Real.log (((n : ℝ) - j) / (n + j + 1))
  have hn0 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n := by linarith
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hΛ0 : 0 ≤ Λ := hl0.trans hlΛ
  set δ := (d : ℝ) ^ 2 - W n with hδdef
  set u := (d : ℝ) ^ 2 / n with hudef
  set e := S - (-(d : ℝ) ^ 2 / n + (d : ℝ) ^ 2 / (2 * n ^ 2) - (d : ℝ) ^ 2 * ((d : ℝ) ^ 2 + 1) / (6 * n ^ 3))
  -- n * (l + S) = -δ + (P u - P l) - d²/(6n²) + n e
  have hW : W n = n * l n + P (l n) := rfl
  have key : (n : ℝ) * (l n + S) = -δ + (P u - P (l n)) - (d : ℝ) ^ 2 / (6 * n ^ 2) + n * e :=
    key_alg n (l n) S ((d : ℝ) ^ 2) hnp
  have hul : u - l n = (P (l n) + δ) / n := ul_alg n (l n) ((d : ℝ) ^ 2) hnp
  have hPl : |P (l n)| ≤ Λ ^ 2 / 6 + Λ / 2 := by
    unfold P; rw [abs_le]; constructor <;> nlinarith
  have hu0 : 0 ≤ u := by positivity
  have huΛ : u ≤ Λ + 1 := by rw [hudef, div_le_iff₀ hnp]; linarith
  have hPdiff : |P u - P (l n)| ≤ (Λ + 1) ^ 3 / n := by
    have e1 : P u - P (l n) = (u - l n) * (1 / 2 - (u + l n) / 6) := by unfold P; ring
    rw [e1, abs_mul, hul, abs_div, abs_of_pos hnp]
    have h1 : |P (l n) + δ| ≤ (Λ + 1) ^ 2 := by
      calc |P (l n) + δ| ≤ |P (l n)| + |δ| := abs_add_le _ _
        _ ≤ (Λ ^ 2 / 6 + Λ / 2) + 1 / 6 := add_le_add hPl hδ
        _ ≤ (Λ + 1) ^ 2 := by nlinarith
    have h2 : |1 / 2 - (u + l n) / 6| ≤ Λ + 1 := by
      rw [abs_le]; constructor <;> nlinarith
    calc |P (l n) + δ| / n * |1 / 2 - (u + l n) / 6| ≤ (Λ + 1) ^ 2 / n * (Λ + 1) := by
          apply mul_le_mul (div_le_div_of_nonneg_right h1 hnp.le) h2 (abs_nonneg _) (by positivity)
      _ = (Λ + 1) ^ 3 / n := by ring
  have hne : |(n : ℝ) * e| ≤ 4 * (Λ + 1) ^ 2 * d / n := by
    rw [abs_mul, abs_of_pos hnp]
    calc (n : ℝ) * |e| ≤ n * (4 * (d : ℝ) ^ 5 / n ^ 4) := by gcongr
      _ = 4 * u ^ 2 * d / n := by rw [hudef]; field_simp
      _ ≤ 4 * (Λ + 1) ^ 2 * d / n := by gcongr
  have hdd : (d : ℝ) ^ 2 / (6 * n ^ 2) ≤ (Λ + 1) / (6 * n) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (d : ℝ) ^ 2 * (6 * n) ≤ n * (Λ + 1) * (6 * n) := by gcongr
    nlinarith
  have htot := final_bound n Λ d δ (P u - P (l n)) ((d : ℝ) ^ 2 / (6 * n ^ 2)) (n * e) hnp hΛ0 hd0
    hs1 hs2 hδ hPdiff hne hdd (by positivity)
  rw [← key, abs_mul, abs_of_pos hnp] at htot
  rw [le_div_iff₀ (by positivity)]
  linarith

end A229

namespace A229
open Real Finset

theorem log_lin (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) : |Real.log (1 + x) - x| ≤ x ^ 2 := by
  have h := log_taylor x (by rw [abs_of_nonneg hx0]; exact hx)
  have e : Real.log (1 + x) - x = (Real.log (1 + x) - (x - x ^ 2 / 2 + x ^ 3 / 3)) + (-(x ^ 2 / 2) + x ^ 3 / 3) := by
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have h3 : x ^ 3 ≤ x ^ 2 / 2 := by nlinarith
  have h4 : x ^ 4 ≤ x ^ 2 / 4 := by nlinarith
  have : |-(x ^ 2 / 2) + x ^ 3 / 3| ≤ x ^ 2 / 2 := by
    rw [abs_le]; constructor <;> nlinarith
  linarith

/-- One step of `l`. -/
theorem l_step (N i : ℕ) (hN : 1 ≤ N) :
    |Real.log (1 + xr (N + i)) - (1 / (2 * N) - i / (2 * N ^ 2))| ≤ 1 / N ^ 2 + (i : ℝ) ^ 2 / N ^ 3 := by
  have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set n : ℝ := ((N + i : ℕ) : ℝ) with hn
  have hnN : (N : ℝ) ≤ n := by rw [hn]; push_cast; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have hn0 : (0 : ℝ) < n := by linarith
  have hx0 := (xr_pos (N + i)).le
  have hx1 := xr_le (N + i) (by omega)
  rw [← hn] at hx1
  have hx12 : xr (N + i) ≤ 1 / 2 := hx1.trans (by rw [div_le_iff₀ (by positivity)]; linarith)
  have t1 := log_lin _ hx0 hx12
  -- |x - 1/(2n)| ≤ 1/(4n²)
  have t2 : |xr (N + i) - 1 / (2 * n)| ≤ 1 / (4 * n ^ 2) := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    unfold xr; rw [← hn]
    rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg n, pow_pos hn0 3]
  have t3 : |1 / (2 * n) - (1 / (2 * N) - i / (2 * N ^ 2))| ≤ (i : ℝ) ^ 2 / (2 * N ^ 3) := by
    have e : 1 / (2 * n) - (1 / (2 * N) - i / (2 * N ^ 2)) = (i : ℝ) ^ 2 / (2 * N ^ 2 * n) := by
      rw [hn]; push_cast; field_simp; ring
    rw [e, abs_of_nonneg (by positivity)]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have : (2 : ℝ) * N ^ 3 = 2 * N ^ 2 * N := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left hnN (by positivity)
  have t4 : xr (N + i) ^ 2 ≤ 1 / (4 * n ^ 2) := by
    calc xr (N + i) ^ 2 ≤ (1 / (2 * n)) ^ 2 := by gcongr
      _ = 1 / (4 * n ^ 2) := by ring
  have t5 : 1 / (4 * n ^ 2) ≤ 1 / (4 * (N : ℝ) ^ 2) := by gcongr
  have t6 : (i : ℝ) ^ 2 / (2 * N ^ 3) ≤ (i : ℝ) ^ 2 / N ^ 3 := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity); linarith [pow_pos (by linarith : (0:ℝ) < N) 3]
  have e : Real.log (1 + xr (N + i)) - (1 / (2 * N) - i / (2 * N ^ 2)) =
      (Real.log (1 + xr (N + i)) - xr (N + i)) + (xr (N + i) - 1 / (2 * n)) +
        (1 / (2 * n) - (1 / (2 * N) - i / (2 * N ^ 2))) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
  have : 1 / (4 * (N : ℝ) ^ 2) + 1 / (4 * (N : ℝ) ^ 2) ≤ 1 / N ^ 2 := by
    have hN2 : 0 < (N : ℝ) ^ 2 := by positivity
    rw [← add_div, div_le_div_iff₀ (by positivity) hN2]; nlinarith
  linarith

/-- `l(N+h) - l N` to second order. -/
theorem l_expand (N h : ℕ) (hN : 1 ≤ N) :
    |l (N + h) - l N - ((h : ℝ) / (2 * N) - (h : ℝ) * (h - 1) / (4 * N ^ 2))| ≤
      (h : ℝ) / N ^ 2 + (h : ℝ) ^ 3 / N ^ 3 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  induction h with
  | zero => simp
  | succ h ih =>
    rw [← add_assoc, l_succ]
    have st := l_step N h hN
    have e : l (N + h) + Real.log (1 + xr (N + h)) - l N -
        (((h + 1 : ℕ) : ℝ) / (2 * N) - ((h + 1 : ℕ) : ℝ) * (((h + 1 : ℕ) : ℝ) - 1) / (4 * N ^ 2)) =
        (l (N + h) - l N - ((h : ℝ) / (2 * N) - (h : ℝ) * (h - 1) / (4 * N ^ 2))) +
        (Real.log (1 + xr (N + h)) - (1 / (2 * N) - h / (2 * N ^ 2))) := by
      push_cast; field_simp; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have hh : (0 : ℝ) ≤ h := by positivity
    have : (h : ℝ) / N ^ 2 + (h : ℝ) ^ 3 / N ^ 3 + (1 / N ^ 2 + (h : ℝ) ^ 2 / N ^ 3) ≤
        ((h + 1 : ℕ) : ℝ) / N ^ 2 + ((h + 1 : ℕ) : ℝ) ^ 3 / N ^ 3 := by
      push_cast
      have : (h : ℝ) ^ 3 + (h : ℝ) ^ 2 ≤ ((h : ℝ) + 1) ^ 3 := by nlinarith
      have e2 : (h : ℝ) / N ^ 2 + (h : ℝ) ^ 3 / N ^ 3 + (1 / N ^ 2 + (h : ℝ) ^ 2 / N ^ 3) =
          ((h : ℝ) + 1) / N ^ 2 + ((h : ℝ) ^ 3 + (h : ℝ) ^ 2) / N ^ 3 := by ring
      rw [e2]; gcongr
    linarith

theorem l_incr_le (N h : ℕ) (hN : 1 ≤ N) : l (N + h) - l N ≤ (h : ℝ) / (2 * N) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  induction h with
  | zero => simp
  | succ h ih =>
    rw [← add_assoc]
    have := l_succ_le (N + h) (by omega)
    have h2 : 1 / (2 * ((N + h : ℕ) : ℝ)) ≤ 1 / (2 * N) := by
      gcongr; push_cast; linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
    push_cast at *
    have e : ((h : ℝ) + 1) / (2 * N) = h / (2 * N) + 1 / (2 * N) := by ring
    linarith

/-- Expansion of `W(N+h)`, `A = l N + 1/2`. -/
theorem W_expand (N h : ℕ) (Λ : ℝ) (hN : 1 ≤ N) (hhN : h ≤ N) (hΛ : l (N + h) ≤ Λ) :
    |W (N + h) - W N - (l N + 1 / 2) * h - (h : ℝ) ^ 2 / (4 * N)| ≤
      (3 + Λ) * h / N + 3 * (h : ℝ) ^ 3 / N ^ 2 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hh0 : (0 : ℝ) ≤ h := by positivity
  have hhN' : (h : ℝ) ≤ N := by exact_mod_cast hhN
  have hl0 : 0 ≤ l N := (l_pos N hN).le
  have hl1 : l N ≤ l (N + h) := l_monotone (by omega)
  have hlam := l_expand N h hN
  have hlam2 := l_incr_le N h hN
  set lam := l (N + h) - l N with hlamdef
  set e := lam - ((h : ℝ) / (2 * N) - (h : ℝ) * (h - 1) / (4 * N ^ 2)) with he
  have key : W (N + h) - W N - (l N + 1 / 2) * h - (h : ℝ) ^ 2 / (4 * N) =
      (h : ℝ) / (4 * N) - (h : ℝ) ^ 2 * (h - 1) / (4 * N ^ 2) + (N + h) * e +
        (P (l (N + h)) - P (l N)) := by
    simp only [he, hlamdef, W]; push_cast; field_simp; ring
  rw [key]
  have hP : |P (l (N + h)) - P (l N)| ≤ (h : ℝ) / N * (1 / 2 + Λ / 3) := by
    have e1 : P (l (N + h)) - P (l N) = lam * (1 / 2 - (l (N + h) + l N) / 6) := by
      unfold P; rw [hlamdef]; ring
    rw [e1, abs_mul, abs_of_nonneg (by rw [hlamdef]; linarith)]
    apply mul_le_mul _ _ (abs_nonneg _) (by positivity)
    · calc lam ≤ (h : ℝ) / (2 * N) := hlam2
        _ ≤ h / N := by apply div_le_div_of_nonneg_left hh0 hN0; linarith
    · rw [abs_le]; constructor <;> linarith
  have hE : |((N : ℝ) + h) * e| ≤ 2 * N * ((h : ℝ) / N ^ 2 + (h : ℝ) ^ 3 / N ^ 3) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    apply mul_le_mul (by linarith) hlam (abs_nonneg _) (by positivity)
  have e2 : 2 * N * ((h : ℝ) / N ^ 2 + (h : ℝ) ^ 3 / N ^ 3) = 2 * h / N + 2 * (h : ℝ) ^ 3 / N ^ 2 := by
    field_simp
  have h3 : |(h : ℝ) / (4 * N) - (h : ℝ) ^ 2 * (h - 1) / (4 * N ^ 2)| ≤
      (h : ℝ) / (4 * N) + (h : ℝ) ^ 3 / (4 * N ^ 2) := by
    refine (abs_sub _ _).trans (add_le_add (le_of_eq (abs_of_nonneg (by positivity))) ?_)
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * N ^ 2)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have : |(h : ℝ) - 1| ≤ h + 1 := by rw [abs_le]; constructor <;> linarith
    rcases Nat.eq_zero_or_pos h with h0 | hpos
    · subst h0; simp
    · have : (1 : ℝ) ≤ h := by exact_mod_cast hpos
      have : |(h : ℝ) - 1| ≤ h := by rw [abs_of_nonneg (by linarith)]; linarith
      calc (h : ℝ) ^ 2 * |(h : ℝ) - 1| ≤ (h : ℝ) ^ 2 * h := by gcongr
        _ = (h : ℝ) ^ 3 := by ring
  have fin : (h : ℝ) / (4 * N) + (h : ℝ) ^ 3 / (4 * N ^ 2) + (2 * h / N + 2 * (h : ℝ) ^ 3 / N ^ 2) +
      (h : ℝ) / N * (1 / 2 + Λ / 3) ≤ (3 + Λ) * h / N + 3 * (h : ℝ) ^ 3 / N ^ 2 := by
    have hΛ0 : 0 ≤ Λ := hl0.trans (hl1.trans hΛ)
    have e3 : (h : ℝ) / (4 * N) + (h : ℝ) ^ 3 / (4 * N ^ 2) + (2 * h / N + 2 * (h : ℝ) ^ 3 / N ^ 2) +
      (h : ℝ) / N * (1 / 2 + Λ / 3) = (11 / 4 + Λ / 3) * h / N + (9 / 4) * (h : ℝ) ^ 3 / N ^ 2 := by
      field_simp; ring
    rw [e3]
    gcongr <;> linarith
  calc _ ≤ |(h : ℝ) / (4 * N) - (h : ℝ) ^ 2 * (h - 1) / (4 * N ^ 2) + (N + h) * e| +
        |P (l (N + h)) - P (l N)| := abs_add_le _ _
    _ ≤ (|(h : ℝ) / (4 * N) - (h : ℝ) ^ 2 * (h - 1) / (4 * N ^ 2)| + |((N : ℝ) + h) * e|) +
        |P (l (N + h)) - P (l N)| := by gcongr; exact abs_add_le _ _
    _ ≤ _ := by rw [e2] at hE; linarith

end A229

namespace A229
open Real Finset

/-- `v ↦ b v + 2 p v²` is a bijection modulo `2^r` when `b` is odd. -/
theorem perm_dyadic (r : ℕ) (b p : ℤ) (hb : Odd b) (h : ℤ) :
    ∃ v : ℕ, v < 2 ^ r ∧ ((2 : ℤ) ^ r ∣ b * v + 2 * p * (v : ℤ) ^ 2 - h) := by
  have : NeZero (2 ^ r) := ⟨by positivity⟩
  let f : Fin (2 ^ r) → ZMod (2 ^ r) := fun v => ((b * (v : ℕ) + 2 * p * ((v : ℕ) : ℤ) ^ 2 : ℤ) : ZMod (2 ^ r))
  have hinj : Function.Injective f := by
    intro v w hvw
    simp only [f] at hvw
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd] at hvw
    have e : b * ((v : ℕ) : ℤ) + 2 * p * ((v : ℕ) : ℤ) ^ 2 - (b * ((w : ℕ) : ℤ) + 2 * p * ((w : ℕ) : ℤ) ^ 2) =
        (((v : ℕ) : ℤ) - (w : ℕ)) * (b + 2 * p * (((v : ℕ) : ℤ) + (w : ℕ))) := by ring
    push_cast at hvw
    rw [e] at hvw
    have hodd : Odd (b + 2 * p * (((v : ℕ) : ℤ) + (w : ℕ))) := by
      rw [show b + 2 * p * (((v : ℕ) : ℤ) + (w : ℕ)) = b + 2 * (p * (((v : ℕ) : ℤ) + (w : ℕ))) by ring]
      exact hb.add_even (even_two_mul _)
    have hcop : IsCoprime ((2 : ℤ) ^ r) (b + 2 * p * (((v : ℕ) : ℤ) + (w : ℕ))) := by
      apply IsCoprime.pow_left
      obtain ⟨k, hk⟩ := hodd
      exact ⟨-k, 1, by rw [hk]; ring⟩
    have hd := hcop.dvd_of_dvd_mul_right hvw
    have hlt : |((v : ℕ) : ℤ) - (w : ℕ)| < (2 : ℤ) ^ r := by
      have hv : ((v : ℕ) : ℤ) < (2 : ℤ) ^ r := by exact_mod_cast v.isLt
      have hw : ((w : ℕ) : ℤ) < (2 : ℤ) ^ r := by exact_mod_cast w.isLt
      have hv0 : (0 : ℤ) ≤ ((v : ℕ) : ℤ) := by positivity
      have hw0 : (0 : ℤ) ≤ ((w : ℕ) : ℤ) := by positivity
      rw [abs_lt]; constructor <;> linarith
    have := Int.eq_zero_of_abs_lt_dvd hd hlt
    exact Fin.ext (by omega)
  have hsurj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp⟩).2
  obtain ⟨v, hv⟩ := hsurj (h : ZMod (2 ^ r))
  refine ⟨v, v.isLt, ?_⟩
  simp only [f] at hv
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd] at hv
  exact_mod_cast hv

/-- Drift: an arithmetic progression with step `2p+ε` comes within `ε` above an odd integer. -/
theorem drift (lam0 ε : ℝ) (p : ℤ) (hε : 0 < ε) :
    ∃ j : ℕ, (j : ℝ) ≤ 2 / ε + 1 ∧ ∃ b : ℤ, Odd b ∧ (b : ℝ) ≤ lam0 + j * (2 * p + ε) ∧
      lam0 + j * (2 * p + ε) ≤ b + ε := by
  set c : ℤ := 2 * ⌈(lam0 - 1) / 2⌉ + 1 with hc
  have hc1 : lam0 ≤ c := by
    have := Int.le_ceil ((lam0 - 1) / 2); rw [hc]; push_cast; linarith
  have hc2 : (c : ℝ) < lam0 + 2 := by
    have := Int.ceil_lt_add_one ((lam0 - 1) / 2); rw [hc]; push_cast; linarith
  set j : ℕ := ⌈((c : ℝ) - lam0) / ε⌉₊ with hj
  have hj1 : ((c : ℝ) - lam0) / ε ≤ j := Nat.le_ceil _
  have hj2 : (j : ℝ) < ((c : ℝ) - lam0) / ε + 1 := Nat.ceil_lt_add_one (by
    apply div_nonneg (by linarith) hε.le)
  refine ⟨j, ?_, c + 2 * p * j, ?_, ?_, ?_⟩
  · have : ((c : ℝ) - lam0) / ε ≤ 2 / ε := by gcongr; linarith
    linarith
  · rw [hc]
    exact (odd_two_mul_add_one _).add_even (by rw [mul_assoc]; exact even_two_mul _)
  · push_cast
    have : (c : ℝ) - lam0 ≤ j * ε := by rwa [div_le_iff₀ hε] at hj1
    nlinarith
  · push_cast
    have : (j : ℝ) * ε < (c : ℝ) - lam0 + ε := by
      have := (lt_div_iff₀ hε).mp (by linarith : (j : ℝ) - 1 < ((c : ℝ) - lam0) / ε)
      linarith
    nlinarith

/-- The dyadic rounding lemma for a quadratic with tuned curvature. -/
theorem dyadic (r : ℕ) (p : ℤ) (c0 c1 κ ε : ℝ) (hε : 0 < ε)
    (hκ : 4 * (2 : ℝ) ^ r * κ = 2 * p + ε) :
    ∃ j : ℕ, (j : ℝ) ≤ 2 / ε + 1 + 2 * 2 ^ r ∧ ∃ z : ℤ,
      |c0 + c1 * j + κ * (j : ℝ) ^ 2 - z| ≤ (1 / 2 + ε * (2 ^ r + 4 ^ r)) / 2 ^ r := by
  set q : ℝ := (2 : ℝ) ^ r with hq
  have hq0 : 0 < q := by positivity
  obtain ⟨j0, hj0, b, hb, hb1, hb2⟩ := drift (2 * q * (c1 + 2 * κ * 0) ) ε p hε
  -- recentre: λ(j0) = 2q(c1 + 2κ j0) = 2q c1 + j0 (2p+ε)
  have hlam : 2 * q * (c1 + 2 * κ * 0) + j0 * (2 * p + ε) = 2 * q * (c1 + 2 * κ * j0) := by
    rw [← hκ]; ring
  rw [hlam] at hb1 hb2
  set H : ℤ := round (q * (c0 + c1 * j0 + κ * (j0 : ℝ) ^ 2)) with hH
  obtain ⟨v, hv, hd⟩ := perm_dyadic r b p hb (-H)
  obtain ⟨z, hz⟩ := hd
  refine ⟨j0 + 2 * v, ?_, z, ?_⟩
  · have : (v : ℝ) < q := by rw [hq]; exact_mod_cast hv
    push_cast; linarith
  · have hvq : (v : ℝ) ≤ q := by rw [hq]; exact_mod_cast hv.le
    have hzR : (q * z : ℝ) = b * v + 2 * p * (v : ℝ) ^ 2 + H := by
      have : ((2 : ℤ) ^ r * z : ℤ) = b * v + 2 * p * (v : ℤ) ^ 2 - -H := hz.symm
      have : ((2 : ℝ) ^ r * z : ℝ) = b * v + 2 * p * (v : ℝ) ^ 2 - -H := by exact_mod_cast this
      rw [hq]; linarith
    have hround : |q * (c0 + c1 * j0 + κ * (j0 : ℝ) ^ 2) - H| ≤ 1 / 2 := abs_sub_round _
    -- q β(j0+2v) - q z = (qβ(j0) - H) + (λ - b) v + ε v²
    have key : q * (c0 + c1 * ((j0 + 2 * v : ℕ) : ℝ) + κ * ((j0 + 2 * v : ℕ) : ℝ) ^ 2 - z) =
        (q * (c0 + c1 * j0 + κ * (j0 : ℝ) ^ 2) - H) + (2 * q * (c1 + 2 * κ * j0) - b) * v +
          ε * (v : ℝ) ^ 2 := by
      have : q * z = b * v + 2 * p * (v : ℝ) ^ 2 + H := hzR
      have h4 : 4 * q * κ = 2 * p + ε := hκ
      push_cast
      linear_combination (-1 : ℝ) * this + (v : ℝ) ^ 2 * h4
    have hv0 : (0 : ℝ) ≤ v := by positivity
    have hA : |(2 * q * (c1 + 2 * κ * j0) - b) * v| ≤ ε * q := by
      rw [abs_mul, abs_of_nonneg hv0, abs_of_nonneg (by linarith)]
      apply mul_le_mul (by linarith) hvq hv0 hε.le
    have hB : |ε * (v : ℝ) ^ 2| ≤ ε * q ^ 2 := by
      rw [abs_of_nonneg (by positivity)]; gcongr
    have h4r : (4 : ℝ) ^ r = q ^ 2 := by rw [hq, ← pow_mul, mul_comm, pow_mul]; norm_num
    rw [le_div_iff₀ hq0, h4r]
    have : |c0 + c1 * ((j0 + 2 * v : ℕ) : ℝ) + κ * ((j0 + 2 * v : ℕ) : ℝ) ^ 2 - z| * q =
        |q * (c0 + c1 * ((j0 + 2 * v : ℕ) : ℝ) + κ * ((j0 + 2 * v : ℕ) : ℝ) ^ 2 - z)| := by
      rw [abs_mul, abs_of_pos hq0, mul_comm]
    rw [this, key]
    have := abs_add_le ((q * (c0 + c1 * j0 + κ * (j0 : ℝ) ^ 2) - H) + (2 * q * (c1 + 2 * κ * j0) - b) * v)
      (ε * (v : ℝ) ^ 2)
    have := abs_add_le (q * (c0 + c1 * j0 + κ * (j0 : ℝ) ^ 2) - H) ((2 * q * (c1 + 2 * κ * j0) - b) * v)
    nlinarith

end A229

namespace A229
open Real Finset

noncomputable def A (N : ℕ) : ℝ := l N + 1 / 2
noncomputable def K (N : ℕ) : ℝ := (2 - 2 * W N / (N * A N ^ 2)) / A N

theorem l_le_N (N : ℕ) (hN : 1 ≤ N) : l N ≤ 2 * N := by
  have h := two_l_le N hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 25 / 16 * (2 * N - 1) by nlinarith)
  linarith

theorem N_ge_of_l (N : ℕ) (hN : 1 ≤ N) (M : ℝ) (hM : M ≤ l N) : Real.exp (2 * M) ≤ 4 * N := by
  have h := two_l_le N hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0 : ℝ) < 25 / 16 * (2 * N - 1) := by nlinarith
  have : Real.exp (2 * M) ≤ 25 / 16 * (2 * N - 1) := by
    rw [← Real.exp_log hp]; exact Real.exp_le_exp.mpr (by linarith)
  linarith

theorem l_unbounded (M : ℝ) : ∃ N, 1 ≤ N ∧ M ≤ l N := by
  refine ⟨⌈2 * Real.exp (2 * M)⌉₊ + 1, by omega, ?_⟩
  have h := two_l_ge (⌈2 * Real.exp (2 * M)⌉₊ + 1) (by omega)
  have hc := Nat.le_ceil (2 * Real.exp (2 * M))
  have hE := Real.exp_pos (2 * M)
  have : Real.exp (2 * M) ≤ 25 / 32 * (((⌈2 * Real.exp (2 * M)⌉₊ + 1 : ℕ) : ℝ) + 1) := by
    push_cast; nlinarith
  have := Real.log_le_log hE this
  rw [Real.log_exp] at this
  linarith

theorem W_nonneg (N : ℕ) (hN : 1 ≤ N) : 0 ≤ W N := by
  have h1 := l_le_N N hN
  have h0 := (l_pos N hN).le
  unfold W P
  nlinarith

theorem W_le (N : ℕ) (hN : 1 ≤ N) : W N ≤ N * A N := by
  have h0 := (l_pos N hN).le
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  unfold W P A
  nlinarith [sq_nonneg (l N - 3 / 2)]

theorem A_pos (N : ℕ) (hN : 1 ≤ N) : 0 < A N := by have := l_pos N hN; unfold A; linarith

theorem K_le (N : ℕ) (hN : 1 ≤ N) : K N ≤ 2 / A N := by
  have hA := A_pos N hN
  have hW := W_nonneg N hN
  have hN1 : (0 : ℝ) < N := by exact_mod_cast hN
  unfold K
  apply div_le_div_of_nonneg_right _ hA.le
  have : 0 ≤ 2 * W N / (N * A N ^ 2) := by positivity
  linarith

theorem K_ge (N : ℕ) (hN : 1 ≤ N) (hA2 : 2 ≤ A N) : 1 / A N ≤ K N := by
  have hA := A_pos N hN
  have hW := W_le N hN
  have hN1 : (0 : ℝ) < N := by exact_mod_cast hN
  unfold K
  apply div_le_div_of_nonneg_right _ hA.le
  have : 2 * W N / (N * A N ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hA2 (by positivity : (0 : ℝ) ≤ N * A N)]
  linarith

theorem K_eq (N : ℕ) (hN : 1 ≤ N) :
    K N = (2 / A N - 2 / A N ^ 2 + 1 / A N ^ 3) - 2 * P (l N) / (N * A N ^ 3) := by
  have hA := A_pos N hN
  have hN1 : (0 : ℝ) < N := by exact_mod_cast hN
  have hl : l N = A N - 1 / 2 := by unfold A; ring
  unfold K W
  rw [hl]
  field_simp
  ring

theorem g_lip (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) :
    |(2 / b - 2 / b ^ 2 + 1 / b ^ 3) - (2 / a - 2 / a ^ 2 + 1 / a ^ 3)| ≤ 2 * (b - a) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have e : (2 / b - 2 / b ^ 2 + 1 / b ^ 3) - (2 / a - 2 / a ^ 2 + 1 / a ^ 3) =
      (b - a) * (-(2 / (a * b)) + 2 * (a + b) / (a ^ 2 * b ^ 2) - (a ^ 2 + a * b + b ^ 2) / (a ^ 3 * b ^ 3)) := by
    field_simp; ring
  rw [e, abs_mul, abs_of_nonneg (by linarith), mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by linarith)
  have t1 : 2 / (a * b) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have t2 : 2 * (a + b) / (a ^ 2 * b ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [mul_le_mul ha hab (by linarith) (by linarith)]
  have t3 : (a ^ 2 + a * b + b ^ 2) / (a ^ 3 * b ^ 3) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hab2 : 4 ≤ a * b := by nlinarith
    have : a ^ 2 + a * b + b ^ 2 ≤ 3 * b ^ 2 := by nlinarith
    have : 3 * b ^ 2 ≤ a ^ 3 * b ^ 3 := by
      have : 8 ≤ a ^ 3 := by nlinarith
      have : 2 ≤ b := by linarith
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ b ^ 2)]
    linarith
  have p1 : 0 ≤ 2 / (a * b) := by positivity
  have p2 : 0 ≤ 2 * (a + b) / (a ^ 2 * b ^ 2) := by positivity
  have p3 : 0 ≤ (a ^ 2 + a * b + b ^ 2) / (a ^ 3 * b ^ 3) := by positivity
  rw [abs_le]; constructor <;> linarith

theorem Pterm_le (N : ℕ) (hN : 1 ≤ N) (hA2 : 2 ≤ A N) :
    |2 * P (l N) / ((N : ℝ) * A N ^ 3)| ≤ (1 : ℝ) / (2 * (N : ℝ)) := by
  have hA := A_pos N hN
  have hN1 : (0 : ℝ) < N := by exact_mod_cast hN
  have h0 := (l_pos N hN).le
  have hl : l N = A N - 1 / 2 := by unfold A; ring
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < N * A N ^ 3), div_le_div_iff₀ (by positivity) (by positivity)]
  have hP : |2 * P (l N)| ≤ A N ^ 2 := by
    unfold P; rw [hl, abs_le]; constructor <;> nlinarith
  have : A N ^ 2 * (2 * N) ≤ 1 * (N * A N ^ 3) := by
    have : A N ^ 2 * (2 * N) = (N * A N ^ 2) * 2 := by ring
    rw [this]
    have : 1 * (N * A N ^ 3) = (N * A N ^ 2) * A N := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hA2 (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hP (by positivity : (0 : ℝ) ≤ 2 * N)]

theorem K_step (N : ℕ) (hN : 1 ≤ N) (hA2 : 2 ≤ A N) : |K (N + 1) - K N| ≤ 2 / N := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hA' : A N ≤ A (N + 1) := by unfold A; linarith [l_mono N]
  have hA'' : A (N + 1) - A N ≤ 1 / (2 * N) := by unfold A; linarith [l_succ_le N hN]
  rw [K_eq N hN, K_eq (N + 1) (by omega)]
  have g := g_lip (A N) (A (N + 1)) hA2 hA'
  have p1 := Pterm_le N hN hA2
  have p2 := Pterm_le (N + 1) (by omega) (hA2.trans hA')
  have : 1 / (2 * ((N + 1 : ℕ) : ℝ)) ≤ 1 / (2 * N) := by
    gcongr; push_cast; linarith
  have e : (2 / A (N + 1) - 2 / A (N + 1) ^ 2 + 1 / A (N + 1) ^ 3) -
      2 * P (l (N + 1)) / (((N + 1 : ℕ) : ℝ) * A (N + 1) ^ 3) -
      ((2 / A N - 2 / A N ^ 2 + 1 / A N ^ 3) - 2 * P (l N) / (N * A N ^ 3)) =
      ((2 / A (N + 1) - 2 / A (N + 1) ^ 2 + 1 / A (N + 1) ^ 3) - (2 / A N - 2 / A N ^ 2 + 1 / A N ^ 3))
        - 2 * P (l (N + 1)) / (((N + 1 : ℕ) : ℝ) * A (N + 1) ^ 3) + 2 * P (l N) / (N * A N ^ 3) := by ring
  rw [e]
  have := abs_add_le (((2 / A (N + 1) - 2 / A (N + 1) ^ 2 + 1 / A (N + 1) ^ 3) - (2 / A N - 2 / A N ^ 2 + 1 / A N ^ 3))
        - 2 * P (l (N + 1)) / (((N + 1 : ℕ) : ℝ) * A (N + 1) ^ 3)) (2 * P (l N) / (N * A N ^ 3))
  have := abs_sub ((2 / A (N + 1) - 2 / A (N + 1) ^ 2 + 1 / A (N + 1) ^ 3) - (2 / A N - 2 / A N ^ 2 + 1 / A N ^ 3))
        (2 * P (l (N + 1)) / (((N + 1 : ℕ) : ℝ) * A (N + 1) ^ 3))
  have e2 : 2 / (N : ℝ) = 2 * (1 / (2 * N)) + 1 / (2 * N) + 1 / (2 * N) := by field_simp; ring
  rw [e2]
  linarith

/-- Discrete IVT: some `N` with `A N ≥ 2` and `K N ∈ [hi - 2/(N-1), hi]`, provided `hi < 2/5`. -/
theorem exists_N (hi : ℝ) (hhi : 0 < hi) (hhi2 : hi < 2 / 5) :
    ∃ N, 2 ≤ N ∧ 2 ≤ A N ∧ K N ≤ hi ∧ hi - 2 / ((N : ℝ) - 1) < K N := by
  classical
  have hex : ∃ N, 1 ≤ N ∧ 2 ≤ A N ∧ K N ≤ hi := by
    obtain ⟨N, hN, hl⟩ := l_unbounded (2 / hi + 2)
    have hA : 2 / hi + 2 ≤ A N := by unfold A; linarith
    have h0 : 0 < 2 / hi := by positivity
    have hA2 : 2 ≤ A N := by linarith
    refine ⟨N, hN, hA2, (K_le N hN).trans ?_⟩
    rw [div_le_iff₀ (A_pos N hN)]
    have := (div_le_iff₀ hhi).mp (show 2 / hi ≤ A N - 2 by linarith)
    nlinarith
  let Ns := Nat.find hex
  have hs : 1 ≤ Ns ∧ 2 ≤ A Ns ∧ K Ns ≤ hi := Nat.find_spec hex
  have hmin : ∀ m < Ns, ¬ (1 ≤ m ∧ 2 ≤ A m ∧ K m ≤ hi) := fun m hm => Nat.find_min hex hm
  have hA1 : A 1 < 2 := by
    unfold A; rw [l_one]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 / 4 by norm_num)
    linarith
  have hNs2 : 2 ≤ Ns := by
    by_contra h
    have : Ns = 1 := by omega
    rw [this] at hs; linarith [hs.2.1]
  obtain ⟨M, hM⟩ : ∃ M, Ns = M + 1 := ⟨Ns - 1, by omega⟩
  have hM1 : 1 ≤ M := by omega
  have hprev := hmin M (by omega)
  -- A M ≥ 2: otherwise A Ns ≤ 5/2 and K Ns ≥ 2/5 > hi
  have hAM : 2 ≤ A M := by
    by_contra hlt
    push Not at hlt
    have hstep : A (M + 1) ≤ A M + 1 / (2 * M) := by unfold A; linarith [l_succ_le M hM1]
    have hM1' : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    have : 1 / (2 * (M : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hAle : A Ns ≤ 5 / 2 := by rw [hM]; linarith
    have hK := K_ge Ns hs.1 hs.2.1
    have : 2 / 5 ≤ 1 / A Ns := by
      rw [div_le_div_iff₀ (by norm_num) (A_pos Ns hs.1)]; linarith
    linarith [hs.2.2]
  have hKM : hi < K M := by
    by_contra h; push Not at h; exact hprev ⟨hM1, hAM, h⟩
  have hstep := K_step M hM1 hAM
  refine ⟨Ns, hNs2, hs.2.1, hs.2.2, ?_⟩
  rw [hM]
  push_cast
  have e : ((M : ℝ) + 1 - 1) = M := by ring
  rw [e]
  rw [abs_le] at hstep
  linarith [hstep.1]

end A229

namespace A229
open Real Finset

theorem le_of_sq' {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]

/-- `C s ≤ t N` from `s² ≤ N q` and `C² q ≤ N t²`. -/
theorem sq_trick {s N q C t : ℝ} (hsN : s ^ 2 ≤ N * q) (hN : 0 < N)
    (ht : 0 < t) (h : C ^ 2 * q ≤ N * t ^ 2) : C * s ≤ t * N := by
  apply le_of_sq' (by positivity)
  have : (C * s) ^ 2 = C ^ 2 * s ^ 2 := by ring
  rw [this]
  calc C ^ 2 * s ^ 2 ≤ C ^ 2 * (N * q) := by gcongr
    _ = N * (C ^ 2 * q) := by ring
    _ ≤ N * (N * t ^ 2) := by gcongr
    _ = (t * N) ^ 2 := by ring

theorem q_pow_big {q : ℝ} (hq : 10 ^ 12 ≤ q) (k : ℕ) (hk : 2 ≤ k) : (10 : ℝ) ^ 24 ≤ q ^ k := by
  have h2 : (10 : ℝ) ^ 24 ≤ q ^ 2 := by nlinarith
  have : q ^ k = q ^ 2 * q ^ (k - 2) := by rw [← pow_add]; congr 1; omega
  rw [this]
  have : 1 ≤ q ^ (k - 2) := one_le_pow₀ (by linarith)
  nlinarith

/-- `c q^a ≤ q^b` for `b ≥ a+2`, `c ≤ 10^24`. -/
theorem q_mono {q : ℝ} (hq : 10 ^ 12 ≤ q) (a b : ℕ) (hab : a + 2 ≤ b) (c : ℝ) (hc : c ≤ 10 ^ 24) :
    c * q ^ a ≤ q ^ b := by
  have := q_pow_big hq (b - a) (by omega)
  have e : q ^ b = q ^ a * q ^ (b - a) := by rw [← pow_add]; congr 1; omega
  rw [e]
  have hq0 : 0 < q := by linarith
  have : 0 < q ^ a := by positivity
  nlinarith

theorem q_mono3 {q : ℝ} (hq : 10 ^ 12 ≤ q) (a b : ℕ) (hab : a + 3 ≤ b) (c : ℝ) (hc : c ≤ 10 ^ 36) :
    c * q ^ a ≤ q ^ b := by
  have hq0 : 0 < q := by linarith
  have h3 : (10 : ℝ) ^ 36 ≤ q ^ 3 := by
    have : ((10 : ℝ) ^ 12) ^ 3 ≤ q ^ 3 := pow_le_pow_left₀ (by norm_num) hq 3
    linarith [show ((10 : ℝ) ^ 12) ^ 3 = 10 ^ 36 by norm_num]
  have e : q ^ b = q ^ a * q ^ 3 * q ^ (b - a - 3) := by rw [← pow_add, ← pow_add]; congr 1; omega
  rw [e]
  have hone : 1 ≤ q ^ (b - a - 3) := one_le_pow₀ (by linarith)
  have : 0 < q ^ a := by positivity
  have h1 : c * q ^ a ≤ q ^ a * q ^ 3 := by nlinarith
  have h2 : q ^ a * q ^ 3 ≤ q ^ a * q ^ 3 * q ^ (b - a - 3) := le_mul_of_one_le_right (by positivity) hone
  linarith

theorem model_id (A N s y : ℝ) (hA : A ≠ 0) (hN : N ≠ 0) :
    A * ((2 * s / A) * y + ((2 - 2 * s ^ 2 / (N * A ^ 2)) / A) * y ^ 2 / 2) +
      ((2 * s / A) * y + ((2 - 2 * s ^ 2 / (N * A ^ 2)) / A) * y ^ 2 / 2) ^ 2 / (4 * N) - 2 * s * y - y ^ 2 =
      (2 * s / A) * ((2 - 2 * s ^ 2 / (N * A ^ 2)) / A) * y ^ 3 / (4 * N) +
        ((2 - 2 * s ^ 2 / (N * A ^ 2)) / A) ^ 2 * y ^ 4 / (16 * N) := by
  field_simp
  ring

theorem EW_small (q N A s h : ℝ) (hq : 10 ^ 12 ≤ q) (hN : q ^ 14 ≤ N) (hA2 : A ≤ q / 64)
    (hA0 : 0 ≤ A) (hs0 : 0 ≤ s) (hsN : s ^ 2 ≤ N * q) (hh0 : 0 ≤ h) (hh : h ≤ 1400 * s * q) :
    (3 + A) * h / N + 3 * h ^ 3 / N ^ 2 ≤ 2 / 1000 := by
  have hq0 : 0 < q := by linarith
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hEW1 : (3 + A) * h / N ≤ 1 / 1000 := by
    have h1 : (3 + A) * h ≤ (1400 * q ^ 2) * s := by
      calc (3 + A) * h ≤ q * (1400 * s * q) := by
            apply mul_le_mul (by linarith) hh hh0 hq0.le
        _ = (1400 * q ^ 2) * s := by ring
    have h2 : (1400 * q ^ 2) * s ≤ (1 / 1000) * N := by
      apply sq_trick hsN hN0 (by norm_num)
      have : (1400 * q ^ 2) ^ 2 * q = 1960000 * q ^ 5 := by ring
      rw [this]
      have := q_mono hq 5 14 (by norm_num) (1960000 * 1000000) (by norm_num)
      nlinarith
    rw [div_le_iff₀ hN0]; linarith
  have hEW2 : 3 * h ^ 3 / N ^ 2 ≤ 1 / 1000 := by
    have h1 : h ^ 3 ≤ (1400 * s * q) ^ 3 := by gcongr
    have h2 : (1400 * s * q) ^ 3 = 1400 ^ 3 * q ^ 3 * s * s ^ 2 := by ring
    have h3 : 1400 ^ 3 * q ^ 3 * s * s ^ 2 ≤ 1400 ^ 3 * q ^ 3 * s * (N * q) := by gcongr
    have h4 : (3 * 1400 ^ 3 * q ^ 4) * s ≤ (1 / 1000) * N := by
      apply sq_trick hsN hN0 (by norm_num)
      have : (3 * 1400 ^ 3 * q ^ 4) ^ 2 * q = 9 * 1400 ^ 6 * q ^ 9 := by ring
      rw [this]
      have := q_mono3 hq 9 14 (by norm_num) (9 * 1400 ^ 6 * 1000000) (by norm_num)
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    have e : 3 * (1400 ^ 3 * q ^ 3 * s * (N * q)) = (3 * 1400 ^ 3 * q ^ 4) * s * N := by ring
    have : 3 * h ^ 3 ≤ (3 * 1400 ^ 3 * q ^ 4) * s * N := by
      rw [← e]; linarith
    have : (3 * 1400 ^ 3 * q ^ 4) * s * N ≤ (1 / 1000) * N * N := mul_le_mul_of_nonneg_right h4 hN0.le
    nlinarith
  linarith

theorem R_small (q N A K s y : ℝ) (hq : 10 ^ 12 ≤ q) (hN : q ^ 14 ≤ N) (hA1 : q / 129 ≤ A)
    (hK0 : 0 ≤ K) (hK1 : K ≤ 1) (hs0 : 0 ≤ s) (hsN : s ^ 2 ≤ N * q) (hy0 : 0 ≤ y)
    (hy : y ≤ 5 * q ^ 2) :
    (2 * s / A) * K * y ^ 3 / (4 * N) + K ^ 2 * y ^ 4 / (16 * N) ≤ 2 / 1000 := by
  have hq0 : 0 < q := by linarith
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA1
  have hV : 2 * s / A ≤ 258 * s / q := by
    rw [div_le_div_iff₀ hA0 hq0]; nlinarith
  have hR1 : (2 * s / A) * K * y ^ 3 / (4 * N) ≤ 1 / 1000 := by
    have hy3 : y ^ 3 ≤ (5 * q ^ 2) ^ 3 := by gcongr
    have h1 : (2 * s / A) * K * y ^ 3 ≤ (258 * s / q) * 1 * (5 * q ^ 2) ^ 3 := by
      apply mul_le_mul (mul_le_mul hV hK1 hK0 (by positivity)) hy3 (by positivity) (by positivity)
    have h2 : (258 * s / q) * 1 * (5 * q ^ 2) ^ 3 = (32250 * q ^ 5) * s := by field_simp; ring
    have h3 : (32250 * q ^ 5) * s ≤ (4 / 1000) * N := by
      apply sq_trick hsN hN0 (by norm_num)
      have : (32250 * q ^ 5) ^ 2 * q = 32250 ^ 2 * q ^ 11 := by ring
      rw [this]
      have := q_mono hq 11 14 (by norm_num) (32250 ^ 2 * 62500) (by norm_num)
      nlinarith
    rw [div_le_iff₀ (by positivity)]; linarith
  have hR2 : K ^ 2 * y ^ 4 / (16 * N) ≤ 1 / 1000 := by
    have hy4 : y ^ 4 ≤ (5 * q ^ 2) ^ 4 := by gcongr
    have hK2 : K ^ 2 ≤ 1 := by nlinarith
    have h1 : K ^ 2 * y ^ 4 ≤ 1 * (5 * q ^ 2) ^ 4 := mul_le_mul hK2 hy4 (by positivity) (by norm_num)
    rw [div_le_iff₀ (by positivity)]
    have : (5 * q ^ 2) ^ 4 = 625 * q ^ 8 := by ring
    have := q_mono hq 8 14 (by norm_num) (625 * 1000 / 16) (by norm_num)
    nlinarith
  linarith

theorem eta_small (q N A s β η : ℝ) (hq : 10 ^ 12 ≤ q) (hN : q ^ 14 ≤ N) (hA1 : q / 129 ≤ A)
    (hA2 : A ≤ q / 64) (hs0 : 0 ≤ s) (hsN : s ^ 2 ≤ N * q)
    (hβ0 : 0 ≤ β) (hβ : β ≤ 1300 * s * q) (hη : |η| ≤ 2 / q) :
    |η * (A + (2 * β + η) / (4 * N))| ≤ 1 / 32 + 1 / 1000 := by
  have hq0 : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA1
  have hη2 : |η| ≤ 1 / 2 := by
    refine hη.trans ?_
    rw [div_le_div_iff₀ hq0 (by norm_num)]; linarith
  have hηl : -(1 / 2) ≤ η := (abs_le.mp hη2).1
  have hηu : η ≤ 1 / 2 := (abs_le.mp hη2).2
  rw [abs_mul]
  have hpos : 0 ≤ A + (2 * β + η) / (4 * N) := by
    have : 0 ≤ (2 * β + η) / (4 * N) + 1 / (8 * N) := by
      rw [div_add_div _ _ (by positivity) (by positivity)]
      apply div_nonneg _ (by positivity); nlinarith
    have : 1 / (8 * N) ≤ A := by
      rw [div_le_iff₀ (by positivity)]
      have : 1 ≤ q ^ 14 := one_le_pow₀ hq1
      have : 1 ≤ q / 129 := by rw [le_div_iff₀ (by norm_num)]; linarith
      nlinarith
    linarith
  rw [abs_of_nonneg hpos]
  have t1 : (2 * β + η) / (4 * N) ≤ (2800 * s * q + 1) / (4 * N) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have t2 : 2 / q * ((2800 * s * q + 1) / (4 * N)) ≤ 1 / 1000 := by
    have u1 : 2 / q * ((2800 * s * q + 1) / (4 * N)) = (5600 * s) / (4 * N) + 2 / (4 * N * q) := by
      field_simp; ring
    have u2 : (5600 : ℝ) * s ≤ (1 / 500) * N := by
      apply sq_trick hsN hN0 (by norm_num)
      have := q_mono hq 1 14 (by norm_num) (5600 ^ 2 * 250000) (by norm_num)
      nlinarith
    have u3 : 2 / (4 * N * q) ≤ 1 / 2000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : 1 ≤ q ^ 14 := one_le_pow₀ hq1
      nlinarith
    rw [u1]
    have : (5600 * s) / (4 * N) ≤ 1 / 2000 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  calc |η| * (A + (2 * β + η) / (4 * N)) ≤ 2 / q * (q / 64 + (2800 * s * q + 1) / (4 * N)) := by
        apply mul_le_mul hη _ hpos (by positivity); linarith
    _ = 2 / q * (q / 64) + 2 / q * ((2800 * s * q + 1) / (4 * N)) := by ring
    _ ≤ 1 / 32 + 1 / 1000 := by
        have : 2 / q * (q / 64) = 1 / 32 := by field_simp; norm_num
        linarith

/-- Abstract core estimate. -/
theorem delta_small (q N A K s y β h W0 Wn : ℝ) (hq : 10 ^ 12 ≤ q) (hN : q ^ 14 ≤ N)
    (hA1 : q / 129 ≤ A) (hA2 : A ≤ q / 64) (hK0 : 0 ≤ K) (hK1 : K ≤ 1) (hs0 : 0 ≤ s)
    (hsN : s ^ 2 ≤ N * q) (hy0 : 0 ≤ y) (hy : y ≤ 5 * q ^ 2)
    (hβ0 : 0 ≤ β) (hβ : β ≤ 1300 * s * q)
    (hη : |h - β| ≤ 2 / q) (hh0 : 0 ≤ h) (hh : h ≤ 1400 * s * q)
    (hEW : |Wn - W0 - A * h - h ^ 2 / (4 * N)| ≤ (3 + A) * h / N + 3 * h ^ 3 / N ^ 2)
    (hmodel : A * β + β ^ 2 / (4 * N) - 2 * s * y - y ^ 2 =
      (2 * s / A) * K * y ^ 3 / (4 * N) + K ^ 2 * y ^ 4 / (16 * N)) :
    |(W0 + 2 * s * y + y ^ 2) - Wn| ≤ 1 / 6 := by
  have hq0 : 0 < q := by linarith
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA1
  have e1 := EW_small q N A s h hq hN hA2 hA0.le hs0 hsN hh0 hh
  have e2 := R_small q N A K s y hq hN hA1 hK0 hK1 hs0 hsN hy0 hy
  have e3 := eta_small q N A s β (h - β) hq hN hA1 hA2 hs0 hsN hβ0 hβ hη
  have hR0 : 0 ≤ (2 * s / A) * K * y ^ 3 / (4 * N) + K ^ 2 * y ^ 4 / (16 * N) := by positivity
  have hexp : A * h + h ^ 2 / (4 * N) =
      A * β + β ^ 2 / (4 * N) + (h - β) * (A + (2 * β + (h - β)) / (4 * N)) := by
    field_simp; ring
  have hδ : (W0 + 2 * s * y + y ^ 2) - Wn =
      -(Wn - W0 - A * h - h ^ 2 / (4 * N)) -
        ((2 * s / A) * K * y ^ 3 / (4 * N) + K ^ 2 * y ^ 4 / (16 * N)) -
          (h - β) * (A + (2 * β + (h - β)) / (4 * N)) := by
    linear_combination (-1 : ℝ) * hexp + (-1 : ℝ) * hmodel
  rw [hδ]
  have a1 := abs_sub (-(Wn - W0 - A * h - h ^ 2 / (4 * N)) -
        ((2 * s / A) * K * y ^ 3 / (4 * N) + K ^ 2 * y ^ 4 / (16 * N)))
        ((h - β) * (A + (2 * β + (h - β)) / (4 * N)))
  have a2 := abs_sub (-(Wn - W0 - A * h - h ^ 2 / (4 * N)))
        ((2 * s / A) * K * y ^ 3 / (4 * N) + K ^ 2 * y ^ 4 / (16 * N))
  rw [abs_neg, abs_of_nonneg hR0] at a2
  linarith

end A229

namespace A229
open Real Finset

theorem exp_big (q : ℝ) (hq : 10 ^ 12 ≤ q) : 4 * q ^ 14 ≤ Real.exp (2 * (q / 129 - 1 / 2)) := by
  have hq0 : 0 < q := by linarith
  have h1 : 20 * (q / 1300) ≤ 2 * (q / 129 - 1 / 2) := by nlinarith
  have h2 : Real.exp (q / 1300) ^ 20 ≤ Real.exp (2 * (q / 129 - 1 / 2)) := by
    rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by push_cast; linarith)
  have h3 : q / 1300 ≤ Real.exp (q / 1300) := by linarith [Real.add_one_le_exp (q / 1300)]
  have h4 : (q / 1300) ^ 20 ≤ Real.exp (q / 1300) ^ 20 := pow_le_pow_left₀ (by positivity) h3 20
  have h5 : 4 * q ^ 14 ≤ (q / 1300) ^ 20 := by
    have e : (q / 1300) ^ 20 = q ^ 14 * (q ^ 6 / 1300 ^ 20) := by ring
    rw [e]
    have : ((10 : ℝ) ^ 12) ^ 6 ≤ q ^ 6 := pow_le_pow_left₀ (by norm_num) hq 6
    have : (4 : ℝ) ≤ q ^ 6 / 1300 ^ 20 := by
      rw [le_div_iff₀ (by norm_num)]; norm_num at this ⊢; linarith
    have : 0 < q ^ 14 := by positivity
    nlinarith
  linarith

/-- Stage 1: a tuned `N`. -/
theorem pickN (q : ℝ) (hq : 10 ^ 12 ≤ q) : ∃ N : ℕ, 1 ≤ N ∧ q ^ 14 ≤ (N : ℝ) ∧ q / 129 ≤ A N ∧
    A N ≤ q / 64 ∧ 0 < K N ∧ K N ≤ 1 ∧ 1 / (2 * q ^ 2) ≤ 2 * q * K N - 256 ∧
    2 * q * K N - 256 ≤ 1 / q ^ 2 ∧ (N : ℝ) ≤ W N ∧ W N ≤ N * q := by
  have hq0 : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  set hi : ℝ := 128 / q + 1 / (2 * q ^ 3) with hhidef
  have hq3 : 1 ≤ q ^ 3 := one_le_pow₀ hq1
  have hhi0 : 0 < hi := by positivity
  have hhi129 : hi ≤ 129 / q := by
    rw [hhidef]
    have : 1 / (2 * q ^ 3) ≤ 1 / q := by
      apply div_le_div_of_nonneg_left (by norm_num) hq0
      nlinarith [pow_le_pow_right₀ hq1 (show 1 ≤ 3 by norm_num)]
    have e : (129 : ℝ) / q = 128 / q + 1 / q := by ring
    linarith
  have hhi2 : hi < 2 / 5 := by
    have : 129 / q < 2 / 5 := by rw [div_lt_div_iff₀ hq0 (by norm_num)]; linarith
    linarith
  obtain ⟨N, hN2, hA2, hKhi, hKlo⟩ := exists_N hi hhi0 hhi2
  have hN1 : 1 ≤ N := by omega
  have hKge := K_ge N hN1 hA2
  have hKle := K_le N hN1
  have hA0 : 0 < A N := A_pos N hN1
  have hAq1 : q / 129 ≤ A N := by
    have : 1 / A N ≤ 129 / q := hKge.trans (hKhi.trans hhi129)
    rw [div_le_div_iff₀ hA0 hq0] at this
    rw [div_le_iff₀ (by norm_num)]; linarith
  have hNbig : q ^ 14 ≤ N := by
    have hl : q / 129 - 1 / 2 ≤ l N := by unfold A at hAq1; linarith
    have := N_ge_of_l N hN1 _ hl
    have := exp_big q hq
    linarith
  have hq3big : 8 * q ^ 3 + 1 ≤ (N : ℝ) := by
    have := q_mono hq 3 14 (by norm_num) 9 (by norm_num)
    linarith
  have hKlo' : 128 / q + 1 / (4 * q ^ 3) ≤ K N := by
    have : 2 / ((N : ℝ) - 1) ≤ 1 / (4 * q ^ 3) := by
      rw [div_le_div_iff₀ (by linarith) (by positivity)]; linarith
    have e : hi = 128 / q + 1 / (4 * q ^ 3) + 1 / (4 * q ^ 3) := by rw [hhidef]; field_simp; ring
    linarith
  have hK0 : 0 < K N := lt_of_lt_of_le (by positivity) hKlo'
  have hK1 : K N ≤ 1 := by
    have : 129 / q ≤ 1 := by rw [div_le_one hq0]; linarith
    linarith
  have hAq2 : A N ≤ q / 64 := by
    have h1 : 128 / q ≤ 2 / A N := by
      have : 0 ≤ 1 / (4 * q ^ 3) := by positivity
      linarith
    rw [div_le_div_iff₀ hq0 hA0] at h1
    rw [le_div_iff₀ (by norm_num)]; linarith
  have hε1 : 1 / (2 * q ^ 2) ≤ 2 * q * K N - 256 := by
    have : 2 * q * (128 / q + 1 / (4 * q ^ 3)) = 256 + 1 / (2 * q ^ 2) := by field_simp; ring
    have : 2 * q * (128 / q + 1 / (4 * q ^ 3)) ≤ 2 * q * K N := by gcongr
    linarith
  have hε2 : 2 * q * K N - 256 ≤ 1 / q ^ 2 := by
    have : 2 * q * hi = 256 + 1 / q ^ 2 := by rw [hhidef]; field_simp; ring
    have : 2 * q * K N ≤ 2 * q * hi := by gcongr
    linarith
  have hlN : l N = A N - 1 / 2 := by unfold A; ring
  have hW0ge : (N : ℝ) ≤ W N := by
    have hl2 : 2 ≤ l N := by
      rw [hlN]
      have : 3 ≤ q / 129 := by rw [le_div_iff₀ (by norm_num)]; linarith
      linarith
    have hlq : l N ≤ q := by rw [hlN]; linarith
    have hq2 : q ^ 2 ≤ N := by
      have := q_mono hq 2 14 (by norm_num) 1 (by norm_num); linarith
    have : l N ^ 2 ≤ N := by nlinarith
    unfold W P
    nlinarith
  have hW0le : W N ≤ N * q := by
    have := W_le N hN1
    calc W N ≤ N * A N := this
      _ ≤ N * q := by gcongr; linarith
  exact ⟨N, hN1, hNbig, hAq1, hAq2, hK0, hK1, hε1, hε2, hW0ge, hW0le⟩

theorem beta_bounds (q s Av Kv y : ℝ) (hq : 10 ^ 12 ≤ q) (hAq1 : q / 129 ≤ Av) (hK0 : 0 < Kv)
    (hK1 : Kv ≤ 1) (hs0 : 0 ≤ s) (hsq3 : 2 * q ^ 3 ≤ s) (hy0 : 0 ≤ y) (hy5 : y ≤ 5 * q ^ 2) :
    0 ≤ (2 * s / Av) * y + Kv * y ^ 2 / 2 ∧ (2 * s / Av) * y + Kv * y ^ 2 / 2 ≤ 1300 * s * q := by
  have hq0 : 0 < q := by linarith
  have hA0 : 0 < Av := lt_of_lt_of_le (by positivity) hAq1
  refine ⟨by positivity, ?_⟩
  have hVb : 2 * s / Av ≤ 258 * s / q := by
    rw [div_le_div_iff₀ hA0 hq0]
    have : q ≤ 129 * Av := by linarith [(div_le_iff₀ (by norm_num : (0:ℝ) < 129)).mp hAq1]
    nlinarith
  have t1 : (2 * s / Av) * y ≤ (258 * s / q) * (5 * q ^ 2) := mul_le_mul hVb hy5 hy0 (by positivity)
  have t2 : (258 * s / q) * (5 * q ^ 2) = 1290 * s * q := by field_simp; ring
  have t3 : Kv * y ^ 2 / 2 ≤ 1 * (5 * q ^ 2) ^ 2 / 2 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul hK1 (by gcongr) (by positivity) (by norm_num)
  have t4 : (1 : ℝ) * (5 * q ^ 2) ^ 2 / 2 ≤ 10 * s * q := by
    have : (25 / 2 : ℝ) * q ^ 4 ≤ 10 * (2 * q ^ 3) * q := by nlinarith [pow_pos hq0 4]
    have : 10 * (2 * q ^ 3) * q ≤ 10 * s * q := by gcongr
    nlinarith
  linarith

theorem round_h (q s β : ℝ) (z : ℤ) (hq : 10 ^ 12 ≤ q) (hsq3 : 2 * q ^ 3 ≤ s) (hβ0 : 0 ≤ β)
    (hβb : β ≤ 1300 * s * q) (hz2 : |β - z| ≤ 2 / q) :
    ∃ h : ℕ, |(h : ℝ) - β| ≤ 2 / q ∧ (h : ℝ) ≤ 1400 * s * q := by
  have hq0 : 0 < q := by linarith
  have hz0 : 0 ≤ z := by
    have : (z : ℝ) > -1 := by
      have := (abs_le.mp hz2).2
      have : 2 / q ≤ 1 / 2 := by rw [div_le_div_iff₀ hq0 (by norm_num)]; linarith
      linarith
    have : (-1 : ℤ) < z := by exact_mod_cast this
    omega
  refine ⟨z.toNat, ?_, ?_⟩
  · have hhz : ((z.toNat : ℕ) : ℝ) = z := by exact_mod_cast Int.toNat_of_nonneg hz0
    rw [hhz, abs_sub_comm]; exact hz2
  · have hhz : ((z.toNat : ℕ) : ℝ) = z := by exact_mod_cast Int.toNat_of_nonneg hz0
    rw [hhz]
    have := (abs_le.mp hz2).1
    have : 2 / q ≤ 1 := by rw [div_le_one hq0]; linarith
    have : 1 ≤ 100 * s * q := by
      have : 1 ≤ q ^ 3 := one_le_pow₀ (by linarith)
      nlinarith
    linarith

theorem dyadic_err (q ε : ℝ) (hq : 10 ^ 12 ≤ q) (hε0 : 0 < ε) (hε2 : ε ≤ 1 / q ^ 2) :
    (1 / 2 + ε * (q + q ^ 2)) / q ≤ 2 / q := by
  have hq0 : 0 < q := by linarith
  rw [div_le_div_iff₀ hq0 hq0]
  have : ε * (q + q ^ 2) ≤ (1 / q ^ 2) * (q + q ^ 2) := by gcongr
  have e : (1 / q ^ 2) * (q + q ^ 2) = 1 / q + 1 := by field_simp
  have : 1 / q ≤ 1 / 2 := by rw [div_le_div_iff₀ hq0 (by norm_num)]; linarith
  nlinarith

theorem j_bound (q ε : ℝ) (j : ℕ) (hq : 10 ^ 12 ≤ q) (hε1 : 1 / (2 * q ^ 2) ≤ ε)
    (hj : (j : ℝ) ≤ 2 / ε + 1 + 2 * q) (ys : ℝ) (hys0 : 0 ≤ ys) (hys1 : ys < 1) :
    0 ≤ ys + j ∧ ys + j ≤ 5 * q ^ 2 := by
  have hq0 : 0 < q := by linarith
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hε1
  have : 2 / ε ≤ 4 * q ^ 2 := by
    rw [div_le_iff₀ hε0]
    have : 4 * q ^ 2 * (1 / (2 * q ^ 2)) = 2 := by field_simp; norm_num
    nlinarith
  refine ⟨by positivity, ?_⟩
  have : 2 * q + 2 ≤ q ^ 2 := by nlinarith
  linarith

/-- Stage 2: the dyadic choice of `d = D + j` and of `h`. -/
theorem pickJ (r : ℕ) (q : ℝ) (hqdef : q = 2 ^ r) (hq : 10 ^ 12 ≤ q) (N : ℕ)
    (hAq1 : q / 129 ≤ A N) (hK0 : 0 < K N) (hK1 : K N ≤ 1)
    (hε1 : 1 / (2 * q ^ 2) ≤ 2 * q * K N - 256) (hε2 : 2 * q * K N - 256 ≤ 1 / q ^ 2)
    (s : ℝ) (hs0 : 0 ≤ s) (hs7 : q ^ 7 ≤ s) (hsq3 : 2 * q ^ 3 ≤ s) :
    ∃ D j h : ℕ, ∃ y β : ℝ, 1 ≤ D ∧ (D : ℝ) + j = s + y ∧ 0 ≤ y ∧ y ≤ 5 * q ^ 2 ∧
      β = (2 * s / A N) * y + K N * y ^ 2 / 2 ∧ 0 ≤ β ∧ β ≤ 1300 * s * q ∧
      |(h : ℝ) - β| ≤ 2 / q ∧ (h : ℝ) ≤ 1400 * s * q := by
  have hq0 : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  have hA0 : 0 < A N := lt_of_lt_of_le (by positivity) hAq1
  set Av := A N with hAv
  set Kv := K N with hKv
  set ε : ℝ := 2 * q * Kv - 256 with hεdef
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hε1
  set D : ℕ := ⌈s⌉₊ with hDdef
  have hD1 : 1 ≤ D := by
    rw [hDdef]; exact Nat.one_le_iff_ne_zero.mpr (by
      rw [Ne, Nat.ceil_eq_zero, not_le]; linarith [pow_pos hq0 7])
  set ys : ℝ := (D : ℝ) - s with hysdef
  have hys0 : 0 ≤ ys := by rw [hysdef]; linarith [Nat.le_ceil s]
  have hys1 : ys < 1 := by
    rw [hysdef]; have := Nat.ceil_lt_add_one hs0; linarith
  set V : ℝ := 2 * s / Av with hVdef
  obtain ⟨j, hj, z, hz⟩ := dyadic r 128 (V * ys + Kv * ys ^ 2 / 2) (V + Kv * ys) (Kv / 2) ε hε0
    (by rw [hεdef, hqdef]; push_cast; ring)
  set y : ℝ := ys + j with hydef
  set β : ℝ := V * y + Kv * y ^ 2 / 2 with hβdef
  have hβeq : V * ys + Kv * ys ^ 2 / 2 + (V + Kv * ys) * j + Kv / 2 * (j : ℝ) ^ 2 = β := by
    rw [hβdef, hydef]; ring
  rw [hβeq] at hz
  have h4r : (4 : ℝ) ^ r = q ^ 2 := by rw [hqdef, ← pow_mul, mul_comm, pow_mul]; norm_num
  rw [← hqdef, h4r] at hz
  have hz2 : |β - z| ≤ 2 / q := hz.trans (dyadic_err q ε hq hε0 hε2)
  rw [← hqdef] at hj
  obtain ⟨hy0, hy5⟩ := j_bound q ε j hq hε1 hj ys hys0 hys1
  obtain ⟨hβ0, hβb⟩ := beta_bounds q s Av Kv y hq hAq1 hK0 hK1 hs0 hsq3 hy0 hy5
  obtain ⟨h, hη, hh14⟩ := round_h q s β z hq hsq3 hβ0 hβb hz2
  have hdR : (D : ℝ) + j = s + y := by rw [hydef, hysdef]; ring
  exact ⟨D, j, h, y, β, hD1, hdR, hy0, hy5, hβdef, hβ0, hβb, hη, hh14⟩

/-- Stage 3: the `δ` estimate at `(N+h, D+j)`. -/
theorem finishD (q : ℝ) (hq : 10 ^ 12 ≤ q) (N D j h : ℕ) (s y β : ℝ) (hN1 : 1 ≤ N)
    (hNbig : q ^ 14 ≤ (N : ℝ)) (hAq1 : q / 129 ≤ A N) (hAq2 : A N ≤ q / 64) (hK0 : 0 < K N)
    (hK1 : K N ≤ 1) (hs0 : 0 ≤ s) (hss : s ^ 2 = W N) (hsN : s ^ 2 ≤ N * q)
    (hdR : (D : ℝ) + j = s + y) (hy0 : 0 ≤ y) (hy5 : y ≤ 5 * q ^ 2)
    (hβ : β = (2 * s / A N) * y + K N * y ^ 2 / 2) (hβ0 : 0 ≤ β) (hβb : β ≤ 1300 * s * q)
    (hη : |(h : ℝ) - β| ≤ 2 / q) (hh14 : (h : ℝ) ≤ 1400 * s * q) :
    h ≤ N ∧ l (N + h) ≤ A N ∧ |(((D + j : ℕ) : ℝ)) ^ 2 - W (N + h)| ≤ 1 / 6 := by
  have hq0 : 0 < q := by linarith
  have hNR0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hA0 : 0 < A N := lt_of_lt_of_le (by positivity) hAq1
  have hhN : h ≤ N := by
    have : (1400 * q) * s ≤ 1 * N := by
      apply sq_trick hsN hNR0 (by norm_num)
      have := q_mono hq 3 14 (by norm_num) (1400 ^ 2) (by norm_num)
      nlinarith
    have : (h : ℝ) ≤ N := by nlinarith
    exact_mod_cast this
  have hlNh : l (N + h) ≤ A N := by
    have := l_incr_le N h hN1
    have : (h : ℝ) / (2 * N) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (h : ℝ) ≤ N := by exact_mod_cast hhN
      linarith
    unfold A; linarith
  have hEW := W_expand N h (A N) hN1 hhN hlNh
  rw [show l N + 1 / 2 = A N by rfl] at hEW
  have hmodel : A N * β + β ^ 2 / (4 * N) - 2 * s * y - y ^ 2 =
      (2 * s / A N) * K N * y ^ 3 / (4 * N) + K N ^ 2 * y ^ 4 / (16 * N) := by
    have hKs : K N = (2 - 2 * s ^ 2 / (N * A N ^ 2)) / A N := by
      rw [hss]; rfl
    rw [hβ, hKs]
    exact model_id (A N) N s y hA0.ne' hNR0.ne'
  have hδ := delta_small q N (A N) (K N) s y β h (W N) (W (N + h)) hq hNbig hAq1 hAq2 hK0.le hK1
    hs0 hsN hy0 hy5 hβ0 hβb hη (by positivity) hh14 hEW hmodel
  have hd2 : (((D + j : ℕ) : ℝ)) ^ 2 = W N + 2 * s * y + y ^ 2 := by
    push_cast; rw [hdR, ← hss]; ring
  rw [hd2]
  exact ⟨hhN, hlNh, hδ⟩

/-- Stage 4: the transfer conditions. -/
theorem finishG (q : ℝ) (hq : 10 ^ 12 ≤ q) (N D j h : ℕ) (s y : ℝ) (hN1 : 1 ≤ N)
    (hNbig : q ^ 14 ≤ (N : ℝ)) (hAq2 : A N ≤ q / 64) (hs7 : q ^ 7 ≤ s) (hsN : s ^ 2 ≤ N * q)
    (hdR : (D : ℝ) + j = s + y) (hy5 : y ≤ 5 * q ^ 2) (hD1 : 1 ≤ D)
    (hlNh : l (N + h) ≤ A N) (hδ : |(((D + j : ℕ) : ℝ)) ^ 2 - W (N + h)| ≤ 1 / 6) :
    Good (2 * (N + h), (N + h) - (D + j)) := by
  have hq0 : 0 < q := by linarith
  have hNR0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hs0 : 0 ≤ s := le_trans (by positivity) hs7
  have hnN : (N : ℝ) ≤ ((N + h : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
  have hn1 : 1 ≤ N + h := by omega
  have hys : y ≤ s := by have := q_mono hq 2 7 (by norm_num) 5 (by norm_num); linarith
  have hdd : (((D + j : ℕ) : ℝ)) ≤ 2 * s := by push_cast; linarith
  have hA0 : 0 ≤ A N := (A_pos N hN1).le
  apply good_of_delta (N + h) (D + j) (A N)
  · have : (3 : ℝ) ≤ ((N + h : ℕ) : ℝ) := by
      have := q_mono hq 0 14 (by norm_num) 3 (by norm_num); simp at this; linarith
    exact_mod_cast this
  · omega
  · have h4s : 4 * s ≤ 1 * N := by
      apply sq_trick hsN hNR0 (by norm_num)
      have := q_mono hq 1 14 (by norm_num) 16 (by norm_num); nlinarith
    have : 2 * (((D + j : ℕ) : ℝ)) ≤ ((N + h : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  · exact (l_pos (N + h) hn1).le
  · exact hlNh
  · have hWn := W_le (N + h) hn1
    have hAn : A (N + h) ≤ A N + 1 / 2 := by unfold A; unfold A at hlNh; linarith
    have : (((N + h : ℕ) : ℝ)) * A (N + h) ≤ ((N + h : ℕ) : ℝ) * (A N + 1 / 2) := by gcongr
    have hδ' := (abs_le.mp hδ).2
    have : (1 : ℝ) ≤ ((N + h : ℕ) : ℝ) := by exact_mod_cast hn1
    nlinarith
  · have : (A N + 1) ≤ q := by linarith
    have : 1000 * (A N + 1) ^ 3 ≤ 1000 * q ^ 3 := by gcongr
    have := q_mono hq 3 14 (by norm_num) 1000 (by norm_num)
    linarith
  · have t1 : 1000 * (A N + 1) ^ 2 * (((D + j : ℕ) : ℝ)) ≤ 1000 * q ^ 2 * (2 * s) := by
      have : (A N + 1) ^ 2 ≤ q ^ 2 := by gcongr; linarith
      have : (0 : ℝ) ≤ ((D + j : ℕ) : ℝ) := by positivity
      have : 0 ≤ (A N + 1) ^ 2 := by positivity
      nlinarith
    have t2 : (2000 * q ^ 2) * s ≤ 1 * N := by
      apply sq_trick hsN hNR0 (by norm_num)
      have := q_mono hq 5 14 (by norm_num) (2000 ^ 2) (by norm_num); nlinarith
    linarith
  · exact hδ

theorem family (r : ℕ) (hr : 40 ≤ r) : ∃ n d : ℕ, Good (2 * n, n - d) ∧ (2 : ℝ) ^ r ≤ n := by
  set q : ℝ := (2 : ℝ) ^ r with hqdef
  have hq : (10 : ℝ) ^ 12 ≤ q := by
    have : (2 : ℝ) ^ 40 ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) hr
    have : (10 : ℝ) ^ 12 ≤ 2 ^ 40 := by norm_num
    linarith
  obtain ⟨N, hN1, hNbig, hAq1, hAq2, hK0, hK1, hε1, hε2, hW0ge, hW0le⟩ := pickN q hq
  set s := Real.sqrt (W N) with hsdef
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = W N := Real.sq_sqrt (by linarith [(by positivity : (0 : ℝ) ≤ N)])
  have hsN : s ^ 2 ≤ N * q := by rw [hss]; exact hW0le
  have hs7 : q ^ 7 ≤ s := by
    apply le_of_sq' hs0
    rw [hss, ← pow_mul]; norm_num; linarith
  have hsq3 : 2 * q ^ 3 ≤ s := by
    have := q_mono hq 3 7 (by norm_num) 2 (by norm_num); linarith
  obtain ⟨D, j, h, y, β, hD1, hdR, hy0, hy5, hβ, hβ0, hβb, hη, hh14⟩ :=
    pickJ r q hqdef hq N hAq1 hK0 hK1 hε1 hε2 s hs0 hs7 hsq3
  obtain ⟨hhN, hlNh, hδ⟩ := finishD q hq N D j h s y β hN1 hNbig hAq1 hAq2 hK0 hK1 hs0 hss hsN
    hdR hy0 hy5 hβ hβ0 hβb hη hh14
  refine ⟨N + h, D + j, finishG q hq N D j h s y hN1 hNbig hAq2 hs7 hsN hdR hy5 hD1 hlNh hδ, ?_⟩
  have := q_mono hq 1 14 (by norm_num) 1 (by norm_num)
  push_cast
  linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]

end A229

namespace A229

/-- Good pairs with arbitrarily large first coordinate. -/
theorem solution : type_of% @OMA.S_oeis_a229484.main := by
  have hfst : (Prod.fst '' {p : ℕ × ℕ | 2 * p.2 < p.1 ∧ 2 ^ p.1 < (p.1 + 1) * Nat.choose p.1 p.2 ∧
      p.1 * Nat.choose p.1 p.2 ≤ 2 ^ p.1}).Infinite := by
    refine Set.infinite_of_forall_exists_gt fun M => ?_
    obtain ⟨n, d, hgood, hn⟩ := family (M + 40) (by omega)
    refine ⟨2 * n, ⟨(2 * n, n - d), hgood, rfl⟩, ?_⟩
    have h1 : ((M + 40 : ℕ) : ℝ) < (2 : ℝ) ^ (M + 40) := by
      exact_mod_cast Nat.lt_two_pow_self
    have : ((M : ℕ) : ℝ) < n := by push_cast at h1; linarith
    have : M < n := by exact_mod_cast this
    omega
  exact hfst.of_image _

end A229

theorem OMA.solution : type_of% @OMA.S_oeis_a229484.main := A229.solution
