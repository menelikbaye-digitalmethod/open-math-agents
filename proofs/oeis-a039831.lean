import OMAStatements.S_oeis_a039831
import Mathlib

namespace LLT

open Filter Finset Complex MeasureTheory
open scoped Topology Real

/-- coefficient extraction -/
lemma int_exp (m : ℤ) : ∫ θ in (-π)..π, cexp (I * m * θ) = if m = 0 then 2 * (π : ℂ) else 0 := by
  split_ifs with h
  · subst h; simp; ring
  · have hc : (I * m : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast h)
    rw [integral_exp_mul_complex hc]
    have : cexp (I * m * (π : ℝ)) = cexp (I * m * ((-π : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨m, by push_cast; ring⟩
    rw [this, sub_self, zero_div]

section
variable (p : ℕ → ℕ → ℝ) (M : ℕ → ℕ)

noncomputable def φ (i : ℕ) (θ : ℝ) : ℂ := ∑ j ∈ range (M i), (p i j : ℂ) * cexp (I * j * θ)
noncomputable def F (n : ℕ) (θ : ℝ) : ℂ := ∏ i ∈ range n, φ p M i θ
noncomputable def P (n : ℕ) : Polynomial ℝ :=
  ∏ i ∈ range n, ∑ j ∈ range (M i), Polynomial.C (p i j) * Polynomial.X ^ j
noncomputable def μ (i : ℕ) : ℝ := ∑ j ∈ range (M i), p i j * j
noncomputable def v (i : ℕ) : ℝ := ∑ j ∈ range (M i), p i j * (j - μ p M i) ^ 2

lemma φ_cont (i : ℕ) : Continuous (φ p M i) := by unfold φ; fun_prop
lemma F_cont (n : ℕ) : Continuous (F p M n) := by
  unfold F; exact continuous_finsetProd _ fun i _ => φ_cont p M i

lemma F_eq (n : ℕ) (θ : ℝ) :
    F p M n θ = ∑ k ∈ range ((P p M n).natDegree + 1), ((P p M n).coeff k : ℂ) * cexp (I * k * θ) := by
  have h : F p M n θ = ((P p M n).map (algebraMap ℝ ℂ)).eval (cexp (I * θ)) := by
    unfold F P φ
    rw [Polynomial.map_prod, Polynomial.eval_prod]
    refine prod_congr rfl fun i _ => ?_
    rw [Polynomial.map_sum, Polynomial.eval_finsetSum]
    refine sum_congr rfl fun j _ => ?_
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, coe_algebraMap]
    rw [← Complex.exp_nat_mul]; congr 2; ring
  rw [h, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  refine sum_congr rfl fun k _ => ?_
  rw [← Complex.exp_nat_mul]; congr 2; ring

lemma coeff_eq (n k : ℕ) :
    ∫ θ in (-π)..π, F p M n θ * cexp (-(I * k * θ)) = 2 * π * (P p M n).coeff k := by
  simp only [F_eq, sum_mul]
  rw [intervalIntegral.integral_finsetSum]
  · have : ∀ j ∈ range ((P p M n).natDegree + 1),
        ∫ θ in (-π)..π, ((P p M n).coeff j : ℂ) * cexp (I * j * θ) * cexp (-(I * k * θ)) =
        if j = k then 2 * (π : ℂ) * ((P p M n).coeff k : ℂ) else 0 := by
      intro j _
      have e : ∀ θ : ℝ, ((P p M n).coeff j : ℂ) * cexp (I * j * θ) * cexp (-(I * k * θ)) =
          ((P p M n).coeff j : ℂ) * cexp (I * ((j:ℤ) - (k:ℤ) : ℤ) * θ) := by
        intro θ
        rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
      simp only [e]
      rw [intervalIntegral.integral_const_mul, int_exp]
      by_cases h : j = k
      · subst h; simp; ring
      · rw [if_neg (by omega), if_neg h, mul_zero]
    rw [sum_congr rfl this, sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using h)]; simp
  · intro j _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

variable (hp : ∀ i j, 0 ≤ p i j) (h1 : ∀ i, ∑ j ∈ range (M i), p i j = 1)

include hp h1 in
lemma φ_le (i : ℕ) (θ : ℝ) : ‖φ p M i θ‖ ≤ 1 := by
  rw [← h1 i]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_mul, show I * (j:ℂ) * (θ:ℂ) = ((j * θ : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (hp i j)]

lemma φ_neg (i : ℕ) (θ : ℝ) : ‖φ p M i (-θ)‖ = ‖φ p M i θ‖ := by
  rw [← Complex.norm_conj (φ p M i θ)]
  unfold φ
  rw [map_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp

lemma F_neg (n : ℕ) (θ : ℝ) : ‖F p M n (-θ)‖ = ‖F p M n θ‖ := by
  unfold F; rw [norm_prod, norm_prod]; exact prod_congr rfl fun i _ => φ_neg p M i θ

include hp h1 in
lemma F_le_sub (n N : ℕ) (hN : N ≤ n) (θ : ℝ) :
    ‖F p M n θ‖ ≤ ∏ i ∈ range N, ‖φ p M i θ‖ := by
  unfold F; rw [norm_prod, ← prod_range_mul_prod_Ico _ hN]
  exact mul_le_of_le_one_right (prod_nonneg fun _ _ => norm_nonneg _)
    (prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => φ_le p M hp h1 i θ))

variable (K : ℝ) (hK : 1 ≤ K) (hM : ∀ i, ∀ j ∈ range (M i), (j : ℝ) ≤ K * (i + 1))

include hp h1 hM in
lemma μ_bd (i : ℕ) : 0 ≤ μ p M i ∧ μ p M i ≤ K * (i + 1) := by
  refine ⟨sum_nonneg fun j _ => mul_nonneg (hp i j) (by positivity), ?_⟩
  calc μ p M i ≤ ∑ j ∈ range (M i), p i j * (K * (i+1)) :=
        sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hM i j hj) (hp i j)
    _ = K * (i+1) := by rw [← sum_mul, h1, one_mul]

include hp h1 hM in
lemma dev (i j : ℕ) (hj : j ∈ range (M i)) : |(j : ℝ) - μ p M i| ≤ K * (i + 1) := by
  have := μ_bd p M hp h1 K hM i
  have := hM i j hj
  rw [abs_le]; constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) j]

include hp h1 hM in
lemma v_bd (i : ℕ) : 0 ≤ v p M i ∧ v p M i ≤ (K * (i + 1)) ^ 2 := by
  refine ⟨sum_nonneg fun j _ => mul_nonneg (hp i j) (by positivity), ?_⟩
  calc v p M i ≤ ∑ j ∈ range (M i), p i j * (K * (i+1)) ^ 2 :=
        sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
          (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (dev p M hp h1 K hM i j hj) 2) (hp i j)
    _ = _ := by rw [← sum_mul, h1, one_mul]

include hp h1 hM in
lemma expand (i : ℕ) (θ : ℝ) (hθ : K * (i + 1) * |θ| ≤ 1) :
    ‖φ p M i θ * cexp (-(I * μ p M i * θ)) - (1 - (v p M i * θ ^ 2 / 2 : ℝ))‖
      ≤ (K * (i + 1) * |θ|) ^ 3 := by
  have e : φ p M i θ * cexp (-(I * μ p M i * θ)) - (1 - (v p M i * θ ^ 2 / 2 : ℝ)) =
      ∑ j ∈ range (M i), (p i j : ℂ) * (cexp (I * (((j : ℝ) - μ p M i) * θ : ℝ)) -
        (1 + I * (((j : ℝ) - μ p M i) * θ : ℝ) + (I * (((j : ℝ) - μ p M i) * θ : ℝ)) ^ 2 / 2)) := by
    have hμ : ∑ j ∈ range (M i), (p i j : ℂ) * ((j : ℂ) - μ p M i) = 0 := by
      have : ∑ j ∈ range (M i), p i j * ((j : ℝ) - μ p M i) = 0 := by
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, h1, one_mul]
        exact sub_self _
      exact_mod_cast this
    have h1' : ∑ j ∈ range (M i), (p i j : ℂ) = 1 := by exact_mod_cast h1 i
    have hv : ∑ j ∈ range (M i), (p i j : ℂ) * ((j : ℂ) - μ p M i) ^ 2 = v p M i := by
      unfold v; push_cast; rfl
    have e2 : ∀ j ∈ range (M i), (p i j : ℂ) * (cexp (I * (((j : ℝ) - μ p M i) * θ : ℝ)) -
        (1 + I * (((j : ℝ) - μ p M i) * θ : ℝ) + (I * (((j : ℝ) - μ p M i) * θ : ℝ)) ^ 2 / 2)) =
        (p i j : ℂ) * cexp (I * j * θ) * cexp (-(I * μ p M i * θ)) - (p i j : ℂ)
        - (I * θ) * ((p i j : ℂ) * ((j : ℂ) - μ p M i))
        + (θ ^ 2 / 2) * ((p i j : ℂ) * ((j : ℂ) - μ p M i) ^ 2) := by
      intro j _
      have : cexp (I * (((j : ℝ) - μ p M i) * θ : ℝ)) =
          cexp (I * j * θ) * cexp (-(I * μ p M i * θ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [this]; push_cast
      linear_combination (-(p i j : ℂ) * ((j : ℂ) - μ p M i) ^ 2 * θ ^ 2 / 2) * I_sq
    rw [sum_congr rfl e2, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
      hμ, hv, h1', ← sum_mul]
    unfold φ
    push_cast; ring
  rw [e]
  calc _ ≤ ∑ j ∈ range (M i), p i j * (K * (i + 1) * |θ|) ^ 3 := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp i j)]
        refine mul_le_mul_of_nonneg_left ?_ (hp i j)
        set x : ℝ := ((j : ℝ) - μ p M i) * θ with hx
        have hxle : |x| ≤ K * (i + 1) * |θ| := by
          rw [hx, abs_mul]
          exact mul_le_mul_of_nonneg_right (dev p M hp h1 K hM i j hj) (abs_nonneg _)
        have hn : ‖I * (x : ℂ)‖ = |x| := by simp
        have := Complex.exp_bound (x := I * (x : ℂ)) (by rw [hn]; linarith) (n := 3) (by norm_num)
        rw [hn] at this
        simp only [sum_range_succ, sum_range_zero, Nat.factorial] at this
        norm_num at this
        have h3 : |x| ^ 3 ≤ (K * (i + 1) * |θ|) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hxle 3
        have h0 : 0 ≤ |x| ^ 3 := by positivity
        calc _ ≤ |x| ^ 3 * (2 / 9) := by convert this using 2 <;> norm_num
          _ ≤ _ := by linarith
    _ = _ := by rw [← sum_mul, h1, one_mul]

include hp h1 hM hK in
/-- near zero each factor is Gaussian-small -/
lemma factor_gauss (κ : ℝ) (hκ : 0 < κ) (hv : ∀ i : ℕ, κ * (i:ℝ) ^ 2 ≤ v p M i) (i : ℕ) (θ : ℝ)
    (hθ : 16 * K ^ 3 * ((i + 1) * |θ|) ≤ min κ 1) :
    ‖φ p M i θ‖ ≤ Real.exp (-(κ / 4 * (i:ℝ) ^ 2 * θ ^ 2)) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simpa using φ_le p M hp h1 0 θ
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
  set y := ((i:ℝ) + 1) * |θ| with hy
  have hy0 : 0 ≤ y := by positivity
  have hK3 : K ≤ K ^ 3 := le_self_pow₀ hK (by norm_num)
  have hm1 := min_le_left κ 1
  have hm2 := min_le_right κ 1
  have hKy : K * (i+1) * |θ| ≤ 1 := by
    rw [mul_assoc, ← hy]; nlinarith
  have he := expand p M hp h1 K hM i θ hKy
  have hvb := v_bd p M hp h1 K hM i
  have hvi := hv i
  have hab : θ ^ 2 = |θ| ^ 2 := (sq_abs θ).symm
  have hr : 0 ≤ 1 - v p M i * θ ^ 2 / 2 := by
    have : v p M i * θ ^ 2 ≤ (K * (i+1) * |θ|) ^ 2 := by
      rw [hab, mul_pow]; exact mul_le_mul_of_nonneg_right hvb.2 (by positivity)
    have : (K * (i+1) * |θ|) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hKy
    linarith
  have hnorm : ‖φ p M i θ‖ = ‖φ p M i θ * cexp (-(I * μ p M i * θ))‖ := by
    rw [norm_mul, show -(I * (μ p M i:ℂ) * (θ:ℂ)) = ((-(μ p M i * θ) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hb : ‖φ p M i θ‖ ≤ (1 - v p M i * θ ^ 2 / 2) + (K * (i+1) * |θ|) ^ 3 := by
    rw [hnorm]
    have hh : ‖((1:ℂ) - (v p M i * θ ^ 2 / 2 : ℝ))‖ = 1 - v p M i * θ ^ 2 / 2 := by
      rw [show ((1:ℂ) - (v p M i * θ ^ 2 / 2 : ℝ)) = ((1 - v p M i * θ ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg hr]
    calc _ = ‖(1 - (v p M i * θ ^ 2 / 2 : ℝ) : ℂ) +
          (φ p M i θ * cexp (-(I * μ p M i * θ)) - (1 - (v p M i * θ ^ 2 / 2 : ℝ)))‖ := by
            congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hh.le he)
  have hcube : (K * (i+1) * |θ|) ^ 3 ≤ κ / 4 * (i:ℝ) ^ 2 * θ ^ 2 := by
    have e1 : (K * (i+1) * |θ|) ^ 3 = (K ^ 3 * y) * (((i:ℝ)+1) ^ 2 * |θ| ^ 2) := by rw [hy]; ring
    have e2 : ((i:ℝ)+1) ^ 2 * |θ| ^ 2 ≤ 4 * (i:ℝ) ^ 2 * |θ| ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    have e3 : K ^ 3 * y ≤ κ / 16 := by linarith
    rw [e1, hab]
    calc _ ≤ (κ / 16) * (4 * (i:ℝ) ^ 2 * |θ| ^ 2) :=
          mul_le_mul e3 e2 (by positivity) (by positivity)
      _ = _ := by ring
  have hvθ : κ * (i:ℝ) ^ 2 * θ ^ 2 ≤ v p M i * θ ^ 2 := mul_le_mul_of_nonneg_right hvi (by positivity)
  calc ‖φ p M i θ‖ ≤ 1 - κ / 4 * (i:ℝ) ^ 2 * θ ^ 2 := by linarith
    _ ≤ _ := by have := Real.add_one_le_exp (-(κ / 4 * (i:ℝ) ^ 2 * θ ^ 2)); linarith

lemma sum_sq (N : ℕ) : ((N:ℝ) - 1) ^ 3 / 3 ≤ ∑ i ∈ range N, (i:ℝ) ^ 2 := by
  have : ∑ i ∈ range N, (i:ℝ) ^ 2 = N * (N - 1) * (2 * N - 1) / 6 := by
    induction N with
    | zero => norm_num
    | succ N ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [this]
  have h : 0 ≤ ((N:ℝ) - 1) * (3 * N - 2) := by
    rcases N with _ | N
    · norm_num
    · push_cast
      have : (0:ℝ) ≤ N := by positivity
      nlinarith
  nlinarith

include hp h1 hM hK in
/-- Gaussian domination of the product on `n |θ| ≤ A` -/
lemma F_gauss (κ : ℝ) (hκ : 0 < κ) (hv : ∀ i : ℕ, κ * (i:ℝ) ^ 2 ≤ v p M i) (A : ℝ) (hA : 0 < A) :
    ∃ c > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ θ : ℝ, n * |θ| ≤ A →
      ‖F p M n θ‖ ≤ Real.exp (-(c * (n:ℝ) ^ 3 * θ ^ 2)) := by
  set a := min κ 1 / (16 * K ^ 3) with ha
  have hK0 : 0 < K := by linarith
  have ha0 : 0 < a := by positivity
  set r := min (a / A) 1 with hr
  have hr0 : 0 < r := by positivity
  refine ⟨κ / 4 * ((r / 4) ^ 3 / 3), by positivity, ⌈8 / r⌉₊, ?_⟩
  intro n hn θ hθ
  have hn' : 8 / r ≤ n := Nat.ceil_le.1 hn
  have hrn : 8 ≤ r * n := by rw [div_le_iff₀ hr0] at hn'; linarith
  set N := ⌊r * n⌋₊ with hN
  have hN1 : (N:ℝ) ≤ r * n := Nat.floor_le (by positivity)
  have hN2 : r * n < N + 1 := Nat.lt_floor_add_one _
  have hNn : N ≤ n := by
    have : (N:ℝ) ≤ n := hN1.trans (by
      have := min_le_right (a / A) 1
      calc r * n ≤ 1 * n := mul_le_mul_of_nonneg_right this (by positivity)
        _ = n := one_mul _)
    exact_mod_cast this
  have hfac : ∀ i ∈ range N, ‖φ p M i θ‖ ≤ Real.exp (-(κ / 4 * (i:ℝ) ^ 2 * θ ^ 2)) := by
    intro i hi
    apply factor_gauss p M hp h1 K hK hM κ hκ hv
    have hi1 : ((i:ℝ) + 1) ≤ N := by exact_mod_cast mem_range.1 hi
    have hrA : r * A ≤ a := by
      have := min_le_left (a / A) 1
      rwa [← hr, le_div_iff₀ hA] at this
    have : ((i:ℝ)+1) * |θ| ≤ a := by
      calc ((i:ℝ)+1) * |θ| ≤ (r * n) * |θ| := mul_le_mul_of_nonneg_right (hi1.trans hN1) (abs_nonneg _)
        _ = r * (n * |θ|) := by ring
        _ ≤ r * A := mul_le_mul_of_nonneg_left hθ hr0.le
        _ ≤ a := hrA
    calc 16 * K ^ 3 * (((i:ℝ)+1) * |θ|) ≤ 16 * K ^ 3 * a := mul_le_mul_of_nonneg_left this (by positivity)
      _ = min κ 1 := by rw [ha]; field_simp
  calc ‖F p M n θ‖ ≤ ∏ i ∈ range N, ‖φ p M i θ‖ := F_le_sub p M hp h1 n N hNn θ
    _ ≤ ∏ i ∈ range N, Real.exp (-(κ / 4 * (i:ℝ) ^ 2 * θ ^ 2)) :=
        prod_le_prod (fun _ _ => norm_nonneg _) hfac
    _ = Real.exp (-(κ / 4 * θ ^ 2 * ∑ i ∈ range N, (i:ℝ) ^ 2)) := by
        rw [← Real.exp_sum]; congr 1; rw [mul_sum, ← sum_neg_distrib]
        exact sum_congr rfl fun i _ => by ring
    _ ≤ _ := by
        apply Real.exp_le_exp.2
        have hs := sum_sq N
        have hN3 : r * n / 4 ≤ (N:ℝ) - 1 := by linarith
        have hc : (r * n / 4) ^ 3 ≤ ((N:ℝ) - 1) ^ 3 := pow_le_pow_left₀ (by positivity) hN3 3
        have : (r * n / 4) ^ 3 / 3 ≤ ∑ i ∈ range N, (i:ℝ) ^ 2 := by linarith
        have := mul_le_mul_of_nonneg_left this (show 0 ≤ κ / 4 * θ ^ 2 by positivity)
        rw [neg_le_neg_iff]
        calc _ = κ / 4 * θ ^ 2 * ((r * n / 4) ^ 3 / 3) := by ring
          _ ≤ _ := this

lemma prod_diff (N : ℕ) (a b : ℕ → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1) :
    ‖∏ i ∈ range N, a i - ∏ i ∈ range N, b i‖ ≤ ∑ i ∈ range N, ‖a i - b i‖ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [prod_range_succ, prod_range_succ, sum_range_succ]
    have hpb : ‖∏ i ∈ range N, b i‖ ≤ 1 := by
      rw [norm_prod]; exact prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => hb i)
    calc _ = ‖(∏ i ∈ range N, a i - ∏ i ∈ range N, b i) * a N + (∏ i ∈ range N, b i) * (a N - b N)‖ := by
          congr 1; ring
      _ ≤ ‖∏ i ∈ range N, a i - ∏ i ∈ range N, b i‖ * ‖a N‖ + ‖∏ i ∈ range N, b i‖ * ‖a N - b N‖ := by
          refine (norm_add_le _ _).trans (le_of_eq ?_); rw [norm_mul, norm_mul]
      _ ≤ _ := by
          refine add_le_add ?_ ?_
          · exact (mul_le_of_le_one_right (norm_nonneg _) (ha N)).trans ih
          · exact mul_le_of_le_one_left (norm_nonneg _) hpb

include hp h1 hM hK in
/-- the pointwise central limit statement -/
lemma clt (σ : ℝ) (hσ : 0 < σ)
    (hvar : Tendsto (fun n : ℕ => (∑ i ∈ range n, v p M i) / (n:ℝ) ^ 3) atTop (𝓝 (σ ^ 2)))
    (t : ℝ) :
    Tendsto (fun n : ℕ => F p M n (t / (σ * (n:ℝ) ^ (3/2 : ℝ))) *
      cexp (-(I * (∑ i ∈ range n, μ p M i : ℝ) * (t / (σ * (n:ℝ) ^ (3/2 : ℝ)) : ℝ)))) atTop
      (𝓝 (Real.exp (-(t ^ 2 / 2)) : ℂ)) := by
  set θ : ℕ → ℝ := fun n => t / (σ * (n:ℝ) ^ (3/2 : ℝ)) with hθ
  have hpow : ∀ n : ℕ, ((n:ℝ) ^ (3/2 : ℝ)) ^ 2 = (n:ℝ) ^ 3 := by
    intro n
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]; norm_num
  have hlim : Tendsto (fun n : ℕ => ((Real.exp (-(θ n ^ 2 / 2 * ∑ i ∈ range n, v p M i)) : ℝ) : ℂ)) atTop
      (𝓝 (Real.exp (-(t ^ 2 / 2)) : ℂ)) := by
    refine (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp ?_)
    have h2 := (hvar.const_mul (t ^ 2 / (2 * σ ^ 2))).neg
    have e : t ^ 2 / (2 * σ ^ 2) * σ ^ 2 = t ^ 2 / 2 := by field_simp
    rw [e] at h2
    refine h2.congr fun n => ?_
    simp only [hθ, div_pow, mul_pow, hpow]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have : (n:ℝ) ≠ 0 := by positivity
      field_simp
  have hsmall : Tendsto (fun n : ℕ => 2 * (K ^ 3 * ((n:ℝ) ^ 4 * |θ n| ^ 3))) atTop (𝓝 0) := by
    have hz : Tendsto (fun n : ℕ => (2 * (K ^ 3 * (|t| ^ 3 / σ ^ 3))) * (n:ℝ) ^ (-(1/2) : ℝ)) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/2 by norm_num)).comp tendsto_natCast_atTop_atTop
      simpa using this.const_mul (2 * (K ^ 3 * (|t| ^ 3 / σ ^ 3)))
    refine hz.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    simp only [hθ]
    rw [abs_div, abs_of_pos (show 0 < σ * (n:ℝ) ^ (3/2:ℝ) by positivity), div_pow, mul_pow]
    have e1 : ((n:ℝ) ^ (3/2:ℝ)) ^ 3 = (n:ℝ) ^ 4 * (n:ℝ) ^ (1/2:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le, ← Real.rpow_natCast (n:ℝ) 4, ← Real.rpow_add hn']
      norm_num
    rw [e1, Real.rpow_neg hn'.le]
    have : (n:ℝ) ^ (1/2:ℝ) ≠ 0 := by positivity
    field_simp
  have hKθ : ∀ᶠ n : ℕ in atTop, K * n * |θ n| ≤ 1 := by
    have hz : Tendsto (fun n : ℕ => (K * (|t| / σ)) * (n:ℝ) ^ (-(1/2) : ℝ)) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/2 by norm_num)).comp tendsto_natCast_atTop_atTop
      simpa using this.const_mul (K * (|t| / σ))
    filter_upwards [eventually_gt_atTop 0, hz.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with n hn h
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    refine le_of_eq_of_le ?_ h.le
    simp only [hθ]
    rw [abs_div, abs_of_pos (show 0 < σ * (n:ℝ) ^ (3/2:ℝ) by positivity)]
    have e1 : (n:ℝ) ^ (3/2:ℝ) = n * (n:ℝ) ^ (1/2:ℝ) := by
      nth_rewrite 2 [← Real.rpow_one (n:ℝ)]
      rw [← Real.rpow_add hn']; norm_num
    rw [e1, Real.rpow_neg hn'.le]
    have : (n:ℝ) ^ (1/2:ℝ) ≠ 0 := by positivity
    field_simp
  rw [tendsto_iff_norm_sub_tendsto_zero] at hlim ⊢
  have hs := hsmall.add hlim
  rw [add_zero] at hs
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hs
  filter_upwards [hKθ] with n hn
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((Real.exp (-(θ n ^ 2 / 2 * ∑ i ∈ range n, v p M i)) : ℝ) : ℂ) _).trans
    (add_le_add ?_ le_rfl)
  have eL : F p M n (θ n) * cexp (-(I * (∑ i ∈ range n, μ p M i : ℝ) * (θ n : ℝ))) =
      ∏ i ∈ range n, (φ p M i (θ n) * cexp (-(I * μ p M i * θ n))) := by
    rw [prod_mul_distrib, ← Complex.exp_sum]
    unfold F
    congr 2
    push_cast
    rw [sum_neg_distrib, ← sum_mul, ← mul_sum]
  have eR : ((Real.exp (-(θ n ^ 2 / 2 * ∑ i ∈ range n, v p M i)) : ℝ) : ℂ) =
      ∏ i ∈ range n, ((Real.exp (-(v p M i * θ n ^ 2 / 2)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_prod, ← Real.exp_sum]
    congr 2
    rw [mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring
  have nrm : ∀ i, ‖φ p M i (θ n) * cexp (-(I * μ p M i * θ n))‖ ≤ 1 := by
    intro i
    rw [norm_mul, show -(I * (μ p M i:ℂ) * (θ n:ℂ)) = ((-(μ p M i * θ n) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact φ_le p M hp h1 i _
  have nrm2 : ∀ i, ‖((Real.exp (-(v p M i * θ n ^ 2 / 2)) : ℝ) : ℂ)‖ ≤ 1 := by
    intro i
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    have := (v_bd p M hp h1 K hM i).1
    have : 0 ≤ v p M i * θ n ^ 2 := by positivity
    linarith
  rw [eL, eR]
  refine (prod_diff n _ _ nrm nrm2).trans ?_
  have hterm : ∀ i ∈ range n, ‖φ p M i (θ n) * cexp (-(I * μ p M i * θ n)) -
      ((Real.exp (-(v p M i * θ n ^ 2 / 2)) : ℝ) : ℂ)‖ ≤ 2 * (K ^ 3 * ((n:ℝ) ^ 3 * |θ n| ^ 3)) := by
    intro i hi
    have hi1 : ((i:ℝ) + 1) ≤ n := by exact_mod_cast mem_range.1 hi
    have hle : K * (i+1) * |θ n| ≤ K * n * |θ n| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi1 (by linarith)) (abs_nonneg _)
    have h0 : 0 ≤ K * (i+1) * |θ n| := by
      have : 0 ≤ K := by linarith
      positivity
    have hx1 : K * (i+1) * |θ n| ≤ 1 := hle.trans hn
    have he := expand p M hp h1 K hM i (θ n) hx1
    have hvb := v_bd p M hp h1 K hM i
    set x := K * (i+1) * |θ n| with hx
    have hcube : x ^ 3 ≤ K ^ 3 * ((n:ℝ) ^ 3 * |θ n| ^ 3) := by
      calc x ^ 3 ≤ (K * n * |θ n|) ^ 3 := pow_le_pow_left₀ h0 hle 3
        _ = _ := by ring
    set y := v p M i * θ n ^ 2 / 2 with hy
    have hy0 : 0 ≤ y := by have := hvb.1; positivity
    have hyx : y ≤ x ^ 2 := by
      have : v p M i * θ n ^ 2 ≤ (K * (i+1)) ^ 2 * θ n ^ 2 := mul_le_mul_of_nonneg_right hvb.2 (by positivity)
      have e : x ^ 2 = (K * (i+1)) ^ 2 * θ n ^ 2 := by rw [hx, mul_pow, sq_abs]
      have : 0 ≤ x ^ 2 := by positivity
      linarith
    have hy1 : y ≤ 1 := hyx.trans (pow_le_one₀ h0 hx1)
    have hexp : |Real.exp (-y) - (1 - y)| ≤ y ^ 2 := by
      have := Real.abs_exp_sub_one_sub_id_le (x := -y) (by rw [abs_neg, abs_of_nonneg hy0]; exact hy1)
      rw [show Real.exp (-y) - 1 - -y = Real.exp (-y) - (1 - y) by ring] at this
      simpa using this
    have hy2 : y ^ 2 ≤ x ^ 3 := by
      calc y ^ 2 ≤ (x ^ 2) ^ 2 := pow_le_pow_left₀ hy0 hyx 2
        _ = x ^ 3 * x := by ring
        _ ≤ x ^ 3 := mul_le_of_le_one_right (by positivity) hx1
    calc _ ≤ ‖φ p M i (θ n) * cexp (-(I * μ p M i * θ n)) - (1 - (y : ℝ))‖ +
          ‖((1:ℂ) - (y:ℝ)) - ((Real.exp (-y) : ℝ) : ℂ)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ x ^ 3 + x ^ 3 := by
          refine add_le_add he ?_
          rw [show ((1:ℂ) - (y:ℝ)) - ((Real.exp (-y) : ℝ) : ℂ) = ((-(Real.exp (-y) - (1 - y)) : ℝ) : ℂ) by
            push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_neg]
          exact hexp.trans hy2
      _ ≤ _ := by linarith
  refine (sum_le_sum hterm).trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul]; ring


/-- rescaled, truncated integrand -/
noncomputable def G (σ A : ℝ) (k : ℕ → ℕ) (n : ℕ) (t : ℝ) : ℂ :=
  Set.indicator (Set.Ioc (-(A * (σ * (n:ℝ) ^ (3/2 : ℝ)) / n)) (A * (σ * (n:ℝ) ^ (3/2 : ℝ)) / n))
    (fun t : ℝ => F p M n (t / (σ * (n:ℝ) ^ (3/2 : ℝ))) *
      cexp (-(I * k n * (t / (σ * (n:ℝ) ^ (3/2 : ℝ)) : ℝ)))) t

lemma norm_phase (x y : ℝ) : ‖cexp (-(I * (x:ℂ) * (y:ℂ)))‖ = 1 := by
  rw [show -(I * (x:ℂ) * (y:ℂ)) = ((-(x * y) : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

include hp h1 hM hK in
lemma G_tendsto (σ : ℝ) (hσ : 0 < σ)
    (hvar : Tendsto (fun n : ℕ => (∑ i ∈ range n, v p M i) / (n:ℝ) ^ 3) atTop (𝓝 (σ ^ 2)))
    (A : ℝ) (hA : 0 < A) (k : ℕ → ℕ) (B : ℝ)
    (hk : ∀ n, |(k n : ℝ) - ∑ i ∈ range n, μ p M i| ≤ B) (t : ℝ) :
    Tendsto (fun n => G p M σ A k n t) atTop (𝓝 (Real.exp (-(t ^ 2 / 2)) : ℂ)) := by
  have hc := clt p M hp h1 K hK hM σ hσ hvar t
  have hs : Tendsto (fun n : ℕ => σ * (n:ℝ) ^ (3/2:ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).const_mul_atTop hσ
  have hsm : Tendsto (fun n : ℕ => ((k n : ℝ) - ∑ i ∈ range n, μ p M i) *
      (t / (σ * (n:ℝ) ^ (3/2 : ℝ)))) atTop (𝓝 0) := by
    have hz : Tendsto (fun n : ℕ => B * |t| / (σ * (n:ℝ) ^ (3/2:ℝ))) atTop (𝓝 0) := hs.const_div_atTop _
    refine squeeze_zero_norm' ?_ hz
    filter_upwards [hs.eventually_gt_atTop 0] with n hn
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hn, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (hk n) (by positivity)
  have hph : Tendsto (fun n : ℕ => cexp (-(I * (((k n : ℝ) - ∑ i ∈ range n, μ p M i) *
      (t / (σ * (n:ℝ) ^ (3/2 : ℝ))) : ℝ)))) atTop (𝓝 1) := by
    have h := (Complex.continuous_ofReal.tendsto _).comp hsm
    have h2 := ((h.const_mul I).neg).cexp
    simpa using h2
  have hm := hc.mul hph
  rw [mul_one] at hm
  refine hm.congr' ?_
  have hwin : Tendsto (fun n : ℕ => A * (σ * (n:ℝ) ^ (3/2 : ℝ)) / n) atTop atTop := by
    have h := ((tendsto_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop (show 0 < A * σ by positivity)
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    simp only [Function.comp]
    have e1 : (n:ℝ) ^ (3/2:ℝ) = n * (n:ℝ) ^ (1/2:ℝ) := by
      nth_rewrite 2 [← Real.rpow_one (n:ℝ)]
      rw [← Real.rpow_add hn']; norm_num
    rw [e1]; field_simp
  filter_upwards [hwin.eventually_gt_atTop |t|] with n hn
  have hmem : t ∈ Set.Ioc (-(A * (σ * (n:ℝ) ^ (3/2 : ℝ)) / n)) (A * (σ * (n:ℝ) ^ (3/2 : ℝ)) / n) := by
    have := abs_lt.1 hn
    exact ⟨this.1, this.2.le⟩
  unfold G
  rw [Set.indicator_of_mem hmem, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast; ring

include hp h1 hM hK in
lemma G_bound (κ : ℝ) (hκ : 0 < κ) (hv : ∀ i : ℕ, κ * (i:ℝ) ^ 2 ≤ v p M i) (σ : ℝ) (hσ : 0 < σ)
    (A : ℝ) (hA : 0 < A) (k : ℕ → ℕ) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, ‖G p M σ A k n t‖ ≤ Real.exp (-c * t ^ 2) := by
  obtain ⟨c, hc, n₀, h⟩ := F_gauss p M hp h1 K hK hM κ hκ hv A hA
  refine ⟨c / σ ^ 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop n₀, eventually_gt_atTop 0] with n hn hn0 t
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  unfold G
  by_cases hmem : t ∈ Set.Ioc (-(A * (σ * (n:ℝ) ^ (3/2 : ℝ)) / n)) (A * (σ * (n:ℝ) ^ (3/2 : ℝ)) / n)
  · rw [Set.indicator_of_mem hmem, norm_mul]
    have e := norm_phase (k n : ℝ) (t / (σ * (n:ℝ) ^ (3/2 : ℝ)))
    rw [Complex.ofReal_natCast] at e
    rw [e, mul_one]
    have hs0 : 0 < σ * (n:ℝ) ^ (3/2:ℝ) := by positivity
    have ht : |t| ≤ A * (σ * (n:ℝ) ^ (3/2 : ℝ)) / n := abs_le.2 ⟨hmem.1.le, hmem.2⟩
    refine (h n hn _ ?_).trans (le_of_eq ?_)
    · rw [abs_div, abs_of_pos hs0]
      rw [le_div_iff₀ hn'] at ht
      rw [mul_div_assoc', div_le_iff₀ hs0]; linarith
    · congr 1
      have hpow : ((n:ℝ) ^ (3/2 : ℝ)) ^ 2 = (n:ℝ) ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le, ← Real.rpow_natCast]; norm_num
      rw [div_pow, mul_pow, hpow]; field_simp
  · rw [Set.indicator_of_notMem hmem, norm_zero]; positivity

include hp h1 hM hK in
theorem llt (κ : ℝ) (hκ : 0 < κ) (hv : ∀ i : ℕ, κ * (i:ℝ) ^ 2 ≤ v p M i) (σ : ℝ) (hσ : 0 < σ)
    (hvar : Tendsto (fun n : ℕ => (∑ i ∈ range n, v p M i) / (n:ℝ) ^ 3) atTop (𝓝 (σ ^ 2)))
    (A : ℝ) (hA : 0 < A)
    (htail : Tendsto (fun n : ℕ => (n:ℝ) ^ (3/2 : ℝ) * ∫ θ in (A / n)..π, ‖F p M n θ‖) atTop (𝓝 0))
    (m : ℕ → ℝ) (k : ℕ → ℕ) (B : ℝ)
    (hk : ∀ n, |(k n : ℝ) - ∑ i ∈ range n, μ p M i| ≤ B)
    (hlow : ∀ n, (P p M n).coeff (k n) ≤ m n) (hup : ∀ n, ∃ j, m n ≤ (P p M n).coeff j) :
    Tendsto (fun n : ℕ => m n * (σ * (n:ℝ) ^ (3/2 : ℝ))) atTop (𝓝 (Real.sqrt (2 * π) / (2 * π))) := by
  obtain ⟨c, hc, hbd⟩ := G_bound p M hp h1 K hK hM κ hκ hv σ hσ A hA k
  have hlim := G_tendsto p M hp h1 K hK hM σ hσ hvar A hA k B hk
  have hmeas : ∀ n, AEStronglyMeasurable (G p M σ A k n) volume := by
    intro n
    unfold G
    refine AEStronglyMeasurable.indicator ?_ measurableSet_Ioc
    apply Continuous.aestronglyMeasurable
    have := F_cont p M n
    fun_prop
  have hgi : Integrable (fun t : ℝ => Real.exp (-c * t ^ 2)) := integrable_exp_neg_mul_sq hc
  have hgauss : ∫ t : ℝ, Real.exp (-(t ^ 2 / 2)) = Real.sqrt (2 * π) := by
    have := integral_gaussian (1/2)
    rw [show π / (1/2) = 2 * π by ring] at this
    rw [← this]; congr 1; ext t; congr 1; ring
  have I1 : Tendsto (fun n => ∫ t, G p M σ A k n t) atTop (𝓝 ((Real.sqrt (2 * π) : ℝ) : ℂ)) := by
    rw [← hgauss, ← integral_complex_ofReal]
    exact tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hmeas)
      (hbd.mono fun n h => Eventually.of_forall h) hgi (Eventually.of_forall hlim)
  have I2 : Tendsto (fun n => ∫ t, ‖G p M σ A k n t‖) atTop (𝓝 (Real.sqrt (2 * π))) := by
    rw [← hgauss]
    refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun n => (hmeas n).norm)
      (hbd.mono fun n h => Eventually.of_forall fun t => by rw [norm_norm]; exact h t) hgi
      (Eventually.of_forall fun t => ?_)
    have := (hlim t).norm
    rwa [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at this
  have I1r : Tendsto (fun n => (∫ t, G p M σ A k n t).re) atTop (𝓝 (Real.sqrt (2 * π))) := by
    have := (Complex.continuous_re.tendsto _).comp I1
    rw [Complex.ofReal_re] at this
    exact this
  set T : ℕ → ℝ := fun n => ∫ θ in (A / n)..π, ‖F p M n θ‖ with hT
  have hsT : Tendsto (fun n : ℕ => 2 * (σ * (n:ℝ) ^ (3/2 : ℝ)) * T n) atTop (𝓝 0) := by
    have := htail.const_mul (2 * σ)
    rw [mul_zero] at this
    exact this.congr fun n => by ring
  have hlo := (I1r.sub hsT).div_const (2 * π)
  have hhi := (I2.add hsT).div_const (2 * π)
  rw [sub_zero] at hlo
  rw [add_zero] at hhi
  have hAn : ∀ᶠ n : ℕ in atTop, A / n < π := by
    have := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop A
    exact this.eventually (gt_mem_nhds Real.pi_pos)
  have hcF := F_cont p M
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hAn, eventually_gt_atTop 0] with n hn hn0
    have hn' : (0:ℝ) < n := by exact_mod_cast hn0
    set s := σ * (n:ℝ) ^ (3/2 : ℝ) with hs
    have hs0 : 0 < s := by positivity
    set f : ℝ → ℂ := fun θ => F p M n θ * cexp (-(I * k n * θ)) with hf
    have hfc : Continuous f := by have := hcF n; fun_prop
    have hfi : ∀ a b, IntervalIntegrable f volume a b := fun a b => hfc.intervalIntegrable a b
    have hfn : ∀ θ, ‖f θ‖ = ‖F p M n θ‖ := by
      intro θ
      have e := norm_phase (k n : ℝ) θ
      rw [Complex.ofReal_natCast] at e
      rw [hf]; simp only; rw [norm_mul, e, mul_one]
    have hmid : ∫ t, G p M σ A k n t = s * ∫ θ in (-(A / n))..(A / n), f θ := by
      unfold G
      rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (by
        have : 0 ≤ A * s / n := by positivity
        linarith)]
      have := intervalIntegral.integral_comp_div (a := -(A * s / n)) (b := A * s / n) f hs0.ne'
      rw [show -(A * s / n) / s = -(A / n) by field_simp, show A * s / n / s = A / n by field_simp] at this
      rw [Complex.real_smul] at this
      rw [← this]
    have hspl : (2 * π * (P p M n).coeff (k n) : ℂ) =
        (∫ θ in (-π)..(-(A / n)), f θ) + (∫ θ in (-(A / n))..(A / n), f θ) + ∫ θ in (A / n)..π, f θ := by
      rw [← coeff_eq, intervalIntegral.integral_add_adjacent_intervals (hfi _ _) (hfi _ _),
        intervalIntegral.integral_add_adjacent_intervals (hfi _ _) (hfi _ _)]
    have hR : ‖∫ θ in (A / n)..π, f θ‖ ≤ T n := by
      refine (intervalIntegral.norm_integral_le_integral_norm hn.le).trans (le_of_eq ?_)
      exact intervalIntegral.integral_congr fun θ _ => hfn θ
    have hL : ‖∫ θ in (-π)..(-(A / n)), f θ‖ ≤ T n := by
      refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans (le_of_eq ?_)
      rw [hT]
      simp only
      rw [← intervalIntegral.integral_comp_neg]
      exact intervalIntegral.integral_congr fun θ _ => by simp only [hfn, F_neg]
    have hre := congrArg Complex.re hspl
    rw [Complex.add_re, Complex.add_re] at hre
    have e1 : (2 * π * (P p M n).coeff (k n) : ℂ).re = 2 * π * (P p M n).coeff (k n) := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [e1] at hre
    have e2 : (∫ t, G p M σ A k n t).re = s * (∫ θ in (-(A / n))..(A / n), f θ).re := by
      rw [hmid, Complex.re_ofReal_mul]
    have a1 := (abs_le.1 ((Complex.abs_re_le_norm _).trans hR)).1
    have a2 := (abs_le.1 ((Complex.abs_re_le_norm _).trans hL)).1
    rw [div_le_iff₀ (by positivity), e2]
    have hl := hlow n
    have : 2 * π * m n ≥ (∫ θ in (-(A / n))..(A / n), f θ).re - 2 * T n := by
      have := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2 * π by positivity)
      linarith
    nlinarith
  · filter_upwards [hAn, eventually_gt_atTop 0] with n hn hn0
    have hn' : (0:ℝ) < n := by exact_mod_cast hn0
    set s := σ * (n:ℝ) ^ (3/2 : ℝ) with hs
    have hs0 : 0 < s := by positivity
    obtain ⟨j, hj⟩ := hup n
    set g : ℝ → ℝ := fun θ => ‖F p M n θ‖ with hg
    have hgc : Continuous g := (hcF n).norm
    have hgi : ∀ a b, IntervalIntegrable g volume a b := fun a b => hgc.intervalIntegrable a b
    have hmid : ∫ t, ‖G p M σ A k n t‖ = s * ∫ θ in (-(A / n))..(A / n), g θ := by
      have : ∀ t, ‖G p M σ A k n t‖ = Set.indicator (Set.Ioc (-(A * s / n)) (A * s / n))
          (fun t => g (t / s)) t := by
        intro t
        unfold G
        rw [norm_indicator_eq_indicator_norm]
        congr 1
        ext t
        rw [norm_mul]
        have e := norm_phase (k n : ℝ) (t / s)
        rw [Complex.ofReal_natCast] at e
        rw [e, mul_one]
      simp only [this]
      rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (by
        have : 0 ≤ A * s / n := by positivity
        linarith)]
      have := intervalIntegral.integral_comp_div (a := -(A * s / n)) (b := A * s / n) g hs0.ne'
      rw [show -(A * s / n) / s = -(A / n) by field_simp, show A * s / n / s = A / n by field_simp] at this
      rw [smul_eq_mul] at this
      rw [← this]
    have hspl : ∫ θ in (-π)..π, g θ =
        (∫ θ in (-π)..(-(A / n)), g θ) + (∫ θ in (-(A / n))..(A / n), g θ) + ∫ θ in (A / n)..π, g θ := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hgi _ _) (hgi _ _),
        intervalIntegral.integral_add_adjacent_intervals (hgi _ _) (hgi _ _)]
    have hL : ∫ θ in (-π)..(-(A / n)), g θ = T n := by
      rw [hT]
      simp only
      rw [← intervalIntegral.integral_comp_neg]
      exact intervalIntegral.integral_congr fun θ _ => by simp only [hg, F_neg]
    have hco : 2 * π * (P p M n).coeff j ≤ ∫ θ in (-π)..π, g θ := by
      have h := coeff_eq p M n j
      have h2 := intervalIntegral.norm_integral_le_integral_norm
        (f := fun θ : ℝ => F p M n θ * cexp (-(I * j * θ))) (μ := volume) (a := -π) (b := π)
        (by linarith [Real.pi_pos])
      rw [h] at h2
      have e1 : ‖(2 * π * (P p M n).coeff j : ℂ)‖ = |2 * π * (P p M n).coeff j| := by
        rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.norm_real,
          Real.norm_eq_abs]
      rw [e1] at h2
      refine (le_abs_self _).trans (h2.trans (le_of_eq ?_))
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [hg]
      have e := norm_phase (j : ℝ) θ
      rw [Complex.ofReal_natCast] at e
      rw [norm_mul, e, mul_one]
    rw [le_div_iff₀ (by positivity), hmid]
    have hmm : 2 * π * m n ≤ (∫ θ in (-(A / n))..(A / n), g θ) + 2 * T n := by
      have := mul_le_mul_of_nonneg_left hj (show 0 ≤ 2 * π by positivity)
      rw [hspl, hL] at hco
      have : ∫ θ in (A / n)..π, g θ = T n := rfl
      linarith
    nlinarith

end

lemma cesaro (w : ℕ → ℝ) (L : ℝ) (h : Tendsto (fun i : ℕ => w i / ((i:ℝ) + 1) ^ 2) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (∑ i ∈ range n, w i) / (n:ℝ) ^ 3) atTop (𝓝 (L / 3)) := by
  set g : ℕ → ℝ := fun i => ((i:ℝ) + 1) ^ 2 with hg
  have hsum : ∀ n, ∑ i ∈ range n, g i = n * (n + 1) * (2 * n + 1) / 6 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, hg]; push_cast; ring
  have hlim : Tendsto (fun n : ℕ => (∑ i ∈ range n, g i) / (n:ℝ) ^ 3) atTop (𝓝 (1 / 3)) := by
    have hi : Tendsto (fun n : ℕ => 1 / (n:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
    have := (((hi.const_add 1).mul (hi.const_add 2)).div_const 6)
    norm_num at this
    refine Tendsto.congr' ?_ (by norm_num; exact this)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n:ℝ) ≠ 0 := by positivity
    rw [hsum]; field_simp
  have hT : Tendsto (fun n => ∑ i ∈ range n, g i) atTop atTop := by
    refine tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) (fun n => ?_) tendsto_natCast_atTop_atTop
    calc (n:ℝ) = ∑ i ∈ range n, (1:ℝ) := by simp
      _ ≤ _ := sum_le_sum fun i _ => by rw [hg]; simp only; nlinarith [Nat.cast_nonneg (α := ℝ) i]
  have ho : (fun i => w i - L * g i) =o[atTop] g := by
    rw [Asymptotics.isLittleO_iff_tendsto' (Eventually.of_forall fun i hi => by
      rw [hg] at hi; simp only at hi
      have : (0:ℝ) < ((i:ℝ)+1)^2 := by positivity
      linarith)]
    have := h.sub_const L
    rw [sub_self] at this
    refine this.congr fun i => ?_
    have : ((i:ℝ)+1)^2 ≠ 0 := by positivity
    rw [hg]; simp only; field_simp
  have hs := (ho.sum_range (fun i => by rw [hg]; positivity) hT).tendsto_div_nhds_zero
  have := (hs.mul hlim).add (hlim.const_mul L)
  rw [zero_mul, zero_add, mul_one_div] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h1 : (∑ i ∈ range n, g i) ≠ 0 := by rw [hsum]; positivity
  have h2 : (n:ℝ) ≠ 0 := by positivity
  rw [sum_sub_distrib, ← mul_sum]
  field_simp
  ring

lemma v_eq (p : ℕ → ℕ → ℝ) (M : ℕ → ℕ) (h1 : ∀ i, ∑ j ∈ range (M i), p i j = 1) (i : ℕ) :
    v p M i = ∑ j ∈ range (M i), p i j * (j:ℝ) ^ 2 - μ p M i ^ 2 := by
  have e : ∀ j ∈ range (M i), p i j * ((j:ℝ) - μ p M i) ^ 2 =
      p i j * (j:ℝ) ^ 2 - 2 * μ p M i * (p i j * j) + μ p M i ^ 2 * p i j := fun j _ => by ring
  unfold v
  rw [sum_congr rfl e, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, h1]
  change _ - 2 * μ p M i * μ p M i + _ = _
  ring

/-- geometric sums away from zero -/
lemma geom_bd (N : ℕ) (α : ℝ) (h0 : 0 < α) (h1 : α ≤ π) :
    ‖∑ j ∈ range N, cexp (I * j * α)‖ ≤ π / α := by
  have hz : ∀ j : ℕ, cexp (I * j * α) = cexp (I * α) ^ j := by
    intro j; rw [← Complex.exp_nat_mul]; congr 1; ring
  simp only [hz]
  have hg := geom_sum_mul (cexp (I * α)) N
  have hn : ‖cexp (I * α)‖ = 1 := by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hd : 2 * α / π ≤ ‖cexp (I * α) - 1‖ := by
    rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by norm_num)
        (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)))]
    have := Real.mul_le_sin (x := α / 2) (by linarith) (by linarith)
    calc 2 * α / π = 2 * (2 / π * (α / 2)) := by ring
      _ ≤ _ := by linarith
  have hu : ‖cexp (I * α) ^ N - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, hn]; norm_num
  rw [← hg, norm_mul] at hu
  have hp := Real.pi_pos
  rw [le_div_iff₀ h0]
  have h3 : ‖∑ j ∈ range N, cexp (I * α) ^ j‖ * (2 * α / π) ≤ 2 :=
    (mul_le_mul_of_nonneg_left hd (norm_nonneg _)).trans hu
  rw [mul_div_assoc', div_le_iff₀ hp] at h3
  linarith

/-- half of the factors at most one half -/
lemma F_half (p : ℕ → ℕ → ℝ) (M : ℕ → ℕ) (hp : ∀ i j, 0 ≤ p i j)
    (h1 : ∀ i, ∑ j ∈ range (M i), p i j = 1) (n : ℕ) (θ : ℝ)
    (h : ∀ i, n ≤ 2 * (i + 1) → ‖φ p M i θ‖ ≤ 1 / 2) : ‖F p M n θ‖ ≤ (1/2) ^ (n - n / 2) := by
  unfold F
  rw [norm_prod, ← prod_range_mul_prod_Ico _ (Nat.div_le_self n 2)]
  calc _ ≤ 1 * ∏ i ∈ Ico (n/2) n, (1/2 : ℝ) := by
        refine mul_le_mul (prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => φ_le p M hp h1 i θ))
          (prod_le_prod (fun _ _ => norm_nonneg _) fun i hi => h i ?_)
          (prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
        have := (mem_Ico.1 hi).1
        omega
    _ = _ := by rw [one_mul, prod_const, Nat.card_Ico]

lemma half_small : Tendsto (fun n : ℕ => (n:ℝ) ^ (3/2 : ℝ) * (π * (1/2) ^ (n - n / 2))) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2
    (r := Real.sqrt (1/2)) (by
      rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_lt' one_pos]; norm_num)).const_mul π
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have e1 : (n:ℝ) ^ (3/2:ℝ) ≤ (n:ℝ) ^ 2 := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
  have e2 : ((1:ℝ)/2) ^ (n - n/2) ≤ Real.sqrt (1/2) ^ n := by
    have : ((1:ℝ)/2) ^ (n - n/2) = Real.sqrt (1/2) ^ (2 * (n - n/2)) := by
      rw [pow_mul, Real.sq_sqrt (by norm_num)]
    rw [this]
    refine pow_le_pow_of_le_one (Real.sqrt_nonneg _) ?_ (by omega)
    exact Real.sqrt_le_one.2 (by norm_num)
  calc _ ≤ (n:ℝ) ^ 2 * (π * Real.sqrt (1/2) ^ n) := by gcongr
    _ = _ := by ring

/-- Stirling in the form needed -/
lemma stirling : Tendsto (fun n : ℕ => (n.factorial : ℝ) / ((n:ℝ) ^ n / Real.exp n * (n:ℝ) ^ (1/2 : ℝ)))
    atTop (𝓝 (Real.sqrt (2 * π))) := by
  have h := Stirling.factorial_isEquivalent_stirling
  rw [Asymptotics.isEquivalent_iff_tendsto_one] at h
  · have h2 := h.const_mul (Real.sqrt (2 * π))
    rw [mul_one] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    simp only [Pi.div_apply]
    rw [show 2 * (n:ℝ) * π = 2 * π * n by ring, Real.sqrt_mul' (2 * π) hn'.le, div_pow, ← Real.exp_nat_mul, mul_one, Real.sqrt_eq_rpow (n:ℝ)]
    have : Real.sqrt (2 * π) ≠ 0 := by positivity
    have : (n:ℝ) ^ (1/2:ℝ) ≠ 0 := by positivity
    field_simp
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    positivity

lemma rpow_three_half (n : ℕ) (hn : 0 < n) : (n:ℝ) ^ (3/2:ℝ) = n * (n:ℝ) ^ (1/2:ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  nth_rewrite 2 [← Real.rpow_one (n:ℝ)]
  rw [← Real.rpow_add hn']; norm_num

/-- conversion: normalised maxima to the factorial form -/
lemma finish (a : ℕ → ℝ) (σ : ℝ) (hσ : 0 < σ)
    (h : Tendsto (fun n : ℕ => a n / ((n+1).factorial : ℝ) * (σ * (n:ℝ) ^ (3/2 : ℝ))) atTop
      (𝓝 (Real.sqrt (2 * π) / (2 * π)))) :
    Asymptotics.IsEquivalent atTop a (fun n : ℕ => σ⁻¹ * (n:ℝ) ^ n / Real.exp n) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hi : Tendsto (fun n : ℕ => 1 + 1 / (n:ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_one_div_atTop_nhds_zero_nat.const_add 1
    have h2 := (h.mul stirling).mul hi
    have e : Real.sqrt (2 * π) / (2 * π) * Real.sqrt (2 * π) * (1 + 0) = 1 := by
      have : Real.sqrt (2 * π) * Real.sqrt (2 * π) = 2 * π := Real.mul_self_sqrt (by positivity)
      have hp : (2 * π) ≠ 0 := by positivity
      rw [add_zero, mul_one, div_mul_eq_mul_div, this, div_self hp]
    rw [e] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    simp only [Pi.div_apply]
    rw [rpow_three_half n hn, Nat.factorial_succ]
    push_cast
    have h1 : (n.factorial : ℝ) ≠ 0 := by positivity
    have h3 : (n:ℝ) ^ (1/2:ℝ) ≠ 0 := by positivity
    field_simp
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    positivity

lemma floor_close (x : ℝ) (hx : 0 ≤ x) : |((⌊x⌋₊ : ℕ) : ℝ) - x| ≤ 1 := by
  have h1 := Nat.floor_le hx
  have h2 := Nat.lt_floor_add_one x
  rw [abs_le]; constructor <;> linarith


lemma int_le (f : ℝ → ℝ) (hf : Continuous f) (a b c : ℝ) (hab : a ≤ b) (h : ∀ x, a ≤ x → x ≤ b → f x ≤ c) :
    ∫ x in a..b, f x ≤ (b - a) * c := by
  have := intervalIntegral.integral_mono_on hab (hf.intervalIntegrable a b)
    (intervalIntegrable_const (c := c) (μ := volume)) (fun x hx => h x hx.1 hx.2)
  rwa [intervalIntegral.integral_const, smul_eq_mul] at this

lemma tail_of_half (p : ℕ → ℕ → ℝ) (M : ℕ → ℕ) (A : ℝ) (hA : 0 < A)
    (h : ∀ᶠ n : ℕ in atTop, ∀ θ, A / n ≤ θ → θ ≤ π → ‖F p M n θ‖ ≤ (1/2) ^ (n - n / 2)) :
    Tendsto (fun n : ℕ => (n:ℝ) ^ (3/2 : ℝ) * ∫ θ in (A / n)..π, ‖F p M n θ‖) atTop (𝓝 0) := by
  have hAn : ∀ᶠ n : ℕ in atTop, A / n < π :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop A).eventually (gt_mem_nhds Real.pi_pos)
  refine squeeze_zero' ?_ ?_ half_small
  · filter_upwards [hAn] with n hn
    refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hn.le fun _ _ => norm_nonneg _)
  · filter_upwards [hAn, h] with n hn hb
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (int_le _ (F_cont p M n).norm _ _ _ hn.le hb).trans ?_
    have : 0 ≤ A / n := by positivity
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

lemma P_nonneg (p : ℕ → ℕ → ℝ) (M : ℕ → ℕ) (hp : ∀ i j, 0 ≤ p i j) (n k : ℕ) :
    0 ≤ (P p M n).coeff k := by
  induction n generalizing k with
  | zero => simp only [P, range_zero, prod_empty, Polynomial.coeff_one]; split_ifs <;> norm_num
  | succ n ih =>
    have e : P p M (n+1) = P p M n * ∑ j ∈ range (M n), Polynomial.C (p n j) * Polynomial.X ^ j :=
      prod_range_succ _ _
    rw [e, Polynomial.coeff_mul]
    refine sum_nonneg fun x _ => mul_nonneg (ih _) ?_
    rw [Polynomial.finsetSum_coeff]
    refine sum_nonneg fun j _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs
    · exact hp _ _
    · exact le_rfl

end LLT

namespace Odds

open Filter Finset Complex LLT
open scoped Topology Real

noncomputable def p (i j : ℕ) : ℝ := if j = 0 ∨ j % 2 = 1 then 1 / ((i:ℝ) + 2) else 0
def M (i : ℕ) : ℕ := 2 * (i + 1)

lemma hp (i j : ℕ) : 0 ≤ p i j := by unfold p; split_ifs <;> positivity

/-- sums against the weights -/
lemma pull {E : Type*} [AddCommGroup E] [Module ℝ E] (i N : ℕ) (f : ℕ → E) :
    ∑ j ∈ range (2 * (N+1)), p i j • f j =
    (1 / ((i:ℝ) + 2)) • (f 0 + ∑ k ∈ range (N+1), f (2 * k + 1)) := by
  induction N with
  | zero =>
    simp [sum_range_succ, p]
  | succ N ih =>
    rw [show 2 * (N + 1 + 1) = 2 * (N+1) + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ _ (N+1)]
    have e1 : p i (2 * (N+1)) = 0 := by unfold p; rw [if_neg (by omega)]
    have e2 : p i (2 * (N+1) + 1) = 1 / ((i:ℝ) + 2) := by unfold p; rw [if_pos (by omega)]
    rw [e1, e2, zero_smul, add_zero, ← smul_add, add_assoc]

lemma pullR (i : ℕ) (f : ℕ → ℝ) : ∑ j ∈ range (M i), p i j * f j =
    (1 / ((i:ℝ) + 2)) * (f 0 + ∑ k ∈ range (i+1), f (2 * k + 1)) := pull i i f

lemma o1 (N : ℕ) : ∑ k ∈ range N, (((2 * k + 1 : ℕ)) : ℝ) = (N:ℝ) ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih]; push_cast; ring
lemma o2 (N : ℕ) : ∑ k ∈ range N, (((2 * k + 1 : ℕ)) : ℝ) ^ 2 = (N:ℝ) * (4 * (N:ℝ) ^ 2 - 1) / 3 := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih]; push_cast; ring

lemma h1 (i : ℕ) : ∑ j ∈ range (M i), p i j = 1 := by
  have := pullR i (fun _ => 1)
  simp only [mul_one] at this
  rw [this, sum_const, card_range, nsmul_eq_mul]
  push_cast
  have a2 : (i:ℝ) + 2 ≠ 0 := by positivity
  field_simp; ring
lemma hM (i j : ℕ) (hj : j ∈ range (M i)) : (j:ℝ) ≤ 2 * ((i:ℝ) + 1) := by
  have : j ≤ 2 * (i + 1) := by simp only [M, mem_range] at hj; omega
  exact_mod_cast this

lemma mu (i : ℕ) : μ p M i = ((i:ℝ) + 1) ^ 2 / (i + 2) := by
  unfold μ
  rw [pullR, o1]
  push_cast
  have a2 : (i:ℝ) + 2 ≠ 0 := by positivity
  field_simp; ring
lemma var (i : ℕ) : v p M i =
    ((i:ℝ) + 1) * (((i:ℝ) + 1) ^ 3 + 4 * ((i:ℝ) + 1) ^ 2 - ((i:ℝ) + 1) - 1) / (3 * ((i:ℝ) + 2) ^ 2) := by
  rw [v_eq p M h1, mu, pullR, o2]
  push_cast
  have a2 : (i:ℝ) + 2 ≠ 0 := by positivity
  field_simp; ring

lemma hvar : Tendsto (fun n : ℕ => (∑ i ∈ range n, v p M i) / (n:ℝ) ^ 3) atTop
    (𝓝 ((1 / 3 : ℝ) ^ 2)) := by
  rw [show ((1:ℝ) / 3) ^ 2 = (1/3) / 3 by norm_num]
  apply cesaro
  have hi : Tendsto (fun i : ℕ => 1 / ((i:ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hn := ((hi.const_mul 4).const_add 1).sub (((hi.mul hi)).add ((hi.mul hi).mul hi))
  have hd := ((hi.const_add 1).pow 2).const_mul 3
  have h := hn.div hd (by norm_num)
  norm_num at h
  refine Tendsto.congr ?_ (by norm_num; exact h)
  intro i
  simp only [Pi.div_apply]
  rw [var]
  have : (i:ℝ) + 1 ≠ 0 := by positivity
  have : (i:ℝ) + 2 ≠ 0 := by positivity
  have e : (1 + ((i:ℝ) + 1)⁻¹) = ((i:ℝ) + 2) / (i + 1) := by field_simp; ring
  rw [e]
  field_simp
  ring

/-- the sum of the odd exponentials -/
noncomputable def Z (m : ℕ) (θ : ℝ) : ℂ := ∑ k ∈ range m, cexp (I * ((2 * k + 1 : ℕ) : ℂ) * θ)

lemma phi (i : ℕ) (θ : ℝ) : φ p M i θ = ((1 / ((i:ℝ) + 2) : ℝ) : ℂ) * (1 + Z (i+1) θ) := by
  have := pull i i (fun j => cexp (I * (j:ℂ) * θ))
  simp only [Complex.real_smul] at this
  unfold φ M
  rw [this]
  unfold Z
  simp

lemma Z_small (m : ℕ) (θ : ℝ) (h0 : 0 < θ) (hpi : θ ≤ π / 2) : ‖Z m θ‖ ≤ π / (2 * θ) := by
  have e : Z m θ = cexp (I * θ) * ∑ k ∈ range m, cexp (I * k * ((2 * θ : ℝ) : ℂ)) := by
    unfold Z; rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [e, norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact geom_bd m (2 * θ) (by linarith) (by linarith)

lemma Z_refl (m : ℕ) (s : ℝ) : Z m (π - s) = -(starRingEnd ℂ) (Z m s) := by
  unfold Z
  rw [map_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← Complex.exp_conj]
  have e : I * ((2 * k + 1 : ℕ) : ℂ) * ((π - s : ℝ) : ℂ) =
      (starRingEnd ℂ) (I * ((2 * k + 1 : ℕ) : ℂ) * s) + (π * I + k * (2 * π * I)) := by
    rw [map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_natCast]
    push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I,
    show (k:ℂ) * (2 * π * I) = (k:ℂ) * (2 * π * I) from rfl, Complex.exp_nat_mul_two_pi_mul_I]
  ring

lemma Z_bd (m : ℕ) (θ δ : ℝ) (hδ : 0 < δ) (h0 : δ ≤ θ) (hpi : θ ≤ π - δ) : ‖Z m θ‖ ≤ π / (2 * δ) := by
  have hp := Real.pi_pos
  rcases le_total θ (π / 2) with h | h
  · exact (Z_small m θ (by linarith) h).trans (by gcongr)
  · have e : Z m θ = -(starRingEnd ℂ) (Z m (π - θ)) := by rw [← Z_refl]; congr 1; ring
    rw [e, norm_neg, Complex.norm_conj]
    exact (Z_small m (π - θ) (by linarith) (by linarith)).trans (by gcongr; linarith)

lemma near_pi (i : ℕ) (s : ℝ) (h0 : 0 ≤ s) (hs : 2 * ((i:ℝ) + 1) * s ≤ 1) :
    ‖φ p M i (π - s)‖ ≤ ((i:ℝ) + 1) / (i + 2) := by
  rw [phi, Z_refl, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← sub_eq_add_neg]
  have hre : ((i:ℝ) + 1) / 2 ≤ (Z (i+1) s).re := by
    unfold Z
    rw [Complex.re_sum]
    calc ((i:ℝ) + 1) / 2 = ∑ k ∈ range (i+1), (1/2 : ℝ) := by
          rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ _ := sum_le_sum fun k hk => by
          rw [show I * ((2 * k + 1 : ℕ) : ℂ) * (s:ℂ) = (((2 * k + 1 : ℕ) * s : ℝ) : ℂ) * I by push_cast; ring,
            Complex.exp_ofReal_mul_I_re]
          have hk' : ((2 * k + 1 : ℕ) : ℝ) ≤ 2 * ((i:ℝ) + 1) := by
            have := mem_range.1 hk
            have : 2 * k + 1 ≤ 2 * (i + 1) := by omega
            exact_mod_cast this
          set x := ((2 * k + 1 : ℕ) : ℝ) * s with hx
          have hx0 : 0 ≤ x := by positivity
          have hx1 : x ≤ 1 := (mul_le_mul_of_nonneg_right hk' h0).trans hs
          have := Real.one_sub_sq_div_two_le_cos (x := x)
          nlinarith
  have hn : ‖Z (i+1) s‖ ≤ (i:ℝ) + 1 := by
    unfold Z
    refine (norm_sum_le _ _).trans ?_
    have : ∀ k ∈ range (i+1), ‖cexp (I * ((2 * k + 1 : ℕ) : ℂ) * s)‖ ≤ 1 := by
      intro k _
      rw [show I * ((2 * k + 1 : ℕ) : ℂ) * (s:ℂ) = (((2 * k + 1 : ℕ) * s : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    refine (sum_le_sum this).trans ?_
    simp
  have hsq : ‖1 - (starRingEnd ℂ) (Z (i+1) s)‖ ^ 2 ≤ ((i:ℝ) + 1) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have h2 : ‖Z (i+1) s‖ ^ 2 ≤ ((i:ℝ) + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    rw [Complex.sq_norm, Complex.normSq_apply] at h2
    simp only [Complex.sub_re, Complex.one_re, Complex.conj_re, Complex.sub_im, Complex.one_im, Complex.conj_im]
    have : (0:ℝ) ≤ i := by positivity
    nlinarith
  have := (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).1 hsq
  calc _ ≤ 1 / ((i:ℝ) + 2) * ((i:ℝ) + 1) := mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

lemma htail : Tendsto (fun n : ℕ => (n:ℝ) ^ (3/2 : ℝ) * ∫ θ in ((4 * π) / n)..π, ‖F p M n θ‖)
    atTop (𝓝 0) := by
  have hp0 := Real.pi_pos
  have hA : (0:ℝ) < 4 * π := by positivity
  have hAn : ∀ᶠ n : ℕ in atTop, 4 * π / n < π / 2 :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (4 * π)).eventually
      (gt_mem_nhds (by positivity))
  have hsmall : Tendsto (fun n : ℕ => (4 * π) * (16 * π) * (n:ℝ) ^ (-(1/2) : ℝ)) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/2 by norm_num)).comp tendsto_natCast_atTop_atTop
    simpa using this.const_mul ((4 * π) * (16 * π))
  have hs := half_small.add hsmall
  rw [add_zero] at hs
  refine squeeze_zero' ?_ ?_ hs
  · filter_upwards [hAn] with n hn
    exact mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg (by linarith) fun _ _ => norm_nonneg _)
  · filter_upwards [hAn, eventually_ge_atTop 8] with n hn hn8
    have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hn8' : (8:ℝ) ≤ n := by exact_mod_cast hn8
    set δ := 4 * π / n with hδ
    have hδ0 : 0 < δ := by positivity
    have hc := (F_cont p M n).norm
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable δ (π - δ))
      (hc.intervalIntegrable (π - δ) π), mul_add]
    refine add_le_add ?_ ?_
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (int_le _ hc δ (π - δ) ((1/2) ^ (n - n/2)) (by linarith) ?_).trans ?_
      · intro θ h0 h2
        refine F_half p M hp h1 n θ fun i hi => ?_
        have hi' : (n:ℝ) ≤ 2 * ((i:ℝ) + 1) := by exact_mod_cast hi
        rw [phi, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hz := Z_bd (i+1) θ δ hδ0 h0 h2
        have e : π / (2 * δ) = n / 8 := by rw [hδ]; field_simp; norm_num
        rw [e] at hz
        have : ‖(1:ℂ) + Z (i+1) θ‖ ≤ ((i:ℝ) + 2) / 2 := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_one]
          linarith
        calc _ ≤ 1 / ((i:ℝ) + 2) * (((i:ℝ) + 2) / 2) := mul_le_mul_of_nonneg_left this (by positivity)
          _ = 1 / 2 := by field_simp
      · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · have hb : ∫ θ in (π - δ)..π, ‖F p M n θ‖ ≤ (π - (π - δ)) * (16 * π / n) := by
        refine int_le _ hc _ _ _ (by linarith) ?_
        intro θ h0 h2
        set N := ⌊(n:ℝ) / (8 * π)⌋₊ with hN
        have hN1 : (N:ℝ) ≤ n / (8 * π) := Nat.floor_le (by positivity)
        have hN2 : (n:ℝ) / (8 * π) < N + 1 := Nat.lt_floor_add_one _
        have hNn : N ≤ n := by
          have : (N:ℝ) ≤ n := hN1.trans (div_le_self hn'.le (by linarith [Real.pi_gt_three]))
          exact_mod_cast this
        refine (F_le_sub p M hp h1 n N hNn θ).trans ?_
        have hfac : ∀ i ∈ range N, ‖φ p M i θ‖ ≤ ((i:ℝ) + 1) / (i + 2) := by
          intro i hi
          have hi1 : (i:ℝ) + 1 ≤ N := by exact_mod_cast mem_range.1 hi
          have := near_pi i (π - θ) (by linarith) ?_
          · rwa [sub_sub_cancel] at this
          · have hsδ : π - θ ≤ δ := by linarith
            calc 2 * ((i:ℝ) + 1) * (π - θ) ≤ 2 * (n / (8 * π)) * δ :=
                  mul_le_mul (by linarith) hsδ (by linarith) (by positivity)
              _ = 1 := by rw [hδ]; field_simp; norm_num
        refine (prod_le_prod (fun _ _ => norm_nonneg _) hfac).trans ?_
        have hpr : ∀ N : ℕ, ∏ i ∈ range N, ((i:ℝ) + 1) / (i + 2) = 1 / ((N:ℝ) + 1) := by
          intro N
          induction N with
          | zero => simp
          | succ N ih =>
            rw [prod_range_succ, ih]; push_cast
            have : (N:ℝ) + 1 ≠ 0 := by positivity
            have : (N:ℝ) + 2 ≠ 0 := by positivity
            field_simp; ring
        rw [hpr, div_le_div_iff₀ (by positivity) hn']
        rw [div_lt_iff₀ (by positivity)] at hN2
        nlinarith
      calc _ ≤ (n:ℝ) ^ (3/2:ℝ) * ((π - (π - δ)) * (16 * π / n)) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ = _ := by
            have e1 : (n:ℝ) ^ (3/2:ℝ) = (n:ℝ) ^ 2 * (n:ℝ) ^ (-(1/2):ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_add hn']; norm_num
            rw [e1, hδ, sub_sub_cancel]
            field_simp

open OMA.S_oeis_a039831

lemma coef (n k : ℕ) : ((prod n).coeff k : ℝ) = (n+1).factorial * (P p M n).coeff k := by
  have h : (prod n).map (Nat.castRingHom ℝ) = Polynomial.C ((n+1).factorial : ℝ) * P p M n := by
    induction n with
    | zero => simp [prod, P]
    | succ n ih =>
      have e : P p M (n+1) = P p M n * ∑ j ∈ range (M n), Polynomial.C (p n j) * Polynomial.X ^ j :=
        prod_range_succ _ _
      have e' : prod (n+1) = prod n * factor (n+1) := by
        unfold prod; rw [prod_Icc_succ_top (by omega)]
      have hs : (factor (n+1)).map (Nat.castRingHom ℝ) = Polynomial.C ((n:ℝ) + 2) *
            ∑ j ∈ range (M n), Polynomial.C (p n j) * Polynomial.X ^ j := by
        have := pull n n (fun j => (Polynomial.X : Polynomial ℝ) ^ j)
        simp only [Polynomial.smul_eq_C_mul] at this
        unfold M
        rw [this, ← mul_assoc, ← Polynomial.C_mul, mul_one_div_cancel (by positivity)]
        unfold factor
        simp [Polynomial.map_sum]
      rw [e', Polynomial.map_mul, ih, hs, e, Nat.factorial_succ (n+1)]
      rw [show (((n+1+1) * (n+1).factorial : ℕ) : ℝ) = ((n+1).factorial : ℝ) * ((n:ℝ) + 2) by
        push_cast; ring, Polynomial.C_mul]
      ring
  have := congrArg (fun q => Polynomial.coeff q k) h
  simpa [Polynomial.coeff_map, Polynomial.coeff_C_mul] using this

noncomputable def k (n : ℕ) : ℕ := ⌊∑ i ∈ range n, μ p M i⌋₊

lemma hk (n : ℕ) : |(k n : ℝ) - ∑ i ∈ range n, μ p M i| ≤ 1 :=
  floor_close _ (sum_nonneg fun i _ => by rw [mu]; positivity)

lemma hlow (n : ℕ) : (P p M n).coeff (k n) ≤ (a n : ℝ) / ((n+1).factorial : ℝ) := by
  rw [le_div_iff₀ (by positivity), mul_comm, ← coef]
  by_cases h : k n ∈ range ((prod n).natDegree + 1)
  · exact_mod_cast le_sup (f := (prod n).coeff) h
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using h)]; simp

lemma hup (n : ℕ) : ∃ j, (a n : ℝ) / ((n+1).factorial : ℝ) ≤ (P p M n).coeff j := by
  obtain ⟨j, _, hj⟩ := exists_mem_eq_sup (range ((prod n).natDegree + 1)) (by simp) (prod n).coeff
  refine ⟨j, ?_⟩
  rw [div_le_iff₀ (by positivity), mul_comm, ← coef]
  unfold a; rw [hj]

end Odds

open Odds in
theorem OMA.solution : type_of% @OMA.S_oeis_a039831.main := by
  have h := LLT.llt p M hp h1 2 (by norm_num) hM (1/12) (by norm_num)
    (fun i => by
      rw [var, le_div_iff₀ (by positivity)]
      have : (0:ℝ) ≤ i := by positivity
      have h2 : (0:ℝ) ≤ (i:ℝ)^2 := by positivity
      have h3 : (0:ℝ) ≤ (i:ℝ)^3 := by positivity
      have h4 : (0:ℝ) ≤ (i:ℝ)^4 := by positivity
      nlinarith) (1/3) (by norm_num) hvar (4 * Real.pi) (by positivity) htail
    (fun n => (OMA.S_oeis_a039831.a n : ℝ) / ((n+1).factorial : ℝ)) k 1 hk hlow hup
  have h2 := LLT.finish _ (1/3) (by norm_num) h
  norm_num at h2
  exact h2
