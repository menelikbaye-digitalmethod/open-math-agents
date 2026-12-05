import OMAStatements.S_oeis_a158465
import Mathlib

/-!
# Signed power sums equal to zero (Andrica-Ionascu)

The number of signs is 2 ^ n / pi times the integral over [-pi/2, pi/2] of the product of
cos (k ^ m t).  The central arc gives the Gaussian main term; on the rest the sum of
sin (k ^ m t) ^ 2 is at least c n, by taking m-th differences with a step adapted to
the distance of m! t from the multiples of pi.
-/

open Finset Filter Topology MeasureTheory intervalIntegral
open scoped Real

namespace SgnPow

/-! ### the counting integral -/

lemma int_cos (S : ℤ) (hS : Even S) : ∫ θ in (-(π/2))..(π/2), Real.cos (S * θ) = if S = 0 then π else 0 := by
  split_ifs with h
  · subst h; simp
  · have hS0 : (S:ℝ) ≠ 0 := by exact_mod_cast h
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hS0, integral_cos]
    obtain ⟨r, hr⟩ := hS
    have e1 : (S:ℝ) * (π/2) = (r:ℝ) * π := by rw [hr]; push_cast; ring
    have e2 : (S:ℝ) * (-(π/2)) = ((-r : ℤ):ℝ) * π := by rw [hr]; push_cast; ring
    rw [e1, e2, Real.sin_int_mul_pi, Real.sin_int_mul_pi]; simp

/-- The sign choices. -/
def sgn (n : ℕ) : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n => ({1, -1} : Finset ℤ)

lemma sum_cos (n : ℕ) (x : Fin n → ℝ) : ∑ ε ∈ sgn n, Real.cos (∑ i, (ε i : ℝ) * x i) = 2 ^ n * ∏ i, Real.cos (x i) := by
  have h := Finset.prod_univ_sum (fun _ : Fin n => ({1, -1} : Finset ℤ)) (fun i e => Complex.exp ((((e:ℝ) * x i : ℝ) : ℂ) * Complex.I))
  have h1 : ∀ i : Fin n, ∑ e ∈ ({1, -1} : Finset ℤ), Complex.exp ((((e:ℝ) * x i : ℝ) : ℂ) * Complex.I) = ((2 * Real.cos (x i) : ℝ) : ℂ) := by
    intro i
    rw [sum_pair (by norm_num)]
    push_cast
    rw [Complex.two_cos]
    simp [neg_mul]
  rw [prod_congr rfl fun i _ => h1 i, ← Complex.ofReal_prod] at h
  have h2 := congrArg Complex.re h
  rw [Complex.ofReal_re, Complex.re_sum, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] at h2
  rw [h2]
  refine sum_congr rfl fun ε _ => ?_
  rw [← Complex.exp_sum, ← sum_mul, ← Complex.ofReal_sum, Complex.exp_ofReal_mul_I_re]

noncomputable def PP (m n : ℕ) (θ : ℝ) : ℝ := ∏ k ∈ Icc 1 n, Real.cos ((k:ℝ) ^ m * θ)

lemma PP_cont (m n : ℕ) : Continuous (PP m n) := by unfold PP; fun_prop

lemma icc_sum {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) : ∑ k ∈ Icc 1 n, f k = ∑ i : Fin n, f ((i:ℕ) + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => f (i + 1)) n, range_eq_Ico, sum_Ico_add' f 0 n 1]
  refine sum_congr ?_ fun _ _ => rfl
  ext k; simp only [mem_Icc, mem_Ico]; omega

lemma icc_prod {M : Type*} [CommMonoid M] (f : ℕ → M) (n : ℕ) : ∏ k ∈ Icc 1 n, f k = ∏ i : Fin n, f ((i:ℕ) + 1) := by
  rw [Fin.prod_univ_eq_prod_range (fun i => f (i + 1)) n, range_eq_Ico, prod_Ico_add' f 0 n 1]
  refine prod_congr ?_ fun _ _ => rfl
  ext k; simp only [mem_Icc, mem_Ico]; omega

lemma count_eq (m n : ℕ) (hev : Even (∑ k ∈ Icc 1 n, (k:ℤ) ^ m)) :
    (((sgn n).filter (fun ε => ∑ i : Fin n, ε i * ((i : ℤ) + 1) ^ m = 0)).card : ℝ) * π = 2 ^ n * ∫ θ in (-(π/2))..(π/2), PP m n θ := by
  have hpar : ∀ ε ∈ sgn n, Even (∑ i : Fin n, ε i * ((i : ℤ) + 1) ^ m) := by
    intro ε hε
    rw [icc_sum] at hev
    have e2 : ∑ i : Fin n, ε i * ((i : ℤ) + 1) ^ m = ∑ i : Fin n, (((i:ℕ) + 1 : ℕ) : ℤ) ^ m + ∑ i : Fin n, (ε i - 1) * ((i : ℤ) + 1) ^ m := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      push_cast; ring
    rw [e2]
    refine hev.add (even_iff_two_dvd.2 (dvd_sum fun i _ => ?_))
    have := Fintype.mem_piFinset.1 hε i
    simp only [mem_insert, mem_singleton] at this
    rcases this with h | h <;> rw [h]
    · simp
    · exact ⟨-((i : ℤ) + 1) ^ m, by ring⟩
  have h1 : 2 ^ n * ∫ θ in (-(π/2))..(π/2), PP m n θ = ∫ θ in (-(π/2))..(π/2), ∑ ε ∈ sgn n, Real.cos (((∑ i : Fin n, ε i * ((i : ℤ) + 1) ^ m : ℤ) : ℝ) * θ) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext θ
    unfold PP
    rw [icc_prod, ← sum_cos n (fun i => (((i:ℕ) + 1 : ℕ) : ℝ) ^ m * θ)]
    refine sum_congr rfl fun ε _ => ?_
    congr 1
    push_cast
    rw [sum_mul]
    exact sum_congr rfl fun i _ => by ring
  rw [h1, intervalIntegral.integral_finsetSum (fun ε _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
  rw [sum_congr rfl fun ε hε => int_cos _ (hpar ε hε), ← sum_filter, sum_const, nsmul_eq_mul]

/-! ### minor arcs -/

lemma abs_sin_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) : |Real.sin (∑ i ∈ s, f i)| ≤ ∑ i ∈ s, |Real.sin (f i)| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, Real.sin_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    · rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans ih

lemma abs_sin_nat (j : ℕ) (x : ℝ) : |Real.sin (j * x)| ≤ j * |Real.sin x| := by
  have := abs_sin_sum (range j) (fun _ => x)
  simpa using this

lemma abs_sin_int (j : ℤ) (x : ℝ) : |Real.sin (j * x)| ≤ |(j:ℝ)| * |Real.sin x| := by
  rcases Int.eq_nat_or_neg j with ⟨r, rfl | rfl⟩
  · simpa using abs_sin_nat r x
  · have := abs_sin_nat r x
    push_cast
    rw [neg_mul, Real.sin_neg, abs_neg, abs_neg, Nat.abs_cast]; exact this

/-- The m-th difference of k ^ m. -/
lemma diff_pow (m : ℕ) (k h : ℝ) (hh : h ≠ 0) : ∑ i ∈ range (m + 1), (((-1 : ℤ) ^ (m - i) * (m.choose i : ℤ) : ℤ) : ℝ) * (k + i * h) ^ m = m.factorial * h ^ m := by
  have h1 := congrFun (fwdDiff_iter_eq_factorial (R := ℝ) (n := m)) (k / h)
  rw [fwdDiff_iter_eq_sum_shift] at h1
  simp only [zsmul_eq_mul, nsmul_eq_mul, mul_one] at h1
  have h2 : ∑ i ∈ range (m + 1), (((-1 : ℤ) ^ (m - i) * (m.choose i : ℤ) : ℤ) : ℝ) * (k / h + i) ^ m = m.factorial := by
    rw [h1]; simp
  rw [← h2, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc, ← mul_pow]
  congr 2
  field_simp

noncomputable def EE (m n : ℕ) (θ : ℝ) : ℝ := ∑ k ∈ Icc 1 n, Real.sin ((k:ℝ) ^ m * θ) ^ 2

lemma diff_ineq (m k h : ℕ) (hh : 1 ≤ h) (θ : ℝ) :
    Real.sin (m.factorial * (h:ℝ) ^ m * θ) ^ 2 ≤ 4 ^ m * ∑ i ∈ range (m + 1), Real.sin (((k + i * h : ℕ) : ℝ) ^ m * θ) ^ 2 := by
  have hh0 : (h:ℝ) ≠ 0 := by positivity
  have e : m.factorial * (h:ℝ) ^ m * θ = ∑ i ∈ range (m + 1), (((-1 : ℤ) ^ (m - i) * (m.choose i : ℤ) : ℤ) : ℝ) * ((((k + i * h : ℕ) : ℝ) ^ m * θ)) := by
    rw [← diff_pow m k h hh0, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    push_cast; ring
  have h1 : |Real.sin (m.factorial * (h:ℝ) ^ m * θ)| ≤ ∑ i ∈ range (m + 1), (m.choose i : ℝ) * |Real.sin (((k + i * h : ℕ) : ℝ) ^ m * θ)| := by
    rw [e]
    refine (abs_sin_sum _ _).trans (sum_le_sum fun i _ => ?_)
    refine (abs_sin_int _ _).trans (le_of_eq ?_)
    congr 1
    push_cast
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
  set M := Finset.sup' (range (m + 1)) ⟨0, by simp⟩ (fun i => |Real.sin (((k + i * h : ℕ) : ℝ) ^ m * θ)|) with hM
  have hMi : ∀ i ∈ range (m + 1), |Real.sin (((k + i * h : ℕ) : ℝ) ^ m * θ)| ≤ M := fun i hi => Finset.le_sup' (fun i : ℕ => |Real.sin (((k + i * h : ℕ) : ℝ) ^ m * θ)|) hi
  have h2 : |Real.sin (m.factorial * (h:ℝ) ^ m * θ)| ≤ 2 ^ m * M := by
    refine h1.trans ?_
    calc _ ≤ ∑ i ∈ range (m + 1), (m.choose i : ℝ) * M := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hMi i hi) (by positivity)
      _ = 2 ^ m * M := by rw [← sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose m
  obtain ⟨j, hj, hjM⟩ := Finset.exists_mem_eq_sup' (⟨0, by simp⟩ : (range (m + 1)).Nonempty) (fun i : ℕ => |Real.sin (((k + i * h : ℕ) : ℝ) ^ m * θ)|)
  have h3 : M ^ 2 ≤ ∑ i ∈ range (m + 1), Real.sin (((k + i * h : ℕ) : ℝ) ^ m * θ) ^ 2 := by
    rw [hM, hjM, sq_abs]
    exact single_le_sum (f := fun i : ℕ => Real.sin (((k + i * h : ℕ) : ℝ) ^ m * θ) ^ 2) (fun _ _ => sq_nonneg _) hj
  calc Real.sin (m.factorial * (h:ℝ) ^ m * θ) ^ 2 = |Real.sin (m.factorial * (h:ℝ) ^ m * θ)| ^ 2 := (sq_abs _).symm
    _ ≤ (2 ^ m * M) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    _ = 4 ^ m * M ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

lemma EE_lower (m n h : ℕ) (hh : 1 ≤ h) (hn : 2 * m * h ≤ n) (θ : ℝ) :
    (n / 2 : ℝ) * Real.sin (m.factorial * (h:ℝ) ^ m * θ) ^ 2 ≤ 4 ^ m * (m + 1) * EE m n θ := by
  have h1 : ∀ i ∈ range (m + 1), ∑ k ∈ Icc 1 (n - m * h), Real.sin (((k + i * h : ℕ) : ℝ) ^ m * θ) ^ 2 ≤ EE m n θ := by
    intro i hi
    rw [mem_range] at hi
    have hih : i * h ≤ m * h := Nat.mul_le_mul_right _ (by omega)
    have hmh : 2 * (m * h) ≤ n := by rw [← mul_assoc]; exact hn
    unfold EE
    rw [← sum_image (f := fun k : ℕ => Real.sin ((k:ℝ) ^ m * θ) ^ 2) (g := fun k => k + i * h) (s := Icc 1 (n - m * h)) (by intro a _ b _ hab; simpa using hab)]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
    intro k hk
    rw [mem_image] at hk
    obtain ⟨a, ha, rfl⟩ := hk
    rw [mem_Icc] at ha ⊢
    omega
  have hmh : 2 * (m * h) ≤ n := by rw [← mul_assoc]; exact hn
  have h2 : ((n - m * h : ℕ) : ℝ) * Real.sin (m.factorial * (h:ℝ) ^ m * θ) ^ 2 ≤ 4 ^ m * (m + 1) * EE m n θ := by
    calc _ = ∑ k ∈ Icc 1 (n - m * h), Real.sin (m.factorial * (h:ℝ) ^ m * θ) ^ 2 := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
      _ ≤ ∑ k ∈ Icc 1 (n - m * h), 4 ^ m * ∑ i ∈ range (m + 1), Real.sin (((k + i * h : ℕ) : ℝ) ^ m * θ) ^ 2 := sum_le_sum fun k _ => diff_ineq m k h hh θ
      _ = 4 ^ m * ∑ i ∈ range (m + 1), ∑ k ∈ Icc 1 (n - m * h), Real.sin (((k + i * h : ℕ) : ℝ) ^ m * θ) ^ 2 := by rw [← mul_sum, sum_comm]
      _ ≤ 4 ^ m * ∑ i ∈ range (m + 1), EE m n θ := mul_le_mul_of_nonneg_left (sum_le_sum h1) (by positivity)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) h2
  have : (n:ℝ) ≤ 2 * ((n - m * h : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * (n - m * h))
  linarith

lemma sin_lower (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ π/2) : 2 / π * x ≤ |Real.sin x| := by
  rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]))]
  exact Real.mul_le_sin h0 h1

/-- A good step: the m-th difference is far from the zeros of sin. -/
lemma good_step (m n : ℕ) (hm : 1 ≤ m) (hn : 4 * m ≤ n) (b β : ℝ) (hb : 0 < b) (hb1 : b ≤ 1) (hβ : b / (n:ℝ) ^ m ≤ |β|) (hβ2 : |β| ≤ π/2) :
    ∃ h : ℕ, 1 ≤ h ∧ 2 * m * h ≤ n ∧ 2 / π * (b / (4 * m : ℝ) ^ m) ≤ |Real.sin ((h:ℝ) ^ m * β)| := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hmr : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hβ0 : 0 < |β| := lt_of_lt_of_le (by positivity) hβ
  set H := n / (2 * m) with hH
  have hH1 : 1 ≤ H := by rw [hH, Nat.le_div_iff_mul_le (by omega)]; omega
  have hH2 : 2 * m * H ≤ n := Nat.mul_div_le n (2 * m)
  have hH4 : (n:ℝ) ≤ 4 * m * H := by
    have := Nat.lt_div_mul_add (a := n) (b := 2 * m) (by omega)
    have h2 : n < H * (2 * m) + 2 * m := this
    have : n ≤ 4 * m * H := by nlinarith
    exact_mod_cast this
  have absin : ∀ h : ℕ, |Real.sin ((h:ℝ) ^ m * β)| = |Real.sin ((h:ℝ) ^ m * |β|)| := by
    intro h
    rcases abs_cases β with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
    rw [mul_neg, Real.sin_neg, abs_neg]
  by_cases hc : (H:ℝ) ^ m * |β| ≤ π/2
  · refine ⟨H, hH1, hH2, ?_⟩
    rw [absin]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (sin_lower _ (by positivity) hc)
    have : (n:ℝ) ^ m ≤ (4 * m : ℝ) ^ m * (H:ℝ) ^ m := by rw [← mul_pow]; exact pow_le_pow_left₀ hn0.le hH4 m
    calc b / (4 * m : ℝ) ^ m ≤ (H:ℝ) ^ m * (b / (n:ℝ) ^ m) := by
          rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hβ (by positivity)
  · push Not at hc
    have hex : ∃ h : ℕ, π/2 < ((h + 1 : ℕ):ℝ) ^ m * |β| := ⟨H - 1, by rwa [Nat.sub_add_cancel hH1]⟩
    classical
    set h := Nat.find hex with hh
    have h1 := Nat.find_spec hex
    rw [← hh] at h1
    have hpos : 1 ≤ h := by
      by_contra hc0
      have : h = 0 := by omega
      rw [this] at h1
      simp at h1
      linarith
    have hhH : h + 1 ≤ H := by
      have := Nat.find_min' hex (m := H - 1) (by rwa [Nat.sub_add_cancel hH1])
      omega
    have h2 : (h:ℝ) ^ m * |β| ≤ π/2 := by
      have := Nat.find_min hex (m := h - 1) (by omega)
      rw [Nat.sub_add_cancel hpos] at this
      exact not_lt.1 this
    refine ⟨h, hpos, (Nat.mul_le_mul_left _ (by omega)).trans hH2, ?_⟩
    rw [absin]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (sin_lower _ (by positivity) h2)
    have h3 : ((h + 1 : ℕ):ℝ) ^ m ≤ 2 ^ m * (h:ℝ) ^ m := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ m
      have : (1:ℝ) ≤ h := by exact_mod_cast hpos
      push_cast; linarith
    have h4 : π/2 ≤ 2 ^ m * ((h:ℝ) ^ m * |β|) := by nlinarith
    have h5 : (2:ℝ) ^ m ≤ (4 * m : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) (by linarith) m
    rw [div_le_iff₀ (by positivity)]
    have h6 : 0 ≤ (h:ℝ) ^ m * |β| := by positivity
    nlinarith

lemma zsq (j : ℤ) : ((-1:ℝ) ^ j) ^ 2 = 1 := by rw [← sq_abs, abs_zpow]; simp

lemma abs_sin_add (x y : ℝ) : |Real.sin (x + y)| ≤ |Real.sin x| + |Real.sin y| := by
  rw [Real.sin_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)

lemma rat_arc (m F : ℕ) (a : ℤ) (ha0 : a ≠ 0) (haF : |(a:ℝ)| < F) (hF2 : 2 ≤ F) (k : ℕ) (hk : k % F = 1) :
    Real.sin (π / F) ≤ |Real.sin ((k:ℝ) ^ m * (a * π / F))| := by
  have hpi := Real.pi_pos
  have hF2r : (2:ℝ) ≤ F := by exact_mod_cast hF2
  obtain ⟨q, hq⟩ : ∃ q : ℤ, ((k:ℤ) ^ m) = F * q + 1 := by
    have : (k ^ m) % F = 1 := by rw [Nat.pow_mod, hk, one_pow, Nat.mod_eq_of_lt (by omega)]
    refine ⟨(k ^ m / F : ℕ), ?_⟩
    have e := Nat.div_add_mod (k ^ m) F
    rw [this] at e
    exact_mod_cast e.symm
  have hqr : ((k:ℝ) ^ m) = F * q + 1 := by exact_mod_cast hq
  have e : (k:ℝ) ^ m * (a * π / F) = a * π / F + ((q * a : ℤ) : ℝ) * π := by
    rw [hqr]; push_cast; field_simp; ring
  rw [e, Real.sin_add_int_mul_pi, abs_mul]
  have : |((-1:ℝ)) ^ (q * a)| = 1 := by rw [abs_zpow]; simp
  rw [this, one_mul]
  have habs : |Real.sin (a * π / F)| = |Real.sin (|(a:ℝ)| * π / F)| := by
    rcases abs_cases (a:ℝ) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
    rw [neg_mul, neg_div, Real.sin_neg, abs_neg]
  rw [habs]
  have a1 : (1:ℝ) ≤ |(a:ℝ)| := by exact_mod_cast Int.one_le_abs ha0
  have a2 : |(a:ℝ)| ≤ F - 1 := by
    have : |a| < (F:ℤ) := by exact_mod_cast haF
    have : |a| ≤ (F:ℤ) - 1 := by omega
    exact_mod_cast this
  have hfp : (0:ℝ) < F := by linarith
  have x1 : π / F ≤ |(a:ℝ)| * π / F := by gcongr; nlinarith
  have x2 : |(a:ℝ)| * π / F ≤ π - π / F := by
    rw [div_le_iff₀ hfp, sub_mul, div_mul_cancel₀ _ hfp.ne']; nlinarith
  have x3 : π / F ≤ π / 2 := by gcongr
  rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by have : 0 < π / F := by positivity
                                                                            linarith))]
  rcases le_total (|(a:ℝ)| * π / F) (π/2) with h | h
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by have : 0 < π / F := by positivity
                                                     linarith) h x1
  · rw [← Real.sin_pi_sub (|(a:ℝ)| * π / F)]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by have : 0 < π / F := by positivity
                                                     linarith) (by linarith) (by linarith)

lemma rat_term (m n F : ℕ) (hF1 : 1 ≤ F) (a : ℤ) (θ β σ b : ℝ) (hθe : F * θ = a * π + β) (hσ0 : 0 < σ) (hb0 : 0 < b) (hb2 : b ≤ σ/2) (hbig : |β| < b / (n:ℝ) ^ m) (hn : 1 ≤ n)
    (k : ℕ) (hkn : k ≤ n) (hsa : σ ≤ |Real.sin ((k:ℝ) ^ m * (a * π / F))|) : (σ/2) ^ 2 ≤ Real.sin ((k:ℝ) ^ m * θ) ^ 2 := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hFr : (1:ℝ) ≤ F := by exact_mod_cast hF1
  have hfp : (0:ℝ) < F := by linarith
  have hkn : (k:ℝ) ^ m ≤ (n:ℝ) ^ m := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hkn) m
  have e : (k:ℝ) ^ m * (a * π / F) = (k:ℝ) ^ m * θ + (-((k:ℝ) ^ m * β / F)) := by
    have : θ = (a * π + β) / F := by rw [← hθe]; field_simp
    rw [this]; ring
  have h4 := abs_sin_add ((k:ℝ) ^ m * θ) (-((k:ℝ) ^ m * β / F))
  rw [← e] at h4
  have h5 : |Real.sin (-((k:ℝ) ^ m * β / F))| ≤ σ/2 := by
    rw [Real.sin_neg, abs_neg]
    refine (Real.abs_sin_le_abs).trans ?_
    rw [abs_div, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (k:ℝ) ^ m), abs_of_pos hfp]
    have h6 : (k:ℝ) ^ m * |β| ≤ b := by
      rw [lt_div_iff₀ (by positivity)] at hbig
      nlinarith [abs_nonneg β]
    calc _ ≤ b / F := by gcongr
      _ ≤ b := div_le_self hb0.le hFr
      _ ≤ _ := hb2
  rw [← sq_abs (Real.sin _)]
  exact pow_le_pow_left₀ (by linarith) (by linarith) 2

lemma rat_card (n F : ℕ) (hF2 : 2 ≤ F) (hn : 2 * F + 2 ≤ n) : (n:ℝ) / (2 * F) ≤ ((Icc 1 n).filter (fun k => k % F = 1)).card := by
  have h3 : n / F ≤ ((Icc 1 n).filter (fun k => k % F = 1)).card := by
    rw [← card_range (n / F)]
    refine card_le_card_of_injOn (fun j => j * F + 1) ?_ ?_
    · intro j hj
      simp only [coe_range, Set.mem_Iio] at hj
      simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq]
      have : (j + 1) * F ≤ n := (Nat.mul_le_mul_right F hj).trans (Nat.div_mul_le_self n F)
      refine ⟨⟨by omega, by nlinarith⟩, ?_⟩
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    · intro x _ y _ hxy
      simp only [add_left_inj] at hxy
      exact Nat.eq_of_mul_eq_mul_right (by omega) hxy
  have h4 : n ≤ 2 * F * (n / F) := by
    have := Nat.lt_div_mul_add (a := n) (b := F) (by omega)
    have h5 : 1 ≤ n / F := by rw [Nat.le_div_iff_mul_le (by omega)]; omega
    nlinarith
  rw [div_le_iff₀ (by positivity)]
  have h5 : n ≤ ((Icc 1 n).filter (fun k => k % F = 1)).card * (2 * F) := by nlinarith
  exact_mod_cast h5

lemma EE_minor (m : ℕ) (hm : 1 ≤ m) : ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ n, N0 ≤ n → ∀ θ : ℝ, (π/2) / (n:ℝ) ^ m ≤ |θ| → |θ| ≤ π/2 → c * n ≤ EE m n θ := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  set F := m.factorial with hF
  have hF1 : 1 ≤ F := Nat.factorial_pos m
  have hFr : (1:ℝ) ≤ F := by exact_mod_cast hF1
  set σ : ℝ := if F = 1 then 1 else Real.sin (π / F) with hσ
  have hσ0 : 0 < σ := by
    rw [hσ]; split_ifs with h
    · norm_num
    · have : (2:ℝ) ≤ F := by exact_mod_cast (by omega : 2 ≤ F)
      refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
      rw [div_lt_iff₀ (by linarith)]; nlinarith
  set b : ℝ := min 1 (σ/2) with hb
  have hb0 : 0 < b := by rw [hb]; positivity
  have hb1 : b ≤ 1 := min_le_left _ _
  have hb2 : b ≤ σ/2 := min_le_right _ _
  have hmr : (1:ℝ) ≤ m := by exact_mod_cast hm
  set c1 : ℝ := 2 / π * (b / (4 * m : ℝ) ^ m) with hc1
  have hc10 : 0 < c1 := by rw [hc1]; positivity
  refine ⟨min (c1 ^ 2 / (2 * (4 ^ m * (m + 1)))) ((σ/2) ^ 2 / (2 * F)), by positivity, 4 * m + 2 * F + 2, fun n hn θ h1 h2 => ?_⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set a := round (F * θ / π) with ha
  set β := F * θ - a * π with hβ
  have hβle : |β| ≤ π/2 := by
    have := abs_sub_round (F * θ / π)
    rw [← ha] at this
    have e : β = (F * θ / π - a) * π := by rw [hβ]; field_simp
    rw [e, abs_mul, abs_of_pos hpi]
    nlinarith
  by_cases hbig : b / (n:ℝ) ^ m ≤ |β|
  · obtain ⟨h, hh1, hh2, hh3⟩ := good_step m n hm (by omega) b β hb0 hb1 hbig hβle
    have hs : Real.sin (F * (h:ℝ) ^ m * θ) ^ 2 = Real.sin ((h:ℝ) ^ m * β) ^ 2 := by
      have e : F * (h:ℝ) ^ m * θ = (h:ℝ) ^ m * β + (((h:ℤ) ^ m * a : ℤ) : ℝ) * π := by rw [hβ]; push_cast; ring
      rw [e, Real.sin_add_int_mul_pi, mul_pow]
      rw [zsq, one_mul]
    have hl := EE_lower m n h hh1 hh2 θ
    rw [← hF, hs] at hl
    have h4 : c1 ^ 2 ≤ Real.sin ((h:ℝ) ^ m * β) ^ 2 := by
      rw [← sq_abs (Real.sin _)]; exact pow_le_pow_left₀ hc10.le hh3 2
    have h5 : (n / 2 : ℝ) * c1 ^ 2 ≤ 4 ^ m * (m + 1) * EE m n θ := (mul_le_mul_of_nonneg_left h4 (by positivity)).trans hl
    have hp : (0:ℝ) < 4 ^ m * (m + 1) := by positivity
    calc _ ≤ c1 ^ 2 / (2 * (4 ^ m * (m + 1))) * n := mul_le_mul_of_nonneg_right (min_le_left _ _) hn0.le
      _ = ((n / 2 : ℝ) * c1 ^ 2) / (4 ^ m * (m + 1)) := by field_simp
      _ ≤ _ := by rw [div_le_iff₀ hp]; linarith
  · push Not at hbig
    have hθe : F * θ = a * π + β := by rw [hβ]; ring
    have hnm : (1:ℝ) ≤ (n:ℝ) ^ m := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ n))
    have hβ1 : |β| < 1 := lt_of_lt_of_le hbig (by rw [div_le_one (by positivity)]; linarith)
    have ha0 : a ≠ 0 := by
      intro h0
      rw [h0] at hθe
      have : |β| = F * |θ| := by rw [← abs_of_nonneg (by linarith : (0:ℝ) ≤ F), ← abs_mul, hθe]; simp
      have h3 : (π/2) / (n:ℝ) ^ m ≤ |β| := by rw [this]; nlinarith [abs_nonneg θ]
      have h4 : b / (n:ℝ) ^ m ≤ (π/2) / (n:ℝ) ^ m := by gcongr; linarith
      linarith
    have haF : |(a:ℝ)| < F := by
      have h3 : |(a:ℝ)| * π ≤ F * (π/2) + 1 := by
        have e : (a:ℝ) * π = F * θ - β := by rw [hβ]; ring
        have : |(a:ℝ) * π| ≤ |F * θ| + |β| := by rw [e]; exact abs_sub _ _
        rw [abs_mul, abs_of_pos hpi, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ F)] at this
        nlinarith
      by_contra hc
      push Not at hc
      nlinarith
    have hF2 : 2 ≤ F := by
      have : (1:ℝ) ≤ |(a:ℝ)| := by exact_mod_cast Int.one_le_abs ha0
      have : (1:ℝ) < F := by linarith
      exact_mod_cast this
    have hF2r : (2:ℝ) ≤ F := by exact_mod_cast hF2
    have hσe : σ = Real.sin (π / F) := by rw [hσ, if_neg (by omega)]
    have hterm : ∀ k ∈ (Icc 1 n).filter (fun k => k % F = 1), (σ/2) ^ 2 ≤ Real.sin ((k:ℝ) ^ m * θ) ^ 2 := by
      intro k hk
      rw [mem_filter, mem_Icc] at hk
      refine rat_term m n F hF1 a θ β σ b hθe hσ0 hb0 hb2 hbig (by omega) k hk.1.2 ?_
      rw [hσe]; exact rat_arc m F a ha0 haF hF2 k hk.2
    have hcard := rat_card n F hF2 (by omega)
    calc _ ≤ (σ/2) ^ 2 / (2 * F) * n := mul_le_mul_of_nonneg_right (min_le_right _ _) hn0.le
      _ = (n:ℝ) / (2 * F) * (σ/2) ^ 2 := by ring
      _ ≤ ((Icc 1 n).filter (fun k => k % F = 1)).card * (σ/2) ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
      _ = ∑ k ∈ (Icc 1 n).filter (fun k => k % F = 1), (σ/2) ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ (Icc 1 n).filter (fun k => k % F = 1), Real.sin ((k:ℝ) ^ m * θ) ^ 2 := sum_le_sum hterm
      _ ≤ EE m n θ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _

/-! ### the central arc -/

lemma abs_cos_le (x : ℝ) : |Real.cos x| ≤ Real.exp (-(Real.sin x ^ 2 / 2)) := by
  have h1 : Real.cos x ^ 2 ≤ Real.exp (-(Real.sin x ^ 2)) := by
    have := Real.add_one_le_exp (-(Real.sin x ^ 2))
    have := Real.sin_sq_add_cos_sq x
    linarith
  have h2 : Real.exp (-(Real.sin x ^ 2)) = Real.exp (-(Real.sin x ^ 2 / 2)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [h2] at h1
  exact abs_le_of_sq_le_sq h1 (Real.exp_pos _).le

lemma PP_le (m n : ℕ) (θ : ℝ) : |PP m n θ| ≤ Real.exp (-(EE m n θ / 2)) := by
  unfold PP EE
  rw [abs_prod, sum_div, ← sum_neg_distrib, Real.exp_sum]
  exact prod_le_prod (fun _ _ => abs_nonneg _) fun k _ => abs_cos_le _

lemma pow_sum_low (j n : ℕ) : (n:ℝ) ^ (j + 1) / (j + 1) ≤ ∑ k ∈ Icc 1 n, (k:ℝ) ^ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), sum_insert (by simp)]
    have hb : (n:ℝ) ^ (j + 1) ≥ ((n:ℝ) + 1) ^ (j + 1) - (j + 1) * ((n:ℝ) + 1) ^ j := by
      have h := one_add_mul_le_pow (a := -(1 / ((n:ℝ) + 1))) (by
        have : 1 / ((n:ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; have : (0:ℝ) ≤ n := by positivity
                                         linarith
        linarith) (j + 1)
      have e : 1 + -(1 / ((n:ℝ) + 1)) = n / (n + 1) := by field_simp; ring
      rw [e, div_pow] at h
      have hp : (0:ℝ) < ((n:ℝ) + 1) ^ (j + 1) := by positivity
      rw [le_div_iff₀ hp] at h
      have e2 : (1 + ((j + 1 : ℕ):ℝ) * -(1 / ((n:ℝ) + 1))) * ((n:ℝ) + 1) ^ (j + 1) = ((n:ℝ) + 1) ^ (j + 1) - (j + 1) * ((n:ℝ) + 1) ^ j := by
        rw [pow_succ]; push_cast; field_simp; try ring
      rw [e2] at h; exact h
    have hj : (0:ℝ) < j + 1 := by positivity
    rw [div_le_iff₀ hj] at ih ⊢
    push_cast
    linarith

lemma pow_sum_up (j n : ℕ) : ∑ k ∈ Icc 1 n, (k:ℝ) ^ j ≤ ((n:ℝ) + 1) ^ (j + 1) / (j + 1) := by
  induction n with
  | zero => simp; positivity
  | succ n ih =>
    rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), sum_insert (by simp)]
    have hb : ((n:ℝ) + 2) ^ (j + 1) ≥ ((n:ℝ) + 1) ^ (j + 1) + (j + 1) * ((n:ℝ) + 1) ^ j := by
      have h := one_add_mul_le_pow (a := 1 / ((n:ℝ) + 1)) (by
        have : 0 ≤ 1 / ((n:ℝ) + 1) := by positivity
        linarith) (j + 1)
      have e : 1 + 1 / ((n:ℝ) + 1) = (n + 2) / (n + 1) := by field_simp; ring
      rw [e, div_pow] at h
      have hp : (0:ℝ) < ((n:ℝ) + 1) ^ (j + 1) := by positivity
      rw [le_div_iff₀ hp] at h
      have e2 : (1 + ((j + 1 : ℕ):ℝ) * (1 / ((n:ℝ) + 1))) * ((n:ℝ) + 1) ^ (j + 1) = ((n:ℝ) + 1) ^ (j + 1) + (j + 1) * ((n:ℝ) + 1) ^ j := by
        rw [pow_succ]; push_cast; field_simp; try ring
      rw [e2] at h; exact h
    have hj : (0:ℝ) < j + 1 := by positivity
    rw [le_div_iff₀ hj] at ih ⊢
    push_cast
    have e3 : (n:ℝ) + 1 + 1 = n + 2 := by ring
    rw [e3]; linarith

lemma pow_sum_lim (j : ℕ) : Tendsto (fun n : ℕ => (∑ k ∈ Icc 1 n, (k:ℝ) ^ j) / (n:ℝ) ^ (j + 1)) atTop (𝓝 (1 / (j + 1))) := by
  have h1 : Tendsto (fun n : ℕ => (1 + 1 / (n:ℝ)) ^ (j + 1) / (j + 1)) atTop (𝓝 ((1 + 0) ^ (j + 1) / ((j:ℝ) + 1))) :=
    ((tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat).pow _).div_const _
  rw [add_zero, one_pow] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) (pow_sum_low j n)
    ring
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ (by positivity)]
    refine (pow_sum_up j n).trans (le_of_eq ?_)
    have e : 1 + 1 / (n:ℝ) = (n + 1) / n := by field_simp
    rw [e, div_pow]; field_simp

noncomputable def qq (m n : ℕ) : ℝ := (n:ℝ) ^ m * Real.sqrt n

lemma qq_sq (m n : ℕ) : qq m n ^ 2 = (n:ℝ) ^ (2 * m + 1) := by
  unfold qq; rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul]; ring

lemma cos_up (x : ℝ) (hx : |x| ≤ 1) : Real.cos x ≤ Real.exp (-(x ^ 2 / 2) + x ^ 4) := by
  have h := (abs_le.1 (Real.cos_bound hx)).2
  have e : |x| ^ 4 = x ^ 4 := by rw [← abs_pow]; exact abs_of_nonneg (by positivity)
  rw [e] at h
  have h2 := Real.add_one_le_exp (-(x ^ 2 / 2) + x ^ 4)
  have h3 : 0 ≤ x ^ 4 := by positivity
  linarith

lemma cos_low (x : ℝ) (hx : |x| ≤ 1) : Real.exp (-(x ^ 2 / 2) - x ^ 4) ≤ Real.cos x := by
  have h := Real.one_sub_sq_div_two_le_cos (x := x)
  refine le_trans ?_ h
  have hx2 : x ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hx
  set y := x ^ 2 / 2 with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1/2 := by linarith
  have e : -(y) - x ^ 4 = -(y + 4 * y ^ 2) := by rw [hy]; ring
  rw [e, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith)]
  have h2 := Real.add_one_le_exp (y + 4 * y ^ 2)
  refine le_trans ?_ h2
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith [mul_nonneg hy0 hy0, mul_nonneg (mul_nonneg hy0 hy0) hy0]

lemma central (m : ℕ) (u : ℝ) : Tendsto (fun n : ℕ => PP m n (u / qq m n)) atTop (𝓝 (Real.exp (-(1 / (2 * (2 * m + 1)) * u ^ 2)))) := by
  have hs := pow_sum_lim (2 * m)
  have hl : ∀ σ : ℝ, Tendsto (fun n : ℕ => Real.exp (-(u ^ 2 / 2 * ((∑ k ∈ Icc 1 n, (k:ℝ) ^ (2 * m)) / (n:ℝ) ^ (2 * m + 1))) + σ * u ^ 4 * (1 / (n:ℝ)))) atTop (𝓝 (Real.exp (-(1 / (2 * (2 * m + 1)) * u ^ 2)))) := by
    intro σ
    refine (Real.continuous_exp.tendsto _).comp ?_
    have := ((hs.const_mul (u ^ 2 / 2)).neg).add ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (σ * u ^ 4))
    have e : -(u ^ 2 / 2 * (1 / (((2 * m : ℕ):ℝ) + 1))) + σ * u ^ 4 * 0 = -(1 / (2 * (2 * (m:ℝ) + 1)) * u ^ 2) := by push_cast; field_simp; ring
    rw [e] at this; exact this
  have hsq : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have key : ∀ᶠ n : ℕ in atTop, Real.exp (-(u ^ 2 / 2 * ((∑ k ∈ Icc 1 n, (k:ℝ) ^ (2 * m)) / (n:ℝ) ^ (2 * m + 1))) + (-1) * u ^ 4 * (1 / (n:ℝ))) ≤ PP m n (u / qq m n) ∧
      PP m n (u / qq m n) ≤ Real.exp (-(u ^ 2 / 2 * ((∑ k ∈ Icc 1 n, (k:ℝ) ^ (2 * m)) / (n:ℝ) ^ (2 * m + 1))) + 1 * u ^ 4 * (1 / (n:ℝ))) := by
    filter_upwards [hsq.eventually_ge_atTop |u|, eventually_gt_atTop 0] with n hn hn0
    have hnr : (0:ℝ) < n := by exact_mod_cast hn0
    have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hnr
    have hq : 0 < qq m n := by unfold qq; positivity
    have hx : ∀ k ∈ Icc 1 n, |(k:ℝ) ^ m * (u / qq m n)| ≤ |u| / Real.sqrt n := by
      intro k hk
      rw [mem_Icc] at hk
      rw [abs_mul, abs_div, abs_of_pos hq, abs_of_nonneg (by positivity : (0:ℝ) ≤ (k:ℝ) ^ m)]
      unfold qq
      have h1 : (k:ℝ) ^ m ≤ (n:ℝ) ^ m := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hk.2) m
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hsn]
      have : 0 ≤ |u| * Real.sqrt n := by positivity
      nlinarith
    have hx1 : ∀ k ∈ Icc 1 n, |(k:ℝ) ^ m * (u / qq m n)| ≤ 1 := fun k hk => (hx k hk).trans (by rw [div_le_one hsn]; exact hn)
    have e2 : ∑ k ∈ Icc 1 n, ((k:ℝ) ^ m * (u / qq m n)) ^ 2 / 2 = u ^ 2 / 2 * ((∑ k ∈ Icc 1 n, (k:ℝ) ^ (2 * m)) / (n:ℝ) ^ (2 * m + 1)) := by
      rw [← qq_sq m n, sum_div, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [mul_pow, ← pow_mul, mul_comm m 2]; field_simp
    have e4 : ∑ k ∈ Icc 1 n, ((k:ℝ) ^ m * (u / qq m n)) ^ 4 ≤ u ^ 4 * (1 / (n:ℝ)) := by
      calc _ ≤ ∑ k ∈ Icc 1 n, u ^ 4 / (n:ℝ) ^ 2 := by
            refine sum_le_sum fun k hk => ?_
            have e : ∀ x : ℝ, x ^ 4 = |x| ^ 4 := fun x => by rw [← abs_pow]; exact (abs_of_nonneg (by positivity)).symm
            rw [e (_ * _), e u]
            refine (pow_le_pow_left₀ (abs_nonneg _) (hx k hk) 4).trans (le_of_eq ?_)
            rw [div_pow]; congr 1
            rw [show (4:ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hnr.le]
        _ = _ := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]; field_simp
    constructor
    · calc _ ≤ Real.exp (∑ k ∈ Icc 1 n, (-(((k:ℝ) ^ m * (u / qq m n)) ^ 2 / 2) - ((k:ℝ) ^ m * (u / qq m n)) ^ 4)) := by
            rw [Real.exp_le_exp, sum_sub_distrib, sum_neg_distrib, e2]; linarith
        _ ≤ _ := by
            rw [Real.exp_sum]; unfold PP
            exact prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun k hk => cos_low _ (hx1 k hk)
    · calc _ ≤ Real.exp (∑ k ∈ Icc 1 n, (-(((k:ℝ) ^ m * (u / qq m n)) ^ 2 / 2) + ((k:ℝ) ^ m * (u / qq m n)) ^ 4)) := by
            rw [Real.exp_sum]; unfold PP
            exact prod_le_prod (fun k hk => (Real.exp_pos _).le.trans (cos_low _ (hx1 k hk))) fun k hk => cos_up _ (hx1 k hk)
        _ ≤ _ := by
            rw [Real.exp_le_exp, sum_add_distrib, sum_neg_distrib, e2]; linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hl (-1)) (hl 1) (key.mono fun _ h => h.1) (key.mono fun _ h => h.2)

lemma central_bound (m n : ℕ) (hn : 0 < n) (u : ℝ) (hu : |u| ≤ π/2 * Real.sqrt n) :
    |PP m n (u / qq m n)| ≤ Real.exp (-(2 / (π ^ 2 * (2 * m + 1)) * u ^ 2)) := by
  have hpi := Real.pi_pos
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hnr
  have hq : 0 < qq m n := by unfold qq; positivity
  refine (PP_le m n _).trans (Real.exp_le_exp.2 (neg_le_neg ?_))
  have h1 : ∀ k ∈ Icc 1 n, 4 / π ^ 2 * (u ^ 2 / qq m n ^ 2) * (k:ℝ) ^ (2 * m) ≤ Real.sin ((k:ℝ) ^ m * (u / qq m n)) ^ 2 := by
    intro k hk
    rw [mem_Icc] at hk
    have hk1 : (k:ℝ) ^ m ≤ (n:ℝ) ^ m := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hk.2) m
    set x := (k:ℝ) ^ m * (|u| / qq m n) with hx
    have hx2 : x ≤ π/2 := by
      have e : π/2 = (n:ℝ) ^ m * (π/2 * Real.sqrt n / qq m n) := by unfold qq; field_simp
      rw [e, hx]
      gcongr
    have h2 := sin_lower x (by positivity) hx2
    have h3 : Real.sin ((k:ℝ) ^ m * (u / qq m n)) ^ 2 = |Real.sin x| ^ 2 := by
      rw [sq_abs, hx]
      rcases abs_cases u with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
      rw [neg_div, mul_neg, Real.sin_neg, neg_sq]
    rw [h3]
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) h2 2)
    rw [hx, mul_pow, mul_pow, div_pow, div_pow, sq_abs, ← pow_mul, mul_comm m 2]; ring
  have h2 := sum_le_sum h1
  rw [← mul_sum] at h2
  have h3 := pow_sum_low (2 * m) n
  have h4 : 4 / π ^ 2 * (u ^ 2 / qq m n ^ 2) * ((n:ℝ) ^ (2 * m + 1) / (2 * m + 1)) ≤ EE m n (u / qq m n) := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h2
    push_cast at h3; exact h3
  rw [qq_sq] at h4
  have e : 4 / π ^ 2 * (u ^ 2 / (n:ℝ) ^ (2 * m + 1)) * ((n:ℝ) ^ (2 * m + 1) / (2 * m + 1)) = 2 * (2 / (π ^ 2 * (2 * m + 1)) * u ^ 2) := by field_simp; ring
  rw [e] at h4
  linarith

lemma central_int (m : ℕ) : Tendsto (fun n : ℕ => qq m n * ∫ θ in (-((π/2) / (n:ℝ) ^ m))..((π/2) / (n:ℝ) ^ m), PP m n θ) atTop (𝓝 (Real.sqrt (2 * π * (2 * m + 1)))) := by
  have hpi := Real.pi_pos
  have hD : Tendsto (fun n : ℕ => ∫ u, (Set.Ioc (-(π/2 * Real.sqrt n)) (π/2 * Real.sqrt n)).indicator (fun u => PP m n (u / qq m n)) u) atTop (𝓝 (∫ u, Real.exp (-(1 / (2 * (2 * m + 1)) * u ^ 2)))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => Real.exp (-(2 / (π ^ 2 * (2 * m + 1))) * u ^ 2)) ?_ ?_ (integrable_exp_neg_mul_sq (by positivity)) ?_
    · refine Eventually.of_forall fun n => ?_
      exact ((PP_cont m n).comp (continuous_id.div_const _)).aestronglyMeasurable.indicator measurableSet_Ioc
    · filter_upwards [eventually_gt_atTop 0] with n hn
      refine Eventually.of_forall fun u => ?_
      by_cases hu : u ∈ Set.Ioc (-(π/2 * Real.sqrt n)) (π/2 * Real.sqrt n)
      · rw [Set.indicator_of_mem hu, Real.norm_eq_abs]
        refine (central_bound m n hn u (abs_le.2 ⟨hu.1.le, hu.2⟩)).trans (le_of_eq ?_)
        rw [neg_mul]
      · rw [Set.indicator_of_notMem hu, norm_zero]; exact (Real.exp_pos _).le
    · refine Eventually.of_forall fun u => ?_
      refine (central m u).congr' ?_
      have hsq : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      filter_upwards [hsq.eventually_gt_atTop |u|] with n hn
      rw [Set.indicator_of_mem]
      have h1 : |u| < π/2 * Real.sqrt n := by have := Real.pi_gt_three; nlinarith [abs_nonneg u]
      exact ⟨(abs_lt.1 h1).1, (abs_lt.1 h1).2.le⟩
  have hv : ∫ u : ℝ, Real.exp (-(1 / (2 * (2 * m + 1)) * u ^ 2)) = Real.sqrt (2 * π * (2 * m + 1)) := by
    have := integral_gaussian (1 / (2 * (2 * (m:ℝ) + 1)))
    simp only [neg_mul] at this
    rw [this]; congr 1; field_simp
  rw [hv] at hD
  refine hD.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hnr
  have hq : 0 < qq m n := by unfold qq; positivity
  rw [MeasureTheory.integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (by have : 0 < π/2 * Real.sqrt n := (by positivity); linarith)]
  rw [intervalIntegral.integral_comp_div (fun x => PP m n x) hq.ne', smul_eq_mul]
  have e : π/2 * Real.sqrt n / qq m n = (π/2) / (n:ℝ) ^ m := by unfold qq; field_simp
  rw [neg_div, e]

theorem main_int (m : ℕ) (hm : 1 ≤ m) : Tendsto (fun n : ℕ => qq m n * ∫ θ in (-(π/2))..(π/2), PP m n θ) atTop (𝓝 (Real.sqrt (2 * π * (2 * m + 1)))) := by
  have hpi := Real.pi_pos
  obtain ⟨c, hc, N0, hN0⟩ := EE_minor m hm
  have hii : ∀ n a b, IntervalIntegrable (PP m n) volume a b := fun n a b => (PP_cont m n).intervalIntegrable a b
  have hsmall : Tendsto (fun n : ℕ => qq m n * (2 * (π * Real.exp (-(c / 2 * n))))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => x ^ (m + 1) * Real.exp (-(c / 2) * x)) atTop (𝓝 0) := by
      have := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (m + 1)
      have h2 : Tendsto (fun x : ℝ => c / 2 * x) atTop atTop := tendsto_id.const_mul_atTop (by positivity)
      have h3 := (this.comp h2).const_mul ((2 / c) ^ (m + 1))
      rw [mul_zero] at h3
      refine h3.congr fun x => ?_
      simp only [Function.comp]
      rw [mul_pow, ← mul_assoc, ← mul_assoc, ← mul_pow]
      rw [show 2 / c * (c / 2) = 1 by field_simp, one_pow, one_mul, neg_mul]
    have h4 := (h1.comp tendsto_natCast_atTop_atTop).const_mul (2 * π)
    rw [mul_zero] at h4
    refine squeeze_zero' (Eventually.of_forall fun n => by unfold qq; positivity) ?_ h4
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hs : Real.sqrt n ≤ n := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
    simp only [Function.comp]
    unfold qq
    rw [pow_succ, neg_mul]
    calc _ = 2 * π * ((n:ℝ) ^ m * Real.sqrt n * Real.exp (-(c / 2 * n))) := by ring
      _ ≤ _ := by gcongr
  have h := (central_int m)
  have hd : Tendsto (fun n : ℕ => qq m n * (∫ θ in (-(π/2))..(π/2), PP m n θ) - qq m n * ∫ θ in (-((π/2) / (n:ℝ) ^ m))..((π/2) / (n:ℝ) ^ m), PP m n θ) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hsmall
    filter_upwards [eventually_ge_atTop (max N0 1)] with n hn
    have hnN : N0 ≤ n := (le_max_left _ _).trans hn
    have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
    have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn1
    have hq : 0 ≤ qq m n := by unfold qq; positivity
    set A := (π/2) / (n:ℝ) ^ m with hA
    have hA0 : 0 < A := by rw [hA]; positivity
    have hA1 : A ≤ π/2 := div_le_self (by positivity) (one_le_pow₀ hnr)
    have hsplit : (∫ θ in (-(π/2))..(π/2), PP m n θ) = (∫ θ in (-(π/2))..(-A), PP m n θ) + (∫ θ in (-A)..A, PP m n θ) + ∫ θ in A..(π/2), PP m n θ := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hii _ _ _) (hii _ _ _), intervalIntegral.integral_add_adjacent_intervals (hii _ _ _) (hii _ _ _)]
    have hb : ∀ θ : ℝ, A ≤ |θ| → |θ| ≤ π/2 → ‖PP m n θ‖ ≤ Real.exp (-(c / 2 * n)) := by
      intro θ h1 h2
      rw [Real.norm_eq_abs]
      refine (PP_le m n θ).trans (Real.exp_le_exp.2 (neg_le_neg ?_))
      have := hN0 n hnN θ h1 h2
      linarith
    have i1 : ‖∫ θ in (-(π/2))..(-A), PP m n θ‖ ≤ Real.exp (-(c / 2 * n)) * |(-A) - (-(π/2))| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ => ?_
      rw [Set.uIoc_of_le (by linarith)] at hθ
      have hneg : θ < 0 := by linarith [hθ.2]
      refine hb θ ?_ ?_ <;> rw [abs_of_neg hneg] <;> linarith [hθ.1, hθ.2]
    have i2 : ‖∫ θ in A..(π/2), PP m n θ‖ ≤ Real.exp (-(c / 2 * n)) * |π/2 - A| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ => ?_
      rw [Set.uIoc_of_le hA1] at hθ
      have hpos : 0 < θ := by linarith [hθ.1]
      refine hb θ ?_ ?_ <;> rw [abs_of_pos hpos] <;> linarith [hθ.1, hθ.2]
    have e1 : |(-A) - (-(π/2))| ≤ π := by rw [abs_of_nonneg (by linarith)]; linarith
    have e2 : |π/2 - A| ≤ π := by rw [abs_of_nonneg (by linarith)]; linarith
    have hexp := (Real.exp_pos (-(c / 2 * n))).le
    rw [hsplit, ← mul_sub, norm_mul, Real.norm_of_nonneg hq]
    refine mul_le_mul_of_nonneg_left ?_ hq
    have e3 : (∫ θ in (-(π/2))..(-A), PP m n θ) + (∫ θ in (-A)..A, PP m n θ) + (∫ θ in A..(π/2), PP m n θ) - (∫ θ in (-A)..A, PP m n θ) = (∫ θ in (-(π/2))..(-A), PP m n θ) + ∫ θ in A..(π/2), PP m n θ := by ring
    rw [e3]
    refine (norm_add_le _ _).trans ?_
    have f1 := i1.trans (mul_le_mul_of_nonneg_left e1 hexp)
    have f2 := i2.trans (mul_le_mul_of_nonneg_left e2 hexp)
    linarith
  have := hd.add h
  rw [zero_add] at this
  refine this.congr fun n => ?_
  ring

lemma even_sum (m n : ℕ) (hm : 1 ≤ m) (hn : n % 4 = 0 ∨ n % 4 = 3) : Even (∑ k ∈ Icc 1 n, (k:ℤ) ^ m) := by
  have h1 : ∀ q : ℕ, Even (∑ k ∈ Icc 1 (4 * q), (k:ℤ) ^ m) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have e : ∑ k ∈ Icc 1 (4 * (q + 1)), (k:ℤ) ^ m = ∑ k ∈ Icc 1 (4 * q), (k:ℤ) ^ m + ((4 * q + 1 : ℕ):ℤ) ^ m + ((4 * q + 2 : ℕ):ℤ) ^ m + ((4 * q + 3 : ℕ):ℤ) ^ m + ((4 * q + 4 : ℕ):ℤ) ^ m := by
        rw [show 4 * (q + 1) = 4 * q + 1 + 1 + 1 + 1 by ring]
        iterate 4 rw [sum_Icc_succ_top (by omega)]
      rw [e]
      have o1 : Odd (((4 * q + 1 : ℕ):ℤ) ^ m) := Odd.pow ⟨2 * q, by push_cast; ring⟩
      have o2 : Even (((4 * q + 2 : ℕ):ℤ) ^ m) := (show Even ((4 * q + 2 : ℕ):ℤ) from ⟨2 * q + 1, by push_cast; ring⟩).pow_of_ne_zero (by omega)
      have o3 : Odd (((4 * q + 3 : ℕ):ℤ) ^ m) := Odd.pow ⟨2 * q + 1, by push_cast; ring⟩
      have o4 : Even (((4 * q + 4 : ℕ):ℤ) ^ m) := (show Even ((4 * q + 4 : ℕ):ℤ) from ⟨2 * q + 2, by push_cast; ring⟩).pow_of_ne_zero (by omega)
      exact (((ih.add_odd o1).add_even o2).add_odd o3).add o4
  rcases hn with h | h
  · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q := ⟨n / 4, by omega⟩
    exact h1 q
  · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q + 3 := ⟨n / 4, by omega⟩
    have h2 := h1 (q + 1)
    rw [show 4 * (q + 1) = (4 * q + 3) + 1 by ring, sum_Icc_succ_top (by omega)] at h2
    have o4 : Even (((4 * q + 3 + 1 : ℕ):ℤ) ^ m) := (show Even ((4 * q + 3 + 1 : ℕ):ℤ) from ⟨2 * q + 2, by push_cast; ring⟩).pow_of_ne_zero (by omega)
    exact (Int.even_add.1 h2).2 o4

theorem final (m : ℕ) (hm : 1 ≤ m) : Asymptotics.IsEquivalent (atTop ⊓ 𝓟 {n : ℕ | n % 4 = 0 ∨ n % 4 = 3})
    (fun n : ℕ => (((sgn n).filter (fun ε => ∑ i : Fin n, ε i * ((i : ℤ) + 1) ^ m = 0)).card : ℝ))
    (fun n : ℕ => (2:ℝ) ^ n * Real.sqrt ((2 * (2 * m + 1) : ℝ) / (π * (n:ℝ) ^ (2 * m + 1)))) := by
  have hpi := Real.pi_pos
  have hlim := (main_int m hm).div_const (Real.sqrt (2 * π * (2 * m + 1)))
  rw [div_self (Real.sqrt_pos.2 (by positivity)).ne'] at hlim
  have h0 : ∀ᶠ n : ℕ in atTop ⊓ 𝓟 {n : ℕ | n % 4 = 0 ∨ n % 4 = 3}, 0 < n ∧ (n % 4 = 0 ∨ n % 4 = 3) :=
    ((eventually_gt_atTop 0).filter_mono inf_le_left).and (eventually_inf_principal.2 (Eventually.of_forall fun _ h => h))
  have hne : ∀ n : ℕ, 0 < n → (2:ℝ) ^ n * Real.sqrt ((2 * (2 * m + 1) : ℝ) / (π * (n:ℝ) ^ (2 * m + 1))) ≠ 0 := by
    intro n hn
    have hnr : (0:ℝ) < n := by exact_mod_cast hn
    have : 0 < Real.sqrt ((2 * (2 * m + 1) : ℝ) / (π * (n:ℝ) ^ (2 * m + 1))) := Real.sqrt_pos.2 (by positivity)
    positivity
  rw [Asymptotics.isEquivalent_iff_tendsto_one (h0.mono fun n hn => hne n hn.1)]
  refine (hlim.mono_left inf_le_left).congr' ?_
  filter_upwards [h0] with n hn
  have hnr : (0:ℝ) < n := by exact_mod_cast hn.1
  have hc := count_eq m n (even_sum m n hm hn.2)
  simp only [Pi.div_apply]
  rw [eq_div_iff (hne n hn.1)]
  set I := ∫ θ in (-(π/2))..(π/2), PP m n θ
  set a := (((sgn n).filter (fun ε => ∑ i : Fin n, ε i * ((i : ℤ) + 1) ^ m = 0)).card : ℝ)
  have hs : Real.sqrt ((2 * (2 * m + 1) : ℝ) / (π * (n:ℝ) ^ (2 * m + 1))) * qq m n * π = Real.sqrt (2 * π * (2 * m + 1)) := by
    have hq : qq m n = Real.sqrt ((n:ℝ) ^ (2 * m + 1)) := by
      rw [← qq_sq]; exact (Real.sqrt_sq (by unfold qq; positivity)).symm
    have hp : π = Real.sqrt (π ^ 2) := (Real.sqrt_sq hpi.le).symm
    rw [hq, ← Real.sqrt_mul (by positivity)]
    conv_lhs => rw [hp]
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    rw [Real.sqrt_sq hpi.le]
    field_simp
  have hs0 : 0 < Real.sqrt (2 * π * (2 * m + 1)) := Real.sqrt_pos.2 (by positivity)
  rw [div_mul_eq_mul_div, div_eq_iff hs0.ne', ← hs]
  have : I * 2 ^ n = a * π := by rw [hc]; ring
  calc _ = qq m n * Real.sqrt ((2 * (2 * m + 1) : ℝ) / (π * (n:ℝ) ^ (2 * m + 1))) * (I * 2 ^ n) := by ring
    _ = _ := by rw [this]; ring

end SgnPow

theorem OMA.solution : type_of% @OMA.S_oeis_a158465.main := by
  have h := SgnPow.final 4 (by norm_num)
  have e : ∀ n : ℕ, (2 * (2 * ((4 : ℕ) : ℝ) + 1) : ℝ) / (Real.pi * (n:ℝ) ^ (2 * 4 + 1)) = 18 / (Real.pi * (n:ℝ) ^ 9) := by
    intro n; norm_num
  simp only [e] at h
  exact h
