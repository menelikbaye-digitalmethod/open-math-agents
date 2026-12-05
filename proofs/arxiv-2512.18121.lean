import OMAStatements.S_arxiv_2512_18121
import Mathlib

open OMA.S_arxiv_2512_18121 Complex

private lemma centralBinom_succ_mul (n : ℕ) :
    (n + 1) * (n + 1).centralBinom = 2 * (2 * n + 1) * n.centralBinom := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show n + 1 ≤ 2 * (n + 1) by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  rw [show 2 * (n + 1) - (n + 1) = n + 1 by omega, ← Nat.centralBinom_eq_two_mul_choose] at h1
  rw [show 2 * n - n = n by omega, ← Nat.centralBinom_eq_two_mul_choose] at h2
  have h3 : (2 * (n + 1)).factorial = 2 * (n + 1) * (2 * n + 1) * (2 * n).factorial := by
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    ring
  rw [h3, ← h2] at h1
  have h4 : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
  rw [h4] at h1
  have hpos : 0 < (n + 1) * n.factorial * n.factorial := by positivity
  have h5 : (n + 1) * (n + 1).centralBinom * ((n + 1) * n.factorial * n.factorial) =
      2 * (2 * n + 1) * n.centralBinom * ((n + 1) * n.factorial * n.factorial) := by
    linarith
  exact Nat.eq_of_mul_eq_mul_right hpos h5

private lemma ascPochhammer_half_div_fact (n : ℕ) :
    (ascPochhammer ℂ n).eval (1 / 2 : ℂ) / (n.factorial : ℂ) =
      (n.centralBinom : ℂ) / 4 ^ n := by
  induction n with
  | zero => simp [Nat.centralBinom]
  | succ n ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_natCast, Nat.factorial_succ, Nat.cast_mul]
    have hcb : (((n + 1 : ℕ) : ℂ)) * ((n + 1).centralBinom : ℂ) =
        2 * (2 * (n : ℂ) + 1) * (n.centralBinom : ℂ) := by
      exact_mod_cast centralBinom_succ_mul n
    have hstep : (ascPochhammer ℂ n).eval (1 / 2 : ℂ) * (1 / 2 + (n : ℂ)) /
        (((n + 1 : ℕ) : ℂ) * (n.factorial : ℂ)) =
        ((ascPochhammer ℂ n).eval (1 / 2 : ℂ) / (n.factorial : ℂ)) *
          ((1 / 2 + (n : ℂ)) / ((n + 1 : ℕ) : ℂ)) := by ring
    rw [hstep, ih, pow_succ]
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have h4 : (4 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    field_simp
    linear_combination -2 * hcb

private lemma gamma_mul_ascPochhammer (a : ℂ) (ha : ∀ m : ℕ, a ≠ -(m : ℂ)) (n : ℕ) :
    Gamma a * (ascPochhammer ℂ n).eval a = Gamma (a + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_natCast, ← mul_assoc, ih]
    have hne : a + (n : ℂ) ≠ 0 := by
      intro h
      exact ha n (eq_neg_of_add_eq_zero_left h)
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, mul_comm (Gamma (a + n)),
        ← Complex.Gamma_add_one (a + n) hne]

private lemma term_eq (a x : ℂ) (q : ℕ) (ha : ∀ m : ℕ, a ≠ -(m : ℂ)) (n : ℕ) :
    Gamma a ^ q *
        regularizedHGFunSeries ((1 / 2 : ℂ) ::ₘ Multiset.replicate q a)
          (Multiset.replicate q (a + 1)) n (fun _ => x) =
      aperyCoefficient a q n * x ^ n := by
  have hseries :
      regularizedHGFunSeries ((1 / 2 : ℂ) ::ₘ Multiset.replicate q a)
          (Multiset.replicate q (a + 1)) n (fun _ => x) =
      regularizedHGFunCoeff ((1 / 2 : ℂ) ::ₘ Multiset.replicate q a)
          (Multiset.replicate q (a + 1)) n * x ^ n := by
    simp [regularizedHGFunSeries, FormalMultilinearSeries.ofScalars,
          ContinuousMultilinearMap.mkPiAlgebraFin_apply]
  rw [hseries, ← mul_assoc]
  congr 1
  unfold regularizedHGFunCoeff aperyCoefficient
  simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.map_replicate,
             Multiset.prod_replicate]
  have hga : Gamma a * (ascPochhammer ℂ n).eval a = Gamma (a + n) :=
    gamma_mul_ascPochhammer a ha n
  have hne_an : a + (n : ℂ) ≠ 0 := by
    intro h; exact ha n (eq_neg_of_add_eq_zero_left h)
  have hg_an_ne : Gamma (a + n) ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro m hm
    exact ha (n + m) (by push_cast; linear_combination hm)
  have hg_succ : Gamma (a + 1 + (n : ℂ)) = (a + n) * Gamma (a + n) := by
    rw [show a + 1 + (n : ℂ) = (a + (n : ℂ)) + 1 by ring]
    exact Complex.Gamma_add_one (a + n) hne_an
  have hhalf := ascPochhammer_half_div_fact n
  have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [hg_succ, mul_pow]
  have hpow : Gamma a ^ q * ((ascPochhammer ℂ n).eval a) ^ q = Gamma (a + n) ^ q := by
    rw [← mul_pow, hga]
  have hden1 : Gamma (a + n) ^ q ≠ 0 := pow_ne_zero q hg_an_ne
  have hden2 : (a + (n : ℂ)) ^ q ≠ 0 := pow_ne_zero q hne_an
  have hden3 : ((n : ℂ) + a) ^ q ≠ 0 := by rw [add_comm]; exact hden2
  have h4 : (4 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  calc Gamma a ^ q *
        ((ascPochhammer ℂ n).eval (1 / 2 : ℂ) * ((ascPochhammer ℂ n).eval a) ^ q /
          ((n.factorial : ℂ) * ((a + (n : ℂ)) ^ q * Gamma (a + n) ^ q)))
      = ((ascPochhammer ℂ n).eval (1 / 2 : ℂ) / (n.factorial : ℂ)) *
        ((Gamma a ^ q * ((ascPochhammer ℂ n).eval a) ^ q) /
          ((a + (n : ℂ)) ^ q * Gamma (a + n) ^ q)) := by ring
    _ = ((n.centralBinom : ℂ) / 4 ^ n) *
        (Gamma (a + n) ^ q / ((a + (n : ℂ)) ^ q * Gamma (a + n) ^ q)) := by
        rw [hhalf, hpow]
    _ = (n.centralBinom : ℂ) / (((n : ℂ) + a) ^ q * 4 ^ n) := by
        field_simp
        rw [add_comm]

private lemma centralBinom_div_four_pow_sq_le (n : ℕ) :
    ((n.centralBinom : ℝ) / 4 ^ n) ^ 2 ≤ 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num [Nat.centralBinom]
  | succ n ih =>
    have hcb : (((n + 1 : ℕ) : ℝ)) * ((n + 1).centralBinom : ℝ) =
        2 * (2 * (n : ℝ) + 1) * (n.centralBinom : ℝ) := by
      exact_mod_cast centralBinom_succ_mul n
    have hratio : ((n + 1).centralBinom : ℝ) / 4 ^ (n + 1) =
        ((n.centralBinom : ℝ) / 4 ^ n) * ((2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1))) := by
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h4 : (4 : ℝ) ^ n ≠ 0 := by positivity
      rw [pow_succ]
      field_simp
      push_cast at hcb
      linarith
    rw [hratio, mul_pow]
    have hsq_nonneg : (0 : ℝ) ≤ ((2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1))) ^ 2 := sq_nonneg _
    calc ((n.centralBinom : ℝ) / 4 ^ n) ^ 2 * ((2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1))) ^ 2
        ≤ (1 / ((n : ℝ) + 1)) * ((2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1))) ^ 2 :=
          mul_le_mul_of_nonneg_right ih hsq_nonneg
      _ ≤ 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
          push_cast
          have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hpos2 : (0 : ℝ) < (n : ℝ) + 1 + 1 := by positivity
          rw [div_pow, div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) hpos2]
          nlinarith

private lemma centralBinom_div_four_pow_le (n : ℕ) :
    (n.centralBinom : ℝ) / 4 ^ n ≤ 1 / Real.sqrt ((n : ℝ) + 1) := by
  have h1 := Real.sqrt_le_sqrt (centralBinom_div_four_pow_sq_le n)
  rw [Real.sqrt_sq (by positivity), Real.sqrt_div (by norm_num), Real.sqrt_one] at h1
  exact h1

private lemma summable_apery (a x : ℂ) (q : ℕ) (hq : 0 < q) (hx : ‖x‖ ≤ 1) :
    Summable (fun n : ℕ => aperyCoefficient a q n * x ^ n) := by
  have hmaj : Summable (fun n : ℕ => (2 : ℝ) * (1 / (n : ℝ) ^ (3 / 2 : ℝ))) :=
    (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 2
  refine Summable.of_norm_bounded_eventually hmaj ?_
  rw [Nat.cofinite_eq_atTop, Filter.eventually_atTop]
  refine ⟨max 2 (⌈2 * ‖a‖⌉₊ + 1), fun n hn => ?_⟩
  have hn2 : (2 : ℝ) ≤ n := by
    have : 2 ≤ n := le_trans (le_max_left _ _) hn
    exact_mod_cast this
  have hna : 2 * ‖a‖ ≤ n := by
    have h1 : ⌈2 * ‖a‖⌉₊ ≤ n := le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hn)
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hnorm_na : (n : ℝ) / 2 ≤ ‖(n : ℂ) + a‖ := by
    have htri := norm_add_le ((n : ℂ) + a) (-a)
    rw [add_neg_cancel_right, norm_neg, Complex.norm_natCast] at htri
    linarith
  have hnorm_pow : (n : ℝ) / 2 ≤ ‖(n : ℂ) + a‖ ^ q := by
    calc (n : ℝ) / 2 = ((n : ℝ) / 2) ^ 1 := (pow_one _).symm
      _ ≤ ((n : ℝ) / 2) ^ q := pow_le_pow_right₀ (by linarith) hq
      _ ≤ ‖(n : ℂ) + a‖ ^ q := pow_le_pow_left₀ (by linarith) hnorm_na q
  have hxn : ‖x ^ n‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg x) hx
  have hterm_norm : ‖aperyCoefficient a q n * x ^ n‖ =
      ((n.centralBinom : ℝ) / 4 ^ n) / ‖(n : ℂ) + a‖ ^ q * ‖x ^ n‖ := by
    unfold aperyCoefficient
    rw [norm_mul, norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_natCast,
        show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num]
    ring
  rw [hterm_norm]
  have hcb := centralBinom_div_four_pow_le n
  have hsq_le : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) :=
    Real.sqrt_le_sqrt (by linarith)
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hrpow : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt (n : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith),
        Real.rpow_one, ← Real.sqrt_eq_rpow]
  calc ((n.centralBinom : ℝ) / 4 ^ n) / ‖(n : ℂ) + a‖ ^ q * ‖x ^ n‖
      ≤ ((n.centralBinom : ℝ) / 4 ^ n) / ‖(n : ℂ) + a‖ ^ q * 1 :=
        mul_le_mul_of_nonneg_left hxn (by positivity)
    _ = ((n.centralBinom : ℝ) / 4 ^ n) / ‖(n : ℂ) + a‖ ^ q := mul_one _
    _ ≤ (1 / Real.sqrt ((n : ℝ) + 1)) / ((n : ℝ) / 2) :=
        div_le_div₀ (by positivity) hcb (by linarith) hnorm_pow
    _ ≤ (1 / Real.sqrt (n : ℝ)) / ((n : ℝ) / 2) := by
        apply div_le_div_of_nonneg_right _ (by linarith)
        exact one_div_le_one_div_of_le hsq_pos hsq_le
    _ = 2 * (1 / (n : ℝ) ^ (3 / 2 : ℝ)) := by
        rw [hrpow]; field_simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_18121.main := by
  intro a x q ha hq hx
  have hsum_apery := summable_apery a x q hq hx
  have hga_ne : Gamma a ^ q ≠ 0 := by
    apply pow_ne_zero
    exact Complex.Gamma_ne_zero ha
  have hterm : (fun n : ℕ => aperyCoefficient a q n * x ^ n) =
      (fun n : ℕ => Gamma a ^ q *
        regularizedHGFunSeries ((1 / 2 : ℂ) ::ₘ Multiset.replicate q a)
          (Multiset.replicate q (a + 1)) n (fun _ => x)) := by
    funext n
    exact (term_eq a x q ha n).symm
  have hsum_hg : Summable (fun n : ℕ =>
      regularizedHGFunSeries ((1 / 2 : ℂ) ::ₘ Multiset.replicate q a)
        (Multiset.replicate q (a + 1)) n (fun _ => x)) := by
    have hmul := hsum_apery.mul_left (Gamma a ^ q)⁻¹
    refine hmul.congr fun n => ?_
    rw [← term_eq a x q ha n, inv_mul_cancel_left₀ hga_ne]
  rw [hterm]
  exact hsum_hg.hasSum.mul_left (Gamma a ^ q)
