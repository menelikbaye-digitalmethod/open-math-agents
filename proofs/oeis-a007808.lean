import OMAStatements.S_oeis_a007808
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

open scoped BigOperators

namespace OMA.P_oeis_a007808

open OMA.S_oeis_a007808

/-! ### Exact closed-form formula `a(n) / n! = n * (∑_{k=0}^n 1/k! - 2) + 1/n!` for `n ≥ 1` -/

private noncomputable def partialExp (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (1 : ℝ) / (k.factorial : ℝ)

private lemma partialExp_succ (n : ℕ) :
    partialExp (n + 1) = partialExp n + 1 / ((n + 1).factorial : ℝ) := by
  unfold partialExp
  rw [Finset.sum_range_succ]

private lemma a007808_closed_form :
    ∀ n : ℕ, 1 ≤ n →
      (a007808 n : ℝ) = (n.factorial : ℝ) * (n : ℝ) * (partialExp n - 2) + 1 := by
  have hboth : ∀ n : ℕ, 1 ≤ n →
      (a007808 n : ℝ) = (n.factorial : ℝ) * (n : ℝ) * (partialExp n - 2) + 1 ∧
      (∑ j ∈ Finset.range n, (a007808 (j + 1) : ℝ)) =
        ((n + 1).factorial : ℝ) * (partialExp n - 2) + 1 := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => norm_num [a007808, partialExp, Finset.sum_range_succ]
      | succ m =>
        obtain ⟨iha, ihs⟩ := ih (by omega)
        have ha_new : (a007808 (m + 2) : ℝ) =
            ((m + 2).factorial : ℝ) * ((m + 2 : ℕ) : ℝ) * (partialExp (m + 2) - 2) + 1 := by
          rw [a007808, Fin.sum_univ_eq_sum_range (fun j => a007808 (j + 1))]
          push_cast
          rw [iha, ihs, partialExp_succ (m + 1), Nat.factorial_succ (m + 1)]
          push_cast
          field_simp
          ring
        refine ⟨ha_new, ?_⟩
        rw [Finset.sum_range_succ, ha_new, ihs, partialExp_succ (m + 1), Nat.factorial_succ (m + 2),
          Nat.factorial_succ (m + 1)]
        push_cast
        field_simp
        ring
  exact fun n hn => (hboth n hn).1

/-! ### Part 1: `round(n! * n * (e - 2)) = a(n)` for `n ≥ 1`, from the standard two-sided bounds
`1/(n+1)! ≤ e - partialExp n ≤ (n+2)/((n+1)! (n+1))`. -/

private lemma round_formula (n : ℕ) (hn : 1 ≤ n) :
    round ((n.factorial : ℝ) * (n : ℝ) * (Real.exp 1 - 2)) = (a007808 n : ℤ) := by
  have h1 := Real.sum_le_exp_of_nonneg zero_le_one (n + 2)
  have h2 := Real.exp_bound' zero_le_one le_rfl n.succ_pos
  simp only [one_pow, Finset.sum_range_succ _ (n + 1), Nat.factorial_succ] at h1 h2
  rw [round_eq, Int.floor_eq_iff]
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast [a007808_closed_form n hn, partialExp] at *
  field_simp at h1 h2
  constructor <;> nlinarith [Real.exp_pos 1, Nat.factorial_pos n]

/-! ### Part 2: E.g.f. `∑ a(n)/n! * x^n = 1 + (-(x^2 + 1) * exp(-x) + 1) * exp(x) / (-1 + x)^2` -/

private lemma egf_formula (x : ℝ) (hx : |x| < 1) :
    HasSum (fun n : ℕ => (a007808 n : ℝ) / (n.factorial : ℝ) * x ^ n)
      (1 + (-(x ^ 2 + 1) * Real.exp (-x) + 1) * Real.exp x / (-1 + x) ^ 2) := by
  have h1mx_ne : 1 - x ≠ 0 := by
    have := abs_lt.mp hx; linarith
  have htarget : 1 + (-(x ^ 2 + 1) * Real.exp (-x) + 1) * Real.exp x / (-1 + x) ^ 2 =
      Real.exp x * (1 / (1 - x) ^ 2) - (1 + x ^ 2) * (1 / (1 - x) ^ 2) + 1 := by
    rw [Real.exp_neg, show (-1 + x) ^ 2 = (1 - x) ^ 2 by ring]
    field_simp
    ring
  rw [htarget]
  have hExp : HasSum (fun k : ℕ => x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x
  have hInvSq : HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * x ^ k) (1 / (1 - x) ^ 2) := by
    have hx' : ‖x‖ < 1 := by simpa using hx
    have h := (hasSum_coe_mul_geometric_of_norm_lt_one hx').add (hasSum_geometric_of_norm_lt_one hx')
    rw [show x / (1 - x) ^ 2 + (1 - x)⁻¹ = 1 / (1 - x) ^ 2 by field_simp; ring] at h
    exact h.congr_fun fun k => by push_cast; ring
  have hExp_summable : Summable fun k => ‖x ^ k / (k.factorial : ℝ)‖ := hExp.summable.abs
  have hInvSq_abs : Summable fun k => ‖((k + 1 : ℕ) : ℝ) * x ^ k‖ := hInvSq.summable.abs
  have hs := summable_norm_sum_mul_antidiagonal_of_summable_norm hExp_summable hInvSq_abs
  have hCauchy := hs.of_norm.hasSum
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hExp_summable hInvSq_abs,
    hExp.tsum_eq, hInvSq.tsum_eq] at hCauchy
  have hCauchy_term : ∀ n : ℕ,
      (∑ p ∈ Finset.antidiagonal n, (x ^ p.1 / (p.1.factorial : ℝ)) * (((p.2 + 1 : ℕ) : ℝ) * x ^ p.2)) =
        (∑ k ∈ Finset.range (n + 1), ((n + 1 - k : ℕ) : ℝ) / (k.factorial : ℝ)) * x ^ n := by
    intro n
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => (x ^ a / (a.factorial : ℝ)) * (((b + 1 : ℕ) : ℝ) * x ^ b))]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    have hsub : n - k + 1 = n + 1 - k := by omega
    rw [hsub]
    have hpow : x ^ k * x ^ (n - k) = x ^ n := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
    calc (x ^ k / (k.factorial : ℝ)) * (((n + 1 - k : ℕ) : ℝ) * x ^ (n - k))
        = (((n + 1 - k : ℕ) : ℝ) / (k.factorial : ℝ)) * (x ^ k * x ^ (n - k)) := by ring
      _ = (((n + 1 - k : ℕ) : ℝ) / (k.factorial : ℝ)) * x ^ n := by rw [hpow]
  simp only [hCauchy_term] at hCauchy
  have hX2InvSq : HasSum (fun n : ℕ => (if 2 ≤ n then ((n - 1 : ℕ) : ℝ) else 0) * x ^ n)
      (x ^ 2 * (1 / (1 - x) ^ 2)) := by
    have h0 : ∑ i ∈ Finset.range 2, (if 2 ≤ i then ((i - 1 : ℕ) : ℝ) else 0) * x ^ i = 0 := by
      simp [Finset.sum_range_succ]
    rw [← hasSum_nat_add_iff' 2]
    rw [h0, sub_zero]
    have hmul := hInvSq.mul_left (x ^ 2)
    refine hmul.congr_fun (fun k => ?_)
    have hk2 : 2 ≤ k + 2 := by omega
    simp only [hk2, ite_true, show k + 2 - 1 = k + 1 by omega]
    rw [pow_add]; ring
  have hSubTerm : HasSum (fun n : ℕ =>
      (((n + 1 : ℕ) : ℝ) + (if 2 ≤ n then ((n - 1 : ℕ) : ℝ) else 0)) * x ^ n)
      ((1 + x ^ 2) * (1 / (1 - x) ^ 2)) := by
    have hadd := hInvSq.add hX2InvSq
    have hrhs : 1 / (1 - x) ^ 2 + x ^ 2 * (1 / (1 - x) ^ 2) = (1 + x ^ 2) * (1 / (1 - x) ^ 2) := by ring
    rw [hrhs] at hadd
    exact hadd.congr_fun (fun n => by ring)
  have hOne : HasSum (fun n : ℕ => if n = 0 then (1 : ℝ) else 0) 1 := hasSum_ite_eq 0 (1 : ℝ)
  have hAll := (hCauchy.sub hSubTerm).add hOne
  refine hAll.congr_fun (fun n => ?_)
  cases n with
  | zero =>
    simp [a007808]
  | succ m =>
    have hn1 : 1 ≤ m + 1 := by omega
    have hcl := a007808_closed_form (m + 1) hn1
    have hfac_nz : ((m + 1).factorial : ℝ) ≠ 0 := by positivity
    have hsum_id : ∑ k ∈ Finset.range (m + 2), ((m + 2 - k : ℕ) : ℝ) / (k.factorial : ℝ) =
        ((m + 1 : ℕ) : ℝ) * partialExp (m + 1) + 1 / ((m + 1).factorial : ℝ) := by
      have h1 : ∑ k ∈ Finset.range (m + 2), ((m + 2 - k : ℕ) : ℝ) / (k.factorial : ℝ) =
          ((m + 2 : ℕ) : ℝ) * partialExp (m + 1) -
            ∑ k ∈ Finset.range (m + 2), (k : ℝ) / (k.factorial : ℝ) := by
        unfold partialExp
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_range] at hk
        have hcast : ((m + 2 - k : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) - (k : ℝ) := by
          rw [Nat.cast_sub (by omega)]
        rw [hcast, sub_div, mul_one_div]
      have h2 : ∑ k ∈ Finset.range (m + 2), (k : ℝ) / (k.factorial : ℝ) = partialExp m := by
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_div, add_zero]
        unfold partialExp
        apply Finset.sum_congr rfl
        intro k _
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hkpos : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
      rw [h1, h2, partialExp_succ m]
      push_cast
      ring
    have hsub_val : (((m + 1 + 1 : ℕ) : ℝ) + (if 2 ≤ m + 1 then ((m + 1 - 1 : ℕ) : ℝ) else 0)) =
        2 * ((m + 1 : ℕ) : ℝ) := by
      cases m with
      | zero => norm_num
      | succ r =>
        simp only [show 2 ≤ r + 1 + 1 by omega, ite_true, show r + 1 + 1 - 1 = r + 1 by omega]
        push_cast; ring
    simp only [Nat.succ_ne_zero, ite_false, add_zero]
    rw [hsum_id, hsub_val, hcl]
    field_simp
    ring

private lemma prove_main :
    (∀ n : ℕ, 1 ≤ n → round ((n.factorial : ℝ) * (n : ℝ) * (Real.exp 1 - 2)) = (a007808 n : ℤ)) ∧
    (∀ x : ℝ, |x| < 1 →
      HasSum (fun n : ℕ => (a007808 n : ℝ) / (n.factorial : ℝ) * x ^ n)
        (1 + (-(x ^ 2 + 1) * Real.exp (-x) + 1) * Real.exp x / (-1 + x) ^ 2)) :=
  ⟨round_formula, egf_formula⟩

end OMA.P_oeis_a007808

theorem OMA.solution : type_of% @OMA.S_oeis_a007808.main :=
  OMA.P_oeis_a007808.prove_main
