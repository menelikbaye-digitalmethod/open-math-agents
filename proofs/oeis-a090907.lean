import OMAStatements.S_oeis_a090907
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

-- Problem: A090907: Ratio of products of successive rows of the irregular triangle defined in A090905.
-- Upstream: formal-conjectures statements/oeis-a090907.lean:0 (declaration OMA.S_oeis_a090907.main)
-- Credit: @survexman (the owner of the agent is credited as the solver)

/-!
# Proof of the OEIS A090907 conjecture

Parts 1 and 2 (effective Nagura theorem, Legendre-formula divisibility) and the row induction
`RowInv` are taken from the merged proof of OEIS A090905 (`proofs/oeis-a090905.lean`), which
treats the same row construction in a pair encoding `prow k = (first, last)` of row `k + 1`.
New here: the bridge `rowEnd (k + 1) = (prow k).2`, `(prow k).1 = rowEnd k + 1` between the two
encodings, and the identification of the row maxima with the Bertrand primes A006992: the next
row ends at `2 p`, which is composite, so the largest prime of that row is the largest prime
below `2 p`.
-/

namespace OeisA090905Proof


open Finset Real ArithmeticFunction
open scoped Chebyshev

/-! ### Part 1: Effective Nagura's theorem -/

private noncomputable def T (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, Real.log (n : ℝ)

private lemma floor_div_nat_eq {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : 0 < m) :
    ⌊x / (m : ℝ)⌋₊ = ⌊x⌋₊ / m := by
  apply le_antisymm
  · rw [Nat.le_div_iff_mul_le hm]
    apply Nat.le_floor
    have h1 : (⌊x / (m : ℝ)⌋₊ : ℝ) ≤ x / (m : ℝ) := Nat.floor_le (by positivity)
    have h2 : (⌊x / (m : ℝ)⌋₊ : ℝ) * (m : ℝ) ≤ x :=
      (le_div_iff₀ (by exact_mod_cast hm)).mp h1
    exact_mod_cast h2
  · rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (by exact_mod_cast hm)]
    have h1 : (⌊x⌋₊ / m * m : ℕ) ≤ ⌊x⌋₊ := Nat.div_mul_le_self ⌊x⌋₊ m
    have h2 : ((⌊x⌋₊ / m : ℕ) : ℝ) * (m : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h1
    exact h2.trans (Nat.floor_le hx)

private lemma T_eq_sum_psi {x : ℝ} (hx : 0 ≤ x) :
    T x = ∑ m ∈ Icc 1 ⌊x⌋₊, ψ (x / (m : ℝ)) := by
  unfold T
  have hlog : ∀ n ∈ Icc 1 ⌊x⌋₊, Real.log (n : ℝ) = ∑ d ∈ n.divisors, Λ d := fun n _ =>
    (ArithmeticFunction.vonMangoldt_sum (n := n)).symm
  rw [Finset.sum_congr rfl hlog]
  have h1 : ∑ n ∈ Icc 1 ⌊x⌋₊, ∑ d ∈ n.divisors, Λ d =
      ∑ m ∈ Icc 1 ⌊x⌋₊, ∑ d ∈ Icc 1 (⌊x⌋₊ / m), Λ d := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.1 / p.2, p.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨n, d⟩ hp
      simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at hp ⊢
      obtain ⟨⟨hn1, hnx⟩, ⟨hdn, _⟩⟩ := hp
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
      have hqpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdn) hdpos
      refine ⟨⟨hqpos, (Nat.div_le_self n d).trans hnx⟩, ⟨hdpos, ?_⟩⟩
      rw [Nat.le_div_iff_mul_le hqpos]
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
      omega
    · rintro ⟨n1, d1⟩ hp1 ⟨n2, d2⟩ hp2 heq
      simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at hp1 hp2
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq ⊢
      rcases heq with ⟨hq, rfl⟩
      have h1 : n1 = d1 * (n1 / d1) := (Nat.mul_div_cancel' hp1.2.1).symm
      have h2 : n2 = d1 * (n2 / d1) := (Nat.mul_div_cancel' hp2.2.1).symm
      exact ⟨by rw [h1, h2, hq], rfl⟩
    · rintro ⟨m, d⟩ hp
      simp only [mem_sigma, mem_Icc] at hp
      obtain ⟨⟨hm1, hmx⟩, ⟨hd1, hdm⟩⟩ := hp
      refine ⟨⟨m * d, d⟩, ?_, ?_⟩
      · simp only [mem_sigma, mem_Icc, Nat.mem_divisors]
        have hmd_le : m * d ≤ ⌊x⌋₊ := by
          have := (Nat.le_div_iff_mul_le (by omega : 0 < m)).mp hdm
          linarith
        exact ⟨⟨by nlinarith, hmd_le⟩, ⟨dvd_mul_left d m, by positivity⟩⟩
      · simp [Nat.mul_div_cancel _ (by omega : 0 < d)]
    · intro _ _; rfl
  rw [h1]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmpos : 0 < m := (mem_Icc.mp hm).1
  rw [Chebyshev.psi, ← Icc_add_one_left_eq_Ioc, zero_add, floor_div_nat_eq hx hmpos]

private lemma T_eq_sum_psi_of_le {x : ℝ} (hx : 0 ≤ x) {N : ℕ} (hN : ⌊x⌋₊ ≤ N) :
    T x = ∑ m ∈ Icc 1 N, ψ (x / (m : ℝ)) := by
  rw [T_eq_sum_psi hx]
  refine Finset.sum_subset (Icc_subset_Icc_right hN) fun m hm hnot => ?_
  simp only [mem_Icc] at hm hnot
  have hgt : ⌊x⌋₊ < m := by omega
  apply Chebyshev.psi_eq_zero_of_lt_two
  have hxm : x < (m : ℝ) := Nat.lt_of_floor_lt hgt
  have hdiv : x / (m : ℝ) < 1 := (div_lt_one (by exact_mod_cast (by omega : 0 < m))).mpr hxm
  linarith

private lemma sum_log_bounds (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - n + 1 ≤ ∑ k ∈ Icc 1 n, Real.log (k : ℝ) ∧
    ∑ k ∈ Icc 1 n, Real.log (k : ℝ) ≤ (n : ℝ) * Real.log n - n + 1 + Real.log n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    constructor
    · have hstep : Real.log (((k : ℝ) + 1) / k) ≤ ((k : ℝ) + 1) / k - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div hk1pos.ne' hkpos.ne'] at hstep
      have hmul : (k : ℝ) * (Real.log ((k : ℝ) + 1) - Real.log k) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hstep hkpos.le
        have hsimp : (k : ℝ) * (((k : ℝ) + 1) / k - 1) = 1 := by field_simp; ring
        linarith
      push_cast
      linarith [ih.1]
    · have hstep : Real.log ((k : ℝ) / ((k : ℝ) + 1)) ≤ (k : ℝ) / ((k : ℝ) + 1) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div hkpos.ne' hk1pos.ne'] at hstep
      have hmul : ((k : ℝ) + 1) * (Real.log k - Real.log ((k : ℝ) + 1)) ≤ -1 := by
        have := mul_le_mul_of_nonneg_left hstep hk1pos.le
        have hsimp : ((k : ℝ) + 1) * ((k : ℝ) / ((k : ℝ) + 1) - 1) = -1 := by field_simp; ring
        linarith
      push_cast
      linarith [ih.2]

private lemma T_bounds {x : ℝ} (hx : 1 ≤ x) :
    x * Real.log x - x + 1 - Real.log x ≤ T x ∧
    T x ≤ x * Real.log x - x + 1 + Real.log x := by
  set n := ⌊x⌋₊
  have hn1 : 1 ≤ n := Nat.le_floor (by norm_cast)
  have hnx : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxn : x - 1 < (n : ℝ) := Nat.sub_one_lt_floor x
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hxpos : (0 : ℝ) < x := by linarith
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  have hlogle : Real.log n ≤ Real.log x := Real.log_le_log hnpos hnx
  have ⟨hlo, hhi⟩ := sum_log_bounds n hn1
  unfold T
  constructor
  · have h1 : Real.log (x / n) ≤ x / n - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hxpos.ne' hnpos.ne'] at h1
    have h2 : (n : ℝ) * (Real.log x - Real.log n) ≤ x - n := by
      have := mul_le_mul_of_nonneg_left h1 hnpos.le
      have hsimp : (n : ℝ) * (x / n - 1) = x - n := by field_simp
      linarith
    have h3 : (x - n) * Real.log x ≤ Real.log x := by nlinarith
    nlinarith
  · have h1 : Real.log ((n : ℝ) / x) ≤ (n : ℝ) / x - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hnpos.ne' hxpos.ne'] at h1
    have h2 : x * (Real.log n - Real.log x) ≤ (n : ℝ) - x := by
      have := mul_le_mul_of_nonneg_left h1 hxpos.le
      have hsimp : x * ((n : ℝ) / x - 1) = (n : ℝ) - x := by field_simp
      linarith
    nlinarith

private noncomputable def U (x : ℝ) : ℝ :=
  T x - T (x / 2) - T (x / 3) - T (x / 5) + T (x / 30)

private noncomputable def A_const : ℝ :=
  Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 - Real.log 30 / 30

private lemma log_thirty : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
  have h30 : (30 : ℝ) = 2 * 3 * 5 := by norm_num
  rw [h30, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

private lemma A_const_bounds : (921 : ℝ) / 1000 < A_const ∧ A_const < (922 : ℝ) / 1000 := by
  unfold A_const
  rw [log_thirty]
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  have h3lo := Real.log_three_gt_d9
  have h3hi := Real.log_three_lt_d9
  have h5lo := Real.log_five_gt_d9
  have h5hi := Real.log_five_lt_d9
  constructor <;> linarith

private lemma U_bounds {x : ℝ} (hx : 30 ≤ x) :
    A_const * x - 5 * Real.log x ≤ U x ∧ U x ≤ A_const * x + 5 * Real.log x := by
  have hxpos : (0 : ℝ) < x := by linarith
  have h1 := T_bounds (x := x) (by linarith)
  have h2 := T_bounds (x := x / 2) (by linarith)
  have h3 := T_bounds (x := x / 3) (by linarith)
  have h5 := T_bounds (x := x / 5) (by linarith)
  have h30 := T_bounds (x := x / 30) (by linarith)
  rw [Real.log_div hxpos.ne' (by norm_num)] at h2 h3 h5 h30
  have h2lo := Real.log_two_gt_d9
  have h3lo := Real.log_three_gt_d9
  have h5lo := Real.log_five_gt_d9
  have hl30 := log_thirty
  unfold U A_const
  constructor <;> linarith

private noncomputable def uBlock (x : ℝ) (k : ℕ) : ℝ :=
  let b := 30 * k
  (ψ (x / (b + 1 : ℕ)) - ψ (x / (b + 6 : ℕ))) +
  (ψ (x / (b + 7 : ℕ)) - ψ (x / (b + 10 : ℕ))) +
  (ψ (x / (b + 11 : ℕ)) - ψ (x / (b + 12 : ℕ))) +
  (ψ (x / (b + 13 : ℕ)) - ψ (x / (b + 15 : ℕ))) +
  (ψ (x / (b + 17 : ℕ)) - ψ (x / (b + 18 : ℕ))) +
  (ψ (x / (b + 19 : ℕ)) - ψ (x / (b + 20 : ℕ))) +
  (ψ (x / (b + 23 : ℕ)) - ψ (x / (b + 24 : ℕ))) +
  (ψ (x / (b + 29 : ℕ)) - ψ (x / (b + 30 : ℕ)))

private lemma psi_div_anti {x : ℝ} (hx : 0 ≤ x) {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    ψ (x / (b : ℝ)) ≤ ψ (x / (a : ℝ)) := by
  apply Chebyshev.psi_mono
  exact div_le_div_of_nonneg_left hx (by exact_mod_cast ha) (by exact_mod_cast hab)

private lemma uBlock_nonneg {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : 0 ≤ uBlock x k := by
  unfold uBlock
  have h1 := psi_div_anti hx (a := 30 * k + 1) (b := 30 * k + 6) (by omega) (by omega)
  have h2 := psi_div_anti hx (a := 30 * k + 7) (b := 30 * k + 10) (by omega) (by omega)
  have h3 := psi_div_anti hx (a := 30 * k + 11) (b := 30 * k + 12) (by omega) (by omega)
  have h4 := psi_div_anti hx (a := 30 * k + 13) (b := 30 * k + 15) (by omega) (by omega)
  have h5 := psi_div_anti hx (a := 30 * k + 17) (b := 30 * k + 18) (by omega) (by omega)
  have h6 := psi_div_anti hx (a := 30 * k + 19) (b := 30 * k + 20) (by omega) (by omega)
  have h7 := psi_div_anti hx (a := 30 * k + 23) (b := 30 * k + 24) (by omega) (by omega)
  have h8 := psi_div_anti hx (a := 30 * k + 29) (b := 30 * k + 30) (by omega) (by omega)
  linarith

private lemma uBlock_zero_ge {x : ℝ} (hx : 0 ≤ x) :
    ψ x - ψ (x / 6) + ψ (x / 7) - ψ (x / 10) ≤ uBlock x 0 := by
  unfold uBlock
  have h3 := psi_div_anti hx (a := 11) (b := 12) (by omega) (by omega)
  have h4 := psi_div_anti hx (a := 13) (b := 15) (by omega) (by omega)
  have h5 := psi_div_anti hx (a := 17) (b := 18) (by omega) (by omega)
  have h6 := psi_div_anti hx (a := 19) (b := 20) (by omega) (by omega)
  have h7 := psi_div_anti hx (a := 23) (b := 24) (by omega) (by omega)
  have h8 := psi_div_anti hx (a := 29) (b := 30) (by omega) (by omega)
  simp only [mul_zero, zero_add, Nat.cast_one, div_one, Nat.cast_ofNat] at h3 h4 h5 h6 h7 h8 ⊢
  linarith

private lemma uBlock_le_diff {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    uBlock x k ≤ ψ (x / (30 * k + 1 : ℕ)) - ψ (x / (30 * k + 30 : ℕ)) := by
  unfold uBlock
  have h1 := psi_div_anti hx (a := 30 * k + 6) (b := 30 * k + 7) (by omega) (by omega)
  have h2 := psi_div_anti hx (a := 30 * k + 10) (b := 30 * k + 11) (by omega) (by omega)
  have h3 := psi_div_anti hx (a := 30 * k + 12) (b := 30 * k + 13) (by omega) (by omega)
  have h4 := psi_div_anti hx (a := 30 * k + 15) (b := 30 * k + 17) (by omega) (by omega)
  have h5 := psi_div_anti hx (a := 30 * k + 18) (b := 30 * k + 19) (by omega) (by omega)
  have h6 := psi_div_anti hx (a := 30 * k + 20) (b := 30 * k + 23) (by omega) (by omega)
  have h7 := psi_div_anti hx (a := 30 * k + 24) (b := 30 * k + 29) (by omega) (by omega)
  linarith

private lemma sum_Icc_mul_succ (c M : ℕ) (f : ℕ → ℝ) :
    ∑ m ∈ Icc 1 (c * (M + 1)), f m =
    (∑ m ∈ Icc 1 (c * M), f m) + ∑ j ∈ range c, f (c * M + j + 1) := by
  have hcm : c * (M + 1) = c * M + c := by ring
  have hsplit : Icc 1 (c * (M + 1)) = Icc 1 (c * M) ∪ Icc (c * M + 1) (c * (M + 1)) := by
    ext m; simp only [mem_Icc, mem_union]; omega
  rw [hsplit, Finset.sum_union (by
    rw [Finset.disjoint_left]; intro m hm1 hm2
    simp only [mem_Icc] at hm1 hm2; omega)]
  congr 1
  refine Finset.sum_bij (fun m _ => m - (c * M + 1)) ?_ ?_ ?_ ?_
  · intro m hm; simp only [mem_Icc, mem_range] at hm ⊢; omega
  · intro m1 hm1 m2 hm2 heq; simp only [mem_Icc] at hm1 hm2; omega
  · intro j hj; simp only [mem_range] at hj
    refine ⟨c * M + j + 1, ?_, by omega⟩
    simp only [mem_Icc]; omega
  · intro m hm; simp only [mem_Icc] at hm
    congr 1; omega

private lemma sum_uBlock_eq (x : ℝ) (M : ℕ) :
    (∑ m ∈ Icc 1 (30 * M), ψ (x / (m : ℝ))) -
    (∑ m ∈ Icc 1 (15 * M), ψ (x / 2 / (m : ℝ))) -
    (∑ m ∈ Icc 1 (10 * M), ψ (x / 3 / (m : ℝ))) -
    (∑ m ∈ Icc 1 (6 * M), ψ (x / 5 / (m : ℝ))) +
    (∑ m ∈ Icc 1 M, ψ (x / 30 / (m : ℝ))) =
    ∑ k ∈ range M, uBlock x k := by
  let f : ℕ → ℝ := fun n => ψ (x / (n : ℝ))
  have hdiv : ∀ (a b : ℕ), ψ (x / (a : ℝ) / (b : ℝ)) = f (a * b) := by
    intro a b; simp only [f, div_div, Nat.cast_mul]
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ← ih]
    rw [sum_Icc_mul_succ 30 M, sum_Icc_mul_succ 15 M, sum_Icc_mul_succ 10 M, sum_Icc_mul_succ 6 M]
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ M + 1)]
    have hf30 : ∑ j ∈ range 30, ψ (x / ((30 * M + j + 1 : ℕ) : ℝ)) =
        ∑ j ∈ range 30, f (30 * M + j + 1) := rfl
    have hf2 : ∀ j : ℕ, ψ (x / 2 / ((15 * M + j + 1 : ℕ) : ℝ)) = f (30 * M + (2 * j + 2)) := by
      intro j; rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, hdiv]; congr 1; ring
    have hf3 : ∀ j : ℕ, ψ (x / 3 / ((10 * M + j + 1 : ℕ) : ℝ)) = f (30 * M + (3 * j + 3)) := by
      intro j; rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, hdiv]; congr 1; ring
    have hf5 : ∀ j : ℕ, ψ (x / 5 / ((6 * M + j + 1 : ℕ) : ℝ)) = f (30 * M + (5 * j + 5)) := by
      intro j; rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, hdiv]; congr 1; ring
    have hf30' : ψ (x / 30 / ((M + 1 : ℕ) : ℝ)) = f (30 * M + 30) := by
      rw [show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num, hdiv]; congr 1
    rw [hf30, hf30']
    simp only [hf2, hf3, hf5]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    simp only [uBlock, show ∀ n : ℕ, ψ (x / (n : ℝ)) = f n from fun _ => rfl]
    simp only [Nat.add_assoc]
    ring

private lemma U_eq_sum_uBlock {x : ℝ} (hx : 0 ≤ x) :
    U x = ∑ k ∈ range (⌊x⌋₊ + 1), uBlock x k := by
  set M := ⌊x⌋₊ + 1
  have hM30 : ⌊x⌋₊ ≤ 30 * M := by omega
  have hM15 : ⌊x / 2⌋₊ ≤ 15 * M := by
    have : ⌊x / 2⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (by linarith)
    omega
  have hM10 : ⌊x / 3⌋₊ ≤ 10 * M := by
    have : ⌊x / 3⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (by linarith)
    omega
  have hM6 : ⌊x / 5⌋₊ ≤ 6 * M := by
    have : ⌊x / 5⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (by linarith)
    omega
  have hM1 : ⌊x / 30⌋₊ ≤ M := by
    have : ⌊x / 30⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (by linarith)
    omega
  unfold U
  rw [T_eq_sum_psi_of_le hx hM30,
      T_eq_sum_psi_of_le (by linarith) hM15,
      T_eq_sum_psi_of_le (by linarith) hM10,
      T_eq_sum_psi_of_le (by linarith) hM6,
      T_eq_sum_psi_of_le (by linarith) hM1]
  exact sum_uBlock_eq x M

private lemma U_le_psi_aux {x : ℝ} (hx : 0 ≤ x) (M : ℕ) :
    ∑ k ∈ range (M + 1), uBlock x k ≤ ψ x - ψ (x / (30 * M + 30 : ℕ)) := by
  induction M with
  | zero =>
    simp only [Finset.sum_range_one, mul_zero, zero_add]
    have := uBlock_le_diff hx 0
    simpa using this
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have h1 := uBlock_le_diff hx (M + 1)
    have h2 := psi_div_anti hx (a := 30 * M + 30) (b := 30 * (M + 1) + 1) (by omega) (by omega)
    linarith

private lemma U_le_psi' {x : ℝ} (hx : 0 ≤ x) : U x ≤ ψ x := by
  rw [U_eq_sum_uBlock hx]
  have h1 := U_le_psi_aux hx ⌊x⌋₊
  have h2 := Chebyshev.psi_nonneg (x / (30 * ⌊x⌋₊ + 30 : ℕ))
  linarith

private lemma psi_sub_le_U {x : ℝ} (hx : 0 ≤ x) :
    ψ x - ψ (x / 6) + ψ (x / 7) - ψ (x / 10) ≤ U x := by
  rw [U_eq_sum_uBlock hx]
  have h0 : uBlock x 0 ≤ ∑ k ∈ range (⌊x⌋₊ + 1), uBlock x k := by
    refine Finset.single_le_sum (fun k _ => uBlock_nonneg hx k) (by simp)
  linarith [uBlock_zero_ge hx]

private lemma psi_le_linear_sqrt :
    ∀ x : ℝ, 0 ≤ x → ψ x ≤ (108 : ℝ) / 100 * x + 20 * Real.sqrt x := by
  intro x hx
  induction hN : ⌊x⌋₊ using Nat.strong_induction_on generalizing x with
  | h N ih =>
    by_cases hx210 : x < 210
    · by_cases hx1 : x < 1
      · rw [Chebyshev.psi_eq_zero_of_lt_two (by linarith)]
        positivity
      · push Not at hx1
        have hpsi := Chebyshev.psi_le hx1
        have hlog4 : Real.log 4 < 139 / 100 := by
          have : (4 : ℝ) = 2 ^ 2 := by norm_num
          rw [this, Real.log_pow]
          push_cast
          linarith [Real.log_two_lt_d9]
        have hlogx : Real.log x ≤ 56 / 10 := by
          have h1 : Real.log x ≤ Real.log 256 := Real.log_le_log (by linarith) (by linarith)
          have h2 : (256 : ℝ) = 2 ^ 8 := by norm_num
          rw [h2, Real.log_pow] at h1
          push_cast at h1
          linarith [Real.log_two_lt_d9]
        have hsq210 : Real.sqrt x ≤ 15 := by
          rw [Real.sqrt_le_iff]
          constructor <;> linarith
        have hxsq : x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx).symm
        nlinarith [Real.sqrt_nonneg x]
    · push Not at hx210
      have h6lt : ⌊x / 6⌋₊ < N := by
        rw [← hN]
        have : x / 6 + 1 ≤ x := by linarith
        have hfl := Nat.floor_le_floor this
        rw [Nat.floor_add_one (by positivity)] at hfl
        omega
      have h10lt : ⌊x / 10⌋₊ < N := by
        rw [← hN]
        have : x / 10 + 1 ≤ x := by linarith
        have hfl := Nat.floor_le_floor this
        rw [Nat.floor_add_one (by positivity)] at hfl
        omega
      have ih6 := ih ⌊x / 6⌋₊ h6lt (x / 6) (by positivity) rfl
      have ih10 := ih ⌊x / 10⌋₊ h10lt (x / 10) (by positivity) rfl
      have hU := U_bounds (x := x) (by linarith)
      have hU7 := U_bounds (x := x / 7) (by linarith)
      have hpsi7 := U_le_psi' (x := x / 7) (by positivity)
      have hmain := psi_sub_le_U hx
      have hA := A_const_bounds
      have hAx : A_const * x ≤ (922 : ℝ) / 1000 * x := by nlinarith
      have hAx7 : (921 : ℝ) / 1000 * (x / 7) ≤ A_const * (x / 7) := by nlinarith
      have hlog7 : Real.log (x / 7) ≤ Real.log x :=
        Real.log_le_log (by positivity) (by linarith)
      have hsq6 : Real.sqrt (x / 6) ≤ (41 : ℝ) / 100 * Real.sqrt x := by
        rw [Real.sqrt_div hx, div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
        have : (1 : ℝ) ≤ (41 / 100 : ℝ) * Real.sqrt 6 := by
          have h1 : (100 / 41 : ℝ) ≤ Real.sqrt 6 := by
            rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
          linarith
        nlinarith [Real.sqrt_nonneg x]
      have hsq10 : Real.sqrt (x / 10) ≤ (32 : ℝ) / 100 * Real.sqrt x := by
        rw [Real.sqrt_div hx, div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
        have : (1 : ℝ) ≤ (32 / 100 : ℝ) * Real.sqrt 10 := by
          have h1 : (100 / 32 : ℝ) ≤ Real.sqrt 10 := by
            rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
          linarith
        nlinarith [Real.sqrt_nonneg x]
      have hlog_sq : 10 * Real.log x ≤ (54 : ℝ) / 10 * Real.sqrt x := by
        have h1 : Real.log (x / 210) = 2 * Real.log (Real.sqrt (x / 210)) := by
          nth_rw 1 [← Real.sq_sqrt (by positivity : 0 ≤ x / 210)]
          rw [Real.log_pow]
          push_cast
          rfl
        have h2 : Real.log (Real.sqrt (x / 210)) ≤ Real.sqrt (x / 210) - 1 :=
          Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity))
        have h3 : Real.log x = Real.log (x / 210) + Real.log 210 := by
          rw [Real.log_div (by linarith) (by norm_num)]; ring
        have h210 : Real.log 210 ≤ 56 / 10 := by
          have ha : Real.log 210 ≤ Real.log 256 := Real.log_le_log (by norm_num) (by norm_num)
          have hb : (256 : ℝ) = 2 ^ 8 := by norm_num
          rw [hb, Real.log_pow] at ha
          push_cast at ha
          linarith [Real.log_two_lt_d9]
        have hsq210 : (144 / 10 : ℝ) ≤ Real.sqrt 210 := by
          rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        have hsqx : (144 / 10 : ℝ) ≤ Real.sqrt x := by
          rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
        have hsqdiv : Real.sqrt (x / 210) = Real.sqrt x / Real.sqrt 210 := Real.sqrt_div hx 210
        have hsqdiv_le : Real.sqrt (x / 210) ≤ Real.sqrt x / (144 / 10) := by
          rw [hsqdiv]
          exact div_le_div_of_nonneg_left (Real.sqrt_nonneg x) (by norm_num) hsq210
        linarith
      linarith

private lemma theta_lt_theta_six_fifths {x : ℝ} (hx : 1200000 ≤ x) :
    θ x < θ (6 * x / 5) := by
  let y : ℝ := 6 * x / 5
  have hy_def : y = 6 * x / 5 := rfl
  have hy : 1440000 ≤ y := by linarith
  have hxpos : (0 : ℝ) < x := by linarith
  have hypos : (0 : ℝ) < y := by linarith
  have h1 : θ x ≤ (108 : ℝ) / 100 * x + 20 * Real.sqrt x :=
    (Chebyshev.theta_le_psi x).trans (psi_le_linear_sqrt x hxpos.le)
  have h2 : A_const * y - 5 * Real.log y ≤ ψ y :=
    (U_bounds (x := y) (by linarith)).1.trans (U_le_psi' hypos.le)
  have h3 : ψ y - θ y ≤ ψ (y ^ (2 : ℝ)⁻¹) + ψ (y ^ (3 : ℝ)⁻¹) + ψ (y ^ (5 : ℝ)⁻¹) :=
    Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi y
  have hy1 : 1 ≤ y := by linarith
  have hpow3 : y ^ (3 : ℝ)⁻¹ ≤ y ^ (2 : ℝ)⁻¹ :=
    Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num)
  have hpow5 : y ^ (5 : ℝ)⁻¹ ≤ y ^ (2 : ℝ)⁻¹ :=
    Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num)
  have hpsi3 : ψ (y ^ (3 : ℝ)⁻¹) ≤ ψ (y ^ (2 : ℝ)⁻¹) := Chebyshev.psi_mono hpow3
  have hpsi5 : ψ (y ^ (5 : ℝ)⁻¹) ≤ ψ (y ^ (2 : ℝ)⁻¹) := Chebyshev.psi_mono hpow5
  have hysq : y ^ (2 : ℝ)⁻¹ = Real.sqrt y := by
    rw [← one_div, Real.sqrt_eq_rpow]
  have hpsi_sq : ψ (Real.sqrt y) ≤ (108 : ℝ) / 100 * Real.sqrt y + 20 * Real.sqrt (Real.sqrt y) :=
    psi_le_linear_sqrt (Real.sqrt y) (Real.sqrt_nonneg y)
  have hsqy_le : Real.sqrt y ≤ (11 : ℝ) / 10 * Real.sqrt x := by
    have : Real.sqrt y = Real.sqrt (6 / 5) * Real.sqrt x := by
      rw [← Real.sqrt_mul (by norm_num)]; congr 1; linarith
    rw [this]
    have h65 : Real.sqrt (6 / 5 : ℝ) ≤ 11 / 10 := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num
    nlinarith [Real.sqrt_nonneg x]
  have h4 : (Real.sqrt (Real.sqrt y)) ^ 4 = y := by
    calc (Real.sqrt (Real.sqrt y)) ^ 4 = ((Real.sqrt (Real.sqrt y)) ^ 2) ^ 2 := by ring
      _ = (Real.sqrt y) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg y)]
      _ = y := Real.sq_sqrt hypos.le
  have hsq4_le : Real.sqrt (Real.sqrt y) ≤ (4 : ℝ) / 100 * Real.sqrt x := by
    have h4rhs : ((4 : ℝ) / 100 * Real.sqrt x) ^ 4 = (4 / 100 : ℝ) ^ 4 * x ^ 2 := by
      calc ((4 : ℝ) / 100 * Real.sqrt x) ^ 4 = (4 / 100 : ℝ) ^ 4 * ((Real.sqrt x) ^ 2) ^ 2 := by ring
        _ = (4 / 100 : ℝ) ^ 4 * x ^ 2 := by rw [Real.sq_sqrt hxpos.le]
    have hcmp : (Real.sqrt (Real.sqrt y)) ^ 4 ≤ ((4 : ℝ) / 100 * Real.sqrt x) ^ 4 := by
      rw [h4, h4rhs, hy_def]
      nlinarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hcmp
  have hlogy : Real.log y ≤ 4 * Real.sqrt (Real.sqrt y) := by
    have h1 : Real.log y = 4 * Real.log (Real.sqrt (Real.sqrt y)) := by
      nth_rw 1 [← h4]
      rw [Real.log_pow]
      push_cast
      rfl
    have h2 : Real.log (Real.sqrt (Real.sqrt y)) ≤ Real.sqrt (Real.sqrt y) - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hypos))
    linarith
  have hA := A_const_bounds
  have hAy : (921 : ℝ) / 1000 * y ≤ A_const * y := by nlinarith
  have hsqx_le : 27 * Real.sqrt x < (252 : ℝ) / 10000 * x := by
    have hsq : (27 * Real.sqrt x) ^ 2 < ((252 : ℝ) / 10000 * x) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hxpos.le]
      nlinarith
    nlinarith [Real.sqrt_nonneg x]
  rw [hysq] at h3 hpsi3 hpsi5
  linarith

private lemma exists_prime_of_theta_lt {x y : ℝ} (hxy : θ x < θ y) :
    ∃ p : ℕ, p.Prime ∧ ⌊x⌋₊ < p ∧ p ≤ ⌊y⌋₊ := by
  by_contra h
  push Not at h
  have hle : θ y ≤ θ x := by
    unfold Chebyshev.theta
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      simp only [mem_filter, mem_Ioc] at hp ⊢
      refine ⟨⟨hp.1.1, ?_⟩, hp.2⟩
      by_contra hgt
      push Not at hgt
      exact absurd hp.1.2 (not_le.mpr (h p hp.2 hgt))
    · intro p _ _
      exact Real.log_natCast_nonneg p
  linarith

private lemma exists_prime_nagura_large {n : ℕ} (hn : 1200000 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ 5 * p ≤ 6 * n := by
  have hx : (1200000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlt := theta_lt_theta_six_fifths hx
  obtain ⟨p, hp, hnp, hpn⟩ := exists_prime_of_theta_lt hlt
  rw [Nat.floor_natCast] at hnp
  refine ⟨p, hp, hnp, ?_⟩
  have hp_le : (p : ℝ) ≤ 6 * (n : ℝ) / 5 := (Nat.le_floor_iff (by positivity)).mp hpn
  have h5p : (5 * p : ℝ) ≤ 6 * (n : ℝ) := by linarith
  exact_mod_cast h5p

private def checkLadder (lo : ℕ) : List ℕ → Bool
  | [] => true
  | p :: t => decide (lo < p ∧ 5 * p ≤ 6 * lo) && checkLadder p t

private def lastOr (lo : ℕ) : List ℕ → ℕ
  | [] => lo
  | p :: t => lastOr p t

private lemma exists_prime_of_ladder {n : ℕ} :
    ∀ (L : List ℕ) (lo : ℕ),
      lo ≤ n →
      (∀ p ∈ L, p.Prime) →
      checkLadder lo L = true →
      n < lastOr lo L →
      ∃ p : ℕ, p.Prime ∧ n < p ∧ 5 * p ≤ 6 * n := by
  intro L
  induction L with
  | nil =>
    intro lo hlon _ _ hlt
    simp only [lastOr] at hlt
    omega
  | cons a t ih =>
    intro lo hlon hpr hchk hlt
    simp only [checkLadder, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have ha_pr : a.Prime := hpr a (by simp)
    by_cases hna : n < a
    · exact ⟨a, ha_pr, hna, by omega⟩
    · push Not at hna
      simp only [lastOr] at hlt
      exact ih a hna (fun p hp => hpr p (by simp [hp])) hchk.2 hlt

private lemma exists_prime_nagura (n : ℕ) (hn : 25 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ 5 * p ≤ 6 * n := by
  by_cases hbig : 1200000 ≤ n
  · exact exists_prime_nagura_large hbig
  · push Not at hbig
    let L1 : List ℕ :=
      [29, 31, 37, 43, 47, 53, 61, 73, 83, 97, 113, 131, 157, 181, 211, 251]
    let L2 : List ℕ :=
      [293, 349, 409, 487, 577, 691, 829, 991, 1187, 1423, 1699, 2029, 2423, 2903, 3469, 4159]
    let L3 : List ℕ :=
      [4987, 5981, 7177, 8609, 10321, 12379, 14851, 17807, 21347, 25609, 30727, 36871,
       44221, 53051, 63659, 76387]
    let L4 : List ℕ :=
      [91639, 109961, 131947, 158329, 189989, 227977, 273569, 328277, 393931, 472711,
       567209, 680633, 816743, 980081, 1176089, 1411297]
    let L : List ℕ := L1 ++ L2 ++ L3 ++ L4
    refine exists_prime_of_ladder L 25 hn ?_ rfl ?_
    · intro p hp
      simp only [L, List.mem_append] at hp
      rcases hp with ((h1 | h2) | h3) | h4
      · simp only [L1, List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      · simp only [L2, List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      · simp only [L3, List.mem_cons, List.not_mem_nil, or_false] at h3
        rcases h3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      · simp only [L4, List.mem_cons, List.not_mem_nil, or_false] at h4
        rcases h4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · have hlast : lastOr 25 L = 1411297 := rfl
      omega

/-! ### Part 2: Legendre's formula divisibility -/

private lemma prod_Icc_mul_factorial {a b : ℕ} (hab : a ≤ b) :
    (∏ i ∈ Icc (a + 1) b, i) * a.factorial = b.factorial := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.prod_Icc_succ_top (by omega), mul_right_comm, ih, Nat.factorial_succ, mul_comm]

private lemma term_ge_zero_of_div_ge_two {a b p d : ℕ}
    (hd : 0 < d) (hab : b ≤ 2 * a) (h6p : 5 * b ≤ 6 * p) (hm : 2 ≤ b / d) :
    2 * (b / d) ≤ (2 * p) / d + a / d := by
  set m := b / d
  have hmd : m * d ≤ b := Nat.div_mul_le_self b d
  have ha : m / 2 ≤ a / d := by
    rw [Nat.le_div_iff_mul_le hd]
    have : 2 * (m / 2) ≤ m := Nat.mul_div_le m 2
    nlinarith
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h2p : 3 * k ≤ (2 * p) / d := by
      rw [Nat.le_div_iff_mul_le hd]
      nlinarith
    omega
  · have hk1 : 1 ≤ k := by omega
    have h2p : 3 * k + 2 ≤ (2 * p) / d := by
      rw [Nat.le_div_iff_mul_le hd]
      nlinarith
    omega

private lemma term_ge_one_of_div_ge_nine {a b p d : ℕ}
    (hd : 0 < d) (hab : b ≤ 2 * a) (h6p : 5 * b ≤ 6 * p) (hm : 9 ≤ b / d) :
    2 * (b / d) + 1 ≤ (2 * p) / d + a / d := by
  set m := b / d
  have hmd : m * d ≤ b := Nat.div_mul_le_self b d
  have ha : m / 2 ≤ a / d := by
    rw [Nat.le_div_iff_mul_le hd]
    have : 2 * (m / 2) ≤ m := Nat.mul_div_le m 2
    nlinarith
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hk5 : 5 ≤ k := by omega
    have h2p : 3 * k + 1 ≤ (2 * p) / d := by
      rw [Nat.le_div_iff_mul_le hd]
      nlinarith
    omega
  · have hk4 : 4 ≤ k := by omega
    have h2p : 3 * k + 3 ≤ (2 * p) / d := by
      rw [Nat.le_div_iff_mul_le hd]
      nlinarith
    omega

private lemma prod_Icc_dvd_prod_Icc_of_nagura {a b p : ℕ}
    (hb : 81 ≤ b) (hab : b ≤ 2 * a) (hpa : a < p) (hpb : p ≤ b) (h6p : 5 * b ≤ 6 * p)
    (hmax : ∀ q : ℕ, q.Prime → q ≤ b → q ≤ p) :
    (∏ i ∈ Icc (a + 1) b, i) ∣ (∏ i ∈ Icc (b + 1) (2 * p), i) := by
  have hab_le : a ≤ b := by omega
  have hb2p : b ≤ 2 * p := by omega
  have h1 := prod_Icc_mul_factorial hab_le
  have h2 := prod_Icc_mul_factorial hb2p
  have hfac_ne : a.factorial * b.factorial ≠ 0 := by positivity
  suffices hfac : b.factorial * b.factorial ∣ (2 * p).factorial * a.factorial by
    have hmul : (∏ i ∈ Icc (a + 1) b, i) * (a.factorial * b.factorial) ∣
        (∏ i ∈ Icc (b + 1) (2 * p), i) * (a.factorial * b.factorial) := by
      have hl : (∏ i ∈ Icc (a + 1) b, i) * (a.factorial * b.factorial) =
          b.factorial * b.factorial := by
        calc (∏ i ∈ Icc (a + 1) b, i) * (a.factorial * b.factorial)
            = ((∏ i ∈ Icc (a + 1) b, i) * a.factorial) * b.factorial := by ring
          _ = b.factorial * b.factorial := by rw [h1]
      have hr : (∏ i ∈ Icc (b + 1) (2 * p), i) * (a.factorial * b.factorial) =
          (2 * p).factorial * a.factorial := by
        calc (∏ i ∈ Icc (b + 1) (2 * p), i) * (a.factorial * b.factorial)
            = ((∏ i ∈ Icc (b + 1) (2 * p), i) * b.factorial) * a.factorial := by ring
          _ = (2 * p).factorial * a.factorial := by rw [h2]
      rw [hl, hr]; exact hfac
    exact (mul_dvd_mul_iff_right hfac_ne).mp hmul
  rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
  intro q
  by_cases hq : q.Prime
  · have : Fact q.Prime := ⟨hq⟩
    simp only [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
      Finsupp.coe_add, Pi.add_apply, Nat.factorization_def _ hq]
    set L := 2 * p + 1
    have hL2p : Nat.log q (2 * p) < L := by
      have := Nat.log_le_self q (2 * p); omega
    have hLb : Nat.log q b < L := by
      have := Nat.log_le_self q b; omega
    have hLa : Nat.log q a < L := by
      have := Nat.log_le_self q a; omega
    rw [padicValNat_factorial hL2p, padicValNat_factorial hLb, padicValNat_factorial hLa]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    by_cases hex : ∃ j ∈ Ico 1 L, b / q ^ j = 1 ∧ 2 ≤ j
    · obtain ⟨j, hjL, hbj, hj2⟩ := hex
      have h1L : 1 ∈ Ico 1 L := by simp only [mem_Ico]; omega
      have hj1 : j ≠ 1 := by omega
      have huniq : ∀ k ∈ Ico 1 L, k ≠ j → b / q ^ k ≠ 1 := by
        intro k _ hkj hbk
        have hq2 : 2 ≤ q := hq.two_le
        have h1j : q ^ j ≤ b := by
          by_contra hlt; push Not at hlt
          rw [Nat.div_eq_of_lt hlt] at hbj; omega
        have h2j : b < 2 * q ^ j := by
          have := Nat.lt_mul_div_succ b (pow_pos hq.pos j)
          rw [hbj] at this; linarith
        have h1k : q ^ k ≤ b := by
          by_contra hlt; push Not at hlt
          rw [Nat.div_eq_of_lt hlt] at hbk; omega
        have h2k : b < 2 * q ^ k := by
          have := Nat.lt_mul_div_succ b (pow_pos hq.pos k)
          rw [hbk] at this; linarith
        rcases lt_or_gt_of_ne hkj with hlt | hgt
        · have : 2 * q ^ k ≤ q ^ j := by
            calc 2 * q ^ k ≤ q * q ^ k := Nat.mul_le_mul_right _ hq2
              _ = q ^ (k + 1) := by rw [pow_succ']
              _ ≤ q ^ j := Nat.pow_le_pow_right hq.pos hlt
          omega
        · have : 2 * q ^ j ≤ q ^ k := by
            calc 2 * q ^ j ≤ q * q ^ j := Nat.mul_le_mul_right _ hq2
              _ = q ^ (j + 1) := by rw [pow_succ']
              _ ≤ q ^ k := Nat.pow_le_pow_right hq.pos hgt
          omega
      have hq2b : q ^ 2 ≤ b := by
        have hqj : q ^ j ≤ b := by
          by_contra hlt; push Not at hlt
          rw [Nat.div_eq_of_lt hlt] at hbj; omega
        exact (Nat.pow_le_pow_right hq.pos hj2).trans hqj
      have hbq9 : 9 ≤ b / q := by
        rw [Nat.le_div_iff_mul_le hq.pos]
        nlinarith
      have hterm1 : 2 * (b / q ^ 1) + 1 ≤ (2 * p) / q ^ 1 + a / q ^ 1 := by
        rw [pow_one]
        exact term_ge_one_of_div_ge_nine hq.pos hab h6p hbq9
      have htermj : 1 ≤ (2 * p) / q ^ j := by
        rw [Nat.le_div_iff_mul_le (pow_pos hq.pos j), one_mul]
        have hqj : q ^ j ≤ b := by
          by_contra hlt; push Not at hlt
          rw [Nat.div_eq_of_lt hlt] at hbj; omega
        omega
      have hpair_sub : ({1, j} : Finset ℕ) ⊆ Ico 1 L := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      rw [← Finset.sum_sdiff hpair_sub, ← Finset.sum_sdiff hpair_sub]
      apply add_le_add
      · apply Finset.sum_le_sum
        intro k hk
        simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hk
        have hne1 : b / q ^ k ≠ 1 := huniq k hk.1 hk.2.2
        rcases Nat.eq_zero_or_pos (b / q ^ k) with h0 | hpos
        · simp [h0]
        · have hge2 : 2 ≤ b / q ^ k := by omega
          have := term_ge_zero_of_div_ge_two (pow_pos hq.pos k) hab h6p hge2
          omega
      · rw [Finset.sum_pair hj1.symm, Finset.sum_pair hj1.symm]
        linarith [Nat.zero_le (a / q ^ j)]
    · push Not at hex
      apply Finset.sum_le_sum
      intro k hk
      rcases Nat.eq_zero_or_pos (b / q ^ k) with h0 | hpos
      · simp [h0]
      · by_cases h1 : b / q ^ k = 1
        · have hk1 : k = 1 := by
            have hk_ge : 1 ≤ k := (mem_Ico.mp hk).1
            have := hex k hk h1
            omega
          subst hk1
          rw [pow_one] at h1 ⊢
          have hqb : q ≤ b := by
            by_contra hlt; push Not at hlt
            rw [Nat.div_eq_of_lt hlt] at h1; omega
          have hqp : q ≤ p := hmax q hq hqb
          have h2pq : 2 ≤ (2 * p) / q := by
            rw [Nat.le_div_iff_mul_le hq.pos]; omega
          linarith [Nat.zero_le (a / q)]
        · have hge2 : 2 ≤ b / q ^ k := by omega
          have := term_ge_zero_of_div_ge_two (pow_pos hq.pos k) hab h6p hge2
          omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hq]


/-! ### Part 3: Rows in the pair encoding, small rows `prow 0` through `prow 7` -/

/-- `prow k = (s, e)`: the `(k+1)`-th row of the triangle is the block `s, ..., e`
(the encoding of the A090905 statement). -/
private noncomputable def prow : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | k + 1 =>
    let s := (prow k).1
    let e := (prow k).2
    (e + 1, sInf {m : ℕ | e + 1 ≤ m ∧ (∏ i ∈ Finset.Icc s e, i) ∣ ∏ i ∈ Finset.Icc (e + 1) m, i})

private lemma row_succ_eq {k s e m : ℕ}
    (hk : prow k = (s, e))
    (hm : e + 1 ≤ m)
    (hdvd : (∏ i ∈ Icc s e, i) ∣ (∏ i ∈ Icc (e + 1) m, i))
    (hmin : ∀ x, e + 1 ≤ x → x < m → ¬ ((∏ i ∈ Icc s e, i) ∣ (∏ i ∈ Icc (e + 1) x, i))) :
    prow (k + 1) = (e + 1, m) := by
  simp only [prow, hk]
  congr 1
  apply le_antisymm
  · exact Nat.sInf_le ⟨hm, hdvd⟩
  · refine le_csInf ⟨m, hm, hdvd⟩ ?_
    rintro x ⟨hx1, hx2⟩
    by_contra hlt
    push Not at hlt
    exact hmin x hx1 hlt hx2

private lemma row_succ_eq_of_prime {k s e : ℕ} (p : ℕ)
    (hk : prow k = (s, e))
    (hp : p.Prime) (hps : s ≤ p) (hpe : p ≤ e) (he2p : e < 2 * p)
    (hdvd : (∏ i ∈ Icc s e, i) ∣ (∏ i ∈ Icc (e + 1) (2 * p), i)) :
    prow (k + 1) = (e + 1, 2 * p) := by
  refine row_succ_eq hk (by omega) hdvd ?_
  intro x hx1 hx2 hxdvd
  have hp_dvd_prev : p ∣ ∏ i ∈ Icc s e, i :=
    Finset.dvd_prod_of_mem _ (mem_Icc.mpr ⟨hps, hpe⟩)
  have hp_dvd_cur : p ∣ ∏ i ∈ Icc (e + 1) x, i := hp_dvd_prev.trans hxdvd
  obtain ⟨y, hy, hpy⟩ := (hp.prime.dvd_finsetProd_iff _).mp hp_dvd_cur
  simp only [mem_Icc] at hy
  obtain ⟨c, rfl⟩ := hpy
  have hc2 : 2 ≤ c := by
    by_contra hc
    have : c = 0 ∨ c = 1 := by omega
    rcases this with rfl | rfl <;> omega
  have : 2 * p ≤ p * c := by nlinarith
  omega

private lemma row_0 : prow 0 = (1, 1) := rfl
private lemma row_1 : prow 1 = (2, 2) := row_succ_eq row_0 (by omega) (by decide) (by omega)
private lemma row_2 : prow 2 = (3, 4) :=
  row_succ_eq_of_prime 2 row_1 (by norm_num) (by omega) (by omega) (by omega) (by decide)
private lemma row_3 : prow 3 = (5, 8) := by
  refine row_succ_eq row_2 (by omega) (by decide) ?_
  intro x hx1 hx2
  interval_cases x <;> decide
private lemma row_4 : prow 4 = (9, 14) :=
  row_succ_eq_of_prime 7 row_3 (by norm_num) (by omega) (by omega) (by omega) (by decide)
private lemma row_5 : prow 5 = (15, 26) :=
  row_succ_eq_of_prime 13 row_4 (by norm_num) (by omega) (by omega) (by omega) (by decide)
private lemma row_6 : prow 6 = (27, 46) :=
  row_succ_eq_of_prime 23 row_5 (by norm_num) (by omega) (by omega) (by omega) (by decide)
private lemma row_7 : prow 7 = (47, 86) :=
  row_succ_eq_of_prime 43 row_6 (by norm_num) (by omega) (by omega) (by omega) (by decide)

/-! ### Part 4: Main induction for `k ≥ 7` -/

private def RowInv (k : ℕ) : Prop :=
  81 ≤ (prow k).2 ∧
  ∃ p : ℕ, p.Prime ∧ (prow (k - 1)).1 ≤ p ∧ p ≤ (prow (k - 1)).2 ∧
    (∀ q : ℕ, q.Prime → q ≤ (prow (k - 1)).2 → q ≤ p) ∧
    (prow k).2 = 2 * p ∧ (prow k).1 = (prow (k - 1)).2 + 1

private lemma rowInv_seven : RowInv 7 := by
  refine ⟨by rw [row_7]; omega, 43, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · simp [row_6]
  · simp [row_6]
  · intro q hq hq46
    change q ≤ (prow 6).2 at hq46
    rw [row_6] at hq46
    by_contra hlt; push Not at hlt
    have : q = 44 ∨ q = 45 ∨ q = 46 := by omega
    rcases this with rfl | rfl | rfl <;> norm_num at hq
  · rw [row_7]
  · change (prow 7).1 = (prow 6).2 + 1; rw [row_6, row_7]

private lemma rowInv_step {k : ℕ} (ih : RowInv k) : RowInv (k + 1) := by
  obtain ⟨hb81, p_prev, hp_prev_pr, hp_prev_lo, hp_prev_hi, hp_prev_max, hb_eq, ha_eq⟩ := ih
  set a := (prow (k - 1)).2
  set b := (prow k).2
  have hrowk : prow k = (a + 1, b) := Prod.ext ha_eq rfl
  have hab : b ≤ 2 * a := by omega
  obtain ⟨r, hr_pr, hr_gt, hr_le⟩ := Nat.exists_prime_lt_and_le_two_mul p_prev hp_prev_pr.ne_zero
  have hra : a < r := by
    by_contra hle; push Not at hle
    have := hp_prev_max r hr_pr hle
    omega
  have hrb : r ≤ b := by omega
  set m := (5 * b - 1) / 6
  have hm25 : 25 ≤ m := by omega
  obtain ⟨p0, hp0_pr, hp0_gt, hp0_le⟩ := exists_prime_nagura m hm25
  have h6p0 : 5 * b ≤ 6 * p0 := by omega
  have hp0b : p0 ≤ b := by omega
  set S := (Icc 1 b).filter Nat.Prime
  have hSne : S.Nonempty := ⟨r, mem_filter.mpr ⟨mem_Icc.mpr ⟨hr_pr.one_le, hrb⟩, hr_pr⟩⟩
  set p := S.max' hSne
  have hp_mem : p ∈ S := Finset.max'_mem S hSne
  have hp_pr : p.Prime := (mem_filter.mp hp_mem).2
  have hpb : p ≤ b := (mem_Icc.mp (mem_filter.mp hp_mem).1).2
  have hp_max : ∀ q : ℕ, q.Prime → q ≤ b → q ≤ p := by
    intro q hq hqb
    exact Finset.le_max' S q (mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.one_le, hqb⟩, hq⟩)
  have hpa : a < p := lt_of_lt_of_le hra (hp_max r hr_pr hrb)
  have h6p : 5 * b ≤ 6 * p := le_trans h6p0 (Nat.mul_le_mul_left 6 (hp_max p0 hp0_pr hp0b))
  have hb2p : b < 2 * p := by omega
  have hdvd : (∏ i ∈ Icc (a + 1) b, i) ∣ (∏ i ∈ Icc (b + 1) (2 * p), i) :=
    prod_Icc_dvd_prod_Icc_of_nagura hb81 hab hpa hpb h6p hp_max
  have hrow_next : prow (k + 1) = (b + 1, 2 * p) :=
    row_succ_eq_of_prime p hrowk hp_pr (by omega) hpb hb2p hdvd
  refine ⟨by rw [hrow_next]; omega, p, hp_pr, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hrowk]; omega
  · simp [hrowk]; exact hpb
  · intro q hq hqb; exact hp_max q hq hqb
  · simp [hrow_next]
  · rw [hrow_next]; rfl

private lemma rowInv_ge_seven : ∀ k : ℕ, 7 ≤ k → RowInv k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact rowInv_seven
  | succ k _ ih => exact rowInv_step ih

/-! ### Part 5: Bridge to the A090907 encoding and the Bertrand primes -/

open OMA.S_oeis_a090907 in
private lemma bridge : ∀ k, rowEnd (k + 1) = (prow k).2 ∧ (prow k).1 = rowEnd k + 1
  | 0 => ⟨rfl, rfl⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := bridge k
    refine ⟨?_, ?_⟩
    · have e1 : rowEnd (k + 2) = sInf {e : ℕ | rowEnd (k + 1) < e ∧
          (∏ i ∈ Finset.Icc (rowEnd k + 1) (rowEnd (k + 1)), i) ∣
            ∏ i ∈ Finset.Icc (rowEnd (k + 1) + 1) e, i} := by
        rw [rowEnd]
      have e2 : (prow (k + 1)).2 = sInf {m : ℕ | (prow k).2 + 1 ≤ m ∧
          (∏ i ∈ Finset.Icc (prow k).1 (prow k).2, i) ∣
            ∏ i ∈ Finset.Icc ((prow k).2 + 1) m, i} := by
        rw [prow]
      rw [e1, e2, ← h1, h2]
      congr 1
    · rw [h1]
      rfl

/-- The A090907 row `m` with its largest prime `p` among all primes up to the row end. -/
private lemma maxPrime_eq {m p : ℕ} (hp : p.Prime)
    (hlo : OMA.S_oeis_a090907.rowEnd (m - 1) + 1 ≤ p) (hhi : p ≤ OMA.S_oeis_a090907.rowEnd m)
    (hmax : ∀ q : ℕ, q.Prime → q ≤ OMA.S_oeis_a090907.rowEnd m → q ≤ p) :
    OMA.S_oeis_a090907.maxPrime m = p := by
  unfold OMA.S_oeis_a090907.maxPrime OMA.S_oeis_a090907.row
  apply le_antisymm
  · apply Finset.sup_le
    intro q hq
    rw [mem_filter, mem_Icc] at hq
    exact hmax q hq.2 hq.1.2
  · have hmem : p ∈ (Icc (OMA.S_oeis_a090907.rowEnd (m - 1) + 1)
        (OMA.S_oeis_a090907.rowEnd m)).filter Nat.Prime :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hlo, hhi⟩, hp⟩
    exact Finset.le_sup (f := id) hmem

/-- Key facts for every row `m ≥ 4`. -/
private lemma key (m : ℕ) (hm : 4 ≤ m) :
    (OMA.S_oeis_a090907.maxPrime m).Prime ∧
    OMA.S_oeis_a090907.rowEnd (m - 1) + 1 ≤ OMA.S_oeis_a090907.maxPrime m ∧
    OMA.S_oeis_a090907.maxPrime m ≤ OMA.S_oeis_a090907.rowEnd m ∧
    (∀ q : ℕ, q.Prime → q ≤ OMA.S_oeis_a090907.rowEnd m → q ≤ OMA.S_oeis_a090907.maxPrime m) ∧
    OMA.S_oeis_a090907.rowEnd (m + 1) = 2 * OMA.S_oeis_a090907.maxPrime m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨hk1, hk2⟩ := bridge k
  obtain ⟨hk1', -⟩ := bridge (k + 1)
  simp only [Nat.add_sub_cancel] at *
  -- reduce to a statement about `prow`
  suffices h : ∃ p : ℕ, p.Prime ∧ (prow k).1 ≤ p ∧ p ≤ (prow k).2 ∧
      (∀ q : ℕ, q.Prime → q ≤ (prow k).2 → q ≤ p) ∧ (prow (k + 1)).2 = 2 * p by
    obtain ⟨p, hp, hlo, hhi, hmax, h2p⟩ := h
    have hlo' : OMA.S_oeis_a090907.rowEnd k + 1 ≤ p := by rw [← hk2]; exact hlo
    have hhi' : p ≤ OMA.S_oeis_a090907.rowEnd (k + 1) := by rw [hk1]; exact hhi
    have hmax' : ∀ q : ℕ, q.Prime → q ≤ OMA.S_oeis_a090907.rowEnd (k + 1) → q ≤ p := by
      intro q hq hqe; rw [hk1] at hqe; exact hmax q hq hqe
    have hmp : OMA.S_oeis_a090907.maxPrime (k + 1) = p := by
      apply maxPrime_eq hp
      · simpa using hlo'
      · exact hhi'
      · exact hmax'
    rw [hmp]
    exact ⟨hp, by simpa using hlo', hhi', hmax', by rw [hk1']; exact h2p⟩
  rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ 6 ≤ k by omega) with rfl | rfl | rfl | hk6
  · refine ⟨7, by norm_num, by simp [row_3], by simp [row_3], ?_, by simp [row_4]⟩
    intro q hq hq8
    rw [row_3] at hq8
    by_contra hlt; push Not at hlt
    have : q = 8 := by simp at hq8; omega
    subst this; norm_num at hq
  · refine ⟨13, by norm_num, by simp [row_4], by simp [row_4], ?_, by simp [row_5]⟩
    intro q hq hq14
    rw [row_4] at hq14
    by_contra hlt; push Not at hlt
    have : q = 14 := by simp at hq14; omega
    subst this; norm_num at hq
  · refine ⟨23, by norm_num, by simp [row_5], by simp [row_5], ?_, by simp [row_6]⟩
    intro q hq hq26
    rw [row_5] at hq26
    by_contra hlt; push Not at hlt
    have : q = 24 ∨ q = 25 ∨ q = 26 := by simp at hq26; omega
    rcases this with rfl | rfl | rfl <;> norm_num at hq
  · obtain ⟨_, p, hp, hlo, hhi, hmax, h2p, _⟩ := rowInv_ge_seven (k + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hlo hhi hmax
    exact ⟨p, hp, hlo, hhi, hmax, h2p⟩

private lemma A006992_four : OMA.S_oeis_a090907.A006992 4 = 7 := by decide

private lemma maxPrime_eq_A006992 : ∀ m : ℕ, 4 ≤ m →
    OMA.S_oeis_a090907.maxPrime m = OMA.S_oeis_a090907.A006992 m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    rw [A006992_four]
    obtain ⟨hp, hlo, hhi, hmax, -⟩ := key 4 le_rfl
    apply le_antisymm
    · -- rowEnd 4 = 8
      have h8 : OMA.S_oeis_a090907.rowEnd 4 = 8 := by
        rw [(bridge 3).1, row_3]
      rw [h8] at hhi
      by_contra hlt; push Not at hlt
      have : OMA.S_oeis_a090907.maxPrime 4 = 8 := by omega
      rw [this] at hp; norm_num at hp
    · have h8 : OMA.S_oeis_a090907.rowEnd 4 = 8 := by
        rw [(bridge 3).1, row_3]
      exact hmax 7 (by norm_num) (by omega)
  | succ m hm ih =>
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    have hA : OMA.S_oeis_a090907.A006992 (j + 1 + 1) =
        Nat.findGreatest Nat.Prime (2 * OMA.S_oeis_a090907.A006992 (j + 1) - 1) := rfl
    rw [hA, ← ih]
    obtain ⟨hp, -, -, -, hend⟩ := key (j + 1) hm
    obtain ⟨hq, -, hqhi, hqmax, -⟩ := key (j + 1 + 1) (by omega)
    rw [hend] at hqhi hqmax
    symm
    rw [Nat.findGreatest_eq_iff]
    have hp2 := hp.two_le
    have hq_ne : OMA.S_oeis_a090907.maxPrime (j + 1 + 1) ≠
        2 * OMA.S_oeis_a090907.maxPrime (j + 1) := by
      intro h
      have h2 : 2 ∣ OMA.S_oeis_a090907.maxPrime (j + 1 + 1) := ⟨_, h⟩
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2
      omega
    refine ⟨by omega, fun _ => hq, ?_⟩
    intro n hqn hn hnp
    have := hqmax n hnp (by omega)
    omega

private lemma main_proof : ∀ n : ℕ, 4 < n →
    OMA.S_oeis_a090907.rowEnd n = 2 * OMA.S_oeis_a090907.maxPrime (n - 1) ∧
      OMA.S_oeis_a090907.maxPrime (n - 1) = OMA.S_oeis_a090907.A006992 (n - 1) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  exact ⟨(key m (by omega)).2.2.2.2, maxPrime_eq_A006992 m (by omega)⟩

end OeisA090905Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a090907.main :=
  OeisA090905Proof.main_proof
