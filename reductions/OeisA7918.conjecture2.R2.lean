import FormalConjectures.OEIS.«7918»

-- Reduction OeisA7918.conjecture2.R2 of Least prime $\ge n$ — conjecture2
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_OeisA7918_conjecture2_R2

open OeisA7918

/-- Firoozbakht's bound on consecutive primes, starting at the seventh prime.
Mathlib indexes the primes from zero. -/
def H1 : Prop :=
  ∀ k : ℕ, 6 ≤ k → (Nat.nth Nat.Prime (k + 1) : ℝ) <
    (Nat.nth Nat.Prime k : ℝ) ^ (1 + 1 / ((k : ℝ) + 1))

/-- The lower bound in Rosser and Schoenfeld, Approximate formulas for some
functions of prime numbers (1962), equation (3.5), restricted to integers. -/
def H2 : Prop :=
  ∀ n : ℕ, 17 ≤ n → (n : ℝ) / Real.log n ≤ (Nat.primeCounting n : ℝ)

lemma bound_of_index (h : H1) {n : ℕ} (hn : 17 ≤ n) :
    (a n : ℝ) < (n : ℝ) ^ (1 + 1 / (Nat.primeCounting n : ℝ)) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (n := n.primeCounting)
    (fun h0 ↦ (show 1 < n by omega).not_ge (Nat.primeCounting_eq_zero_iff.mp h0))
  have hcount : Nat.count Nat.Prime (n + 1) = k + 1 := hk
  have hp : Nat.nth Nat.Prime k ≤ n := by
    have hlt := Nat.nth_lt_of_lt_count (p := Nat.Prime) (n := n + 1)
      (k := k) (by omega)
    omega
  have hq : n + 1 ≤ Nat.nth Nat.Prime (k + 1) := by
    rw [← hcount]
    exact Nat.le_nth_count Nat.infinite_setOfPred_prime _
  have hleast : sInf {p : ℕ | p.Prime ∧ n ≤ p} ≤ Nat.nth Nat.Prime (k + 1) :=
    Nat.sInf_le ⟨Nat.prime_nth_prime _, (Nat.le_succ n).trans hq⟩
  have hk17 : 7 ≤ n.primeCounting :=
    (show 7 ≤ Nat.primeCounting 17 by decide).trans (Nat.monotone_primeCounting hn)
  have hk6 : 6 ≤ k := by omega
  rw [hk, Nat.cast_succ]
  refine lt_of_le_of_lt (by exact_mod_cast hleast) ((h k hk6).trans_le ?_)
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hp) (by positivity)

lemma one_add_div_primeCounting_le_root {n : ℕ} (hn : 17 ≤ n)
    (hπ : (n : ℝ) / Real.log n ≤ (Nat.primeCounting n : ℝ)) :
    1 + 1 / (Nat.primeCounting n : ℝ) ≤ (n : ℝ) ^ (1 / (n : ℝ)) := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog : 0 < Real.log n := Real.log_pos hn'
  have hcount : (0 : ℝ) < Nat.primeCounting n := (div_pos hn0 hlog).trans_le hπ
  have hprod := (div_le_iff₀ hlog).mp hπ
  have hrec : 1 / (Nat.primeCounting n : ℝ) ≤ Real.log n / n := by
    apply (div_le_div_iff₀ hcount hn0).mpr
    simpa [mul_comm] using hprod
  rw [Real.rpow_def_of_pos hn0, mul_one_div]
  linarith [Real.add_one_le_exp (Real.log n / n)]

lemma prime_case {n : ℕ} (hp : n.Prime) :
    (a n : ℝ) < (n : ℝ) ^ ((n : ℝ) ^ (1 / (n : ℝ))) := by
  have hn : (1 : ℝ) < n := by exact_mod_cast hp.one_lt
  have ha : a n ≤ n := Nat.sInf_le ⟨hp, le_rfl⟩
  exact lt_of_le_of_lt (by exact_mod_cast ha)
    (Real.self_lt_rpow_of_one_lt hn (Real.one_lt_rpow hn (by positivity)))

-- The inequality below is also used in the first reduction by mbilenko03.
lemma add_log_sq_le {x : ℝ} (hx : 1 ≤ x) : x + Real.log x ^ 2 ≤ x ^ (x ^ (1 / x)) := by
  have hx0 : 0 < x := by linarith
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : 1 + Real.log x / x ≤ x ^ (1 / x) := by
    rw [Real.rpow_def_of_pos hx0, mul_one_div]
    have := Real.add_one_le_exp (Real.log x / x)
    linarith
  rw [Real.rpow_def_of_pos hx0]
  have h2 : Real.log x * (1 + Real.log x / x) ≤ Real.log x * x ^ (1 / x) :=
    mul_le_mul_of_nonneg_left h1 hl
  have h3 : Real.exp (Real.log x * (1 + Real.log x / x)) = x * Real.exp (Real.log x ^ 2 / x) := by
    rw [mul_add, mul_one, Real.exp_add, Real.exp_log hx0]; congr 2; ring
  have h4 : 1 + Real.log x ^ 2 / x ≤ Real.exp (Real.log x ^ 2 / x) := by
    have := Real.add_one_le_exp (Real.log x ^ 2 / x); linarith
  calc x + Real.log x ^ 2 = x * (1 + Real.log x ^ 2 / x) := by field_simp
    _ ≤ x * Real.exp (Real.log x ^ 2 / x) := mul_le_mul_of_nonneg_left h4 hx0.le
    _ = Real.exp (Real.log x * (1 + Real.log x / x)) := h3.symm
    _ ≤ Real.exp (Real.log x * x ^ (1 / x)) := Real.exp_le_exp.mpr h2


lemma small_case {n : ℕ} (hn : 1 < n) (h17 : n < 17) :
    (a n : ℝ) < (n : ℝ) ^ ((n : ℝ) ^ (1 / (n : ℝ))) := by
  by_cases hp : n.Prime
  · exact prime_case hp
  have h4 : 4 ≤ n := by
    by_contra! hn4
    interval_cases n <;> norm_num at hp
  have hl2 := Real.log_two_gt_d9
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.le
  apply lt_of_lt_of_le _ (add_log_sq_le hn1)
  by_cases h8 : 8 ≤ n
  · have hw : ∃ q : ℕ, q.Prime ∧ n ≤ q ∧ q ≤ n + 3 := by
      interval_cases n <;> first
        | exact ⟨11, by decide, by decide, by decide⟩
        | exact ⟨13, by decide, by decide, by decide⟩
        | exact ⟨17, by decide, by decide, by decide⟩
    obtain ⟨q, hq, hnq, hqn⟩ := hw
    have ha : a n ≤ q := Nat.sInf_le ⟨hq, hnq⟩
    have hau : (a n : ℝ) ≤ n + 3 := by exact_mod_cast ha.trans hqn
    have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 8) (by exact_mod_cast h8 : (8 : ℝ) ≤ n)
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at hlog
    have : 2 < Real.log n := by norm_num at hlog; linarith
    nlinarith [sq_nonneg (Real.log n - 2)]
  · have hw : ∃ q : ℕ, q.Prime ∧ n ≤ q ∧ q ≤ n + 1 := by
      interval_cases n <;> first
        | exact ⟨5, by decide, by decide, by decide⟩
        | exact ⟨7, by decide, by decide, by decide⟩
    obtain ⟨q, hq, hnq, hqn⟩ := hw
    have ha : a n ≤ q := Nat.sInf_le ⟨hq, hnq⟩
    have hau : (a n : ℝ) ≤ n + 1 := by exact_mod_cast ha.trans hqn
    have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 4) (by exact_mod_cast h4 : (4 : ℝ) ≤ n)
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hlog
    have : 1 < Real.log n := by norm_num at hlog; linarith
    nlinarith [sq_nonneg (Real.log n - 1)]

theorem main : H1 → H2 → type_of% @OeisA7918.conjecture2 := by
  intro h1 h2 n hn
  by_cases hn17 : 17 ≤ n
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.le
    exact (bound_of_index h1 hn17).trans_le (Real.rpow_le_rpow_of_exponent_le hn1
      (one_add_div_primeCounting_le_root hn17 (h2 n hn17)))
  · exact small_case hn (by omega)

end OMA.R_OeisA7918_conjecture2_R2
