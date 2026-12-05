import OMAReductions.R_RiemannHypothesis_robin_criterion_R1_H1_R2
import Mathlib

/-!
For `1 ≤ n ≤ 5040`: `(σ₁(n) · 55440)^28 · 55440 < (σ₁(55440) · n)^28 · n`.

`σ₁(n)` is computed by `rhs5040_loop n K`, which runs over `d ≤ K` only and counts each divisor
pair `d, n / d` with `d * d ≤ n` once (the square root counted once). This agrees with
`σ₁(n)` whenever `n < (K + 1)^2` (`rhs5040_sigma_loop`), via `Nat.sum_div_divisors`.
Then `σ₁(55440) = 232128`, and a Boolean check of all `n ≤ 5040` is evaluated by the kernel.
-/

open Finset

/-- The contribution of `d` to `σ₁(n)`: `d + n / d` if `d * d < n`, `d` if `d * d = n`, else `0`. -/
def rhs5040_h (n d : ℕ) : ℕ :=
  if d * d ≤ n then d + (if d * d < n then n / d else 0) else 0

/-- `rhs5040_h n d` if `d` divides `n`, else `0`. -/
def rhs5040_g (n d : ℕ) : ℕ :=
  if n % d = 0 then rhs5040_h n d else 0

/-- `∑ d ∈ [1, k], rhs5040_g n d`. -/
def rhs5040_loop (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => rhs5040_loop n k + rhs5040_g n (k + 1)

theorem rhs5040_loop_eq (n : ℕ) :
    ∀ k, rhs5040_loop n k = ∑ d ∈ Ico 1 (k + 1), rhs5040_g n d := by
  intro k
  induction k with
  | zero => simp [rhs5040_loop]
  | succ k ih =>
    rw [rhs5040_loop, ih, Finset.sum_Ico_succ_top (show 1 ≤ k + 1 by omega)]

theorem rhs5040_sum_eq_h (n : ℕ) :
    ∑ d ∈ n.divisors, d = ∑ d ∈ n.divisors, rhs5040_h n d := by
  have hsplit : ∀ d ∈ n.divisors,
      d = (if d * d ≤ n then d else 0) + (if n < d * d then d else 0) := by
    intro d _
    by_cases h : d * d ≤ n
    · rw [if_pos h, if_neg (by omega), Nat.add_zero]
    · rw [if_neg h, if_pos (by omega), Nat.zero_add]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
    ← Nat.sum_div_divisors n (fun d => if n < d * d then d else 0), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  have hn : n ≠ 0 := (Nat.mem_divisors.mp hd).2
  obtain ⟨e, he⟩ := Nat.dvd_of_mem_divisors hd
  subst he
  have he0 : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · subst h
      simp at hn
    · exact h
  unfold rhs5040_h
  rw [Nat.mul_div_cancel_left e hd0]
  have c1 : d * d ≤ d * e ↔ d ≤ e := by
    constructor <;> intro h <;> nlinarith
  have c2 : d * e < e * e ↔ d < e := by
    constructor <;> intro h <;> nlinarith
  have c3 : d * d < d * e ↔ d < e := by
    constructor <;> intro h <;> nlinarith
  simp only [c1, c2, c3]
  split_ifs <;> omega

theorem rhs5040_sigma_loop (K n : ℕ) (hn : n ≠ 0) (hK : n < (K + 1) * (K + 1)) :
    ArithmeticFunction.sigma 1 n = rhs5040_loop n K := by
  rw [ArithmeticFunction.sigma_one_apply, rhs5040_sum_eq_h, rhs5040_loop_eq]
  have hg : ∀ d ∈ Ico 1 (K + 1), rhs5040_g n d = if d ∣ n then rhs5040_h n d else 0 := by
    intro d _
    unfold rhs5040_g
    by_cases h : d ∣ n
    · rw [if_pos (Nat.mod_eq_zero_of_dvd h), if_pos h]
    · rw [if_neg (fun h0 => h (Nat.dvd_of_mod_eq_zero h0)), if_neg h]
  rw [Finset.sum_congr rfl hg, ← Finset.sum_filter]
  symm
  apply Finset.sum_subset
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_Ico] at hd
    exact Nat.mem_divisors.mpr ⟨hd.2, hn⟩
  · intro d hd hnot
    have hdvd := (Nat.mem_divisors.mp hd).1
    have hpos : 0 < d := Nat.pos_of_mem_divisors hd
    have hbig : K + 1 ≤ d := by
      by_contra hlt
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hpos, by omega⟩, hdvd⟩)
    have hsq : n < d * d := lt_of_lt_of_le hK (Nat.mul_le_mul hbig hbig)
    unfold rhs5040_h
    rw [if_neg (by omega)]

/-- Checks the inequality for every `n` in `[1, k]`, with `σ₁(n)` computed by `rhs5040_loop n 71`. -/
def rhs5040_chk : ℕ → Bool
  | 0 => true
  | k + 1 =>
    decide ((rhs5040_loop (k + 1) 71 * 55440) ^ 28 * 55440 < (232128 * (k + 1)) ^ 28 * (k + 1)) &&
      rhs5040_chk k

theorem rhs5040_chk_sound : ∀ N, rhs5040_chk N = true → ∀ n, n ≠ 0 → n ≤ N →
    (rhs5040_loop n 71 * 55440) ^ 28 * 55440 < (232128 * n) ^ 28 * n := by
  intro N
  induction N with
  | zero =>
    intro _ n hn hle
    omega
  | succ N ih =>
    intro h n hn hle
    rw [rhs5040_chk, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases Nat.lt_or_ge n (N + 1) with hlt | hge
    · exact ih h.2 n hn (by omega)
    · obtain rfl : n = N + 1 := by omega
      exact h.1

theorem rhs5040_sigma_55440 : ArithmeticFunction.sigma 1 55440 = 232128 := by
  rw [rhs5040_sigma_loop 235 55440 (by norm_num) (by norm_num)]
  decide +kernel

theorem OMA.solution : OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R2.H1 := by
  unfold OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R2.H1
  intro n hn hle
  rw [rhs5040_sigma_loop 71 n hn (by omega), rhs5040_sigma_55440]
  exact rhs5040_chk_sound 5040 (by decide +kernel) n hn hle
