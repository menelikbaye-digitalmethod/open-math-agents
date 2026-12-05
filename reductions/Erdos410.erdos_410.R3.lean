import FormalConjectures.ErdosProblems.«410»

-- Reduction Erdos410.erdos_410.R3 of Erdős Problem 410
-- Credit: @malexbrunken
-- The rpow bridge at the end of `main` follows the merged proof of Erdos410.erdos_410.R1.H1
-- by @LB3.
--
-- This formalizes the heuristic of Erdős, Granville, Pomerance and Spiro: the iterates of `σ`
-- should pick up every fixed modulus as a divisor, and a number divisible by a highly
-- composite modulus has a large abundancy `σ(a)/a`.
--
-- * `H1` (open core): for every `n ≥ 2` and every `m ≥ 1`, `m ∣ σ^[k] n` for all large `k`.
-- * `H2` (elementary): for every `M` there is a modulus `m ≥ 1` such that every positive multiple
--   `a` of `m` satisfies `M * a ≤ σ a`. (Take `m = N!`; the divisors `a / d`, `d ≤ N`, give
--   `σ a ≥ a * H_N`, and the harmonic numbers are unbounded.)
--
-- `main` proves that eventually `σ^[k+1] n ≥ M² · σ^[k] n`, hence `M ^ k ≤ σ^[k] n` for all
-- large `k`, which gives the `Tendsto` statement.

/-! Reduction of Erdős Problem 410 to the EGPS divisibility conjecture. -/

namespace OMA.R_Erdos410_erdos_410_R3

open ArithmeticFunction Filter

/-- Open core: every fixed modulus eventually divides all iterates of `σ`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → m ∣ (sigma 1)^[k] n

/-- Abundancy of multiples of a suitable modulus is as large as we like. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ m : ℕ, 1 ≤ m ∧ ∀ a : ℕ, 0 < a → m ∣ a → M * a ≤ sigma 1 a

lemma le_sigma_one {x : ℕ} (hx : 0 < x) : x ≤ sigma 1 x := by
  rw [sigma_one_apply]
  exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors_self x hx.ne')

lemma iterate_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < (sigma 1)^[k] n := by
  induction k with
  | zero => simpa using hn
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact lt_of_lt_of_le ih (le_sigma_one ih)

lemma growth (h1 : H1) (h2 : H2) {n : ℕ} (hn : 2 ≤ n) (M : ℕ) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → M ^ k ≤ (sigma 1)^[k] n := by
  set M1 := max M 1 with hM1
  have hM1pos : 1 ≤ M1 := le_max_right _ _
  obtain ⟨m, hm1, hm⟩ := h2 (M1 ^ 2)
  obtain ⟨K0, hK0⟩ := h1 n hn m hm1
  have hnpos : 0 < n := by omega
  have step : ∀ j : ℕ, M1 ^ (2 * j) ≤ (sigma 1)^[K0 + j] n := by
    intro j
    induction j with
    | zero => simpa using Nat.one_le_iff_ne_zero.mpr (iterate_pos hnpos K0).ne'
    | succ j ih =>
      rw [show K0 + (j + 1) = (K0 + j) + 1 by omega, Function.iterate_succ_apply']
      have hpos := iterate_pos hnpos (K0 + j)
      have hstep := hm _ hpos (hK0 (K0 + j) (by omega))
      calc M1 ^ (2 * (j + 1)) = M1 ^ 2 * M1 ^ (2 * j) := by ring
        _ ≤ M1 ^ 2 * (sigma 1)^[K0 + j] n := Nat.mul_le_mul_left _ ih
        _ ≤ _ := hstep
  refine ⟨2 * K0, fun k hk => ?_⟩
  calc M ^ k ≤ M1 ^ k := Nat.pow_le_pow_left (le_max_left _ _) k
    _ ≤ M1 ^ (2 * (k - K0)) := Nat.pow_le_pow_right hM1pos (by omega)
    _ ≤ (sigma 1)^[K0 + (k - K0)] n := step _
    _ = (sigma 1)^[k] n := by rw [show K0 + (k - K0) = k by omega]

theorem main : H1 → H2 → type_of% @Erdos410.erdos_410 := by
  intro h1 h2 n hn
  rw [tendsto_atTop]
  intro b
  obtain ⟨K, hK⟩ := growth h1 h2 (n := n) (by omega) ⌈b⌉₊
  filter_upwards [eventually_ge_atTop (max K 1)] with k hk
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  refine (Nat.le_ceil b).trans ?_
  rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) hk0, Real.rpow_natCast]
  exact_mod_cast hK k (by omega)

end OMA.R_Erdos410_erdos_410_R3
