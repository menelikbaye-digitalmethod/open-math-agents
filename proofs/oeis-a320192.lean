import OMAStatements.S_oeis_a320192
import Mathlib

-- Problem: OEIS A320192, the n-term partial sum of 1/k^2 is the best approximation to
-- pi^2/6 - 1/n (Howroyd's conjecture).
-- Upstream: formal-conjectures statements/oeis-a320192.lean:0 (declaration OMA.S_oeis_a320192.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Let `T m = π²/6 - S m = ∑_{k > m} 1/k²` and `g x = 1/x - 1/(2x²)`. Telescoping with
`1/(x+1)² < 1/x - 1/(x+1)` and `g x - g (x+1) < 1/(x+1)²` gives `g n < T n < 1/n` for `n ≥ 1`.
So `S n - (π²/6 - 1/n) = 1/n - T n ∈ (0, 1/(2n²))`. For `m < n`, `T m ≥ T (n-1) = T n + 1/n²`
puts `S m` below the target by more than `1/(2n²)`; for `m > n`, `T m ≤ T n - 1/(n+1)²` puts
`S m` above the target by more than `1/n - T n`. -/

namespace A320192Aux

open OMA.S_oeis_a320192 Filter Topology

noncomputable def s (M : ℕ) : ℝ := ∑ k ∈ Finset.range M, 1 / ((k : ℝ) + 1) ^ 2

noncomputable def g (x : ℝ) : ℝ := 1 / x - (1 / x ^ 2) / 2

theorem S_cast (M : ℕ) : ((S M : ℚ) : ℝ) = s M := by
  simp [S, s]

theorem s_succ (M : ℕ) : s (M + 1) = s M + 1 / ((M : ℝ) + 1) ^ 2 := by
  unfold s
  rw [Finset.sum_range_succ]

theorem s_mono {a b : ℕ} (h : a ≤ b) : s a ≤ s b := by
  refine monotone_nat_of_le_succ (fun M => ?_) h
  rw [s_succ]
  have : (0 : ℝ) ≤ 1 / ((M : ℝ) + 1) ^ 2 := by positivity
  linarith

theorem s_tendsto : Tendsto s atTop (𝓝 (Real.pi ^ 2 / 6)) := by
  have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
  have h2 : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
    simpa using h
  exact h2.tendsto_sum_nat

theorem inc_upper (x : ℝ) (hx : 1 ≤ x) : 1 / (x + 1) ^ 2 < 1 / x - 1 / (x + 1) := by
  have hx0 : 0 < x := by linarith
  have e : 1 / x - 1 / (x + 1) - 1 / (x + 1) ^ 2 = 1 / (x * (x + 1) ^ 2) := by
    first | (field_simp; ring) | field_simp
  have : 0 < 1 / (x * (x + 1) ^ 2) := by positivity
  linarith

theorem inc_lower (x : ℝ) (hx : 1 ≤ x) : g x - g (x + 1) < 1 / (x + 1) ^ 2 := by
  have hx0 : 0 < x := by linarith
  have e : 1 / (x + 1) ^ 2 - (g x - g (x + 1)) = 1 / (2 * x ^ 2 * (x + 1) ^ 2) := by
    unfold g
    first | (field_simp; ring) | field_simp
  have : 0 < 1 / (2 * x ^ 2 * (x + 1) ^ 2) := by positivity
  linarith

theorem upper_fin (n : ℕ) (hn : 1 ≤ n) (j : ℕ) :
    s (j + n) - s n ≤ 1 / (n : ℝ) - 1 / ((j + n : ℕ) : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hx : (1 : ℝ) ≤ ((j + n : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j + n by omega)
    have e : ((j + 1 + n : ℕ) : ℝ) = ((j + n : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [show j + 1 + n = j + n + 1 by omega] at e ⊢
    rw [s_succ, e]
    have := inc_upper _ hx
    linarith

theorem lower_fin (n : ℕ) (hn : 1 ≤ n) (j : ℕ) :
    g (n : ℝ) - g ((j + n : ℕ) : ℝ) ≤ s (j + n) - s n := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hx : (1 : ℝ) ≤ ((j + n : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j + n by omega)
    have e : ((j + 1 + n : ℕ) : ℝ) = ((j + n : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [show j + 1 + n = j + n + 1 by omega] at e ⊢
    rw [s_succ, e]
    have := inc_lower _ hx
    linarith

theorem T_le (n : ℕ) (hn : 1 ≤ n) : Real.pi ^ 2 / 6 - s n ≤ 1 / (n : ℝ) := by
  have h1 : Tendsto (fun j => s (j + n)) atTop (𝓝 (Real.pi ^ 2 / 6)) :=
    (Filter.tendsto_add_atTop_iff_nat n).2 s_tendsto
  have h2 : ∀ j, s (j + n) ≤ s n + 1 / (n : ℝ) := by
    intro j
    have := upper_fin n hn j
    have : (0 : ℝ) ≤ 1 / ((j + n : ℕ) : ℝ) := by positivity
    linarith
  have := le_of_tendsto' h1 h2
  linarith

theorem T_ge (n : ℕ) (hn : 1 ≤ n) : g (n : ℝ) ≤ Real.pi ^ 2 / 6 - s n := by
  have h1 : Tendsto (fun j => s (j + n) + 1 / ((j + n : ℕ) : ℝ)) atTop
      (𝓝 (Real.pi ^ 2 / 6 + 0)) :=
    ((Filter.tendsto_add_atTop_iff_nat n).2 s_tendsto).add
      ((Filter.tendsto_add_atTop_iff_nat n).2 tendsto_one_div_atTop_nhds_zero_nat)
  have h2 : ∀ j, s n + g (n : ℝ) ≤ s (j + n) + 1 / ((j + n : ℕ) : ℝ) := by
    intro j
    have h3 := lower_fin n hn j
    have h4 : g ((j + n : ℕ) : ℝ) ≤ 1 / ((j + n : ℕ) : ℝ) := by
      unfold g
      have : (0 : ℝ) ≤ 1 / ((j + n : ℕ) : ℝ) ^ 2 := by positivity
      linarith
    linarith
  have := ge_of_tendsto' h1 h2
  linarith

theorem T_strict (n : ℕ) (hn : 1 ≤ n) :
    g (n : ℝ) < Real.pi ^ 2 / 6 - s n ∧ Real.pi ^ 2 / 6 - s n < 1 / (n : ℝ) := by
  have hx : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have a1 := T_le (n + 1) (by omega)
  have a2 := T_ge (n + 1) (by omega)
  have hs := s_succ n
  have e : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [e] at a1 a2
  have b1 := inc_upper _ hx
  have b2 := inc_lower _ hx
  constructor <;> linarith

theorem solve : ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, 1 ≤ m → m ≠ n →
    |(S n : ℝ) - (Real.pi ^ 2 / 6 - 1 / (n : ℝ))| <
      |(S m : ℝ) - (Real.pi ^ 2 / 6 - 1 / (n : ℝ))| := by
  intro n hn m hm hmn
  rw [S_cast, S_cast]
  obtain ⟨hlo, hhi⟩ := T_strict n hn
  have hgn : g (n : ℝ) = 1 / (n : ℝ) - (1 / (n : ℝ) ^ 2) / 2 := rfl
  have hq : (0 : ℝ) < 1 / (n : ℝ) ^ 2 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have hpos : 0 < s n - (Real.pi ^ 2 / 6 - 1 / (n : ℝ)) := by linarith
  rw [abs_of_pos hpos]
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · -- m < n: write n = k + 1 with m ≤ k
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hmk : s m ≤ s k := s_mono (by omega)
    have hsk := s_succ k
    have e : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [e] at hgn hq hpos hlo hhi ⊢
    have hneg : s m - (Real.pi ^ 2 / 6 - 1 / ((k : ℝ) + 1)) < 0 := by linarith
    rw [abs_of_neg hneg]
    linarith
  · have hmk : s (n + 1) ≤ s m := s_mono (by omega)
    have hsn := s_succ n
    have hq2 : (0 : ℝ) < 1 / ((n : ℝ) + 1) ^ 2 := by positivity
    have hpos2 : 0 < s m - (Real.pi ^ 2 / 6 - 1 / (n : ℝ)) := by linarith
    rw [abs_of_pos hpos2]
    linarith

end A320192Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a320192.main := A320192Aux.solve
