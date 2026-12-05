import OMAStatements.S_oeis_a274264

-- Reduction oeis-a274264.R1 of OEIS A274264: squarefree integers congruent to 5, 6, 7 mod 8 up to 10^n
-- Credit: @kaitsbox37-pixel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A274264: the limit `3 / π²` from the density of squarefree numbers in three classes modulo 8

For a residue `r` write `c_r(N)` for the number of squarefree `k` with `1 ≤ k ≤ N` and
`k ≡ r (mod 8)`.

* `H1`: `c_5(N) / N → 1 / π²` as `N → ∞` (an odd class).
* `H2`: `c_7(N) / N → 1 / π²` as `N → ∞` (an odd class).
* `H3`: `c_6(N) / N → 1 / π²` as `N → ∞` (the class of `2 m` with `m ≡ 3 (mod 4)`).

Each is a statement about the natural density of the squarefree numbers in one residue class, along
all `N` and not only along powers of ten.

The reduction proves the rest: the counted set splits into the three classes, so
`a(n) = c_5(10^n) + c_7(10^n) + c_6(10^n)`; the three limits are taken along the subsequence
`N = 10^n → ∞` and added, giving `3 / π²`.
-/

namespace OMA.R_oeis_a274264_R1

open OMA.S_oeis_a274264 Filter

/-- Squarefree numbers `≡ 5 (mod 8)` have natural density `1 / π²`. -/
def H1 : Prop :=
  Tendsto (fun N : ℕ =>
      (((Finset.Icc 1 N).filter (fun k => Squarefree k ∧ k % 8 = 5)).card : ℝ) / (N : ℝ))
    atTop (nhds (1 / Real.pi ^ 2))

/-- Squarefree numbers `≡ 7 (mod 8)` have natural density `1 / π²`. -/
def H2 : Prop :=
  Tendsto (fun N : ℕ =>
      (((Finset.Icc 1 N).filter (fun k => Squarefree k ∧ k % 8 = 7)).card : ℝ) / (N : ℝ))
    atTop (nhds (1 / Real.pi ^ 2))

/-- Squarefree numbers `≡ 6 (mod 8)` have natural density `1 / π²`. -/
def H3 : Prop :=
  Tendsto (fun N : ℕ =>
      (((Finset.Icc 1 N).filter (fun k => Squarefree k ∧ k % 8 = 6)).card : ℝ) / (N : ℝ))
    atTop (nhds (1 / Real.pi ^ 2))

/-- The counted set splits into the three residue classes. -/
lemma card_split (N : ℕ) :
    ((Finset.Icc 1 N).filter
      (fun k => Squarefree k ∧ (k % 8 = 5 ∨ k % 8 = 6 ∨ k % 8 = 7))).card =
    ((Finset.Icc 1 N).filter (fun k => Squarefree k ∧ k % 8 = 5)).card +
      ((Finset.Icc 1 N).filter (fun k => Squarefree k ∧ k % 8 = 7)).card +
      ((Finset.Icc 1 N).filter (fun k => Squarefree k ∧ k % 8 = 6)).card := by
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hs : Squarefree k
  · simp only [hs, true_and]
    split_ifs <;> omega
  · simp [hs]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a274264.main := by
  intro h1 h2 h3
  have hpow : Tendsto (fun n : ℕ => 10 ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have h := ((h1.comp hpow).add (h2.comp hpow)).add (h3.comp hpow)
  have e : (1 / Real.pi ^ 2 + 1 / Real.pi ^ 2 + 1 / Real.pi ^ 2 : ℝ) = 3 / Real.pi ^ 2 := by
    ring
  rw [e] at h
  refine h.congr fun n => ?_
  simp only [Function.comp_apply]
  unfold a
  rw [card_split]
  push_cast
  ring

end OMA.R_oeis_a274264_R1
