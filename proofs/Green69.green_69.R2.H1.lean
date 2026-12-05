import OMAReductions.R_Green69_green_69_R2
import Mathlib

/-!
Step `Green69.green_69.R2.H1`: the bridge from the integer core `H2` to Green's open problem 69.

`H2` says: for all naturals `k, a` there is `m` such that every finite point set `A ⊆ ℝ²` with no
line carrying more than `k` points and with at least `|A|²/(a+1)` ordered pairs on a 3-point line
has a subset `S ⊆ A` on a real cubic with `|A| ≤ (m+1)|S|`.

`H1` is the same statement in Green's real-valued form: for every `k` and every `δ > 0` there is
`c > 0` with `|S| ≥ c|A|` under the weaker hypothesis `δ|A|² ≤ #pairs`.

Transfer: given `δ > 0` pick `a` with `1/(a+1) ≤ δ` (any `a ≥ ⌈δ⁻¹⌉₊`), run `H2` at that `a`, and
set `c = 1/(m+1)`. Then `δ|A|² ≤ #pairs` forces `|A|² ≤ (a+1)·#pairs`, so the core gives
`|A| ≤ (m+1)|S|`, i.e. `c|A| ≤ |S|`. The geometric content stays entirely inside `H2`.
-/

open Filter Asymptotics

theorem OMA.solution : OMA.R_Green69_green_69_R2.H1 := by
  classical
  intro H k δ hδ
  -- `a` with `1/(a+1) ≤ δ`
  have ha : ∃ a : ℕ, (1 : ℝ) / ((a : ℝ) + 1) ≤ δ := by
    refine ⟨⌈δ⁻¹⌉₊, ?_⟩
    have hc : δ⁻¹ ≤ (⌈δ⁻¹⌉₊ : ℝ) := Nat.le_ceil _
    have h1 : δ * δ⁻¹ = 1 := by field_simp
    have hstep : δ⁻¹ + 1 ≤ (⌈δ⁻¹⌉₊ : ℝ) + 1 := by linarith
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (⌈δ⁻¹⌉₊ : ℝ) + 1)]
    nlinarith [mul_le_mul_of_nonneg_left hstep (le_of_lt hδ), h1, hδ]
  obtain ⟨a, ha⟩ := ha
  obtain ⟨m, hm⟩ := H k a
  refine ⟨1 / ((m : ℝ) + 1), by positivity, ?_⟩
  intro A hline hpair
  have hmp : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  -- `δ|A|² ≤ #pairs` and `1/(a+1) ≤ δ` give `|A|² ≤ (a+1)·#pairs`
  have hreal : ((A.card : ℝ)) ^ 2 ≤ ((a : ℝ) + 1) * (Green69.numPairsWithThird A : ℝ) := by
    have h1 : (1 / ((a : ℝ) + 1)) * ((A.card : ℝ)) ^ 2 ≤ δ * ((A.card : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_right ha (by positivity)
    calc ((A.card : ℝ)) ^ 2
        = ((a : ℝ) + 1) * ((1 / ((a : ℝ) + 1)) * ((A.card : ℝ)) ^ 2) := by field_simp
      _ ≤ ((a : ℝ) + 1) * (Green69.numPairsWithThird A : ℝ) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hnat : A.card ^ 2 ≤ (a + 1) * Green69.numPairsWithThird A := by
    have h' : ((A.card ^ 2 : ℕ) : ℝ) ≤ (((a + 1) * Green69.numPairsWithThird A : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h'
  obtain ⟨S, hSA, hcard, hcub⟩ := hm A hline hnat
  refine ⟨S, hSA, ?_, hcub⟩
  have hS : (A.card : ℝ) ≤ ((m : ℝ) + 1) * (S.card : ℝ) := by exact_mod_cast hcard
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hmp]
  linarith
