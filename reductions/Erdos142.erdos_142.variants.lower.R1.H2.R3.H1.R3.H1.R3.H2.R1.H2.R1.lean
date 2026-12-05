import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R3_H2_R1
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Logarithmic form of the extremal saving at the scales `3^(2^j)`

The target is step `H2` of reduction `R1.H2.R3.H1.R3.H1.R3.H2.R1` of Erdős 142: there are
constants `C, c, ε > 0` with
`r 4 (3^(2^j)) ≤ C · 3^(2^j) · exp(-c · (2^j)^ε)` for every `j ≥ 1`.

Bounds on the four-term extremal numbers `r 4 N` in the literature are stated for *all* `N` in the
logarithmic form `r 4 N ≤ C · N · exp(-c · (log N)^ε)`. This reduction isolates that form and
keeps only the elementary conversion of the logarithmic scale `log(3^(2^j)) = 2^j · log 3` into
the parameter `2^j` as a separate hypothesis:

* `H1` — **log-form quantitative bound**: there are `C, c, ε > 0` such that for every `N ≥ 1`,
  `r 4 N ≤ C · N · exp(-c · (log N)^ε)`. This is the quantitative core, in the precisely the shape
  in which such extremal bounds are proved.
* `H2` — **scale conversion**: for every `ε > 0` there is `c₂ > 0` such that
  `c₂ · (2^j)^ε ≤ (log (3^(2^j)))^ε` for all `j ≥ 1`. This is the elementary analytic fact that
  the logarithmic scale of `3^(2^j)` is comparable to `2^j` with a constant depending only on `ε`
  (indeed `log(3^(2^j)) = 2^j · log 3`).

Given `H1` and `H2`, `main` proves the target by specialising `H1` to `N = 3^(2^j)`, converting
the exponent with `H2` (absorbing `c₂` into the constant `c`), and rewriting `3^(2^j)` as a real
power.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R3_H2_R1_H2_R1

open Erdos142 Real

/-- **Log-form quantitative bound for the four-term extremal numbers.** -/
def H1 : Prop :=
  ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ N : ℕ, 1 ≤ N →
      (r 4 N : ℝ) ≤ C * (N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ ε)

/-- **Scale conversion at the geometric scales `3^(2^j)`**: the logarithmic scale of `3^(2^j)` is
comparable to `2^j`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c₂ : ℝ, 0 < c₂ ∧
    ∀ j : ℕ, 1 ≤ j →
      c₂ * ((2 ^ j : ℕ) : ℝ) ^ ε ≤ Real.log (((3 ^ (2 ^ j) : ℕ) : ℝ)) ^ ε

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R3_H2_R1.H2 := by
  intro h1 h2
  obtain ⟨C, c, ε, hC, hc, hε, hbound⟩ := h1
  obtain ⟨c₂, hc₂, hconv⟩ := h2 ε hε
  refine ⟨C, c * c₂, ε, hC, by positivity, hε, ?_⟩
  intro j hj
  have hN : 1 ≤ 3 ^ (2 ^ j) := Nat.one_le_pow _ 3 (by norm_num)
  
  have h1j := hbound (3 ^ (2 ^ j)) hN
  have h2j := hconv j hj
  have hxnonneg : (0 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) ^ ε := by positivity
  have hLnonneg : (0 : ℝ) ≤ Real.log (((3 ^ (2 ^ j) : ℕ) : ℝ)) ^ ε := by
    apply Real.rpow_nonneg
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ (3 : ℝ) ^ (2 ^ j) := by
      have h1' : (1 : ℝ) ≤ (3 : ℝ) := by norm_num
      calc (1 : ℝ) = (1 : ℝ) ^ (2 ^ j) := by simp
        _ ≤ (3 : ℝ) ^ (2 ^ j) := by gcongr
    have hcast : (((3 ^ (2 ^ j) : ℕ)) : ℝ) = (3 : ℝ) ^ (2 ^ j) := by
      push_cast
      rfl
    rw [hcast]
    exact this
  have hexp : Real.exp (-c * Real.log (((3 ^ (2 ^ j) : ℕ) : ℝ)) ^ ε)
      ≤ Real.exp (-(c * c₂) * ((2 ^ j : ℕ) : ℝ) ^ ε) := by
    apply Real.exp_le_exp.mpr
    have hmul : c * (c₂ * ((2 ^ j : ℕ) : ℝ) ^ ε)
        ≤ c * Real.log (((3 ^ (2 ^ j) : ℕ) : ℝ)) ^ ε :=
      mul_le_mul_of_nonneg_left h2j hc.le
    nlinarith [hmul]
  have hcast : (((3 ^ (2 ^ j) : ℕ)) : ℝ) = (3 : ℝ) ^ (2 ^ j) := by
    push_cast
    rfl
  calc (r 4 (3 ^ (2 ^ j)) : ℝ)
      ≤ C * (((3 ^ (2 ^ j) : ℕ)) : ℝ) *
          Real.exp (-c * Real.log (((3 ^ (2 ^ j) : ℕ)) : ℝ) ^ ε) := h1j
    _ ≤ C * (((3 ^ (2 ^ j) : ℕ)) : ℝ) *
          Real.exp (-(c * c₂) * ((2 ^ j : ℕ) : ℝ) ^ ε) := by
        gcongr
    _ = C * (3 : ℝ) ^ (2 ^ j) *
          Real.exp (-(c * c₂) * ((2 ^ j : ℕ) : ℝ) ^ ε) := by rw [hcast]

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R3_H2_R1_H2_R1
