import Mathlib

/-!
# Closed invariant tails for forward weighted shifts

Source: https://mathoverflow.net/questions/137906
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

For the forward unilateral weighted shifts mentioned in the question,
the subspace of sequences with the first k coordinates zero is closed
and invariant. For positive k it is proper and nonzero.
-/

namespace OMA.S_mo_137906

open scoped ENNReal

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

noncomputable abbrev H := lp (fun _ : ℕ => ℂ) 2

noncomputable def tail (k : ℕ) : Submodule ℂ H :=
  ⨅ i : Fin k, (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 i.val).ker

theorem main : ∀ (T : H →L[ℂ] H) (w : ℕ → ℂ) (h₀ : ∀ x, T x 0 = 0) (hs : ∀ x n, T x (n+1) = w n*x n) (k : ℕ) (hk : 0 < k),
    IsClosed ((tail k : Submodule ℂ H) : Set H) ∧ tail k ≠ ⊥ ∧ tail k ≠ ⊤ ∧
    ∀ x ∈ tail k, T x ∈ tail k := by
  sorry

end OMA.S_mo_137906
