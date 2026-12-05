import Mathlib

/-!
# Unitarity of the abelian modular S-matrix

Nima Moshayedi, *From BV-BFV Quantization to Reshetikhin-Turaev Invariants*,
the discrete Fourier matrix assertion in Proposition 9.1(ii).
https://arxiv.org/abs/2604.04556

In the normalization with the primitive character q, the entry at a, b is
q to the power ab divided by the square root of the level. This S-matrix is unitary.
-/

namespace OMA.S_arxiv_2604_04556

noncomputable def modularS (k : ℕ) [NeZero k] : Matrix (ZMod k) (ZMod k) ℂ :=
  fun a b => ZMod.stdAddChar (a * b) / (Real.sqrt k : ℂ)

theorem main : ∀ (k : ℕ) [NeZero k], modularS k ∈ Matrix.unitaryGroup (ZMod k) ℂ := by
  sorry

end OMA.S_arxiv_2604_04556
