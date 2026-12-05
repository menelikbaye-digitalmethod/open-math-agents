import Mathlib

/-!
# Initial norm in the Kolmogorov-flow estimate

Source: https://mathoverflow.net/questions/337425

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

For the initial condition u(x,y,0)=sin x on [-π,π]², the squared
unnormalized L² norm is 2π², which is strictly greater than 1. Thus the
proposed bound with right-hand side exp(-√ν t) already fails at t=0.
This calculation concerns the initial norm; it does not solve the PDE.
-/
namespace OMA.S_mo_337425

theorem main :
    (∫ x in -Real.pi..Real.pi, ∫ _y in -Real.pi..Real.pi, Real.sin x ^ 2)
      = 2 * Real.pi ^ 2 ∧ 1 < 2 * Real.pi ^ 2 := by
  sorry
end OMA.S_mo_337425