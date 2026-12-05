import Mathlib

/-!
# A two-column full-rank template

Source: https://mathoverflow.net/questions/187680
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

This illustrates the full-rank submatrix property of the algebraic
template described in the question. Rows of the form (1,t) with
distinct t give nonzero two-row determinants. The two corresponding
coordinates of the template vector determine its two parameters.
-/

namespace OMA.S_mo_187680

theorem main : ∀ {K : Type*} [Field K] (a b : K) (hab : a ≠ b),
    (!![1,a;1,b] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 ∧
    Function.Injective (fun p : K × K => (p.1+a*p.2,p.1+b*p.2)) := by
  sorry

end OMA.S_mo_187680
