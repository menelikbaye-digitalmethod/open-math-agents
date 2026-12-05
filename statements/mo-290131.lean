import Mathlib
/-!
https://mathoverflow.net/questions/290131 asks if a single test function g
can realize a pointwise product of traces with the compact projection.
We formalize the rank-one spherical Satake parameter model for the local
PGL₂ question. The normalized Iwahori idempotent has trace two on generic
unramified principal series and one on the trivial representation. Every
spherical Hecke transform is a polynomial in the same Satake coordinate
on both. Bi-K averaging preserves the trace in the left hand side. An
infinite set of generic parameters suffices. The classical identifications
of the represented functions with these trace data are discussed separately.
-/
namespace OMA.S_mo_290131
open Polynomial
/-- The extra point represents the trivial representation; the ordinary
points represent the generic family. -/
def coord (D : Set ℂ) (special : ℂ) : (D ⊕ Unit) → ℂ
  | .inl z => z.val
  | .inr _ => special

def iwahoriTrace (D : Set ℂ) : D ⊕ Unit → ℂ
  | .inl _ => 2
  | .inr _ => 1

theorem main : ∀ (D : Set ℂ), D.Infinite → ∀ s : ℂ,
    ¬ ∃ p : Polynomial ℂ, ∀ π : D ⊕ Unit, p.eval (coord D s π) = iwahoriTrace D π := by
  sorry
end OMA.S_mo_290131
