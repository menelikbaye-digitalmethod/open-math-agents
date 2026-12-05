import Mathlib
/-! # Finite-field roots and the gcd test
Over a finite field K of size q, a polynomial f has a root in K exactly when
gcd(f, X^q-X) has positive degree. This is the classical gcd criterion
mentioned in the question; no claim about its sparse-input complexity is made.
Source: https://mathoverflow.net/questions/177761
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_177761
open Polynomial
theorem main : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (f : K[X]),
  (∃ a : K, f.eval a=0) ↔ 0 < (gcd f (X^(Fintype.card K)-X)).natDegree := by sorry
end OMA.S_mo_177761