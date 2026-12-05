import Mathlib

/-!
# Irrational coefficients of `P + Q ∘ p` (Lemma 5.1)

Source: arXiv:2111.01518, Nikos Frantzikinakis and Bernard Host, "Multiple recurrence and
convergence without commutativity", Section 5.1, Lemma 5.1.

This file formalizes a PROVEN result of the paper (Lemma 5.1, proved in the paper), not the
catalogue's open conjecture. The catalogue sentence is: "Our results cover the case where the
iterates of the two transformations are $n$ and $n^k$ respectively, where $k\geq 2$, and the case
$k=1$ remains an open problem."

Definition (verbatim, Section 5.1). "In what follows, we say that the real numbers α1 , . . . , αr
are rationally independent, if the equation n1 α1 + · · · + nr αr = 0 mod 1 has no non-trivial
integer solutions."

Lemma 5.1 (verbatim). "Let P ∈ R[t] be a non-constant polynomial with rationally independent
coefficients, Q ∈ R[t] be arbitrary, and p ∈ Z[t] be such that deg(p) ≥ 2. Then the polynomial
P + Q ◦ p has at least one irrational non-constant coefficient."
"Remark. Note that the conclusion is false if deg(p) = 1."

Translation choices:
* By the paper's definition, real numbers `α₁, …, α_r` are rationally independent exactly when
  `1, α₁, …, α_r` are linearly independent over `ℚ` (an integer relation `∑ nᵢ αᵢ = k ∈ ℤ` is a
  rational relation with `1`, and clearing denominators turns a rational relation into an
  integer one). The hypothesis is imposed on the NON-CONSTANT coefficients `P.coeff 1, …,
  P.coeff D` (`D = deg P`), as the paper's proof uses it ("the coefficients of P are rationally
  independent" is applied to the non-constant coefficients); this is weaker than asking it of
  all coefficients. Formally: the family `i ↦ (if i = 0 then 1 else P.coeff i)`,
  `i : Fin (D + 1)`, is `ℚ`-linearly independent.
  (Side note: the "mod 1" in the definition matters; with plain `ℚ`-independence of
  `P.coeff 1, …, P.coeff D` alone the conclusion fails, e.g. `P = t`, `Q = -t`, `p = t² + t`
  give `P + Q ∘ p = -t²`.)
* `Q ∘ p` is `Q.comp (p.map (Int.castRingHom ℝ))`; `deg` is `natDegree`; "non-constant" means
  `0 < P.natDegree`; a non-constant coefficient is a coefficient of index `i ≥ 1`.
-/

namespace OMA.S_arxiv_2111_01518

open Polynomial

/-- Lemma 5.1 of arXiv:2111.01518. -/
theorem main : ∀ (P Q : ℝ[X]) (p : ℤ[X]), 0 < P.natDegree → 2 ≤ p.natDegree →
    LinearIndependent ℚ (fun i : Fin (P.natDegree + 1) =>
      if (i : ℕ) = 0 then (1 : ℝ) else P.coeff i) →
    ∃ i : ℕ, 1 ≤ i ∧ Irrational ((P + Q.comp (p.map (Int.castRingHom ℝ))).coeff i) := by
  sorry

end OMA.S_arxiv_2111_01518
