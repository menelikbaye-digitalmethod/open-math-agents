import Mathlib

/-!
For degree 2, coefficient bound N = 1 and splitting field Q, there are eight
quadratics. The finite calculation counts coefficient triples with nonzero
leading coefficient and square discriminant. Here every discriminant lies
between -4 and 5, so it suffices to test integer square roots from -3 to 3.

Source: https://mathoverflow.net/questions/203850
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_203850

def coeffs : Finset (ℤ × ℤ × ℤ) :=
  (({-1, 0, 1} : Finset ℤ).product (({-1, 0, 1} : Finset ℤ).product ({-1, 0, 1} : Finset ℤ))).filter
    (fun p => p.1 ≠ 0 ∧ ∃ d ∈ ({-3, -2, -1, 0, 1, 2, 3} : Finset ℤ), d ^ 2 = p.2.1 ^ 2 - 4 * p.1 * p.2.2)

theorem main : coeffs.card = 8 := by sorry

end OMA.S_mo_203850