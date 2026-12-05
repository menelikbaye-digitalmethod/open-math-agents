import Mathlib

namespace OMA.S_mo_206451

/-- A complex affine line in the ambient affine three-space. -/
def IsAffineLine (L : Set (Fin 3 → ℂ)) : Prop :=
  ∃ p v : Fin 3 → ℂ, v ≠ 0 ∧ L = Set.range (fun t : ℂ => p + t • v)

/-- Line-configuration in algebraic hypersurfaces.
Source: https://mathoverflow.net/questions/206451

In each degree at least three, some smooth irreducible hypersurface in complex
*affine* three-space contains a line meeting a distinct line for each complex
parameter, with no repetitions. In particular there is no finite bound in
terms of the degree. -/
theorem main :
    ∀ n : ℕ, 3 ≤ n →
      ∃ (F : MvPolynomial (Fin 3) ℂ) (L : Set (Fin 3 → ℂ))
        (lines : ℂ → Set (Fin 3 → ℂ)),
        F.totalDegree = n ∧ Irreducible F ∧
        (∀ p : Fin 3 → ℂ, MvPolynomial.eval p F = 0 →
          ∃ i : Fin 3, MvPolynomial.eval p (MvPolynomial.pderiv i F) ≠ 0) ∧
        IsAffineLine L ∧ L ⊆ {p | MvPolynomial.eval p F = 0} ∧
        Function.Injective lines ∧
        ∀ a : ℂ, IsAffineLine (lines a) ∧ lines a ≠ L ∧
          lines a ⊆ {p | MvPolynomial.eval p F = 0} ∧ (lines a ∩ L).Nonempty := by
  sorry

end OMA.S_mo_206451
