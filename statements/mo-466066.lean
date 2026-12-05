import Mathlib

namespace OMA.S_mo_466066

/-- A tropical Laurent monomial is an affine function of its real inputs,
with integer exponents that may be negative. -/
def term {d : ℕ} {ι : Type} (c : ι → ℝ) (e : ι → Fin d → ℤ)
    (x : Fin d → ℝ) (i : ι) : ℝ :=
  c i + ∑ j, (e i j : ℝ) * x j

/-- The ordinary zero set of a max-plus tropical Laurent polynomial is
the union of the faces of its zero sublevel polyhedron obtained by
making one monomial inequality tight. This description also handles
constant monomials and empty faces. -/
theorem main : ∀ (d : ℕ) (ι : Type) [Fintype ι] [Nonempty ι]
    (c : ι → ℝ) (e : ι → Fin d → ℤ),
    let s := Finset.univ.image ∘ term c e
    {x : Fin d → ℝ | (s x).max'
      (Finset.univ_nonempty.image _) = 0} =
    ⋃ i : ι, {x | (∀ j, term c e x j ≤ 0) ∧ term c e x i = 0} := by
  sorry

end OMA.S_mo_466066
