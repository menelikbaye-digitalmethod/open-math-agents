import Mathlib
/-! GAGA for algebraic spaces with compact analytification
https://mathoverflow.net/questions/504761
The square lattice acts on the affine line. Twist the equivariant trivial line
by the character obtained by exponentiating the translation. Degree-zero
descent is expressed as the transformation law for sections on the cover.
-/
namespace OMA.S_mo_504761
theorem main :
    (∀ p : Polynomial ℂ,
      (∀ (m n : ℤ) (z : ℂ),
        p.eval (z + (m : ℂ) + (n : ℂ) * Complex.I) =
          Complex.exp ((m : ℂ) + (n : ℂ) * Complex.I) * p.eval z) → p = 0) ∧
    (∃ f : ℂ → ℂ, Differentiable ℂ f ∧ f 0 ≠ 0 ∧
      ∀ (m n : ℤ) (z : ℂ),
        f (z + (m : ℂ) + (n : ℂ) * Complex.I) =
          Complex.exp ((m : ℂ) + (n : ℂ) * Complex.I) * f z) := by sorry
end OMA.S_mo_504761
