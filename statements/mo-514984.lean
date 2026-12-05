import Mathlib

/-!
# Reciprocal logarithmic derivative and formal group generators

Source: https://mathoverflow.net/questions/514984
Credit: @strickvl

Write g(t) = t + ∑ gᵣ t^(r+1). Only degrees up to m are used. Iterating
F := g(u)+g(v)−(g(F)−F) from zero m times determines the formal group law
through degree m. For a prime m, Proposition 9.4 of Buchstaber and Ustinov
uses the singleton support {1}; in composite degree the statement allows
all the Bézout choices in their equation (2.18).
-/

namespace OMA.S_mo_514984

abbrev Poly := MvPolynomial (Fin 2) ℚ

noncomputable def nonlinear (g : ℕ → ℚ) (m : ℕ) (T : Poly) : Poly :=
  ∑ r ∈ Finset.Ico 1 m, MvPolynomial.C (g r) * T^(r+1)

noncomputable def law (g : ℕ → ℚ) (m : ℕ) : Poly :=
  let u : Poly := MvPolynomial.X 0
  let v : Poly := MvPolynomial.X 1
  let w := u + nonlinear g m u + v + nonlinear g m v
  (fun f : Poly => w - nonlinear g m f)^[m] 0

noncomputable def alpha (g : ℕ → ℚ) (m i : ℕ) : ℚ :=
  (law g m).coeff (Finsupp.single 0 i + Finsupp.single 1 (m-i))

noncomputable def reciprocal (g : ℕ → ℚ) (n : ℕ) : ℚ :=
  let q : Polynomial ℚ := ∑ r ∈ Finset.Icc 1 n,
    Polynomial.C ((r+1 : ℕ) * g r) * Polynomial.X^r
  (∑ j ∈ Finset.range (n+1), (-q)^j).coeff n

def divisor (m : ℕ) : ℕ := (Finset.Ico 1 m).gcd (Nat.choose m)

theorem main : ∀ m : ℕ, 2 ≤ m → ∀ b : ℕ → ℤ,
    (∑ i ∈ Finset.Ico 1 m, b i * (m.choose i : ℤ)) = (divisor m : ℤ) →
    (m.Prime → ∀ i ∈ Finset.Ico 1 m, i ≠ 1 → b i = 0) →
    ((∀ g : ℕ → ℚ, reciprocal g (m-1) =
      ∑ i ∈ Finset.Ico 1 m, (b i : ℚ) * alpha g m i) ↔ m.Prime) := by
  sorry

end OMA.S_mo_514984
