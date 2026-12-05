import Mathlib

/-!
# Mixed integral moments of the entropy kernel

Source: https://mathoverflow.net/questions/464624
Credit: @Air-crypto

On the unit interval the exponential factor is x^x (1-x)^(1-x),
with its continuous endpoint values. The source supplies that the ordinary
moments are rational multiples of pi times e. For unequal exponents the
answer uses just two of those moments. For equal exponents the terms are
a convergent series of finite differences of the same ordinary moments.
-/
namespace OMA.S_mo_464624

noncomputable def kernel (x : ℝ) : ℝ :=
  Real.sin (Real.pi * x) * Real.exp
    (x * Real.log x + (1-x) * Real.log (1-x))

noncomputable def moment (p : ℕ) : ℝ := ∫ x in (0:ℝ)..1, x^p * kernel x

noncomputable def mixed (p q : ℕ) : ℝ :=
  ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, x^p * y^q * kernel (x*y)

noncomputable def divided (p q : ℕ) : ℝ :=
  (moment q - moment p) / ((p : ℝ) - q)

/-- Iterated backward-signed forward difference, evaluated at i. -/
def difference (a : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, i => a i
  | j+1, i => difference a j i - difference a j (i+1)

theorem main :
    (∀ p q : ℕ, 0 < p → 0 < q → p ≠ q → mixed p q = divided p q) ∧
    (∀ p : ℕ, 0 < p → HasSum
      (fun j => difference (fun i => divided (p+1+i) p) j 0) (mixed p p)) := by
  sorry

end OMA.S_mo_464624
