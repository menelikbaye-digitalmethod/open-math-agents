import Mathlib

/-!
# The two-variable difference defining the Frobenius W-algebra product is odd in Y

Source: https://arxiv.org/abs/2007.02732, Lemma 3.1 and Example 3.7 (Michael Reeks and
Alistair Savage, "Frobenius W-algebras and traces of Frobenius Heisenberg categories")

Let 𝕜 be a field of characteristic zero, let f, g ∈ 𝕜[X] and let m, n be integers. Lemma 3.1
says that

  E(X, Y) = f(X + nY/2) g(X - mY/2) - f(X - nY/2) g(X + mY/2)

lies in Y 𝕜[X, Y²]. The paper then defines the product f ⋆_{m,n} g by dividing E by Y and
setting Y² = κ. Example 3.7 records that for κ = 0 one gets
X^r ⋆_{m,n} X^s = (rn - sm) X^{r+s-1}.

Modelling notes. Polynomials in X and Y are elements of `Polynomial (Polynomial 𝕜)`: the outer
variable `Polynomial.X` is Y and the inner variable `Polynomial.C Polynomial.X` is X. Membership
in Y 𝕜[X, Y²] is stated as `E = Y * expand 2 h` for some h, where `expand 2` substitutes Y² for
the outer variable. Such an h is unique, and setting Y² = 0 in it is taking its constant
coefficient `h.coeff 0`, so the second part of `main` is Example 3.7 (for r = s = 0 the exponent
r + s - 1 is truncated to 0, and the coefficient rn - sm vanishes). In the paper κ is a central
element of a Frobenius algebra; only the specialisation κ = 0 of Example 3.7 is stated here.
-/

namespace OMA.S_arxiv_2007_02732

open Polynomial

/-- The polynomial f(X + cY) in 𝕜[X][Y]. -/
noncomputable def shift {𝕜 : Type*} [Field 𝕜] (c : 𝕜) (f : Polynomial 𝕜) :
    Polynomial (Polynomial 𝕜) :=
  Polynomial.aeval (C X + C (C c) * X : Polynomial (Polynomial 𝕜)) f

/-- E(X, Y) = f(X + nY/2) g(X - mY/2) - f(X - nY/2) g(X + mY/2). -/
noncomputable def E {𝕜 : Type*} [Field 𝕜] (f g : Polynomial 𝕜) (m n : ℤ) :
    Polynomial (Polynomial 𝕜) :=
  shift ((n : 𝕜) / 2) f * shift (-((m : 𝕜) / 2)) g -
    shift (-((n : 𝕜) / 2)) f * shift ((m : 𝕜) / 2) g

theorem main : ∀ (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜],
    (∀ (f g : Polynomial 𝕜) (m n : ℤ), ∃ h : Polynomial (Polynomial 𝕜),
      E f g m n = X * expand (Polynomial 𝕜) 2 h) ∧
    (∀ (r s : ℕ) (m n : ℤ) (h : Polynomial (Polynomial 𝕜)),
      E (X ^ r : Polynomial 𝕜) (X ^ s) m n = X * expand (Polynomial 𝕜) 2 h →
      h.coeff 0 = C ((r : 𝕜) * n - s * m) * X ^ (r + s - 1)) := by
  sorry

end OMA.S_arxiv_2007_02732
