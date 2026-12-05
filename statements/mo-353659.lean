import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.Basic

/-!
# A constant term inequality for products of directional derivatives

Source: https://mathoverflow.net/questions/353659
Credit: @SantaDemolisher

The linked original question (353415) specifies n ≥ 2 and zero boundary
coordinates. We specialize y first because D differentiates only with respect to x.
There are n(n+1)/2 intervals, each supplying two derivatives. Thus only
homogeneous x-degree n(n+1) can contribute at zero, and each power-series
factor can be truncated after that degree. Rational coefficients give exactly
the same strict inequality as evaluation over the reals.

Small-case check: for n=2, y=(3,3), D is ∂₁²∂₂²(∂₁+∂₂)².
On a homogeneous polynomial of degree 6 it picks the coefficients of
x₁⁴x₂², x₁³x₂³, x₁²x₂⁴ with weights 48, 72, 48, respectively.
Direct expansion gives D(J)(0)=D(J₁)(0)=D(J₂)(0)=675783/280,
so the proposed strict inequality admits a counterexample.
-/

namespace OMA.S_mo_353659

abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℚ

noncomputable def linearForm {n : ℕ} (i : Fin n) : Poly n :=
  2 * MvPolynomial.X i - ∑ j ∈ Finset.univ.filter
    (fun j : Fin n => j.val + 1 = i.val ∨ i.val + 1 = j.val), MvPolynomial.X j

/-- With zero-based i, the source's one-based y-coordinate is (i+1)(n-i)+1. -/
noncomputable def factor {n : ℕ} (i : Fin n) (shift : ℕ) : Poly n :=
  let y : ℚ := ((i.val + 1) * (n - i.val) + 1 : ℕ)
  ∑ m ∈ Finset.range (n * (n + 1) + 1),
    MvPolynomial.C (y ^ (m + shift) / (m + shift).factorial) * linearForm i ^ m

noncomputable def intervalDeriv {n : ℕ} (i j : Fin n) (p : Poly n) : Poly n :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin n => i ≤ k ∧ k ≤ j), MvPolynomial.pderiv k p

noncomputable def applyD {n : ℕ} (p : Poly n) : Poly n :=
  (List.finRange n).foldl (fun acc i =>
    ((List.finRange n).filter (fun j => i ≤ j)).foldl
      (fun q j => intervalDeriv i j (intervalDeriv i j q)) acc) p

theorem main : ∀ n : ℕ, 2 ≤ n → ∀ j : Fin n,
    0 < MvPolynomial.constantCoeff (applyD
      ((∏ i : Fin n, factor i 1) - ∏ i : Fin n, factor i (if i = j then 2 else 1))) := by
  sorry

end OMA.S_mo_353659
