import Mathlib
/-! # Example Petrov Classification
https://mathoverflow.net/questions/336056 -/
namespace OMA.S_mo_336056
noncomputable section
abbrev J := Fin 4
abbrev P := MvPolynomial J ℂ
def e (a i : J) : P := if a = i then 1 else 0
def H : P := MvPolynomial.X 2 ^ 2 - MvPolynomial.X 3 ^ 2
def g (i j : J) : P := e 0 i * e 0 j * H + e 0 i * e 1 j + e 1 i * e 0 j + e 2 i * e 2 j + e 3 i * e 3 j
def gi (i j : J) : P := -(e 1 i * e 1 j * H) + e 0 i * e 1 j + e 1 i * e 0 j + e 2 i * e 2 j + e 3 i * e 3 j
def D (i : J) := MvPolynomial.pderiv (R := ℂ) i
def half : P := MvPolynomial.C (1/2 : ℂ)
def A (i j k : J) : P := half * (D j (g i k) + D k (g i j) - D i (g j k))
def R (i j k l : J) : P := D k (A i l j) - D l (A i k j) + ∑ a, ∑ b, gi a b * (A a i l * A b j k - A a i k * A b j l)
def ric (j l : J) : P := ∑ i, ∑ k, gi i k * R i j k l
def n (i : J) := e 0 i - half * H * e 1 i
def m (i : J) := e 2 i + MvPolynomial.C Complex.I * e 3 i
def mb (i : J) := half * (e 2 i - MvPolynomial.C Complex.I * e 3 i)
def W (a b c d : J → P) := ∑ i, ∑ j, ∑ k, ∑ l, R i j k l * a i * b j * c k * d l
/-- Vacuum, followed by the five Weyl contractions in a complex null frame (reciprocally scaled transverse legs). Only the last is nonzero: type N. -/
theorem main : (∀ j l, ric j l = 0) ∧ W (e 1) m (e 1) m = 0 ∧ W (e 1) n (e 1) m = 0 ∧ W (e 1) m mb n = 0 ∧ W (e 1) n mb n = 0 ∧ W n mb n mb = -half := by sorry
end
end OMA.S_mo_336056
