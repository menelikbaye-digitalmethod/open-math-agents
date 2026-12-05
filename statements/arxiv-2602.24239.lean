import Mathlib

/-!
# Dimension of the Gale-Robinson invariant kernel (Beluhov, Conjecture 3)

Source: https://arxiv.org/abs/2602.24239, Section 10, Conjecture 3 (Nikolai Beluhov, Diamond
Determinants and Somos Sequences)
Credit: @marcusbuffett

A Gale-Robinson type is a triple `n = (n₁, n₂, n₃)` of order `n = n₁ + n₂ + n₃`; it is proper
when it is primitive (`gcd(n₁, n₂, n₃) = 1`) and `n₁, n₂, n₃` are pairwise distinct. Over the
field `K = ℚ(α₁, α₂, α₃)` of the generic coefficients, let `Υ` be the span of the degree-`n`
monomials in `x₀, …, x_{n-1}` whose exponents agree with the Somos symmetries (Section 5), let
`Q = α₁ x_{n₁} x_{n₂+n₃} + α₂ x_{n₂} x_{n₃+n₁} + α₃ x_{n₃} x_{n₁+n₂}`, and let
`φ(Φ) = x₀^(n-2) Q Φ(x₀, …, x_{n-1}) - Φ(x₀x₁, x₀x₂, …, x₀x_{n-1}, Q)`.
Conjecture 3 states that for every proper type the kernel `Ω_⊠ = Υ ∩ ker φ` has dimension
`⌊n/2⌋`. The statement below asserts that Conjecture 3 is false.
-/

noncomputable section

open MvPolynomial
open scoped BigOperators

namespace OMA.S_arxiv_2602_24239

/-- The coefficient ring `ℚ[α₁, α₂, α₃]`. -/
abbrev Parameters := MvPolynomial (Fin 3) ℚ
/-- Its fraction field. -/
abbrev K := FractionRing Parameters
def a : K := algebraMap Parameters K (X 0)
def b : K := algebraMap Parameters K (X 1)
def c : K := algebraMap Parameters K (X 2)
structure GRType where
  n₁ : ℕ
  n₂ : ℕ
  n₃ : ℕ
def order (t : GRType) : ℕ := t.n₁ + t.n₂ + t.n₃
def proper (t : GRType) : Prop :=
  0 < t.n₁ ∧ 0 < t.n₂ ∧ 0 < t.n₃ ∧
  Nat.gcd t.n₁ (Nat.gcd t.n₂ t.n₃) = 1 ∧
  t.n₁ ≠ t.n₂ ∧ t.n₁ ≠ t.n₃ ∧ t.n₂ ≠ t.n₃
/-- Exponent tuples of degree-`n` monomials: every exponent is at most `n`. -/
abbrev Exp (n : ℕ) := Fin n → Fin (n + 1)
/-- The exponent tuples allowed in `Υ`: total degree `n`, agreement with the Somos symmetry
space `ℰ` (weighted sum `n(n-1)/2`) and, for odd `n`, the two parity sums. -/
def admissible {n : ℕ} (d : Exp n) : Prop :=
  (∑ i : Fin n, (d i).val) = n ∧
  (∑ i : Fin n, i.val * (d i).val) = n * (n - 1) / 2 ∧
  (n % 2 = 1 →
    (∑ i : Fin n, if i.val % 2 = 0 then (d i).val else 0) = (n + 1) / 2 ∧
    (∑ i : Fin n, if i.val % 2 = 1 then (d i).val else 0) = n / 2)
def upsilon (n : ℕ) : Submodule K (MvPolynomial (Fin n) K) :=
  Submodule.span K (Set.range fun d : {d : Exp n // admissible d} =>
    monomial (Finsupp.equivFunOnFinite.symm (fun i => (d.val i).val)) (1 : K))
def x (n i : ℕ) : MvPolynomial (Fin n) K :=
  if h : i < n then X ⟨i,h⟩ else 0
def quadratic (t : GRType) : MvPolynomial (Fin (order t)) K :=
  C a * x (order t) t.n₁ * x (order t) (t.n₂ + t.n₃) +
  C b * x (order t) t.n₂ * x (order t) (t.n₃ + t.n₁) +
  C c * x (order t) t.n₃ * x (order t) (t.n₁ + t.n₂)
def substitution (t : GRType) (i : Fin (order t)) : MvPolynomial (Fin (order t)) K :=
  if h : i.val + 1 < (order t) then x (order t) 0 * X ⟨i.val+1,h⟩
  else quadratic t
def phi (t : GRType) : MvPolynomial (Fin (order t)) K →ₗ[K]
    MvPolynomial (Fin (order t)) K :=
  LinearMap.mulLeft K (x (order t) 0 ^ ((order t) - 2) * quadratic t) -
    (aeval (substitution t)).toLinearMap
/-- `Ω_⊠`: the kernel of `φ` on `Υ`. -/
def omega (t : GRType) : Submodule K (MvPolynomial (Fin (order t)) K) :=
  upsilon (order t) ⊓ LinearMap.ker (phi t)

/-- Conjecture 3 of arXiv:2602.24239 fails: some proper type has `dim Ω_⊠ ≠ ⌊n/2⌋`. -/
theorem main : ¬ ∀ t : GRType, proper t → Module.finrank K (omega t) = (order t) / 2 := by
  sorry

end OMA.S_arxiv_2602_24239

end
