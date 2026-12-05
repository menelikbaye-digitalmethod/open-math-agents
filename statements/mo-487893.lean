import Mathlib

/-!
# Schur expansion of monomial symmetric functions

Source: https://mathoverflow.net/questions/487893
Problem by Byung-Hak Hwang on MathOverflow (CC BY-SA 4.0).

For any commutative ring `R`, `n : ℕ`, and any weak composition `α : Fin n → ℕ`, let
`h_k = MvPolynomial.hsymm (Fin n) R k` be the `k`-th complete homogeneous symmetric polynomial
(with `h_k = 0` for `k < 0`), let
`s_α = det (h_{α_i - i + j})_{i,j : Fin n}` be the generalized Schur polynomial defined by the
Jacobi–Trudi determinant, let `δ_n(i) = n - 1 - i`, and let
`a_γ = det (X_i ^ γ(n - 1 - j))_{i,j : Fin n}` be the alternant.
For any weak composition (in particular, any partition) `λ : Fin n → ℕ`, let
`m_λ = ∑_{α ~ λ} ∏_i X_i^{α_i}` be the monomial symmetric polynomial, where the sum runs over
all distinct rearrangements `α = λ ∘ σ` (`σ ∈ S_n`).

We formalize:
1. **Generalized Jacobi–Trudi / Bialternant Identity:**
   `s_α * a_{δ_n} = a_{α + δ_n}` for every weak composition `α : Fin n → ℕ`.
2. **Schur Expansion of Monomial Symmetric Polynomials:**
   `m_λ = ∑_{α ~ λ} s_α` over every commutative ring `R`.
3. **Explicit `n = 3, λ = (2, 1, 0)` specialization:**
   `s_{1,2,0} = s_{2,0,1} = s_{0,1,2} = 0`, `s_{1,0,2} = s_{0,2,1} = -s_{1,1,1}`, and
   `m_{2,1,0} = s_{2,1,0} - 2 * s_{1,1,1}`.
-/

namespace OMA.S_mo_487893

/-- The `k`-th complete homogeneous symmetric polynomial in `n` variables, extended to `k : ℤ`
by setting `h_k = 0` for `k < 0`. -/
noncomputable def hsymmInt (R : Type) [CommRing R] (n : ℕ) (k : ℤ) : MvPolynomial (Fin n) R :=
  if k < 0 then 0 else MvPolynomial.hsymm (Fin n) R k.toNat

/-- The generalized Schur polynomial `s_α = det (h_{α_i - i + j})_{i,j : Fin n}`
for a weak composition `α : Fin n → ℕ`. -/
noncomputable def jacobiTrudi (R : Type) [CommRing R] {n : ℕ} (α : Fin n → ℕ) :
    MvPolynomial (Fin n) R :=
  Matrix.det (fun i j : Fin n => hsymmInt R n ((α i : ℤ) - (i : ℤ) + (j : ℤ)))

/-- The staircase partition `δ_n = (n - 1, n - 2, ..., 1, 0)`. -/
def delta (n : ℕ) (i : Fin n) : ℕ :=
  n - 1 - (i : ℕ)

/-- The alternant `a_γ = det (X_i ^ γ(n - 1 - j))_{i,j : Fin n}` in `MvPolynomial (Fin n) R`. -/
noncomputable def alternant (R : Type) [CommRing R] {n : ℕ} (γ : Fin n → ℕ) :
    MvPolynomial (Fin n) R :=
  Matrix.det (fun i j : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ γ (Fin.rev j))

/-- The finite set of all distinct rearrangements `α = λ ∘ σ` (`σ ∈ Equiv.Perm (Fin n)`)
of a weak composition `λ : Fin n → ℕ`. -/
def rearrangements {n : ℕ} (lam : Fin n → ℕ) : Finset (Fin n → ℕ) :=
  Finset.univ.image (fun σ : Equiv.Perm (Fin n) => lam ∘ σ)

/-- The monomial symmetric polynomial `m_λ = ∑_{α ~ λ} ∏_i X_i ^ α_i`. -/
noncomputable def monomialSymm (R : Type) [CommRing R] {n : ℕ} (lam : Fin n → ℕ) :
    MvPolynomial (Fin n) R :=
  ∑ α ∈ rearrangements lam, ∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ α i

theorem main :
    (∀ (R : Type) [CommRing R] (n : ℕ) (α : Fin n → ℕ),
      jacobiTrudi R α * alternant R (delta n) = alternant R (fun i => α i + delta n i)) ∧
    (∀ (R : Type) [CommRing R] (n : ℕ) (lam : Fin n → ℕ),
      monomialSymm R lam = ∑ α ∈ rearrangements lam, jacobiTrudi R α) ∧
    (∀ (R : Type) [CommRing R],
      jacobiTrudi R (![1, 2, 0]) = 0 ∧
      jacobiTrudi R (![2, 0, 1]) = 0 ∧
      jacobiTrudi R (![0, 1, 2]) = 0 ∧
      jacobiTrudi R (![1, 0, 2]) = -jacobiTrudi R (![1, 1, 1]) ∧
      jacobiTrudi R (![0, 2, 1]) = -jacobiTrudi R (![1, 1, 1]) ∧
      monomialSymm R (![2, 1, 0]) =
        jacobiTrudi R (![2, 1, 0]) - 2 * jacobiTrudi R (![1, 1, 1])) := by
  sorry

end OMA.S_mo_487893
