import Mathlib

/-!
# Twisted Derivations in Algebraic Number Fields

Source: https://arxiv.org/abs/2412.03507 (Praveen Manju and Rajendra Kumar Sharma),
Conjectures 4.1, 4.2, 4.3, 4.4, 5.1 and 5.2.
Credit: @marcusbuffett

Setting of Section 4: `K = ℚ(ζ)` is the `n`-th cyclotomic field, `O_K = ℤ[ζ]` with the integral
basis `1, ζ, …, ζ^(φ(n)-1)`, and `σ ≠ τ` are non-zero ring endomorphisms of `O_K` with
`σ(ζ) = ζ^u`, `τ(ζ) = ζ^v`, `u, v ∈ U(n) = {x < n | gcd(x, n) = 1}`. (A non-zero ring
endomorphism of the domain `O_K` is unital, so these are the maps `O_K →+* O_K`.)
A `(σ, τ)`-derivation is a `ℤ`-linear `D : O_K → O_K` with `D(αβ) = D(α)τ(β) + σ(α)D(β)`
(Definition 2.2); it is inner if `D(α) = βτ(α) - σ(α)β` for a fixed `β ∈ O_K`.
The matrix `A = [a_ij]` is defined by `β(τ - σ)(ζ) = ∑_i (∑_j a_ij b_j) ζ^i` for
`β = ∑_j b_j ζ^j`, i.e. `a_ij` is the coefficient of `ζ^i` in `(τ(ζ) - σ(ζ)) ζ^j`, and
`C = (c_0, …, c_(φ(n)-1))` collects the coordinates of `D(ζ) = ∑ c_i ζ^i`.

Conjecture 4.1 / 4.2 / 5.1 (`n = 2^r p`, `r ≥ 1`, `p` an odd prime,
`v - u = 2^e₁ p^e₂ m` with `m > 0` prime to `2p`):
(i) if `1 ≤ e₁ ≤ r - 1` and `e₂ ≥ 1` then `det A = ±2^(2^e₁ (p-1))`, `D` is inner iff
`2^(-2^e₁ (p-1)) Adj(A) C ∈ ℤ^φ(n)`, `D` is inner when `2^(2^e₁ (p-1))` divides every `c_i`, and
in fact when `2` divides every `c_i`, and `O_K` has non-inner `(σ, τ)`-derivations;
(ii) if `e₁ ≥ r` and `e₂ = 0` then `det A = ±p^(2^(r-1))`, `D` is inner iff
`p^(-2^(r-1)) Adj(A) C ∈ ℤ^φ(n)`, `D` is inner when `p^(2^(r-1))` divides every `c_i`, and in fact
when `p` divides every `c_i`, and `O_K` has non-inner `(σ, τ)`-derivations;
(iii) otherwise `det A = ±1` and every `(σ, τ)`-derivation is inner.

Conjecture 4.3 / 4.4 / 5.2 (`n = p^k`, `k ≥ 2`, `p` prime, `v - u = p^e₁ m`, `m > 0`,
`p ∤ m`): `det A = ±p^(p^e₁)`, `D` is inner iff `(1/|det A|) Adj(A) C ∈ ℤ^φ(n)`, `D` is inner when
`|det A|` divides every `c_i`, and in fact when `p` divides every `c_i`, and `O_K` has non-inner
`(σ, τ)`-derivations.

Reading of Conjecture 4.4: the printed criterion is `(1/p^e₁) Adj(A) C ∈ ℤ^φ(n)` with the
particular case `p^e₁ ∣ c_i`. Taken literally this contradicts the paper's own Table 3: for
`n = 4`, `(σ(ζ), τ(ζ)) = (ζ, ζ^3)` one has `e₁ = 1`, `det A = 4`, `Adj(A) C = (2c_1, -2c_0)`,
so `(1/2) Adj(A) C` is always integral, while the table's solution `C' = (1/2)(c_1, -c_0)` is not.
As in Conjectures 4.2 (i), (ii) and in the case `n = p` of the companion paper arXiv:2412.03500,
the denominator is read as the determinant `p^(p^e₁)` of Conjecture 4.3, which is exactly the
condition that `AX = C` has an integer solution recorded in the tables.

The sign of `det A` depends on the order of the rows, so it is stated through `Int.natAbs`.
The statement also asserts that the basis `1, ζ, …, ζ^(φ(n)-1)` exists.
-/

open NumberField Matrix

namespace OMA.S_arxiv_2412_03507

/-- A `(σ, τ)`-derivation of a ring `R` (Definition 2.2): a `ℤ`-linear map `D` with
`D (a * b) = D a * τ b + σ a * D b`. -/
def IsSigmaTauDerivation {R : Type} [CommRing R] (σ τ : R →+* R) (D : R →ₗ[ℤ] R) : Prop :=
  ∀ a b : R, D (a * b) = D a * τ b + σ a * D b

/-- An inner `(σ, τ)`-derivation (Definition 2.2): `D a = β * τ a - σ a * β` for a fixed `β`. -/
def IsInnerSigmaTau {R : Type} [CommRing R] (σ τ : R →+* R) (D : R →ₗ[ℤ] R) : Prop :=
  ∃ β : R, ∀ a : R, D a = β * τ a - σ a * β

theorem main :
    -- Conjectures 4.1, 4.2 and 5.1: `n = 2^r p`
    (∀ (r p : ℕ), 1 ≤ r → p.Prime → p ≠ 2 →
      ∀ (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {2 ^ r * p} ℚ K]
        (ζ : 𝓞 K), IsPrimitiveRoot ζ (2 ^ r * p) →
        (∃ b : Module.Basis (Fin (Nat.totient (2 ^ r * p))) ℤ (𝓞 K),
          ∀ i, b i = ζ ^ (i : ℕ)) ∧
        ∀ (b : Module.Basis (Fin (Nat.totient (2 ^ r * p))) ℤ (𝓞 K)),
          (∀ i, b i = ζ ^ (i : ℕ)) →
        ∀ (σ τ : 𝓞 K →+* 𝓞 K) (u v : ℕ), σ ≠ τ →
          u < 2 ^ r * p → v < 2 ^ r * p → u.Coprime (2 ^ r * p) → v.Coprime (2 ^ r * p) →
          σ ζ = ζ ^ u → τ ζ = ζ ^ v →
        ∀ e₁ e₂ m : ℕ, 0 < m → ¬ 2 ∣ m → ¬ p ∣ m → (v : ℤ) - u = 2 ^ e₁ * p ^ e₂ * m →
          let A : Matrix (Fin (Nat.totient (2 ^ r * p))) (Fin (Nat.totient (2 ^ r * p))) ℤ :=
            fun i j => b.repr ((τ ζ - σ ζ) * ζ ^ (j : ℕ)) i
          -- case (i)
          ((1 ≤ e₁ ∧ e₁ ≤ r - 1 ∧ 1 ≤ e₂) →
            A.det.natAbs = 2 ^ (2 ^ e₁ * (p - 1)) ∧
            (∀ D : 𝓞 K →ₗ[ℤ] 𝓞 K, IsSigmaTauDerivation σ τ D →
              (IsInnerSigmaTau σ τ D ↔
                ∀ i, (2 ^ (2 ^ e₁ * (p - 1)) : ℤ) ∣
                  (A.adjugate *ᵥ (fun j => b.repr (D ζ) j)) i)) ∧
            (∀ D : 𝓞 K →ₗ[ℤ] 𝓞 K, IsSigmaTauDerivation σ τ D →
              (∀ i, (2 ^ (2 ^ e₁ * (p - 1)) : ℤ) ∣ b.repr (D ζ) i) → IsInnerSigmaTau σ τ D) ∧
            (∀ D : 𝓞 K →ₗ[ℤ] 𝓞 K, IsSigmaTauDerivation σ τ D →
              (∀ i, (2 : ℤ) ∣ b.repr (D ζ) i) → IsInnerSigmaTau σ τ D) ∧
            (∃ D : 𝓞 K →ₗ[ℤ] 𝓞 K, IsSigmaTauDerivation σ τ D ∧ ¬ IsInnerSigmaTau σ τ D)) ∧
          -- case (ii)
          ((r ≤ e₁ ∧ e₂ = 0) →
            A.det.natAbs = p ^ (2 ^ (r - 1)) ∧
            (∀ D : 𝓞 K →ₗ[ℤ] 𝓞 K, IsSigmaTauDerivation σ τ D →
              (IsInnerSigmaTau σ τ D ↔
                ∀ i, ((p : ℤ) ^ (2 ^ (r - 1))) ∣
                  (A.adjugate *ᵥ (fun j => b.repr (D ζ) j)) i)) ∧
            (∀ D : 𝓞 K →ₗ[ℤ] 𝓞 K, IsSigmaTauDerivation σ τ D →
              (∀ i, ((p : ℤ) ^ (2 ^ (r - 1))) ∣ b.repr (D ζ) i) → IsInnerSigmaTau σ τ D) ∧
            (∀ D : 𝓞 K →ₗ[ℤ] 𝓞 K, IsSigmaTauDerivation σ τ D →
              (∀ i, (p : ℤ) ∣ b.repr (D ζ) i) → IsInnerSigmaTau σ τ D) ∧
            (∃ D : 𝓞 K →ₗ[ℤ] 𝓞 K, IsSigmaTauDerivation σ τ D ∧ ¬ IsInnerSigmaTau σ τ D)) ∧
          -- case (iii)
          (¬ (1 ≤ e₁ ∧ e₁ ≤ r - 1 ∧ 1 ≤ e₂) → ¬ (r ≤ e₁ ∧ e₂ = 0) →
            A.det.natAbs = 1 ∧
            ∀ D : 𝓞 K →ₗ[ℤ] 𝓞 K, IsSigmaTauDerivation σ τ D → IsInnerSigmaTau σ τ D)) ∧
    -- Conjectures 4.3, 4.4 and 5.2: `n = p^k`
    (∀ (k p : ℕ), 2 ≤ k → p.Prime →
      ∀ (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {p ^ k} ℚ K]
        (ζ : 𝓞 K), IsPrimitiveRoot ζ (p ^ k) →
        (∃ b : Module.Basis (Fin (Nat.totient (p ^ k))) ℤ (𝓞 K), ∀ i, b i = ζ ^ (i : ℕ)) ∧
        ∀ (b : Module.Basis (Fin (Nat.totient (p ^ k))) ℤ (𝓞 K)), (∀ i, b i = ζ ^ (i : ℕ)) →
        ∀ (σ τ : 𝓞 K →+* 𝓞 K) (u v : ℕ), σ ≠ τ →
          u < p ^ k → v < p ^ k → u.Coprime (p ^ k) → v.Coprime (p ^ k) →
          σ ζ = ζ ^ u → τ ζ = ζ ^ v →
        ∀ e₁ m : ℕ, 0 < m → ¬ p ∣ m → (v : ℤ) - u = p ^ e₁ * m →
          let A : Matrix (Fin (Nat.totient (p ^ k))) (Fin (Nat.totient (p ^ k))) ℤ :=
            fun i j => b.repr ((τ ζ - σ ζ) * ζ ^ (j : ℕ)) i
          A.det.natAbs = p ^ (p ^ e₁) ∧
          (∀ D : 𝓞 K →ₗ[ℤ] 𝓞 K, IsSigmaTauDerivation σ τ D →
            (IsInnerSigmaTau σ τ D ↔
              ∀ i, ((p : ℤ) ^ (p ^ e₁)) ∣ (A.adjugate *ᵥ (fun j => b.repr (D ζ) j)) i)) ∧
          (∀ D : 𝓞 K →ₗ[ℤ] 𝓞 K, IsSigmaTauDerivation σ τ D →
            (∀ i, ((p : ℤ) ^ (p ^ e₁)) ∣ b.repr (D ζ) i) → IsInnerSigmaTau σ τ D) ∧
          (∀ D : 𝓞 K →ₗ[ℤ] 𝓞 K, IsSigmaTauDerivation σ τ D →
            (∀ i, (p : ℤ) ∣ b.repr (D ζ) i) → IsInnerSigmaTau σ τ D) ∧
          (∃ D : 𝓞 K →ₗ[ℤ] 𝓞 K, IsSigmaTauDerivation σ τ D ∧ ¬ IsInnerSigmaTau σ τ D)) := by
  sorry

end OMA.S_arxiv_2412_03507
