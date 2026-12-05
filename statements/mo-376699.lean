import Mathlib

open scoped BigOperators

namespace OMA.S_mo_376699

/-!
MathOverflow 376699: is `σ : A ↦ X A X`, with `X = diag(-1, 1, …, 1)`, a Dynkin automorphism of
`G = SO_{2n}` (here `SO_{2n}(ℂ) = {A | Aᵀ A = 1, det A = 1}`, the group the formula makes sense for)?

A Dynkin automorphism is an automorphism of `G` that stabilizes a maximal torus `T` and a Borel
subgroup `B ⊇ T` and preserves a pinning `(T, B, (x_α)_{α ∈ Δ})`, where `Δ` is the set of simple
roots for `B` and each `x_α` is a nonzero root vector of `Lie(G)` for `α`. Over `ℂ` the connected
subgroups `T` and `B` are determined by their Lie algebras, so this is the same as asking that the
differential of `σ` (given by the same formula on `Lie(G) = 𝔰𝔬_{2n}`) preserves a Cartan subalgebra
`𝔥 = Lie(T)` and permutes the vectors `x_α` of a pinning; it then also preserves the Borel
subalgebra `𝔟 = 𝔥 ⊕ ⨁_{α > 0} 𝔤_α`, since the positive roots are those that are nonnegative integer
combinations of the simple roots. The answer is yes: `σ` is an involutive automorphism of `G`
preserving such a pinning, and it induces the nontrivial (order two) automorphism of the Dynkin
diagram of type `D_n`.
-/

/-- The matrix `X = diag(-1, 1, …, 1)` of size `2n × 2n`. -/
def X (n : ℕ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  Matrix.diagonal fun i => if (i : ℕ) = 0 then -1 else 1

/-- The group `G = SO_{2n}(ℂ) = {A | Aᵀ A = 1, det A = 1}`. -/
def SO (n : ℕ) : Set (Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) :=
  {A | A.transpose * A = 1 ∧ A.det = 1}

/-- The map `σ : A ↦ X A X` of the question; the same formula is its differential on `Lie(G)`. -/
def sigma (n : ℕ) (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  X n * A * X n

/-- `Lie(G) = 𝔰𝔬_{2n}(ℂ)`, the Lie algebra of skew-symmetric `2n × 2n` complex matrices. -/
abbrev so2n (n : ℕ) :=
  LieAlgebra.Orthogonal.so (Fin (2 * n)) ℂ

/-- `x` is a nonzero root vector of weight `α` for the subalgebra `𝔥`: `[H, x] = α(H) x`. -/
def IsRootVector {n : ℕ} (𝔥 : LieSubalgebra ℂ (so2n n)) (α : 𝔥 →ₗ[ℂ] ℂ) (x : so2n n) : Prop :=
  x ≠ 0 ∧ ∀ H : 𝔥, ⁅(H : so2n n), x⁆ = α H • x

/-- `α` is a root of `so2n n` with respect to `𝔥`. -/
def IsRoot {n : ℕ} (𝔥 : LieSubalgebra ℂ (so2n n)) (α : 𝔥 →ₗ[ℂ] ℂ) : Prop :=
  α ≠ 0 ∧ ∃ x : so2n n, IsRootVector 𝔥 α x

/-- `Δ` is a base (a system of simple roots) of the root system of `(so2n n, 𝔥)`: linearly
independent roots such that every root is a combination of them with coefficients in `ℕ` or
all in `-ℕ`. -/
def IsBase {n : ℕ} (𝔥 : LieSubalgebra ℂ (so2n n)) (Δ : Fin n → (𝔥 →ₗ[ℂ] ℂ)) : Prop :=
  (∀ i, IsRoot 𝔥 (Δ i)) ∧ LinearIndependent ℂ Δ ∧
    ∀ α : 𝔥 →ₗ[ℂ] ℂ, IsRoot 𝔥 α →
      ∃ c : Fin n → ℕ, α = ∑ i, c i • Δ i ∨ α = -∑ i, c i • Δ i

/-- A pinning of `Lie(SO_{2n})`: a Cartan subalgebra `𝔥`, a base `Δ` of its roots, and a nonzero
root vector `e i` for each simple root `Δ i`. -/
def IsPinning {n : ℕ} (𝔥 : LieSubalgebra ℂ (so2n n)) (Δ : Fin n → (𝔥 →ₗ[ℂ] ℂ))
    (e : Fin n → so2n n) : Prop :=
  𝔥.IsCartanSubalgebra ∧ IsBase 𝔥 Δ ∧ ∀ i, IsRootVector 𝔥 (Δ i) (e i)

/-- For `n ≥ 2`, `σ : A ↦ X A X` is an involutive automorphism of `SO_{2n}(ℂ)` that preserves a
pinning: it maps the Cartan subalgebra `𝔥` onto itself and permutes the simple root vectors by a
nontrivial permutation (the flip of the two end nodes of the `D_n` diagram). -/
theorem main : ∀ n : ℕ, 2 ≤ n →
    (∀ A ∈ SO n, sigma n A ∈ SO n) ∧ (∀ A B, sigma n (A * B) = sigma n A * sigma n B) ∧
    (∀ A, sigma n (sigma n A) = A) ∧
    ∃ (𝔥 : LieSubalgebra ℂ (so2n n)) (Δ : Fin n → (𝔥 →ₗ[ℂ] ℂ)) (e : Fin n → so2n n),
      IsPinning 𝔥 Δ e ∧
      (∀ H : 𝔥, ∃ H' : 𝔥, sigma n ((H : so2n n) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) =
        ((H' : so2n n) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)) ∧
      ∃ π : Equiv.Perm (Fin n), π ≠ 1 ∧
        ∀ i, sigma n ((e i : so2n n) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) =
          ((e (π i) : so2n n) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) := by
  sorry

end OMA.S_mo_376699
