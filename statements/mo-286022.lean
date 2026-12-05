import Mathlib

/-!
# A question of integral on p-adic fields Q_p

Source: https://mathoverflow.net/questions/286022 (17 November 2017).

Let `(π, V)` be an admissible, irreducible, infinite-dimensional complex representation of
`GL₂(ℚ_p)`, let `e_p : ℚ_p → S¹` be a nontrivial continuous additive character, and fix `v ∈ V`.
For each positive integer `n`, define the Haar integral (normalized so `vol(ℤ_p) = 1`)
`I(n) := ∫_{p^{-n} ℤ_p} e_p(-u) π(u_mat(u)) v du`,
where `u_mat(u) = [[1, u], [0, 1]]`. Since `π` is smooth and `e_p` is locally constant, the
integrand is constant on cosets of `p^m ℤ_p` for sufficiently large `m`, so the integral equals
the stabilizing finite Riemann/Haar sum
`p^{-m} ∑_{k = 0}^{p^{n+m} - 1} e_p(-k p^{-n}) π(u_mat(k p^{-n})) v`.

The question asks to show that for every `v ∈ V` there exists a positive integer `N` such that
`I(n) = I(n + 1) = I(n + 2) = ...` for all `n > N` (stability of `I(n)`).
-/

namespace OMA.S_mo_286022

/-- The upper-triangular unipotent matrix `[[1, u], [0, 1]]` in `GL₂(ℚ_p)`. -/
noncomputable def unipotent (p : ℕ) [Fact p.Prime] (u : ℚ_[p]) :
    Matrix.GeneralLinearGroup (Fin 2) ℚ_[p] :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, u; 0, 1] (by simp)

/-- A representation `π` of `GL₂(ℚ_p)` on a complex vector space `V` is smooth if every vector
has an open stabilizer in `GL₂(ℚ_p)`. -/
def IsSmooth {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : Matrix.GeneralLinearGroup (Fin 2) ℚ_[p] →* Module.End ℂ V) : Prop :=
  ∀ v : V, ∃ U : Set (Matrix.GeneralLinearGroup (Fin 2) ℚ_[p]),
    IsOpen U ∧ (1 : Matrix.GeneralLinearGroup (Fin 2) ℚ_[p]) ∈ U ∧ ∀ g ∈ U, π g v = v

/-- The `ℂ`-submodule of vectors fixed by a subgroup `K ≤ GL₂(ℚ_p)`. -/
def fixedSubmodule {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : Matrix.GeneralLinearGroup (Fin 2) ℚ_[p] →* Module.End ℂ V)
    (K : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℚ_[p])) : Submodule ℂ V where
  carrier := {v : V | ∀ g ∈ K, π g v = v}
  add_mem' {a b} ha hb g hg := by rw [map_add, ha g hg, hb g hg]
  zero_mem' g _ := map_zero _
  smul_mem' c {x} hx g hg := by rw [map_smul, hx g hg]

/-- A representation `π` of `GL₂(ℚ_p)` on `V` is admissible if it is smooth and for every open
compact subgroup `K ≤ GL₂(ℚ_p)` the space `V^K` of `K`-fixed vectors is finite-dimensional. -/
def IsAdmissible {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : Matrix.GeneralLinearGroup (Fin 2) ℚ_[p] →* Module.End ℂ V) : Prop :=
  IsSmooth π ∧
    ∀ K : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℚ_[p]),
      IsOpen (K : Set (Matrix.GeneralLinearGroup (Fin 2) ℚ_[p])) →
      IsCompact (K : Set (Matrix.GeneralLinearGroup (Fin 2) ℚ_[p])) →
      FiniteDimensional ℂ (fixedSubmodule π K)

/-- A representation `π` of `GL₂(ℚ_p)` on `V` is irreducible if `V` is nontrivial and has no
proper nonzero `π`-invariant subspaces. -/
def IsIrreducible {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : Matrix.GeneralLinearGroup (Fin 2) ℚ_[p] →* Module.End ℂ V) : Prop :=
  Nontrivial V ∧
    ∀ W : Submodule ℂ V, (∀ g, ∀ w ∈ W, π g w ∈ W) → W = ⊥ ∨ W = ⊤

/-- `HasUnipotentIntegral e π v n w` asserts that the `p`-adic Haar integral
`∫_{p^{-n} ℤ_p} e(-u) π([[1, u], [0, 1]]) v du` (normalized with `vol(ℤ_p) = 1`) equals `w`,
defined via the stabilizing Riemann sum over cosets of `p^m ℤ_p` in `p^{-n} ℤ_p`. -/
def HasUnipotentIntegral {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (e : ℚ_[p] → ℂ) (π : Matrix.GeneralLinearGroup (Fin 2) ℚ_[p] →* Module.End ℂ V)
    (v : V) (n : ℕ) (w : V) : Prop :=
  ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    ((p : ℂ) ^ m)⁻¹ •
      ∑ k : Fin (p ^ (n + m)),
        e (-((k : ℚ_[p]) * (p : ℚ_[p]) ^ (-(n : ℤ)))) •
          π (unipotent p ((k : ℚ_[p]) * (p : ℚ_[p]) ^ (-(n : ℤ)))) v = w

/-- Does the integral `I(n) = ∫_{p^{-n} ℤ_p} e_p(-u) π([[1, u], [0, 1]]) v du` stabilize for
every vector `v` in every admissible, irreducible, infinite-dimensional representation `(π, V)`
of `GL₂(ℚ_p)` and every nontrivial continuous additive character `e_p : ℚ_p → S¹`? -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (e : ℚ_[p] → ℂ),
      Continuous e →
      (∀ x y : ℚ_[p], e (x + y) = e x * e y) →
      (∀ x : ℚ_[p], ‖e x‖ = 1) →
      (∃ x : ℚ_[p], e x ≠ 1) →
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V]
        (π : Matrix.GeneralLinearGroup (Fin 2) ℚ_[p] →* Module.End ℂ V),
        IsAdmissible π →
        IsIrreducible π →
        ¬ FiniteDimensional ℂ V →
        ∀ (v : V) (I : ℕ → V),
          (∀ n : ℕ, 0 < n → HasUnipotentIntegral e π v n (I n)) →
          ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N < n → I n = I (n + 1) := by
  sorry

end OMA.S_mo_286022
