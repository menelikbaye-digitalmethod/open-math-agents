import Mathlib

/-!
# Hurwitz stability of interval matrices and affine matrix polytopes

Source: https://mathoverflow.net/questions/412588 (MathOverflow question 412588, CC BY-SA).

Given an interval matrix box `ℐ(L, U) = {A ∈ ℝ^{n×n} : L_{i,j} ≤ A_{i,j} ≤ U_{i,j}}` and an
affine matrix polytope `{A(u) = A₀ + ∑_k u_k B_k : u ∈ [0, 1]^m}` (`m < n`), the question asks
whether there is a Kharitonov-type vertex criterion for checking Hurwitz stability (all complex
eigenvalues in the open left half-plane `Re(μ) < 0`) of every matrix in the family.

Definitions:
- `IsHurwitz A`: every complex eigenvalue `μ ∈ ℂ` of `A` (i.e. `A_ℂ *ᵥ v = μ • v` for some `v ≠ 0`)
  satisfies `μ.re < 0`.
- `InIntervalBox L U A`: `∀ i j, L i j ≤ A i j ∧ A i j ≤ U i j`.
- `IsBoxVertex L U A`: `∀ i j, A i j = L i j ∨ A i j = U i j`.
- `IsMetzler A`: `∀ i j, i ≠ j → 0 ≤ A i j`.
- `affinePolytope A₀ B u := A₀ + ∑ k, u k • B k` and `boolCorner e k := if e k then 1 else 0`.
- Explicit counterexample matrices `segA0, segA1` (2×2 1-parameter affine segment, `m = 1 < n = 2`)
  and `boxL3, boxU3, boxM3` (3×3 1-entry interval matrix box with only 2 box vertices).

`theorem main` establishes all five parts of the complete mathematical answer:
1. **Exact 2×2 Routh–Hurwitz and 2×2 Interval Matrix Vertex Theorem (Bialas / Karl–Greschak–Verghese):**
   For `2 × 2` real matrices, `IsHurwitz A ↔ A 0 0 + A 1 1 < 0 ∧ 0 < A 0 0 * A 1 1 - A 0 1 * A 1 0`,
   and Hurwitz stability on any `2 × 2` interval box `ℐ(L, U)` is equivalent to Hurwitz stability
   of its box vertices.
2. **Definitive failure of vertex testing for `m = 1 < n = 2` affine segments and `3 × 3` interval
   matrices:**
   - The `2 × 2` affine segment `(1 - u) • segA0 + u • segA1` has both endpoints Hurwitz stable
     yet is unstable at `u = 1/2`.
   - Exact `3 × 3` Routh–Hurwitz criterion: `IsHurwitz A ↔ 0 < c₂ ∧ 0 < c₀ ∧ c₀ < c₂ * c₁`.
   - For the `3 × 3` interval box `ℐ(boxL3, boxU3)` (varying only the `(0, 0)` entry in `[-4, 0]`),
     every box vertex is Hurwitz stable, yet the midpoint `boxM3 ∈ ℐ(boxL3, boxU3)` is NOT Hurwitz
     stable.
3. **Exact positive Kharitonov theorem for symmetric matrix polytopes:**
   For real symmetric matrices, `IsHurwitz A ↔ (-A).PosDef`; convex combinations of symmetric
   Hurwitz matrices remain Hurwitz stable, and Hurwitz stability of a symmetric affine polytope
   `{A(u) : u ∈ [0, 1]^m}` is equivalent to vertex Hurwitz stability.
4. **Common quadratic Lyapunov function (sufficient LMI vertex criterion for all affine polytopes):**
   The continuous-time Lyapunov lemma (`P.PosDef ∧ (-(Aᵀ * P + P * A)).PosDef → IsHurwitz A`)
   implies that if a single `P.PosDef` satisfies the Lyapunov inequality at every corner
   `boolCorner e` of `[0, 1]^m`, then `A(u)` is Hurwitz stable for every `u ∈ [0, 1]^m`.
5. **Positive Kharitonov theorem for Metzler interval matrices (single-corner domination via `U`):**
   If `L ≤ U` and `L` is Metzler, every `A ∈ ℐ(L, U)` is Metzler; if there exists a strictly
   positive vector `v > 0` with `U *ᵥ v < 0`, then every `A ∈ ℐ(L, U)` is Hurwitz stable;
   conversely stability of `ℐ(L, U)` implies `IsHurwitz U`; and for `2 × 2` Metzler matrices
   `U`, `IsHurwitz U` is equivalent to `∃ v > 0, U *ᵥ v < 0`.
-/

namespace OMA.S_mo_412588

open scoped BigOperators Matrix

/-- A real `n × n` matrix is Hurwitz stable if every complex eigenvalue has strictly negative
real part. -/
def IsHurwitz {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ (μ : ℂ) (v : Fin n → ℂ), v ≠ 0 → A.map (algebraMap ℝ ℂ) *ᵥ v = μ • v → μ.re < 0

/-- `A` lies in the entrywise interval matrix box `[L, U]`. -/
def InIntervalBox {n : ℕ} (L U A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, L i j ≤ A i j ∧ A i j ≤ U i j

/-- `A` is a vertex of the interval matrix box `[L, U]`. -/
def IsBoxVertex {n : ℕ} (L U A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, A i j = L i j ∨ A i j = U i j

/-- `A` is Metzler (all off-diagonal entries are nonnegative). -/
def IsMetzler {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, i ≠ j → 0 ≤ A i j

/-- Affine matrix family `A(u) = A₀ + ∑ k, u k • B k`. -/
def affinePolytope {n m : ℕ} (A₀ : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (u : Fin m → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  A₀ + ∑ k : Fin m, u k • B k

/-- Vertex of the unit hypercube `[0, 1]^m` indexed by `e : Fin m → Bool`. -/
def boolCorner {m : ℕ} (e : Fin m → Bool) : Fin m → ℝ :=
  fun k => if e k then 1 else 0

/-- First endpoint of the `2 × 2` 1-parameter affine segment counterexample (`m = 1 < n = 2`). -/
def segA0 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(-1 : ℝ), 4; 0, -1]

/-- Second endpoint of the `2 × 2` 1-parameter affine segment counterexample (`m = 1 < n = 2`). -/
def segA1 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(-1 : ℝ), 0; 4, -1]

/-- Lower corner of the `3 × 3` 1-entry interval box counterexample. -/
def boxL3 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(-4 : ℝ), -2, -3; -2, 0, 7; 0, -1, -1]

/-- Upper corner of the `3 × 3` 1-entry interval box counterexample. -/
def boxU3 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(0 : ℝ), -2, -3; -2, 0, 7; 0, -1, -1]

/-- Unstable midpoint of the `3 × 3` 1-entry interval box `[boxL3, boxU3]`. -/
def boxM3 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(-2 : ℝ), -2, -3; -2, 0, 7; 0, -1, -1]

/-- Sum of the three `2 × 2` principal minors of a `3 × 3` matrix (coefficient `c₁` of the
characteristic polynomial `λ³ + c₂ λ² + c₁ λ + c₀`). -/
def minorSum3 (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (A 0 0 * A 1 1 - A 0 1 * A 1 0) +
  (A 0 0 * A 2 2 - A 0 2 * A 2 0) +
  (A 1 1 * A 2 2 - A 1 2 * A 2 1)

theorem main :
    -- Part 1: Exact 2×2 Routh–Hurwitz criterion and 2×2 interval matrix vertex theorem
    ((∀ A : Matrix (Fin 2) (Fin 2) ℝ,
        IsHurwitz A ↔ A 0 0 + A 1 1 < 0 ∧ 0 < A 0 0 * A 1 1 - A 0 1 * A 1 0) ∧
      (∀ L U : Matrix (Fin 2) (Fin 2) ℝ, (∀ i j, L i j ≤ U i j) →
        ((∀ A, InIntervalBox L U A → IsHurwitz A) ↔
          (∀ V, IsBoxVertex L U V → IsHurwitz V)))) ∧
    -- Part 2: Failure of vertex testing for 1-parameter affine segments and 3×3 interval matrices
    ((IsHurwitz segA0 ∧ IsHurwitz segA1 ∧
        ¬ IsHurwitz ((1 - (1 / 2 : ℝ)) • segA0 + (1 / 2 : ℝ) • segA1)) ∧
      (∀ A : Matrix (Fin 3) (Fin 3) ℝ,
        IsHurwitz A ↔
          0 < -A.trace ∧ 0 < -A.det ∧ -A.det < (-A.trace) * minorSum3 A) ∧
      ((∀ i j, boxL3 i j ≤ boxU3 i j) ∧
        (∀ V, IsBoxVertex boxL3 boxU3 V → IsHurwitz V) ∧
        InIntervalBox boxL3 boxU3 boxM3 ∧
        ¬ IsHurwitz boxM3)) ∧
    -- Part 3: Positive Kharitonov theorem for symmetric matrices and symmetric affine polytopes
    ((∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ), A.IsSymm →
        (IsHurwitz A ↔ (-A).PosDef)) ∧
      (∀ {n m : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (w : Fin m → ℝ),
        (∀ k, (A k).IsSymm) → (∀ k, IsHurwitz (A k)) →
        (∀ k, 0 ≤ w k) → (∑ k : Fin m, w k = 1) →
        IsHurwitz (∑ k : Fin m, w k • A k)) ∧
      (∀ {n m : ℕ} (A₀ : Matrix (Fin n) (Fin n) ℝ) (B : Fin m → Matrix (Fin n) (Fin n) ℝ),
        A₀.IsSymm → (∀ k, (B k).IsSymm) →
        ((∀ u : Fin m → ℝ, (∀ k, 0 ≤ u k ∧ u k ≤ 1) → IsHurwitz (affinePolytope A₀ B u)) ↔
          (∀ e : Fin m → Bool, IsHurwitz (affinePolytope A₀ B (boolCorner e)))))) ∧
    -- Part 4: Common quadratic Lyapunov function LMI criterion for all affine polytopes
    ((∀ {n : ℕ} (A P : Matrix (Fin n) (Fin n) ℝ),
        P.PosDef → (-(Aᵀ * P + P * A)).PosDef → IsHurwitz A) ∧
      (∀ {n m : ℕ} (A₀ : Matrix (Fin n) (Fin n) ℝ) (B : Fin m → Matrix (Fin n) (Fin n) ℝ)
          (P : Matrix (Fin n) (Fin n) ℝ),
        P.PosDef →
        (∀ e : Fin m → Bool,
          (-((affinePolytope A₀ B (boolCorner e))ᵀ * P +
            P * affinePolytope A₀ B (boolCorner e))).PosDef) →
        ∀ u : Fin m → ℝ, (∀ k, 0 ≤ u k ∧ u k ≤ 1) → IsHurwitz (affinePolytope A₀ B u))) ∧
    -- Part 5: Positive Kharitonov theorem for Metzler interval matrices
    ((∀ {n : ℕ} (L U : Matrix (Fin n) (Fin n) ℝ),
        (∀ i j, L i j ≤ U i j) → IsMetzler L →
        (∀ A, InIntervalBox L U A → IsMetzler A) ∧
        ((∃ v : Fin n → ℝ, (∀ i, 0 < v i) ∧ (∀ i, (U *ᵥ v) i < 0)) →
          ∀ A, InIntervalBox L U A → IsHurwitz A) ∧
        ((∀ A, InIntervalBox L U A → IsHurwitz A) → IsHurwitz U)) ∧
      (∀ U : Matrix (Fin 2) (Fin 2) ℝ, IsMetzler U →
        (IsHurwitz U ↔ ∃ v : Fin 2 → ℝ, (∀ i, 0 < v i) ∧ (∀ i, (U *ᵥ v) i < 0)))) := by
  sorry

end OMA.S_mo_412588
